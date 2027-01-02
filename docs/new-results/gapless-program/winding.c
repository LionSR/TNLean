// Swendsen-Wang for the q-state Potts model at the self-dual point on an L x L torus.
// Counts the homology rank of the FK clusters: 0 (none winds), 1 (all winding clusters share one direction), 2.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[2]; static inline uint64_t nx(){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double U(){return (nx()>>11)*(1.0/9007199254740992.0);}
static int *p,*ox,*oy; // parent and displacement to parent
static int find(int i,int*x,int*y){int X=0,Y=0,r=i;while(p[r]!=r){X+=ox[r];Y+=oy[r];r=p[r];}
 *x=X;*y=Y; int c=i; while(p[c]!=r&&p[c]!=c){int n=p[c],a=ox[c],b=oy[c];p[c]=r;ox[c]=X;oy[c]=Y;X-=a;Y-=b;c=n;} return r;}
int main(int c,char**v){int L=atoi(v[1]),q=atoi(v[2]);long sw=atol(v[3]);int ord=atoi(v[4]);s[0]=atol(v[5])*7919+1;s[1]=88172645463325252ULL;
 for(int i=0;i<100;i++)nx();
 int N=L*L;int*sp=malloc(N*sizeof(int));p=malloc(N*sizeof(int));ox=malloc(N*sizeof(int));oy=malloc(N*sizeof(int));int*ns=malloc(N*sizeof(int));
 double pb=sqrt(q)/(1+sqrt(q)); // p/(1-p)=sqrt q
 for(int i=0;i<N;i++)sp[i]=ord?0:(int)(U()*q);
 long cnt[3]={0,0,0},tot=0,cA=0,cC=0,cD=0;
 for(long t=0;t<sw+sw/10;t++){for(int i=0;i<N;i++){p[i]=i;ox[i]=oy[i]=0;}
  int wx=0,wy=0,rank=0;
  for(int y=0;y<L;y++)for(int x=0;x<L;x++)for(int d=0;d<2;d++){int i=y*L+x,j=d?((y+1)%L)*L+x:y*L+(x+1)%L;if(sp[i]!=sp[j]||U()>=pb)continue;
   int ax_,ay,bx,by;int a=find(i,&ax_,&ay),b=find(j,&bx,&by);int dx=d?0:1,dy=d?1:0;
   // position(i)=pos(a)+A, pos(j)=pos(b)+B with pos(j)=pos(i)+d on the cover
   if(a!=b){p[b]=a;ox[b]=ax_+dx-bx;oy[b]=ay+dy-by;}
   else{int X=(ax_+dx-bx)/L,Y=(ay+dy-by)/L;if(X||Y){if(rank==0){rank=1;wx=X;wy=Y;}else if(rank==1&&wx*Y-wy*X!=0)rank=2;}}}
  for(int i=0;i<N;i++)ns[i]=(int)(U()*q);
  for(int i=0;i<N;i++){int a,b;sp[i]=ns[find(i,&a,&b)];}
  if(t>=sw/10){cnt[rank]++;tot++;if(rank==0||(rank==1&&wy%q==0))cA++;if(rank==0||(rank==1&&(wx+wy)%q==0))cC++;if(rank==0||(rank==1&&(wx-wy)%q==0))cD++;}}
 printf("q=%d L=%d start=%s  P0=%.4f P1=%.4f P2=%.4f  P2/P0=%.2f  (e,r):%.4f (r,r):%.4f (r,r^-1):%.4f\n",q,L,ord?"ord":"dis",(double)cnt[0]/tot,(double)cnt[1]/tot,(double)cnt[2]/tot,cnt[0]?(double)cnt[2]/cnt[0]:-1.,(double)cA/tot,(double)cC/tot,(double)cD/tot);}
