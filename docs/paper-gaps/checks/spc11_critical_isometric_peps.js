// Exact finite-volume checks; run with Node.js (no dependencies).
function predicted(L,a=.5) {
 const N=L*L,b=((1-a*a)/(2*a))**2, c=2*a/(1-a*a), c2=2*a*(1+a*a)/(1-a*a)**2;
 let parts=[];
 for (const [parity,sign] of [[1,1],[1,-1],[0,1],[0,-1]]) {
  let log=0,deriv2=0;
  for(let m=parity;m<2*L;m+=2) {
   if(m===0) {if(sign===1){log+=Math.log(2);deriv2+=L*L} else log+=Math.log(2*L);continue}
   const half=Math.PI*m/(2*L),g=2*Math.asinh(Math.sqrt(b)*Math.sin(half));
   const gd2=4*Math.cos(half)**2/Math.sinh(g),x=L*g/2,r=Math.exp(-2*x);
   log+=x+Math.log1p(sign*r);deriv2+=(L/2)*gd2*((1-sign*r)/(1+sign*r));
  } 
  parts.push({parity,sign,log,deriv2});
 }
 const norm=Math.max(...parts.slice(0,3).map(x=>x.log));const P=parts.slice(0,3).map(x=>Math.exp(x.log-norm));const Psum=P.reduce((x,y)=>x+y,0);const Qprime=-Math.exp(parts[3].log-norm);
 const d1=N*a/(1+a)+Qprime/Psum;
 const d2=-N*a/(1+a)**2+parts.slice(0,3).reduce((s,x,i)=>s+x.deriv2*P[i],0)/Psum-(Qprime/Psum)**2;
 return {L,a,d1,d2,coeff:2/(Math.sqrt(b)*Math.PI),fullLogZ: N*Math.log(2*a/(1+a))+norm+Math.log(Psum)-Math.log(4),d1PerN:d1/N,d2PerN:d2/N};
}
function enumWalls(L,aNum,aDen) {
 const N=L*L, n=aNum,m=aDen, u=m-n,v=m+n;
 const hp=Array.from({length:N+1},(_,x)=>BigInt(n)**BigInt(x)*BigInt(m)**BigInt(N-x));
 const vp=Array.from({length:N+1},(_,x)=>BigInt(u)**BigInt(x)*BigInt(v)**BigInt(N-x));
 let Z=0n,h=0n,k=0n,hh=0n,hk=0n,kk=0n;
 for(let bits=0;bits<2**(N-1);bits++){
   let H=0,V=0;const at=(x,y)=>(bits>>((x%L)+L*(y%L)))&1;
   for(let x=0;x<L;x++)for(let y=0;y<L;y++){
    H+=at(x,y)^at(x+1,y);V+=at(x,y)^at(x,y+1);
   }
   const w=hp[H]*vp[V];Z+=w;h+=w*BigInt(H);k+=w*BigInt(V);hh+=w*BigInt(H*H);hk+=w*BigInt(H*V);kk+=w*BigInt(V*V);
 }
 const frac=x=>Number(x)/Number(Z),a=n/m,c=2*a/(1-a*a),c2=2*a*(1+a*a)/(1-a*a)**2;
 let EH=frac(h),EV=frac(k),varA=frac(hh)+2*c*frac(hk)+c*c*frac(kk)-(EH+c*EV)**2;
 return {L,a,Z:Z.toString(),logZ:Math.log(Number(Z))-N*Math.log(m*v),EH,EV,d1:EH+c*EV,d2:varA-c2*EV,varA};
}
for(const [n,m] of [[1,2],[1,3],[2,3],[3,5],[5,7]])for(const L of [3,4]){
 const e=enumWalls(L,n,m),p=predicted(L,n/m);
 if(Math.abs(e.d1-p.d1)>1e-8||Math.abs(e.d2-p.d2)>1e-8||Math.abs(e.logZ-p.fullLogZ)>1e-8)throw Error(JSON.stringify({e,p}));console.log({e,p});
}
for(const L of [4,8,16,32,64,128,256,512,1024,2048]){const p=predicted(L);console.log({L,d2PerN:p.d2PerN,residual:p.d2PerN-p.coeff*Math.log(L)})}
