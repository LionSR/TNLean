#!/usr/bin/env python3
"""nl2.py [--gain MS] FILE...: make the costly `nlinarith` calls of Lean files cheaper."""
import re, subprocess, sys, json, time, os
OPT=["-DrelaxedAutoImplicit=false","-Dpp.unicode.fun=true","-DmaxSynthPendingDepth=3","-Dweak.linter.mathlibStandardSet=true"]
HERE=os.path.dirname(os.path.abspath(__file__)); PROBE=open(HERE+"/nlprobe.lean.txt").read()
a=sys.argv[1:]; gain=200
if a[0]=="--gain": gain=int(a[1]); a=a[2:]
def lean(src,*o):
    t=time.time(); r=subprocess.run(["lake","env","lean","--json","--stdin",*OPT,*o],input=src,capture_output=True,text=True)
    return time.time()-t,[json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
def split(s):
    out=[];d=0;b=0
    for i,c in enumerate(s):
        if c in "([{<": d+=1
        elif c in ")]}>": d-=1
        elif c=="," and d==0: out.append(s[b:i]); b=i+1
    return [x.strip() for x in out+[s[b:]] if x.strip()]
def calls(src):
    masked=re.sub(r"/-.*?-/|--[^\n]*",lambda m:re.sub(r"[^\n]"," ",m[0]),src,flags=re.S); out=[]
    for m in re.finditer(r"(?<![\w.`])nlinarith(?![\w!?])",masked):
        e=m.end(); n=re.match(r"\s+only(?=\s*\[)",masked[e:]); only=bool(n)
        if n: e+=n.end()
        if re.match(r"\s*\(",masked[e:]): continue
        terms=[]; k=re.match(r"[ \n]*\[",masked[e:])
        if k:
            b=i=e+k.end(); d=1
            while d: d+=(masked[i]=="[")-(masked[i]=="]"); i+=1
            terms=split(src[b:i-1]); e=i
        out.append((m.start(),e,only,terms))
    return out
def wrap(head,terms,b,e):
    """(start, end, text) of the replacement of src[b:e]; arguments must stand right of the tactic block."""
    ls=src.rfind("\n",0,b)+1; line=src[ls:src.find("\n",b)]; ind=len(re.match(r" *",line)[0])
    if line.lstrip().startswith("· "): ind+=2
    one=f"{head} [{', '.join(terms)}]" if terms else head; tail=len(src[e:].split("\n",1)[0]) if src[e:e+1]!="\n" else 0
    if b-ls+len(one)+tail<=100 or not terms: return b,e,one
    pre=""; pad=" "*(ind+2); cur=b-ls
    if src[b-4:b]==" by ": b-=1; pre="\n"+pad; cur=len(pad); pad+="  "
    if cur+len(one)+tail<=100: return b,e,pre+one
    out=pre+head+" ["; cur+=len(head)+2
    for i,x in enumerate(terms):
        s=x+("," if i<len(terms)-1 else "]")
        if cur+len(s)+(tail if i==len(terms)-1 else 0)>99 and not out.endswith("["): out=out.rstrip()+"\n"+pad; cur=len(pad)
        out+=s+(" " if i<len(terms)-1 else ""); cur+=len(s)+1
    return b,e,out
for f in a:
    src=open(f).read(); cs=calls(src)
    if not cs: continue
    t=src
    for k,(b,e,only,ts) in reversed(list(enumerate(cs))):
        t=t[:b]+f"nl_probe {k} {'only ' if only else ''}[{', '.join(ts)}]"+t[e:]
    p=[m.end() for m in re.finditer(r"^import .*$",t,re.M)][-1]
    t=t[:p]+"\n"+PROBE+t[p:]
    dt,ms=lean(t,"-DmaxHeartbeats=0"); res={}
    for m in ms:
        if m["data"].startswith("NL "): x=m["data"].split(); res.setdefault(int(x[1]),[]).append(x[2:])
    errs=[m["data"][:110] for m in ms if m["severity"]=="error"]
    edits={}
    for k,(b,e,only,ts) in enumerate(cs):
        r=res.get(k)
        if not r or any(x[0]=="F" for x in r): continue
        s=sum(int(x[1])-int(x[2]) for x in r)
        if all(x[0]=="L" for x in r):
            if s>=50: edits[k]=(b,e,src[b+1:e],s)
            continue
        if s<gain: continue
        need=[]
        for x in r:
            for y in (x[3:] if x[0]=="N" else ["?"]):
                if y not in need: need.append(y)
        if "?" in need: continue
        terms=[ts[int(y[1:])] if y[0]=="@" else y for y in need]
        edits[k]=(*wrap("nlinarith only",terms,b,e),s)
    if errs: print(f"{f}: probe errors {errs[:2]}",flush=True)
    dropped=0
    for attempt in range(4):
        if not edits: break
        new=""; pos=0; where={}
        for k in sorted(edits):
            b,e,x,s=edits[k]; new+=src[pos:b]; l0=new.count("\n")+1; new+=x; where[k]=(l0,new.count("\n")+1); pos=e
        new+=src[pos:]
        t2,ms2=lean(new); bad=[m["pos"]["line"] for m in ms2 if m["severity"]=="error"]; warn=sum(m["severity"]=="warning" for m in ms2)
        if not bad: break
        hit={k for k,(p,q) in where.items() if any(p-1<=l<=q+1 for l in bad)} or {max((k for k in where if where[k][0]<=l),default=min(where)) for l in bad}
        for k in hit: del edits[k]
        dropped+=len(hit)
    else: edits={}
    if not edits: print(f"{f}: nothing to gain in {len(cs)} calls, {dropped} edits failed",flush=True); continue
    saved=sum(x[3] for x in edits.values()); open(f,"w").write(new)
    print(f"{f}: {len(edits)}/{len(cs)} calls changed, about {saved/1000:.1f} s of tactic time saved, now {t2:.1f} s, warnings {warn}, {dropped} edits failed",flush=True)
