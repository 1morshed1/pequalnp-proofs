import itertools, subprocess, sys
E=[tuple(map(int,e.split('-'))) for e in sys.argv[1].split()]
cmin=int(sys.argv[2]); cmax=int(sys.argv[3])
res=[]
for r in range(1,8):
  for R in itertools.combinations(range(8),r):
    Es=[e for e in E if e[0] not in R and e[1] not in R]
    V=sorted({v for e in Es for v in e})
    if not Es: continue
    c=len(V)
    if c<cmin or c>cmax: continue
    iso=8-r-c
    idx={v:i for i,v in enumerate(V)}
    args=['./mc',str(c),'4',str(c+4),'1','0']+[str(idx[x]) for e in Es for x in e]
    try: out=subprocess.run(args,capture_output=True,text=True,timeout=120).stdout
    except subprocess.TimeoutExpired: print(R,'timeout'); continue
    sz=[l for l in out.split('\n') if 'FOUND' in l]
    s=int(sz[0].split()[1][:-1]) if sz else None
    X = r + s if s is not None else None
    print(R, 'c=%d iso=%d C4=%s X=%s excess=%s'%(c,iso,s,X, s-(c-1) if s else None), flush=True)
