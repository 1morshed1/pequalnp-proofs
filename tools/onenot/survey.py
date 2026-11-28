import itertools, subprocess, sys, json
E=[tuple(map(int,e.split('-'))) for e in sys.argv[1].split()]
best={}
for r in range(2,6):
  for R in itertools.combinations(range(8),r):
    Es=[e for e in E if e[0] not in R and e[1] not in R]
    if not Es: continue
    V=sorted({v for e in Es for v in e}); c=len(V)
    if c>5 or c<3: continue
    idx={v:i for i,v in enumerate(V)}
    ea=[str(idx[x]) for e in Es for x in e]
    try: out=subprocess.run(['./mc',str(c),'4',str(c+3),'1','0']+ea,capture_output=True,text=True,timeout=300).stdout
    except subprocess.TimeoutExpired: continue
    f=[l for l in out.split('\n') if 'FOUND' in l]
    if not f: continue
    c4=int(f[0].split()[1][:-1]); X=r+c4
    iso=8-r-c
    # kernel cost: sim nodes for s up to c4-1 over c+iso atoms? (iso atoms unused but present) -> approximate with c atoms
    try:
      so=subprocess.run(['./sim',str(c),str(c4-1)]+ea,capture_output=True,text=True,timeout=60).stdout
      nodes=sum(int(l.split('nodes=')[1]) for l in so.split('\n') if 'nodes=' in l)
    except subprocess.TimeoutExpired: nodes=10**12
    key=X
    if key not in best or nodes<best[key][0]: best[key]=(nodes,R,c,iso,c4)
for X in sorted(best): print('X=%d bound=%d nodes=%d R=%s c=%d iso=%d c4=%d'%((X,X+1)+best[X]))
