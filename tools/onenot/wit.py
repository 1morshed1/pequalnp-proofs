import subprocess, sys, itertools, random
E=[tuple(map(int,e.split('-'))) for e in sys.argv[1].split()]; S=int(sys.argv[2]); tl=int(sys.argv[3]) if len(sys.argv)>3 else 600
def f(m): return any((m>>a)&1 and (m>>b)&1 for a,b in E)
rows=[1<<i for i in range(8)]+[(1<<i)|(1<<j) for i in range(8) for j in range(i+1,8)]
# add maximal independent-set-ish false rows (bigger zero rows are most informative)
indep=[m for m in range(256) if not f(m) and bin(m).count('1')>=3]
indep.sort(key=lambda m:-bin(m).count('1'))
for m in indep:
  if len(rows)>=50: break
  if not any((m|x)==x and not f(x) for x in rows if x!=m and bin(x).count('1')>bin(m).count('1')): rows.append(m)
while True:
  args=['./wit',str(S),str(len(rows))]+[str(r) for r in rows]+['--']+[str(x) for e in E for x in e]
  try: out=subprocess.run(args,capture_output=True,text=True,timeout=tl).stdout
  except subprocess.TimeoutExpired: print('timeout', S, len(rows)); sys.exit(1)
  if out.startswith('NONE'): print('none at',S,'on',len(rows),'rows',out.strip()); sys.exit(2)
  lines=out.strip().split('\n'); moves=[l.split() for l in lines[1:1+S]]; atoms=[int(l.split()[1]) for l in lines if l.startswith('A ')]
  wire={a:i for i,a in enumerate(atoms)}; gates=[]
  for k,a,b,g,u in moves:
    a,b,g=int(a),int(b),int(g); gates.append(('and' if k=='0' else 'or',wire[a],wire[b])); wire[g]=8+len(gates)-1
  def ev(m):
    w=[(m>>i)&1 for i in range(8)]
    for o,a,b in gates: w.append(w[a]&w[b] if o=='and' else w[a]|w[b])
    return w[-1]
  bad=[m for m in range(256) if ev(m)!=f(m)]
  if not bad: print('WITNESS',S,gates); sys.exit(0)
  if len(rows)>=64: rows.pop(8+28)  # drop an extra row
  rows.append(bad[0]); print('add row',bad[0],'rows',len(rows),flush=True)
