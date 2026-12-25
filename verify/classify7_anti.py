#!/usr/bin/env python3
"""
Optional exhaustive n = 7 classification driver (requires `python-sat`:
`pip install python-sat`). Reproduces the 3-class result in `classify7_anti.log`:

For all 7-vertex digraphs with delta(G) >= 6 avoiding the 4-source anti-directed
orientation (+,-,+,-,+,-) of P_7, SAT with full isomorphism-class blocking
terminates UNSAT after exactly three isomorphism classes:
  F_7  (23 arcs, degree multiset {6^5, 8^2}, |Aut| = 12),
  G_7  (24 arcs, degree multiset {6^6, 12},  |Aut| = 24),
  QR_7 (21 arcs, degree multiset {6^7},      |Aut| = 21).
All three are self-converse, hence these are exactly the anti-directed-Hamilton-
path avoiders at n = 7, delta >= 6. This script is optional and is NOT invoked
by verify/replay.sh (which has zero third-party dependencies).
"""
import itertools, time
from pysat.formula import CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n=7
idx={}; k=0
for u in range(n):
    for v in range(n):
        if u!=v: k+=1; idx[(u,v)]=k
base=CNF(); top=k
for v in range(n):
    lits=[]
    for u in range(n):
        if u!=v: lits += [idx[(v,u)], idx[(u,v)]]
    enc=CardEnc.atleast(lits=lits,bound=n-1,top_id=top,encoding=EncType.seqcounter)
    base.extend(enc.clauses); top=max(top,enc.nv)
p=(1,-1,1,-1,1,-1)
for perm in itertools.permutations(range(n)):
    lits=[]
    for i,s in enumerate(p):
        a,b=perm[i],perm[i+1]
        lits.append(-idx[(a,b)] if s==1 else -idx[(b,a)])
    base.append(lits)

def canon(adj):
    best=None
    for perm in itertools.permutations(range(n)):
        lits=[]
        for i in range(n):
            for j in range(n):
                if i!=j and adj[perm[i]][perm[j]]: lits.append(idx[(i,j)])
        m=tuple(lits)
        if best is None or m<best: best=m
    return best

def block_iso(cnf, adj):
    # add clause forbidding adjacency isomorphic to adj under any perm
    for perm in itertools.permutations(range(n)):
        # relabel H: new vertex perm[i]? Build H_perm[u][v]=adj[inv[u]][inv[v]]
        inv=[0]*n
        for i,pi in enumerate(perm): inv[pi]=i
        lits=[]
        for u in range(n):
            for v in range(n):
                if u==v: continue
                present=adj[inv[u]][inv[v]]
                lits.append(-idx[(u,v)] if present else idx[(u,v)])
        cnf.append(lits)

t=time.time(); classes=[]; autos=[]
while True:
    cnf=CNF(); cnf.extend(base.clauses)
    for adj in classes:
        block_iso(cnf,adj)
    with Solver(name='cadical195',bootstrap_with=cnf.clauses) as s:
        sat=s.solve()
        if not sat:
            print("UNSAT after",len(classes),"classes time",time.time()-t); break
        model=s.get_model()
    adj=[[0]*n for _ in range(n)]
    ms=set(l for l in model if l>0)
    for (u,v),var in idx.items():
        if var in ms: adj[u][v]=1
    # count automorphisms
    aut=0
    for perm in itertools.permutations(range(n)):
        ok=True
        for i in range(n):
            for j in range(n):
                if adj[i][j]!=adj[perm[i]][perm[j]]: ok=False;break
            if not ok: break
        if ok: aut+=1
    deg=[sum(adj[i])+sum(adj[j][i] for j in range(n)) for i in range(n)]
    classes.append(adj); autos.append(aut)
    print("class",len(classes),"deg",sorted(deg),"arcs",sum(sum(r) for r in adj),"aut",aut,flush=True)
    if len(classes)>=30:
        print("stopping at 30"); break
