#!/usr/bin/env python3
"""Independent exact state-graph BFS for small valid trees; no judge access."""
import argparse, sys
from collections import deque
from itertools import combinations

def parse(data):
    a=list(map(int,data.split()))
    n,s,t=a[:3]; assert 1<=n<=22 and 0<=s<n and 0<=t<n
    p=3; g=[]; flags=[]
    for i in range(n):
        h,k=a[p:p+2];p+=2
        assert h in (0,1) and 0<=k<n
        flags.append(h);g.append(a[p:p+k]);p+=k
    assert p==len(a) and flags[s]==1
    assert all(len(set(v))==len(v) and all(0<=j<n and i!=j and i in g[j] for j in v) for i,v in enumerate(g))
    assert sum(map(len,g))==2*(n-1)
    seen={s};q=[s]
    for i in q:
        for j in g[i]:
            if j not in seen: seen.add(j);q.append(j)
    assert len(seen)==n
    holes=sum(1<<i for i in range(n) if flags[i]==1 and i!=s)
    return n,s,t,g,holes

def bfs(n,s,t,g,holes,reverse):
    # State is (robot, hole mask), transitions are exactly one legal move.
    edges=[(i,j) for i in range(n) for j in g[i] if i<j]
    if reverse:
        roots=[(t,sum(1<<v for v in C)) for C in combinations([i for i in range(n) if i!=t],holes.bit_count())]
        target=lambda r,h:r==s and h==holes
    else:
        roots=[(s,holes)];target=lambda r,h:r==t
    q=deque(roots);dist={x:0 for x in roots}
    while q:
        r,h=q.popleft();d=dist[r,h]
        if target(r,h): return d,len(dist)
        for i,j in edges:
            if ((h>>i)^(h>>j))&1:
                frm,to=(j,i) if h>>i&1 else (i,j)
                rr=to if r==frm else r
                z=(rr,h^(1<<i)^(1<<j))
                if z not in dist: dist[z]=d+1;q.append(z)
    return -1,len(dist)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",nargs="?",help="small input file (otherwise stdin)")
    p.add_argument("--reverse",action="store_true",help="run reverse multisource BFS")
    a=p.parse_args()
    data=open(a.file).read() if a.file else sys.stdin.read()
    ans,num=bfs(*parse(data),reverse=a.reverse)
    print(ans if ans>=0 else "No solution!")
    print(f"visited {num} states",file=sys.stderr)
