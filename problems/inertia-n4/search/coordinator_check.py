# independent check: build R and W5 from their descriptions (not graph6), exact inertia
from fractions import Fraction as F
from itertools import permutations, combinations
def inertia(M):
    M=[[F(x) for x in r] for r in M]; m=len(M); pos=neg=zero=0; rows=list(range(m))
    while rows:
        piv=next((i for i in rows if M[i][i]!=0),None)
        if piv is None:
            i=rows[0]; j=next((j for j in rows if j!=i and M[i][j]!=0),None)
            if j is None: zero+=1; rows.remove(i); continue
            for k in range(m): M[i][k]+=M[j][k]
            for k in range(m): M[k][i]+=M[k][j]
            continue
        d=M[piv][piv]; pos+= d>0; neg+= d<0; rows.remove(piv)
        for i in rows:
            f=M[i][piv]/d
            if f:
                for k in rows: M[i][k]-=f*M[piv][k]
    return pos,zero,neg
def reduced(A):
    n=len(A)
    if any(sum(r)==0 for r in A): return False
    return len({tuple(r) for r in A})==n
def build(V,adj):
    n=len(V); return [[1 if i!=j and adj(V[i],V[j]) else 0 for j in range(n)] for i in range(n)]
# R: cells (i,j) of 3x3 rook graph + permutations of S3
cells=[('c',i,j) for i in range(3) for j in range(3)]
perms=[('p',p) for p in permutations(range(3))]
def adjR(u,v):
    if u[0]=='c' and v[0]=='c': return (u[1]==v[1])!=(u[2]==v[2])
    if u[0]=='p' and v[0]=='p': return all(a!=b for a,b in zip(u[1],v[1]))
    c,p=(u,v) if u[0]=='c' else (v,u)
    return p[1][c[1]]==c[2]
R=build(cells+perms,adjR)
# W5: K5 on a_i + Petersen on 2-subsets (adjacent iff disjoint), a_i ~ S iff i in S
A5=[('a',i) for i in range(5)]; S2=[('s',frozenset(s)) for s in combinations(range(5),2)]
def adjW(u,v):
    if u[0]=='a' and v[0]=='a': return True
    if u[0]=='s' and v[0]=='s': return not (u[1]&v[1])
    a,s=(u,v) if u[0]=='a' else (v,u)
    return a[1] in s[1]
W=build(A5+S2,adjW)
for name,M in (("R",R),("W5",W)):
    print(name,"n=",len(M),"edges=",sum(map(sum,M))//2,"inertia=",inertia(M),"reduced=",reduced(M))
