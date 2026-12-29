# Checks Lemma 5.2 (the inequality for one component) for all connected sets with at most SMAX cells in a half floor of k+1 columns and H rows
# that contain a cell next to the middle line.  u = distance from the middle line, 0..k; a cell (r,u) covers the outer rows r-u..r+u.
import sys
SM=int(sys.argv[1]) if len(sys.argv)>1 else 9
tot=0;tight=0
for k,H in ((k,H) for k in range(1,6) for H in range(2*k+2,13)):
    C=[(r,u) for r in range(1,H+1) for u in range(k+1)]; N={p:[q for q in C if abs(p[0]-q[0])+abs(p[1]-q[1])==1] for p in C}
    level={frozenset([p]) for p in C}
    for s in range(1,SM+1):
        for S in level:
            X=[r for r,u in S if u==0]
            if not X: continue
            tot+=1; l=min(max(1,r-u) for r,u in S); b=max(min(H,r+u) for r,u in S); v=b-l+1
            assert set().union(*(range(max(1,r-u),min(H,r+u)+1) for r,u in S))==set(range(l,b+1))
            if s<v:
                P=X+[(l+b)/2]; sp=max(P)-min(P); assert 2*s-v>=1+2*sp,(k,S); tight+=2*s-v==1+2*sp
        if s<SM: level={S|{q} for S in level for p in S for q in N[p] if q not in S}
print('ok:',tot,'sets, equality in',tight)
