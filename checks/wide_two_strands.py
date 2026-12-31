# Tests Section A.4 (each path joins an upper and a lower corner) on covers read from files made by wide_covers.cpp.
# usage: python3 wide_two_strands.py seed runs file...   (arguments as for wide_two_arches.py)
import sys,os,random,gzip
sys.argv_=sys.argv; src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'wide_two_arches.py')).read().split("def upper(")[0]; exec(src)
def run(k,m,n,S):
    K=2*k+1; e,d=m-2*K,n-2*K; L=K+e; T=tree(S); pick=lambda c:R.choice([v for v in S if dist(v,c)<=k])
    TL,TR,BL,BR=pick((0,0)),pick((m-1,0)),pick((0,n-1)),pick((m-1,n-1)); es=lambda q:{frozenset(x) for x in zip(q,q[1:])}
    ok=None
    for A,B_ in ((BL,BR),(BR,BL)):
        p1,p2=path(T,TL,A),path(T,TR,B_)
        if not es(p1)&es(p2): ok=(p1,p2)
    if not ok: return
    st['LR']+=1; p=len(S)-(2*n+2*k+2*e); H=[0]*n
    for a,b in edges(T,S):
        if a[1]==b[1]: H[a[1]]+=1
    def end(T,H,wL,wR):
        c1=comp(T,wL,lambda w:w[1]<=k)
        if wR in c1: E=edges(T,c1); assert len(E)>=L+2*k,'joined'; return None
        c2=comp(T,wR,lambda w:w[1]<=k); G=0
        for c in (c1,c2):
            q=[(x,v) for v in c if v[1]<=k for x in (max(0,v[0]-k+v[1]),min(m-1,v[0]+k-v[1]))]
            G=max(G,min(q)[1][1],max(q)[1][1])
        E=[x for x in edges(T,c1|c2) if max(x[0][1],x[1][1])<=G]; assert len(E)>=e+3*G,'F2'; return G
    fl=lambda v:(v[0],n-1-v[1]); Tf={fl(v):{fl(w) for w in T[v]} for v in T}
    G1=end(T,H,TL,TR); G2=end(Tf,H[::-1],fl(BL),fl(BR)); assert not(G1 is None and G2 is None)
    if G1 is None or G2 is None:
        st['joined']+=1; g=G2 if G1 is None else G1; h=H if G1 is None else H[::-1]; hs=sum(h[k+1:n-1-g]); assert p>=g+hs and 2*hs>=k+d-g and 2*p>=k+d; 
    else:
        st['separate']+=1; Hs=sum(H[G1+1:n-1-G2]); assert p>=Hs-K+G1+G2 and 2*(Hs-L)>=max(0,d-1-G1-G2); assert 2*p>=2*(e+G1+G2)+max(0,d-1-G1-G2)
    assert K*p>=e*(d+k)
covers=[]
for f in sys.argv[3:]:
    for l in (gzip.open(f,'rt') if f.endswith('.gz') else open(f)):
        q=list(map(int,l.split())); covers.append((q[0],q[1],q[2],frozenset(zip(q[3::2],q[4::2]))))
c=0
while c<RUNS: run(*R.choice(covers)); c+=1
print(c,dict(st))
