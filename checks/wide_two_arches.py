# Tests the estimates of Appendix A for two arches (Sections A.5 to A.8) on covers read from files made by wide_covers.cpp, with random trees and random witnesses.
# usage: python3 wide_two_arches.py seed runs file...   (stops at the first failure; prints how often each case occurred)
# The files may be compressed (.gz). One run = one random cover from the files with a random tree and random witnesses; the same arguments give the same runs.
# The messages of the assertions are the labels of the paper; 'M low' and 'M sum' are weaker consequences of (F8) and (F9).
import sys,random,gzip
from collections import deque,Counter
R=random.Random(int(sys.argv[1])); RUNS=int(sys.argv[2])
def dist(a,b): return abs(a[0]-b[0])+abs(a[1]-b[1])
def nb(v): x,y=v; return [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]
def tree(S):
    T={v:set() for v in S}; p={v:v for v in S}
    def f(v):
        while p[v]!=v: p[v]=p[p[v]]; v=p[v]
        return v
    for v in S:
        w=(v[0],v[1]+1)
        if w in S: T[v].add(w); T[w].add(v); p[f(v)]=f(w)
    E=[(v,(v[0]+1,v[1])) for v in S if (v[0]+1,v[1]) in S]; R.shuffle(E)
    for a,b in E:
        if f(a)!=f(b): p[f(a)]=f(b); T[a].add(b); T[b].add(a)
    return T
def path(T,a,b):
    pr={a:None}; q=deque([a])
    while q:
        u=q.popleft()
        if u==b: break
        for w in T[u]:
            if w not in pr: pr[w]=u; q.append(w)
    p=[b]
    while pr[p[-1]] is not None: p.append(pr[p[-1]])
    return p[::-1]
def comp(T,start,ok):
    s={start}; st=[start]
    while st:
        u=st.pop()
        for w in T[u]:
            if w not in s and ok(w): s.add(w); st.append(w)
    return s
def edges(T,F): return {(min(a,b),max(a,b)) for a in F for b in T[a] if b in F}
def hz(E): return sum(1 for a,b in E if a[1]==b[1])
def B(a,k): return a*(2*k+1-a)/2
st=Counter(); ce=lambda x:-(-x//1)
def upper(k,m,n,T,V,a,wL,wR,sgn):
    """upper end data; T,S in coordinates where this end is at the top. returns U,E(U),alpha,G"""
    K=2*k+1; e=m-2*K; L=K+e
    U=comp(T,wL,lambda w:w[1]<=a); EU=edges(T,U); al=len(EU)-2*a-L; assert al>=0
    s=a-k; G=None
    if s>0:
        low=[v for v in T if v[1]<=k]; c1=comp(T,wL,lambda w:w[1]<=k); c2=comp(T,wR,lambda w:w[1]<=k); assert not c1&c2 and len(c1)+len(c2)==len(low)
        def wit(c):
            cov=[]
            for v in c:
                t=k-v[1]
                if t>=0: cov+= [(v[0]-t,v),(v[0]+t,v)]
            if not cov: return None
            cov=[(max(0,min(m-1,x)),v) for x,v in cov]
            return min(cov)[1],max(cov)[1],min(cov)[0],max(cov)[0]
        W=[wit(c1),wit(c2)]
        whole=[w for w in W if w and w[2]==0 and w[3]==m-1]
        assert None not in W; G=max(w[j][1] for w in W for j in (0,1))
        assert all(v in U for v in T if v[1]<a)
        up=[v for v in U if v[1]>G]; assert len(comp(T,up[0],lambda w:w in U and w[1]>G))==len(up)
        E0=[x for x in EU if max(x[0][1],x[1][1])<=G]
        assert len(E0)>=e+3*G,('F2',len(E0),e,G)
        HU=hz([x for x in EU if x[0][1]>G]); assert HU<=K-G+al,'F3'
        Bs=e+G+max(0,-(-(s-2*k-G-2)//2)) if s>=k+G+2 else 0
        assert al>=Bs,('F5',al,Bs); st['long' if Bs else ('mid' if s>G else 'short')]+=1
    return U,EU,al,G
def run(k,m,n,S):
    K=2*k+1; e,d=m-2*K,n-2*K; L=K+e
    T=tree(S); pick=lambda c:R.choice([v for v in S if dist(v,c)<=k])
    TL,TR,BL,BR=pick((0,0)),pick((m-1,0)),pick((0,n-1)),pick((m-1,n-1))
    p1,p2=path(T,TL,TR),path(T,BL,BR)
    if set(zip(p1,p1[1:]))|set(zip(p1[1:],p1)) & set(zip(p2,p2[1:])) and (set(zip(p1,p1[1:]))|set(zip(p1[1:],p1)))&set(zip(p2,p2[1:])): return
    p=len(S)-(2*n+2*k+2*e); a=max(v[1] for v in p1); b=min(v[1] for v in p2)
    if a>=b: st['a>=b']+=1; assert p>=K,'crossing arches'; return
    st['TB']+=1; z=b-a; fl=lambda v:(v[0],n-1-v[1])
    Tf={fl(v):{fl(w) for w in T[v]} for v in T}
    U,EU,al,G1=upper(k,m,n,T,None,a,TL,TR,1); W_,EW,be,G2=upper(k,m,n,Tf,None,n-1-b,fl(BL),fl(BR),-1); W={fl(v) for v in W_}
    s,t=a-k,n-1-b-k; assert s+t+z==K+d
    Pi=path(T,TL,BL); i=max(j for j,v in enumerate(Pi) if v in U); j=min(j for j,v in enumerate(Pi) if v in W); Pi=Pi[i:j+1]
    C=comp(T,Pi[1],lambda w:w not in U and w not in W)|{Pi[0],Pi[-1]} if len(Pi)>2 else set(Pi)
    rest=S-U-W-C; D1=set();D2=set();r1=r2=None
    while rest:
        v=next(iter(rest)); c=comp(T,v,lambda w:w in rest); rest-=c
        att=[(x,w) for x in c for w in T[x] if w in U or w in W]; assert len(att)==1
        w=att[0][1]
        if w in U: assert not D1; D1=c|{w}; r1=w
        else: assert not D2; D2=c|{w}; r2=w
    h1,h2=max(0,len(D1)-1),max(0,len(D2)-1); X=len(C)-1-z; assert X>=0
    assert p==K-z+al+be+X+h1+h2,'F1'
    P=al+be+X+h1+h2
    def rowcov(F,y):
        s_=set()
        for v in F:
            q=k-abs(v[1]-y)
            if q>=0: s_|=set(range(v[0]-q,v[0]+q+1))
        return s_
    if z>K:
        st['strip']+=1; w=z-K
        NC=lambda F,y:len(rowcov(F,y))
        tot=sum(NC(C,y) for y in range(-2*k,n+2*k)); E=K*len(C)+2*k*k-tot; X0=max(v[0] for v in C)-min(v[0] for v in C)
        assert E>=k*(k+1)/2*min(1,X0/k)
        ystar=R.randint(a+k+1,b-k-1); M=[0,0]
        for side in (0,1):
            rows=range(a,a+k+1) if side==0 else range(b-k,b+1)
            caps=[(a-i,K-2*i) for i in range(1,k+1)] if side==0 else [(b+i,K-2*i) for i in range(1,k+1)]
            mm=sum(NC(C,y)-K for y in rows); assert all(NC(C,y)>=K for y in rows) and all(NC(C,y)>=c for y,c in caps)
            for D,r in ((D1,r1),(D2,r2)):
                if r: 
                    mm+=sum(len(rowcov(D,y)-rowcov({r},y)) for y in rows)   # M_1, M_2: only the k+1 rows of the paper
            M[side]=mm
            s_,G,al_=((s,G1,al),(t,G2,be))[side]
            for i_ in range(k+1):
                y=a+i_ if side==0 else b-i_
                mu=NC(C,y)-K+sum(len(rowcov(D,y)-rowcov({r},y)) for D,r in ((D1,r1),(D2,r2)) if r); assert mu>=0
                D=(D1,D2)[side]; l_=len(rowcov(D,ystar)) if D else 0
                if l_ and i_: assert mu>=min(2*i_,l_+1),'F8'
                if s_>0 and i_>G-s_: st['F9']+=1; assert mu>=e+G-al_+max(0,ce((s_+i_-2*k-1-G)/2)),'F9'
            D=(D1,D2)[side]; l_=min(2*k,len(rowcov(D,ystar))) if D else 0; Ss=k*(l_+1)-l_*l_//4 if l_ else 0; Q=K*al_+mm-e*s_
            if 2*e<=k:
                assert Q>=max(0,Ss-e*(k+1)),'claim ab'
                if l_ and e<=l_+1<=2*e: assert 4*Q>=(l_+1-e)**2
        if 2*e<=k: assert E+K*al+M[0]-e*s+K*be+M[1]-e*t>=e*k,'end of A.7'
        assert K*p>=e*w+E+K*al+K*be+M[0]+M[1],'F6'
        for side,(s_,G,x,D) in enumerate(((s,G1,al,D1),(t,G2,be,D2))):
            if s_>0: assert M[side]>=min(k+1,k+s_-G)*max(0,e+G-x),('M low',M[side],s_,G,x)
            l=len(rowcov(D,ystar)) if D else 0; xx=min(1,l/(2*k)); S1=k*(k+1)*(2*xx-xx*xx); assert M[side]>=S1-1e-9,('M sum',M[side],S1)
            lam=e/k; assert K*x+M[side]-e*s_>=(1-lam)*max(0,S1-e*(k+1))-e-1e-9,'M sum 2'
        assert X0+(len(rowcov(D1,ystar)) if D1 else 0)+(len(rowcov(D2,ystar)) if D2 else 0)>=K+e,'F7'
    else:
        st['near']+=1; u=K-z
        # Q_a, Q_b
        if 0<s<=G1 and u<k-G1+s: assert 2*(X+h1+h2)+al>=e+G1,'F10 upper'; st['F10']+=1
        if 0<t<=G2 and u<k-G2+t: assert 2*(X+h1+h2)+be>=e+G2,'F10 lower'; st['F10']+=1
        # wall row charges
        VC=len(C)-1-hz(edges(T,C))-z; PA={}
        for (s_,G,x,h,Tq,Dq,f,oth) in ((s,G1,al,h1,T,D1,lambda v:v,W|D2),(t,G2,be,h2,Tf,{fl(v) for v in D2},fl,{fl(v) for v in U|D1})):
            if s_>0 and s_>G:
                a_=s_+k; z1=R.choice([v for v in Tq if dist(v,(0,a_))<=k]); z2=R.choice([v for v in Tq if dist(v,(m-1,a_))<=k])
                if z1 in oth or z2 in oth:
                    st['*']+=1; assert u+h1+h2>=k+1,'*'
                    if u<=k: st['F12']+=1; assert e+G+1+2*(k-u)<=x+2*(X+h1+h2),'F12'
                    continue
                pp=path(Tq,z1,z2); Cq={f(v) for v in C}
                Xa=sum(1 for q,r in zip(pp,pp[1:]) if q[1]==r[1] and q in Cq and r in Cq); ha=sum(1 for q,r in zip(pp,pp[1:]) if q[1]==r[1] and q in Dq and r in Dq)
                cs=e+G+max(0,-(-(s_-k-G-1)//2)); off=max(0,z1[1]-a_)+max(0,z2[1]-a_)
                assert x+Xa+ha>=cs+off and K*cs>=e*(s_+k),('F4',x,Xa,ha,cs,off); st['F4']+=1
                E_=[(q,r) for q,r in zip(pp,pp[1:]) if q[1]==r[1] and ((q in Cq and r in Cq) or (q in Dq and r in Dq))]
                Vd=h-hz(edges(Tq,Dq)) if Dq else 0
                for q,r in E_: assert off+VC+Vd>=q[1]-a_,'F13'
                dl=P-cs; assert dl>=off+(P-x-len(E_)) and all(dl>=q[1]-a_ for q,r in E_)
                fb=(lambda v:v) if Tq is T else fl
                PA[len(PA)]=(Tq is T,{frozenset((fb(q),fb(r))) for q,r in E_ if q in Cq and r in Cq})
                # case 6: the other end is short
                s2,Go,be2=((t,G2,be) if Tq is T else (s,G1,al))
                if 0<s2<=Go and u<k-Go+s2:
                    j=Go+1-s2; zj=z-j-k
                    if all(q[1]-a_<zj for q,r in E_):
                        st['6ii*']+=1; assert e+Go<=be2+2*(P-x-be2-len(E_)),'6ii*'
                    if dl<zj: st['6ii']+=1; assert e+Go<=be2+2*(P-x-be2-len(E_))<=2*dl,'6ii'
                    else: st['6i']+=1; assert u+dl>=s2
        if len(PA)==2 and PA[0][1]&PA[1][1]: st['overlap']+=1; assert p>=k+1,'overlap'
        if s>0 and t>0: st['F11']+=1; assert P>=e-K+G1+G2,'F11'
    if 2*e<=k: st['final']+=1; assert K*p>=e*(d+k)
covers=[]
for f in sys.argv[3:]:
    for l in (gzip.open(f,'rt') if f.endswith('.gz') else open(f)):
        q=list(map(int,l.split())); covers.append((q[0],q[1],q[2],frozenset(zip(q[3::2],q[4::2]))))
c=0
while c<RUNS:
    k,m,n,S=R.choice(covers); run(k,m,n,S); c+=1
print(c,dict(st))
