# independent check: least connected 2-dominating set with a door on 6x8, by SAT-style search (CP-SAT, flow connectivity), k=2
from ortools.sat.python import cp_model
import sys
H,W,k,T=6,8,2,int(sys.argv[1])
C=[(r,c) for r in range(H) for c in range(W)]
M=cp_model.CpModel();x={p:M.NewBoolVar(str(p)) for p in C};root={p:M.NewBoolVar('r'+str(p)) for p in C}
M.Add(sum(x.values())==T);M.AddExactlyOne(root.values())
arcs=[]
nb=lambda p:[(p[0]+a,p[1]+b) for a,b in((1,0),(-1,0),(0,1),(0,-1)) if (p[0]+a,p[1]+b) in x]
# spanning arborescence via levels
lev={p:M.NewIntVar(0,T-1,'l'+str(p)) for p in C}
for p in C:
    M.AddImplication(root[p],x[p])
    if not(p[0] in(0,H-1) or p[1] in(0,W-1)):M.Add(root[p]==0)
    par=[]
    for q in nb(p):
        b=M.NewBoolVar('');par.append(b);M.AddImplication(b,x[q]);M.Add(lev[p]==lev[q]+1).OnlyEnforceIf(b)
    M.Add(sum(par)+root[p]==x[p])
    M.AddBoolOr([x[q] for q in C if abs(p[0]-q[0])+abs(p[1]-q[1])<=k])
S=cp_model.CpSolver();S.parameters.num_workers=4;S.parameters.max_time_in_seconds=100
r=S.Solve(M);print(T,S.StatusName(r),S.WallTime())
if r in(2,4):
    for i in range(H):print(''.join('.' if S.Value(x[i,j]) else '#' for j in range(W)))
