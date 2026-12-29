// min connected S with a cell on the edge in W x H grid, every cell within L1 distance k of S. usage: dp k W Hmax ; build: g++ -O2 -std=c++17 dp.cpp -o dp
#include <bits/stdc++.h>
#include <ext/pb_ds/assoc_container.hpp>
using namespace std; typedef unsigned long long u64;
int k,W,HM;
// labels are upper bounds for the distance to S; 'satisfied' means that a neighbour with a smaller label (or in S) was found
// cell codes: 0..k-1 => label l=code+1 satisfied ; k..2k-1 => label l unsatisfied ; 2k+c => S in component c (0..)
inline int get(u64 s,int j){return (s>>(4*j))&15;}
inline u64 st(u64 s,int j,int v){return (s&~(15ULL<<(4*j)))|((u64)v<<(4*j));}
struct H{size_t operator()(u64 x)const{x^=x>>31;x*=0x9E3779B97F4A7C15ULL;x^=x>>29;return x;}};
typedef __gnu_pbds::gp_hash_table<u64,unsigned char,H> M;
const u64 EDGE=1ULL<<62; // S has a cell on the edge (the door)
const u64 FIN=1ULL<<63; // finished flag (needs W<=15)
int lab(int c){return c>=2*k?0:(c>=k?c-k+1:c+1);}
u64 norm(u64 s){int mp[16];memset(mp,-1,sizeof mp);int n=0;u64 r=s;for(int j=0;j<W;j++){int c=get(s,j);if(c>=2*k){int q=c-2*k;if(mp[q]<0)mp[q]=n++;r=st(r,j,2*k+mp[q]);}}return r;}
int main(int a,char**v){k=atoi(v[1]);W=atoi(v[2]);HM=atoi(v[3]);
 M cur;cur[~0ULL>>1]=0; bool first=true;
 for(int i=0;i<HM;i++){
  size_t mx=0;
  for(int j=0;j<W;j++){M nx;
   auto put=[&](u64 s,int c){auto it=nx.find(s);if(it==nx.end())nx[s]=c;else if(it->second>c)it->second=c;};
   for(auto&p:cur){u64 s=p.first;int c=p.second;bool fin=s&FIN;
    int up=(i==0)?-1:get(s,j);int le=j?get(s,j-1):-1;
    int lu=up<0?99:lab(up),ll=le<0?99:lab(le);bool uu=up>=0&&up<2*k&&up>=k,ul=le>=0&&le<2*k&&le>=k;
    if(i==0&&j==0)s=0;
    // option S
    if(!fin){u64 t=s;int q;bool sup=lu==0,sle=ll==0;
      if(sup&&sle){q=le;if(up!=le)for(int x=0;x<W;x++)if((i>0||x<j)&&get(t,x)==up)t=st(t,x,le);}
      else if(sup)q=up;else if(sle)q=le;else{int m=2*k;for(int x=0;x<W;x++)if((i>0||x<j)&&get(t,x)>=m)m=get(t,x)+1;q=m;}
      if(q<=15){
      if(ul)t=st(t,j-1,le-k);
      t=st(t,j,q); if(i==0||j==0||j==W-1)t|=EDGE;
      // up unsat is fixed by this cell
      if(i==0){for(int x=j+1;x<W;x++)t=st(t,x,0);}
      put(norm(t),c+1);} else {fprintf(stderr,"overflow\n");exit(1);}}
    // option label l
    // dropping up
    {bool ok=true;bool f2=fin;
     if(lu==0){bool oth=false,any=false;for(int x=0;x<W;x++)if(x!=j&&get(s,x)>=2*k){any=true;if(get(s,x)==up)oth=true;}
       if(!oth){if(any)ok=false;else f2=true;}}
     if(ok)for(int l=1;l<=k;l++){
       if(uu&&!(l<lu))continue; // up needs neighbour with smaller label
       bool sat=lu<l||ll<l; 
       // true-distance consistency: labels differ by at most one -> use Lipschitz pruning
       if(lu!=99&&abs(lu-l)>1)continue; if(ll!=99&&abs(ll-l)>1)continue;
       if(!sat&&i==HM)continue;
       u64 t=s;if(ul&&l<ll)t=st(t,j-1,le-k);
       t=st(t,j,sat?l-1:l-1+k);if(i==0)for(int x=j+1;x<W;x++)t=st(t,x,0);
       t=f2?(t|FIN):t&~FIN; put(norm(t),c);}
    }}
   cur.swap(nx);mx=max(mx,cur.size());}
  // answers
  int best=255,mn=200;for(auto&p:cur){u64 s=p.first;if(!(s&FIN))mn=min(mn,(int)p.second);bool ok=true;set<int>cs;for(int x=0;x<W;x++){int c=get(s,x);if(c>=k&&c<2*k)ok=false;if(c>=2*k)cs.insert(c);}
    if((s&FIN)?!cs.empty():cs.size()!=1)ok=false; if(!(s&EDGE)&&cs.empty())ok=false; /* cells in the last row are on the edge */ if(ok)best=min(best,(int)p.second);}
  printf("%d %d %d %d\n",k,W,i+1,best);fflush(stdout);
  // Pruning. Let mn be the least cost of an unfinished state after this row (every component of S so far has a cell in this row,
  // and all open distance conditions are in this row). A state of cost c >= mn+W can be dropped: any completion of it has a next
  // row. Take instead a state of cost mn, make the whole next row aisle (W cells; this joins all components, meets the open
  // conditions and reaches the edge), and complete below as before. The cost is not larger and every cell stays covered.
  // Answers for a floor that ends with this row are printed before states are dropped.
  if(1){M n2;for(auto&p:cur)if(p.second<mn+W)n2[p.first]=p.second;cur.swap(n2);}
  fprintf(stderr,"row %d states %zu\n",i+1,mx);
 }}
