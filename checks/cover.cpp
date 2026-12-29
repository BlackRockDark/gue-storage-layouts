// Lists every connected set of N cells on a floor with H rows and W columns (H*W <= 64), each exactly once
// (Redelmeier's method), and counts the sets from which every cell is at distance <= k.
// usage: cover H W N k [show]      build: g++ -O2 -std=c++17 cover.cpp -o cover
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef unsigned long long u64;
int H,W,N,k,show; u64 nb[64],ball[64],full,total=0,good=0,door=0,edge=0;
void rec(u64 S,int n,u64 cov,u64 front,u64 banned){
  if(n==N){ total++; if(cov==full){ good++; if(S&edge)door++;
      if(show>0){show--;for(int r=0;r<H;r++){for(int c=0;c<W;c++)putchar(S>>(r*W+c)&1?'.':'#');putchar('\n');}putchar('\n');}} return; }
  while(front){ int v=__builtin_ctzll(front); front&=front-1; banned|=1ULL<<v;
    rec(S|1ULL<<v,n+1,cov|ball[v],front|(nb[v]&~banned),banned|front); } }
int main(int a,char**v){ H=atoi(v[1]);W=atoi(v[2]);N=atoi(v[3]);k=atoi(v[4]);show=a>5?atoi(v[5]):0;
  int Z=H*W; full=Z==64?~0ULL:(1ULL<<Z)-1;
  for(int p=0;p<Z;p++){int r=p/W,c=p%W; if(!r||!c||r==H-1||c==W-1)edge|=1ULL<<p; nb[p]=ball[p]=0;
    for(int q=0;q<Z;q++){int d=abs(r-q/W)+abs(c-q%W); if(d==1)nb[p]|=1ULL<<q; if(d<=k)ball[p]|=1ULL<<q;}}
  u64 less=0; for(int s=0;s<Z;s++){ less|=1ULL<<s; rec(1ULL<<s,1,ball[s],nb[s]&~less,less); }
  printf("%d x %d floor, k = %d, connected sets of %d cells: %llu; cover the floor: %llu; of these with a cell on the edge: %llu\n",H,W,k,N,total,good,door); }
