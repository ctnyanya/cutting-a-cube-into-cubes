// Checks a cutting (second program, shares no code with check_cuts.py). It does not paint cells but uses geometry only:
// 1. every cube lies inside the big cube; 2. any two cubes are separated along some axis (no overlap);
// 3. the volumes add up to n^3 (so there are no gaps);
// 4. the gcd of the sides is 1 (tested divisor by divisor, without a gcd function).
// Build: g++ -O2 -o check_cuts check_cuts.cpp    Usage: ./check_cuts n FILE.json
#include <cstdio>
#include <cstdlib>
#include <cctype>
#include <vector>
#include <array>
int main(int c,char**v){
  long n=atol(v[1]); FILE*f=fopen(v[2],"r"); if(!f){puts("cannot open file");return 1;}
  std::vector<long> a; int ch; long cur=-1;
  while((ch=fgetc(f))!=EOF){ if(isdigit(ch)) cur=(cur<0?0:cur)*10+(ch-'0'); else { if(cur>=0) a.push_back(cur); cur=-1; if(ch=='-'){puts("negative number");return 1;} } }
  if(a.size()%4){puts("wrong number of entries");return 1;}
  std::vector<std::array<long,4>> t; for(size_t i=0;i<a.size();i+=4) t.push_back({a[i],a[i+1],a[i+2],a[i+3]});
  long vol=0;
  for(auto&q:t){ if(q[0]<1||q[0]>=n){puts("bad side");return 1;} for(int k=1;k<4;k++) if(q[k]+q[0]>n){puts("outside the box");return 1;} vol+=q[0]*q[0]*q[0]; }
  for(size_t i=0;i<t.size();i++) for(size_t j=0;j<i;j++){ bool ok=false; for(int k=1;k<4;k++) if(t[i][k]+t[i][0]<=t[j][k]||t[j][k]+t[j][0]<=t[i][k]) ok=true; if(!ok){printf("cubes %zu and %zu overlap\n",j,i);return 1;} }
  if(vol!=n*n*n){printf("volume %ld is not %ld\n",vol,n*n*n);return 1;}
  for(long p=2;p<=n;p++){ bool all=true; for(auto&q:t) if(q[0]%p) all=false; if(all){printf("all sides are multiples of %ld\n",p);return 1;} }
  printf("side %2ld: %3zu cubes, OK\n",n,t.size()); return 0; }
