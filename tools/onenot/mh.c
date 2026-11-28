// min circuit size: c vars, ops: 2 = {and,or}, 4 = {and,or,a&~b,~a&b}; target = edge function of graph on vars
// usage: mc c nops maxsize NP ID e0 e1 e2 e3 ...  (edges as pairs of var indices < c)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct {uint64_t w[4];} T;
static int C, NOPS, NW; static T tt[64]; static int op[64],A[64],B[64],used[64]; static T target, zero; static int S;
static long found=0; static int NP=1,ID=0; static long br=0;
static int eq(T x,T y){for(int q=0;q<NW;q++) if(x.w[q]!=y.w[q]) return 0; return 1;}
static T mk(int o,T x,T y){T t; for(int q=0;q<NW;q++){uint64_t a=x.w[q],b=y.w[q];
  t.w[q]= o==0? a&b : o==1? a|b : o==2? a&~b : ~a&b;} return t;}
static int done(int k){ return eq(tt[k-1],target); }
static void dfs(int k){
  int g=k-C;
  if(g==S){ if(done(k)){ int ok=1; for(int i=0;i<k-1;i++) if(!used[i]) ok=0;
     if(ok){ found++; if(found<=1){ for(int j=C;j<k;j++) printf("%d:%d(%d,%d) ",j,op[j],A[j],B[j]); printf("\n"); fflush(stdout);} } } return; }
  int dang=0; for(int i=0;i<k;i++) if(!used[i]) dang++;
  if(dang-1 > S-g) return;
  for(int x=0;x<k;x++) for(int y=x+1;y<k;y++) for(int o=0;o<NOPS;o++){
    if(g>0 && x!=k-1 && y!=k-1){ int pa=A[k-1],pb=B[k-1],po=op[k-1]; if(y<pb || (y==pb && (x<pa || (x==pa && o<=po)))) continue; }
    { int nd=dang - (!used[x]) - (!used[y]) + 1; if(nd-1 > S-g-1) continue; }
    T t=mk(o,tt[x],tt[y]); if(eq(t,zero)) continue;
    if(o==0){int bad=0; for(int q=0;q<NW;q++) if(t.w[q]&~target.w[q]) bad=1; if(bad) continue;}
    int dup=0; for(int i=0;i<k;i++) if(eq(tt[i],t)){dup=1;break;} if(dup) continue;
    if(g==S-1 && !eq(t,target)) continue;
    if(g==1){ if((br++)%NP!=ID) continue; }
    tt[k]=t; op[k]=o;A[k]=x;B[k]=y; int ux=used[x],uy=used[y]; used[x]=used[y]=1; used[k]=0;
    dfs(k+1); used[x]=ux; used[y]=uy;
    if(found) return;
  }
}
int main(int argc,char**v){
  C=atoi(v[1]); NOPS=atoi(v[2]); int MX=atoi(v[3]); NP=atoi(v[4]); ID=atoi(v[5]);
  int ne=(argc-6)/2; int R=1<<C; NW=(R+63)/64;
  memset(&zero,0,sizeof zero);
  for(int i=0;i<C;i++){ memset(&tt[i],0,sizeof(T)); for(int m=0;m<R;m++) if(m>>i&1) tt[i].w[m>>6]|=1ULL<<(m&63);}
  memset(&target,0,sizeof target);
  for(int m=0;m<R;m++){int f=0; for(int e=0;e<ne;e++){int a=atoi(v[6+2*e]),b=atoi(v[7+2*e]); if((m>>a&1)&&(m>>b&1)) f=1;} if(f) target.w[m>>6]|=1ULL<<(m&63);}
  for(S=MX;S<=MX;S++){ found=0; memset(used,0,sizeof used); dfs(C); printf("size %d: %s\n",S,found?"FOUND":"none"); fflush(stdout); if(found) break; }
}
