// replicate the Lean `search` / `searchS` and count nodes
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; static u64 TGT; static long nodes=0;
static u64 gM(int k,u64 a,u64 b){ return k==0? a&b : k==1? a|b : k==2? a^(a&b) : b^(a&b);}
static int L;
static int det(u64*ws,int n){ for(int j=0;j<L;j++) for(int k=j+1;k<L;k++){ if(((TGT>>j)&1)==((TGT>>k)&1)) continue; int same=1; for(int q=0;q<n;q++) if(((ws[q]>>j)&1)!=((ws[q]>>k)&1)){same=0;break;} if(same) return 0;} return 1; }
static int search(int s,u64*ws,int n){
  nodes++;
  if(!det(ws,n)) return 0;
  if(s==0) return n==1 && ws[0]==TGT;
  if(n> s+2) return 0;
  // dedup values
  for(int i=0;i<n;i++){ int dup=0; for(int j=0;j<i;j++) if(ws[j]==ws[i]) dup=1; if(dup) continue;
   for(int j=0;j<n;j++){ int d2=0; for(int l=0;l<j;l++) if(ws[l]==ws[j]) d2=1; if(d2) continue;
    u64 a=ws[i],b=ws[j]; if(!(a<b)) continue;
    for(int k=0;k<4;k++){ u64 g=gM(k,a,b); if(g==0||g==a||g==b) continue;
      for(int u=0;u< s+3-n; u++){
        u64 nw[64]; int m=0; for(int q=0;q<=u;q++) nw[m++]=g;
        int ea=0,eb=0; for(int q=0;q<n;q++){ if(!ea&&ws[q]==a){ea=1;continue;} if(!eb&&ws[q]==b){eb=1;continue;} nw[m++]=ws[q]; }
        if(search(s-1,nw,m)) return 1; } } } }
  return 0;
}
int main(int argc,char**v){ int c=atoi(v[1]); int s=atoi(v[2]); int ne=(argc-3)/2;
  int R=1<<c; L=R-1;
  u64 at[8]={0}; TGT=0;
  for(int m=1;m<R;m++){ int j=m-1; for(int i=0;i<c;i++) if(m>>i&1) at[i]|=1ULL<<j;
    int f=0; for(int e=0;e<ne;e++){int a=atoi(v[3+2*e]),b=atoi(v[4+2*e]); if((m>>a&1)&&(m>>b&1)) f=1;} if(f) TGT|=1ULL<<j; }
  for(int ss=0; ss<=s; ss++){ long before=nodes; int any=0;
    // all multisets with counts in range(ss+2)
    int cnt[8]; for(int i=0;i<c;i++) cnt[i]=0;
    while(1){ int tot=0; for(int i=0;i<c;i++) tot+=cnt[i];
      u64 ws[64]; int n=0; for(int i=0;i<c;i++) for(int q=0;q<cnt[i];q++) ws[n++]=at[i];
      nodes++; if(tot<=ss+2 && search(ss,ws,n)) any=1;
      int i=0; while(i<c){ cnt[i]++; if(cnt[i]<ss+2) break; cnt[i]=0; i++; } if(i==c) break; }
    printf("s=%d found=%d nodes=%ld\n",ss,any,nodes-before); fflush(stdout); }
}
