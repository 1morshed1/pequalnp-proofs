// monotone witness finder: forward multiset search with determinism pruning on a row sample
// usage: wit S nrows row0 row1 ... -- e0 e1 ...   (rows = 8-bit masks)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; static u64 TGT; static int L; static long nodes=0;
static int mA[64],mB[64],mK[64],mU[64]; static u64 mVa[64],mVb[64],mVg[64]; static int depth0;
static u64 gM(int k,u64 a,u64 b){ return k==0? a&b : a|b;}
static int det(u64*ws,int n){ for(int j=0;j<L;j++) for(int k=j+1;k<L;k++){ if(((TGT>>j)&1)==((TGT>>k)&1)) continue; int same=1; for(int q=0;q<n;q++) if(((ws[q]>>j)&1)!=((ws[q]>>k)&1)){same=0;break;} if(same) return 0;} return 1; }
static int search(int s,u64*ws,int n){
  nodes++;
  if(s==0) return n==1 && ws[0]==TGT;
  if(n> s+1) return 0;
  if(!det(ws,n)) return 0;
  for(int i=0;i<n;i++){ int dup=0; for(int j=0;j<i;j++) if(ws[j]==ws[i]) dup=1; if(dup) continue;
   for(int j=0;j<n;j++){ int d2=0; for(int l=0;l<j;l++) if(ws[l]==ws[j]) d2=1; if(d2) continue;
    u64 a=ws[i],b=ws[j]; if(!(a<b)) continue;
    for(int k=0;k<2;k++){ u64 g=gM(k,a,b); if(g==0||g==a||g==b) continue;
      for(int u=0;u< s+1-n+1; u++){
        u64 nw[64]; int m=0; for(int q=0;q<=u;q++) nw[m++]=g;
        int ea=0,eb=0; for(int q=0;q<n;q++){ if(!ea&&ws[q]==a){ea=1;continue;} if(!eb&&ws[q]==b){eb=1;continue;} nw[m++]=ws[q]; }
        int d=depth0-s; mVa[d]=a; mVb[d]=b; mVg[d]=g; mK[d]=k; mU[d]=u;
        if(search(s-1,nw,m)) return 1; } } } }
  return 0;
}
int main(int argc,char**v){ int S=atoi(v[1]); L=atoi(v[2]); int rows[64]; for(int j=0;j<L;j++) rows[j]=atoi(v[3+j]);
  int p=3+L; p++; int ne=(argc-p)/2; int E[64][2]; for(int e=0;e<ne;e++){E[e][0]=atoi(v[p+2*e]);E[e][1]=atoi(v[p+2*e+1]);}
  u64 at[8]={0}; TGT=0;
  for(int j=0;j<L;j++){ int m=rows[j]; for(int i=0;i<8;i++) if(m>>i&1) at[i]|=1ULL<<j; int f=0; for(int e=0;e<ne;e++) if((m>>E[e][0]&1)&&(m>>E[e][1]&1)) f=1; if(f) TGT|=1ULL<<j; }
  // atoms that are relevant: all 8 (distinct values assumed)
  depth0=S;
  int cnt[8]; for(int i=0;i<8;i++) cnt[i]=1;
  // multisets: each atom count 1..; total <= S+1
  while(1){ int tot=0; for(int i=0;i<8;i++) tot+=cnt[i];
    if(tot<=S+1){ u64 ws[64]; int n=0; for(int i=0;i<8;i++) for(int q=0;q<cnt[i];q++) ws[n++]=at[i];
      if(search(S,ws,n)){ printf("FOUND"); for(int i=0;i<8;i++) printf(" %d",cnt[i]); printf("\n");
        for(int d=0;d<S;d++) printf("%d %llu %llu %llu %d\n",mK[d],(unsigned long long)mVa[d],(unsigned long long)mVb[d],(unsigned long long)mVg[d],mU[d]);
        for(int i=0;i<8;i++) printf("A %llu\n",(unsigned long long)at[i]); printf("nodes %ld\n",nodes); return 0; } }
    int i=0; while(i<8){ cnt[i]++; if(cnt[i]<=S+1-7) break; cnt[i]=1; i++; } if(i==8) break; }
  printf("NONE nodes %ld\n",nodes); return 0;
}
