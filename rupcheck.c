/* Forward RUP checker (own code, no solver library).
   usage: rupcheck <formula.cnf> <proof.drup>
   Every proof line "l1 l2 ... 0" must follow from all earlier clauses by unit propagation (reverse unit propagation);
   deletion lines ("d ...") are ignored, which only makes the check stricter in time, never unsound.
   Prints VERIFIED UNSAT if the empty clause (or a top-level conflict) is reached. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int nv; static int *lits; static long nl=0, capl=0; static long *cstart; static int *clen; static long nc=0, capc=0;
static signed char *val;            /* by literal index: 1 true, -1 false, 0 unassigned */
static long **watch; static int *wn,*wcap; static int *trail; static int tn=0, qh=0;
#define LI(l) ((l)>0?2*(l):2*(-(l))+1)
static void wadd(int li,long c){ if(wn[li]==wcap[li]){ wcap[li]=wcap[li]?2*wcap[li]:4; watch[li]=realloc(watch[li],sizeof(long)*wcap[li]); } watch[li][wn[li]++]=c; }
static void assign(int l){ val[LI(l)]=1; val[LI(-l)]=-1; trail[tn++]=l; }
static int propagate(void){            /* returns 1 on conflict */
  while(qh<tn){ int l=trail[qh++]; int fl=LI(-l); long *w=watch[fl]; int n=wn[fl], j=0;
    for(int i=0;i<n;i++){ long c=w[i]; int *L=lits+cstart[c]; int len=clen[c];
      if(L[0]==-l){ L[0]=L[1]; L[1]=-l; }
      if(val[LI(L[0])]==1){ w[j++]=c; continue; }
      int found=0;
      for(int k=2;k<len;k++) if(val[LI(L[k])]!=-1){ int t=L[1]; L[1]=L[k]; L[k]=t; wadd(LI(L[1]),c); found=1; break; }
      if(found) continue;
      w[j++]=c;
      if(val[LI(L[0])]==-1){ for(i++;i<n;i++) w[j++]=w[i]; wn[fl]=j; return 1; }
      assign(L[0]);
    }
    wn[fl]=j; }
  return 0; }
static void backtrack(int to){ while(tn>to){ int l=trail[--tn]; val[LI(l)]=0; val[LI(-l)]=0; } qh=to; }
static int top_conflict=0;
static void add_clause(int *c,int len){   /* called with only top-level assignments present */
  if(top_conflict) return;
  int m=0; for(int i=0;i<len;i++){ if(val[LI(c[i])]==1) return; }           /* satisfied at top level: drop */
  int *tmp=malloc(sizeof(int)*(len+1));
  for(int i=0;i<len;i++){ if(val[LI(c[i])]==-1) continue; int dup=0; for(int k=0;k<m;k++) if(tmp[k]==c[i]) dup=1; if(!dup) tmp[m++]=c[i]; }
  if(m==0){ top_conflict=1; free(tmp); return; }
  if(m==1){ assign(tmp[0]); if(propagate()) top_conflict=1; free(tmp); return; }
  if(nl+m>capl){ capl=2*(nl+m)+1024; lits=realloc(lits,sizeof(int)*capl); }
  if(nc==capc){ capc=2*capc+1024; cstart=realloc(cstart,sizeof(long)*capc); clen=realloc(clen,sizeof(int)*capc); }
  cstart[nc]=nl; clen[nc]=m; memcpy(lits+nl,tmp,sizeof(int)*m); nl+=m; wadd(LI(tmp[0]),nc); wadd(LI(tmp[1]),nc); nc++; free(tmp); }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char buf[1<<16]; long ncl; int *c=malloc(sizeof(int)*(1<<20)); int len=0,x;
  while(fgets(buf,sizeof buf,f)){ if(buf[0]=='c') continue; if(buf[0]=='p'){ sscanf(buf,"p cnf %d %ld",&nv,&ncl); break; } }
  val=calloc(2*nv+4,1); watch=calloc(2*nv+4,sizeof(long*)); wn=calloc(2*nv+4,sizeof(int)); wcap=calloc(2*nv+4,sizeof(int)); trail=malloc(sizeof(int)*(nv+4));
  long read=0; while(fscanf(f,"%d",&x)==1){ if(x==0){ add_clause(c,len); len=0; read++; } else c[len++]=x; }
  fclose(f); printf("formula: %d variables, %ld clauses read\n",nv,read);
  if(top_conflict){ printf("VERIFIED UNSAT (conflict by unit propagation on the formula alone)\n"); return 0; }
  f=fopen(argv[2],"r"); long lemmas=0, line=0; char tok[64]; int isdel=0; len=0;
  while(fscanf(f,"%63s",tok)==1){
    if(tok[0]=='d'&&tok[1]==0){ isdel=1; continue; }
    x=atoi(tok);
    if(x>nv||x<-nv){ printf("FAILED: literal %d out of range\n",x); return 1; }
    if(x!=0){ c[len++]=x; continue; }
    line++;
    if(isdel){ isdel=0; len=0; continue; }
    /* RUP check of lemma c[0..len-1] */
    int base=tn, conf=0;
    for(int i=0;i<len&&!conf;i++){ signed char v=val[LI(c[i])]; if(v==1) conf=1; else if(v==0) assign(-c[i]); }
    if(!conf) conf=propagate();
    backtrack(base);
    if(!conf){ printf("FAILED: lemma on proof line %ld is not RUP\n",line); return 1; }
    lemmas++; add_clause(c,len); len=0;
    if(top_conflict){ printf("VERIFIED UNSAT: %ld lemmas checked, top-level conflict reached\n",lemmas); return 0; }
  }
  printf("proof ended without deriving a conflict (%ld lemmas checked)\n",lemmas); return 1; }
