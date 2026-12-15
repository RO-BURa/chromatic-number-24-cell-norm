/* DRUP proof -> clause-level certificate with unit-propagation hints (LRAT-like), trimmed to the lemmas actually needed.
   usage: rup2hints <formula.cnf> <proof.drup> <out.txt>
   Output lines:
     o <k>                         original clause number k (1-based position in the CNF file) is used
     l <n> <lit>*n <m> <hint>*m    derived clause with n literals; hints are 0-based positions among the output lines
   The last line is the empty clause.  Checking a line: assume the negation of the clause, then go through the hints in order;
   each hint clause must have at most one distinct literal not yet falsified: none -> conflict (done), one -> it becomes true. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int nv; static int *lits; static long nl=0,capl=0; static long *cstart; static int *clen; static long nc=0,capc=0, norig=0;
static signed char *val; static long **watch; static int *wn,*wcap; static int *trail; static int tn=0,qh=0;
static long *reason; static char *istop; static long *unitid; static char *seen;
static long **hints; static int *hn;         /* per clause id (lemmas only) */
static int done=0; static long final_id=-1;
#define LI(l) ((l)>0?2*(l):2*(-(l))+1)
#define VAR(l) ((l)>0?(l):-(l))
static void wadd(int li,long c){ if(wn[li]==wcap[li]){ wcap[li]=wcap[li]?2*wcap[li]:4; watch[li]=realloc(watch[li],sizeof(long)*wcap[li]); } watch[li][wn[li]++]=c; }
static long new_clause(int *c,int len){
  if(nl+len+1>capl){ capl=2*(nl+len)+1024; lits=realloc(lits,sizeof(int)*capl); }
  if(nc==capc){ capc=2*capc+1024; cstart=realloc(cstart,sizeof(long)*capc); clen=realloc(clen,sizeof(int)*capc); hints=realloc(hints,sizeof(long*)*capc); hn=realloc(hn,sizeof(int)*capc); }
  cstart[nc]=nl; clen[nc]=len; memcpy(lits+nl,c,sizeof(int)*len); nl+=len; hints[nc]=NULL; hn[nc]=0; return nc++; }
static void set_hints(long id,long *h,int n){ hints[id]=malloc(sizeof(long)*(n>0?n:1)); memcpy(hints[id],h,sizeof(long)*n); hn[id]=n; }
static void assign(int l,long r,int top){ val[LI(l)]=1; val[LI(-l)]=-1; trail[tn++]=l; reason[VAR(l)]=r; istop[VAR(l)]=top; }
/* generic propagation; returns id of a conflicting clause or -1 */
static long propagate(void){
  while(qh<tn){ int l=trail[qh++]; int fl=LI(-l); long *w=watch[fl]; int n=wn[fl], j=0;
    for(int i=0;i<n;i++){ long c=w[i]; int *L=lits+cstart[c]; int len=clen[c];
      if(L[0]==-l){ L[0]=L[1]; L[1]=-l; }
      if(val[LI(L[0])]==1){ w[j++]=c; continue; }
      int found=0;
      for(int k=2;k<len;k++) if(val[LI(L[k])]!=-1){ int t=L[1]; L[1]=L[k]; L[k]=t; wadd(LI(L[1]),c); found=1; break; }
      if(found) continue;
      w[j++]=c;
      if(val[LI(L[0])]==-1){ for(i++;i<n;i++) w[j++]=w[i]; wn[fl]=j; return c; }
      assign(L[0],c,0);
    }
    wn[fl]=j; }
  return -1; }
static long hb[1<<22]; 
/* make the literal l (implied at top level by clause c, all of whose other literals are false at top level) a unit lemma */
static void finish(long c){ /* clause c is false at top level: derive the empty clause */
  int n=0; int *L=lits+cstart[c]; for(int k=0;k<clen[c];k++) hb[n++]=unitid[VAR(L[k])]; hb[n++]=c;
  int e=0; long id=new_clause(&e,0); set_hints(id,hb,n); final_id=id; done=1; }
static void top_fix(int from){   /* turn literals trail[from..] (just propagated at top level, with reasons) into unit lemmas, in order */
  for(int i=from;i<tn;i++){ int l=trail[i]; int v=VAR(l); long r=reason[v];
    if(clen[r]==1){ unitid[v]=r; istop[v]=1; continue; }
    int n=0; int *L=lits+cstart[r]; for(int k=0;k<clen[r];k++) if(L[k]!=l) hb[n++]=unitid[VAR(L[k])]; hb[n++]=r;
    long id=new_clause(&l,1); set_hints(id,hb,n); unitid[v]=id; istop[v]=1; } }
static void top_propagate(void){
  int f0=tn; long c=propagate(); top_fix(f0); if(c>=0) finish(c); }
static void attach(long id){ /* called at top level, with everything propagated */
  int *L=lits+cstart[id]; int len=clen[id]; int nf=0;
  for(int k=0;k<len;k++) if(val[LI(L[k])]!=-1){ int t=L[nf]; L[nf]=L[k]; L[k]=t; nf++; }
  /* put a true literal first if any */
  for(int k=0;k<nf;k++) if(val[LI(L[k])]==1){ int t=L[0]; L[0]=L[k]; L[k]=t; break; }
  if(nf==0){ finish(id); return; }
  if(len>=2){ wadd(LI(L[0]),id); wadd(LI(L[1]),id); }
  if(nf==1 && val[LI(L[0])]==0){ int f0=tn; assign(L[0],id,1); top_fix(f0); top_propagate(); } }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char buf[1<<16]; long ncl; static int c[1<<20]; int len=0,x;
  while(fgets(buf,sizeof buf,f)){ if(buf[0]=='c') continue; if(buf[0]=='p'){ sscanf(buf,"p cnf %d %ld",&nv,&ncl); break; } }
  val=calloc(2*nv+4,1); watch=calloc(2*nv+4,sizeof(long*)); wn=calloc(2*nv+4,sizeof(int)); wcap=calloc(2*nv+4,sizeof(int)); trail=malloc(sizeof(int)*(nv+4));
  reason=malloc(sizeof(long)*(nv+2)); istop=calloc(nv+2,1); unitid=malloc(sizeof(long)*(nv+2)); seen=calloc(nv+2,1);
  while(fscanf(f,"%d",&x)==1){ if(x==0){ new_clause(c,len); len=0; } else c[len++]=x; }
  fclose(f); norig=nc;
  for(long id=0;id<norig && !done;id++) attach(id);
  f=fopen(argv[2],"r"); char tok[64]; int isdel=0; len=0; long lemmas=0;
  while(!done && fscanf(f,"%63s",tok)==1){
    if(tok[0]=='d'&&tok[1]==0){ isdel=1; continue; }
    x=atoi(tok); if(x!=0){ c[len++]=x; continue; }
    if(isdel){ isdel=0; len=0; continue; }
    /* check lemma c[0..len-1] */
    int n=0; int base=tn; long confl=-1; int triv=0;
    for(int i=0;i<len;i++) if(val[LI(c[i])]==1 && istop[VAR(c[i])]){ hb[0]=unitid[VAR(c[i])]; n=1; triv=1; break; }
    if(!triv){
      for(int i=0;i<len;i++){ if(val[LI(c[i])]==0) assign(-c[i],-1,0); else if(val[LI(c[i])]==1){ fprintf(stderr,"tautological lemma\n"); return 1; } }
      confl=propagate();
      if(confl<0){ fprintf(stderr,"lemma %ld is not RUP\n",lemmas+1); return 1; }
      /* conflict analysis */
      static long loc[1<<22]; int ln=0; static int marked[1<<22]; int mn=0;
      { int *L=lits+cstart[confl]; for(int k=0;k<clen[confl];k++){ int v=VAR(L[k]); if(!seen[v]){seen[v]=1; marked[mn++]=v;} } }
      for(int i=tn-1;i>=base;i--){ int v=VAR(trail[i]); if(!seen[v]) continue; long r=reason[v]; if(r<0) continue;
        loc[ln++]=r; int *L=lits+cstart[r]; for(int k=0;k<clen[r];k++){ int u=VAR(L[k]); if(!seen[u]){seen[u]=1; marked[mn++]=u;} } }
      for(int i=0;i<mn;i++){ int v=marked[i]; if(istop[v]) hb[n++]=unitid[v]; }
      for(int i=ln-1;i>=0;i--) hb[n++]=loc[i];
      hb[n++]=confl;
      for(int i=0;i<mn;i++) seen[marked[i]]=0;
      while(tn>base){ int l=trail[--tn]; val[LI(l)]=0; val[LI(-l)]=0; } qh=base;
    }
    long id=new_clause(c,len); set_hints(id,hb,n); lemmas++; 
    if(len==0){ final_id=id; done=1; break; }
    attach(id); len=0;
  }
  if(!done){ fprintf(stderr,"no empty clause derived\n"); return 1; }
  /* trim */
  char *need=calloc(nc,1); need[final_id]=1;
  for(long id=nc-1;id>=0;id--) if(need[id]) for(int i=0;i<hn[id];i++) need[hints[id][i]]=1;
  long *newid=malloc(sizeof(long)*nc); long k=0, no=0, nlm=0, nh=0;
  FILE*o=fopen(argv[3],"w");
  for(long id=0;id<nc;id++) if(need[id]){ newid[id]=k++;
    if(id<norig){ fprintf(o,"o %ld\n",id+1); no++; }
    else { fprintf(o,"l %d",clen[id]); for(int i=0;i<clen[id];i++) fprintf(o," %d",lits[cstart[id]+i]); fprintf(o," %d",hn[id]); for(int i=0;i<hn[id];i++) fprintf(o," %ld",newid[hints[id][i]]); fprintf(o,"\n"); nlm++; nh+=hn[id]; } }
  fclose(o);
  printf("lemmas read %ld, clauses in db %ld; certificate: %ld original clauses, %ld derived clauses, %ld hints\n",lemmas,nc,no,nlm,nh);
  return 0; }
