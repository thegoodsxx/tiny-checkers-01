import json,os,urllib.request as U

B=20000;bc=int.bit_count
T=[int(f"{i:016b}"[::-1],2)for i in range(65536)]
N=[chr(97+((i&3)*2+(i>>2&1)))+str(i//4+1)for i in range(32)]
R=lambda x:(T[x&65535]<<16)|T[x>>16]
ur=lambda x:((x&0xF0F0F0F)<<4)|((x&0x707070)<<5)
ul=lambda x:((x&0xE0E0E0E)<<3)|((x&0xF0F0F0)<<4)
dl=lambda x:((x&0xF0F0F0F0)>>4)|((x&0xE0E0E00)>>5)
dr=lambda x:((x&0xF0F0F00)>>4)|((x&0x70707070)>>3)
S=[[x.bit_length()-1 for x in(ur(1<<i),ul(1<<i),dl(1<<i),dr(1<<i))]for i in range(32)]
MW=((0xFFFFFF0,4),(0xFFFF000,7),(0xFF00000,12),(0xF000000,14))

def gc(m,k,o,v,cj,E,t=-1):
 L=[]
 while cj:
  l=cj&-cj;cj^=l;q=l.bit_length()-1;ik=(k>>q)&1;m2=m if ik else m^l;k2=k^l if ik else k;E|=l
  def D(q,o2,v2,p,st=0):
   f=0;op=o2|v2
   if not st:
    for d in((0,1,2,3)if ik else(0,1)):
     md=S[q][d]
     if md>=0 and(op&(1<<md)):
      ds=S[md][d]
      if ds>=0 and(E&(1<<ds)):f=1;mb=1<<md;D(ds,o2&~mb,v2&~mb,p+(ds,),not ik and ds>27)
   if not f and p[1:]:b=1<<q;z=(p[0]<<5)|q;c=ik or st;L.append((((z==t)<<10)+len(p)*10+(10 if st else-10),m2 if c else m2|b,k2|b if c else k2,o2,v2,z,p))
  D(q,o,v,(q,));E^=l
 return L

def gq(m,k,o,v,E,t=-1):
 L=[];am=m|k
 for q,r in((ur(am)&E,2),(ul(am)&E,3),(dl(k)&E,0),(dr(k)&E,1)):
  while q:
   l=q&-q;q^=l;d=l.bit_length()-1;s=S[d][r];b=1<<s;z=(s<<5)|d;c=(z==t)<<10
   if k&b:L.append((c,m,k^b|l,o,v,z,(s,d)))
   else:L.append((c+(50 if d>27 else d>>2),m^b if d>27 else m^b|l,k|l if d>27 else k,o,v,z,(s,d)))
 return L

D=lambda a,b,X:bc(a&X)-bc(b&X)
def ev(m,k,o,v,E,mb):
 am=m|k;op=o|v;om=bc(dl(op)&E)+bc(dr(op)&E)+bc(ur(v)&E)+bc(ul(v)&E)
 nm,nk,no,nv=bc(m),bc(k),bc(o),bc(v);mt=(nm-no)*100+(nk-nv)*150;ro=R(o)
 s=mt+(mt*32)//(nm+nk+no+nv+8)+(mb-om)*3+D(am,op,0x666600)*5-D(am,op,0x81818181)*3+D(k,v,0xFFFF00)*8-D(k,v,0x80000001)*12
 for X,w in MW:s+=D(m,ro,X)*w
 return s+((bc(m&15)+bc(m&6))*6 if o else 0)-((bc(ro&15)+bc(ro&6))*6 if m else 0)

class A(Exception):pass
tt={};nodes=0;sok=0;Z=0
M=lambda s,p:s+(p if s>25000 else-p if s<-25000 else 0)

def ab(m,k,o,v,d,a,b,y,n,r):
 global nodes,Z
 if n>39:return 0
 nodes+=1
 if sok and nodes>=B:raise A
 am=m|k;op=o|v;E=0xFFFFFFFF^(am|op)
 cj=(am&dl(op&dl(E)))|(am&dr(op&dr(E)))|(k&ur(op&ur(E)))|(k&ul(op&ul(E)))
 if not cj:
  mb=bc(ur(am)&E)+bc(ul(am)&E)+bc(dl(k)&E)+bc(dr(k)&E)
  if not mb:return-30000+y
  if y>=r:return 0
  if d<=0:return ev(m,k,o,v,E,mb)
 elif y>=r:return 0
 g=(m,k,o,v,n>27 and n);q=a;tm=-1;e=tt.get(g)
 if e:
  ed,es,ef,tm=e
  if y and ed>=d:
   z=M(es,-y)
   if(z>=b if ef==1 else z<=a if ef else 1):return z
 L=gc(m,k,o,v,cj,E,tm)if cj else gq(m,k,o,v,E,tm)
 if L[1:]:L.sort(reverse=True)
 nd=d if(cj or not L[1:])else d-1;nn=0 if cj else n+1;w=-32000;u=-1;bp=0
 for _,m2,k2,o2,v2,mk,p in L:
  z=-ab(R(o2),R(v2),R(m2),R(k2),nd,-b,-a,y+1,nn,r)
  if z>w:
   w=z;u=mk;bp=p
   if z>a:
    a=z
    if a>=b:break
 if not y:Z=bp
 len(tt)>180000 and tt.clear()
 tt[g]=(d,M(w,y),1 if w>=b else 2 if w<=q else 0,u)
 return w

def parse(s):
 b,t,n=s.split();m,k,o,v=[sum((c==q)<<i for i,c in enumerate(b))for q in"bBwW"]
 return(m,k,o,v,0,int(n))if t=="b"else(R(o),R(v),R(m),R(k),1,int(n))

fmt=lambda p,fl:"".join(N[31-x if fl else x]for x in p)

def pick(st):
 global nodes,sok,Z
 lg=st["legal_moves"]
 if not lg[1:]:return lg[0]
 m,k,o,v,fl,nc=parse(st["position"]);rc=st.get("max_plies",400)-st.get("plies",0)
 nodes=0;Z=0
 for d in range(1,30):
  sok=d>1
  try:
   if ab(m,k,o,v,d,-32000,32000,0,nc,rc)>25000 or not Z:break
  except A:break
 r=fmt(Z,fl)if Z else lg[0];return r if r in lg else lg[0]

def main():
 u=os.environ["MAKEFUN_ENV_URL"].rstrip("/")
 Q=lambda p,o:json.loads(U.urlopen(U.Request(u+p,json.dumps(o).encode(),{"Content-Type":"application/json"}),timeout=120).read())
 while(s:=Q("/game",{}))["status"]!="done":
  tt.clear()
  while s["status"]=="your_move":s=Q("/move",{"game":s["game"],"move":pick(s)})

if __name__=="__main__":main()
