import json,os,urllib.request as U

B=18500;bc=int.bit_count
T=[int(f"{i:016b}"[::-1],2)for i in range(65536)]
N=[chr(97+((i&3)*2+(i>>2&1)))+str(i//4+1)for i in range(32)]
R=lambda x:(T[x&65535]<<16)|T[x>>16]
ur=lambda x:((x&0xF0F0F0F)<<4)|((x&0x707070)<<5)
ul=lambda x:((x&0xE0E0E0E)<<3)|((x&0xF0F0F0)<<4)
dl=lambda x:((x&0xF0F0F0F0)>>4)|((x&0xE0E0E00)>>5)
dr=lambda x:((x&0xF0F0F00)>>4)|((x&0x70707070)>>3)
U2=lambda x:ur(x)|ul(x);W2=lambda x:dl(x)|dr(x)
S=[[x.bit_length()-1 for x in(ur(1<<i),ul(1<<i),dl(1<<i),dr(1<<i))]for i in range(32)]
def gc(m,k,o,v,cj,E,t=-1):
 L=[]
 while cj:
  l=cj&-cj;cj^=l;q=l.bit_length()-1;ik=k>>q&1;m2=m if ik else m^l;k2=k^l if ik else k;E|=l
  def D(q,o2,v2,p,st=0):
   f=0;op=o2|v2
   if not st:
    for d in range(4 if ik else 2):
     md=S[q][d]
     if md>=0 and op&(mb:=1<<md)and(ds:=S[md][d])>=0 and E>>ds&1:f=1;D(ds,o2&~mb,v2&~mb,p+(ds,),not ik and ds>27)
   if not f and p[1:]:b=1<<q;z=p[0]<<5|q;c=ik|st;L.append((99000*(z==t)+len(p)*10+20*st-10,m2 if c else m2|b,k2|b if c else k2,o2,v2,z,p))
  D(q,o,v,(q,));E^=l
 return L
def gq(m,k,o,v,E,t=-1,k1=0):
 L=[];am=m|k
 for q,r in((ur(am)&E,2),(ul(am)&E,3),(dl(k)&E,0),(dr(k)&E,1)):
  while q:
   l=q&-q;q^=l;d=l.bit_length()-1;s=S[d][r];b=1<<s;z=s<<5|d;c=99000*(z==t)+40000*(z==k1)+H[z]
   if k&b:m2=m;k2=k^b|l
   elif d>27:c+=60000;m2=m^b;k2=k|l
   else:c+=d>>2;m2=m^b|l;k2=k
   L.append((c,m2,k2,o,v,z,(s,d)))
 return L
D=lambda a,b,X:bc(a&X)-bc(b&X)
def ev(m,k,o,v,E,mb):
 am=m|k;op=o|v;om=bc(dl(op)&E)+bc(dr(op)&E)+bc(ur(v)&E)+bc(ul(v)&E);ua=U2(am);wo=W2(op)
 nm,nk,no,nv=bc(m),bc(k),bc(o),bc(v);mt=(nm-no)*100+(nk-nv)*150;ro=R(o)
 s=mt+(mt*32)//(nm+nk+no+nv+8)+(mb-om)*3+D(am,op,0x666600)*5-D(am,op,0x81818181)*3+D(k,v,0xFFFF00)*8-D(k,v,0x80000001)*12+(bc(m&ua)-bc(o&wo))*4
 s+=D(m,ro,0xFFFFFF0)*4+D(m,ro,0xFFFF000)*7+D(m,ro,255<<20)*12+D(m,ro,15<<24)*14
 if m&255<<20:s7=E&15<<28;s6=E&W2(s7&~U2(v))&~wo;s+=bc(m&W2(s7))*22+bc(m&W2(s6))*14
 if o&0xFF0:s0=E&15;s1=E&U2(s0&~W2(k))&~ua;s-=bc(o&U2(s0))*22+bc(o&U2(s1))*14
 return s+((o>0)*(bc(m&15)+bc(m&6))-(m>0)*(bc(ro&15)+bc(ro&6)))*6
class A(Exception):pass
tt={};K=[0]*128;H=[0]*1024;G=0;V=0;Z=0
M=lambda s,p:s+p*((s>25000)-(s<-25000))
def ab(m,k,o,v,d,a,b,y,n,r):
 global G,Z
 if n>39:return 0
 G+=1
 if V and G>=B:raise A
 am=m|k;op=o|v;E=0xFFFFFFFF^(am|op)
 cj=(am&(dl(op&dl(E))|dr(op&dr(E))))|(k&(ur(op&ur(E))|ul(op&ul(E))))
 if not cj:
  mb=bc(ur(am)&E)+bc(ul(am)&E)+bc(dl(k)&E)+bc(dr(k)&E)
  if not mb:return-30000+y
  if y>=r:return 0
  if d<=0:return ev(m,k,o,v,E,mb)
 elif y>=r:return 0
 g=(m,k,o,v,n*(n>27));q=a;tm=-1;e=tt.get(g)
 if e:
  tm=e[3]
  if y and e[0]>=d and((z:=M(e[1],-y))or 1)and(z>=b if e[2]==1 else z<=a if e[2]else 1):return z
 L=gc(m,k,o,v,cj,E,tm)if cj else gq(m,k,o,v,E,tm,K[y])
 L.sort(reverse=1)
 nd=d if(cj or not L[1:])else d-1;nn=0 if cj else n+1;w=-32000;u=-1;bp=0;pv=1
 for _,m2,k2,o2,v2,mk,p in L:
  r1,r2,r3,r4=R(o2),R(v2),R(m2),R(k2)
  z=-ab(r1,r2,r3,r4,nd,-b if pv else-a-1,-a,y+1,nn,r)
  if not pv and a<z<b:z=-ab(r1,r2,r3,r4,nd,-b,-a,y+1,nn,r)
  pv=0
  if z>w:
   w=z;u=mk;bp=p
   if z>a:
    a=z
    if a>=b:
     if not cj:
      K[y]=mk
      if d>0 and H[mk]<2e4:H[mk]+=d*d
     break
 if not y:Z=bp
 len(tt)>2e5 and tt.clear()
 tt[g]=(d,M(w,y),(w>=b)|2*(w<=q),u)
 return w
def pick(st):
 global G,V,Z,K;lg=st["legal_moves"]
 if not lg[1:]:return lg[0]
 b,t,n=st["position"].split();m,k,o,v=(sum((c==q)<<i for i,c in enumerate(b))for q in"bBwW");fl=t>"b"
 if fl:m,k,o,v=R(o),R(v),R(m),R(k)
 G=0;Z=0;K=[0]*128;nc=int(n);rc=400-st["plies"]
 for d in range(1,30):
  V=d>1
  try:
   if ab(m,k,o,v,d,-32000,32000,0,nc,rc)>25000 or not Z:break
  except A:break
 return r if Z and(r:="".join(N[31-x if fl else x]for x in Z))in lg else lg[0]
def main():
 u=os.getenv("MAKEFUN_ENV_URL").rstrip("/")
 Q=lambda p,o:json.loads(U.urlopen(U.Request(u+p,json.dumps(o).encode(),{"Content-Type":"application/json"})).read())
 while(s:=Q("/game",{}))["status"]!="done":
  tt.clear();H[:]=[0]*1024
  while s["status"]=="your_move":s=Q("/move",{"game":s["game"],"move":pick(s)})
if __name__=="__main__":main()
