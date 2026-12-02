import*as F from'node:fs';import{join}from'node:path';
let EV=process.env,I=EV.MAKEFUN_INPUT_DIR,O=EV.MAKEFUN_OUTPUT_DIR,wk=0,WK=0,GC=21e5;
let{abs:ab,min:mn,max:mx,exp:ex,log:lg}=Math,cp=v=>v>15?15:v<-15?-15:v,A8=Int8Array,A32=Int32Array,F6=Float64Array,U8=Uint8Array;
let P=t=>{let L=t.trim().split('\n'),[w,h]=L[0].split(' ').map(Number),c=s=>s=='0'?[]:s.split(' ').map(Number);return{w,h,r:L.slice(1,1+h).map(c),c:L.slice(1+h,1+h+w).map(c)}};
let mkS=p=>{
let W=p.w,H=p.h,N=W*H,v=new A8(N).fill(-1),t=[],Z=[],rw=[],cl=[],i,j,k,u,y,x,c,bs,li,tt,vv,tr,s2,ln,r;
let mr=new F6(N),mc=new F6(N),be=new F6(N),lo=new F6(mx(W,H)),gg=null,th=4.5;
let q=[],qh=0,iq,un=N,ca=new Map(),so=null,rt=0,vi=0,st=0,ini=0,sd=1234567,gs=null,gc=1e9,cm=1,bc=-1,cf=-1,cs=new Set(),bl=new Set();
let RD=()=>(sd=sd*48271%2**31)/2**31;
let mkL=(cu,L,x,i,g,h)=>{let s=1;for(c of cu)s+=c+1;let a=new A32(s).fill(-1),b=new A32(s).fill(-1),e=new U8(s),of=0;
for(c of cu){for(r=0;r<=c;r++){let u=of+r;!r?a[u]=of:r==c&&(a[u]=of+c+1);r<c&&(b[u]=of+r+1)}of+=c+1}
a[of]=of;e[of]=1;cu.length&&(e[of-1]=1);
return{l:L,x,i,s,a,b,e,u:L,n:1e4,k:0,f:new A8(L).fill(-1),p:new F6(L),m:new F6(L),d:new F6(L),F:new F6((L+1)*s),B:new F6((L+1)*s),w:new F6(L),z:new F6(L),g,h,o:0}};
let cu=p.r.concat(p.c);
for(i=0;i<H+W;i++){x=[];for(j=0;j<(i<H?W:H);j++)x.push(i<H?i*W+j:j*W+i-H);ln=mkL(cu[i],i<H?W:H,x,i,i<H?mc:mr,i<H?mr:mc);(i<H?rw:cl).push(ln);Z.push(ln)}
iq=new U8(Z.length);
let A=(c,n)=>{u=v[c];if(u==n)return 1;if(u>=0)return 0;v[c]=n;t.push(c);un--;y=c/W|0;x=c%W;rw[y].u--;cl[x].u--;iq[y]||(iq[y]=1,q.push(y));iq[H+x]||(iq[H+x]=1,q.push(H+x));return 1};
let U=tt=>{while(t.length>tt){u=t.pop();v[u]=-1;un++;rw[u/W|0].u++;cl[u%W].u++}q.length=0;qh=0;iq.fill(0)};
let D=(ln,md)=>{md&&(wk+=6);let{l,s,a,b,e,x,F,B,w,z,p,m,d}=ln,I9=1e9;
F.fill(md?I9:0);F[0]=!md;
for(i=0,bs=0;i<l;i++,bs+=s){let nb=bs+s,zi=z[i],wi=w[i];
for(u=0;u<s;u++){let fv=F[bs+u];if(md?fv>=I9:!fv)continue;let aa=a[u],bb=b[u];
aa>=0&&(F[nb+aa]=md?mn(F[nb+aa],fv+zi):F[nb+aa]+fv*zi);bb>=0&&(F[nb+bb]=md?mn(F[nb+bb],fv+wi):F[nb+bb]+fv*wi)}}
B.fill(md?I9:0);for(u=0;u<s;u++)e[u]&&(B[l*s+u]=!md);
for(i=l;i--;){let bs=i*s,nb=bs+s,zi=z[i],wi=w[i];
for(u=0;u<s;u++){let aa=a[u],bb=b[u];B[bs+u]=md?mn(aa>=0?zi+B[nb+aa]:I9,bb>=0?wi+B[nb+bb]:I9):(aa>=0?zi*B[nb+aa]:0)+(bb>=0?wi*B[nb+bb]:0)}}
if(md){let co=I9;for(u=0;u<s;u++)e[u]&&(co=mn(co,F[l*s+u]));ln.k=co;
for(i=0;i<l;i++){c=x[i];let bs=i*s,nb=bs+s,c0=I9,c1=I9;
for(u=0;u<s;u++){let fv=F[bs+u];if(fv>=I9)continue;let aa=a[u],bb=b[u];aa>=0&&(c0=mn(c0,fv+z[i]+B[nb+aa]));bb>=0&&(c1=mn(c1,fv+w[i]+B[nb+bb]))}
let qq=gg[c];d[i]=v[c]>=0?I9:mn((qq?c0:c1)-1,(qq?c1:c0)+1)-co}
return co}
let to=0;for(u=0;u<s;u++)e[u]&&(to+=F[l*s+u]);ln.o=to;ln.n=mn(to,1e4);
for(i=0;i<l;i++){let bs=i*s,nb=bs+s,f=0,ee=0;for(u=0;u<s;u++){let fv=F[bs+u];if(!fv)continue;let aa=a[u],bb=b[u];bb>=0&&(f+=fv*w[i]*B[nb+bb]);aa>=0&&(ee+=fv*z[i]*B[nb+aa])}p[i]=f;m[i]=ee}};
let S=ln=>{let{l,x,w,z,p,m}=ln,k2=ln.i+'|';for(i=l;i--;)k2+=v[x[i]]+1;let ht=ca.get(k2);if(ht){wk++;ln.f=ht.f;ln.n=ht.c;return ht.b}
wk+=10;for(i=l;i--;){u=v[x[i]];w[i]=u!=0;z[i]=u!=1}D(ln,0);
let bd=ln.o?0:1,f=new A8(l).fill(-1);
if(!bd)for(i=l;i--;){if(v[x[i]]>=0)continue;f[i]=!p[i]&&m[i]>0?0:!m[i]&&p[i]>0?1:-1;!p[i]&&!m[i]&&(bd=1)}
ln.f=f;ca.size>4e5&&ca.clear();ca.set(k2,{f,c:ln.n,b:bd});return bd};
let PR=()=>{while(qh<q.length){li=q[qh++];iq[li]=0;ln=Z[li];if(S(ln)){cf=li;cs.add(li);return 0}
let{l,f,x}=ln;for(i=0;i<l;i++)if(f[i]>=0&&!A(x[i],f[i])){cf=li;cs.add(li);return 0}}
q.length=0;qh=0;return 1};
let BP=(it,da,re)=>{for(k=0;k<it;k++){if(wk>WK)return;let dl=0;
for(ln of Z){if(!ln.u)continue;wk+=6;let{l,x,w,z,p,m,g,h}=ln;
for(i=0;i<l;i++){c=x[i];u=v[c];lo[i]=g[c]+re*be[c];let pp=u==1?1:u==0?0:1/(1+ex(-lo[i]));w[i]=pp;z[i]=1-pp}
D(ln,0);
for(i=0;i<l;i++){c=x[i];if(v[c]>=0)continue;let nv=cp(h[c]*(1-da)+(cp(lg(p[i]/m[i]))-lo[i])*da);dl=mx(dl,ab(nv-h[c]));h[c]=nv}}
for(i=0;i<N;i++)be[i]=v[i]>=0?v[i]?30:-30:mr[i]+mc[i];
if(k>30&&dl<.005)break}};
let SW=(ln,g)=>{gg=g;let{l,x,w,z}=ln;for(i=l;i--;){c=x[i];u=v[c];let qq=g[c];z[i]=u==1?1e9:qq;w[i]=u==0?1e9:1-qq}};
let PH=c=>gs?gs[c]:be[c]>=0?1:0;
let LS=(steps,fr)=>{let g=new A8(N);for(i=N;i--;)g[i]=v[i]>=0?v[i]:gs&&!fr?gs[i]:be[i]>=0?1:0;
let UP=ln=>{SW(ln,g);return D(ln,1)},tot=0;for(ln of Z)tot+=UP(ln);
let best=tot,bG=g.slice(),li2=0,stall=0;
let flip=c=>{y=c/W|0;x=c%W;g[c]=1-g[c];tot-=rw[y].k+cl[x].k;tot+=UP(rw[y])+UP(cl[x])};
for(s2=0;s2<steps;s2++){wk+=6;if(wk>WK||s2-li2>12e2||!tot)break;
let bD=1e9,bC=-1;
for(ln of Z){if(!ln.k)continue;for(i=0;i<ln.l;i++){c=ln.x[i];if(v[c]>=0)continue;let d=ln.d[i]+(ln.i<H?cl[c%W].d[c/W|0]:rw[c/W|0].d[c%W]);if(d<bD){bD=d;bC=c}}}
if(bC<0)break;
if(bD<0){flip(bC);stall=0}else{stall++;c=-1;let bad=Z.filter(l2=>l2.k>0);
for(tr=0;tr<24&&c<0;tr++){ln=bad[RD()*bad.length|0];let cc2=ln.x.filter(cc=>v[cc]<0);if(!cc2.length)continue;let cc=cc2[RD()*cc2.length|0];if(rw[cc/W|0].d[cc%W]+cl[cc%W].d[cc/W|0]<=1)c=cc}
if(c<0){ln=bad[RD()*bad.length|0];let cc2=ln.x.filter(cc=>v[cc]<0);c=cc2[RD()*cc2.length|0]}
flip(c);
if(stall>500){g.set(bG);for(i=N;i--;)v[i]<0&&RD()<(ab(be[i])<2?.06:.015)&&(g[i]=1-g[i]);tot=0;for(ln of Z)tot+=UP(ln);stall=0}}
if(tot<best){best=tot;bG=g.slice();li2=s2}}
if(best<gc){gc=best;gs=bG;for(ln of Z){SW(ln,gs);D(ln,1)}}
if(!gc){so=gs.slice();return 1}return 0};
let UL=()=>{let u=[];for(i=0;i<N;i++)v[i]<0&&u.push(i);return u};
let PR2=Pp=>{let u=UL();wk+=(u.length/40)|0;let cs2=new Set(),add=c=>v[c]<0&&cs2.add(c);
if(Pp>=u.length)cs2=new Set(u);else{let by=u.sort((a,b)=>ab(be[a])-ab(be[b]));
for(i=0;i<mn(16,by.length);i++)add(by[by.length-1-i]);
let ls2=Z.filter(l2=>l2.u>0).sort((a,b)=>a.n-b.n);
for(li=0;li<mn(6,ls2.length);li++)for(i=0;i<ls2[li].l&&cs2.size<Pp;i++)add(ls2[li].x[i]);
for(i=0;i<mn(12,by.length)&&cs2.size<Pp;i++)add(by[i])}
let bs=-1;bc=-1;
for(c of cs2){if(wk>WK)return 0;let r=[];
for(vv=0;vv<2;vv++){tt=t.length;let ok=A(c,vv)&&PR();r.push(ok?0:1,t.length-tt);U(tt)}
if(r[0]&&r[2])return -1;
if(r[0]||r[2]){if(!A(c,r[0]?1:0)||!PR())return -1;return 1}
let sc=mn(r[1],r[3])*1000+mx(r[1],r[3]);sc>bs&&(bs=sc,bc=c)}
return 0};
let AP=o=>{for(i=0;i<o.length;i+=2)if(!A(o[i],o[i+1]))return 0;return 1};
let X=(nb,bb)=>{let nodes=0,TA=mx(140,N*.3|0);s2=[];cs.clear();
while(1){if(wk>WK||nodes>nb){U(rt);return 2}
let conf=0;
if(!PR())conf=1;
else if(!un){so=v.slice();return 1}
else{nodes++;bb?un>TA&&BP(22,.5,.06):nodes%25==0&&BP(6,.5,.08);let opts=null;bc=-1;
if(un<=TA||nodes%40==0){let pr=PR2(un<80?un:un<=TA?56:24);if(pr<0)conf=1;else if(pr>0)continue}
if(!conf){
if(un>TA){let u2=UL();wk+=3;u2.sort((a,b)=>ab(be[b])-ab(be[a]));let ba=bb?u2.filter(c=>ab(be[c])>=th).slice(0,350):u2.slice(0,un>15e2?24:10);
if(bb&&!ba.length){th*=.7;if(th<1.2){U(rt);return 2}continue}
let o0=[];
for(c of ba)o0.push(c,PH(c));let o1=o0.slice();o1[o1.length-1]=1-o1[o1.length-1];opts=[o0,o1]}
else{c=bc>=0&&v[bc]<0?bc:UL()[0];
vv=PH(c);opts=[[c,vv],[c,1-vv]]}
s2.push([t.length,opts,1]);if(!AP(opts[0]))conf=1;else continue}}
if(conf){let done=1;while(s2.length){let f=s2.at(-1);U(f[0]);if(f[2]<f[1].length){let o=f[1][f[2]++];nodes++;if(AP(o)){done=0;break}}else s2.pop()}if(done){U(rt);return 0}}}};
let J=()=>{U(rt);if(!gs)return 0;for(ln of Z){SW(ln,gs);D(ln,1)}
let sv=rt,u2=UL().sort((a,b)=>ab(be[a])-ab(be[b])),core=new Set(),CZ=()=>core.size,GR=tg=>{for(c of u2)if(CZ()<tg)core.add(c)};
for(ln of Z)ln.k>0&&ln.x.forEach(c=>v[c]<0&&core.add(c));
for(li of bl)for(c of Z[li].x)v[c]<0&&core.add(c);
for(i=0;i<N;i++)v[i]<0&&gs[i]!=(be[i]>=0)&&core.add(i);
GR(mn(un,850*cm|0));
r=2;
for(let att=0;att<10&&wk<=WK;att++){
for(i=0;i<N;i++)v[i]<0&&!core.has(i)&&A(i,gs[i]);
if(!PR()){U(sv);bl.add(cf);for(c of Z[cf].x)v[c]<0&&core.add(c);GR(CZ()+mx(60,CZ()*.4|0));continue}
rt=t.length;r=X(mn(9e3,18e2+CZ()*3));rt=sv;
if(r==1)return 1;U(sv);if(r!=0)break;
for(li of cs){bl.add(li);for(c of Z[li].x)v[c]<0&&core.add(c)}GR(CZ()+mx(100,CZ()*.8|0))}
cm*=r==0?1.7:1.35;cm>40&&(cm=1);return r};
let VA=[[120,.5,.08,1],[160,.35,.16,1],[80,.65,0,2],[200,.45,.25,2]];
let K=lim=>{WK=lim;if(so)return 1;
if(!ini){ini=1;q=Z.map((_,i)=>i);iq.fill(1);if(!PR())return 0;BP(140,.5,0);if(LS(N>25e2?6e3:N>12e2?3e3:15e2,1))return 1;
let pc=mn(WK,wk+(N>25e2?4e4:25e3));for(r=50;r--&&wk<=pc;)if(PR2(48)<=0)break;
rt=t.length;if(!un){so=v.slice();return 1}
gc=1e9;BP(80,.5,.05);if(LS(N>25e2?4e3:2e3,0))return 1;if(wk>WK)return 0}
while(wk<=WK&&!so){let m2=st%4;
if(!m2){if(J()==1)return 1}
else if(m2==1){let vv=VA[vi%4],mu=vv[3]*(1+(vi/4|0));vi++;mr.fill(0);mc.fill(0);be.fill(0);BP(vv[0],vv[1],vv[2]);if(X((N>25e2?42e2:N>12e2?52e2:6e3)*mu)==1)return 1}
else if(m2==2){if(LS(25e2,st%2))return 1}
else{th=[4.5,3.2,5.5][st%3];if(X(3e3,1)==1)return 1;if(LS(3e3,0))return 1}
st++}
return so?1:0};
return[K,()=>{let g=new A8(N);for(i=N;i--;)g[i]=v[i]>=0?v[i]:gs?gs[i]:be[i]>0?1:0;return g},()=>so,()=>-gc]};
let ids=[],y,x;try{ids=F.readdirSync(I).sort()}catch{}
let es=[];for(let id of ids){try{let p=P(F.readFileSync(join(I,id,'puzzle.txt'),'utf8'));es.push({id,p,s:mkS(p),sd:mx(p.w,p.h),dn:0})}catch{}}
let WA=(e,g)=>{let d=join(O,e.id),s='';F.mkdirSync(d,{recursive:true});for(y=0;y<e.p.h;y++){for(x=0;x<e.p.w;x++)s+=g[y*e.p.w+x]?'#':'.';s+='\n'}F.writeFileSync(join(d,'solution.txt'),s)};
for(let e of es.sort((a,b)=>a.sd-b.sd)){if(wk>=GC)break;try{if(e.s[0](mn(GC,wk+(e.sd<=30?4e4:e.sd<=50?35e4:6e5)))){e.dn=1;WA(e,e.s[2]())}}catch{}}
let prg=1;while(prg&&wk<GC){prg=0;for(let e of es.filter(e=>!e.dn).sort((a,b)=>b.s[3]()-a.s[3]()||b.sd-a.sd)){if(wk>=GC)break;try{let bf=wk;if(e.s[0](mn(GC,wk+25e4))){e.dn=1;WA(e,e.s[2]())}wk>bf&&(prg=1)}catch{}}}
for(let e of es){if(e.dn)continue;try{WA(e,e.s[1]())}catch{try{WA(e,new A8(e.p.w*e.p.h))}catch{}}}
