// Ghost Hunt multiplayer server. Run: npm install && node server.js
const http=require('http'),fs=require('fs'),path=require('path'),{WebSocketServer}=require('ws');
const T=32,CW=10,CH=8,RANGE=210,HALF=.42,PORT=process.env.PORT||3000,MAXP=15;let W=41,H=25;
let grid,FL,MAP;
const rnd=(a,b)=>a+Math.random()*(b-a+1)|0;
// A new random mansion every round: random rooms and hallways, themed furniture (tile 3 blocks movement and light) and windows (tile 2)
// ---- random mansion generator: BSP rooms + hallways, themed furniture, windows on the outer walls ----
const MINW=4,MINH=3;
const BIG=['ballroom','billiards','dining','library','kitchen','crypt','gallery','parlor'],
 MID=['library','bedroom','office','nursery','kitchen','dining','parlor','crypt','gallery','storage','billiards'],
 SMALL=['bathroom','nursery','office','storage','bedroom','bathroom'];
function genMap(o={}){ // o.rt: exact number of rooms wanted, o.empty: no furniture
 for(let tries=0;tries<(o.rt?6000:400);tries++){
  const g=Array.from({length:H},()=>Array(W).fill(1)),rooms=[],walls=[],doors=new Set();
  const carve=(x0,y0,x1,y1,hall)=>{for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++)g[y][x]=0;rooms.push({x0,y0,x1,y1,w:x1-x0+1,h:y1-y0+1,hall:!!hall,th:''})};
  const split=(x0,y0,x1,y1)=>{
   const w=x1-x0+1,h=y1-y0+1,canV=w>=2*MINW+1,canH=h>=2*MINH+1,big=w>20||h>13,a=w*h;
   if(!(canV||canH)||(!big&&Math.random()<(a<80?.85:a<170?.55:.2)))return carve(x0,y0,x1,y1);
   // sometimes carve a 2-3 tile hallway through the middle instead of a plain wall
   if(Math.random()<.3&&(w>=16||h>=11)){const cw=rnd(2,3);
    if(w>=2*MINW+cw+2&&(w>=h||h<2*MINH+cw+2)){const wx1=x0+MINW+rnd(0,w-(2*MINW+cw+2)),wx2=wx1+cw+1;
     walls.push({v:1,p:wx1,a:y0,b:y1},{v:1,p:wx2,a:y0,b:y1});carve(wx1+1,y0,wx1+cw,y1,true);split(x0,y0,wx1-1,y1);split(wx2+1,y0,x1,y1);return}
    if(h>=2*MINH+cw+2){const wy1=y0+MINH+rnd(0,h-(2*MINH+cw+2)),wy2=wy1+cw+1;
     walls.push({v:0,p:wy1,a:x0,b:x1},{v:0,p:wy2,a:x0,b:x1});carve(x0,wy1+1,x1,wy1+cw,true);split(x0,y0,x1,wy1-1);split(x0,wy2+1,x1,y1);return}}
   if(canV&&(!canH||Math.random()<w/(w+h*1.6))){const wx=x0+MINW+rnd(0,w-2*MINW-1);walls.push({v:1,p:wx,a:y0,b:y1});split(x0,y0,wx-1,y1);split(wx+1,y0,x1,y1)}
   else{const wy=y0+MINH+rnd(0,h-2*MINH-1);walls.push({v:0,p:wy,a:x0,b:x1});split(x0,y0,x1,wy-1);split(x0,wy+1,x1,y1)}};
  split(1,1,W-2,H-2);
  if(o.rt?rooms.length!==o.rt:rooms.length<(W<35?6:8))continue;
  // doors: every wall between two regions gets one or two openings (2 tiles wide when it fits)
  for(const wl of walls){const ok=i=>wl.v?g[i][wl.p]===1&&g[i][wl.p-1]===0&&g[i][wl.p+1]===0:g[wl.p][i]===1&&g[wl.p-1][i]===0&&g[wl.p+1][i]===0;
   const c=[];for(let i=wl.a;i<=wl.b;i++)if(ok(i))c.push(i);if(!c.length)continue;
   const n=1+(Math.random()<.4?1:0)+(wl.b-wl.a>14&&Math.random()<.5?1:0);
   for(let k=0;k<n;k++){const i=c[Math.random()*c.length|0],ids=ok(i+1)?[i,i+1]:ok(i-1)?[i-1,i]:[i];
    for(const j of ids){if(wl.v){g[j][wl.p]=0;doors.add(wl.p+','+j)}else{g[wl.p][j]=0;doors.add(j+','+wl.p)}}}}
  // themes
  const used={};const th=(rm,list)=>{const o=list.filter(t=>!(t=='ballroom'&&used.ballroom)).map(t=>[t,(used[t]||0)+Math.random()*.9]).sort((a,b)=>a[1]-b[1])[0][0];used[th]=1;used[o]=(used[o]||0)+1;return o};
  for(const rm of rooms.slice().sort((a,b)=>b.w*b.h-a.w*a.h)){
   const a=rm.w*rm.h,md=Math.min(rm.w,rm.h);
   rm.th=rm.hall?'hallway':a>=45&&md>=5?th(rm,BIG):a>=22&&md>=4?th(rm,MID):md>=4?th(rm,SMALL.concat(['bedroom'])):th(rm,['bathroom','storage','office'])}
  // furniture (retry until every floor tile can still be reached)
  let fin=null;
  if(o.empty)fin={g:g.map(r=>r.slice()),ob:[],ru:[]};
  else for(let f=0;f<30&&!fin;f++){const r=furnish(g.map(r=>r.slice()),rooms,doors);if(r&&connected(r.g))fin=r}
  if(!fin)continue;
  const G2=fin.g;
  // windows on the outer walls (only where the room behind is free)
  const wn=[[],[],[],[]],st=[[],[],[],[]];let okW=true;
  const cand=s=>{const c=[];if(s%2==0){const y=s?H-1:0,iy=s?H-2:1;for(let x=1;x<W-2;x++)if(G2[iy][x]===0&&G2[iy][x+1]===0&&G2[y][x]===1&&G2[y][x+1]===1&&!doors.has(x+','+y))c.push(x)}
   else{const x=s==1?W-1:0,ix=s==1?W-2:1;for(let y=1;y<H-2;y++)if(G2[y][ix]===0&&G2[y+1][ix]===0&&G2[y][x]===1&&G2[y+1][x]===1)c.push(y)}return c};
  for(let s=0;s<4&&okW;s++){let c=cand(s);if(!c.length){okW=false;break}
   const want=rnd(2,s%2?3:4),taken=[];
   while(c.length&&taken.length<want){const p=c.splice(Math.random()*c.length|0,1)[0];if(taken.some(q=>Math.abs(q-p)<5))continue;taken.push(p)}
   for(const p of taken){if(s%2==0){G2[s?H-1:0][p]=G2[s?H-1:0][p+1]=2;wn[s].push([p*T,(s?H-1:0)*T,2*T,T])}else{const x=s==1?W-1:0;G2[p][x]=G2[p+1][x]=2;wn[s].push([x*T,p*T,T,2*T])}}}
  if(!okW)continue;
  for(let s=0;s<4;s++)for(const[x,y]of wn[s])for(let d=0;d<2;d++){
   if(s==0){const tx=x/T+d;let ty=1;while(G2[ty][tx]===0)ty++;st[0].push([tx*T,0,T,ty*T])}
   if(s==2){const tx=x/T+d;let ty=H-2;while(G2[ty][tx]===0)ty--;st[2].push([tx*T,(ty+1)*T,T,(H-1-ty)*T])}
   if(s==3){const ty=y/T+d;let tx=1;while(G2[ty][tx]===0)tx++;st[3].push([0,ty*T,tx*T,T])}
   if(s==1){const ty=y/T+d;let tx=W-2;while(G2[ty][tx]===0)tx--;st[1].push([(tx+1)*T,ty*T,(W-1-tx)*T,T])}}
  const fl=[];for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(G2[y][x]===0)fl.push([x,y]);
  grid=G2;FL=fl;MAP={wn,st,sd:Math.random()*1e9|0,ob:fin.ob,ru:fin.ru,rm:rooms.map(r=>[r.x0,r.y0,r.w,r.h,r.th])};return}
 throw new Error('map generation failed')}
function connected(g){const fl=[];for(let y=0;y<H;y++)for(let x=0;x<W;x++)if(g[y][x]===0)fl.push([x,y]);
 const seen=new Set([fl[0][1]*W+fl[0][0]]),q=[fl[0]];
 for(let i=0;i<q.length;i++){const[x,y]=q[i];for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1]]){const nx=x+dx,ny=y+dy,k=ny*W+nx;if(g[ny]&&g[ny][nx]===0&&!seen.has(k)){seen.add(k);q.push([nx,ny])}}}
 return seen.size==fl.length}
// ---- themed furnishing. Objects are [type,x,y,w,h,quarterTurns,variant] (w,h = footprint after turning); blocking ones become tile 3 ----
function furnish(g,rooms,doors){
 const occ=Array.from({length:H},()=>Array(W).fill(0)),ob=[],ru=[],res=new Set(),pk=a=>a[Math.random()*a.length|0],coin=p=>Math.random()<p;
 for(const k of doors){res.add(k);const[x,y]=k.split(',').map(Number);for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1]])if(g[y+dy]&&g[y+dy][x+dx]===0)res.add((x+dx)+','+(y+dy))}
 const L2W=(o,lx,ly)=>o.r==0?[o.x+lx,o.y+ly]:o.r==1?[o.x+o.w-1-ly,o.y+lx]:o.r==2?[o.x+o.w-1-lx,o.y+o.h-1-ly]:[o.x+ly,o.y+o.h-1-lx];
 const inR=(rm,x,y)=>x>=rm.x0&&x<=rm.x1&&y>=rm.y0&&y<=rm.y1;
 const freeT=(rm,x,y)=>inR(rm,x,y)&&!occ[y][x]&&!res.has(x+','+y);
 function put(rm,t,cw,ch,x,y,r,block){const fw=r%2?ch:cw,fh=r%2?cw:ch;
  for(let j=0;j<fh;j++)for(let i=0;i<fw;i++)if(!freeT(rm,x+i,y+j))return null;
  for(let j=0;j<fh;j++)for(let i=0;i<fw;i++){occ[y+j][x+i]=block?1:2;if(block)g[y+j][x+i]=3}
  ob.push([t,x,y,fw,fh,r,rnd(0,9)]);return{x,y,w:fw,h:fh,r,cw,ch,t}}
 function place(rm,t,cw,ch,mode,block=true,rot=false){
  for(let a=0;a<40;a++){let r=0,x,y;const sw=rr=>rr%2?ch:cw,sh=rr=>rr%2?cw:ch;
   if(mode=='wall'){r=rnd(0,3);const fw=sw(r),fh=sh(r);if(rm.w<fw||rm.h<fh)continue;
    if(r==0){x=rnd(rm.x0,rm.x1-fw+1);y=rm.y0}else if(r==2){x=rnd(rm.x0,rm.x1-fw+1);y=rm.y1-fh+1}else if(r==3){x=rm.x0;y=rnd(rm.y0,rm.y1-fh+1)}else{x=rm.x1-fw+1;y=rnd(rm.y0,rm.y1-fh+1)}}
   else if(mode=='center'){r=rot&&coin(.5)?1:0;if(rot&&rm.w<rm.h)r=1;else if(rot)r=0;const fw=sw(r),fh=sh(r);if(rm.w-2<fw||rm.h-2<fh)continue;x=rnd(rm.x0+1,rm.x1-fw);y=rnd(rm.y0+1,rm.y1-fh)}
   else if(mode=='corner'){const fw=1,fh=1;x=coin(.5)?rm.x0:rm.x1;y=coin(.5)?rm.y0:rm.y1}
   else{r=rot?rnd(0,3):0;const fw=sw(r),fh=sh(r);if(rm.w<fw||rm.h<fh)continue;x=rnd(rm.x0,rm.x1-fw+1);y=rnd(rm.y0,rm.y1-fh+1)}
   const o=put(rm,t,cw,ch,x,y,r,block);if(o)return o}
  return null}
 const front=(o,i=0,d=1)=>L2W(o,i,o.ch-1+d); // tile in front of the object (local south)
 const chairsFront=(rm,o)=>{for(let i=0;i<o.cw;i++){const[x,y]=front(o,i);if(coin(.8))put(rm,'chair',1,1,x,y,(o.r+2)%4,false)}};
 const ringChairs=(rm,o)=>{for(let j=-1;j<=o.h;j++)for(let i=-1;i<=o.w;i++){const edge=i<0||j<0||i>=o.w||j>=o.h,corner=(i<0||i>=o.w)&&(j<0||j>=o.h);if(!edge||corner||!coin(.85))continue;
   const r=j<0?0:j>=o.h?2:i<0?3:1;put(rm,'chair',1,1,o.x+i,o.y+j,r,false)}};
 const rug=(rm,x,y,w,h,s)=>{x=Math.max(rm.x0,x);y=Math.max(rm.y0,y);w=Math.min(rm.x1-x+1,w);h=Math.min(rm.y1-y+1,h);if(w>=2&&h>=2)ru.push([x,y,w,h,s])};
 const rugAround=(rm,o,s)=>rug(rm,o.x-1,o.y-1,o.w+2,o.h+2,s),rugMid=(rm,s)=>{const w=Math.max(2,rm.w-4),h=Math.max(2,rm.h-3);rug(rm,rm.x0+((rm.w-w)>>1),rm.y0+((rm.h-h)>>1),w,h,s)};
 const row=(rm,types)=>{for(let a=0;a<30;a++){const s=rnd(0,3),n=types.length,len=s%2?rm.h:rm.w;if(len<n)continue;const st=rnd(0,len-n);let okAll=true;const pos=[];
   for(let i=0;i<n;i++){const x=s==0||s==2?rm.x0+st+i:s==1?rm.x1:rm.x0,y=s==0?rm.y0:s==2?rm.y1:rm.y0+st+i;if(!freeT(rm,x,y)){okAll=false;break}pos.push([x,y])}
   if(okAll){pos.forEach(([x,y],i)=>put(rm,types[i],1,1,x,y,s,true));return true}}return false};
 const plant=rm=>coin(.6)&&place(rm,'plant',1,1,'corner');
 for(const rm of rooms){const A=rm.w*rm.h,n=(a,b)=>rnd(a,b);
  switch(rm.th){
  case 'hallway':{const horiz=rm.w>=rm.h,len=horiz?rm.w:rm.h,wd=horiz?rm.h:rm.w;
   if(wd>=2)ru.push(horiz?[rm.x0,rm.y0+(wd>2?1:0),rm.w,wd>2?1:wd,5]:[rm.x0+(wd>2?1:0),rm.y0,wd>2?1:wd,rm.h,5]);
   const types=['statue','armor','plant','mirror','clock','stable','armor','statue'];
   for(let i=1;i<len-1;i+=rnd(2,4)){if(!coin(.75))continue;const side=wd>=3?rnd(0,1):coin(.5)?0:1,t=pk(types);
    if(horiz){const y=side?rm.y1:rm.y0;put(rm,t,1,1,rm.x0+i,y,side?2:0,true)}else{const x=side?rm.x1:rm.x0;put(rm,t,1,1,x,rm.y0+i,side?1:3,true)}}break}
  case 'library':{for(let i=0,k=Math.max(2,rm.w>>1)+n(0,1);i<k;i++)place(rm,'shelf',pk([1,2,2,3]),1,'wall');
   if(coin(.6))place(rm,'fire',2,1,'wall');const gl=place(rm,'globe',1,1,'any');
   const a1=place(rm,'armchair',1,1,'any',true,true);if(a1&&coin(.8))place(rm,'stable',1,1,'any');
   if(coin(.5)){const d=place(rm,'desk',2,1,'wall');if(d)chairsFront(rm,d)}rugMid(rm,0);plant(rm);break}
  case 'billiards':{const p=place(rm,'poolt',4,2,'center',true,true);if(p)rugAround(rm,p,1);else rugMid(rm,1);
   place(rm,'sofa',3,1,'wall');place(rm,'stable',1,1,'wall');if(coin(.5))place(rm,'shelf',2,1,'wall');
   for(let i=0;i<2;i++)place(rm,'stool',1,1,'any',false);place(rm,'clock',1,1,'wall');plant(rm);break}
  case 'dining':{const tw=Math.min(5,Math.max(3,rm.w-4)),t=place(rm,'dtable',tw,2,'center',true,true);if(t){ringChairs(rm,t);rugAround(rm,t,2)}
   place(rm,'sideb',2,1,'wall');if(coin(.6))place(rm,'shelf',2,1,'wall');if(coin(.5))place(rm,'clock',1,1,'wall');plant(rm);break}
  case 'bedroom':{const b=place(rm,'bed',2,3,'wall');if(b){for(const lx of[-1,2]){const[x,y]=L2W(b,lx,0);put(rm,'nstand',1,1,x,y,b.r,true)}rugAround(rm,b,3);
    const[tx,ty]=L2W(b,0,b.ch);if(coin(.6))put(rm,'trunk',2,1,tx,ty,(b.r+2)%4,true)}
   place(rm,'wardrobe',2,1,'wall');if(coin(.5))place(rm,'wardrobe',2,1,'wall');place(rm,'armchair',1,1,'any',true,true);place(rm,'mirror',1,1,'wall');plant(rm);break}
  case 'nursery':{const c=place(rm,'crib',2,2,'wall');if(c)rugAround(rm,c,4);else rugMid(rm,4);place(rm,'toychest',1,1,'wall');place(rm,'horse',1,1,'any',true,true);
   for(let i=0;i<3;i++)place(rm,'blocks',1,1,'any',false);place(rm,'armchair',1,1,'any',true,true);if(coin(.6))place(rm,'shelf',1,1,'wall');break}
  case 'kitchen':{const seq=['kfridge','kcab','ksink','kcab','kstove','kcab'].slice(0,Math.min(6,Math.max(3,rm.w-1)));row(rm,seq);if(coin(.6))row(rm,['kcab','kcab','kstove'].slice(0,Math.min(3,rm.h-1)));
   if(rm.w>=6&&rm.h>=5){const i=place(rm,'island',3,1,'center');if(i){for(let k=0;k<3;k++)if(coin(.7))put(rm,'stool',1,1,i.x+k,i.y+1,0,false)}}
   place(rm,'barrel',1,1,'corner');place(rm,'crate',1,1,'any');break}
  case 'bathroom':{place(rm,'tub',3,1,'wall');place(rm,'toilet',1,1,'wall');place(rm,'vanity',1,1,'wall');if(A>=14)place(rm,'mirror',1,1,'wall');ru.push([rm.x0+(rm.w>>1),rm.y0+(rm.h>>1),1,1,6]);break}
  case 'office':{const d=place(rm,'desk',2,1,'wall')||place(rm,'desk',2,1,'center');if(d)chairsFront(rm,d);
   for(let i=0,k=n(1,3);i<k;i++)place(rm,'shelf',pk([1,2]),1,'wall');for(let i=0,k=n(1,2);i<k;i++)place(rm,'cabinet',1,1,'wall');
   place(rm,'globe',1,1,'any');rugMid(rm,7);plant(rm);break}
  case 'ballroom':{const gp=place(rm,'grand',3,2,coin(.5)?'wall':'center',true,true);if(gp){const[bx,by]=front({...gp,cw:3,ch:2,x:gp.x,y:gp.y,w:gp.w,h:gp.h,r:gp.r},1,1);put(rm,'stool',1,1,bx,by,0,false)}
   rugMid(rm,8);for(let i=0;i<4;i++)place(rm,'statue',1,1,'corner');for(let i=0,k=n(2,4);i<k;i++)place(rm,'mirror',1,1,'wall');for(let i=0,k=n(2,3);i<k;i++)place(rm,'armchair',1,1,'wall');place(rm,'sofa',3,1,'wall');place(rm,'clock',1,1,'wall');break}
  case 'crypt':{for(let i=0,k=n(2,4);i<k;i++)place(rm,'coffin',1,2,rm.w>4&&rm.h>4&&coin(.5)?'center':'wall',true,true);place(rm,'altar',2,1,'wall');
   for(let i=0,k=n(2,4);i<k;i++)place(rm,'skull',1,1,'any',false);for(let i=0;i<2;i++)place(rm,'stable',1,1,'any');place(rm,'statue',1,1,'corner');break}
  case 'gallery':{for(let i=0,k=n(3,5);i<k;i++)place(rm,'statue',1,1,coin(.5)?'wall':'any');for(let i=0,k=n(2,4);i<k;i++)place(rm,'armor',1,1,'wall');for(let i=0,k=n(1,3);i<k;i++)place(rm,'mirror',1,1,'wall');
   place(rm,'bench',2,1,'any',false,true);rugMid(rm,9);break}
  case 'parlor':{for(let i=0,k=n(1,2);i<k;i++)place(rm,'sofa',pk([2,3]),1,'wall');for(let i=0,k=n(1,2);i<k;i++)place(rm,'armchair',1,1,'any',true,true);
   for(let i=0,k=n(1,2);i<k;i++)place(rm,'stable',1,1,'any');if(coin(.35))place(rm,'piano',2,1,'wall');if(coin(.5))place(rm,'shelf',2,1,'wall');if(coin(.5))place(rm,'fire',2,1,'wall');place(rm,'clock',1,1,'wall');rugMid(rm,pk([0,3]));plant(rm);break}
  default:{for(let i=0,k=n(4,Math.max(5,A>>2));i<k;i++)place(rm,pk(['crate','crate','barrel']),1,1,coin(.6)?'wall':'any');place(rm,'shelf',pk([1,2]),1,'wall');if(coin(.4))place(rm,'cabinet',1,1,'wall')}}
  if(rm.th!='hallway'&&coin(.25))place(rm,'plant',1,1,'corner')}
 return{g,ob,ru}}
const mapMsg=()=>({t:'m',g:grid.map(r=>r.join('')),wn:MAP.wn,st:MAP.st,sd:MAP.sd,ob:MAP.ob,ru:MAP.ru,rm:MAP.rm});
genMap();
const inStrip=(s,g)=>MAP.st[s].some(([x,y,w,h])=>g.x>x-9&&g.x<x+w+9&&g.y>y-9&&g.y<y+h+9);
const wall=(x,y)=>{const tx=x/T|0,ty=y/T|0;return x<0||y<0||tx>=W||ty>=H||grid[ty][tx]};
const blocked=(x,y,r)=>wall(x-r,y-r)||wall(x+r,y-r)||wall(x-r,y+r)||wall(x+r,y+r);
const move=(e,dx,dy)=>{if(!blocked(e.x+dx,e.y,e.r))e.x+=dx;if(!blocked(e.x,e.y+dy,e.r))e.y+=dy};
const dist=(a,b)=>Math.hypot(a.x-b.x,a.y-b.y);
const angd=(a,b)=>{let d=a-b;while(d>Math.PI)d-=2*Math.PI;while(d<-Math.PI)d+=2*Math.PI;return d};
function los(a,b,c,d){const n=Math.hypot(c-a,d-b)/6|0;for(let i=1;i<n;i++)if(wall(a+(c-a)*i/n,b+(d-b)*i/n))return false;return true}
// ghost magic: 4 purple circles appear near the hunters; MCT seconds later anyone inside one (radius MCR) loses all battery
const MCR=130,MCT=3;
const losW=(a,b,c,d)=>{const n=Math.hypot(c-a,d-b)/6|0;for(let i=1;i<n;i++){const v=wall(a+(c-a)*i/n,b+(d-b)*i/n);if(v===1||v===2||v===true)return false}return true};
function castMagic(hs,g){const alive=hs.filter(h=>!h.down),pool=alive.length?alive:hs.length?hs:[g],cs=[];
 for(let i=0;i<4;i++){const h=pool[Math.random()*pool.length|0];let c=null;
  for(let a=0;a<40&&!c;a++){const an=Math.random()*6.283,d=Math.random()*150,x=h.x+Math.cos(an)*d,y=h.y+Math.sin(an)*d,tx=x/T|0,ty=y/T|0;if(grid[ty]&&grid[ty][tx]===0)c=[x|0,y|0]}
  if(!c){const[x,y]=tc(pick(()=>true));c=[x|0,y|0]}cs.push(c)}
 R.mcs.push({t:0,c:cs})}
// a flashlight gets shorter and weaker as its battery drains: power runs from 1.0 (full) down to 0.35 (nearly empty)
const pw=h=>.35+.65*Math.max(0,Math.min(100,h.bat))/100;
const SUPT=30,sk=h=>h.sup>0?1.3:1,wt=h=>pw(h)*(h.sup>0?1.25:1);
const hit=(h,o)=>{const dx=o.x-h.x,dy=o.y-h.y,d=Math.hypot(dx,dy);if(d>RANGE*pw(h)*sk(h))return false;if(d<14)return true;
 return Math.abs(angd(Math.atan2(dy,dx),h.ang))<HALF*sk(h)&&los(h.x,h.y,o.x,o.y)};

let solo=null; // solo mode: {lv,lives,res,stars}
let P=new Map();let lastK='',nid=1,ph='lobby',R=null,lastG=0,msg='',bo=5,awardId=0,gm='r',rn=5,glt=false,ghv=true,chat=[],chatOn=true; // chat: the last 30 waiting-room messages, chatOn: the host's chat switch. glt: host test toggle, ghost view lit; ghv: hunters always visible to the ghost (only used while glt is off). gm: 'r' = random turns as the ghost, 'c' = players choose their role

// match score: g = rounds won by the ghost, h = rounds won by the hunters, t = rounds needed to win the match
let M={g:0,h:0,t:3,fin:'',last:'',aw:null};
const pick=f=>{const c=FL.filter(f);return c[Math.random()*c.length|0]};
const tc=([x,y])=>[x*T+T/2,y*T+T/2];
const send=(p,o)=>{if(p.ws.readyState==1)p.ws.send(JSON.stringify(o))};
const hostId=()=>{for(const p of P.values())if(!p.away)return p.id;return P.keys().next().value}; // the longest-present player who is still here (someone who pressed Leave mid-match doesn't hold the host role)
const hunters=()=>[...P.values()].filter(p=>p.rd&&p.id!=R.gid);
// players who left mid-match (p.away) see the lobby while the match carries on without them
let overEnd=0; // when the round-over screen ends (ms timestamp), so every screen can show the countdown
const NS=()=>({dmg:0,fa:0,rv:0,near:0,bat:0,sup:0,last:0,flat:0,mv:0,fb:0,lone:0,fr:0,mm:0,gw:0,tk:0,gr:0,dsh:0,fire:0,dist:0,cl:0,cb:0,hide:0}); // match-long stats that feed the awards
function lobby(){
 const ps=[...P.values()].map(p=>[p.id,p.name,p.pref,p.away?1:0,p.pts||0,p.sk|0,p.hs|0,p.hh|0,p.hd|0,p.dec?1:0]);
 for(const p of P.values())send(p,{t:'l',ps,host:hostId(),ph:p.away&&!(p.sp&&ph=='play')?'lobby':ph,sp:p.sp?1:0,glt:glt?1:0,ghv:ghv?1:0,co:chatOn?1:0,mp:ph=='lobby'?0:ph=='awards'?2:1,msg,ms:[M.g,M.h,M.t],fin:M.fin,last:M.last,aw:M.aw,bo,rn,rk:ph=='over'?lastK:'',sph:ph,ge:ph=='play'&&R?Math.max(0,Math.ceil(R.time*1000)):0,ov:ph=='over'?Math.max(0,overEnd-Date.now()):0,me:p.id,gm,rd:[M.r||0,M.rt||rn],md:M.mode||gm,so:solo?[solo.lv,solo.lives,solo.res||0,solo.stars||0,solo.st,solo.pf|0,solo.el|0,solo.pm|0]:0})}
function toLobby(m){solo=null;ph='lobby';msg=m||'';for(const p of P.values()){p.away=false;p.rd=false;p.sp=false}M.g=M.h=0;lobby()}
function startMatch(){
 const act=[...P.values()].filter(p=>!p.away);
 if(act.length<2)return;
 if(gm=='c'&&!act.some(p=>p.pref=='g'))return; // choose-your-role mode needs a volunteer ghost
 M={g:0,h:0,t:(bo>>1)+1,fin:'',last:'',aw:null,used:new Set(),mode:gm,r:0,rt:rn};
 for(const p of P.values()){p.st=NS();p.pts=0} // match-long stats for the awards
 begin()}
// the ghost walked out: in random-turns mode the round is called off (no score) and the next one gets a new ghost from whoever is left; in choose-your-role mode everyone goes back to the waiting room
function ghostGone(){if(M.mode=='r')end('The ghost left: round cancelled, a new ghost will be chosen','x');else toLobby('The ghost left: back to the waiting room')}
function leave(p){
 if(ph=='lobby'||p.away)return;
 const wasG=ph=='play'&&p.id==R.gid;p.away=true;p.rd=false;p.on=false;
 if(ph=='play'&&(wasG||!hunters().length))(wasG?ghostGone():toLobby('No hunters left: back to the waiting room'));else lobby()}

function begin(){
 const act=[...P.values()].filter(p=>!p.away);
 if(act.length<2)return toLobby('Not enough players: back to the lobby');
 if(gm=='c'&&!act.some(p=>p.pref=='g'))return toLobby('No ghost: back to the lobby'); // every round needs a ghost and at least one hunter
 W=41;H=25;genMap();for(const p of act)send(p,mapMsg());
 // players who chose Ghost take turns haunting; if nobody did, everyone takes turns
 let gp;
 if(gm=='r'){ // everyone gets a turn at random before anyone repeats
  if(!M.used)M.used=new Set();let pool=act.filter(p=>!M.used.has(p.id));
  if(!pool.length){M.used.clear();pool=act.length>1?act.filter(p=>p.id!=lastG):act}
  gp=pool[Math.random()*pool.length|0];M.used.add(gp.id)}
 else{const vol=act.filter(p=>p.pref=='g'),pool=vol.length?vol:act;gp=pool.find(p=>p.id>lastG)||pool[0]}
 lastG=gp.id;
 const gid=gp.id,n=act.length-1,[gx,gy]=tc(FL.reduce((a,b)=>Math.hypot(b[0]*T+T/2-W*T/2,b[1]*T+T/2-H*T/2)<Math.hypot(a[0]*T+T/2-W*T/2,a[1]*T+T/2-H*T/2)?b:a)),hp=80+14*n;
 R={fc:0,fb:0,lastF:0,hf:0,gid,time:300,lt:null,nf:10,ring:0,mcs:[],mb:[],pk:[],spawn:5,al:null,K:Math.min(12,Math.max(5,Math.ceil(n*.8))),g:{x:gx,y:gy,r:9,hp,max:hp,dash:0,dcd:0,charge:0,lit:0,stun:0,vis:7,fcd:0}}; // the ghost starts in the middle of the map, visible for 5s
 for(let i=0;i<R.K;i++){const[x,y]=tc(pick(()=>true));R.pk.push({x,y})}
 R.sp=25+Math.random()*20;
 gp.st.gr++;for(const p of P.values()){p.rvr=0;p.rd=!p.away;p.down=false;p.rev=0;p.bat=100;p.sup=0;p.on=false;p.revs=0;p.drag=0;if(p.rd&&p.id!=gid)[p.x,p.y]=tc(pick(([x,y])=>Math.hypot(x*T+T/2-gx,y*T+T/2-gy)>260))}
 ph='play';msg='';lobby()}


// ---- solo mode: one hunter against a computer ghost, 3 lives, 3 levels ----
const LVL=[null, // gs: ghost speed vs a normal ghost; ev: runs away when you are this close (level 1); hunt: always hunts you (level 3); agr: how far it notices you; cb/fd/rest: chase seconds, run-away seconds, pause; hf: run-away seconds after being hit; mg: seconds between magic casts
 {name:'First Haunting',hp:15,gs:.65,tm:240,K:9,stat:1,hf:5}, // 1: the ghost never moves; find it with your beam (map grows each stage)
 {name:'Restless Spirit',hp:40,gs:.85,tm:240,K:9,react:1,hf:5}, // 2: the ghost only moves when your beam hits it, then runs away
 {name:'Angry Spirit',w:35,h:22,hp:100,gs:.85,tm:270,vis:0,agr:230,cb:6,fd:6,rest:1,hf:5,dash:1,dcd:7,mg:60,flee:0,K:7}, // 3: chases and runs away about equally
 {name:'Wrath of the Manor',w:41,h:25,hp:140,gs:.93,tm:300,vis:0,hunt:1,agr:999,hf:5,dash:1,dcd:14,mg:35,flee:1,K:5}]; // 4: hunts you down
LVL[5]={name:'The Final Haunting',w:41,h:25,hp:1,gs:1,tm:360,K:5,bsp:1.5,multi:1,hf:5,vis:0}; // 5: the final level, all four ghost types hunt on the full map at once (each uses its level-1..4 stage-4 behaviour); more batteries and faster respawns
const MAPS=[null,{w:12,h:12,rt:1,empty:1,K:4},{w:23,h:15,rt:4,K:6},{w:31,h:19,rt:8,K:8},{w:41,h:25,K:9}]; // level 1 and 2 stages: a bare 10x10 room, 4 rooms, 8 rooms, the full map
const LVSK=[0,0,1,3,2]; // ghost skin per level: 1 yellow, 2 blue, 3 green, 4 red

// Every solo game is its own little world: its map, ghost, timer and player list live in a context that is swapped in while it runs,
// so any number of people can play single player at the same time as a multiplayer match in the room.
const SG=new Map(); // solo games by player id
const CK=['grid','FL','MAP','W','H','P','R','solo','ph','msg','lastK','overEnd'];
const snapG=()=>({grid,FL,MAP,W,H,P,R,solo,ph,msg,lastK,overEnd});
const loadG=o=>{({grid,FL,MAP,W,H,P,R,solo,ph,msg,lastK,overEnd}=o)};
function inCtx(c,fn){const sv=snapG();loadG(c.s);try{fn()}finally{c.s=snapG();loadG(sv)}}
function soloExit(p){ // back to the waiting room
 SG.delete(p.id);p.sg=null;p.rd=false;p.down=false;p.on=false;p.away=ph!='lobby';P.set(p.id,p);send(p,mapMsg());send(p,{t:'ch',h:chat});lobby()}
// each level has 4 stages (1-1 ... 3-4): stage 1 is a gentler version of the level, stage 4 the toughest
function stageCfg(lv,st){if(lv==5)return{...LVL[5]};const B=LVL[lv],f=(st-1)/3,c={...B};c.hp=Math.round(B.hp*(.8+.4*f));c.gs=B.gs*(.9+.1*f);c.K=Math.max(3,B.K+Math.round(2*(1-f)));if(B.mg)c.mg=Math.round(B.mg*(1.5-.5*f));if(B.dcd)c.dcd=Math.round(B.dcd*(1.5-.5*f));if(B.cb)c.cb=Math.round(B.cb*(.65+.35*f));if(B.ev)c.ev=Math.round(B.ev*(.8+.2*f));if(B.vis)c.vis=+(B.vis*(.8+.4*f)).toFixed(1);
 if(lv>=3){c.w=st<=2?31:41;c.h=st<=2?19:25} // levels 3 and 4: stages 1-2 on a 31x19 map, stages 3-4 on the full 41x25 map
 if(lv<=2)Object.assign(c,MAPS[st],{vis:0}); // levels 1 and 2: the map grows stage by stage
 c.K=(lv<=2?[1,1,2,2]:[3,3,3,3])[st-1]; // normal batteries lying around at once (they are replaced as they are picked up): few in single player
 if(lv==1)c.hp=15;
 return c}
function beginSolo(p,lv,st){
 let c=p.sg;
 if(!c){P.delete(p.id);c=p.sg={s:null};SG.set(p.id,c);lobby()} // leaves the room's player list
 c.s={grid:undefined,FL:undefined,MAP:undefined,W:41,H:25,P:new Map([[p.id,p]]),R:null,solo:null,ph:'lobby',msg:'',lastK:'',overEnd:0};
 p.away=false;
 inCtx(c,()=>beginSoloIn(p,lv,st))}
function beginSoloIn(p,lv,st){
 const L=stageCfg(lv,st);W=L.w;H=L.h;genMap({rt:L.rt,empty:L.empty});send(p,mapMsg());
 solo={lv,st,lives:3,res:0,stars:0,cfg:L};
 const[gx,gy]=(L.stat||L.react)?tc(pick(()=>true)):tc(FL.reduce((a,b)=>Math.hypot(b[0]*T+T/2-W*T/2,b[1]*T+T/2-H*T/2)<Math.hypot(a[0]*T+T/2-W*T/2,a[1]*T+T/2-H*T/2)?b:a));
 const bot={id:0,name:'Ghost',ws:{readyState:3},sk:LVSK[lv],st:NS(),in:{kx:0,ky:0,ang:0,on:0,dash:0,ch:0}};
 R={fc:0,fb:0,lastF:0,hf:0,gid:0,bot,time:L.tm,lt:null,nf:(L.stat||L.react)?1e9:12+Math.random()*8,ring:0,mcs:[],mb:[],pk:[],spawn:5,al:null,K:L.K,vt:L.vis||2,cg:0,ai:{cb:0,rest:3,et:0,mc:L.mg*.6,ch:0,wt:0,fl:0,fleeing:0,pt:0},
  g:{x:gx,y:gy,r:9,hp:L.hp,max:L.hp,dash:0,dcd:0,charge:0,lit:0,stun:0,vis:0,fcd:0}};
 R.sp=1e9; // no random super batteries until the three blue flashlight parts have been found
 for(const q of P.values()){q.rvr=0;q.rd=q===p;q.down=false;q.rev=0;q.bat=100;q.sup=0;q.on=false;q.revs=0;q.drag=0;q.st=NS()}
 const md=Math.min(260,Math.min(W,H)*T*.55),free=([x,y])=>grid[y][x]===0;
 [p.x,p.y]=tc(pick(([x,y])=>free([x,y])&&Math.hypot(x*T+T/2-gx,y*T+T/2-gy)>md)||pick(free));
 const pm=pathMap(p.x,p.y,1e9);FL=FL.filter(([x,y])=>free([x,y])&&pm.has(y*W+x)); // from here on everything (items, respawns, ghost wandering) only uses floor the hunter can actually walk to: nothing sits on furniture or in a sealed pocket
 if(!pm.has((gy/T|0)*W+(gx/T|0))||!free([gx/T|0,gy/T|0])){const[nx,ny]=tc(pick(([x,y])=>Math.hypot(x*T+T/2-p.x,y*T+T/2-p.y)>md)||pick(()=>true));R.g.x=nx;R.g.y=ny}
 for(let i=0;i<R.K;i++){const[x,y]=tc(pick(()=>true));R.pk.push({x,y})}
 R.parts=[];solo.pf=0;solo.el=0;for(let i=0;i<3;i++){const[x,y]=tc(pick(([a,b])=>R.parts.every(q=>Math.hypot(q.x-(a*T+T/2),q.y-(b*T+T/2))>T*3))||pick(()=>true));R.parts.push({x,y,i})}
 if(L.multi){ // final level: four ghosts (yellow, blue, green, red), each with its own state; slot 0 is the one in R.g/R.ai/R.bot
  R.gl=[];R.l5=L;R.nf=12+Math.random()*8;const used=[];
  for(const t of[1,2,3,4]){const cf=stageCfg(t,4);let x,y;
   {[x,y]=tc(pick(([a,b])=>Math.hypot(a*T+T/2-p.x,b*T+T/2-p.y)>md&&used.every(u=>Math.hypot(u[0]-(a*T+T/2),u[1]-(b*T+T/2))>T*5))||pick(([a,b])=>Math.hypot(a*T+T/2-p.x,b*T+T/2-p.y)>md)||pick(()=>true))}
   used.push([x,y]);if(t==1){R.g.x=x;R.g.y=y}
   const bt=t==1?R.bot:{id:0,name:'Ghost',ws:{readyState:3},sk:LVSK[t],st:NS(),in:{kx:0,ky:0,ang:0,on:0,dash:0,ch:0}};bt.sk=LVSK[t];
   const gg=t==1?R.g:{x,y,r:9,hp:cf.hp,max:cf.hp,dash:0,dcd:0,charge:0,lit:0,stun:0,vis:0,fcd:0};if(t==1){gg.hp=cf.hp;gg.max=cf.hp}
   const ai=t==1?R.ai:{cb:0,rest:3,et:0,mc:cf.mg*.6,ch:0,wt:0,fl:0,fleeing:0,pt:0};
   R.gl.push({t,g:gg,ai,bot:bt,cfg:cf,vt:cf.vis||2,id:t})}}
 ph='play';msg='';lobby()}
function soloEnd(win,text){
 const L=solo.cfg;solo.res=win?1:2;solo.stars=win?1+(solo.lives>=2?1:0)+((solo.pf|0)>=3?1:0):0;
 ph='over';msg=text;lastK=win?'h':'g';overEnd=0;snap();lobby()}
// like walkMap, but furniture blocks too (the ghost can't walk through it)
function pathMap(x,y,max){const m=new Map(),sx=x/T|0,sy=y/T|0;if(sx<0||sy<0||sx>=W||sy>=H)return m;m.set(sy*W+sx,0);const q=[[sx,sy]];for(let i=0;i<q.length;i++){const[cx,cy]=q[i],dd=m.get(cy*W+cx);if(dd>=max)continue;for(const[ax,ay]of[[1,0],[-1,0],[0,1],[0,-1]]){const nx=cx+ax,ny=cy+ay;if(nx<0||ny<0||nx>=W||ny>=H||grid[ny][nx]!==0||m.has(ny*W+nx))continue;m.set(ny*W+nx,dd+1);q.push([nx,ny])}}return m}
function aiGhost(dt,h){
 const b=R.bot,g=R.g,L=solo.cfg,a=R.ai,i=b.in;i.kx=i.ky=0;i.dash=0;i.ch=0;i.on=0;
 if(!h||h.down||L.stat)return;
 a.mc=Math.max(0,a.mc-dt);a.fl=Math.max(0,a.fl-dt);a.rest=Math.max(0,a.rest-dt);a.dt=Math.max(0,(a.dt||0)-dt);a.wt-=dt;a.pt-=dt;a.et-=dt;
 const dH=dist(g,h),see=dH<L.agr&&los(g.x,g.y,h.x,h.y);
 const farTile=()=>{const hm=pathMap(h.x,h.y,70);let best=null,bs=-1e9;for(let k=0;k<14;k++){const c=tc(pick(()=>true)),v=hm.get((c[1]/T|0)*W+(c[0]/T|0)),sc=(v===undefined?70:v)-dist(g,{x:c[0],y:c[1]})/T*.5;if(sc>bs){bs=sc;best=c}}return best};
 if(a.hp0===undefined)a.hp0=g.hp;
 if(g.hp<a.hp0-.01){ // hit by the beam: it runs away first, whatever it was doing
  if(a.fleeing<=0)a.ft=farTile();a.fleeing=Math.max(a.fleeing,L.hf);a.cb=0;a.ch=0;a.ev=null;a.et=0}
 a.hp0=g.hp;
 if(L.react){if(!(a.fleeing>0))return} // level 2: only moves, running from the beam, when it is hit
 if(L.flee&&g.hp<g.max*.3&&a.fl<=0&&a.fleeing<=0){a.fleeing=6;a.fl=20;a.ft=farTile()}
 let target=null;
 if(a.fleeing>0){a.fleeing-=dt;target=a.ft}
 else if(a.ch>0){a.ch-=dt;i.ch=1;if(dH<110||(see&&!L.ev))a.ch=0;if(a.ch<=0){i.ch=0;a.mc=L.mg*(.8+Math.random()*.4)}}
 else if(L.mg&&a.mc<=0&&dH>220&&!see)a.ch=10.4;
 if(!target){
  if(L.ev){ // level 1: the ghost runs away from you and never chases
   if(see||dH<150){if(a.et<=0||!a.ev){a.ev=farTile();a.et=1.2}target=a.ev}}
  else if(L.hunt){target=[h.x,h.y];if(L.dash&&see&&dH<190&&g.dcd<=0&&a.dt<=0&&!i.ch){i.dash=1;a.dt=L.dcd}} // level 3: it hunts you down, even around corners
  else if(a.cb>0){ // a chase burst, then it runs away for a while
   a.cb-=dt;target=[h.x,h.y];if(L.dash&&see&&dH<170&&g.dcd<=0&&a.dt<=0&&!i.ch){i.dash=1;a.dt=L.dcd}
   if(a.cb<=0){a.rest=L.rest;a.fleeing=L.fd;a.ft=farTile()}}
  else if(see&&a.rest<=0)a.cb=L.cb;
  if(!target){if(!a.wp||dist(g,{x:a.wp[0],y:a.wp[1]})<24||a.wt<=0){a.wp=tc(pick(()=>true));a.wt=9}target=a.wp}}
 const ttx=target[0]/T|0,tty=target[1]/T|0;
 if(!a.pm||a.pk!==ttx+','+tty||a.pt<=0){a.pm=pathMap(target[0],target[1],160);a.pk=ttx+','+tty;a.pt=.3}
 const cx=g.x/T|0,cy=g.y/T|0;let dx=target[0]-g.x,dy=target[1]-g.y;
 if(cx!=ttx||cy!=tty){const cur=a.pm.get(cy*W+cx);if(cur!==undefined){let best=cur,bx=null;for(const[ax,ay]of[[1,0],[-1,0],[0,1],[0,-1]]){const v=a.pm.get((cy+ay)*W+cx+ax);if(v!==undefined&&v<best){best=v;bx=[cx+ax,cy+ay]}}if(bx){dx=bx[0]*T+T/2-g.x;dy=bx[1]*T+T/2-g.y}}}
 if(dist(g,{x:target[0],y:target[1]})<120&&los(g.x,g.y,target[0],target[1])){dx=target[0]-g.x;dy=target[1]-g.y}
 a.sx=(a.sx||0)+dt;if(a.sx>=.5){a.stuck=Math.hypot(g.x-(a.lx??g.x),g.y-(a.ly??g.y))<4&&g.stun<=0;a.lx=g.x;a.ly=g.y;a.sx=0;if(a.stuck){a.wp=tc(pick(()=>true));a.wt=9;a.cb=0;a.fleeing=0;a.et=0}}
 const l=Math.hypot(dx,dy)||1;i.kx=dx/l;i.ky=dy/l}
// after the last round of a match everyone sees the awards, then each player presses Return to Lobby
function awards(){ph='awards';msg='';lobby();const id=++awardId;setTimeout(()=>{if(ph=='awards'&&awardId==id)toLobby('')},90000)}
// ---- awards: every award has a stat to rank by; up to 6 that someone actually earned are shown, spread over different players where possible
const AWD=[
 ['🔦','Best Hunter','Dealt the most damage to the ghost',p=>p.st.dmg,v=>Math.round(v)+' damage'],
 ['🙀','Scaredy Cat','Fainted the most times',p=>p.st.fa,v=>v+(v==1?' time':' times')],
 ['💡','Light Saver','Revived the most fainted hunters',p=>p.st.rv,v=>v+(v==1?' revive':' revives')],
 ['👂','Ghost Whisperer','Spent the most time close to the ghost',p=>p.st.near,v=>Math.round(v)+' seconds'],
 ['🔋','Battery Hog','Picked up the most batteries',p=>p.st.bat,v=>v+(v==1?' battery':' batteries')],
 ['⚡','Super Charged','Grabbed the most super batteries',p=>p.st.sup,v=>v+(v==1?' super battery':' super batteries')],
 ['🕯️','Last Light Standing','Most often the last hunter to faint when the ghost won',p=>p.st.last,v=>v+(v==1?' time':' times')],
 ['🪫','Lights Out','Flashlight ran flat the most times',p=>p.st.flat,v=>v+(v==1?' time':' times')],
 ['🔮','Magic Victim','Drained by the ghost’s magic circles most often',p=>p.st.mv,v=>v+(v==1?' time':' times')],
 ['🩸','First Blood','Landed the first hit on the ghost most often',p=>p.st.fb,v=>v+(v==1?' round':' rounds')],
 ['🐺','Lone Wolf','Spent the most time away from the other hunters',p=>p.st.lone,v=>Math.round(v)+' seconds'],
 ['😱','Master of Fright','Made the most hunters faint in a single round',p=>p.st.fr,v=>v+(v==1?' hunter':' hunters')],
 ['🌀','Magic Mayhem','Caught the most hunters in magic circles',p=>p.st.mm,v=>v+(v==1?' hunter':' hunters')],
 ['👑','Ghost with the Most','Won the most rounds as the ghost',p=>p.st.gw,v=>v+(v==1?' round':' rounds')],
 ['🥷','Slippery Spirit','Took the least damage per round as the ghost',p=>p.st.gr>0?1000-p.st.tk/p.st.gr:0,v=>Math.round(1000-v)+' damage per round'],
 ['💨','Dash Master','Dashed the most times',p=>p.st.dsh,v=>v+' dashes'],
 ['🔥','Flame Broiled','Spent the longest time on fire',p=>p.st.fire,v=>Math.round(v)+' seconds'],
 ['👟','Marathon Runner','Travelled the farthest',p=>p.st.dist,v=>Math.round(v/32)+' tiles'],
 ['😅','Close Call','Got revived with the ghost right nearby',p=>p.st.cl,v=>v+(v==1?' time':' times')],
 ['🦸','Comeback Kid','Was revived and still won the round most often',p=>p.st.cb,v=>v+(v==1?' round':' rounds')],
 ['🤝','Team Player','Best mix of damage and revives',p=>p.st.rv*10+p.st.dmg/10,v=>Math.round(v)+' points'],
 ['🕵️','Hide and Seek Champion','Longest stretch as the ghost without being hit',p=>p.st.hide,v=>Math.round(v)+' seconds']];
function pickAwards(){
 const ps=[...P.values()],cand=[];
 AWD.forEach((a,idx)=>{let pool=ps;
  if(a[1]=='Slippery Spirit'){pool=ps.filter(p=>p.st.gr>0);if(pool.length<2)return}   // only meaningful if at least two players took a turn as ghost
  if(a[1]=='Lone Wolf'&&ps.length<4)return;                                          // needs a few hunters to be apart from
  let b=null,bs=0;for(const p of pool){const v=a[3](p);if(v>bs+1e-9){bs=v;b=p}}
  if(b&&(a[1]!='Hide and Seek Champion'||bs>=5))cand.push({idx,p:b,v:bs,a})});
 const classic=cand.filter(c=>c.idx<3),rest=cand.filter(c=>c.idx>=3).sort(()=>Math.random()-.5),order=[...classic,...rest],out=[],cnt=new Map();
 for(const lim of [1,2,3])for(const c of order){if(out.length>=6)break;if(out.includes(c)||(cnt.get(c.p.id)||0)>=lim)continue;out.push(c);cnt.set(c.p.id,(cnt.get(c.p.id)||0)+1)}
 return out.map(c=>({i:c.a[0],t:c.a[1],d:c.a[2],n:c.p.name,v:c.a[4](c.v)}))}
function end(m,k){ // k: h hunters win the round, g ghost wins the round, d draw (time ran out: the round is used but nobody scores), x cancelled (no score)
 ph='over';msg=m;lastK=k;
 if(k=='g')M.g++;else if(k=='h')M.h++;
 const rm=M.mode=='r';
 if(k=='g'){const gq=P.get(R.gid);if(gq)gq.st.gw++;const lf=P.get(R.lastF);if(lf&&lf.id!=R.gid)lf.st.last++}else if(k=='h')for(const p of P.values())if(p.rvr&&p.id!=R.gid)p.st.cb++;
 if(rm&&k!='x'){M.r++;for(const p of P.values()){if(k=='g'&&p.id==R.gid)p.pts=(p.pts||0)+1;else if(k=='h'&&p.rd&&p.id!=R.gid)p.pts=(p.pts||0)+1}}
 const done=rm?M.r>=M.rt:M.g>=M.t||M.h>=M.t;
 if(done){
  if(rm){const all=[...P.values()].filter(p=>p.pts!=null),mx=Math.max(0,...all.map(p=>p.pts)),w=all.filter(p=>p.pts==mx).map(p=>p.name);
   M.fin=mx>0?`${w.length>1?w.join(' & ')+' tie':w[0]+' wins'} with ${mx} point${mx==1?'':'s'}!`:'Nobody scored a point.'}
  else M.fin=`${M.g>M.h?'The ghost wins':'The hunters win'} the match, ${Math.max(M.g,M.h)} to ${Math.min(M.g,M.h)}!`;
  M.last=M.fin;
  M.aw=pickAwards()}
 overEnd=Date.now()+(done?6000:8000);snap();lobby();
 setTimeout(()=>{if(ph!='over')return;if(done)awards();else begin()},done?6000:8000)}

// walking distance (in tiles, 4-way, around corners but never through walls) from a point: the "?" / "!" only count hunters the ghost could reach by an open path
function walkMap(x,y,max){const m=new Map(),sx=x/T|0,sy=y/T|0;if(sx<0||sy<0||sx>=W||sy>=H)return m;m.set(sy*W+sx,0);const q=[[sx,sy]];for(let i=0;i<q.length;i++){const [cx,cy]=q[i],dd=m.get(cy*W+cx);if(dd>=max)continue;for(const [ax,ay] of [[1,0],[-1,0],[0,1],[0,-1]]){const nx=cx+ax,ny=cy+ay;if(nx<0||ny<0||nx>=W||ny>=H||grid[ny][nx]===1||grid[ny][nx]===2||m.has(ny*W+nx))continue;m.set(ny*W+nx,dd+1);q.push([nx,ny])}}return m}
function snap(){
 if(!R)return;const g=R.g,all=ph!='play',pdm=walkMap(g.x,g.y,7),pd=p=>{const v=pdm.get((p.y/T|0)*W+(p.x/T|0));return v===undefined?99:v},L=hunters().map(h=>[h.id,h.x|0,h.y|0,+h.ang.toFixed(2),h.on?1:0,h.down?1:0,+h.rev.toFixed(2),Math.round(h.bat),+Math.max(0,h.sup||0).toFixed(1),h.in&&h.in.on&&h.bat<=0?1:0,((h.hd|0)*6+(h.hs|0))*8+(h.hh|0)+((h.hc===undefined?-1:h.hc)+1)*144]);
 for(const p of P.values()){
  if(p.away&&!(p.sp&&ph=='play'))continue; // late joiners who chose to watch get the full, fully lit view
  const isG=p.id==R.gid,ob=isG||!p.rd||all,d=ob?9999:dist(p,g);
  // the ghost's position is only sent when this player is allowed to see it
  send(p,{t:'s',ph,role:isG?'ghost':p.rd?'hunter':'spec',hs:L,g:(!(R.gl&&g.hp<=0)&&(ob||g.lit>0||g.vis>0))?[g.x|0,g.y|0]:null,gl:g.lit>0?1:0,gs:g.safe>0?1:0,ds:g.dash>0?1:0,sk:(R.bot||P.get(R.gid)||{}).sk|0,so:solo?[solo.lv,solo.lives,solo.res||0,solo.stars||0,solo.st,solo.pf|0,solo.el|0,solo.pm|0]:0,cg:+(R.cg||0).toFixed(1),
   hp:R.gl?R.gl.reduce((a,s)=>a+Math.max(0,s.g.hp),0):g.hp,mx:R.gl?R.gl.reduce((a,s)=>a+s.g.max,0):g.max,ghp:R.gl?Math.max(0,g.hp):null,gmx:g.max,xg:R.gl?R.gl.slice(1).filter(s=>s.g.hp>0&&(s.g.lit>0||s.g.vis>0)).map(s=>[s.id,s.g.x|0,s.g.y|0,s.bot.sk,s.g.lit>0?1:0,s.g.stun>0?1:0,s.g.dash>0?1:0,s.g.safe>0?1:0,Math.max(0,Math.round(s.g.hp)),s.g.max]):0,time:R.time,bat:p.bat,gid:R.gid,pk:R.pk,pp:R.parts?R.parts.map(q=>[q.x|0,q.y|0,q.i]):0,sc:[M.g,M.h,M.t],lt:R.lt?[R.lt.s,+R.lt.t.toFixed(2)]:null,st:g.stun>0?1:0,al:R.al?[R.al.n,+R.al.t.toFixed(1)]:null,ring:R.ring,mc:R.mcs.map(m=>[+m.t.toFixed(2),m.c]),mb:R.mb.map(b=>[b.x,b.y,+b.t.toFixed(2)]),ch:g.charge,dc:g.dcd,near:p.down?0:d<80&&pd(p)<=4?2:d<150&&pd(p)<=7?1:0})}}

function tick(){
 if(ph!='play')return;
 const dt=1/30,hs=hunters();let g=R.g,gp=R.bot||P.get(R.gid);
 if(!gp)return ghostGone();
 R.time-=dt;if(solo)solo.el=(solo.el||0)+dt;R.ring=Math.max(0,R.ring-dt);
 // magic circles: after MCT seconds every hunter standing inside one (with a clear line to its centre) loses all battery
 for(const m of R.mcs)m.t+=dt;
 for(let i=R.mcs.length-1;i>=0;i--){const m=R.mcs[i];if(m.t<MCT)continue;R.mcs.splice(i,1);
  for(const h of hs)if(!h.down&&m.c.some(([x,y])=>dist(h,{x,y})<=MCR&&losW(x,y,h.x,h.y))){h.bat=0;h.sup=0;h.on=false;h.st.mv++;gp.st.mm++}
  R.pk=R.pk.filter(q=>q.s||!m.c.some(([x,y])=>dist(q,{x,y})<=MCR));
  for(const[x,y]of m.c)R.mb.push({x,y,t:.7})}
 R.mb=R.mb.filter(b=>(b.t-=dt)>0);
if(R.al&&(R.al.t-=dt)<=0)R.al=null;
 // lightning: 1.5s of flickering windows as a warning, then 1.2s of light through that side's windows
 if(R.lt){R.lt.t+=dt;
  if(R.lt.t>=1.5&&R.lt.t<2.7&&!R.lt.hit){const gs=R.gl?R.gl.filter(s=>s.g.hp>0).map(s=>s.g):[g];for(const x of gs)if(inStrip(R.lt.s,x)){R.lt.hit=1;x.vis=Math.max(x.vis,4)}} // lightning reveals the ghost to every hunter for 4s (no stun)
  if(R.lt.t>=2.7)R.lt=null}
 else{R.nf-=dt;if(R.nf<=0){R.lt={s:Math.random()*4|0,t:0,hit:0};R.nf=14+Math.random()*10}}
 for(const h of hs){
  if(h.down){h.rbeam=0;continue}
  const i=h.in,l=Math.hypot(i.kx,i.ky)||1;
  const hx0=h.x,hy0=h.y;move(h,i.kx/l*105*dt,i.ky/l*105*dt);h.st.dist+=Math.hypot(h.x-hx0,h.y-hy0);h.ang=i.ang;h.on=!!i.on&&h.bat>0;
  if(h.sup>0){h.sup-=dt;if(h.sup<=0){h.sup=0;h.bat=Math.min(h.bat,100)}}
  if(h.on){h.bat-=100/30*dt*(solo?2:1);if(h.bat<=0){h.bat=0;h.on=false;h.sup=0;h.st.flat++}}
  if(R.parts)for(let k=R.parts.length-1;k>=0;k--)if(dist(h,R.parts[k])<18){solo.pm=(solo.pm|0)|1<<R.parts[k].i;R.parts.splice(k,1);solo.pf=(solo.pf|0)+1;if(solo.pf>=3&&!R.su){R.su=1;const[sx,sy]=tc(pick(()=>true));R.pk.push({x:sx,y:sy,s:1});R.sp=40+Math.random()*30}}
  for(let k=R.pk.length-1;k>=0;k--)if(dist(h,R.pk[k])<18){if(R.pk[k].s){h.sup=SUPT;h.bat=150;h.st.sup++}else{h.st.bat++;if(h.bat<100)h.bat=Math.min(100,h.bat+60)};R.pk.splice(k,1)}}
 if(R.pk.filter(q=>!q.s).length<R.K){R.spawn-=dt;if(R.spawn<=0){R.spawn=solo&&solo.cfg.bsp||4;const[x,y]=tc(pick(()=>true));R.pk.push({x,y})}}else R.spawn=solo&&solo.cfg.bsp||4;
 if(!R.pk.some(q=>q.s)&&!hs.some(h=>h.sup>0)&&(!solo||(R.su&&hs.some(h=>h.bat<=0)))){R.sp-=dt;if(R.sp<=0){R.sp=40+Math.random()*30;const[x,y]=tc(pick(()=>true));R.pk.push({x,y,s:1})}}
 let chg=false;
 const GP=()=>{
 const wasSt=g.stun>0;g.stun=Math.max(0,g.stun-dt);if(wasSt&&g.stun<=0)g.boost=1.2;g.boost=Math.max(0,(g.boost||0)-dt);g.safe=Math.max(0,(g.safe||0)-dt); // when a stun wears off the ghost gets a short burst of speed to try to escape
 g.vis=Math.max(0,g.vis-dt);g.fcd=Math.max(0,g.fcd-dt);
 if(R.bot){aiGhost(dt,hs[0]);R.cg=Math.max(0,(R.cg||0)-dt);R.vt-=dt;if(R.vt<=0&&solo.cfg.vis){g.vis=Math.max(g.vis,1.3);R.vt=solo.cfg.vis}}
 const ip=g.stun>0?{kx:0,ky:0,dash:0,ch:0}:gp.in;if(g.stun>0)g.charge=0;g.dash=Math.max(0,g.dash-dt);g.dcd=Math.max(0,g.dcd-dt);
 if(ip.ch)g.charge=Math.min(1,g.charge+dt/10);
 else{if(g.charge>=1)castMagic(hs,g);g.charge=0}
 if(ip.dash&&g.dcd<=0&&!ip.ch){g.dash=.25;g.dcd=2;gp.st.dsh++}
 const l=Math.hypot(ip.kx,ip.ky)||1,sp=115*(R.bot?solo.cfg.gs:1)*(ip.ch?.45:1)*(g.dash>0?2.6:g.boost>0?1.6:1);
 const gx0=g.x,gy0=g.y;move(g,ip.kx/l*sp*dt,ip.ky/l*sp*dt);gp.st.dist+=Math.hypot(g.x-gx0,g.y-gy0);
 // a hunter who just fainted is dragged along with the ghost for up to 2.5s or 192px
 const gdx=g.x-gx0,gdy=g.y-gy0;
 for(const o of hs)if(o.down&&o.drag>0){o.drag-=dt;const ox=o.x,oy=o.y;move(o,gdx,gdy);o.dragd-=Math.hypot(o.x-ox,o.y-oy);if(o.dragd<=0)o.drag=0}
 for(const h of hs){if(h.down)continue;if(dist(h,g)<150&&los(h.x,h.y,g.x,g.y))h.st.near+=dt;if(hs.length>=3&&!hs.some(o=>o!==h&&!o.down&&dist(o,h)<300))h.st.lone+=dt}
 let n=0,ne=0;const hb=[];
 for(const h of hs){if(!h.on||h.down)continue;
  if(hit(h,g)){n++;hb.push(h);ne+=wt(h)}
  for(const o of hs)if(o.down&&hit(h,o)){o.rev+=dt/10*(h.sup>0?1.25:1);o.rbeam=1;if(o.rev>=1){if(dist(o,g)<200)o.st.cl++;o.rvr=1;o.down=false;o.rev=0;o.bat=Math.max(o.bat,40);o.drag=0;h.revs++;h.st.rv++}}}
 if(n){const dm=9*Math.pow(ne,.75)*dt;g.hp-=dm;gp.st.tk+=dm;gp.st.fire+=dt;if(!R.fb){R.fb=1;hb.reduce((a,b)=>wt(b)>wt(a)?b:a).st.fb++}for(const h of hb)h.st.dmg+=dm*wt(h)/ne;g.lit=.25;g.safe=1.5;if(g.fcd<=0){g.stun=Math.max(g.stun,Math.min(1.2,.5+.15*n));g.fcd=3.5}}else g.lit=Math.max(0,g.lit-dt);
 if(300-R.time>7){if(n)R.hf=0;else{R.hf+=dt;gp.st.hide=Math.max(gp.st.hide,R.hf)}}
 for(const h of hs)if(!h.down&&!(g.safe>0)&&dist(h,g)<19){
  if(solo){solo.lives--;h.st.fa++;R.cg=1.4;if(solo.lives>0){[h.x,h.y]=tc(pick(([x,y])=>Math.hypot(x*T+T/2-g.x,y*T+T/2-g.y)>300));h.bat=Math.max(h.bat,60);h.on=false;g.stun=Math.max(g.stun,2.5);g.charge=0;if(R.ai){R.ai.cb=0;R.ai.ch=0;R.ai.rest=10;R.ai.fleeing=8;R.ai.ft=tc(pick(([x,y])=>Math.hypot(x*T+T/2-h.x,y*T+T/2-h.y)>400)||pick(()=>true))}continue}}
  h.down=true;h.on=false;h.rev=0;h.drag=2.5;h.dragd=192;chg=true;h.st.fa++;R.fc++;R.lastF=h.id;gp.st.fr=Math.max(gp.st.fr,R.fc)}
 };
 if(R.gl){for(const s of R.gl){if(s.g.hp<=0)continue;R.g=g=s.g;R.ai=s.ai;R.bot=gp=s.bot;solo.cfg=s.cfg;R.vt=s.vt;GP();s.vt=R.vt}R.g=g=R.gl[0].g;R.ai=R.gl[0].ai;R.bot=gp=R.gl[0].bot;solo.cfg=R.l5}else GP();
 if(chg)R.al={n:hs.filter(h=>!h.down).length,t:3};
 if(solo){if(R.gl?R.gl.every(s=>s.g.hp<=0):g.hp<=0)soloEnd(true,solo.lv==5?'Final level cleared!':'Level '+solo.lv+'-'+solo.st+' cleared!');else if(solo.lives<=0)soloEnd(false,'The ghost got you!');else snap();return}
 if(g.hp<=0)end('The hunters win!','h');
 else if(hs.length&&hs.every(h=>h.down))end('The ghost wins!','g');
 else if(R.time<=0)end('Time’s up: it’s a draw!','d'); // only the ghost dying or every hunter fainting gives a winner
 else snap()}
setInterval(()=>{tick();for(const c of SG.values()){try{inCtx(c,tick)}catch(e){console.error('solo tick',e)}}},33);

// Title screens: any .jpg/.png/.webp you put in the images folder is offered to the page and shown at random
const IMG=/\.(jpe?g|png|webp|gif)$/i,MIME={'.jpg':'image/jpeg','.jpeg':'image/jpeg','.png':'image/png','.webp':'image/webp','.gif':'image/gif'};
const srv=http.createServer((q,s)=>{
 const u=(q.url||'/').split('?')[0];
 if(u.startsWith('/audio/')){
  const f=path.join(__dirname,'audio',path.basename(decodeURIComponent(u)));
  fs.readFile(f,(e,d)=>{if(e||!/\.mp3$/i.test(f)){s.statusCode=404;return s.end('Not found')}s.setHeader('Content-Type','audio/mpeg');s.setHeader('Cache-Control','public, max-age=86400');s.end(d)});return}
 if(u=='/logo.webp'){
  fs.readFile(path.join(__dirname,'logo.webp'),(e,d)=>{if(e){s.statusCode=404;return s.end('Not found')}s.setHeader('Content-Type','image/webp');s.setHeader('Cache-Control','public, max-age=86400');s.end(d)});return}
 if(u=='/api/bgs'){ // the waiting-room backgrounds: every image whose name starts with bg-
  fs.readdir(path.join(__dirname,'images'),(e,l)=>{s.setHeader('Content-Type','application/json');s.setHeader('Cache-Control','no-cache');s.end(JSON.stringify(e?[]:l.filter(f=>IMG.test(f)&&/^bg-/.test(f)).sort()))});return}
 if(u=='/api/splash'){
  fs.readdir(path.join(__dirname,'images'),(e,l)=>{s.setHeader('Content-Type','application/json');s.setHeader('Cache-Control','no-cache');s.end(JSON.stringify(e?[]:l.filter(f=>IMG.test(f)&&!/^(bg|ghost|hunter)-|^(you-win|level-clear)/.test(f)).sort()))});return}
 if(u.startsWith('/images/')){
  const f=path.join(__dirname,'images',path.basename(decodeURIComponent(u)));
  fs.readFile(f,(e,d)=>{if(e||!IMG.test(f)){s.statusCode=404;return s.end('Not found')}
   s.setHeader('Content-Type',MIME[path.extname(f).toLowerCase()]);s.setHeader('Cache-Control','public, max-age=86400');s.end(d)});return}
 s.setHeader('Content-Type','text/html; charset=utf-8');s.end(fs.readFileSync(__dirname+'/index.html'))});
const wss=new WebSocketServer({server:srv});
wss.on('connection',ws=>{
 ws.alive=true;ws.on('pong',()=>{ws.alive=true});
 let p=null;
 ws.on('message',raw=>{let m;try{m=JSON.parse(raw)}catch{return}
  if(p&&p.sg&&m.t!='in'&&m.t!='solo'&&m.t!='leave')return; // while playing solo only movement, restarts and leaving count
  if(m.t=='join'&&!p){
   if(P.size>=MAXP)return ws.send('{"t":"full"}');
   p={ws,id:nid++,name:String(m.name||'Player').slice(0,14),score:0,pts:0,st:NS(),pref:'h',sk:Math.max(0,Math.min(3,m.sk|0)),hs:Math.max(0,Math.min(5,m.hs|0)),hh:Math.max(0,Math.min(7,m.hh|0)),hd:Math.max(0,Math.min(2,m.hd|0)),hc:Number.isFinite(+m.hc)&&m.hc!==null?Math.max(-1,Math.min(359,+m.hc|0)):-1,away:ph!='lobby',rd:false,x:0,y:0,r:9,ang:0,on:false,down:false,rev:0,bat:100,revs:0,in:{kx:0,ky:0,ang:0,on:0,dash:0,ch:0}};
   P.set(p.id,p);send(p,mapMsg());send(p,{t:'ch',h:chat});lobby()}
  else if(p&&m.t=='in'){const i=p.in,c=v=>Math.max(-1,Math.min(1,+v||0));i.kx=c(m.kx);i.ky=c(m.ky);i.ang=+m.ang||0;i.on=m.on?1:0;i.dash=m.dash?1:0;i.ch=m.ch?1:0}
  else if(p&&m.t=='hun'){if(!(ph=='play'&&p.rd)){p.hs=Math.max(0,Math.min(5,m.s|0));p.hh=Math.max(0,Math.min(7,m.h|0));p.hd=Math.max(0,Math.min(2,m.d|0));p.hc=Number.isFinite(+m.c)&&m.c!==null?Math.max(-1,Math.min(359,+m.c|0)):-1;lobby()}}
  else if(p&&m.t=='skin'){if(!(ph=='play'&&R&&p.id==R.gid)){p.sk=Math.max(0,Math.min(3,m.v|0));lobby()}}
  else if(p&&m.t=='role'){p.pref=m.v=='g'?'g':'h';p.dec=1;lobby()}
  else if(p&&m.t=='bo'&&ph=='lobby'&&p.id==hostId()&&Number.isInteger(+m.v)&&m.v>=1&&m.v<=10){bo=+m.v;lobby()}
  else if(p&&m.t=='gm'&&ph=='lobby'&&p.id==hostId()&&(m.v=='r'||m.v=='c')){gm=m.v;lobby()}
  else if(p&&m.t=='gset'&&ph=='lobby'&&p.id==hostId()){if(m.k=='l')glt=!!m.v;else if(m.k=='h'&&!glt)ghv=!!m.v;lobby()}
  else if(p&&m.t=='chat'&&chatOn&&(ph=='lobby'||p.away)){const x=String(m.x||'').replace(/[\u0000-\u001f\u007f]/g,' ').replace(/\s+/g,' ').trim().slice(0,140),now=Date.now();if(x&&now-(p.lc||0)>=1500){p.lc=now;const e={i:p.id,n:p.name,x};chat.push(e);if(chat.length>30)chat.shift();for(const q of P.values())send(q,{t:'c',e})}}
  else if(p&&m.t=='chaton'&&ph=='lobby'&&p.id==hostId()){chatOn=!!m.v;lobby()}
  else if(p&&m.t=='rn'&&ph=='lobby'&&p.id==hostId()&&Number.isInteger(+m.v)&&m.v>=1&&m.v<=10){rn=+m.v;lobby()}
  else if(p&&m.t=='watch'&&p.away&&(ph=='play'||ph=='over')){p.sp=true;lobby()}
  else if(p&&m.t=='unwatch'&&p.sp){p.sp=false;lobby()}
  else if(p&&m.t=='leave'&&p.sg)soloExit(p)
  else if(p&&m.t=='leave'){if(p.sp&&p.away){p.sp=false;lobby()}else leave(p)}
  else if(p&&m.t=='back'&&ph=='awards'&&!p.away){p.away=true;if([...P.values()].every(q=>q.away))toLobby('');else lobby()}
  else if(p&&m.t=='solo'&&Number.isInteger(+m.lv)&&m.lv>=1&&m.lv<=5&&((p.sg&&p.sg.s.ph=='over')||(!p.sg&&!p.away&&ph=='lobby')))beginSolo(p,+m.lv,+m.lv==5?1:Math.max(1,Math.min(4,+m.st|0||1)))
  else if(p&&m.t=='start'&&ph=='lobby'&&p.id==hostId())startMatch()});
 ws.on('close',()=>{if(!p)return;if(p.sg){SG.delete(p.id);p.sg=null;P.delete(p.id);return}P.delete(p.id);
  if(!P.size){solo=null;gm='r';rn=5;bo=5;glt=false;ghv=true;chat=[];chatOn=true;if(ph!='lobby'){ph='lobby';R=null;msg=''}return} // everyone left: the next group starts fresh in Mode 1
  if(ph=='play'&&(p.id==R.gid||!hunters().length))(p.id==R.gid?ghostGone():toLobby('No hunters left: back to the waiting room'));else if(ph=='awards'&&[...P.values()].every(q=>q.away))toLobby('');else lobby()})});
// drop connections that went silent (a sleeping phone, lost signal): otherwise a vanished host would keep the host role and nobody else could start
setInterval(()=>{for(const w of wss.clients){if(w.alive===false){w.terminate();continue}w.alive=false;try{w.ping()}catch(e){}}},10000);
srv.listen(PORT,()=>console.log('Ghost Hunt running on port '+PORT));
