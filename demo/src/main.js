import * as THREE from 'three';
import {OrbitControls} from 'three/examples/jsm/controls/OrbitControls.js';
import {RoundedBoxGeometry} from 'three/examples/jsm/geometries/RoundedBoxGeometry.js';
const zh=document.documentElement.lang.startsWith('zh'), L=(en,cn)=>zh?cn:en;   // one source for both languages
const $=s=>document.querySelector(s), CUTS=JSON.parse($('#data').textContent);
const COL={1:'#d5d1c7',2:'#f0981c',3:'#12917c',4:'#1f4fa8',5:'#7b4bb0',6:'#b8447c',7:'#3d4654'}, RED='#d8321f';
const stage=$('#stage'), R=new THREE.WebGLRenderer({antialias:true,preserveDrawingBuffer:true});
R.setClearColor('#ffffff'); R.shadowMap.enabled=true; R.shadowMap.type=THREE.PCFSoftShadowMap; stage.append(R.domElement);
const cam=new THREE.PerspectiveCamera(28,1,.5,600), ctl=new OrbitControls(cam,R.domElement); ctl.enableDamping=true; ctl.maxPolarAngle=1.65;
const scene=()=>{ const s=new THREE.Scene(); s.add(new THREE.HemisphereLight('#ffffff','#b9b2a6',2.1)); const d=new THREE.DirectionalLight('#fff',2); d.position.set(-9,24,15); d.castShadow=true; d.shadow.mapSize.set(2048,2048); s.add(d); s.sun=d;
  const g=new THREE.Mesh(new THREE.PlaneGeometry(300,300),new THREE.ShadowMaterial({opacity:.13})); g.rotation.x=-Math.PI/2; g.position.y=-.02; g.receiveShadow=true; s.add(g); s.floor=g; return s; };
function sun(s,n){ const r=n*1.6, d=s.sun; d.position.set(-n*1.2,n*3.2,n*2); Object.assign(d.shadow.camera,{left:-r,right:r,top:r,bottom:-r,near:.5,far:n*8}); d.shadow.camera.updateProjectionMatrix(); d.shadow.bias=-.0005; d.shadow.normalBias=.03; }
function face(col,txt){ const c=document.createElement('canvas'); c.width=c.height=256; const x=c.getContext('2d'); x.fillStyle=col; x.fillRect(0,0,256,256); if(txt){ x.fillStyle='rgba(255,255,255,.92)'; x.font='700 112px Arial,sans-serif'; x.textAlign='center'; x.textBaseline='middle'; x.fillText(txt,128,136); } const t=new THREE.CanvasTexture(c); t.colorSpace=THREE.SRGBColorSpace; t.anisotropy=8; return t; }
const geo={}, mat={}; for(const s of [1,2,3,4,5,6,7]){ geo[s]=new RoundedBoxGeometry(s-.05,s-.05,s-.05,3,.06+.02*s); mat[s]=new THREE.MeshStandardMaterial({map:face(COL[s],s>1?String(s):''),roughness:.62}); }
const home=(n,[s,x,y,z])=>new THREE.Vector3(x+s/2-n/2,z+s/2,y+s/2-n/2);
const block=(n,t,m)=>{ const b=new THREE.Mesh(geo[t[0]],m||mat[t[0]]); b.castShadow=b.receiveShadow=true; b.t=t; b.home=home(n,t); b.position.copy(b.home); return b; };
const wire=(n,c='#8b8f96')=>{ const w=new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(n,n,n)),new THREE.LineBasicMaterial({color:c})); w.position.y=n/2; return w; };
const NAME=s=>s==1?L('unit cubes','1 号'):L(`${s}-cubes`,`${s} 号`);
const row=(c,a,b,k='')=>`<div class="row ${k}">${c?`<i class="sw" style="background:${c}"></i>`:''}<span>${a}</span><span class="n">${b}</span></div>`;
// ---------- tab 1: assembly
const S1=scene(), G1=new THREE.Group(); G1.rotation.y=Math.PI; S1.add(G1); let n=7, M=[], prog=0, playing=false, boom=0, ones=true, tab=1, frame;
$('#edge').innerHTML=Object.keys(CUTS).map(k=>`<option ${k==7?'selected':''}>${k}</option>`).join('');
function load(k){ n=+k; G1.clear(); const T=[...CUTS[k]].sort((a,b)=>b[0]-a[0]||a[3]-b[3]||a[1]-b[1]||a[2]-b[2]); M=T.map(t=>block(n,t)); M.forEach(m=>G1.add(m)); frame=wire(n); G1.add(frame); sun(S1,n); prog=M.length; $('#prog').max=M.length; $('#edge').value=k;
  $('#status').innerHTML=L(`<b>Side ${n}: proved minimal.</b> ${{7:'The cutting is by George Sicherman (2014).',11:'The cutting is by George Sicherman (2014).',13:'The previous record was 159.'}[n]||''}`,`<b>边长 ${n}：已证明不能更少。</b>${{7:'切法来自 George Sicherman（2014）。',11:'切法来自 George Sicherman（2014）。',13:'旧纪录是 159 块。'}[n]||''}`); place(); view(); }
function place(){ M.forEach((m,i)=>{ const t=Math.min(1,Math.max(0,prog-i)); m.visible=t>0&&(ones||m.t[0]>1); const e=1-Math.pow(1-t,3), h=m.home; m.position.set(h.x*(1+boom*.95),h.y*(1+boom*.95)+(1-e)*n*.8,h.z*(1+boom*.95)); });
  frame.visible=boom<.02; if(tab==1){ cam.zoom=1/(1+boom*.8); cam.updateProjectionMatrix(); } const q=Math.floor(prog+1e-6), k={}, a={}; M.forEach((m,i)=>{ a[m.t[0]]=(a[m.t[0]]||0)+1; if(i<q) k[m.t[0]]=(k[m.t[0]]||0)+1; });
  $('#total').textContent=q; $('#counts').innerHTML=Object.keys(a).sort((x,y)=>y-x).map(s=>row(COL[s],L(`side ${s}`,`${s} 号（边长 ${s}）`),k[s]||0)).join(''); $('#pv').textContent=q+' / '+M.length; $('#prog').value=q; $('#play').textContent=playing?L('Pause','暂停'):q>=M.length?L('Replay','重新播放'):L('Play','播放'); }
// ---------- the 27 red cells (coordinates from 0: red means 1, 3, 5; faces: 0 low end, 1 middle, 2 high end)
const parts=[]; for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++) parts.push([a,b,c]);
const P7=CUTS[7], four=P7.find(t=>t[0]==4), T3=P7.filter(t=>t[0]==3), T2=P7.filter(t=>t[0]==2);
const hit=(t,q)=>[0,1,2].every(i=>t[1+i]<q[1+i]+q[0]&&q[1+i]<t[1+i]+t[0]);
const twos=p=>{ const o=p.map(c=>[[0],[2,3],[5]][c]), r=[]; for(const a of o[0])for(const b of o[1])for(const c of o[2]) r.push([2,a,b,c]); return r; };
const cell=p=>[1,...p.map(c=>2*c+1)], fits=(p,B)=>twos(p).find(t=>!B.some(b=>hit(t,b)));
function reds(S){ return parts.map(p=>{ const m=new THREE.Mesh(new RoundedBoxGeometry(.9,.9,.9,3,.1),new THREE.MeshStandardMaterial({color:RED,roughness:.55})); m.p=p; m.position.copy(home(7,cell(p))); S.add(m); return m; }); }
const glass=(s,o)=>new THREE.MeshBasicMaterial({color:COL[s],transparent:true,opacity:o,depthWrite:false});
const shell=(t,o)=>{ const g=block(7,t,glass(t[0],o)); g.castShadow=g.receiveShadow=false; g.add(new THREE.LineSegments(new THREE.EdgesGeometry(new THREE.BoxGeometry(t[0]-.05,t[0]-.05,t[0]-.05)),new THREE.LineBasicMaterial({color:COL[t[0]]}))); return g; };
// ---------- tab 2: the proof step by step
const S2=scene(); sun(S2,7); S2.add(wire(7)); const red2=reds(S2), G2=new THREE.Group(); S2.add(G2); let step=0, hopi=0;
const HOP=[[2,5,5,3],[3,4,4,0],[2,5,3,5],[3,4,2,4],[2,3,5,5],[3,2,4,2],[2,5,5,0],[3,4,4,2]];
const with4=[147,128,109,90,71,66,75,98], no4=[154,135,116,97,78,66,82,105,135];
const ST=[[L('27 red cells','27 个红格'),L('Number the layers 1 to 7 in each direction. Paint the cells whose three coordinates are all 2, 4 or 6. That makes 3×3×3 = <b>27</b> red cells.','把 7×7×7 的小格里，三个坐标都是 2、4、6 的涂红，一共 3×3×3 = <b>27</b> 格。')],
 [L('A 2-cube or a 3-cube covers exactly 1 red cell','2 号、3 号，都恰好盖住 1 个红格'),L('First push every cube that is 1 away from a wall to that wall. The number of cubes stays the same. Now every 2-cube and every 3-cube covers <b>exactly 1</b> red cell, wherever it is (dark red in the picture).','先把离墙只差 1 格的块推到贴墙，块数不变。这样以后，无论 2 号、3 号放在哪，都<b>恰好盖住 1 个</b>红格（图中深红的那格）。')],
 [L('A 4-cube covers 8, and there is at most one','4 号盖住 8 个，而且最多 1 块'),L('A 4-cube always covers the centre, so there is no room for a second one. It uses up 8 red cells (now pale). <b>19 are left.</b>','4 号总会盖住正中心，所以放不下第二块。它用掉 8 个红格（变成浅色的），<b>还剩 19 个</b>。')],
 [L('Add five 3-cubes','再放 5 块 3 号'),L('Each uses up 1 red cell (now pale). <b>14 are left.</b>','每块用掉 1 个红格（变成浅色的），<b>还剩 14 个</b>。')],
 [L('Two more red cells are lost','还有 2 个红格也废了'),L('These two (black) are squeezed between 3-cubes. The gaps around them are too narrow for a 2-cube. <b>Only 12</b> can still be used.','这 2 个红格（黑色）夹在 3 号块中间，周围的空隙太窄，2 号怎么都塞不进去。<b>只剩 12 个</b>能用。')],
 [L('So there are at most twelve 2-cubes','所以 2 号最多 12 块'),L('That makes 1+5+12 = 18 cubes. The other 48 cells are unit cubes.','一共 1+5+12 = 18 个大块，剩下的 48 格全用 1 号。')],
 [L('What about other numbers of 3-cubes?','3 号换成别的块数呢？'),L('The same count gives the minimum in every case. <b>None is below 66.</b>','用同样的数法，每种情况都能算出最少几块。<b>没有一种低于 66。</b>')]];
function proof(){ G2.clear(); const B=step>=2?[four]:[]; if(step>=3) B.push(...T3); let left=0; red2.forEach(m=>{ const cov=B.some(b=>hit(b,cell(m.p))), dead=!cov&&step>=4&&!fits(m.p,B); m.visible=step<5; m.material.color.set(cov?'#f6c9c3':dead?'#16181d':step==1&&hit(HOP[hopi],cell(m.p))?'#6b0a00':RED); if(!cov&&!dead) left++; });
  if(step==1) G2.add(shell(HOP[hopi],.38)); if(step>=2) B.forEach(b=>G2.add(step<5?shell(b,step==2?.3:.13):block(7,b))); if(step>=5) T2.forEach(b=>G2.add(block(7,b)));
  $('#say').textContent=ST[step][0]; $('#more').innerHTML=ST[step][1]; let h='';
  if(step<6) h=row(RED,step==5?L('usable red cells (all used)','能用的红格（已全部用上）'):L('red cells left','还能用的红格'),step==5?12:left); if(step>=2&&step<6) h+=row(COL[4],NAME(4),1); if(step>=3&&step<6) h+=row(COL[3],NAME(3),5); if(step==5) h+=row(COL[2],NAME(2),12)+row(COL[1],NAME(1),48)+row('',L('total','一共'),66,'sum');
  if(step==6){ const c=(t,A)=>`<p>${t}</p><div class="chart">`+A.map((v,k)=>`<span>${L(k+(k==1?' 3-cube':' 3-cubes'),'3 号 '+k+' 块')}</span><i class="${v==66?'hit':''}" style="width:${v/154*100}%">${v}</i>`).join('')+'</div>'; h=c(L('With one 4-cube','有 1 块 4 号'),with4)+c(L('Without a 4-cube','没有 4 号'),no4); }
  $('#tally').innerHTML=h; $('#hop').hidden=step!=1; stage.style.visibility=step==6&&innerWidth<=700?'hidden':'visible'; $('#prev').disabled=step==0; $('#next').textContent=step==ST.length-1?L('Start again','从头再来'):L('Next','下一步'); $('#hint').textContent=L(`Step ${step+1} of ${ST.length}`,`第 ${step+1} 步，共 ${ST.length} 步`); }
// ---------- tab 3: two arrangements
const S3=scene(); sun(S3,7); S3.add(wire(7)); const G3=new THREE.Group(); S3.add(G3); let mode=0, mix=0;
// move the 3-cubes back into the corners, in the way that leaves room for the most 2-cubes
const corner=(()=>{ let best=null; const mids=T3.map((t,i)=>[i,[1,2,3].filter(k=>t[k]==2)]).filter(a=>a[1].length); const N=mids.reduce((a,m)=>a*2**m[1].length,1);
  for(let q=0;q<N;q++){ let r=q; const A=T3.map(t=>[...t]); for(const [i,ks] of mids) for(const k of ks){ A[i][k]=r%2?4:0; r=r>>1; } const all=[four,...A]; if(all.some((a,i)=>all.some((b,j)=>i<j&&hit(a,b)))) continue; const f=parts.map(p=>fits(p,all)).filter(Boolean); if(!best||f.length>best.f.length) best={A,f}; } return best; })();
const m4=block(7,four), m3=T3.map(t=>block(7,t)), g2=[corner.f,T2].map(A=>{ const g=new THREE.Group(); A.forEach(t=>g.add(block(7,t))); G3.add(g); return g; }); G3.add(m4,...m3);
function duel(){ m3.forEach((m,i)=>m.position.lerpVectors(home(7,corner.A[i]),home(7,T3[i]),mix)); g2[0].visible=mix<.02; g2[1].visible=mix>.98; }
function said(){ const c=mode?T2.length:corner.f.length, o=343-64-135-8*c; $('#say3').textContent=mode?L('Move two 3-cubes, gain a 2-cube','3 号挪一挪，2 号多放 1 块'):L('The solution that gives 71: every 3-cube in a corner','写着 71 的解答：3 号都待在角上'); $('#more3').innerHTML=mode?L('A 3-cube need not sit in a corner. With two of them moved to the middle of edges, <b>12</b> 2-cubes fit. That solution misses this arrangement. Every extra 2-cube replaces 8 unit cubes and saves 7.','3 号不一定要占角，挪到棱的中段以后，2 号能放 <b>12</b> 块。解答漏掉了这种摆法，每多 1 块 2 号就少用 7 块。'):L('For one 4-cube and five 3-cubes, that solution starts with all corners filled, removes two 3-cubes and puts in 2-cubes. This gives at most <b>11</b> of them.','解答认为：1 块 4 号加 5 块 3 号时，从占满角的摆法里拿走 2 块 3 号，再补 2 号，所以最多 <b>11</b> 块。');
  $('#tally3').innerHTML=row(COL[4],NAME(4),1)+row(COL[3],NAME(3),5)+row(COL[2],NAME(2),c)+row(COL[1],NAME(1),o)+row('',L('total','一共'),6+c+o,'sum'); $('#wrong').setAttribute('aria-pressed',!mode); $('#right').setAttribute('aria-pressed',!!mode); }
// ---------- switching tabs, render loop
function view(){ const k=tab==1?n:7; cam.position.set(k*2.05,k*2.15,k*3.35); ctl.target.set(0,k*.46,0); cam.zoom=tab==1?1/(1+boom*.8):1; fit(); ctl.update(); }
function fit(){ const w=stage.clientWidth,h=stage.clientHeight; if(!w||!h) return; R.setPixelRatio(devicePixelRatio); R.setSize(w,h,false); cam.aspect=w/h; const wide=w>900; cam.fov=w/h<1.2?28*Math.min(2.6,1.75/(w/h)):28;
  if(wide) cam.setViewOffset(w,h,-Math.min(.12,190/w)*w,document.body.classList.contains('clean')?0:h*.045,w,h); else cam.setViewOffset(w,h,0,-h*(tab==1?.09:.14),w,h); cam.updateProjectionMatrix(); }
function go(t){ tab=t; document.querySelectorAll('nav button').forEach(b=>b.setAttribute('aria-selected',b.dataset.t==t)); for(const i of [1,2,3]) $('#d'+i).hidden=$('#p'+i).hidden=i!=t; stage.style.visibility='visible'; view(); t==1?place():t==2?proof():(said(),duel()); }
document.querySelectorAll('nav button').forEach(b=>b.onclick=()=>go(+b.dataset.t));
$('#edge').onchange=e=>{playing=false;load(e.target.value);}; $('#play').onclick=()=>{ if(!playing&&prog>=M.length) prog=0; playing=!playing; if(playing){boom=0;$('#boom').value=0;} place(); };
$('#prog').oninput=e=>{playing=false;prog=+e.target.value;place();}; $('#boom').oninput=e=>{boom=e.target.value/100;place();}; $('#ones').onchange=e=>{ones=e.target.checked;place();}; $('#spin').onchange=e=>ctl.autoRotate=e.target.checked;
$('#next').onclick=()=>{step=(step+1)%ST.length;proof();}; $('#prev').onclick=()=>{step=Math.max(0,step-1);proof();}; $('#hop').onclick=()=>{hopi=(hopi+1)%HOP.length;proof();}; $('#wrong').onclick=()=>{mode=0;said();}; $('#right').onclick=()=>{mode=1;said();};
let last=0; function tick(t){ requestAnimationFrame(tick); const dt=Math.min(.1,(t-last)/1000); last=t; if(tab==1&&playing){ prog=Math.min(M.length,prog+dt*Math.max(6,M.length/11)); if(prog>=M.length) playing=false; place(); }
  if(tab==3&&mix!=mode){ mix=mode?Math.min(1,mix+dt*1.1):Math.max(0,mix-dt*1.1); duel(); } ctl.update(); R.render([S1,S2,S3][tab-1],cam); }
addEventListener('resize',fit); load(7); go(1); requestAnimationFrame(tick);
window.demo={go,load,clean(v){document.body.classList.toggle('clean',v);go(tab);},set(o){ if('prog'in o)prog=o.prog; if('boom'in o)boom=o.boom; if('ones'in o)ones=o.ones; if('step'in o)step=o.step; if('hop'in o)hopi=o.hop; if('mode'in o){mode=mix=o.mode;} tab==1?(place(),view()):tab==2?proof():(said(),duel()); },state:()=>({tab,n,prog,visible:M.filter(m=>m.visible).length,step,tally:$('#tally').textContent,tally3:$('#tally3').textContent,corner:corner.f.length})};
