// main.js ── 式変形マスター（複数入力フィールド対応・汎用版）
'use strict';
(function(){

/* ===== localStorage ===== */
const STORE_KEY = 'oniripi_2gen_v1';
const mem = {};
const store = {
  get(k){ try{ return localStorage.getItem(k); }catch(e){ return mem[k]??null; } },
  set(k,v){ try{ localStorage.setItem(k,v); }catch(e){ mem[k]=v; } },
  del(k){ try{ localStorage.removeItem(k); }catch(e){ delete mem[k]; } }
};
function loadData(){ try{ return JSON.parse(store.get(STORE_KEY))||{high:0,history:[]}; }catch(e){ return {high:0,history:[]}; } }
function saveData(d){ store.set(STORE_KEY, JSON.stringify(d)); }

/* ===== 状態 ===== */
let level=1, session=[], idx=0, score=0, hintStep=0, locked=false, results=[];
let fields=[];
let lastFocused=null;
const QN = 5;

/* ===== DOM ===== */
const $ = id=>document.getElementById(id);
const screens = { start:$('screen-start'), quiz:$('screen-quiz'), result:$('screen-result') };
function show(name){ Object.values(screens).forEach(s=>s.classList.remove('active')); screens[name].classList.add('active'); }
function typeset(el){ if(window.MathJax&&MathJax.typesetPromise) MathJax.typesetPromise(el?[el]:undefined).catch(()=>{}); }

/* ===== LaTeX → 有理数・1次式 ===== */
// MathLiveの表記だけを整える。乗算記号や未知の文字は消して採点しない。
function normalizeLatex(latex){
  return String(latex??'').replace(/[！-～]/g,c=>String.fromCharCode(c.charCodeAt(0)-0xFEE0))
    .replace(/[−ー–—]/g,'-').replace(/\\(?:dfrac|tfrac)(?![A-Za-z])/g,'\\frac')
    .replace(/\\lbrack(?![A-Za-z])/g,'[').replace(/\\rbrack(?![A-Za-z])/g,']')
    .replace(/\\(?:left|right|mleft|mright)(?=\s*[()[\]{}|.])/g,'')
    .replace(/\\[,!;: ]/g,'').replace(/\\(?:cdot|times)(?![A-Za-z])/g,'*')
    .replace(/\\div(?![A-Za-z])/g,'/').replace(/\\frac(?![A-Za-z])\s+x/g,'\\frac{x}').replace(/\s+/g,'');
}
function rational(n,d=1n){
  if(d===0n) throw new Error('zero denominator');
  if(d<0n){ n=-n; d=-d; }
  let a=n<0n?-n:n,b=d;
  while(b){ const t=a%b; a=b; b=t; }
  const g=a||1n;
  return {n:n/g,d:d/g};
}
function ratAdd(a,b){ return rational(a.n*b.d+b.n*a.d,a.d*b.d); }
function ratMul(a,b){ return rational(a.n*b.n,a.d*b.d); }
function ratNeg(a){ return {n:-a.n,d:a.d}; }
function ratSame(a,b){ return a.n===b.n&&a.d===b.d; }
function constant(r){ return {a:rational(0n),b:r}; }
function linearAdd(a,b){ return {a:ratAdd(a.a,b.a),b:ratAdd(a.b,b.b)}; }
function linearNeg(v){ return {a:ratNeg(v.a),b:ratNeg(v.b)}; }
function linearMul(a,b){
  if(a.a.n!==0n&&b.a.n!==0n) throw new Error('nonlinear product');
  return {a:ratAdd(ratMul(a.a,b.b),ratMul(a.b,b.a)),b:ratMul(a.b,b.b)};
}
function linearDiv(a,b){
  if(b.a.n!==0n||b.b.n===0n) throw new Error('invalid divisor');
  const inv=rational(b.b.d,b.b.n);
  return {a:ratMul(a.a,inv),b:ratMul(a.b,inv)};
}
// 再帰下降で入力全体を読む。Function/evalや部分一致での式評価はしない。
function parseExpression(source){
  if(!source||source.length>512) return null;
  let pos=0;
  function number(token){
    const [whole,decimal='']=token.split('.');
    return rational(BigInt((whole||'0')+decimal),10n**BigInt(decimal.length));
  }
  function expression(){
    let v=product();
    while(source[pos]==='+'||source[pos]==='-'){
      const op=source[pos++],r=product();
      v=linearAdd(v,op==='-'?linearNeg(r):r);
    }
    return v;
  }
  function product(){
    let v=unary();
    while(pos<source.length){
      const ch=source[pos];
      if(ch==='*'||ch==='/'){
        pos++; const r=unary(); v=ch==='*'?linearMul(v,r):linearDiv(v,r);
      }else if(ch==='x'||ch==='('||ch==='['||ch==='{'||(source.startsWith('\\frac',pos)&&!/[A-Za-z]/.test(source[pos+5]||''))){
        v=linearMul(v,unary());
      }else break;
    }
    return v;
  }
  function unary(){
    if(source[pos]==='+'){ pos++; return unary(); }
    if(source[pos]==='-'){ pos++; return linearNeg(unary()); }
    return atom();
  }
  function group(open,close){
    if(source[pos++]!==open) throw new Error('missing group');
    const v=expression();
    if(source[pos++]!==close) throw new Error('unclosed group');
    return v;
  }
  function fractionArg(){
    if(source[pos]==='{') return group('{','}');
    // TeXの省略表記 \frac12 の各引数は1文字。多桁は中括弧が必要。
    if(/[0-9]/.test(source[pos]||'')) return constant(number(source[pos++]));
    if(source[pos]==='x'){ pos++; return {a:rational(1n),b:rational(0n)}; }
    throw new Error('missing fraction argument');
  }
  function atom(){
    if(source[pos]==='(') return group('(',')');
    if(source[pos]==='[') return group('[',']');
    if(source[pos]==='{') return group('{','}');
    if((source.startsWith('\\frac',pos)&&!/[A-Za-z]/.test(source[pos+5]||''))){
      pos+=5; const numerator=fractionArg(),denominator=fractionArg();
      return linearDiv(numerator,denominator);
    }
    if(source[pos]==='x'){ pos++; return {a:rational(1n),b:rational(0n)}; }
    const m=source.slice(pos).match(/^(?:\d+(?:\.\d*)?|\.\d+)/);
    if(m){ pos+=m[0].length; return constant(number(m[0])); }
    throw new Error('unexpected input');
  }
  try{ const v=expression(); return pos===source.length?v:null; }catch(_){ return null; }
}
function latexToNumber(latex){
  const v=parseExpression(normalizeLatex(latex));
  if(!v||v.a.n!==0n) return NaN;
  const n=Number(v.b.n)/Number(v.b.d);
  return Number.isFinite(n)?n:NaN;
}
function parseLinear(latex){
  const s=normalizeLatex(latex);
  // 問題で指定された y= の左辺も照合し、式の一部だけを拾わない。
  if(!s.startsWith('y=')||s.indexOf('=',2)!==-1) return null;
  return parseExpression(s.slice(2));
}
function equationsEqual(input,expected){
  const actual=parseLinear(input),correct=parseLinear(expected);
  return !!actual&&!!correct&&ratSame(actual.a,correct.a)&&ratSame(actual.b,correct.b);
}

/* ===== レベル選択 ===== */
document.querySelectorAll('.level-btn').forEach(btn=>{
  btn.onclick=()=>{ document.querySelectorAll('.level-btn').forEach(b=>b.classList.remove('active')); btn.classList.add('active'); level=+btn.dataset.level; };
});

/* ===== 履歴 ===== */
function renderHome(){
  const d=loadData();
  $('high-score').textContent=d.high||0;
  const list=$('history-list');
  if(!d.history||!d.history.length){ list.innerHTML='<p class="no-history">まだ記録がないよ！</p>'; return; }
  list.innerHTML=d.history.slice(-20).reverse().map(h=>{
    const pass=h.score>=Math.ceil(h.total*0.8);
    return `<div class="history-item"><span>${h.date} <small>Lv.${h.level}</small></span><span class="${pass?'pass':'fail'}">${h.score}/${h.total} ${pass?'合格':' '}</span></div>`;
  }).join('');
}

/* ===== 入力フィールド生成 ===== */
function buildFields(q){
  const row=$('answer-row'); row.innerHTML=''; fields=[];
  const note=document.querySelector('.input-note');
  if(q.mode==='equation'){
    const wrap=document.createElement('span'); wrap.className='mf-inline eq-mode';
    const mf=document.createElement('math-field'); mf.setAttribute('virtual-keyboard-mode','off');
    wrap.appendChild(mf); row.appendChild(wrap);
    mf.addEventListener('focus',()=>{ lastFocused=mf; });
    mf.addEventListener('keydown',e=>{ if(e.key==='Enter'&&!e.isComposing){ e.preventDefault(); if(!locked) submit(); } },{capture:true});
    forceHalfWidth(mf);
    fields.push(mf); lastFocused=mf;
    delete note.dataset.orig;
    typeset(row); return;
  }
  q.inputs.forEach((inp,i)=>{
    if(inp.before){ const sp=document.createElement('span'); sp.className='ans-fix'; sp.innerHTML=inp.before; row.appendChild(sp); }
    const wrap=document.createElement('span'); wrap.className='mf-inline';
    const mf=document.createElement('math-field'); mf.setAttribute('virtual-keyboard-mode','off'); mf.dataset.i=i;
    wrap.appendChild(mf); row.appendChild(wrap);
    if(inp.after){ const sp=document.createElement('span'); sp.className='ans-fix'; sp.innerHTML=inp.after; row.appendChild(sp); }
    mf.addEventListener('focus',()=>{ lastFocused=mf; });
    mf.addEventListener('keydown',e=>{ if(e.key==='Enter'&&!e.isComposing){ e.preventDefault(); if(!locked) submit(); } },{capture:true});
    forceHalfWidth(mf);
    fields.push(mf);
  });
  lastFocused=fields[0]||null;
  typeset(row);
}
function getVal(mf){ return mf.getValue?mf.getValue('latex'):mf.value; }

/* ===== ヘルパーキー ===== */
document.querySelector('.helper-keys').addEventListener('click',e=>{
  const b=e.target.closest('.hkey'); if(!b||locked) return;
  const f=lastFocused||fields[0]; if(!f) return;
  if(b.dataset.cmd==='frac'){ try{ f.executeCommand(['insert','\\frac{#0}{#?}']); }catch(_){ try{ f.insert('\\frac{#0}{#?}'); }catch(__){} } }
  else if(b.dataset.cmd==='minus'){ try{ f.insert('-'); }catch(_){} }
  else if(b.dataset.cmd==='clear'){ f.value=''; }
  f.focus();
});
function forceHalfWidth(f){
  if(!f) return;
  f.setAttribute('inputmode','latin');
  // IMEの確定文字は式の一部分。compositionendで欄全体を置換すると、
  // 先に入力した y= や係数が消える。確定とカレットはMathLiveに任せ、
  // 全角・半角の差は採点時のnormalizeLatexで吸収する。
  f.addEventListener('focus',()=>{
    f.setAttribute('inputmode','latin');
    const sh=f.shadowRoot; if(sh){ const ta=sh.querySelector('textarea'); if(ta){ ta.setAttribute('inputmode','latin'); ta.setAttribute('autocorrect','off'); ta.setAttribute('lang','en'); } }
  });
}

/* ===== ゲーム進行 ===== */
function startGame(reuse){
  if(!reuse) session=generateSession(level,QN);
  idx=0; score=0; results=[];
  $('level-tag').textContent='Lv.'+level;
  show('quiz'); loadQuestion();
}
function loadQuestion(){
  locked=false; hintStep=0;
  const q=session[idx];
  $('q-counter').textContent=`Q ${idx+1} / ${session.length}`;
  $('progress-fill').style.width=(idx/session.length*100)+'%';
  $('score-display').textContent=score+'点';
  $('question-label').innerHTML=q.label;
  $('question-display').innerHTML=q.display||'';
  $('question-extra').innerHTML=q.extra||'';
  $('feedback-box').className='feedback-box hidden';
  resetHints();
  $('hint-btn').classList.remove('hidden'); $('hint-btn').textContent='💡 ヒント'; $('hint-btn').disabled=false;
  $('submit-btn').classList.remove('hidden'); $('submit-btn').disabled=false;
  $('next-btn').classList.add('hidden');
  buildFields(q);
  setTimeout(()=>{ try{ fields[0].focus(); }catch(_){} },60);
  setTimeout(()=>{ try{ if(window.clearMemo) window.clearMemo(); }catch(_){} },80);
  typeset(screens.quiz);
}

function submit(){
  if(locked) return;
  const q=session[idx];
  if(q.mode==='equation'){
    const val=getVal(fields[0]);
    if(!val||!val.trim()){ flashNote('式を入力してね！'); return; }
    const ok = equationsEqual(val,q.answerLatex);
    finishQuestion(ok,[val]);
    return;
  }
  const userVals=fields.map(getVal);
  if(userVals.some(v=>!v||!v.trim())){ flashNote('全部のマスを入力してね！'); return; }
  const ok = q.answers.every((a,i)=>{
    const v=latexToNumber(userVals[i]);
    return Number.isFinite(v) && Math.abs(v-a)<1e-9;
  });
  finishQuestion(ok, userVals);
}
let noteTimer;
function flashNote(msg){
  const note=document.querySelector('.input-note');
  note.dataset.orig=note.dataset.orig||note.textContent;
  note.textContent=msg; note.style.color='var(--ng)';
  clearTimeout(noteTimer); noteTimer=setTimeout(()=>{ note.textContent=note.dataset.orig; note.style.color=''; },1600);
}
function userEqLatex(q,userVals){
  if(q.mode==='equation') return cleanLatex((userVals&&userVals[0])||'?');
  // before/after に含まれる \( \) を除去し、外側で1回だけ数式化（入れ子で壊れるのを防ぐ）
  return q.inputs.map((inp,i)=>{
    const b=(inp.before||'').replace(/\\[()]/g,'');
    const a=(inp.after||'').replace(/\\[()]/g,'');
    return `${b}${cleanLatex(userVals[i]||'?')}${a}`;
  }).join('');
}
function cleanLatex(s){ return String(s).replace(/\\dfrac/g,'\\frac'); }

function finishQuestion(ok,userVals,gaveUp){
  locked=true;
  const q=session[idx];
  if(ok) score+=20;
  $('score-display').textContent=score+'点';
  results.push({ q, userVals: gaveUp?null:userVals, ok });
  const fb=$('feedback-box');
  fb.className='feedback-box '+(ok?'ok':'ng');
  if(ok){ fb.innerHTML='<div class="fb-row" style="font-weight:700;font-size:2.2vh">⭕ 正解！</div>'; }
  else{
    fb.innerHTML=`<div class="fb-row" style="font-weight:700;font-size:2.2vh">${gaveUp?'🏳️ ギブアップ':'❌ ざんねん…'}</div>
      <div class="fb-row"><span class="fb-label">あなたの解答：</span> \\(${userVals?userEqLatex(q,userVals):'（なし）'}\\)</div>
      <div class="fb-row"><span class="fb-label">正しい答え：</span> \\(${q.answerLatex}\\)</div>
      <div class="fb-row"><span class="fb-label">解き方：</span> ${q.solution}</div>`;
  }
  fb.classList.remove('hidden');
  $('submit-btn').classList.add('hidden'); $('hint-btn').classList.add('hidden');
  $('next-btn').classList.remove('hidden');
  typeset(fb);
  if(ok) try{ confetti({particleCount:60,spread:55,origin:{y:.7}}); }catch(_){}
}

/* ヒント（積み重ね式・右カラム固定） */
const HINT_PLACEHOLDER='<div class="hint-placeholder">💡 ヒントを押すと、ここに順番に出るよ</div>';
function resetHints(){
  const box=$('hint-text');
  // 右カラムは最初から表示（空でもプレースホルダーで埋める）
  box.className='hint-text';
  box.innerHTML=HINT_PLACEHOLDER;
}
function appendHint(html,stepNo,isAnswer){
  const box=$('hint-text');
  box.classList.remove('hidden');
  // 最初のヒントが出たらプレースホルダーを消す
  const ph=box.querySelector('.hint-placeholder');
  if(ph) ph.remove();
  const block=document.createElement('div');
  block.className='hint-step'+(isAnswer?' hint-step--answer':'');
  const label=isAnswer?'答え':('ステップ'+stepNo);
  block.innerHTML='<span class="hint-step-no">'+label+'</span>'
    +'<span class="hint-step-body">'+html+'</span>';
  box.appendChild(block);
  typeset(box);
  box.scrollTop=box.scrollHeight;
}
$('hint-btn').onclick=async()=>{
  if(locked) return;
  const q=session[idx];
  if(hintStep>=q.hints.length-1){
    if(!(await showConfirm({title:'答えを見る？',message:'次のヒントは答えだよ！見ると不正解（ギブアップ）になります。',okText:'見る',danger:true}))) return;
    if(locked) return;
    appendHint(q.hints[q.hints.length-1], hintStep+1, true);
    const cur=fields.map(getVal);
    finishQuestion(false, cur.some(v=>v&&String(v).trim())?cur:null, true); return;
  }
  appendHint(q.hints[hintStep], hintStep+1, false);
  hintStep++;
  if(hintStep>=q.hints.length-1) $('hint-btn').textContent='⚠️ 答えを見る';
};

$('next-btn').onclick=()=>{ idx++; if(idx>=session.length) showResult(); else loadQuestion(); };

/* ===== 結果 ===== */
function showResult(){
  $('progress-fill').style.width='100%'; show('result');
  const total=session.length, max=total*20;
  $('result-score').textContent=`${score} / ${max} 点`;
  const pass=score>=Math.ceil(max*0.8);
  const msgs=pass?['🏆 おにリピ クリア！','🔥 完ぺき！式変形マスター！','⭐ すごい！この調子！']
                 :['📘 もう一回チャレンジ！','💪 おしい！復習しよう','🌱 まちがいは成長のチャンス'];
  $('result-badge').textContent=pick(msgs);
  if(pass) try{ burst(); }catch(_){}
  const d=loadData(); d.high=Math.max(d.high||0,score); d.history=d.history||[];
  d.history.push({ date:new Date().toLocaleString('ja-JP',{month:'numeric',day:'numeric',hour:'2-digit',minute:'2-digit'}), score, total:max, level });
  if(d.history.length>50) d.history=d.history.slice(-50); saveData(d);
  const wrong=results.filter(r=>!r.ok);
  $('review-wrong-btn').classList.toggle('hidden',wrong.length===0);
  $('review-list').innerHTML=results.map((r,i)=>`<div class="review-item ${r.ok?'ok':'ng'}">
      <div class="ri-q">${r.ok?'⭕':'❌'} 第${i+1}問　${r.q.label}</div>
      <div class="ri-ans">あなた: \\(${r.userVals?userEqLatex(r.q,r.userVals):'なし'}\\) ／ 正解: \\(${r.q.answerLatex}\\)</div></div>`).join('');
  typeset($('review-list'));
}
function pick(a){ return a[Math.floor(Math.random()*a.length)]; }
function burst(){ const end=Date.now()+800; (function f(){ confetti({particleCount:5,angle:60,spread:55,origin:{x:0}}); confetti({particleCount:5,angle:120,spread:55,origin:{x:1}}); if(Date.now()<end) requestAnimationFrame(f); })(); }

/* ===== ボタン ===== */
$('quit-btn').onclick=()=>{ showConfirm({title:'ホームに戻る？',message:'いまのチャレンジは記録されません。',okText:'戻る'}).then(ok=>{ if(ok){ renderHome(); show('start'); } }); };
$('submit-btn').onclick=submit;
$('start-btn').onclick=()=>startGame(false);
$('retry-btn').onclick=()=>startGame(false);
$('home-btn').onclick=()=>{ renderHome(); show('start'); };
$('review-wrong-btn').onclick=()=>{
  const wrong=results.filter(r=>!r.ok).map((r,i)=>({ ...r.q, id:i }));
  if(!wrong.length) return;
  session=wrong; idx=0; score=0; results=[]; $('level-tag').textContent='復習'; show('quiz'); loadQuestion();
};
$('reset-btn').onclick=()=>{ showConfirm({title:'履歴を消す？',message:'学習履歴と最高スコアを消すよ。',okText:'消す',danger:true}).then(ok=>{ if(ok){ store.del(STORE_KEY); renderHome(); } }); };

/* ===== 確認モーダル（confirm 置換） ===== */
function showConfirm({title,message,okText='OK',cancelText='キャンセル',danger=false}){
  return new Promise(resolve=>{
    const ov=$('modal-overlay'),card=$('modal-card');
    $('modal-title').textContent=title; $('modal-message').textContent=message;
    $('modal-ok').textContent=okText; $('modal-cancel').textContent=cancelText;
    $('modal-icon').textContent=danger?'⚠️':'❓'; card.classList.toggle('is-danger',danger);
    ov.classList.remove('hidden');
    const done=v=>{ov.classList.add('hidden');cleanup();resolve(v);};
    const onOk=()=>done(true),onCancel=()=>done(false),onBg=e=>{if(e.target===ov)done(false);};
    function cleanup(){$('modal-ok').removeEventListener('click',onOk);$('modal-cancel').removeEventListener('click',onCancel);ov.removeEventListener('click',onBg);}
    $('modal-ok').addEventListener('click',onOk);$('modal-cancel').addEventListener('click',onCancel);ov.addEventListener('click',onBg);
  });
}

/* ===== 手書き計算メモ（Canvas 2D + Pointer Events） ===== */
function initMemo(){
  const canvas=$('memo-canvas'); if(!canvas) return;
  const ctx=canvas.getContext('2d');
  // 書いた線の控え（欄がいちばん大きかったときの大きさで持つ。欄が縮んでも線を失わない）
  const store=document.createElement('canvas'); const sctx=store.getContext('2d');
  let drawing=false, last=null, curDpr=1;
  function setStyle(c,dpr){ c.setTransform(dpr,0,0,dpr,0,0); c.lineWidth=2.5; c.lineCap='round'; c.lineJoin='round'; c.strokeStyle='#334155'; }
  // 欄の見た目の大きさに、内部の大きさを合わせる（大きさが変わったときだけ。clear=true なら必ず消す）
  function fit(clear){
    const r=canvas.getBoundingClientRect();
    if(r.width<=0||r.height<=0) return;
    const dpr=window.devicePixelRatio||1;
    const w=Math.round(r.width*dpr), h=Math.round(r.height*dpr);
    if(!clear&&canvas.width===w&&canvas.height===h&&curDpr===dpr) return;
    if(clear){ store.width=w; store.height=h; }
    else{
      const k=dpr/curDpr;
      const sw=Math.max(Math.round(store.width*k),w), sh=Math.max(Math.round(store.height*k),h);
      if(sw!==store.width||sh!==store.height){
        const tmp=document.createElement('canvas'); tmp.width=store.width; tmp.height=store.height;
        tmp.getContext('2d').drawImage(store,0,0);
        store.width=sw; store.height=sh;
        sctx.drawImage(tmp,0,0,tmp.width*k,tmp.height*k);
      }
    }
    canvas.width=w; canvas.height=h;
    ctx.setTransform(1,0,0,1,0,0); ctx.drawImage(store,0,0);
    curDpr=dpr; setStyle(ctx,dpr); setStyle(sctx,dpr);
  }
  // ペン先の位置（見た目と内部の大きさがずれていても、倍率で補正する）
  function pos(e){
    const r=canvas.getBoundingClientRect();
    const sx=r.width>0?canvas.width/r.width/curDpr:1, sy=r.height>0?canvas.height/r.height/curDpr:1;
    return {x:(e.clientX-r.left)*sx,y:(e.clientY-r.top)*sy};
  }
  function line(c,a,b){ c.beginPath(); c.moveTo(a.x,a.y); c.lineTo(b.x,b.y); c.stroke(); }
  canvas.addEventListener('pointerdown',e=>{ fit(false); drawing=true; last=pos(e); try{canvas.setPointerCapture(e.pointerId);}catch(_){} e.preventDefault(); });
  canvas.addEventListener('pointermove',e=>{ if(!drawing) return; const p=pos(e); line(ctx,last,p); line(sctx,last,p); last=p; e.preventDefault(); });
  const stop=()=>{ drawing=false; last=null; };
  canvas.addEventListener('pointerup',stop); canvas.addEventListener('pointercancel',stop); canvas.addEventListener('pointerleave',stop);
  const wipe=c=>{ c.save(); c.setTransform(1,0,0,1,0,0); c.clearRect(0,0,c.canvas.width,c.canvas.height); c.restore(); };
  $('memo-clear').addEventListener('click',()=>{ wipe(ctx); wipe(sctx); });
  window.addEventListener('resize',()=>fit(false));
  if(window.ResizeObserver){ new ResizeObserver(()=>fit(false)).observe(canvas); }
  // クイズ表示時・問題切替時にサイズを取り直して消す
  window.clearMemo=()=>{ fit(true); };
  fit(true);
}

/* ===== 起動 ===== */
function boot(){ renderHome(); initMemo(); window.addEventListener('load',()=>typeset()); }
if(document.readyState==='loading') window.addEventListener('DOMContentLoaded',boot); else boot();

})();
