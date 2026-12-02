// CDCL v2: watched nogoods, trail-based probing trials, reason minimization, phase saving.
const UNKNOWN=0, FILLED=1, EMPTY=2;
const CAP=1e15;

function verifyGrid(p, grid){
  const {width:W,height:H,rows,cols}=p;
  const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
  for(let y=0;y<H;y++){ const o=[];let r=0; for(let x=0;x<W;x++){ if(grid[y*W+x]===FILLED)r++; else if(r>0){o.push(r);r=0;} } if(r>0)o.push(r); if(!same(o,rows[y])) return false; }
  for(let x=0;x<W;x++){ const o=[];let r=0; for(let y=0;y<H;y++){ if(grid[y*W+x]===FILLED)r++; else if(r>0){o.push(r);r=0;} } if(r>0)o.push(r); if(!same(o,cols[x])) return false; }
  return true;
}

class CDCLSolver {
  constructor(p){
    this.p=p; this.W=p.width; this.H=p.height; this.N=p.width*p.height;
    this.work=0; this.workLimit=Infinity; this.conflicts=0; this.decisions=0; this.restarts=0; this.propagations=0;
    const maxL=Math.max(this.W,this.H);
    let maxK=0; for(const c of [...p.rows,...p.cols]) maxK=Math.max(maxK,c.length);
    this.maxL=maxL;
    this.fwd=new Uint8Array((maxK+1)*(maxL+1));
    this.bwd=new Uint8Array((maxK+1)*(maxL+2));
    this.fwdC=new Float64Array((maxK+1)*(maxL+1));
    this.bwdC=new Float64Array((maxK+1)*(maxL+2));
    this.ePre=new Int32Array(maxL+1); this.fPre=new Int32Array(maxL+1);
    this.fillMark=new Int32Array(maxL+1); this.canEmpty=new Uint8Array(maxL);
    this.fillCnt=new Float64Array(maxL);
    this.lineBuf=new Int8Array(maxL); this.lineOut=new Int8Array(maxL);
    this.grid=new Int8Array(this.N);
    this.assignLevel=new Int32Array(this.N).fill(-1);
    this.reason=new Array(this.N).fill(null);
    this.trail=[];
    this.level=0;
    this.activity=new Float64Array(this.N);
    this.varInc=1;
    this.savedPhase=new Int8Array(this.N).fill(FILLED);
    this.nogoods=[]; this.ngDeleted=[];
    this.watch=[]; for(let i=0;i<2*this.N;i++) this.watch.push([]);
    this.watchQueue=[];
    this.linePlacements=new Float64Array(this.H+this.W);
    this.dirtyRowSet=new Set(); this.dirtyColSet=new Set();
    this.fixedScratch=new Int32Array(maxL);
    this.revRows=p.rows.map(c=>[...c].reverse());
    this.revCols=p.cols.map(c=>[...c].reverse());
    const BW=3;
    this.bReachF=new Uint32Array((maxK+1)*BW);
    this.bStartsF=new Uint32Array(Math.max(maxK,1)*BW);
    this.bReachB=new Uint32Array((maxK+1)*BW);
    this.bStartsB=new Uint32Array(Math.max(maxK,1)*BW);
    this.bE=new Uint32Array(BW); this.bF=new Uint32Array(BW); this.bEorig=new Uint32Array(BW);
    this.bR=[]; for(let i=0;i<7;i++)this.bR.push(new Uint32Array(BW));
    this.bEC=[]; for(let i=0;i<7;i++)this.bEC.push(new Uint32Array(BW));
    this.bTmp=new Uint32Array(BW); this.bTmp2=new Uint32Array(BW); this.bRev=new Uint32Array(BW);
    this.bCanF=new Uint32Array(BW); this.bCanE=new Uint32Array(BW);
    this.bRevLine=new Int8Array(128);
    this.fixedCount=0;
    this.trialLimit=Infinity;
    this.trialCap=120;
  }
  bShl(src,n,out){
    const wordShift=(n/32)|0, bitShift=n%32;
    for(let i=2;i>=0;i--){
      let v=0; const si=i-wordShift;
      if(si>=0){ v=src[si]<<bitShift; if(bitShift&&si>0) v|=src[si-1]>>>(32-bitShift); }
      out[i]=v>>>0;
    }
  }
  bShr(src,n,out){
    const wordShift=(n/32)|0, bitShift=n%32;
    for(let i=0;i<3;i++){
      let v=0; const si=i+wordShift;
      if(si<3){ v=src[si]>>>bitShift; if(bitShift&&si<2) v|=src[si+1]<<(32-bitShift); }
      out[i]=v>>>0;
    }
  }
  bRevBits(src,L,out){
    const rev32=(x)=>{
      x=((x>>>16)|(x<<16))>>>0;
      x=(((x&0xff00ff00)>>>8)|((x&0x00ff00ff)<<8))>>>0;
      x=(((x&0xf0f0f0f0)>>>4)|((x&0x0f0f0f0f)<<4))>>>0;
      x=(((x&0xcccccccc)>>>2)|((x&0x33333333)<<2))>>>0;
      x=(((x&0xaaaaaaaa)>>>1)|((x&0x55555555)<<1))>>>0;
      return x>>>0;
    };
    const tmp=this.bTmp2;
    tmp[0]=rev32(src[2]); tmp[1]=rev32(src[1]); tmp[2]=rev32(src[0]);
    this.bShr(tmp,96-(L+1),out);
  }
  bForward(line,L,clue,reach,starts){
    const k=clue.length;
    const E=this.bE,F=this.bF,R=this.bR,EC=this.bEC,tmp=this.bTmp,tmp2=this.bTmp2;
    E.fill(0); F.fill(0);
    for(let i=0;i<L;i++){
      if(line[i]!==FILLED) E[(i/32)|0]|=(1<<(i%32));
      if(line[i]!==EMPTY) F[(i/32)|0]|=(1<<(i%32));
    }
    R[0].set(F);
    for(let t=1;t<7;t++){ this.bShr(R[t-1],1<<(t-1),tmp); for(let w=0;w<3;w++) R[t][w]=(R[t-1][w]&tmp[w])>>>0; }
    EC[0].set(E);
    for(let t=1;t<7;t++){ this.bShr(EC[t-1],1<<(t-1),tmp); for(let w=0;w<3;w++) EC[t][w]=(EC[t-1][w]&tmp[w])>>>0; }
    const posWord=(L/32)|0;
    const maskLast=(L%32===31)?0xffffffff:(((1<<((L%32)+1))-1)>>>0);
    const closure=(x)=>{
      for(let t=0;t<7;t++){
        for(let w=0;w<3;w++) tmp[w]=(x[w]&EC[t][w])>>>0;
        this.bShl(tmp,1<<t,tmp2);
        for(let w=0;w<3;w++) x[w]=(x[w]|tmp2[w])>>>0;
      }
      for(let w=posWord+1;w<3;w++) x[w]=0;
      x[posWord]&=maskLast;
    };
    const r0=reach.subarray(0,3); r0.fill(0); r0[0]=1; closure(r0);
    for(let j=0;j<k;j++){
      const len=clue[j];
      const rj=reach.subarray(j*3,j*3+3);
      const st=starts.subarray(j*3,j*3+3);
      for(let w=0;w<3;w++) tmp[w]=(rj[w]&E[w])>>>0;
      this.bShl(tmp,1,st);
      if(j===0&&(rj[0]&1)) st[0]|=1;
      tmp2.fill(0xffffffff);
      let off=0;
      for(let t=0;t<7;t++){
        if(len&(1<<t)){ this.bShr(R[t],off,tmp); for(let w=0;w<3;w++) tmp2[w]=(tmp2[w]&tmp[w])>>>0; off+=1<<t; }
      }
      for(let w=0;w<3;w++) st[w]=(st[w]&tmp2[w])>>>0;
      const rn=reach.subarray((j+1)*3,(j+1)*3+3);
      this.bShl(st,len,rn);
      closure(rn);
    }
    const rk=reach.subarray(k*3,k*3+3);
    return ((rk[(L/32)|0]>>>(L%32))&1)===1;
  }
  solveLineB(line,L,clue,out,revClue){
    const k=clue.length;
    if(!this.bForward(line,L,clue,this.bReachF,this.bStartsF)) return false;
    this.bEorig.set(this.bE);
    for(let i=0;i<L;i++) this.bRevLine[i]=line[L-1-i];
    if(!this.bForward(this.bRevLine,L,revClue,this.bReachB,this.bStartsB)) return false;
    const canF=this.bCanF,canE=this.bCanE,tmp=this.bTmp,tmp2=this.bTmp2,rev=this.bRev;
    canF.fill(0); canE.fill(0);
    for(let j=0;j<=k;j++){
      this.bRevBits(this.bReachB.subarray((k-j)*3,(k-j)*3+3),L,rev);
      this.bShr(rev,1,tmp);
      const rF=this.bReachF.subarray(j*3,j*3+3);
      for(let w=0;w<3;w++) canE[w]|=(rF[w]&tmp[w]&this.bEorig[w])>>>0;
    }
    for(let j=0;j<k;j++){
      const len=clue[j];
      this.bRevBits(this.bStartsB.subarray((k-1-j)*3,(k-1-j)*3+3),L,rev);
      this.bShr(rev,len,tmp);
      const st=this.bStartsF.subarray(j*3,j*3+3);
      for(let w=0;w<3;w++) tmp2[w]=(st[w]&tmp[w])>>>0;
      let covered=1;
      for(let w=0;w<3;w++) canF[w]|=tmp2[w];
      while(covered<len){
        const step=Math.min(covered,len-covered);
        this.bShl(tmp2,step,tmp);
        for(let w=0;w<3;w++){ tmp2[w]=(tmp2[w]|tmp[w])>>>0; canF[w]|=tmp2[w]; }
        covered+=step;
      }
    }
    for(let c=0;c<L;c++){
      const f=((canF[(c/32)|0]>>>(c%32))&1)===1;
      const e=((canE[(c/32)|0]>>>(c%32))&1)===1;
      if(!f&&!e) return false;
      out[c]=f&&e?UNKNOWN:f?FILLED:EMPTY;
    }
    return true;
  }
  placementsCount(line,L,clue){
    const k=clue.length, W1=L+1;
    const {fwdC,ePre,fPre}=this;
    fwdC.fill(0,0,(k+1)*W1);
    for(let i=0;i<L;i++){ ePre[i+1]=ePre[i]+(line[i]===EMPTY?1:0); fPre[i+1]=fPre[i]+(line[i]===FILLED?1:0); }
    for(let i=0;i<=L;i++) fwdC[i]=fPre[i]===0?1:0;
    for(let j=1;j<=k;j++){
      const len=clue[j-1], base=j*W1, prev=(j-1)*W1;
      for(let i=1;i<=L;i++){
        let v=0;
        if(line[i-1]!==FILLED) v+=fwdC[base+i-1];
        const s=i-len;
        if(s>=0&&ePre[i]-ePre[s]===0){
          if(j===1) v+=fwdC[s];
          else if(s>=1&&line[s-1]!==FILLED) v+=fwdC[prev+s-1];
        }
        fwdC[base+i]=v>CAP?CAP:v;
      }
    }
    return fwdC[k*W1+L];
  }
  lineProbs(line,L,clue,prob){
    const k=clue.length, W1=L+1, W2=L+2;
    const {fwdC,bwdC,ePre,fPre,fillCnt}=this;
    fwdC.fill(0,0,(k+1)*W1); bwdC.fill(0,0,(k+1)*W2);
    for(let i=0;i<L;i++){ ePre[i+1]=ePre[i]+(line[i]===EMPTY?1:0); fPre[i+1]=fPre[i]+(line[i]===FILLED?1:0); }
    for(let i=0;i<=L;i++) fwdC[i]=fPre[i]===0?1:0;
    for(let j=1;j<=k;j++){
      const len=clue[j-1], base=j*W1, prev=(j-1)*W1;
      for(let i=1;i<=L;i++){
        let v=0;
        if(line[i-1]!==FILLED) v+=fwdC[base+i-1];
        const s=i-len;
        if(s>=0&&ePre[i]-ePre[s]===0){
          if(j===1) v+=fwdC[s];
          else if(s>=1&&line[s-1]!==FILLED) v+=fwdC[prev+s-1];
        }
        fwdC[base+i]=v>CAP?CAP:v;
      }
    }
    const total=fwdC[k*W1+L];
    if(total===0) return 0;
    for(let i=0;i<=L;i++) bwdC[k*W2+i]=fPre[L]-fPre[i]===0?1:0;
    for(let j=k-1;j>=0;j--){
      const len=clue[j], base=j*W2, nxt=(j+1)*W2;
      for(let i=L-1;i>=0;i--){
        let v=0;
        if(line[i]!==FILLED) v+=bwdC[base+i+1];
        const e=i+len;
        if(e<=L&&ePre[e]-ePre[i]===0){
          if(j===k-1) v+=bwdC[k*W2+e];
          else if(e<L&&line[e]!==FILLED) v+=bwdC[nxt+e+1];
        }
        bwdC[base+i]=v>CAP?CAP:v;
      }
    }
    for(let i=0;i<L;i++) fillCnt[i]=0;
    for(let j=0;j<k;j++){
      const len=clue[j];
      for(let s=0;s+len<=L;s++){
        if(ePre[s+len]-ePre[s]!==0) continue;
        const left=j===0?fwdC[s]:(s>=1&&line[s-1]!==FILLED?fwdC[j*W1+s-1]:0);
        if(left===0) continue;
        const e=s+len;
        const right=j===k-1?bwdC[k*W2+e]:(e<L&&line[e]!==FILLED?bwdC[(j+1)*W2+e+1]:0);
        if(right===0) continue;
        let ways=left*right; if(ways>CAP)ways=CAP;
        for(let c=s;c<e;c++){ fillCnt[c]+=ways; if(fillCnt[c]>CAP)fillCnt[c]=CAP; }
      }
    }
    for(let c=0;c<L;c++) prob[c]=Math.min(1,fillCnt[c]/total);
    return total;
  }
  lineFits(line,L,clue){
    let j=0,run=0;
    for(let i=0;i<L;i++){ if(line[i]===FILLED)run++; else if(run>0){ if(clue[j++]!==run)return false; run=0; } }
    if(run>0){ if(clue[j++]!==run)return false; }
    return j===clue.length;
  }
  getLine(li){
    const {W,H}=this,buf=this.lineBuf;
    if(li<H){ const y=li; for(let x=0;x<W;x++)buf[x]=this.grid[y*W+x]; return W; }
    const x=li-H; for(let y=0;y<H;y++)buf[y]=this.grid[y*W+x]; return H;
  }
  clueOf(li){ return li<this.H?this.p.rows[li]:this.p.cols[li-this.H]; }
  assign(cell,value,reasonCells){
    this.fixedCount++;
    this.grid[cell]=value;
    this.assignLevel[cell]=this.level;
    this.reason[cell]=reasonCells;
    this.trail.push(cell);
    this.propagations++;
    // lit that became false:
    this.watchQueue.push(cell*2+(value===FILLED?0:1));
    this.dirtyRowSet.add((cell/this.W)|0);
    this.dirtyColSet.add(cell%this.W);
  }
  // propagate lines in dirty sets; returns null | conflictCells | 'budget'
  propagateLines(){
    const {W,H}=this;
    const buf=this.lineBuf,out=this.lineOut;
    while(this.dirtyRowSet.size||this.dirtyColSet.size){
      const rows=[...this.dirtyRowSet]; this.dirtyRowSet.clear();
      for(const y of rows){
        let unk=0, nf=0;
        for(let x=0;x<W;x++){buf[x]=this.grid[y*W+x]; if(buf[x]===UNKNOWN)unk++; else this.fixedScratch[nf++]=y*W+x;}
        if(unk===0){ if(!this.lineFits(buf,W,this.p.rows[y])) return Array.from(this.fixedScratch.subarray(0,nf)); continue; }
        if(++this.work>this.workLimit||this.work>this.trialLimit) return 'budget';
        if(!this.solveLineB(buf,W,this.p.rows[y],out,this.revRows[y])) return Array.from(this.fixedScratch.subarray(0,nf));
        let reasonArr=null;
        for(let x=0;x<W;x++) if(out[x]!==buf[x]){
          if(!reasonArr) reasonArr=Array.from(this.fixedScratch.subarray(0,nf));
          this.assign(y*W+x,out[x],reasonArr);
        }
      }
      const cols=[...this.dirtyColSet]; this.dirtyColSet.clear();
      for(const x of cols){
        let unk=0, nf=0;
        for(let y=0;y<H;y++){buf[y]=this.grid[y*W+x]; if(buf[y]===UNKNOWN)unk++; else this.fixedScratch[nf++]=y*W+x;}
        if(unk===0){ if(!this.lineFits(buf,H,this.p.cols[x])) return Array.from(this.fixedScratch.subarray(0,nf)); continue; }
        if(++this.work>this.workLimit||this.work>this.trialLimit) return 'budget';
        if(!this.solveLineB(buf,H,this.p.cols[x],out,this.revCols[x])) return Array.from(this.fixedScratch.subarray(0,nf));
        let reasonArr=null;
        for(let y=0;y<H;y++) if(out[y]!==buf[y]){
          if(!reasonArr) reasonArr=Array.from(this.fixedScratch.subarray(0,nf));
          this.assign(y*W+x,out[y],reasonArr);
        }
      }
    }
    return null;
  }
  litState(lit){
    const cell=lit>>1, val=(lit&1)?EMPTY:FILLED;
    const gv=this.grid[cell];
    if(gv===UNKNOWN) return 0;
    return gv===val?1:-1;
  }
  // process watched nogoods; returns null | conflictCells
  processWatches(){
    while(this.watchQueue.length){
      const litFalse=this.watchQueue.pop();
      const watchers=this.watch[litFalse];
      let wi=0;
      while(wi<watchers.length){
        const ngIdx=watchers[wi];
        if(this.ngDeleted[ngIdx]){ watchers.splice(wi,1); continue; }
        const ng=this.nogoods[ngIdx];
        // ensure ng[1] is the false watched lit
        if(ng[0]===litFalse){ ng[0]=ng[1]; ng[1]=litFalse; }
        if(ng[1]!==litFalse){ wi++; continue; } // stale entry (shouldn't happen)
        const other=ng[0];
        const os=this.litState(other);
        if(os===1){ wi++; continue; } // satisfied (nogood not violated... other true means nogood's lit true: nogood satisfied? nogood = clause of negated lits: clause satisfied if any lit false. other true => clause not satisfied by other; but watch scheme: if other watched lit is true, clause may still be unit/conflict only when both watched false... standard: if other is true, we cannot conclude; keep watching. Actually for clause (¬l1∨¬l2∨...): watched lits are l1,l2 (the nogood lits). Clause is unit when all but one lit are true... Let me use clause semantics: clause C = OR over ng of (lit is false). Watched: two lits whose falsity would satisfy... Standard watched-literal for clause: watch two literals of clause (here clause literals are ¬ng[i]). When a watched clause-literal becomes false (i.e., ng lit becomes true), process. Our watchQueue triggers on ng-lit becoming FALSE (clause-lit becoming true = clause satisfied) — wrong direction!
        wi++;
      }
    }
    return null;
  }
  expandToDecisions(cells){
    const decisions=new Set();
    const visited=new Set();
    const stack=[...cells];
    while(stack.length){
      const c=stack.pop();
      if(visited.has(c)) continue;
      visited.add(c);
      if(this.assignLevel[c]<=0) continue;
      const r=this.reason[c];
      if(r===null||r===undefined) decisions.add(c);
      else for(const a of r) stack.push(a);
    }
    return decisions;
  }
  bump(cell,amt=1){ this.activity[cell]+=amt*this.varInc; if(this.activity[cell]>1e100){ for(let i=0;i<this.N;i++)this.activity[i]*=1e-100; this.varInc*=1e-100; } }
  countFixed(){ return this.fixedCount; }
  unassignTo(targetLevel,savePhase=true){
    while(this.trail.length){
      const cell=this.trail[this.trail.length-1];
      if(this.assignLevel[cell]<=targetLevel) break;
      this.trail.pop();
      this.fixedCount--;
      if(savePhase) this.savedPhase[cell]=this.grid[cell];
      this.grid[cell]=UNKNOWN;
      this.assignLevel[cell]=-1;
      this.reason[cell]=null;
    }
    this.level=targetLevel;
    this.watchQueue.length=0;
    this.dirtyRowSet.clear(); this.dirtyColSet.clear();
  }
  undoToTrail(trailLen){
    while(this.trail.length>trailLen){
      const cell=this.trail.pop();
      this.fixedCount--;
      this.grid[cell]=UNKNOWN;
      this.assignLevel[cell]=-1;
      this.reason[cell]=null;
    }
    this.watchQueue.length=0;
    this.dirtyRowSet.clear(); this.dirtyColSet.clear();
  }
  addNogood(lits){
    if(lits.length===0) return;
    const ng=Int32Array.from(lits);
    const idx=this.nogoods.length;
    this.nogoods.push(ng); this.ngDeleted.push(false);
    if(ng.length===1){ this.watch[ng[0]].push(idx); }
    else { this.watch[ng[0]].push(idx); this.watch[ng[1]].push(idx); }
  }
  // NOTE: watch semantics fixed in propagateAll below (process on lit becoming TRUE).
  processWatches2(){
    // watchQueue holds lits that became TRUE (nogood lits). Clause = OR of (lit false).
    while(this.watchQueue.length){
      const litTrue=this.watchQueue.pop();
      const watchers=this.watch[litTrue];
      let wi=0;
      while(wi<watchers.length){
        const ngIdx=watchers[wi];
        if(this.ngDeleted[ngIdx]){ watchers.splice(wi,1); continue; }
        const ng=this.nogoods[ngIdx];
        if(ng.length===1){
          // unit nogood: its lit true => conflict
          return [ng[0]>>1];
        }
        if(ng[0]===litTrue){ ng[0]=ng[1]; ng[1]=litTrue; }
        if(ng[1]!==litTrue){ wi++; continue; }
        const other=ng[0];
        const os=this.litState(other);
        if(os===-1){ wi++; continue; } // other lit false => clause satisfied
        // find replacement watch: lit not true
        let found=-1;
        for(let i=2;i<ng.length;i++){ if(this.litState(ng[i])!==1){ found=i; break; } }
        if(found>=0){
          const tmp=ng[1]; ng[1]=ng[found]; ng[found]=tmp;
          watchers.splice(wi,1);
          this.watch[ng[1]].push(ngIdx);
          continue;
        }
        // all other lits true: unit or conflict on 'other'
        if(os===0){
          const cell=other>>1, val=(other&1)?EMPTY:FILLED;
          const reason=[];
          for(let i=1;i<ng.length;i++) reason.push(ng[i]>>1);
          this.assign(cell,val===FILLED?EMPTY:FILLED,reason);
          wi++;
        } else {
          // other true => conflict
          const cells=[]; for(let i=0;i<ng.length;i++) cells.push(ng[i]>>1);
          return cells;
        }
      }
    }
    return null;
  }
  propagateAll(){
    while(true){
      const r=this.propagateLines();
      if(r==='budget') return 'budget';
      if(r) return r;
      const w=this.processWatches2();
      if(w) return w;
      if(this.dirtyRowSet.size===0&&this.dirtyColSet.size===0&&this.watchQueue.length===0) return null;
    }
  }
  // trail-based trial
  trial(cell,value){
    const checkpoint=this.trail.length;
    const savedLevel=this.level;
    this.level=savedLevel+1;
    this.trialLimit=this.work+this.trialCap;
    this.assign(cell,value,null);
    const r=this.propagateAll();
    this.trialLimit=Infinity;
    if(r==='budget'){
      if(this.work>this.workLimit){ this.undoToTrail(checkpoint); this.level=savedLevel; return {status:'budget'}; }
      const fixed=this.countFixed();
      this.undoToTrail(checkpoint); this.level=savedLevel;
      return {status:'stuck',fixedCount:fixed};
    }
    if(r){
      const dec=this.expandToDecisions(r);
      this.undoToTrail(checkpoint); this.level=savedLevel;
      return {status:'contradiction',decisions:dec};
    }
    const fixed=this.countFixed();
    const unk=this.N-fixed;
    if(unk===0){
      const ok=verifyGrid(this.p,this.grid);
      const g=ok?this.grid.slice():null;
      this.undoToTrail(checkpoint); this.level=savedLevel;
      return ok?{status:'solved',grid:g}:{status:'contradiction',decisions:new Set([cell])};
    }
    this.undoToTrail(checkpoint); this.level=savedLevel;
    return {status:'stuck',fixedCount:fixed};
  }
  probeRound(K){
    const cand=[];
    for(let i=0;i<this.N;i++) if(this.grid[i]===UNKNOWN) cand.push(i);
    const gains=new Map();
    const n=Math.min(K,cand.length);
    if(n<cand.length){
      // quickselect top-n by activity
      let lo=0,hi=cand.length-1;
      while(lo<hi){
        const piv=this.activity[cand[(lo+hi)>>1]];
        let i=lo,j=hi;
        while(i<=j){
          while(this.activity[cand[i]]>piv)i++;
          while(this.activity[cand[j]]<piv)j--;
          if(i<=j){ const t=cand[i];cand[i]=cand[j];cand[j]=t;i++;j--; }
        }
        if(n<=j) hi=j; else if(n>=i) lo=i; else break;
      }
      cand.length=n;
    }
    cand.sort((a,b)=>this.activity[b]-this.activity[a]||a-b);
    const fixedBefore=this.countFixed();
    for(let ci=0;ci<n;ci++){
      const cell=cand[ci];
      if(this.grid[cell]!==UNKNOWN) continue;
      if(this.work>this.workLimit) return 'budget';
      const firstVal=this.savedPhase[cell];
      const otherVal=firstVal===FILLED?EMPTY:FILLED;
      const a=this.trial(cell,firstVal);
      if(a.status==='budget') return 'budget';
      if(a.status==='solved'){ this.grid.set(a.grid); return 'solved'; }
      if(a.status==='contradiction'){
        const reason=[...a.decisions].filter(c=>c!==cell);
        for(const c of a.decisions) this.bump(c);
        this.assign(cell,otherVal,reason);
        const r=this.propagateAll();
        if(r==='budget') return 'budget';
        if(r) return {conflict:r};
        continue;
      }
      const b=this.trial(cell,otherVal);
      if(b.status==='budget') return 'budget';
      if(b.status==='solved'){ this.grid.set(b.grid); return 'solved'; }
      if(b.status==='contradiction'){
        const reason=[...b.decisions].filter(c=>c!==cell);
        for(const c of b.decisions) this.bump(c);
        this.assign(cell,firstVal,reason);
        const r=this.propagateAll();
        if(r==='budget') return 'budget';
        if(r) return {conflict:r};
        continue;
      }
      const gainA=a.fixedCount-fixedBefore, gainB=b.fixedCount-fixedBefore;
      gains.set(cell,{min:Math.min(gainA,gainB),sum:gainA+gainB});
      this.bump(cell,Math.min(gainA,gainB)*0.1);
    }
    return {gains};
  }
  // recursive minimization: can lit cell c be removed from decision set D?
  litImplied(c, Dset, memo, stack){
    // c is a decision cell; check if its assignment is implied by Dset\{c} via reasons... decisions have no reasons.
    // Minimization applies to propagated lits in conflict expansion; here D contains decisions only.
    return false;
  }
  // 1-UIP analysis: returns {clauseCells (asserting first), backLevel}
  analyze(conflictCells){
    const seen=new Set();
    const clause=[-1]; // placeholder for asserting cell
    let pathC=0;
    let p=-1;
    let idx=this.trail.length-1;
    let lits=conflictCells;
    do{
      for(const c of lits){
        if(c===p) continue;
        if(this.assignLevel[c]<=0) continue;
        if(seen.has(c)) continue;
        seen.add(c);
        this.bump(c);
        if(this.assignLevel[c]>=this.level) pathC++;
        else clause.push(c);
      }
      while(idx>=0&&!seen.has(this.trail[idx])) idx--;
      if(idx<0) break;
      p=this.trail[idx--];
      seen.delete(p);
      pathC--;
      lits=this.reason[p]||[];
    }while(pathC>0);
    clause[0]=p;
    let backLevel=0;
    for(let i=1;i<clause.length;i++) backLevel=Math.max(backLevel,this.assignLevel[clause[i]]);
    return {clause,backLevel};
  }
  handleConflict(conflictCells){
    this.conflicts++;
    this.varInc*=1/0.95;
    if(this.level===0){
      // conflict at level 0: check if truly unsat (should not happen for solvable puzzles)
      const D=this.expandToDecisions(conflictCells);
      if(D.size===0) return 'unsat';
    }
    const {clause,backLevel}=this.analyze(conflictCells);
    const assertCell=clause[0];
    if(assertCell<0){
      const D=this.expandToDecisions(conflictCells);
      if(D.size===0) return 'unsat';
      // fallback: decision expansion backjump
      let dstar=-1,dl=-1;
      for(const c of D){ if(this.assignLevel[c]>dl){dl=this.assignLevel[c];dstar=c;} }
      const dv=this.grid[dstar];
      let bl=0; for(const c of D){ if(c!==dstar) bl=Math.max(bl,this.assignLevel[c]); }
      const ng=[...D].map(c=>c*2+(this.grid[c]===FILLED?0:1));
      ng.sort((a,b)=>((a>>1)===dstar?-1:(b>>1)===dstar?1:this.assignLevel[b>>1]-this.assignLevel[a>>1]));
      if(ng.length<=200) this.addNogood(ng);
      this.unassignTo(bl);
      this.assign(dstar,dv===FILLED?EMPTY:FILLED,[...D].filter(c=>c!==dstar));
      return null;
    }
    const assertVal=this.grid[assertCell];
    // recursive minimization of clause[1..]
    const clauseSet=new Set(clause);
    const memo=new Map();
    const removable=(c,seen)=>{
      if(this.assignLevel[c]<=0) return true;
      if(clauseSet.has(c)) return true;
      if(memo.has(c)) return memo.get(c);
      if(seen.has(c)) return false;
      const r=this.reason[c];
      if(!r){ memo.set(c,false); return false; }
      seen.add(c);
      let ok=true;
      for(const a of r){ if(!removable(a,seen)){ ok=false; break; } }
      seen.delete(c);
      memo.set(c,ok);
      return ok;
    };
    const restAll=clause.slice(1);
    const rest=restAll.filter(c=>{
      const r=this.reason[c];
      if(!r) return true;
      // removable if all antecedents are in clause or removable
      const seen=new Set([c]);
      for(const a of r){ if(a===c) continue; if(!removable(a,seen)) return true; }
      return false;
    }).sort((a,b)=>this.assignLevel[b]-this.assignLevel[a]);
    this.lastClauseLen=rest.length+1;
    const ng=[assertCell*2+(assertVal===FILLED?0:1), ...rest.map(c=>c*2+(this.grid[c]===FILLED?0:1))];
    if(ng.length<=200) this.addNogood(ng);
    if(this.nogoods.length>40000){
      const idxs=this.nogoods.map((g,i)=>[g.length,i]).filter(([,i])=>!this.ngDeleted[i]).sort((a,b)=>b[0]-a[0]);
      const delCount=Math.floor(idxs.length/2);
      for(let i=0;i<delCount;i++) this.ngDeleted[idxs[i][1]]=true;
    }
    let bl2=0; for(const c of rest) bl2=Math.max(bl2,this.assignLevel[c]);
    this.unassignTo(bl2);
    this.assign(assertCell, assertVal===FILLED?EMPTY:FILLED, rest);
    return null;
  }
  luby(i){
    let k=1;
    while(true){
      if(i===(1<<k)-1) return 1<<(k-1);
      if(i<(1<<k)-1){ i=i-(1<<(k-1))+1; k=1; continue; }
      k++;
    }
  }
  refreshCountsAndPhases(){
    const NL=this.H+this.W;
    const probs=[];
    for(let li=0;li<NL;li++){
      const L=this.getLine(li);
      let unk=0; for(let i=0;i<L;i++) if(this.lineBuf[i]===UNKNOWN)unk++;
      if(unk===0){ this.linePlacements[li]=1; probs.push(null); continue; }
      const pr=new Float64Array(L);
      this.work+=2;
      this.linePlacements[li]=this.lineProbs(this.lineBuf,L,this.clueOf(li),pr);
      probs.push(pr);
    }
    for(let i=0;i<this.N;i++){
      if(this.grid[i]!==UNKNOWN) continue;
      const y=(i/this.W)|0,x=i%this.W;
      const pr=probs[y]?probs[y][x]:0.5;
      const pc=probs[this.H+x]?probs[this.H+x][y]:0.5;
      const prob=(pr+pc)/2;
      this.savedPhase[i]=prob>=0.5?FILLED:EMPTY;
      this.activity[i]=1/Math.log2(2+Math.min(this.linePlacements[y],this.linePlacements[this.H+x]));
    }
  }
  rootStage(){
    for(let y=0;y<this.H;y++)this.dirtyRowSet.add(y);
    for(let x=0;x<this.W;x++)this.dirtyColSet.add(x);
    let r=this.propagateAll();
    if(r) return r==='budget'?'budget':'contradiction';
    this.refreshCountsAndPhases();
    for(let round=0;round<40;round++){
      const before=this.countFixed();
      const pr=this.probeRound(100000);
      if(pr==='solved') return 'solved';
      if(pr==='budget') return 'budget';
      if(pr.conflict){
        const h=this.handleConflict(pr.conflict);
        if(h==='unsat') return 'contradiction';
        r=this.propagateAll();
        if(r==='budget') return 'budget';
        if(r){ const h2=this.handleConflict(r); if(h2==='unsat') return 'contradiction'; }
      }
      if(this.countFixed()===before) break;
      if(this.work>this.workLimit) return 'budget';
    }
    this.refreshCountsAndPhases();
    return 'stuck';
  }
  setPhasesFromGrid(g){
    for(let i=0;i<this.N;i++){
      if(this.grid[i]!==UNKNOWN) continue;
      this.savedPhase[i]=g[i];
    }
  }
  cdclLoop(){
    let r=null;
    let restartIdx=this._restartIdx||0, conflictsAtRestart=this._conflictsAtRestart||0;
    while(this.work<=this.workLimit){
      const unk=this.N-this.fixedCount;
      if(unk===0){
        if(verifyGrid(this.p,this.grid)) return 'solved';
        const h=this.handleConflict([...this.trail]);
        if(h==='unsat') return 'contradiction';
        r=this.propagateAll();
        if(r==='budget') break;
        if(r){ const h2=this.handleConflict(r); if(h2==='unsat') return 'contradiction'; }
        continue;
      }
      let gains=null;
      let conflicted=false;
      for(let round=0;round<this.probeRounds;round++){
        const before=this.countFixed();
        const pr=this.probeRound(this.probeK);
        if(pr==='solved') return 'solved';
        if(pr==='budget') return 'budget';
        if(pr.conflict){
          const h=this.handleConflict(pr.conflict);
          if(h==='unsat') return 'contradiction';
          r=this.propagateAll();
          if(r==='budget') return 'budget';
          if(r){ const h2=this.handleConflict(r); if(h2==='unsat') return 'contradiction'; }
          conflicted=true;
          break;
        }
        gains=pr.gains;
        if(this.countFixed()===before) break;
      }
      if(conflicted) continue;
      if(this.conflicts-conflictsAtRestart>=this.luby(restartIdx+1)*this.restartBase){
        restartIdx++; conflictsAtRestart=this.conflicts; this.restarts++;
        this._restartIdx=restartIdx; this._conflictsAtRestart=conflictsAtRestart;
        this.unassignTo(0);
        r=this.propagateAll();
        if(r==='budget') break;
        if(r){ const h=this.handleConflict(r); if(h==='unsat') return 'contradiction'; }
        continue;
      }
      let bestCell=-1,bestScore=-Infinity;
      for(let i=0;i<this.N;i++){
        if(this.grid[i]!==UNKNOWN)continue;
        let score=this.activity[i];
        if(gains&&gains.has(i)){ const g=gains.get(i); score+=g.min*2+g.sum*0.2; }
        if(score>bestScore){bestScore=score;bestCell=i;}
      }
      if(bestCell<0) break;
      this.level++;
      this.decisions++;
      this.assign(bestCell,this.savedPhase[bestCell],null);
      r=this.propagateAll();
      if(r==='budget') break;
      if(r){
        const h=this.handleConflict(r);
        if(h==='unsat') return 'contradiction';
        r=this.propagateAll();
        if(r==='budget') break;
        if(r){ const h2=this.handleConflict(r); if(h2==='unsat') return 'contradiction'; }
      }
    }
    this._restartIdx=restartIdx; this._conflictsAtRestart=conflictsAtRestart;
    return this.work>this.workLimit?'budget':'stuck';
  }
  solve(workLimit,opts={}){
    this.workLimit=workLimit;
    this.probeK=opts.probeK??16;
    this.probeRounds=opts.probeRounds??1;
    this.restartBase=opts.restartBase??300;
    this.trialCap=opts.trialCap??120;
    const rs=this.rootStage();
    if(rs==='solved') return {solution:this.grid.slice(),work:this.work,conflicts:this.conflicts,decisions:this.decisions,restarts:this.restarts};
    if(rs!=='stuck') return {solution:null,work:this.work,conflicts:this.conflicts,decisions:this.decisions,restarts:this.restarts};
    if(opts.lsGrid) this.setPhasesFromGrid(opts.lsGrid);
    const st=this.cdclLoop();
    if(st==='solved') return {solution:this.grid.slice(),work:this.work,conflicts:this.conflicts,decisions:this.decisions,restarts:this.restarts};
    return {solution:null,work:this.work,conflicts:this.conflicts,decisions:this.decisions,restarts:this.restarts};
  }
}
function mulberry(seed){ let a=seed>>>0; return ()=>{ a|=0; a=a+0x6D2B79F5|0; let t=Math.imul(a^a>>>15,1|a); t=t+Math.imul(t^t>>>7,61|t)^t; return ((t^t>>>14)>>>0)/4294967296; }; }

class LineDP {
  constructor(clue, L){
    this.clue=clue; this.L=L; this.k=clue.length;
    const off=new Int32Array(this.k+2);
    for(let j=0;j<=this.k;j++) off[j+1]=off[j]+((j<this.k?clue[j]:0)+1);
    this.off=off; this.S=off[this.k+1];
    this.f=new Float64Array((L+1)*this.S);
    this.b=new Float64Array((L+1)*this.S);
    this.eNext=new Int32Array(this.S).fill(-1);
    this.fNext=new Int32Array(this.S).fill(-1);
    for(let j=0;j<=this.k;j++){
      const maxr=j<this.k?clue[j]:0;
      for(let r=0;r<=maxr;r++){
        const st=off[j]+r;
        if(r===0) this.eNext[st]=off[j]+0;
        else if(j<this.k&&r===clue[j]) this.eNext[st]=off[j+1]+0;
        if(j<this.k&&r<clue[j]) this.fNext[st]=off[j]+r+1;
      }
    }
    this.endSt=off[this.k]+0;
    this.endSt2=this.k>0?off[this.k-1]+clue[this.k-1]:-1;
    this.choice=new Int8Array((L+1)*this.S);
    this.prevS=new Int32Array((L+1)*this.S);
  }
  cost(cur, lockVal){
    const {L,S,f,eNext,fNext,endSt,endSt2}=this;
    const INF=1e9;
    f.fill(INF,0,(L+1)*S);
    f[0]=0;
    for(let i=0;i<L;i++){
      const lv=lockVal?lockVal[i]:-1;
      const base=i*S, nb=(i+1)*S;
      const cFill=cur[i]===EMPTY?1:0, cEmpty=cur[i]===FILLED?1:0;
      for(let st=0;st<S;st++){
        const v=f[base+st]; if(v>=INF)continue;
        if(lv!==FILLED){ const ns=eNext[st]; if(ns>=0){ const c=v+cEmpty; if(c<f[nb+ns])f[nb+ns]=c; } }
        if(lv!==EMPTY){ const ns=fNext[st]; if(ns>=0){ const c=v+cFill; if(c<f[nb+ns])f[nb+ns]=c; } }
      }
    }
    let tot=f[L*S+endSt];
    if(endSt2>=0) tot=Math.min(tot,f[L*S+endSt2]);
    return tot;
  }
  costs(cur, lockVal, costF, costE){
    const {L,S,f,b,eNext,fNext,endSt,endSt2}=this;
    const INF=1e9;
    f.fill(INF,0,(L+1)*S); b.fill(INF,0,(L+1)*S);
    f[0]=0;
    for(let i=0;i<L;i++){
      const lv=lockVal?lockVal[i]:-1;
      const base=i*S, nb=(i+1)*S;
      const cFill=cur[i]===EMPTY?1:0, cEmpty=cur[i]===FILLED?1:0;
      for(let st=0;st<S;st++){
        const v=f[base+st]; if(v>=INF)continue;
        if(lv!==FILLED){ const ns=eNext[st]; if(ns>=0){ const c=v+cEmpty; if(c<f[nb+ns])f[nb+ns]=c; } }
        if(lv!==EMPTY){ const ns=fNext[st]; if(ns>=0){ const c=v+cFill; if(c<f[nb+ns])f[nb+ns]=c; } }
      }
    }
    b[L*S+endSt]=0; if(endSt2>=0)b[L*S+endSt2]=0;
    for(let i=L-1;i>=0;i--){
      const lv=lockVal?lockVal[i]:-1;
      const base=i*S, nb=(i+1)*S;
      const cFill=cur[i]===EMPTY?1:0, cEmpty=cur[i]===FILLED?1:0;
      for(let st=0;st<S;st++){
        let best=INF;
        if(lv!==FILLED){ const ns=eNext[st]; if(ns>=0){ const c=cEmpty+b[nb+ns]; if(c<best)best=c; } }
        if(lv!==EMPTY){ const ns=fNext[st]; if(ns>=0){ const c=cFill+b[nb+ns]; if(c<best)best=c; } }
        b[base+st]=best;
      }
    }
    for(let i=0;i<L;i++){
      const lv=lockVal?lockVal[i]:-1;
      const base=i*S, nb=(i+1)*S;
      const cFill=cur[i]===EMPTY?1:0, cEmpty=cur[i]===FILLED?1:0;
      let cf=INF,ce=INF;
      for(let st=0;st<S;st++){
        const fv=f[base+st]; if(fv>=INF)continue;
        if(lv!==EMPTY){ const ns=fNext[st]; if(ns>=0){ const c=fv+cFill+b[nb+ns]; if(c<cf)cf=c; } }
        if(lv!==FILLED){ const ns=eNext[st]; if(ns>=0){ const c=fv+cEmpty+b[nb+ns]; if(c<ce)ce=c; } }
      }
      costF[i]=cf; costE[i]=ce;
    }
    let tot=f[L*S+endSt]; if(endSt2>=0) tot=Math.min(tot,f[L*S+endSt2]);
    return tot;
  }
  place(lockVal, wF, wE, out){
    const {L,S,f,eNext,fNext,endSt,endSt2,choice,prevS}=this;
    const INF=1e18;
    f.fill(INF,0,(L+1)*S);
    f[0]=0;
    for(let i=0;i<L;i++){
      const lv=lockVal?lockVal[i]:-1;
      const base=i*S, nb=(i+1)*S;
      for(let st=0;st<S;st++){
        const v=f[base+st]; if(v>=INF)continue;
        if(lv!==FILLED){ const ns=eNext[st]; if(ns>=0){ const c=v+wE[i]; if(c<f[nb+ns]){f[nb+ns]=c; choice[nb+ns]=EMPTY; prevS[nb+ns]=st;} } }
        if(lv!==EMPTY){ const ns=fNext[st]; if(ns>=0){ const c=v+wF[i]; if(c<f[nb+ns]){f[nb+ns]=c; choice[nb+ns]=FILLED; prevS[nb+ns]=st;} } }
      }
    }
    let st=endSt;
    if(endSt2>=0&&f[L*S+endSt2]<f[L*S+st]) st=endSt2;
    if(f[L*S+st]>=INF) return false;
    for(let i=L;i>=1;i--){ out[i-1]=choice[i*S+st]; st=prevS[i*S+st]; }
    return true;
  }
}

function solveLS(p, locked, opts={}){
  const W=p.width,H=p.height;
  const rng=mulberry(opts.seed??12345);
  const maxSteps=opts.maxSteps??400000;
  const rowDP=p.rows.map(c=>new LineDP(c,W));
  const colDP=p.cols.map(c=>new LineDP(c,H));
  const grid=new Int8Array(W*H);
  const maxL=Math.max(W,H);
  const cur=new Int8Array(maxL), out=new Int8Array(maxL), lockArr=new Int8Array(maxL);
  const wF=new Float64Array(maxL), wE=new Float64Array(maxL);
  const rowLock=(y)=>{ for(let x=0;x<W;x++){ const v=locked[y*W+x]; lockArr[x]=v===UNKNOWN?-1:v; } return lockArr; };
  const colLock=(x)=>{ for(let y=0;y<H;y++){ const v=locked[y*W+x]; lockArr[y]=v===UNKNOWN?-1:v; } return lockArr; };
  const getRow=(y)=>{ for(let x=0;x<W;x++)cur[x]=grid[y*W+x]; return cur; };
  const getCol=(x)=>{ for(let y=0;y<H;y++)cur[y]=grid[y*W+x]; return cur; };
  const rowCostArr=new Float64Array(H), colCostArr=new Float64Array(W);
  const rowCF=[],rowCE=[],colCF=[],colCE=[];
  for(let y=0;y<H;y++){rowCF.push(new Float64Array(W));rowCE.push(new Float64Array(W));}
  for(let x=0;x<W;x++){colCF.push(new Float64Array(H));colCE.push(new Float64Array(H));}
  const rowDirty=new Uint8Array(H).fill(1), colDirty=new Uint8Array(W).fill(1);
  const refreshRow=(y)=>{ rowCostArr[y]=rowDP[y].costs(getRow(y),rowLock(y),rowCF[y],rowCE[y]); rowDirty[y]=0; };
  const refreshCol=(x)=>{ colCostArr[x]=colDP[x].costs(getCol(x),colLock(x),colCF[x],colCE[x]); colDirty[x]=0; };
  const refreshAll=()=>{ let t=0; for(let y=0;y<H;y++){refreshRow(y);t+=rowCostArr[y];} for(let x=0;x<W;x++){refreshCol(x);t+=colCostArr[x];} return t; };
  // init rows
  for(let y=0;y<H;y++){ wF.fill(0); wE.fill(0); rowDP[y].place(rowLock(y),wF,wE,out); for(let x=0;x<W;x++)grid[y*W+x]=out[x]; }
  let cost=refreshAll();
  let best=cost, bestGrid=grid.slice();
  const flipDelta=(cell)=>{
    const y=(cell/W)|0,x=cell%W;
    const old=grid[cell], nw=old===FILLED?EMPTY:FILLED;
    const fcRnew=nw===FILLED?rowCF[y][x]:rowCE[y][x];
    const fcRold=old===FILLED?rowCF[y][x]:rowCE[y][x];
    const fcCnew=nw===FILLED?colCF[x][y]:colCE[x][y];
    const fcCold=old===FILLED?colCF[x][y]:colCE[x][y];
    const dR=Math.min(fcRnew-1,fcRold+1)-rowCostArr[y];
    const dC=Math.min(fcCnew-1,fcCold+1)-colCostArr[x];
    return dR+dC;
  };
  const doFlip=(cell)=>{
    const y=(cell/W)|0,x=cell%W;
    grid[cell]=grid[cell]===FILLED?EMPTY:FILLED;
    const oldCost=rowCostArr[y]+colCostArr[x];
    refreshRow(y); refreshCol(x);
    cost+= (rowCostArr[y]+colCostArr[x])-oldCost;
  };
  const lineMove=(isRow,idx,T)=>{
    // returns true if accepted
    if(isRow){
      const y=idx;
      for(let x=0;x<W;x++) if(colDirty[x]) refreshCol(x);
      for(let x=0;x<W;x++){ wF[x]=colCF[x][y]; wE[x]=colCE[x][y]; }
      const oldRow=Int8Array.from(getRow(y).subarray(0,W));
      rowDP[y].place(rowLock(y),wF,wE,out);
      let delta=-rowCostArr[y];
      const changed=[];
      for(let x=0;x<W;x++) if(out[x]!==oldRow[x]){ grid[y*W+x]=out[x]; changed.push(x); }
      const newCosts=new Map();
      for(const x of changed){ const nc=colDP[x].cost(getCol(x),colLock(x)); newCosts.set(x,nc); delta+=nc-colCostArr[x]; }
      if(delta<=0||rng()<Math.exp(-delta/T)){
        rowCostArr[y]=0; rowDirty[y]=1;
        for(const x of changed){ colCostArr[x]=newCosts.get(x); colDirty[x]=1; }
        cost+=delta;
        return true;
      }
      for(let x=0;x<W;x++) grid[y*W+x]=oldRow[x];
      return false;
    } else {
      const x=idx;
      for(let y=0;y<H;y++) if(rowDirty[y]) refreshRow(y);
      for(let y=0;y<H;y++){ wF[y]=rowCF[y][x]; wE[y]=rowCE[y][x]; }
      const oldCol=Int8Array.from(getCol(x).subarray(0,H));
      colDP[x].place(colLock(x),wF,wE,out);
      let delta=-colCostArr[x];
      const changed=[];
      for(let y=0;y<H;y++) if(out[y]!==oldCol[y]){ grid[y*W+x]=out[y]; changed.push(y); }
      const newCosts=new Map();
      for(const y of changed){ const nc=rowDP[y].cost(getRow(y),rowLock(y)); newCosts.set(y,nc); delta+=nc-rowCostArr[y]; }
      if(delta<=0||rng()<Math.exp(-delta/T)){
        colCostArr[x]=0; colDirty[x]=1;
        for(const y of changed){ rowCostArr[y]=newCosts.get(y); rowDirty[y]=1; }
        cost+=delta;
        return true;
      }
      for(let y=0;y<H;y++) grid[y*W+x]=oldCol[y];
      return false;
    }
  };
  let steps=0, sinceImprove=0;
  const T0=opts.T0??1.5, T1=opts.T1??0.02;
  while(steps<maxSteps&&cost>0){
    steps++;
    const frac=steps/maxSteps;
    const T=T0*Math.pow(T1/T0,frac);
    const r=rng();
    if(r<0.12){
      const isR=rng()<0.5; lineMove(isR,(rng()*(isR?H:W))|0,T);
    } else {
      // flip move: pick violated line, evaluate candidates with cached deltas (refresh perp lazily for top candidates)
      const violated=[];
      for(let y=0;y<H;y++) if(rowCostArr[y]>0) violated.push(y);
      for(let x=0;x<W;x++) if(colCostArr[x]>0) violated.push(H+x);
      if(violated.length===0) break;
      const li=violated[(rng()*violated.length)|0];
      const cands=[];
      if(li<H){
        const y=li; if(rowDirty[y])refreshRow(y);
        for(let x=0;x<W;x++){
          const cell=y*W+x; if(locked[cell]!==UNKNOWN)continue;
          cands.push({cell,d:flipDelta(cell)});
        }
      } else {
        const x=li-H; if(colDirty[x])refreshCol(x);
        for(let y=0;y<H;y++){
          const cell=y*W+x; if(locked[cell]!==UNKNOWN)continue;
          cands.push({cell,d:flipDelta(cell)});
        }
      }
      if(cands.length===0) continue;
      cands.sort((a,b)=>a.d-b.d);
      // exact-check top 3 (refresh their perp lines)
      let chosen=null;
      for(let i=0;i<Math.min(3,cands.length);i++){
        const cell=cands[i].cell;
        const y=(cell/W)|0,x=cell%W;
        if(rowDirty[y])refreshRow(y);
        if(colDirty[x])refreshCol(x);
        const d=flipDelta(cell);
        if(!chosen||d<chosen.d) chosen={cell,d};
      }
      if(chosen&&(chosen.d<=0||rng()<Math.exp(-chosen.d/T))){
        doFlip(chosen.cell);
      }
    }
    if(cost<best){ best=cost; bestGrid=grid.slice(); sinceImprove=0; } else sinceImprove++;
    if(sinceImprove>30000&&cost>0){
      grid.set(bestGrid);
      // perturb: a few random line moves at high T + random flips
      for(let n=0;n<40;n++){
        const cell=(rng()*grid.length)|0;
        if(locked[cell]===UNKNOWN) grid[cell]=grid[cell]===FILLED?EMPTY:FILLED;
      }
      cost=refreshAll();
      sinceImprove=0;
    }
    if(steps%50000===0) console.log(' step',steps,'cost',cost,'best',best,'T',T.toFixed(3));
  }
  return {grid:bestGrid,cost:best,steps};
}


// ---------- entry wrapper ----------
export function parsePuzzle(text){
  const lines=text.trim().split('\n');
  const [width,height]=lines[0].trim().split(/\s+/).map(Number);
  const clue=(l)=>{ const t=l.trim(); return t==='0'?[]:t.split(/\s+/).map(Number); };
  const rows=lines.slice(1,1+height).map(clue);
  const cols=lines.slice(1+height,1+height+width).map(clue);
  return {width,height,rows,cols};
}
export function gridText(p,grid){
  const out=[];
  for(let y=0;y<p.height;y++){
    let row='';
    for(let x=0;x<p.width;x++) row+=grid[y*p.width+x]===FILLED?'#':'.';
    out.push(row);
  }
  return out.join('\n')+'\n';
}
function puzzleSeed(p){
  let h=2166136261>>>0;
  const mix=(n)=>{ h^=(n+0x9e3779b9)>>>0; h=Math.imul(h,16777619)>>>0; };
  mix(p.width); mix(p.height);
  for(const c of p.rows){ mix(c.length); for(const v of c)mix(v); }
  for(const c of p.cols){ mix(c.length); for(const v of c)mix(v); }
  return h>>>0;
}
// fallback completion: per-row placement via DP respecting fixed cells, else all empty
function fallbackGrid(p, fixed){
  const W=p.width,H=p.height;
  const grid=new Int8Array(W*H);
  const rowDP=p.rows.map(c=>new LineDP(c,W));
  const lockArr=new Int8Array(W), out=new Int8Array(W);
  const wF=new Float64Array(W), wE=new Float64Array(W);
  for(let y=0;y<H;y++){
    for(let x=0;x<W;x++){ const v=fixed?fixed[y*W+x]:UNKNOWN; lockArr[x]=v===UNKNOWN?-1:v; }
    wF.fill(0); wE.fill(0);
    const ok=rowDP[y].place(lockArr,wF,wE,out);
    for(let x=0;x<W;x++) grid[y*W+x]=ok?out[x]:EMPTY;
  }
  return grid;
}
export class EntrySolver {
  constructor(p){
    this.p=p;
    this.solver=new CDCLSolver(p);
    this.solver.probeK=10; this.solver.probeRounds=1; this.solver.restartBase=150; this.solver.trialCap=80;
    this.solution=null;
    this.lsGrid=null;
    this.rootDone=false;
  }
  get work(){ return this.solver.work; }
  // run root stage (+LS if lsSteps>0 and many unknowns), then CDCL until workLimit (cumulative for this puzzle)
  run(workLimit, lsSteps){
    const s=this.solver;
    s.workLimit=workLimit;
    if(!this.rootDone){
      this.rootDone=true;
      const rs=s.rootStage();
      if(rs==='solved'){ this.solution=s.grid.slice(); return true; }
      if(rs==='contradiction'){ return false; }
      const unk=s.N-s.fixedCount;
      if(lsSteps>0&&unk>250){
        try{
          const locked=s.grid.slice();
          const ls=solveLS(this.p,locked,{maxSteps:lsSteps,seed:puzzleSeed(this.p)});
          this.lsGrid=ls.grid;
          if(ls.cost===0&&verifyGrid(this.p,ls.grid)){ this.solution=ls.grid.slice(); return true; }
          s.setPhasesFromGrid(ls.grid);
        }catch(e){ /* LS failure: continue without phases */ }
      }
    }
    if(this.solution) return true;
    const st=s.cdclLoop();
    if(st==='solved'){ this.solution=s.grid.slice(); return true; }
    return false;
  }
  fallback(){
    if(this.solution) return this.solution;
    if(this.lsGrid) return this.lsGrid;
    // use root-fixed cells if available
    let fixed=null;
    try{ fixed=this.solver.grid; }catch(e){}
    // only level-0 assignments are entailed; rebuild fixed from assignLevel 0
    const f=new Int8Array(this.p.width*this.p.height);
    for(let i=0;i<f.length;i++) f[i]=this.solver.assignLevel[i]===0?this.solver.grid[i]:UNKNOWN;
    return fallbackGrid(this.p,f);
  }
}
export { verifyGrid };
