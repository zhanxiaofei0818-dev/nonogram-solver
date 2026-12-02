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
    this.ngLBD=[];
    this.watch=[]; for(let i=0;i<2*this.N;i++) this.watch.push([]);
    this.watchQueue=[];
    this.linePlacements=new Float64Array(this.H+this.W);
    this.dirtyRows=[]; this.dirtyCols=[]; this.rowHead=0; this.colHead=0;
    this.inRowQ=new Uint8Array(this.H); this.inColQ=new Uint8Array(this.W);
    this.lineCache=new Map();
    this.rowsPl=new Int32Array(this.H).fill(-1); this.colsPl=new Int32Array(this.W).fill(-1);
    this.plDirtyR=new Uint8Array(this.H).fill(1); this.plDirtyC=new Uint8Array(this.W).fill(1);
    this.lineDecisions=0;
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
    const E=this.bE,F=this.bF,R=this.bR,EC=this.bEC;
    E[0]=0;E[1]=0;E[2]=0;F[0]=0;F[1]=0;F[2]=0;
    for(let i=0;i<L;i++){
      const v=line[i];
      if(v!==FILLED) E[i>>5]|=(1<<(i&31));
      if(v!==EMPTY) F[i>>5]|=(1<<(i&31));
    }
    // R[t] = F & (F>>1) & ... runs of length 2^t (bit i set if F[i..i+2^t-1] all set)
    R[0][0]=F[0];R[0][1]=F[1];R[0][2]=F[2];
    for(let t=1;t<7;t++){
      const s=1<<(t-1), prev=R[t-1], cur=R[t];
      if(s<32){
        cur[0]=(prev[0]&(prev[0]>>>s|(prev[1]<<(32-s))))>>>0;
        cur[1]=(prev[1]&(prev[1]>>>s|(prev[2]<<(32-s))))>>>0;
        cur[2]=(prev[2]&(prev[2]>>>s))>>>0;
      }else if(s===32){
        cur[0]=(prev[0]&prev[1])>>>0; cur[1]=(prev[1]&prev[2])>>>0; cur[2]=0;
      }else{ // s=64
        cur[0]=(prev[0]&prev[2])>>>0; cur[1]=0; cur[2]=0;
      }
    }
    EC[0][0]=E[0];EC[0][1]=E[1];EC[0][2]=E[2];
    for(let t=1;t<7;t++){
      const s=1<<(t-1), prev=EC[t-1], cur=EC[t];
      if(s<32){
        cur[0]=(prev[0]&(prev[0]>>>s|(prev[1]<<(32-s))))>>>0;
        cur[1]=(prev[1]&(prev[1]>>>s|(prev[2]<<(32-s))))>>>0;
        cur[2]=(prev[2]&(prev[2]>>>s))>>>0;
      }else if(s===32){
        cur[0]=(prev[0]&prev[1])>>>0; cur[1]=(prev[1]&prev[2])>>>0; cur[2]=0;
      }else{
        cur[0]=(prev[0]&prev[2])>>>0; cur[1]=0; cur[2]=0;
      }
    }
    const posWord=L>>5;
    const maskLast=(L&31)===31?0xffffffff:(((1<<((L&31)+1))-1)>>>0);
    const closure=(arr,off)=>{
      // x |= (x & EC[t]) << 2^t for t=0..6, inlined
      let x0=arr[off],x1=arr[off+1],x2=arr[off+2];
      let a0,a1,a2;
      a0=x0&EC[0][0];a1=x1&EC[0][1];a2=x2&EC[0][2];
      x0|=(a0<<1); x1|=(a1<<1)|(a0>>>31); x2|=(a2<<1)|(a1>>>31);
      a0=x0&EC[1][0];a1=x1&EC[1][1];a2=x2&EC[1][2];
      x0|=(a0<<2); x1|=(a1<<2)|(a0>>>30); x2|=(a2<<2)|(a1>>>30);
      a0=x0&EC[2][0];a1=x1&EC[2][1];a2=x2&EC[2][2];
      x0|=(a0<<4); x1|=(a1<<4)|(a0>>>28); x2|=(a2<<4)|(a1>>>28);
      a0=x0&EC[3][0];a1=x1&EC[3][1];a2=x2&EC[3][2];
      x0|=(a0<<8); x1|=(a1<<8)|(a0>>>24); x2|=(a2<<8)|(a1>>>24);
      a0=x0&EC[4][0];a1=x1&EC[4][1];a2=x2&EC[4][2];
      x0|=(a0<<16); x1|=(a1<<16)|(a0>>>16); x2|=(a2<<16)|(a1>>>16);
      a0=x0&EC[5][0];a1=x1&EC[5][1];a2=x2&EC[5][2];
      x1|=a0; x2|=a1;
      a0=x0&EC[6][0];a1=x1&EC[6][1];a2=x2&EC[6][2];
      x2|=a0;
      if(posWord===0){ x0&=maskLast; x1=0; x2=0; }
      else if(posWord===1){ x1&=maskLast; x2=0; }
      else x2&=maskLast;
      arr[off]=x0>>>0; arr[off+1]=x1>>>0; arr[off+2]=x2>>>0;
    };
    reach[0]=1;reach[1]=0;reach[2]=0;
    closure(reach,0);
    for(let j=0;j<k;j++){
      const len=clue[j];
      const ro=j*3, so=j*3;
      const r0=reach[ro],r1=reach[ro+1],r2=reach[ro+2];
      // starts = ((reach & E) << 1) | (reach0?1:0)  then & runMask(len)
      let s0=((r0&E[0])<<1)>>>0;
      let s1=(((r1&E[1])<<1)|((r0&E[0])>>>31))>>>0;
      let s2=(((r2&E[2])<<1)|((r1&E[1])>>>31))>>>0;
      if(j===0&&(r0&1)) s0|=1;
      // runMask(len) = AND over set bits t of (R[t] >> offset_t)
      let m0=0xffffffff,m1=0xffffffff,m2=0xffffffff,off=0;
      for(let t=0;t<7;t++){
        if(!(len&(1<<t))) continue;
        const Rt=R[t];
        if(off===0){ m0&=Rt[0];m1&=Rt[1];m2&=Rt[2]; }
        else if(off<32){
          m0&=(Rt[0]>>>off)|(Rt[1]<<(32-off));
          m1&=(Rt[1]>>>off)|(Rt[2]<<(32-off));
          m2&=(Rt[2]>>>off);
        }else if(off===32){ m0&=Rt[1];m1&=Rt[2];m2&=0; }
        else if(off<64){ const o=off-32; m0&=(Rt[1]>>>o)|(Rt[2]<<(32-o)); m1&=(Rt[2]>>>o); m2&=0; }
        else { m0&=Rt[2]; m1&=0; m2&=0; }
        off+=1<<t;
      }
      s0&=m0;s1&=m1;s2&=m2;
      starts[so]=s0>>>0;starts[so+1]=s1>>>0;starts[so+2]=s2>>>0;
      // reach[j+1] = starts << len
      const no=(j+1)*3;
      if(len<32){
        reach[no]=(s0<<len)>>>0;
        reach[no+1]=((s1<<len)|(s0>>>(32-len)))>>>0;
        reach[no+2]=((s2<<len)|(s1>>>(32-len)))>>>0;
      }else if(len===32){
        reach[no]=0; reach[no+1]=s0; reach[no+2]=s1;
      }else if(len<64){
        const o=len-32;
        reach[no]=0;
        reach[no+1]=(s0<<o)>>>0;
        reach[no+2]=((s1<<o)|(s0>>>(32-o)))>>>0;
      }else{
        reach[no]=0; reach[no+1]=0; reach[no+2]=s0;
      }
      closure(reach,no);
    }
    return ((reach[k*3+(L>>5)]>>>(L&31))&1)===1;
  }
  bRevBitsOff(src,off,L,out){
    const rev32=(x)=>{
      x=((x>>>16)|(x<<16))>>>0;
      x=(((x&0xff00ff00)>>>8)|((x&0x00ff00ff)<<8))>>>0;
      x=(((x&0xf0f0f0f0)>>>4)|((x&0x0f0f0f0f)<<4))>>>0;
      x=(((x&0xcccccccc)>>>2)|((x&0x33333333)<<2))>>>0;
      x=(((x&0xaaaaaaaa)>>>1)|((x&0x55555555)<<1))>>>0;
      return x>>>0;
    };
    const t0=rev32(src[off+2]),t1=rev32(src[off+1]),t2=rev32(src[off]);
    const sh=96-(L+1); // 25..95
    if(sh<32){
      out[0]=((t0>>>sh)|(t1<<(32-sh)))>>>0;
      out[1]=((t1>>>sh)|(t2<<(32-sh)))>>>0;
      out[2]=(t2>>>sh)>>>0;
    }else if(sh===32){ out[0]=t1;out[1]=t2;out[2]=0; }
    else if(sh<64){ const o=sh-32; out[0]=((t1>>>o)|(t2<<(32-o)))>>>0; out[1]=(t2>>>o)>>>0; out[2]=0; }
    else { const o=sh-64; out[0]=(t2>>>o)>>>0; out[1]=0; out[2]=0; }
  }
  solveLineB(line,L,clue,out,revClue){
    const k=clue.length;
    if(!this.bForward(line,L,clue,this.bReachF,this.bStartsF)) return false;
    this.bEorig[0]=this.bE[0];this.bEorig[1]=this.bE[1];this.bEorig[2]=this.bE[2];
    for(let i=0;i<L;i++) this.bRevLine[i]=line[L-1-i];
    if(!this.bForward(this.bRevLine,L,revClue,this.bReachB,this.bStartsB)) return false;
    const canF=this.bCanF,canE=this.bCanE,rev=this.bRev;
    canF[0]=0;canF[1]=0;canF[2]=0;canE[0]=0;canE[1]=0;canE[2]=0;
    for(let j=0;j<=k;j++){
      this.bRevBitsOff(this.bReachB,(k-j)*3,L,rev);
      // tmp = rev >> 1
      const t0=((rev[0]>>>1)|(rev[1]<<31))>>>0;
      const t1=((rev[1]>>>1)|(rev[2]<<31))>>>0;
      const t2=(rev[2]>>>1)>>>0;
      const ro=j*3;
      canE[0]|=(this.bReachF[ro]&t0&this.bEorig[0])>>>0;
      canE[1]|=(this.bReachF[ro+1]&t1&this.bEorig[1])>>>0;
      canE[2]|=(this.bReachF[ro+2]&t2&this.bEorig[2])>>>0;
    }
    for(let j=0;j<k;j++){
      const len=clue[j];
      this.bRevBitsOff(this.bStartsB,(k-1-j)*3,L,rev);
      // tmp = rev >> len
      let t0,t1,t2;
      if(len<32){ t0=((rev[0]>>>len)|(rev[1]<<(32-len)))>>>0; t1=((rev[1]>>>len)|(rev[2]<<(32-len)))>>>0; t2=(rev[2]>>>len)>>>0; }
      else if(len===32){ t0=rev[1];t1=rev[2];t2=0; }
      else if(len<64){ const o=len-32; t0=((rev[1]>>>o)|(rev[2]<<(32-o)))>>>0; t1=(rev[2]>>>o)>>>0; t2=0; }
      else { t0=rev[2];t1=0;t2=0; }
      const so=j*3;
      let c0=(this.bStartsF[so]&t0)>>>0, c1=(this.bStartsF[so+1]&t1)>>>0, c2=(this.bStartsF[so+2]&t2)>>>0;
      canF[0]|=c0;canF[1]|=c1;canF[2]|=c2;
      let covered=1;
      while(covered<len){
        const step=Math.min(covered,len-covered);
        if(step<32){
          const n0=(c0<<step)>>>0, n1=((c1<<step)|(c0>>>(32-step)))>>>0, n2=((c2<<step)|(c1>>>(32-step)))>>>0;
          c0=(c0|n0)>>>0;c1=(c1|n1)>>>0;c2=(c2|n2)>>>0;
        }else if(step===32){ c2=(c2|c1)>>>0;c1=(c1|c0)>>>0; }
        else { const o=step-32; c2=(c2|((c1<<o)|(c0>>>(32-o))))>>>0; c1=(c1|(c0<<o))>>>0; }
        canF[0]|=c0;canF[1]|=c1;canF[2]|=c2;
        covered+=step;
      }
    }
    for(let c=0;c<L;c++){
      const f=((canF[c>>5]>>>(c&31))&1)===1;
      const e=((canE[c>>5]>>>(c&31))&1)===1;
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
    { const ry=(cell/this.W)|0, cx=cell%this.W;
      if(!this.inRowQ[ry]){ this.inRowQ[ry]=1; this.dirtyRows.push(ry); }
      if(!this.inColQ[cx]){ this.inColQ[cx]=1; this.dirtyCols.push(cx); }
      this.plDirtyR[ry]=1; this.plDirtyC[cx]=1; }
  }
  // propagate lines in dirty sets; returns null | conflictCells | 'budget'
  solveLineCached(buf,L,clue,out,revClue,lineId){
    // FNV-1a hash of (lineId, cells)
    let h=2166136261^lineId;
    for(let i=0;i<L;i++){ h^=buf[i]+1; h=Math.imul(h,16777619); }
    const key=h>>>0;
    const ent=this.lineCache.get(key);
    if(ent&&ent.lineId===lineId&&ent.L===L){
      let same=true;
      for(let i=0;i<L;i++) if(ent.state[i]!==buf[i]){ same=false; break; }
      if(same){
        if(!ent.ok) return false;
        for(let i=0;i<L;i++) out[i]=ent.out[i];
        return true;
      }
    }
    const ok=this.solveLineB(buf,L,clue,out,revClue);
    if(this.lineCache.size>400000) this.lineCache.clear();
    this.lineCache.set(key,{lineId,L,ok,state:Int8Array.from(buf.subarray(0,L)),out:ok?Int8Array.from(out.subarray(0,L)):null});
    return ok;
  }
  propagateLines(){
    const {W,H}=this;
    const buf=this.lineBuf,out=this.lineOut;
    while(this.rowHead<this.dirtyRows.length||this.colHead<this.dirtyCols.length){
      while(this.rowHead<this.dirtyRows.length){
        const y=this.dirtyRows[this.rowHead++]; this.inRowQ[y]=0;
        let unk=0, nf=0;
        for(let x=0;x<W;x++){buf[x]=this.grid[y*W+x]; if(buf[x]===UNKNOWN)unk++; else this.fixedScratch[nf++]=y*W+x;}
        if(unk===0){ if(!this.lineFits(buf,W,this.p.rows[y])) return Array.from(this.fixedScratch.subarray(0,nf)); continue; }
        this.work+=this.lineCacheHit(buf,W,y)?1:8;
        if(this.work>this.workLimit||this.work>this.trialLimit) return 'budget';
        if(!this.solveLineCached(buf,W,this.p.rows[y],out,this.revRows[y],y)) return Array.from(this.fixedScratch.subarray(0,nf));
        let reasonArr=null;
        for(let x=0;x<W;x++) if(out[x]!==buf[x]){
          if(!reasonArr) reasonArr=Array.from(this.fixedScratch.subarray(0,nf));
          this.assign(y*W+x,out[x],reasonArr);
        }
      }
      this.dirtyRows.length=0; this.rowHead=0;
      while(this.colHead<this.dirtyCols.length){
        const x=this.dirtyCols[this.colHead++]; this.inColQ[x]=0;
        let unk=0, nf=0;
        for(let y=0;y<H;y++){buf[y]=this.grid[y*W+x]; if(buf[y]===UNKNOWN)unk++; else this.fixedScratch[nf++]=y*W+x;}
        if(unk===0){ if(!this.lineFits(buf,H,this.p.cols[x])) return Array.from(this.fixedScratch.subarray(0,nf)); continue; }
        this.work+=this.lineCacheHit(buf,H,1000+x)?1:8;
        if(this.work>this.workLimit||this.work>this.trialLimit) return 'budget';
        if(!this.solveLineCached(buf,H,this.p.cols[x],out,this.revCols[x],1000+x)) return Array.from(this.fixedScratch.subarray(0,nf));
        let reasonArr=null;
        for(let y=0;y<H;y++) if(out[y]!==buf[y]){
          if(!reasonArr) reasonArr=Array.from(this.fixedScratch.subarray(0,nf));
          this.assign(y*W+x,out[y],reasonArr);
        }
      }
      this.dirtyCols.length=0; this.colHead=0;
    }
    return null;
  }
  lineCacheHit(buf,L,lineId){
    let h=2166136261^lineId;
    for(let i=0;i<L;i++){ h^=buf[i]+1; h=Math.imul(h,16777619); }
    const ent=this.lineCache.get(h>>>0);
    if(!ent||ent.lineId!==lineId||ent.L!==L) return false;
    for(let i=0;i<L;i++) if(ent.state[i]!==buf[i]) return false;
    return true;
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
    // NOTE: dirty line queues are kept: lines dirtied by persisting assignments must still be
    // re-solved; dropping them can surface a stale contradiction at a later decision level.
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
    this.dirtyRows.length=0; this.dirtyCols.length=0; this.rowHead=0; this.colHead=0; this.inRowQ.fill(0); this.inColQ.fill(0);
  }
  addNogood(lits,lbd){
    if(lits.length===0) return;
    const ng=Int32Array.from(lits);
    const idx=this.nogoods.length;
    this.nogoods.push(ng); this.ngDeleted.push(false); this.ngLBD.push(lbd??99);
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
      if(this.rowHead>=this.dirtyRows.length&&this.colHead>=this.dirtyCols.length&&this.watchQueue.length===0) return null;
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
    // UIP level: highest level among conflict cells (conflict may surface below the current level)
    let curLevel=0;
    for(const c of conflictCells) curLevel=Math.max(curLevel,this.assignLevel[c]);
    if(curLevel<=0) return {clause:[-1],backLevel:0};
    do{
      for(const c of lits){
        if(c===p) continue;
        if(this.assignLevel[c]<=0) continue;
        if(seen.has(c)) continue;
        seen.add(c);
        this.bump(c);
        if(this.assignLevel[c]>=curLevel) pathC++;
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
      // fallback: decision expansion backjump (dstar = last-assigned decision in D;
      // undo trail to just before it so same-level decisions stay assigned)
      const trailIdx=new Map();
      for(let i=0;i<this.trail.length;i++) trailIdx.set(this.trail[i],i);
      let dstar=-1,di=-1;
      for(const c of D){ const i=trailIdx.get(c)??-1; if(i>di){di=i;dstar=c;} }
      const dv=this.grid[dstar];
      const dl=this.assignLevel[dstar];
      const ng=[...D].map(c=>c*2+(this.grid[c]===FILLED?0:1));
      ng.sort((a,b)=>((a>>1)===dstar?-1:(b>>1)===dstar?1:(trailIdx.get(b>>1)??0)-(trailIdx.get(a>>1)??0)));
      if(ng.length<=200) this.addNogood(ng);
      this.undoToTrail(di);
      this.level=dl;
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
    const restAll=clause.slice(1).filter(c=>c!==assertCell);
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
    if(ng.length<=200){
      const lvls=new Set(); lvls.add(this.level);
      for(const c of rest) lvls.add(this.assignLevel[c]);
      this.addNogood(ng,lvls.size);
    }
    if(this.nogoods.length>15000){
      // compact: drop deleted + worst half of high-LBD clauses, rebuild watch lists
      const keep=[];
      for(let i=0;i<this.nogoods.length;i++){
        if(this.ngDeleted[i]) continue;
        keep.push([this.ngLBD[i],this.nogoods[i].length,i]);
      }
      const deletable=keep.filter(([lbd])=>lbd>5).sort((a,b)=>b[0]-a[0]||b[1]-a[1]);
      const delCount=Math.floor(deletable.length/2);
      for(let i=0;i<delCount;i++) this.ngDeleted[deletable[i][2]]=true;
      const newNogoods=[],newLBD=[];
      for(let i=0;i<this.nogoods.length;i++){
        if(this.ngDeleted[i]) continue;
        newNogoods.push(this.nogoods[i]); newLBD.push(this.ngLBD[i]);
      }
      this.nogoods=newNogoods; this.ngLBD=newLBD;
      this.ngDeleted=new Array(newNogoods.length).fill(false);
      this.watch=Array.from({length:this.N*2},()=>[]);
      for(let i=0;i<newNogoods.length;i++){
        const ng=newNogoods[i];
        this.watch[ng[0]].push(i);
        if(ng.length>1) this.watch[ng[1]].push(i);
      }
    }
    let bl2=0; for(const c of rest) bl2=Math.max(bl2,this.assignLevel[c]);
    this.unassignTo(bl2);
    if(this.grid[assertCell]!==UNKNOWN){
      // defensive fallback (should not happen): decision-expansion backjump
      const D=this.expandToDecisions(conflictCells);
      if(D.size===0) return 'unsat';
      const trailIdx=new Map();
      for(let i=0;i<this.trail.length;i++) trailIdx.set(this.trail[i],i);
      let dstar=-1,di=-1;
      for(const c of D){ const i=trailIdx.get(c)??-1; if(i>di){di=i;dstar=c;} }
      const dv=this.grid[dstar];
      const dl=this.assignLevel[dstar];
      this.undoToTrail(di);
      this.level=dl;
      this.assign(dstar,dv===FILLED?EMPTY:FILLED,[...D].filter(c=>c!==dstar));
      return null;
    }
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
    for(let y=0;y<this.H;y++){ this.inRowQ[y]=1; this.dirtyRows.push(y); }
    for(let x=0;x<this.W;x++){ this.inColQ[x]=1; this.dirtyCols.push(x); }
    let r=this.propagateAll();
    if(r) return r==='budget'?'budget':'contradiction';
    this.refreshCountsAndPhases();
    const savedTrialCap=this.trialCap;
    this.trialCap=Math.max(this.trialCap,500);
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
      if(this.work>this.workLimit){ this.trialCap=savedTrialCap; return 'budget'; }
    }
    this.trialCap=savedTrialCap;
    this.refreshCountsAndPhases();
    return 'stuck';
  }
  setPhasesFromGrid(g){
    for(let i=0;i<this.N;i++){
      if(this.grid[i]!==UNKNOWN) continue;
      this.savedPhase[i]=g[i];
    }
  }
  enumeratePlacements(line,L,clue,cap){
    const k=clue.length;
    const ePre=new Int32Array(L+1),fPre=new Int32Array(L+1);
    for(let i=0;i<L;i++){ ePre[i+1]=ePre[i]+(line[i]===EMPTY?1:0); fPre[i+1]=fPre[i]+(line[i]===FILLED?1:0); }
    // bwd[j][i]: blocks j..k-1 can be placed within [i,L) (i is a fresh start position)
    const W2=L+2;
    const bwd=new Uint8Array((k+1)*W2);
    for(let i=0;i<=L;i++) bwd[k*W2+i]=(fPre[L]-fPre[i]===0)?1:0;
    for(let j=k-1;j>=0;j--){
      const len=clue[j];
      for(let i=L;i>=0;i--){
        let ok=0;
        if(i<L&&line[i]!==FILLED&&bwd[j*W2+i+1]) ok=1;
        const e=i+len;
        if(!ok&&e<=L&&ePre[e]-ePre[i]===0){
          if(j===k-1) ok=bwd[k*W2+e];
          else if(e<L&&line[e]!==FILLED) ok=bwd[(j+1)*W2+e+1];
          else if(e===L) ok=0;
        }
        bwd[j*W2+i]=ok;
      }
    }
    if(!bwd[0]) return [];
    const results=[];
    const starts=new Int32Array(k);
    let nodes=0;
    const rec=(j,pos)=>{
      if(results.length>=cap||nodes>30000) return;
      nodes++;
      if(j===k){
        if(pos>L||fPre[L]-fPre[pos]===0) results.push(Int32Array.from(starts));
        return;
      }
      const len=clue[j];
      for(let st=pos;st+len<=L;st++){
        if(fPre[st]-fPre[pos]>0) break;
        if(ePre[st+len]-ePre[st]>0) continue;
        const after=st+len;
        if(after<L&&line[after]===FILLED) continue;
        const nxt=j===k-1?bwd[k*W2+after]:bwd[(j+1)*W2+after+1];
        if(!nxt) continue;
        starts[j]=st;
        rec(j+1,after+1);
        if(results.length>=cap||nodes>30000) return;
      }
    };
    rec(0,0);
    return results;
  }
  bestLinePlacement(){
    const {W,H}=this;
    const buf=this.lineBuf;
    let best=null,bestCount=Infinity;
    for(let y=0;y<H;y++){
      if(this.plDirtyR[y]){
        let unk=0;
        for(let x=0;x<W;x++){ buf[x]=this.grid[y*W+x]; if(buf[x]===UNKNOWN)unk++; }
        this.work+=2;
        this.rowsPl[y]=unk===0?0:this.placementsCount(buf,W,this.p.rows[y]);
        this.plDirtyR[y]=0;
      }
      const c=this.rowsPl[y];
      if(c>=2&&c<bestCount){ bestCount=c; best={isRow:true,idx:y}; }
    }
    for(let x=0;x<W;x++){
      if(this.plDirtyC[x]){
        let unk=0;
        for(let y=0;y<H;y++){ buf[y]=this.grid[y*W+x]; if(buf[y]===UNKNOWN)unk++; }
        this.work+=2;
        this.colsPl[x]=unk===0?0:this.placementsCount(buf,H,this.p.cols[x]);
        this.plDirtyC[x]=0;
      }
      const c=this.colsPl[x];
      if(c>=2&&c<bestCount){ bestCount=c; best={isRow:false,idx:x}; }
    }
    if(!best||bestCount>120) return null;
    const L=best.isRow?W:H;
    const clue=best.isRow?this.p.rows[best.idx]:this.p.cols[best.idx];
    for(let i=0;i<L;i++) buf[i]=best.isRow?this.grid[best.idx*W+i]:this.grid[i*W+best.idx];
    const placements=this.enumeratePlacements(buf,L,clue,240);
    if(placements.length===0) return null;
    let bestPl=null,bestScore=-Infinity;
    const plGrid=new Int8Array(L);
    for(const starts of placements){
      plGrid.fill(EMPTY);
      for(let j=0;j<clue.length;j++) for(let t=0;t<clue[j];t++) plGrid[starts[j]+t]=FILLED;
      let score=0,unkCells=0;
      for(let i=0;i<L;i++){
        if(buf[i]!==UNKNOWN) continue;
        unkCells++;
        const cell=best.isRow?best.idx*W+i:i*W+best.idx;
        const w=1+Math.min(this.activity[cell],50);
        score+=plGrid[i]===this.savedPhase[cell]?w:-w;
      }
      if(unkCells<4) return null;
      if(score>bestScore){ bestScore=score; bestPl=Int8Array.from(plGrid); }
    }
    if(!bestPl) return null;
    const assigns=[];
    for(let i=0;i<L;i++) if(buf[i]===UNKNOWN) assigns.push([best.isRow?best.idx*W+i:i*W+best.idx,bestPl[i]]);
    return assigns;
  }
  probeSaturate(){
    // level-0 probing saturation using current learned clauses (inprocessing)
    const savedTrialCap=this.trialCap;
    this.trialCap=Math.max(this.trialCap,500);
    let result='stuck';
    for(let round=0;round<40;round++){
      const before=this.countFixed();
      const pr=this.probeRound(100000);
      if(pr==='solved'){ result='solved'; break; }
      if(pr==='budget'){ result='budget'; break; }
      if(pr.conflict){
        const h=this.handleConflict(pr.conflict);
        if(h==='unsat'){ result='contradiction'; break; }
        const r=this.propagateAll();
        if(r==='budget'){ result='budget'; break; }
        if(r){ const h2=this.handleConflict(r); if(h2==='unsat'){ result='contradiction'; break; } }
      }
      if(this.countFixed()===before) break;
      if(this.work>this.workLimit){ result='budget'; break; }
    }
    this.trialCap=savedTrialCap;
    return result;
  }
  cdclLoop(){
    let r=null;
    let restartIdx=this._restartIdx||0, conflictsAtRestart=this._conflictsAtRestart||0;
    // complete any propagation left pending by a previous budget exit (keeps resume == continuous)
    r=this.propagateAll();
    if(r==='budget') return 'budget';
    if(r){
      const h=this.handleConflict(r);
      if(h==='unsat') return 'contradiction';
      r=this.propagateAll();
      if(r==='budget') return 'budget';
      if(r){ const h2=this.handleConflict(r); if(h2==='unsat') return 'contradiction'; }
    }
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
        if(this.restarts%6===0){
          const ps=this.probeSaturate();
          if(ps==='solved') return 'solved';
          if(ps==='contradiction') return 'contradiction';
          if(ps==='budget') break;
          this.refreshCountsAndPhases();
        }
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
      this.decisions++;
      let placed=false;
      if(this.decisions%2===0){
        const assigns=this.bestLinePlacement();
        if(assigns&&assigns.length>=4){
          // one decision level per placed cell: 1UIP analysis requires a single decision per level
          for(const [cell,val] of assigns){ this.level++; this.assign(cell,val,null); }
          this.lineDecisions++;
          placed=true;
        }
      }
      if(!placed){ this.level++; this.assign(bestCell,this.savedPhase[bestCell],null); }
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
    this.solution=null;
    this.lsGrid=null;
    this.workSpent=0;
    // interleaved variant plan: [variantIndex, cumulative work limit for that variant]
    this.variantDefs=[
      {probeK:4,trialCap:40,restartBase:60},
      {probeK:3,trialCap:30,restartBase:40},
      {probeK:6,trialCap:50,restartBase:100},
      {probeK:12,trialCap:120,restartBase:200},
    ];
    this.plan=[[0,3200000],[1,2200000],[2,1600000],[3,Infinity]];
    this.planIdx=0;
    this.solvers=[null,null,null,null];
    this.solver=this.getSolver(0);
  }
  getSolver(i){
    if(!this.solvers[i]){
      const v=this.variantDefs[i];
      const s=new CDCLSolver(this.p);
      s.probeK=v.probeK; s.probeRounds=1; s.restartBase=v.restartBase; s.trialCap=v.trialCap;
      this.solvers[i]=s;
    }
    return this.solvers[i];
  }
  get work(){
    let w=this.workSpent;
    for(const s of this.solvers) if(s) w+=s.work;
    return w;
  }
  run(workLimit, lsSteps){
    if(this.solution) return true;
    while(this.planIdx<this.plan.length){
      const [vi,lim]=this.plan[this.planIdx];
      const s=this.getSolver(vi);
      this.solver=s;
      if(!s._rootDone){
        s._rootDone=true;
        s.workLimit=workLimit-(this.work-s.work);
        const rs=s.rootStage();
        if(rs==='solved'){ this.solution=s.grid.slice(); return true; }
        if(rs==='contradiction'){ return false; }
        if(!this.lsGrid&&lsSteps>0){
          const unk=s.N-s.fixedCount;
          if(unk>250){
            s.work+=lsSteps*6;
            try{
              const locked=s.grid.slice();
              const ls=solveLS(this.p,locked,{maxSteps:lsSteps,seed:puzzleSeed(this.p)});
              this.lsGrid=ls.grid;
              if(ls.cost===0&&verifyGrid(this.p,ls.grid)){ this.solution=ls.grid.slice(); return true; }
            }catch(e){ /* LS failure: continue without phases */ }
          }
        }
        if(this.lsGrid) s.setPhasesFromGrid(this.lsGrid);
      }
      const othersWork=this.work-s.work;
      s.workLimit=Math.min(lim, workLimit-othersWork);
      const st=s.cdclLoop();
      if(st==='solved'){ this.solution=s.grid.slice(); return true; }
      if(st==='contradiction'){ return false; }
      if(this.work>=workLimit) return false;
      this.planIdx++;
    }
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
