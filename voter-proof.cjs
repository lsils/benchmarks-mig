'use strict';
// Place in the checkout root or pass the candidate as the first argument.
function readBlif(raw) {
  const nets=new Map();
  let inputs,outputs,cubes;
  for(const row of raw.replace(/\\\r?\n/g,' ').trim().split('\n')) {
    const a=row.trim().split(/\s+/);
    if(a[0]==='.inputs')inputs=a.slice(1);
    else if(a[0]==='.outputs')outputs=a.slice(1);
    else if(a[0]==='.names'){cubes=[];nets.set(a.pop(),[a.slice(1),cubes]);}
    else if(/^[01-]/.test(a[0]))cubes.push(a);
  }
  return {inputs,outputs,nets};
}

function insist(b,msg='check failed'){if(!b)throw Error(msg);}

function voterProof(raw,blif=false,limit=5e6) {
  let inputs,outputs,nets;
  if(blif)({inputs,outputs,nets}=readBlif(raw));
  else {
    inputs=raw.match(/\binput\s+([^;]+)/)[1].split(',').map(x=>x.trim());
    outputs=raw.match(/\boutput\s+([^;]+)/)[1].split(',').map(x=>x.trim());
    nets=new Map();
    for(const row of raw.split('\n'))if(row.includes('assign ')){
      const [,t,e]=row.trim().match(/^assign\s+([yn]\d+)\s*=\s*([^;]+);/);
      const args=[...new Set(e.match(/~?[nx]\d+/g))];
      const [a,b,c]=args;
      let op=e.replace(/\s+/g,'');
      if(c){insist(op==='('+a+'&'+b+')|('+a+'&'+c+')|('+b+'&'+c+')',t);op='M';}
      else if(b){insist(op===a+'&'+b||op===a+'|'+b,t);op=op[a.length];}
      else {insist(op===a,t);op='buf';}
      insist((op==='buf')===t.startsWith('y')&&!nets.has(t),t);
      nets.set(t,[args,op]);
    }
  }
  insist(inputs.length===1001&&outputs.length===1&&inputs.every((x,i)=>x===(blif?'A['+i+']':'x'+i)));
  insist(outputs[0]===(blif?'maj':'y0'));
  const supp=new Map(),dep=new Map(),weights=new Map();
  const strip=x=>x.replace(/^~/,'');
  inputs.forEach((x,i)=>{supp.set(x,1n<<BigInt(i));dep.set(x,0);});
  for(const [t,[args,op]] of nets) {
    const s=args.reduce((m,x)=>m|supp.get(strip(x)),0n);
    supp.set(t,s); if(!weights.has(s))weights.set(s,s.toString(2).replace(/0/g,'').length);
    dep.set(t,Math.max(...args.map(x=>dep.get(strip(x))))+Number(op!=='buf'));
  }
  const live=new Set();
  function trace(n){if(live.has(n))return;live.add(n);if(nets.has(n))nets.get(n)[0].forEach(x=>trace(strip(x)));}
  trace(outputs[0]);
  insist(live.size===inputs.length+nets.size,'dead gates');
  const full=(1n<<1001n)-1n;
  insist(supp.get(outputs[0])===full);
  const candidates=[...weights].filter(([s,w])=>w>1&&w!==1000).sort((a,b)=>b[1]-a[1]);
  let combinations=0,blocks=0,largest=0,extra=0;
  function split(s) {
    if(!(s&(s-1n)))return {s,signals:[inputs[s.toString(2).length-1]],rows:[[0,0],[1,1]]};
    ++blocks;
    let free=s;
    const parts=[];
    for(const [t] of candidates){
      if(t!==s&&(free&t)===t){parts.push(t);free^=t;}
      if(!free)break;
    }
    while(free){let t=free&-free;parts.push(t);free^=t;}
    const ins=parts.map(split);
    const ns=ins.reduce((m,x)=>m*x.rows.length,1);
    if(ns>limit)throw Error('block '+weights.get(s)+' sizes '+ins.map(z=>z.rows.length)+' combos '+ns);
    largest=Math.max(ns,largest);combinations+=ns;
    const ids=new Map(),front=new Set(),gates=[];
    for(const child of ins)for(const v of child.signals)ids.set(v,ids.size);
    for(const [t,[args,op]] of nets){
      const k=supp.get(t);
      if(!(s&k))continue;
      if((s&k)!==k){for(let v of args)if((s&supp.get(strip(v)))===supp.get(strip(v)))front.add(strip(v));continue;}
      if(parts.some(p=>(p&k)===k))continue;
      const a=args.map(x=>{insist(ids.has(strip(x)),x);return ids.get(strip(x))});
      insist(args.length>=1&&args.length<=3);
      const sign=args.map(x=>Number(x.startsWith('~')));
      const table=[];
      for(let m=0;m<1<<a.length;m++){
        const b=sign.map((f,i)=>f^((m>>i)&1));
        if(blif){
          const hit=op.some(([pattern,val])=>[...pattern].every((v,j)=>v==='-'||Number(v)===b[j]));
          table.push(Number(hit)^Number(op[0][1]==='0'));
        }else table.push(op==='M'?Number(b[0]+b[1]+b[2]>=2):op==='&'?b[0]&b[1]:op==='|'?b[0]|b[1]:b[0]);
      }
      gates.push([ids.size,a,table]);ids.set(t,ids.size);
    }
    if(s===full)front.add(outputs[0]);
    const signals=[...front],indices=signals.map(v=>ids.get(v));
    insist(indices.every(Number.isInteger));
    const vals=new Uint8Array(ids.size),seen=new Set(),rows=[];
    function run(i,base,sum){
      if(i<ins.length){
        for(const row of ins[i].rows){
          for(let j=1;j<row.length;j++)vals[base+j-1]=row[j];
          run(i+1,base+row.length-1,sum+row[0]);
        }
        return;
      }
      for(const [t,a,table] of gates){
        let ix=vals[a[0]];if(a.length>1)ix+=2*vals[a[1]];if(a.length>2)ix+=4*vals[a[2]];
        vals[t]=table[ix];
      }
      let code=sum;for(const k of indices)code=code*2+vals[k];
      insist(Number.isSafeInteger(code),'frontier too wide');
      if(!seen.has(code)){rows.push([sum,...indices.map(j=>vals[j])]);seen.add(code);}
    }
    run(0,0,0);extra+=rows.length-1-weights.get(s);
    return {s,signals,rows};
  }
  const result=split(full);
  insist(result.rows.length===1002&&result.rows.every(([n,y])=>y===Number(n>=501)),'majority');
  return {gates:nets.size-Number(!blif),depth:dep.get(outputs[0]),blocks,combinations,largest,extra,verified_counts:result.rows.length};
}
const {readFileSync:read,writeFileSync:write,mkdirSync:mkdir,existsSync:exists}=require('node:fs');
const {join}=require('node:path');
const {createHash}=require('node:crypto');
const {execFileSync}=require('node:child_process');
const sources={
  "voter.blif": {
    "repo": "lsils/benchmarks",
    "ref": "82d8cc6910419298e713a46644ed59fd3df53038",
    "path": "random_control/voter.blif",
    "blob": "5413808e7a6e5021b46a6b3bdf284167315ec77d"
  },
  "voter.v": {
    "repo": "lsils/benchmarks-mig",
    "ref": "0e6b484f81d8cead537cd1cd3dc136a7372a8e6d",
    "path": "min_size/voter.v",
    "blob": "e9154f3b74dad21ee695e5b1cdd85e344fc34954"
  }
};
const expectedBlobs={"min_size/voter.v":"e54401a73bb28e98b5ff78ae3eb8c722d648d20f"};
function blob(s){
  return createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
}
function get(k){
  const {repo,ref,path,blob:id}=sources[k];
  const dir=join(__dirname,'cache'),fn=join(dir,k);
  mkdir(dir,{recursive:true});
  if(!exists(fn)){
    const url='https://raw.githubusercontent.com/'+repo+'/'+ref+'/'+path;
    const bytes=execFileSync('curl',['-fsSL','--retry','2',url],{maxBuffer:2e6});
    insist(blob(bytes)===id,'reference digest '+k);write(fn,bytes);
  }
  const s=read(fn,'utf8');insist(blob(s)===id,'reference digest '+k);
  return s;
}
function local(k){
  const s=read(join(__dirname,k),'utf8');
  insist(blob(s)===expectedBlobs[k],'candidate digest '+k);return s;
}

const dst=process.argv[2]?read(process.argv[2],'utf8'):local('min_size/voter.v');
insist(blob(dst)===expectedBlobs['min_size/voter.v'],'digest');
for (const [label,src,format] of [['original',get('voter.blif'),true],['published',get('voter.v'),false],['candidate',dst,false]]) {
  const v=voterProof(src,format);
  if(label==='candidate')insist(v.gates===2973&&v.depth===25);
  console.log(label,v);
}
console.log('All three circuits implement majority.');
