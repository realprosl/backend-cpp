import {IrFunction,IrInstruction,IrPlace,IrBlock} from "../../ir/model";
// #472: comprobaciones de rango de arrays fuera de los bucles contados.
//
// Un bucle `for (j = j0; j < B; j = j + 1)` innermost, sin llamadas, sin
// operaciones que cambien la longitud de un array y cuyos índices son
// `invariante` o `invariante + j`, recorre un intervalo de índices conocido al
// entrar: [mín, máx]. El backend comprueba ese intervalo UNA vez antes del
// bucle; si cabe en el array, los accesos de dentro usan el acceso directo, y
// si no, conservan `.at()` (mismo comportamiento y mismo aborto que antes).
//
// Todo es conservador: lo que no encaja en el patrón se queda como estaba.
export class RangeLoop {
  header:number;back:number;blocks:number[];counter:number;bound:number;step:number;inclusive:boolean;
  accesses:number[];defBlock:number[];defAt:number[];
  constructor(header:number,back:number){this.header=header;this.back=back;this.blocks=[];this.counter=-1;this.bound=-1;this.step=-1;this.inclusive=false;this.accesses=[];this.defBlock=[];this.defAt=[];}
}
export function placeKey(p:rc<IrPlace>,id:number):number{return p.global>=0?1000000+p.global:id;}
function isDigits(text:string):boolean{if(text.length==0||text.length>17)return false;for(let k:number=0;k<text.length;k=k+1)if(!"0123456789".includes(text.charAt(k)))return false;return true;}
function inList(list:number[],value:number):boolean{for(const item of list)if(item==value)return true;return false;}
// Clasificación de tipos (por id) que rellena el generador una vez.
export class RangeTypes {
  int64:boolean[];array:boolean[];scalar:boolean[];
  constructor(){this.int64=[];this.array=[];this.scalar=[];}
}
export class RangeAnalysis {
  loop:RangeLoop;types:RangeTypes;written:number[];counterKey:number;
  constructor(loop:RangeLoop,types:RangeTypes){this.loop=loop;this.types=types;this.written=[];this.counterKey=-1;}
  has(value:number):boolean{return value>=0&&value<this.loop.defBlock.length&&this.loop.defBlock[value]>=0;}
  def(f:constRef<IrFunction>,value:number):rc<IrInstruction>{return f.blocks[this.loop.defBlock[value]].instructions[this.loop.defAt[value]];}
  isInt64(f:constRef<IrFunction>,value:number):boolean{const t:number=f.values[value];return t>=0&&t<this.types.int64.length&&this.types.int64[t];}
  // Lectura de una variable (local o global) i64 que el bucle no modifica.
  variable(f:constRef<IrFunction>,i:rc<IrInstruction>):number{
    if(i.op!="load"||i.place<0)return -1;const p:rc<IrPlace>=f.places[i.place];
    if(p.kind!="local")return -1;return placeKey(p,i.place);
  }
  invariant(f:constRef<IrFunction>,value:number):boolean{
    if(!this.has(value)||!this.isInt64(f,value))return false;const i:rc<IrInstruction>=this.def(f,value);
    if(i.op=="constant")return isDigits(i.text);
    if(i.op=="load"){const key:number=this.variable(f,i);return key>=0&&key!=this.counterKey&&!inList(this.written,key);}
    if(i.op=="binary"&&i.operands.length==2&&(i.text=="+"||i.text=="-"||i.text=="*"))return this.invariant(f,i.operands[0])&&this.invariant(f,i.operands[1]);
    return false;
  }
  // `invariante + j` (coeficiente +1): creciente con j, así que sus extremos están en los de j.
  affine(f:constRef<IrFunction>,value:number):boolean{
    if(!this.has(value)||!this.isInt64(f,value))return false;const i:rc<IrInstruction>=this.def(f,value);
    if(i.op=="load")return this.variable(f,i)==this.counterKey;
    if(i.op=="binary"&&i.operands.length==2){
      if(i.text=="+")return (this.affine(f,i.operands[0])&&this.invariant(f,i.operands[1]))||(this.invariant(f,i.operands[0])&&this.affine(f,i.operands[1]));
      if(i.text=="-")return this.affine(f,i.operands[0])&&this.invariant(f,i.operands[1]);
    }
    return false;
  }
}
export function planRangeLoops(f:constRef<IrFunction>,types:RangeTypes):RangeLoop[] {
  let result:RangeLoop[]=[];
  if(f.asynchronous||f.generator)return result;
  const count:number=f.blocks.length;
  let preds:number[][]=[];for(let b:number=0;b<count;b=b+1)preds.push([]);
  for(let b:number=0;b<count;b=b+1)for(const t of f.blocks[b].targets)if(t>=0&&t<count)preds[t].push(b);
  for(let back:number=0;back<count;back=back+1){
    const tb:rc<IrBlock>=f.blocks[back];
    if(tb.terminator!="jump"||tb.targets.length!=1)continue;
    const header:number=tb.targets[0];
    if(header<=0||header>=count||header==back)continue;
    const hb:rc<IrBlock>=f.blocks[header];
    if(hb.terminator!="branch"||hb.targets.length!=2||hb.value<0)continue;
    // Bloques del bucle natural: los que llegan a `back` sin pasar por `header`.
    let inside:boolean[]=[];for(let b:number=0;b<count;b=b+1)inside.push(false);
    inside[header]=true;let stack:number[]=[back];if(back!=header)inside[back]=true;
    let top:number=0;while(top<stack.length){const at:number=stack[top];top+=1;for(const p of preds[at]){if(!inside[p]){inside[p]=true;stack.push(p);}}}
    let ok:boolean=inside[hb.targets[0]]&&!inside[hb.targets[1]];
    let loopPreds:number=0;for(const p of preds[header])if(inside[p])loopPreds+=1;
    if(loopPreds!=1)ok=false;
    let blocks:number[]=[];
    for(let b:number=0;b<count&&ok;b=b+1){
      if(!inside[b])continue;blocks.push(b);
      if(b==header)continue;
      const blk:rc<IrBlock>=f.blocks[b];
      if(blk.terminator!="jump"&&blk.terminator!="branch")ok=false;
      for(const t of blk.targets)if(!inside[t])ok=false;
      for(const p of preds[b])if(!inside[p])ok=false;
    }
    if(!ok)continue;
    // Las entradas desde fuera han de ser saltos/ramas (se les añade la guarda).
    for(const p of preds[header])if(!inside[p]&&f.blocks[p].terminator!="jump"&&f.blocks[p].terminator!="branch")ok=false;
    if(!ok)continue;
    // Sin ciclos dentro del cuerpo (solo bucles innermost): se retiran los bloques sin predecesores pendientes.
    {
      let indegree:number[]=[];for(let b:number=0;b<count;b=b+1)indegree.push(0);
      for(const b of blocks)if(b!=header)for(const t of f.blocks[b].targets)if(t!=header)indegree[t]+=1;
      let queue:number[]=[];for(const b of blocks)if(b!=header&&indegree[b]==0)queue.push(b);
      let head:number=0;
      while(head<queue.length){const at:number=queue[head];head+=1;for(const t of f.blocks[at].targets){if(t==header)continue;indegree[t]-=1;if(indegree[t]==0)queue.push(t);}}
      if(queue.length!=blocks.length-1)continue;
    }
    const loop:RangeLoop=new RangeLoop(header,back);loop.blocks=blocks;
    for(let v:number=0;v<f.values.length;v=v+1){loop.defBlock.push(-1);loop.defAt.push(-1);}
    for(const b of blocks)for(let at:number=0;at<f.blocks[b].instructions.length;at=at+1){const r:number=f.blocks[b].instructions[at].result;if(r>=0){loop.defBlock[r]=b;loop.defAt[r]=at;}}
    const analysis:RangeAnalysis=new RangeAnalysis(loop,types);
    // Solo instrucciones sin efectos fuera de variables numéricas y elementos.
    for(const b of blocks)for(const i of f.blocks[b].instructions){
      if(i.op=="constant"||i.op=="binary")continue;
      if(i.op=="load"||i.op=="store"){
        if(i.place<0){ok=false;continue;}
        const p:rc<IrPlace>=f.places[i.place];
        if(p.kind!="local"&&p.kind!="index"){ok=false;continue;}
        if(p.kind=="index"&&!(p.base>=0&&types.array[f.places[p.base].typeId]))ok=false;
        if(i.op=="store"){
          if(!(p.typeId>=0&&p.typeId<types.scalar.length&&types.scalar[p.typeId])){ok=false;continue;}
          if(p.kind=="local")analysis.written.push(placeKey(p,i.place));
        }
        continue;
      }
      ok=false;
    }
    if(!ok)continue;
    // Contador: `j < B` o `j <= B` en el encabezado y un único `j = j + paso` en `back` con paso invariante.
    if(hb.instructions.length==0)continue;
    const cmp:rc<IrInstruction>=hb.instructions[hb.instructions.length-1];
    if(cmp.op!="binary"||(cmp.text!="<"&&cmp.text!="<=")||cmp.result!=hb.value||cmp.operands.length!=2)continue;
    for(const i of hb.instructions)if(i.op!="constant"&&i.op!="load"&&i.op!="binary")ok=false;
    if(!ok)continue;
    if(!analysis.has(cmp.operands[0])||!analysis.isInt64(f,cmp.operands[0]))continue;
    const jLoad:rc<IrInstruction>=analysis.def(f,cmp.operands[0]);
    if(jLoad.op!="load")continue;
    const key:number=analysis.variable(f,jLoad);if(key<0)continue;
    analysis.counterKey=key;
    let steps:number=0;let stepValue:number=-1;
    for(const b of blocks)for(const i of f.blocks[b].instructions){
      if(i.op!="store"||f.places[i.place].kind!="local"||placeKey(f.places[i.place],i.place)!=key)continue;
      steps+=1;
      if(b!=back||i.operands.length!=1)continue;
      if(!analysis.has(i.operands[0])||!analysis.isInt64(f,i.operands[0]))continue;
      const sum:rc<IrInstruction>=analysis.def(f,i.operands[0]);
      if(sum.op!="binary"||sum.text!="+"||sum.operands.length!=2||!analysis.has(sum.operands[0])||!analysis.has(sum.operands[1]))continue;
      const l:rc<IrInstruction>=analysis.def(f,sum.operands[0]);const r:rc<IrInstruction>=analysis.def(f,sum.operands[1]);
      if(l.op=="load"&&analysis.variable(f,l)==key&&analysis.invariant(f,sum.operands[1]))stepValue=sum.operands[1];
      else if(r.op=="load"&&analysis.variable(f,r)==key&&analysis.invariant(f,sum.operands[0]))stepValue=sum.operands[0];
    }
    if(steps!=1||stepValue<0)continue;
    // El contador no se modifica en ningún otro sitio: quitarlo de `written` para `invariant`
    // se evita comparando con counterKey; el límite no puede depender de nada escrito en el bucle.
    if(!analysis.invariant(f,cmp.operands[1]))continue;
    loop.counter=key;loop.bound=cmp.operands[1];loop.step=stepValue;loop.inclusive=cmp.text=="<=";
    // Accesos: solo en bloques que se ejecutan antes del paso (ni encabezado ni `back`).
    for(const b of blocks){
      if(b==header||b==back)continue;
      for(const i of f.blocks[b].instructions){
        if((i.op!="load"&&i.op!="store")||i.place<0)continue;
        const p:rc<IrPlace>=f.places[i.place];
        if(p.kind!="index")continue;
        const base:rc<IrPlace>=f.places[p.base];
        // Acepta array directo (`local`) y `Rc<array>` / `ref<array>` (`deref` de un `local` invariante).
        const baseOk:boolean=base.kind=="local"||(base.kind=="deref"&&base.base>=0&&f.places[base.base].kind=="local");
        if(!baseOk||p.index<0)continue;
        if(!(analysis.invariant(f,p.index)||analysis.affine(f,p.index)))continue;
        if(inList(loop.accesses,i.place))continue;
        // El lugar no puede usarse fuera del bucle (la guarda solo cubre este).
        let outside:boolean=false;
        for(let o:number=0;o<count&&!outside;o=o+1){if(inside[o])continue;for(const j of f.blocks[o].instructions)if(j.place==i.place)outside=true;}
        if(!outside)loop.accesses.push(i.place);
      }
    }
    if(loop.accesses.length>0)result.push(loop);
  }
  return result;
}
