import {IrProject,IrType,IrFunction,IrInstruction,IrSource,IrDispatch,IrAnnotation,IrPlace,IrBlock,IrRuntimeContract,irOperationIndex} from "../../ir/model";
import { exitProcess } from "estatic:process/args";
import {cppType,asyncCallee,globalCalls,asyncCalls,stringMethods,terminalMethods,objectMethod} from "./tables";
import {contentHash} from "../../platform/index";
import {planRangeLoops,placeKey,RangeLoop,RangeTypes} from "./ranges";
import {quoteCpp,integerIndex,uniqueStrings,parseNumber,numericBase,validNumber,validCppSymbol,validHeader,binaryHelper,arrayIndex,inspectString} from "./support";
export class RuntimeBackends {
 libuv:boolean;curl:boolean;tls:boolean;ioUring:boolean;
 constructor(){this.libuv=false;this.curl=false;this.tls=false;this.ioUring=false;}
}
// Una unidad de compilación del modo por módulo (#178): `name` es el archivo
// (.cpp) y `module` el archivo fuente cuyas funciones contiene ("" = main).
export class IrCppUnit {
 // header (#192): cabecera que incluye la unidad: "program.hpp" o la de su librería.
 name:string;module:string;text:string;header:string;
 constructor(name:string,module:string,text:string,header:string="program.hpp"){this.name=name;this.module=module;this.text=text;this.header=header;}
}
// Cabecera propia de una librería instalada (#192, paso 3b): solo sus tipos,
// prototipos y globales extern. Sus unidades la incluyen a ella y no a
// program.hpp, así que su C++ no depende del resto del proyecto y sus .o se
// pueden reutilizar entre compilaciones y proyectos.
export class IrCppLibrary {
 name:string;root:string;text:string;
 constructor(name:string,root:string,text:string){this.name=name;this.root=root;this.text=text;}
}
export class IrCppResult {
 cpp:string;headers:string[];runtimeBackends:RuntimeBackends;capabilities:string[];
 // Modo por módulo (#178): cabecera común (tipos, prototipos y globales extern)
 // y una unidad por módulo fuente con los cuerpos de sus funciones; `cpp` sigue
 // siendo el programa entero en un único archivo (modo unity).
 header:string;units:IrCppUnit[];libraries:IrCppLibrary[];
 // Argumentos de enlazado de los módulos del programa con @link (#215), en orden y sin repetir.
 links:string[];
 constructor(cpp:string,headers:string[],backends:RuntimeBackends,capabilities:string[]){
 this.cpp=cpp;this.headers=headers;this.runtimeBackends=backends;this.capabilities=capabilities;this.header="";this.units=[];this.libraries=[];this.links=[];}
}
// "m" -> ["-lm"]; "-framework Cocoa" -> ["-framework","Cocoa"]. "" marca un nombre inválido.
export function linkArguments(value:string):string[]{
 if(value.startsWith("-")){let parts:string[]=[];for(const part of value.split(" "))if(part!="")parts.push(part);return parts.length==0?[""]:parts;}
 if(value==""||value.includes(" ")||value.includes("/")||value.includes("\\"))return [""];
 return ["-l"+value];
}
export class HeaderSet {
 // log: cada add(), repetido o no, para saber qué cabeceras usa cada tipo o función.
 values:string[];log:string[];
 constructor(){this.values=["runtime/ets_runtime.hpp","runtime/ets_ir.hpp"];this.log=[];}
 add(value:string):void{this.log.push(value);if(!this.values.includes(value))this.values.push(value);}
}
const recordKinds:string[]=["record","interface","intersection","variant"];
const sumKinds:string[]=["sum","union"];
// Operaciones que se quedan con sus operandos: un temporal de un solo uso se mueve.
const consumers:string[]=["call","taskCreate","aggregate","record","variant","some","result","own","convert","store"];
// Operaciones cuyo C++ da siempre un valor nuevo, nunca una referencia.
const freshValues:string[]=["constant","call","callIndirect","move","binary","aggregate","record","variant"];
const comparisons:string[]=["==","!=","<",">","<=",">="];
const arithmetic:string[]=["+","-","*","/","%","&","|","^","<<",">>"];

/** A pure consumer of verified ets-ir-2. It never consults or reconstructs ASTs. */
export class IrCppGenerator {
  headers:HeaderSet;links:string[];
  backends:RuntimeBackends;
  processIo:boolean;
  project:IrProject;
  // inlined[v]: expresión C++ que sustituye al temporal v ("" si se materializa).
  rangeLoops:RangeLoop[];rangeSafe:number[];rangeKinds:RangeTypes;rangeFast:number;rangeTypes:boolean;
  // Excepciones (#533): si el programa lanza o captura, el tipo de lo que lanza y los bloques que se emiten de una función con try.
  throws:boolean;errorType:number;reachedBlocks:boolean[];
  loose:number[]=[];
  // --ref-objects (#534): los rc son Ref, Rc y Fn (runtime/ets_ref.hpp). Nombre de cada clase y si es de un módulo con el modo.
  // Lo que console.log necesita saber de cada clase e interfaz, si se imprime alguna.
  inspected:Map<string,string>=new Map<string,string>();
  refs:boolean=false;classNames:Map<string,string>=new Map<string,string>();accessors:string[]=[];accessorKeys:string[]=[];
  // Variables de la función que viven en una celda compartida con sus closures.
  cells:number[]=[];scopedCells:number[]=[];
  inlined:string[];
  // Variable a la que va a parar otra que solo hace de puente (planBridges); -1 si es ella misma.
  bridges:number[];crossed:number[];
  consuming:number[];cppGenerators:number[];shared:boolean;dlExports:number[];dlNames:string[];layoutDone:number[];layoutActive:number[];layoutOutput:string[];
  // Nombres C++ estables (#192): función, tipo y global se nombran por su
  // identidad (symbolId, firma, sustituciones) y no por su posición en el
  // programa. Así una unidad no cambia porque otro módulo gane o pierda
  // funciones, y una librería genera el mismo C++ en cualquier proyecto.
  functionNames:string[];typeNames:string[];globalNames:string[];usedNames:Map<string,number>;
  // Paso 3b: carpetas de librerías y, para separarlas, qué cabeceras usó cada
  // tipo emitido (layoutIds/layoutHeaders, paralelos a layoutOutput) y cada función.
  libraryRoots:string[];layoutIds:number[];layoutHeaders:string[][];functionHeaders:string[][];
  constructor(project: IrProject) { this.throws=false;this.errorType=-1;for(const f of project.functions){if(f.tries.length>0){this.throws=true;for(const r of f.tries)for(const ins of f.blocks[r.handler].instructions)if(ins.op=="caught"&&this.errorType<0)this.errorType=ins.typeId;}for(const b of f.blocks)if(b.terminator=="throw"){this.throws=true;if(this.errorType<0)this.errorType=f.values[b.value];}}
    // reject(error) también lanza, en quien espera la promesa.
    for(const contract of project.runtimeContracts)if(contract.name=="Promise.catch"){this.throws=true;const inputs:number[]=project.typeDefinitions[contract.parameters[1]].arguments;if(inputs.length==2)this.errorType=inputs[0];}
    for(const contract of project.runtimeContracts)if(contract.name=="!Promise.reject"){this.throws=true;this.errorType=contract.parameters[0];}else if(contract.name=="!Promise.new"){const inputs:number[]=project.typeDefinitions[contract.parameters[0]].arguments;if(inputs.length==3){this.throws=true;this.errorType=project.typeDefinitions[inputs[1]].arguments[0];}}this.reachedBlocks=[];this.project=project;this.anyDeclared=[];this.dynamic=false;for(const shape of project.typeDefinitions)if(shape.kind=="any")this.dynamic=true;this.headers=new HeaderSet();this.links=[];this.backends=new RuntimeBackends();this.processIo=false;this.inlined=[];this.bridges=[];this.crossed=[];this.consuming=[];this.rangeLoops=[];this.rangeSafe=[];this.rangeKinds=new RangeTypes();this.rangeFast=-1;this.rangeTypes=false;this.cppGenerators=[];this.shared=false;this.dlExports=[];this.dlNames=[];this.layoutDone=[];this.layoutActive=[];this.layoutOutput=[];this.functionNames=[];this.typeNames=[];this.globalNames=[];this.usedNames = new Map<string,number>(); this.stableIds = new Map<string,string>();this.libraryRoots=[];this.layoutIds=[];this.layoutHeaders=[];this.functionHeaders=[];this.assignNames();for(const a of project.annotations)if(a.name=="inspected")for(let k:number=0;k+1<a.arguments.length;k=k+2)this.inspected.set(a.arguments[k],a.arguments[k+1]);for(const a of project.annotations)if(a.name=="refObjects"){this.refs=true;for(let k:number=0;k+1<a.arguments.length;k=k+2)this.classNames.set(a.arguments[k],a.arguments[k+1]);} }
  // Los tipos del IR nombran las clases por su sid ("#123"), que cambia en
  // cuanto se añade una declaración en cualquier módulo. Para que los nombres
  // C++ (y con ellos las unidades y la caché de objetos) no cambien por un
  // cambio en otro módulo, las identidades usan el symbolId estable del tipo.
  stableIds:Map<string,string>;
  canonicalType(text:string):string{
    if(text.indexOf("#",0)<0)return text;let out:string[]=[];let at:number=0;
    while(at<text.length){
      const c:number=text.charCodeAt(at);
      if(c==35){let end:number=at+1;while(end<text.length&&text.charCodeAt(end)>=48&&text.charCodeAt(end)<=57)end=end+1;
        if(end>at+1){const token:string=text.slice(at,end);const stable:Optional<string>=this.stableIds.get(token);out.push(stable.isPresent()?"#"+stable.value():token);at=end;continue;}}
      out.push(text.slice(at,at+1));at=at+1;
    }
    return out.join("");
  }
  // Etiqueta legible de un tipo con nombre: sin los sids ("#123" → "").
  readableType(text:string):string{let out:string="";let at:number=0;while(at<text.length){const c:number=text.charCodeAt(at);if(c==35){at=at+1;while(at<text.length&&text.charCodeAt(at)>=48&&text.charCodeAt(at)<=57)at=at+1;continue;}out=out+text.slice(at,at+1);at=at+1;}return out;}
  assignNames():void{
    this.stableIds=new Map<string,string>();
    for(let k:number=0;k<this.project.types.length&&k<this.project.typeDefinitions.length;k=k+1){const text:string=this.project.types[k];if(text.startsWith("#")&&text.length>1&&this.project.typeDefinitions[k].symbolId!=""){let digits:boolean=true;for(let at:number=1;at<text.length;at=at+1){const c:number=text.charCodeAt(at);if(c<48||c>57)digits=false;}if(digits)this.stableIds.set(text,this.project.typeDefinitions[k].symbolId);}}
    // substitutionFrom no entra: son los parámetros de tipo de symbol, con sids que
    // cambian al editar cualquier módulo (y recompilaban unidades sin cambios, #344).
    for(let k:number=0;k<this.project.functions.length;k=k+1){
      const symbol:string=this.project.functions[k].symbolId;const name:string=this.project.functions[k].name;
      const location:string=symbol==""?this.project.functions[k].source.moduleId+"@"+numberToString(this.project.functions[k].source.start):"";
      const key:string=symbol+"|"+name+"|"+this.canonicalType(this.project.functions[k].signature)+"|"+this.canonicalType(this.project.functions[k].substitutionTo.join(","))+"|"+location;
      const named:string=this.stableName("ir_f",name,key);this.functionNames.push(named);
    }
    for(let k:number=0;k<this.project.typeDefinitions.length;k=k+1){
      const symbol:string=this.project.typeDefinitions[k].symbolId;const text:string=k<this.project.types.length?this.project.types[k]:"";
      const named:string=this.stableName("ir_t",symbol==""?"":this.readableType(text),this.project.typeDefinitions[k].kind+"|"+symbol+"|"+this.canonicalType(text));this.typeNames.push(named);
    }
    for(let k:number=0;k<this.project.globals.length;k=k+1){
      const symbol:string=this.project.globals[k].symbolId;const name:string=this.project.globals[k].name;
      const named:string=this.stableName("ir_g",name,symbol+"|"+name+"|"+(symbol==""?this.project.globals[k].source.moduleId+"@"+numberToString(this.project.globals[k].source.start):""));this.globalNames.push(named);
    }
  }
  // "ir_f" + "_calc" + "_" + 12 hex del hash de la identidad (+ "_2"… si dos
  // identidades distintas coinciden). El mapa es un campo: pasado como
  // parámetro se copiaría en cada llamada.
  stableName(prefix:string,label:string,key:string):string{
    let readable:string="";for(let k:number=0;k<label.length&&readable.length<24;k=k+1){const c:number=label.charCodeAt(k);readable=readable+((c>=48&&c<=57)||(c>=65&&c<=90)||(c>=97&&c<=122)?label.slice(k,k+1):"_");}
    const base:string=prefix+(readable==""?"":"_"+readable)+"_"+contentHash(key).slice(0,12);
    let name:string=base;let n:number=2;while(this.usedNames.has(name)){name=base+"_"+numberToString(n);n=n+1;}
    this.usedNames.set(name,1);return name;
  }
  functionName(id:number):string{return id>=0&&id<this.functionNames.length?this.functionNames[id]:"ir_f"+numberToString(id);}
  typeName(id:number):string{return id>=0&&id<this.typeNames.length?this.typeNames[id]:"ir_t"+numberToString(id);}
  globalName(id:number):string{return id>=0&&id<this.globalNames.length?this.globalNames[id]:"ir_g"+numberToString(id);}
  fail(message:string,source:rc<IrSource>=new IrSource("","","",-1,0,0)):string{printError("IR_CPP_UNSUPPORTED: "+source.file+":"+numberToString(source.start)+": "+message);exitProcess(1);return "";}
  shape(id:number):rc<IrType>{if(id<0||id>=this.project.typeDefinitions.length)this.fail("Tipo IR inexistente: "+numberToString(id));return this.project.typeDefinitions[id];}
  // Un rc de una clase o una interfaz, o una unión de ellos: en C++, siempre Ref.
  isRef(id:number):boolean{if(!this.refs||id<0)return false;const s=this.shape(id);if(["rc","constRc"].includes(s.kind))return this.record(s.arguments[0]);if(s.kind!="sum")return false;for(const part of s.arguments)if(!this.isRef(part))return false;return true;}
  dynamic:boolean;anyDeclared:string[];
  isShared(id:number):boolean{return id>=0&&["rc","constRc"].includes(this.shape(id).kind);}
  inspectedMembers(id:number):string{
    const s=this.shape(id);
    // A & { b?: T }: los opcionales de cada parte.
    if(s.kind=="intersection"&&!this.isInterface(id)){let all:string[]=[];for(const part of s.arguments){let base:number=part;const outer=this.shape(part);if(outer.kind=="rc")base=outer.arguments[0];const inner=this.shape(base);const label:string=inner.symbolId;const own:string=this.inspected.get(label)??"";if(own.startsWith("i")&&own.length>1)all.push(own.slice(1,own.length));}return all.length==0?"":`static constexpr const char* ets_optional=${quoteCpp(","+all.join(",")+",")};`;}
    const known:string=this.inspected.get(s.symbolId)??"";if(known==""||this.isInterface(id))return "";const text:string=known.slice(1,known.length);
    if(known.startsWith("i"))return text==""?"":`static constexpr const char* ets_optional=${quoteCpp(","+text+",")};`;
    const failure:boolean=["name","message","cause"].every((name:string):boolean=>s.names.includes(name));
    return `static constexpr const char* ets_class=${quoteCpp(text)};${failure?"static constexpr bool ets_error=true;":""}`;
  }
  className(id:number):string{const symbol:string=this.shape(id).symbolId;const known:Optional<string>=this.classNames.get(symbol);return known.isPresent()?known.value():"";}
  refClass(id:number):boolean{return this.refs&&this.className(id).startsWith("ref ");}
  // Clases concretas que puede tener un Ref de ese tipo.
  classesOf(id:number):number[]{let found:number[]=[];const s=this.shape(id);if(["rc","constRc"].includes(s.kind))return this.classesOf(s.arguments[0]);if(s.kind=="sum"){for(const part of s.arguments)for(const c of this.classesOf(part))if(!found.includes(c))found.push(c);return found;}if(!this.isInterface(id)&&(s.kind!="record"||(s.variants.length==0&&s.tag!="abstract"))){found.push(id);return found;}for(const c of s.variants)if(!found.includes(c))found.push(c);return found;}
  // El tipo C++ con la clase de cada objeto a la vista, para leerlo de un JSON.
  typedType(id:number):string{
    const s=this.shape(id);const a:number[]=s.arguments;
    // Con any, también el tipo de una función o de una promesa lleva sus clases a la vista.
    if(this.dynamic&&s.kind=="function"){let inputs:string[]=[];const rest:boolean=this.restFunction(id);for(let k:number=0;k<a.length-1;k=k+1)inputs.push(["ref","constRef"].includes(this.shape(a[k]).kind)?this.parameterType(a[k]):rest&&k==a.length-2?`ets::ir::RestOf<${this.typedType(a[k])}>`:this.typedType(a[k]));return `${this.refs?"ets::ir::Fn":"std::function"}<${this.typedType(a[a.length-1])}(${inputs.join(",")})>`;}
    if(this.dynamic&&s.kind=="Promise"){this.cppTypeId(id);return `ets::Task<${this.typedType(a[0])}>`;}if(this.dynamic&&s.kind=="Set")return `ets::Set<${this.typedType(a[0])}>`;
    if(this.isRef(id)){let own:string[]=[];for(const part of s.kind=="sum"?a:[id]){const body:number=this.shape(part).arguments[0];if(!this.isInterface(body)||this.widened(body))own.push(this.concreteType(body));else for(const c of this.classesOf(body))own.push(this.concreteType(c));}return own.length==0?"ets::ir::Ref":`ets::ir::RefTo<${own.join(",")}>`;}
    if(this.isShared(id))return `ets::ir::Rc<${this.typedType(a[0])}>`;
    if(s.kind=="array")return this.project.types[a[0]]=="boolean"?this.cppTypeId(id):`std::vector<${this.typedType(a[0])}>`;
    if(s.kind=="Optional")return `ets::Optional<${this.typedType(a[0])}>`;if(s.kind=="Result")return `ets::Result<${this.typedType(a[0])}>`;
    if(s.kind=="Map")return `ets::Map<${this.typedType(a[0])},${this.typedType(a[1])}>`;
    if(s.kind=="tuple"){let parts:string[]=[];for(const t of a)parts.push(this.typedType(t));return `std::tuple<${parts.join(",")}>`;}
    return this.cppTypeId(id);
  }
  // ¿Su último parámetro es ...resto? Solo importa si el programa usa any: la llamada llega con los argumentos sueltos.
  restFunction(id:number):boolean{if(!this.dynamic)return false;const text:string=this.project.types[id];let depth:number=0;for(let at:number=1;at<text.length;at=at+1){const c:number=text.charCodeAt(at);if(c==40||c==91||c==60)depth=depth+1;if((c==41||c==93||(c==62&&text.charCodeAt(at-1)!=61))){if(depth==0)return false;depth=depth-1;}if(depth==0&&c==46&&text.slice(at,at+3)=="..."&&(text.charAt(at-1)=="("||text.charAt(at-1)==","))return true;}return false;}
  // Las operaciones de docs/any.md. En C++ son las funciones ets::ir::any_* de runtime/ets_any.hpp.
  anyCall(f:constRef<IrFunction>,i:constRef<IrInstruction>,name:string):string{
    this.headers.add("runtime/ets_any.hpp");let args:string[]=[];for(let k:number=0;k<i.operands.length;k=k+1)args.push(this.runtimeArgument(f,i,k));const all:string=args.join(",");const A:string="ets::ir::any_";const text:string=quoteCpp(i.text);
    if(name=="absent")return i.text=="null"?"ets::ir::Any::null()":"ets::ir::Any()";
    if(name=="from")return `${A}from_moved<${this.typedType(f.values[i.operands[0]])}>(${all})`;
    if(name=="to"){this.anyAsync(i.typeId);return `${A}to<${this.typedType(i.typeId)}>(${all},${text})`;}
    if(name=="promise"){this.anyAsync(i.typeId);return `${A}to<${this.typedType(i.typeId)}>(${A}from_moved<${this.typedType(f.values[i.operands[0]])}>(${all}),${text})`;}
    if(["await","all","race","any","allSettled"].includes(name)){this.anyAsync(i.typeId);return `${A}${name=="allSettled"?"all_settled":name}(${all})`;}
    if(name=="print")return `${i.text}(${A}line(${all}))`;
    if(name=="get")return `([](const ets::ir::Any& object){static ets::ir::AnySite site{${text}};return ${A}get(site,object);}(${all}))`;
    if(name=="method"||name=="methodAll"){const split:number=i.text.indexOf(" ",0);return `([&]{static ets::ir::AnySite site{${quoteCpp(i.text.slice(0,split))},${quoteCpp(i.text.slice(split+1,i.text.length))}};return ${A}${name=="method"?"send":"send_all"}(site,${all});}())`;}
    if(name=="destructure"){const split:number=i.text.indexOf(" ",0);return `${A}destructure(${all},${quoteCpp(i.text.slice(0,split))},${quoteCpp(i.text.slice(split+1,i.text.length))})`;}
    if(name=="set")return `([](const ets::ir::Any& object,const ets::ir::Any& value){static ets::ir::AnySite site{${text}};${A}set(site,object,value);}(${args[0]},${args[1]}))`;
    if(name=="call"||name=="callAll")return `${A}${name=="call"?"call":"apply"}(${text},${all})`;
    if(name=="is")return `${A}is(${args[0]},${text})`;if(name=="instance")return `${A}instance<${this.typedType(i.signature)}>(${all})`;
    if(name=="array")return `${A}array(${[text,...args].join(",")})`;
    if(name=="object"){let names:string[]=[];for(const one of i.names)names.push(quoteCpp(one));return `${A}object(${[`{${names.join(",")}}`,...args].join(",")})`;}
    if(name=="iterate")return i.text=="in"?`${A}iter(${all},true)`:`${A}iter(${all},false,${quoteCpp(i.text.slice(3,i.text.length))})`;if(name=="typeof")return `std::string(${A}typeof(${all}))`;
    if(name=="unary")return `${A}${i.text=="-"?"negate":i.text=="~"?"invert":i.text=="n"?"numeric":i.text=="+"?"plus":i.text=="++"?"increment":"decrement"}(${all})`;
    if(name=="binary"||name=="test"){const known:string[]=["+","-","*","/","%","**","&","|","^","<<",">>",">>>","<",">","<=",">=","==","!=","===","!==","==~","!=~"];const ops:string[]=["Add","Sub","Mul","Div","Mod","Pow","And","Or","Xor","Shl","Shr","Ushr","Lt","Gt","Le","Ge","Same","Differ","Same","Differ","Equal","Unequal"];const at:number=arrayIndex(known,i.text);if(at<0)this.fail("Operador sin contrato sobre un any: "+i.text,i.source);return `${A}${name}<ets::ir::Op::${ops[at]}>(${all})`;}
    if(name=="static"||name=="staticAll"){
      const spread:boolean=name=="staticAll";const method:string=i.text;const first:string=args[0];
      if(method=="assign"){return spread?`${A}assign(${first},${A}items(${args[1]}))`:`${A}assign(${first},std::vector<ets::ir::Any>{${args.slice(2).join(",")}})`;}if(spread)this.fail("Object."+method+" con ...",i.source);
      return `${A}${method=="keys"?"key_list":method=="values"?"value_list":method=="entries"?"entry_list":method=="fromEntries"?"from_entries":"freeze"}(${first})`;
    }
    return `${A}${name=="newMap"?"new_map":name=="newSet"?"new_set":name}(${all})`;
  }
  anyAsync(id:number):void{let seen:Set<number>=new Set<number>();this.reachType(id,seen);for(const part of this.project.typeDefinitions)if(part.kind=="Promise"){this.headers.add("runtime/ets_any_async.hpp");this.backends.libuv=true;return;}}
  // Por clase, los métodos que el programa llama por su nombre sobre un any, y cómo se lanza un TypeError.
  anyTables():string[]{
    let texts:string[]=[];let owners:number[]=[];let rows:string[]=[];
    for(const d of this.project.dispatches)if(this.shape(d.interfaceType).kind=="any"){
      const target:rc<IrFunction>=this.project.functions[d.callee];const T:string=this.concreteType(d.concreteType);let args:string[]=[];const own:number=target.parameterTypes[0];
      args.push(this.isShared(own)?`(self.head->strong.up(),${this.isRef(own)?`ets::ir::Ref::adopt(self.head)`:this.cppTypeId(own)})`:`*static_cast<${T}*>(self.body())`);const rest:boolean=this.restFunction(d.signature);
      for(let k:number=1;k<target.parameterTypes.length;k=k+1){const p:number=target.parameterTypes[k];const plain:number=["ref","constRef"].includes(this.shape(p).kind)?this.inner(p):p;const typed:string=this.typedType(plain);const value:string=`ets::ir::any_parameter<${rest&&k==target.parameterTypes.length-1?`ets::ir::RestOf<${typed}>`:typed}>(args,count,${k-1})`;args.push(this.shape(p).kind=="ref"?`ets::ir::any_hold(${value})`:value);}
      const call:string=`${this.functionName(d.callee)}(${args.join(",")})`;const returns:number=target.returns;const wrapped:string=target.asynchronous&&this.shape(returns).kind!="Promise"?`ets::Task<${this.typedType(target.bodyReturns)}>`:this.project.types[returns]=="void"?"":this.typedType(returns);
      const row:string=`{${quoteCpp(d.name)},[](const ets::ir::Any& self,const ets::ir::Any* args,std::size_t count)->ets::ir::Any{(void)self;(void)args;(void)count;${wrapped==""?`${call};return ets::ir::Any();`:`return ets::ir::any_from_moved<${wrapped}>(${call});`}}}`;
      const at:number=arrayPlace(owners,d.concreteType);if(at<0){owners.push(d.concreteType);rows.push(row);}else rows[at]=rows[at]+","+row;
    }
    for(let k:number=0;k<owners.length;k=k+1){const T:string=this.concreteType(owners[k]);this.anyDeclared.push(`template<> std::span<const ets::ir::AnyMethod> ets::ir::any_methods<${T}>();`);texts.push(`template<> std::span<const ets::ir::AnyMethod> ets::ir::any_methods<${T}>(){static const ets::ir::AnyMethod table[]={${rows[k]}};return table;}`);}
    if(this.throws&&this.errorType>=0)for(const a of this.project.annotations)if(a.name=="anyError"){
      const made:number=indexText(a.arguments[0]);const T:string=this.concreteType(made);const shared:boolean=this.isRef(this.errorType);
      texts.push(`static void ets_any_throw(const std::string& message){${T} error{};error.ets_fields([&](const char* name,auto& field){using V=std::remove_cvref_t<decltype(field.get())>;if constexpr(std::is_same_v<V,std::string>)field.set(std::string(name)=="name"?std::string("TypeError"):message);else field.set(V{});});throw ${shared?`ets::ir::Ref::make(std::move(error))`:this.convert("error",made,this.errorType)};}\nstatic ets::ir::Any ets_any_caught(std::exception_ptr failure){try{std::rethrow_exception(failure);}catch(const ${this.cppTypeId(this.errorType)}& error){return ets::ir::any_from<${this.typedType(this.errorType)}>(error);}}\nstatic const bool ets_any_ready=(ets::ir::any_thrower=&ets_any_throw,ets::ir::any_caught=&ets_any_caught,true);`);break;
    }
    return texts;
  }
  // template<…> ets_typed: como ets_fields, con el tipo de cada campo.
  typedFields(id:number):string{if(!this.refs&&!this.dynamic)return "";const s=this.shape(id);let visits:string="";for(let k:number=0;k<s.fields.length;k=k+1)visits=visits+`f(${quoteCpp(s.names[k])},std::type_identity<${this.typedType(s.fields[k])}>{},f${k});`;return `template<class F>void ets_typed(F&& f){${visits}}`;}
  classOf(concrete:number,owner:number):boolean{let at:number=concrete;while(at>=0){if(at==owner)return true;if(this.shape(at).kind!="record")return false;at=this.shape(at).discriminatorType;}return false;}
  classList(id:number):string{let names:string[]=[];for(const c of this.classesOf(id))names.push(this.concreteType(c));return names.join(",");}
  // La alternativa de una interfaz por valor que guarda esa clase.
  boxOf(alt:number):string{return this.refClass(alt)?`ets::ir::Kept<${this.concreteType(alt)}>`:`ets::ir::Box<${this.concreteType(alt)}>`;}
  // Cada clase de un Ref, en un switch: body da el código de su rama.
  perClass(value:string,classes:constRef<number[]>,result:string,bodies:constRef<string[]>):string{let text:string="";for(let k:number=0;k<classes.length;k=k+1)text=text+`case ets::ir::ObjectClass<${this.concreteType(classes[k])}>::id:{auto& object=self.template as<${this.concreteType(classes[k])}>();(void)object;${bodies[k]}}`;return `([&]()->${result}{const ets::ir::Ref self=${value};switch(self.id()){${text}default:ets::ir::wrong_class();}}())`;}
  // Un campo leído a través de una interfaz: una función por campo, que lo busca según la clase.
  sameField(alt:number,at:number,wanted:number):boolean{return at>=0&&(this.shape(alt).fields[at]==wanted||(this.refs&&this.cppTypeId(this.shape(alt).fields[at])==this.cppTypeId(wanted)));}
  accessor(iface:number,index:number):string{
    const s=this.shape(iface);const name:string=`${this.typeName(iface)}_f${index}`;if(this.accessorKeys.includes(name))return name;this.accessorKeys.push(name);const F:string=`ets::ir::Field<${this.cppTypeId(s.fields[index])}>`;let text:string="";
    for(const c of this.classesOf(iface)){const at:number=arrayIndex(this.shape(c).names,s.names[index]);if(at>=0)text=text+`case ets::ir::ObjectClass<${this.concreteType(c)}>::id:return self.as<${this.concreteType(c)}>().f${at};`;}
    this.accessors.push(`inline ${F}& ${name}(const ets::ir::Ref& self){switch(self.id()){${text}default:ets::ir::wrong_class();}}`);return name;
  }
  cppTypeId(id: number): string {
    const s=this.shape(id);const  a=s.arguments;
    if(this.refs){
      if(this.isRef(id))return "ets::ir::Ref";
      if(s.kind=="rc"||s.kind=="constRc")return `ets::ir::Rc<${this.cppTypeId(a[0])}>`;
      if(s.kind=="weak")return `ets::ir::Weak<${this.record(a[0])?"ets::ir::Ref":this.shape(a[0]).kind=="function"?this.cppTypeId(a[0]):`ets::ir::Rc<${this.cppTypeId(a[0])}>`}>`;
      if(s.kind=="iterator"&&this.isShared(a[0])&&["Map","Set"].includes(this.shape(this.inner(a[0])).kind))return `ets::ir::TableCursor<${this.cppTypeId(this.inner(a[0]))}>`;
    }
    if(recordKinds.includes(s.kind)||sumKinds.includes(s.kind))return `${this.typeName(id)}`;
    switch(s.kind) {
      case "any": this.headers.add("runtime/ets_any.hpp");return "ets::ir::Any";
      case "scalar": if(this.project.types[id]=="symbol")this.headers.add("runtime/ets_symbol.hpp");if(this.project.types[id]=="bigint")this.headers.add("runtime/ets_bigint.hpp");return cppType(this.project.types[id]);
      // Un literal de tipo se materializa como su primitivo: en C++ el valor
      // concreto ya lo garantiza el checker.
      case "literal": return this.cppTypeId(s.discriminatorType);
      case "enum": return this.cppTypeId(a[0]);
      case "ptr": case "constPtr": return `std::unique_ptr<${s.kind=="constPtr"?"const ":""}${this.cppTypeId(a[0])}>`;
      case "rc": case "constRc": if(this.isInterface(a[0]))return `ets::ir::Shared<${s.kind=="constRc"?"const ":""}${this.cppTypeId(a[0])}>`;return `std::shared_ptr<${s.kind=="constRc"?"const ":""}${this.cppTypeId(a[0])}>`;
      case "weak": if(this.isInterface(a[0]))return `ets::ir::WeakShared<${this.cppTypeId(a[0])}>`;return `std::weak_ptr<${this.cppTypeId(a[0])}>`;
      case "WeakMap": this.headers.add("runtime/ets_weak.hpp");return `ets::WeakMap<${this.cppTypeId(a[0])},${this.cppTypeId(a[1])}>`;
      case "WeakSet": this.headers.add("runtime/ets_weak.hpp");return `ets::WeakSet<${this.cppTypeId(a[0])}>`;
      case "ref": case "constRef": return `${s.kind=="constRef"?"const ":""}${this.cppTypeId(a[0])}*`;
      case "readonly": return this.cppTypeId(a[0]);
      case "array": return `std::vector<${this.elementType(a[0])}>`;
      case "fixedArray": return `std::array<${this.cppTypeId(a[0])},${s.length}>`;
      case "tuple": case "pack": {
let _cppLoop75Result:string[]=[];
const _cppLoop75Input:number[]=a;
for(let _cppLoop75Index:number=0;_cppLoop75Index<_cppLoop75Input.length;_cppLoop75Index=_cppLoop75Index+1){
const n:number=_cppLoop75Input[_cppLoop75Index];
_cppLoop75Result.push(this.cppTypeId(n));continue;
}
return `std::tuple<${_cppLoop75Result.join(",")}>`;}
      // El `std::function` de un callback es parte del contrato observable: un
      // callback `(x: constRef<T>) => void` se declara `std::function<void(const T&)>`,
      // igual que stage 0 y que los overloads del runtime.
      case "function": {
let _cppLoop62Result:string[]=[];
const _cppLoop62Input:number[]=a.slice(0,-1);
for(let _cppLoop62Index:number=0;_cppLoop62Index<_cppLoop62Input.length;_cppLoop62Index=_cppLoop62Index+1){
const x:number=_cppLoop62Input[_cppLoop62Index];
_cppLoop62Result.push(_cppLoop62Index==_cppLoop62Input.length-1&&this.restFunction(id)?`ets::ir::RestOf<${this.parameterType(x)}>`:this.parameterType(x));continue;
}
return `${this.refs?"ets::ir::Fn":"std::function"}<${this.cppTypeId(a[a.length-1])}(${_cppLoop62Result.join(",")})>`;}
      case "Optional": return `ets::Optional<${this.cppTypeId(a[0])}>`;
      case "Result": {
        if (this.project.types[a[0]] == "void") {
          this.fail("No se puede generar Result<void>: el runtime C++ no admite Result<void> (usa std::optional<T> internamente). Indica un tipo concreto, por ejemplo Result<boolean>, y revisa las llamadas a ok()/err() sin tipo explícito.");
        }
        // Result<T, E> no necesita el bucle de eventos ni libuv (#205).
        this.headers.add("runtime/ets_result.hpp");
        return this.project.types[a[1]] == "string" ? `ets::Result<${this.cppTypeId(a[0])}>` : `ets::Result<${this.cppTypeId(a[0])},${this.cppTypeId(a[1])}>`;
      }
      case "Promise": this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;return `ets::Task<${this.cppTypeId(a[0])}>`;
      case "Generator": this.headers.add("runtime/ets_generator.hpp");return `ets::Generator<${this.cppTypeId(a[0])}${a.length>1?","+this.cppTypeId(a[1]):""}>`;
      case "AsyncGenerator": this.headers.add("runtime/ets_async_generator.hpp");return `ets::AsyncGenerator<${this.cppTypeId(a[0])}${a.length>1?","+this.cppTypeId(a[1]):""}>`;
      case "IteratorResult": this.headers.add("runtime/ets_generator.hpp");return `ets::IteratorResult<${this.cppTypeId(a[0])}>`;
      case "Map": case "Set": {
let _cppLoop76Result:string[]=[];
const _cppLoop76Input:number[]=a;
for(let _cppLoop76Index:number=0;_cppLoop76Index<_cppLoop76Input.length;_cppLoop76Index=_cppLoop76Index+1){
const n:number=_cppLoop76Input[_cppLoop76Index];
_cppLoop76Result.push(this.cppTypeId(n));continue;
}
return `ets::${s.kind}<${_cppLoop76Result.join(",")}>`;}
      case "iterator": return `std::size_t`;
      case "parameter": return "std::monostate"; // unused generic metadata, rejected when an executable slot needs it
      case "runtime": {
        const name=this.project.types[id];
        if(["ArrayBuffer","DataView","Int8Array","Uint8Array","Int16Array","Uint16Array","Int32Array","Uint32Array","Float32Array","Float64Array"].includes(name)){this.headers.add("runtime/ets_bytes.hpp");return cppType(name);}
        if(name=="Server"){this.httpServer();return "ets::Server";}
        if(name=="Request"||name=="Response"){this.httpServer();return name=="Request"?"const ets::HttpRequest*":"ets::HttpResponse*";}
        if(name=="HttpClientResponse"){this.headers.add("runtime/ets_http_curl_async.hpp");this.backends.libuv=true;this.backends.curl=true;return "ets::HttpClientResponse";}
        if(name=="Timer"){this.headers.add("runtime/ets_timer.hpp");this.backends.libuv=true;return "ets::Timer";}
        if(["JsonValue","Console","Regex","Request","Response","HttpClientResponse","TcpListener","TcpConnection","TlsContext","TlsConnection","CancellationSource","CancellationToken","Server","Timer","ProcessReadable","ProcessWritable","ChildProcess"].includes(name)) {
          if(["ProcessReadable","ProcessWritable","ChildProcess"].includes(name)){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;}
           if(name=="TlsContext"||name=="TlsConnection"){this.backends.tls=true;this.headers.add("runtime/ets_tls.hpp");}
           if(name=="Regex")this.headers.add("runtime/ets_regex.hpp");
          else if(!["JsonValue","Console","ProcessReadable","ProcessWritable","ChildProcess"].includes(name)){this.headers.add("runtime/ets_runtime_full.hpp");this.backends.libuv=true;}
          return cppType(name);
        }
      }
    }
    return this.fail(`Shape C++ sin representación: ${s.kind}`);
  }
  // Contrato de paso observable del dialecto (V22). Un `ref<T>` declarado es
  // una referencia C++ `T&` y un `constRef<T>` es `const T&`, igual que emite
  // stage 0 en `cppMemoryType`. `typeId()` sigue devolviendo `T*`/`const T*`
  // porque ese es el valor INTERNO que el IR necesita para los slots
  // (`std::optional` no admite referencias) y para los temporales de
  // préstamo; el backend que lo necesita es un detalle del backend.
  parameterType(id:number):string {
    const s=this.shape(id);
    if(s.kind=="ref") return `${this.cppTypeId(s.arguments[0])}&`;
    if(s.kind=="constRef") return `const ${this.cppTypeId(s.arguments[0])}&`;
    return this.cppTypeId(id);
  }
  // Un argumento de un parámetro prestado viaja como puntero dentro del IR y
  // se desreferencia al llegar a la firma: `T&`/`const T&`.
  dereferenceIfBorrowed(text:string,formal:number):string {
    if(formal<0)return text;
    return ["ref","constRef"].includes(this.shape(formal).kind)?`(*(${text}))`:text;
  }
  lentParameter(f:constRef<IrFunction>,position:number):boolean {
    let at:number=0;for(const p of f.places)if(p.parameter){if(at==position)return p.lent;at=at+1;}return false;
  }
  borrowArgument(f:constRef<IrFunction>,i:constRef<IrInstruction>,k:number,formal:number):string {
    if(formal<0) return this.operand(f,i,k);
    const s=this.shape(formal);
    if(!["ref","constRef"].includes(s.kind)) return this.operand(f,i,k);
    const actual=f.values[i.operands[k]];
    if(actual<0||!["ref","constRef"].includes(this.shape(actual).kind)) this.fail("Un parámetro prestado exige un argumento prestado",i.source);
    return this.dereferenceIfBorrowed(this.operand(f,i,k,false),formal);
  }
  isInterface(id:number):boolean { return ["interface","intersection"].includes(this.shape(id).kind)&&(this.shape(id).methods.length>0||this.shape(id).variants.length>0); }
  // Interfaz solo con campos que además guarda clases compartidas: su propio registro es una alternativa más.
  widened(id:number):boolean { return this.shape(id).kind!="record"&&this.shape(id).variants.includes(id); }
  concreteType(alt:number):string { return this.widened(alt)?`${this.typeName(alt)}_Own`:this.cppTypeId(alt); }
  interfaceVariant(id:number):string { {
let _cppLoop37Result:string[]=[];
const _cppLoop37Input:number[]=this.shape(id).variants;
for(let _cppLoop37Index:number=0;_cppLoop37Index<_cppLoop37Input.length;_cppLoop37Index=_cppLoop37Index+1){
const t:number=_cppLoop37Input[_cppLoop37Index];
_cppLoop37Result.push(this.boxOf(t));continue;
}
return `std::variant<${this.shape(id).variants.length>0?_cppLoop37Result.join(","):"std::monostate"}>`;} }
  httpServer():void {{
let _cppLoop51Result:boolean=false;
const _cppLoop51Input:IrAnnotation[]=this.project.annotations;
for(let _cppLoop51Index:number=0;_cppLoop51Index<_cppLoop51Input.length;_cppLoop51Index=_cppLoop51Index+1){
const a:IrAnnotation=_cppLoop51Input[_cppLoop51Index];
if(a.name=="cpp_drogon"||(a.name=="include"&&a.arguments.length==1&&a.arguments[0]=="runtime/lib/http/drogon.hpp")){_cppLoop51Result=true;break;}continue;
}
this.headers.add(_cppLoop51Result?"runtime/ets_http_drogon.hpp":"runtime/ets_http_httplib.hpp");}}
  elementType(id:number):string {return this.project.types[id]=="boolean"?"ets::ir::Boolean":this.project.types[id]=="void"?"std::monostate":this.cppTypeId(id);}
  // Canonical names are only diagnostics. C++ identifiers come exclusively from IDs.
  record(id:number): boolean { return recordKinds.includes(this.shape(id).kind); }
  choices(id:number): number[] { const s=this.shape(id);return s.kind=="union"?s.variants:s.arguments; }
  numeric(id:number): boolean { return this.shape(id).numericKind!="none"; }
  deref(value:string,id:number):string { if(this.isRef(id)&&this.isShared(id)&&!this.isInterface(this.shape(id).arguments[0]))return `(${value}).template as<${this.concreteType(this.shape(id).arguments[0])}>()`;return ["ref","constRef","ptr","constPtr","rc","constRc"].includes(this.shape(id).kind)?`(*(${value}))`:value; }
  inner(id:number):number { return ["ref","constRef","ptr","constPtr","readonly","rc","constRc"].includes(this.shape(id).kind)?this.shape(id).arguments[0]:id; }
  literal(text:string,id:number):string {
    const s=this.shape(id);if(s.kind=="enum")return this.literal(text,s.arguments[0]);
    const name=this.project.types[id];
    if(name=="string")return `std::string(${quoteCpp(text)},${text.length})`;
    if(name=="bigint")return `ets::BigInt(${quoteCpp(text)})`;
    if(name=="boolean"){if(!["true","false"].includes(text))this.fail("Constante boolean inválida");return text;}
    const raw=text.replaceAll("_","");
    if(!validNumber(raw))this.fail("Constante numérica inválida");
    if(name=="i64")return raw=="-9223372036854775808"?"(-9223372036854775807LL-1LL)":raw+"LL";
    if(name=="u64")return raw+"ULL";
    if(s.numericKind=="float"){
      // C++ escribe los octales sin la o (0o77 es 077); sin ".0", que lo haría decimal.
      let floating=raw;if(numericBase(raw)==8){const sign:number=raw.startsWith("-")?1:0;return "static_cast<"+this.cppTypeId(id)+">("+raw.slice(0,sign+1)+raw.slice(sign+2,raw.length)+")";}
      if(numericBase(raw)==10&&!floating.includes(".")&&!floating.includes("e")&&!floating.includes("E"))floating+=".0";
      return "static_cast<"+this.cppTypeId(id)+">("+floating+")";
    }
    let cppRaw=raw;const pos=raw.startsWith("-")?1:0;
    if(raw.slice(pos,pos+2)=="0o"||raw.slice(pos,pos+2)=="0O")cppRaw=raw.slice(0,pos+1)+raw.slice(pos+2,raw.length);
    return "static_cast<"+this.cppTypeId(id)+">("+cppRaw+")";
  }

  // Lo que cambia con --ref-objects; "" si la conversión es la de siempre.
  convertShared(value:string,from:number,to:number):string {
    const a=this.shape(from);const b=this.shape(to);const T:string=this.cppTypeId(to);if(["ref","constRef","literal","enum","readonly"].includes(a.kind)||["ref","constRef","literal","enum","readonly"].includes(b.kind))return "";
    if(this.isRef(from)&&this.isRef(to))return value;
    if(b.kind=="weak"&&this.isShared(from))return T+"("+value+")";
    if(this.isShared(from)&&this.isShared(to))return this.cppTypeId(from)==T?value:`${T}::make(${this.convert(`(*(${value}))`,a.arguments[0],b.arguments[0])})`;
    if(this.isShared(to)&&!["sum","union","Optional"].includes(a.kind))return this.isRef(to)?`ets::ir::own_object(${a.kind=="record"||a.kind=="variant"||this.shape(b.arguments[0]).kind!="record"?value:this.convert(value,from,b.arguments[0])})`:`${T}::make(${this.convert(value,from,b.arguments[0])})`;
    if(this.isRef(from)&&!["sum","union","Optional"].includes(b.kind)){
      const classes:number[]=this.classesOf(from);let bodies:string[]=[];
      for(const c of classes)bodies.push(this.isInterface(to)&&this.refClass(c)?`return ${T}{${this.interfaceVariant(to)}{std::in_place_type<${this.boxOf(c)}>,self}};`:`return ${this.convert("object",c,to)};`);
      return this.perClass(value,classes,T,bodies);
    }
    if(this.isShared(from)&&!["sum","union","Optional"].includes(b.kind)&&this.shape(a.arguments[0]).kind=="array"&&this.shape(a.arguments[0]).resource)return `ets::ir::taken(*(${value}))`;
    if(this.isShared(from)&&!["sum","union","Optional"].includes(b.kind))return this.convert(`(*(${value}))`,a.arguments[0],to);
    // A una unión con algo más que objetos: la alternativa de su clase.
    if(this.isRef(from)&&b.kind=="sum"&&!this.choices(to).includes(from)){for(const part of b.arguments)if(this.isRef(part)){let fits:boolean=true;const wide:number[]=this.classesOf(part);for(const c of this.classesOf(from))if(!wide.includes(c))fits=false;if(fits)return this.convert(value,part,to);}}
    // De una unión mixta a un objeto.
    if(a.kind=="sum"&&this.isRef(to)&&!this.choices(from).includes(to))return `std::visit([](const auto& x)->ets::ir::Ref{if constexpr(std::is_same_v<std::remove_cvref_t<decltype(x)>,ets::ir::Ref>)return x;else ets::ir::wrong_class();},(${value}).data)`;
    if(a.kind==b.kind&&["Map","Set"].includes(a.kind))return this.cppTypeId(from)==T?value:`([&](){auto input=${value};${T} out;for(const auto& e:input.data())${a.kind=="Map"?`out.set(${this.convert("e.first",a.arguments[0],b.arguments[0])},${this.convert("e.second",a.arguments[1],b.arguments[1])})`:`out.add(${this.convert("e",a.arguments[0],b.arguments[0])})`};return out;}())`;
    if(a.kind=="Result"&&b.kind=="Result"&&this.cppTypeId(from)!=T)return `([&](){auto input=${value};if(input.isOk())return ${T}::success(${this.convert("input.value()",a.arguments[0],b.arguments[0])});return ${T}::failure(${this.convert("input.error()",a.arguments[1],b.arguments[1])});}())`;
    if(a.kind=="Promise"&&b.kind=="Promise")return this.cppTypeId(from)==T?value:`ets::ir::convert_task<${T}>(${value},[](auto x){return ${this.convert("x",a.arguments[0],b.arguments[0])};})`;
    if(a.kind==b.kind&&["array","fixedArray","tuple","Optional","Result","function"].includes(a.kind)&&this.cppTypeId(from)==T)return value;
    return "";
  }
  convert(value:string,from:number,to:number):string {
    if(this.project.types[to]=="never")return "ets::Never{}";
    if(this.project.types[from]=="never"&&this.project.types[to]!="void")return `([&]()->${this.cppTypeId(to)}{(void)(${value});std::abort();}())`;
    if(from==to)return value;if(this.dynamic&&this.shape(from).kind==this.shape(to).kind&&this.cppTypeId(from)==this.cppTypeId(to)&&["function","Promise","array","Map","Set","any"].includes(this.shape(from).kind))return value;
    const a=this.shape(from);const  b=this.shape(to);const  T=this.cppTypeId(to);
    if(this.refs){const shared:string=this.convertShared(value,from,to);if(shared!="")return shared;}
    if(["rc","constRc"].includes(a.kind)&&["rc","constRc"].includes(b.kind)&&a.arguments[0]!=b.arguments[0]){
      const source:number=a.arguments[0];const target:number=b.arguments[0];
      if(this.isInterface(target)&&(!this.isInterface(source)||this.shape(target).variants.includes(source)&&!this.widened(source)))return `${T}::of(${value})`;
      if(this.isInterface(target))return `${T}::from(${value})`;
      return `(${value}).template as<${b.kind=="constRc"?"const ":""}${this.concreteType(target)}>()`;
    }
    if(a.kind=="rc"&&(b.kind=="constRc"||b.kind=="weak"))return T+"("+value+")";
    // Un literal de tipo se materializa como su primitivo: el valor concreto
    // ya lo garantiza el checker, asi que la conversion es la identidad.
    if(a.kind=="literal")return this.convert(value,a.discriminatorType,to);
    if(b.kind=="literal")return this.convert(value,from,b.discriminatorType);
    if(["ref","constRef"].includes(a.kind)&&!["ref","constRef"].includes(b.kind))return this.convert(`(*(${value}))`,a.arguments[0],to);
    if(b.kind=="readonly")return this.convert(value,from,b.arguments[0]);
    if(this.numeric(from)&&this.numeric(to))return `ets::ir::cast<${T}>(${value})`;
    if(a.kind=="enum")return this.convert(value,a.arguments[0],to);
    if(b.kind=="enum")return this.convert(value,from,b.arguments[0]);
    // Iterable<T> con una lista, un Set, un Map o un string: un generador que la recorre.
    if(b.kind=="Generator"&&a.kind!="Generator"&&b.arguments.length==1)return `ets::ir::iterate<${this.cppTypeId(b.arguments[0])}>(${this.isShared(from)?`*(${value})`:value})`;
    if(this.project.types[to]=="string"&&this.project.types[from]=="bigint")return `ets::bigint_toString(${value})`;
    if(this.project.types[to]=="string")return a.numericKind=="integer"?`std::to_string(${value})`:`ets::concat(${value})`;
    if(b.kind=="Optional"&&a.kind!="Optional")return `${T}::some(${this.convert(value,from,b.arguments[0])})`;
    if(a.kind=="Optional"&&b.kind=="Optional")return `([&](){auto input=${value};if(input.isPresent())return ${T}::some(${this.convert(this.shape(a.arguments[0]).resource?"std::move(input).value()":"input.value()",a.arguments[0],b.arguments[0])});return ${T}::empty(input);}())`;
    if(a.kind=="Result"&&b.kind=="Result")return `([&](){auto input=${value};if(input.isOk())return ${T}::success(${this.convert(this.shape(a.arguments[0]).resource?"std::move(input).value()":"input.value()",a.arguments[0],b.arguments[0])});return ${T}::failure(input.error());}())`;
    if(["tuple","pack"].includes(a.kind)&&["tuple","pack"].includes(b.kind)){
let _cppLoop13Result:string[]=[];
const _cppLoop13Input:number[]=b.arguments;
for(let k:number=0;k<_cppLoop13Input.length;k=k+1){
const t:number=_cppLoop13Input[k];
_cppLoop13Result.push(this.convert(`${this.shape(a.arguments[k]).resource?"std::move(":""}std::get<${k}>(input)${this.shape(a.arguments[k]).resource?")":""}`,a.arguments[k],t));continue;
}
return `([&](){auto input=${value};return ${T}{${_cppLoop13Result.join(",")}};}())`;}
    if(sumKinds.includes(b.kind)) {
      const at=arrayIndex(this.choices(to),from);
      if(at>=0){
let _cppLoop64Result:string[]=[];
const _cppLoop64Input:number[]=this.choices(to);
for(let _cppLoop64Index:number=0;_cppLoop64Index<_cppLoop64Input.length;_cppLoop64Index=_cppLoop64Index+1){
const x:number=_cppLoop64Input[_cppLoop64Index];
_cppLoop64Result.push(this.cppTypeId(x));continue;
}
return `${T}{std::variant<${_cppLoop64Result.join(",")}>{std::in_place_index<${at}>,${value}}}`;}
    }
    // De una unión a otra: la alternativa que haya, en su nuevo sitio. Las que no están en el
    // destino las descartó el estrechamiento.
    if(sumKinds.includes(a.kind)&&sumKinds.includes(b.kind)&&!this.choices(from).includes(to)) {
      let branches:string="";let used:number[]=[];let lost:boolean=false;const targets:number[]=this.choices(to);const sources:number[]=this.choices(from);
      for(let k:number=0;k<sources.length;k=k+1){
        const alt:number=sources[k];let target:number=targets.includes(alt)?alt:-1;
        if(target<0)for(const option of targets)if(target<0&&(this.cppTypeId(option)==this.cppTypeId(alt)||(this.numeric(option)&&this.numeric(alt))))target=option;
        if(target<0){lost=true;continue;}if(!used.includes(target))used.push(target);const inner:string=target==alt?`std::get<${k}>(std::move(source.data))`:this.convert(`std::get<${k}>(std::move(source.data))`,alt,target);
        branches=branches+`case ${k}:return ${this.convert(inner,target,to)};`;
      }
      // Si falta una alternativa y además el destino tiene otra nueva, podría ser la misma vista como
      // interfaz: eso no se sabe convertir y es mejor decirlo que abortar al ejecutar.
      if(used.length>0&&!(lost&&used.length<targets.length))return `([&]()->${T}{auto source=${value};switch(source.data.index()){${branches}default:std::abort();}}())`;
    }
    if(sumKinds.includes(a.kind)&&this.choices(from).includes(to))return `std::get<${arrayIndex(this.choices(from),to)}>(${value}.data)`;
    if(this.isInterface(to)) {
      if(sumKinds.includes(a.kind)) {
        
let _cppLoop12Result:string[]=[];
const _cppLoop12Input:number[]=this.choices(from);
for(let k:number=0;k<_cppLoop12Input.length;k=k+1){
const alt:number=_cppLoop12Input[k];
_cppLoop12Result.push(`${k>0?"else ":""}if constexpr(std::is_same_v<std::remove_cvref_t<decltype(input)>,${this.cppTypeId(alt)}>)return ${this.convert("std::move(input)",alt,to)};`);continue;
}
const branches=_cppLoop12Result.join("");
        return `([&](){auto source=${value};return std::visit([&](auto&& input)->${T}{${branches}else std::abort();},source.data);}())`;
      }
      if(this.isInterface(from))return `([&](){auto source=${value};return std::visit([&](auto&& box)->${T}{using B=std::remove_cvref_t<decltype(box)>;if constexpr(std::is_same_v<B,std::monostate>)std::abort();else return ${T}{${this.interfaceVariant(to)}{std::move(box)}};},source.data);}())`;
      if(this.widened(to)&&!b.variants.includes(from)&&this.record(from))return this.wrapOwn(to,this.copyFields(value,from,to));
      if(!b.variants.includes(from))this.fail("Implementación concreta ausente del contrato de interfaz");
      return `${T}{${this.interfaceVariant(to)}{std::in_place_type<${this.boxOf(from)}>,${value}}}`;
    }
    if(this.record(from)&&this.record(to))return this.copyFields(value,from,to);
    if(a.kind=="function"&&b.kind=="function") {
      let args=b.arguments.slice(0,-1);let  ret=b.arguments[b.arguments.length-1];
      
let _cppLoop33Result:string[]=[];
const _cppLoop33Input:number[]=a.arguments.slice(0,-1);
for(let k:number=0;k<_cppLoop33Input.length;k=k+1){
const x:number=_cppLoop33Input[k];
_cppLoop33Result.push(k<args.length?this.convert(`x${k}`,args[k],x):`${this.cppTypeId(x)}{}`);continue;
}
const call=`fn(${_cppLoop33Result.join(",")})`;
      {
let _cppLoop56Result:string[]=[];
const _cppLoop56Input:number[]=args;
for(let k:number=0;k<_cppLoop56Input.length;k=k+1){
const x:number=_cppLoop56Input[k];
_cppLoop56Result.push(`${this.parameterType(x)} x${k}`);continue;
}
const lambda:string=`([fn=${value}](${_cppLoop56Result.join(",")})mutable->${this.cppTypeId(ret)}{${this.project.types[ret]=="void"?`${this.shape(a.arguments[a.arguments.length-1]).kind=="Promise"?"(void)":""}${call};`:`return ${this.convert(call,a.arguments[a.arguments.length-1],ret)};`}})`;
      // Sigue siendo la misma función: off(f) la encuentra.
      return this.refs?`([&](){const auto fn=${value};return ${T}(${lambda.replace(`fn=${value}`,"fn")},fn.identity());}())`:lambda;}
    }
    // Structural container conversions remain explicit, never C++ reinterpret casts.
    if(["array","fixedArray"].includes(a.kind)&&["array","fixedArray"].includes(b.kind))return `([&](){auto input=${value};${T} out;${b.kind=="array"?"out.reserve(input.size());":"std::size_t k=0;"}for(auto&& x:input){${b.kind=="array"?"out.push_back(":"out[k++]=("}${this.convert(this.shape(a.arguments[0]).resource?"std::move(x)":"x",a.arguments[0],b.arguments[0])});}return out;}())`;
    if(a.kind=="ref"&&b.kind=="constRef"&&a.arguments[0]==b.arguments[0])return value;
    return this.fail(`Conversión C++ no soportada: ${this.project.types[from]} → ${this.project.types[to]}`);
  }
  // El registro propio de una interfaz: ${T} salvo que también guarde clases.
  copyFields(value:string,from:number,to:number):string {
    const a=this.shape(from);const b=this.shape(to);const T=this.concreteType(to);
    {
let _cppLoop10Result:string[]=[];
const _cppLoop10Input:string[]=b.names;
for(let k:number=0;k<_cppLoop10Input.length;k=k+1){
const name:string=_cppLoop10Input[k];
const at=arrayIndex(a.names,name);if(at<0&&this.shape(b.fields[k]).kind=="Optional"){_cppLoop10Result.push(`out.f${k}.set(${this.cppTypeId(b.fields[k])}::none());`);continue;}
if(at<0)this.fail(`Campo ausente en conversión: ${name}`);_cppLoop10Result.push(`out.f${k}.set(${this.convert(`${this.field("input",from,at)}.${this.shape(a.fields[at]).resource?"take":"get"}()`,a.fields[at],b.fields[k])});`);continue;
}
let fields=_cppLoop10Result;
      return `([&](){auto input=${value};${T} out;${fields.join("")}return out;}())`;
    }
  }
  // Un campo de interfaz que alguna clase no tiene (es opcional) o guarda con otro tipo
  // (legs: number donde la interfaz pide legs?: number). No hay un sitio común al que apuntar:
  // se lee convirtiendo el valor de cada clase.
  looseField(f:constRef<IrFunction>,place:number):boolean {
    const p=f.places[place];if(p.kind!="field"||p.base<0)return false;const parent:number=f.places[p.base].typeId;if(!this.isInterface(parent))return false;const s=this.shape(parent);
    for(const alt of s.variants){const at:number=arrayIndex(this.shape(alt).names,s.names[p.field]);if(!this.sameField(alt,at,s.fields[p.field]))return true;}
    return false;
  }
  // Escribir en esa copia perdería el cambio sin avisar.
  checkLooseWrites(f:constRef<IrFunction>):void {
    this.loose=[];
    for(const b of f.blocks)for(const i of b.instructions)if(i.place>=0&&(i.op=="store"||i.op=="dropRemaining"||((i.op=="borrow"||i.op=="address")&&this.shape(i.typeId).kind!="constRef"))){
      let at:number=i.place;
      while(at>=0){
        if(this.looseField(f,at)&&!(at==i.place&&i.op=="store"&&this.looseWritable(f,at))){const s=this.shape(f.places[f.places[at].base].typeId);this.fail(`El campo '${s.names[f.places[at].field]}' solo se puede leer a través de la interfaz: alguna de las clases que la cumplen no lo tiene o lo declara con otro tipo`,i.source);}
        at=f.places[at].kind=="field"||f.places[at].kind=="index"||f.places[at].kind=="checkedView"?f.places[at].base:-1;
      }
    }
  }
  looseWritable(f:constRef<IrFunction>,place:number):boolean {
    const p=f.places[place];const s=this.shape(f.places[p.base].typeId);
    for(const alt of s.variants){const at:number=arrayIndex(this.shape(alt).names,s.names[p.field]);if(this.sameField(alt,at,s.fields[p.field])||(this.refs&&at>=0&&this.shape(s.fields[p.field]).kind=="Optional"&&this.sameField(alt,at,this.shape(s.fields[p.field]).arguments[0])))return true;}
    return false;
  }
  // El Ref del que sale un place, si es un objeto compartido visto como interfaz.
  refBase(f:constRef<IrFunction>,place:number):number{const p=f.places[place];return p.kind=="deref"&&p.base>=0&&this.isRef(f.places[p.base].typeId)&&this.isShared(f.places[p.base].typeId)&&this.isInterface(p.typeId)?p.base:-1;}
  // Se escribe en el campo si la clase lo tiene; si no, no hay dónde: se dice y termina.
  looseWrite(f:constRef<IrFunction>,place:number,value:string,source:rc<IrSource>):string {
    const p=f.places[place];const s=this.shape(f.places[p.base].typeId);const name:string=s.names[p.field];let branches:string="";
    const shared:number=this.refBase(f,p.base);
    if(shared>=0){
      const missing:string=quoteCpp(source.file+": no se puede asignar '"+name+"' a través de la interfaz: la clase del objeto no declara ese campo, o lo declara con otro tipo");const classes:number[]=this.classesOf(p.base>=0?f.places[p.base].typeId:-1);let bodies:string[]=[];
      for(const c of classes){const at:number=arrayIndex(this.shape(c).names,name);bodies.push(this.sameField(c,at,s.fields[p.field])?`object.f${at}.set(next);return;`:at>=0&&this.shape(s.fields[p.field]).kind=="Optional"&&this.sameField(c,at,this.shape(s.fields[p.field]).arguments[0])?`ets::ir::required(next.isPresent(),${missing});object.f${at}.set(next.value());return;`:`ets::ir::required(false,${missing});return;`);}
      return `{auto next=${value};${this.perClass(this.place(f,shared)+".get()",classes,"void",bodies)};}`;
    }
    for(const alt of s.variants){const at:number=arrayIndex(this.shape(alt).names,name);if(at>=0&&this.shape(alt).fields[at]==s.fields[p.field])branches=branches+`if constexpr(std::is_same_v<B,${this.boxOf(alt)}>)box.get().f${at}.set(${value});else `;}
    return `std::visit([&](auto& box){using B=std::remove_cvref_t<decltype(box)>;${branches}ets::ir::required(false,${quoteCpp(source.file+": no se puede asignar '"+name+"' a través de la interfaz: la clase del objeto no declara ese campo, o lo declara con otro tipo")});},(${this.place(f,p.base)}.get()).data);`;
  }
  looseRead(f:constRef<IrFunction>,place:number):string {
    const p=f.places[place];const s=this.shape(f.places[p.base].typeId);const T:string=this.cppTypeId(s.fields[p.field]);let branches:string="";
    const shared:number=this.refBase(f,p.base);
    if(shared>=0){const classes:number[]=this.classesOf(f.places[p.base].typeId);let bodies:string[]=[];for(const c of classes){const at:number=arrayIndex(this.shape(c).names,s.names[p.field]);bodies.push(at<0?(this.shape(s.fields[p.field]).kind=="Optional"?`return ${T}::none();`:"ets::ir::wrong_class();"):`return ${this.convert(`object.f${at}.get()`,this.shape(c).fields[at],s.fields[p.field])};`);}return this.perClass(this.place(f,shared)+".get()",classes,T,bodies);}
    for(const alt of s.variants){
      const shape=this.shape(alt);const at:number=arrayIndex(shape.names,s.names[p.field]);
      const value:string=at<0?`${T}::none()`:this.convert(`box.get().f${at}.get()`,shape.fields[at],s.fields[p.field]);
      branches=branches+`if constexpr(std::is_same_v<B,${this.boxOf(alt)}>)return ${value};else `;
    }
    return `std::visit([&](auto& box)->${T}{using B=std::remove_cvref_t<decltype(box)>;${branches}std::abort();},(${this.place(f,p.base)}.get()).data)`;
  }
  field(base:string,typeId:number,index:number):string {
    const s=this.shape(typeId);
    if(this.isInterface(typeId)) {
      const name=s.names[index];const fieldType=s.fields[index];
      
let _cppLoop7Result:string[]=[];
const _cppLoop7Input:number[]=s.variants;
for(let k:number=0;k<_cppLoop7Input.length;k=k+1){
const alt:number=_cppLoop7Input[k];
const shape=this.shape(alt);const field=arrayIndex(shape.names,name);if(field<0||shape.fields[field]!=fieldType)this.fail(`Campo de interfaz incompatible: ${name}`);_cppLoop7Result.push(`${k>0?"else ":""}if constexpr(std::is_same_v<B,${this.boxOf(alt)}>)return box.get().f${field};`);continue;
}
const branches=_cppLoop7Result.join("");
      return `std::visit([](auto& box)->std::conditional_t<std::is_const_v<std::remove_reference_t<decltype(box)>>,const ets::ir::Field<${this.cppTypeId(fieldType)}>&,ets::ir::Field<${this.cppTypeId(fieldType)}>&>{using B=std::remove_cvref_t<decltype(box)>;${branches}${branches!=""?"else ":""}std::abort();},(${base}).data)`;
    }
    if(!sumKinds.includes(s.kind))return `(${base}).f${index}`;
    const name=s.names[index];const  alternatives=this.choices(typeId);
    
let _cppLoop5Result:string[]=[];
const _cppLoop5Input:number[]=alternatives;
for(let k:number=0;k<_cppLoop5Input.length;k=k+1){
const alt:number=_cppLoop5Input[k];

      const shape=this.shape(alt);const  field=arrayIndex(shape.names,name);
      if(field<0||shape.fields[field]!=s.fields[index])this.fail(`Campo común de unión sin representación uniforme: ${name}`);
      _cppLoop5Result.push(`${k>0?"else ":""}if constexpr(std::is_same_v<std::remove_cvref_t<decltype(x)>,${this.cppTypeId(alt)}>)return (x.f${field});`);continue;
    
}
const branches=_cppLoop5Result.join("");
    return `std::visit([](auto& x)->decltype(auto){${branches}},(${base}).data)`;
  }
  place(f:constRef<IrFunction>,id:number):string {
    const p=f.places[id];if(id<0||id>=f.places.length)this.fail(`Place inexistente: ${id}`,f.source);
    if(p.global>=0)return `${this.globalName(p.global)}`;
    if(p.kind=="local")return id<this.bridges.length&&this.bridges[id]>=0?this.place(f,this.bridges[id]):`p${id}`;
    if(p.kind=="capture"&&f.captureModes[p.field]=="shared")return `c${p.field}`;
    if(p.kind=="capture")return `ets::ir::view(${f.captureModes[p.field]=="reference"?`*c${p.field}`:`c${p.field}`})`;
    const parent=f.places[p.base];const  raw=`${this.place(f,p.base)}.get()`;
    if(this.looseField(f,id)){if(!this.loose.includes(id))this.loose.push(id);return `(loose${id}.set(${this.looseRead(f,id)}),ets::ir::view(loose${id}.get()))`;}
    if(p.kind=="field"&&this.refBase(f,p.base)>=0)return `${this.accessor(parent.typeId,p.field)}(${this.place(f,this.refBase(f,p.base))}.get())`;
    if(p.kind=="field")return this.field(raw,parent.typeId,p.field);
    if(p.kind=="deref"&&this.isRef(parent.typeId)&&!this.isInterface(p.typeId))return `ets::ir::view((${raw}).template as<${this.concreteType(p.typeId)}>())`;
    if(p.kind=="deref"&&this.isRef(parent.typeId)){if(!this.loose.includes(id))this.loose.push(id);return `(loose${id}.set(${this.convert(raw,parent.typeId,p.typeId)}),ets::ir::view(loose${id}.get()))`;}
    if(p.kind=="deref")return this.shape(parent.typeId).kind=="readonly"?`ets::ir::view(${raw})`:`ets::ir::view(*(${raw}))`;
    if(p.kind=="checkedView"&&this.isRef(parent.typeId)&&this.isRef(p.typeId))return this.place(f,p.base);
    if(p.kind=="checkedView"&&this.isShared(parent.typeId)&&this.isShared(p.typeId))return this.place(f,p.base);
    if(this.refs&&p.kind=="checkedView"&&this.shape(parent.typeId).kind=="Optional")return `ets::ir::view(ets::ir::present(${raw}))`;
    if(p.kind=="checkedView"&&this.shape(parent.typeId).kind=="Optional")return `ets::ir::view(${raw}.value())`;
    if(p.kind=="checkedView")return sumKinds.includes(this.shape(parent.typeId).kind)?`ets::ir::view(std::get<${arrayIndex(this.choices(parent.typeId),p.typeId)}>(${raw}.data))`:this.isInterface(parent.typeId)&&this.refClass(p.typeId)?`ets::ir::view(std::get<${this.boxOf(p.typeId)}>(${raw}.data).get())`:this.isInterface(parent.typeId)?`ets::ir::view(ets::ir::concrete<${this.cppTypeId(p.typeId)}>(${raw}.data))`:this.place(f,p.base);
    if(p.kind=="index") {
      const s=this.shape(parent.typeId);
      // o[clave] con la clave de un conjunto cerrado: el campo con ese nombre.
      if(["interface","record"].includes(s.kind)){let text:string=`const auto& k=v${p.index}.get();`;for(let at:number=0;at<s.names.length;at=at+1)if(s.fields[at]==p.typeId)text=text+`if(k==${quoteCpp(s.names[at])}){return (${this.refBase(f,p.base)>=0?`${this.accessor(parent.typeId,at)}(${this.place(f,this.refBase(f,p.base))}.get())`:this.field(raw,parent.typeId,at)});}`;return `([&]()->decltype(auto){${text}ets::ir::missing_field();}())`;}
      if(["tuple","pack"].includes(s.kind))return `ets::ir::view(std::get<${this.constantIndex(f,p.index)}>(${raw}))`;
      if(this.project.types[parent.typeId]=="string")return this.fail("Los índices de string requieren una lectura, no un place escribible",p.source);
      if(this.rangeFast>=0&&id<this.rangeSafe.length&&this.rangeSafe[id]==this.rangeFast)return `ets::ir::view(ets::ir::raw_item(${raw},v${p.index}.get())${s.kind=="array"&&this.project.types[s.arguments[0]]=="boolean"?".value":""})`;
      return `ets::ir::view(ets::ir::item(${raw},v${p.index}.get())${s.kind=="array"&&this.project.types[s.arguments[0]]=="boolean"?".value":""})`;
    }
    return this.fail(`Place C++ desconocido: ${p.kind}`,p.source);
  }
  constantIndex(f:constRef<IrFunction>,value:number):number { for(const b of f.blocks)for(const i of b.instructions)if(i.result==value&&i.op=="constant")return parseNumber(i.text);this.fail("Índice de tupla no constante",f.source);return -1; }
  // ",a,b,..." con los operandos desde start (argumentos opcionales o variádicos).
  operandList(f:constRef<IrFunction>,i:constRef<IrInstruction>,start:number):string {
    let text:string="";
    for(let k:number=start;k<i.operands.length;k=k+1)text=text+","+this.operand(f,i,k);
    return text;
  }
  operand(f:constRef<IrFunction>,i:constRef<IrInstruction>,k:number,consume:boolean=true):string {
    const value=i.operands[k];const  typeId=f.values[value];if(typeId<0)this.fail("Operando IR inexistente",i.source);
    if(value<this.inlined.length&&this.inlined[value]!="")return this.inlined[value];
    return `v${value}.${consume&&(this.shape(typeId).resource||this.consuming.includes(value))?"take":"get"}()`;
  }
  closureExpression(f:constRef<IrFunction>,i:constRef<IrInstruction>):string {
        const target=this.project.functions[i.callee];
let _cppLoop34Result:string[]=[];
const _cppLoop34Input:number[]=target.parameterTypes;
for(let k:number=0;k<_cppLoop34Input.length;k=k+1){
const t:number=_cppLoop34Input[k];
_cppLoop34Result.push(`${this.parameterType(t)} x${k}`);continue;
}
let args=_cppLoop34Result.join(",");
let selfAt:number=-1;
for(let k:number=0;k<target.captureModes.length;k=k+1)if(target.captureModes[k]=="self"){selfAt=k;break;}
let _cppLoop63Result:string[]=[];
let opAt:number=0;
for(let k:number=0;k<target.captureModes.length;k=k+1){
if(k==selfAt)continue;
_cppLoop63Result.push(`c${k}=${target.captureModes[k]=="shared"?this.place(f,this.findDefinition(f,i.operands[opAt]).place)+".handle()":this.operand(f,i,opAt)}`);
opAt=opAt+1;
}
const captures=_cppLoop63Result.join(",");
        // Un parámetro prestado ya es una referencia: reenviarlo con
        // `std::move` la degradaría a un rvalue que no enlaza con `T&`.
        
let _cppLoop19Result:string[]=[];
const _cppLoop19Input:number[]=target.parameterTypes;
for(let k:number=0;k<_cppLoop19Input.length;k=k+1){
const t:number=_cppLoop19Input[k];
_cppLoop19Result.push(["ref","constRef"].includes(this.shape(t).kind)?`x${k}`:`std::move(x${k})`);continue;
}
const forwarded=_cppLoop19Result;
        {
let _cppLoop61Result:string[]=[];
const _cppLoop61Input:number[]=target.captureTypes;
for(let k:number=0;k<_cppLoop61Input.length;k=k+1){
const _:number=_cppLoop61Input[k];
_cppLoop61Result.push(k==selfAt?`std::move(c${k})`:`c${k}`);continue;
}
if(selfAt>=0){
const selfParam:string=`${this.cppTypeId(target.captureTypes[selfAt])} c${selfAt}`;
const allParams:string=args==""?selfParam:`${selfParam},${args}`;
const lambda:string=`[${captures}](${allParams})mutable->${this.cppTypeId(target.returns)}{${this.project.types[target.returns]=="void"?"":"return "}${this.functionName(i.callee)}(${[..._cppLoop61Result,...forwarded].join(",")});}`;
return this.refs?`${this.cppTypeId(i.typeId)}::self(${lambda})`:`ets::ir::self_fn<${this.cppTypeId(i.typeId)}>(${lambda})`;
}
const named:boolean=this.refs&&target.captureTypes.length==0&&!target.symbolId.includes(":closure:");return `${named?`${this.cppTypeId(i.typeId)}(`:""}[${captures}](${args})mutable->${this.cppTypeId(target.returns)}{${this.project.types[target.returns]=="void"?"":"return "}${this.functionName(i.callee)}(${[..._cppLoop61Result,...forwarded].join(",")});}${named?`,reinterpret_cast<const void*>(&${this.functionName(i.callee)}))`:""}`;}
        return "";
  }
  // Lambda de un callback escrito en el sitio, sin pasar por el std::function
  // del Slot: así g++ la puede integrar en el bucle del método (#458). Solo si
  // sus capturas se pueden volver a leer (ni recursos ni valores consumidos);
  // si no, "".
  directCallback(f:constRef<IrFunction>,value:number):string {
    for(const b of f.blocks)for(const i of b.instructions){
      if(i.op!="closure"||i.result!=value)continue;
      if(this.project.functions[i.callee].captureModes.includes("self"))return "";
      for(const captured of i.operands)if(this.shape(f.values[captured]).resource||this.consuming.includes(captured))return "";
      return this.closureExpression(f,i);
    }
    return "";
  }
  callback(f:constRef<IrFunction>,i:constRef<IrInstruction>,k:number):string {
    const id=f.values[i.operands[k]];const  s=this.shape(id);let  args=s.arguments.slice(0,-1);
    {
let _cppLoop23Result:string[]=[];
const _cppLoop23Input:number[]=args;
for(let n:number=0;n<_cppLoop23Input.length;n=n+1){
const t:number=_cppLoop23Input[n];
_cppLoop23Result.push(["ref","constRef"].includes(this.shape(t).kind)?`ets::ir::read(x${n})`:`x${n}`);continue;
}
{
let _cppLoop68Result:string[]=[];
const _cppLoop68Input:number[]=args;
for(let n:number=0;n<_cppLoop68Input.length;n=n+1){
const _:number=_cppLoop68Input[n];
_cppLoop68Result.push(`auto&& x${n}`);continue;
}
const direct:string=this.directCallback(f,i.operands[k]);
return `[fn=${direct!=""?direct:this.operand(f,i,k,false)}](${_cppLoop68Result.join(",")})${direct!=""?"mutable":""}->${this.cppTypeId(s.arguments[s.arguments.length-1])}{${this.project.types[s.arguments[s.arguments.length-1]]=="void"?"":"return "}fn(${_cppLoop23Result.join(",")});}`;}}
  }
  instruction(f:constRef<IrFunction>,i:constRef<IrInstruction>,block:number):string {
    const  T=i.typeId>=0?this.cppTypeId(i.typeId):"void";
    let value:string="";
    switch(i.op) {
      case "backendEscape":return this.cppEscape(f,i);
      case "constant": value=this.literal(i.text,i.typeId);break;
      case "load": {
        const p=f.places[i.place];
        if(p.kind=="index"&&this.project.types[f.places[p.base].typeId]=="string")value=`ets::string_charAt(${this.place(f,p.base)}.get(),v${p.index}.get())`;
        else if(this.looseField(f,i.place))value=this.looseRead(f,i.place);
        else value=`${this.place(f,i.place)}.get()`;break;
      }
      case "move": value=this.looseField(f,i.place)?this.looseRead(f,i.place):`${this.place(f,i.place)}.take()`;break;
      case "borrow": case "address": value=`std::addressof(${this.place(f,i.place)}.get())`;break;
      case "store": if(this.looseField(f,i.place))return this.looseWrite(f,i.place,this.operand(f,i,0),i.source);return `${this.place(f,i.place)}.set(${this.operand(f,i,0)});`;
      case "share": return "";
      case "cell": return i.text=="parameter"?"":`${this.place(f,i.place)}.${i.text=="copy"?"copy":"renew"}();`;
      case "dropRemaining": return `${this.place(f,i.place)}.drop();`;
      case "dropValue": return `v${i.operands[0]}.drop();`;
      case "endBorrow": return `// end lease ${i.lease}; statically verified, no runtime ownership`;
      case "dropFrame": {
let _cppLoop28Result:string[]=[];

let _cppLoop59Result:number[]=[];
const _cppLoop59Input:number[]=f.framePlaces;
for(let _cppLoop59Index:number=0;_cppLoop59Index<_cppLoop59Input.length;_cppLoop59Index=_cppLoop59Index+1){
const p:number=_cppLoop59Input[_cppLoop59Index];
if(f.places[p].kind=="local"){_cppLoop59Result.push(p);continue;}
}
const _cppLoop28Input:number[]=_cppLoop59Result;
for(let _cppLoop28Index:number=0;_cppLoop28Index<_cppLoop28Input.length;_cppLoop28Index=_cppLoop28Index+1){
const p:number=_cppLoop28Input[_cppLoop28Index];
_cppLoop28Result.push(`p${p}.drop();`);continue;
}
{
let _cppLoop67Result:string[]=[];
const _cppLoop67Input:number[]=f.frameValues;
for(let _cppLoop67Index:number=0;_cppLoop67Index<_cppLoop67Input.length;_cppLoop67Index=_cppLoop67Index+1){
const v:number=_cppLoop67Input[_cppLoop67Index];
_cppLoop67Result.push(`v${v}.drop();`);continue;
}
return [..._cppLoop67Result,..._cppLoop28Result].join("\n");}}
      case "own": if(this.refs&&this.isShared(i.typeId)){value=this.isRef(i.typeId)?(this.isInterface(f.values[i.operands[0]])?`ets::ir::own_object(${this.operand(f,i,0)})`:`ets::ir::Ref::make<${this.concreteType(f.values[i.operands[0]])}>(${this.operand(f,i,0)})`):`${T}::make(${this.operand(f,i,0)})`;break;}
        value=["rc","constRc"].includes(this.shape(i.typeId).kind)&&this.isInterface(this.shape(i.typeId).arguments[0])?`${T}::own(${this.operand(f,i,0)})`:`std::${["rc","constRc"].includes(this.shape(i.typeId).kind)?"make_shared":"make_unique"}<${this.cppTypeId(this.shape(i.typeId).arguments[0])}>(${this.operand(f,i,0)})`;break;
      case "convert": value=this.convert(this.operand(f,i,0),f.values[i.operands[0]],i.typeId);break;
      case "unary": value=(i.text=="-"&&this.shape(i.typeId).numericKind=="integer"?`ets::ir::sub<${T}>(0,${this.operand(f,i,0)})`:i.text=="~"?`ets::ir::bitNot<${T}>(${this.operand(f,i,0)})`:`(${i.text}${this.operand(f,i,0)})`);break;
      case "binary": {
        
        if(i.text=="**"&&this.project.types[i.typeId]=="bigint")value=`ets::bigint_pow(${this.operand(f,i,0)},${this.operand(f,i,1)})`;
        else if(i.names.length==1&&i.names[0]=="saturating"&&this.project.types[i.typeId]=="i64"&&(i.text=="+"||i.text=="-"||i.text=="*"))value=`ets::ir::sat_${binaryHelper(i.text)}(${this.operand(f,i,0)},${this.operand(f,i,1)})`;
        else if(binaryHelper(i.text)!=""&&this.numeric(i.typeId))value=`ets::ir::${binaryHelper(i.text)}<${T}>(${this.operand(f,i,0)},${this.operand(f,i,1)})`;
        else if(["&","|","^"].includes(i.text))value=`ets::ir::${i.text=="&"?"bitAnd":i.text=="|"?"bitOr":"bitXor"}<${T}>(${this.operand(f,i,0)},${this.operand(f,i,1)})`;
        else value=`(${this.operand(f,i,0)} ${i.text} ${this.operand(f,i,1)})`;break;
      }
      case "aggregate": {
        const shape=this.shape(i.typeId);const  tuple=["tuple","pack"].includes(shape.kind);
        if(tuple) {
          
let _cppLoop29Result:string[]=[];
const _cppLoop29Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop29Input.length;k=k+1){
const v:number=_cppLoop29Input[k];
_cppLoop29Result.push(i.names[k]=="spread"?this.operand(f,i,k):`std::make_tuple(${this.operand(f,i,k)})`);continue;
}
const parts=_cppLoop29Result;
          value=`std::tuple_cat(${parts.join(",")})`;
        } else if(shape.kind=="fixedArray") {
          let setup:string[]=[];let elements:string[]=[];
          {
let _cppLoop3Result:number=0;
const _cppLoop3Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop3Input.length;k=k+1){
const v:number=_cppLoop3Input[k];

            if(i.names[k]!="spread"){elements.push(this.operand(f,i,k));continue;}
            const input=this.shape(f.values[v]);const count=input.kind=="fixedArray"?input.length:["tuple","pack"].includes(input.kind)?input.arguments.length:-1;
            if(count<0)this.fail("Spread de longitud desconocida en array fijo",i.source);
            setup.push(`auto part${k}=${this.operand(f,i,k)};`);
            for(let n=0;n<count;n=n+1)elements.push(`std::move(${["tuple","pack"].includes(input.kind)?`std::get<${n}>(part${k})`:`part${k}[${n}]`})`);
          
}
_cppLoop3Result;}
          value=`([&](){${setup.join("")}return ${T}{${elements.join(",")}};}())`;
        } else {
          
let _cppLoop8Result:string[]=[];
const _cppLoop8Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop8Input.length;k=k+1){
const _:number=_cppLoop8Input[k];

            if(i.names[k]=="spread"){_cppLoop8Result.push(`auto part${k}=${this.operand(f,i,k)};for(auto& x:part${k}){${shape.kind=="array"?"out.push_back(std::move(x));":"out.at(k++)=std::move(x);"}}`);continue;}
            _cppLoop8Result.push(shape.kind=="array"?`out.push_back(${this.operand(f,i,k)});`:`out.at(k++)=${this.operand(f,i,k)};`);continue;
          
}
const pieces=_cppLoop8Result;
          value=`([&](){${T} out;${shape.kind=="fixedArray"?"std::size_t k=0;":""}${pieces.join("")}return out;}())`;
        }break;
      }
      case "emptyRecord": value=`${T}{}`;break;
      case "collection": value=i.operands.length==0?`${T}{}`:`${T}::${i.text=="record"?"object":"from"}(${this.operand(f,i,0)})`;break;
      case "record": case "variant": {
        const shape=this.shape(i.typeId);
let _cppLoop30Result:string[]=[];
const _cppLoop30Input:string[]=i.names;
for(let k:number=0;k<_cppLoop30Input.length;k=k+1){
const name:string=_cppLoop30Input[k];
_cppLoop30Result.push(`out.f${arrayIndex(shape.names,name)}.set(${this.operand(f,i,k)});`);continue;
}
let  fields=_cppLoop30Result;
        if(i.op=="variant") {
          const kind=arrayIndex(shape.names,"kind");if(kind>=0&&!i.names.includes("kind"))fields.push(`out.f${kind}.set(${this.literal(shape.tag,shape.fields[kind])});`);
          const disc=arrayIndex(shape.names,shape.discriminator);if(disc>=0&&!i.names.includes(shape.discriminator))fields.push(`out.f${disc}.set(${this.literal(shape.discriminatorValue,shape.discriminatorType)});`);
        }
        for(let k=0;k<shape.fields.length;k=k+1)if(!i.names.includes(shape.names[k])&&this.shape(shape.fields[k]).kind=="Optional")fields.push(`out.f${k}.set(${this.cppTypeId(shape.fields[k])}::none());`);else if(!i.names.includes(shape.names[k])&&this.shape(shape.fields[k]).kind=="any")fields.push(`out.f${k}.set(ets::ir::Any());`);
        value=this.widened(i.typeId)?this.wrapOwn(i.typeId,`([&](){${this.concreteType(i.typeId)} out;${fields.join("")}return out;}())`):`([&](){${T} out;${fields.join("")}return out;}())`;break;
      }
      case "none": value=`${T}::${i.text=="null"?"null":i.text=="missing"?"missing":"none"}()`;break;
      case "some": value=`${T}::some(${this.operand(f,i,0)})`;break;
      case "result": value=`${T}::${i.text=="Err"?"failure":"success"}(${this.operand(f,i,0)})`;break;
      case "isPresent": value=`${this.deref(this.operand(f,i,0),f.values[i.operands[0]])}.${i.text=="?null"?"isNull":i.text=="?undefined"?"isUndefined":"isPresent"}()`;
        if(i.text!=""&&!i.text.startsWith("?"))value=`ets::ir::required(${value},${quoteCpp(i.text)})`;break;
      case "unwrap": value=`(${this.deref(this.operand(f,i,0),f.values[i.operands[0]])}).value()`;break;
      case "property": {
        const input=this.deref(this.operand(f,i,0,false),f.values[i.operands[0]]);const  inputId=this.inner(f.values[i.operands[0]]);const  shape=this.shape(inputId);
        if(["length","size"].includes(i.text))value=(["tuple","pack"].includes(shape.kind)?`double(${shape.arguments.length})`:`double((${input}).size())`);
        else if(i.text=="ok")value=`(${input}).isOk()`;
        else if(i.text=="kind")value=(shape.kind=="Optional"?`std::string((${input}).isPresent()?"Some":"None")`:`std::string((${input}).isOk()?"Ok":"Err")`);
        break;
      }
      case "extractIndex": value=(["tuple","pack"].includes(this.shape(f.values[i.operands[0]]).kind)?`std::get<${this.constantIndex(f,i.operands[1])}>(${this.operand(f,i,0)})`:`ets::ir::item(${this.operand(f,i,0)},${this.operand(f,i,1)})`);break;
      case "typeTag": {const id=this.inner(i.signature);const  name=this.project.types[id];value=this.literal(this.numeric(id)?"number":["string","boolean","symbol","bigint"].includes(name)?name:name=="void"?"undefined":"object",i.typeId);break;}
      case "typeTest": {
        {let tested:number=f.values[i.operands[0]];if(["ref","constRef"].includes(this.shape(tested).kind))tested=this.shape(tested).arguments[0];if(this.isRef(tested)){const value0:string=["ref","constRef"].includes(this.shape(f.values[i.operands[0]]).kind)?`(*(${this.operand(f,i,0,false)}))`:this.operand(f,i,0,false);value=`(${value0}).template is<${this.classList(i.signature)}>()`;break;}}
        // Animal | undefined instanceof Dog: primero tiene que estar.
        {const maybe=this.inner(f.values[i.operands[0]]);if(this.refs&&this.shape(maybe).kind=="Optional"&&this.isRef(this.shape(maybe).arguments[0])){value=`([](const auto& x){return x.isPresent()&&x.value().template is<${this.classList(i.signature)}>();}(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}))`;break;}}
        // Animal | string instanceof Dog: el objeto puede estar en la alternativa Animal.
        {const id0=this.inner(f.values[i.operands[0]]);let target:number=i.signature;if(this.isShared(target))target=this.shape(target).arguments[0];const wanted=this.shape(target);
        if(this.refs&&this.shape(id0).kind=="sum"&&wanted.kind=="record"&&(wanted.discriminatorType>=0||wanted.variants.length>0||wanted.tag=="abstract")){value=`std::visit([](const auto& x)->bool{if constexpr(std::is_same_v<std::remove_cvref_t<decltype(x)>,ets::ir::Ref>)return x.template is<${this.classList(target)}>();else return false;},(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}).data)`;break;}}
        const id=this.inner(f.values[i.operands[0]]);value=(sumKinds.includes(this.shape(id).kind)?`(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}.data.index()==${arrayIndex(this.choices(id),i.signature)})`:this.isInterface(id)&&this.refClass(i.signature)&&this.shape(id).variants.includes(i.signature)?`std::holds_alternative<${this.boxOf(i.signature)}>(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}.data)`:this.isInterface(id)&&this.shape(id).variants.includes(i.signature)?`ets::ir::holds<${this.cppTypeId(i.signature)}>(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}.data)`:id==i.signature?"true":"false");break;}
      case "closure": value=this.closureExpression(f,i);break;
      case "call": case "taskCreate": {
        const target=this.project.functions[i.callee];
        {
let _cppLoop16Result:string[]=[];
const _cppLoop16Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop16Input.length;k=k+1){
const _:number=_cppLoop16Input[k];
_cppLoop16Result.push(this.borrowArgument(f,i,k,(k<target.parameterTypes.length?target.parameterTypes[k]:-1)));continue;
}
value=`${this.functionName(i.callee)}(${_cppLoop16Result.join(",")})`;}break;
      }
      case "callIndirect": {
        const formals=this.shape(i.signature).arguments.slice(0,-1);
        {
let _cppLoop25Result:string[]=[];
const _cppLoop25Input:number[]=i.operands.slice(1,i.operands.length);
for(let k:number=0;k<_cppLoop25Input.length;k=k+1){
const _:number=_cppLoop25Input[k];
_cppLoop25Result.push(this.borrowArgument(f,i,k+1,formals[k]));continue;
}
value=`${this.operand(f,i,0)}(${_cppLoop25Result.join(",")})`;}break;
      }
      case "interfaceCall": {
        const receiver=this.inner(f.values[i.operands[0]]);const returnType=this.cppTypeId(i.typeId);
        if(this.isRef(f.values[i.operands[0]])){
          const classes:number[]=this.classesOf(receiver);let bodies:string[]=[];
          for(const concrete of classes){
            const d=this.dispatch(receiver,concrete,i.text,i.signature);if(d.callee<0)this.fail("Dispatch de interfaz incompleto",i.source);const target=this.project.functions[d.callee];
            let args:string[]=[this.isShared(target.parameterTypes[0])?"self":"object"];for(let n:number=1;n<target.parameterTypes.length;n=n+1){if(n>=i.operands.length){args.push(`${this.cppTypeId(target.parameterTypes[n])}::none()`);continue;}const formal:number=target.parameterTypes[n];args.push(this.dereferenceIfBorrowed(this.convert(this.operand(f,i,n),f.values[i.operands[n]],formal),formal));}
            const call:string=`${this.functionName(d.callee)}(${args.join(",")})`;bodies.push(this.project.types[i.typeId]=="void"?`${call};return;`:`return ${this.convert(call,target.returns,i.typeId)};`);
          }
          value=this.perClass(this.operand(f,i,0,false),classes,returnType,bodies);break;
        }
        
let _cppLoop2Result:string[]=[];
const _cppLoop2Input:number[]=this.shape(receiver).variants;
for(let k:number=0;k<_cppLoop2Input.length;k=k+1){
const concrete:number=_cppLoop2Input[k];

          const d=this.dispatch(receiver,concrete,i.text,i.signature);
          if(d.callee<0)this.fail("Dispatch de interfaz incompleto",i.source);
          const target=this.project.functions[d.callee];
          // El receptor prestado llega como `T&` o `const T&`; box.get() preserva const.
          let args=[this.refs&&this.isShared(target.parameterTypes[0])?`box.ref()`:`box.get()`];
          for(let n=1;n<i.operands.length;n=n+1){
            const formal=target.parameterTypes[n];
            args.push(this.dereferenceIfBorrowed(this.convert(this.operand(f,i,n),f.values[i.operands[n]],formal),formal));
          }
          const call=`${this.functionName(d.callee)}(${args.join(",")})`;
          _cppLoop2Result.push(`${k>0?"else ":""}if constexpr(std::is_same_v<B,${this.refs?this.boxOf(concrete):`ets::ir::Box<${this.cppTypeId(concrete)}>`}>){${this.project.types[i.typeId]=="void"?`${call};return;`:`return ${this.convert(call,target.returns,i.typeId)};`}}`);continue;
        
}
const branches=_cppLoop2Result.join("");
        value=`std::visit([&](auto& box)->${returnType}{using B=std::remove_cvref_t<decltype(box)>;${branches}${branches!=""?"else ":""}std::abort();},(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}).data)`;break;
      }
      case "runtimeCall": value=this.runtimeCall(f,i);break;
      case "intrinsic": {
        {
let _cppLoop54Result:boolean=false;
const _cppLoop54Input:number[]=i.operands;
for(let _cppLoop54Index:number=0;_cppLoop54Index<_cppLoop54Input.length;_cppLoop54Index=_cppLoop54Index+1){
const v:number=_cppLoop54Input[_cppLoop54Index];
if(this.shape(this.inner(f.values[v])).kind=="pack"){_cppLoop54Result=true;break;}continue;
}
if(_cppLoop54Result) {
          
let _cppLoop6Result:string[]=[];
const _cppLoop6Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop6Input.length;k=k+1){
const v:number=_cppLoop6Input[k];

            const id=this.inner(f.values[v]);const  shape=this.shape(id);const  input=this.deref(this.operand(f,i,k,false),f.values[v]);
            {
let _cppLoop32Result:string[]=[];
const _cppLoop32Input:number[]=shape.arguments;
for(let n:number=0;n<_cppLoop32Input.length;n=n+1){
const t:number=_cppLoop32Input[n];
_cppLoop32Result.push(this.output(`std::get<${n}>(${input})`,t));continue;
}
_cppLoop6Result.push(shape.kind=="pack"?`std::make_tuple(${_cppLoop32Result.join(",")})`:`std::make_tuple(${this.output(this.operand(f,i,k,false),f.values[v])})`);}continue;
          
}
const parts=_cppLoop6Result;
          value=`std::apply([&](const auto&...xs){${i.text}(xs...);},std::tuple_cat(${parts.join(",")}))`;
        }
        else {
let _cppLoop31Result:string[]=[];
const _cppLoop31Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop31Input.length;k=k+1){
const _:number=_cppLoop31Input[k];
const known:string=this.constantInspect(f,i.operands[k]);
_cppLoop31Result.push(known!=""?`std::string(${quoteCpp(known)},${known.length})`:this.output(this.operand(f,i,k,false),f.values[i.operands[k]]));continue;
}
value=`${i.text}(${_cppLoop31Result.join(",")})`;}}break;
      }
      case "resume": value=`await${i.continuation}.take()`;if(this.project.types[i.typeId]=="void")return "// resumed void task";break;
      case "iterator": if(T.startsWith("ets::ir::TableCursor")){value=`${T}(${this.place(f,i.place)}.get())`;break;}
        value="std::size_t{0}";break;
      case "caught": return `v${i.result}.set(std::move(*caught${i.text}));/*drops ${i.text}*/`;
      case "yield": return i.result>=0?`v${i.result}.set(co_yield ${this.operand(f,i,0)});`:`co_yield ${this.operand(f,i,0)};`;
      case "iterHasNext": case "iterNext": {
        const cursor=i.operands[0];const  definition=this.findDefinition(f,cursor);const place=f.places[definition.place];const  base=this.deref(`${this.place(f,definition.place)}.get()`,place.typeId);const  shape=this.shape(this.inner(place.typeId));
        if(this.refs&&["Map","Set"].includes(shape.kind)&&this.isShared(place.typeId)){
          if(i.op=="iterHasNext")value=`v${cursor}.get().more()`;
          else value=shape.kind=="Map"?`([&](){const auto& it=v${cursor}.get().next();return ${definition.text=="keys"?"it.first":"std::make_tuple(it.first,it.second)"};}())`:`v${cursor}.get().next()`;
        }
        else if(shape.kind=="Generator")value=i.op=="iterHasNext"?`(${base}).advance()`:`(${base}).value()`;
        else if(i.op=="iterHasNext")value=`v${cursor}.get()<(${base}).size()`;
        else if(["Map","Set"].includes(shape.kind)) {
          const position=`v${cursor}.get()++`;const  map=shape.kind=="Map";
          value=`([&](){const auto& it=(${base}).entryAt(${position});return ${definition.text=="keys"?(map?"it.first":"it"):map?"std::make_tuple(it.first,it.second)":"it"};}())`;
        } else if(definition.text=="keys")value=`static_cast<${T}>(v${cursor}.get()++)`;
        else if(this.project.types[this.inner(place.typeId)]=="string")value=`ets::string_next(${base},v${cursor}.get())`;
        else {const element=`(${base}).at(v${cursor}.get()++)`;value=(["ref","constRef"].includes(this.shape(i.typeId).kind)?`std::addressof(ets::ir::read(${element}))`:this.shape(i.typeId).resource?`std::move(${element})`:element);}
        break;
      }
    }
    if(value=="")return this.fail(`Opcode C++ sans contrat: ${i.op}`,i.source);
    return i.result>=0?`v${i.result}.set(${value});`:`${value};`;
  }
  // Texto de print para un array literal de constantes (#214), generado al
  // compilar con el mismo formato que util.inspect en una línea. "" si no es
  // constante o si Node lo partiría en varias líneas (entonces va al runtime).
  constantInspect(f:constRef<IrFunction>,value:number):string {
    let found:number=-1;let at:number=-1;
    for(let k:number=0;k<f.blocks.length&&found<0;k=k+1)for(let n:number=0;n<f.blocks[k].instructions.length;n=n+1)if(f.blocks[k].instructions[n].result==value){found=k;at=n;}
    if(found<0)return "";
    const definition:rc<IrInstruction>=f.blocks[found].instructions[at];
    if(definition.op!="aggregate"||this.shape(definition.typeId).kind!="array")return "";
    if(definition.operands.length==0)return "[]";
    if(definition.operands.length>6)return "";
    let entries:string[]=[];
    for(let k:number=0;k<definition.operands.length;k=k+1){
      if(k<definition.names.length&&definition.names[k]=="spread")return "";
      let item:number=-1;let place:number=-1;
      for(let b:number=0;b<f.blocks.length&&item<0;b=b+1)for(let n:number=0;n<f.blocks[b].instructions.length;n=n+1)if(f.blocks[b].instructions[n].result==definition.operands[k]){item=b;place=n;}
      if(item<0)return "";
      const element:rc<IrInstruction>=f.blocks[item].instructions[place];
      if(element.op!="constant")return "";
      const kind:string=this.project.types[element.typeId];
      if(kind=="string")entries.push(inspectString(element.text));
      else if(kind=="boolean")entries.push(element.text);
      else if(kind=="number"){
        // Solo enteros decimales simples; decimales y exponentes los formatea el runtime.
        const digits:string=element.text.replaceAll("_","");
        if(digits.length==0||digits.length>15)return "";
        for(let c:number=0;c<digits.length;c=c+1)if(digits.charCodeAt(c)<48||digits.charCodeAt(c)>57)return "";
        entries.push(numberToString(parseNumber(digits)));
      }
      else return "";
    }
    // reduceToSingleString de Node: start = entradas + 1 ("[") + 10.
    let total:number=entries.length+entries.length+1+10;
    if(total+entries.length>80)return "";
    for(const entry of entries){total=total+entry.length;if(total>80)return "";}
    return "[ "+entries.join(", ")+" ]";
  }
  printable(id:number,history:number[]=[]):boolean {
    if(this.shape(id).kind=="any")return true;if(this.refs&&(this.isShared(id)||this.isRef(id)||this.shape(id).kind=="function"))return true;
    if(history.includes(id))return false;const s=this.shape(id);
    // Un literal de tipo se imprime como su primitivo.
    if(s.kind=="literal")return this.printable(s.discriminatorType,[...history,id]);
    if(["scalar","enum","variant","ptr","constPtr","rc","constRc"].includes(s.kind))return true;
    if(["ref","constRef","readonly"].includes(s.kind))return this.printable(s.arguments[0],[...history,id]);
    // Un objeto se imprime con sus campos; los que son funciones, como [Function: nombre].
    if(["record","interface","intersection"].includes(s.kind)){
      if(this.isInterface(id)){for(const t of s.variants)if(t!=id&&!this.printable(t,[...history,id]))return false;if(s.methods.length>0)return true;}
      for(const t of s.fields)if(this.shape(t).kind!="function"&&!history.includes(t)&&!this.printable(t,[...history,id]))return false;return true;
    }
    // Arrays, tuplas, Map, Set y T | undefined: como util.inspect de Node (#214).
    if(["array","tuple","Map","Set","Optional","IteratorResult"].includes(s.kind)){for(const t of s.arguments)if(!this.printable(t,[...history,id]))return false;return true;}
    {
let _cppLoop52Result:boolean=true;
const _cppLoop52Input:number[]=this.choices(id);
for(let _cppLoop52Index:number=0;_cppLoop52Index<_cppLoop52Input.length;_cppLoop52Index=_cppLoop52Index+1){
const t:number=_cppLoop52Input[_cppLoop52Index];
if(!(this.printable(t,[...history,id]))){_cppLoop52Result=false;break;}continue;
}
return sumKinds.includes(s.kind)&&_cppLoop52Result;}
  }
  output(value:string,id:number):string {
    const s=this.shape(id);if(["ref","constRef"].includes(s.kind))return this.output(`(*(${value}))`,s.arguments[0]);if(s.kind=="any")return `ets::ir::any_shown(${value})`;
    if(this.refs&&(this.isShared(id)||this.isRef(id)||s.kind=="function"))return value;
    // Un array o un Map compartido se imprime por su contenido.
    if(["rc","constRc"].includes(s.kind)&&["array","tuple","Map","Set"].includes(this.shape(s.arguments[0]).kind)&&this.printable(s.arguments[0]))return this.output(`(*(${value}))`,s.arguments[0]);
    if(!this.printable(id))this.fail(`Tipo sin contrato de impresión C++: ${this.project.types[id]}`);
    if(["ptr","constPtr","rc","constRc"].includes(s.kind))return ["record","interface","intersection"].includes(this.shape(s.arguments[0]).kind)&&this.printable(s.arguments[0])?value:`(${value}).get()`;
    if(s.numericKind=="integer"&&s.bits==8)return `static_cast<int>(${value})`;return value;
  }
  findDefinition(f:constRef<IrFunction>,value:number):rc<IrInstruction> {for(const b of f.blocks)for(const i of b.instructions)if(i.result==value)return i;this.fail("Temporal sin definición",f.source);return new IrInstruction("",-1,-1,f.source);}
  signature(f:constRef<IrFunction>,index:number):string {
    const ret=f.asynchronous&&!["Promise","AsyncGenerator"].includes(this.shape(f.returns).kind)?`ets::Task<${this.cppTypeId(f.bodyReturns)}>`:this.cppTypeId(f.returns);
    if(f.asynchronous){this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;}
    {
let _cppLoop24Result:string[]=[];
const _cppLoop24Input:number[]=f.captureTypes;
for(let k:number=0;k<_cppLoop24Input.length;k=k+1){
const t:number=_cppLoop24Input[k];
_cppLoop24Result.push(f.captureModes[k]=="shared"?`ets::ir::Cell<${this.cppTypeId(t)}> c${k}`:`${this.cppTypeId(t)}${f.captureModes[k]=="reference"?"*":""} c${k}`);continue;
}
{
let _cppLoop40Result:string[]=[];
const _cppLoop40Input:number[]=f.parameterTypes;
for(let k:number=0;k<_cppLoop40Input.length;k=k+1){
const t:number=_cppLoop40Input[k];
_cppLoop40Result.push(`${this.lentParameter(f,k)?`const ${this.cppTypeId(t)}&`:this.parameterType(t)} a${k}`);continue;
}
return `${ret} ${this.functionName(index)}(${[..._cppLoop24Result,..._cppLoop40Result].join(",")})`;}}
  }
  nativeBinding(f:constRef<IrFunction>):string {
    
let _cppLoop15Result:IrAnnotation[]=[];
const _cppLoop15Input:IrAnnotation[]=this.project.annotations;
for(let _cppLoop15Index:number=0;_cppLoop15Index<_cppLoop15Input.length;_cppLoop15Index=_cppLoop15Index+1){
const a:IrAnnotation=_cppLoop15Input[_cppLoop15Index];
if(a.name=="cpp_native"&&a.target.moduleId==f.source.moduleId&&a.target.node==f.source.node){_cppLoop15Result.push(a);continue;}
}
const matches=_cppLoop15Result;
    // A module may be visited through multiple imports; identical annotation records are not conflicting bindings.
    let unique:IrAnnotation[]=[];
    for(const a of matches){let present:boolean=false;for(const b of unique)if(b.source.moduleId==a.source.moduleId&&b.source.node==a.source.node&&b.arguments.length==a.arguments.length){let equal:boolean=true;for(let k:number=0;k<a.arguments.length;k=k+1)if(a.arguments[k]!=b.arguments[k])equal=false;if(equal)present=true;}if(!present)unique.push(a);}

    if(unique.length>1)this.fail("Multiple @cpp_native bindings",f.source);
    if(unique.length==0)return "";const a=unique[0];
    const symbol=a.arguments[0];
    if(a.arguments.length!=1||symbol==""||!validCppSymbol(symbol))this.fail("Invalid @cpp_native symbol",a.source);
    if(f.asynchronous||f.captureTypes.length!=0)this.fail("@cpp_native does not support async or captures",f.source);
    return symbol;
  }
  // Escalares y strings, que se pueden leer del sitio sin copiarlos a un temporal.
  plainType(id:number):boolean{return this.project.types[id]=="string"||this.project.types[id]=="boolean"||this.numeric(id);}
  // Literal entero exacto en [-10^15+1, 10^15-1] para comparar directo contra i64 sin pasar por double.
  safeInt64Literal(text:string):string{
    const raw:string=text.endsWith(".0")?text.slice(0,text.length-2):text;
    if(raw.length==0)return "";
    const start:number=raw.charAt(0)=="-"?1:0;const digits:number=raw.length-start;
    if(digits==0||digits>15)return "";
    for(let k:number=start;k<raw.length;k=k+1)if(!"0123456789".includes(raw.charAt(k)))return "";
    return raw=="-0"?"0LL":raw+"LL";
  }
  // Un literal usado una sola vez; los strings, como string_view (sin construirlos).
  inlineLiteral(i:constRef<IrInstruction>):string{
    const text:string=this.literal(i.text,i.typeId);
    return text.startsWith("std::string(")?"std::string_view("+text.slice(12,text.length):text;
  }
  // Temporales que no hace falta materializar (#344): las constantes de una
  // comparación u operación numérica, las lecturas inmediatamente anteriores a
  // ella (entre ambas no puede cambiar nada) y las listas de literales de
  // `[...].includes(x)`. Solo con un único uso y en el mismo bloque.
  planInlining(f:constRef<IrFunction>,uses:constRef<number[]>,blocks:constRef<number[]>,positions:constRef<number[]>):void{
    this.checkLooseWrites(f);
    this.inlined=[];for(let value:number=0;value<f.values.length;value=value+1)this.inlined.push("");
    for(let b:number=0;b<f.blocks.length;b=b+1)for(let at:number=0;at<f.blocks[b].instructions.length;at=at+1){
      const i:rc<IrInstruction>=f.blocks[b].instructions[at];if(i.result<0||i.operands.length!=2)continue;
      const left:number=i.operands[0];const right:number=i.operands[1];
      if(i.op=="binary"){
        const compares:boolean=comparisons.includes(i.text);
        if(!compares&&!(arithmetic.includes(i.text)&&this.numeric(i.typeId)))continue;
        if(!this.literalElement(f.values[left])||!this.literalElement(f.values[right]))continue;
        const text:boolean=this.project.types[f.values[left]]=="string"||this.project.types[f.values[right]]=="string";
        if(text&&(!compares||this.project.types[f.values[left]]!=this.project.types[f.values[right]]))continue;
        const i64Compare:boolean=compares&&(this.project.types[f.values[left]]=="i64"||this.project.types[f.values[right]]=="i64");
        for(const value of i.operands)if(uses[value]==1&&blocks[value]==b&&this.inlined[value]==""){
          const source:rc<IrInstruction>=f.blocks[b].instructions[positions[value]];
          if(source.op=="constant"&&this.literalElement(source.typeId)&&!(text&&uses[left]==1&&uses[right]==1&&blocks[left]==b&&blocks[right]==b&&value==right&&f.blocks[b].instructions[positions[left]].op=="constant")){
            const promoted:string=i64Compare&&this.project.types[source.typeId]=="number"?this.safeInt64Literal(source.text):"";
            this.inlined[value]=promoted!=""?promoted:this.inlineLiteral(source);
          }
        }
      }else if(i.op=="runtimeCall"&&i.contract>=0&&this.project.runtimeContracts[i.contract].name=="array.includes"){
        if(uses[left]!=1||blocks[left]!=b)continue;
        const list:rc<IrInstruction>=f.blocks[b].instructions[positions[left]];
        if(list.op!="aggregate"||this.shape(list.typeId).kind!="array"||list.operands.length==0||list.operands.length>24||list.names.includes("spread"))continue;
        let tests:string[]=[];
        for(const item of list.operands)if(uses[item]==1&&blocks[item]==b&&f.blocks[b].instructions[positions[item]].op=="constant"&&this.literalElement(f.values[item]))tests.push("x=="+this.inlineLiteral(f.blocks[b].instructions[positions[item]]));
        if(tests.length!=list.operands.length)continue;
        for(const item of list.operands)this.inlined[item]="/**/";
        this.inlined[left]="[](const auto& x){return "+tests.join("||")+";}";
      }else continue;
      // Lecturas pegadas a la operación.
      for(let previous:number=at-1;previous>=0;previous=previous-1){
        const before:rc<IrInstruction>=f.blocks[b].instructions[previous];
        // Un string que se lee por última vez es un move; comparar solo lo mira.
        const reads:boolean=before.op=="load"||(before.op=="move"&&this.project.types[before.typeId]=="string");
        if(before.op=="endBorrow"||(before.result>=0&&this.inlined[before.result]!=""&&!reads))continue;
        if(!reads||before.result<0||uses[before.result]!=1||!i.operands.includes(before.result)||before.place<0||this.inlined[before.result]!=""||(before.place<this.rangeSafe.length&&this.rangeSafe[before.place]>=0))break;
        if(!this.literalElement(before.typeId))break;
        if(f.places[before.place].kind=="index"&&this.project.types[f.places[f.places[before.place].base].typeId]=="string")break;
        this.inlined[before.result]=this.looseField(f,before.place)?this.looseRead(f,before.place):this.place(f,before.place)+".get()";
      }
    }
  }
  // #472: bucles contados con la comprobación de rango hecha una sola vez (ranges.ts).
  planRanges(f:constRef<IrFunction>):void{
    this.rangeLoops=[];this.rangeSafe=[];
    for(let k:number=0;k<f.places.length;k=k+1)this.rangeSafe.push(-1);
    if(!this.rangeTypes){
      this.rangeTypes=true;
      for(let t:number=0;t<this.project.types.length;t=t+1){
        const s=this.shape(t);
        this.rangeKinds.int64.push(this.project.types[t]=="i64");
        this.rangeKinds.array.push(s.kind=="array");
        this.rangeKinds.scalar.push(this.numeric(t)||this.project.types[t]=="boolean");
      }
    }
    this.rangeLoops=planRangeLoops(f,this.rangeKinds);
    for(let n:number=0;n<this.rangeLoops.length;n=n+1)for(const place of this.rangeLoops[n].accesses)this.rangeSafe[place]=n;
  }
  // Salto de `from` a `to`; si `to` es el encabezado de un bucle planificado y `from` está fuera de él, calcula antes la guarda.
  rangeJump(f:constRef<IrFunction>,from:number,to:number):string{
    if(f.blocks[to].region>=0&&f.blocks[to].region!=f.blocks[from].region&&f.tries[f.blocks[to].region].entry==to)return `goto t${f.blocks[to].region};`;
    for(let n:number=0;n<this.rangeLoops.length;n=n+1){
      const loop:RangeLoop=this.rangeLoops[n];
      if(!loop.blocks.includes(to)||!loop.blocks.includes(from)&&loop.header!=to)continue;
      // Copia rápida: los saltos dentro del bucle van a la copia.
      if(this.rangeFast==n)return `goto b${to}f${numberToString(n)};`;
      if(loop.blocks.includes(from))continue;
      return `{${this.rangeGuard(f,loop,n)}if(ets_ok&&ets_in)goto b${to}f${numberToString(n)};goto b${to};}`;
    }
    return `goto b${to};`;
  }
  rangeExpr(f:constRef<IrFunction>,loop:RangeLoop,value:number,counter:string):string{
    const i:rc<IrInstruction>=f.blocks[loop.defBlock[value]].instructions[loop.defAt[value]];
    if(i.op=="constant")return `INT64_C(${i.text})`;
    if(i.op=="load")return placeKey(f.places[i.place],i.place)==loop.counter?counter:this.place(f,i.place)+".get()";
    const helper:string=i.text=="+"?"xadd":i.text=="-"?"xsub":"xmul";
    return `ets::ir::${helper}(ets_ok,${this.rangeExpr(f,loop,i.operands[0],counter)},${this.rangeExpr(f,loop,i.operands[1],counter)})`;
  }
  rangeGuard(f:constRef<IrFunction>,loop:RangeLoop,n:number):string{
    let jPlace:number=-1;
    for(const i of f.blocks[loop.header].instructions)if(i.op=="load"&&i.place>=0&&placeKey(f.places[i.place],i.place)==loop.counter)jPlace=i.place;
    const cond:string=loop.inclusive?"ets_j0<=ets_jn":"ets_j0<ets_jn";
    const hiExpr:string=loop.inclusive?"ets_jn":"ets_jn-1";
    const stepCheck:string=loop.step>=0?`const int64_t ets_step=${this.rangeExpr(f,loop,loop.step,"0")};ets_in=ets_in&&ets_step>0;(void)ets::ir::xadd(ets_ok,ets_jh,ets_step);`:"";
    let text:string=`bool ets_ok=true;bool ets_in=true;const int64_t ets_j0=${this.place(f,jPlace)}.get();const int64_t ets_jn=${this.rangeExpr(f,loop,loop.bound,"0")};if(${cond}){const int64_t ets_jh=${hiExpr};${stepCheck}`;
    let done:string[]=[];
    for(const place of loop.accesses){
      const p:rc<IrPlace>=f.places[place];
      const array:string=this.place(f,p.base)+".get()";
      const lo:string=this.rangeExpr(f,loop,p.index,"ets_j0");const hi:string=this.rangeExpr(f,loop,p.index,"ets_jh");
      const key:string=array+"|"+lo+"|"+hi;if(done.includes(key))continue;done.push(key);
      text+=`{const int64_t lo=${lo};const int64_t hi=${hi};ets_in=ets_in&&ets::ir::in_range(lo,hi,(${array}).size());}`;
    }
    return text+"}";
  }
  literalElement(id:number):boolean{const kind:string=this.shape(id).kind;return this.plainType(id)||kind=="enum";}
  // ¿El operando k de la instrucción se emite una sola vez y se queda con el valor?
  takes(f:constRef<IrFunction>,i:constRef<IrInstruction>,k:number):boolean {
    if(consumers.includes(i.op))return true;
    if(i.op=="binary")return i.text=="+"&&this.project.types[i.typeId]=="string"&&this.project.types[f.values[i.operands[k]]]=="string";
    return k>0&&i.op=="runtimeCall"&&i.operands.length==2&&i.contract>=0&&this.project.runtimeContracts[i.contract].name=="array.push";
  }
  // Una variable entera de la función: ni parte de otra, ni global, ni un recurso (que se
  // destruye por su cuenta), ni prestada por --auto-ref.
  ownLocal(f:constRef<IrFunction>,id:number):boolean {
    if(id<0)return false;const p:rc<IrPlace>=f.places[id];
    return p.kind=="local"&&p.base<0&&p.global<0&&!p.lent&&!this.shape(p.typeId).resource;
  }
  // `x = c ? a : b`: cada rama guarda en un puente p y salta a un bloque que empieza por
  // `v = p; x = v`. Si p no tiene más usos, las ramas guardan directamente en x.
  planBridges(f:constRef<IrFunction>,uses:constRef<number[]>):void {
    this.bridges=[];this.crossed=[];for(const p of f.places)this.bridges.push(-1);
    if(f.asynchronous||f.generator)return;
    let touched:number[]=[];for(const p of f.places)touched.push(0);
    for(const p of f.places)if(p.base>=0)touched[p.base]=-1000000;
    // Bloque al que salta la rama que guarda en p; -1 ninguno, -2 no sirve.
    let next:number[]=[];for(const p of f.places)next.push(-1);
    for(const b of f.blocks){
      let last:number=b.instructions.length-1;while(last>=0&&b.instructions[last].op=="endBorrow")last=last-1;
      for(let at:number=0;at<b.instructions.length;at=at+1){
        const i:rc<IrInstruction>=b.instructions[at];if(i.place<0)continue;
        if(i.op!="store"){touched[i.place]=touched[i.place]+1;continue;}
        const target:number=at==last&&b.terminator=="jump"?b.targets[0]:-2;
        next[i.place]=next[i.place]==-1||next[i.place]==target?target:-2;
      }
    }
    for(let target:number=0;target<f.blocks.length;target=target+1){
      const body:rc<IrInstruction>[]=f.blocks[target].instructions;
      let at:number=0;while(at<body.length&&body[at].op=="endBorrow")at=at+1;
      if(at+1>=body.length)continue;const read:rc<IrInstruction>=body[at];const write:rc<IrInstruction>=body[at+1];
      if((read.op!="load"&&read.op!="move")||write.op!="store"||write.operands[0]!=read.result||uses[read.result]!=1||read.place==write.place)continue;
      if(!this.ownLocal(f,read.place)||!this.ownLocal(f,write.place)||f.places[read.place].parameter||f.places[read.place].typeId!=f.places[write.place].typeId)continue;
      if(next[read.place]!=target||touched[read.place]!=1)continue;
      this.bridges[read.place]=write.place;this.crossed.push(read.result);
    }
  }
  // Un `move` de una variable se emite donde se consume, sin temporal, si entre medias nadie la toca.
  planMoves(f:constRef<IrFunction>,uses:constRef<number[]>):void {
    if(f.asynchronous||f.generator)return;
    for(const b of f.blocks)for(let at:number=0;at<b.instructions.length;at=at+1){
      const i:rc<IrInstruction>=b.instructions[at];
      if(i.op!="move"||uses[i.result]!=1||this.inlined[i.result]!=""||i.effects.includes("lent")||!this.ownLocal(f,i.place))continue;
      for(let user:number=at+1;user<b.instructions.length;user=user+1){
        const u:rc<IrInstruction>=b.instructions[user];const k:number=u.operands.indexOf(i.result);
        if(k<0){
          let root:number=u.place;while(root>=0&&f.places[root].base>=0)root=f.places[root].base;
          if(root==i.place)break;continue;
        }
        // `s + x` guardado en s tiene su propio camino (append en sitio).
        if(u.op!="binary"&&this.takes(f,u,k)&&(u.op!="store"||f.places[u.place].base<0))this.inlined[i.result]=this.place(f,i.place)+".take()";
        break;
      }
    }
  }
  // La expresión de un temporal si su línea es la última emitida (los comentarios de fin de
  // préstamo no cuentan) y da un valor nuevo; si puede ser una referencia a algo vivo, "".
  forwardable(f:constRef<IrFunction>,definition:constRef<IrInstruction>,lines:constRef<string[]>):string {
    if(!freshValues.includes(definition.op)||this.inlined[definition.result]!="")return "";
    let at:number=lines.length-1;while(at>=0&&lines[at].startsWith("// end lease "))at=at-1;
    const prefix:string=`v${definition.result}.set(`;
    if(at<0||!lines[at].startsWith(prefix)||!lines[at].endsWith(");"))return "";
    return lines[at].slice(prefix.length,lines[at].length-2);
  }
  // `return cond ? a : b` y `return match(...)`: cada rama guarda su valor y salta a un bloque
  // que solo lo devuelve. Entonces la rama devuelve su expresión: "" si no es ese caso.
  returnedHere(f:constRef<IrFunction>,target:number,lines:constRef<string[]>):string {
    const next:rc<IrBlock>=f.blocks[target];
    if(next.terminator!="return"||next.value<0||next.instructions.length!=1||lines.length==0)return "";
    const read:rc<IrInstruction>=next.instructions[0];
    if((read.op!="load"&&read.op!="move")||read.result!=next.value||f.places[read.place].kind!="local"||f.places[read.place].global>=0||f.places[read.place].lent)return "";
    const last:string=lines[lines.length-1];const prefix:string=this.place(f,read.place)+".set(";
    if(!last.startsWith(prefix)||!last.endsWith(");"))return "";
    return last.slice(prefix.length,last.length-2);
  }
  // Lo que nadie captura: el mensaje a stderr y salida 1. Vale para el programa, los
  // callbacks y las tareas sueltas, porque std::terminate recibe la excepción en curso.
  uncaught():string{
    if(!this.throws||this.errorType<0)return "";const names:string[]=this.shape(this.errorType).names;let shown:string="";
    for(const name of ["name","message"]){const at:number=arrayIndex(names,name);if(at>=0)shown=shown+(shown==""?"":"+std::string(\": \")+")+`std::string(${this.field("error",this.errorType,at)}.get())`;}
    return `\n#include <exception>\n[[noreturn]] static void ets_uncaught(){auto current=std::current_exception();if(!current)std::abort();std::cout.flush();try{std::rethrow_exception(current);}${this.refs?`catch(const ets::ir::Ref& error){std::cerr<<"Uncaught "<<ets::uncaught_text(error)<<std::endl;}`:`catch(const ${this.cppTypeId(this.errorType)}& error){std::cerr<<"Uncaught "<<${shown==""?"\"Error\"":shown}<<std::endl;}`}catch(const std::exception& error){std::cerr<<"Uncaught "<<error.what()<<std::endl;}catch(...){std::abort();}exitProcess(1);}\n`;
  }
  insideTry(f:constRef<IrFunction>,region:number,outer:number):boolean{let at:number=region;while(at>=0&&at!=outer)at=f.tries[at].parent;return at==outer;}
  caughtType(f:constRef<IrFunction>,region:number):number{for(const i of f.blocks[f.tries[region].handler].instructions)if(i.op=="caught"&&i.text==numberToString(region))return i.typeId;this.fail("Región try sin su error",f.source);return -1;}
  // Los bloques de una región, y dentro cada región hija como un try de C++. No se puede saltar
  // al interior de un try: se entra por su etiqueta tN; salir con goto sí vale.
  tryBlocks(f:constRef<IrFunction>,blocks:constRef<string[]>,region:number):string{
    let parts:string[]=[];
    for(let k:number=0;k<f.blocks.length;k=k+1)if(f.blocks[k].region==region&&this.reachedBlocks[k])parts.push(blocks[k]);
    for(let r:number=0;r<f.tries.length;r=r+1)if(f.tries[r].parent==region&&this.reachedBlocks[f.tries[r].entry]){
      this.errorType=this.caughtType(f,r);
      parts.push(`t${r}:\ntry{\ngoto b${f.tries[r].entry};\n${this.tryBlocks(f,blocks,r)}\n}catch(${this.cppTypeId(this.errorType)}& error){caught${r}.emplace(std::move(error));}\ngoto b${f.tries[r].handler};`);
    }
    return parts.join("\n");
  }
  // Una función con try llega con un bloque por cada instrucción que puede lanzar. En C++ el
  // salto al destino lo da la excepción: los trozos se vuelven a juntar, y así las
  // optimizaciones dentro de un bloque valen igual dentro de un try.
  joinTries(f:rc<IrFunction>):void{
    const count:number=f.blocks.length;let sources:number[]=[];let head:number[]=[];for(let k:number=0;k<count;k=k+1){sources.push(k==0?2:0);head.push(k);}
    for(const b of f.blocks)for(const t of b.targets)sources[t]=sources[t]+1;for(const region of f.tries){sources[region.handler]=2;sources[region.entry]=2;}
    for(let k:number=0;k<count;k=k+1){
      if(head[k]!=k||!(f.blocks[k].terminator=="invoke"))continue;
      let instructions:rc<IrInstruction>[]=f.blocks[k].instructions;let last:rc<IrBlock>=f.blocks[k];let next:number=last.targets[0];
      while((last.terminator=="invoke"||last.terminator=="jump")&&sources[next]==1&&next!=k&&head[next]==next&&f.blocks[next].region==f.blocks[k].region){
        for(const i of f.blocks[next].instructions)instructions.push(i);head[next]=k;last=f.blocks[next];if(last.targets.length>0)next=last.targets[0];
      }
      let joined:rc<IrBlock>=new IrBlock(f.blocks[k].source);joined.region=f.blocks[k].region;joined.instructions=instructions;joined.terminator=last.terminator;joined.value=last.value;joined.targets=last.targets;f.blocks[k]=joined;
    }
    for(const b of f.blocks)for(const i of b.instructions)if(i.op=="resume"){let at:number=i.continuation;while(head[at]!=at)at=head[at];i.continuation=at;}
    // Solo se emiten los bloques a los que se llega.
    this.reachedBlocks=[];for(let k:number=0;k<count;k=k+1)this.reachedBlocks.push(false);let queue:number[]=[0];
    for(let at:number=0;at<queue.length;at=at+1){
      const k:number=queue[at];if(this.reachedBlocks[k])continue;this.reachedBlocks[k]=true;const block:rc<IrBlock>=f.blocks[k];
      if(block.terminator=="invoke")queue.push(block.targets[0]);else if(block.terminator!="throw")for(const t of block.targets)queue.push(t);
      if(block.region>=0)queue.push(f.tries[block.region].handler);
    }
  }
  dropForwarded(lines:ref<string[]>):void {
    while(lines[lines.length-1].startsWith("// end lease "))lines.pop();lines.pop();
  }
  functionBody(f:rc<IrFunction>,index:number):string {
    if(f.tries.length>0)this.joinTries(f);
    const native=this.nativeBinding(f);
    if(native!="") {
      
let _cppLoop57Result:string[]=[];
const _cppLoop57Input:number[]=f.parameterTypes;
for(let k:number=0;k<_cppLoop57Input.length;k=k+1){
const _:number=_cppLoop57Input[k];
_cppLoop57Result.push("std::move(a"+k+")");continue;
}
const call=native+"("+_cppLoop57Result.join(",")+")"+(this.refs&&native=="ets_jsonlib::decode"?`.template typed<${this.cppTypeId(f.returns)},${this.typedType(f.returns)}>()`:"");
      return this.signature(f,index)+" {"+(this.project.types[f.returns]=="void"?call+";":"return "+call+";")+"}";
    }
    
    // Only fuse an immediately consumed, single-use load. No call or mutation
    // can occur between the snapshot and its size query; other loads retain
    // value semantics, including snapshots that survive a later mutation.
    let uses:number[]=[];let definitionBlocks:number[]=[];let definitionPositions:number[]=[];
    for(let value:number=0;value<f.values.length;value=value+1){uses.push(0);definitionBlocks.push(-1);definitionPositions.push(-1);}
    for(let blockId:number=0;blockId<f.blocks.length;blockId=blockId+1)for(let position:number=0;position<f.blocks[blockId].instructions.length;position=position+1){const result:number=f.blocks[blockId].instructions[position].result;if(result>=0){definitionBlocks[result]=blockId;definitionPositions[result]=position;}}
    for(const block of f.blocks){
      if(block.value>=0)uses[block.value]+=1;
      for(const operation of block.instructions)for(const operand of operation.operands)uses[operand]+=1;
    }
    for(const place of f.places)if(place.index>=0)uses[place.index]+=1;
    for(const value of f.frameValues)uses[value]+=1;
    this.planBridges(f,uses);
this.cells=[];this.scopedCells=[];for(const block of f.blocks)for(const operation of block.instructions)if(operation.op=="cell"&&!this.cells.includes(operation.place)){this.cells.push(operation.place);if(operation.text=="scoped")this.scopedCells.push(operation.place);}
let order:number=0;const viewed:number[]=[];
let _cppLoop17Result:string[]=[];
const _cppLoop17Input:rc<IrPlace>[]=f.places;
for(let k:number=0;k<_cppLoop17Input.length;k=k+1){
const p:rc<IrPlace>=_cppLoop17Input[k];
// Un parámetro por valor ya es de la función: se usa en su sitio en vez de moverlo a otra variable.
const inPlace:boolean=p.parameter&&!this.cells.includes(k)&&!f.asynchronous&&!f.generator&&this.ownLocal(f,k)&&!this.numeric(p.typeId)&&this.project.types[p.typeId]!="boolean"&&!["ref","constRef","enum"].includes(this.shape(p.typeId).kind);
if(p.parameter)order=order+1;
if(inPlace)viewed.push(k);
{const _cppLoop17Part:string[]=p.kind=="local"&&p.global<0&&(k>=this.bridges.length||this.bridges[k]<0)?[inPlace?`ets::ir::View<${this.cppTypeId(p.typeId)}> p${k}{std::addressof(a${order-1})};`:`ets::ir::${p.lent?"Lent":this.scopedCells.includes(k)?"ScopedCell":this.cells.includes(k)?"Cell":"Local"}<${this.cppTypeId(p.typeId)}> p${k};`]:[];for(const _cppLoop17Item of _cppLoop17Part)_cppLoop17Result.push(_cppLoop17Item);continue;}
}
const locals=_cppLoop17Result;
    

    
let _cppLoop11Result:string[]=[];
const _cppLoop11Input:rc<IrBlock>[]=f.blocks;
for(let k:number=0;k<_cppLoop11Input.length;k=k+1){
const b:rc<IrBlock>=_cppLoop11Input[k];
{const _cppLoop11Part:string[]=b.terminator=="suspend"&&this.project.types[this.shape(f.values[b.value]).arguments[0]]!="void"?[`ets::ir::Slot<${this.cppTypeId(this.shape(f.values[b.value]).arguments[0])}> await${k};`]:[];for(const _cppLoop11Item of _cppLoop11Part)_cppLoop11Result.push(_cppLoop11Item);continue;}
}
const awaited=_cppLoop11Result;
    let parameter=0;
let _cppLoop4Result:string[]=[];
const _cppLoop4Input:rc<IrPlace>[]=f.places;
for(let k:number=0;k<_cppLoop4Input.length;k=k+1){
const p:rc<IrPlace>=_cppLoop4Input[k];

      if(!p.parameter){const _cppLoop4Part:string[]=[];for(const _cppLoop4Item of _cppLoop4Part)_cppLoop4Result.push(_cppLoop4Item);continue;}
      // Un parámetro prestado llega a la firma como `T&`/`const T&`; el slot
      // guarda el puntero al referente, que es lo que el IR necesita para
      // proyectar el `deref` sin copiar el objeto.
      const borrowed=p.lent||["ref","constRef"].includes(this.shape(p.typeId).kind);
      const current:number=parameter;parameter+=1;{const _cppLoop4Part:string[]=viewed.includes(k)?[]:[borrowed?`p${k}.set(std::addressof(a${current}));`:`p${k}.set(std::move(a${current}));`];for(const _cppLoop4Item of _cppLoop4Part)_cppLoop4Result.push(_cppLoop4Item);continue;}
    
}
const initialize=_cppLoop4Result;
    this.planRanges(f);
    this.planInlining(f,uses,definitionBlocks,definitionPositions);
    // --auto-ref: el argumento es el propio lugar; la función lo recibe como const T&.
    for(const block of f.blocks)for(const operation of block.instructions)if((operation.op=="load"||operation.op=="move")&&operation.effects.includes("lent"))this.inlined[operation.result]=this.place(f,operation.place)+".get()";
    for(const value of this.crossed)this.inlined[value]="/**/";
    this.planMoves(f,uses);
// Temporales que se emiten dentro de quien los usa: no necesitan variable.
let forwarded:boolean[]=[];for(const value of f.values)forwarded.push(false);
let _cppLoop1Result:string[]=[];
const _cppLoop1Input:rc<IrBlock>[]=f.blocks;
// #472: tras los bloques normales, una copia de cada bucle con los accesos sin comprobación (rangeFast).
let emitBlocks:number[]=[];let emitMode:number[]=[];
for(let k:number=0;k<_cppLoop1Input.length;k=k+1){emitBlocks.push(k);emitMode.push(-1);}
for(let n:number=0;n<this.rangeLoops.length;n=n+1)for(const k of this.rangeLoops[n].blocks){emitBlocks.push(k);emitMode.push(n);}
for(let q:number=0;q<emitBlocks.length;q=q+1){
const k:number=emitBlocks[q];this.rangeFast=emitMode[q];
const b:rc<IrBlock>=_cppLoop1Input[k];

      
let _cppLoop58Result:string[]=[];
const _cppLoop58Input:rc<IrInstruction>[]=b.instructions;
const skipFuse:boolean[]=[];const fuseBinary:number[]=[];
for(let q:number=0;q<_cppLoop58Input.length;q=q+1){skipFuse.push(false);fuseBinary.push(-1);}
for(let _cppLoop58Index:number=0;_cppLoop58Index<_cppLoop58Input.length;_cppLoop58Index=_cppLoop58Index+1){
const i:rc<IrInstruction>=_cppLoop58Input[_cppLoop58Index];
this.consuming=[];
if(skipFuse[_cppLoop58Index])continue;
if(fuseBinary[_cppLoop58Index]>=0){
 // #456: `s = s + x` sobre un string se emite como append en sitio (coste amortizado O(|x|)).
 _cppLoop58Result.push(this.place(f,i.place)+".get().append("+this.operand(f,_cppLoop58Input[fuseBinary[_cppLoop58Index]],1,false)+");");continue;
}
if(i.result>=0&&this.inlined[i.result]!="")continue;
// A temporary defined earlier in this straight-line block and used only here
// can transfer its owned storage into a by-value call argument. Borrowed
// formals still use get(), so references keep their original referents.
// Lo mismo al construir un valor, guardarlo o añadirlo a un array.
for(let operand:number=0;operand<i.operands.length;operand=operand+1){const value:number=i.operands[operand];if(uses[value]==1&&definitionBlocks[value]==k&&definitionPositions[value]<_cppLoop58Index&&this.takes(f,i,operand))this.consuming.push(value);}
// Adjacent initialization has no opportunity to expose the temporary itself.
// Los endBorrow intermedios solo cierran préstamos: no exponen el temporal (#241).
// El paso de un puente a su variable: las ramas ya han guardado en ella.
if(i.op=="store"&&this.inlined[i.operands[0]]=="/**/")continue;
let previous:number=_cppLoop58Index-1;while(previous>=0&&_cppLoop58Input[previous].op=="endBorrow")previous=previous-1;
if(i.op=="store"&&!this.looseField(f,i.place)&&i.operands.length==1&&this.inlined[i.operands[0]]==""&&uses[i.operands[0]]==1&&previous>=0&&_cppLoop58Input[previous].result==i.operands[0]){
 // Un valor recién calculado (o una lectura directa de otra variable entera) se guarda sin pasar por el temporal.
 // Solo en una variable entera: en a[i] o a.b, calcular el valor podría cambiar el sitio al que apunta.
 const prevInst:rc<IrInstruction>=_cppLoop58Input[previous];
 let direct:string=f.places[i.place].base<0?this.forwardable(f,prevInst,_cppLoop58Result):"";
 if(direct==""&&f.places[i.place].base<0&&prevInst.op=="load"&&prevInst.place>=0&&f.places[prevInst.place].kind=="local"&&f.places[prevInst.place].base<0&&!this.looseField(f,prevInst.place)&&f.places[prevInst.place].typeId==f.places[i.place].typeId&&placeKey(f.places[prevInst.place],prevInst.place)!=placeKey(f.places[i.place],i.place)){
  let at:number=_cppLoop58Result.length-1;while(at>=0&&_cppLoop58Result[at].startsWith("// end lease "))at=at-1;
  const prefix:string=`v${prevInst.result}.set(`;
  if(at>=0&&_cppLoop58Result[at].startsWith(prefix)&&_cppLoop58Result[at].endsWith(");"))direct=_cppLoop58Result[at].slice(prefix.length,_cppLoop58Result[at].length-2);
 }
 if(direct!=""){this.dropForwarded(_cppLoop58Result);forwarded[i.operands[0]]=true;}
 _cppLoop58Result.push(this.place(f,i.place)+".set("+(direct!=""?direct:"v"+numberToString(i.operands[0])+".take()")+");");continue;
}
if((i.op=="load"||i.op=="move")&&i.result>=0&&uses[i.result]==1&&i.place>=0&&f.places[i.place].kind!="index"&&!this.looseField(f,i.place)&&this.project.types[f.values[i.result]]=="string"){
 // load s; (constantes/cargas de otros lugares); binary +; store s  =>  s.append(x)
 let q:number=_cppLoop58Index+1;
 while(q<_cppLoop58Input.length&&(_cppLoop58Input[q].op=="constant"||((_cppLoop58Input[q].op=="load"||_cppLoop58Input[q].op=="move")&&_cppLoop58Input[q].place>=0&&_cppLoop58Input[q].place!=i.place&&f.places[_cppLoop58Input[q].place].kind!="index")))q=q+1;
 if(q+1<_cppLoop58Input.length){
  const add:rc<IrInstruction>=_cppLoop58Input[q];const st:rc<IrInstruction>=_cppLoop58Input[q+1];
  if(add.op=="binary"&&add.text=="+"&&add.operands.length==2&&add.operands[0]==i.result&&add.operands[1]!=i.result&&uses[add.result]==1&&this.project.types[f.values[add.operands[1]]]=="string"&&this.project.types[f.values[add.result]]=="string"&&st.op=="store"&&st.place==i.place&&st.operands.length==1&&st.operands[0]==add.result){
   skipFuse[_cppLoop58Index]=true;skipFuse[q]=true;fuseBinary[q+1]=q;continue;
  }
 }
}
if((i.op=="load"||i.op=="move")&&i.result>=0&&uses[i.result]==1&&i.place>=0&&f.places[i.place].kind!="index"&&_cppLoop58Index+1<_cppLoop58Input.length){
 const next:rc<IrInstruction>=_cppLoop58Input[_cppLoop58Index+1];
 const kind:string=this.shape(i.typeId).kind;
 if(next.op=="property"&&["length","size"].includes(next.text)&&next.operands.length==1&&next.operands[0]==i.result&&(kind=="array"||kind=="fixedArray"||this.project.types[i.typeId]=="string")){
  _cppLoop58Result.push("v"+numberToString(next.result)+".set(static_cast<double>(("+this.place(f,i.place)+".get()).size()));");
  _cppLoop58Index+=1;continue;
 }
}
_cppLoop58Result.push(this.instruction(f,i,k));continue;
}
let lines=_cppLoop58Result;const ret=f.asynchronous||f.generator?"co_return":"return";
      switch(b.terminator) {
        case "jump":{
          const returned:string=f.asynchronous||f.generator?"":this.returnedHere(f,b.targets[0],lines);
          if(returned!=""){lines.pop();lines.push(`return ${returned};`);}else lines.push(this.rangeJump(f,k,b.targets[0]));break;
        }
        case "branch":lines.push(`if(v${b.value}.get())${this.rangeJump(f,k,b.targets[0])}else ${this.rangeJump(f,k,b.targets[1])}`);break;
        case "return":{
          // Nadie vuelve a leer lo que se devuelve: se mueve, o se devuelve la expresión misma.
          let direct:string="";
          if(b.value>=0&&!f.asynchronous&&!f.generator&&uses[b.value]==1&&definitionBlocks[b.value]==k){
            direct=this.forwardable(f,b.instructions[definitionPositions[b.value]],lines);
            if(direct!=""){this.dropForwarded(lines);forwarded[b.value]=true;}
          }
          lines.push(`${ret}${b.value<0?"":direct!=""?` ${direct}`:` v${b.value}.take()`};`);break;
        }
        case "suspend": {
          const result=this.shape(f.values[b.value]).arguments[0];
          lines.push(this.project.types[result]=="void"?`co_await v${b.value}.take();`:`await${k}.set(co_await v${b.value}.take());`);
          lines.push(this.rangeJump(f,k,b.targets[0]));break;
        }
        case "invoke":lines.push(this.rangeJump(f,k,b.targets[0]));break;
        case "throw":this.errorType=f.values[b.value];lines.push(`throw v${b.value}.take();`);break;
        case "cancel":lines.push(`${ret};`);if(this.project.types[f.bodyReturns]!="void")lines[lines.length-1]="std::abort();";break;
        case "trap":case "unreachable":lines.push("std::abort();");break;
        default:this.fail(`Terminador sin soporte: ${b.terminator}`,b.source);
      }
      _cppLoop1Result.push(`b${k}${this.rangeFast>=0?"f"+numberToString(this.rangeFast):""}:
${lines.join("\n")}`);continue;
    
}
this.rangeFast=-1;
let blocks:string[]=_cppLoop1Result;
let _cppLoop35Result:string[]=[];
const _cppLoop35Input:number[]=f.values;
for(let k:number=0;k<_cppLoop35Input.length;k=k+1){
const t:number=_cppLoop35Input[k];
if(this.inlined[k]==""&&!forwarded[k])_cppLoop35Result.push(`ets::ir::Local<${this.cppTypeId(t)}> v${k};`);continue;
}
let values=_cppLoop35Result;
    for(const place of this.loose)values.push(`ets::ir::Local<${this.cppTypeId(f.places[place].typeId)}> loose${place};`);
    if(f.tries.length>0){
      // Lo que quedó a medias en la región se suelta al llegar a su destino.
      for(let r:number=0;r<f.tries.length;r=r+1){
        let drops:string="";for(let v:number=0;v<f.values.length;v=v+1)if(this.shape(f.values[v]).resource&&this.inlined[v]==""&&!forwarded[v]&&definitionBlocks[v]>=0&&this.insideTry(f,f.blocks[definitionBlocks[v]].region,r))drops=drops+`v${v}.drop();`;
        const handler:number=f.tries[r].handler;blocks[handler]=blocks[handler].replace(`/*drops ${r}*/`,drops);
        values.push(`std::optional<${this.cppTypeId(this.caughtType(f,r))}> caught${r};`);
      }
      blocks=[this.tryBlocks(f,blocks,-1)];
    }
    return `${this.rangeLoops.length>0?"ETS_VECTORIZE ":""}${this.signature(f,index)} {
${[...locals,...values,...awaited,...initialize,this.neverSuspends(f)?"if(false)co_await std::suspend_never{};\ngoto b0;":"goto b0;",...blocks].join("\n")}
}`;
  }
  layoutDependency(id:number):void {
    const s=this.shape(id);if(this.refs&&["rc","constRc","weak"].includes(s.kind))return;if(["rc","constRc","weak"].includes(s.kind)&&this.isInterface(s.arguments[0])){this.layoutDependency(s.arguments[0]);return;}
    if(["ptr","constPtr","rc","constRc","weak","ref","constRef","function"].includes(s.kind))return;
    if(this.record(id)||sumKinds.includes(s.kind))this.layoutEmit(id);else for(const a of s.arguments)this.layoutDependency(a);
  }
  // Interfaz con solo campos que también guarda clases: por defecto lleva su propio registro (así la
  // llena JSON.parse) y recorre los campos de lo que tenga. El registro va en otro struct, después:
  // puede tener dentro un rc de la misma interfaz.
  widenedStruct(id:number):string {
    const s=this.shape(id);let branches:string="";
    for(const alt of s.variants)if(alt!=id){
      const shape=this.shape(alt);let reads:string="";
      for(let k:number=0;k<s.fields.length;k=k+1){const at:number=arrayIndex(shape.names,s.names[k]);if(at>=0)reads=reads+"f("+quoteCpp(s.names[k])+",box.get().f"+numberToString(at)+");";}
      branches=branches+`if constexpr(std::is_same_v<B,${this.boxOf(alt)}>){${reads}}else `;
    }
    const each:string=`std::visit([&](auto& box){using B=std::remove_cvref_t<decltype(box)>;${branches}box.get().ets_fields(f);},data);`;const name:string=this.typeName(id);
    return `struct ${name}{${this.interfaceVariant(id)} data=ets::ir::fresh<${this.interfaceVariant(id)}>();template<class F>void ets_fields(F&& f){${each}}template<class F>void ets_fields(F&& f)const{${each}}bool operator==(const ${name}&)const=default;};`;
  }
  ownStruct(id:number):string {
    const s=this.shape(id);let fields:string="";let visits:string="";
    for(const f of s.fields)this.layoutDependency(f);
    for(let k:number=0;k<s.fields.length;k=k+1){fields=fields+`ets::ir::Field<${this.cppTypeId(s.fields[k])}> f${k};`;if(!s.names[k].startsWith("__priv_"))visits=visits+"f("+quoteCpp(s.names[k])+",f"+numberToString(k)+");";}
    return `struct ${this.typeName(id)}_Own{${fields}template<class F>void ets_fields(F&& f){${visits}}template<class F>void ets_fields(F&& f)const{${visits}}${this.typedFields(id)}${this.inspectedMembers(id)}bool operator==(const ${this.typeName(id)}_Own&)const=default;};`;
  }
  // En layoutIds, -(id+2) es el registro propio de la interfaz id.
  layoutName(entry:number):string { return entry<-1?this.typeName(-entry-2)+"_Own":this.typeName(entry); }
  // Una función async que solo lanza no tiene ningún co_await ni co_return: sin uno, C++ no la hace corutina.
  neverSuspends(f:constRef<IrFunction>):boolean{
    if(!f.asynchronous||f.generator)return false;for(const block of f.blocks)if(["return","suspend","cancel"].includes(block.terminator))return false;return true;
  }
  // Un registro recién hecho de la interfaz, como interfaz.
  wrapOwn(id:number,value:string):string { return `${this.typeName(id)}{${this.interfaceVariant(id)}{std::in_place_index<${arrayIndex(this.shape(id).variants,id)}>,${value}}}`; }
  selfDestructor(id:number,inherited:number):string {
    const s=this.shape(id);const name:string=this.typeName(id);
    let uniqueFields:number[]=[];let uniqueOpt:boolean[]=[];let sharedFields:number[]=[];let sharedOpt:boolean[]=[];
    for(let k:number=inherited;k<s.fields.length;k=k+1){
      const fs=this.shape(s.fields[k]);
      if((fs.kind=="ptr"||fs.kind=="constPtr")&&fs.arguments.length==1&&fs.arguments[0]==id){uniqueFields.push(k);uniqueOpt.push(false);}
      else if(fs.kind=="Optional"&&fs.arguments.length==1){
        const inner=this.shape(fs.arguments[0]);
        if((inner.kind=="ptr"||inner.kind=="constPtr")&&inner.arguments.length==1&&inner.arguments[0]==id){uniqueFields.push(k);uniqueOpt.push(true);}
        else if(!this.refs&&(inner.kind=="rc"||inner.kind=="constRc")&&inner.arguments.length==1&&inner.arguments[0]==id){sharedFields.push(k);sharedOpt.push(true);}
      }
      else if(!this.refs&&(fs.kind=="rc"||fs.kind=="constRc")&&fs.arguments.length==1&&fs.arguments[0]==id){sharedFields.push(k);sharedOpt.push(false);}
    }
    if(uniqueFields.length==0&&sharedFields.length==0)return "";
    let body:string="";
    if(uniqueFields.length>0){
      let pushBody:string="";let calls:string="";
      for(let j:number=0;j<uniqueFields.length;j=j+1){
        const field:string="f"+numberToString(uniqueFields[j]);
        if(uniqueOpt[j]){
          pushBody=pushBody+"if(n."+field+".value&&n."+field+".get().isPresent())take(n."+field+".get().value());";
          calls=calls+"if("+field+".value&&"+field+".get().isPresent())ets::ir::drain_self_unique<"+name+">("+field+".get().value(),_u);";
        }else{
          pushBody=pushBody+"if(n."+field+".value)take(n."+field+".get());";
          calls=calls+"if("+field+".value)ets::ir::drain_self_unique<"+name+">("+field+".get(),_u);";
        }
      }
      body=body+`auto _u=[](${name}& n,auto&& take){${pushBody}};${calls}`;
    }
    if(sharedFields.length>0){
      let pushBody:string="";let calls:string="";
      for(let j:number=0;j<sharedFields.length;j=j+1){
        const field:string="f"+numberToString(sharedFields[j]);
        if(sharedOpt[j]){
          pushBody=pushBody+"if(n."+field+".value&&n."+field+".get().isPresent())take(n."+field+".get().value());";
          calls=calls+"if("+field+".value&&"+field+".get().isPresent())ets::ir::drain_self_shared<"+name+">("+field+".get().value(),_s);";
        }else{
          pushBody=pushBody+"if(n."+field+".value)take(n."+field+".get());";
          calls=calls+"if("+field+".value)ets::ir::drain_self_shared<"+name+">("+field+".get(),_s);";
        }
      }
      body=body+`auto _s=[](${name}& n,auto&& take){${pushBody}};${calls}`;
    }
    return `${name}()=default;${name}(const ${name}&)=default;${name}(${name}&&)=default;${name}& operator=(const ${name}&)=default;${name}& operator=(${name}&&)=default;~${name}(){${body}}`;
  }
  layoutEmit(id:number):void {
    if(this.layoutDone.includes(id))return;
    if(this.layoutActive.includes(id))this.fail("Ciclo de layout por valor en tipos IR");
    this.layoutActive.push(id);const s=this.shape(id);const headerMark:number=this.headers.log.length;
    if(this.widened(id)){
      this.layoutOutput.push(this.widenedStruct(id));const seenHeaders:string[]=this.headers.log.slice(headerMark,this.headers.log.length);this.layoutIds.push(id);this.layoutHeaders.push(seenHeaders);this.layoutActive.pop();this.layoutDone.push(id);
      const own:string=this.ownStruct(id);const ownHeaders:string[]=this.headers.log.slice(headerMark,this.headers.log.length);this.layoutOutput.push(own);this.layoutIds.push(-id-2);this.layoutHeaders.push(ownHeaders);return;
    }
    if(this.isInterface(id)){const text=`struct ${this.typeName(id)}{${this.interfaceVariant(id)} data;bool operator==(const ${this.typeName(id)}&)const=default;};`;this.layoutOutput.push(text);}
    else if(this.record(id)){const base:number=s.kind=="record"?s.discriminatorType:-1;const inherited:number=base>=0?this.shape(base).fields.length:0;if(base>=0)this.layoutEmit(base);for(const f of s.fields)this.layoutDependency(f);
let _cppLoop36Result:string[]=[];
const _cppLoop36Input:number[]=s.fields;
for(let k:number=0;k<_cppLoop36Input.length;k=k+1){
const t:number=_cppLoop36Input[k];if(k<inherited)continue;
_cppLoop36Result.push(`ets::ir::Field<${this.cppTypeId(t)}> f${k};`);continue;
}
// Recorrido de campos por nombre (estatic:json): f("nombre", campo).
let visits:string[]=[];
for(let k:number=0;k<s.fields.length;k=k+1)if(k>=s.names.length||!s.names[k].startsWith("__priv_"))visits.push("f("+quoteCpp(k<s.names.length?s.names[k]:"f"+k)+",f"+k+");");
const fieldsVisitor="template<class F>void ets_fields(F&& f){"+visits.join("")+"}template<class F>void ets_fields(F&& f)const{"+visits.join("")+"}";
const text=`struct ${this.typeName(id)}${base>=0?`:${this.typeName(base)}`:""}{${_cppLoop36Result.join("")}${fieldsVisitor}${this.typedFields(id)}${this.inspectedMembers(id)}${this.selfDestructor(id,inherited)}bool operator==(const ${this.typeName(id)}&)const=default;};`;this.layoutOutput.push(text);}
    else{for(const a of this.choices(id))this.layoutDependency(a);
let _cppLoop65Result:string[]=[];
const _cppLoop65Input:number[]=this.choices(id);
for(let _cppLoop65Index:number=0;_cppLoop65Index<_cppLoop65Input.length;_cppLoop65Index=_cppLoop65Index+1){
const t:number=_cppLoop65Input[_cppLoop65Index];
_cppLoop65Result.push(this.cppTypeId(t));continue;
}
const text=`struct ${this.typeName(id)}{std::variant<${_cppLoop65Result.join(",")}> data;bool operator==(const ${this.typeName(id)}&)const=default;};`;this.layoutOutput.push(text);}
    const usedHeaders:string[]=this.headers.log.slice(headerMark,this.headers.log.length);this.layoutIds.push(id);this.layoutHeaders.push(usedHeaders);
    this.layoutActive.pop();this.layoutDone.push(id);
  }
  declarations():string{
    this.layoutDone=[];this.layoutActive=[];this.layoutOutput=[];this.layoutIds=[];this.layoutHeaders=[];
    for(let id:number=0;id<this.project.typeDefinitions.length;id=id+1)if(this.record(id)||sumKinds.includes(this.shape(id).kind))this.layoutEmit(id);
    // Con guarda: la misma definición puede llegar por program.hpp y por la
    // cabecera de una librería (los nombres son estables, la guarda también).
    let guarded:string[]=[];for(let k:number=0;k<this.layoutOutput.length;k=k+1)guarded.push(typeGuard(this.layoutName(this.layoutIds[k]),this.layoutOutput[k]));
    if(this.refs)guarded.push(this.objectClasses());
    return guarded.join("\n");
  }
  // Una clase con hijas: as<T>() y is<T>() valen también para ellas.
  subclassTest(id:number):string{
    const s=this.shape(id);if(s.kind!="record"||(s.variants.length==0&&s.tag!="abstract"))return "";let cases:string="";
    for(const c of s.variants)if(c!=id)cases=cases+`case 0x${contentHash(this.concreteType(c)).slice(0,8)}:`;return `static constexpr bool covers(std::uint32_t other){switch(other){${cases==""?"":cases+"return true;"}default:return false;}}`;
  }
  // Identidad y nombre de cada clase, y el recorrido de un objeto por su clase (console.log, JSON).
  objectClasses():string{
    let text:string="";let branches:string="";
    for(let id:number=0;id<this.project.typeDefinitions.length;id=id+1)if(this.record(id)&&(!this.isInterface(id)||this.widened(id))){
      const cpp:string=this.concreteType(id);const known:string=this.className(id);const name:string=known.slice(known.indexOf(" ",0)+1,known.length);
      text=text+`template<> struct ets::ir::ObjectClass<${cpp}>{static constexpr std::uint32_t id=0x${contentHash(cpp).slice(0,8)};static constexpr const char* name=${quoteCpp(name)};${this.subclassTest(id)}};\n`;branches=branches+`case ets::ir::ObjectClass<${cpp}>::id:function(object.as<${cpp}>());return;`;
    }
    return `${text}template<class F> void ets::ir::visit_object(const Ref& object,F&& function){switch(object.id()){${branches}default:break;}}`;
  }
  dispatch(receiver:number,concrete:number,name:string,signature:number):IrDispatch {
    for(const d of this.project.dispatches)if(d.interfaceType==receiver&&d.concreteType==concrete&&d.name==name&&d.signature==signature)return d;
    return new IrDispatch(-1,-1,name,-1,-1);
  }
  validateBoundary():void {
    const p=this.project;
    if(p.success!=true||p.diagnostics.length!=0)this.fail("Se requiere ets-ir-2 verificado con success:true");
    if(p.types.length!=p.typeDefinitions.length)this.fail("Tablas de tipos incompletas");
    
    const scalar=["number","string","boolean","void","symbol","bigint","never","i8","u8","i16","u16","i32","u32","i64","u64","f32","f64"];
    for(let id=0;id<p.types.length;id=id+1) {
      const s=this.shape(id);if(s.kind=="scalar"&&!scalar.includes(p.types[id]))this.fail("Tipo escalar inválido");
      {
let _cppLoop60Result:boolean=true;
const _cppLoop60Input:number[]=[...s.arguments,...s.fields,...s.variants];
for(let _cppLoop60Index:number=0;_cppLoop60Index<_cppLoop60Input.length;_cppLoop60Index=_cppLoop60Index+1){
const id:number=_cppLoop60Input[_cppLoop60Index];
if(!(integerIndex(id)&&id>=0&&id<p.types.length)){_cppLoop60Result=false;break;}continue;
}
if(!_cppLoop60Result)this.fail("Referencia de tipo inexistente");}
      if(s.names.length!=s.fields.length)this.fail("Tabla de campos incompatible");
      {
let _cppLoop42Result:boolean=true;
const _cppLoop42Input:number[]=s.methodTypes;
for(let _cppLoop42Index:number=0;_cppLoop42Index<_cppLoop42Input.length;_cppLoop42Index=_cppLoop42Index+1){
const t:number=_cppLoop42Input[_cppLoop42Index];
if(!(this.validType(t)&&this.shape(t).kind=="function")){_cppLoop42Result=false;break;}continue;
}
if(s.methods.length!=s.methodTypes.length||!_cppLoop42Result)this.fail("Tabla de métodos incompatible");}
    }
    let dispatchKeys=new Set<string>();
    for(const d of p.dispatches) {
      const target=p.functions[d.callee];const key=`${d.interfaceType}:${d.concreteType}:${d.name}:${d.signature}`;
      if(this.validType(d.interfaceType)&&this.shape(d.interfaceType).kind=="any")continue;if(!this.validType(d.interfaceType)||!this.validType(d.concreteType)||!this.validType(d.signature)||d.callee<0||d.callee>=p.functions.length||!(this.isInterface(d.interfaceType)||(this.refs&&this.shape(d.interfaceType).kind=="record"))||!this.shape(d.interfaceType).variants.includes(d.concreteType)||this.shape(d.signature).kind!="function"||(target.parameterTypes.length!=this.shape(d.signature).arguments.length&&this.isInterface(d.interfaceType))||(this.shape(target.parameterTypes[0]).kind!="ref"&&!(this.refs&&this.shape(target.parameterTypes[0]).kind=="rc"))||!this.classOf(d.concreteType,this.shape(target.parameterTypes[0]).arguments[0])||dispatchKeys.has(key))this.fail("Contrato de dispatch de interfaz inválido");
      dispatchKeys.add(key);
    }
    for(const f of p.functions) {
      {
let _cppLoop21Result:boolean=true;

let _cppLoop73Result:number[]=[];
const _cppLoop73Input:rc<IrPlace>[]=f.places;
for(let _cppLoop73Index:number=0;_cppLoop73Index<_cppLoop73Input.length;_cppLoop73Index=_cppLoop73Index+1){
const x:rc<IrPlace>=_cppLoop73Input[_cppLoop73Index];
_cppLoop73Result.push(x.typeId);continue;
}
const _cppLoop21Input:number[]=[f.returns,f.bodyReturns,...f.parameterTypes,...f.values,..._cppLoop73Result];
for(let _cppLoop21Index:number=0;_cppLoop21Index<_cppLoop21Input.length;_cppLoop21Index=_cppLoop21Index+1){
const id:number=_cppLoop21Input[_cppLoop21Index];
if(!(integerIndex(id)&&id>=0&&id<p.types.length)){_cppLoop21Result=false;break;}continue;
}
if(!_cppLoop21Result)this.fail("Tipo de función/place/valor inexistente",f.source);}
      for(const b of f.blocks) {
        {
let _cppLoop53Result:boolean=true;
const _cppLoop53Input:number[]=b.targets;
for(let _cppLoop53Index:number=0;_cppLoop53Index<_cppLoop53Input.length;_cppLoop53Index=_cppLoop53Index+1){
const t:number=_cppLoop53Input[_cppLoop53Index];
if(!(integerIndex(t)&&t>=0&&t<f.blocks.length)){_cppLoop53Result=false;break;}continue;
}
if(!_cppLoop53Result)this.fail("Destino de bloque inexistente",b.source);}
        for(const i of b.instructions) {
          if(i.op=="binary"&&!["+","-","*","/","%","**","&","|","^","<<",">>","==","!=","<",">","<=",">="].includes(i.text))this.fail("Operador binario inválido",i.source);
          if(i.op=="unary"&&!["+","-","!","~"].includes(i.text))this.fail("Operador unario inválido",i.source);
          if(i.op=="intrinsic"&&!["print","write","printError","writeError"].includes(i.text))this.fail("Intrínseco inválido",i.source);
          {
let _cppLoop44Result:boolean=true;
const _cppLoop44Input:number[]=i.operands;
for(let _cppLoop44Index:number=0;_cppLoop44Index<_cppLoop44Input.length;_cppLoop44Index=_cppLoop44Index+1){
const v:number=_cppLoop44Input[_cppLoop44Index];
if(!(integerIndex(v)&&v>=0&&v<f.values.length)){_cppLoop44Result=false;break;}continue;
}
if(!_cppLoop44Result)this.fail("Operando inexistente",i.source);}
          if(["call","taskCreate","closure"].includes(i.op)&&(i.callee<0||i.callee>=p.functions.length))this.fail("Callee inexistente",i.source);
        }
      }
    }
  }
 validType(id:number):boolean{return integerIndex(id)&&id<this.project.types.length;}
 runtimeArgument(f:constRef<IrFunction>,i:constRef<IrInstruction>,k:number):string{
 const value:string=this.operand(f,i,k);return ["ref","constRef"].includes(this.shape(f.values[i.operands[k]]).kind)?"(*("+value+"))":value;}
 runtimeArguments(f:constRef<IrFunction>,i:constRef<IrInstruction>):string{
 let parts:string[]=[];for(let k:number=0;k<i.operands.length;k=k+1)parts.push(this.runtimeArgument(f,i,k));return parts.join(",");}

runtimeCall(f:constRef<IrFunction>,i:constRef<IrInstruction>):string {
  const c=this.project.runtimeContracts[i.contract];if(c.capability==""||c.effects.length==0)this.fail("Contrato runtime ausente",i.source);
  
  
  
let _cppLoop66Result:string[]=[];
const _cppLoop66Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop66Input.length;k=k+1){
const _:number=_cppLoop66Input[k];
_cppLoop66Result.push(this.runtimeArgument(f,i,k));continue;
}
let  T=this.cppTypeId(i.typeId);
  // #241: ets::bytes::NOMBRE<R>(argumentos), con R el tipo del resultado.
  // #244: w.deref(): el rc si el objeto sigue vivo.
  if(c.name.startsWith("any."))return this.anyCall(f,i,c.name.slice(4,c.name.length));
  if(c.name=="worker.data"){this.headers.add("runtime/lib/worker_threads.hpp");this.backends.libuv=true;return `ets_worker_lib::initialData<${this.cppTypeId(i.typeId)}>()`;}
  if(c.name=="numeric.unsignedShiftRight")return `ets::unsignedShiftRight(${this.runtimeArguments(f,i)})`;
  if(c.name=="AsyncGenerator.step"){this.headers.add("runtime/ets_async_generator.hpp");return `ets::async_generator_next(${this.runtimeArguments(f,i)})`;}
  // #240: g.next(v?) y r.done / r.value.
  if(c.name=="AsyncGenerator.next"){this.headers.add("runtime/ets_async_generator.hpp");return `ets::async_generator_result(${this.runtimeArguments(f,i)})`;}
  if(c.name=="Generator.close"){this.headers.add("runtime/ets_generator.hpp");return `ets::generator_close(${this.runtimeArguments(f,i)})`;}
  if(c.name=="Generator.next"){this.headers.add("runtime/ets_generator.hpp");return `ets::generator_next(${this.runtimeArguments(f,i)})`;}
  if(c.name=="IteratorResult.done"||c.name=="IteratorResult.value")return `(${this.runtimeArguments(f,i)}).${c.name.slice(15,c.name.length)}`;
  if(c.name=="weak.deref")return `([&](){auto alive=(${this.runtimeArguments(f,i)}).lock();return alive?${T}::some(std::move(alive)):${T}::none();}())`;
  if(c.name.startsWith("weakcoll.")){this.headers.add("runtime/ets_weak.hpp");return `ets::weakcoll::${c.name.slice(9,c.name.length)}<${T}>(${this.runtimeArguments(f,i)})`;}
  if(c.name.startsWith("bytes.")){this.headers.add("runtime/ets_bytes.hpp");return `ets::bytes::${c.name.slice(6,c.name.length)}<${T}>(${this.runtimeArguments(f,i)})`;}
  if(c.name.startsWith("builtin.")) {
    const name=c.name.slice(8,c.name.length);
    if(asyncCallee(name)!=""){this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;return `${asyncCallee(name)}(${this.runtimeArguments(f,i)})`;}
    if(["setTimeout","setInterval","cancelTimer"].includes(name)){this.headers.add("runtime/ets_timer.hpp");this.backends.libuv=true;return `ets::${name}(${this.runtimeArguments(f,i)})`;}
    if(["optionalMap","optionalAndThen"].includes(name))return `${name}(${this.operand(f,i,0)},${this.callback(f,i,1)})`;

    if(name=="stopLoop"){this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;return "ets::defaultEventLoop.stop()";}
    if(name=="optionalSome")return `${T}::some(${this.operand(f,i,0)})`;
    if(name=="optionalNone")return `${T}::none()`;
    if(["ok","resultOk","err","resultErr"].includes(name))return `${T}::${["err","resultErr"].includes(name)?"failure":"success"}(${this.operand(f,i,0)})`;
    if(name=="optionalIsPresent")return `(${this.operand(f,i,0)}).isPresent()`;
    if(name=="optionalValueOr")return `(${this.operand(f,i,0)}).valueOr(${this.operand(f,i,1)})`;
    if(name=="String"){this.headers.add("runtime/ets_number.hpp");return `ets::to_text(${this.operand(f,i,0)})`;}
    if(name=="Number"){this.headers.add("runtime/ets_number.hpp");return `ets::to_number(${this.operand(f,i,0)})`;}
    if(name=="Symbol"){this.headers.add("runtime/ets_symbol.hpp");return `ets::symbol_create(${this.runtimeArguments(f,i)})`;}
    if(name=="BigInt"){this.headers.add("runtime/ets_bigint.hpp");return `ets::bigint_from(${this.runtimeArguments(f,i)})`;}
    if(name=="booleanToString")return `std::string(${this.operand(f,i,0)}?"true":"false")`;
    if(name=="optionalOrElse")return `(${this.operand(f,i,0)}).orElse(${this.operand(f,i,1)})`;
    if(name=="console")return "ets_console{}";
    if(name=="resultValueOr")return `(${this.operand(f,i,0)}).valueOr(${this.operand(f,i,1)})`;
    if(name=="resultIsOk")return `(${this.operand(f,i,0)}).isOk()`;
    if(globalCalls(name)) {
      return `${name}(${this.runtimeArguments(f,i)})`;
    }
    if(asyncCalls(name)) {
      this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;
      if(["all","promiseAll","race","promiseRace"].includes(name)) {
        const race=["race","promiseRace"].includes(name);
        if(this.shape(i.typeId).kind=="Promise")return `ets::${race?"task_race":"task_all"}(${this.runtimeArguments(f,i)})`;
        return race?`([&](){auto tasks=${this.operand(f,i,0)};return ets::race(tasks);}())`:`ets::all(${this.runtimeArguments(f,i)})`;
      }
      return `ets::${name}(${this.runtimeArguments(f,i)})`;
    }
    const builtinDot=name.lastIndexOf(".");const builtinBase=name.slice(0,builtinDot);const builtinMethod=name.slice(builtinDot+1,name.length);
    if(builtinBase=="Timer"&&builtinMethod=="valid")return `(${this.operand(f,i,0,false)}).valid()`;
    if(builtinBase=="ChildProcess"&&["stdin","stdout","stderr"].includes(builtinMethod)){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;return `(${this.operand(f,i,0,false)}).${builtinMethod}Stream()`;}
    if(builtinBase=="ProcessReadable"&&builtinMethod=="on"){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;return `(${this.operand(f,i,0,false)}).on(${this.operand(f,i,1)},${this.callback(f,i,2)})`;}
    if(builtinBase=="ProcessWritable"&&(builtinMethod=="write"||builtinMethod=="end")){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;return `(${this.operand(f,i,0,false)}).${builtinMethod}(${builtinMethod=="write"?this.operand(f,i,1):""})`;}
    if(builtinBase=="ChildProcess"&&builtinMethod=="on"){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;const callbackType=this.cppTypeId(f.values[i.operands[2]]);return `(${this.operand(f,i,0,false)}).on(${this.operand(f,i,1)},${callbackType}(${this.callback(f,i,2)}))`;}
    return this.fail(`Capacidad runtime no implementada: ${c.capability}`,i.source);
  }
  const dot=c.name.lastIndexOf(".");const  base=c.name.slice(0,dot);const  method=c.name.slice(dot+1,c.name.length);
    if(base=="ChildProcess"&&["stdin","stdout","stderr"].includes(method)){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;return `(${this.operand(f,i,0,false)}).${method}Stream()`;}
    if(base=="ProcessReadable"&&method=="on"){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;return `(${this.operand(f,i,0,false)}).on(${this.operand(f,i,1)},${this.callback(f,i,2)})`;}
    if(base=="ProcessWritable"&&(method=="write"||method=="end")){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;return `(${this.operand(f,i,0,false)}).${method}(${method=="write"?this.operand(f,i,1):""})`;}
    if(base=="ChildProcess"&&method=="on"){this.headers.add("runtime/ets_child_process.hpp");this.backends.libuv=true;this.processIo=true;const callbackType=this.cppTypeId(f.values[i.operands[2]]);return `(${this.operand(f,i,0,false)}).on(${this.operand(f,i,1)},${callbackType}(${this.callback(f,i,2)}))`;}
  if(base=="Request.property"&&["method","path","rawQuery","body"].includes(method)){this.httpServer();return `(${this.operand(f,i,0,false)})->${method}`;}
  if(base=="Server") {
    this.httpServer();const receiver=this.deref(this.operand(f,i,0,false),f.values[i.operands[0]]);
    if(["get","post","put","patch","delete"].includes(method))return `(${receiver}).${method=="delete"?"del":method}(${this.operand(f,i,1)},[handler=${this.operand(f,i,2)}](const ets::HttpRequest& request,ets::HttpResponse& response)mutable{handler(std::addressof(request),std::addressof(response));})`;
    if(method=="listen"){
let _cppLoop45Result:string[]=[];
const _cppLoop45Input:number[]=i.operands.slice(1,i.operands.length);
for(let k:number=0;k<_cppLoop45Input.length;k=k+1){
const _:number=_cppLoop45Input[k];
_cppLoop45Result.push(this.operand(f,i,k+1));continue;
}
return `(${receiver}).listen(${_cppLoop45Result.join(",")})`;}
  }
  if(base=="Timer"&&method=="valid")return `(${this.operand(f,i,0,false)}).valid()`;
  if(base=="Response"&&["status","header","send","json"].includes(method)){this.httpServer();{
let _cppLoop46Result:string[]=[];
const _cppLoop46Input:number[]=i.operands.slice(1,i.operands.length);
for(let k:number=0;k<_cppLoop46Input.length;k=k+1){
const _:number=_cppLoop46Input[k];
_cppLoop46Result.push(this.operand(f,i,k+1));continue;
}
return `std::addressof((${this.operand(f,i,0,false)})->${method}(${_cppLoop46Result.join(",")}))`;}}
  if(base=="HttpClientResponse"&&["status","body","header"].includes(method)){
let _cppLoop47Result:string[]=[];
const _cppLoop47Input:number[]=i.operands.slice(1,i.operands.length);
for(let k:number=0;k<_cppLoop47Input.length;k=k+1){
const _:number=_cppLoop47Input[k];
_cppLoop47Result.push(this.operand(f,i,k+1));continue;
}
return `(${this.deref(this.operand(f,i,0,false),f.values[i.operands[0]])}).${method=="status"?"status_code":method=="body"?"body_str":method}(${_cppLoop47Result.join(",")})`;}
  if(base=="Console"&&terminalMethods(method)){this.headers.add("runtime/ets_terminal.hpp");return `console.${method}(${this.runtimeArguments(f,i)})`;}
  if(base=="number"&&["toString","toFixed","toPrecision","toExponential"].includes(method)){
    if(method=="toString"&&i.operands.length==1)return `ets::stringify_any(${this.operand(f,i,0)})`;this.headers.add("runtime/lib/numeric.hpp");const x:string=this.operand(f,i,0);const digits:string=i.operands.length>1?this.operand(f,i,1):"0.0";
    if(method=="toPrecision"&&i.operands.length==1)return `ets::stringify_any(${x})`;
    return method=="toString"?`ets_numeric::radixString(${x},${digits})`:method=="toFixed"?`ets_numeric::fixed(${x},${digits})`:method=="toPrecision"?`ets_numeric::precision(${x},${digits})`:`ets_numeric::exponential(${x},${digits},${i.operands.length>1})`;
  }
  if(base=="Promise"&&["then","catch","finally"].includes(method)){
    this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;const R:string=this.cppTypeId(this.shape(i.typeId).arguments[0]);
    if(method=="catch")return `ets::task_catch<${R},${this.errorType<0?"void":this.cppTypeId(this.errorType)}>(${this.runtimeArguments(f,i)})`;
    return `ets::${method=="then"?`task_then<${R}>`:"task_finally"}(${this.runtimeArguments(f,i)})`;
  }
  if(base=="!Promise"){
    // Promise.all/race/any/allSettled/resolve sobre las Task del runtime.
    this.headers.add("runtime/ets_async.hpp");this.backends.libuv=true;
    if(method=="new")return `ets::new_promise<${this.cppTypeId(this.shape(i.typeId).arguments[0])}${this.refs?",ets::SharedError":""}>(${this.operand(f,i,0)})`;
    if(method=="reject")return `ets::task_reject<${this.cppTypeId(this.shape(i.typeId).arguments[0])}${this.refs?",ets::SharedError":""}>(${this.operand(f,i,0)})`;
    if(method=="resolve"&&i.operands.length==0)return "ets::task_resolve()";
    if(method=="resolve")return `ets::task_resolve(${this.operand(f,i,0)})`;
    if(method=="allSettled")return `ets::task_all_settled<${this.cppTypeId(this.shape(this.shape(i.typeId).arguments[0]).arguments[0])}>(${this.operand(f,i,0)})`;
    if(method=="settle")return `ets::task_settle<${this.cppTypeId(this.shape(i.typeId).arguments[0])}>(${this.operand(f,i,0)})`;
    if(method=="any"&&this.throws){
      if(this.errorType>=0){
        const errClasses:number[]=this.classesOf(this.errorType);
        let baseErr:number=errClasses.length>0?errClasses[0]:-1;
        for(const c of errClasses){const cs=this.shape(c);if(cs.names.includes("name")&&cs.names.includes("message")){baseErr=c;break;}}
        if(baseErr>=0)return `ets::task_any(${this.operand(f,i,0)},[](){${this.concreteType(baseErr)} e{};e.ets_fields([&](const char* n,auto& f){using V=std::remove_cvref_t<decltype(f.get())>;if constexpr(std::is_same_v<V,std::string>)f.set(std::string(n)=="name"?std::string("AggregateError"):std::string(n)=="message"?std::string("All promises were rejected"):std::string());else f.set(V{});});return ${this.isRef(this.errorType)?`ets::ir::Ref::make(std::move(e))`:this.convert("e",baseErr,this.errorType)};})`;
      }
      return `ets::task_any(${this.operand(f,i,0)})`;
    }
    if(method=="all"&&this.dynamic&&this.shape(this.shape(i.typeId).arguments[0]).kind=="any"){this.headers.add("runtime/ets_any_async.hpp");return `ets::ir::any_listed(ets::task_all(${this.operand(f,i,0)}))`;}
    return `ets::${method=="all"?"task_all":"task_race"}(${this.operand(f,i,0)})`;
  }
  if(base=="!Object"){
    // Object.keys/values/entries: Map (orden de inserción) o struct (ets_fields).
    this.headers.add("runtime/ets_object.hpp");
    return `ets::object_${method}<${this.cppTypeId(i.typeId)}>(${this.operand(f,i,0)})`;
  }
  if(base=="!Array"){
    // Array.isArray / Array.of / Array.from con el tipo del resultado explícito.
    const R:string=this.cppTypeId(i.typeId);this.headers.add("runtime/ets_collections.hpp");
    if(method=="isArray")return `ets_is_array(${this.operand(f,i,0)})`;
    if(method=="of")return `ets_array_of<${R}>(${this.operandList(f,i,0).slice(1)})`;
    return i.operands.length>1?`ets_array_from<${R}>(${this.operand(f,i,0)},${this.callback(f,i,1)})`:`ets_array_from<${R}>(${this.operand(f,i,0)})`;
  }
  // #221: Symbol.for/keyFor y s.description/s.toString().
  if(base=="bigint"&&method=="toString"){this.headers.add("runtime/ets_bigint.hpp");return `ets::bigint_toString(${this.runtimeArguments(f,i)})`;}
  if((base=="!Symbol"&&["for","keyFor"].includes(method))||(base=="symbol"&&["description","toString"].includes(method))){this.headers.add("runtime/ets_symbol.hpp");return `ets::symbol_${method}(${this.runtimeArguments(f,i)})`;}
  if(objectMethod(base,method)) {
    const object=base=="Console"?"console":base.slice(1,base.length);
    {
let _cppLoop43Result:string[]=[];
const _cppLoop43Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop43Input.length;k=k+1){
const v:number=_cppLoop43Input[k];
_cppLoop43Result.push(this.output(this.operand(f,i,k,false),f.values[v]));continue;
}
return `${object}.${method.startsWith("stringify")?"stringify":method}(${base=="Console"?_cppLoop43Result.join(","):this.runtimeArguments(f,i)})`;}
  }
  if(base=="string"&&stringMethods(method)){
    // match/matchAll/search y las sobrecargas con RegExp de replace/replaceAll/
    // split están en runtime/lib/regexp.hpp: se registra para la cabecera de
    // esta función (#377; antes llegaba porque todo incluía program.hpp).
    if(["match","matchAll","search","replace","replaceAll","split"].includes(method)&&this.usesRegexpLibrary())this.headers.add("runtime/lib/regexp.hpp");
    if(method=="normalize")this.headers.add("runtime/ets_normalize.hpp");
    return `ets::string_${method}(${this.runtimeArguments(f,i)})`;
  }
  if(i.operands.length==0)this.fail(`Capacidad runtime no implementada: ${c.capability}`,i.source);
  const actual=f.values[i.operands[0]];const  input=this.inner(actual);const  shape=this.shape(input);const  receiver=this.deref(this.operand(f,i,0,false),actual);
  if(base=="Result"&&method=="status")return `std::string((${receiver}).isOk()?"fulfilled":"rejected")`;
  if(["Optional","Result"].includes(base)) {
    if(["isPresent","isEmpty","isOk","value","error","valueOr","orElse","take"].includes(method)) {
      const value=this.shape(actual).resource?this.operand(f,i,0):this.operand(f,i,0,false);
      {
let _cppLoop48Result:string[]=[];
const _cppLoop48Input:number[]=i.operands.slice(1,i.operands.length);
for(let k:number=0;k<_cppLoop48Input.length;k=k+1){
const _:number=_cppLoop48Input[k];
_cppLoop48Result.push(this.operand(f,i,k+1));continue;
}
return `(${this.deref(value,actual)}).${method}(${_cppLoop48Result.join(",")})`;}
    }
    if(["map","andThen"].includes(method))return `(${receiver}).${method}(${this.callback(f,i,1)})`;
  }
  if(["Map","Set"].includes(base)) {
    // m.keys() usado como iterador (it.next()).
    if(this.shape(i.typeId).kind=="Generator"){
      this.headers.add("runtime/ets_generator.hpp");const E=this.cppTypeId(this.shape(i.typeId).arguments[0]);
      if(!method.startsWith("first"))return `ets::cursor_of((${receiver}).${method}())`;
      return `ets::first_of<${E}>(${receiver},[](const auto& e)->${E}{return ${base=="Set"?(method=="firstentries"?"{e,e}":"e"):method=="firstkeys"?"e.first":method=="firstvalues"?"e.second":"{e.first,e.second}"};})`;
    }
    if(["set","add","has","clear","size","delete","keys","values","entries"].includes(method)){
let _cppLoop49Result:string[]=[];
const _cppLoop49Input:number[]=i.operands.slice(1,i.operands.length);
for(let k:number=0;k<_cppLoop49Input.length;k=k+1){
const _:number=_cppLoop49Input[k];
_cppLoop49Result.push(this.operand(f,i,k+1));continue;
}
return `(${receiver}).${method=="delete"?"removeKey":method}(${_cppLoop49Result.join(",")})`;}
    // Map<K, V | undefined>: get da un solo V | undefined, falte la clave o el valor.
    if(method=="get"&&this.shape(i.typeId).kind=="Optional"&&i.typeId==shape.arguments[1])return `(${receiver}).get(${this.operand(f,i,1)}).value_or(${T}{})`;
    if(method=="get")return `${T}::of((${receiver}).get(${this.operand(f,i,1)}))`;
    if(method=="forEach")return `(${receiver}).forEach(${this.callback(f,i,1)})`;
  }
  if(base=="array") {
    this.headers.add("runtime/ets_collections.hpp");const E=this.elementType(shape.arguments[0]);
    
    if(method=="push")return i.operands.length==2&&this.inner(f.values[i.operands[1]])!=input?`([&]()->double{ets_push_vec<${E}>(${receiver},${this.operand(f,i,1)});return static_cast<double>((${receiver}).size());}())`:`ets_push_all_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="unshift")return `ets_unshift_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="pop")return `ets_pop_value_vec<${E}>(${receiver})`;
    if(method=="shift")return `ets_shift_vec<${E}>(${receiver})`;
    if(method=="at")return `ets_at_vec(${receiver},${this.operand(f,i,1)})`;
    if(method=="item")return `ets_item_vec(${receiver},${this.operand(f,i,1)})`;
    if(method=="indexOf")return `ets_index_of_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="lastIndexOf")return `ets_last_index_of_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="reverse")return `ets_reverse_vec(${receiver})`;
    if(method=="fill")return `ets_fill_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="toReversed")return `ets_to_reversed_vec(${receiver})`;
    if(method=="setLength")return `ets_set_length(${receiver}${this.operandList(f,i,1)})`;
    if(method=="splice")return `ets_splice_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="toSpliced")return `ets_to_spliced_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="keys")return `ets_keys_vec(${receiver})`;
    if(method=="values")return `${this.cppTypeId(i.typeId)}(${receiver})`;
    if(method=="entries")return `ets_entries_vec<${this.cppTypeId(i.typeId)}>(${receiver})`;
    if(method=="flat"){
      // Un ets_flat_vec por cada nivel que quita el tipo del resultado.
      let text:string=receiver;let from:number=this.inner(f.values[i.operands[0]]);
      if(this.refs)while(this.shape(from).kind=="array"&&this.isShared(this.shape(from).arguments[0])&&this.shape(this.inner(this.shape(from).arguments[0])).kind=="array"&&from!=i.typeId){text=`ets::ir::flat_shared(${text})`;from=this.inner(this.shape(from).arguments[0]);}
      while(this.shape(from).kind=="array"&&this.shape(this.shape(from).arguments[0]).kind=="array"&&from!=i.typeId){text=`ets_flat_vec(${text})`;from=this.shape(from).arguments[0];}
      return text;
    }
    if(method=="with")return `ets_with_vec<${E}>(${receiver}${this.operandList(f,i,1)})`;
    if(method=="toSorted")return i.operands.length==1?`ets_to_sorted_vec(${receiver})`:`ets_to_sorted_vec(${receiver},${this.callback(f,i,1)})`;
    if(method=="findIndex")return `ets_find_index_vec(${receiver},${this.callback(f,i,1)})`;
    if(method=="findLast")return `ets_find_last_vec(${receiver},${this.callback(f,i,1)})`;
    if(method=="findLastIndex")return `ets_find_last_index_vec(${receiver},${this.callback(f,i,1)})`;
    if(method=="reduce"||method=="reduceRight"){
      // reduce(callback, inicial?): el callback es el operando 1 y el inicial, si está, el 2.
      const right:string=method=="reduceRight"?"_right":"";
      return i.operands.length>2?`ets_reduce${right}(${this.operand(f,i,2)},${receiver},${this.callback(f,i,1)})`:`ets_reduce${right}_first(${receiver},${this.callback(f,i,1)})`;
    }
    if(method=="delete")return `(${receiver}).erase((${receiver}).begin()+static_cast<std::ptrdiff_t>(${this.operand(f,i,1)}))`;
    if(method=="map")return `ets_map_vec<${E},${this.elementType(this.shape(i.typeId).arguments[0])}>(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="flatMap"&&this.refs)return `ets_flat_map_vec<${E},${this.elementType(this.shape(i.typeId).arguments[0])}>(${receiver},ets::ir::Unshared{${this.callback(f,i,i.operands.length-1)}})`;
    if(method=="flatMap")return `ets_flat_map_vec<${E},${this.elementType(this.shape(i.typeId).arguments[0])}>(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="filter")return `ets_filter_vec<${E}>(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="forEach")return `ets_for_each_vec(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="some")return `ets_some_vec(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="every")return `ets_every_vec(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="find")return `ets_find_vec(${receiver},${this.callback(f,i,i.operands.length-1)})`;
    if(method=="slice")return `ets_slice_vec(${receiver},${this.operand(f,i,1)},${i.operands.length>2?this.operand(f,i,2):`static_cast<int>((${receiver}).size())`})`;
    if(method=="includes")return i.operands.length>2?`ets_includes_from_vec<${E}>(${receiver},${this.operand(f,i,1)},${this.operand(f,i,2)})`:(this.inlined[i.operands[0]]!=""?`(${this.inlined[i.operands[0]]})(${this.operand(f,i,1)})`:`ets_includes_vec(${receiver},${this.operand(f,i,1)})`);
    if(method=="join")return i.operands.length>1?`ets_join_vec(${receiver},${this.operand(f,i,1)})`:`ets_join_vec(${receiver})`;
    if(method=="concat"){
let _cppLoop38Result:string[]=[];
const _cppLoop38Input:number[]=i.operands;
for(let k:number=0;k<_cppLoop38Input.length;k=k+1){
const _:number=_cppLoop38Input[k];
_cppLoop38Result.push(this.deref(this.operand(f,i,k),f.values[i.operands[k]]));continue;
}
return `ets_concat_vec<${E}>({${_cppLoop38Result.join(",")}})`;}
    if(method=="sort"&&i.typeId>=0&&this.project.types[i.typeId]=="void"&&i.operands.length==1)return `ets_sort_default(${receiver})`;
    if(method=="sort")return i.operands.length==1?`([&](){ets_sort_default(${receiver});return ${this.shape(i.typeId).resource?`std::move(${receiver})`:receiver};}())`:`ets_sort_vec(${receiver},${this.callback(f,i,i.operands.length-1)})`;
  }
  return this.fail(`Capacidad runtime no implementada: ${c.capability}`,i.source);
}

  // #dlexport: tipos que cruzan la frontera de una librería dinámica (ABI "ets-dl-1", texto).
  dlElement(t:string):boolean{return ["string","boolean","number","f64","f32","i8","i16","i32","i64","u8","u16","u32","u64"].includes(t);}
  // Un escalar o una lista de escalares (T[]): la lista viaja como texto con longitud delante de cada elemento.
  dlScalar(id:number):boolean{const t:string=this.project.types[id];return this.dlElement(t)||(t.endsWith("[]")&&this.dlElement(t.substring(0,t.length-2)));}
  dlReturn(id:number):boolean{const t:string=this.project.types[id];if(t=="void"||this.dlScalar(id))return true;if(!t.startsWith("Result<")||!t.endsWith(",string>"))return false;const inner:string=t.substring(7,t.length-8);return inner=="void"||this.dlElement(inner)||(inner.endsWith("[]")&&this.dlElement(inner.substring(0,inner.length-2)));}
  // Una función C por cada @dlexport: int nombre(int argc,const char* const* argv,char** result,char** error).
  // 0 = bien (result: texto reservado con malloc), 1 = error (error: texto). Se libera con ets_dl_free.
  validDlExport(name:string):boolean{
    if(name==""||name=="main"||name.startsWith("ets_"))return false;
    const c0:number=name.charCodeAt(0);
    if(!((c0>=65&&c0<=90)||(c0>=97&&c0<=122)||c0==95))return false;
    for(let i:number=1;i<name.length;i=i+1){const c:number=name.charCodeAt(i);if(!((c>=65&&c<=90)||(c>=97&&c<=122)||(c>=48&&c<=57)||c==95))return false;}
    if(["alignas","alignof","and","asm","auto","bool","break","case","catch","char","class","const","constexpr","continue","default","delete","do","double","else","enum","extern","false","float","for","friend","goto","if","inline","int","long","mutable","namespace","new","noexcept","nullptr","operator","or","private","protected","public","register","return","short","signed","sizeof","static","struct","switch","template","this","throw","true","try","typedef","typeid","typename","union","unsigned","using","virtual","void","volatile","while"].includes(name))return false;
    return true;
  }
  dlWrappers():string{
    let out:string="";let table:string="";
    for(let i:number=0;i<this.dlExports.length;i=i+1){
      const k:number=this.dlExports[i];const f:rc<IrFunction>=this.project.functions[k];const name:string=this.dlNames[i];
      const n:number=f.parameterTypes.length;let body:string="";let args:string="";let sig:string="";
      for(let p:number=0;p<n;p=p+1){
        const t:string=this.cppTypeId(f.parameterTypes[p]);
        body=body+`${t} a${p}{};if(!ets_dl_arg(argv[${p}],a${p}))return ets_dl_fail(error,${quoteCpp(name+": argumento "+numberToString(p)+" no valido")});`;
        args=args+(p>0?",":"")+`std::move(a${p})`;sig=sig+(p>0?",":"")+this.project.types[f.parameterTypes[p]];
      }
      const call:string=`${this.functionName(k)}(${args})`;
      const head:string=`if(argc!=${n})return ets_dl_fail(error,${quoteCpp(name+": se esperaban "+numberToString(n)+" argumentos")});`;
      const tail:string=this.project.types[f.returns]=="void"?`${call};return ets_dl_finish(std::string(),result,error);`:`return ets_dl_finish(${call},result,error);`;
      out=out+`extern "C" __attribute__((visibility("default"))) int ${name}(int argc,const char* const* argv,char** result,char** error){${head}${body}${tail}}\n`;
      table=table+(i>0?"\n":"")+`${name}(${sig}):${this.project.types[f.returns]}`;
    }
    out=out+`extern "C" __attribute__((visibility("default"))) void ets_dl_free(char* p){std::free(p);}\n`;
    out=out+`extern "C" __attribute__((visibility("default"))) const char* ets_dl_exports(void){return ${quoteCpp(table)};}\n`;
    return out;
  }
 validateAnnotations():void {
  this.cppGenerators=[];this.dlExports=[];this.dlNames=[];
  for(const a of this.project.annotations){
   if(["cpp_name","cpp_type","cpp_header","cpp_link","cpp_include"].includes(a.name))this.fail("ABI externo no implementado: @"+a.name,a.source);
   // #215: @link("m") enlaza -lm; @link("-framework Cocoa") pasa el flag tal cual. Como @include,
   // solo cuenta si el módulo entra en el programa (su anotación llega al IR).
   if(a.name=="link"){if(a.arguments.length!=1)this.fail("@link requiere un único argumento",a.source);for(const arg of linkArguments(a.arguments[0])){if(arg=="")this.fail("@link: librería inválida",a.source);if(!this.links.includes(arg))this.links.push(arg);}}
   if(a.name=="include"){if(a.arguments.length!=1||!validHeader(a.arguments[0]))this.fail("@include: ruta inválida",a.source);this.headers.add(a.arguments[0]);}
   if(a.name=="dlexport"){
    if(a.arguments.length!=1)this.fail("@dlexport requiere un único nombre de símbolo",a.source);
    if(!this.validDlExport(a.arguments[0]))this.fail("@dlexport: nombre de símbolo inválido "+a.arguments[0],a.source);
    let found:boolean=false;
    for(let k:number=0;k<this.project.functions.length;k=k+1){
     const f:rc<IrFunction>=this.project.functions[k];
     if(f.source.file!=a.target.file||f.source.start!=a.target.start||f.source.moduleId!=a.target.moduleId||f.source.node!=a.target.node)continue;
     found=true;
     if(this.dlExports.includes(k))continue;
     if(this.dlNames.includes(a.arguments[0]))this.fail("@dlexport: símbolo duplicado "+a.arguments[0],a.source);
     if(f.asynchronous||f.captureTypes.length!=0)this.fail("@dlexport requiere una función síncrona y sin capturas",a.source);
     for(const p of f.parameterTypes)if(!this.dlScalar(p))this.fail("@dlexport: los parámetros solo pueden ser string, number, boolean o listas de ellos (T[])",a.source);
     if(!this.dlReturn(f.returns))this.fail("@dlexport: el resultado solo puede ser void, string, number, boolean, listas de ellos (T[]) o un Result de ellos",a.source);
     this.dlExports.push(k);this.dlNames.push(a.arguments[0]);
    }
    if(!found)this.fail("@dlexport: no se encuentra la función",a.source);
    if(this.shared)this.headers.add("runtime/ets_dl_export.hpp");
    continue;
   }
   if(a.name!="cppgen")continue;
   if(a.arguments.length!=0)this.fail("@cppgen: anotación no admite argumentos",a.source);
   let matched:boolean=false;
   for(let k:number=0;k<this.project.functions.length;k=k+1){
    const f:rc<IrFunction>=this.project.functions[k];
    if(f.source.file!=a.target.file||f.source.start!=a.target.start||f.source.moduleId!=a.target.moduleId||f.source.node!=a.target.node)continue;
    matched=true;if(this.cppGenerators.includes(k))this.fail("@cppgen duplicado",a.source);this.cppGenerators.push(k);
    if(f.asynchronous||f.captureTypes.length!=0||f.parameterTypes.length!=1||this.project.types[f.parameterTypes[0]]!="string"||this.project.types[f.returns]!="string"||f.blocks.length!=1)this.fail("@cppgen requiere identidad (code:string):string",a.source);
    const b=f.blocks[0];if(b.terminator!="return"||b.instructions.length!=1)this.fail("@cppgen: cuerpo de identidad requerido",a.source);
    const i=b.instructions[0];
    {
let _cppLoop70Result:rc<IrPlace>[]=[];
const _cppLoop70Input:rc<IrPlace>[]=f.places;
for(let _cppLoop70Index:number=0;_cppLoop70Index<_cppLoop70Input.length;_cppLoop70Index=_cppLoop70Index+1){
const p:rc<IrPlace>=_cppLoop70Input[_cppLoop70Index];
if(p.parameter){_cppLoop70Result.push(p);continue;}
}
if((i.op!="load"&&i.op!="move")||i.result!=b.value||i.result<0||i.result>=f.values.length||f.values[i.result]!=f.returns||i.typeId!=f.returns||i.place<0||i.place>=f.places.length||!f.places[i.place].parameter||f.places[i.place].typeId!=f.returns||_cppLoop70Result.length!=1)this.fail("@cppgen: cuerpo de identidad requerido",a.source);}
   }
   if(!matched)this.fail("@cppgen: destino inexistente",a.source);
  }
 }
 cppEscape(f:constRef<IrFunction>,i:constRef<IrInstruction>):string{
  if(!this.cppGenerators.includes(i.callee))return this.fail("Capacidad @cppgen sin anotación",i.source);
  if(f.asynchronous||i.result!=-1||i.typeId<0||this.project.types[i.typeId]!="void"||i.operands.length!=1)return this.fail("@cppgen requiere sentencia síncrona literal",i.source);
  const code=this.findDefinition(f,i.operands[0]);
  if(code.op!="constant"||code.typeId<0||this.project.types[code.typeId]!="string")return this.fail("@cppgen requiere literal string",i.source);
  for(let at:number=0;at<code.text.length;at=at+1)if(code.text.charCodeAt(at)==0)return this.fail("@cppgen: NUL no admitido",i.source);
  let names:string[]=[];for(const p of f.places)if(p.parameter){
   if(!validCppSymbol(p.name)||p.name.includes("::")||names.includes(p.name))return this.fail("@cppgen: parámetro inválido",i.source);names.push(p.name);
  }
  let prefix:string="ir_cpp_arg";let collision:boolean=true;
  while(collision){collision=false;for(let k:number=0;k<f.places.length;k=k+1)if(names.includes(prefix+numberToString(k)))collision=true;if(collision)prefix+="_";}
  let bridges:string="";let aliases:string="";
  for(let k:number=0;k<f.places.length;k=k+1)if(f.places[k].parameter){
   bridges+="auto& "+prefix+numberToString(k)+"="+this.place(f,k)+".get();\n";
   aliases+="auto& "+f.places[k].name+"="+prefix+numberToString(k)+";\n";
  }
  return "{\n"+bridges+"{\n"+aliases+code.text+"\n}\n}";
 }
  // Tipos alcanzables desde un conjunto de tipos (campos, argumentos, variantes).
  reachType(id:number,seen:ref<Set<number>>):void{
    if(id<0||id>=this.project.typeDefinitions.length||seen.has(id))return;seen.add(id);
    const s=this.shape(id);for(const t of s.fields)this.reachType(t,seen);for(const t of s.arguments)this.reachType(t,seen);for(const t of s.variants)this.reachType(t,seen);for(const t of s.methodTypes)this.reachType(t,seen);
    if(s.discriminatorType>=0)this.reachType(s.discriminatorType,seen);
  }
  signatureTypes(k:number,seen:ref<Set<number>>):void{
    for(const t of this.project.functions[k].parameterTypes)this.reachType(t,seen);for(const t of this.project.functions[k].captureTypes)this.reachType(t,seen);
    this.reachType(this.project.functions[k].returns,seen);this.reachType(this.project.functions[k].bodyReturns,seen);this.reachType(this.project.functions[k].receiverType,seen);
  }
  // Cabecera de una librería: lo que necesitan sus funciones y nada más del
  // proyecto (salvo tipos que sus funciones usan, p. ej. implementaciones de
  // una interfaz; entonces su texto cambia y la caché lo nota).
  // ¿El programa carga estatic:regexp? (su @include trae las sobrecargas con RegExp).
  usesRegexpLibrary():boolean{for(const a of this.project.annotations)if(a.name=="include"&&a.arguments.length==1&&a.arguments[0]=="runtime/lib/regexp.hpp")return true;return false;}
  libraryHeader(libraryRoot:string,lead:string[],forwards:string[],printable:number[],printerPrototypes:string[],printers:string[],declarations:string):string{
    let seen:Set<number> = new Set<number>();let callees:number[]=[];let own:number[]=[];let globalsUsed:number[]=[];let used:string[]=[];
    for(let k:number=0;k<this.project.functions.length;k=k+1){
      if(!inLibrary(this.project.functions[k].source.file,libraryRoot))continue;
      own.push(k);this.signatureTypes(k,seen);
      for(const t of this.project.functions[k].values)this.reachType(t,seen);
      for(const place of this.project.functions[k].places){this.reachType(place.typeId,seen);if(place.global>=0&&!globalsUsed.includes(place.global))globalsUsed.push(place.global);}
      for(const block of this.project.functions[k].blocks)for(const i of block.instructions){
        this.reachType(i.typeId,seen);
        if(i.callee>=0&&!callees.includes(i.callee))callees.push(i.callee);
        if(i.op=="interfaceCall"&&i.operands.length>0){const receiver:number=this.inner(this.project.functions[k].values[i.operands[0]]);for(const concrete of this.shape(receiver).variants){const d=this.dispatch(receiver,concrete,i.text,i.signature);if(d.callee>=0&&!callees.includes(d.callee))callees.push(d.callee);}}
      }
      if(k<this.functionHeaders.length)for(const h of this.functionHeaders[k])if(!used.includes(h))used.push(h);
    }
    for(const c of callees)this.signatureTypes(c,seen);
    for(const g of globalsUsed)this.reachType(this.project.globals[g].typeId,seen);
    // Prototipos (generarlos registra las cabeceras de sus tipos).
    const mark:number=this.headers.log.length;let prototypes:string[]=[];
    // Copia local de la función: pasar this.project.functions[k] a un método que
    // modifica `this` da IR_INVALID (#195).
    for(const k of own){const fn:rc<IrFunction>=this.project.functions[k];const text:string=this.signature(fn,k);prototypes.push(text+";");}
    for(const k of callees)if(!own.includes(k)){const fn:rc<IrFunction>=this.project.functions[k];const text:string=this.signature(fn,k);prototypes.push(text+";");}
    let externs:string[]=[];for(const g of globalsUsed)externs.push(`extern ${this.threadLocal()}ets::ir::Slot<${this.cppTypeId(this.project.globals[g].typeId)}> ${this.globalName(g)};`);
    for(let k:number=mark;k<this.headers.log.length;k=k+1)if(!used.includes(this.headers.log[k]))used.push(this.headers.log[k]);
    let typeNames:string[]=[];let typeTexts:string[]=[];
    for(let k:number=0;k<this.layoutIds.length;k=k+1)if(seen.has(this.layoutIds[k]<-1?-this.layoutIds[k]-2:this.layoutIds[k])){for(const h of this.layoutHeaders[k])if(!used.includes(h))used.push(h);typeNames.push(this.layoutName(this.layoutIds[k]));typeTexts.push(this.layoutOutput[k]);}
    let types:string[]=[];for(const k of canonicalTypeOrder(typeNames,typeTexts))types.push(typeGuard(typeNames[k],typeTexts[k]));
    for(const a of this.project.annotations)if(["include","cpp_include"].includes(a.name)&&inLibrary(a.source.file,libraryRoot)&&a.arguments.length==1&&!used.includes(a.arguments[0]))used.push(a.arguments[0]);
    let includes:string[]=["#include \"runtime/ets_runtime.hpp\"","#include \"runtime/ets_ir.hpp\""];let rest:string[]=[];
    for(const h of used)if(h!="runtime/ets_runtime.hpp"&&h!="runtime/ets_ir.hpp"&&!rest.includes(h))rest.push(h);rest.sort();
    for(const h of rest)includes.push(`#include ${quoteCpp(h)}`);
    let forward:string[]=[];let printerDecls:string[]=[];let printerDefs:string[]=[];
    for(let k:number=0;k<this.project.typeDefinitions.length;k=k+1)if(seen.has(k)&&(this.record(k)||sumKinds.includes(this.shape(k).kind))){forward.push(`struct ${this.typeName(k)};`);if(this.widened(k))forward.push(`struct ${this.typeName(k)}_Own;`);}
    for(let k:number=0;k<printable.length;k=k+1)if(seen.has(printable[k])){printerDecls.push(printerPrototypes[k]);printerDefs.push(printers[k]);}
    // Orden canónico (#377): la cabecera de una librería no debe depender del
    // orden global de tipos y funciones del programa que la importa, para que
    // su objeto (precompilado al instalar) sirva a cualquier proyecto.
    forward.sort();printerDecls.sort();printerDefs.sort();externs.sort();prototypes.sort();
    return ["#pragma once",...lead,...includes,...forward,...printerDecls,...types,...printerDefs,...externs,...prototypes,""].join("\n");
  }
  // Con workers (#445) cada hilo tiene sus propias variables de módulo.
  threadLocal():string{return this.project.workers.length>0?"thread_local ":"";}
  threadCalls(order:number[]):string{let calls:string[]=[];for(const id of order)calls.push(this.project.functions[id].asynchronous?`if(!ets_worker_lib::await(${this.functionName(id)}()))return;`:`${this.functionName(id)}();`);return calls.join("");}
  // Los módulos de cada worker, por su número en new Worker("estatic:worker:N").
  workerProgram():string{
    let cases:string[]=[];for(let w:number=0;w<this.project.workers.length;w=w+1)cases.push(`case ${w}:${this.threadCalls(this.project.workers[w].initializationOrder)}break;`);
    let ends:string[]=[];for(let w:number=0;w<this.project.workers.length;w=w+1)ends.push(`case ${w}:${this.threadCalls(this.project.workers[w].finalizationOrder)}break;`);
    return `static void ets_worker_program(int worker){switch(worker){${cases.join("")}}}\nstatic void ets_worker_finish(int worker){switch(worker){${ends.join("")}}}\n`;
  }
  generate():IrCppResult {
    // Los tipos dependen de todo el programa: una sola cabecera.
    if(this.refs){this.libraryRoots=[];this.headers.add("runtime/ets_ref.hpp");}
    this.validateAnnotations();
    this.validateBoundary();
    for(const f of this.project.functions)for(const b of f.blocks)for(const i of b.instructions)if((i.op=="call"||i.op=="closure")&&this.cppGenerators.includes(i.callee))this.fail("@cppgen requiere llamada directa como sentencia",i.source);
    for(const annotation of this.project.annotations)if(["cpp_name","cpp_type","cpp_header","cpp_link"].includes(annotation.name))this.fail(`ABI externo no implementado: @${annotation.name}`,annotation.source);
    if(!this.project.success||this.project.diagnostics.length!=0)this.fail("Se requiere ets-ir-2 verificado con success:true");
    if(this.project.types.length!=this.project.typeDefinitions.length)this.fail("Tablas de tipos incompletas");
    for(const f of this.project.functions){
let _cppLoop74Result:number[]=[];
const _cppLoop74Input:rc<IrPlace>[]=f.places;
for(let _cppLoop74Index:number=0;_cppLoop74Index<_cppLoop74Input.length;_cppLoop74Index=_cppLoop74Index+1){
const p:rc<IrPlace>=_cppLoop74Input[_cppLoop74Index];
_cppLoop74Result.push(p.typeId);continue;
}
for(const t of [...f.values,...f.parameterTypes,..._cppLoop74Result])if(this.shape(t).kind=="parameter")this.fail("Parámetro genérico sin especializar en código ejecutable",f.source);}
    for(const f of this.project.functions)for(const b of f.blocks)for(const i of b.instructions)if(irOperationIndex(i.op)<0)this.fail(`Capacidad C++ no soportada: ${i.op}`,i.source);
    for(const a of this.project.annotations)if(["include","cpp_include"].includes(a.name)) {
      const h=a.arguments[0];
      if(a.arguments.length!=1||h==""||h.startsWith("/")||h.includes("..")||!validHeader(h))this.fail("Invalid @include header",a.source);
      this.headers.add(h);
    }
    const declarations=this.declarations();
let _cppLoop39Result:string[]=[];
const _cppLoop39Input:rc<IrFunction>[]=this.project.functions;
for(let k:number=0;k<_cppLoop39Input.length;k=k+1){
const f:rc<IrFunction>=_cppLoop39Input[k];
_cppLoop39Result.push(this.signature(f,k)+";");continue;
}
const prototypes=_cppLoop39Result;
let _cppLoop41Result:string[]=[];
const _cppLoop41Input:rc<IrFunction>[]=this.project.functions;
for(let k:number=0;k<_cppLoop41Input.length;k=k+1){
const f:rc<IrFunction>=_cppLoop41Input[k];
const bodyMark:number=this.headers.log.length;_cppLoop41Result.push(this.functionBody(f,k));const bodyHeaders:string[]=this.headers.log.slice(bodyMark,this.headers.log.length);this.functionHeaders.push(bodyHeaders);continue;
}
const bodies=_cppLoop41Result;
    
let _cppLoop26Result:string[]=[];
const _cppLoop26Input:rc<IrPlace>[]=this.project.globals;
for(let k:number=0;k<_cppLoop26Input.length;k=k+1){
const p:rc<IrPlace>=_cppLoop26Input[k];
_cppLoop26Result.push(`${this.threadLocal()}ets::ir::Slot<${this.cppTypeId(p.typeId)}> ${this.globalName(k)};`);continue;
}
const globals=_cppLoop26Result;
    
    
let _cppLoop20Result:boolean=false;
const _cppLoop20Input:IrRuntimeContract[]=this.project.runtimeContracts;
for(let _cppLoop20Index:number=0;_cppLoop20Index<_cppLoop20Input.length;_cppLoop20Index=_cppLoop20Index+1){
const c:IrRuntimeContract=_cppLoop20Input[_cppLoop20Index];
if(c.name=="builtin.setInterval"||c.name=="builtin.setTimeout"){_cppLoop20Result=true;break;}continue;
}

let _cppLoop71Result:string[]=[];
const _cppLoop71Input:number[]=this.project.initializationOrder;
for(let _cppLoop71Index:number=0;_cppLoop71Index<_cppLoop71Input.length;_cppLoop71Index=_cppLoop71Index+1){
const id:number=_cppLoop71Input[_cppLoop71Index];
_cppLoop71Result.push(this.project.functions[id].asynchronous?`ets::syncWait(${this.functionName(id)}());`:`${this.functionName(id)}();`);continue;
}

let _cppLoop72Result:string[]=[];
const _cppLoop72Input:number[]=this.project.finalizationOrder;
for(let _cppLoop72Index:number=0;_cppLoop72Index<_cppLoop72Input.length;_cppLoop72Index=_cppLoop72Index+1){
const id:number=_cppLoop72Input[_cppLoop72Index];
_cppLoop72Result.push(this.project.functions[id].asynchronous?`ets::syncWait(${this.functionName(id)}());`:`${this.functionName(id)}();`);continue;
}
// #430: el cuerpo corre con ets_run_main, en un hilo con pila grande.
if(this.shared&&this.dlExports.length==0)this.fail("--shared necesita al menos una función con @dlexport");
if(this.shared&&this.project.workers.length>0)this.fail("--shared no admite new Worker");
if(this.project.workers.length>0)this.backends.libuv=true;
const workers:boolean=this.project.workers.length>0;
// Un programa que usa null lo distingue de undefined al escribirlo y compararlo.
const main=(this.project.nulls?"static const bool ets_null_mode=(ets::null_aware=true);\n":"")+(this.shared?`__attribute__((constructor)) static void ets_dl_load(){${_cppLoop71Result.join("")}}\n__attribute__((destructor)) static void ets_dl_unload(){${_cppLoop72Result.join("")}}\n${this.dlWrappers()}`:`${workers?this.workerProgram():""}static int ets_program(){${workers?"ets_worker_lib::program=&ets_worker_program;ets_worker_lib::finalize=&ets_worker_finish;":""}${_cppLoop71Result.join("")}${workers?"ets::workers::runUntilIdle();":`${this.backends.libuv?"ets::defaultEventLoop.drainDetached();":""}${_cppLoop20Result?"ets::defaultEventLoop.runTimers();":""}`}${_cppLoop72Result.join("")}${this.processIo?"ets::runProcessIo();":""}${workers?"ets_worker_lib::finish();":""}return 0;}\n${this.uncaught()}int main(int argc,char** argv){ets_argc=argc;ets_argv=argv;${this.throws?"std::set_terminate(ets_uncaught);":""}return ets_run_main(ets_program);}`);
    
let _cppLoop18Result:string[]=[];
const _cppLoop18Input:rc<IrType>[]=this.project.typeDefinitions;
for(let k:number=0;k<_cppLoop18Input.length;k=k+1){
const s:rc<IrType>=_cppLoop18Input[k];
{const _cppLoop18Part:string[]=this.record(k)||sumKinds.includes(s.kind)?[`struct ${this.typeName(k)};${this.widened(k)?`struct ${this.typeName(k)}_Own;`:""}`]:[];for(const _cppLoop18Item of _cppLoop18Part)_cppLoop18Result.push(_cppLoop18Item);continue;}
}
const forwards=_cppLoop18Result;
    
let _cppLoop22Result:number[]=[];
const _cppLoop22Input:rc<IrType>[]=this.project.typeDefinitions;
for(let k:number=0;k<_cppLoop22Input.length;k=k+1){
const s:rc<IrType>=_cppLoop22Input[k];
{const _cppLoop22Part:number[]=s.kind=="variant"||sumKinds.includes(s.kind)?[k]:[];for(const _cppLoop22Item of _cppLoop22Part)_cppLoop22Result.push(_cppLoop22Item);continue;}
}
const printable=_cppLoop22Result;
    
let _cppLoop27Result:string[]=[];
const _cppLoop27Input:number[]=printable;
for(let _cppLoop27Index:number=0;_cppLoop27Index<_cppLoop27Input.length;_cppLoop27Index=_cppLoop27Index+1){
const k:number=_cppLoop27Input[_cppLoop27Index];
_cppLoop27Result.push(`inline std::ostream& operator<<(std::ostream& out,const ${this.typeName(k)}& value);`);continue;
}
const printerPrototypes=_cppLoop27Result;
    
let _cppLoop9Result:string[]=[];
const _cppLoop9Input:number[]=printable;
for(let _cppLoop9Index:number=0;_cppLoop9Index<_cppLoop9Input.length;_cppLoop9Index=_cppLoop9Index+1){
const k:number=_cppLoop9Input[_cppLoop9Index];
_cppLoop9Result.push(`#ifndef ETS_PRINT_${this.typeName(k)}\n#define ETS_PRINT_${this.typeName(k)}\ninline std::ostream& operator<<(std::ostream& out,const ${this.typeName(k)}& value){${this.shape(k).kind=="variant"?`return out<<${quoteCpp(this.shape(k).tag)};`:`std::visit([&](const auto& x){if constexpr(requires{out<<x;}||ets::inspect_custom<std::remove_cvref_t<decltype(x)>>::value)ets::display(out,x);else std::abort();},value.data);return out;`}}\n#endif`);continue;
}
const anyTables:string[]=this.dynamic?this.anyTables():[];
const printers=_cppLoop9Result;for(const accessor of this.accessors)printers.push(accessor);for(const declared of this.anyDeclared)printers.push(declared);
    
let _cppLoop14Result:string[]=[];

let _cppLoop55Result:string[]=[];
const _cppLoop55Input:string[]=this.headers.values;
for(let _cppLoop55Index:number=0;_cppLoop55Index<_cppLoop55Input.length;_cppLoop55Index=_cppLoop55Index+1){
const h:string=_cppLoop55Input[_cppLoop55Index];
if(h!="runtime/ets_runtime.hpp"){_cppLoop55Result.push(h);continue;}
}
const _cppLoop14Input:string[]=["runtime/ets_runtime.hpp",..._cppLoop55Result.sort()];
for(let _cppLoop14Index:number=0;_cppLoop14Index<_cppLoop14Input.length;_cppLoop14Index=_cppLoop14Index+1){
const h:string=_cppLoop14Input[_cppLoop14Index];
_cppLoop14Result.push(`#include ${quoteCpp(h)}`);continue;
}
const includes=_cppLoop14Result;
    
let _cppLoop50Result:string[]=[];
const _cppLoop50Input:IrRuntimeContract[]=this.project.runtimeContracts;
for(let _cppLoop50Index:number=0;_cppLoop50Index<_cppLoop50Input.length;_cppLoop50Index=_cppLoop50Index+1){
const c:IrRuntimeContract=_cppLoop50Input[_cppLoop50Index];
_cppLoop50Result.push(c.capability);continue;
}
let capabilities:string[]=uniqueStrings(_cppLoop50Result);if(this.throws)capabilities.push("exceptions");capabilities.sort();
    const lead:string[]=[...(this.refs&&(workers||this.headers.values.includes("runtime/ets_http_httplib.hpp")||this.headers.values.includes("runtime/ets_http_drogon.hpp"))?["#define ETS_ATOMIC_REFS"]:[]),...(this.dynamic?["#define ETS_DYNAMIC"+(this.refs?"":"\n#define ETS_PLAIN_OBJECTS")]:[]),"// Generated from verified ets-ir-2. No source AST is used.","#include <array>\n#include <tuple>\n#include <functional>\n#include <iterator>\n#include <variant>"];
    const translationUnit:string[]=[...lead,...includes,...forwards,...printerPrototypes,declarations,...printers,...globals,...prototypes,...bodies,...anyTables,main,""];
    let result=new IrCppResult(translationUnit.join("\n"),this.headers.values.sort(),this.backends,capabilities);result.links=this.links;
    // Modo por módulo (#178): la cabecera común solo cambia si cambian tipos,
    // firmas o globales; un cambio de cuerpo solo cambia la unidad de su módulo.
    let externs:string[]=[];for(const g of globals)externs.push("extern "+g);
    result.header=["#pragma once",...lead,...includes,...forwards,...printerPrototypes,declarations,...printers,...externs,...prototypes,""].join("\n");
    let modules:string[]=[];let grouped:string[][]=[];
    for(let k:number=0;k<this.project.functions.length;k=k+1){
      const file:string=this.project.functions[k].source.file;let at:number=-1;for(let m:number=0;m<modules.length;m=m+1)if(modules[m]==file){at=m;break;}
      if(at<0){modules.push(file);let empty:string[]=[];grouped.push(empty);at=modules.length-1;}
      grouped[at].push(bodies[k]);
    }
    // Paso 3b (#192): cabecera propia por librería.
    let libraryHeaders:string[]=[];
    for(let r:number=0;r<this.libraryRoots.length;r=r+1){
      const libraryRoot:string=this.libraryRoots[r];let inside:boolean=false;
      for(const file of modules)if(inLibrary(file,libraryRoot))inside=true;
      if(!inside){libraryHeaders.push("");continue;}
      const headerName:string=libraryHeaderName(libraryRoot);libraryHeaders.push(headerName);
      const text:string=this.libraryHeader(libraryRoot,lead,forwards,printable,printerPrototypes,printers,declarations);
      result.libraries.push(new IrCppLibrary(headerName,libraryRoot,text));
    }
    let names:string[]=["__main"];
    for(let m:number=0;m<modules.length;m=m+1){
      let name:string=unitName(modules[m]);if(names.includes(name)){let n:number=2;while(names.includes(name+"-"+numberToString(n)))n=n+1;name=name+"-"+numberToString(n);}names.push(name);
      let header:string="program.hpp";for(let r:number=0;r<this.libraryRoots.length;r=r+1)if(libraryHeaders[r]!=""&&inLibrary(modules[m],this.libraryRoots[r]))header=libraryHeaders[r];
      result.units.push(new IrCppUnit(name+".cpp",modules[m],["// Generated from verified ets-ir-2 (unidad por módulo).","#include \""+header+"\"",...grouped[m],""].join("\n"),header));
    }
    result.units.push(new IrCppUnit("__main.cpp","",["// Generated from verified ets-ir-2 (globales y main).","#include \"program.hpp\"",...globals,...anyTables,main,""].join("\n")));
    return result;
  }
}
// Una "librería" (#192) es una carpeta o, para las de estatic: (#377), un
// único módulo: así cada una tiene su propia cabecera y su objeto no depende
// de qué otras librerías importe el programa.
// Orden topológico canónico de las definiciones de tipos: un tipo va después
// de los que nombra su texto y, entre los disponibles, primero el de menor
// nombre. Si queda un ciclo, el resto sigue el orden recibido.
function canonicalTypeOrder(names:string[],texts:string[]):number[]{
  let order:number[]=[];let placed:boolean[]=[];for(const n of names)placed.push(false);
  while(order.length<names.length){
    let best:number=-1;
    for(let k:number=0;k<names.length;k=k+1){
      if(placed[k])continue;let ready:boolean=true;
      for(let d:number=0;d<names.length;d=d+1)if(d!=k&&!placed[d]&&mentions(texts[k],names[d])){ready=false;break;}
      if(ready&&(best<0||names[k]<names[best]))best=k;
    }
    if(best<0){for(let k:number=0;k<names.length;k=k+1)if(!placed[k]){placed[k]=true;order.push(k);}break;}
    placed[best]=true;order.push(best);
  }
  return order;
}
// ¿Nombra `text` el tipo `name` como identificador completo?
function mentions(text:string,name:string):boolean{
  let from:number=0;
  while(true){
    const at:number=text.indexOf(name,from);if(at<0)return false;
    const end:number=at+name.length;
    const before:boolean=at==0||!identifierChar(text.charCodeAt(at-1));const after:boolean=end>=text.length||!identifierChar(text.charCodeAt(end));
    if(before&&after)return true;from=at+1;
  }
}
function arrayPlace(list:constRef<number[]>,value:number):number{for(let at:number=0;at<list.length;at=at+1)if(list[at]==value)return at;return -1;}
function indexText(text:string):number{let value:number=0;for(let at:number=0;at<text.length;at=at+1)value=value*10+text.charCodeAt(at)-48;return value;}
function identifierChar(c:number):boolean{return (c>=48&&c<=57)||(c>=65&&c<=90)||(c>=97&&c<=122)||c==95;}
function inLibrary(file:string,root:string):boolean{return file==root||file.startsWith(root+"/");}
function typeGuard(name:string,text:string):string{return "#ifndef ETS_TYPE_"+name+"\n#define ETS_TYPE_"+name+"\n"+text+"\n#endif";}
// lib_<carpeta>_<hash8 de la ruta>.hpp
function libraryHeaderName(libraryRoot:string):string{
  const base:string=libraryRoot.slice(libraryRoot.lastIndexOf("/")+1,libraryRoot.length);
  let cleaned:string="";for(let k:number=0;k<base.length;k=k+1){const c:number=base.charCodeAt(k);cleaned=cleaned+((c>=48&&c<=57)||(c>=65&&c<=90)||(c>=97&&c<=122)?base.slice(k,k+1):"_");}
  return "lib_"+cleaned+"_"+contentHash(libraryRoot).slice(0,8)+".hpp";
}
// Nombre de archivo de la unidad de un módulo: su ruta sin extensión, con '/'
// convertido en '_' y solo [A-Za-z0-9_-] (p. ej. "checker_safety").
function unitName(file:string):string{
  if(file=="")return "module";
  let path:string=file;const marks:string[]=["/compiler/","/src/"];for(const mark of marks){const at:number=path.lastIndexOf(mark);if(at>=0){path=path.slice(at+mark.length,path.length);break;}}
  const slash:number=path.lastIndexOf("/");if(slash>=0&&path.startsWith("/"))path=path.slice(slash+1,path.length);
  const dot:number=path.lastIndexOf(".");if(dot>0)path=path.slice(0,dot);
  let cleaned:string="";for(let k:number=0;k<path.length;k=k+1){const c:number=path.charCodeAt(k);cleaned=cleaned+((c>=48&&c<=57)||(c>=65&&c<=90)||(c>=97&&c<=122)||c==45||c==95?path.slice(k,k+1):"_");}
  return cleaned==""?"module":cleaned;
}
export function generateCppFromIr(project:IrProject):IrCppResult{let generator=new IrCppGenerator(project);return generator.generate();}
// Con las carpetas (canónicas) de las librerías instaladas (#192, paso 3b).
export function generateCppWithLibraries(project:IrProject,libraryRoots:string[],shared:boolean):IrCppResult{let generator=new IrCppGenerator(project);generator.libraryRoots=libraryRoots;generator.shared=shared;return generator.generate();}
