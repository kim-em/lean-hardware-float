# calibration vectors for the binary128 oracle
import sys
S=1<<127; Q=1<<111; EXP=0x7fff<<112
def h(x): return format(x,'x')
def f128(sign,be,frac): return (S if sign else 0)|(be<<112)|frac
ONE=f128(0,0x3fff,0); TWO=f128(0,0x4000,0); U=1
INF=f128(0,0x7fff,0); NINF=INF|S; Z=0; NZ=S
def qn(p,s=0): return (S if s else 0)|EXP|Q|p
def sn(p,s=0): return (S if s else 0)|EXP|p
MINN=f128(0,1,0); MAXS=(1<<112)-1; MINS=1; MAXF=f128(0,0x7ffe,(1<<112)-1)
modes=['rne','rdn','rup','rtz']
out=[]
def c(label,op,rm,a=0,b=0,cc=0,fp=0):
    out.append((label,f"{op} {rm} {h(a)} {h(b)} {h(cc)}"+(f" {h(fp)}" if fp else "")))
nans={'qA':qn(0xA),'qB-':qn(0xB0000000000000000000000000,1),'sA':sn(0xA),'sB-':sn(0xB0000000000000000000000000,1),'one':ONE,'qC':qn(0xC<<100)}
# NaN selection, binary
for op in ['add','sub','mul','div']:
    for x in nans:
        for y in nans:
            if x=='one' and y=='one': continue
            c(f"nan2 {op} {x} {y}",op,'rne',nans[x],nans[y])
# unary NaN
for x in ['qA','sA','sB-','qB-']:
    c(f"nan1 sqrt {x}",'sqrt','rne',nans[x])
# fma NaN order, all
n3={'qA':qn(0xA),'qB':qn(0xB),'qC':qn(0xC),'sA':sn(0xA),'sB':sn(0xB),'sC':sn(0xC),'one':ONE}
for x in n3:
  for y in n3:
    for z in n3:
      if x=='one' and y=='one' and z=='one': continue
      c(f"nan3 fma {x} {y} {z}",'fma','rne',n3[x],n3[y],n3[z])
# invalid -> default NaN
c("inv inf-inf",'add','rne',INF,NINF); c("inv inf-inf sub",'sub','rne',INF,INF)
c("inv -inf+inf",'add','rne',NINF,INF)
c("inv 0*inf",'mul','rne',Z,INF); c("inv -0*inf",'mul','rne',NZ,INF)
c("inv 0/0",'div','rne',Z,Z); c("inv inf/inf",'div','rne',INF,NINF)
c("inv sqrt-1",'sqrt','rne',ONE|S); c("inv sqrt-inf",'sqrt','rne',NINF); c("sqrt -0",'sqrt','rne',NZ)
c("inv sqrt-minsub",'sqrt','rne',S|1)
c("inv fma 0*inf+1",'fma','rne',Z,INF,ONE); c("inv fma inf*0+1",'fma','rne',INF,Z,ONE)
c("fma 0*inf+qNaN",'fma','rne',Z,INF,qn(0xC)); c("fma inf*0+qNaN",'fma','rne',INF,Z,qn(0xC,1))
c("fma 0*inf+sNaN",'fma','rne',Z,INF,sn(0xC))
c("inv fma inf*1-inf",'fma','rne',INF,ONE,NINF)
for rm in modes:
    c(f"zero x-x {rm}",'sub','%s'%rm,ONE,ONE); c(f"zero -0+0 {rm}",'add',rm,NZ,Z)
    c(f"zero fma 1*1-1 {rm}",'fma',rm,ONE,ONE,ONE|S)
    c(f"zero fma 0*-1+0 {rm}",'fma',rm,Z,ONE|S,Z)
# rounding modes honoured
for rm in modes:
    c(f"rnd add tie {rm}",'add',rm,TWO,ONE>>0 and f128(0,0x3fff-112,0))  # 2 + 2^-112: tie in [2,4)
    c(f"rnd add -tie {rm}",'add',rm,TWO|S,f128(1,0x3fff-112,0))
    c(f"rnd add tie+ {rm}",'add',rm,TWO,f128(0,0x3fff-112,1))
    c(f"rnd mul {rm}",'mul',rm,ONE|1,ONE|1)
    c(f"rnd mul- {rm}",'mul',rm,ONE|1,ONE|1|S)
    c(f"rnd div 1/3 {rm}",'div',rm,ONE,f128(0,0x4000,1<<111))
    c(f"rnd div -1/3 {rm}",'div',rm,ONE|S,f128(0,0x4000,1<<111))
    c(f"rnd sqrt2 {rm}",'sqrt',rm,TWO)
    c(f"rnd fma {rm}",'fma',rm,ONE|1,ONE|1,ONE|S)
    c(f"rnd fma tie {rm}",'fma',rm,ONE,TWO,f128(0,0x3fff-112,0))
    c(f"rnd tof64 tie {rm}",'tof64',rm,f128(0,0x3fff,1<<(112-53)))
    c(f"rnd tof64 -tie {rm}",'tof64',rm,f128(1,0x3fff,1<<(112-53)))
    c(f"rnd tof32 {rm}",'tof32',rm,f128(0,0x3fff,1))
    c(f"rnd tof16 {rm}",'tof16',rm,f128(0,0x3fff,1))
    c(f"rnd fromi128 tie {rm}",'fromi128',rm,(1<<114)+2)  # 2^114+2: tie (quantum 4)
    c(f"rnd fromu128 max {rm}",'fromu128',rm,(1<<128)-1)
    c(f"rnd fromi128 -max {rm}",'fromi128',rm,1<<127)
    c(f"rnd fromi128 -odd {rm}",'fromi128',rm,((1<<128)-(1<<114)-2))
    c(f"rnd fromi64 {rm}",'fromi64',rm,(1<<64)-1)
    c(f"ovf add {rm}",'add',rm,MAXF,MAXF); c(f"ovf add- {rm}",'add',rm,MAXF|S,MAXF|S)
    c(f"ovf mul {rm}",'mul',rm,MAXF,TWO)
    c(f"ovf tof64 {rm}",'tof64',rm,f128(0,0x3fff+1024,0)); c(f"ovf tof64- {rm}",'tof64',rm,f128(1,0x3fff+1024,0))
    c(f"ovf tof32 {rm}",'tof32',rm,f128(0,0x3fff+128,0)); c(f"ovf tof16 {rm}",'tof16',rm,f128(0,0x3fff+16,0))
    c(f"ovf tof16 65520 {rm}",'tof16',rm,f128(0,0x3fff+15,0xFFF<<(112-12)))
    c(f"dz {rm}",'div',rm,ONE|S,Z)
    # truncating conversions honour C, not mode
    c(f"cvt toi32 2.5 {rm}",'toi32',rm,f128(0,0x4000,1<<110)); c(f"cvt toi32 -2.5 {rm}",'toi32',rm,f128(1,0x4000,1<<110))
    c(f"cvt tou64 0.5 {rm}",'tou64',rm,f128(0,0x3ffe,0)); c(f"cvt tou32 -0.5 {rm}",'tou32',rm,f128(1,0x3ffe,0))
    c(f"cvt toi128 2.5 {rm}",'toi128',rm,f128(0,0x4000,1<<110))
# tininess: mul (1+u)2^-8000 * (2-2u)2^-8383 = 2^-16382(1-u^2)
a=f128(0,0x3fff-8000,1); b=f128(0,0x3fff-8383,(1<<112)-1)
for rm in modes:
    c(f"tiny mul before/after {rm}",'mul',rm,a,b)
    c(f"tiny mul neg {rm}",'mul',rm,a,b|S)
    c(f"tiny fma {rm}",'fma',rm,a,b,Z)
    c(f"tiny fma2 {rm}",'fma',rm,a,b,S|1)  # minus min subnormal
    # exact tiny: minsub*1, minnormal/2
    c(f"exact tiny mul {rm}",'mul',rm,MINS,ONE)
    c(f"exact tiny div {rm}",'div',rm,MINN,TWO)
    c(f"exact tiny add {rm}",'add',rm,MINN,S|MINS)
    c(f"inexact tiny div {rm}",'div',rm,MINS,TWO)
    c(f"inexact tiny mul 3/4 {rm}",'mul',rm,f128(0,0x3ffe,1<<111),MINS)
    # tof64: 2^-1022 (1 - 2^-60) -> before tiny, after not
    c(f"tiny tof64 {rm}",'tof64',rm,f128(0,0x3fff-1023,(1<<112)-1))
    c(f"tiny tof32 {rm}",'tof32',rm,f128(0,0x3fff-127,(1<<112)-1))
    c(f"tiny tof16 {rm}",'tof16',rm,f128(0,0x3fff-15,(1<<112)-1))
    c(f"exact tiny tof64 {rm}",'tof64',rm,f128(0,0x3fff-1023,0))
    c(f"sub tof64 {rm}",'tof64',rm,f128(0,0x3fff-1100,0x123))
    c(f"tiny tof64 underflow0 {rm}",'tof64',rm,f128(0,0x3fff-1200,0))
    c(f"subnormal operand add {rm}",'add',rm,MINS,ONE)
    c(f"subnormal operand mul {rm}",'mul',rm,MAXS,ONE)
# integer conversions out of range and NaN
vals={'nan':qn(0xA),'-nan':qn(0xA,1),'snan':sn(0xA),'inf':INF,'-inf':NINF,'2^31':f128(0,0x3fff+31,0),'-2^31':f128(1,0x3fff+31,0),
 '-2^31-1':f128(1,0x3fff+31,1<<(112-31)),'2^32':f128(0,0x3fff+32,0),'2^32-0.5':f128(0,0x3fff+31,((1<<112)-1)^((1<<(112-32))-1)),'-1':ONE|S,'-0.5':f128(1,0x3ffe,0),
 '2^63':f128(0,0x3fff+63,0),'-2^63':f128(1,0x3fff+63,0),'-2^63-1':f128(1,0x3fff+63,1<<(112-63)),'2^64':f128(0,0x3fff+64,0),
 '2^127':f128(0,0x3fff+127,0),'-2^127':f128(1,0x3fff+127,0),'-2^127-x':f128(1,0x3fff+127,1),'2^128':f128(0,0x3fff+128,0),'1e40':f128(0,0x3fff+140,5),'-1e40':f128(1,0x3fff+140,5),'subn':MINS,'-subn':S|MINS,'-0':NZ}
for op in ['toi32','toi64','toi128','tou32','tou64','tou128']:
    for k,v in vals.items():
        c(f"int {op} {k}",op,'rne',v)
# conversion NaNs
for k,v in {'qhi':qn(0xABC<<99),'qlo':qn(0x5),'shi':sn(0xABC<<99,1),'slo':sn(0x5),'qall':qn((1<<111)-1)}.items():
    for op in ['tof64','tof32','tof16']:
        c(f"cvtnan {op} {k}",op,'rne',v)
for k,v in {'q':0x7ff8000000000abc,'s-':0xfff0000000000abc}.items(): c(f"cvtnan fromf64 {k}",'fromf64','rne',v)
for k,v in {'q':0x7fc00abc,'s-':0xff800abc}.items(): c(f"cvtnan fromf32 {k}",'fromf32','rne',v)
for k,v in {'q':0x7e0b,'s-':0xfc0b}.items(): c(f"cvtnan fromf16 {k}",'fromf16','rne',v)
for k,v in {'sub64':1,'sub32':1,'sub16':1}.items(): c(f"cvt from{k[3:]} minsub",'fromf'+k[3:],'rne',v)
# comparisons
cv={'one':ONE,'two':TWO,'qA':qn(0xA),'sA':sn(0xA),'0':Z,'-0':NZ}
for op in ['eq','ne','lt','le','gt','ge','isless','islessequal','isgreater','isgreaterequal','islessgreater','unord']:
    for x in cv:
        for y in cv:
            c(f"cmp {op} {x} {y}",op,'rne',cv[x],cv[y])
# FZ and DN set: must change nothing
FZDN=(1<<24)|(1<<25)
base=list(out)
for (l,cmd) in base:
    if l.startswith('nan2') or l.startswith('subnormal') or l.startswith('exact tiny') or l.startswith('tiny') or l.startswith('inv') or l.startswith('cvtnan') or l.startswith('cvt from') or l.startswith('nan1'):
        out.append(('FZDN '+l, cmd+(' 0'*(0) )))
# rebuild FZDN with the extra field
final=[]
for (l,cmd) in out:
    if l.startswith('FZDN '):
        parts=cmd.split()
        while len(parts)<5: parts.append('0')
        final.append((l,' '.join(parts[:5]+[h(FZDN)])))
    else: final.append((l,cmd))
with open(sys.argv[1],'w') as fc, open(sys.argv[2],'w') as fl:
    for l,cmd in final:
        fc.write(cmd+'\n'); fl.write(l+'\n')
print(len(final))
