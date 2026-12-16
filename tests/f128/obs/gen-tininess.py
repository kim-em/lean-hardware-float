S=1<<127
def h(x): return format(x,'x')
def f128(s,be,fr): return (S if s else 0)|(be<<112)|fr
U=(1<<112)
out=[]
modes=['rne','rdn','rup','rtz']
a=f128(0,0x3fff-8000,1); b=f128(0,0x3fff-8383,U-2)   # (1+u)(2-2u)=2-2u^2
a2=f128(0,0x3fff-8000,0); b2=f128(0,0x3fff-8383,U-1) # 1*(2-u): exactly 2^-16382 - 2^-16495: tie between maxsub and minnorm
for rm in modes:
    out.append((f"tiny mul {rm}",f"mul {rm} {h(a)} {h(b)} 0"))
    out.append((f"tiny mul neg {rm}",f"mul {rm} {h(a|S)} {h(b)} 0"))
    out.append((f"tiny fma {rm}",f"fma {rm} {h(a)} {h(b)} 0"))
    out.append((f"tiny fma neg {rm}",f"fma {rm} {h(a)} {h(b|S)} 80000000000000000000000000000000"))
    out.append((f"tiny mul halfsub {rm}",f"mul {rm} {h(a2)} {h(b2)} 0"))
    out.append((f"tiny fma halfsub {rm}",f"fma {rm} {h(a2)} {h(b2)} 0"))
    # fma: product 2^-16382 exactly plus -2^-16600-ish impossible; use x*y = 2^-16382*(1+u) - c where c = minsub: gives 2^-16382 + 2^-16494 - 2^-16494 exact; skip
    # div: (2^-16382) / (1+u)
    out.append((f"tiny div {rm}",f"div {rm} {h(f128(0,1,0))} {h(f128(0,0x3fff,1))} 0"))
    out.append((f"tiny tof64 {rm}",f"tof64 {rm} {h(f128(0,0x3fff-1023,U-1))} 0 0"))
    out.append((f"tiny fromf64? no {rm}",f"fromi32 {rm} 1 0 0"))
import sys
with open('cmds2.txt','w') as f1, open('labels2.txt','w') as f2:
    for l,c in out: f1.write(c+'\n'); f2.write(l+'\n')
