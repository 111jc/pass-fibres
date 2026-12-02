"""Produce interval lemmas for Lean. Affine endpoints are pairs of coefficients of u,v."""
from dataclasses import dataclass
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit("Usage: python tools/generate_certificates.py OUTPUT_DIRECTORY")
ROOT=Path(sys.argv[1]).resolve()
(ROOT/'Fibres').mkdir(parents=True, exist_ok=True)
def emit(name, lines):
    (ROOT/'Fibres'/f'{name}.lean').write_text('\n'.join(lines)+'\n', encoding='utf-8')

@dataclass(frozen=True)
class L:
    a:int=0
    b:int=0
    def __add__(x,y): return L(x.a+y.a,x.b+y.b)
    def __sub__(x,y): return L(x.a-y.a,x.b-y.b)
    def __mul__(x,n): return L(x.a*n,x.b*n)
    def __call__(x,u,v): return x.a*u+x.b*v
    def __str__(x):
        parts=[]
        for k,t in ((x.a,'u'),(x.b,'v')):
            if k: parts.append(t if k==1 else f'{k}*{t}')
        return '+'.join(parts) or '0'

Z=L(); U=L(1,0); E=L(0,1); D=U+E; A=D*2+E; B=A+D; P=B*3; N=P+A
gs=[(0,A),(1,A),(2,D),(0,D),(2,E),(3,D),(1,D),(3,E),(5,U)]
ps=[(0,A),(2,A),(1,A),(4,D),(2,D),(0,D),(3,E),(1,D),(3,D)]
hs=[(2,D),(0,A),(1,D+E),(2,D*2),(0,D),(3,E),(1,D*2)]

@dataclass(frozen=True)
class Row:
    kind:str
    i:int
    j:int
    c:int
    lo:L
    hi:L
    def name(self): return f'{self.kind}{self.i}_{self.j}'
    def call(self,t='x'): return f'{self.name()} '+('S ' if self.kind=='g' else '')+f'(u:=u) (v:=v) ({t})'

def rows(kind,block,seq,start):
    out=[]
    for j,(c,w) in enumerate(seq):
        out.append(Row(kind,block,j,c,start,start+w))
        start+=w
    return out

G=[r for i in range(3) for r in rows('g',i,gs,P*i)]
H=rows('i',0,ps,Z)+[r for i in range(2) for r in rows('h',i,hs,N+P*i)]

def val(c,t='r'):
    return str(c) if c!=5 else f'(if Hit S u v ({t}) then 4 else 2)'

def wdef(name,seq,var):
    end=Z
    lines=[f'def {name} '+('(S : List Nat) ' if name=='plainWord' else '')+f'(u v {var} : Nat) : Nat :=']
    for c,w in seq[:-1]:
        end+=w
        lines.append(f'  if {var} < {end} then {c} else')
    lines.append('  '+val(seq[-1][0],var))
    return lines

words=['import Fibres.Game','','namespace Fibres','',
'-- d = u+v and e = v in the manuscript. The two endpoint rays are included.',
'abbrev a (u v : Nat) := 2*u+3*v','abbrev b (u v : Nat) := 3*u+4*v',
'abbrev p (u v : Nat) := 9*u+12*v','abbrev start (u v : Nat) := 11*u+15*v',
'def Allowed (u v s : Nat) := (a u v ≤ s ∧ s ≤ b u v) ∨ s=2*b u v',
'structure Family (S : List Nat) (u v : Nat) : Prop where',
'  left : a u v ∈ S','  right : b u v ∈ S','  double : 2*b u v ∈ S',
'  within : ∀ s ∈ S, Allowed u v s','',
'def Hit (S : List Nat) (u v r : Nat) :=',
'  ∃ s ∈ S, 2*b u v+s ≤ r ∧ r < 3*a u v+s',
'instance (S : List Nat) (u v r : Nat) : Decidable (Hit S u v r) :=',
'  inferInstanceAs (Decidable (∃ s ∈ S, 2*b u v+s ≤ r ∧ r < 3*a u v+s))','']
words+=wdef('plainWord',gs,'r')+['']+wdef('initialWord',ps,'r')+['']+wdef('tailWord',hs,'r')+['']
words.append('''def G (S : List Nat) (u v n : Nat) := plainWord S u v (n % p u v)
def H (u v n : Nat) := if n<start u v then initialWord u v n
  else tailWord u v ((n-start u v) % p u v)

theorem g_period (S : List Nat) (u v n : Nat) : G S u v (n+p u v)=G S u v n := by
  simp only [G,Nat.add_mod_right]

theorem h_period (u v n : Nat) (hn : start u v ≤ n) : H u v (n+p u v)=H u v n := by
  unfold H
  rw [if_neg (by omega),if_neg (by omega)]
  rw [show n+p u v-start u v=(n-start u v)+p u v by omega,Nat.add_mod_right]

private theorem rep (n off q period : Nat) (h1 : off + q*period ≤ n)
    (h2 : n < off + q*period+period) :
    (n-off)%period = n-(off+q*period) := by
  let r := n-(off+q*period)
  have hr : r<period := by dsimp [r]; omega
  have he : n-off=r+period*q := by rw [Nat.mul_comm period q]; dsimp [r]; omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
''')
for w in G+H:
    lo,hi=w.lo,w.hi
    off=Z if w.kind=='g' else N
    shift=off+P*w.i
    fn='G S' if w.kind=='g' else 'H'
    wv=val(w.c,f'n-({shift})')
    nm=w.name()
    words+=['',f'theorem {nm} '+('(S : List Nat) ' if w.kind=='g' else '')+'{u v : Nat} (n : Nat)',
            f'    (hl : {lo} ≤ n) (hr : n < {hi}) : {fn} u v n = {wv} := by']
    if w.kind=='i':
        words += ['  rw [H,if_pos (by unfold start; omega)]','  unfold initialWord']
    else:
        if w.kind=='h':
            words+=['  rw [H,if_neg (by unfold start; omega)]']
        else: words+=['  unfold G']
        words += [f'  have hrp := rep n ({off}) {w.i} (p u v) (by unfold p; omega) (by unfold p; omega)']
        if w.kind=='g': words += ['  simp only [Nat.sub_zero] at hrp']
        words += ['  rw [hrp]','  unfold '+('plainWord' if w.kind=='g' else 'tailWord'),'  unfold p at *']
        if w.c==5: words+=[f'  rw [show ({off})+{w.i}*(9*u+12*v) = {shift} by omega]']
    words+=['  repeat first | rfl | (exfalso; solve | omega) | split']
words+=['','end Fibres']
words=[x.replace('(hl : 0 ≤ n)', '(_hl : 0 ≤ n)') if i and 'theorem i0_0 ' in words[i-1] else x for i,x in enumerate(words)]
emit('Words',words)

from fractions import Fraction

def possible(*conds):
    """Can every affine form be strictly positive on some nonnegative ray?"""
    bot,top=Fraction(0),Fraction(1)
    for f in conds:
        l,r=f.a,f.b
        if max(l,r)<=0: return False
        if min(l,r)>=0: continue
        cut=Fraction(-l,r-l)
        if l<0: bot=max(bot,cut)
        else: top=min(top,cut)
    return bot<top

def intersects(target,source,low=Z,high=Z):
    return possible(target.hi-target.lo,source.hi-source.lo,
                    target.hi-source.lo-low, source.hi+high-target.lo)

def reachable(t,r):
    return intersects(t,r,A,B) or intersects(t,r,B*2,B*2)

def opt(w,k):
    return ('Down S (G S u v) n' if w.kind=='g' else 'Pass S (G S u v) (H u v) n')+f' {k}'

moves=[(A,'F.left'),(B,'F.right'),(B*2,'(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double)')]
def low_proof(w,k):
    opts=[]
    for r in (G if w.kind=='g' else H):
        if r.c!=k: continue
        for s,mem in moves:
            if intersects(w,r,s,s): opts.append((r,s,mem))
    if w.kind!='g':
        for r in G:
            if r.c==k and intersects(w,r): opts.append((r,Z,'pass'))
    lines=[f'  have yes{k} : {opt(w,k)} := by','    apply Classical.byContradiction; intro miss']
    for r,s,mem in opts:
        lines += [f'    have : ¬ ({r.lo+s} ≤ n ∧ n < {r.hi+s}) := by',
                  '      rintro ⟨hl,hr⟩; apply miss']
        if mem=='pass':
            lines += ['      right',f'      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,{r.call("n")} hl hr⟩']
        else:
            if w.kind!='g': lines+=['      left']
            t=f'n-({s})'
            lines += [f'      exact ⟨{t},{s},{mem},by omega,by omega,{r.call(t)} (by omega) (by omega)⟩']
    lines+=['    omega']
    return lines

def partition(rows, test='t'):
    return ' ∨ '.join(f'({r.lo} ≤ {test} ∧ {test} < {r.hi})' for r in rows)

def no_or_hit(w,k,hit=False):
    ordinary=w.kind=='g'
    tag='G S' if ordinary else 'H'
    dest= f'Hit S u v (n-({P*w.i}))' if hit else 'False'
    lines=[f'  have '+('gotHit' if hit else f'nodec{k}')+f' : Down S ({tag} u v) n {k} → {dest} := by',
           '    rintro ⟨t,s,hs,hpos,ht,htv⟩',
           '    have shape := F.within s hs','    simp only [Allowed,a,b] at shape']
    possible_rows=[r for r in (G if ordinary else H) if reachable(w,r)]
    if not possible_rows:
        return lines+['    rcases shape with shape|shape <;> omega']
    lines += [f'    have loc : {partition(possible_rows)} := by rcases shape with shape|shape <;> omega',
              '    rcases loc with '+' | '.join('seg' for r in possible_rows)]
    for r in possible_rows:
        lines += [f'    · have hv := {r.call("t")} seg.1 seg.2']
        if hit and r.c==k: 
            assert r.j==4 and r.i==w.i,(w,r)
            lines+=['      exact ⟨s,hs,by unfold b; omega,by unfold a; omega⟩']
        elif r.c==5: lines+=['      split at hv <;> omega']
        else:
            assert r.c!=k,(w,k,r)
            lines+=['      omega']
    return lines

def pass_avoid(w):
    k=w.c
    lines=[f'  have no{k} : ¬ {opt(w,k)} := by','    rintro (hs | ⟨ha,he⟩)',f'    · exact nodec{k} hs']
    candidates=[r for r in G if intersects(w,r)]
    lines += ['    · obtain ⟨s,hs,_,hn⟩ := ha',
              '      have shape := F.within s hs','      simp only [Allowed,a,b] at shape',
              f'      have loc : {partition(candidates,"n")} := by omega',
              '      rcases loc with '+' | '.join('seg' for r in candidates)]
    for r in candidates:
        if r.c==k:
            assert w.j==0 and w.kind=='i'
            lines += ['      · rcases shape with shape|shape <;> omega']
        else:
            lines += [f'      · have hv := {r.call("n")} seg.1 seg.2']
            lines += ['        split at hv <;> omega' if r.c==5 else '        omega']
    return lines

def choose_mex(k,indent='  ',opts=None):
    ids=range(k)
    lines=[indent+f'refine ⟨no{k}, ?_⟩',indent+'intro j hj']
    if k:
        lines+=[indent+'have : '+' ∨ '.join(f'j={i}' for i in ids)+' := by omega',
                indent+'rcases this with '+' | '.join('rfl' for _ in ids)+' <;> assumption']
    else: lines+=[indent+'omega']
    return lines

# Only the part of the last H period that intersects 0 <= n < 3P is needed.
window=Row('w',0,0,0,Z,P*3)
targets=G+[w for w in H if intersects(window,w)]
# Restrict each target to the verification window. H row crossing 3P ends exactly at an
# affine endpoint if truncated, or is covered by the G intervals reachable below 3P.
head=['import Fibres.Words','','namespace Fibres','','set_option maxHeartbeats 4000000',
      'set_option linter.unusedVariables false','','variable {S : List Nat} {u v : Nat}','']
for filename,group in [('PlainCheck',G),('PassCheck',[r for r in targets if r.kind!='g'])]:
    lines=head.copy()
    for row in group:
        w=row
        # H may extend past the third G period. Clipping this row suffices in our window.
        if w.hi.a>3*P.a or w.hi.b>3*P.b:
            assert w.hi.a>=3*P.a and w.hi.b>=3*P.b,(w.hi,P*3)
            w=Row(w.kind,w.i,w.j,w.c,w.lo,P*3)
        where='Down S (G S u v)' if w.kind=='g' else 'Pass S (G S u v) (H u v)'
        cur='G S' if w.kind=='g' else 'H'
        lines += [f'theorem check_{w.name()} (F : Family S u v) (pos : 0<u+v) (n : Nat)',
                  f'    (leftEnd : {w.lo} ≤ n) (rightEnd : n < {w.hi}) :',
                  f'    IsMex ({where} n) ({cur} u v n) := by']
        if w.c!=5:
            lines+=low_proof(w,0) if w.c>=1 else []
            for k in range(1,w.c): lines+=low_proof(w,k)
            lines+=no_or_hit(w,w.c)
            if w.kind!='g': lines+=pass_avoid(w)
            else: lines+=[f'  have no{w.c} := nodec{w.c}']
            lines += [f'  rw [{w.call("n")} leftEnd (by omega)]']+choose_mex(w.c)
        else:
            for k in (0,1,3): lines+=low_proof(w,k)
            lines+=no_or_hit(w,4)+no_or_hit(w,2,True)
            lines+=['  have no4 := nodec4',f'  rw [{w.call("n")} leftEnd rightEnd]',
                    f'  by_cases hh : Hit S u v (n-({P*w.i}))','  · rw [if_pos hh]',
                    f'    have yes2 : {opt(w,2)} := by',
                    '      obtain ⟨s,hs,hl,hr⟩ := hh','      simp only [a,b] at hl hr',
                    '      have shape := F.within s hs','      simp only [Allowed,a,b] at shape',
                    f'      exact ⟨n-s,s,hs,by rcases shape with h|h <;> omega,by omega,{G[9*w.i+4].call("n-s")} (by omega) (by omega)⟩']
            lines+=choose_mex(4,'    ')+['  · rw [if_neg hh]','    have no2 := fun h => hh (gotHit h)']+choose_mex(2,'    ')
        lines+=['']
    name='ordinary_local' if filename=='PlainCheck' else 'pass_local'
    form='IsMex (Down S (G S u v) n) (G S u v n)' if filename=='PlainCheck' else 'IsMex (Pass S (G S u v) (H u v) n) (H u v n)'
    lines += [f'theorem {name} (F : Family S u v) (pos : 0<u+v) (n : Nat) (hn : n<3*p u v) :',
              f'    {form} := by','  unfold p at hn']
    for w in group:
        goal=f'check_{w.name()} F pos n (by omega) (by omega)'
        lines += [f'  by_cases h{w.name()} : n < {w.hi}',f'  · exact {goal}']
    lines+=['  omega','','end Fibres']
    lines=[line.replace('rcases loc with seg','have seg := loc') if line.strip()=='rcases loc with seg' else line for line in lines]
    emit(filename,lines)

from itertools import combinations
# Only the search for a short cover uses sample parameters.
# Each selected pair is subsequently checked symbolically by the Lean kernel.
pairs=[(r,s) for r in H for s in H if r.c==s.c]
def misses(r,s,i,j,z):
    return (r.lo(i,j)<r.hi(i,j) and s.lo(i,j)<s.hi(i,j) and
            r.lo(i,j)+z<s.hi(i,j) and s.lo(i,j)<r.hi(i,j)+z)
lines=head.copy()
lines+=['''def Avoid (u v z : Nat) := ∀ x, H u v (x+z) ≠ H u v x

private theorem collision {u v z l r m n c : Nat} (avoids : Avoid u v z)
    (one : ∀ x, l≤x → x<r → H u v x=c)
    (two : ∀ y, m≤y → y<n → H u v y=c) (nonempty : l<r ∧ m<n) :
    ¬ (l+z<n ∧ m<r+z) := by
  rintro ⟨lo,hi⟩
  let x := max l (m-z)
  have hx : l≤x ∧ x<r ∧ m≤x+z ∧ x+z<n := by dsimp [x]; omega
  exact avoids x ((two _ hx.2.2.1 hx.2.2.2).trans (one _ hx.1 hx.2.1).symm)

private theorem bounded_shifts {u v z : Nat} (pos : 0<u+v) (small : z<start u v+p u v)
    (hz : Avoid u v z) : Allowed u v z := by
  unfold start p at small
  unfold Allowed a b
  apply Classical.byContradiction; intro bad
''']
record=[]
for idx,(condition,kind) in enumerate([('z < 2*u+3*v',0),('z < 6*u+8*v',1),('True',2)]):
    rowsamples=[(i,j,z) for i in range(9) for j in range(9) if i+j
          for z in range((N+P)(i,j)) if not (A(i,j)<=z<=B(i,j) or z==2*B(i,j)) and
             (0 if z<A(i,j) else 1 if z<2*B(i,j) else 2)==kind]
    needed=set(rowsamples)
    known=[(r,s,{x for x in needed if misses(r,s,*x)}) for r,s in pairs]
    chosen=[]
    while needed:
        r,s,covered=max(known,key=lambda t:len(t[2]&needed))
        if not (covered & needed): raise ValueError(('unsatisfied collision',next(iter(needed))))
        chosen.append((r,s))
        needed-=covered
    record.append((kind,[(r.name(),s.name()) for r,s in chosen]))
    if idx<2: lines+=[f'  by_cases region{idx} : {condition}']
    prefix='    ' if idx<2 else '  '
    for k,(r,s) in enumerate(chosen):
        lead='  · ' if idx<2 and k==0 else prefix
        lines += [lead+f'have d{k} := collision hz ({r.name()} (u:=u) (v:=v)) ({s.name()} (u:=u) (v:=v))']
    lines += [prefix+'omega']
lines += ['''

theorem allowed_of_avoid {u v : Nat} (pos : 0<u+v) (z : Nat) :
    Avoid u v z → Allowed u v z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz
    by_cases small : z<start u v+p u v
    · exact bounded_shifts pos small hz
    have pp : 0<p u v := by unfold p; omega
    have prev : Avoid u v (z-p u v) := by
      intro x equal
      have he : (x+(z-p u v))+p u v = x+z := by omega
      apply hz x
      rw [←he,h_period _ _ _ (by omega)]
      exact equal
    have h := ih (z-p u v) (by omega) prev
    simp only [Allowed,a,b] at h ⊢
    simp only [start,p] at small h
    rcases h with h|h <;> omega

theorem moves_within {S : List Nat} {u v : Nat} (pos : 0<u+v)
    (positive : 0 ∉ S) (same : passed S = H u v) : ∀ s ∈ S, Allowed u v s := by
  intro s hs
  have hp : 0<s := by have hn : s≠0 := fun e => positive (e ▸ hs); omega
  apply allowed_of_avoid pos s
  intro t he
  have forbid := ((actual S).2 (t+s)).1
  apply forbid
  left
  exact ⟨t,s,hs,hp,rfl,by rw [same]; exact he.symm⟩

private theorem two_missing {S : List Nat} {u v n k j : Nat} (same : passed S=H u v)
    (hk : k < H u v n) (hj : j < H u v n) (hne : k≠j)
    (one : ¬Down S (H u v) n k) (two : ¬Down S (H u v) n j) : False := by
  have cover := ((actual S).2 n).2
  rw [same] at cover
  rcases cover k hk with h|⟨_,h⟩
  · exact one h
  rcases cover j hj with h'|⟨_,h'⟩
  · exact two h'
  exact hne (h.symm.trans h')
''']
for name,move,n,k,j,src in [('left',A,str(A),0,1,1),('right',B,f'{A*3+D}-1',2,3,3),('double',B*2,str(A*3),0,3,3)]:
    lines+=[f'private theorem need_{name} (pos : 0<u+v) (same : passed S=H u v)',
            f'    (inside : ∀ s ∈ S, Allowed u v s) : {move} ∈ S := by',
            '  apply Classical.byContradiction; intro absent',f'  let n := {n}',
            f'  have hn : n={n} := rfl',
            f'  have hv := {H[src].call("n")} (by omega) (by omega)',
            f'  apply two_missing (n:=n) (k:={k}) (j:={j}) same (by omega) (by omega) (by decide)']
    for val_ in (k,j):
        lines+=['  · rintro ⟨t,s,hs,hpos,ht,he⟩','    have shape := inside s hs',
                '    simp only [Allowed,a,b] at shape',
                f'    have diff : s ≠ {move} := by rintro rfl; exact absent hs',
                f'    have loc : {partition(H[:4])} := by omega',
                '    rcases loc with seg|seg|seg|seg']
        for r in H[:4]:
            lines += [f'    · have tval := {r.call("t")} seg.1 seg.2',
                      '      rcases shape with shape|shape <;> omega' if r.c==val_ else '      omega']
    lines+=['']
lines+=['''theorem necessary {S : List Nat} {u v : Nat} (pos : 0<u+v) (positive : 0 ∉ S)
    (same : passed S = H u v) : Family S u v := by
  have inside := moves_within pos positive same
  exact ⟨need_left pos same inside,need_right pos same inside,(by rw [show 2*b u v=6*u+8*v by unfold b; omega]; exact need_double pos same inside),inside⟩

end Fibres''']
emit('Inverse',lines)
print('Collision interval pairs:',record)



