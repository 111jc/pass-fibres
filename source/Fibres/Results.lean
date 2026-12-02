import Fibres.PlainCheck
import Fibres.PassCheck
import Fibres.Inverse

namespace Fibres

theorem formulas {S : List Nat} {u v : Nat} (pos : 0<u+v) (F : Family S u v) :
    ordinary S = G S u v ∧ passed S = H u v := by
  apply solution_unique (actual S)
  apply extend_window (p:=p u v) (N:=start u v) (M:=2*b u v) (bound:=3*p u v)
  · unfold p; omega
  · unfold start b p; omega
  · intro s hs; have h := F.within s hs; simp only [Allowed,a,b] at h ⊢; omega
  · exact fun n _ => g_period S u v n
  · exact h_period u v
  · exact fun n hn => ⟨ordinary_local F pos n hn,pass_local F pos n hn⟩

theorem fibre_iff {S : List Nat} {u v : Nat} (pos : 0<u+v) (positive : 0 ∉ S) :
    passed S = H u v ↔ Family S u v :=
  ⟨necessary pos positive, fun F => (formulas pos F).2⟩

abbrev lastStart (u v : Nat) := 8*u+12*v
def Covered (S : List Nat) (u v r : Nat) :=
  ∃ s ∈ S, a u v+r<s ∧ s≤a u v+r+v
instance (S : List Nat) (u v r : Nat) : Decidable (Covered S u v r) :=
  inferInstanceAs (Decidable (∃ s ∈ S, a u v+r<s ∧ s≤a u v+r+v))

private theorem hit_iff (S : List Nat) (u v r : Nat) :
    Hit S u v (lastStart u v+r) ↔ Covered S u v r := by
  simp only [Hit,Covered,a,b,lastStart]
  constructor <;> rintro ⟨s,hs,h1,h2⟩ <;> exact ⟨s,hs,by omega,by omega⟩

theorem readout {S : List Nat} {u v r : Nat} (pos : 0<u+v) (F : Family S u v) (hr : r<u) :
    ordinary S (lastStart u v+r) = if Covered S u v r then 4 else 2 := by
  rw [(formulas pos F).1,g0_8 S (u:=u) (v:=v) _ (by unfold lastStart; omega) (by unfold lastStart; omega)]
  simp only [Nat.sub_zero,hit_iff]

theorem ordinary_iff {S T : List Nat} {u v : Nat} (pos : 0<u+v)
    (fs : Family S u v) (ft : Family T u v) :
    ordinary S=ordinary T ↔ ∀ r, r<u → (Covered S u v r ↔ Covered T u v r) := by
  constructor
  · intro he r hr
    have hv := congrFun he (lastStart u v+r)
    rw [readout pos fs hr,readout pos ft hr] at hv
    split at hv <;> split at hv <;> simp_all
  · intro boxes
    rw [(formulas pos fs).1,(formulas pos ft).1]
    funext n
    let x := n % p u v
    have hx : x<p u v := Nat.mod_lt _ (by unfold p; omega)
    change plainWord S u v x = plainWord T u v x
    by_cases h : x<lastStart u v
    · unfold plainWord
      repeat first | rfl | (exfalso; unfold lastStart at h; solve | omega) | split
    · let r := x-lastStart u v
      have he : x=lastStart u v+r := by dsimp [r]; omega
      have hr : r<u := by dsimp only [r]; simp only [p,lastStart] at h hx ⊢; omega
      have hh : Hit S u v x ↔ Hit T u v x := by rw [he,hit_iff,hit_iff]; exact boxes r hr
      unfold plainWord
      simp only [hh]

noncomputable def MaxRules (u v : Nat) : List Nat :=
  [2*b u v] ++ (List.range (u+v+1)).map (fun i => a u v+i)

theorem mem_max {u v s : Nat} : s ∈ MaxRules u v ↔ Allowed u v s := by
  simp only [MaxRules,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    List.mem_range,Allowed,a,b]
  constructor
  · rintro (hd|⟨i,hi,he⟩) <;> omega
  · rintro (⟨lo,hi⟩|hd)
    · right; exact ⟨s-(2*u+3*v),by omega,by omega⟩
    · exact Or.inl hd

theorem max_family (u v : Nat) : Family (MaxRules u v) u v := by
  refine ⟨mem_max.2 ?_,mem_max.2 ?_,mem_max.2 (Or.inr rfl),fun _ => fun h => mem_max.1 h⟩
  all_goals left; unfold a b; omega

theorem family_pos {S u v} (pos : 0<u+v) (F : Family S u v) : 0 ∉ S := by
  intro h; have hw := F.within 0 h; simp only [Allowed,a,b] at hw; omega

def Rigid (S : List Nat) :=
  ∀ T : List Nat, 0 ∉ T → (∀ s ∈ S, s ∈ T) → passed T=passed S → ordinary T=ordinary S

theorem rigidity_iff {S u v} (pos : 0<u+v) (F : Family S u v) :
    Rigid S ↔ v=0 ∨ ∀ r, r<u → Covered S u v r := by
  constructor
  · intro rigid
    by_cases zero : v=0
    · exact Or.inl zero
    right
    let T := MaxRules u v
    have ft : Family T u v := max_family u v
    have ext : ∀ s ∈ S, s∈T := fun s hs => mem_max.2 (F.within s hs)
    have same := rigid T (family_pos pos ft) ext ((formulas pos ft).2.trans (formulas pos F).2.symm)
    intro r hr
    apply ((ordinary_iff pos ft F).1 same r hr).1
    refine ⟨a u v+r+1,mem_max.2 (Or.inl ?_),by omega,by omega⟩
    unfold a b; omega
  · intro criterion T tp ext same
    have ft := (fibre_iff pos tp).1 (same.trans (formulas pos F).2)
    apply (ordinary_iff pos ft F).2
    intro r hr
    constructor
    · intro ht
      rcases criterion with hv|h
      · obtain ⟨s,_,lo,hi⟩ := ht; omega
      · exact h r hr
    · rintro ⟨s,hs,lo,hi⟩; exact ⟨s,ext s hs,lo,hi⟩

/-- The mask may choose every interior move independently on the v=1 slice. -/
noncomputable def coded (u : Nat) (m : Fin (2^u)) : List Nat :=
  [a u 1,b u 1,2*b u 1] ++
  ((List.range u).filter (fun i => m.val.testBit i)).map (fun i => a u 1+i+1)

theorem coded_mem {u s : Nat} {m : Fin (2^u)} :
    s∈coded u m ↔ s=a u 1 ∨ s=b u 1 ∨ s=2*b u 1 ∨
      ∃ i, i<u ∧ m.val.testBit i=true ∧ s=a u 1+i+1 := by
  simp only [coded,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    List.mem_filter,List.mem_range]
  constructor
  · rintro ((h|h|h)|⟨i,⟨hi,hb⟩,he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hi,hb,he.symm⟩))
  · rintro (h|h|h|⟨i,hi,hb,he⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨i,⟨hi,hb⟩,he.symm⟩

theorem coded_family (u : Nat) (m : Fin (2^u)) : Family (coded u m) u 1 := by
  refine ⟨coded_mem.2 (Or.inl rfl),coded_mem.2 (Or.inr (Or.inl rfl)),
    coded_mem.2 (Or.inr (Or.inr (Or.inl rfl))),?_⟩
  intro s hs
  rcases coded_mem.1 hs with h|h|h|⟨i,hi,_,he⟩ <;> simp only [Allowed,a,b] at * <;> omega

theorem singleton_window (S : List Nat) (u r : Nat) :
    Covered S u 1 r ↔ a u 1+r+1 ∈ S := by
  constructor
  · rintro ⟨s,hs,lo,hi⟩
    have he : a u 1+r+1=s := by omega
    exact he ▸ hs
  · intro h; exact ⟨_,h,by omega,by omega⟩

theorem coded_window {u r : Nat} (m : Fin (2^u)) (hr : r<u) :
    Covered (coded u m) u 1 r ↔ m.val.testBit r=true := by
  rw [singleton_window,coded_mem]
  constructor
  · rintro (h|h|h|⟨i,_,hi,he⟩)
    · omega
    · unfold a b at h; omega
    · unfold a b at h; omega
    · have eq : r=i := by omega
      exact eq ▸ hi
  · intro h; exact Or.inr (Or.inr (Or.inr ⟨r,hr,h,rfl⟩))

private theorem word_exists (f : Nat → Bool) (u : Nat) :
    ∃ m : Fin (2^u), ∀ i, i<u → m.val.testBit i = f i := by
  induction u with
  | zero => exact ⟨⟨0,by decide⟩,by omega⟩
  | succ u ih =>
    obtain ⟨m,hm⟩ := ih
    have bound := m.isLt
    cases hu : f u with
    | false =>
      refine ⟨⟨m.val,by rw [Nat.pow_succ]; omega⟩,?_⟩
      intro i hi
      by_cases lt : i<u
      · exact hm i lt
      · have he : i=u := by omega
        subst i; exact (Nat.testBit_lt_two_pow bound).trans hu.symm
    | true =>
      refine ⟨⟨2^u+m.val,by rw [Nat.pow_succ]; omega⟩,?_⟩
      intro i hi
      by_cases lt : i<u
      · exact (Nat.testBit_two_pow_add_gt lt m.val).trans (hm i lt)
      · have he : i=u := by omega
        subst i; simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow bound,hu]

/-- The index set of distinct ordinary sequences in this fibre is exactly Fin (2^u). -/
theorem exponential_fibre (u : Nat) :
    (∀ m : Fin (2^u), passed (coded u m)=H u 1) ∧
    (∀ m k : Fin (2^u), ordinary (coded u m)=ordinary (coded u k) → m=k) ∧
    (∀ S : List Nat, 0 ∉ S → passed S=H u 1 →
        ∃ m : Fin (2^u), ordinary S=ordinary (coded u m)) := by
  have pos : 0<u+1 := by omega
  refine ⟨fun m => (formulas pos (coded_family u m)).2,?_,?_⟩
  · intro m k same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<u
    · have eq := (ordinary_iff pos (coded_family u m) (coded_family u k)).1 same i hi
      rw [coded_window m hi,coded_window k hi] at eq
      cases hm : m.val.testBit i <;> cases hk : k.val.testBit i <;> simp_all
    · have up := Nat.pow_le_pow_right Nat.zero_lt_two (show u≤i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.isLt up),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k.isLt up)]
  · intro S hp he
    have fs := (fibre_iff pos hp).1 he
    obtain ⟨m,hm⟩ := word_exists (fun i => decide (a u 1+i+1∈S)) u
    refine ⟨m,(ordinary_iff pos fs (coded_family u m)).2 ?_⟩
    intro i hi
    rw [coded_window m hi,hm i hi,singleton_window]
    simp


def base (u v : Nat) := [a u v,b u v,2*b u v]

theorem base_family (u v : Nat) : Family (base u v) u v := by
  refine ⟨by simp [base],by simp [base],by simp [base],?_⟩
  intro s hs
  simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hs
  simp only [Allowed,a,b] at hs ⊢
  omega

theorem same_as_base {S : List Nat} {u v : Nat} (pos : 0<u+v) (positive : 0 ∉ S) :
    passed S = passed (base u v) ↔ Family S u v := by
  rw [(formulas pos (base_family u v)).2,fibre_iff pos positive]

theorem primitive_slice (u : Nat) : Nat.gcd (a u 1) (b u 1) = 1 := by
  have ha := Nat.gcd_dvd_left (a u 1) (b u 1)
  have hb := Nat.gcd_dvd_right (a u 1) (b u 1)
  have h := Nat.dvd_sub ha (Nat.dvd_mul_left_of_dvd (Nat.dvd_sub hb ha) 2)
  rw [show a u 1 - 2*(b u 1-a u 1)=1 by unfold a b; omega] at h
  exact Nat.eq_one_of_dvd_one h

end Fibres



