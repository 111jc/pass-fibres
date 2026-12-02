import Fibres.Words

namespace Fibres

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

variable {S : List Nat} {u v : Nat}

def Avoid (u v z : Nat) := ∀ x, H u v (x+z) ≠ H u v x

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

  by_cases region0 : z < 2*u+3*v
  · have d0 := collision hz (i0_0 (u:=u) (v:=v)) (i0_0 (u:=u) (v:=v))
    omega
  by_cases region1 : z < 6*u+8*v
  · have d0 := collision hz (i0_1 (u:=u) (v:=v)) (i0_4 (u:=u) (v:=v))
    omega
  have d0 := collision hz (i0_0 (u:=u) (v:=v)) (h0_1 (u:=u) (v:=v))
  have d1 := collision hz (i0_2 (u:=u) (v:=v)) (h1_2 (u:=u) (v:=v))
  have d2 := collision hz (h0_1 (u:=u) (v:=v)) (h1_1 (u:=u) (v:=v))
  have d3 := collision hz (i0_0 (u:=u) (v:=v)) (h0_4 (u:=u) (v:=v))
  have d4 := collision hz (i0_2 (u:=u) (v:=v)) (h0_6 (u:=u) (v:=v))
  have d5 := collision hz (i0_0 (u:=u) (v:=v)) (i0_5 (u:=u) (v:=v))
  omega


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

private theorem need_left (pos : 0<u+v) (same : passed S=H u v)
    (inside : ∀ s ∈ S, Allowed u v s) : 2*u+3*v ∈ S := by
  apply Classical.byContradiction; intro absent
  let n := 2*u+3*v
  have hn : n=2*u+3*v := rfl
  have hv := i0_1 (u:=u) (v:=v) (n) (by omega) (by omega)
  apply two_missing (n:=n) (k:=0) (j:=1) same (by omega) (by omega) (by decide)
  · rintro ⟨t,s,hs,hpos,ht,he⟩
    have shape := inside s hs
    simp only [Allowed,a,b] at shape
    have diff : s ≠ 2*u+3*v := by rintro rfl; exact absent hs
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by omega
    rcases loc with seg|seg|seg|seg
    · have tval := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      rcases shape with shape|shape <;> omega
    · have tval := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  · rintro ⟨t,s,hs,hpos,ht,he⟩
    have shape := inside s hs
    simp only [Allowed,a,b] at shape
    have diff : s ≠ 2*u+3*v := by rintro rfl; exact absent hs
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by omega
    rcases loc with seg|seg|seg|seg
    · have tval := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      rcases shape with shape|shape <;> omega
    · have tval := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega

private theorem need_right (pos : 0<u+v) (same : passed S=H u v)
    (inside : ∀ s ∈ S, Allowed u v s) : 3*u+4*v ∈ S := by
  apply Classical.byContradiction; intro absent
  let n := 7*u+10*v-1
  have hn : n=7*u+10*v-1 := rfl
  have hv := i0_3 (u:=u) (v:=v) (n) (by omega) (by omega)
  apply two_missing (n:=n) (k:=2) (j:=3) same (by omega) (by omega) (by decide)
  · rintro ⟨t,s,hs,hpos,ht,he⟩
    have shape := inside s hs
    simp only [Allowed,a,b] at shape
    have diff : s ≠ 3*u+4*v := by rintro rfl; exact absent hs
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by omega
    rcases loc with seg|seg|seg|seg
    · have tval := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      rcases shape with shape|shape <;> omega
    · have tval := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  · rintro ⟨t,s,hs,hpos,ht,he⟩
    have shape := inside s hs
    simp only [Allowed,a,b] at shape
    have diff : s ≠ 3*u+4*v := by rintro rfl; exact absent hs
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by omega
    rcases loc with seg|seg|seg|seg
    · have tval := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega

private theorem need_double (pos : 0<u+v) (same : passed S=H u v)
    (inside : ∀ s ∈ S, Allowed u v s) : 6*u+8*v ∈ S := by
  apply Classical.byContradiction; intro absent
  let n := 6*u+9*v
  have hn : n=6*u+9*v := rfl
  have hv := i0_3 (u:=u) (v:=v) (n) (by omega) (by omega)
  apply two_missing (n:=n) (k:=0) (j:=3) same (by omega) (by omega) (by decide)
  · rintro ⟨t,s,hs,hpos,ht,he⟩
    have shape := inside s hs
    simp only [Allowed,a,b] at shape
    have diff : s ≠ 6*u+8*v := by rintro rfl; exact absent hs
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by omega
    rcases loc with seg|seg|seg|seg
    · have tval := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      rcases shape with shape|shape <;> omega
    · have tval := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  · rintro ⟨t,s,hs,hpos,ht,he⟩
    have shape := inside s hs
    simp only [Allowed,a,b] at shape
    have diff : s ≠ 6*u+8*v := by rintro rfl; exact absent hs
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by omega
    rcases loc with seg|seg|seg|seg
    · have tval := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have tval := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega

theorem necessary {S : List Nat} {u v : Nat} (pos : 0<u+v) (positive : 0 ∉ S)
    (same : passed S = H u v) : Family S u v := by
  have inside := moves_within pos positive same
  exact ⟨need_left pos same inside,need_right pos same inside,(by rw [show 2*b u v=6*u+8*v by unfold b; omega]; exact need_double pos same inside),inside⟩

end Fibres
