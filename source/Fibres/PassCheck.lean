import Fibres.Words

namespace Fibres

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

variable {S : List Nat} {u v : Nat}

theorem check_i0_0 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 0 ≤ n) (rightEnd : n < 2*u+3*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have nodec0 : Down S (H u v) n 0 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    rcases shape with shape|shape <;> omega
  have no0 : ¬ Pass S (G S u v) (H u v) n 0 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec0 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (0 ≤ n ∧ n < 2*u+3*v) := by omega
      have seg := loc
      · rcases shape with shape|shape <;> omega
  rw [i0_0 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no0, ?_⟩
  intro j hj
  omega

theorem check_i0_1 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 2*u+3*v ≤ n) (rightEnd : n < 4*u+6*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (2*u+3*v ≤ n ∧ n < 4*u+6*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,i0_0 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (3*u+4*v ≤ n ∧ n < 5*u+7*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_0 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (2*u+3*v ≤ n ∧ n < 4*u+6*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g0_1 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec2 : Down S (H u v) n 2 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (0 ≤ t ∧ t < 2*u+3*v) := by rcases shape with shape|shape <;> omega
    have seg := loc
    · have hv := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no2 : ¬ Pass S (G S u v) (H u v) n 2 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec2 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (2*u+3*v ≤ n ∧ n < 4*u+6*v) := by omega
      have seg := loc
      · have hv := g0_1 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_1 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no2, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl <;> assumption

theorem check_i0_2 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 4*u+6*v ≤ n) (rightEnd : n < 6*u+9*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (3*u+4*v ≤ n ∧ n < 5*u+7*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_0 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    have : ¬ (6*u+8*v ≤ n ∧ n < 8*u+11*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_0 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (5*u+7*v ≤ n ∧ n < 6*u+8*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g0_3 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec1 : Down S (H u v) n 1 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg
    · have hv := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no1 : ¬ Pass S (G S u v) (H u v) n 1 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec1 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (4*u+6*v ≤ n ∧ n < 5*u+7*v) ∨ (5*u+7*v ≤ n ∧ n < 6*u+8*v) ∨ (6*u+8*v ≤ n ∧ n < 6*u+9*v) := by omega
      rcases loc with seg | seg | seg
      · have hv := g0_2 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g0_3 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g0_4 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_2 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no1, ?_⟩
  intro j hj
  have : j=0 := by omega
  rcases this with rfl <;> assumption

theorem check_i0_3 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 6*u+9*v ≤ n) (rightEnd : n < 7*u+10*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (6*u+8*v ≤ n ∧ n < 8*u+11*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_0 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (6*u+9*v ≤ n ∧ n < 8*u+12*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,i0_2 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    omega
  have yes2 : Pass S (G S u v) (H u v) n 2 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (5*u+7*v ≤ n ∧ n < 7*u+10*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_1 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes3 : Pass S (G S u v) (H u v) n 3 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (6*u+9*v ≤ n ∧ n < 7*u+10*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g0_5 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec4 : Down S (H u v) n 4 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no4 : ¬ Pass S (G S u v) (H u v) n 4 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec4 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (6*u+9*v ≤ n ∧ n < 7*u+10*v) := by omega
      have seg := loc
      · have hv := g0_5 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_3 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no4, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem check_i0_4 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 7*u+10*v ≤ n) (rightEnd : n < 8*u+11*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (6*u+8*v ≤ n ∧ n < 8*u+11*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_0 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (6*u+9*v ≤ n ∧ n < 8*u+12*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,i0_2 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (7*u+10*v ≤ n ∧ n < 9*u+13*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_2 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    have : ¬ (7*u+10*v ≤ n ∧ n < 8*u+11*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g0_6 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec2 : Down S (H u v) n 2 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (0 ≤ t ∧ t < 2*u+3*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg
    · have hv := i0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no2 : ¬ Pass S (G S u v) (H u v) n 2 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec2 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (7*u+10*v ≤ n ∧ n < 8*u+11*v) := by omega
      have seg := loc
      · have hv := g0_6 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_4 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no2, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl <;> assumption

theorem check_i0_5 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 8*u+11*v ≤ n) (rightEnd : n < 9*u+12*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have nodec0 : Down S (H u v) n 0 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no0 : ¬ Pass S (G S u v) (H u v) n 0 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec0 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (8*u+11*v ≤ n ∧ n < 8*u+12*v) ∨ (8*u+12*v ≤ n ∧ n < 9*u+12*v) := by omega
      rcases loc with seg | seg
      · have hv := g0_7 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g0_8 S (u:=u) (v:=v) (n) seg.1 seg.2
        split at hv <;> omega
  rw [i0_5 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no0, ?_⟩
  intro j hj
  omega

theorem check_i0_6 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 9*u+12*v ≤ n) (rightEnd : n < 9*u+13*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (9*u+12*v ≤ n ∧ n < 11*u+15*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g1_0 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (7*u+10*v ≤ n ∧ n < 9*u+13*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_2 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes2 : Pass S (G S u v) (H u v) n 2 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (8*u+11*v ≤ n ∧ n < 10*u+14*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_1 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    omega
  have nodec3 : Down S (H u v) n 3 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no3 : ¬ Pass S (G S u v) (H u v) n 3 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec3 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (9*u+12*v ≤ n ∧ n < 11*u+15*v) := by omega
      have seg := loc
      · have hv := g1_0 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_6 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no3, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

theorem check_i0_7 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 9*u+13*v ≤ n) (rightEnd : n < 10*u+14*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (9*u+12*v ≤ n ∧ n < 11*u+15*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g1_0 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec1 : Down S (H u v) n 1 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (2*u+3*v ≤ t ∧ t < 4*u+6*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) ∨ (7*u+10*v ≤ t ∧ t < 8*u+11*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := i0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_4 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no1 : ¬ Pass S (G S u v) (H u v) n 1 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec1 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (9*u+12*v ≤ n ∧ n < 11*u+15*v) := by omega
      have seg := loc
      · have hv := g1_0 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_7 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no1, ?_⟩
  intro j hj
  have : j=0 := by omega
  rcases this with rfl <;> assumption

theorem check_i0_8 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 10*u+14*v ≤ n) (rightEnd : n < 11*u+15*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (10*u+14*v ≤ n ∧ n < 11*u+15*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,i0_5 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (9*u+12*v ≤ n ∧ n < 11*u+15*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g1_0 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (10*u+14*v ≤ n ∧ n < 12*u+17*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_2 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    omega
  have yes2 : Pass S (G S u v) (H u v) n 2 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (10*u+14*v ≤ n ∧ n < 11*u+15*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_4 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have nodec3 : Down S (H u v) n 3 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (7*u+10*v ≤ t ∧ t < 8*u+11*v) ∨ (8*u+11*v ≤ t ∧ t < 9*u+12*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_4 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_5 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no3 : ¬ Pass S (G S u v) (H u v) n 3 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec3 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (9*u+12*v ≤ n ∧ n < 11*u+15*v) := by omega
      have seg := loc
      · have hv := g1_0 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [i0_8 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no3, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

theorem check_h0_0 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 11*u+15*v ≤ n) (rightEnd : n < 12*u+16*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (11*u+15*v ≤ n ∧ n < 12*u+16*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,i0_5 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (10*u+14*v ≤ n ∧ n < 12*u+17*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_2 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (11*u+16*v ≤ n ∧ n < 12*u+17*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,i0_7 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (11*u+15*v ≤ n ∧ n < 13*u+18*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g1_1 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec2 : Down S (H u v) n 2 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (8*u+11*v ≤ t ∧ t < 9*u+12*v) ∨ (9*u+12*v ≤ t ∧ t < 9*u+13*v) ∨ (9*u+13*v ≤ t ∧ t < 10*u+14*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_5 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_6 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_7 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no2 : ¬ Pass S (G S u v) (H u v) n 2 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec2 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (11*u+15*v ≤ n ∧ n < 13*u+18*v) := by omega
      have seg := loc
      · have hv := g1_1 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h0_0 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no2, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl <;> assumption

theorem check_h0_1 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 12*u+16*v ≤ n) (rightEnd : n < 14*u+19*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have nodec0 : Down S (H u v) n 0 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (4*u+6*v ≤ t ∧ t < 6*u+9*v) ∨ (6*u+9*v ≤ t ∧ t < 7*u+10*v) ∨ (7*u+10*v ≤ t ∧ t < 8*u+11*v) ∨ (9*u+12*v ≤ t ∧ t < 9*u+13*v) ∨ (9*u+13*v ≤ t ∧ t < 10*u+14*v) ∨ (10*u+14*v ≤ t ∧ t < 11*u+15*v) ∨ (11*u+15*v ≤ t ∧ t < 12*u+16*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg | seg | seg | seg
    · have hv := i0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_4 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_6 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_7 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_8 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no0 : ¬ Pass S (G S u v) (H u v) n 0 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec0 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (11*u+15*v ≤ n ∧ n < 13*u+18*v) ∨ (13*u+18*v ≤ n ∧ n < 14*u+19*v) := by omega
      rcases loc with seg | seg
      · have hv := g1_1 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g1_2 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h0_1 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no0, ?_⟩
  intro j hj
  omega

theorem check_h0_2 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 14*u+19*v ≤ n) (rightEnd : n < 15*u+21*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (14*u+19*v ≤ n ∧ n < 15*u+20*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_5 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (14*u+19*v ≤ n ∧ n < 16*u+22*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h0_1 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (15*u+20*v ≤ n ∧ n < 17*u+23*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,h0_1 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    have : ¬ (14*u+19*v ≤ n ∧ n < 15*u+20*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g1_3 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec1 : Down S (H u v) n 1 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (8*u+11*v ≤ t ∧ t < 9*u+12*v) ∨ (9*u+12*v ≤ t ∧ t < 9*u+13*v) ∨ (11*u+15*v ≤ t ∧ t < 12*u+16*v) ∨ (12*u+16*v ≤ t ∧ t < 14*u+19*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg
    · have hv := i0_5 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_6 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no1 : ¬ Pass S (G S u v) (H u v) n 1 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec1 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (14*u+19*v ≤ n ∧ n < 15*u+20*v) ∨ (15*u+20*v ≤ n ∧ n < 15*u+21*v) := by omega
      rcases loc with seg | seg
      · have hv := g1_3 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g1_4 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h0_2 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no1, ?_⟩
  intro j hj
  have : j=0 := by omega
  rcases this with rfl <;> assumption

theorem check_h0_3 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 15*u+21*v ≤ n) (rightEnd : n < 17*u+23*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (14*u+19*v ≤ n ∧ n < 16*u+22*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h0_1 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (15*u+20*v ≤ n ∧ n < 17*u+23*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,h0_1 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (15*u+21*v ≤ n ∧ n < 16*u+22*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,i0_7 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (16*u+22*v ≤ n ∧ n < 17*u+24*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h0_2 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (16*u+22*v ≤ n ∧ n < 17*u+23*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g1_6 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec2 : Down S (H u v) n 2 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (9*u+13*v ≤ t ∧ t < 10*u+14*v) ∨ (10*u+14*v ≤ t ∧ t < 11*u+15*v) ∨ (12*u+16*v ≤ t ∧ t < 14*u+19*v) ∨ (14*u+19*v ≤ t ∧ t < 15*u+21*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg
    · have hv := i0_7 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := i0_8 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no2 : ¬ Pass S (G S u v) (H u v) n 2 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec2 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (15*u+21*v ≤ n ∧ n < 16*u+22*v) ∨ (16*u+22*v ≤ n ∧ n < 17*u+23*v) := by omega
      rcases loc with seg | seg
      · have hv := g1_5 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g1_6 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h0_3 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no2, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl <;> assumption

theorem check_h0_4 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 17*u+23*v ≤ n) (rightEnd : n < 18*u+24*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have nodec0 : Down S (H u v) n 0 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (11*u+15*v ≤ t ∧ t < 12*u+16*v) ∨ (14*u+19*v ≤ t ∧ t < 15*u+21*v) ∨ (15*u+21*v ≤ t ∧ t < 17*u+23*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := h0_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no0 : ¬ Pass S (G S u v) (H u v) n 0 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec0 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (17*u+23*v ≤ n ∧ n < 17*u+24*v) ∨ (17*u+24*v ≤ n ∧ n < 18*u+24*v) := by omega
      rcases loc with seg | seg
      · have hv := g1_7 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g1_8 S (u:=u) (v:=v) (n) seg.1 seg.2
        split at hv <;> omega
  rw [h0_4 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no0, ?_⟩
  intro j hj
  omega

theorem check_h0_5 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 18*u+24*v ≤ n) (rightEnd : n < 18*u+25*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (18*u+24*v ≤ n ∧ n < 20*u+27*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,h0_1 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (18*u+24*v ≤ n ∧ n < 20*u+27*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g2_0 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (17*u+23*v ≤ n ∧ n < 18*u+25*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,h0_2 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes2 : Pass S (G S u v) (H u v) n 2 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (17*u+24*v ≤ n ∧ n < 19*u+26*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h0_3 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    omega
  have nodec3 : Down S (H u v) n 3 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (12*u+16*v ≤ t ∧ t < 14*u+19*v) ∨ (14*u+19*v ≤ t ∧ t < 15*u+21*v) ∨ (15*u+21*v ≤ t ∧ t < 17*u+23*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := h0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no3 : ¬ Pass S (G S u v) (H u v) n 3 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec3 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (18*u+24*v ≤ n ∧ n < 20*u+27*v) := by omega
      have seg := loc
      · have hv := g2_0 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h0_5 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no3, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

theorem check_h0_6 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 18*u+25*v ≤ n) (rightEnd : n < 20*u+27*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (18*u+24*v ≤ n ∧ n < 20*u+27*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,h0_1 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (19*u+26*v ≤ n ∧ n < 20*u+27*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h0_4 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (18*u+24*v ≤ n ∧ n < 20*u+27*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g2_0 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec1 : Down S (H u v) n 1 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (12*u+16*v ≤ t ∧ t < 14*u+19*v) ∨ (15*u+21*v ≤ t ∧ t < 17*u+23*v) ∨ (17*u+23*v ≤ t ∧ t < 18*u+24*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := h0_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_4 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no1 : ¬ Pass S (G S u v) (H u v) n 1 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec1 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (18*u+24*v ≤ n ∧ n < 20*u+27*v) := by omega
      have seg := loc
      · have hv := g2_0 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h0_6 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no1, ?_⟩
  intro j hj
  have : j=0 := by omega
  rcases this with rfl <;> assumption

theorem check_h1_0 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 20*u+27*v ≤ n) (rightEnd : n < 21*u+28*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (20*u+27*v ≤ n ∧ n < 21*u+28*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,h0_4 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (20*u+27*v ≤ n ∧ n < 21*u+29*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,h0_2 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (20*u+28*v ≤ n ∧ n < 22*u+30*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h0_6 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (20*u+27*v ≤ n ∧ n < 22*u+30*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g2_1 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec2 : Down S (H u v) n 2 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (14*u+19*v ≤ t ∧ t < 15*u+21*v) ∨ (17*u+23*v ≤ t ∧ t < 18*u+24*v) ∨ (18*u+24*v ≤ t ∧ t < 18*u+25*v) ∨ (18*u+25*v ≤ t ∧ t < 20*u+27*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg
    · have hv := h0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_4 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_5 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_6 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no2 : ¬ Pass S (G S u v) (H u v) n 2 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec2 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (20*u+27*v ≤ n ∧ n < 22*u+30*v) := by omega
      have seg := loc
      · have hv := g2_1 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h1_0 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no2, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl <;> assumption

theorem check_h1_1 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 21*u+28*v ≤ n) (rightEnd : n < 23*u+31*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have nodec0 : Down S (H u v) n 0 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (14*u+19*v ≤ t ∧ t < 15*u+21*v) ∨ (15*u+21*v ≤ t ∧ t < 17*u+23*v) ∨ (18*u+24*v ≤ t ∧ t < 18*u+25*v) ∨ (18*u+25*v ≤ t ∧ t < 20*u+27*v) ∨ (20*u+27*v ≤ t ∧ t < 21*u+28*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg | seg
    · have hv := h0_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_5 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_6 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no0 : ¬ Pass S (G S u v) (H u v) n 0 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec0 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (20*u+27*v ≤ n ∧ n < 22*u+30*v) ∨ (22*u+30*v ≤ n ∧ n < 23*u+31*v) := by omega
      rcases loc with seg | seg
      · have hv := g2_1 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g2_2 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h1_1 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no0, ?_⟩
  intro j hj
  omega

theorem check_h1_2 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 23*u+31*v ≤ n) (rightEnd : n < 24*u+33*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (23*u+31*v ≤ n ∧ n < 24*u+32*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,h0_4 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (23*u+31*v ≤ n ∧ n < 25*u+34*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h1_1 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (24*u+32*v ≤ n ∧ n < 26*u+35*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,h1_1 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    have : ¬ (23*u+31*v ≤ n ∧ n < 24*u+32*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g2_3 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec1 : Down S (H u v) n 1 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (17*u+23*v ≤ t ∧ t < 18*u+24*v) ∨ (18*u+24*v ≤ t ∧ t < 18*u+25*v) ∨ (20*u+27*v ≤ t ∧ t < 21*u+28*v) ∨ (21*u+28*v ≤ t ∧ t < 23*u+31*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg | seg
    · have hv := h0_4 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h0_5 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no1 : ¬ Pass S (G S u v) (H u v) n 1 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec1 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (23*u+31*v ≤ n ∧ n < 24*u+32*v) ∨ (24*u+32*v ≤ n ∧ n < 24*u+33*v) := by omega
      rcases loc with seg | seg
      · have hv := g2_3 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g2_4 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h1_2 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no1, ?_⟩
  intro j hj
  have : j=0 := by omega
  rcases this with rfl <;> assumption

theorem check_h1_3 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 24*u+33*v ≤ n) (rightEnd : n < 26*u+35*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have yes0 : Pass S (G S u v) (H u v) n 0 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (23*u+31*v ≤ n ∧ n < 25*u+34*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h1_1 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (24*u+32*v ≤ n ∧ n < 26*u+35*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(3*u+4*v),3*u+4*v,F.right,by omega,by omega,h1_1 (u:=u) (v:=v) (n-(3*u+4*v)) (by omega) (by omega)⟩
    omega
  have yes1 : Pass S (G S u v) (H u v) n 1 := by
    apply Classical.byContradiction; intro miss
    have : ¬ (24*u+33*v ≤ n ∧ n < 26*u+35*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(6*u+8*v),6*u+8*v,(show 6*u+8*v ∈ S by rw [show 6*u+8*v=2*b u v by unfold b; omega]; exact F.double),by omega,by omega,h0_6 (u:=u) (v:=v) (n-(6*u+8*v)) (by omega) (by omega)⟩
    have : ¬ (25*u+34*v ≤ n ∧ n < 26*u+36*v) := by
      rintro ⟨hl,hr⟩; apply miss
      left
      exact ⟨n-(2*u+3*v),2*u+3*v,F.left,by omega,by omega,h1_2 (u:=u) (v:=v) (n-(2*u+3*v)) (by omega) (by omega)⟩
    have : ¬ (25*u+34*v ≤ n ∧ n < 26*u+35*v) := by
      rintro ⟨hl,hr⟩; apply miss
      right
      exact ⟨⟨a u v,F.left,by unfold a; omega,by unfold a; omega⟩,g2_6 S (u:=u) (v:=v) (n) hl hr⟩
    omega
  have nodec2 : Down S (H u v) n 2 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (18*u+25*v ≤ t ∧ t < 20*u+27*v) ∨ (21*u+28*v ≤ t ∧ t < 23*u+31*v) ∨ (23*u+31*v ≤ t ∧ t < 24*u+33*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := h0_6 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_1 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no2 : ¬ Pass S (G S u v) (H u v) n 2 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec2 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (24*u+33*v ≤ n ∧ n < 25*u+34*v) ∨ (25*u+34*v ≤ n ∧ n < 26*u+35*v) := by omega
      rcases loc with seg | seg
      · have hv := g2_5 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g2_6 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
  rw [h1_3 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no2, ?_⟩
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl | rfl <;> assumption

theorem check_h1_4 (F : Family S u v) (pos : 0<u+v) (n : Nat)
    (leftEnd : 26*u+35*v ≤ n) (rightEnd : n < 27*u+36*v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  have nodec0 : Down S (H u v) n 0 → False := by
    rintro ⟨t,s,hs,hpos,ht,htv⟩
    have shape := F.within s hs
    simp only [Allowed,a,b] at shape
    have loc : (20*u+27*v ≤ t ∧ t < 21*u+28*v) ∨ (23*u+31*v ≤ t ∧ t < 24*u+33*v) ∨ (24*u+33*v ≤ t ∧ t < 26*u+35*v) := by rcases shape with shape|shape <;> omega
    rcases loc with seg | seg | seg
    · have hv := h1_0 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_2 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
    · have hv := h1_3 (u:=u) (v:=v) (t) seg.1 seg.2
      omega
  have no0 : ¬ Pass S (G S u v) (H u v) n 0 := by
    rintro (hs | ⟨ha,he⟩)
    · exact nodec0 hs
    · obtain ⟨s,hs,_,hn⟩ := ha
      have shape := F.within s hs
      simp only [Allowed,a,b] at shape
      have loc : (26*u+35*v ≤ n ∧ n < 26*u+36*v) ∨ (26*u+36*v ≤ n ∧ n < 27*u+36*v) := by omega
      rcases loc with seg | seg
      · have hv := g2_7 S (u:=u) (v:=v) (n) seg.1 seg.2
        omega
      · have hv := g2_8 S (u:=u) (v:=v) (n) seg.1 seg.2
        split at hv <;> omega
  rw [h1_4 (u:=u) (v:=v) (n) leftEnd (by omega)]
  refine ⟨no0, ?_⟩
  intro j hj
  omega

theorem pass_local (F : Family S u v) (pos : 0<u+v) (n : Nat) (hn : n<3*p u v) :
    IsMex (Pass S (G S u v) (H u v) n) (H u v n) := by
  unfold p at hn
  by_cases hi0_0 : n < 2*u+3*v
  · exact check_i0_0 F pos n (by omega) (by omega)
  by_cases hi0_1 : n < 4*u+6*v
  · exact check_i0_1 F pos n (by omega) (by omega)
  by_cases hi0_2 : n < 6*u+9*v
  · exact check_i0_2 F pos n (by omega) (by omega)
  by_cases hi0_3 : n < 7*u+10*v
  · exact check_i0_3 F pos n (by omega) (by omega)
  by_cases hi0_4 : n < 8*u+11*v
  · exact check_i0_4 F pos n (by omega) (by omega)
  by_cases hi0_5 : n < 9*u+12*v
  · exact check_i0_5 F pos n (by omega) (by omega)
  by_cases hi0_6 : n < 9*u+13*v
  · exact check_i0_6 F pos n (by omega) (by omega)
  by_cases hi0_7 : n < 10*u+14*v
  · exact check_i0_7 F pos n (by omega) (by omega)
  by_cases hi0_8 : n < 11*u+15*v
  · exact check_i0_8 F pos n (by omega) (by omega)
  by_cases hh0_0 : n < 12*u+16*v
  · exact check_h0_0 F pos n (by omega) (by omega)
  by_cases hh0_1 : n < 14*u+19*v
  · exact check_h0_1 F pos n (by omega) (by omega)
  by_cases hh0_2 : n < 15*u+21*v
  · exact check_h0_2 F pos n (by omega) (by omega)
  by_cases hh0_3 : n < 17*u+23*v
  · exact check_h0_3 F pos n (by omega) (by omega)
  by_cases hh0_4 : n < 18*u+24*v
  · exact check_h0_4 F pos n (by omega) (by omega)
  by_cases hh0_5 : n < 18*u+25*v
  · exact check_h0_5 F pos n (by omega) (by omega)
  by_cases hh0_6 : n < 20*u+27*v
  · exact check_h0_6 F pos n (by omega) (by omega)
  by_cases hh1_0 : n < 21*u+28*v
  · exact check_h1_0 F pos n (by omega) (by omega)
  by_cases hh1_1 : n < 23*u+31*v
  · exact check_h1_1 F pos n (by omega) (by omega)
  by_cases hh1_2 : n < 24*u+33*v
  · exact check_h1_2 F pos n (by omega) (by omega)
  by_cases hh1_3 : n < 26*u+35*v
  · exact check_h1_3 F pos n (by omega) (by omega)
  by_cases hh1_4 : n < 27*u+36*v
  · exact check_h1_4 F pos n (by omega) (by omega)
  omega

end Fibres
