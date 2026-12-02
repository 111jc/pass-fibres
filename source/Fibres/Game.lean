import Std

/-! Normal play with one shared pass, available exactly at nonterminal heaps.
The elementary list-mex scan follows the local WallSink project. -/
namespace Fibres

def IsMex (Q : Nat → Prop) (v : Nat) := ¬ Q v ∧ ∀ k, k < v → Q k

theorem mex_unique {Q : Nat → Prop} {v w} (hv : IsMex Q v) (hw : IsMex Q w) :
    v = w := by
  by_cases h : v < w
  · exact False.elim (hv.1 (hw.2 _ h))
  by_cases h' : w < v
  · exact False.elim (hw.1 (hv.2 _ h'))
  omega

private def scan (xs : List Nat) (k : Nat) : Nat → Nat
  | 0 => k
  | f+1 => if k ∈ xs then scan xs (k+1) f else k

private theorem scan_spec (xs : List Nat) (k f : Nat) (he : k+f ∉ xs) :
    scan xs k f ∉ xs ∧ ∀ j, k ≤ j → j < scan xs k f → j ∈ xs := by
  induction f generalizing k with
  | zero => simp_all [scan]; omega
  | succ f ih =>
    by_cases hk : k ∈ xs
    · rw [scan, if_pos hk]
      have h := ih (k+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he)
      exact ⟨h.1, fun j hj hlt => by
        by_cases h' : j=k
        · simpa [h'] using hk
        · exact h.2 j (by omega) hlt⟩
    · simp [scan,hk]; omega

private theorem le_sum {xs : List Nat} {k} (h : k ∈ xs) : k ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl|h
    · omega
    · have := ih h; omega

noncomputable def mex (xs : List Nat) := scan xs 0 (xs.sum+1)

theorem mex_spec (xs : List Nat) : IsMex (fun x => x ∈ xs) (mex xs) := by
  have h := scan_spec xs 0 (xs.sum+1) (by intro h; have := le_sum h; omega)
  exact ⟨h.1, fun k hk => h.2 k (Nat.zero_le _) hk⟩

noncomputable def options (S : List Nat) (f : Nat → Nat) (n : Nat) :=
  S.filterMap fun s => if 0<s ∧ s≤n then some (f (n-s)) else none

def Down (S : List Nat) (f : Nat → Nat) (n k : Nat) :=
  ∃ t s, s ∈ S ∧ 0<s ∧ t+s=n ∧ f t=k

def Active (S : List Nat) (n : Nat) := ∃ s ∈ S, 0<s ∧ s≤n

instance (S : List Nat) (n : Nat) : Decidable (Active S n) :=
  inferInstanceAs (Decidable (∃ s ∈ S, 0<s ∧ s≤n))

def Pass (S : List Nat) (g h : Nat → Nat) (n k : Nat) :=
  Down S h n k ∨ (Active S n ∧ g n=k)

def Solves (S : List Nat) (g h : Nat → Nat) :=
  (∀ n, IsMex (Down S g n) (g n)) ∧ (∀ n, IsMex (Pass S g h n) (h n))

private theorem options_iff (S : List Nat) (f : Nat → Nat) (n k : Nat) :
    k ∈ options S f n ↔ Down S f n k := by
  simp only [options,List.mem_filterMap,Down]
  constructor
  · rintro ⟨s,hs,hv⟩
    split at hv <;> simp_all
    rename_i hg
    exact ⟨n-s,s,hs,by omega,by omega,by simpa using hv⟩
  · rintro ⟨t,s,hs,hpos,he,hv⟩
    exact ⟨s,hs,by simp [hpos,show s≤n by omega,show n-s=t by omega,hv]⟩

noncomputable def ordinary (S : List Nat) (n : Nat) : Nat :=
  mex (S.filterMap fun s =>
    if _h : 0<s ∧ s≤n then some (ordinary S (n-s)) else none)
termination_by n
decreasing_by omega

noncomputable def passed (S : List Nat) (n : Nat) : Nat :=
  mex ((if Active S n then [ordinary S n] else []) ++
    S.filterMap fun s => if _h : 0<s ∧ s≤n then some (passed S (n-s)) else none)
termination_by n
decreasing_by omega

theorem actual (S : List Nat) : Solves S (ordinary S) (passed S) := by
  constructor
  · intro n
    conv => arg 2; rw [ordinary]
    exact (by simpa only [IsMex,options_iff] using mex_spec (options S (ordinary S) n) :
      IsMex (Down S (ordinary S) n) (mex (options S (ordinary S) n)))
  · intro n
    conv => arg 2; rw [passed]
    change IsMex _ (mex ((if Active S n then [ordinary S n] else []) ++ options S (passed S) n))
    have h := mex_spec ((if Active S n then [ordinary S n] else []) ++ options S (passed S) n)
    by_cases ha : Active S n <;> simpa [IsMex,ha,Pass,options_iff,or_comm,eq_comm] using h

theorem solution_unique {S g h g' h'} (one : Solves S g h) (two : Solves S g' h') :
    g = g' ∧ h = h' := by
  suffices all : ∀ n, g n=g' n ∧ h n=h' n from
    ⟨funext (fun n => (all n).1), funext (fun n => (all n).2)⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have transport (f f' : Nat → Nat) (he : ∀ t, t<n → f t=f' t) :
        Down S f n = Down S f' n := by
      funext k; apply propext; constructor <;> rintro ⟨t,s,hs,hp,ht,hv⟩
      · exact ⟨t,s,hs,hp,ht,(he t (by omega)).symm.trans hv⟩
      · exact ⟨t,s,hs,hp,ht,(he t (by omega)).trans hv⟩
    have eg := transport g g' (fun t ht => (ih t ht).1)
    have eh := transport h h' (fun t ht => (ih t ht).2)
    have gg := mex_unique (eg ▸ one.1 n) (two.1 n)
    have ep : Pass S g h n = Pass S g' h' n := by funext k; simp only [Pass,eh,gg]
    exact ⟨gg,mex_unique (ep ▸ one.2 n) (two.2 n)⟩

/-- A finite prefix of two periodic recurrences suffices. -/
theorem extend_window {S : List Nat} {g h : Nat → Nat} {p N M bound : Nat}
    (hp : 0<p) (hb : N+M+p≤bound) (ms : ∀ s ∈ S, s≤M)
    (gp : ∀ t, N≤t → g (t+p)=g t) (hp' : ∀ t, N≤t → h (t+p)=h t)
    (localOK : ∀ n, n<bound → IsMex (Down S g n) (g n) ∧ IsMex (Pass S g h n) (h n)) :
    Solves S g h := by
  suffices all : ∀ n, IsMex (Down S g n) (g n) ∧ IsMex (Pass S g h n) (h n) from
    ⟨fun n => (all n).1,fun n => (all n).2⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<bound
    · exact localOK n hn
    let j := n-p
    have hj : j+p=n := by dsimp [j]; omega
    have hN : N≤j := by omega
    have liftDown (f : Nat → Nat) (per : ∀ t, N≤t → f (t+p)=f t) :
        Down S f n = Down S f j := by
      funext k; apply propext; constructor <;> rintro ⟨t,s,hs,hpos,he,hv⟩
      · have hm := ms s hs
        have he' : t-p+p=t := by omega
        exact ⟨t-p,s,hs,hpos,by omega,by rw [←per (t-p) (by omega),he']; exact hv⟩
      · have hm := ms s hs
        exact ⟨t+p,s,hs,hpos,by omega,by rw [per t (by omega)]; exact hv⟩
    have act : Active S n ↔ Active S j := by
      constructor <;> rintro ⟨s,hs,hpos,hle⟩
      · have := ms s hs; exact ⟨s,hs,hpos,by omega⟩
      · exact ⟨s,hs,hpos,by omega⟩
    have ge : g n=g j := hj ▸ gp j hN
    have he : h n=h j := hj ▸ hp' j hN
    have ep : Pass S g h n = Pass S g h j := by funext k; simp only [Pass,liftDown h hp',act,ge]
    simpa only [ep,liftDown g gp,ge,he] using
      (show IsMex (Down S g j) (g j) ∧ IsMex (Pass S g h j) (h j) from ih j (by omega))

end Fibres




