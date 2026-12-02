import Fibres.Game

namespace Fibres

-- d = u+v and e = v in the manuscript. The two endpoint rays are included.
abbrev a (u v : Nat) := 2*u+3*v
abbrev b (u v : Nat) := 3*u+4*v
abbrev p (u v : Nat) := 9*u+12*v
abbrev start (u v : Nat) := 11*u+15*v
def Allowed (u v s : Nat) := (a u v ≤ s ∧ s ≤ b u v) ∨ s=2*b u v
structure Family (S : List Nat) (u v : Nat) : Prop where
  left : a u v ∈ S
  right : b u v ∈ S
  double : 2*b u v ∈ S
  within : ∀ s ∈ S, Allowed u v s

def Hit (S : List Nat) (u v r : Nat) :=
  ∃ s ∈ S, 2*b u v+s ≤ r ∧ r < 3*a u v+s
instance (S : List Nat) (u v r : Nat) : Decidable (Hit S u v r) :=
  inferInstanceAs (Decidable (∃ s ∈ S, 2*b u v+s ≤ r ∧ r < 3*a u v+s))

def plainWord (S : List Nat) (u v r : Nat) : Nat :=
  if r < 2*u+3*v then 0 else
  if r < 4*u+6*v then 1 else
  if r < 5*u+7*v then 2 else
  if r < 6*u+8*v then 0 else
  if r < 6*u+9*v then 2 else
  if r < 7*u+10*v then 3 else
  if r < 8*u+11*v then 1 else
  if r < 8*u+12*v then 3 else
  (if Hit S u v (r) then 4 else 2)

def initialWord (u v r : Nat) : Nat :=
  if r < 2*u+3*v then 0 else
  if r < 4*u+6*v then 2 else
  if r < 6*u+9*v then 1 else
  if r < 7*u+10*v then 4 else
  if r < 8*u+11*v then 2 else
  if r < 9*u+12*v then 0 else
  if r < 9*u+13*v then 3 else
  if r < 10*u+14*v then 1 else
  3

def tailWord (u v r : Nat) : Nat :=
  if r < u+v then 2 else
  if r < 3*u+4*v then 0 else
  if r < 4*u+6*v then 1 else
  if r < 6*u+8*v then 2 else
  if r < 7*u+9*v then 0 else
  if r < 7*u+10*v then 3 else
  1

def G (S : List Nat) (u v n : Nat) := plainWord S u v (n % p u v)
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


theorem g0_0 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 0 ≤ n) (hr : n < 2*u+3*v) : G S u v n = 0 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_1 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 2*u+3*v ≤ n) (hr : n < 4*u+6*v) : G S u v n = 1 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_2 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 4*u+6*v ≤ n) (hr : n < 5*u+7*v) : G S u v n = 2 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_3 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 5*u+7*v ≤ n) (hr : n < 6*u+8*v) : G S u v n = 0 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_4 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 6*u+8*v ≤ n) (hr : n < 6*u+9*v) : G S u v n = 2 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_5 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 6*u+9*v ≤ n) (hr : n < 7*u+10*v) : G S u v n = 3 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_6 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 7*u+10*v ≤ n) (hr : n < 8*u+11*v) : G S u v n = 1 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_7 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 8*u+11*v ≤ n) (hr : n < 8*u+12*v) : G S u v n = 3 := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g0_8 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 8*u+12*v ≤ n) (hr : n < 9*u+12*v) : G S u v n = (if Hit S u v (n-(0)) then 4 else 2) := by
  unfold G
  have hrp := rep n (0) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  rw [show (0)+0*(9*u+12*v) = 0 by omega]
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_0 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 9*u+12*v ≤ n) (hr : n < 11*u+15*v) : G S u v n = 0 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_1 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 11*u+15*v ≤ n) (hr : n < 13*u+18*v) : G S u v n = 1 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_2 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 13*u+18*v ≤ n) (hr : n < 14*u+19*v) : G S u v n = 2 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_3 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 14*u+19*v ≤ n) (hr : n < 15*u+20*v) : G S u v n = 0 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_4 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 15*u+20*v ≤ n) (hr : n < 15*u+21*v) : G S u v n = 2 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_5 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 15*u+21*v ≤ n) (hr : n < 16*u+22*v) : G S u v n = 3 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_6 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 16*u+22*v ≤ n) (hr : n < 17*u+23*v) : G S u v n = 1 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_7 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 17*u+23*v ≤ n) (hr : n < 17*u+24*v) : G S u v n = 3 := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g1_8 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 17*u+24*v ≤ n) (hr : n < 18*u+24*v) : G S u v n = (if Hit S u v (n-(9*u+12*v)) then 4 else 2) := by
  unfold G
  have hrp := rep n (0) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  rw [show (0)+1*(9*u+12*v) = 9*u+12*v by omega]
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_0 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 18*u+24*v ≤ n) (hr : n < 20*u+27*v) : G S u v n = 0 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_1 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 20*u+27*v ≤ n) (hr : n < 22*u+30*v) : G S u v n = 1 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_2 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 22*u+30*v ≤ n) (hr : n < 23*u+31*v) : G S u v n = 2 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_3 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 23*u+31*v ≤ n) (hr : n < 24*u+32*v) : G S u v n = 0 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_4 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 24*u+32*v ≤ n) (hr : n < 24*u+33*v) : G S u v n = 2 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_5 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 24*u+33*v ≤ n) (hr : n < 25*u+34*v) : G S u v n = 3 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_6 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 25*u+34*v ≤ n) (hr : n < 26*u+35*v) : G S u v n = 1 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_7 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 26*u+35*v ≤ n) (hr : n < 26*u+36*v) : G S u v n = 3 := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem g2_8 (S : List Nat) {u v : Nat} (n : Nat)
    (hl : 26*u+36*v ≤ n) (hr : n < 27*u+36*v) : G S u v n = (if Hit S u v (n-(18*u+24*v)) then 4 else 2) := by
  unfold G
  have hrp := rep n (0) 2 (p u v) (by unfold p; omega) (by unfold p; omega)
  simp only [Nat.sub_zero] at hrp
  rw [hrp]
  unfold plainWord
  unfold p at *
  rw [show (0)+2*(9*u+12*v) = 18*u+24*v by omega]
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_0 {u v : Nat} (n : Nat)
    (_hl : 0 ≤ n) (hr : n < 2*u+3*v) : H u v n = 0 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_1 {u v : Nat} (n : Nat)
    (hl : 2*u+3*v ≤ n) (hr : n < 4*u+6*v) : H u v n = 2 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_2 {u v : Nat} (n : Nat)
    (hl : 4*u+6*v ≤ n) (hr : n < 6*u+9*v) : H u v n = 1 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_3 {u v : Nat} (n : Nat)
    (hl : 6*u+9*v ≤ n) (hr : n < 7*u+10*v) : H u v n = 4 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_4 {u v : Nat} (n : Nat)
    (hl : 7*u+10*v ≤ n) (hr : n < 8*u+11*v) : H u v n = 2 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_5 {u v : Nat} (n : Nat)
    (hl : 8*u+11*v ≤ n) (hr : n < 9*u+12*v) : H u v n = 0 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_6 {u v : Nat} (n : Nat)
    (hl : 9*u+12*v ≤ n) (hr : n < 9*u+13*v) : H u v n = 3 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_7 {u v : Nat} (n : Nat)
    (hl : 9*u+13*v ≤ n) (hr : n < 10*u+14*v) : H u v n = 1 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem i0_8 {u v : Nat} (n : Nat)
    (hl : 10*u+14*v ≤ n) (hr : n < 11*u+15*v) : H u v n = 3 := by
  rw [H,if_pos (by unfold start; omega)]
  unfold initialWord
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_0 {u v : Nat} (n : Nat)
    (hl : 11*u+15*v ≤ n) (hr : n < 12*u+16*v) : H u v n = 2 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_1 {u v : Nat} (n : Nat)
    (hl : 12*u+16*v ≤ n) (hr : n < 14*u+19*v) : H u v n = 0 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_2 {u v : Nat} (n : Nat)
    (hl : 14*u+19*v ≤ n) (hr : n < 15*u+21*v) : H u v n = 1 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_3 {u v : Nat} (n : Nat)
    (hl : 15*u+21*v ≤ n) (hr : n < 17*u+23*v) : H u v n = 2 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_4 {u v : Nat} (n : Nat)
    (hl : 17*u+23*v ≤ n) (hr : n < 18*u+24*v) : H u v n = 0 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_5 {u v : Nat} (n : Nat)
    (hl : 18*u+24*v ≤ n) (hr : n < 18*u+25*v) : H u v n = 3 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h0_6 {u v : Nat} (n : Nat)
    (hl : 18*u+25*v ≤ n) (hr : n < 20*u+27*v) : H u v n = 1 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 0 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_0 {u v : Nat} (n : Nat)
    (hl : 20*u+27*v ≤ n) (hr : n < 21*u+28*v) : H u v n = 2 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_1 {u v : Nat} (n : Nat)
    (hl : 21*u+28*v ≤ n) (hr : n < 23*u+31*v) : H u v n = 0 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_2 {u v : Nat} (n : Nat)
    (hl : 23*u+31*v ≤ n) (hr : n < 24*u+33*v) : H u v n = 1 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_3 {u v : Nat} (n : Nat)
    (hl : 24*u+33*v ≤ n) (hr : n < 26*u+35*v) : H u v n = 2 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_4 {u v : Nat} (n : Nat)
    (hl : 26*u+35*v ≤ n) (hr : n < 27*u+36*v) : H u v n = 0 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_5 {u v : Nat} (n : Nat)
    (hl : 27*u+36*v ≤ n) (hr : n < 27*u+37*v) : H u v n = 3 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

theorem h1_6 {u v : Nat} (n : Nat)
    (hl : 27*u+37*v ≤ n) (hr : n < 29*u+39*v) : H u v n = 1 := by
  rw [H,if_neg (by unfold start; omega)]
  have hrp := rep n (11*u+15*v) 1 (p u v) (by unfold p; omega) (by unfold p; omega)
  rw [hrp]
  unfold tailWord
  unfold p at *
  repeat first | rfl | (exfalso; solve | omega) | split

end Fibres
