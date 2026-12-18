import Game
open Finset
namespace Hunt
-- Live ranks in increasing order. The middle block still has its lie.
def Fits (p : State) (f : ℕ → ℕ) (l a r : ℕ) :=
  ∀ s, 0 < p s → ∃ (hs : s.Nonempty) (i : ℕ), i < l+a+r ∧ s.max' hs = f i ∧
      p s ≤ if l ≤ i ∧ i < l+a then 2 else 1
def Wins (d l a r : ℕ) := ∀ p f, StrictMono f → Fits p f l a r → Can d p

lemma cut {d l a r x y z : ℕ} (xl : x ≤ l) (ya : y ≤ a) (zr : z ≤ r)
    (ord : (x = l ∨ y = 0) ∧ (y = a ∨ z = 0) ∧ (x = l ∨ z = 0))
    (pos : 0 < x+y+z)
    (left : Wins d x y (a-y+z)) (right : Wins d (l-x+y) (a-y) (r-z)) :
    Wins (d+1) l a r := by
  intro p f mf fit
  let t := x+y+z
  let q : Pool := fun i => decide (f t ≤ i)
  have legal : q 0 = false := by
    have : 0 < f t := Nat.zero_le _ |>.trans_lt (mf pos)
    simp [q,this.ne']
  have test : ∀ s (hs : s.Nonempty) i, s.max' hs = f i → (hit q s = true ↔ t ≤ i) := by
    intro s hs i e
    rw [hits]
    constructor
    · rintro ⟨j,hj,hq⟩
      apply mf.le_iff_le.mp
      rw [← e]
      exact le_trans (of_decide_eq_true hq) (le_max' s j hj)
    intro h
    exact ⟨_,max'_mem s hs,decide_eq_true (e.symm ▸ mf.monotone h : f t ≤ s.max' hs)⟩
  apply Can.ask q legal
  · let g := fun j => f (if j < l-x+a then j+x else j+x+z)
    apply right _ g
    · intro i j hij
      apply mf; split_ifs <;> omega
    intro s h
    simp only [child,nextL] at h ⊢
    obtain ⟨hs,i,hi,e,v⟩ := fit s (by split at h <;> omega)
    rw [if_congr (test s hs i e) rfl rfl] at h ⊢
    unfold t at *
    refine ⟨hs,if i < l+a then i-x else i-x-z,?_,?_,?_⟩
    · split_ifs at * <;> omega
    · rw [e]; unfold g; congr 1; split_ifs at * <;> omega
    · split_ifs at * <;> omega
  · let g := fun j => f (if j < x then j else j+(l-x))
    apply left _ g
    · intro i j hij
      apply mf; split_ifs <;> omega
    intro s h
    simp only [child,nextL] at h ⊢
    obtain ⟨hs,i,hi,e,v⟩ := fit s (by split at h <;> omega)
    have no : hit q s = false ↔ i < t := by simp [← Bool.not_eq_true, test s hs i e]
    rw [if_congr no rfl rfl] at h ⊢
    unfold t at *
    refine ⟨hs,if i < x then i else i-(l-x),?_,?_,?_⟩
    · split_ifs at * <;> omega
    · rw [e]; unfold g; congr 1; split_ifs at * <;> omega
    · split_ifs at * <;> omega

lemma done {d l a r : ℕ} (small : l+a+r ≤ 1) : Wins d l a r := by
  intro p f _ fit
  have ok : ∀ s, 0 < p s → f 0 ∈ s := by
    intro s h
    obtain ⟨hs,i,hi,e,_⟩ := fit s h
    rw [← show i = 0 by omega,← e]
    exact max'_mem s hs
  clear fit
  induction d generalizing p with
  | zero => exact Can.stop _ ok
  | succ d ih =>
    apply Can.ask (fun _ => false) rfl <;> apply ih <;> intro s h <;>
      apply ok <;> unfold child nextL at h <;> split at h <;> omega

lemma balance {d H : ℕ} (hd : 4 ≤ d) (_hH : 2*d ≤ H)
    (ih : ∀ l a r, l+(d+1)*a+r ≤ H → Wins d l a r)
    (l a r : ℕ) (bound : l+(d+2)*a+r+d ≤ 2*H+1) : Wins (d+1) l a r := by
  by_cases tiny : l+a+r ≤ 1
  · exact done tiny
  rw [Nat.add_mul,Nat.two_mul] at bound
  have sm : a < H := by nlinarith
  by_cases first : H ≤ l+a
  · apply cut (x:=H-a) (y:=0) (z:=0) (by omega) (by omega) (by omega)
      (by simp) (by omega) <;> apply ih <;> simp [Nat.add_mul] <;> omega
  by_cases last : l+a+d*a ≤ H
  · let z := min r (H-(l+a+d*a))
    have live : 0 < l+a+z := by
      by_cases h : a = 0
      · subst a; simp [z]; omega
      omega
    apply cut (x:=l) (y:=a) (z:=z) le_rfl le_rfl (min_le_left _ _)
      (by simp) live <;> apply ih <;> simp [Nat.add_mul,z] <;> omega
  let y := (H-(l+a))/d
  have low : d*y ≤ H-(l+a) := Nat.mul_div_le _ _
  have high : H-(l+a) < d*(y+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_add,Nat.mul_one] at high
  have ya : y ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    omega
  have live : 0 < l+y+0 := by
    by_contra bad
    have nn := Nat.zero_le y
    rw [show y = 0 by omega,Nat.mul_zero] at high
    have aux : 4*a ≤ d*a := Nat.mul_le_mul_right _ hd
    omega
  apply cut (x:=l) (y:=y) (z:=0) le_rfl ya (by omega) (by simp) live <;>
    apply ih <;> simp [Nat.add_mul,Nat.mul_sub] <;> omega
lemma pad {d l a r R : ℕ} (hr : r ≤ R) (w : Wins d l a R) : Wins d l a r := by
  intro p f mf fit
  apply w p f mf
  intro s h
  obtain ⟨hs,i,hi,e,b⟩ := fit s h
  exact ⟨hs,i,by omega,e,b⟩
private lemma w_1_0_0_2 : Wins 1 0 0 2 :=
  cut (x:=0) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) (done (by decide))
private lemma w_2_0_0_3 : Wins 2 0 0 3 :=
  cut (x:=0) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) w_1_0_0_2
private lemma w_3_0_0_6 : Wins 3 0 0 6 :=
  cut (x:=0) (y:=0) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_0_0_3 w_2_0_0_3
private lemma w_2_0_0_4 : Wins 2 0 0 4 :=
  cut (x:=0) (y:=0) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) w_1_0_0_2 w_1_0_0_2
private lemma w_3_0_0_7 : Wins 3 0 0 7 :=
  cut (x:=0) (y:=0) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_0_0_3 w_2_0_0_4
private lemma w_4_0_0_13 : Wins 4 0 0 13 :=
  cut (x:=0) (y:=0) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_0_0_6 w_3_0_0_7
private lemma w_2_1_0_2 : Wins 2 1 0 2 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) w_1_0_0_2
private lemma w_3_1_0_5 : Wins 3 1 0 5 :=
  cut (x:=1) (y:=0) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_1_0_2 w_2_0_0_3
private lemma w_4_1_0_12 : Wins 4 1 0 12 :=
  cut (x:=1) (y:=0) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_1_0_5 w_3_0_0_7
private lemma w_1_1_0_1 : Wins 1 1 0 1 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) (done (by decide))
private lemma w_2_2_0_1 : Wins 2 2 0 1 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) w_1_1_0_1
private lemma w_3_2_0_4 : Wins 3 2 0 4 :=
  cut (x:=2) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_1 w_2_0_0_3
private lemma w_4_2_0_11 : Wins 4 2 0 11 :=
  cut (x:=2) (y:=0) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_2_0_4 w_3_0_0_7
private lemma w_1_2_0_0 : Wins 1 2 0 0 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) (done (by decide))
private lemma w_2_3_0_0 : Wins 2 3 0 0 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) w_1_2_0_0
private lemma w_3_3_0_3 : Wins 3 3 0 3 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_0_0_3
private lemma w_4_3_0_10 : Wins 4 3 0 10 :=
  cut (x:=3) (y:=0) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_3_0_3 w_3_0_0_7
private lemma w_3_4_0_2 : Wins 3 4 0 2 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_1_0_2
private lemma w_4_4_0_9 : Wins 4 4 0 9 :=
  cut (x:=4) (y:=0) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_4_0_2 w_3_0_0_7
private lemma w_3_5_0_1 : Wins 3 5 0 1 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_2_0_1
private lemma w_4_5_0_8 : Wins 4 5 0 8 :=
  cut (x:=5) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_5_0_1 w_3_0_0_7
private lemma w_3_6_0_0 : Wins 3 6 0 0 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_3_0_0
private lemma w_4_6_0_7 : Wins 4 6 0 7 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_0_0_7
private lemma w_3_1_0_6 : Wins 3 1 0 6 :=
  cut (x:=1) (y:=0) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_1_0_2 w_2_0_0_4
private lemma w_4_7_0_6 : Wins 4 7 0 6 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_1_0_6
private lemma w_3_2_0_5 : Wins 3 2 0 5 :=
  cut (x:=2) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_1 w_2_0_0_4
private lemma w_4_8_0_5 : Wins 4 8 0 5 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_2_0_5
private lemma w_3_3_0_4 : Wins 3 3 0 4 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_0_0_4
private lemma w_4_9_0_4 : Wins 4 9 0 4 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_3_0_4
private lemma w_2_1_0_3 : Wins 2 1 0 3 :=
  cut (x:=1) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_1_1_0_1 w_1_0_0_2
private lemma w_3_4_0_3 : Wins 3 4 0 3 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_1_0_3
private lemma w_4_10_0_3 : Wins 4 10 0 3 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_4_0_3
private lemma w_2_2_0_2 : Wins 2 2 0 2 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_1_2_0_0 w_1_0_0_2
private lemma w_3_5_0_2 : Wins 3 5 0 2 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_2_0_2
private lemma w_4_11_0_2 : Wins 4 11 0 2 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_5_0_2
private lemma w_2_3_0_1 : Wins 2 3 0 1 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_1_2_0_0 w_1_1_0_1
private lemma w_3_6_0_1 : Wins 3 6 0 1 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_3_0_1
private lemma w_4_12_0_1 : Wins 4 12 0 1 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_6_0_1
private lemma w_2_4_0_0 : Wins 2 4 0 0 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_1_2_0_0 w_1_2_0_0
private lemma w_3_7_0_0 : Wins 3 7 0 0 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_0 w_2_4_0_0
private lemma w_4_13_0_0 : Wins 4 13 0 0 :=
  cut (x:=6) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_6_0_0 w_3_7_0_0
private lemma w_2_0_1_1 : Wins 2 0 1 1 :=
  cut (x:=0) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) w_1_1_0_1
private lemma w_3_0_1_3 : Wins 3 0 1 3 :=
  cut (x:=0) (y:=1) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_0_1_1 w_2_1_0_2
private lemma w_4_0_1_8 : Wins 4 0 1 8 :=
  cut (x:=0) (y:=1) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_0_1_3 w_3_1_0_5
private lemma w_2_1_1_0 : Wins 2 1 1 0 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_1_1_0_1 (done (by decide))
private lemma w_3_1_1_2 : Wins 3 1 1 2 :=
  cut (x:=1) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_1_1_0 w_2_1_0_2
private lemma w_4_1_1_7 : Wins 4 1 1 7 :=
  cut (x:=1) (y:=1) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_1_1_2 w_3_1_0_5
private lemma w_3_2_1_1 : Wins 3 2 1 1 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_1 w_2_0_1_1
private lemma w_4_2_1_6 : Wins 4 2 1 6 :=
  cut (x:=2) (y:=1) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_2_1_1 w_3_1_0_5
private lemma w_3_3_1_0 : Wins 3 3 1 0 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_1 w_2_1_1_0
private lemma w_4_3_1_5 : Wins 4 3 1 5 :=
  cut (x:=3) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_3_1_0 w_3_1_0_5
private lemma w_2_2_0_0 : Wins 2 2 0 0 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) (done (by decide))
private lemma w_3_4_0_1 : Wins 3 4 0 1 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_0 w_2_2_0_1
private lemma w_3_0_1_4 : Wins 3 0 1 4 :=
  cut (x:=0) (y:=1) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_0_1_1 w_2_1_0_3
private lemma w_4_4_1_4 : Wins 4 4 1 4 :=
  cut (x:=4) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_4_0_1 w_3_0_1_4
private lemma w_3_1_1_3 : Wins 3 1 1 3 :=
  cut (x:=1) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_1_1_0 w_2_1_0_3
private lemma w_4_5_1_3 : Wins 4 5 1 3 :=
  cut (x:=4) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_4_0_1 w_3_1_1_3
private lemma w_2_1_0_1 : Wins 2 1 0 1 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) (done (by decide))
private lemma w_4_6_1_2 : Wins 4 6 1 2 :=
  cut (x:=5) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_5_0_1 w_3_1_1_2
private lemma w_3_3_1_1 : Wins 3 3 1 1 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_1 w_2_0_1_1
private lemma w_4_7_1_1 : Wins 4 7 1 1 :=
  cut (x:=4) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_4_0_1 w_3_3_1_1
private lemma w_3_4_1_0 : Wins 3 4 1 0 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_3_0_1 w_2_1_1_0
private lemma w_4_8_1_0 : Wins 4 8 1 0 :=
  cut (x:=4) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_4_0_1 w_3_4_1_0
private lemma w_3_0_2_0 : Wins 3 0 2 0 :=
  cut (x:=0) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_0_1_1 w_2_1_1_0
private lemma w_3_2_0_3 : Wins 3 2 0 3 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_0 w_2_0_0_3
private lemma w_4_0_2_3 : Wins 4 0 2 3 :=
  cut (x:=0) (y:=2) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_0_2_0 w_3_2_0_3
private lemma w_3_1_1_1 : Wins 3 1 1 1 :=
  cut (x:=1) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_1_0_1 w_2_0_1_1
private lemma w_4_1_2_2 : Wins 4 1 2 2 :=
  cut (x:=1) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_1_1_1 w_3_1_1_2
private lemma w_2_0_0_2 : Wins 2 0 0 2 :=
  cut (x:=0) (y:=0) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) (done (by decide)) (done (by decide))
private lemma w_3_2_0_2 : Wins 3 2 0 2 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_0 w_2_0_0_2
private lemma w_4_2_2_1 : Wins 4 2 2 1 :=
  cut (x:=2) (y:=1) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_2_1_1 w_3_1_1_1
private lemma w_3_3_0_2 : Wins 3 3 0 2 :=
  cut (x:=2) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_2_2_0_0 w_2_1_0_2
private lemma w_4_3_2_0 : Wins 4 3 2 0 :=
  cut (x:=3) (y:=0) (z:=0) (by decide) (by decide) (by decide) (by decide) (by decide) w_3_3_0_2 w_3_0_2_0
set_option maxHeartbeats 2000000 in
lemma base (l a r : ℕ) (h : l+5*a+r ≤ 13) : Wins 4 l a r := by
  by_cases ha0 : a = 0
  · subst a
    by_cases h0 : l = 0
    · subst l; exact pad (by omega : r ≤ 13) w_4_0_0_13
    by_cases h1 : l = 1
    · subst l; exact pad (by omega : r ≤ 12) w_4_1_0_12
    by_cases h2 : l = 2
    · subst l; exact pad (by omega : r ≤ 11) w_4_2_0_11
    by_cases h3 : l = 3
    · subst l; exact pad (by omega : r ≤ 10) w_4_3_0_10
    by_cases h4 : l = 4
    · subst l; exact pad (by omega : r ≤ 9) w_4_4_0_9
    by_cases h5 : l = 5
    · subst l; exact pad (by omega : r ≤ 8) w_4_5_0_8
    by_cases h6 : l = 6
    · subst l; exact pad (by omega : r ≤ 7) w_4_6_0_7
    by_cases h7 : l = 7
    · subst l; exact pad (by omega : r ≤ 6) w_4_7_0_6
    by_cases h8 : l = 8
    · subst l; exact pad (by omega : r ≤ 5) w_4_8_0_5
    by_cases h9 : l = 9
    · subst l; exact pad (by omega : r ≤ 4) w_4_9_0_4
    by_cases h10 : l = 10
    · subst l; exact pad (by omega : r ≤ 3) w_4_10_0_3
    by_cases h11 : l = 11
    · subst l; exact pad (by omega : r ≤ 2) w_4_11_0_2
    by_cases h12 : l = 12
    · subst l; exact pad (by omega : r ≤ 1) w_4_12_0_1
    by_cases h13 : l = 13
    · subst l; exact pad (by omega : r ≤ 0) w_4_13_0_0
    omega
  by_cases ha1 : a = 1
  · subst a
    by_cases h0 : l = 0
    · subst l; exact pad (by omega : r ≤ 8) w_4_0_1_8
    by_cases h1 : l = 1
    · subst l; exact pad (by omega : r ≤ 7) w_4_1_1_7
    by_cases h2 : l = 2
    · subst l; exact pad (by omega : r ≤ 6) w_4_2_1_6
    by_cases h3 : l = 3
    · subst l; exact pad (by omega : r ≤ 5) w_4_3_1_5
    by_cases h4 : l = 4
    · subst l; exact pad (by omega : r ≤ 4) w_4_4_1_4
    by_cases h5 : l = 5
    · subst l; exact pad (by omega : r ≤ 3) w_4_5_1_3
    by_cases h6 : l = 6
    · subst l; exact pad (by omega : r ≤ 2) w_4_6_1_2
    by_cases h7 : l = 7
    · subst l; exact pad (by omega : r ≤ 1) w_4_7_1_1
    by_cases h8 : l = 8
    · subst l; exact pad (by omega : r ≤ 0) w_4_8_1_0
    omega
  by_cases ha2 : a = 2
  · subst a
    by_cases h0 : l = 0
    · subst l; exact pad (by omega : r ≤ 3) w_4_0_2_3
    by_cases h1 : l = 1
    · subst l; exact pad (by omega : r ≤ 2) w_4_1_2_2
    by_cases h2 : l = 2
    · subst l; exact pad (by omega : r ≤ 1) w_4_2_2_1
    by_cases h3 : l = 3
    · subst l; exact pad (by omega : r ≤ 0) w_4_3_2_0
    omega
  omega
