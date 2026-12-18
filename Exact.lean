import Strategy
open Finset
namespace Hunt

lemma room (k : ℕ) : 2*(k+4) ≤ 9*2^k+(k+4) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

lemma enough (k l a r : ℕ) (h : l+(k+4+1)*a+r ≤ 9*2^k+(k+4)) :
    Wins (k+4) l a r := by
  induction k generalizing l a r with
  | zero => exact base l a r h
  | succ k ih =>
    apply balance (by omega) (room k) ih
    rw [pow_succ,show k+1+4+1 = k+4+2 by omega] at h
    omega

theorem strategy (n k : ℕ) (h : (k+5)*(n+1) ≤ 9*2^k+(k+4)) :
    Can (k+4) (start n) := by
  apply enough k 0 (n+1) 0 (by simpa using h) _ id (fun _ _ h => h)
  intro s hs
  unfold start at hs ⊢
  split at hs
  · rename_i ok
    have hmax := mem_range.mp (ok.2.1 (max'_mem s ok.1))
    exact ⟨ok.1, s.max' ok.1,by omega,rfl,by simp [ok,hmax]; split <;> omega⟩
  omega

theorem perfectUpper (n k : ℕ) (perfect : (k+8)*(n+1) = 2^(k+7)) :
    Can (k+8) (start n) := by
  apply strategy n (k+4)
  rw [pow_add] at perfect ⊢
  rw [Nat.add_mul k 8] at perfect
  rw [show k+4+5 = k+9 by omega,Nat.add_mul k 9]
  have := Nat.zero_le (k*(n+1))
  norm_num at *
  omega

theorem eightWork : Can 8 (start 15) := perfectUpper 15 0 (by decide)
#print axioms eightWork

theorem exactFamily (n k : ℕ) (odd : (k+5)%2 = 1)
    (perfect : (k+8)*(n+1) = 2^(k+7)) :
    Can (k+8) (start n) ∧ ¬ Can (k+7) (start n) :=
  ⟨perfectUpper n k perfect,perfectImpossible n (k+5) (by omega) odd perfect⟩

theorem volumeNecessary (n d : ℕ) (w : Can d (start n)) : (d+1)*(n+1) ≤ 2^d := by
  have h : ∀ s, start n s ≤ 2 := by intro s; unfold start; split <;> omega
  have b := wtLe w h (range (n+1))
  apply le_trans _ b
  unfold wt
  rw [sum_congr rfl (g:=fun _ => d+1) (fun i hi => by simp [atStart n i hi,cost])]
  simp [Nat.mul_comm]

theorem oneMore (n k : ℕ) (fits : (k+8)*(n+1) ≤ 2^(k+7)) :
    Can (k+8) (start n) := by
  apply strategy n (k+4)
  rw [pow_add,Nat.add_mul k 8] at fits
  rw [pow_add,show k+4+5 = k+9 by omega,Nat.add_mul k 9]
  norm_num at *
  omega
#print axioms exactFamily
#print axioms oneMore
#print axioms volumeNecessary
