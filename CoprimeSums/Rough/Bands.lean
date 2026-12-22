module

public import CoprimeSums.Rough.Primes

/-!
# Choosing the coefficient bands

For each geometric scale we select a subfamily of terms. Its weight
is comparable to the scale and each term has a numerical cost bound.
The subfamilies need not be disjoint.
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums.Rough

private theorem portion {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ} {x : ℝ}
    (hx : 1 ≤ x) (ht : x ≤ ∑ i ∈ s, f i) (hf : ∀ i ∈ s, f i ≤ 1) :
    ∃ t ⊆ s, x ≤ ∑ i ∈ t, f i ∧ ∑ i ∈ t, f i ≤ 2*x := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty] at ht; linarith
  | @insert i s hi ih =>
    by_cases h : x ≤ ∑ j ∈ s, f j
    · obtain ⟨t,ht',h₁,h₂⟩ := ih h fun j hj => hf j (mem_insert_of_mem hj)
      exact ⟨t,ht'.trans (subset_insert _ _),h₁,h₂⟩
    · refine ⟨insert i s,Subset.rfl,ht,?_⟩
      rw [sum_insert hi]
      linarith [hf _ (mem_insert_self i s)]

structure Band (w : ℕ → ℝ) (P : Finset ℕ) (n R i : ℕ) where
  sets : Finset (Finset ℕ)
  sub : sets ⊆ P.powerset
  cap : ∀ S ∈ sets, cost bits S * R ≤ 48*n*2^i
  lower : 2^i * volume w P ≤ (6400:ℝ)*R * ∑ S ∈ sets, weight w S
  upper : (6400:ℝ)*R * ∑ S ∈ sets, weight w S ≤ 2 * 2^i * volume w P

variable {n d W k i R : ℕ}

private theorem band_of_mass (hw : 8*(2*k+1) ≤ W) (hr : 0 < R) (hi : 2^i ≤ R)
    (hn : R ≤ n) (hv : (6400:ℝ)*R ≤ volume (bias k) (window W (2^n))) :
    Nonempty (Band (bias k) (window W (2^n)) n R i) := by
  let P := window W (2^n)
  let V := volume (bias k) P
  let d := n * 2^i / R
  have hg : R ≤ n*2^i := hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hd : 0 < d := Nat.div_pos hg hr
  have hl : d ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hr
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ hi)
  have hh : n * 2^i ≤ 2*d*R := by
    have h := Nat.lt_mul_div_succ (n*2^i) hr
    change n * 2^i < R * (d+1) at h
    exact h.le.trans ((Nat.mul_le_mul_left _ (show d+1 ≤ 2*d by omega)).trans (le_of_eq (mul_comm _ _)))
  have hc : d*R ≤ n*2^i := Nat.div_mul_le_self _ _
  let x := (2:ℝ)^i * V / (6400*R)
  have hr' : 0 < (6400:ℝ)*R := by positivity
  have hx : 1 ≤ x := by
    apply (le_div_iff₀ hr').mpr
    rw [one_mul]
    exact hv.trans (le_mul_of_one_le_left (hr'.le.trans hv) (one_le_pow₀ (by norm_num)))
  let C := P.powerset.filter fun S => cost bits S ≤ 48*d
  have ha : x ≤ ∑ S ∈ C, weight (bias k) S := by
    have h : (n:ℝ) * 2^i ≤ 2*d*R := by exact_mod_cast hh
    have hv' : 0 ≤ V := hr'.le.trans hv
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans_le hn
    apply (div_le_iff₀ hr').mpr
    apply le_of_mul_le_mul_left _ hn'
    have h₁ : (d:ℝ) * V ≤ 1600*n * ∑ S ∈ C, weight (bias k) S := available hw hd hl
    have h₂ : 0 ≤ ∑ S ∈ C, weight (bias k) S := sum_nonneg fun S hs =>
      weight_nn (fun _ hp => (bias_window hw hp).1) (mem_powerset.mp (mem_filter.mp hs).1)
    linarith [mul_le_mul_of_nonneg_right h hv',
      mul_nonneg (mul_nonneg hn'.le (Nat.cast_nonneg R)) h₂,
      mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg R)]
  have hh' (S : Finset ℕ) (hs : S ∈ C) : weight (bias k) S ≤ 1 := by
    have hsub : S ⊆ P := mem_powerset.mp (mem_filter.mp hs).1
    exact prod_le_one₀ (fun _ hp => (bias_window hw (hsub hp)).1)
      (fun _ hp => (bias_window hw (hsub hp)).2.1)
  obtain ⟨T,ht,ht₁,ht₂⟩ := portion hx ha hh'
  refine ⟨T,ht.trans (filter_subset _ _),?_,?_,?_⟩
  · intro S hs
    have h := (mem_filter.mp (ht hs)).2
    apply (Nat.mul_le_mul_right R h).trans
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  · rw [mul_comm ((6400:ℝ)*R)]
    exact (div_le_iff₀ hr').mp ht₁
  · unfold x at ht₂
    rw [← mul_div_assoc,← mul_assoc] at ht₂
    rw [mul_comm ((6400:ℝ)*R)]
    exact (le_div_iff₀ hr').mp ht₂

theorem bands_late (hw : 8*(2*k+1) ≤ W) (hr : 0 < R) :
    ∀ᶠ n in atTop, ∀ i : ℕ, 2^i ≤ R → Nonempty (Band (bias k) (window W (2^n)) n R i) := by
  filter_upwards [eventually_ge_atTop R,(volume_late hw).eventually
    (eventually_ge_atTop (6400*(R:ℝ)))] with n hn hv
  exact fun _ hi => band_of_mass hw hr hi hn hv

end CoprimeSums.Rough
