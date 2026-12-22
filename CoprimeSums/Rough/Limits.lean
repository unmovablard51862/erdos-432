module

public import CoprimeSums.Rough.Accuracy

/-!
# Size and cost of the expansions used in the tests
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

structure Setup (U P : Finset ℕ) (n : ℕ) : Prop extends Valid U P where
  pos : 0 < n
  shifts : U.card ≤ n
  primes : P.card ≤ 2^n
  bit : ∀ p ∈ P, bits p ≤ 8192*n
  sum : ∑ p ∈ P, (bits p:ℝ)*bias U.card p ≤ 24*n
  vol : volume (bias U.card) P ≤ 2^(11+n)

variable {U P D : Finset ℕ} {n W : ℕ}

theorem setup_window (hw : 8*(2*U.card+1) ≤ W) (hu : ∀ a ∈ U, a ≤ W)
    (hn : 0 < n) (hn' : U.card ≤ n) :
    Setup U (window W (2^n)) n := by
  have h : Valid U (window W (2^n)) := by
    refine ⟨fun _ hp => (mem_window.mp hp).2.1,fun _ hp => hw.trans_lt (mem_window.mp hp).2.2,?_⟩
    exact fun _ hp a ha => mem_range.mpr ((hu a ha).trans_lt (mem_window.mp hp).2.2)
  refine ⟨h,hn,hn',?_,?_,bias_cost hw n,?_⟩
  · have hs : window W (2^n) ⊆ Ioc 0 (2^n) := fun p hp => mem_Ioc.mpr
      ⟨(h.prime p hp).pos,(mem_window.mp hp).1⟩
    simpa using card_le_card hs
  · intro p hp
    have he := Nat.log_mono_right (b := 2) (mem_window.mp hp).1
    rw [Nat.log_pow (by decide)] at he
    unfold bits
    omega
  · have he : window W (2^1) = ∅ := by
      ext p
      simp only [mem_window,notMem_empty,iff_false]
      omega
    have ht := volume_ratio hw (by decide : 0 < 1) hn
    rw [he,show volume (bias U.card) ∅ = 1 by simp [volume],mul_one,Nat.cast_one,one_mul] at ht
    apply ht.trans
    rw [pow_add]
    exact mul_le_mul (by norm_num) (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      (by positivity) (by positivity)

theorem Setup.nn (h : Setup U P n) (p : ℕ) (hp : p ∈ P) :
    0 ≤ bias U.card p := (bias_bounds (h.large _ hp)).1

theorem Setup.limit (h : Setup U P n) (hc : D.card ≤ 2) :
    8 * (∑ x ∈ D ×ˢ P, (charge x:ℝ)*odds U x) ≤ (↑(512*n : ℕ):ℝ) := by
  rw [sum_product]
  change 8 * (∑ _a ∈ D, ∑ p ∈ P, (bits p:ℝ)*bias U.card p) ≤ _
  rw [sum_const,nsmul_eq_mul]
  push_cast
  have hd : (D.card:ℝ) ≤ 2 := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_left h.sum (Nat.cast_nonneg D.card),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

theorem split_cells (hd : D ⊆ U) (P : Finset ℕ) :
    (U \ D) ×ˢ P ∪ D ×ˢ P = U ×ˢ P := by rw [← union_product,sdiff_union_of_subset hd]

theorem separate (U D P : Finset ℕ) : Disjoint ((U \ D) ×ˢ P) (D ×ˢ P) :=
  disjoint_product.mpr (Or.inl sdiff_disjoint)

namespace Plan

variable (B : Plan (bias U.card) P U n)

noncomputable def test (D : Finset ℕ) :=
  tensor ((U \ D) ×ˢ P) (D ×ˢ P) (B.proj D) (taper charge (512*n))

theorem cut_control (h : Setup U P n) : Controlled U P (8192*n) B.cut := by
  have hu := h.shifts
  constructor
  · intro S _
    unfold cut clip
    split
    · rw [abs_of_nonneg (B.coeff_nn Subset.rfl _)]
      exact (B.coeff_top Subset.rfl _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · rw [abs_zero]; positivity
  · intro S _ hS
    unfold cut clip at hS
    split at hS
    · omega
    · exact (hS rfl).elim

private theorem L_bound (h : Setup U P n) (hd : D ⊆ U) (hc : D.card ≤ 2) :
    B.L D ≤ 2^(24+2*n) := by
  have hv := volume_one h.nn
  calc
    _ ≤ ∑ S ∈ (D ×ˢ P).powerset, weight (odds U) S * 2^D.card := by
      apply sum_le_sum
      intro S hs
      have hh : 0 ≤ weight (odds U) S := weight_nn
        (fun _ he => h.nn _ (mem_product.mp he).2) (mem_powerset.mp hs)
      exact mul_le_mul_of_nonneg_left (B.coeff_top hd S) hh
    _ = volume (bias U.card) P ^ D.card * 2^D.card := by
      rw [← sum_mul,← volume_eq]
      exact congrArg (· * 2^D.card) (volume_rows _ _ _)
    _ ≤ ((2:ℝ)^(11+n))^2 * 2^2 := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact (pow_le_pow_right₀ hv hc).trans (pow_le_pow_left₀ (zero_le_one.trans hv) h.vol 2)
      · exact pow_le_pow_right₀ (by norm_num) hc
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

private theorem proj_control (h : Setup U P n) (hd : D ⊆ U) (hc : D.card ≤ 2)
    {S : Finset Cell} (hs : S ⊆ (U \ D) ×ˢ P) :
    |B.proj D S| ≤ 2^(8192*n) ∧ (B.proj D S ≠ 0 → cost charge S ≤ 4096*n) := by
  have hn : 0 ≤ B.proj D S := by
    apply sum_nonneg
    intro T ht
    apply mul_nonneg (weight_nn (E := D ×ˢ P) (fun _ he => h.nn _ (mem_product.mp he).2)
      (mem_powerset.mp ht))
    unfold cut clip
    split
    · exact B.coeff_nn Subset.rfl _
    · exact le_rfl
  rw [abs_of_nonneg hn]
  constructor
  · apply (B.proj_bounds h.nn hd hc hs).2.trans
    apply (mul_le_mul (B.coeff_top sdiff_subset S) (B.L_bound h hd hc)
      (B.L_nn h.nn hd) (by positivity)).trans
    rw [← pow_add]
    have h₁ := (card_le_card (sdiff_subset (s := U) (t := D))).trans h.shifts
    have := h.pos
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · intro hh
    by_contra! ht
    apply hh
    apply sum_eq_zero
    intro T _
    have hx := ht.trans_le (cost_mono charge (subset_union_left (s₁ := S) (s₂ := T)))
    rw [cut,clip,ite_eq_right hx.not_ge,mul_zero]

theorem test_control (h : Setup U P n) (hd : D ⊆ U) (hc : D.card ≤ 2) :
    Controlled U P (8192*n) (B.test D) := by
  constructor
  · intro S _
    rw [test,tensor,abs_mul,abs_of_nonneg (taper_nn _ _ _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (taper_le _ _ _)).trans
      (B.proj_control h hd hc inter_subset_right).1
  · intro S hs hx
    rw [test,tensor] at hx
    obtain ⟨hx₁,hx₂⟩ := mul_ne_zero_iff.mp hx
    have hp := (B.proj_control h hd hc inter_subset_right).2 hx₁
    have ht := taper_cost (by have := h.pos; omega : 0 < 512*n) hx₂
    have he : S ∩ ((U \ D) ×ˢ P) ∪ S ∩ (D ×ˢ P) = S := by
      rw [← inter_union_distrib_left,split_cells hd,inter_eq_left.mpr (mem_powerset.mp hs)]
    have hh := cost_union charge ((separate U D P).mono
      (inter_subset_right (s₁ := S)) (inter_subset_right (s₁ := S)))
    rw [he] at hh
    omega

end Plan
end CoprimeSums.Rough
