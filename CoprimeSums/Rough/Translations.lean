module

public import CoprimeSums.Rough.Progressions

/-!
# Transferring a distribution on flags to the translations

We now forget the flags and keep only the integer that produced them.
The direction of the coupling gives a lower bound on the probability of
a hit. No integer has probability greater than 2^(-20000 n).
-/

@[expose] public section

open Filter Finset
open scoped Classical

namespace CoprimeSums.Rough

variable {U P H X : Finset ℕ} {n W i : ℕ}

namespace Plan

variable (B : Plan (bias U.card) P U n)

noncomputable def raw (b : ℕ) := B.total (flags U P b)

theorem raw_nn (h : Setup U P n) (b : ℕ) : 0 ≤ B.raw b := by
  rw [raw,total_eq]
  exact sum_nonneg (fun Y _ => mul_nonneg (flags_nn h.toValid b Y) (sq_nonneg _))

theorem raw_bound (h : Setup U P n) (b : ℕ) : B.raw b ≤ (2^(3*degree n+1))^2 := by
  rw [raw,total_eq]
  calc
    _ ≤ ∑ Y ∈ (U ×ˢ P).powerset, flags U P b Y * (2^(3*degree n+1))^2 := by
      apply sum_le_sum
      intro Y _
      have hh := (B.cut_control h).pointwise h.toValid Y
      have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at ht
      exact mul_le_mul_of_nonneg_left ht (flags_nn h.toValid _ _)
    _ = _ := by rw [← sum_mul,flags_total h.toValid,one_mul]

theorem raw_total (X : Finset ℕ) : (∑ b ∈ X, B.raw b) = B.total (sample U P X) := by
  simp only [raw,total_eq,weighted,sample,sum_mul]
  rw [sum_comm]

theorem forget (B : Plan (bias U.card) (window W (2^n)) U n)
    (h : Setup U (window W (2^n)) n) (hu : H ⊆ U) (hx : X ⊆ candidates W (length n) U) :
    mass (U ×ˢ window W (2^n)).powerset (B.weighted (sample U (window W (2^n)) X))
      (someClear (window W (2^n)) H) ≤ mass X B.raw (roughHits H) := by
  let P := window W (2^n)
  let C := (U ×ˢ P).powerset.filter fun Y => Y ∈ someClear P H
  have he (Y : Finset Cell) : B.weighted (sample U P X) Y =
      ∑ b ∈ X, B.weighted (flags U P b) Y := by
    simp only [weighted,sample,sum_mul]
  rw [mass,← sum_filter]
  change ∑ Y ∈ C, B.weighted (sample U P X) Y ≤ _
  simp_rw [he]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  split
  · rw [raw,total_eq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun Y _ _ => mul_nonneg (flags_nn h.toValid b Y) (sq_nonneg _))
  · rename_i hbad
    apply le_of_eq
    apply sum_eq_zero
    intro Y hY
    obtain ⟨a,ha,hc⟩ := Set.mem_iUnion₂.mp (mem_filter.mp hY).2
    have hz : flags U P b Y = 0 := by
      by_contra hy
      exact hbad (Set.mem_iUnion₂.mpr ⟨a,ha,clear_rough h (hu ha) (hx hb) hy hc⟩)
    rw [weighted,hz,zero_mul]

theorem raw_progression (h : Setup U P n) {M r : ℕ} (hm : 0 < M) (hm' : M ≤ 2^n)
    (hP : ∀ q ∈ P, ¬q ∣ M) (hq : ∀ q ∈ P, q ≤ 2^n)
    (p : ℕ) (hp : Nat.Prime p) (hp' : 2^n < p) (a : ℕ) :
    (2:ℝ)^n * mass (interval n M r) B.raw {b | p ∣ a+b} ≤
      8 * B.total (sample U P (interval n M r)) := by
  obtain ⟨s,hs⟩ := interval_mod (r := r) hm' hp hp' hm a
  apply le_trans _ (B.progression_bound h hm hm' hP hq hp hp' s r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he (S : Set ℕ) : mass (interval n M r) B.raw S =
      ∑ b ∈ (interval n M r).filter (· ∈ S), B.raw b := by rw [mass,← sum_filter]
  rw [he,← B.raw_total]
  apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => B.raw_nn h b)
  generalize heq : {b | p ∣ a+b} = S
  intro b hb
  obtain ⟨hmb,hb'⟩ := mem_filter.mp hb
  subst S
  exact hs b hmb hb'

end Plan

/-- Uniform control of the exceptional residues that could cause a collision. -/
structure Spread (n : ℕ) (X : Finset ℕ) (μ : Law) : Prop where
  support : ∀ S : Set ℕ, μ.mass S = μ.mass (S ∩ (X : Set ℕ))
  avoid : ∀ p : ℕ, Nat.Prime p → 2^n < p → ∀ a : ℕ,
    (2:ℝ)^n * μ.mass {b | p ∣ a+b} ≤ 8

/-- A finite probability distribution, with a hit condition on every
group and an upper bound on the mass of any set of translations. -/
structure Distribution (F : Family groupSize i) (W n : ℕ) (X : Finset ℕ) (μ : Law) : Prop
    extends Spread n X μ where
  hit : ∀ j < i, chance ≤ μ.mass (roughHits (F.H j))
  count : ∀ S : Set ℕ, (2:ℝ)^(20000*n) * μ.mass S ≤
      ((candidates W (length n) F.U).filter (· ∈ S)).card

private theorem normalize (F : Family groupSize i)
    (hx : X ⊆ candidates W (length n) F.U) (w : ℕ → ℝ) (Z : ℝ)
    (hp : 0 < Z) (hw : ∀ b ∈ X, 0 ≤ w b) (ht : ∑ b ∈ X, w b = Z)
    (hmax : ∀ b ∈ X, (2:ℝ)^(20000*n) * w b ≤ Z)
    (ho : ∀ p : ℕ, Nat.Prime p → 2^n < p → ∀ a : ℕ,
      (2:ℝ)^n * mass X w {b | p ∣ a+b} ≤ 8 * Z)
    (hh : ∀ j < i, chance * Z ≤ mass X w (roughHits (F.H j))) :
    ∃ μ, Distribution F W n X μ := by
  let v := fun b => w b / Z
  have hv : ∀ b ∈ X, 0 ≤ v b := fun b hb => div_nonneg (hw b hb) hp.le
  have hv' : ∑ b ∈ X, v b = 1 := by
    simp only [v,div_eq_mul_inv,← sum_mul,ht,mul_inv_cancel₀ hp.ne']
  have he : ∀ E : Set ℕ, mass X v E = mass X w E / Z := by
    intro E
    simp only [mass,← sum_filter,v,div_eq_mul_inv,← sum_mul]
  refine ⟨asLaw hv hv',⟨?_,?_⟩,?_,?_⟩
  · intro S
    change mass X v S = mass X v (S ∩ (X : Set ℕ))
    apply sum_congr rfl
    intro b hb
    simp [hb]
  · intro p hq hq' a
    change _ * mass X v {b | p ∣ a+b} ≤ _
    rw [he,← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr (ho _ hq hq' a)
  · intro j hj
    change chance ≤ mass X v (roughHits (F.H j))
    rw [he]
    exact (le_div_iff₀ hp).mpr (hh j hj)
  · intro S
    change _ * mass X v S ≤ _
    rw [mass,← sum_filter,mul_sum]
    calc
      _ ≤ ∑ _b ∈ X.filter (· ∈ S), (1:ℝ) := by
        apply sum_le_sum
        intro b hb
        rw [show v b = w b / Z from rfl,← mul_div_assoc]
        exact (div_le_one hp).mpr (hmax _ (mem_filter.mp hb).1)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hx))

theorem distribution_of_plan (F : Family groupSize i)
    (h : Setup F.U (window W (2^n)) n)
    (B : Plan (bias F.U.card) (window W (2^n)) F.U n)
    (he : ∀ j < i, ∀ a ∈ F.H j, B.J a = groupSize j)
    {M r : ℕ} (hm : 0 < M) (hm' : M ≤ 2^n) (hP : ∀ p ∈ window W (2^n), ¬p ∣ M)
    (hx : interval n M r ⊆ candidates W (length n) F.U) :
    ∃ μ, Distribution F W n (interval n M r) μ := by
  let P := window W (2^n)
  let X := interval n M r
  let ν := sample F.U P X
  let Z := B.total ν
  let L := (length n:ℝ)/M
  have hl := fits h hm hm'
  have ha {f : Finset Cell → ℝ} (hc : Controlled F.U P (degree n) f) :
      Accurate ν (odds F.U) (F.U ×ˢ P) f L (error n) :=
    hc.accurate h.toValid h.bit _ _ _ _ hm hP
  have ha' := ha (B.cut_control h)
  have ht := (B.total_bounds h hl ha').1
  have hz : L ≤ 4 * Z := (le_mul_of_one_le_right hl.pos.le (B.I_one Subset.rfl)).trans ht
  have hz' : 0 < Z := by have : 0 < L := hl.pos; linarith
  refine normalize F hx B.raw Z hz' (fun b _ => B.raw_nn h b) (B.raw_total X) ?_
    (B.raw_progression h hm hm' hP (fun _ hp => (mem_window.mp hp).1)) ?_
  · intro b _
    have hb := mul_le_mul_of_nonneg_left (B.raw_bound h b)
      (by positivity : 0 ≤ (2:ℝ)^(20000*n))
    have hmz := (spread h.pos hm hm').trans hz
    linarith
  · intro j hj
    have hh : (F.H j).Nonempty := card_pos.mp ((groupSize_pos j).trans_eq (F.size j hj).symm)
    apply le_trans _ (B.forget h (F.sub hj) hx)
    exact B.hit h hl (fun _ _ => sample_nn h.toValid _ _) hh (F.sub hj)
      (by rw [F.size j hj]; exact he j hj) ha'
      (fun D hd hd' => ha (B.test_control h (hd.trans (F.sub hj)) hd'))

end CoprimeSums.Rough
