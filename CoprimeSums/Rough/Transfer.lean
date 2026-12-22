module

public import CoprimeSums.Rough.Law
public import CoprimeSums.Brun.Progression

/-!
# Transfer of a single product to an interval of integers

The residue calculation only pays for primes appearing in the product.
The resulting error is independent of the position of the interval and
of any fixed progression used to remove small prime factors.
-/

@[expose] public section

open Finset

namespace CoprimeSums

namespace Brun.Op

theorem scale {P : Finset ℕ} {f : ℕ → ℝ} {v C : ℝ} (h : Op P f v C) (a : ℝ) :
    Op P (fun b => a * f b) (a*v) (|a| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,?_⟩
  intro S g x D hd hn he m X d r hpos hp
  have H := mul_le_mul_of_nonneg_left (h.act hd hn he m X d r hpos hp) (abs_nonneg a)
  rw [← abs_mul,mul_sub,mul_sum] at H
  simpa only [mul_assoc,mul_left_comm,mul_comm] using H

theorem combine (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (c : ℕ → ℝ)
    (h : ∀ p ∈ P, Op {p} (f p) (v p) (c p)) :
    Op P (fun b => ∏ p ∈ P, f p b) (∏ p ∈ P, v p) (∏ p ∈ P, c p) := by
  induction P using Finset.induction_on with
  | empty => simpa using one ∅
  | @insert p P hp ih =>
    have hj := (h p (mem_insert_self _ _)).mul (ih fun q hq => h q (mem_insert_of_mem hq))
      (disjoint_singleton_left.mpr hp)
    simpa only [prod_insert hp,singleton_union] using hj

end Brun.Op

namespace Rough

open Brun

variable {U P : Finset ℕ} {S T Q : Finset Cell} {p : ℕ}

private theorem actual_op (h : Valid U P) (hp : p ∈ P) (S T Q : Finset Cell) :
    Op {p} (fun b => actualAt U S T Q p (negRes p b)) (idealAt U S T Q p) (p:ℝ) := by
  have pp := h.prime p hp
  let F := actualAt U S T Q p
  have he : (fun b => actualAt U S T Q p (negRes p b)) =
      fun b => ∑ r ∈ range p, F r * (if b ≡ negRes p r [MOD p] then 1 else 0) := by
    funext b
    have hh : negRes p b ∈ range p := mem_range.mpr (Nat.mod_lt _ pp.pos)
    have hg (r : ℕ) (hr : r ∈ range p) :
        F r * (if b ≡ negRes p r [MOD p] then 1 else 0) =
          if negRes p b = r then F r else 0 := by
      simp only [← negRes_eq pp.pos (mem_range.mp hr),mul_ite,mul_one,mul_zero]
    rw [sum_congr rfl hg,sum_ite_eq,ite_eq_left hh]
  have hv : (∑ r ∈ range p, F r * (1/(p:ℝ))) = idealAt U S T Q p := by
    rw [← sum_mul,actual_average (h.large _ hp) (h.above _ hp)]
    have : 0 < (p:ℝ) := by exact_mod_cast pp.pos
    field_simp
  have hc : (∑ r ∈ range p, |F r| * 1) ≤ (p:ℝ) := by
    apply le_trans (b := ∑ _r ∈ range p, (1:ℝ))
    · exact sum_le_sum fun r _ => by rw [mul_one]; exact actual_bound (h.large _ hp) _ _ _ _
    · simp
  rw [he,← hv]
  apply Op.weaken _ Subset.rfl hc
  exact Op.sum _ _ _ _ (fun r _ => (Op.residue pp (negRes p r)).scale (F r))

private def used (S T Q : Finset Cell) := (S ∪ T ∪ Q).image Prod.snd

private theorem used_subset (hs : S ⊆ U ×ˢ P) (ht : T ⊆ U ×ˢ P) (hq : Q ⊆ U ×ˢ P) :
    used S T Q ⊆ P := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact (mem_product.mp (union_subset (union_subset hs ht) hq hx)).2

private theorem unused (h : Valid U P) (hp : p ∈ P) (hne : p ∉ used S T Q) :
    idealAt U S T Q p = 1 ∧ ∀ r, actualAt U S T Q p r = 1 := by
  have he (A : Finset Cell) (ha : A ⊆ S ∪ T ∪ Q) : col U p A = ∅ := by
    ext a
    simp only [col,mem_filter,notMem_empty,iff_false]
    exact fun hx => hne (mem_image.mpr ⟨(a,p),ha hx.2,rfl⟩)
  have hl (Y : Finset ℕ) : localTest U S T Q p Y = 1 := by
    rw [localTest,he S (by grind),he T (by grind),he Q (by grind)]
    simp [monomial,basis,pin]
  simp only [idealAt,actualAt,hl,mul_one]
  exact ⟨local_total (h.large _ hp),flag_total (h.large _ hp)⟩

private theorem used_cost (S T Q : Finset Cell) :
    ∏ p ∈ used S T Q, (p:ℝ) ≤ (2:ℝ)^(cost charge S + cost charge T + cost charge Q) := by
  have hu (A B : Finset Cell) : cost charge (A ∪ B) ≤ cost charge A + cost charge B := by
    unfold cost
    have := sum_union_inter (s₁ := A) (s₂ := B) (f := charge)
    omega
  have hc : ∑ p ∈ used S T Q, bits p ≤ cost charge S + cost charge T + cost charge Q :=
    (sum_image_le_of_nonneg (f := bits) (g := Prod.snd) (s := S ∪ T ∪ Q) (fun _ _ => Nat.zero_le _)).trans
      ((hu _ _).trans (Nat.add_le_add_right (hu S T) _))
  apply le_trans (b := ∏ p ∈ used S T Q, (2:ℝ)^bits p)
  · exact prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by exact_mod_cast (lt_bits p).le)
  · rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by norm_num) hc

/-- Sum the conditional probabilities over the translations in X. -/
noncomputable def sample (U P X : Finset ℕ) (Y : Finset Cell) :=
  ∑ b ∈ X, flags U P b Y

theorem sample_nn (h : Valid U P) (X : Finset ℕ) (Y : Finset Cell) :
    0 ≤ sample U P X Y := sum_nonneg fun b _ => flags_nn h b Y

theorem transfer (h : Valid U P) (hs : S ⊆ U ×ˢ P) (ht : T ⊆ U ×ˢ P) (hq : Q ⊆ U ×ˢ P)
    (m N d r : ℕ) (hd : 0 < d) (hc : ∀ p ∈ P, ¬p ∣ d) :
    |(∑ Y ∈ (U ×ˢ P).powerset, sample U P (slice m N d r) Y * monomial (odds U) S T Q Y) -
      (N:ℝ) / d * (∑ Y ∈ (U ×ˢ P).powerset, ideal (odds U) (U ×ˢ P) Y *
        monomial (odds U) S T Q Y)| ≤ 2^(cost charge S + cost charge T + cost charge Q) := by
  have hu := used_subset hs ht hq
  have ho := Op.combine (used S T Q) (fun p b => actualAt U S T Q p (negRes p b))
    (idealAt U S T Q) Nat.cast (fun p hp => actual_op h (hu hp) S T Q)
  have hh := ho.estimate m N d r hd (fun p hp _ => hc p (hu hp))
  have he (b : ℕ) :
      ∏ p ∈ P, actualAt U S T Q p (negRes p b) =
        ∏ p ∈ used S T Q, actualAt U S T Q p (negRes p b) :=
    (prod_subset hu fun p hp hn => (unused h hp hn).2 _).symm
  have hi : (∏ p ∈ P, idealAt U S T Q p) = ∏ p ∈ used S T Q, idealAt U S T Q p :=
    (prod_subset hu fun p hp hn => (unused h hp hn).1).symm
  rw [ideal_eval hs ht hq,hi]
  unfold sample
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [actual_eval hs ht hq,he]
  exact hh.trans (used_cost _ _ _)

end Rough
end CoprimeSums
