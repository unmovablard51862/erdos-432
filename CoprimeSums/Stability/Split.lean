module

public import CoprimeSums.Stability.Collision

/-!
# Complementary residue classes

Reflect A at the origin and compare the observed frequencies of −A and B
with two functions taking the value 2/p on complementary supports. Each
overlapping class contains at most one column, even if the exceptional
sum divisible by p has many representations.
-/

@[expose] public section

open Finset Real CoprimeSums.Upper

namespace CoprimeSums.Stability

variable {A B D : Finset ℕ} {s p i x y z : ℕ} {f g : ℕ → ℕ}

/-- The choice of D may be made using a superset of the observed rows. -/
structure Fits (A B : Finset ℕ) (f g : ℕ → ℕ) (D : Finset ℕ) : Prop where
  covers : A.image f ⊆ D
  exceptional : ∀ i ∈ D, (B.filter (fun b => g b = i)).card ≤ 1

theorem fits_of_free {A' : Finset ℕ} (hs : A ⊆ A') (h : Free s A' B) (hp : Nat.Prime p) :
    Fits A B (residue s 0 p) (· % p) (blocked s 0 A' p) where
  covers := image_mono (residue s 0 p) hs
  exceptional i hi := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    apply le_trans (card_le_card ?_) (h.one ha hp)
    intro b hb
    obtain ⟨hb',he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb',dvd_of_residue hp (X := 0) (by simpa using he.symm)⟩

/-- A model frequency, equal to 2/p on the specified classes. -/
noncomputable def target (p : ℕ) (D : Finset ℕ) (i : ℕ) : ℝ := if i ∈ D then 2/p else 0

/-- Squared distance of a residue distribution from its model. -/
noncomputable def distSq (p : ℕ) (A : Finset ℕ) (f : ℕ → ℕ) (D : Finset ℕ) : ℝ :=
  ∑ i ∈ range p, (freq A f i - target p D i)^2

theorem distSq_nn (p : ℕ) (A : Finset ℕ) (f : ℕ → ℕ) (D : Finset ℕ) :
    0 ≤ distSq p A f D := sum_nonneg fun _ _ => sq_nonneg _

/-- Both sides use the same partition of the p classes. -/
noncomputable def deviation (s p : ℕ) (A B : Finset ℕ) (D : Finset ℕ) : ℝ :=
  distSq p A (residue s 0 p) D + distSq p B (· % p) (range p \ D)

theorem deviation_nn (s p : ℕ) (A B D : Finset ℕ) :
    0 ≤ deviation s p A B D := add_nonneg (distSq_nn ..) (distSq_nn ..)

private theorem class_bound (h : Fits A B f g D) (hi : i ∈ range p) :
    (freq A f i - target p D i)^2 + (freq B g i - target p (range p \ D) i)^2 ≤
      (freq A f i)^2 + (freq B g i)^2 + (2 / (p:ℝ))^2 -
        (4 / p) * (freq A f i + freq B g i) + (4 / p) * (1 / B.card) := by
  by_cases hd : i ∈ D
  · have he : freq B g i ≤ 1 / (B.card:ℝ) := div_le_div_of_nonneg_right
      (by exact_mod_cast h.exceptional i hd) (by positivity)
    have hu := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 4 / p)
    simp only [target,ite_true,mem_sdiff,hd,not_true_eq_false,and_false,ite_false]
    simp only [div_eq_mul_inv] at hu ⊢
    linarith
  · have hz : freq A f i = 0 := freq_zero (fun he => hd (h.covers he))
    simp only [target,ite_false,mem_sdiff,hi,hd,not_false_eq_true,and_self,ite_true,hz]
    have ht : (0:ℝ) ≤ 4 / p * (1 / B.card) := by positivity
    simp only [div_eq_mul_inv] at ht ⊢
    linarith

theorem deviation_le (h : Fits A B (residue s 0 p) (· % p) D) (hp : Nat.Prime p)
    (ha : 0 < A.card) (hb : 0 < B.card) :
    deviation s p A B D ≤ collision A p (residue s 0 p) + collision B p (· % p)
      - 4 / (p:ℝ) + 4 / B.card := by
  have hr : ∀ a ∈ A, residue s 0 p a ∈ range p :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hc : ∀ b ∈ B, b % p ∈ range p := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold deviation distSq collision
  rw [← sum_add_distrib]
  refine (sum_le_sum (fun i hi => class_bound h hi)).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_add_distrib,freq_sum ha hr,freq_sum hb hc,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul]
  field_simp
  linarith

end CoprimeSums.Stability
