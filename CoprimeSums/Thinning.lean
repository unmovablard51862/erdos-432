module

public import CoprimeSums.Pool
public import CoprimeSums.NegRes
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Choosing a common residue for all future rows

At a new prime at least half the residues are available after accounting for
the old columns. For each candidate list, sum the fractions lost by choosing
each available residue. The sum is at most one. Averaging the total over all
the lists gives one choice protecting every list simultaneously.
-/

@[expose] public section

open Finset

namespace CoprimeSums

private noncomputable def loss (p : ℕ) (X : Finset ℕ) (r : ℕ) : ℝ :=
  ((X.filter (fun b => negRes p b = r)).card : ℝ) / X.card

private theorem total_loss (p : ℕ) (X R : Finset ℕ) :
    (∑ r ∈ R, loss p X r) ≤ 1 := by
  simp only [loss, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter X R (negRes p), ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)).trans (div_self_le_one _)

private theorem safe_residue {p D : ℕ} (O : Finset ℕ)
    (I : Finset (Finset ℕ)) (X : Finset ℕ → Finset ℕ)
    (hp : 2 * O.card < p) (hd : 2 * I.card ≤ D) :
    ∃ r < p, (∀ b ∈ O, negRes p b ≠ r) ∧
      ∀ s ∈ I, loss p (X s) r ≤ (D : ℝ) / p := by
  let R := range p \ O.image (negRes p)
  have hr : p ≤ 2 * R.card := by
    dsimp [R]
    rw [card_sdiff, card_range]
    have h := (card_le_card (inter_subset_left (s₁ := O.image (negRes p))
      (s₂ := range p))).trans card_image_le
    omega
  have hr' : R.Nonempty := card_pos.mp (by omega)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have avg : (∑ r ∈ R, ∑ s ∈ I, loss p (X s) r) ≤ ∑ _r ∈ R, (D : ℝ) / p := by
    rw [sum_comm]
    apply le_trans (b := ∑ _s ∈ I, (1 : ℝ))
    · exact sum_le_sum fun s _ => total_loss _ _ _
    simp only [sum_const, nsmul_eq_mul, mul_one, ← mul_div_assoc]
    rw [le_div_iff₀ hp']
    have h : I.card * p ≤ R.card * D := calc
      _ ≤ I.card * (2 * R.card) := Nat.mul_le_mul_left _ hr
      _ = R.card * (2 * I.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
    exact_mod_cast h
  obtain ⟨r, hr, hsum⟩ := exists_le_of_sum_le hr' avg
  obtain ⟨hrp, hro⟩ := mem_sdiff.mp hr
  refine ⟨r, mem_range.mp hrp, fun b hb he => hro (mem_image.mpr ⟨b,hb,he⟩), ?_⟩
  intro s hs
  apply le_trans _ hsum
  exact single_le_sum (f := fun t => loss p (X t) r)
    (fun _ _ => by unfold loss; positivity) hs

private theorem keep_many {p r D : ℕ} {s Y : Finset ℕ}
    (h : loss p (passing s Y) r ≤ (D : ℝ) / p) :
    (passing s Y).card * (1 - (D : ℝ) / p) ≤
      ((passing s (Y.filter (fun b => negRes p b ≠ r))).card : ℝ) := by
  let X := passing s Y
  have he : passing s (Y.filter (fun b => negRes p b ≠ r)) =
      X.filter (fun b => ¬negRes p b = r) := by
    ext b
    simp only [X, mem_passing, mem_filter, ne_eq, and_assoc, and_comm]
  rw [he]
  change (X.card : ℝ) * _ ≤ _
  by_cases hz : X.card = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    positivity
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hl : ((X.filter (fun b => negRes p b = r)).card : ℝ) ≤ (D : ℝ) / p * X.card :=
    (div_le_iff₀ hx).mp h
  have hc := congrArg (Nat.cast (R := ℝ))
    (card_filter_add_card_filter_not (s := X) (fun b => negRes p b = r))
  rw [Nat.cast_add] at hc
  linarith

/-- All the surviving columns, new and old, leave a common choice for
future rows at every prime in S. Each prescribed primality pattern retains
at least the indicated fraction of its original witnesses. -/
theorem thin {D : ℕ} (S O U Y : Finset ℕ)
    (hd : 2 * U.powerset.card ≤ D) (hp : ∀ p ∈ S, 2 * O.card < p ∧ D < p) :
    ∃ C ⊆ Y, (∀ p ∈ S, ∃ r < p, ∀ b ∈ O ∪ C, ¬p ∣ r + b) ∧
      ∀ s ⊆ U, (passing s Y).card * retain D S ≤ ((passing s C).card : ℝ) := by
  induction S using Finset.induction_on generalizing Y with
  | empty => exact ⟨Y, Subset.rfl, by simp, fun _ _ => by simp [retain]⟩
  | @insert p S hps ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hS : ∀ q ∈ S, 2 * O.card < q ∧ D < q :=
      fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨r,hr,ho,hc⟩ :=
      safe_residue O U.powerset (fun s => passing s Y) hp'.1 hd
    let Y' := Y.filter (fun b => negRes p b ≠ r)
    obtain ⟨C,hsub,hav,hpass⟩ := ih Y' hS
    refine ⟨C,hsub.trans (filter_subset _ _),?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · refine ⟨r,hr, fun b hb => avoid_negRes (by omega) hr ?_⟩
        rcases mem_union.mp hb with h | h
        · exact ho b h
        · exact (mem_filter.mp (hsub h)).2
      · exact hav q hq
    · intro s hs
      have hk := keep_many (hc s (mem_powerset.mpr hs))
      have hpos : 0 ≤ retain D S := retain_nonneg fun q hq => (hS q hq).2
      rw [retain, prod_insert hps, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hk hpos).trans (hpass s hs)

end CoprimeSums
