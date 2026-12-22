module

public import CoprimeSums.Upper.Sums
public import CoprimeSums.Upper.Primes

/-!
# Counting collisions modulo many primes

Two distinct integers at distance at most 2^m agree modulo at most
m different primes. By Cauchy-Schwarz this prevents a large set from
occupying too few residue classes for too many primes at once.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Upper

variable {A P : Finset ℕ} {s X Y a b p m : ℕ}

def collisions (A : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ a ∈ A, ∑ b ∈ A, if f b = f a then 1 else (0:ℕ)

theorem collisions_lower (A : Finset ℕ) (f : ℕ → ℕ) :
    A.card^2 ≤ (A.image f).card * collisions A f := by
  let w := fun y => (A.filter (fun a => f a = y)).card
  have hx (a : ℕ) (ha : a ∈ A) : f a ∈ A.image f := mem_image_of_mem f ha
  have he : ∑ y ∈ A.image f, w y = A.card := (card_eq_sum_card_fiberwise
    (f := f) (s := A) (t := A.image f) (fun _ ha => hx _ ha)).symm
  have he' : ∑ y ∈ A.image f, (w y)^2 = collisions A f := by
    calc
      _ = ∑ y ∈ A.image f, ∑ a ∈ A with f a = y, w (f a) := by
        apply sum_congr rfl
        intro y _
        have h : (∑ a ∈ A with f a = y, w (f a)) =
            ∑ _a ∈ A with f _a = y, w y := by
          apply sum_congr rfl
          intro a ha
          rw [(mem_filter.mp ha).2]
        rw [h,sum_const,Nat.nsmul_eq_mul,sq]
      _ = ∑ a ∈ A, w (f a) := sum_fiberwise_of_maps_to hx _
      _ = _ := by simp only [collisions,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one,w]
  simpa only [one_mul,one_pow,sum_const,Nat.nsmul_eq_mul,mul_one,he,he'] using
    sum_mul_sq_le_sq_mul_sq (A.image f) (fun _ => (1:ℕ)) w

private theorem diff (hp : ∀ p ∈ P, Nat.Prime p) (ha : a ≤ 2^m) (h : b < a) :
    (P.filter (fun p => b ≡ a [MOD p])).card ≤ m := by
  refine le_trans (card_le_card ?_) (factor_bound ((Nat.sub_le a b).trans ha))
  intro p hp'
  obtain ⟨hmem,he⟩ := mem_filter.mp hp'
  exact Nat.mem_primeFactors.mpr ⟨hp _ hmem,(Nat.modEq_iff_dvd' h.le).mp he,
    (Nat.sub_pos_of_lt h).ne'⟩

private theorem pair_count (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : a ≤ 2^m) (hb : b ≤ 2^m) (s X : ℕ) :
    (∑ p ∈ P, if residue s X p b = residue s X p a then 1 else (0:ℕ)) ≤
      m + if a=b then P.card else 0 := by
  have he : (∑ p ∈ P, if residue s X p b = residue s X p a then 1 else (0:ℕ)) =
      (P.filter (fun p => b ≡ a [MOD p])).card := by
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
    exact congrArg card (filter_congr fun _ hp' => residue_eq (hp _ hp'))
  rw [he]
  rcases lt_trichotomy b a with h|rfl|h
  · exact (diff hp ha h).trans (Nat.le_add_right _ _)
  · rw [ite_eq_left rfl]
    exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
  · have h' : P.filter (fun p => b ≡ a [MOD p]) = P.filter (fun p => a ≡ b [MOD p]) :=
      filter_congr fun _ _ => ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    rw [h']
    exact (diff hp hb h).trans (Nat.le_add_right _ _)

theorem collisions_upper (ha : ∀ a ∈ A, a ≤ 2^m) (hp : ∀ p ∈ P, Nat.Prime p)
    (s X : ℕ) :
    ∑ p ∈ P, collisions A (residue s X p) ≤ A.card * (A.card*m + P.card) := by
  unfold collisions
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, (m + if a=b then P.card else 0) := by
      apply sum_le_sum
      intro a ha'
      rw [sum_comm]
      exact sum_le_sum fun b hb' => pair_count hp (ha _ ha') (ha _ hb') s X
    _ = _ := by
      rw [← Nat.nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro a ha'
      simp [sum_add_distrib,ha']

end CoprimeSums.Upper
