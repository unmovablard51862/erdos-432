module

public import CoprimeSums.Rough.Scale

/-!
# Controlling collisions at primes above the roughness threshold

A small bound on the probability of a single integer is insufficient.
We need a bound on the whole residue class that could share a prime
factor with an earlier sum. Transfer on a finer progression gives it.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {U P : Finset ℕ} {n M p r : ℕ}

theorem error_small (hn : 0 < n) (hm : 0 < M) (hm' : M ≤ 2^n) :
    (2:ℝ)^n * error n ≤ (length n:ℝ)/M := by
  apply (le_div_iff₀ (by positivity)).mpr
  unfold error length degree
  push_cast
  apply (mul_le_mul_of_nonneg_left (by exact_mod_cast hm' : (M:ℝ) ≤ 2^n) (by positivity)).trans
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem interval_mod (hm : M ≤ 2^n) (hp : Nat.Prime p) (hp' : 2^n < p)
    (hM : 0 < M) (a : ℕ) :
    ∃ s, ∀ b ∈ interval n M r, p ∣ a+b → b ∈ interval n (p*M) s := by
  have hco : p.Coprime M := hp.coprime_iff_not_dvd.mpr
    (fun hd => hp'.not_ge ((Nat.le_of_dvd hM hd).trans hm))
  obtain ⟨s,hs,hs'⟩ := Nat.chineseRemainder hco (negRes p a) r
  refine ⟨s,?_⟩
  intro b hb hd
  obtain ⟨hi,he⟩ := mem_interval.mp hb
  apply mem_interval.mpr
  refine ⟨hi,(Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨?_,he.trans hs'.symm⟩⟩
  apply Nat.ModEq.trans _ hs.symm
  have hx : negRes p a = b % p := by
    by_contra hne
    rw [add_comm] at hd
    exact avoid_negRes hp.pos (Nat.mod_lt b hp.pos) hne
      (Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq b p).add_right a).trans
        (Nat.modEq_zero_iff_dvd.mpr hd)))
  rw [hx]
  exact (Nat.mod_modEq _ _).symm

namespace Plan

variable (B : Plan (bias U.card) P U n)

private theorem upper_mod (h : Setup U P n) (hm : 0 < M)
    (hP : ∀ q ∈ P, ¬q ∣ M) (r : ℕ) :
    B.total (sample U P (interval n M r)) ≤ (length n:ℝ) / M * B.I U + error n := by
  have he := (B.cut_control h).accurate h.toValid h.bit (length n + 1) (length n) M r hm hP
  have hu := (abs_le.mp (he ∅ (empty_subset _) (by simp))).2
  rw [parseval (fun x hx => (h.bounds x hx).1)] at hu
  change B.total (sample U P (interval n M r)) - (length n:ℝ)/M * B.norm ≤ error n at hu
  have hv := (B.norm_bounds h.nn h.pos).2
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (length n:ℝ)/M)]

theorem progression_bound (h : Setup U P n) (hm : 0 < M) (hm' : M ≤ 2^n)
    (hP : ∀ q ∈ P, ¬q ∣ M) (hq : ∀ q ∈ P, q ≤ 2^n)
    (hp : Nat.Prime p) (hp' : 2^n < p) (s r : ℕ) :
    (2:ℝ)^n * B.total (sample U P (interval n (p*M) s)) ≤
      8 * B.total (sample U P (interval n M r)) := by
  have hh (q : ℕ) (hx : q ∈ P) : ¬q ∣ p*M := by
    intro he
    have hq' := h.prime _ hx
    have hd := (hq'.dvd_mul.mp he).resolve_right (hP _ hx)
    have hqp := (Nat.prime_dvd_prime_iff_eq hq' hp).mp hd
    exact (hq _ hx).not_gt (hqp.symm ▸ hp')
  have hu := B.upper_mod h (Nat.mul_pos hp.pos hm) hh s
  have ha := (B.cut_control h).accurate h.toValid h.bit (length n + 1) (length n) M r hm hP
  have hl := (B.total_bounds h (fits h hm hm') ha).1
  have hi := B.I_one (Subset.rfl : U ⊆ U)
  have hi' := zero_le_one.trans hi
  have hpp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ : (2:ℝ)^n * ((length n:ℝ)/(↑(p*M : ℕ)) * B.I U) ≤
      (length n:ℝ)/M * B.I U := by
    rw [← mul_assoc,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ hi'
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hp'.le : (2:ℝ)^n ≤ p) (by positivity)).trans
    exact le_of_eq (by field_simp)
  have h₂ := (error_small h.pos hm hm').trans
    (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (length n:ℝ)/M) hi)
  apply (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^n)).trans
  change (length n:ℝ)/M * B.I U ≤ 4 * B.total (sample U P (interval n M r)) at hl
  linarith

end Plan
end CoprimeSums.Rough
