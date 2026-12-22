module

public import CoprimeSums.Rough.Translations

/-!
# An elementary grouped sieve for rough translates

The bound works for every sufficiently large n, for any fixed finite
family of disjoint groups with admissible union. Different shifts of a
single translation may succeed. The success event is absence of prime
factors at most 2^n, for translations around 2^(100000 n).
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums.Rough

variable {U : Finset ℕ} {W n : ℕ}

private theorem progression (ha : Admissible U) (W : ℕ) :
    ∃ r, ∀ n, interval n (primorial W) r ⊆ candidates W (length n) U := by
  classical
  have hx (p : ℕ) (hp : p ∈ Nat.primesLE W) := ha p (Nat.prime_of_mem_primesLE hp)
  unfold Missing at hx
  choose! z hz hm using hx
  have hpos : ∀ p ∈ Nat.primesLE W, p ≠ 0 := fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpair : (↑(Nat.primesLE W) : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hne
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset (fun p => negRes p (z p)) id
    (Nat.primesLE W) hpos hpair
  refine ⟨r,?_⟩
  intro n b hb
  obtain ⟨hb,he⟩ := mem_interval.mp hb
  refine mem_candidates.mpr ⟨hb,?_⟩
  intro a hA p hp
  obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
  have hdiv := hp'.dvd_primorial_iff.mpr hle
  have hn : negRes p b = z p :=
    (negRes_eq hp'.pos (hz p hp) b).mpr ((he.of_dvd hdiv).trans (hr p hp))
  intro hd
  exact avoid_negRes hp'.pos (Nat.mod_lt a hp'.pos)
    (by rw [hn]; exact (hm p hp a hA).symm)
    (Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq a p).add_right b).trans
      (Nat.modEq_zero_iff_dvd.mpr hd)))

/-- No asymptotic result on primes or on prime tuples is assumed. -/
theorem sieve {i : ℕ} (F : Family groupSize i) (ha : Admissible F.U)
    (hw : 8*(2*F.U.card+1) ≤ W) (hu : ∀ a ∈ F.U, a ≤ W) :
    ∃ r, (∀ n, interval n (primorial W) r ⊆ candidates W (length n) F.U) ∧
      ∀ᶠ n in atTop, ∃ μ, Distribution F W n (interval n (primorial W) r) μ := by
  obtain ⟨r,hr⟩ := progression ha W
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop F.U.card,
    eventually_ge_atTop (primorial W),plans_late F hw] with n hn hn' hm hb
  have h := setup_window hw hu hn hn'
  obtain ⟨B,he⟩ := hb
  apply distribution_of_plan F h B he (primorial_pos W) (hm.trans Nat.lt_two_pow_self.le) _ (hr n)
  intro p hp hd
  obtain ⟨_,hp',hlt⟩ := mem_window.mp hp
  exact hlt.not_ge (hp'.dvd_primorial_iff.mp hd)

end CoprimeSums.Rough
