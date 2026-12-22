module

public import CoprimeSums.Rough.Primes
public import CoprimeSums.Rough.Basis
public import CoprimeSums.NegRes

/-!
# Coupling divisibility and independent flags at one prime

At most one of the distinct shifts can give a multiple of p when p
exceeds every shift. In that case force its singleton as the bad set.
On the other residues distribute the remaining probability. The slightly
larger odds ensure every singleton has enough mass. Averaging over one
period recovers the independent distribution exactly.
-/

@[expose] public section

open Finset

namespace CoprimeSums.Rough

variable {U Y : Finset ℕ} {p a r : ℕ}

noncomputable def localIdeal (U : Finset ℕ) (p : ℕ) :=
  ideal (fun _ => bias U.card p) U

noncomputable def point (a : ℕ) (Y : Finset ℕ) : ℝ :=
  if {a} = Y then 1 else 0

noncomputable def spare (U : Finset ℕ) (p : ℕ) (Y : Finset ℕ) :=
  ((p:ℝ) * localIdeal U p Y - ∑ a ∈ U, point a Y) / ((p:ℝ) - U.card)

/-- The argument r represents the residue of the negative translation. -/
noncomputable def flagLaw (U : Finset ℕ) (p r : ℕ) (Y : Finset ℕ) :=
  if r ∈ U then point r Y else spare U p Y

theorem flag_forced (ha : a ∈ U) (hy : flagLaw U p a Y ≠ 0) : a ∈ Y := by
  by_contra h
  have hn : ({a} : Finset ℕ) ≠ Y := fun he => h (he ▸ mem_singleton_self a)
  exact hy (by simp [flagLaw,ha,point,hn])

theorem local_total (hp : 8*(2*U.card+1) < p) :
    ∑ Y ∈ U.powerset, localIdeal U p Y = 1 :=
  ideal_total (fun _ _ => (bias_bounds hp).1)

private theorem enough_singletons (hp : 8*(2*U.card+1) < p) (a : ℕ) :
    1 ≤ (p:ℝ) * localIdeal U p {a} := by
  let w := bias U.card p
  have h : (8:ℝ)*(2*U.card+1) < p := by exact_mod_cast hp
  have ht : 0 < (p:ℝ) - (2*U.card+1) := by linarith
  have hw : 0 ≤ w := (bias_bounds hp).1
  have he : ((p:ℝ) - (2*U.card+1))*w = 1 := by unfold w bias; field_simp
  have hu : (U.card:ℝ)*w ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right h.le hw]
  have hv := volume_small (E := U) (w := fun _ => w) (fun _ _ => hw)
    (by simpa [sum_const,nsmul_eq_mul] using hu)
  rw [sum_const,nsmul_eq_mul] at hv
  have hv' : 0 < volume (fun _ => w) U := zero_lt_one.trans_le (volume_one (fun _ _ => hw))
  change 1 ≤ (p:ℝ) * ideal (fun _ => w) U {a}
  rw [ideal,weight,prod_singleton,← mul_div_assoc,one_le_div hv']
  linarith

private theorem spare_nn (hp : 8*(2*U.card+1) < p) (hy : Y ⊆ U) : 0 ≤ spare U p Y := by
  have h : (U.card:ℝ) < p := by exact_mod_cast (show U.card < p by omega)
  apply div_nonneg _ (sub_nonneg.mpr h.le)
  apply sub_nonneg.mpr
  by_cases hs : ∃ a ∈ U, ({a} : Finset ℕ) = Y
  · obtain ⟨a,ha,rfl⟩ := hs
    simpa [point,ha] using enough_singletons hp a
  · have he : ∑ a ∈ U, point a Y = 0 := sum_eq_zero fun a ha =>
      ite_eq_right (fun h => hs ⟨a,ha,h⟩)
    rw [he]
    exact mul_nonneg (Nat.cast_nonneg _) (ideal_nn (fun _ _ => (bias_bounds hp).1) hy)

theorem flag_nn (hp : 8*(2*U.card+1) < p) (hy : Y ⊆ U) (r : ℕ) :
    0 ≤ flagLaw U p r Y := by
  unfold flagLaw
  split
  · unfold point; split <;> norm_num
  · exact spare_nn hp hy

private theorem point_total (ha : a ∈ U) : ∑ Y ∈ U.powerset, point a Y = 1 := by
  simp [point,ha]

theorem flag_total (hp : 8*(2*U.card+1) < p) (r : ℕ) :
    ∑ Y ∈ U.powerset, flagLaw U p r Y = 1 := by
  by_cases hr : r ∈ U
  · simpa only [flagLaw,ite_eq_left hr] using point_total hr
  have h : (U.card:ℝ) < p := by exact_mod_cast (show U.card < p by omega)
  simp only [flagLaw,ite_eq_right hr,spare,div_eq_mul_inv]
  rw [← sum_mul,sum_sub_distrib,← mul_sum,local_total hp,mul_one,
    sum_comm (s := U.powerset),sum_congr rfl (fun a ha => point_total ha),sum_const,nsmul_eq_mul,
    mul_one,mul_inv_cancel₀ (sub_pos.mpr h).ne']

theorem flag_average (hp : 8*(2*U.card+1) < p) (hu : U ⊆ range p) (Y : Finset ℕ) :
    ∑ r ∈ range p, flagLaw U p r Y = p * localIdeal U p Y := by
  have h : (U.card:ℝ) < p := by exact_mod_cast (show U.card < p by omega)
  have he : ∑ r ∈ U, flagLaw U p r Y = ∑ r ∈ U, point r Y :=
    sum_congr rfl fun r hr => ite_eq_left hr
  have hs : ∑ r ∈ range p \ U, flagLaw U p r Y =
      ∑ _r ∈ range p \ U, spare U p Y :=
    sum_congr rfl fun r hr => ite_eq_right (mem_sdiff.mp hr).2
  rw [← sum_sdiff hu,he,hs,sum_const,nsmul_eq_mul,card_sdiff_of_subset hu,card_range,
    Nat.cast_sub (by omega),spare,mul_div_cancel₀ _ (sub_pos.mpr h).ne',sub_add_cancel]

theorem negRes_eq (hp : 0 < p) (hr : r < p) (b : ℕ) :
    negRes p b = r ↔ b ≡ negRes p r [MOD p] := by
  have he : b ≡ negRes p r [MOD p] ↔ b % p = negRes p r := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (show negRes p r < p from Nat.mod_lt _ hp)]
  rw [he]
  constructor
  · intro h
    have hd : p ∣ r+b := dvd_of_negRes hp (by rwa [Nat.mod_eq_of_lt hr])
    rw [add_comm] at hd
    by_contra hh
    exact avoid_negRes hp (Nat.mod_lt b hp) (Ne.symm hh)
      (Nat.modEq_zero_iff_dvd.mp (((Nat.mod_modEq b p).add_right r).trans
        (Nat.modEq_zero_iff_dvd.mpr hd)))
  · intro h
    have hd : p ∣ b+r := dvd_of_negRes hp h.symm
    rw [add_comm] at hd
    exact by_contra fun hh => avoid_negRes hp hr hh hd

end CoprimeSums.Rough
