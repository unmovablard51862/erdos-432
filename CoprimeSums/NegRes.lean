module

public import CoprimeSums.Retention

@[expose] public section

open Filter

namespace CoprimeSums

/-- The forbidden residue for a row when b is a column. -/
def negRes (p b : ℕ) := (p - b % p) % p

theorem avoid_negRes {p b a : ℕ} (hp : 0 < p) (ha : a < p) (hne : negRes p b ≠ a) :
    ¬p ∣ a + b := by
  intro hd
  have hh : negRes p b + b ≡ 0 [MOD p] := by
    have h := (Nat.mod_modEq (p - b % p) p).add (Nat.mod_modEq b p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt b hp).le] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
  have he := Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
    (hh.trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show negRes p b < p from Nat.mod_lt _ hp)] at he
  exact hne he

theorem dvd_of_negRes {p b a : ℕ} (hp : 0 < p) (he : negRes p b = a % p) :
    p ∣ a + b := by
  have h := (Nat.mod_modEq (p - b % p) p).add (Nat.mod_modEq b p).symm
  rw [Nat.sub_add_cancel (Nat.mod_lt b hp).le] at h
  have ha : a ≡ negRes p b [MOD p] := by
    rw [he]
    exact (Nat.mod_modEq a p).symm
  exact Nat.modEq_zero_iff_dvd.mp (((ha.add_right b).trans h).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))

end CoprimeSums
