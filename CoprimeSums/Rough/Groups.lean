module

public import CoprimeSums.Rough.Plan
public import CoprimeSums.Finite

/-!
# Assigning the allowances to disjoint groups of shifts

Group j has 2^(2^(j+1)) members and 2^(j+1) bands per member.
Its total allowance is exactly 2^(-j-1).
-/

@[expose] public section

open Finset Filter

namespace CoprimeSums.Rough

variable {i W : ℕ} (F : Family groupSize i)

noncomputable def label (a : ℕ) := if ha : a ∈ F.U then ((F.used a).mp ha).choose else 0

theorem label_spec {j a : ℕ} (hj : j < i) (ha : a ∈ F.H j) : label F a = j := by
  have h := F.sub hj ha
  have he := ((F.used a).mp h).choose_spec
  rw [label,dite_eq_left h]
  generalize ((F.used a).mp h).choose = k at he ⊢
  rcases lt_trichotomy k j with hlt|he'|hlt
  · exact ((disjoint_left.mp (F.sep j hj _ hlt)) he.2 ha).elim
  · exact he'
  · exact ((disjoint_left.mp (F.sep k he.1 _ hlt)) ha he.2).elim

def bands (j : ℕ) : ℕ := 2^(j+1)

private theorem group_budget :
    ∑ a ∈ F.U, allowance (groupSize (label F a)) (bands (label F a)) ≤ 2 := by
  have hu : F.U = (range i).biUnion F.H := by
    ext a
    simp only [F.used,mem_biUnion,mem_range]
  have hd : (↑(range i) : Set ℕ).PairwiseDisjoint F.H := by
    intro j hj k hk hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact F.sep k (mem_range.mp hk) _ h
    · exact (F.sep j (mem_range.mp hj) _ h).symm
  rw [hu,sum_biUnion hd]
  apply le_trans _ (decay_total i)
  apply sum_le_sum
  intro j hj
  have hh := mem_range.mp hj
  have he (a : ℕ) (ha : a ∈ F.H j) :
      allowance (groupSize (label F a)) (bands (label F a)) = allowance (groupSize j) (bands j) := by
    rw [label_spec F hh ha]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,F.size j hh]
  have hp : 0 < (groupSize j:ℝ) := by exact_mod_cast groupSize_pos j
  unfold allowance bands decay
  push_cast
  rw [pow_succ]
  field_simp
  linarith

theorem plans_late (hw : 8*(2*F.U.card+1) ≤ W) :
    ∀ᶠ n in atTop, ∃ B : Plan (bias F.U.card) (window W (2^n)) F.U n,
      ∀ j < i, ∀ a ∈ F.H j, B.J a = groupSize j := by
  have hall (a : ℕ) : ∀ᶠ n in atTop, Nonempty
      (Trial (bias F.U.card) bits (window W (2^n)) n (groupSize (label F a)) (bands (label F a))) :=
    trial_late hw (by unfold bands; positivity) le_rfl
  filter_upwards [eventually_all_finset F.U |>.mpr (fun a _ => hall a)] with n hn
  let B : Plan (bias F.U.card) (window W (2^n)) F.U n := {
    J := fun a => groupSize (label F a)
    m := fun a => bands (label F a)
    positive := fun _ _ => ⟨groupSize_pos _,by unfold bands; positivity⟩
    budget := group_budget F
    tr := fun a ha => (hn a ha).some
  }
  refine ⟨B,fun j hj a ha => ?_⟩
  exact congrArg groupSize (label_spec F hj ha)

end CoprimeSums.Rough
