module

public import CoprimeSums.Rough.Collision

/-!
# Meeting several lower bounds in a common rectangle

Work in increasing order of the scales, allowing repeated indices.
Columns already selected are good for every subsequent target.
Only O(1) forbidden residues per existing column need to be avoided,
where the constant can depend on the fixed shifts and hit probability.
-/

@[expose] public section

open Filter Finset CoprimeSums.Uniform

namespace CoprimeSums.Rough

variable {n i M r c : ℕ} {s D : Finset ℕ} {μ : Law}

theorem length_mono : Monotone length :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem le_length (n : ℕ) : 2^n ≤ length n :=
  Nat.pow_le_pow_right (by decide) (by omega)

private theorem fill_one (h : Spread n (interval n M r) μ)
    (hm : 1 ≤ (i:ℝ) * μ.mass (roughJoint s)) (hs : s.Nonempty)
    (hr : Rect s D) (hn : 0 < n)
    (ha : ∀ a ∈ s, a ≤ 2^n) (hb : ∀ b ∈ D, b ≤ 2*length n)
    (hc : fee i s.card ≤ c) (hc' : 0 < c) :
    ∃ C : Finset ℕ, D ⊆ C ∧ Rect s C ∧ 2^n ≤ c*C.card ∧
      ∀ b ∈ C, b ∈ D ∨ b ∈ interval n M r ∧ b ∈ roughJoint s := by
  have step (k : ℕ) :
      ∃ C : Finset ℕ, D ⊆ C ∧ Rect s C ∧ (k ≤ C.card ∨ 2^n ≤ c*C.card) ∧
        ∀ b ∈ C, b ∈ D ∨ b ∈ interval n M r ∧ b ∈ roughJoint s := by
    induction k with
    | zero => exact ⟨D,Subset.rfl,hr,Or.inl (Nat.zero_le _),fun _ hb => Or.inl hb⟩
    | succ k ih =>
      obtain ⟨C,hsub,hrect,hcard,hmem⟩ := ih
      rcases le_or_gt (2^n) (c*C.card) with he|he
      · exact ⟨C,hsub,hrect,Or.inr he,hmem⟩
      have hbound (b : ℕ) (h' : b ∈ C) : b ≤ 2*length n :=
        (hmem b h').elim (hb b) (fun h'' => (mem_interval.mp h''.1).1.2)
      obtain ⟨b,hb',hb'',hnew,hr'⟩ := extend_of_room h hm hs hrect hn ha hbound
        ((Nat.mul_le_mul_right _ hc).trans_lt he)
      refine ⟨insert b C,hsub.trans (subset_insert _ _),hr',Or.inl ?_,?_⟩
      · rw [card_insert_of_notMem hnew]
        exact Nat.succ_le_succ (hcard.resolve_right he.not_ge)
      · intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact Or.inr ⟨hb',hb''⟩
        · exact hmem _ hy
  obtain ⟨C,hsub,hrect,hcard,hmem⟩ := step (2^n)
  exact ⟨C,hsub,hrect,hcard.elim (fun h' => h'.trans (Nat.le_mul_of_pos_left _ hc')) id,hmem⟩

theorem fill {J : Finset ℕ} {N : ℕ → ℕ}
    (hs : s.Nonempty) (ha : ∀ a ∈ s, 0 < a)
    (hc : fee i s.card ≤ c) (hc' : 0 < c)
    (h : ∀ j ∈ J, 0 < N j ∧ (∀ a ∈ s, a ≤ 2^(N j)) ∧
      ∃ μ, Spread (N j) (interval (N j) M r) μ ∧ 1 ≤ (i:ℝ) * μ.mass (roughJoint s)) :
    ∃ D : Finset ℕ, Rect s D ∧
      (∀ j ∈ J, 2^(N j) ≤ c*(D.filter (· ≤ 2*length (N j))).card) ∧
      ∀ b ∈ D, b ∈ roughJoint s ∧ ∃ j ∈ J, b ∈ interval (N j) M r := by
  induction J using induction_on_max_value N with
  | empty => exact ⟨∅,⟨ha,by simp,by simp⟩,by simp,by simp⟩
  | insert j J _ hmax ih =>
    obtain ⟨D,hr,hcnt,hmem⟩ := ih (fun _ hk => h _ (mem_insert_of_mem hk))
    obtain ⟨hn,ha',μ,hμ,hpos⟩ := h j (mem_insert_self _ _)
    have hb (b : ℕ) (hb : b ∈ D) : b ≤ 2*length (N j) := by
      obtain ⟨_,k,hk,hk'⟩ := hmem b hb
      exact (mem_interval.mp hk').1.2.trans (Nat.mul_le_mul_left _ (length_mono (hmax k hk)))
    obtain ⟨C,hsub,hr',hcnt',hmem'⟩ := fill_one hμ hpos hs hr hn ha' hb hc hc'
    refine ⟨C,hr',?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · apply hcnt'.trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro b h'
        exact mem_filter.mpr ⟨h',(hmem' _ h').elim (hb b)
          (fun h'' => (mem_interval.mp h''.1).1.2)⟩
      · exact (hcnt k hk).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hsub)))
    · intro b hb'
      rcases hmem' b hb' with hb'|⟨hnew,hnew'⟩
      · obtain ⟨hrb,k,hk,hk'⟩ := hmem b hb'
        exact ⟨hrb,k,mem_insert_of_mem hk,hk'⟩
      · exact ⟨hnew',j,mem_insert_self _ _,hnew⟩

end CoprimeSums.Rough
