module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Multiobjective.SetOrder

import Mathlib.Order.Zorn

/-!
# Cone-Minimal Sets and Jahn's Domination Property

This module defines the set of cone-minimal elements `PaperLib.Multiobjective.minimalSet C B` of a
subset `B ⊆ Z` and proves Jahn's domination property for compact subsets relative to proper convex
cones in real topological vector spaces:

1. **Minimal set**: `PaperLib.Multiobjective.minimalSet C B := {y : Z | IsConeMinimal C B y}`, with
   `minimalSet_def`, `@[simp, grind =] mem_minimalSet_iff`, `minimalSet_subset`, and the
   salient-cone intersection equivalence `B ∩ ({y} - C) = {y}`
   (`mem_minimalSet_iff_inter_sub_eq_singleton`).
2. **Existence and Jahn's domination property**: for every proper cone `K : ProperCone ℝ E` in a
   real topological vector space `E` and every compact subset `B ⊆ E`, every `b ∈ B` is dominated
   with respect to `K` by some minimal element `m ∈ minimalSet (K : Set E) B`
   (`exists_minimalSet_coneLe_of_isCompact`). Consequently, `minimalSet (K : Set E) B` is
   nonempty when `B` is nonempty (`minimalSet_nonempty_of_isCompact`) and satisfies Jahn's
   domination identities `(K : Set E) + minimalSet (K : Set E) B = (K : Set E) + B` and
   `minimalSet (K : Set E) B + (K : Set E) = B + (K : Set E)`.
3. **Witnesses and sharpness**: on `ℝ` ordered by `nonnegRealCone`, `minimalSet` of `[1, 2]` is
   `{1}` satisfying the domination equality, whereas on the noncompact set `(0, ∞)` one has
   `minimalSet nonnegRealCone (0, ∞) = ∅`, demonstrating sharpness of compactness in Jahn's theorem.

## Main declarations

- `PaperLib.Multiobjective.minimalSet`, `PaperLib.Multiobjective.minimalSet_def`,
  `PaperLib.Multiobjective.mem_minimalSet_iff`, `PaperLib.Multiobjective.minimalSet_subset`,
  `PaperLib.Multiobjective.mem_minimalSet_iff_eq_of_salient`,
  `PaperLib.Multiobjective.mem_minimalSet_iff_inter_sub_eq_singleton`.
- `PaperLib.Multiobjective.exists_minimalSet_coneLe_of_isCompact`,
  `PaperLib.Multiobjective.minimalSet_nonempty_of_isCompact`,
  `PaperLib.Multiobjective.subset_minimalSet_add_of_isCompact`,
  `PaperLib.Multiobjective.add_minimalSet_eq_add_of_isCompact`,
  `PaperLib.Multiobjective.minimalSet_add_eq_add_of_isCompact`.
- `PaperLib.Multiobjective.minimalSet_nonnegRealCone_Icc`,
  `PaperLib.Multiobjective.minimalSet_nonnegRealCone_Ioi`,
  `PaperLib.Multiobjective.not_add_minimalSet_eq_add_Ioi`.

## References

- J. Jahn, *Vector Optimization: Theory, Applications, and Extensions*, Springer, 2004
  (doi:10.1007/978-3-540-24828-6).
- A. A. Khan, C. Tammer, and C. Zălinescu, *Set-Valued Optimization: An Introduction with
  Applications*, Springer, 2014 (doi:10.1007/978-3-642-54265-7).
- G. Y. Chen and J. Jahn, *Optimality conditions for set-valued optimization problems*, Math.
  Methods Oper. Res. 48 (1998), 187–200 (doi:10.1007/s001860050021).
- E. Hernández and L. Rodríguez-Marín, *Nonconvex scalarization in set optimization with
  set-valued maps*, J. Math. Anal. Appl. 325 (2007), 1–18 (doi:10.1016/j.jmaa.2006.01.033).
-/

public section

open scoped Pointwise

namespace PaperLib.Multiobjective

/-! ### Minimal elements of a subset -/

section MinimalSetDef

/-- The set of `C`-minimal elements of `B ⊆ Z`: `{y : Z | IsConeMinimal C B y}`. -/
@[expose] def minimalSet {Z : Type*} [Sub Z] (C : Set Z) (B : Set Z) : Set Z :=
  {y : Z | IsConeMinimal C B y}

/-- Definitional equality for `PaperLib.Multiobjective.minimalSet`. -/
lemma minimalSet_def {Z : Type*} [Sub Z] (C B : Set Z) :
    minimalSet C B = {y : Z | IsConeMinimal C B y} := rfl

/-- Membership in `minimalSet C B` means `IsConeMinimal C B y`. -/
@[simp, grind =] lemma mem_minimalSet_iff {Z : Type*} [Sub Z] {C B : Set Z} {y : Z} :
    y ∈ minimalSet C B ↔ IsConeMinimal C B y := .rfl

/-- Every `C`-minimal element of `B` belongs to `B`. -/
theorem minimalSet_subset {Z : Type*} [Sub Z] (C B : Set Z) : minimalSet C B ⊆ B :=
  fun _ hy ↦ hy.1

/-- When `0 ∈ C` and `C` is pointed, `y ∈ minimalSet C B` iff `y ∈ B` and no distinct `z ∈ B`
satisfies `coneLe C z y`. -/
theorem mem_minimalSet_iff_eq_of_salient {Z : Type*} [AddCommGroup Z] {C B : Set Z}
    (h0 : (0 : Z) ∈ C) (hsal : ∀ z ∈ C, -z ∈ C → z = 0) {y : Z} :
    y ∈ minimalSet C B ↔ y ∈ B ∧ ∀ z ∈ B, coneLe C z y → z = y := by
  rw [mem_minimalSet_iff, isConeMinimal_iff_eq_of_salient h0 hsal]

/-- When `0 ∈ C` and `C` is pointed, `y ∈ minimalSet C B` iff `y ∈ B` and
`B ∩ ({y} - C) = {y}`. -/
theorem mem_minimalSet_iff_inter_sub_eq_singleton {Z : Type*} [AddCommGroup Z] {C B : Set Z}
    (h0 : (0 : Z) ∈ C) (hsal : ∀ z ∈ C, -z ∈ C → z = 0) {y : Z} :
    y ∈ minimalSet C B ↔ y ∈ B ∧ B ∩ ({y} - C) = {y} := by
  rw [mem_minimalSet_iff_eq_of_salient h0 hsal, and_congr_right_iff]
  intro hyB
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨fun huniq ↦ ⟨⟨hyB, y, rfl, 0, h0, sub_zero y⟩, fun z hz ↦ ?_⟩,
    fun ⟨_, huniq⟩ z hzB hzy ↦ huniq z ⟨hzB, y, rfl, y - z, hzy, sub_sub_cancel y z⟩⟩
  obtain ⟨hzB, u, hu, c, hc, huc⟩ := hz
  rw [Set.mem_singleton_iff] at hu
  rw [hu] at huc
  exact huniq z hzB (by rw [coneLe_iff, ← huc, sub_sub_cancel]; exact hc)

end MinimalSetDef

/-! ### Jahn's domination property for compact sets -/

section JahnDomination

private lemma finset_chain_has_max {α : Type*} {r : α → α → Prop}
    (hr : ∀ a b, a ≠ b → r a b ∨ r b a)
    (hrefl : ∀ a, r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (u : Finset α) (hu : u.Nonempty) : ∃ m ∈ u, ∀ x ∈ u, r x m := by
  classical
  induction u using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hu)
  | @insert a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨a, Finset.mem_singleton_self a, fun x hx ↦ ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with hxa | hxs
      · rw [hxa]; exact hrefl a
      · simp at hxs
    · obtain ⟨m, hm_mem, hm_max⟩ := ih hsne
      by_cases ham : a = m
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with hxa | hxs
        · rw [hxa, ham]; exact hrefl m
        · exact hm_max x hxs
      · rcases hr a m ham with h | h
        · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with hxa | hxs
          · rw [hxa]; exact h
          · exact hm_max x hxs
        · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with hxa | hxs
          · rw [hxa]; exact hrefl a
          · exact htrans x m a (hm_max x hxs) h

/-- **Existence of dominating minimal elements**: if `K : ProperCone ℝ E` is a proper convex cone
in a real topological vector space `E` and `B ⊆ E` is compact, then every `b ∈ B` is dominated in
the `K`-order by some `m ∈ minimalSet (K : Set E) B`. -/
theorem exists_minimalSet_coneLe_of_isCompact {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (K : ProperCone ℝ E) {B : Set E}
    (hB : IsCompact B) {b : E} (hb : b ∈ B) :
    ∃ m ∈ minimalSet (K : Set E) B, coneLe (K : Set E) m b := by
  let S : Set E := {y : E | y ∈ B ∧ coneLe (K : Set E) y b}
  have hS_compact : IsCompact S :=
    hB.inter_right (K.isClosed.preimage (continuous_const.sub continuous_id))
  have hbS : b ∈ S := ⟨hb, coneLe_refl K.zero_mem b⟩
  let r : S → S → Prop := fun x y ↦ coneLe (K : Set E) y.1 x.1
  have hr_trans : ∀ {x y z : S}, r x y → r y z → r x z := fun hxy hyz ↦
    coneLe_trans (fun _ hu _ hv ↦ K.add_mem hu hv) hyz hxy
  have hchains : ∀ c : Set S, IsChain r c → ∃ ub : S, ∀ a ∈ c, r a ub := by
    intro c hc
    let t : c → Set E := fun x ↦ {y : E | coneLe (K : Set E) y x.1.1}
    have ht_closed : ∀ x : c, IsClosed (t x) := fun x ↦
      K.isClosed.preimage (continuous_const.sub continuous_id)
    have hfip : ∀ u : Finset c, (S ∩ ⋂ x ∈ u, t x).Nonempty := by
      intro u
      rcases u.eq_empty_or_nonempty with rfl | hune
      · exact ⟨b, hbS, by simp⟩
      · have hchain_c : ∀ x y : c, x ≠ y → r x.1 y.1 ∨ r y.1 x.1 := fun x y hxy ↦
          hc x.2 y.2 (fun heq ↦ hxy (Subtype.ext heq))
        obtain ⟨m, _, hm_max⟩ := finset_chain_has_max hchain_c
          (fun x ↦ coneLe_refl K.zero_mem x.1.1) (fun _ _ _ h1 h2 ↦ hr_trans h1 h2) u hune
        refine ⟨m.1.1, m.1.2, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
        exact hm_max x hx
    obtain ⟨ub, hubS, hub_inter⟩ := hS_compact.inter_iInter_nonempty t ht_closed hfip
    refine ⟨⟨ub, hubS⟩, fun a ha ↦ ?_⟩
    exact Set.mem_iInter.mp hub_inter ⟨a, ha⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded hchains (fun hxy hyz ↦ hr_trans hxy hyz)
  refine ⟨m.1, ⟨m.2.1, fun y hy hym ↦ ?_⟩, m.2.2⟩
  have hyS : y ∈ S := ⟨hy, coneLe_trans (fun _ hu _ hv ↦ K.add_mem hu hv) hym m.2.2⟩
  exact hm_max ⟨y, hyS⟩ hym

/-- For every nonempty compact subset `B` of a real topological vector space and every proper cone
`K : ProperCone ℝ E`, `minimalSet (K : Set E) B` is nonempty. -/
theorem minimalSet_nonempty_of_isCompact {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (K : ProperCone ℝ E) {B : Set E}
    (hB : IsCompact B) (hne : B.Nonempty) : (minimalSet (K : Set E) B).Nonempty := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨m, hm, _⟩ := exists_minimalSet_coneLe_of_isCompact K hB hb
  exact ⟨m, hm⟩

/-- Every compact subset `B` is contained in `minimalSet (K : Set E) B + (K : Set E)`. -/
theorem subset_minimalSet_add_of_isCompact {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (K : ProperCone ℝ E) {B : Set E}
    (hB : IsCompact B) : B ⊆ minimalSet (K : Set E) B + (K : Set E) := by
  intro b hb
  obtain ⟨m, hm, hmb⟩ := exists_minimalSet_coneLe_of_isCompact K hB hb
  exact ⟨m, hm, b - m, hmb, add_sub_cancel m b⟩

/-- **Jahn's domination property**: for a compact subset `B` and a proper cone `K : ProperCone ℝ E`
in a real topological vector space, `(K : Set E) + minimalSet (K : Set E) B = (K : Set E) + B`. -/
theorem add_minimalSet_eq_add_of_isCompact {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (K : ProperCone ℝ E) {B : Set E}
    (hB : IsCompact B) :
    (K : Set E) + minimalSet (K : Set E) B = (K : Set E) + B := by
  refine le_antisymm (Set.add_subset_add_left (minimalSet_subset (K : Set E) B)) ?_
  rintro _ ⟨k, hk, b, hb, rfl⟩
  obtain ⟨m, hm, hmb⟩ := exists_minimalSet_coneLe_of_isCompact K hB hb
  refine ⟨k + (b - m), K.add_mem hk hmb, m, hm, ?_⟩
  change k + (b - m) + m = k + b
  abel

/-- Right-added form of Jahn's domination property for compact `B`:
`minimalSet (K : Set E) B + (K : Set E) = B + (K : Set E)`. -/
theorem minimalSet_add_eq_add_of_isCompact {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] (K : ProperCone ℝ E) {B : Set E}
    (hB : IsCompact B) :
    minimalSet (K : Set E) B + (K : Set E) = B + (K : Set E) := by
  rw [add_comm (minimalSet (K : Set E) B), add_comm B, add_minimalSet_eq_add_of_isCompact K hB]

end JahnDomination

/-! ### Concrete witnesses -/

section Witnesses

/-- Positive witness on `ℝ` ordered by `nonnegRealCone`: `minimalSet nonnegRealCone [1, 2] = {1}`
and `nonnegRealCone + {1} = nonnegRealCone + [1, 2]`. -/
theorem minimalSet_nonnegRealCone_Icc :
    minimalSet (nonnegRealCone : Set ℝ) (Set.Icc 1 2) = {1} ∧
      (nonnegRealCone : Set ℝ) + minimalSet (nonnegRealCone : Set ℝ) (Set.Icc 1 2) =
        (nonnegRealCone : Set ℝ) + Set.Icc 1 2 := by
  have hmin : minimalSet (nonnegRealCone : Set ℝ) (Set.Icc 1 2) = {1} := by
    ext x
    rw [mem_minimalSet_iff, coe_nonnegRealCone, isConeMinimal_Ici_zero_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hle⟩ ↦ le_antisymm (hle 1 ⟨le_rfl, one_le_two⟩) hx.1, ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, one_le_two⟩, fun y hy ↦ hy.1⟩
  exact ⟨hmin, add_minimalSet_eq_add_of_isCompact nonnegRealCone isCompact_Icc⟩

/-- On the noncompact interval `(0, ∞)`, `minimalSet nonnegRealCone (0, ∞) = ∅`. -/
theorem minimalSet_nonnegRealCone_Ioi :
    minimalSet (nonnegRealCone : Set ℝ) (Set.Ioi 0) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_minimalSet_iff, coe_nonnegRealCone, isConeMinimal_Ici_zero_iff] at hx
  have hle := hx.2 (x / 2) (half_pos hx.1)
  linarith [Set.mem_Ioi.mp hx.1, hle]

/-- Sharpness witness for compactness in Jahn's domination property: on `B = Set.Ioi (0 : ℝ)`,
`(nonnegRealCone : Set ℝ) + minimalSet (nonnegRealCone : Set ℝ) (Set.Ioi 0) ≠
  (nonnegRealCone : Set ℝ) + Set.Ioi 0`. -/
theorem not_add_minimalSet_eq_add_Ioi :
    (nonnegRealCone : Set ℝ) + minimalSet (nonnegRealCone : Set ℝ) (Set.Ioi 0) ≠
      (nonnegRealCone : Set ℝ) + Set.Ioi 0 := by
  rw [minimalSet_nonnegRealCone_Ioi, Set.add_empty]
  intro h
  have h1 : (1 : ℝ) ∈ (nonnegRealCone : Set ℝ) + Set.Ioi 0 :=
    ⟨0, mem_nonnegRealCone_iff.mpr le_rfl, 1, zero_lt_one, zero_add 1⟩
  rw [← h] at h1
  exact h1

end Witnesses

end PaperLib.Multiobjective
