/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.PathComplex

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tie-Broken Elder-Rule Pairings, Path Barcode Formula, and Persistence–TV Identity

For an arbitrary real-valued signal `q : Fin (n + 1) → ℝ` (possibly with ties or flat plateaus),
this module defines the tie-broken vertex linear order `AlgebraicTopology.elderLt` on
`Fin (n + 1)`, local extrema and left/right sub-threshold valleys, the Elder-rule birth partner
`AlgebraicTopology.elderPartner`, the Elder bijection `AlgebraicTopology.elderPartner_bijective`
between interior local maxima and non-global local minima, the exact path-graph barcode formula
`AlgebraicTopology.finrank_pathSublevelHomologyDiagram_eq_one_add_card_pathPosPairs`, the
unconditional identity `‖q‖_per + range(q) = TV_disc(q)`, and order-pattern invariance of all
pairing objects. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicTopology.elderLt`, `AlgebraicTopology.elderLe`,
  `AlgebraicTopology.globalMinVertex`, `AlgebraicTopology.globalMaxVertex`: lexicographic
  tie-broken vertex total order and unique global extrema on `Fin (n + 1)`.
* `AlgebraicTopology.IsElderLocalMin`, `AlgebraicTopology.IsElderInteriorLocalMax`:
  `elderLt q`-local minimum and interior local maximum predicates.
* `AlgebraicTopology.elderLeftValley`, `AlgebraicTopology.elderRightValley`,
  `AlgebraicTopology.elderLeftMin`, `AlgebraicTopology.elderRightMin`,
  `AlgebraicTopology.elderPartner`: left/right sub-threshold valleys, valley minima, and
  Elder-rule birth partner `b(t)`.
* `AlgebraicTopology.pathPosPairs`, `AlgebraicTopology.pathNegPairs`,
  `AlgebraicTopology.pathPersistenceDist`, `AlgebraicTopology.discreteTV`,
  `AlgebraicTopology.discreteRange`: finite positive/negative persistence pair multisets,
  one-dimensional persistence distance `‖q‖_per`, discrete total variation `TV_disc(q)`, and
  global range `range(q)`.

## Main results

* `AlgebraicTopology.isStrictTotalOrder_elderLt`: strict total order property of `elderLt q`.
* `AlgebraicTopology.isElderLocalMin_elderPartner`,
  `AlgebraicTopology.elderPartner_ne_globalMinVertex`,
  `AlgebraicTopology.elderLt_elderPartner`, `AlgebraicTopology.elderPartner_bijective`:
  properties and bijectivity of `elderPartner q` from interior local maxima onto non-global local
  minima.
* `AlgebraicTopology.finrank_pathSublevelHomologyDiagram_eq_one_add_card_pathPosPairs`: exact
  sublevel `H_0` barcode dimension formula `1 + #{(b, d) ∈ P_+(q) | q b ≤ c < q d}`.
* `AlgebraicTopology.pathPersistenceDist_add_discreteRange_eq_discreteTV`,
  `AlgebraicTopology.pathPersistenceDist_add_sup_abs_eq_discreteTV`: unconditional identity
  `‖q‖_per + range(q) = TV_disc(q)` and its pairwise oscillation form.
* `AlgebraicTopology.globalMinVertex_congr_of_lt_iff`,
  `AlgebraicTopology.globalMaxVertex_congr_of_lt_iff`,
  `AlgebraicTopology.elderLt_congr_of_lt_iff`,
  `AlgebraicTopology.elderPartner_congr_of_lt_iff`,
  `AlgebraicTopology.pathPosPairs_congr_of_lt_iff`,
  `AlgebraicTopology.pathNegPairs_congr_of_lt_iff`: order-pattern invariance of extrema, valleys,
  Elder partners, and persistence pair multisets.

## References

* G. Plonka and Y. Zheng, *Relation between total variation and persistence distance and its
  application in signal processing*, Adv. Comput. Math. **42** (2016), 651–674,
  `doi:10.1007/s10444-015-9438-8`.
* H. Edelsbrunner and J. Harer, *Computational Topology: An Introduction*, American Mathematical
  Society, Providence, RI, 2010.

## Tags

persistent homology, Elder rule, path graph, barcode, total variation, order invariance
-/

public section

namespace AlgebraicTopology

section ElderRulePairings

/-- Tie-broken strict linear order `i ≺_q j ↔ (q i, i) <_{lex} (q j, j)` on `Fin (n + 1)`. -/
@[expose] def elderLt {n : ℕ} (q : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : Prop :=
  q i < q j ∨ (q i = q j ∧ i < j)

/-- Definitional unfolding of `AlgebraicTopology.elderLt`. -/
lemma elderLt_def {n : ℕ} (q : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    elderLt q i j ↔ q i < q j ∨ (q i = q j ∧ i < j) := Iff.rfl

/-- Tie-broken weak linear order `i ⪯_q j` on `Fin (n + 1)`. -/
@[expose] def elderLe {n : ℕ} (q : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : Prop :=
  elderLt q i j ∨ i = j

/-- Definitional unfolding of `AlgebraicTopology.elderLe`. -/
lemma elderLe_def {n : ℕ} (q : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    elderLe q i j ↔ elderLt q i j ∨ i = j := Iff.rfl

private lemma elderLt_iff_rank {n : ℕ} (q : Fin (n + 1) → ℝ) {i j : Fin (n + 1)} :
    elderLt q i j ↔ (Tuple.sort q).symm i < (Tuple.sort q).symm j := by
  let s := Tuple.sort q
  have hmono : StrictMono (s.trans (Tuple.graphEquiv₁ q)) := Tuple.eq_sort_iff'.mp rfl
  have hlex : elderLt q i j ↔ (s.trans (Tuple.graphEquiv₁ q)) (s.symm i) <
      (s.trans (Tuple.graphEquiv₁ q)) (s.symm j) := by
    change elderLt q i j ↔ toLex (q (s (s.symm i)), s (s.symm i)) <
      toLex (q (s (s.symm j)), s (s.symm j))
    simp only [Equiv.apply_symm_apply, Prod.Lex.toLex_lt_toLex]; rfl
  rw [hlex, hmono.lt_iff_lt]

private lemma elderLe_iff_rank {n : ℕ} (q : Fin (n + 1) → ℝ) {i j : Fin (n + 1)} :
    elderLe q i j ↔ (Tuple.sort q).symm i ≤ (Tuple.sort q).symm j := by
  rw [elderLe, elderLt_iff_rank, le_iff_lt_or_eq, Equiv.apply_eq_iff_eq]

private lemma q_le_of_elderLe {n : ℕ} {q : Fin (n + 1) → ℝ} {i j : Fin (n + 1)}
    (h : elderLe q i j) : q i ≤ q j := by
  rcases h with (h1 | ⟨h1, _⟩) | rfl <;> [exact h1.le; exact h1.le; exact le_rfl]

/-- `elderLt q` is a strict total order on `Fin (n + 1)`. -/
theorem isStrictTotalOrder_elderLt {n : ℕ} (q : Fin (n + 1) → ℝ) :
    IsStrictTotalOrder (Fin (n + 1)) (elderLt q) where
  trichotomous _ _ hij hji := (Tuple.sort q).symm.injective <| le_antisymm
    (not_lt.mp fun h ↦ hji ((elderLt_iff_rank q).mpr h))
    (not_lt.mp fun h ↦ hij ((elderLt_iff_rank q).mpr h))
  irrefl _ h := lt_irrefl _ ((elderLt_iff_rank q).mp h)
  trans _ _ _ hij hjk :=
    (elderLt_iff_rank q).mpr (lt_trans ((elderLt_iff_rank q).mp hij) ((elderLt_iff_rank q).mp hjk))

private noncomputable def permMin {n : ℕ} (r : Equiv.Perm (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : Fin (n + 1) :=
  r.symm ((S.image r).min' (hS.image r))

private lemma permMin_mem {n : ℕ} {r : Equiv.Perm (Fin (n + 1))}
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) : permMin r S hS ∈ S := by
  rcases Finset.mem_image.mp (Finset.min'_mem (S.image r) (hS.image r)) with ⟨x, hx, hxq⟩
  rw [permMin, ← hxq, Equiv.symm_apply_apply]; exact hx

private lemma permMin_le {n : ℕ} {r : Equiv.Perm (Fin (n + 1))}
    {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {x : Fin (n + 1)} (hx : x ∈ S) :
    r (permMin r S hS) ≤ r x := by
  rw [permMin, Equiv.apply_symm_apply]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

private lemma permMin_congr {n : ℕ} (r : Equiv.Perm (Fin (n + 1)))
    {S₁ S₂ : Finset (Fin (n + 1))} (h : S₁ = S₂) (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) :
    permMin r S₁ h1 = permMin r S₂ h2 := by subst h; rfl

/-- The unique `elderLt q`-minimum vertex `b_glob(q)` in `Fin (n + 1)`. -/
noncomputable def globalMinVertex {n : ℕ} (q : Fin (n + 1) → ℝ) : Fin (n + 1) := Tuple.sort q 0

/-- The unique `elderLt q`-maximum vertex in `Fin (n + 1)`. -/
noncomputable def globalMaxVertex {n : ℕ} (q : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  Tuple.sort q (Fin.last n)

/-- Every vertex `j` satisfies `elderLe q (globalMinVertex q) j`. -/
lemma elderLe_globalMinVertex {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    elderLe q (globalMinVertex q) j := by
  rw [elderLe_iff_rank, globalMinVertex, Equiv.symm_apply_apply]; exact Fin.zero_le _

/-- Every vertex `j ≠ globalMinVertex q` satisfies `elderLt q (globalMinVertex q) j`. -/
lemma globalMinVertex_lt {n : ℕ} (q : Fin (n + 1) → ℝ) {j : Fin (n + 1)}
    (hj : j ≠ globalMinVertex q) : elderLt q (globalMinVertex q) j :=
  (elderLe_globalMinVertex q j).resolve_right hj.symm

/-- `q (globalMinVertex q) ≤ q j` for every `j`. -/
lemma q_globalMinVertex_le {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    q (globalMinVertex q) ≤ q j := q_le_of_elderLe (elderLe_globalMinVertex q j)

/-- `q (globalMinVertex q)` equals `min_j q j`. -/
lemma q_globalMinVertex_eq_min' {n : ℕ} (q : Fin (n + 1) → ℝ) :
    q (globalMinVertex q) = (Finset.univ.image q).min' (Finset.univ_nonempty.image q) := by
  refine le_antisymm ?_ (Finset.min'_le _ _ (Finset.mem_image_of_mem q (Finset.mem_univ _)))
  apply Finset.le_min'; intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  exact q_globalMinVertex_le q j

/-- Every vertex `j` satisfies `elderLe q j (globalMaxVertex q)`. -/
lemma le_globalMaxVertex {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    elderLe q j (globalMaxVertex q) := by
  rw [elderLe_iff_rank, globalMaxVertex, Equiv.symm_apply_apply]; exact Fin.le_last _

/-- `q j ≤ q (globalMaxVertex q)` for every `j`. -/
lemma q_le_globalMaxVertex {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    q j ≤ q (globalMaxVertex q) := q_le_of_elderLe (le_globalMaxVertex q j)

/-- `q (globalMaxVertex q)` equals `max_j q j`. -/
lemma q_globalMaxVertex_eq_max' {n : ℕ} (q : Fin (n + 1) → ℝ) :
    q (globalMaxVertex q) = (Finset.univ.image q).max' (Finset.univ_nonempty.image q) := by
  refine le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem q (Finset.mem_univ _))) ?_
  apply Finset.max'_le; intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  exact q_le_globalMaxVertex q j

/-- Predicate that `j` is an `elderLt q`-local minimum on `Fin (n + 1)`. -/
@[expose] def IsElderLocalMin {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Prop :=
  (∀ h : 0 < j.1, elderLt q j ⟨j.1 - 1, by omega⟩) ∧
    (∀ h : j.1 < n, elderLt q j ⟨j.1 + 1, by omega⟩)

/-- Definitional characterization of `AlgebraicTopology.IsElderLocalMin`. -/
lemma isElderLocalMin_def {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    IsElderLocalMin q j ↔ (∀ h : 0 < j.1, elderLt q j ⟨j.1 - 1, by omega⟩) ∧
      (∀ h : j.1 < n, elderLt q j ⟨j.1 + 1, by omega⟩) := Iff.rfl

/-- Predicate that `t` is an interior `elderLt q`-local maximum on `Fin (n + 1)`. -/
@[expose] def IsElderInteriorLocalMax {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) : Prop :=
  0 < t.1 ∧ t.1 < n ∧ (∀ h : 0 < t.1, elderLt q ⟨t.1 - 1, by omega⟩ t) ∧
    (∀ h : t.1 < n, elderLt q ⟨t.1 + 1, by omega⟩ t)

/-- Definitional characterization of `AlgebraicTopology.IsElderInteriorLocalMax`. -/
lemma isElderInteriorLocalMax_def {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    IsElderInteriorLocalMax q t ↔ 0 < t.1 ∧ t.1 < n ∧
      (∀ h : 0 < t.1, elderLt q ⟨t.1 - 1, by omega⟩ t) ∧
      (∀ h : t.1 < n, elderLt q ⟨t.1 + 1, by omega⟩ t) := Iff.rfl

/-- `globalMinVertex q` is an `elderLt q`-local minimum. -/
lemma isElderLocalMin_globalMinVertex {n : ℕ} (q : Fin (n + 1) → ℝ) :
    IsElderLocalMin q (globalMinVertex q) := by
  refine ⟨fun h ↦ globalMinVertex_lt q ?_, fun h ↦ globalMinVertex_lt q ?_⟩ <;>
    intro heq <;> have hv := congrArg Fin.val heq <;> dsimp at hv <;> omega

/-- Left sub-threshold valley `C_L(t)` of an interior vertex `t`. -/
@[expose] noncomputable def elderLeftValley {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun j ↦ j < t ∧ ∀ s, j ≤ s → s < t → elderLt q s t

/-- Membership in `AlgebraicTopology.elderLeftValley`. -/
@[simp, grind =]
lemma mem_elderLeftValley_iff {n : ℕ} {q : Fin (n + 1) → ℝ} {t j : Fin (n + 1)} :
    j ∈ elderLeftValley q t ↔ j < t ∧ ∀ s, j ≤ s → s < t → elderLt q s t := by
  classical simp [elderLeftValley]

/-- Right sub-threshold valley `C_R(t)` of an interior vertex `t`. -/
@[expose] noncomputable def elderRightValley {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun j ↦ t < j ∧ ∀ s, t < s → s ≤ j → elderLt q s t

/-- Membership in `AlgebraicTopology.elderRightValley`. -/
@[simp, grind =]
lemma mem_elderRightValley_iff {n : ℕ} {q : Fin (n + 1) → ℝ} {t j : Fin (n + 1)} :
    j ∈ elderRightValley q t ↔ t < j ∧ ∀ s, t < s → s ≤ j → elderLt q s t := by
  classical simp [elderRightValley]

/-- Left valley `elderLt q`-minimum `b_L(t)`. -/
noncomputable def elderLeftMin {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) : Fin (n + 1) := by
  classical
  exact if h : (elderLeftValley q t).Nonempty then
    permMin (Tuple.sort q).symm (elderLeftValley q t) h else t

/-- Right valley `elderLt q`-minimum `b_R(t)`. -/
noncomputable def elderRightMin {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    Fin (n + 1) := by
  classical
  exact if h : (elderRightValley q t).Nonempty then
    permMin (Tuple.sort q).symm (elderRightValley q t) h else t

/-- When `elderLeftValley q t` is a singleton `{a}`, `elderLeftMin q t = a`. -/
lemma elderLeftMin_eq_of_singleton {n : ℕ} {q : Fin (n + 1) → ℝ} {t a : Fin (n + 1)}
    (h : elderLeftValley q t = {a}) : elderLeftMin q t = a := by
  have hne : (elderLeftValley q t).Nonempty := h ▸ Finset.singleton_nonempty a
  rw [elderLeftMin, dite_eq_left hne]
  have hm : permMin (Tuple.sort q).symm (elderLeftValley q t) hne ∈ ({a} : Finset _) :=
    h ▸ permMin_mem hne
  exact Finset.mem_singleton.mp hm

/-- When `elderRightValley q t` is a singleton `{a}`, `elderRightMin q t = a`. -/
lemma elderRightMin_eq_of_singleton {n : ℕ} {q : Fin (n + 1) → ℝ} {t a : Fin (n + 1)}
    (h : elderRightValley q t = {a}) : elderRightMin q t = a := by
  have hne : (elderRightValley q t).Nonempty := h ▸ Finset.singleton_nonempty a
  rw [elderRightMin, dite_eq_left hne]
  have hm : permMin (Tuple.sort q).symm (elderRightValley q t) hne ∈ ({a} : Finset _) :=
    h ▸ permMin_mem hne
  exact Finset.mem_singleton.mp hm

/-- Elder birth partner `b(t) = max_{≺_q}(b_L(t), b_R(t))` of `t`. -/
@[expose] noncomputable def elderPartner {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    Fin (n + 1) := by
  classical
  exact if elderLt q (elderLeftMin q t) (elderRightMin q t) then elderRightMin q t
    else elderLeftMin q t

/-- Definitional unfolding of `AlgebraicTopology.elderPartner`. -/
lemma elderPartner_def {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    elderPartner q t =
      (by classical
          exact if elderLt q (elderLeftMin q t) (elderRightMin q t) then elderRightMin q t
            else elderLeftMin q t) := rfl

section PermElderEngine

private def IsPermLocalMin {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Prop :=
  (∀ h : 0 < j.1, r j < r ⟨j.1 - 1, by omega⟩) ∧ (∀ h : j.1 < n, r j < r ⟨j.1 + 1, by omega⟩)

private def IsPermInteriorLocalMax {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    Prop :=
  0 < t.1 ∧ t.1 < n ∧ (∀ h : 0 < t.1, r ⟨t.1 - 1, by omega⟩ < r t) ∧
    (∀ h : t.1 < n, r ⟨t.1 + 1, by omega⟩ < r t)

private noncomputable def permLeftValley {n : ℕ} (r : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun j ↦ j < t ∧ ∀ s, j ≤ s → s < t → r s < r t

private noncomputable def permRightValley {n : ℕ} (r : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 1)) : Finset (Fin (n + 1)) := by
  classical exact Finset.univ.filter fun j ↦ t < j ∧ ∀ s, t < s → s ≤ j → r s < r t

private lemma nonempty_permLeftValley {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : (permLeftValley r t).Nonempty := by
  classical
  have hpos := ht.1
  refine ⟨⟨t.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by change t.1 - 1 < t.1; omega, fun s h1 h2 ↦ ?_⟩⟩
  have hs : s = ⟨t.1 - 1, by omega⟩ := Fin.ext (by
    have h1' : t.1 - 1 ≤ s.1 := h1; have h2' : s.1 < t.1 := h2; dsimp; omega)
  exact hs ▸ ht.2.2.1 ht.1

private noncomputable def permLeftMin {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    Fin (n + 1) := by
  classical exact if h : (permLeftValley r t).Nonempty then permMin r (permLeftValley r t) h else t

private noncomputable def permRightMin {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    Fin (n + 1) := by
  classical
  exact if h : (permRightValley r t).Nonempty then permMin r (permRightValley r t) h else t

private noncomputable def permPartner {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    Fin (n + 1) := by
  classical
  exact if r (permLeftMin r t) < r (permRightMin r t) then permRightMin r t else permLeftMin r t

private lemma fin_rev_sub_one {n : ℕ} {j : Fin (n + 1)} (h : 0 < j.rev.1) :
    (⟨j.rev.1 - 1, by omega⟩ : Fin (n + 1)).rev =
      ⟨j.1 + 1, by have hj := Fin.val_rev j; omega⟩ := by
  apply Fin.ext; have hj := Fin.val_rev j; simp only [Fin.val_rev]; omega

private lemma fin_rev_add_one {n : ℕ} {j : Fin (n + 1)} (h : j.rev.1 < n) :
    (⟨j.rev.1 + 1, by omega⟩ : Fin (n + 1)).rev =
      ⟨j.1 - 1, by have hj := Fin.val_rev j; omega⟩ := by
  apply Fin.ext; have hj := Fin.val_rev j; simp only [Fin.val_rev]; omega

private lemma rev_isPermLocalMin {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {j : Fin (n + 1)} :
    IsPermLocalMin (Fin.revPerm.trans r) j.rev ↔ IsPermLocalMin r j := by
  have hj := Fin.val_rev j
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h' := h2 (by omega); simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at h'
    rwa [show (⟨j.rev.1 + 1, by omega⟩ : Fin (n + 1)).rev = ⟨j.1 - 1, by omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)] at h'
  · have h' := h1 (by omega); simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at h'
    rwa [show (⟨j.rev.1 - 1, by omega⟩ : Fin (n + 1)).rev = ⟨j.1 + 1, by omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)] at h'
  · have h2' := h2 (by omega)
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    rwa [fin_rev_sub_one h]
  · have h1' := h1 (by omega)
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    rwa [fin_rev_add_one h]

private lemma rev_isPermInteriorLocalMax {n : ℕ} {r : Equiv.Perm (Fin (n + 1))}
    {t : Fin (n + 1)} :
    IsPermInteriorLocalMax (Fin.revPerm.trans r) t.rev ↔ IsPermInteriorLocalMax r t := by
  have ht := Fin.val_rev t
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, by omega, fun h ↦ ?_, fun h ↦ ?_⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, by omega, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h' := h4 (by omega); simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at h'
    rwa [show (⟨t.rev.1 + 1, by omega⟩ : Fin (n + 1)).rev = ⟨t.1 - 1, by omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)] at h'
  · have h' := h3 (by omega); simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at h'
    rwa [show (⟨t.rev.1 - 1, by omega⟩ : Fin (n + 1)).rev = ⟨t.1 + 1, by omega⟩ from
      Fin.ext (by simp only [Fin.val_rev]; omega)] at h'
  · have h' := h4 (by omega); simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    rwa [fin_rev_sub_one ‹_›]
  · have h' := h3 (by omega); simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    rwa [fin_rev_add_one ‹_›]

private lemma mem_permLeftValley_rev {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t j : Fin (n + 1)} :
    j ∈ permLeftValley (Fin.revPerm.trans r) t.rev ↔ j.rev ∈ permRightValley r t := by
  classical simp only [permLeftValley, permRightValley, Finset.mem_filter, Finset.mem_univ,
    true_and, Equiv.trans_apply, Fin.revPerm_apply]
  refine ⟨fun ⟨hjt, hfor⟩ ↦ ⟨?_, fun s hts hsj ↦ ?_⟩, fun ⟨htj, hfor⟩ ↦ ⟨?_, fun s hjs hst ↦ ?_⟩⟩
  · rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact hjt
  · simpa [Fin.rev_rev] using hfor s.rev (Fin.rev_rev j ▸ Fin.rev_le_rev.mpr hsj)
      (Fin.rev_lt_rev.mpr hts)
  · rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact htj
  · simpa [Fin.rev_rev] using hfor s.rev (Fin.rev_rev t ▸ Fin.rev_lt_rev.mpr hst)
      (Fin.rev_le_rev.mpr hjs)

private lemma nonempty_permRightValley {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : (permRightValley r t).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_permLeftValley (rev_isPermInteriorLocalMax.mpr ht)
    (r := Fin.revPerm.trans r)
  exact ⟨x.rev, mem_permLeftValley_rev.mp hx⟩

private lemma permLeftMin_mem {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : permLeftMin r t ∈ permLeftValley r t := by
  classical rw [permLeftMin, dite_eq_left (nonempty_permLeftValley ht)]
  exact permMin_mem (nonempty_permLeftValley ht)

private lemma permRightMin_mem {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : permRightMin r t ∈ permRightValley r t := by
  classical rw [permRightMin, dite_eq_left (nonempty_permRightValley ht)]
  exact permMin_mem (nonempty_permRightValley ht)

private lemma permLeftMin_rev {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    permLeftMin (Fin.revPerm.trans r) t.rev = (permRightMin r t).rev := by
  classical
  have hne : (permLeftValley (Fin.revPerm.trans r) t.rev).Nonempty ↔
      (permRightValley r t).Nonempty :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.rev, mem_permLeftValley_rev.mp hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨x.rev, mem_permLeftValley_rev.mpr (by simpa)⟩⟩
  by_cases hL : (permLeftValley (Fin.revPerm.trans r) t.rev).Nonempty
  · have hR := hne.mp hL; rw [permLeftMin, dite_eq_left hL, permRightMin, dite_eq_left hR]
    apply Fin.rev_inj.mp; rw [Fin.rev_rev]
    have h1 := permMin_le (r := r) hR
      (mem_permLeftValley_rev.mp (permMin_mem (r := Fin.revPerm.trans r) hL))
    have h2 : (Fin.revPerm.trans r) (permMin (Fin.revPerm.trans r) _ hL) ≤
        (Fin.revPerm.trans r) (permMin r _ hR).rev :=
      permMin_le (r := Fin.revPerm.trans r) hL
        (mem_permLeftValley_rev.mpr (by simpa using permMin_mem (r := r) hR))
    exact (r.injective (le_antisymm h1 (by simpa using h2))).symm
  · rw [permLeftMin, dite_eq_right hL, permRightMin, dite_eq_right (mt hne.mpr hL)]

private lemma permRightMin_rev {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    permRightMin (Fin.revPerm.trans r) t.rev = (permLeftMin r t).rev := by
  have h := permLeftMin_rev (Fin.revPerm.trans r) t.rev
  have hrr : Fin.revPerm.trans (Fin.revPerm.trans r) = r := by ext x; simp
  rw [hrr, Fin.rev_rev] at h; rw [h, Fin.rev_rev]

private lemma permPartner_rev {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) (t : Fin (n + 1)) :
    permPartner (Fin.revPerm.trans r) t.rev = (permPartner r t).rev := by
  classical dsimp only [permPartner]; rw [permLeftMin_rev, permRightMin_rev]
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
  by_cases heq : permLeftMin r t = permRightMin r t
  · simp [heq]
  · rcases lt_or_gt_of_ne (fun h ↦ heq (r.injective h)) with h | h <;>
      [rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h)];
       rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h]]

private lemma isPermLocalMin_permLeftMin {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : IsPermLocalMin r (permLeftMin r t) := by
  classical
  have hne := nonempty_permLeftValley ht
  have hb := (Finset.mem_filter.mp (permLeftMin_mem ht)).2
  have hbt : r (permLeftMin r t) < r t := hb.2 _ le_rfl hb.1
  have hle_fn : ∀ j ∈ permLeftValley r t, r (permLeftMin r t) ≤ r j := fun j hj ↦ by
    rw [permLeftMin, dite_eq_left hne]; exact permMin_le hne hj
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩
  · let u : Fin (n + 1) := ⟨(permLeftMin r t).1 - 1, by omega⟩
    have hu_val : u.1 = (permLeftMin r t).1 - 1 := rfl
    have hu_lt : u < permLeftMin r t := by change u.1 < (permLeftMin r t).1; rw [hu_val]; omega
    have hun : u ≠ permLeftMin r t := hu_lt.ne
    by_cases hu : u ∈ permLeftValley r t
    · exact lt_of_le_of_ne (hle_fn u hu) fun h ↦ hun (r.injective h.symm)
    · have hnot : ¬ r u < r t := fun hult ↦ hu <| Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans hu_lt hb.1, fun s hs1 hs2 ↦ by
          by_cases hsu : s = u
          · exact hsu ▸ hult
          · have hs1' : u.1 ≤ s.1 := hs1
            have hs_ne : s.1 ≠ u.1 := fun h ↦ hsu (Fin.ext h)
            exact hb.2 s (by change (permLeftMin r t).1 ≤ s.1; omega) hs2⟩
      have hut : u ≠ t := (lt_trans hu_lt hb.1).ne
      exact lt_trans hbt (lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hut (r.injective h.symm))
  · let u : Fin (n + 1) := ⟨(permLeftMin r t).1 + 1, by omega⟩
    have hu_val : u.1 = (permLeftMin r t).1 + 1 := rfl
    by_cases hut : u = t
    · change r (permLeftMin r t) < r u; rw [hut]; exact hbt
    · have hun : u ≠ permLeftMin r t := fun h ↦ by
        have hv := congrArg Fin.val h; rw [hu_val] at hv; omega
      have hu_mem : u ∈ permLeftValley r t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (by change (permLeftMin r t).1 + 1 ≤ t.1; exact hb.1) hut,
        fun s hs1 hs2 ↦ hb.2 s (by
          have hs1' : u.1 ≤ s.1 := hs1; change (permLeftMin r t).1 ≤ s.1; omega) hs2⟩
      exact lt_of_le_of_ne (hle_fn u hu_mem) fun h ↦ hun (r.injective h.symm)

private lemma isPermLocalMin_permPartner {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : IsPermLocalMin r (permPartner r t) := by
  classical dsimp only [permPartner]; split_ifs
  · have h := isPermLocalMin_permLeftMin (rev_isPermInteriorLocalMax.mpr ht)
      (r := Fin.revPerm.trans r)
    rw [permLeftMin_rev] at h; exact rev_isPermLocalMin.mp h
  · exact isPermLocalMin_permLeftMin ht

private lemma permPartner_ne_zero {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : permPartner r t ≠ r.symm 0 := by
  classical
  have hL_lt := (Finset.mem_filter.mp (permLeftMin_mem ht)).2.1
  have hR_gt := (Finset.mem_filter.mp (permRightMin_mem ht)).2.1
  intro heq; dsimp only [permPartner] at heq; split_ifs at heq with h
  · rw [heq, Equiv.apply_symm_apply] at h; exact absurd h (not_lt_of_ge (Fin.zero_le _))
  · have hgt : r (permRightMin r t) < r (permLeftMin r t) :=
      lt_of_le_of_ne (not_lt.mp h) fun h' ↦ (hL_lt.trans hR_gt).ne' (r.injective h')
    rw [heq, Equiv.apply_symm_apply] at hgt; exact absurd hgt (not_lt_of_ge (Fin.zero_le _))

private lemma permPartner_lt {n : ℕ} {r : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 1)}
    (ht : IsPermInteriorLocalMax r t) : r (permPartner r t) < r t := by
  classical dsimp only [permPartner]; split_ifs
  · have h := (Finset.mem_filter.mp (permRightMin_mem ht)).2; exact h.2 _ h.1 le_rfl
  · have h := (Finset.mem_filter.mp (permLeftMin_mem ht)).2; exact h.2 _ le_rfl h.1

private lemma permPartner_inj_of_lt_of_lt {n : ℕ} (r : Equiv.Perm (Fin (n + 1)))
    {t₁ t₂ : Fin (n + 1)} (ht₁ : IsPermInteriorLocalMax r t₁) (ht₂ : IsPermInteriorLocalMax r t₂)
    (hlt : t₁ < t₂) (hr : r t₁ < r t₂) : permPartner r t₁ ≠ permPartner r t₂ := by
  classical
  have hL₁ := (Finset.mem_filter.mp (permLeftMin_mem ht₁)).2
  have hR₁ := (Finset.mem_filter.mp (permRightMin_mem ht₁)).2
  have hL₂ := (Finset.mem_filter.mp (permLeftMin_mem ht₂)).2
  have hR₂ := (Finset.mem_filter.mp (permRightMin_mem ht₂)).2
  intro heq; dsimp only [permPartner] at heq
  by_cases h2 : r (permLeftMin r t₂) < r (permRightMin r t₂)
  · rw [ite_eq_left h2] at heq
    have heq' : permRightMin r t₁ = permRightMin r t₂ := by
      split_ifs at heq with h1
      · exact heq
      · exact absurd (heq ▸ hL₁.1) (not_lt_of_gt (hlt.trans hR₂.1))
    exact absurd (hR₁.2 t₂ hlt (heq' ▸ hR₂.1.le)) (not_lt_of_gt hr)
  · rw [ite_eq_right h2] at heq; by_cases h1 : r (permLeftMin r t₁) < r (permRightMin r t₁)
    · rw [ite_eq_left h1] at heq
      have h_in : permLeftMin r t₁ ∈ permLeftValley r t₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL₁.1.trans hlt, fun s hs1 hs2 ↦ by
          rcases lt_trichotomy s t₁ with hst | rfl | hts
          · exact lt_trans (hL₁.2 s hs1 hst) hr
          · exact hr
          · by_cases hsb : s ≤ permRightMin r t₁
            · exact lt_trans (hR₁.2 s hts hsb) hr
            · exact hL₂.2 s (heq ▸ (lt_of_not_ge hsb).le) hs2⟩
      have hle : r (permLeftMin r t₂) ≤ r (permLeftMin r t₁) := by
        rw [permLeftMin, dite_eq_left (nonempty_permLeftValley ht₂)]; exact permMin_le _ h_in
      exact absurd (heq ▸ hle) (not_le_of_gt h1)
    · rw [ite_eq_right h1] at heq
      have hgt1 : r (permRightMin r t₁) < r (permLeftMin r t₁) :=
        lt_of_le_of_ne (not_lt.mp h1) fun h ↦ (hL₁.1.trans hR₁.1).ne' (r.injective h)
      have hR₁_lt_t₂ : permRightMin r t₁ < t₂ := by
        by_contra hge; exact absurd (hR₁.2 t₂ hlt (not_lt.mp hge)) (not_lt_of_gt hr)
      have h_in : permRightMin r t₁ ∈ permLeftValley r t₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hR₁_lt_t₂, fun s hs1 hs2 ↦ hL₂.2 s ((heq ▸ hL₁.1).trans hR₁.1 |>.le.trans hs1) hs2⟩
      have hle : r (permLeftMin r t₂) ≤ r (permRightMin r t₁) := by
        rw [permLeftMin, dite_eq_left (nonempty_permLeftValley ht₂)]; exact permMin_le _ h_in
      exact absurd (heq ▸ hle) (not_le_of_gt hgt1)

private lemma permPartner_injOn {n : ℕ} (r : Equiv.Perm (Fin (n + 1))) :
    Set.InjOn (permPartner r) {t : Fin (n + 1) | IsPermInteriorLocalMax r t} := by
  intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this ht₂ ht₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rcases lt_or_gt_of_ne (fun h ↦ hne (r.injective h)) with hr | hr
  · exact permPartner_inj_of_lt_of_lt r ht₁ ht₂ hlt hr heq
  · let r' := Fin.revPerm.trans r
    have heq' : permPartner r' t₂.rev = permPartner r' t₁.rev := by
      rw [permPartner_rev, permPartner_rev, heq]
    exact permPartner_inj_of_lt_of_lt r' (rev_isPermInteriorLocalMax.mpr ht₂)
      (rev_isPermInteriorLocalMax.mpr ht₁) (Fin.rev_lt_rev.mpr hlt)
      (by simpa [r'] using hr) heq'

end PermElderEngine

private lemma isElderLocalMin_iff_perm {n : ℕ} (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    IsElderLocalMin q j ↔ IsPermLocalMin (Tuple.sort q).symm j := by
  simp only [IsElderLocalMin, IsPermLocalMin, elderLt_iff_rank]

private lemma isElderInteriorLocalMax_iff_perm {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    IsElderInteriorLocalMax q t ↔ IsPermInteriorLocalMax (Tuple.sort q).symm t := by
  simp only [IsElderInteriorLocalMax, IsPermInteriorLocalMax, elderLt_iff_rank]

private lemma elderPartner_eq_perm {n : ℕ} (q : Fin (n + 1) → ℝ) (t : Fin (n + 1)) :
    elderPartner q t = permPartner (Tuple.sort q).symm t := by
  classical
  have hLV : elderLeftValley q t = permLeftValley (Tuple.sort q).symm t := by
    ext j; simp [elderLeftValley, permLeftValley, elderLt_iff_rank]
  have hRV : elderRightValley q t = permRightValley (Tuple.sort q).symm t := by
    ext j; simp [elderRightValley, permRightValley, elderLt_iff_rank]
  have hL : elderLeftMin q t = permLeftMin (Tuple.sort q).symm t := by
    dsimp only [elderLeftMin, permLeftMin]
    by_cases h : (elderLeftValley q t).Nonempty
    · have h' : (permLeftValley (Tuple.sort q).symm t).Nonempty := hLV ▸ h
      rw [dite_eq_left h, dite_eq_left h']
      exact permMin_congr (Tuple.sort q).symm hLV h h'
    · have h' : ¬ (permLeftValley (Tuple.sort q).symm t).Nonempty := hLV ▸ h
      rw [dite_eq_right h, dite_eq_right h']
  have hR : elderRightMin q t = permRightMin (Tuple.sort q).symm t := by
    dsimp only [elderRightMin, permRightMin]
    by_cases h : (elderRightValley q t).Nonempty
    · have h' : (permRightValley (Tuple.sort q).symm t).Nonempty := hRV ▸ h
      rw [dite_eq_left h, dite_eq_left h']
      exact permMin_congr (Tuple.sort q).symm hRV h h'
    · have h' : ¬ (permRightValley (Tuple.sort q).symm t).Nonempty := hRV ▸ h
      rw [dite_eq_right h, dite_eq_right h']
  simp only [elderPartner, permPartner, elderLt_iff_rank, hL, hR]

/-- For an interior `elderLt q`-local maximum `t`, `elderPartner q t` is an `elderLt q`-local
minimum. -/
theorem isElderLocalMin_elderPartner {n : ℕ} {q : Fin (n + 1) → ℝ} {t : Fin (n + 1)}
    (ht : IsElderInteriorLocalMax q t) : IsElderLocalMin q (elderPartner q t) := by
  rw [isElderLocalMin_iff_perm, elderPartner_eq_perm]
  exact isPermLocalMin_permPartner ((isElderInteriorLocalMax_iff_perm q t).mp ht)

/-- For an interior `elderLt q`-local maximum `t`, `elderPartner q t ≠ globalMinVertex q`. -/
theorem elderPartner_ne_globalMinVertex {n : ℕ} {q : Fin (n + 1) → ℝ} {t : Fin (n + 1)}
    (ht : IsElderInteriorLocalMax q t) : elderPartner q t ≠ globalMinVertex q := by
  rw [elderPartner_eq_perm]
  exact permPartner_ne_zero ((isElderInteriorLocalMax_iff_perm q t).mp ht)

/-- For an interior `elderLt q`-local maximum `t`, `elderLt q (elderPartner q t) t`. -/
theorem elderLt_elderPartner {n : ℕ} {q : Fin (n + 1) → ℝ} {t : Fin (n + 1)}
    (ht : IsElderInteriorLocalMax q t) : elderLt q (elderPartner q t) t := by
  rw [elderPartner_eq_perm, elderLt_iff_rank]
  exact permPartner_lt ((isElderInteriorLocalMax_iff_perm q t).mp ht)

/-- Multiset of finite positive-persistence pairs `P_+(q)`. -/
@[expose] noncomputable def pathPosPairs {n : ℕ} (q : Fin (n + 1) → ℝ) :
    Multiset (Fin (n + 1) × Fin (n + 1)) := by
  classical exact ((Finset.univ.filter (IsElderInteriorLocalMax q)).val.map fun t ↦
    (elderPartner q t, t)).filter fun p ↦ q p.1 < q p.2

/-- Definitional unfolding of `AlgebraicTopology.pathPosPairs`. -/
lemma pathPosPairs_def {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pathPosPairs q = (by classical exact ((Finset.univ.filter (IsElderInteriorLocalMax q)).val.map
      fun t ↦ (elderPartner q t, t)).filter fun p ↦ q p.1 < q p.2) := rfl

/-- Dual multiset `P_-(q) = [(d, b) | (b, d) ∈ P_+(-q)]`. -/
@[expose] noncomputable def pathNegPairs {n : ℕ} (q : Fin (n + 1) → ℝ) :
    Multiset (Fin (n + 1) × Fin (n + 1)) := (pathPosPairs (-q)).map Prod.swap

/-- Definitional unfolding of `AlgebraicTopology.pathNegPairs`. -/
lemma pathNegPairs_def {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pathNegPairs q = (pathPosPairs (-q)).map Prod.swap := rfl

/-- One-dimensional persistence distance `‖q‖_per`. -/
@[expose] noncomputable def pathPersistenceDist {n : ℕ} (q : Fin (n + 1) → ℝ) : ℝ :=
  ((pathPosPairs q).map fun p ↦ |q p.2 - q p.1|).sum +
    ((pathNegPairs q).map fun p ↦ |q p.2 - q p.1|).sum

/-- Definitional unfolding of `AlgebraicTopology.pathPersistenceDist`. -/
lemma pathPersistenceDist_def {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pathPersistenceDist q = ((pathPosPairs q).map fun p ↦ |q p.2 - q p.1|).sum +
      ((pathNegPairs q).map fun p ↦ |q p.2 - q p.1|).sum := rfl

/-- Discrete total variation `TV_disc(q) = ∑ j : Fin n, |q j.succ - q j.castSucc|`. -/
@[expose] def discreteTV {n : ℕ} (q : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin n, |q j.succ - q j.castSucc|

/-- Definitional unfolding of `AlgebraicTopology.discreteTV`. -/
lemma discreteTV_def {n : ℕ} (q : Fin (n + 1) → ℝ) :
    discreteTV q = ∑ j : Fin n, |q j.succ - q j.castSucc| := rfl

/-- Discrete global range `range(q) = max_j q(j) - min_j q(j)`. -/
@[expose] noncomputable def discreteRange {n : ℕ} (q : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image q).max' (Finset.univ_nonempty.image q) -
    (Finset.univ.image q).min' (Finset.univ_nonempty.image q)

/-- Definitional expression for `discreteRange` via `globalMaxVertex` and `globalMinVertex`. -/
theorem discreteRange_eq_sub_global {n : ℕ} (q : Fin (n + 1) → ℝ) :
    discreteRange q = q (globalMaxVertex q) - q (globalMinVertex q) := by
  rw [discreteRange, q_globalMaxVertex_eq_max' q, q_globalMinVertex_eq_min' q]

/-- `discreteRange q` equals the pairwise maximum `max_{i, j} |q i - q j|`. -/
theorem discreteRange_eq_sup_abs {n : ℕ} (q : Fin (n + 1) → ℝ) :
    discreteRange q = Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (n + 1) × Fin (n + 1) ↦ |q p.1 - q p.2|) := by
  rw [discreteRange_eq_sub_global q]; refine le_antisymm ?_ ?_
  · have hle : q (globalMinVertex q) ≤ q (globalMaxVertex q) := q_globalMinVertex_le q _
    calc q (globalMaxVertex q) - q (globalMinVertex q)
        = |q (globalMaxVertex q) - q (globalMinVertex q)| :=
          (abs_of_nonneg (sub_nonneg.mpr hle)).symm
      _ ≤ _ := Finset.le_sup' (fun p : Fin (n + 1) × Fin (n + 1) ↦ |q p.1 - q p.2|)
        (Finset.mem_univ (globalMaxVertex q, globalMinVertex q))
  · rw [Finset.sup'_le_iff]; rintro ⟨i, j⟩ _
    have := q_globalMinVertex_le q i; have := q_le_globalMaxVertex q i
    have := q_globalMinVertex_le q j; have := q_le_globalMaxVertex q j
    rw [abs_sub_le_iff]; constructor <;> linarith

private noncomputable def edgeMaxEndpoint {n : ℕ} (q : Fin (n + 1) → ℝ) (e : Fin n) :
    Fin (n + 1) := by
  classical exact if elderLt q e.castSucc e.succ then e.succ else e.castSucc

private lemma mem_edges_iff_edgeMaxEndpoint_mem_vertices {n : ℕ} (q : Fin (n + 1) → ℝ) (c : ℝ)
    (e : Fin n) :
    e ∈ PreAbstractSimplicialComplex.pathSublevelEdges q c ↔
      edgeMaxEndpoint q e ∈ PreAbstractSimplicialComplex.pathSublevelVertices q c := by
  classical
  rw [PreAbstractSimplicialComplex.mem_pathSublevelEdges,
    PreAbstractSimplicialComplex.mem_pathSublevelVertices, max_le_iff]
  dsimp only [edgeMaxEndpoint]; split_ifs with h
  · exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨(q_le_of_elderLe (Or.inl h)).trans h2, h2⟩⟩
  · have hle : elderLe q e.succ e.castSucc := by
      rcases lt_trichotomy ((Tuple.sort q).symm e.castSucc) ((Tuple.sort q).symm e.succ) with
        h1 | h1 | h1 <;> [exact (h ((elderLt_iff_rank q).mpr h1)).elim;
          exact Or.inr ((Tuple.sort q).symm.injective h1).symm;
          exact Or.inl ((elderLt_iff_rank q).mpr h1)]
    exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, (q_le_of_elderLe hle).trans h1⟩⟩

private lemma card_filter_edgeMaxEndpoint_succ {n : ℕ} (q : Fin (n + 1) → ℝ) (v : Fin (n + 1)) :
    (Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v ∧ e.succ = v).card =
      by classical exact if ∃ h : 0 < v.1, elderLt q ⟨v.1 - 1, by omega⟩ v then 1 else 0 := by
  classical
  let L : Prop := ∃ h : 0 < v.1, elderLt q ⟨v.1 - 1, by omega⟩ v
  by_cases hL : L
  · rw [ite_eq_left hL, Finset.card_eq_one]
    refine ⟨⟨v.1 - 1, by have := hL.1; omega⟩, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨_, hes⟩ ↦ Fin.ext (by
        have he_lt := e.isLt
        have := congrArg Fin.val hes
        dsimp at *
        omega),
      fun he ↦ ?_⟩
    subst he
    have := hL.1
    have h1 : (⟨v.1 - 1, by omega⟩ : Fin n).castSucc = ⟨v.1 - 1, by omega⟩ := rfl
    have h2 : (⟨v.1 - 1, by omega⟩ : Fin n).succ = v := Fin.ext (by simp; omega)
    exact ⟨by dsimp only [edgeMaxEndpoint]; rw [h1, h2, ite_eq_left hL.2], h2⟩
  · rw [ite_eq_right hL, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e _ ⟨he, rfl⟩
    apply hL
    refine ⟨e.succ_pos, ?_⟩
    dsimp only [edgeMaxEndpoint] at he
    split_ifs at he with hlt
    · rw [show (⟨e.succ.1 - 1, by omega⟩ : Fin (n + 1)) = e.castSucc from Fin.ext (by simp)]
      exact hlt
    · exact (e.castSucc_lt_succ.ne he).elim

private lemma card_filter_edgeMaxEndpoint_castSucc {n : ℕ} (q : Fin (n + 1) → ℝ)
    (v : Fin (n + 1)) :
    (Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v ∧ e.castSucc = v).card =
      by classical exact if ∃ h : v.1 < n, elderLt q ⟨v.1 + 1, by omega⟩ v then 1 else 0 := by
  classical
  let R : Prop := ∃ h : v.1 < n, elderLt q ⟨v.1 + 1, by omega⟩ v
  by_cases hR : R
  · rw [ite_eq_left hR, Finset.card_eq_one]
    refine ⟨⟨v.1, hR.1⟩, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨_, hec⟩ ↦ Fin.ext
        (by have := congrArg Fin.val hec; simp only [Fin.val_castSucc] at this; exact this),
      fun he ↦ ?_⟩
    subst he
    have := hR.1
    have h1 : (⟨v.1, hR.1⟩ : Fin n).castSucc = v := Fin.ext rfl
    have h2 : (⟨v.1, hR.1⟩ : Fin n).succ = ⟨v.1 + 1, by omega⟩ := rfl
    exact ⟨by
        dsimp only [edgeMaxEndpoint]
        rw [h1, h2, ite_eq_right fun h' ↦ (isStrictTotalOrder_elderLt q).irrefl _
          ((isStrictTotalOrder_elderLt q).trans _ _ _ hR.2 h')], h1⟩
  · rw [ite_eq_right hR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e _ ⟨he, rfl⟩
    apply hR
    refine ⟨e.isLt, ?_⟩
    dsimp only [edgeMaxEndpoint] at he
    split_ifs at he with hlt
    · exact (e.castSucc_lt_succ.ne he.symm).elim
    · have he_lt := e.isLt
      rcases lt_trichotomy ((Tuple.sort q).symm e.castSucc) ((Tuple.sort q).symm e.succ) with
        h1 | h1 | h1
      · exact (hlt ((elderLt_iff_rank q).mpr h1)).elim
      · exact (e.castSucc_lt_succ.ne ((Tuple.sort q).symm.injective h1)).elim
      · have hec : (⟨e.castSucc.1 + 1, Nat.succ_lt_succ he_lt⟩ : Fin (n + 1)) = e.succ :=
          Fin.ext rfl
        rw [hec]
        exact (elderLt_iff_rank q).mpr h1

private lemma isElderLocalMin_iff_not_neighbor_lt {n : ℕ} (q : Fin (n + 1) → ℝ)
    (v : Fin (n + 1)) :
    IsElderLocalMin q v ↔
      ¬ (∃ h : 0 < v.1, elderLt q ⟨v.1 - 1, by omega⟩ v) ∧
        ¬ (∃ h : v.1 < n, elderLt q ⟨v.1 + 1, by omega⟩ v) := by
  have hvlt : v.1 < n + 1 := v.isLt
  refine ⟨fun h ↦ ⟨fun h1 ↦ (isStrictTotalOrder_elderLt q).irrefl _
      ((isStrictTotalOrder_elderLt q).trans _ _ _ h1.2 (h.1 h1.1)),
    fun h2 ↦ (isStrictTotalOrder_elderLt q).irrefl _
      ((isStrictTotalOrder_elderLt q).trans _ _ _ h2.2 (h.2 h2.1))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩⟩
  · rcases lt_trichotomy ((Tuple.sort q).symm v) ((Tuple.sort q).symm ⟨v.1 - 1, by omega⟩) with
      h | h | h
    · exact (elderLt_iff_rank q).mpr h
    · have hv := congrArg Fin.val ((Tuple.sort q).symm.injective h)
      dsimp at hv
      omega
    · exact (h1 ⟨hp, (elderLt_iff_rank q).mpr h⟩).elim
  · rcases lt_trichotomy ((Tuple.sort q).symm v) ((Tuple.sort q).symm ⟨v.1 + 1, by omega⟩) with
      h | h | h
    · exact (elderLt_iff_rank q).mpr h
    · have hv := congrArg Fin.val ((Tuple.sort q).symm.injective h)
      dsimp at hv
      omega
    · exact (h2 ⟨hn, (elderLt_iff_rank q).mpr h⟩).elim

private lemma fiber_card_edgeMaxEndpoint {n : ℕ} (q : Fin (n + 1) → ℝ) (v : Fin (n + 1)) :
    1 + (by classical exact if IsElderInteriorLocalMax q v then 1 else 0) =
      (by classical exact if IsElderLocalMin q v then 1 else 0) +
        (Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v).card := by
  classical
  let L : Prop := ∃ h : 0 < v.1, elderLt q ⟨v.1 - 1, by omega⟩ v
  let R : Prop := ∃ h : v.1 < n, elderLt q ⟨v.1 + 1, by omega⟩ v
  let cL := Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v ∧ e.succ = v
  let cR := Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v ∧ e.castSucc = v
  have hpart : (Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v) = cL ∪ cR := by
    ext e
    simp only [cL, cR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun he ↦ ?_, by rintro (h | h) <;> exact h.1⟩
    dsimp only [edgeMaxEndpoint] at he
    split_ifs at he with hlt
    · exact Or.inl ⟨by dsimp only [edgeMaxEndpoint]; rw [ite_eq_left hlt]; exact he, he⟩
    · exact Or.inr ⟨by dsimp only [edgeMaxEndpoint]; rw [ite_eq_right hlt]; exact he, he⟩
  have hdisj : Disjoint cL cR := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    simp only [cL, cR, Finset.mem_filter] at h1 h2
    exact e.castSucc_lt_succ.ne (h2.2.2.trans h1.2.2.symm)
  have hmax : IsElderInteriorLocalMax q v ↔ L ∧ R :=
    ⟨fun h ↦ ⟨⟨h.1, h.2.2.1 h.1⟩, ⟨h.2.1, h.2.2.2 h.2.1⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1, fun _ ↦ h1.2, fun _ ↦ h2.2⟩⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, card_filter_edgeMaxEndpoint_succ,
    card_filter_edgeMaxEndpoint_castSucc]
  simp only [hmax, isElderLocalMin_iff_not_neighbor_lt]
  change 1 + (if L ∧ R then 1 else 0) = (if ¬ L ∧ ¬ R then 1 else 0) +
    ((if L then 1 else 0) + if R then 1 else 0)
  by_cases hL : L <;> by_cases hR : R <;> simp [hL, hR]

/-- Bijection between interior `elderLt q`-local maxima and non-global `elderLt q`-local minima
given by `t ↦ elderPartner q t`. -/
theorem elderPartner_bijective {n : ℕ} (q : Fin (n + 1) → ℝ) :
    Set.BijOn (elderPartner q)
      {t : Fin (n + 1) | IsElderInteriorLocalMax q t}
      {b : Fin (n + 1) | IsElderLocalMin q b ∧ b ≠ globalMinVertex q} := by
  classical
  let sT := Finset.univ.filter (IsElderInteriorLocalMax q)
  let sB := (Finset.univ.filter (IsElderLocalMin q)).erase (globalMinVertex q)
  -- Step 1: Establish injectivity and target inclusion on `sT → sB`.
  have hinj : Set.InjOn (elderPartner q) (sT : Set (Fin (n + 1))) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, sT] at ht₁ ht₂
    rw [elderPartner_eq_perm, elderPartner_eq_perm] at heq
    exact permPartner_injOn (Tuple.sort q).symm ((isElderInteriorLocalMax_iff_perm q t₁).mp ht₁)
      ((isElderInteriorLocalMax_iff_perm q t₂).mp ht₂) heq
  have hmaps : Set.MapsTo (elderPartner q) (sT : Set (Fin (n + 1))) (sB : Set (Fin (n + 1))) :=
    fun t ht ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, sT] at ht
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨elderPartner_ne_globalMinVertex ht,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isElderLocalMin_elderPartner ht⟩⟩)
  -- Step 2: Count edge `elderLt`-maxima across vertices to obtain `sB.card ≤ sT.card`.
  have hcard : sB.card ≤ sT.card := by
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (n + 1))) = Finset.univ)
      fun v _ ↦ fiber_card_edgeMaxEndpoint q v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id] at hsum
    have hfib : (∑ v : Fin (n + 1),
        (Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v).card) = n := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
        Finset.univ (edgeMaxEndpoint q)
    have hB : (Finset.univ.filter (IsElderLocalMin q)).card = sB.card + 1 :=
      (Finset.card_erase_add_one (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, isElderLocalMin_globalMinVertex q⟩)).symm
    change n + 1 + sT.card = (Finset.univ.filter (IsElderLocalMin q)).card + _ at hsum
    rw [hB, hfib] at hsum
    omega
  -- Step 3: Deduce surjectivity and package `Set.BijOn`.
  have hsurj := Finset.surjOn_of_injOn_of_card_le (elderPartner q) hmaps hinj hcard
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, fun b hb ↦ ?_⟩
  · have ht' : t ∈ (sT : Set (Fin (n + 1))) := by simpa [sT] using ht
    simpa [sB] using hmaps ht'
  · exact hinj (by simpa [sT] using ht₁) (by simpa [sT] using ht₂) heq
  · have hb' : b ∈ (sB : Set (Fin (n + 1))) := by simpa [sB] using hb
    obtain ⟨t, ht, rfl⟩ := hsurj hb'
    exact ⟨t, by simpa [sT] using ht, rfl⟩

/-- Exact barcode formula on path graphs: for `c ≥ min_j q(j)`, `finrank H_0((P_n)_{≤ c}(w_q))`
equals `1 + #{(b, d) ∈ P_+(q) | q b ≤ c < q d}`. -/
theorem finrank_pathSublevelHomologyDiagram_eq_one_add_card_pathPosPairs {n : ℕ}
    (q : Fin (n + 1) → ℝ) {c : ℝ}
    (hmin : (Finset.univ.image q).min' (Finset.univ_nonempty.image q) ≤ c) :
    Module.finrank (ZMod 2) ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj c) =
      1 + Multiset.card ((pathPosPairs q).filter fun p ↦ q p.1 ≤ c ∧ c < q p.2) := by
  classical
  have hadd := PreAbstractSimplicialComplex.finrank_pathSublevelHomologyDiagram_add_edges q c
  let Vc := PreAbstractSimplicialComplex.pathSublevelVertices q c
  let Ec := PreAbstractSimplicialComplex.pathSublevelEdges q c
  let Xc := Vc.filter (IsElderInteriorLocalMax q); let Mc := Vc.filter (IsElderLocalMin q)
  have hE_sum : ∑ v ∈ Vc, (Finset.univ.filter fun e : Fin n ↦ edgeMaxEndpoint q e = v).card =
      Ec.card := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) Vc
      (edgeMaxEndpoint q)
    convert hfib using 2; ext e; dsimp only [Vc, Ec]
    rw [Finset.mem_filter]
    simpa only [Finset.mem_univ, true_and] using mem_edges_iff_edgeMaxEndpoint_mem_vertices q c e
  have hdouble : Vc.card + Xc.card = Mc.card + Ec.card := by
    have hsum := Finset.sum_congr (rfl : Vc = Vc) fun v _ ↦ fiber_card_edgeMaxEndpoint q v
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id] at hsum
    change Vc.card + Xc.card = Mc.card + _ at hsum
    rw [hE_sum] at hsum; exact hsum
  have hglob_mem : globalMinVertex q ∈ Mc := by
    rw [← q_globalMinVertex_eq_min'] at hmin
    exact Finset.mem_filter.mpr ⟨PreAbstractSimplicialComplex.mem_pathSublevelVertices.mpr hmin,
      isElderLocalMin_globalMinVertex q⟩
  let Mc_non := Mc.erase (globalMinVertex q)
  have hMc_card : Mc.card = 1 + Mc_non.card := by
    have h := (Finset.card_erase_add_one hglob_mem).symm
    change Mc.card = Mc_non.card + 1 at h; omega
  let T_all := Finset.univ.filter fun t ↦ IsElderInteriorLocalMax q t ∧ q (elderPartner q t) ≤ c
  have hbij : Mc_non.card = T_all.card := by
    refine (Finset.card_bij (fun t _ ↦ elderPartner q t) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun b hb ↦ ?_)).symm
    · simp only [T_all, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_erase.mpr ⟨elderPartner_ne_globalMinVertex ht.1, Finset.mem_filter.mpr
        ⟨PreAbstractSimplicialComplex.mem_pathSublevelVertices.mpr ht.2,
          isElderLocalMin_elderPartner ht.1⟩⟩
    · simp only [T_all, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact (elderPartner_bijective q).injOn ht₁.1 ht₂.1 heq
    · rcases Finset.mem_erase.mp hb with ⟨hne, hbMc⟩
      rcases Finset.mem_filter.mp hbMc with ⟨hbV, hbm⟩
      obtain ⟨t, ht, rfl⟩ := (elderPartner_bijective q).surjOn ⟨hbm, hne⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht,
        PreAbstractSimplicialComplex.mem_pathSublevelVertices.mp hbV⟩, rfl⟩
  let T_le := Finset.univ.filter fun t ↦ IsElderInteriorLocalMax q t ∧ q t ≤ c
  let T_gt := Finset.univ.filter fun t ↦
    IsElderInteriorLocalMax q t ∧ q (elderPartner q t) ≤ c ∧ c < q t
  have hT_part : T_all.card = T_le.card + T_gt.card := by
    have hdisj : Disjoint T_le T_gt := Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      simp only [T_le, T_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
    have hunion : T_le ∪ T_gt = T_all := by
      ext t; simp only [Finset.mem_union, T_le, T_gt, T_all, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨ht, hq⟩ ↦ ?_⟩
      · rintro (⟨ht, hqt⟩ | ⟨ht, hqb, _⟩) <;>
          [exact ⟨ht, (q_le_of_elderLe (Or.inl (elderLt_elderPartner ht))).trans hqt⟩;
           exact ⟨ht, hqb⟩]
      · rcases le_or_gt (q t) c with hqt | hqt <;>
          [exact Or.inl ⟨ht, hqt⟩; exact Or.inr ⟨ht, hq, hqt⟩]
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hT_le_eq : T_le = Xc := by ext t; simp [T_le, Xc, Vc, and_comm]
  have hpos_card : Multiset.card ((pathPosPairs q).filter fun p ↦ q p.1 ≤ c ∧ c < q p.2) =
      T_gt.card := by
    rw [pathPosPairs, Multiset.filter_filter, Multiset.filter_map, Multiset.card_map,
      ← Finset.filter_val]; congr 1
    rw [show Finset.filter ((fun a ↦ (q a.1 ≤ c ∧ c < q a.2) ∧ q a.1 < q a.2) ∘
        fun t ↦ (elderPartner q t, t))
        (Finset.univ.filter (IsElderInteriorLocalMax q)) = T_gt from by
      ext t; simp only [T_gt, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨ht, ⟨h1, h2⟩, _⟩ ↦ ⟨ht, h1, h2⟩,
        fun ⟨ht, h1, h2⟩ ↦ ⟨ht, ⟨h1, h2⟩, lt_of_le_of_lt h1 h2⟩⟩]
  rw [hT_le_eq] at hT_part; rw [hpos_card]; change _ + Ec.card = Vc.card at hadd; omega

/-- Telescoping sum of adjacent differences on `Fin (n + 1)`. -/
lemma fin_sum_sub_telescope :
    ∀ (n : ℕ) (g : Fin (n + 1) → ℝ), ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) - g 0
  | 0, _ => by simp
  | n + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hcomm (i : Fin n) : g i.castSucc.succ = g i.succ.castSucc :=
      congrArg g (Fin.succ_castSucc i).symm
    have ih := fin_sum_sub_telescope n (fun k ↦ g k.castSucc); simp_rw [← hcomm] at ih
    have hlast : g (Fin.last n).succ = g (Fin.last (n + 1)) := rfl
    have h0 : g (0 : Fin (n + 1)).castSucc = g 0 := rfl
    linarith

private lemma sum_step_indicator_eq_sub {n : ℕ} (y : Fin (n + 1) → ℝ) (hy : Monotone y)
    {a b : ℝ} (ha : a ∈ Set.range y) (hb : b ∈ Set.range y) (hab : a ≤ b) :
    ∑ k : Fin n, (if a ≤ y k.castSucc ∧ y k.castSucc < b then y k.succ - y k.castSucc else 0) =
      b - a := by
  obtain ⟨ia, rfl⟩ := ha; obtain ⟨ib, rfl⟩ := hb
  have hterm : ∀ k : Fin n,
      (if y ia ≤ y k.castSucc ∧ y k.castSucc < y ib then y k.succ - y k.castSucc else 0) =
        max (y ia) (min (y ib) (y k.succ)) - max (y ia) (min (y ib) (y k.castSucc)) := fun k ↦ by
    rcases eq_or_lt_of_le (hy (Fin.castSucc_le_succ k)) with heq | hlt
    · simp [heq]
    · have ha_d : y ia ≤ y k.castSucc ∨ y k.succ ≤ y ia := by
        rcases le_or_gt ia k.castSucc with h | h <;>
          [exact Or.inl (hy h); exact Or.inr (hy (Nat.succ_le_of_lt h))]
      have hb_d : y ib ≤ y k.castSucc ∨ y k.succ ≤ y ib := by
        rcases le_or_gt ib k.castSucc with h | h <;>
          [exact Or.inl (hy h); exact Or.inr (hy (Nat.succ_le_of_lt h))]
      rcases ha_d with ha1 | ha2 <;> rcases hb_d with hb1 | hb2
      · rw [ite_eq_right (by intro ⟨_, h⟩; exact not_lt_of_ge hb1 h),
          min_eq_left (hb1.trans hlt.le), min_eq_left hb1, sub_self]
      · rw [ite_eq_left ⟨ha1, lt_of_lt_of_le hlt hb2⟩, min_eq_right hb2,
          min_eq_right (hlt.le.trans hb2), max_eq_right (ha1.trans hlt.le), max_eq_right ha1]
      · rw [ite_eq_right (by intro ⟨h, _⟩; exact not_le_of_gt (lt_of_lt_of_le hlt ha2) h),
          min_eq_left (hb1.trans hlt.le), min_eq_left hb1, sub_self]
      · rw [ite_eq_right (by intro ⟨h, _⟩; exact not_le_of_gt (lt_of_lt_of_le hlt ha2) h),
          min_eq_right hb2, min_eq_right (hlt.le.trans hb2),
          max_eq_left ha2, max_eq_left (hlt.le.trans ha2), sub_self]
  simp_rw [hterm]
  rw [fin_sum_sub_telescope n (fun j ↦ max (y ia) (min (y ib) (y j)))]
  rw [min_eq_left (hy (Fin.le_last _)), max_eq_right hab,
    min_eq_right ((hy (Fin.zero_le _)).trans hab), max_eq_left (hy (Fin.zero_le _))]

private lemma sum_step_indicator_top_eq_sub {n : ℕ} (y : Fin (n + 1) → ℝ) (hy : Monotone y)
    {a : ℝ} (ha : a ∈ Set.range y) :
    ∑ k : Fin n, (if a ≤ y k.castSucc then y k.succ - y k.castSucc else 0) =
      y (Fin.last n) - a := by
  have hterm : ∀ k : Fin n, (if a ≤ y k.castSucc then y k.succ - y k.castSucc else 0) =
      if a ≤ y k.castSucc ∧ y k.castSucc < y (Fin.last n) then
        y k.succ - y k.castSucc else 0 := fun k ↦ by
    rcases eq_or_lt_of_le (hy (Fin.castSucc_le_succ k)) with heq | hlt
    · simp [heq]
    · have hlt_last : y k.castSucc < y (Fin.last n) := lt_of_lt_of_le hlt (hy (Fin.le_last _))
      rw [if_congr (and_iff_left hlt_last) rfl rfl]
  simp_rw [hterm]; exact sum_step_indicator_eq_sub y hy ha ⟨Fin.last n, rfl⟩
    (by obtain ⟨i, rfl⟩ := ha; exact hy (Fin.le_last _))

private lemma multiset_sum_ite_const {α : Type*} (m : Multiset α) (P : α → Prop)
    [DecidablePred P] (a : ℝ) :
    (m.map fun x ↦ if P x then a else 0).sum = a * (Multiset.card (m.filter P) : ℝ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => by_cases hx : P x <;> simp [hx, ih]; ring

private lemma finset_sum_multiset_sum_map {α ι : Type*} (s : Finset ι) (m : Multiset α)
    (f : ι → α → ℝ) :
    (∑ i ∈ s, (m.map (f i)).sum) = (m.map fun x ↦ ∑ i ∈ s, f i x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih => simp [Finset.sum_add_distrib, ih]

private lemma sum_pathPosPairs_eq {n : ℕ} (q : Fin (n + 1) → ℝ) :
    ((pathPosPairs q).map fun p ↦ |q p.2 - q p.1|).sum =
      (∑ e : Fin n, max (q e.castSucc) (q e.succ)) - (∑ j : Fin (n + 1), q j) +
        q (globalMinVertex q) := by
  classical
  let s := Tuple.sort q
  let y : Fin (n + 1) → ℝ := q ∘ s
  have hy : Monotone y := Tuple.monotone_sort q
  have hy0 : y 0 = q (globalMinVertex q) := rfl
  have hy_range (j : Fin (n + 1)) : q j ∈ Set.range y := ⟨s.symm j, by simp [y]⟩
  have hy_min (k : Fin n) : (Finset.univ.image q).min' (Finset.univ_nonempty.image q) ≤
      y k.castSucc := by
    rw [← q_globalMinVertex_eq_min', ← hy0]
    exact hy (Fin.zero_le _)
  -- Step 1: Evaluate the Lebesgue-Stieltjes sum of `β_0((P_n)_{≤ y_k})` via `pathPosPairs q`.
  have hS1 :
      ∑ k : Fin n, (y k.succ - y k.castSucc) * (Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj (y k.castSucc)) : ℝ) =
        (y (Fin.last n) - y 0) + ((pathPosPairs q).map fun p ↦ |q p.2 - q p.1|).sum := by
    have hstep (k : Fin n) :
        (y k.succ - y k.castSucc) * (Module.finrank (ZMod 2)
          ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj (y k.castSucc)) : ℝ) =
          (y k.succ - y k.castSucc) + ((pathPosPairs q).map fun p ↦
            if q p.1 ≤ y k.castSucc ∧ y k.castSucc < q p.2 then
              y k.succ - y k.castSucc else 0).sum := by
      rw [finrank_pathSublevelHomologyDiagram_eq_one_add_card_pathPosPairs q (hy_min k)]
      push_cast
      rw [mul_add, mul_one, multiset_sum_ite_const]
    simp_rw [hstep, Finset.sum_add_distrib, fin_sum_sub_telescope, finset_sum_multiset_sum_map]
    congr 1
    rw [show ((pathPosPairs q).map fun p ↦ ∑ k : Fin n,
          if q p.1 ≤ y k.castSucc ∧ y k.castSucc < q p.2 then y k.succ - y k.castSucc else 0) =
        (pathPosPairs q).map fun p ↦ |q p.2 - q p.1| from Multiset.map_congr rfl fun p hp ↦ by
      have hlt : q p.1 < q p.2 := (Multiset.mem_filter.mp hp).2
      rw [sum_step_indicator_eq_sub y hy (hy_range p.1) (hy_range p.2) hlt.le,
        abs_of_pos (sub_pos.mpr hlt)]]
  -- Step 2: Evaluate the same sum via `|V_c| - |E_c|`.
  have hS2 :
      ∑ k : Fin n, (y k.succ - y k.castSucc) * (Module.finrank (ZMod 2)
        ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj (y k.castSucc)) : ℝ) =
        (∑ j : Fin (n + 1), (y (Fin.last n) - q j)) -
          (∑ e : Fin n, (y (Fin.last n) - max (q e.castSucc) (q e.succ))) := by
    have hstep (k : Fin n) :
        (y k.succ - y k.castSucc) * (Module.finrank (ZMod 2)
          ((PreAbstractSimplicialComplex.pathSublevelHomologyDiagram q).obj (y k.castSucc)) : ℝ) =
          (∑ j : Fin (n + 1), if q j ≤ y k.castSucc then y k.succ - y k.castSucc else 0) -
            (∑ e : Fin n, if max (q e.castSucc) (q e.succ) ≤ y k.castSucc then
              y k.succ - y k.castSucc else 0) := by
      rw [PreAbstractSimplicialComplex.finrank_pathSublevelHomologyDiagram_eq_sub, Nat.cast_sub
        (PreAbstractSimplicialComplex.pathSublevelEdges_card_le_pathSublevelVertices_card q _),
        mul_sub, PreAbstractSimplicialComplex.card_pathSublevelVertices_eq_sum,
        PreAbstractSimplicialComplex.card_pathSublevelEdges_eq_sum,
        Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : q j ≤ y k.castSucc <;> simp [h]
      · exact Finset.sum_congr rfl fun e _ ↦ by
          by_cases h : max (q e.castSucc) (q e.succ) ≤ y k.castSucc <;> simp [h]
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hs1 : (∑ k : Fin n, ∑ j : Fin (n + 1),
          if q j ≤ y k.castSucc then y k.succ - y k.castSucc else 0) =
        ∑ j : Fin (n + 1), (y (Fin.last n) - q j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ sum_step_indicator_top_eq_sub y hy (hy_range j)
    have hs2 : (∑ k : Fin n, ∑ e : Fin n,
          if max (q e.castSucc) (q e.succ) ≤ y k.castSucc then y k.succ - y k.castSucc else 0) =
        ∑ e : Fin n, (y (Fin.last n) - max (q e.castSucc) (q e.succ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ sum_step_indicator_top_eq_sub y hy ?_
      rcases le_total (q e.castSucc) (q e.succ) with h | h
      · rw [max_eq_right h]
        exact hy_range e.succ
      · rw [max_eq_left h]
        exact hy_range e.castSucc
    rw [hs1, hs2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- Step 3: Equate both expressions and cancel `(n + 1) * y_n - n * y_n = y_n`.
  have hS12 := hS1.symm.trans hS2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hS12
  rw [hy0] at hS12
  linarith

/-- Exact one-dimensional persistence--total variation identity (unconditional, allowing arbitrary
ties and flat plateaus): `‖q‖_per + range(q) = TV_disc(q)`. -/
theorem pathPersistenceDist_add_discreteRange_eq_discreteTV {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pathPersistenceDist q + discreteRange q = discreteTV q := by
  -- Step 1: Apply `sum_pathPosPairs_eq` to `q` and `-q`, rewriting `globalMinVertex (-q)`.
  have hpos := sum_pathPosPairs_eq q
  have hneg_raw := sum_pathPosPairs_eq (-q)
  have hneg_sum : ((pathNegPairs q).map fun p ↦ |q p.2 - q p.1|).sum =
      ((pathPosPairs (-q)).map fun p ↦ |(-q) p.2 - (-q) p.1|).sum := by
    rw [pathNegPairs, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show -q p.2 - -q p.1 = -(q p.2 - q p.1) by ring, abs_neg, abs_sub_comm]
    rfl
  have hmin_neg : (-q) (globalMinVertex (-q)) = - q (globalMaxVertex q) := by
    rw [q_globalMinVertex_eq_min' (-q), q_globalMaxVertex_eq_max' q]
    refine le_antisymm ?_ ?_
    · rw [← neg_le_neg_iff, neg_neg]
      have hle := Finset.min'_le _ _ (Finset.mem_image_of_mem (-q)
        (Finset.mem_univ (globalMaxVertex q)))
      simp only [Pi.neg_apply] at hle
      rw [← q_globalMaxVertex_eq_max' q]
      linarith [q_globalMinVertex_eq_min' (-q) ▸ hle]
    · apply Finset.le_min'
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      simp only [Pi.neg_apply, neg_le_neg_iff]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem q (Finset.mem_univ _))
  -- Step 2: Combine both sums using `max(u, v) - min(u, v) = |u - v|`.
  have hmax_neg (e : Fin n) : max ((-q) e.castSucc) ((-q) e.succ) =
      - min (q e.castSucc) (q e.succ) := by simp only [Pi.neg_apply, max_neg_neg]
  have hsum_neg : ∑ j : Fin (n + 1), (-q) j = - ∑ j : Fin (n + 1), q j := by
    simp [Finset.sum_neg_distrib]
  rw [hmin_neg, hsum_neg] at hneg_raw
  simp_rw [hmax_neg, Finset.sum_neg_distrib] at hneg_raw
  rw [pathPersistenceDist, hneg_sum, hpos, hneg_raw, discreteRange_eq_sub_global, discreteTV]
  have htv : ∑ e : Fin n, |q e.succ - q e.castSucc| =
      ∑ e : Fin n, (max (q e.castSucc) (q e.succ) - min (q e.castSucc) (q e.succ)) :=
    Finset.sum_congr rfl fun e _ ↦ by rw [max_sub_min_eq_abs, abs_sub_comm]
  rw [htv, Finset.sum_sub_distrib]
  linarith

/-- Pairwise oscillation form of the persistence--total variation identity:
`‖q‖_per + max_{i, j} |q i - q j| = TV_disc(q)`. -/
theorem pathPersistenceDist_add_sup_abs_eq_discreteTV {n : ℕ} (q : Fin (n + 1) → ℝ) :
    pathPersistenceDist q + Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (n + 1) × Fin (n + 1) ↦ |q p.1 - q p.2|) = discreteTV q := by
  rw [← discreteRange_eq_sup_abs q]; exact pathPersistenceDist_add_discreteRange_eq_discreteTV q

private lemma tuple_sort_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : Tuple.sort q₁ = Tuple.sort q₂ := by
  refine Tuple.eq_sort_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
  · exact not_lt.mp fun hlt ↦
      not_lt_of_ge (Tuple.monotone_sort q₁ hij) ((h (Tuple.sort q₁ j) (Tuple.sort q₁ i)).mpr hlt)
  · exact Tuple.isStable_sort q₁ hij <| le_antisymm
      (not_lt.mp fun hlt ↦
        not_le_of_gt ((h (Tuple.sort q₁ j) (Tuple.sort q₁ i)).mp hlt) (le_of_eq heq))
      (not_lt.mp fun hlt ↦
        not_le_of_gt ((h (Tuple.sort q₁ i) (Tuple.sort q₁ j)).mp hlt) (le_of_eq heq.symm))

/-- Order-pattern invariance of `AlgebraicTopology.globalMinVertex`. -/
theorem globalMinVertex_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : globalMinVertex q₁ = globalMinVertex q₂ := by
  change Tuple.sort q₁ 0 = Tuple.sort q₂ 0
  rw [tuple_sort_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.globalMaxVertex`. -/
theorem globalMaxVertex_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : globalMaxVertex q₁ = globalMaxVertex q₂ := by
  change Tuple.sort q₁ (Fin.last n) = Tuple.sort q₂ (Fin.last n)
  rw [tuple_sort_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.elderLt`. -/
theorem elderLt_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : elderLt q₁ = elderLt q₂ := by
  ext i j; simp only [elderLt_iff_rank, tuple_sort_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.IsElderLocalMin`. -/
theorem isElderLocalMin_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (j : Fin (n + 1)) :
    IsElderLocalMin q₁ j ↔ IsElderLocalMin q₂ j := by
  simp only [isElderLocalMin_def, elderLt_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.IsElderInteriorLocalMax`. -/
theorem isElderInteriorLocalMax_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (t : Fin (n + 1)) :
    IsElderInteriorLocalMax q₁ t ↔ IsElderInteriorLocalMax q₂ t := by
  simp only [isElderInteriorLocalMax_def, elderLt_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.elderLeftValley`. -/
theorem elderLeftValley_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (t : Fin (n + 1)) :
    elderLeftValley q₁ t = elderLeftValley q₂ t := by
  ext j; simp only [mem_elderLeftValley_iff, elderLt_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.elderRightValley`. -/
theorem elderRightValley_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (t : Fin (n + 1)) :
    elderRightValley q₁ t = elderRightValley q₂ t := by
  ext j; simp only [mem_elderRightValley_iff, elderLt_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.elderLeftMin`. -/
theorem elderLeftMin_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (t : Fin (n + 1)) :
    elderLeftMin q₁ t = elderLeftMin q₂ t := by
  classical
  change (if hh : (elderLeftValley q₁ t).Nonempty then
      permMin (Tuple.sort q₁).symm (elderLeftValley q₁ t) hh else t) =
    if hh : (elderLeftValley q₂ t).Nonempty then
      permMin (Tuple.sort q₂).symm (elderLeftValley q₂ t) hh else t
  simp_rw [tuple_sort_congr_of_lt_iff h, elderLeftValley_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.elderRightMin`. -/
theorem elderRightMin_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (t : Fin (n + 1)) :
    elderRightMin q₁ t = elderRightMin q₂ t := by
  classical
  change (if hh : (elderRightValley q₁ t).Nonempty then
      permMin (Tuple.sort q₁).symm (elderRightValley q₁ t) hh else t) =
    if hh : (elderRightValley q₂ t).Nonempty then
      permMin (Tuple.sort q₂).symm (elderRightValley q₂ t) hh else t
  simp_rw [tuple_sort_congr_of_lt_iff h, elderRightValley_congr_of_lt_iff h]

/-- Order-pattern invariance of `AlgebraicTopology.elderPartner`. -/
theorem elderPartner_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) (t : Fin (n + 1)) :
    elderPartner q₁ t = elderPartner q₂ t := by
  classical
  rw [elderPartner_def, elderPartner_def,
    elderLeftMin_congr_of_lt_iff h t, elderRightMin_congr_of_lt_iff h t]
  have hlt : elderLt q₁ (elderLeftMin q₂ t) (elderRightMin q₂ t) ↔
      elderLt q₂ (elderLeftMin q₂ t) (elderRightMin q₂ t) := by
    rw [elderLt_congr_of_lt_iff h]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hlt.mp h1) h2
  · exact absurd (hlt.mpr h2) h1
  · rfl

/-- Order-pattern invariance of `AlgebraicTopology.pathPosPairs`. -/
theorem pathPosPairs_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : pathPosPairs q₁ = pathPosPairs q₂ := by
  classical
  have hmax : Finset.univ.filter (IsElderInteriorLocalMax q₁) =
      Finset.univ.filter (IsElderInteriorLocalMax q₂) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isElderInteriorLocalMax_congr_of_lt_iff h]
  rw [pathPosPairs_def, pathPosPairs_def, hmax,
    Multiset.map_congr rfl fun t (_ : t ∈ (Finset.univ.filter (IsElderInteriorLocalMax q₂)).val) ↦
      by rw [elderPartner_congr_of_lt_iff h t]]
  exact Multiset.filter_congr fun p _ ↦ h p.1 p.2

/-- Order-pattern invariance of `AlgebraicTopology.pathNegPairs`. -/
theorem pathNegPairs_congr_of_lt_iff {n : ℕ} {q₁ q₂ : Fin (n + 1) → ℝ}
    (h : ∀ i j, q₁ i < q₁ j ↔ q₂ i < q₂ j) : pathNegPairs q₁ = pathNegPairs q₂ := by
  rw [pathNegPairs_def, pathNegPairs_def]; congr 1
  exact pathPosPairs_congr_of_lt_iff fun i j ↦ by
    simp only [Pi.neg_apply, neg_lt_neg_iff]; exact h j i

end ElderRulePairings

end AlgebraicTopology
