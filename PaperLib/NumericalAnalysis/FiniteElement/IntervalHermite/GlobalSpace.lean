module

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalHermite.Shape
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Global One-Dimensional `C¹` Cubic Hermite Finite Element Spaces

Global `C¹`-conforming cubic Hermite finite element spaces on an arbitrary strict interval
subdivision `y : Fin (N + 2) → ℝ` of `[a, b]` (`Order.IsStrictIntervalSubdivision y a b`):

1. **Local-to-global DOF indexing** (`hermiteLocalToGlobal`): maps `(e, r) : Fin (N + 1) × Fin 4`
   to `2 * e + r : Fin (2 * N + 4)` (even indices for nodal values, odd indices for nodal slopes),
   identifying shared value and derivative DOFs across adjacent elements.
2. **Global `C¹` cubic Hermite basis & derivatives** (`globalCubicHermiteBasis`,
   `globalCubicHermiteBasisDeriv`): cellwise cubic Hermite shape restrictions, nodal value and
   slope Kronecker deltas at every vertex `y i`, value partition of unity, `C¹`-conformity on
   `[a, b]` and `(a, b)`, full `HasDerivAt` at all points of `(a, b)` including interior mesh
   vertices, `HasDerivWithinAt` on `[a, b]`, global complex expansion `globalCubicHermiteExpansion`,
   conforming submodule `cubicHermiteSubmodule`, canonical `ℂ`-basis `hermiteBasis` of dimension
   `2 * N + 4`, piecewise-cubic `C¹` characterization
   `mem_cubicHermiteSubmodule_iff_piecewise_poly`, and full `H²` Sobolev conformity via
   `TauCeti.IsInH1Interval`.

* Boundary derivative note: for raw `deriv (globalCubicHermiteBasis y k)`, the endpoint slope
  functions `k = 1` (at `a`) and `k = 2 * N + 3` (at `b`) are non-differentiable at the boundary
  because extending by `0` outside `[a, b]` has one-sided derivative `0` outside and `1` inside;
  using `derivWithin _ (Icc a b)` and `globalCubicHermiteBasisDeriv` avoids this boundary jump for
  all `k`, while raw `deriv` lies in `H¹(a, b; ℂ)` whenever `k.val ≠ 1` and `k.val ≠ 2 * N + 3`.

## Main declarations (namespace `FiniteElement`)

* Indexing: `hermiteLocalToGlobal`, `hermiteLocalToGlobal_injective`,
  `hermiteLocalToGlobal_two_eq_succ_zero`, `hermiteLocalToGlobal_three_eq_succ_one`.
* Basis & regularity: `globalCubicHermiteBasis`, `globalCubicHermiteBasisDeriv`,
  `globalCubicHermiteBasis_eq_zero_of_notMem`, `globalCubicHermiteBasis_eq_cubicHermiteShape`,
  `globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv`,
  `globalCubicHermiteBasis_eq_zero_of_ne_nodes`, `globalCubicHermiteBasis_knot`,
  `globalCubicHermiteBasisDeriv_knot`, `sum_even_globalCubicHermiteBasis`,
  `sum_even_globalCubicHermiteBasisDeriv`, `continuousOn_globalCubicHermiteBasis`,
  `continuousOn_globalCubicHermiteBasisDeriv`, `hasDerivAt_globalCubicHermiteBasis_of_mem_Ioo`,
  `deriv_globalCubicHermiteBasis_of_mem_Ioo`, `hasDerivWithinAt_globalCubicHermiteBasis_Icc`,
  `derivWithin_globalCubicHermiteBasis_Icc`, `deriv_deriv_globalCubicHermiteBasis_of_mem_Ioo`,
  `contDiffOn_globalCubicHermiteBasis_Icc`, `contDiffOn_globalCubicHermiteBasis_Ioo`.
* Global space & Sobolev `H²`: `globalCubicHermiteExpansion`, `cubicHermiteSubmodule`,
  `mem_cubicHermiteSubmodule_iff_exists_expansion`, `mem_cubicHermiteSubmodule_iff_piecewise_poly`,
  `linearIndependent_globalCubicHermiteBasis_complex`, `hermiteBasis`,
  `finrank_cubicHermiteSubmodule`, `isInH1Interval_globalCubicHermiteBasis`,
  `isInH1Interval_globalCubicHermiteBasisDeriv`,
  `isInH1Interval_derivWithin_globalCubicHermiteBasis`,
  `isInH1Interval_deriv_globalCubicHermiteBasis`,
  `not_isInH1Interval_deriv_globalCubicHermiteBasis_one`,
  `isInH1Interval_globalCubicHermiteExpansion`,
  `isInH1Interval_derivWithin_globalCubicHermiteExpansion`,
  `cubicHermiteSubmodule_le_h1IntervalSubmodule`.
-/

@[expose] public section

noncomputable section

open Polynomial Set MeasureTheory Filter PaperLib.FiniteElement
open scoped BigOperators Topology

namespace FiniteElement

/-! ### Private Helpers -/

private lemma continuousOn_iUnion_fin_of_isClosed {n : ℕ} {S : Fin n → Set ℝ} {f : ℝ → ℝ}
    (hS : ∀ j, IsClosed (S j)) (hf : ∀ j, ContinuousOn f (S j)) :
    ContinuousOn f (⋃ j : Fin n, S j) := by
  classical
  have aux : ∀ s : Finset (Fin n), ContinuousOn f (⋃ j ∈ s, S j) ∧ IsClosed (⋃ j ∈ s, S j) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hf j).union_of_isClosed ih.1 (hS j) ih.2, (hS j).union ih.2⟩
  simpa only [Finset.mem_univ, iUnion_true] using (aux Finset.univ).1

private lemma continuous_of_continuousOn_Icc_zero_outside {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (h0 : ∀ t ∉ Icc a b, f t = 0)
    (ha : f a = 0) (hb : f b = 0) : Continuous f := by
  rw [← continuousOn_univ]
  have hcov : (Iic a ∪ Icc a b) ∪ Ici b = (univ : Set ℝ) := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total t a with h | h; · exact Or.inl (Or.inl h)
    · rcases le_total t b with h' | h'; exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']
  have hL : ContinuousOn f (Iic a) := continuousOn_const.congr fun t ht ↦
    (lt_or_eq_of_le ht).elim (fun h ↦ h0 t fun hm ↦ not_le_of_gt h hm.1) (fun h ↦ h ▸ ha)
  have hR : ContinuousOn f (Ici b) := continuousOn_const.congr fun t ht ↦
    (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ hb) (fun h ↦ h0 t fun hm ↦ not_le_of_gt h hm.2)
  rw [← hcov]; exact (hL.union_of_isClosed hc isClosed_Iic isClosed_Icc).union_of_isClosed
    hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma isInH1Interval_of_piecewise_deriv {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ j : Fin (N + 1), ∃ g : ℝ → ℝ, Continuous g ∧
      ∀ t ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt f (g t) t) :
    TauCeti.IsInH1Interval a b (fun t ↦ (f t : ℂ)) := by
  let g0 : ℝ → ℂ := fun t ↦ Complex.ofReal (deriv f t)
  refine TauCeti.isInH1Interval_of_subdivision (g := g0) hy
    (Complex.continuous_ofReal.comp_continuousOn hf) (fun j t ht ↦ ?_) (fun j ↦ ?_)
  · obtain ⟨_, _, hdg⟩ := hd j; have hdt := hdg t ht
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, g0, hdt.deriv] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdt
  · obtain ⟨g, hgc, hdg⟩ := hd j
    refine (TauCeti.isInL2Interval_iff.mp (TauCeti.isInL2Interval_of_continuousOn
      (Complex.continuous_ofReal.comp hgc).continuousOn)).ae_eq (by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun t ht ↦ by simp [g0, (hdg t ht).deriv])

private lemma isInH1Interval_congr_Icc {a b : ℝ} {u v : ℝ → ℂ}
    (huv : EqOn u v (Icc a b)) (hu : TauCeti.IsInH1Interval a b u) :
    TauCeti.IsInH1Interval a b v := by
  rw [TauCeti.isInH1Interval_iff] at hu ⊢
  obtain ⟨hcu, u', hwu, hlu⟩ := hu
  refine ⟨hcu.congr fun _ ht ↦ (huv ht).symm, u', hwu.congr_ae ?_, hlu⟩
  change ∀ᵐ x ∂volume.restrict (Ioo a b), u x = v x
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun t ht ↦ huv (Ioo_subset_Icc_self ht)

private lemma elemCell_overlap_left {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {j₁ j₂ : Fin (N + 1)} (h : j₁.val + 1 ≤ j₂.val) {t : ℝ}
    (ht1 : t ∈ elemCell y j₁) (ht2 : t ∈ elemCell y j₂) :
    j₁.val + 1 = j₂.val ∧ t = y j₁.succ := by
  rw [mem_elemCell_iff] at ht1 ht2
  have heq : y j₁.succ = y j₂.castSucc := le_antisymm
    (hy.monotone (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
    (ht2.1.trans ht1.2)
  exact ⟨by
      have hv := congrArg Fin.val (hy.injective heq)
      simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega,
    le_antisymm ht1.2 (heq ▸ ht2.1)⟩

private lemma hermitePiece_eq_zero_of_lt {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (f : ℝ → ℝ → Fin 4 → ℝ → ℝ)
    (hR : ∀ (a b : ℝ) (r : Fin 4), a ≠ b → (r.val = 0 ∨ r.val = 1) → f a b r b = 0)
    (j' : Fin (N + 1)) {j : Fin (N + 1)} (hlt : j'.val < j.val)
    (r : Fin 4) (hr : r.val = 0 ∨ r.val = 1) {t : ℝ} (ht : t ∈ elemCell y j) :
    (if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then f (y j'.castSucc) (y j'.succ) r t else 0) = 0 := by
  by_cases hm : y j'.castSucc ≤ t ∧ t ≤ y j'.succ
  · rw [ite_eq_left hm]
    obtain ⟨_, rfl⟩ := elemCell_overlap_left hy (by omega) ((mem_elemCell_iff).mpr hm) ht
    exact hR (y j'.castSucc) (y j'.succ) r (hy j'.castSucc_lt_succ).ne hr
  · exact ite_eq_right hm

private lemma hermitePiece_eq_zero_of_gt {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (f : ℝ → ℝ → Fin 4 → ℝ → ℝ)
    (hL : ∀ (a b : ℝ) (r : Fin 4), (r.val = 2 ∨ r.val = 3) → f a b r a = 0)
    (j' : Fin (N + 1)) {j : Fin (N + 1)} (hgt : j.val < j'.val)
    (r : Fin 4) (hr : r.val = 2 ∨ r.val = 3) {t : ℝ} (ht : t ∈ elemCell y j) :
    (if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then f (y j'.castSucc) (y j'.succ) r t else 0) = 0 := by
  by_cases hm : y j'.castSucc ≤ t ∧ t ≤ y j'.succ
  · rw [ite_eq_left hm]
    obtain ⟨heq, rfl⟩ := elemCell_overlap_left hy (by omega) ht ((mem_elemCell_iff).mpr hm)
    have hs : y j.succ = y j'.castSucc :=
      congrArg y (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    rw [hs]; exact hL (y j'.castSucc) (y j'.succ) r hr
  · exact ite_eq_right hm

private lemma piecewise_eq_on_elemCell {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (f : ℝ → ℝ → Fin 4 → ℝ → ℝ)
    (hmatch0 : ∀ (a b c d : ℝ), a ≠ b → c ≠ d → f a b 2 b = f c d 0 c)
    (hmatch1 : ∀ (a b c d : ℝ), a ≠ b → c ≠ d → f a b 3 b = f c d 1 c)
    (j : Fin (N + 1)) (r : Fin 4) {k : Fin (2 * N + 4)} (hk : k.val = 2 * j.val + r.val)
    {t : ℝ} (ht : t ∈ elemCell y j) :
    (let p (j' : Fin (N + 1)) (s : Fin 4) : ℝ :=
      if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then f (y j'.castSucc) (y j'.succ) s t else 0
    if k.val / 2 = 0 then p 0 ⟨k.val % 2, by omega⟩
    else if hR : k.val / 2 < N + 1 then
      if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨k.val % 2, by omega⟩
      else p ⟨k.val / 2 - 1, by omega⟩ ⟨k.val % 2 + 2, by omega⟩
    else p (Fin.last N) ⟨k.val % 2 + 2, by omega⟩) = f (y j.castSucc) (y j.succ) r t := by
  dsimp only
  have hm : y j.castSucc ≤ t ∧ t ≤ y j.succ := mem_elemCell_iff.mp ht
  have aux_low (q : ℕ) (hq : q < 2) (hr : r.val = q) :
      (let p (j' : Fin (N + 1)) (s : Fin 4) : ℝ :=
        if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then f (y j'.castSucc) (y j'.succ) s t else 0
      if k.val / 2 = 0 then p 0 ⟨k.val % 2, by omega⟩
      else if hR : k.val / 2 < N + 1 then
        if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨k.val % 2, by omega⟩
        else p ⟨k.val / 2 - 1, by omega⟩ ⟨k.val % 2 + 2, by omega⟩
      else p (Fin.last N) ⟨k.val % 2 + 2, by omega⟩) = f (y j.castSucc) (y j.succ) r t := by
    dsimp only
    have hdiv : k.val / 2 = j.val := by omega
    have hpar : k.val % 2 = q := by omega
    by_cases hj0 : j.val = 0
    · rw [ite_eq_left (by omega : k.val / 2 = 0)]
      have hj : (0 : Fin (N + 1)) = j := Fin.ext hj0.symm
      have hp : (⟨k.val % 2, by omega⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
      rw [hj, hp, ite_eq_left hm]
    · rw [ite_eq_right (by omega : k.val / 2 ≠ 0),
        dite_eq_left (by omega : k.val / 2 < N + 1),
        ite_eq_left (by
          convert hm.1 using 2; exact Fin.ext (by simp only [Fin.val_castSucc]; omega) :
            y ⟨k.val / 2, by omega⟩ ≤ t),
        show (⟨k.val / 2, by omega⟩ : Fin (N + 1)) = j from Fin.ext hdiv,
        show (⟨k.val % 2, by omega⟩ : Fin 4) = r from Fin.ext (by dsimp; omega),
        ite_eq_left hm]
  have aux_high (q : ℕ) (hq : q < 2) (hr : r.val = q + 2)
      (hmatch : ∀ (a b c d : ℝ), a ≠ b → c ≠ d → f a b r b = f c d ⟨q, by omega⟩ c) :
      (let p (j' : Fin (N + 1)) (s : Fin 4) : ℝ :=
        if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then f (y j'.castSucc) (y j'.succ) s t else 0
      if k.val / 2 = 0 then p 0 ⟨k.val % 2, by omega⟩
      else if hR : k.val / 2 < N + 1 then
        if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨k.val % 2, by omega⟩
        else p ⟨k.val / 2 - 1, by omega⟩ ⟨k.val % 2 + 2, by omega⟩
      else p (Fin.last N) ⟨k.val % 2 + 2, by omega⟩) = f (y j.castSucc) (y j.succ) r t := by
    dsimp only
    have hdiv : k.val / 2 = j.val + 1 := by omega
    have hpar : k.val % 2 = q := by omega
    rw [ite_eq_right (by omega : k.val / 2 ≠ 0)]
    by_cases hlt : j.val + 1 < N + 1
    · rw [dite_eq_left (by omega : k.val / 2 < N + 1)]
      by_cases hge : y ⟨k.val / 2, by omega⟩ ≤ t
      · rw [ite_eq_left hge]
        have hteq : t = y j.succ :=
          le_antisymm hm.2
            (by convert hge using 2; exact Fin.ext (by simp only [Fin.val_succ]; omega))
        let jR : Fin (N + 1) := ⟨k.val / 2, by omega⟩
        have hs : y jR.castSucc = y j.succ :=
          congrArg y (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ, jR]; omega))
        have hmR : y jR.castSucc ≤ t ∧ t ≤ y jR.succ := by
          rw [hteq, ← hs]; exact ⟨le_rfl, (hy jR.castSucc_lt_succ).le⟩
        rw [ite_eq_left hmR,
          show (⟨k.val % 2, by omega⟩ : Fin 4) = ⟨q, by omega⟩ from
            Fin.ext (by dsimp; omega), hteq]
        conv_lhs => rw [← hs]
        exact (hmatch (y j.castSucc) (y j.succ) (y jR.castSucc) (y jR.succ)
          (hy j.castSucc_lt_succ).ne (hy jR.castSucc_lt_succ).ne).symm
      · rw [ite_eq_right hge,
          show (⟨k.val / 2 - 1, by omega⟩ : Fin (N + 1)) = j from Fin.ext (by dsimp; omega),
          show (⟨k.val % 2 + 2, by omega⟩ : Fin 4) = r from Fin.ext (by dsimp; omega),
          ite_eq_left hm]
    · rw [dite_eq_right (by omega : ¬ k.val / 2 < N + 1),
        show Fin.last N = j from Fin.ext (by simp only [Fin.val_last]; omega),
        show (⟨k.val % 2 + 2, by omega⟩ : Fin 4) = r from Fin.ext (by dsimp; omega),
        ite_eq_left hm]
  fin_cases r
  · exact aux_low 0 (by omega) rfl
  · exact aux_low 1 (by omega) rfl
  · exact aux_high 0 (by omega) rfl hmatch0
  · exact aux_high 1 (by omega) rfl hmatch1

private lemma piecewise_eq_zero_of_ne_nodes {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (f : ℝ → ℝ → Fin 4 → ℝ → ℝ)
    (hL : ∀ (a b : ℝ) (r : Fin 4), (r.val = 2 ∨ r.val = 3) → f a b r a = 0)
    (hR : ∀ (a b : ℝ) (r : Fin 4), a ≠ b → (r.val = 0 ∨ r.val = 1) → f a b r b = 0)
    {k : Fin (2 * N + 4)} {j : Fin (N + 1)}
    (hk : k.val ≠ 2 * j.val ∧ k.val ≠ 2 * j.val + 1 ∧
      k.val ≠ 2 * j.val + 2 ∧ k.val ≠ 2 * j.val + 3)
    {t : ℝ} (ht : t ∈ elemCell y j) :
    (let p (j' : Fin (N + 1)) (s : Fin 4) : ℝ :=
      if y j'.castSucc ≤ t ∧ t ≤ y j'.succ then f (y j'.castSucc) (y j'.succ) s t else 0
    let par := k.val % 2
    if k.val / 2 = 0 then p 0 ⟨par, by omega⟩
    else if hR : k.val / 2 < N + 1 then
      if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨par, by omega⟩
      else p ⟨k.val / 2 - 1, by omega⟩ ⟨par + 2, by omega⟩
    else p (Fin.last N) ⟨par + 2, by omega⟩) = 0 := by
  dsimp only
  have hm := mem_elemCell_iff.mp ht
  by_cases h0 : k.val / 2 = 0
  · rw [ite_eq_left h0]
    exact hermitePiece_eq_zero_of_lt hy f hR 0 (by dsimp; omega) _ (by dsimp; omega) ht
  · rw [ite_eq_right h0]
    by_cases hR' : k.val / 2 < N + 1
    · rw [dite_eq_left hR']
      rcases lt_or_gt_of_ne (by omega : k.val / 2 ≠ j.val) with hlt | hgt
      · rw [ite_eq_left ((hy (Fin.lt_def.mpr (by dsimp; omega) :
            (⟨k.val / 2, by omega⟩ : Fin (N + 2)) < j.castSucc)).le.trans hm.1)]
        exact hermitePiece_eq_zero_of_lt hy f hR ⟨k.val / 2, hR'⟩ hlt _ (by dsimp; omega) ht
      · rw [ite_eq_right (not_le_of_gt (hm.2.trans_lt (hy (Fin.lt_def.mpr (by dsimp; omega) :
            j.succ < (⟨k.val / 2, by omega⟩ : Fin (N + 2))))))]
        exact hermitePiece_eq_zero_of_gt hy f hL ⟨k.val / 2 - 1, by omega⟩ (by dsimp; omega)
          _ (by dsimp; omega) ht
    · rw [dite_eq_right hR']
      exact hermitePiece_eq_zero_of_gt hy f hL (Fin.last N)
        (by simp only [Fin.val_last]; omega) _ (by dsimp; omega) ht

/-! ### 1. Local-to-Global Cubic Hermite DOF Indexing -/

section HermiteIndexing

variable {N : ℕ}

/-- Local-to-global cubic Hermite DOF map `(e, r) ↦ 2 * e + r`, sending `(0, 1, 2, 3)` on
element `e` to `(2*e, 2*e + 1, 2*e + 2, 2*e + 3)` (left value, left slope, right value, right
slope). -/
def hermiteLocalToGlobal (e : Fin (N + 1)) (r : Fin 4) : Fin (2 * N + 4) :=
  ⟨2 * e.val + r.val, by omega⟩

/-- Definitional expansion of `hermiteLocalToGlobal`. -/
theorem hermiteLocalToGlobal_def (e : Fin (N + 1)) (r : Fin 4) :
    hermiteLocalToGlobal e r = ⟨2 * e.val + r.val, by omega⟩ := rfl

@[simp, grind =]
theorem hermiteLocalToGlobal_val (e : Fin (N + 1)) (r : Fin 4) :
    (hermiteLocalToGlobal e r).val = 2 * e.val + r.val := rfl

/-- On each element `e`, `hermiteLocalToGlobal e : Fin 4 → Fin (2 * N + 4)` is injective. -/
theorem hermiteLocalToGlobal_injective (e : Fin (N + 1)) :
    Function.Injective (hermiteLocalToGlobal e) := fun _ _ h ↦
  Fin.ext (by have hv := congrArg Fin.val h; simp only [hermiteLocalToGlobal_val] at hv; omega)

/-- Value DOF sharing at an interior vertex: right-endpoint value of element `e` equals
left-endpoint value of element `e + 1`. -/
theorem hermiteLocalToGlobal_two_eq_succ_zero (e : Fin N) :
    hermiteLocalToGlobal e.castSucc 2 = hermiteLocalToGlobal e.succ 0 :=
  Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_castSucc, Fin.val_succ]; omega)

/-- Slope DOF sharing at an interior vertex: right-endpoint slope of element `e` equals
left-endpoint slope of element `e + 1`. -/
theorem hermiteLocalToGlobal_three_eq_succ_one (e : Fin N) :
    hermiteLocalToGlobal e.castSucc 3 = hermiteLocalToGlobal e.succ 1 :=
  Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_castSucc, Fin.val_succ]; omega)

end HermiteIndexing

/-! ### 2. Global `C¹` Cubic Hermite Basis, Space, and `H²` Sobolev Conformity -/

section GlobalHermite

variable {N : ℕ} {a b : ℝ} {y : Fin (N + 2) → ℝ}

/-- Global `C¹` cubic Hermite basis function associated with DOF `k : Fin (2 * N + 4)` (even
`k = 2 * i` for nodal value at `y i`, odd `k = 2 * i + 1` for nodal derivative at `y i`),
vanishing outside `[y 0, y (Fin.last (N + 1))]`. -/
def globalCubicHermiteBasis (y : Fin (N + 2) → ℝ) (k : Fin (2 * N + 4)) (t : ℝ) : ℝ :=
  let p (j : Fin (N + 1)) (r : Fin 4) : ℝ :=
    if y j.castSucc ≤ t ∧ t ≤ y j.succ then
      cubicHermiteShape (y j.castSucc) (y j.succ) r t else 0
  let par := k.val % 2
  if k.val / 2 = 0 then p 0 ⟨par, by omega⟩
  else if hR : k.val / 2 < N + 1 then
    if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨par, by omega⟩
    else p ⟨k.val / 2 - 1, by omega⟩ ⟨par + 2, by omega⟩
  else p (Fin.last N) ⟨par + 2, by omega⟩

/-- Definitional formula for `globalCubicHermiteBasis`. -/
theorem globalCubicHermiteBasis_def (y : Fin (N + 2) → ℝ) (k : Fin (2 * N + 4)) (t : ℝ) :
    globalCubicHermiteBasis y k t =
      let p (j : Fin (N + 1)) (r : Fin 4) : ℝ :=
        if y j.castSucc ≤ t ∧ t ≤ y j.succ then
          cubicHermiteShape (y j.castSucc) (y j.succ) r t else 0
      let par := k.val % 2
      if k.val / 2 = 0 then p 0 ⟨par, by omega⟩
      else if hR : k.val / 2 < N + 1 then
        if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨par, by omega⟩
        else p ⟨k.val / 2 - 1, by omega⟩ ⟨par + 2, by omega⟩
      else p (Fin.last N) ⟨par + 2, by omega⟩ := rfl

/-- Explicit global derivative function matching `globalCubicHermiteBasis` at every point of
`[y 0, y (Fin.last (N + 1))]` (including boundary one-sided derivatives). -/
def globalCubicHermiteBasisDeriv (y : Fin (N + 2) → ℝ) (k : Fin (2 * N + 4)) (t : ℝ) : ℝ :=
  let p (j : Fin (N + 1)) (r : Fin 4) : ℝ :=
    if y j.castSucc ≤ t ∧ t ≤ y j.succ then
      cubicHermiteShapeDeriv (y j.castSucc) (y j.succ) r t else 0
  let par := k.val % 2
  if k.val / 2 = 0 then p 0 ⟨par, by omega⟩
  else if hR : k.val / 2 < N + 1 then
    if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨par, by omega⟩
    else p ⟨k.val / 2 - 1, by omega⟩ ⟨par + 2, by omega⟩
  else p (Fin.last N) ⟨par + 2, by omega⟩

/-- Definitional formula for `globalCubicHermiteBasisDeriv`. -/
theorem globalCubicHermiteBasisDeriv_def (y : Fin (N + 2) → ℝ) (k : Fin (2 * N + 4)) (t : ℝ) :
    globalCubicHermiteBasisDeriv y k t =
      let p (j : Fin (N + 1)) (r : Fin 4) : ℝ :=
        if y j.castSucc ≤ t ∧ t ≤ y j.succ then
          cubicHermiteShapeDeriv (y j.castSucc) (y j.succ) r t else 0
      let par := k.val % 2
      if k.val / 2 = 0 then p 0 ⟨par, by omega⟩
      else if hR : k.val / 2 < N + 1 then
        if y ⟨k.val / 2, by omega⟩ ≤ t then p ⟨k.val / 2, hR⟩ ⟨par, by omega⟩
        else p ⟨k.val / 2 - 1, by omega⟩ ⟨par + 2, by omega⟩
      else p (Fin.last N) ⟨par + 2, by omega⟩ := rfl

/-- `globalCubicHermiteBasis` vanishes outside `[y 0, y (Fin.last (N + 1))]`. -/
theorem globalCubicHermiteBasis_eq_zero_of_notMem (hy : Monotone y) (k : Fin (2 * N + 4))
    {t : ℝ} (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) :
    globalCubicHermiteBasis y k t = 0 := by
  rw [globalCubicHermiteBasis_def]; dsimp only
  split_ifs <;> first | rfl | exact absurd (elemCell_subset_Icc hy _ (mem_elemCell_iff.mpr ‹_›)) ht

/-- `globalCubicHermiteBasisDeriv` vanishes outside `[y 0, y (Fin.last (N + 1))]`. -/
theorem globalCubicHermiteBasisDeriv_eq_zero_of_notMem (hy : Monotone y) (k : Fin (2 * N + 4))
    {t : ℝ} (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) :
    globalCubicHermiteBasisDeriv y k t = 0 := by
  rw [globalCubicHermiteBasisDeriv_def]; dsimp only
  split_ifs <;> first | rfl | exact absurd (elemCell_subset_Icc hy _ (mem_elemCell_iff.mpr ‹_›)) ht

/-- Exact restriction of `globalCubicHermiteBasis y (hermiteLocalToGlobal j r)` to `elemCell y j`.
-/
theorem globalCubicHermiteBasis_eq_cubicHermiteShape (hy : StrictMono y) (j : Fin (N + 1))
    (r : Fin 4) {t : ℝ} (ht : t ∈ elemCell y j) :
    globalCubicHermiteBasis y (hermiteLocalToGlobal j r) t =
      cubicHermiteShape (y j.castSucc) (y j.succ) r t := by
  rw [globalCubicHermiteBasis_def]; dsimp only
  exact piecewise_eq_on_elemCell hy cubicHermiteShape
    (fun a b c d hab _ ↦
      (cubicHermiteShape_two_right hab).trans (cubicHermiteShape_zero_left c d).symm)
    (fun a b c d _ _ ↦
      (cubicHermiteShape_three_right a b).trans (cubicHermiteShape_one_left c d).symm)
    j r (hermiteLocalToGlobal_val j r) ht

/-- Exact restriction of `globalCubicHermiteBasisDeriv y (hermiteLocalToGlobal j r)` to
`elemCell y j`. -/
theorem globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv (hy : StrictMono y)
    (j : Fin (N + 1)) (r : Fin 4) {t : ℝ} (ht : t ∈ elemCell y j) :
    globalCubicHermiteBasisDeriv y (hermiteLocalToGlobal j r) t =
      cubicHermiteShapeDeriv (y j.castSucc) (y j.succ) r t := by
  rw [globalCubicHermiteBasisDeriv_def]; dsimp only
  exact piecewise_eq_on_elemCell hy cubicHermiteShapeDeriv
    (fun a b c d _ _ ↦ (cubicHermiteShapeDeriv_two_right a b).trans
      (cubicHermiteShapeDeriv_zero_left c d).symm)
    (fun a b c d hab hcd ↦ (cubicHermiteShapeDeriv_three_right hab).trans
      (cubicHermiteShapeDeriv_one_left hcd).symm)
    j r (hermiteLocalToGlobal_val j r) ht

/-- On `elemCell y j`, `globalCubicHermiteBasis y k` vanishes if `k` is not
`hermiteLocalToGlobal j r`. -/
theorem globalCubicHermiteBasis_eq_zero_of_ne_nodes (hy : StrictMono y) {k : Fin (2 * N + 4)}
    {j : Fin (N + 1)} (hk : ∀ r : Fin 4, hermiteLocalToGlobal j r ≠ k) {t : ℝ}
    (ht : t ∈ elemCell y j) : globalCubicHermiteBasis y k t = 0 := by
  rw [globalCubicHermiteBasis_def]
  refine piecewise_eq_zero_of_ne_nodes hy cubicHermiteShape
    (fun a b r hr ↦ by rcases hr with hr | hr <;> [
      exact (Fin.ext hr : r = 2) ▸ cubicHermiteShape_two_left a b;
      exact (Fin.ext hr : r = 3) ▸ cubicHermiteShape_three_left a b])
    (fun a b r hab hr ↦ by rcases hr with hr | hr <;> [
      exact (Fin.ext hr : r = 0) ▸ cubicHermiteShape_zero_right hab;
      exact (Fin.ext hr : r = 1) ▸ cubicHermiteShape_one_right a b])
    ⟨fun h ↦ hk 0 (Fin.ext (by simp [h])), fun h ↦ hk 1 (Fin.ext (by simp [h])),
      fun h ↦ hk 2 (Fin.ext (by simp [h])), fun h ↦ hk 3 (Fin.ext (by simp [h]))⟩ ht

/-- On `elemCell y j`, `globalCubicHermiteBasisDeriv y k` vanishes if `k` is not
`hermiteLocalToGlobal j r`. -/
theorem globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes (hy : StrictMono y)
    {k : Fin (2 * N + 4)} {j : Fin (N + 1)} (hk : ∀ r : Fin 4, hermiteLocalToGlobal j r ≠ k)
    {t : ℝ} (ht : t ∈ elemCell y j) : globalCubicHermiteBasisDeriv y k t = 0 := by
  rw [globalCubicHermiteBasisDeriv_def]
  refine piecewise_eq_zero_of_ne_nodes hy cubicHermiteShapeDeriv
    (fun a b r hr ↦ by rcases hr with hr | hr <;> [
      exact (Fin.ext hr : r = 2) ▸ cubicHermiteShapeDeriv_two_left a b;
      exact (Fin.ext hr : r = 3) ▸ cubicHermiteShapeDeriv_three_left a b])
    (fun a b r hab hr ↦ by rcases hr with hr | hr <;> [
      exact (Fin.ext hr : r = 0) ▸ cubicHermiteShapeDeriv_zero_right a b;
      exact (Fin.ext hr : r = 1) ▸ cubicHermiteShapeDeriv_one_right a b])
    ⟨fun h ↦ hk 0 (Fin.ext (by simp [h])), fun h ↦ hk 1 (Fin.ext (by simp [h])),
      fun h ↦ hk 2 (Fin.ext (by simp [h])), fun h ↦ hk 3 (Fin.ext (by simp [h]))⟩ ht

private lemma exists_cell_for_knot {N : ℕ} (y : Fin (N + 2) → ℝ) (hy : StrictMono y)
    (i : Fin (N + 2)) :
    ∃ j : Fin (N + 1), y i ∈ elemCell y j ∧
      ((j.val = i.val ∧ y j.castSucc = y i) ∨ (j.val + 1 = i.val ∧ y j.succ = y i)) := by
  by_cases hil : i.val < N + 1
  · let j : Fin (N + 1) := ⟨i.val, hil⟩
    have hjc : j.castSucc = i := Fin.ext (by simp [j])
    have hlt := hy (Fin.castSucc_lt_succ (i := j))
    exact ⟨j, mem_elemCell_iff.mpr ⟨hjc ▸ le_rfl, (hjc ▸ hlt).le⟩, Or.inl ⟨rfl, congrArg y hjc⟩⟩
  · have hi : i.val = N + 1 := by omega
    have hjs : (Fin.last N).succ = i := Fin.ext (by simp [Fin.val_last, hi])
    have hlt := hy (Fin.castSucc_lt_succ (i := Fin.last N))
    exact ⟨Fin.last N, mem_elemCell_iff.mpr ⟨(hjs ▸ hlt).le, hjs ▸ le_rfl⟩,
      Or.inr ⟨by simp [Fin.val_last, hi], congrArg y hjs⟩⟩

/-- Value Kronecker delta of `globalCubicHermiteBasis` at every mesh vertex `y i`. -/
theorem globalCubicHermiteBasis_knot (hy : StrictMono y) (k : Fin (2 * N + 4))
    (i : Fin (N + 2)) :
    globalCubicHermiteBasis y k (y i) = if k.val = 2 * i.val then 1 else 0 := by
  obtain ⟨j, hj, ⟨hji, hye⟩ | ⟨hji, hye⟩⟩ := exists_cell_for_knot y hy i
  · by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
    · obtain ⟨r, rfl⟩ := hk
      rw [globalCubicHermiteBasis_eq_cubicHermiteShape hy j r hj, ← hye, cubicHermiteShape_left]
      fin_cases r
      · simp only [Fin.isValue, hermiteLocalToGlobal_val, add_zero]
        exact (ite_eq_left (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
    · push Not at hk
      rw [globalCubicHermiteBasis_eq_zero_of_ne_nodes hy hk hj, ite_eq_right]
      intro hkv; exact hk 0 (Fin.ext (by simp only [hermiteLocalToGlobal_val]; omega))
  · by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
    · obtain ⟨r, rfl⟩ := hk
      rw [globalCubicHermiteBasis_eq_cubicHermiteShape hy j r hj, ← hye,
        cubicHermiteShape_right (hy j.castSucc_lt_succ).ne]
      fin_cases r
      · simp only [Fin.isValue, hermiteLocalToGlobal_val, add_zero]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_left (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
    · push Not at hk
      rw [globalCubicHermiteBasis_eq_zero_of_ne_nodes hy hk hj, ite_eq_right]
      intro hkv; exact hk 2 (Fin.ext (by simp only [hermiteLocalToGlobal_val]; omega))

/-- Derivative Kronecker delta of `globalCubicHermiteBasisDeriv` at every mesh vertex `y i`. -/
theorem globalCubicHermiteBasisDeriv_knot (hy : StrictMono y) (k : Fin (2 * N + 4))
    (i : Fin (N + 2)) :
    globalCubicHermiteBasisDeriv y k (y i) = if k.val = 2 * i.val + 1 then 1 else 0 := by
  obtain ⟨j, hj, ⟨hji, hye⟩ | ⟨hji, hye⟩⟩ := exists_cell_for_knot y hy i
  · have hlt := (hy j.castSucc_lt_succ).ne
    by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
    · obtain ⟨r, rfl⟩ := hk
      rw [globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy j r hj, ← hye,
        cubicHermiteShapeDeriv_left hlt]
      fin_cases r
      · simp only [Fin.isValue, hermiteLocalToGlobal_val, add_zero]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_left (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
    · push Not at hk
      rw [globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy hk hj, ite_eq_right]
      intro hkv; exact hk 1 (Fin.ext (by simp only [hermiteLocalToGlobal_val]; omega))
  · have hlt := (hy j.castSucc_lt_succ).ne
    by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
    · obtain ⟨r, rfl⟩ := hk
      rw [globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy j r hj, ← hye,
        cubicHermiteShapeDeriv_right hlt]
      fin_cases r
      · simp only [Fin.isValue, hermiteLocalToGlobal_val, add_zero]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_right (by omega)).symm
      · simp only [Fin.isValue, hermiteLocalToGlobal_val]
        exact (ite_eq_left (by omega)).symm
    · push Not at hk
      rw [globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy hk hj, ite_eq_right]
      intro hkv; exact hk 3 (Fin.ext (by simp only [hermiteLocalToGlobal_val]; omega))

/-- Partition of unity for the value cubic Hermite basis functions on `[a, b]`. -/
theorem sum_even_globalCubicHermiteBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ i : Fin (N + 2), globalCubicHermiteBasis y ⟨2 * i.val, by omega⟩ t = 1 := by
  rw [← iUnion_elemCell hy.isIntervalSubdivision, mem_iUnion] at ht
  obtain ⟨j, hj⟩ := ht
  have hsub : ({j.castSucc, j.succ} : Finset (Fin (N + 2))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne,
      show (⟨2 * j.castSucc.val, by omega⟩ : Fin (2 * N + 4)) = hermiteLocalToGlobal j 0 from
        Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_castSucc]; omega),
      show (⟨2 * j.succ.val, by omega⟩ : Fin (2 * N + 4)) = hermiteLocalToGlobal j 2 from
        Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_succ]; omega),
      globalCubicHermiteBasis_eq_cubicHermiteShape hy.strictMono j 0 hj,
      globalCubicHermiteBasis_eq_cubicHermiteShape hy.strictMono j 2 hj,
      cubicHermiteShape_zero_add_two]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    refine globalCubicHermiteBasis_eq_zero_of_ne_nodes hy.strictMono (fun r h ↦ ?_) hj
    have hv := congrArg Fin.val h
    simp only [hermiteLocalToGlobal_val] at hv
    fin_cases r <;> dsimp at hv
    · exact hi.1 (Fin.ext (by rw [Fin.val_castSucc]; omega))
    · omega
    · exact hi.2 (Fin.ext (by rw [Fin.val_succ]; omega))
    · omega

/-- Derivatives of the value cubic Hermite basis functions sum to `0` on `[a, b]`. -/
theorem sum_even_globalCubicHermiteBasisDeriv (hy : Order.IsStrictIntervalSubdivision y a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∑ i : Fin (N + 2), globalCubicHermiteBasisDeriv y ⟨2 * i.val, by omega⟩ t = 0 := by
  rw [← iUnion_elemCell hy.isIntervalSubdivision, mem_iUnion] at ht
  obtain ⟨j, hj⟩ := ht
  have hsub : ({j.castSucc, j.succ} : Finset (Fin (N + 2))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair Fin.castSucc_lt_succ.ne,
      show (⟨2 * j.castSucc.val, by omega⟩ : Fin (2 * N + 4)) = hermiteLocalToGlobal j 0 from
        Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_castSucc]; omega),
      show (⟨2 * j.succ.val, by omega⟩ : Fin (2 * N + 4)) = hermiteLocalToGlobal j 2 from
        Fin.ext (by simp only [hermiteLocalToGlobal_val, Fin.val_succ]; omega),
      globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy.strictMono j 0 hj,
      globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy.strictMono j 2 hj,
      cubicHermiteShapeDeriv_zero_add_two]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    refine globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy.strictMono (fun r h ↦ ?_) hj
    have hv := congrArg Fin.val h
    simp only [hermiteLocalToGlobal_val] at hv
    fin_cases r <;> dsimp at hv
    · exact hi.1 (Fin.ext (by rw [Fin.val_castSucc]; omega))
    · omega
    · exact hi.2 (Fin.ext (by rw [Fin.val_succ]; omega))
    · omega

/-- Continuity of `globalCubicHermiteBasis y k` on `[a, b]`. -/
theorem continuousOn_globalCubicHermiteBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (k : Fin (2 * N + 4)) : ContinuousOn (globalCubicHermiteBasis y k) (Icc a b) := by
  rw [← iUnion_elemCell hy.isIntervalSubdivision]
  refine continuousOn_iUnion_fin_of_isClosed (fun j ↦ by rw [elemCell_def]; exact isClosed_Icc)
    fun j ↦ ?_
  by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
  · obtain ⟨r, rfl⟩ := hk
    exact (continuous_cubicHermiteShape (y j.castSucc) (y j.succ) r).continuousOn.congr
      fun _ ht ↦ globalCubicHermiteBasis_eq_cubicHermiteShape hy.strictMono j r ht
  · push Not at hk
    exact continuousOn_const.congr fun _ ht ↦
      globalCubicHermiteBasis_eq_zero_of_ne_nodes hy.strictMono hk ht

/-- Continuity of `globalCubicHermiteBasisDeriv y k` on `[a, b]`. -/
theorem continuousOn_globalCubicHermiteBasisDeriv (hy : Order.IsStrictIntervalSubdivision y a b)
    (k : Fin (2 * N + 4)) : ContinuousOn (globalCubicHermiteBasisDeriv y k) (Icc a b) := by
  rw [← iUnion_elemCell hy.isIntervalSubdivision]
  refine continuousOn_iUnion_fin_of_isClosed (fun j ↦ by rw [elemCell_def]; exact isClosed_Icc)
    fun j ↦ ?_
  by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
  · obtain ⟨r, rfl⟩ := hk
    exact (continuous_cubicHermiteShapeDeriv (y j.castSucc) (y j.succ) r).continuousOn.congr
      fun _ ht ↦ globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy.strictMono j r ht
  · push Not at hk
    exact continuousOn_const.congr fun _ ht ↦
      globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy.strictMono hk ht

/-- Global continuity on `ℝ` of `globalCubicHermiteBasis y k` when `k` is not an endpoint value
DOF (`k.val ≠ 0 ∧ k.val ≠ 2 * N + 2`). -/
theorem continuous_globalCubicHermiteBasis_of_ne (hy : Order.IsStrictIntervalSubdivision y a b)
    {k : Fin (2 * N + 4)} (hk0 : k.val ≠ 0) (hkl : k.val ≠ 2 * N + 2) :
    Continuous (globalCubicHermiteBasis y k) := by
  refine continuous_of_continuousOn_Icc_zero_outside (continuousOn_globalCubicHermiteBasis hy k)
    (fun t ht ↦ globalCubicHermiteBasis_eq_zero_of_notMem hy.strictMono.monotone k
      (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last])) ?_ ?_
  · rw [← hy.isIntervalSubdivision.apply_zero, globalCubicHermiteBasis_knot hy.strictMono k 0]
    exact ite_eq_right fun h ↦ hk0 (by simpa using h)
  · rw [← hy.isIntervalSubdivision.apply_last,
      globalCubicHermiteBasis_knot hy.strictMono k (Fin.last (N + 1))]
    exact ite_eq_right fun h ↦ hkl (by simp only [Fin.val_last] at h; omega)

/-- Global continuity on `ℝ` of `globalCubicHermiteBasisDeriv y k` when `k` is not an endpoint
slope DOF (`k.val ≠ 1 ∧ k.val ≠ 2 * N + 3`). -/
theorem continuous_globalCubicHermiteBasisDeriv_of_ne
    (hy : Order.IsStrictIntervalSubdivision y a b)
    {k : Fin (2 * N + 4)} (hk1 : k.val ≠ 1) (hkl : k.val ≠ 2 * N + 3) :
    Continuous (globalCubicHermiteBasisDeriv y k) := by
  refine continuous_of_continuousOn_Icc_zero_outside
    (continuousOn_globalCubicHermiteBasisDeriv hy k)
    (fun t ht ↦ globalCubicHermiteBasisDeriv_eq_zero_of_notMem hy.strictMono.monotone k
      (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last])) ?_ ?_
  · rw [← hy.isIntervalSubdivision.apply_zero, globalCubicHermiteBasisDeriv_knot hy.strictMono k 0]
    exact ite_eq_right fun h ↦ hk1 (by simpa using h)
  · rw [← hy.isIntervalSubdivision.apply_last,
      globalCubicHermiteBasisDeriv_knot hy.strictMono k (Fin.last (N + 1))]
    exact ite_eq_right fun h ↦ hkl (by rw [Fin.val_last] at h; omega)

private lemma hasDerivAt_on_elemCell_local (hy : StrictMono y) (k : Fin (2 * N + 4))
    (j : Fin (N + 1)) (t : ℝ) (ht : t ∈ elemCell y j) :
    ∃ g : ℝ → ℝ, (∀ s ∈ elemCell y j, globalCubicHermiteBasis y k s = g s) ∧
      HasDerivAt g (globalCubicHermiteBasisDeriv y k t) t := by
  by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
  · obtain ⟨r, rfl⟩ := hk
    refine ⟨cubicHermiteShape (y j.castSucc) (y j.succ) r,
      fun _ hs ↦ globalCubicHermiteBasis_eq_cubicHermiteShape hy j r hs, ?_⟩
    rw [globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy j r ht]
    exact hasDerivAt_cubicHermiteShape (y j.castSucc) (y j.succ) r t
  · push Not at hk
    refine ⟨fun _ ↦ 0, fun _ hs ↦ globalCubicHermiteBasis_eq_zero_of_ne_nodes hy hk hs, ?_⟩
    rw [globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy hk ht]
    exact hasDerivAt_const t 0

/-- Full interior `C¹` differentiability: `globalCubicHermiteBasis y k` has `HasDerivAt` equal to
`globalCubicHermiteBasisDeriv y k t` at EVERY point of `Ioo (y 0) (y (Fin.last (N + 1)))`,
including all interior mesh vertices! -/
theorem hasDerivAt_globalCubicHermiteBasis_of_mem_Ioo (hy : StrictMono y) (k : Fin (2 * N + 4))
    {t : ℝ} (ht : t ∈ Ioo (y 0) (y (Fin.last (N + 1)))) :
    HasDerivAt (globalCubicHermiteBasis y k) (globalCubicHermiteBasisDeriv y k t) t := by
  by_cases hknot : ∃ m : Fin (N + 2), t = y m
  · obtain ⟨m, rfl⟩ := hknot
    have hm0 : 0 < m.val := by
      by_contra h0
      have hm' : m = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [hm'] at ht; exact lt_irrefl _ ht.1
    have hml : m.val < N + 1 := by
      by_contra hl
      have hm' : m = Fin.last (N + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hm'] at ht; exact lt_irrefl _ ht.2
    let jL : Fin (N + 1) := ⟨m.val - 1, by omega⟩
    let jR : Fin (N + 1) := ⟨m.val, hml⟩
    have hjL_succ : jL.succ = m := Fin.ext (by simp only [Fin.val_succ, jL]; omega)
    have hjR_cast : jR.castSucc = m := Fin.ext (by simp [jR])
    have hmL : y m ∈ elemCell y jL :=
      mem_elemCell_iff.mpr ⟨(hy jL.castSucc_lt_succ).le.trans (hjL_succ ▸ le_rfl),
        hjL_succ ▸ le_rfl⟩
    have hmR : y m ∈ elemCell y jR :=
      mem_elemCell_iff.mpr ⟨by rw [hjR_cast],
        by rw [← hjR_cast]; exact (hy jR.castSucc_lt_succ).le⟩
    obtain ⟨gL, hgL_eq, hgL_d⟩ := hasDerivAt_on_elemCell_local hy k jL (y m) hmL
    obtain ⟨gR, hgR_eq, hgR_d⟩ := hasDerivAt_on_elemCell_local hy k jR (y m) hmR
    have hIic : HasDerivWithinAt (globalCubicHermiteBasis y k)
        (globalCubicHermiteBasisDeriv y k (y m)) (Iic (y m)) (y m) := by
      refine hgL_d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
      have hmem : Ioc (y jL.castSucc) (y m) ∈ 𝓝[Iic (y m)] (y m) := by
        rw [← Set.Ioi_inter_Iic, Set.inter_comm]
        exact inter_mem_nhdsWithin (Iic (y m)) (Ioi_mem_nhds (hjL_succ ▸ hy jL.castSucc_lt_succ))
      exact Filter.eventuallyEq_of_mem hmem fun s hs ↦
        hgL_eq s (mem_elemCell_iff.mpr ⟨hs.1.le, hjL_succ ▸ hs.2⟩)
    have hIci : HasDerivWithinAt (globalCubicHermiteBasis y k)
        (globalCubicHermiteBasisDeriv y k (y m)) (Ici (y m)) (y m) := by
      refine hgR_d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      have hmem : Ico (y m) (y jR.succ) ∈ 𝓝[Ici (y m)] (y m) := by
        rw [← Set.Ici_inter_Iio]
        exact inter_mem_nhdsWithin (Ici (y m)) (Iio_mem_nhds (hjR_cast ▸ hy jR.castSucc_lt_succ))
      exact Filter.eventuallyEq_of_mem hmem fun s hs ↦
        hgR_eq s (mem_elemCell_iff.mpr ⟨hjR_cast ▸ hs.1, hs.2.le⟩)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hIic.union hIci
  · push Not at hknot
    have htIcc : t ∈ Icc (y 0) (y (Fin.last (N + 1))) := Ioo_subset_Icc_self ht
    have hsub := Order.isIntervalSubdivision_iff.mpr ⟨hy.monotone, rfl, rfl⟩
    rw [← iUnion_elemCell hsub, mem_iUnion] at htIcc
    obtain ⟨j, hj⟩ := htIcc
    have htIoo : t ∈ Ioo (y j.castSucc) (y j.succ) := by
      rw [mem_elemCell_iff] at hj
      exact ⟨lt_of_le_of_ne hj.1 (hknot j.castSucc).symm, lt_of_le_of_ne hj.2 (hknot j.succ)⟩
    obtain ⟨g, hg_eq, hg_d⟩ := hasDerivAt_on_elemCell_local hy k j t hj
    exact hg_d.congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds htIoo) fun s hs ↦
        hg_eq s (mem_elemCell_iff.mpr (Ioo_subset_Icc_self hs))

/-- On `(y 0, y (Fin.last (N + 1)))`, `deriv (globalCubicHermiteBasis y k)` equals
`globalCubicHermiteBasisDeriv y k`. -/
theorem deriv_globalCubicHermiteBasis_of_mem_Ioo (hy : StrictMono y) (k : Fin (2 * N + 4))
    {t : ℝ} (ht : t ∈ Ioo (y 0) (y (Fin.last (N + 1)))) :
    deriv (globalCubicHermiteBasis y k) t = globalCubicHermiteBasisDeriv y k t :=
  (hasDerivAt_globalCubicHermiteBasis_of_mem_Ioo hy k ht).deriv

/-- Differentiability within `[a, b]` of `globalCubicHermiteBasis y k` at every point of
[a, b], including both endpoints. -/
theorem hasDerivWithinAt_globalCubicHermiteBasis_Icc
    (hy : Order.IsStrictIntervalSubdivision y a b) (k : Fin (2 * N + 4)) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivWithinAt (globalCubicHermiteBasis y k) (globalCubicHermiteBasisDeriv y k t)
      (Icc a b) t := by
  have h0 : y 0 = a := hy.isIntervalSubdivision.apply_zero
  have hl : y (Fin.last (N + 1)) = b := hy.isIntervalSubdivision.apply_last
  rcases eq_or_lt_of_le ht.1 with hta_eq | hta
  · have ha_mem : a ∈ elemCell y 0 :=
      mem_elemCell_iff.mpr ⟨Fin.castSucc_zero (n := N + 1) ▸ h0.le,
        (h0 ▸ hy.apply_castSucc_lt_succ 0).le⟩
    obtain ⟨g, hg_eq, hg_d⟩ := hasDerivAt_on_elemCell_local hy.strictMono k 0 a ha_mem
    rw [← hta_eq]
    refine hg_d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (hta_eq ▸ ht)
    have hnb : elemCell y 0 ∈ 𝓝[Icc a b] a := by
      rw [elemCell_def, Fin.castSucc_zero, h0]
      exact mem_nhdsWithin.mpr ⟨Iio (y (0 : Fin (N + 1)).succ), isOpen_Iio,
        h0 ▸ hy.apply_castSucc_lt_succ 0, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    exact Filter.eventuallyEq_of_mem hnb hg_eq
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hb_mem : b ∈ elemCell y (Fin.last N) := mem_elemCell_iff.mpr
        ⟨(hl ▸ hy.apply_castSucc_lt_succ (Fin.last N)).le,
          (Fin.succ_last N).symm ▸ hl.ge⟩
      obtain ⟨g, hg_eq, hg_d⟩ := hasDerivAt_on_elemCell_local hy.strictMono k (Fin.last N) b hb_mem
      rw [htb_eq]
      refine hg_d.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (htb_eq ▸ ht)
      have hnb : elemCell y (Fin.last N) ∈ 𝓝[Icc a b] b := by
        rw [elemCell_def, Fin.succ_last, hl]
        exact mem_nhdsWithin.mpr ⟨Ioi (y (Fin.last N).castSucc), isOpen_Ioi,
          hl ▸ hy.apply_castSucc_lt_succ (Fin.last N), fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
      exact Filter.eventuallyEq_of_mem hnb hg_eq
    · exact (hasDerivAt_globalCubicHermiteBasis_of_mem_Ioo hy.strictMono k
        ⟨h0.symm ▸ hta, hl.symm ▸ htb⟩).hasDerivWithinAt

/-- Everywhere on `[a, b]`, `derivWithin (globalCubicHermiteBasis y k) (Icc a b)` agrees with
`globalCubicHermiteBasisDeriv y k`. -/
theorem derivWithin_globalCubicHermiteBasis_Icc (hy : Order.IsStrictIntervalSubdivision y a b)
    (k : Fin (2 * N + 4)) {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (globalCubicHermiteBasis y k) (Icc a b) t =
      globalCubicHermiteBasisDeriv y k t :=
  (hasDerivWithinAt_globalCubicHermiteBasis_Icc hy k ht).derivWithin
    (uniqueDiffOn_Icc (hy.lt_of_pos (Nat.succ_pos N)) t ht)

/-- On each open cell `(y j.castSucc, y j.succ)`,
`globalCubicHermiteBasisDeriv y (hermiteLocalToGlobal j r)` has derivative
`cubicHermiteShapeSecondDeriv (y j.castSucc) (y j.succ) r`. -/
theorem hasDerivAt_globalCubicHermiteBasisDeriv_of_mem_Ioo (hy : StrictMono y)
    (j : Fin (N + 1)) (r : Fin 4) {t : ℝ} (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) :
    HasDerivAt (globalCubicHermiteBasisDeriv y (hermiteLocalToGlobal j r))
      (cubicHermiteShapeSecondDeriv (y j.castSucc) (y j.succ) r t) t :=
  (hasDerivAt_cubicHermiteShapeDeriv (y j.castSucc) (y j.succ) r t).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
      globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy j r
        (mem_elemCell_iff.mpr (Ioo_subset_Icc_self hs))

/-- On each open cell `(y j.castSucc, y j.succ)`, `deriv (deriv (globalCubicHermiteBasis y ...))`
equals `cubicHermiteShapeSecondDeriv (y j.castSucc) (y j.succ) r`. -/
theorem deriv_deriv_globalCubicHermiteBasis_of_mem_Ioo (hy : StrictMono y) (j : Fin (N + 1))
    (r : Fin 4) {t : ℝ} (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) :
    deriv (deriv (globalCubicHermiteBasis y (hermiteLocalToGlobal j r))) t =
      cubicHermiteShapeSecondDeriv (y j.castSucc) (y j.succ) r t := by
  have hsub : Ioo (y j.castSucc) (y j.succ) ⊆ Ioo (y 0) (y (Fin.last (N + 1))) :=
    Ioo_subset_Ioo (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))
  have hev : deriv (globalCubicHermiteBasis y (hermiteLocalToGlobal j r)) =ᶠ[𝓝 t]
      cubicHermiteShapeDeriv (y j.castSucc) (y j.succ) r :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
      rw [deriv_globalCubicHermiteBasis_of_mem_Ioo hy _ (hsub hs),
        globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy j r
          (mem_elemCell_iff.mpr (Ioo_subset_Icc_self hs))]
  rw [hev.deriv_eq, deriv_cubicHermiteShapeDeriv]

/-- On an open cell `(y j.castSucc, y j.succ)`, `deriv (deriv (globalCubicHermiteBasis y k))`
vanishes if `k` is not `hermiteLocalToGlobal j r`. -/
theorem deriv_deriv_globalCubicHermiteBasis_zero_of_mem_Ioo (hy : StrictMono y)
    {k : Fin (2 * N + 4)} {j : Fin (N + 1)} (hk : ∀ r : Fin 4, hermiteLocalToGlobal j r ≠ k)
    {t : ℝ} (ht : t ∈ Ioo (y j.castSucc) (y j.succ)) :
    deriv (deriv (globalCubicHermiteBasis y k)) t = 0 := by
  have hsub : Ioo (y j.castSucc) (y j.succ) ⊆ Ioo (y 0) (y (Fin.last (N + 1))) :=
    Ioo_subset_Ioo (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _))
  have hev : deriv (globalCubicHermiteBasis y k) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
      rw [deriv_globalCubicHermiteBasis_of_mem_Ioo hy k (hsub hs),
        globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy hk
          (mem_elemCell_iff.mpr (Ioo_subset_Icc_self hs))]
  rw [hev.deriv_eq, deriv_const]

/-- Global `C¹` conformity on the closed domain `[a, b]`. -/
theorem contDiffOn_globalCubicHermiteBasis_Icc (hy : Order.IsStrictIntervalSubdivision y a b)
    (k : Fin (2 * N + 4)) : ContDiffOn ℝ 1 (globalCubicHermiteBasis y k) (Icc a b) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (hy.lt_of_pos (Nat.succ_pos N)))]
  refine ⟨fun t ht ↦ (hasDerivWithinAt_globalCubicHermiteBasis_Icc hy k ht).differentiableWithinAt,
    (continuousOn_globalCubicHermiteBasisDeriv hy k).congr fun t ht ↦
      derivWithin_globalCubicHermiteBasis_Icc hy k ht⟩

/-- Global `C¹` conformity on the open domain `(a, b)`. -/
theorem contDiffOn_globalCubicHermiteBasis_Ioo (hy : Order.IsStrictIntervalSubdivision y a b)
    (k : Fin (2 * N + 4)) : ContDiffOn ℝ 1 (globalCubicHermiteBasis y k) (Ioo a b) :=
  (contDiffOn_globalCubicHermiteBasis_Icc hy k).mono Ioo_subset_Icc_self

/-! #### Expansions, `cubicHermiteSubmodule`, Basis, and `H²` Sobolev Conformity -/

/-- Complex expansion in the global `C¹` cubic Hermite basis:
`∑ k : Fin (2 * N + 4), u k * (globalCubicHermiteBasis y k t : ℂ)`. -/
def globalCubicHermiteExpansion (y : Fin (N + 2) → ℝ) (u : Fin (2 * N + 4) → ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin (2 * N + 4), u k * (globalCubicHermiteBasis y k t : ℂ)

/-- Definitional expansion of `globalCubicHermiteExpansion`. -/
theorem globalCubicHermiteExpansion_def (y : Fin (N + 2) → ℝ) (u : Fin (2 * N + 4) → ℂ)
    (t : ℝ) :
    globalCubicHermiteExpansion y u t =
      ∑ k : Fin (2 * N + 4), u k * (globalCubicHermiteBasis y k t : ℂ) := rfl

@[simp, grind =]
theorem globalCubicHermiteExpansion_apply (y : Fin (N + 2) → ℝ) (u : Fin (2 * N + 4) → ℂ)
    (t : ℝ) :
    globalCubicHermiteExpansion y u t =
      ∑ k : Fin (2 * N + 4), u k * (globalCubicHermiteBasis y k t : ℂ) := rfl

/-- Value recovery at mesh vertex `y i`: `globalCubicHermiteExpansion y u (y i) = u ⟨2 * i, _⟩`. -/
theorem globalCubicHermiteExpansion_knot (hy : StrictMono y) (u : Fin (2 * N + 4) → ℂ)
    (i : Fin (N + 2)) :
    globalCubicHermiteExpansion y u (y i) = u ⟨2 * i.val, by omega⟩ := by
  rw [globalCubicHermiteExpansion_apply, Finset.sum_eq_single ⟨2 * i.val, by omega⟩]
  · simp [globalCubicHermiteBasis_knot hy _ i]
  · intro k _ hne
    have hkv : k.val ≠ 2 * i.val := fun h ↦ hne (Fin.ext h)
    simp [globalCubicHermiteBasis_knot hy k i, hkv]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- Slope recovery at mesh vertex `y i`:
`derivWithin (globalCubicHermiteExpansion y u) (Icc a b) (y i) = u ⟨2 * i + 1, _⟩`. -/
theorem globalCubicHermiteExpansion_derivWithin_knot
    (hy : Order.IsStrictIntervalSubdivision y a b) (u : Fin (2 * N + 4) → ℂ)
    (i : Fin (N + 2)) :
    derivWithin (globalCubicHermiteExpansion y u) (Icc a b) (y i) =
      u ⟨2 * i.val + 1, by omega⟩ := by
  have hyi : y i ∈ Icc a b := by
    rw [← hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
    exact ⟨hy.strictMono.monotone (Fin.zero_le _), hy.strictMono.monotone (Fin.le_last _)⟩
  have hsum : HasDerivWithinAt (globalCubicHermiteExpansion y u)
      (∑ k : Fin (2 * N + 4), u k * (globalCubicHermiteBasisDeriv y k (y i) : ℂ))
      (Icc a b) (y i) := by
    have hterms : ∀ k : Fin (2 * N + 4),
        HasDerivWithinAt (fun t ↦ u k * (globalCubicHermiteBasis y k t : ℂ))
          (u k * (globalCubicHermiteBasisDeriv y k (y i) : ℂ)) (Icc a b) (y i) := fun k ↦ by
      have hreal := hasDerivWithinAt_globalCubicHermiteBasis_Icc hy k hyi
      have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt (y i) hreal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hcomp.const_mul (u k)
    exact (HasDerivWithinAt.sum fun k _ ↦ hterms k).congr
      (fun s _ ↦ by simp only [globalCubicHermiteExpansion_apply, Finset.sum_apply])
      (by simp only [globalCubicHermiteExpansion_apply, Finset.sum_apply])
  rw [hsum.derivWithin (uniqueDiffOn_Icc (hy.lt_of_pos (Nat.succ_pos N)) (y i) hyi),
    Finset.sum_eq_single ⟨2 * i.val + 1, by omega⟩]
  · simp [globalCubicHermiteBasisDeriv_knot hy.strictMono _ i]
  · intro k _ hne
    have hkv : k.val ≠ 2 * i.val + 1 := fun h ↦ hne (Fin.ext h)
    simp [globalCubicHermiteBasisDeriv_knot hy.strictMono k i, hkv]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- `globalCubicHermiteExpansion` vanishes outside `[y 0, y (Fin.last (N + 1))]`. -/
theorem globalCubicHermiteExpansion_eq_zero_of_notMem (hy : Monotone y)
    (u : Fin (2 * N + 4) → ℂ) {t : ℝ} (ht : t ∉ Icc (y 0) (y (Fin.last (N + 1)))) :
    globalCubicHermiteExpansion y u t = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by rw [globalCubicHermiteBasis_eq_zero_of_notMem hy k ht]; simp

/-- Restriction of `globalCubicHermiteExpansion y u` to `elemCell y j`. -/
theorem globalCubicHermiteExpansion_eq_on_elemCell (hy : StrictMono y)
    (u : Fin (2 * N + 4) → ℂ) (j : Fin (N + 1)) {t : ℝ} (ht : t ∈ elemCell y j) :
    globalCubicHermiteExpansion y u t =
      ∑ r : Fin 4, u (hermiteLocalToGlobal j r) *
        (cubicHermiteShape (y j.castSucc) (y j.succ) r t : ℂ) := by
  rw [globalCubicHermiteExpansion_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (hermiteLocalToGlobal j)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hermiteLocalToGlobal_injective j h)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [globalCubicHermiteBasis_eq_cubicHermiteShape hy j r ht]
  · intro k _ hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    rw [globalCubicHermiteBasis_eq_zero_of_ne_nodes hy hk ht]; simp

/-- `C¹` regularity of `globalCubicHermiteExpansion y u` on `[a, b]`. -/
theorem contDiffOn_globalCubicHermiteExpansion_Icc
    (hy : Order.IsStrictIntervalSubdivision y a b) (u : Fin (2 * N + 4) → ℂ) :
    ContDiffOn ℝ 1 (globalCubicHermiteExpansion y u) (Icc a b) := by
  rw [show globalCubicHermiteExpansion y u =
      fun t ↦ ∑ k : Fin (2 * N + 4), u k • (Complex.ofRealCLM (globalCubicHermiteBasis y k t)) from
    funext fun t ↦ by simp [globalCubicHermiteExpansion_apply]]
  exact ContDiffOn.sum fun k _ ↦ ContDiffOn.const_smul (u k)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_globalCubicHermiteBasis_Icc hy k))

/-- Continuity of `globalCubicHermiteExpansion y u` on `[a, b]`. -/
theorem continuousOn_globalCubicHermiteExpansion
    (hy : Order.IsStrictIntervalSubdivision y a b) (u : Fin (2 * N + 4) → ℂ) :
    ContinuousOn (globalCubicHermiteExpansion y u) (Icc a b) :=
  (contDiffOn_globalCubicHermiteExpansion_Icc hy u).continuousOn

/-- Complex conforming `C¹` cubic Hermite finite element space spanned by the global basis
functions. -/
def cubicHermiteSubmodule (y : Fin (N + 2) → ℝ) : Submodule ℂ (ℝ → ℂ) :=
  Submodule.span ℂ (range fun k : Fin (2 * N + 4) ↦ fun t : ℝ ↦ (globalCubicHermiteBasis y k t : ℂ))

/-- Definitional characterization of `cubicHermiteSubmodule`. -/
theorem cubicHermiteSubmodule_def (y : Fin (N + 2) → ℝ) :
    cubicHermiteSubmodule y = Submodule.span ℂ
      (range fun k : Fin (2 * N + 4) ↦ fun t : ℝ ↦ (globalCubicHermiteBasis y k t : ℂ)) := rfl

/-- Characterization of `cubicHermiteSubmodule y` by global Hermite expansions. -/
theorem mem_cubicHermiteSubmodule_iff_exists_expansion {v : ℝ → ℂ} :
    v ∈ cubicHermiteSubmodule y ↔
      ∃ u : Fin (2 * N + 4) → ℂ, v = globalCubicHermiteExpansion y u := by
  rw [cubicHermiteSubmodule_def, Submodule.mem_span_range_iff_exists_fun]
  constructor <;> rintro ⟨u, rfl⟩ <;> exact ⟨u, by ext t; simp [globalCubicHermiteExpansion_apply]⟩

private lemma exists_poly_cubicHermiteShape (a b : ℝ) (hab : a ≠ b) (r : Fin 4) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ 3 ∧
      ∀ t : ℝ, (cubicHermiteShape a b r t : ℂ) = q.eval (t : ℂ) := by
  let hC : ℂ := (b : ℂ) - (a : ℂ)
  have hba : hC ≠ 0 := by dsimp [hC]; exact_mod_cast sub_ne_zero.mpr hab.symm
  let ξp : Polynomial ℂ := C hC⁻¹ * (X - C (a : ℂ))
  have hξp_deg : ξp.natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
  have hξp_eval : ∀ t : ℝ, ξp.eval (t : ℂ) = (((t - a) / (b - a) : ℝ) : ℂ) := fun t ↦ by
    simp [ξp, hC, div_eq_inv_mul]
  have hdeg_pow : ∀ m : ℕ, (ξp ^ m).natDegree ≤ m := fun m ↦
    (Polynomial.natDegree_pow_le).trans (by nlinarith [hξp_deg])
  fin_cases r
  · refine ⟨1 - C 3 * ξp ^ 2 + C 2 * ξp ^ 3, ?_, fun t ↦ ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le _ _).trans (le_trans (hdeg_pow 2) (by omega)))))
        ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg_pow 3)))
    · simp [hξp_eval]
  · refine ⟨C ((b - a : ℝ) : ℂ) * (ξp - C 2 * ξp ^ 2 + ξp ^ 3), ?_, fun t ↦ ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (le_trans hξp_deg (by omega))
          ((Polynomial.natDegree_C_mul_le _ _).trans (le_trans (hdeg_pow 2) (by omega)))))
          (hdeg_pow 3)))
    · simp [hξp_eval]
  · refine ⟨C 3 * ξp ^ 2 - C 2 * ξp ^ 3, ?_, fun t ↦ ?_⟩
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (le_trans (hdeg_pow 2) (by omega)))
        ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg_pow 3)))
    · simp [hξp_eval]
  · refine ⟨C ((b - a : ℝ) : ℂ) * (-ξp ^ 2 + ξp ^ 3), ?_, fun t ↦ ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans
        (max_le (by rw [Polynomial.natDegree_neg]; exact le_trans (hdeg_pow 2) (by omega))
          (hdeg_pow 3)))
    · simp [hξp_eval]

/-- Exact piecewise-polynomial characterization of `cubicHermiteSubmodule y`: `v` belongs to
`cubicHermiteSubmodule y` iff `v` is `C¹` on `[a, b]`, vanishes outside `[a, b]`, and restricts on
every closed cell `elemCell y e` to a polynomial of degree `≤ 3`. -/
theorem mem_cubicHermiteSubmodule_iff_piecewise_poly
    (hy : Order.IsStrictIntervalSubdivision y a b) {v : ℝ → ℂ} :
    v ∈ cubicHermiteSubmodule y ↔
      ContDiffOn ℝ 1 v (Icc a b) ∧ (∀ t ∉ Icc a b, v t = 0) ∧
        ∀ e : Fin (N + 1), ∃ q : Polynomial ℂ, q.natDegree ≤ 3 ∧
          EqOn v (fun t ↦ q.eval (t : ℂ)) (elemCell y e) := by
  constructor
  · intro hv
    obtain ⟨u, rfl⟩ := mem_cubicHermiteSubmodule_iff_exists_expansion.mp hv
    refine ⟨contDiffOn_globalCubicHermiteExpansion_Icc hy u,
      fun t ht ↦ globalCubicHermiteExpansion_eq_zero_of_notMem hy.strictMono.monotone u
        (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last]),
      fun e ↦ ?_⟩
    have hlt := hy.apply_castSucc_lt_succ e
    choose qs hq_deg hq_eq using fun r : Fin 4 ↦
      exists_poly_cubicHermiteShape (y e.castSucc) (y e.succ) hlt.ne r
    refine ⟨∑ r : Fin 4, C (u (hermiteLocalToGlobal e r)) * qs r, ?_, fun t ht ↦ ?_⟩
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hq_deg r)
    · rw [globalCubicHermiteExpansion_eq_on_elemCell hy.strictMono u e ht]
      simp [hq_eq, Polynomial.eval_finsetSum]
  · rintro ⟨hcd, hout, hpoly⟩
    let u : Fin (2 * N + 4) → ℂ := fun k ↦
      if k.val % 2 = 0 then v (y ⟨k.val / 2, by omega⟩)
      else derivWithin v (Icc a b) (y ⟨k.val / 2, by omega⟩)
    refine mem_cubicHermiteSubmodule_iff_exists_expansion.mpr ⟨u, ?_⟩
    ext t
    by_cases ht : t ∈ Icc a b
    · have ht' := ht
      rw [← iUnion_elemCell hy.isIntervalSubdivision, mem_iUnion] at ht'
      obtain ⟨e, he⟩ := ht'
      obtain ⟨q, hdeg, hq⟩ := hpoly e
      have hlt := hy.apply_castSucc_lt_succ e
      have hdiff : DifferentiableOn ℝ v (Icc a b) :=
        ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc
          (hy.lt_of_pos (Nat.succ_pos N)))).mp hcd).1
      have hderiv_cell : ∀ s ∈ elemCell y e,
          derivWithin v (Icc a b) s = q.derivative.eval (s : ℂ) := fun s hs ↦ by
        have hsIcc : s ∈ Icc a b := by
          rw [← hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
          exact elemCell_subset_Icc hy.strictMono.monotone e hs
        have hdv : HasDerivWithinAt v (derivWithin v (Icc a b) s)
            (Icc (y e.castSucc) (y e.succ)) s :=
          (hdiff s hsIcc).hasDerivWithinAt.mono fun x hx ↦ by
            rw [← hy.isIntervalSubdivision.apply_zero, ← hy.isIntervalSubdivision.apply_last]
            exact elemCell_subset_Icc hy.strictMono.monotone e (mem_elemCell_iff.mpr hx)
        have hdq : HasDerivWithinAt v (q.derivative.eval (s : ℂ))
            (Icc (y e.castSucc) (y e.succ)) s := by
          have h1 : HasDerivAt (fun x : ℝ ↦ q.eval (x : ℂ)) (q.derivative.eval (s : ℂ)) s := by
            simpa only [Function.comp_def, Complex.ofRealCLM_apply,
              Complex.ofReal_one, one_smul] using
              (q.hasDerivAt (s : ℂ)).scomp s
                (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s))
          exact h1.hasDerivWithinAt.congr (fun x hx ↦ hq (mem_elemCell_iff.mpr hx)) (hq hs)
        exact (hdv.derivWithin (uniqueDiffOn_Icc hlt s (mem_elemCell_iff.mp hs))).symm.trans
          (hdq.derivWithin (uniqueDiffOn_Icc hlt s (mem_elemCell_iff.mp hs)))
      have hL_cell : y e.castSucc ∈ elemCell y e := mem_elemCell_iff.mpr ⟨le_rfl, hlt.le⟩
      have hR_cell : y e.succ ∈ elemCell y e := mem_elemCell_iff.mpr ⟨hlt.le, le_rfl⟩
      have hu_even (m : Fin (N + 2)) {k : Fin (2 * N + 4)} (hk : k.val = 2 * m.val) :
          u k = v (y m) := by
        dsimp only [u]
        rw [ite_eq_left (by omega)]
        exact congrArg v (congrArg y (Fin.ext (by dsimp; omega)))
      have hu_odd (m : Fin (N + 2)) {k : Fin (2 * N + 4)} (hk : k.val = 2 * m.val + 1) :
          u k = derivWithin v (Icc a b) (y m) := by
        dsimp only [u]
        rw [ite_eq_right (by omega)]
        exact congrArg (derivWithin v (Icc a b)) (congrArg y (Fin.ext (by dsimp; omega)))
      have hu0 : u (hermiteLocalToGlobal e 0) = q.eval (y e.castSucc : ℂ) := by
        rw [hu_even e.castSucc (by simp [hermiteLocalToGlobal_val]), hq hL_cell]
      have hu1 : u (hermiteLocalToGlobal e 1) = q.derivative.eval (y e.castSucc : ℂ) := by
        rw [hu_odd e.castSucc (by simp [hermiteLocalToGlobal_val]), hderiv_cell _ hL_cell]
      have hu2 : u (hermiteLocalToGlobal e 2) = q.eval (y e.succ : ℂ) := by
        rw [hu_even e.succ (by simp only [hermiteLocalToGlobal_val, Fin.val_succ]; omega),
          hq hR_cell]
      have hu3 : u (hermiteLocalToGlobal e 3) = q.derivative.eval (y e.succ : ℂ) := by
        rw [hu_odd e.succ (by simp only [hermiteLocalToGlobal_val, Fin.val_succ]; omega),
          hderiv_cell _ hR_cell]
      have hqt := hq he
      dsimp only at hqt
      rw [hqt, eval_complex_eq_cubicHermiteShape hlt.ne hdeg t,
        globalCubicHermiteExpansion_eq_on_elemCell hy.strictMono u e he, Fin.sum_univ_four,
        hu0, hu1, hu2, hu3]
    · rw [hout t ht, globalCubicHermiteExpansion_eq_zero_of_notMem hy.strictMono.monotone u
        (by rwa [hy.isIntervalSubdivision.apply_zero, hy.isIntervalSubdivision.apply_last])]

/-- Linear independence of the global cubic Hermite basis over `ℂ`. -/
theorem linearIndependent_globalCubicHermiteBasis_complex (hy : StrictMono y) :
    LinearIndependent ℂ
      (fun k : Fin (2 * N + 4) ↦ fun t : ℝ ↦ (globalCubicHermiteBasis y k t : ℂ)) := by
  have hyab : Order.IsStrictIntervalSubdivision y (y 0) (y (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hy, rfl, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hexp : globalCubicHermiteExpansion y c = 0 := by
    ext t; simpa [globalCubicHermiteExpansion_apply] using congr_fun hc t
  let i : Fin (N + 2) := ⟨k.val / 2, by omega⟩
  by_cases hpar : k.val % 2 = 0
  · have hk : k = ⟨2 * i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hk, ← globalCubicHermiteExpansion_knot hy c i, hexp]; simp
  · have hk : k = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hk, ← globalCubicHermiteExpansion_derivWithin_knot hyab c i, hexp]
    simp

/-- Canonical `ℂ`-basis of `cubicHermiteSubmodule y` indexed by `Fin (2 * N + 4)`. -/
def hermiteBasis (hy : StrictMono y) :
    Module.Basis (Fin (2 * N + 4)) ℂ (cubicHermiteSubmodule y) :=
  Module.Basis.mk
    (v := fun k ↦ ⟨fun t ↦ (globalCubicHermiteBasis y k t : ℂ), Submodule.subset_span ⟨k, rfl⟩⟩)
    (LinearIndependent.of_comp (Submodule.subtype _)
      (linearIndependent_globalCubicHermiteBasis_complex hy))
    (by
      rintro ⟨v, hv⟩ _
      obtain ⟨c, rfl⟩ := mem_cubicHermiteSubmodule_iff_exists_expansion.mp hv
      rw [show (⟨globalCubicHermiteExpansion y c, _⟩ : cubicHermiteSubmodule y) =
          ∑ k : Fin (2 * N + 4),
            c k • ⟨fun t ↦ (globalCubicHermiteBasis y k t : ℂ),
              Submodule.subset_span ⟨k, rfl⟩⟩ from
        Subtype.ext (by ext t; simp [globalCubicHermiteExpansion_apply])]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp, grind =]
theorem hermiteBasis_apply (hy : StrictMono y) (k : Fin (2 * N + 4)) (t : ℝ) :
    (hermiteBasis hy k : ℝ → ℂ) t = (globalCubicHermiteBasis y k t : ℂ) := by
  rw [hermiteBasis, Module.Basis.mk_apply]

/-- Dimension formula `dim_ℂ V_{3,h}^1 = 2 * N + 4` for the global `C¹` cubic Hermite space. -/
theorem finrank_cubicHermiteSubmodule (hy : StrictMono y) :
    Module.finrank ℂ (cubicHermiteSubmodule y) = 2 * N + 4 := by
  rw [Module.finrank_eq_card_basis (hermiteBasis hy), Fintype.card_fin]

/-- `H¹`-conformity of every global cubic Hermite basis function. -/
theorem isInH1Interval_globalCubicHermiteBasis (hy : Order.IsStrictIntervalSubdivision y a b)
    (k : Fin (2 * N + 4)) :
    TauCeti.IsInH1Interval a b (fun t ↦ (globalCubicHermiteBasis y k t : ℂ)) :=
  TauCeti.isInH1Interval_of_contDiffOn
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_globalCubicHermiteBasis_Icc hy k))

/-- `H¹`-conformity of `globalCubicHermiteBasisDeriv y k` for every `k` (yielding `H²`-conformity
of the `C¹` cubic Hermite basis). -/
theorem isInH1Interval_globalCubicHermiteBasisDeriv
    (hy : Order.IsStrictIntervalSubdivision y a b) (k : Fin (2 * N + 4)) :
    TauCeti.IsInH1Interval a b (fun t ↦ (globalCubicHermiteBasisDeriv y k t : ℂ)) := by
  refine isInH1Interval_of_piecewise_deriv hy (continuousOn_globalCubicHermiteBasisDeriv hy k)
    fun j ↦ ?_
  by_cases hk : ∃ r : Fin 4, hermiteLocalToGlobal j r = k
  · obtain ⟨r, rfl⟩ := hk
    exact ⟨cubicHermiteShapeSecondDeriv (y j.castSucc) (y j.succ) r,
      continuous_cubicHermiteShapeSecondDeriv _ _ r,
      fun _ ht ↦ hasDerivAt_globalCubicHermiteBasisDeriv_of_mem_Ioo hy.strictMono j r ht⟩
  · push Not at hk
    refine ⟨fun _ ↦ 0, continuous_const, fun t ht ↦ ?_⟩
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hs ↦ ?_
    exact globalCubicHermiteBasisDeriv_eq_zero_of_ne_nodes hy.strictMono hk
      (mem_elemCell_iff.mpr (Ioo_subset_Icc_self hs))

/-- `H¹`-conformity of the within-interval derivative
`derivWithin (globalCubicHermiteBasis y k) (Icc a b)` for every `k : Fin (2 * N + 4)`. -/
theorem isInH1Interval_derivWithin_globalCubicHermiteBasis
    (hy : Order.IsStrictIntervalSubdivision y a b) (k : Fin (2 * N + 4)) :
    TauCeti.IsInH1Interval a b
      (fun t ↦ ((derivWithin (globalCubicHermiteBasis y k) (Icc a b) t : ℝ) : ℂ)) :=
  isInH1Interval_congr_Icc
    (fun _ ht ↦ by rw [derivWithin_globalCubicHermiteBasis_Icc hy k ht])
    (isInH1Interval_globalCubicHermiteBasisDeriv hy k)

/-- `H¹`-conformity of raw `deriv (globalCubicHermiteBasis y k)` whenever `k` is not an endpoint
slope DOF (`k.val ≠ 1 ∧ k.val ≠ 2 * N + 3`). -/
theorem isInH1Interval_deriv_globalCubicHermiteBasis
    (hy : Order.IsStrictIntervalSubdivision y a b) {k : Fin (2 * N + 4)}
    (hk1 : k.val ≠ 1) (hkl : k.val ≠ 2 * N + 3) :
    TauCeti.IsInH1Interval a b (fun t ↦ ((deriv (globalCubicHermiteBasis y k) t : ℝ) : ℂ)) := by
  have h0 : y 0 = a := hy.isIntervalSubdivision.apply_zero
  have hl : y (Fin.last (N + 1)) = b := hy.isIntervalSubdivision.apply_last
  refine isInH1Interval_congr_Icc (fun t ht ↦ ?_)
    (isInH1Interval_globalCubicHermiteBasisDeriv hy k)
  rcases eq_or_lt_of_le ht.1 with hta_eq | hta
  · have hleft : deriv (globalCubicHermiteBasis y k) a = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · by_contra hdiff
        have hnd : ¬ DifferentiableAt ℝ (globalCubicHermiteBasis y 0) a := fun hd ↦ by
          have hc := hd.continuousAt.continuousWithinAt (s := Iio a)
          have hzero : Tendsto (globalCubicHermiteBasis y 0) (𝓝[Iio a] a) (𝓝 0) :=
            tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
              (globalCubicHermiteBasis_eq_zero_of_notMem hy.strictMono.monotone 0
                (by rw [h0]; exact fun hm ↦ not_le_of_gt hs hm.1)).symm)
          have hval : globalCubicHermiteBasis y 0 a = 1 := by
            rw [← h0, globalCubicHermiteBasis_knot hy.strictMono 0 0]; simp
          have h10 : (1 : ℝ) = 0 := by
            rw [← hval]
            exact tendsto_nhds_unique (hc.tendsto) hzero
          norm_num at h10
        exact hdiff (deriv_zero_of_not_differentiableAt hnd)
      · have hL : HasDerivWithinAt (globalCubicHermiteBasis y k) 0 (Iic a) a :=
          (hasDerivWithinAt_const a (Iic a) (0 : ℝ)).congr_of_eventuallyEq_of_mem
            (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≤ a) ↦ by
              rcases eq_or_lt_of_le hs with hsa_eq | hsa
              · rw [hsa_eq, ← h0, globalCubicHermiteBasis_knot hy.strictMono k 0]
                exact ite_eq_right fun h ↦ hk0 (Fin.ext (by simpa using h))
              · exact globalCubicHermiteBasis_eq_zero_of_notMem hy.strictMono.monotone k
                  (by rw [h0]; exact fun hm ↦ not_le_of_gt hsa hm.1))
            (mem_Iic.mpr le_rfl)
        by_cases hd : DifferentiableAt ℝ (globalCubicHermiteBasis y k) a
        · exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic a)).symm.trans
            (hL.derivWithin (uniqueDiffWithinAt_Iic a))
        · exact deriv_zero_of_not_differentiableAt hd
    rw [← hta_eq, hleft, ← h0, globalCubicHermiteBasisDeriv_knot hy.strictMono k 0]
    simp only [Fin.val_zero, mul_zero, zero_add]
    exact congrArg Complex.ofReal (ite_eq_right (c := k.val = 1) fun h ↦ hk1 h)
  · rcases eq_or_lt_of_le ht.2 with htb_eq | htb
    · have hright : deriv (globalCubicHermiteBasis y k) b = 0 := by
        by_cases hk2 : k.val = 2 * N + 2
        · have hnd : ¬ DifferentiableAt ℝ (globalCubicHermiteBasis y k) b := fun hd ↦ by
            have hc := hd.continuousAt.continuousWithinAt (s := Ioi b)
            have hzero : Tendsto (globalCubicHermiteBasis y k) (𝓝[Ioi b] b) (𝓝 0) :=
              tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
                (globalCubicHermiteBasis_eq_zero_of_notMem hy.strictMono.monotone k
                  (by rw [hl]; exact fun hm ↦ not_le_of_gt hs hm.2)).symm)
            have hval : globalCubicHermiteBasis y k b = 1 := by
              rw [← hl, globalCubicHermiteBasis_knot hy.strictMono k (Fin.last (N + 1))]
              exact ite_eq_left (by rw [Fin.val_last]; omega)
            have h10 : (1 : ℝ) = 0 := by
              rw [← hval]; exact tendsto_nhds_unique hc.tendsto hzero
            norm_num at h10
          exact deriv_zero_of_not_differentiableAt hnd
        · by_cases hd : DifferentiableAt ℝ (globalCubicHermiteBasis y k) b
          · have hR : HasDerivWithinAt (globalCubicHermiteBasis y k) 0 (Ici b) b :=
              (hasDerivWithinAt_const b (Ici b) (0 : ℝ)).congr_of_eventuallyEq_of_mem
                (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : b ≤ s) ↦ by
                  rcases eq_or_lt_of_le hs with hbs_eq | hbs
                  · rw [← hbs_eq, ← hl,
                      globalCubicHermiteBasis_knot hy.strictMono k (Fin.last (N + 1))]
                    exact ite_eq_right fun h ↦ hk2 (by rw [Fin.val_last] at h; omega)
                  · exact globalCubicHermiteBasis_eq_zero_of_notMem hy.strictMono.monotone k
                      (by rw [hl]; exact fun hm ↦ not_le_of_gt hbs hm.2))
                (mem_Ici.mpr le_rfl)
            exact (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici b)).symm.trans
              (hR.derivWithin (uniqueDiffWithinAt_Ici b))
          · exact deriv_zero_of_not_differentiableAt hd
      rw [htb_eq, hright, ← hl,
        globalCubicHermiteBasisDeriv_knot hy.strictMono k (Fin.last (N + 1))]
      simp only [Fin.val_last]
      exact congrArg Complex.ofReal
        (ite_eq_right (c := k.val = 2 * (N + 1) + 1) fun h ↦ hkl (by omega))
    · rw [deriv_globalCubicHermiteBasis_of_mem_Ioo hy.strictMono k ⟨h0.symm ▸ hta, hl.symm ▸ htb⟩]

/-- Sharpness witness explaining why `k.val ≠ 1` is required for raw `deriv` on `Icc`:
for the left endpoint slope function `k = 1` on `[0, 1]`, raw `deriv` evaluates to `0` at `0` while
its interior values tend to `1` as `t → 0⁺`, violating `ContinuousOn` in `TauCeti.IsInH1Interval`.
-/
theorem not_isInH1Interval_deriv_globalCubicHermiteBasis_one :
    ¬ TauCeti.IsInH1Interval 0 1
      (fun t ↦ ((deriv (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) t : ℝ) : ℂ)) := by
  intro h
  have hc := h.continuousOn (0 : ℝ) ⟨le_rfl, zero_le_one⟩
  have hy : Order.IsStrictIntervalSubdivision (![(0 : ℝ), 1]) 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num, rfl, rfl⟩
  have hnd : ¬ DifferentiableAt ℝ (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) 0 := by
    intro hd
    have hL : HasDerivWithinAt (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr_of_eventuallyEq_of_mem
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≤ 0) ↦ by
          rcases eq_or_lt_of_le hs with hs0_eq | hs0
          · rw [hs0_eq]
            change globalCubicHermiteBasis (![(0 : ℝ), 1]) 1 (![(0 : ℝ), 1] 0) = 0
            rw [globalCubicHermiteBasis_knot hy.strictMono 1 0]; simp
          · exact globalCubicHermiteBasis_eq_zero_of_notMem hy.strictMono.monotone 1
              (fun hm ↦ by
                simp only [mem_Icc, Fin.isValue, Matrix.cons_val_zero] at hm; linarith))
        (mem_Iic.mpr le_rfl)
    have hR : HasDerivWithinAt (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) 1 (Ici 0) 0 := by
      have hr := hasDerivWithinAt_globalCubicHermiteBasis_Icc hy 1 ⟨le_rfl, zero_le_one⟩
      have hnb : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 :=
        mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
      have hdr := hr.mono_of_mem_nhdsWithin hnb
      change HasDerivWithinAt (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1)
        (globalCubicHermiteBasisDeriv (![(0 : ℝ), 1]) 1 (![(0 : ℝ), 1] 0)) (Ici 0) 0 at hdr
      rw [globalCubicHermiteBasisDeriv_knot hy.strictMono 1 0] at hdr
      simp only [Fin.val_zero, mul_zero, zero_add] at hdr
      rw [ite_eq_left (by decide : (1 : Fin 4).val = 1)] at hdr
      exact hdr
    have h0eq : deriv (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) 0 = 0 :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hL.derivWithin (uniqueDiffWithinAt_Iic 0))
    have h1eq : deriv (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) 0 = 1 :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hR.derivWithin (uniqueDiffWithinAt_Ici 0))
    linarith [h0eq, h1eq]
  have hd0 : ((deriv (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) 0 : ℝ) : ℂ) = 0 := by
    rw [deriv_zero_of_not_differentiableAt hnd, Complex.ofReal_zero]
  let seq : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  have hseq_lim : Tendsto seq Filter.atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp [seq]; rw [one_div]; push_cast; ring
  have hseq_tend : Tendsto seq Filter.atTop (𝓝[Icc (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
      (Filter.Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))
  have ht0 := (hc.tendsto.comp hseq_tend)
  rw [hd0] at ht0
  have hval : (fun n ↦ ((deriv (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) (seq n) : ℝ) : ℂ)) =
      fun n ↦ (((1 - 4 * seq n + 3 * seq n ^ 2 : ℝ) : ℂ)) := by
    ext n
    have h1 : (hermiteLocalToGlobal (N := 0) 0 1 : Fin 4) = 1 := Fin.ext (by simp)
    rw [deriv_globalCubicHermiteBasis_of_mem_Ioo hy.strictMono 1 (by simpa using hseq_mem n),
      ← h1, globalCubicHermiteBasisDeriv_eq_cubicHermiteShapeDeriv hy.strictMono 0 1
        (mem_elemCell_iff.mpr (Ioo_subset_Icc_self (by simpa using hseq_mem n)))]
    simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [cubicHermiteShapeDeriv_one_of_ne (zero_ne_one' ℝ)]
    simp
  change Tendsto
      (fun n ↦ ((deriv (globalCubicHermiteBasis (![(0 : ℝ), 1]) 1) (seq n) : ℝ) : ℂ))
      Filter.atTop (𝓝 (0 : ℂ)) at ht0
  rw [hval] at ht0
  have ht1 : Tendsto (fun n : ℕ ↦ ((1 - 4 * seq n + 3 * seq n ^ 2 : ℝ) : ℂ))
      Filter.atTop (𝓝 (1 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ ↦ 1 - 4 * seq n + 3 * seq n ^ 2) Filter.atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.sub (hseq_lim.const_mul 4)).add
        ((hseq_lim.pow 2).const_mul 3))
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique ht0 ht1
  exact zero_ne_one h01

/-- `H¹`-conformity of every global cubic Hermite expansion. -/
theorem isInH1Interval_globalCubicHermiteExpansion
    (hy : Order.IsStrictIntervalSubdivision y a b) (u : Fin (2 * N + 4) → ℂ) :
    TauCeti.IsInH1Interval a b (globalCubicHermiteExpansion y u) := by
  rw [show globalCubicHermiteExpansion y u =
      ∑ k, u k • fun t ↦ (globalCubicHermiteBasis y k t : ℂ) from
    funext fun t ↦ by simp [globalCubicHermiteExpansion_apply]]
  rw [← TauCeti.mem_h1IntervalSubmodule_iff]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (TauCeti.mem_h1IntervalSubmodule_iff.mpr (isInH1Interval_globalCubicHermiteBasis hy k))

/-- `H¹`-conformity of the within-interval derivative of every global cubic Hermite expansion
(witnessing full `H²(a, b; ℂ)` conformity of `cubicHermiteSubmodule y`). -/
theorem isInH1Interval_derivWithin_globalCubicHermiteExpansion
    (hy : Order.IsStrictIntervalSubdivision y a b) (u : Fin (2 * N + 4) → ℂ) :
    TauCeti.IsInH1Interval a b
      (fun t ↦ derivWithin (globalCubicHermiteExpansion y u) (Icc a b) t) := by
  have heq : EqOn (fun t ↦ derivWithin (globalCubicHermiteExpansion y u) (Icc a b) t)
      (∑ k : Fin (2 * N + 4),
        u k • fun t ↦ (globalCubicHermiteBasisDeriv y k t : ℂ)) (Icc a b) := fun t ht ↦ by
    have hterms : ∀ k : Fin (2 * N + 4),
        HasDerivWithinAt (fun s ↦ u k * (globalCubicHermiteBasis y k s : ℂ))
          (u k * (globalCubicHermiteBasisDeriv y k t : ℂ)) (Icc a b) t := fun k ↦ by
      have hreal := hasDerivWithinAt_globalCubicHermiteBasis_Icc hy k ht
      have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hreal
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hcomp.const_mul (u k)
    have hsum : HasDerivWithinAt (globalCubicHermiteExpansion y u)
        (∑ k : Fin (2 * N + 4), u k * (globalCubicHermiteBasisDeriv y k t : ℂ)) (Icc a b) t :=
      (HasDerivWithinAt.sum fun k _ ↦ hterms k).congr
        (fun s _ ↦ by simp only [globalCubicHermiteExpansion_apply, Finset.sum_apply])
        (by simp only [globalCubicHermiteExpansion_apply, Finset.sum_apply])
    dsimp only
    rw [hsum.derivWithin (uniqueDiffOn_Icc (hy.lt_of_pos (Nat.succ_pos N)) t ht)]
    simp
  refine isInH1Interval_congr_Icc heq.symm ?_
  rw [← TauCeti.mem_h1IntervalSubmodule_iff]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (TauCeti.mem_h1IntervalSubmodule_iff.mpr (isInH1Interval_globalCubicHermiteBasisDeriv hy k))

/-- Inclusion `V_{3,h}^1(y) ≤ H¹(a, b; ℂ)` (and via
`isInH1Interval_derivWithin_globalCubicHermiteExpansion`, `V_{3,h}^1(y) ≤ H²(a, b; ℂ)`). -/
theorem cubicHermiteSubmodule_le_h1IntervalSubmodule
    (hy : Order.IsStrictIntervalSubdivision y a b) :
    cubicHermiteSubmodule y ≤ TauCeti.h1IntervalSubmodule a b := fun _ hv ↦ by
  obtain ⟨u, rfl⟩ := mem_cubicHermiteSubmodule_iff_exists_expansion.mp hv
  exact TauCeti.mem_h1IntervalSubmodule_iff.mpr (isInH1Interval_globalCubicHermiteExpansion hy u)

end GlobalHermite

end FiniteElement

end
