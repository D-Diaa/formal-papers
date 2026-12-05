/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PaperLib.Analysis.Complex.MultivariateMeromorphic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Analysis.Analytic.ZeroSet

/-!
# Preliminaries for Levi's Meromorphic Extension Theorem

This module provides the foundational definitions and lemmas for Levi's meromorphic extension
theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Generalized and Euclidean Hartogs figures** (`generalizedHartogsFigure`,
   `generalizedHartogsHull`, `euclideanHartogsFigure`, `euclideanHartogsHull`), together with
   membership characterizations, openness, and connectedness.
2. **Analytic zero-set nullity and affine Haar-null invariance** on finite-dimensional complex
   normed spaces (`zeroSet_interior_eq_empty`, `zeroSet_countable`, `zeroSet_measure_eq_zero`,
   `measure_preimage_affine_eq_zero`).
3. **Canonical regularization** (`regLocus`, `intrinsicSingularLocus`, `regularize`) removing
   artificial removable singularities from a meromorphic function's singular locus.
4. **Meromorphic identity principle** (`eqOn_of_isMeromorphicExtOn_of_isConnected`) on connected
   open sets off relatively closed, nowhere-dense singular sets.
5. **Path-connectedness off local analytic zero loci**
   (`isPathConnected_sdiff_of_local_analytic_zero`).
6. **Sheaf-free gluing** (`exists_isMeromorphicExtOn_iUnion_of_compatible`) of compatible local
   meromorphic functions over arbitrary open covers of open subsets of finite-dimensional
   spaces.

## Main definitions

* `PaperLib.SeveralComplexVariables.generalizedHartogsFigure`,
  `PaperLib.SeveralComplexVariables.generalizedHartogsHull`: generalized Hartogs figures and
  hulls in `ℂ × (ℂ × E)`.
* `PaperLib.SeveralComplexVariables.euclideanHartogsFigure`,
  `PaperLib.SeveralComplexVariables.euclideanHartogsHull`: Euclidean Hartogs figures and hulls in
  `ℂ × ℂ × (Fin n → ℂ)`.
* `PaperLib.SeveralComplexVariables.regLocus`,
  `PaperLib.SeveralComplexVariables.intrinsicSingularLocus`,
  `PaperLib.SeveralComplexVariables.regularize`: regular locus, intrinsic singular locus, and
  canonical regularization of a meromorphic function.

## Main results

* `PaperLib.SeveralComplexVariables.regularize_eqOn_of_analyticOnNhd`,
  `PaperLib.SeveralComplexVariables.intrinsicSingularLocus_subset`,
  `PaperLib.SeveralComplexVariables.isMeromorphicExtOn_regularize`: canonical regularization.
* `PaperLib.SeveralComplexVariables.eqOn_of_isMeromorphicExtOn_of_isConnected`: meromorphic
  identity principle on connected open sets.
* `PaperLib.SeveralComplexVariables.isPathConnected_sdiff_of_local_analytic_zero`:
  path-connectedness and density of complements of subsets of local analytic zero loci.
* `PaperLib.SeveralComplexVariables.exists_isMeromorphicExtOn_iUnion_of_compatible`: sheaf-free
  gluing of compatible meromorphic functions.

## References

* E. E. Levi, *Studii sui punti singolari essenziali delle funzioni analitiche di due o più
  variabili complesse*, Ann. Mat. Pura Appl. (3) **17** (1910), 61–87.
* Y.-T. Siu, *Techniques of Extension of Analytic Objects*, Marcel Dekker, 1974.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Generalized and Euclidean Hartogs Figures -/

section HartogsFigureDefs

/-- The **generalized Hartogs figure**
`(Metric.ball c₂ r₂ ×ˢ B₀) ∪ ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ B)` in
`ℂ × (ℂ × E)`. -/
@[expose] def generalizedHartogsFigure {E : Type*} (c₂ : ℂ) (r₁ r₂ : ℝ) (B B₀ : Set (ℂ × E)) :
    Set (ℂ × (ℂ × E)) :=
  (Metric.ball c₂ r₂ ×ˢ B₀) ∪ ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ B)

/-- The **generalized Hartogs hull** `Metric.ball c₂ r₂ ×ˢ B` in `ℂ × (ℂ × E)`. -/
@[expose] def generalizedHartogsHull {E : Type*} (c₂ : ℂ) (r₂ : ℝ) (B : Set (ℂ × E)) :
    Set (ℂ × (ℂ × E)) :=
  Metric.ball c₂ r₂ ×ˢ B

/-- Definitional unfolding of `generalizedHartogsFigure`. -/
theorem generalizedHartogsFigure_def {E : Type*} (c₂ : ℂ) (r₁ r₂ : ℝ) (B B₀ : Set (ℂ × E)) :
    generalizedHartogsFigure c₂ r₁ r₂ B B₀ =
      (Metric.ball c₂ r₂ ×ˢ B₀) ∪
        ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ B) := rfl

/-- Definitional unfolding of `generalizedHartogsHull`. -/
theorem generalizedHartogsHull_def {E : Type*} (c₂ : ℂ) (r₂ : ℝ) (B : Set (ℂ × E)) :
    generalizedHartogsHull c₂ r₂ B = Metric.ball c₂ r₂ ×ˢ B := rfl

/-- Membership characterization of `generalizedHartogsFigure`. -/
@[simp, grind =]
theorem mem_generalizedHartogsFigure_iff {E : Type*} {c₂ : ℂ} {r₁ r₂ : ℝ} {B B₀ : Set (ℂ × E)}
    {p : ℂ × (ℂ × E)} :
    p ∈ generalizedHartogsFigure c₂ r₁ r₂ B B₀ ↔
      (p.1 ∈ Metric.ball c₂ r₂ ∧ p.2 ∈ B₀) ∨
        ((r₁ < ‖p.1 - c₂‖ ∧ ‖p.1 - c₂‖ < r₂) ∧ p.2 ∈ B) := Iff.rfl

/-- Membership characterization of `generalizedHartogsHull`. -/
@[simp, grind =]
theorem mem_generalizedHartogsHull_iff {E : Type*} {c₂ : ℂ} {r₂ : ℝ} {B : Set (ℂ × E)}
    {p : ℂ × (ℂ × E)} :
    p ∈ generalizedHartogsHull c₂ r₂ B ↔ p.1 ∈ Metric.ball c₂ r₂ ∧ p.2 ∈ B := Iff.rfl

/-- Inclusion of `generalizedHartogsFigure` in `generalizedHartogsHull` whenever `B₀ ⊆ B`. -/
theorem generalizedHartogsFigure_subset_generalizedHartogsHull {E : Type*} {c₂ : ℂ} {r₁ r₂ : ℝ}
    {B B₀ : Set (ℂ × E)} (hB₀B : B₀ ⊆ B) :
    generalizedHartogsFigure c₂ r₁ r₂ B B₀ ⊆ generalizedHartogsHull c₂ r₂ B := by
  rintro ⟨w₁, z'⟩ (⟨hw₁, hz'⟩ | ⟨⟨_, hw₁⟩, hz'⟩)
  · exact ⟨hw₁, hB₀B hz'⟩
  · exact ⟨mem_ball_iff_norm.mpr hw₁, hz'⟩

private lemma isOpen_complexAnnulus (c₂ : ℂ) (r₁ r₂ : ℝ) :
    IsOpen {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} :=
  isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm

private lemma nonempty_complexAnnulus (c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂}.Nonempty := by
  refine ⟨c₂ + ((r₁ + r₂) / 2 : ℝ), ?_⟩
  have hpos : 0 ≤ (r₁ + r₂) / 2 := by linarith
  simp only [mem_ofPred_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos]
  constructor <;> linarith

private lemma isConnected_complexAnnulus (c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    IsConnected {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} := by
  refine ⟨nonempty_complexAnnulus c₂ hr₁ hr, ?_⟩
  let A : Set ℂ := {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂}
  let φ : ℝ × ℝ → ℂ := fun p ↦ c₂ + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  have hcont : Continuous φ := by fun_prop
  have hS_conn : IsConnected (Ioo r₁ r₂ ×ˢ (univ : Set ℝ)) :=
    ((convex_Ioo r₁ r₂).isConnected (nonempty_Ioo.mpr hr)).prod isConnected_univ
  have h_eq : φ '' (Ioo r₁ r₂ ×ˢ (univ : Set ℝ)) = A := by
    ext w
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr_mem, _⟩, rfl⟩
      have hr_pos : 0 ≤ r := hr₁.trans hr_mem.1.le
      simp only [A, φ, mem_ofPred_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr_pos, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact hr_mem
    · intro hw
      refine ⟨(‖w - c₂‖, Complex.arg (w - c₂)), ⟨hw, mem_univ _⟩, ?_⟩
      simp only [φ]
      rw [mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I (w - c₂)]
      ring
  change IsPreconnected A
  rw [← h_eq]
  exact (hS_conn.image φ hcont.continuousOn).isPreconnected

/-- If `B` and `B₀` are open, then `generalizedHartogsFigure c₂ r₁ r₂ B B₀` is open. -/
theorem isOpen_generalizedHartogsFigure {E : Type*} [TopologicalSpace E]
    {c₂ : ℂ} {r₁ r₂ : ℝ} {B B₀ : Set (ℂ × E)} (hB : IsOpen B) (hB₀ : IsOpen B₀) :
    IsOpen (generalizedHartogsFigure c₂ r₁ r₂ B B₀) :=
  (isOpen_ball.prod hB₀).union ((isOpen_complexAnnulus c₂ r₁ r₂).prod hB)

/-- If `B` is open, then `generalizedHartogsHull c₂ r₂ B` is open. -/
theorem isOpen_generalizedHartogsHull {E : Type*} [TopologicalSpace E]
    {c₂ : ℂ} {r₂ : ℝ} {B : Set (ℂ × E)} (hB : IsOpen B) :
    IsOpen (generalizedHartogsHull c₂ r₂ B) :=
  isOpen_ball.prod hB

/-- If `0 < r₂` and `B` is connected, then `generalizedHartogsHull c₂ r₂ B` is connected. -/
theorem isConnected_generalizedHartogsHull {E : Type*} [TopologicalSpace E]
    {c₂ : ℂ} {r₂ : ℝ} {B : Set (ℂ × E)} (hr₂ : 0 < r₂) (hB : IsConnected B) :
    IsConnected (generalizedHartogsHull c₂ r₂ B) :=
  ((convex_ball c₂ r₂).isConnected (nonempty_ball.mpr hr₂)).prod hB

/-- If `0 ≤ r₁ < r₂`, `B` is connected, and `B₀ ⊆ B` is nonempty, then
`generalizedHartogsFigure c₂ r₁ r₂ B B₀` is connected. -/
theorem isConnected_generalizedHartogsFigure {E : Type*} [TopologicalSpace E]
    {c₂ : ℂ} {r₁ r₂ : ℝ} {B B₀ : Set (ℂ × E)}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hB : IsConnected B) (hB₀ne : B₀.Nonempty) (hB₀B : B₀ ⊆ B) :
    IsConnected (generalizedHartogsFigure c₂ r₁ r₂ B B₀) := by
  set H := generalizedHartogsFigure c₂ r₁ r₂ B B₀
  have hA := isConnected_complexAnnulus c₂ hr₁ hr
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  obtain ⟨z₀, hz₀⟩ := hB₀ne
  have ha₀_ball : a₀ ∈ Metric.ball c₂ r₂ := mem_ball_iff_norm.mpr ha₀.2
  have h_ball_sub : Metric.ball c₂ r₂ ×ˢ B₀ ⊆ H := subset_union_left
  have h_ann_sub : {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ B ⊆ H := subset_union_right
  refine ⟨⟨(a₀, z₀), h_ann_sub ⟨ha₀, hB₀B hz₀⟩⟩, ?_⟩
  have hAB : {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ B ⊆
      connectedComponentIn H (a₀, z₀) :=
    (hA.prod hB).isPreconnected.subset_connectedComponentIn ⟨ha₀, hB₀B hz₀⟩ h_ann_sub
  have hsub : H ⊆ connectedComponentIn H (a₀, z₀) := fun p hp ↦ by
    rcases mem_generalizedHartogsFigure_iff.mp hp with ⟨hp₁, hp₂⟩ | hpAB
    · have hslice : IsPreconnected (Metric.ball c₂ r₂ ×ˢ ({p.2} : Set (ℂ × E))) :=
        (convex_ball c₂ r₂).isPreconnected.prod isPreconnected_singleton
      have hslice_sub : Metric.ball c₂ r₂ ×ˢ ({p.2} : Set (ℂ × E)) ⊆ H :=
        (prod_mono Subset.rfl (singleton_subset_iff.mpr hp₂)).trans h_ball_sub
      have hmem : (a₀, p.2) ∈ connectedComponentIn H (a₀, z₀) := hAB ⟨ha₀, hB₀B hp₂⟩
      have h1 : p ∈ connectedComponentIn H (a₀, p.2) :=
        hslice.subset_connectedComponentIn (x := (a₀, p.2)) ⟨ha₀_ball, mem_singleton p.2⟩
          hslice_sub ⟨hp₁, mem_singleton p.2⟩
      rw [connectedComponentIn_eq hmem]
      exact h1
    · exact hAB hpAB
  exact Subset.antisymm (connectedComponentIn_subset H (a₀, z₀)) hsub ▸
    isPreconnected_connectedComponentIn

end HartogsFigureDefs

section EuclideanHartogsFigureDefs

variable {n : ℕ}

/-- The **Euclidean Hartogs figure** in `ℂ × ℂ × (Fin n → ℂ)` (`q = n + 1 ≥ 1`, with `n = 0`
covering `q = 1`):
`(D(c₁, r₀) × D(c₂, r₂) × V'') ∪ (D(c₁, R) × A(c₂; r₁, r₂) × V'')`. -/
@[expose] def euclideanHartogsFigure (c₁ c₂ : ℂ) (r₀ R r₁ r₂ : ℝ) (V'' : Set (Fin n → ℂ)) :
    Set (ℂ × ℂ × (Fin n → ℂ)) :=
  (Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂ ×ˢ V'') ∪
    (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ V'')

/-- The **Euclidean Hartogs hull** `D(c₁, R) × D(c₂, r₂) × V''` in `ℂ × ℂ × (Fin n → ℂ)`. -/
@[expose] def euclideanHartogsHull (c₁ c₂ : ℂ) (R r₂ : ℝ) (V'' : Set (Fin n → ℂ)) :
    Set (ℂ × ℂ × (Fin n → ℂ)) :=
  Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂ ×ˢ V''

/-- Definitional unfolding of `euclideanHartogsFigure`. -/
theorem euclideanHartogsFigure_def (c₁ c₂ : ℂ) (r₀ R r₁ r₂ : ℝ) (V'' : Set (Fin n → ℂ)) :
    euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' =
      (Metric.ball c₁ r₀ ×ˢ Metric.ball c₂ r₂ ×ˢ V'') ∪
        (Metric.ball c₁ R ×ˢ {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ V'') := rfl

/-- Definitional unfolding of `euclideanHartogsHull`. -/
theorem euclideanHartogsHull_def (c₁ c₂ : ℂ) (R r₂ : ℝ) (V'' : Set (Fin n → ℂ)) :
    euclideanHartogsHull c₁ c₂ R r₂ V'' = Metric.ball c₁ R ×ˢ Metric.ball c₂ r₂ ×ˢ V'' := rfl

/-- Membership characterization of `euclideanHartogsFigure`. -/
@[simp, grind =]
theorem mem_euclideanHartogsFigure_iff {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    {p : ℂ × ℂ × (Fin n → ℂ)} :
    p ∈ euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' ↔
      (p.1 ∈ Metric.ball c₁ r₀ ∧ p.2.1 ∈ Metric.ball c₂ r₂ ∧ p.2.2 ∈ V'') ∨
        (p.1 ∈ Metric.ball c₁ R ∧ (r₁ < ‖p.2.1 - c₂‖ ∧ ‖p.2.1 - c₂‖ < r₂) ∧
          p.2.2 ∈ V'') := Iff.rfl

/-- Membership characterization of `euclideanHartogsHull`. -/
@[grind =]
theorem mem_euclideanHartogsHull_iff {c₁ c₂ : ℂ} {R r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    {p : ℂ × ℂ × (Fin n → ℂ)} :
    p ∈ euclideanHartogsHull c₁ c₂ R r₂ V'' ↔
      p.1 ∈ Metric.ball c₁ R ∧ p.2.1 ∈ Metric.ball c₂ r₂ ∧ p.2.2 ∈ V'' := Iff.rfl

/-- Inclusion `euclideanHartogsFigure ⊆ euclideanHartogsHull` when `r₀ ≤ R`. -/
theorem euclideanHartogsFigure_subset_euclideanHartogsHull {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ}
    {V'' : Set (Fin n → ℂ)} (hrR : r₀ ≤ R) :
    euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' ⊆ euclideanHartogsHull c₁ c₂ R r₂ V'' := by
  rintro ⟨z₁, w₁, w''⟩ (⟨hz₁, hw₁, hw''⟩ | ⟨hz₁, ⟨_, hw₁⟩, hw''⟩)
  · exact ⟨Metric.ball_subset_ball hrR hz₁, hw₁, hw''⟩
  · exact ⟨hz₁, mem_ball_iff_norm.mpr hw₁, hw''⟩

/-- If `V''` is open, then `euclideanHartogsFigure` is open. -/
theorem isOpen_euclideanHartogsFigure {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    (hV'' : IsOpen V'') :
    IsOpen (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'') :=
  (isOpen_ball.prod (isOpen_ball.prod hV'')).union
    (isOpen_ball.prod ((isOpen_complexAnnulus c₂ r₁ r₂).prod hV''))

/-- If `V''` is open, then `euclideanHartogsHull` is open. -/
theorem isOpen_euclideanHartogsHull {c₁ c₂ : ℂ} {R r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    (hV'' : IsOpen V'') :
    IsOpen (euclideanHartogsHull c₁ c₂ R r₂ V'') :=
  isOpen_ball.prod (isOpen_ball.prod hV'')

/-- If `0 < R`, `0 < r₂`, and `V''` is connected, then `euclideanHartogsHull` is connected. -/
theorem isConnected_euclideanHartogsHull {c₁ c₂ : ℂ} {R r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    (hR : 0 < R) (hr₂ : 0 < r₂) (hV'' : IsConnected V'') :
    IsConnected (euclideanHartogsHull c₁ c₂ R r₂ V'') :=
  ((convex_ball c₁ R).isConnected (nonempty_ball.mpr hR)).prod
    (((convex_ball c₂ r₂).isConnected (nonempty_ball.mpr hr₂)).prod hV'')

/-- If `0 < r₀ < R`, `0 ≤ r₁ < r₂`, and `V''` is connected, then `euclideanHartogsFigure` is
connected. -/
theorem isConnected_euclideanHartogsFigure {c₁ c₂ : ℂ} {r₀ R r₁ r₂ : ℝ} {V'' : Set (Fin n → ℂ)}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hV'' : IsConnected V'') :
    IsConnected (euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'') := by
  let swap : ℂ × (ℂ × (Fin n → ℂ)) → ℂ × ℂ × (Fin n → ℂ) := fun p ↦ (p.2.1, p.1, p.2.2)
  have hcont : Continuous swap := by fun_prop
  have hB : IsConnected (Metric.ball c₁ R ×ˢ V'') :=
    ((convex_ball c₁ R).isConnected (nonempty_ball.mpr (hr₀.trans hrR))).prod hV''
  have hB₀ne : (Metric.ball c₁ r₀ ×ˢ V'').Nonempty :=
    (nonempty_ball.mpr hr₀).prod hV''.nonempty
  have hB₀B : Metric.ball c₁ r₀ ×ˢ V'' ⊆ Metric.ball c₁ R ×ˢ V'' :=
    prod_mono (Metric.ball_subset_ball hrR.le) Subset.rfl
  have hgen := isConnected_generalizedHartogsFigure (c₂ := c₂) hr₁ hr₁₂ hB hB₀ne hB₀B
  have him : swap '' generalizedHartogsFigure c₂ r₁ r₂ (Metric.ball c₁ R ×ˢ V'')
      (Metric.ball c₁ r₀ ×ˢ V'') = euclideanHartogsFigure c₁ c₂ r₀ R r₁ r₂ V'' := by
    ext ⟨z₁, w₁, w''⟩
    constructor
    · rintro ⟨⟨w₁', z₁', w''⟩, hp, h_eq⟩
      simp only [swap, Prod.mk.injEq] at h_eq
      rcases h_eq with ⟨rfl, rfl, rfl⟩
      rcases mem_generalizedHartogsFigure_iff.mp hp with ⟨hw₁, hz₁, hw''⟩ | ⟨hw₁, hz₁, hw''⟩
      · exact Or.inl ⟨hz₁, hw₁, hw''⟩
      · exact Or.inr ⟨hz₁, hw₁, hw''⟩
    · rintro (⟨hz₁, hw₁, hw''⟩ | ⟨hz₁, hw₁, hw''⟩)
      · exact ⟨(w₁, z₁, w''), Or.inl ⟨hw₁, hz₁, hw''⟩, rfl⟩
      · exact ⟨(w₁, z₁, w''), Or.inr ⟨hw₁, hz₁, hw''⟩, rfl⟩
  rw [← him]
  exact hgen.image swap hcont.continuousOn

end EuclideanHartogsFigureDefs

/-! ### Complex Analytic Zero Sets, Density, and Affine Haar-Null Invariance -/

section ZeroSetAndNullity

/-- The zero set of a complex-analytic function on a preconnected set `U` that does not vanish
identically on `U` has empty interior. -/
theorem zeroSet_interior_eq_empty {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {U : Set V}
    (hf : AnalyticOnNhd ℂ f U) (hconn : IsPreconnected U) (hne : ∃ z ∈ U, f z ≠ 0) :
    interior {z ∈ U | f z = 0} = ∅ :=
  hf.interior_setOf_eq_zero_eq_empty hconn hne

/-- In one complex variable, the zero set of a complex-analytic function on a preconnected set `U`
that does not vanish identically on `U` is countable. -/
theorem zeroSet_countable {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hconn : IsPreconnected U) (hne : ∃ z ∈ U, f z ≠ 0) :
    {z ∈ U | f z = 0}.Countable :=
  hf.countable_setOf_eq_zero hconn hne

/-- **Mityagin's zero-set theorem for complex-analytic functions**: on a finite-dimensional complex
normed space equipped with an additive Haar measure `μ`, the zero set of a complex-analytic
function on a preconnected set `U` that does not vanish identically on `U` has `μ`-measure zero. -/
theorem zeroSet_measure_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [μ.IsAddHaarMeasure] {f : V → ℂ} {U : Set V}
    (hf : AnalyticOnNhd ℂ f U) (hconn : IsPreconnected U) (hne : ∃ z ∈ U, f z ≠ 0) :
    μ {z ∈ U | f z = 0} = 0 := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  exact (hf.restrictScalars (𝕜 := ℝ)).measure_setOf_eq_zero hconn hne

/-- If `h` is complex-analytic on a preconnected set `U` and nonvanishing somewhere on `U`, then
`h` takes a nonzero value on every nonempty open subset `W ⊆ U`. -/
theorem exists_ne_zero_of_isPreconnected {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {h : V → ℂ} {U W : Set V}
    (hh : AnalyticOnNhd ℂ h U) (hconn : IsPreconnected U) (hq : ∃ q ∈ U, h q ≠ 0)
    (hWo : IsOpen W) (hWne : W.Nonempty) (hWU : W ⊆ U) :
    ∃ q' ∈ W, h q' ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hsub : W ⊆ {z ∈ U | h z = 0} := fun z hz ↦ ⟨hWU hz, hzero z hz⟩
  have hW_int : W ⊆ interior {z ∈ U | h z = 0} := interior_maximal hsub hWo
  rw [hh.interior_setOf_eq_zero_eq_empty hconn hq] at hW_int
  obtain ⟨w, hw⟩ := hWne
  exact hW_int hw

/-- On a connected open set `U`, a finite product of analytic functions each taking a nonzero
value at some point of `U` takes a nonzero value at some common point of `U`. -/
theorem exists_finset_prod_ne_zero_of_isOpen_isConnected {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {ι : Type*} (s : Finset ι) {h : ι → V → ℂ} {U : Set V}
    (hUo : IsOpen U) (hUconn : IsConnected U)
    (hh : ∀ i ∈ s, AnalyticOnNhd ℂ (h i) U) (hnz : ∀ i ∈ s, ∃ q ∈ U, h i q ≠ 0) :
    ∃ q ∈ U, (∏ i ∈ s, h i q) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨q, hq⟩ := hUconn.nonempty
    exact ⟨q, hq, by simp⟩
  | @insert a t ha ih =>
    have hht : ∀ i ∈ t, AnalyticOnNhd ℂ (h i) U := fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    have hnzt : ∀ i ∈ t, ∃ q ∈ U, h i q ≠ 0 := fun i hi ↦ hnz i (Finset.mem_insert_of_mem hi)
    obtain ⟨q₀, hq₀U, hq₀⟩ := ih hht hnzt
    have hprod_cont : ContinuousOn (fun z ↦ ∏ i ∈ t, h i z) U :=
      continuousOn_finsetProd t fun i hi ↦ (hht i hi).continuousOn
    have hW_open : IsOpen {z ∈ U | (∏ i ∈ t, h i z) ≠ 0} :=
      hprod_cont.isOpen_inter_preimage hUo isOpen_ne
    obtain ⟨q₁, hq₁W, hq₁a⟩ := exists_ne_zero_of_isPreconnected
      (hh a (Finset.mem_insert_self a t)) hUconn.isPreconnected
      (hnz a (Finset.mem_insert_self a t)) hW_open ⟨q₀, hq₀U, hq₀⟩ (Set.sep_subset _ _)
    refine ⟨q₁, hq₁W.1, ?_⟩
    rw [Finset.prod_insert ha]
    exact mul_ne_zero hq₁a hq₁W.2

/-- If `W` is open and `interior S = ∅`, then `W ⊆ closure (W \ S)`. -/
theorem subset_closure_sdiff_of_isOpen_of_interior_eq_empty {V : Type*} [PseudoMetricSpace V]
    {W S : Set V} (hWo : IsOpen W) (hS : interior S = ∅) :
    W ⊆ closure (W \ S) := by
  intro x hxW
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hO_open : IsOpen (W ∩ Metric.ball x ε) := hWo.inter isOpen_ball
  have hxO : x ∈ W ∩ Metric.ball x ε := ⟨hxW, Metric.mem_ball_self hε⟩
  by_contra hdisj
  have hsub : W ∩ Metric.ball x ε ⊆ S := by
    intro y hy
    by_contra hyS
    exact hdisj ⟨y, ⟨hy.1, hyS⟩, mem_ball_comm.mp hy.2⟩
  have hinter : W ∩ Metric.ball x ε ⊆ interior S := interior_maximal hsub hO_open
  rw [hS] at hinter
  exact hinter hxO

/-- If `S₁, S₂ ⊆ U` have empty interior and `U \ S₁` is open, then `S₁ ∪ S₂` has empty interior. -/
theorem interior_union_eq_empty_of_isOpen_sdiff {V : Type*} [TopologicalSpace V]
    {U S₁ S₂ : Set V} (hS₁_closed : IsOpen (U \ S₁)) (hS₂_sub : S₂ ⊆ U)
    (hS₁_nd : interior S₁ = ∅) (hS₂_nd : interior S₂ = ∅) :
    interior (S₁ ∪ S₂) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let O := interior (S₁ ∪ S₂)
  have hO_open : IsOpen O := isOpen_interior
  have hO_sub : O ⊆ S₁ ∪ S₂ := interior_subset
  have hO_not_sub : ¬ O ⊆ S₁ := by
    intro hOS₁
    have hO_int : O ⊆ interior S₁ := interior_maximal hOS₁ hO_open
    rw [hS₁_nd] at hO_int
    exact hO_int hx
  obtain ⟨y, hyO, hyS₁⟩ := Set.not_subset.mp hO_not_sub
  have hyS₂ : y ∈ S₂ := (hO_sub hyO).resolve_left hyS₁
  have hyU : y ∈ U := hS₂_sub hyS₂
  have hO'_open : IsOpen (O ∩ (U \ S₁)) := hO_open.inter hS₁_closed
  have hO'_sub : O ∩ (U \ S₁) ⊆ S₂ := fun z hz ↦ (hO_sub hz.1).resolve_left hz.2.2
  have hO'_int : O ∩ (U \ S₁) ⊆ interior S₂ := interior_maximal hO'_sub hO'_open
  rw [hS₂_nd] at hO'_int
  exact hO'_int ⟨hyO, hyU, hyS₁⟩

/-- Invertible `ℂ`-affine transformations between finite-dimensional complex normed spaces preserve
additive Haar-null sets under preimage. -/
theorem measure_preimage_affine_eq_zero {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    {μ : Measure V} {ν : Measure W} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (L : V ≃L[ℂ] W) (c : W) {S : Set W} (hS : ν S = 0) :
    μ ((fun z ↦ L z + c) ⁻¹' S) = 0 := by
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  have hS_trans : ν ((fun w ↦ w + c) ⁻¹' S) = 0 := by
    rwa [measure_preimage_add_right ν c S]
  let L_real : V ≃L[ℝ] W :=
    { toLinearEquiv := L.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := L.continuous
      continuous_invFun := L.symm.continuous }
  let L_meas : V ≃ᵐ W := L_real.toHomeomorph.toMeasurableEquiv
  have : (μ.map L_real).IsAddHaarMeasure := L_real.isAddHaarMeasure_map μ
  have heq : μ.map L_real = Measure.addHaarScalarFactor (μ.map L_real) ν • ν :=
    Measure.isAddLeftInvariant_eq_smul (μ.map L_real) ν
  have hmap_zero : (μ.map L_meas) ((fun w ↦ w + c) ⁻¹' S) = 0 := by
    change (μ.map L_real) ((fun w ↦ w + c) ⁻¹' S) = 0
    rw [heq, smul_apply, hS_trans, smul_zero]
  have hpre : (fun z ↦ L z + c) ⁻¹' S = L_meas ⁻¹' ((fun w ↦ w + c) ⁻¹' S) := rfl
  rw [hpre, ← L_meas.map_apply]
  exact hmap_zero

/-- Invertible `ℂ`-affine transformations between finite-dimensional complex normed spaces preserve
empty interior under preimage. -/
theorem interior_preimage_affine_eq_empty {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V ≃L[ℂ] W) (c : W) {S : Set W} (hS : interior S = ∅) :
    interior ((fun z ↦ L z + c) ⁻¹' S) = ∅ := by
  let h : V ≃ₜ W := L.toHomeomorph.trans (Homeomorph.addRight c)
  change interior (h ⁻¹' S) = ∅
  rw [← h.preimage_interior, hS, preimage_empty]

end ZeroSetAndNullity

/-! ### Canonical Regularization and Intrinsic Singular Locus -/

section Regularization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **regular locus** of `f : V → ℂ` on `U` off `S`: points `p ∈ U` admitting an open
neighborhood `W ⊆ U` and a complex-analytic function `φ : V → ℂ` on `W` agreeing with `f` on
`W \ S`. -/
def regLocus (f : V → ℂ) (S U : Set V) : Set V :=
  {p ∈ U | ∃ W ⊆ U, IsOpen W ∧ p ∈ W ∧
    ∃ φ : V → ℂ, AnalyticOnNhd ℂ φ W ∧ EqOn φ f (W \ S)}

/-- The **intrinsic singular locus** `U \ regLocus f S U`. -/
def intrinsicSingularLocus (f : V → ℂ) (S U : Set V) : Set V :=
  U \ regLocus f S U

/-- The **canonical regularization** of `f : V → ℂ` on `U` off `S`, choosing a local analytic
extension at each point of `regLocus f S U` and keeping `f` outside `regLocus f S U`. -/
def regularize (f : V → ℂ) (S U : Set V) (p : V) : ℂ :=
  by
    classical
    exact if hp : p ∈ regLocus f S U then hp.2.choose_spec.2.2.2.choose p else f p

/-- `regLocus f S U` is a subset of `U`. -/
theorem regLocus_subset (f : V → ℂ) (S U : Set V) : regLocus f S U ⊆ U :=
  fun _ hp ↦ hp.1

/-- `regLocus f S U` is open in `V`. -/
theorem isOpen_regLocus (f : V → ℂ) (S U : Set V) : IsOpen (regLocus f S U) := by
  rw [isOpen_iff_forall_mem_open]
  intro p ⟨hpU, W, hWU, hWo, hpW, φ, hφ, heq⟩
  refine ⟨W, fun z hz ↦ ⟨hWU hz, W, hWU, hWo, hz, φ, hφ, heq⟩, hWo, hpW⟩

/-- `intrinsicSingularLocus f S U` is a subset of `U`. -/
theorem intrinsicSingularLocus_subset_domain (f : V → ℂ) (S U : Set V) :
    intrinsicSingularLocus f S U ⊆ U :=
  Set.sdiff_subset

/-- Characterization of membership in `regLocus f S U`. -/
theorem mem_regLocus_iff {f : V → ℂ} {S U : Set V} {p : V} :
    p ∈ regLocus f S U ↔
      p ∈ U ∧ ∃ W ⊆ U, IsOpen W ∧ p ∈ W ∧
        ∃ φ : V → ℂ, AnalyticOnNhd ℂ φ W ∧ EqOn φ f (W \ S) := Iff.rfl

/-- Characterization of membership in `intrinsicSingularLocus f S U`. -/
theorem mem_intrinsicSingularLocus_iff {f : V → ℂ} {S U : Set V} {p : V} :
    p ∈ intrinsicSingularLocus f S U ↔ p ∈ U ∧ p ∉ regLocus f S U := Iff.rfl

/-- Complement of `intrinsicSingularLocus f S U` inside `U` equals `regLocus f S U`. -/
theorem sdiff_intrinsicSingularLocus_eq_regLocus (f : V → ℂ) (S U : Set V) :
    U \ intrinsicSingularLocus f S U = regLocus f S U := by
  ext z
  simp only [intrinsicSingularLocus, Set.mem_sdiff, not_and, not_not]
  exact ⟨fun ⟨hzU, h⟩ ↦ h hzU, fun hz ↦ ⟨hz.1, fun _ ↦ hz⟩⟩

/-- `intrinsicSingularLocus f S U` is relatively closed in `U`. -/
theorem isOpen_sdiff_intrinsicSingularLocus (f : V → ℂ) (S U : Set V) :
    IsOpen (U \ intrinsicSingularLocus f S U) := by
  rw [sdiff_intrinsicSingularLocus_eq_regLocus]
  exact isOpen_regLocus f S U

/-- `intrinsicSingularLocus f S U` is contained in `S` whenever `f` is meromorphic on `U` off a
relatively closed set `S`. -/
theorem intrinsicSingularLocus_subset {f : V → ℂ} {S U : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U) (hS_closed : IsOpen (U \ S)) :
    intrinsicSingularLocus f S U ⊆ S := by
  intro p ⟨hpU, hp_not_reg⟩
  by_contra hpS
  exact hp_not_reg ⟨hpU, U \ S, Set.sdiff_subset, hS_closed, ⟨hpU, hpS⟩, f, hf.analyticOnNhd,
    fun _ _ ↦ rfl⟩

/-- If `S` has empty interior, then `regularize f S U` agrees with any local analytic witness
`(W, φ)` on all of `W`. -/
theorem regularize_eqOn_of_analyticOnNhd {f : V → ℂ} {S U W : Set V} {φ : V → ℂ}
    (hS_nd : interior S = ∅) (hWU : W ⊆ U) (hWo : IsOpen W)
    (hφ : AnalyticOnNhd ℂ φ W) (heq : EqOn φ f (W \ S)) :
    EqOn (regularize f S U) φ W := by
  intro z hzW
  have hz_reg : z ∈ regLocus f S U := ⟨hWU hzW, W, hWU, hWo, hzW, φ, hφ, heq⟩
  rw [regularize, dite_eq_left_of_eq_true (eq_true hz_reg)]
  let Wz := hz_reg.2.choose
  have hWz_spec := hz_reg.2.choose_spec
  let φz := hWz_spec.2.2.2.choose
  have hφz_spec := hWz_spec.2.2.2.choose_spec
  have hO_open : IsOpen (W ∩ Wz) := hWo.inter hWz_spec.2.1
  have hzO : z ∈ W ∩ Wz := ⟨hzW, hWz_spec.2.2.1⟩
  have hdense : W ∩ Wz ⊆ closure ((W ∩ Wz) \ S) :=
    subset_closure_sdiff_of_isOpen_of_interior_eq_empty hO_open hS_nd
  have heq_sdiff : EqOn φz φ ((W ∩ Wz) \ S) := fun w hw ↦ by
    have hw1 : w ∈ Wz \ S := ⟨hw.1.2, hw.2⟩
    have hw2 : w ∈ W \ S := ⟨hw.1.1, hw.2⟩
    exact (hφz_spec.2 hw1).trans (heq hw2).symm
  have heq_O : EqOn φz φ (W ∩ Wz) :=
    heq_sdiff.of_subset_closure (hφz_spec.1.continuousOn.mono inter_subset_right)
      (hφ.continuousOn.mono inter_subset_left) Set.sdiff_subset hdense
  exact heq_O hzO

/-- `regularize f S U` agrees with `f` on `U \ S` when `f` is meromorphic on `U` off a relatively
closed, nowhere-dense set `S`. -/
theorem regularize_eqOn_sdiff {f : V → ℂ} {S U : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U) (hS_closed : IsOpen (U \ S))
    (hS_nd : interior S = ∅) :
    EqOn (regularize f S U) f (U \ S) :=
  regularize_eqOn_of_analyticOnNhd hS_nd Set.sdiff_subset hS_closed hf.analyticOnNhd fun _ _ ↦ rfl

/-- `intrinsicSingularLocus f S U` has empty interior whenever `S` has empty interior and `U \ S`
is open. -/
theorem interior_intrinsicSingularLocus {f : V → ℂ} {S U : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U) (hS_closed : IsOpen (U \ S))
    (hS_nd : interior S = ∅) :
    interior (intrinsicSingularLocus f S U) = ∅ := by
  have hsub := intrinsicSingularLocus_subset hf hS_closed
  exact Set.eq_empty_of_subset_empty ((interior_mono hsub).trans hS_nd.le)

/-- `intrinsicSingularLocus f S U` has `μ`-measure zero whenever `μ S = 0` and `U \ S` is open. -/
theorem measure_intrinsicSingularLocus [MeasurableSpace V] {μ : Measure V}
    {f : V → ℂ} {S U : Set V} (hf : Complex.IsMeromorphicExtOn f S U)
    (hS_closed : IsOpen (U \ S)) (hS_null : μ S = 0) :
    μ (intrinsicSingularLocus f S U) = 0 :=
  measure_mono_null (intrinsicSingularLocus_subset hf hS_closed) hS_null

/-- `regularize f S U` is complex-analytic on `U \ intrinsicSingularLocus f S U`. -/
theorem analyticOnNhd_regularize {f : V → ℂ} {S U : Set V} (hS_nd : interior S = ∅) :
    AnalyticOnNhd ℂ (regularize f S U) (U \ intrinsicSingularLocus f S U) := by
  intro p hp
  have hp_reg : p ∈ regLocus f S U := by
    simp only [intrinsicSingularLocus, Set.mem_sdiff, not_and, not_not] at hp
    exact hp.2 hp.1
  rcases hp_reg with ⟨_, W, hWU, hWo, hpW, φ, hφ, heq⟩
  have hEq : EqOn (regularize f S U) φ W :=
    regularize_eqOn_of_analyticOnNhd hS_nd hWU hWo hφ heq
  exact (hφ p hpW).congr (hEq.eventuallyEq_of_mem (hWo.mem_nhds hpW)).symm

/-- On any open ball `Metric.ball p r ⊆ U` carrying a local quotient representation `h * f = g` off
`S`, the intrinsic singular locus inside the ball is contained in `{h = 0}` and `h * f^reg = g` on
the ball off `intrinsicSingularLocus`. -/
theorem intrinsicSingularLocus_inter_ball_subset_zeroSet {f g h : V → ℂ} {S U : Set V} {p : V}
    {r : ℝ} (hS_nd : interior S = ∅) (hball : Metric.ball p r ⊆ U)
    (hg : AnalyticOnNhd ℂ g (Metric.ball p r)) (hh : AnalyticOnNhd ℂ h (Metric.ball p r))
    (hq : ∃ q ∈ Metric.ball p r, h q ≠ 0)
    (heq : ∀ z ∈ Metric.ball p r \ S, h z * f z = g z) :
    intrinsicSingularLocus f S U ∩ Metric.ball p r ⊆ {z ∈ Metric.ball p r | h z = 0} ∧
      ∀ z ∈ Metric.ball p r \ intrinsicSingularLocus f S U,
        h z * regularize f S U z = g z := by
  let W := {z ∈ Metric.ball p r | h z ≠ 0}
  have hWo : IsOpen W := hh.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
  have hWU : W ⊆ U := (Set.sep_subset _ _).trans hball
  have hq_an : AnalyticOnNhd ℂ (fun z ↦ g z / h z) W := fun z hz ↦
    (hg z hz.1).div (hh z hz.1) hz.2
  have hq_eq : EqOn (fun z ↦ g z / h z) f (W \ S) := fun z ⟨hzW, hzS⟩ ↦ by
    have hmul := heq z ⟨hzW.1, hzS⟩
    exact div_eq_of_eq_mul hzW.2 (by rw [← hmul, mul_comm])
  have hW_sub_reg : W ⊆ regLocus f S U := fun z hzW ↦
    ⟨hWU hzW, W, hWU, hWo, hzW, fun w ↦ g w / h w, hq_an, hq_eq⟩
  have hSig_sub :
      intrinsicSingularLocus f S U ∩ Metric.ball p r ⊆ {z ∈ Metric.ball p r | h z = 0} := by
    rintro z ⟨⟨_, hz_not_reg⟩, hz_ball⟩
    refine ⟨hz_ball, ?_⟩
    by_contra hz_ne
    exact hz_not_reg (hW_sub_reg ⟨hz_ball, hz_ne⟩)
  refine ⟨hSig_sub, fun z ⟨hz_ball, hz_not_Sig⟩ ↦ ?_⟩
  have hO_eq : Metric.ball p r \ intrinsicSingularLocus f S U =
      Metric.ball p r ∩ (U \ intrinsicSingularLocus f S U) := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hball hw1, hw2⟩, fun ⟨hw1, _, hw2⟩ ↦ ⟨hw1, hw2⟩⟩
  have hO_open : IsOpen (Metric.ball p r \ intrinsicSingularLocus f S U) := by
    rw [hO_eq]
    exact isOpen_ball.inter (isOpen_sdiff_intrinsicSingularLocus f S U)
  have hZ_int : interior {z ∈ Metric.ball p r | h z = 0} = ∅ :=
    zeroSet_interior_eq_empty hh (convex_ball p r).isPreconnected hq
  have hW_eq : W = (Metric.ball p r \ intrinsicSingularLocus f S U) \
      {z ∈ Metric.ball p r | h z = 0} := by
    ext w
    simp only [W, Set.mem_sep_iff, Set.mem_sdiff, not_and]
    constructor
    · intro ⟨hw_ball, hw_ne⟩
      refine ⟨⟨hw_ball, fun hwSig ↦ hw_ne (hSig_sub ⟨hwSig, hw_ball⟩).2⟩, fun _ ↦ hw_ne⟩
    · rintro ⟨⟨hw_ball, _⟩, hne⟩
      exact ⟨hw_ball, fun h0 ↦ hne hw_ball h0⟩
  have hdense : Metric.ball p r \ intrinsicSingularLocus f S U ⊆ closure W := by
    rw [hW_eq]
    exact subset_closure_sdiff_of_isOpen_of_interior_eq_empty hO_open hZ_int
  have hreg_an : AnalyticOnNhd ℂ (regularize f S U)
      (Metric.ball p r \ intrinsicSingularLocus f S U) :=
    (analyticOnNhd_regularize hS_nd).mono (fun w ⟨hw1, hw2⟩ ↦ ⟨hball hw1, hw2⟩)
  have hmul_cont : ContinuousOn (fun w ↦ h w * regularize f S U w)
      (Metric.ball p r \ intrinsicSingularLocus f S U) :=
    (hh.continuousOn.mono Set.sdiff_subset).mul hreg_an.continuousOn
  have hg_cont : ContinuousOn g (Metric.ball p r \ intrinsicSingularLocus f S U) :=
    hg.continuousOn.mono Set.sdiff_subset
  have hEqW : EqOn (fun w ↦ h w * regularize f S U w) g W := fun w hwW ↦ by
    have hreg_w : regularize f S U w = g w / h w :=
      regularize_eqOn_of_analyticOnNhd hS_nd hWU hWo hq_an hq_eq hwW
    dsimp only
    rw [hreg_w, mul_div_cancel₀ _ hwW.2]
  have hEqO : EqOn (fun w ↦ h w * regularize f S U w) g
      (Metric.ball p r \ intrinsicSingularLocus f S U) :=
    hEqW.of_subset_closure hmul_cont hg_cont (fun w hwW ↦
      ⟨hwW.1, fun hwSig ↦ hwW.2 (hSig_sub ⟨hwSig, hwW.1⟩).2⟩) hdense
  exact hEqO ⟨hz_ball, hz_not_Sig⟩

/-- `regularize f S U` is `Complex.IsMeromorphicExtOn` on `U` off `intrinsicSingularLocus f S U`
whenever `f` is meromorphic on `U` off a nowhere-dense set `S`. -/
theorem isMeromorphicExtOn_regularize {f : V → ℂ} {S U : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U) (hS_nd : interior S = ∅) :
    Complex.IsMeromorphicExtOn (regularize f S U) (intrinsicSingularLocus f S U) U := by
  refine ⟨analyticOnNhd_regularize hS_nd, fun p hpU ↦ ?_⟩
  rcases hf.2 p hpU with ⟨_, r, hr, hball, g, h, hg, hh, hq, heq⟩
  refine ⟨hpU, r, hr, hball, g, h, hg, hh, hq, ?_⟩
  exact (intrinsicSingularLocus_inter_ball_subset_zeroSet hS_nd hball hg hh hq heq).2

end Regularization

/-! ### Meromorphic Identity Principle -/

section MeromorphicIdentity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Meromorphic identity principle on connected open sets**: if `f₁` and `f₂` are meromorphic on
a connected open set `Ω` off relatively closed, nowhere-dense singular sets `S₁, S₂ ⊆ Ω`, and
agree on `W \ (S₁ ∪ S₂)` for some nonempty open set `W ⊆ Ω`, then `f₁ = f₂` on `Ω \ (S₁ ∪ S₂)`. -/
theorem eqOn_of_isMeromorphicExtOn_of_isConnected {Ω W S₁ S₂ : Set V} {f₁ f₂ : V → ℂ}
    (hΩc : IsPreconnected Ω)
    (_hS₁_sub : S₁ ⊆ Ω) (hS₁_closed : IsOpen (Ω \ S₁)) (hS₁_nd : interior S₁ = ∅)
    (hS₂_sub : S₂ ⊆ Ω) (hS₂_closed : IsOpen (Ω \ S₂)) (hS₂_nd : interior S₂ = ∅)
    (hf₁ : Complex.IsMeromorphicExtOn f₁ S₁ Ω) (hf₂ : Complex.IsMeromorphicExtOn f₂ S₂ Ω)
    (hWo : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (heq : EqOn f₁ f₂ (W \ (S₁ ∪ S₂))) :
    EqOn f₁ f₂ (Ω \ (S₁ ∪ S₂)) := by
  have hS_nd : interior (S₁ ∪ S₂) = ∅ :=
    interior_union_eq_empty_of_isOpen_sdiff hS₁_closed hS₂_sub hS₁_nd hS₂_nd
  have hS_closed : IsOpen (Ω \ (S₁ ∪ S₂)) := by
    have heq_set : Ω \ (S₁ ∪ S₂) = (Ω \ S₁) ∩ (Ω \ S₂) := by
      ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨hΩ, hS⟩ ↦ ⟨⟨hΩ, fun h ↦ hS (Or.inl h)⟩, ⟨hΩ, fun h ↦ hS (Or.inr h)⟩⟩,
        fun ⟨⟨hΩ, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hΩ, by rintro (h | h) <;> contradiction⟩⟩
    rw [heq_set]
    exact hS₁_closed.inter hS₂_closed
  let A : Set V := {p ∈ Ω | ∃ U ⊆ Ω, IsOpen U ∧ p ∈ U ∧ EqOn f₁ f₂ (U \ (S₁ ∪ S₂))}
  have hAo : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hpΩ, U, hUΩ, hUo, hpU, hUeq⟩
    exact ⟨U, fun z hz ↦ ⟨hUΩ hz, U, hUΩ, hUo, hz, hUeq⟩, hUo, hpU⟩
  have hWA : W ⊆ A := fun p hpW ↦ ⟨hWΩ hpW, W, hWΩ, hWo, hpW, heq⟩
  have hΩ_diff_Ao : IsOpen (Ω \ A) := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hpΩ, hp_not_A⟩
    rcases hf₁.2 p hpΩ with ⟨_, r₁, hr₁, hball₁, g₁, h₁, hg₁, hh₁, hq₁, heq₁⟩
    rcases hf₂.2 p hpΩ with ⟨_, r₂, hr₂, hball₂, g₂, h₂, hg₂, hh₂, hq₂, heq₂⟩
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    have hball_sub₁ : Metric.ball p r ⊆ Metric.ball p r₁ :=
      Metric.ball_subset_ball (min_le_left r₁ r₂)
    have hball_sub₂ : Metric.ball p r ⊆ Metric.ball p r₂ :=
      Metric.ball_subset_ball (min_le_right r₁ r₂)
    have hballΩ : Metric.ball p r ⊆ Ω := hball_sub₁.trans hball₁
    have hg₁' : AnalyticOnNhd ℂ g₁ (Metric.ball p r) := hg₁.mono hball_sub₁
    have hh₁' : AnalyticOnNhd ℂ h₁ (Metric.ball p r) := hh₁.mono hball_sub₁
    have hg₂' : AnalyticOnNhd ℂ g₂ (Metric.ball p r) := hg₂.mono hball_sub₂
    have hh₂' : AnalyticOnNhd ℂ h₂ (Metric.ball p r) := hh₂.mono hball_sub₂
    have hq₁' : ∃ q ∈ Metric.ball p r, h₁ q ≠ 0 :=
      exists_ne_zero_of_isPreconnected hh₁ (convex_ball p r₁).isPreconnected hq₁ isOpen_ball
        (nonempty_ball.mpr hr) hball_sub₁
    have hq₂' : ∃ q ∈ Metric.ball p r, h₂ q ≠ 0 :=
      exists_ne_zero_of_isPreconnected hh₂ (convex_ball p r₂).isPreconnected hq₂ isOpen_ball
        (nonempty_ball.mpr hr) hball_sub₂
    have hball_disj : Disjoint (Metric.ball p r) A := by
      rw [Set.disjoint_iff]
      rintro q ⟨hq_ball, hqΩ, U, hUΩ, hUo, hqU, hUeq⟩
      let U' := Metric.ball p r ∩ U
      have hU'o : IsOpen U' := isOpen_ball.inter hUo
      have hdenseU' : U' ⊆ closure (U' \ (S₁ ∪ S₂)) :=
        subset_closure_sdiff_of_isOpen_of_interior_eq_empty hU'o hS_nd
      have hcross_U's : EqOn (fun z ↦ h₁ z * g₂ z) (fun z ↦ h₂ z * g₁ z) (U' \ (S₁ ∪ S₂)) := by
        intro z ⟨⟨hz_ball, hzU⟩, hzS⟩
        have hzS₁ : z ∉ S₁ := fun h ↦ hzS (Or.inl h)
        have hzS₂ : z ∉ S₂ := fun h ↦ hzS (Or.inr h)
        have h1 : h₁ z * f₁ z = g₁ z := heq₁ z ⟨hball_sub₁ hz_ball, hzS₁⟩
        have h2 : h₂ z * f₂ z = g₂ z := heq₂ z ⟨hball_sub₂ hz_ball, hzS₂⟩
        have hf12 : f₁ z = f₂ z := hUeq ⟨hzU, hzS⟩
        calc
          h₁ z * g₂ z = h₁ z * (h₂ z * f₂ z) := by rw [h2]
          _ = h₂ z * (h₁ z * f₁ z) := by rw [hf12]; ring
          _ = h₂ z * g₁ z := by rw [h1]
      have hcross_U' : EqOn (fun z ↦ h₁ z * g₂ z) (fun z ↦ h₂ z * g₁ z) U' :=
        hcross_U's.of_subset_closure
          ((hh₁'.continuousOn.mono inter_subset_left).mul
            (hg₂'.continuousOn.mono inter_subset_left))
          ((hh₂'.continuousOn.mono inter_subset_left).mul
            (hg₁'.continuousOn.mono inter_subset_left))
          Set.sdiff_subset hdenseU'
      have hcross_ball : EqOn (fun z ↦ h₁ z * g₂ z) (fun z ↦ h₂ z * g₁ z) (Metric.ball p r) := by
        have han₁ : AnalyticOnNhd ℂ (fun z ↦ h₁ z * g₂ z) (Metric.ball p r) := hh₁'.mul hg₂'
        have han₂ : AnalyticOnNhd ℂ (fun z ↦ h₂ z * g₁ z) (Metric.ball p r) := hh₂'.mul hg₁'
        exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ (convex_ball p r).isPreconnected
          hq_ball (hcross_U'.eventuallyEq_of_mem (hU'o.mem_nhds ⟨hq_ball, hqU⟩))
      let B_sdiff := Metric.ball p r \ (S₁ ∪ S₂)
      let B_good := {z ∈ B_sdiff | h₁ z ≠ 0 ∧ h₂ z ≠ 0}
      have hB_sdiff_o : IsOpen B_sdiff := by
        have heq_b : B_sdiff = Metric.ball p r ∩ (Ω \ (S₁ ∪ S₂)) := by
          ext z
          simp only [B_sdiff, Set.mem_sdiff, Set.mem_inter_iff]
          exact ⟨fun ⟨hb, hs⟩ ↦ ⟨hb, hballΩ hb, hs⟩, fun ⟨hb, _, hs⟩ ↦ ⟨hb, hs⟩⟩
        rw [heq_b]
        exact isOpen_ball.inter hS_closed
      have hZ₁_int : interior {z ∈ Metric.ball p r | h₁ z = 0} = ∅ :=
        zeroSet_interior_eq_empty hh₁' (convex_ball p r).isPreconnected hq₁'
      have hZ₂_int : interior {z ∈ Metric.ball p r | h₂ z = 0} = ∅ :=
        zeroSet_interior_eq_empty hh₂' (convex_ball p r).isPreconnected hq₂'
      have hZ₁₂_int :
          interior ({z ∈ Metric.ball p r | h₁ z = 0} ∪ {z ∈ Metric.ball p r | h₂ z = 0}) = ∅ := by
        refine interior_union_eq_empty_of_isOpen_sdiff ?_ (Set.sep_subset _ _) hZ₁_int hZ₂_int
        have heq_o :
            Metric.ball p r \ {z ∈ Metric.ball p r | h₁ z = 0} =
              {z ∈ Metric.ball p r | h₁ z ≠ 0} := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_sep_iff]
          exact ⟨fun ⟨hb, h⟩ ↦ ⟨hb, fun h0 ↦ h ⟨hb, h0⟩⟩, fun ⟨hb, h⟩ ↦ ⟨hb, fun h0 ↦ h h0.2⟩⟩
        rw [heq_o]
        exact hh₁'.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne
      have hB_good_eq : B_good = B_sdiff \
          ({z ∈ Metric.ball p r | h₁ z = 0} ∪ {z ∈ Metric.ball p r | h₂ z = 0}) := by
        ext z
        simp only [B_good, B_sdiff, Set.mem_sep_iff, Set.mem_sdiff, Set.mem_union]
        exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨hz, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> contradiction⟩,
          fun ⟨hz, h⟩ ↦ ⟨hz, fun h1 ↦ h (Or.inl ⟨hz.1, h1⟩), fun h2 ↦ h (Or.inr ⟨hz.1, h2⟩)⟩⟩
      have hdense_B : B_sdiff ⊆ closure B_good := by
        rw [hB_good_eq]
        exact subset_closure_sdiff_of_isOpen_of_interior_eq_empty hB_sdiff_o hZ₁₂_int
      have hf_good : EqOn f₁ f₂ B_good := fun z ⟨⟨hz_ball, hzS⟩, hz₁, hz₂⟩ ↦ by
        have hzS₁ : z ∉ S₁ := fun h ↦ hzS (Or.inl h)
        have hzS₂ : z ∉ S₂ := fun h ↦ hzS (Or.inr h)
        have h1 : h₁ z * f₁ z = g₁ z := heq₁ z ⟨hball_sub₁ hz_ball, hzS₁⟩
        have h2 : h₂ z * f₂ z = g₂ z := heq₂ z ⟨hball_sub₂ hz_ball, hzS₂⟩
        have hcr : h₁ z * g₂ z = h₂ z * g₁ z := hcross_ball hz_ball
        have hprod : h₁ z * h₂ z * f₁ z = h₁ z * h₂ z * f₂ z := by
          calc
            h₁ z * h₂ z * f₁ z = h₂ z * (h₁ z * f₁ z) := by ring
            _ = h₂ z * g₁ z := by rw [h1]
            _ = h₁ z * g₂ z := hcr.symm
            _ = h₁ z * (h₂ z * f₂ z) := by rw [h2]
            _ = h₁ z * h₂ z * f₂ z := by ring
        exact mul_left_cancel₀ (mul_ne_zero hz₁ hz₂) hprod
      have hf₁_cont : ContinuousOn f₁ B_sdiff :=
        (hf₁.analyticOnNhd.mono (show B_sdiff ⊆ Ω \ S₁ from
          fun z hz ↦ ⟨hballΩ hz.1, fun h ↦ hz.2 (Or.inl h)⟩)).continuousOn
      have hf₂_cont : ContinuousOn f₂ B_sdiff :=
        (hf₂.analyticOnNhd.mono (show B_sdiff ⊆ Ω \ S₂ from
          fun z hz ↦ ⟨hballΩ hz.1, fun h ↦ hz.2 (Or.inr h)⟩)).continuousOn
      have hf_B : EqOn f₁ f₂ B_sdiff :=
        hf_good.of_subset_closure hf₁_cont hf₂_cont (Set.sep_subset _ _) hdense_B
      exact hp_not_A ⟨hpΩ, Metric.ball p r, hballΩ, isOpen_ball, Metric.mem_ball_self hr, hf_B⟩
    refine ⟨Metric.ball p r, fun z hz_ball ↦ ⟨hballΩ hz_ball, fun hzA ↦ ?_⟩,
      isOpen_ball, Metric.mem_ball_self hr⟩
    exact Set.disjoint_left.mp hball_disj hz_ball hzA
  have hΩ_sub : Ω ⊆ A ∪ (Ω \ A) := fun z hz ↦ by
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · exact Or.inr ⟨hz, hzA⟩
  have hdisj : Ω ∩ (A ∩ (Ω \ A)) = ∅ := by ext z; simp
  have hΩ_not_sdiff : ¬ (Ω ∩ (Ω \ A)).Nonempty := by
    rintro ⟨z, hzΩ, hz_diff⟩
    obtain ⟨w, hwW⟩ := hWne
    have hinter := hΩc A (Ω \ A) hAo hΩ_diff_Ao hΩ_sub ⟨w, hWΩ hwW, hWA hwW⟩ ⟨z, hzΩ, hz_diff⟩
    rw [hdisj] at hinter
    exact hinter.ne_empty rfl
  intro z ⟨hzΩ, hzS⟩
  have hzA : z ∈ A := by
    by_contra hz_not_A
    exact hΩ_not_sdiff ⟨z, hzΩ, hzΩ, hz_not_A⟩
  rcases hzA with ⟨_, U, _, _, hzU, hUeq⟩
  exact hUeq ⟨hzU, hzS⟩

end MeromorphicIdentity

/-! ### Path-Connectedness off Local Analytic Zero Loci -/

section ComplementConnected

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Path-connectedness off subsets of local analytic zero loci**: if `D ⊆ V` is a nonempty
connected open set and `Z ⊆ D` is relatively closed in `D` and locally contained in zero sets of
locally nonvanishing analytic functions, then `D \ Z` is nonempty, open, dense in `D`, and
path-connected (hence connected). -/
theorem isPathConnected_sdiff_of_local_analytic_zero {D Z : Set V}
    (_hDo : IsOpen D) (hDconn : IsConnected D) (_hZ_sub : Z ⊆ D) (hZ_closed : IsOpen (D \ Z))
    (hZ_loc : ∀ p ∈ D, ∃ r > 0, Metric.ball p r ⊆ D ∧ ∃ φ : V → ℂ,
      AnalyticOnNhd ℂ φ (Metric.ball p r) ∧ (∃ q ∈ Metric.ball p r, φ q ≠ 0) ∧
        Z ∩ Metric.ball p r ⊆ {z ∈ Metric.ball p r | φ z = 0}) :
    (D \ Z).Nonempty ∧ IsOpen (D \ Z) ∧ D ⊆ closure (D \ Z) ∧ IsPathConnected (D \ Z) := by
  have hdense_ball : ∀ p ∈ D, ∃ r > 0, Metric.ball p r ⊆ D ∧
      Metric.ball p r ⊆ closure (Metric.ball p r \ Z) ∧
      (Metric.ball p r \ Z).Nonempty ∧ IsPathConnected (Metric.ball p r \ Z) := by
    intro p hpD
    rcases hZ_loc p hpD with ⟨r, hr, hball, φ, hφ, hq, hZ_ball⟩
    have hZ_int : interior {z ∈ Metric.ball p r | φ z = 0} = ∅ :=
      zeroSet_interior_eq_empty hφ (convex_ball p r).isPreconnected hq
    have hball_dense : Metric.ball p r ⊆ closure (Metric.ball p r \ Z) := by
      have h1 : Metric.ball p r ⊆ closure (Metric.ball p r \ {z ∈ Metric.ball p r | φ z = 0}) :=
        subset_closure_sdiff_of_isOpen_of_interior_eq_empty isOpen_ball hZ_int
      refine h1.trans (closure_mono ?_)
      rintro z ⟨hz_ball, hz_not_zero⟩
      exact ⟨hz_ball, fun hzZ ↦ hz_not_zero (hZ_ball ⟨hzZ, hz_ball⟩)⟩
    have hball_ne : (Metric.ball p r \ Z).Nonempty := by
      obtain ⟨q', hq'_ball, hq'_ne⟩ := hq
      exact ⟨q', hq'_ball, fun hq'Z ↦ hq'_ne (hZ_ball ⟨hq'Z, hq'_ball⟩).2⟩
    have hball_sdiff_open : IsOpen (Metric.ball p r \ Z) := by
      have heq : Metric.ball p r \ Z = Metric.ball p r ∩ (D \ Z) := by
        ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨hb, hz⟩ ↦ ⟨hb, hball hb, hz⟩, fun ⟨hb, _, hz⟩ ↦ ⟨hb, hz⟩⟩
      rw [heq]
      exact isOpen_ball.inter hZ_closed
    have hball_joined : ∀ a ∈ Metric.ball p r \ Z, ∀ b ∈ Metric.ball p r \ Z,
        JoinedIn (Metric.ball p r \ Z) a b := by
      intro a ha b hb
      rcases Metric.isOpen_iff.mp hball_sdiff_open a ha with ⟨εa, hεa, hball_a⟩
      rcases Metric.isOpen_iff.mp hball_sdiff_open b hb with ⟨εb, hεb, hball_b⟩
      obtain ⟨a', ha', hφa'⟩ := exists_ne_zero_of_isPreconnected hφ
        (convex_ball p r).isPreconnected hq isOpen_ball (nonempty_ball.mpr hεa)
        (hball_a.trans Set.sdiff_subset)
      obtain ⟨b', hb', hφb'⟩ := exists_ne_zero_of_isPreconnected hφ
        (convex_ball p r).isPreconnected hq isOpen_ball (nonempty_ball.mpr hεb)
        (hball_b.trans Set.sdiff_subset)
      have hjoin_a : JoinedIn (Metric.ball p r \ Z) a a' :=
        ((convex_ball a εa).isPathConnected (nonempty_ball.mpr hεa)).joinedIn a
          (Metric.mem_ball_self hεa) a' ha' |>.mono hball_a
      have hjoin_b : JoinedIn (Metric.ball p r \ Z) b' b :=
        ((convex_ball b εb).isPathConnected (nonempty_ball.mpr hεb)).joinedIn b' hb' b
          (Metric.mem_ball_self hεb) |>.mono hball_b
      let γ : ℂ → V := fun t ↦ a' + t • (b' - a')
      let Ω₁ : Set ℂ := γ ⁻¹' Metric.ball p r
      have hΩ₁_open : IsOpen Ω₁ := isOpen_ball.preimage (by fun_prop)
      have hΩ₁_conv : Convex ℝ Ω₁ := by
        intro t₁ ht₁ t₂ ht₂ c d hc hd hcd
        change γ (c • t₁ + d • t₂) ∈ Metric.ball p r
        have hγ_conv : γ (c • t₁ + d • t₂) = c • γ t₁ + d • γ t₂ := by
          simp only [γ, add_smul, smul_assoc, smul_add]
          rw [add_add_add_comm, ← add_smul c d a', hcd, one_smul]
        rw [hγ_conv]
        exact (convex_ball p r) ht₁ ht₂ hc hd hcd
      have h0_mem : (0 : ℂ) ∈ Ω₁ := by simpa [Ω₁, γ] using (hball_a ha').1
      have h1_mem : (1 : ℂ) ∈ Ω₁ := by simpa [Ω₁, γ] using (hball_b hb').1
      have hcomp_an : AnalyticOnNhd ℂ (fun t ↦ φ (γ t)) Ω₁ := fun t ht ↦
        (hφ _ ht).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      let C₁ : Set ℂ := {t ∈ Ω₁ | φ (γ t) = 0}
      have hC₁_count : C₁.Countable :=
        zeroSet_countable hcomp_an hΩ₁_conv.isPreconnected
          ⟨0, h0_mem, by simpa [γ] using hφa'⟩
      have hΩ₁_pc : IsPathConnected (Ω₁ \ C₁) :=
        Complex.isPathConnected_convex_diff_countable hΩ₁_open hΩ₁_conv ⟨0, h0_mem⟩ hC₁_count
      have h0_sdiff : (0 : ℂ) ∈ Ω₁ \ C₁ :=
        ⟨h0_mem, fun h ↦ hφa' (by simpa [C₁, γ] using h.2)⟩
      have h1_sdiff : (1 : ℂ) ∈ Ω₁ \ C₁ :=
        ⟨h1_mem, fun h ↦ hφb' (by simpa [C₁, γ] using h.2)⟩
      have hjoin_01 : JoinedIn (Ω₁ \ C₁) 0 1 := hΩ₁_pc.joinedIn 0 h0_sdiff 1 h1_sdiff
      have hjoin_ab' : JoinedIn (γ '' (Ω₁ \ C₁)) (γ 0) (γ 1) :=
        hjoin_01.map (by fun_prop : Continuous γ).continuousOn
      simp only [γ, zero_smul, add_zero, one_smul, add_sub_cancel] at hjoin_ab'
      have hjoin_ab : JoinedIn (Metric.ball p r \ Z) a' b' := by
        refine hjoin_ab'.mono ?_
        rintro _ ⟨t, ⟨htΩ₁, htC₁⟩, rfl⟩
        refine ⟨htΩ₁, fun hZ ↦ htC₁ ⟨htΩ₁, (hZ_ball ⟨hZ, htΩ₁⟩).2⟩⟩
      exact (hjoin_a.trans hjoin_ab).trans hjoin_b
    obtain ⟨x₀, hx₀⟩ := hball_ne
    exact ⟨r, hr, hball, hball_dense, ⟨x₀, hx₀⟩, ⟨x₀, hx₀, fun y hy ↦ hball_joined x₀ hx₀ y hy⟩⟩
  obtain ⟨p₀, hp₀D⟩ := hDconn.nonempty
  rcases hdense_ball p₀ hp₀D with ⟨r₀, hr₀, hball₀, _, hball₀_ne, _⟩
  obtain ⟨x₀, hx₀_ball, hx₀_not_Z⟩ := hball₀_ne
  have hx₀_sdiff : x₀ ∈ D \ Z := ⟨hball₀ hx₀_ball, hx₀_not_Z⟩
  have hD_dense : D ⊆ closure (D \ Z) := fun p hpD ↦ by
    rcases hdense_ball p hpD with ⟨r, hr, hball, hball_dense, _⟩
    have hp_cl : p ∈ closure (Metric.ball p r \ Z) := hball_dense (Metric.mem_ball_self hr)
    exact closure_mono (show Metric.ball p r \ Z ⊆ D \ Z from fun z hz ↦ ⟨hball hz.1, hz.2⟩)
      hp_cl
  let C : Set V := {y ∈ D \ Z | JoinedIn (D \ Z) x₀ y}
  let U₁ : Set V := {p ∈ D | ∃ W ⊆ D, IsOpen W ∧ p ∈ W ∧ W \ Z ⊆ C}
  let U₂ : Set V := {p ∈ D | ∃ W ⊆ D, IsOpen W ∧ p ∈ W ∧ Disjoint (W \ Z) C}
  have hU₁o : IsOpen U₁ := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hpD, W, hWD, hWo, hpW, hWC⟩
    exact ⟨W, fun z hz ↦ ⟨hWD hz, W, hWD, hWo, hz, hWC⟩, hWo, hpW⟩
  have hU₂o : IsOpen U₂ := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hpD, W, hWD, hWo, hpW, hWdisj⟩
    exact ⟨W, fun z hz ↦ ⟨hWD hz, W, hWD, hWo, hz, hWdisj⟩, hWo, hpW⟩
  have hx₀U₁ : x₀ ∈ U₁ := by
    rcases hdense_ball x₀ hx₀_sdiff.1 with ⟨r, hr, hball, _, _, hpc⟩
    refine ⟨hx₀_sdiff.1, Metric.ball x₀ r, hball, isOpen_ball, Metric.mem_ball_self hr, ?_⟩
    intro y hy
    have hxy : JoinedIn (Metric.ball x₀ r \ Z) x₀ y :=
      hpc.joinedIn x₀ ⟨Metric.mem_ball_self hr, hx₀_sdiff.2⟩ y hy
    exact ⟨⟨hball hy.1, hy.2⟩, hxy.mono (fun z hz ↦ ⟨hball hz.1, hz.2⟩)⟩
  have hD_sub : D ⊆ U₁ ∪ U₂ := fun p hpD ↦ by
    rcases hdense_ball p hpD with ⟨r, hr, hball, _, ⟨q, hq_ball, hqZ⟩, hpc⟩
    by_cases hqC : q ∈ C
    · refine Or.inl ⟨hpD, Metric.ball p r, hball, isOpen_ball, Metric.mem_ball_self hr, ?_⟩
      intro y hy
      have hqy : JoinedIn (Metric.ball p r \ Z) q y := hpc.joinedIn q ⟨hq_ball, hqZ⟩ y hy
      exact ⟨⟨hball hy.1, hy.2⟩, hqC.2.trans (hqy.mono fun z hz ↦ ⟨hball hz.1, hz.2⟩)⟩
    · refine Or.inr ⟨hpD, Metric.ball p r, hball, isOpen_ball, Metric.mem_ball_self hr, ?_⟩
      rw [Set.disjoint_iff]
      rintro y ⟨hy, hyC⟩
      have hyq : JoinedIn (Metric.ball p r \ Z) y q := hpc.joinedIn y hy q ⟨hq_ball, hqZ⟩
      exact hqC ⟨⟨hball hq_ball, hqZ⟩, hyC.2.trans (hyq.mono fun z hz ↦ ⟨hball hz.1, hz.2⟩)⟩
  have hdisj_U : D ∩ (U₁ ∩ U₂) = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hpD, ⟨_, W₁, hW₁D, hW₁o, hpW₁, hW₁C⟩, ⟨_, W₂, hW₂D, hW₂o, hpW₂, hW₂disj⟩⟩
    rcases Metric.isOpen_iff.mp (hW₁o.inter hW₂o) p ⟨hpW₁, hpW₂⟩ with ⟨δ, hδ, hδ_sub⟩
    have hp_cl : p ∈ closure (D \ Z) := hD_dense hpD
    obtain ⟨y, hy_sdiff, hy_ball⟩ := Metric.mem_closure_iff.mp hp_cl δ hδ
    have hyW : y ∈ W₁ ∩ W₂ := hδ_sub (mem_ball_comm.mp hy_ball)
    have hyC : y ∈ C := hW₁C ⟨hyW.1, hy_sdiff.2⟩
    exact Set.disjoint_left.mp hW₂disj ⟨hyW.2, hy_sdiff.2⟩ hyC
  have hD_sub_U₁ : D ⊆ U₁ := fun p hpD ↦ by
    rcases hD_sub hpD with hp1 | hp2
    · exact hp1
    · exfalso
      have hinter := hDconn.isPreconnected U₁ U₂ hU₁o hU₂o hD_sub ⟨x₀, hx₀_sdiff.1, hx₀U₁⟩
        ⟨p, hpD, hp2⟩
      rw [hdisj_U] at hinter
      exact hinter.ne_empty rfl
  have hpc_all : IsPathConnected (D \ Z) := by
    refine ⟨x₀, hx₀_sdiff, fun y hy ↦ ?_⟩
    rcases hD_sub_U₁ hy.1 with ⟨_, W, _, _, hyW, hWC⟩
    exact (hWC ⟨hyW, hy.2⟩).2
  exact ⟨⟨x₀, hx₀_sdiff⟩, hZ_closed, hD_dense, hpc_all⟩

/-- Connectedness corollary of `isPathConnected_sdiff_of_local_analytic_zero`. -/
theorem isConnected_sdiff_of_local_analytic_zero {D Z : Set V}
    (hDo : IsOpen D) (hDconn : IsConnected D) (hZ_sub : Z ⊆ D) (hZ_closed : IsOpen (D \ Z))
    (hZ_loc : ∀ p ∈ D, ∃ r > 0, Metric.ball p r ⊆ D ∧ ∃ φ : V → ℂ,
      AnalyticOnNhd ℂ φ (Metric.ball p r) ∧ (∃ q ∈ Metric.ball p r, φ q ≠ 0) ∧
        Z ∩ Metric.ball p r ⊆ {z ∈ Metric.ball p r | φ z = 0}) :
    IsConnected (D \ Z) :=
  (isPathConnected_sdiff_of_local_analytic_zero
    hDo hDconn hZ_sub hZ_closed hZ_loc).2.2.2.isConnected

end ComplementConnected

/-! ### Sheaf-Free Gluing of Compatible Meromorphic Functions -/

section Gluing

/-- **Sheaf-free gluing of compatible meromorphic functions**: any compatible family of functions
`f α` meromorphic on open sets `U α` off relatively closed, nowhere-dense, `μ`-null sets `S α`
glues to a single function meromorphic on `⋃ α, U α` off a relatively closed, nowhere-dense,
`μ`-null set `S_all` with `S_all ∩ U α ⊆ S α`. -/
theorem exists_isMeromorphicExtOn_iUnion_of_compatible {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] {μ : Measure V}
    {ι : Type*} {U : ι → Set V} {f : ι → V → ℂ} {S : ι → Set V}
    (hUo : ∀ α, IsOpen (U α))
    (hS_sub : ∀ α, S α ⊆ U α) (hS_closed : ∀ α, IsOpen (U α \ S α))
    (hS_nd : ∀ α, interior (S α) = ∅) (hS_null : ∀ α, μ (S α) = 0)
    (hf : ∀ α, Complex.IsMeromorphicExtOn (f α) (S α) (U α))
    (hcompat : ∀ α β, EqOn (f α) (f β) ((U α ∩ U β) \ (S α ∪ S β))) :
    ∃ (S_all : Set V) (f_all : V → ℂ),
      S_all ⊆ ⋃ α, U α ∧
      IsOpen ((⋃ α, U α) \ S_all) ∧
      interior S_all = ∅ ∧
      μ S_all = 0 ∧
      Complex.IsMeromorphicExtOn f_all S_all (⋃ α, U α) ∧
      (∀ α, S_all ∩ U α ⊆ S α) ∧
      (∀ α, EqOn f_all (f α) (U α \ S α)) := by
  classical
  let Sig : ι → Set V := fun α ↦ intrinsicSingularLocus (f α) (S α) (U α)
  let f_reg : ι → V → ℂ := fun α ↦ regularize (f α) (S α) (U α)
  have hSig_sub : ∀ α, Sig α ⊆ S α := fun α ↦ intrinsicSingularLocus_subset (hf α) (hS_closed α)
  have hSig_closed : ∀ α, IsOpen (U α \ Sig α) := fun α ↦
    isOpen_sdiff_intrinsicSingularLocus (f α) (S α) (U α)
  have hSig_nd : ∀ α, interior (Sig α) = ∅ := fun α ↦
    interior_intrinsicSingularLocus (hf α) (hS_closed α) (hS_nd α)
  have hSig_null : ∀ α, μ (Sig α) = 0 := fun α ↦
    measure_intrinsicSingularLocus (hf α) (hS_closed α) (hS_null α)
  have hf_reg : ∀ α, Complex.IsMeromorphicExtOn (f_reg α) (Sig α) (U α) := fun α ↦
    isMeromorphicExtOn_regularize (hf α) (hS_nd α)
  have hf_reg_eq : ∀ α, EqOn (f_reg α) (f α) (U α \ S α) := fun α ↦
    regularize_eqOn_sdiff (hf α) (hS_closed α) (hS_nd α)
  have hoverlap_left : ∀ α β, ∀ p ∈ (U α ∩ U β) \ Sig α,
      p ∈ (U α ∩ U β) \ Sig β ∧ f_reg α p = f_reg β p := by
    intro α β p ⟨⟨hpα, hpβ⟩, hp_not_Sigα⟩
    have hp_regα : p ∈ regLocus (f α) (S α) (U α) := by
      by_contra hnr
      exact hp_not_Sigα ⟨hpα, hnr⟩
    rcases hp_regα with ⟨_, W₀, hW₀Uα, hW₀o, hpW₀, φ, hφ, hφ_eq⟩
    let W := W₀ ∩ (U β \ S β)
    have hWo : IsOpen W := hW₀o.inter (hS_closed β)
    have hdense : W ⊆ closure (W \ S α) :=
      subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWo (hS_nd α)
    have hφ_eq_sdiff : EqOn φ (f β) (W \ S α) := fun z ⟨⟨hzW₀, hzUβ, hzSβ⟩, hzSα⟩ ↦ by
      have hzSα' : z ∈ W₀ \ S α := ⟨hzW₀, hzSα⟩
      have hzUαβ : z ∈ (U α ∩ U β) \ (S α ∪ S β) :=
        ⟨⟨hW₀Uα hzW₀, hzUβ⟩, by rintro (h | h) <;> contradiction⟩
      exact (hφ_eq hzSα').trans (hcompat α β hzUαβ)
    have hφ_an_W : AnalyticOnNhd ℂ φ W := hφ.mono Set.inter_subset_left
    have hfβ_cont_W : ContinuousOn (f β) W :=
      ((hf β).analyticOnNhd.mono Set.inter_subset_right).continuousOn
    have hφ_eq_W : EqOn φ (f β) W :=
      hφ_eq_sdiff.of_subset_closure hφ_an_W.continuousOn hfβ_cont_W Set.sdiff_subset hdense
    have hp_not_Sigβ : p ∉ Sig β := by
      intro hpSigβ
      have hsub_β : W₀ ∩ U β ⊆ U β := Set.inter_subset_right
      have hpW₀β : p ∈ W₀ ∩ U β := ⟨hpW₀, hpβ⟩
      have hφ_eq_β : EqOn φ (f β) ((W₀ ∩ U β) \ S β) := fun z ⟨⟨hzW₀, hzUβ⟩, hzSβ⟩ ↦
        hφ_eq_W ⟨hzW₀, hzUβ, hzSβ⟩
      have hp_regβ : p ∈ regLocus (f β) (S β) (U β) :=
        ⟨hpβ, W₀ ∩ U β, hsub_β, hW₀o.inter (hUo β), hpW₀β, φ,
          hφ.mono Set.inter_subset_left, hφ_eq_β⟩
      exact hpSigβ.2 hp_regβ
    refine ⟨⟨⟨hpα, hpβ⟩, hp_not_Sigβ⟩, ?_⟩
    have hregα_p : f_reg α p = φ p :=
      regularize_eqOn_of_analyticOnNhd (hS_nd α) hW₀Uα hW₀o hφ hφ_eq hpW₀
    have hsub_β : W₀ ∩ U β ⊆ U β := Set.inter_subset_right
    have hregβ_p : f_reg β p = φ p :=
      regularize_eqOn_of_analyticOnNhd (hS_nd β) hsub_β (hW₀o.inter (hUo β))
        (hφ.mono Set.inter_subset_left) (fun z ⟨⟨hzW₀, hzUβ⟩, hzSβ⟩ ↦
          hφ_eq_W ⟨hzW₀, hzUβ, hzSβ⟩) ⟨hpW₀, hpβ⟩
    exact hregα_p.trans hregβ_p.symm
  have hSig_inter : ∀ α β, Sig α ∩ U β = Sig β ∩ U α := by
    intro α β
    ext p
    constructor
    · rintro ⟨hpSigα, hpβ⟩
      have hpα : p ∈ U α := (hSig_sub α).trans (hS_sub α) hpSigα
      refine ⟨⟨hpβ, fun hp_regβ ↦ hpSigα.2 ?_⟩, hpα⟩
      have hmem := (hoverlap_left β α p ⟨⟨hpβ, hpα⟩, fun h ↦ h.2 hp_regβ⟩).1
      by_contra hnr
      exact hmem.2 ⟨hpα, hnr⟩
    · rintro ⟨hpSigβ, hpα⟩
      have hpβ : p ∈ U β := (hSig_sub β).trans (hS_sub β) hpSigβ
      refine ⟨⟨hpα, fun hp_regα ↦ hpSigβ.2 ?_⟩, hpβ⟩
      have hmem := (hoverlap_left α β p ⟨⟨hpα, hpβ⟩, fun h ↦ h.2 hp_regα⟩).1
      by_contra hnr
      exact hmem.2 ⟨hpβ, hnr⟩
  let S_all : Set V := ⋃ α, Sig α
  have hS_all_sub : S_all ⊆ ⋃ α, U α := Set.iUnion_mono fun α ↦
    (hSig_sub α).trans (hS_sub α)
  have hS_all_inter : ∀ α, S_all ∩ U α = Sig α := fun α ↦ by
    ext p
    constructor
    · rintro ⟨hpS, hpα⟩
      rcases Set.mem_iUnion.mp hpS with ⟨β, hpSigβ⟩
      exact ((hSig_inter β α).subset ⟨hpSigβ, hpα⟩).1
    · intro hpSigα
      exact ⟨Set.mem_iUnion.mpr ⟨α, hpSigα⟩, (hSig_sub α).trans (hS_sub α) hpSigα⟩
  have hS_all_closed : IsOpen ((⋃ α, U α) \ S_all) := by
    have heq : (⋃ α, U α) \ S_all = ⋃ α, (U α \ Sig α) := by
      ext p
      constructor
      · rintro ⟨hpU, hp_not_S⟩
        rcases Set.mem_iUnion.mp hpU with ⟨α, hpα⟩
        exact Set.mem_iUnion.mpr ⟨α, hpα, fun hpSigα ↦ hp_not_S (Set.mem_iUnion.mpr ⟨α, hpSigα⟩)⟩
      · intro hpU
        rcases Set.mem_iUnion.mp hpU with ⟨α, hpα, hp_not_Sigα⟩
        refine ⟨Set.mem_iUnion.mpr ⟨α, hpα⟩, fun hpS ↦ ?_⟩
        rcases Set.mem_iUnion.mp hpS with ⟨β, hpSigβ⟩
        exact hp_not_Sigα ((hSig_inter β α).subset ⟨hpSigβ, hpα⟩).1
    rw [heq]
    exact isOpen_iUnion hSig_closed
  have hS_all_nd : interior S_all = ∅ := by
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let O := interior S_all
    have hpU : p ∈ ⋃ α, U α := hS_all_sub (interior_subset hp)
    rcases Set.mem_iUnion.mp hpU with ⟨α, hpα⟩
    have hO_sub : O ∩ U α ⊆ Sig α := fun z ⟨hzO, hzα⟩ ↦
      (hS_all_inter α).subset ⟨interior_subset hzO, hzα⟩
    have hO_int : O ∩ U α ⊆ interior (Sig α) :=
      interior_maximal hO_sub (isOpen_interior.inter (hUo α))
    rw [hSig_nd α] at hO_int
    exact hO_int ⟨hp, hpα⟩
  have hS_all_null : μ S_all = 0 := by
    have : ProperSpace V := FiniteDimensional.proper ℝ V
    rcases TopologicalSpace.isOpen_iUnion_countable U hUo with ⟨T, hTc, hTU⟩
    have hS_cov : S_all ⊆ ⋃ α ∈ T, Sig α := by
      intro p hpS
      have hpU : p ∈ ⋃ α, U α := hS_all_sub hpS
      rw [← hTU] at hpU
      rcases Set.mem_iUnion₂.mp hpU with ⟨α, hαT, hpα⟩
      exact Set.mem_iUnion₂.mpr ⟨α, hαT, (hS_all_inter α).subset ⟨hpS, hpα⟩⟩
    have hnull_bi : μ (⋃ α ∈ T, Sig α) = 0 :=
      (MeasureTheory.measure_biUnion_null_iff hTc).mpr fun α _ ↦ hSig_null α
    exact measure_mono_null hS_cov hnull_bi
  let f_all : V → ℂ := fun z ↦
    if hz : ∃ α, z ∈ U α \ S_all then f_reg hz.choose z else 0
  have hf_all_eq_reg : ∀ α, EqOn f_all (f_reg α) (U α \ S_all) := by
    intro α z ⟨hzα, hz_not_S⟩
    have hex : ∃ β, z ∈ U β \ S_all := ⟨α, hzα, hz_not_S⟩
    dsimp only [f_all]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    let β := hex.choose
    have hzβ : z ∈ U β := hex.choose_spec.1
    have hz_not_Sigβ : z ∉ Sig β := fun h ↦ hz_not_S (Set.mem_iUnion.mpr ⟨β, h⟩)
    exact (hoverlap_left β α z ⟨⟨hzβ, hzα⟩, hz_not_Sigβ⟩).2
  have hf_all_mero : Complex.IsMeromorphicExtOn f_all S_all (⋃ α, U α) := by
    refine Complex.IsMeromorphicExtOn.iUnion fun α ↦ ?_
    have hmero_reg : Complex.IsMeromorphicExtOn (f_reg α) S_all (U α) :=
      (hf_reg α).mono_singular (Set.subset_iUnion Sig α)
    have heq_sdiff : U α \ S_all = U α \ Sig α := by
      ext z
      simp only [Set.mem_sdiff]
      constructor
      · intro ⟨hzα, hzS⟩
        exact ⟨hzα, fun hzSig ↦ hzS ((hS_all_inter α).symm.subset hzSig).1⟩
      · intro ⟨hzα, hzSig⟩
        exact ⟨hzα, fun hzS ↦ hzSig ((hS_all_inter α).subset ⟨hzS, hzα⟩)⟩
    have hopen_sdiff : IsOpen (U α \ S_all) := by
      rw [heq_sdiff]
      exact hSig_closed α
    exact hmero_reg.congr_of_isOpen hopen_sdiff (fun z hz ↦ (hf_all_eq_reg α hz).symm)
  refine ⟨S_all, f_all, hS_all_sub, hS_all_closed, hS_all_nd, hS_all_null, hf_all_mero,
    fun α ↦ (hS_all_inter α).le.trans (hSig_sub α), fun α z ⟨hzα, hzSα⟩ ↦ ?_⟩
  have hz_not_S : z ∉ S_all := fun hzS ↦ hzSα (hSig_sub α ((hS_all_inter α).subset ⟨hzS, hzα⟩))
  exact (hf_all_eq_reg α ⟨hzα, hz_not_S⟩).trans (hf_reg_eq α ⟨hzα, hzSα⟩)

end Gluing

end PaperLib.SeveralComplexVariables

