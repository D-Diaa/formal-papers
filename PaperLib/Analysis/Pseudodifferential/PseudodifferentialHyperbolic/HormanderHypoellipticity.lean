/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Microlocal.EllipticRegularity
public import Mathlib.Analysis.Calculus.VectorField

import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderLocalization
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization

/-!
# Hörmander's Sum-of-Squares Lie Bracket Hypoellipticity Theorem

This module develops smooth real vector fields and Hörmander sum-of-squares differential operators
`P = X₀ + ∑ j, X_j² + c` on `𝓓'(Ω, ℂ)` over open `Ω ⊆ ℝⁿ`, defines Hörmander's iterated
Lie-bracket spanning condition via `VectorField.lieBracket`, and proves Hörmander's sum-of-squares
hypoellipticity theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with microlocality, pseudolocality, elliptic base cases (Euclidean Laplacian and 1D
transport), non-elliptic bracket-spanning examples (heat, Kolmogorov, and Heisenberg operators),
hypothesis-sharpness counterexamples (`∂_{e₀}` and `∂_{e₀}²` on `ℝ²`), and standard corollaries.

## Main definitions

* `PaperLib.Distribution.vecFieldDistCLM`: distributional action `X u = ∑ i, X_i • ∂_{e_i} u` of a
  smooth real vector field `X` on `𝓓'(Ω, ℂ)`.
* `PaperLib.Distribution.sumOfSquaresDistCLM`: second-order Hörmander sum-of-squares operator
  `P = X₀ + ∑ j, X_j² + c` on `𝓓'(Ω, ℂ)`.
* `PaperLib.Distribution.hormanderLieBracketSet`,
  `PaperLib.Distribution.hormanderLieBracketSpanAt`,
  `PaperLib.Distribution.SatisfiesHormanderBracketOn`: Hörmander's iterated Lie-bracket spanning
  condition on real normed vector spaces.
* `PaperLib.Distribution.heisenbergVecField`: left-invariant generating vector fields of the
  three-dimensional Heisenberg group on `ℝ³`.

## Main results

* `PaperLib.Distribution.waveFrontSet_vecFieldDistCLM_subset`,
  `PaperLib.Distribution.singularSupport_vecFieldDistCLM_subset`,
  `PaperLib.Distribution.waveFrontSet_sumOfSquaresDistCLM_subset`,
  `PaperLib.Distribution.singularSupport_sumOfSquaresDistCLM_subset`: microlocality and
  pseudolocality for smooth vector fields and sum-of-squares operators.
* `PaperLib.Distribution.not_satisfiesHormanderBracketOn_zero`: identically zero fields fail
  Hörmander's bracket condition on nonempty subsets of nontrivial spaces.
* `PaperLib.Distribution.singularSupport_sumOfSquares_laplacian_eq`,
  `PaperLib.Distribution.singularSupport_sumOfSquares_transport_one_eq`: elliptic base cases for
  the Euclidean Laplacian on `ℝⁿ` and one-dimensional transport on `ℝ¹`.
* `PaperLib.Distribution.satisfiesHormanderBracketOn_heat`,
  `PaperLib.Distribution.satisfiesHormanderBracketOn_kolmogorov`,
  `PaperLib.Distribution.satisfiesHormanderBracketOn_heisenberg`: non-elliptic bracket-spanning
  examples for the heat, Kolmogorov, and Heisenberg operators.
* `PaperLib.Distribution.exists_transport_not_hypoelliptic`,
  `PaperLib.Distribution.exists_degenerate_secondOrder_not_hypoelliptic`: hypothesis-sharpness
  counterexamples for `∂_{e₀}` and `∂_{e₀}²` on `ℝ²`.
* `PaperLib.Distribution.hormander_sumOfSquares_hypoelliptic`: Hörmander's sum-of-squares Lie
  bracket hypoellipticity theorem `singsupp(u) ⊆ singsupp(P u)`.
* `PaperLib.Distribution.singularSupport_sumOfSquaresDistCLM_eq`,
  `PaperLib.Distribution.isSmoothNear_of_sumOfSquaresDistCLM`,
  `PaperLib.Distribution.isSmoothNear_of_sumOfSquaresDistCLM_eq_zero`,
  `PaperLib.Distribution.singularSupport_eq_empty_of_sumOfSquaresDistCLM_eq_zero`,
  `PaperLib.Distribution.isSmoothNear_of_hasSmoothRepOn_sumOfSquaresDistCLM`,
  `PaperLib.Distribution.singularSupport_heat_eq`,
  `PaperLib.Distribution.singularSupport_kolmogorov_eq`,
  `PaperLib.Distribution.singularSupport_heisenberg_eq`: singular-support preservation, local
  smoothness transfer, and concrete hypoellipticity corollaries.

## References

* L. Hörmander, *Hypoelliptic second order differential equations* (1967), Acta Mathematica 119,
  147–171, doi:10.1007/bf02392081.
* J. J. Kohn, *Pseudo-differential operators and hypoellipticity* (1973), Proc. Symp. Pure Math.
  23, 61–69.
* G. B. Folland and E. M. Stein, *Estimates for the tangential Cauchy-Riemann complex and analysis
  on the Heisenberg group* (1974), Communications on Pure and Applied Mathematics 27(4), 429–522,
  doi:10.1002/cpa.3160270403.
* L. P. Rothschild and E. M. Stein, *Hypoelliptic differential operators and nilpotent groups*
  (1976), Acta Mathematica 137, 247–320, doi:10.1007/bf02392419.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I* (2003), Springer,
  doi:10.1007/978-3-642-61497-2.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III* (2007), Springer,
  doi:10.1007/978-3-540-49938-1.

## Tags

hypoellipticity, Hörmander bracket condition, sum of squares, subelliptic operator, singular
support, wave front set, Heisenberg group, Kolmogorov operator
-/

public section

noncomputable section

open Complex Distribution Filter Function MeasureTheory Set TopologicalSpace LineDeriv
open scoped Distributions Topology ContDiff RealInnerProductSpace

namespace PaperLib.Distribution

/-! ### Smooth Multiplier Congruence and Distributional Vector Field Operators -/

section SmoothMultiplierHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

/-- `smulLeftOnCLM` depends only on the values of the smooth multiplier on `Ω`. -/
theorem smulLeftOnCLM_congr {g₁ g₂ : E → ℂ} (hg₁ : ContDiffOn ℝ ∞ g₁ Ω)
    (hg₂ : ContDiffOn ℝ ∞ g₂ Ω) (hEq : EqOn g₁ g₂ Ω) :
    smulLeftOnCLM hg₁ = smulLeftOnCLM hg₂ := by
  ext T φ
  let ψ : 𝓓(Ω, ℂ) := TestFunction.smulLeftOnCLM hg₁ (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ)
  have h1 : ∀ x, ψ x = g₁ x * φ x := fun x ↦ by simp [ψ]
  have h2 : ∀ x, ψ x = g₂ x * φ x := fun x ↦ by
    by_cases hx : x ∈ Ω <;> [simp only [h1 x, hEq hx]; simp [h1 x, φ.zero_on_compl hx]]
  rw [smulLeftOnCLM_def hg₁ T φ ψ h1, smulLeftOnCLM_def hg₂ T φ ψ h2]

/-- Smooth local multiplication by the constant zero function is the zero operator. -/
theorem smulLeftOnCLM_zero :
    smulLeftOnCLM (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E ↦ (0 : ℂ)) Ω) = 0 := by
  ext T φ; rw [smulLeftOnCLM_def _ T φ 0 (fun _ ↦ by simp), map_zero]; rfl

/-- Smooth local multiplication by a constant `a : ℂ` acts as scalar multiplication `a • T`. -/
theorem smulLeftOnCLM_const (a : ℂ) (T : 𝓓'(Ω, ℂ)) :
    smulLeftOnCLM (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E ↦ a) Ω) T = a • T := by
  ext φ
  let ψ : 𝓓(Ω, ℂ) := a • TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ
  rw [smulLeftOnCLM_def _ T φ ψ (fun _ ↦ rfl)]
  change T.complexPairing (a • TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM φ) = a * T φ
  rw [map_smul, smul_eq_mul, complexPairing_postcompCLM_ofRealCLM]

end SmoothMultiplierHelpers

section VectorFieldAndSumOfSquares

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Distributional action `X u = ∑ i, X_i • ∂_{e_i} u` of a smooth real vector field
`X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` on `𝓓'(Ω, ℂ)`. -/
def vecFieldDistCLM {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ ∞ X Ω) : 𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ) :=
  ∑ i : Fin n, smulLeftOnCLM (ofRealCLM.contDiff.comp_contDiffOn
    ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hX)) ∘L
    lineDerivCLM (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `vecFieldDistCLM`. -/
theorem vecFieldDistCLM_def {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ ∞ X Ω) :
    vecFieldDistCLM hX = ∑ i : Fin n, smulLeftOnCLM (ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hX)) ∘L
      lineDerivCLM (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Evaluation formula for `vecFieldDistCLM hX u`. -/
@[simp, grind =] theorem vecFieldDistCLM_apply
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ ∞ X Ω) (u : 𝓓'(Ω, ℂ)) :
    vecFieldDistCLM hX u = ∑ i : Fin n, smulLeftOnCLM (ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hX))
      (∂_{EuclideanSpace.single i (1 : ℝ)} u) := by
  rw [vecFieldDistCLM_def, FunLike.coe_sum, Finset.sum_apply]; rfl

/-- `vecFieldDistCLM` depends only on the values of `X` on `Ω`. -/
theorem vecFieldDistCLM_congr {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω) (hEq : EqOn X Y Ω) :
    vecFieldDistCLM hX = vecFieldDistCLM hY := by
  rw [vecFieldDistCLM_def, vecFieldDistCLM_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; exact smulLeftOnCLM_congr _ _ fun x hx ↦ congrArg (fun v ↦ (v i : ℂ)) (hEq hx)

/-- The distributional action of the constant zero vector field is the zero operator. -/
theorem vecFieldDistCLM_zero :
    vecFieldDistCLM (contDiffOn_const : ContDiffOn ℝ ∞
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) Ω) = 0 := by
  rw [vecFieldDistCLM_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hconst : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℂ)) Ω := contDiffOn_const
  have h0 : smulLeftOnCLM (ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj i).contDiff.comp_contDiffOn
        (contDiffOn_const : ContDiffOn ℝ ∞
          (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) Ω))) = 0 := by
    rw [smulLeftOnCLM_congr _ hconst (fun _ _ ↦ by simp), smulLeftOnCLM_zero]
  rw [h0, ContinuousLinearMap.zero_comp]

private lemma sum_coord_smul_single (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = v := by ext j; simp [Pi.single_apply]

private lemma lineDerivCLM_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Opens E} {ι : Type*} (s : Finset ι) (w : ι → E) (u : 𝓓'(U, ℂ)) :
    ∂_{∑ i ∈ s, w i} u = ∑ i ∈ s, ∂_{w i} u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 := congrArg (fun L ↦ L u)
      (lineDerivCLM_smul (Ω := U) (F := ℂ) (k := ⊤) (n := ⊤) (c := (0 : ℝ)) (v := 0))
    simp only [zero_smul] at h0; exact h0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, LineDerivAdd.lineDerivOp_left_add, ih]

/-- On a constant vector field `X = fun _ ↦ v`, `vecFieldDistCLM` agrees with `∂_{v}`. -/
theorem vecFieldDistCLM_const_eq_lineDerivOp (v : EuclideanSpace ℝ (Fin n)) (u : 𝓓'(Ω, ℂ)) :
    vecFieldDistCLM
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) Ω) u =
      ∂_{v} u := by
  rw [vecFieldDistCLM_apply]
  have hterm (i : Fin n) :
      smulLeftOnCLM (ofRealCLM.contDiff.comp_contDiffOn
        ((EuclideanSpace.proj i).contDiff.comp_contDiffOn
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) Ω)))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u) =
      ∂_{v i • EuclideanSpace.single i (1 : ℝ)} u := by
    have hcv : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (v i : ℂ)) Ω := contDiffOn_const
    have hconst : smulLeftOnCLM (ofRealCLM.contDiff.comp_contDiffOn
        ((EuclideanSpace.proj i).contDiff.comp_contDiffOn
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ v) Ω))) =
        smulLeftOnCLM hcv := smulLeftOnCLM_congr _ hcv (fun _ _ ↦ rfl)
    rw [hconst, smulLeftOnCLM_const, LineDerivLeftSMul.lineDerivOp_left_smul]
    ext φ; simp [Complex.real_smul]
  simp_rw [hterm, ← lineDerivCLM_sum, sum_coord_smul_single]

/-- **Microlocality of smooth vector fields:** `WF(X u) ⊆ WF(u)`. -/
theorem waveFrontSet_vecFieldDistCLM_subset
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ ∞ X Ω) (u : 𝓓'(Ω, ℂ)) :
    (vecFieldDistCLM hX u).waveFrontSet ⊆ u.waveFrontSet := by
  rw [vecFieldDistCLM_apply]
  refine (waveFrontSet_sum_subset Finset.univ _).trans (iUnion₂_subset fun i _ ↦ ?_)
  exact (waveFrontSet_smulLeftOnCLM_subset _ _).trans <|
    inter_subset_left.trans (waveFrontSet_lineDerivOp_subset u _)

/-- **Pseudolocality of smooth vector fields:** `singsupp(X u) ⊆ singsupp(u)`. -/
theorem singularSupport_vecFieldDistCLM_subset
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiffOn ℝ ∞ X Ω) (u : 𝓓'(Ω, ℂ)) :
    (vecFieldDistCLM hX u).singularSupport ⊆ u.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet]
  exact image_mono (waveFrontSet_vecFieldDistCLM_subset hX u)

section SumOfSquares

variable {κ : Type*} [Fintype κ]
  {X₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {X : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : EuclideanSpace ℝ (Fin n) → ℂ}

/-- Second-order Hörmander sum-of-squares operator `P = X₀ + ∑ j, X_j² + c` on `𝓓'(Ω, ℂ)`. -/
def sumOfSquaresDistCLM (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) : 𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ) :=
  vecFieldDistCLM hX₀ + ∑ j : κ, vecFieldDistCLM (hX j) ∘L vecFieldDistCLM (hX j) +
    smulLeftOnCLM hc

/-- Definitional unfolding of `sumOfSquaresDistCLM`. -/
theorem sumOfSquaresDistCLM_def (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) :
    sumOfSquaresDistCLM hX₀ hX hc =
      vecFieldDistCLM hX₀ + ∑ j : κ, vecFieldDistCLM (hX j) ∘L vecFieldDistCLM (hX j) +
        smulLeftOnCLM hc := by rfl

/-- Evaluation formula for `sumOfSquaresDistCLM hX₀ hX hc u`. -/
@[simp, grind =] theorem sumOfSquaresDistCLM_apply (hX₀ : ContDiffOn ℝ ∞ X₀ Ω)
    (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω) (hc : ContDiffOn ℝ ∞ c Ω) (u : 𝓓'(Ω, ℂ)) :
    sumOfSquaresDistCLM hX₀ hX hc u =
      vecFieldDistCLM hX₀ u + ∑ j : κ, vecFieldDistCLM (hX j) (vecFieldDistCLM (hX j) u) +
        smulLeftOnCLM hc u := by
  rw [sumOfSquaresDistCLM_def, add_apply, add_apply, sum_apply]; rfl

/-- `sumOfSquaresDistCLM` depends only on the values of `X₀`, `X`, and `c` on `Ω`. -/
theorem sumOfSquaresDistCLM_congr
    {Y₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Y : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {d : EuclideanSpace ℝ (Fin n) → ℂ}
    (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hY₀ : ContDiffOn ℝ ∞ Y₀ Ω)
    (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω) (hY : ∀ j : κ, ContDiffOn ℝ ∞ (Y j) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hd : ContDiffOn ℝ ∞ d Ω)
    (hEq₀ : EqOn X₀ Y₀ Ω) (hEq : ∀ j : κ, EqOn (X j) (Y j) Ω) (hEqc : EqOn c d Ω) :
    sumOfSquaresDistCLM hX₀ hX hc = sumOfSquaresDistCLM hY₀ hY hd := by
  rw [sumOfSquaresDistCLM_def, sumOfSquaresDistCLM_def,
    vecFieldDistCLM_congr hX₀ hY₀ hEq₀, smulLeftOnCLM_congr hc hd hEqc]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecFieldDistCLM_congr (hX j) (hY j) (hEq j)]

/-- **Microlocality of sum-of-squares differential operators:** `WF(P u) ⊆ WF(u)`. -/
theorem waveFrontSet_sumOfSquaresDistCLM_subset (hX₀ : ContDiffOn ℝ ∞ X₀ Ω)
    (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω) (hc : ContDiffOn ℝ ∞ c Ω) (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM hX₀ hX hc u).waveFrontSet ⊆ u.waveFrontSet := by
  rw [sumOfSquaresDistCLM_apply]
  refine (waveFrontSet_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (waveFrontSet_add_subset _ _).trans (union_subset ?_ ?_)
    · exact waveFrontSet_vecFieldDistCLM_subset hX₀ u
    · refine (waveFrontSet_sum_subset Finset.univ _).trans (iUnion₂_subset fun j _ ↦ ?_)
      exact (waveFrontSet_vecFieldDistCLM_subset (hX j) _).trans
        (waveFrontSet_vecFieldDistCLM_subset (hX j) u)
  · exact (waveFrontSet_smulLeftOnCLM_subset u hc).trans inter_subset_left

/-- **Pseudolocality of sum-of-squares differential operators:** `singsupp(P u) ⊆ singsupp(u)`. -/
theorem singularSupport_sumOfSquaresDistCLM_subset (hX₀ : ContDiffOn ℝ ∞ X₀ Ω)
    (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω) (hc : ContDiffOn ℝ ∞ c Ω) (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM hX₀ hX hc u).singularSupport ⊆ u.singularSupport := by
  rw [← fst_image_waveFrontSet, ← fst_image_waveFrontSet]
  exact image_mono (waveFrontSet_sumOfSquaresDistCLM_subset hX₀ hX hc u)

end SumOfSquares

end VectorFieldAndSumOfSquares

/-! ### Hörmander's Iterated Lie-Bracket Spanning Condition -/

section HormanderBracketCondition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}

/-- Iterative family of Lie brackets up to depth `r` generated by `X₀` and `X : κ → E → E`:
depth `0` is `{X₀} ∪ Set.range X`, and depth `r + 1` adjoins `[Y, Z]` for `Y` at depth `0` and
`Z` at depth `r`. -/
def hormanderLieBracketSet (X₀ : E → E) (X : κ → E → E) : ℕ → Set (E → E)
  | 0 => {X₀} ∪ Set.range X
  | r + 1 =>
      hormanderLieBracketSet X₀ X r ∪
        {W | ∃ Y ∈ ({X₀} ∪ Set.range X : Set (E → E)),
          ∃ Z ∈ hormanderLieBracketSet X₀ X r, W = VectorField.lieBracket ℝ Y Z}

/-- Depth-`0` Lie-bracket set: the generating family `{X₀} ∪ Set.range X`. -/
@[simp] theorem hormanderLieBracketSet_zero (X₀ : E → E) (X : κ → E → E) :
    hormanderLieBracketSet X₀ X 0 = {X₀} ∪ Set.range X := by rfl

/-- Recursive step for the depth-`r + 1` iterated Lie-bracket set. -/
@[simp] theorem hormanderLieBracketSet_succ (X₀ : E → E) (X : κ → E → E) (r : ℕ) :
    hormanderLieBracketSet X₀ X (r + 1) =
      hormanderLieBracketSet X₀ X r ∪
        {W | ∃ Y ∈ ({X₀} ∪ Set.range X : Set (E → E)),
          ∃ Z ∈ hormanderLieBracketSet X₀ X r, W = VectorField.lieBracket ℝ Y Z} := by rfl

/-- The iterated Lie-bracket set is monotone in the bracket depth `r`. -/
theorem hormanderLieBracketSet_mono (X₀ : E → E) (X : κ → E → E) :
    Monotone (hormanderLieBracketSet X₀ X) :=
  monotone_nat_of_le_succ fun r ↦ by rw [hormanderLieBracketSet_succ]; exact subset_union_left

/-- Real linear span at `x : E` of all Lie brackets of `X₀` and `X` up to depth `r`. -/
def hormanderLieBracketSpanAt (X₀ : E → E) (X : κ → E → E) (r : ℕ) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ ((fun W : E → E ↦ W x) '' hormanderLieBracketSet X₀ X r)

/-- Definitional unfolding of `hormanderLieBracketSpanAt`. -/
theorem hormanderLieBracketSpanAt_def (X₀ : E → E) (X : κ → E → E) (r : ℕ) (x : E) :
    hormanderLieBracketSpanAt X₀ X r x =
      Submodule.span ℝ ((fun W : E → E ↦ W x) '' hormanderLieBracketSet X₀ X r) := by rfl

/-- The pointwise Lie-bracket span is monotone in the bracket depth `r`. -/
theorem hormanderLieBracketSpanAt_mono (X₀ : E → E) (X : κ → E → E) (x : E) :
    Monotone (fun r ↦ hormanderLieBracketSpanAt X₀ X r x) := fun _ _ h ↦
  Submodule.span_mono (image_mono (hormanderLieBracketSet_mono X₀ X h))

/-- **Hörmander's Lie-bracket spanning condition on `Ω`:** at every `x ∈ Ω`, the iterated Lie
brackets of `X₀` and `X` up to some finite depth `r` span `E`. -/
def SatisfiesHormanderBracketOn (Ω : Set E) (X₀ : E → E) (X : κ → E → E) : Prop :=
  ∀ x ∈ Ω, ∃ r : ℕ, hormanderLieBracketSpanAt X₀ X r x = ⊤

/-- Definitional unfolding of `SatisfiesHormanderBracketOn`. -/
theorem satisfiesHormanderBracketOn_def (Ω : Set E) (X₀ : E → E) (X : κ → E → E) :
    SatisfiesHormanderBracketOn Ω X₀ X =
      (∀ x ∈ Ω, ∃ r : ℕ, hormanderLieBracketSpanAt X₀ X r x = ⊤) := by rfl

/-- Pointwise characterization of `SatisfiesHormanderBracketOn`. -/
theorem satisfiesHormanderBracketOn_iff {Ω : Set E} {X₀ : E → E} {X : κ → E → E} :
    SatisfiesHormanderBracketOn Ω X₀ X ↔
      ∀ x ∈ Ω, ∃ r : ℕ, hormanderLieBracketSpanAt X₀ X r x = ⊤ := Iff.rfl

/-- Hörmander's bracket condition restricts monotonically to subsets `Ω₁ ⊆ Ω₂`. -/
theorem satisfiesHormanderBracketOn_mono {Ω₁ Ω₂ : Set E} {X₀ : E → E} {X : κ → E → E}
    (hsub : Ω₁ ⊆ Ω₂) (h : SatisfiesHormanderBracketOn Ω₂ X₀ X) :
    SatisfiesHormanderBracketOn Ω₁ X₀ X := fun x hx ↦ h x (hsub hx)

/-- If `{X₀(x)} ∪ {X_j(x)}` spans `E` at every `x ∈ Ω`, Hörmander's condition holds at depth `0`. -/
theorem satisfiesHormanderBracketOn_of_step_zero {Ω : Set E} {X₀ : E → E} {X : κ → E → E}
    (h : ∀ x ∈ Ω, hormanderLieBracketSpanAt X₀ X 0 x = ⊤) :
    SatisfiesHormanderBracketOn Ω X₀ X := fun x hx ↦ ⟨0, h x hx⟩

/-- If `{X_j(x)}` spans `E` at every `x ∈ Ω`, Hörmander's condition holds for any drift `X₀`. -/
theorem satisfiesHormanderBracketOn_of_range_span {Ω : Set E} {X₀ : E → E} {X : κ → E → E}
    (h : ∀ x ∈ Ω, Submodule.span ℝ (Set.range (fun j : κ ↦ X j x)) = ⊤) :
    SatisfiesHormanderBracketOn Ω X₀ X := by
  refine satisfiesHormanderBracketOn_of_step_zero fun x hx ↦ top_unique ?_
  rw [← h x hx, hormanderLieBracketSpanAt_def, hormanderLieBracketSet_zero]
  exact Submodule.span_mono <| by rintro _ ⟨j, rfl⟩; exact ⟨X j, Or.inr ⟨j, rfl⟩, rfl⟩

/-- Non-tautology witness: on nontrivial `E` and nonempty `Ω`, zero fields fail the condition. -/
theorem not_satisfiesHormanderBracketOn_zero [Nontrivial E] {Ω : Set E} (hΩ : Ω.Nonempty) :
    ¬SatisfiesHormanderBracketOn Ω (0 : E → E) (fun _ : κ ↦ (0 : E → E)) := by
  have hzero : ∀ r : ℕ, ∀ W ∈ hormanderLieBracketSet (0 : E → E) (fun _ : κ ↦ (0 : E → E)) r,
      W = 0 := fun r ↦ by
    induction r with
    | zero => rintro W (rfl | ⟨_, rfl⟩) <;> rfl
    | succ r ih =>
      rintro W (hW | ⟨_, _, Z, hZ, rfl⟩)
      · exact ih W hW
      · rw [ih Z hZ, VectorField.lieBracket_zero_right]
  intro hbr; obtain ⟨x, hx⟩ := hΩ; obtain ⟨r, hr⟩ := hbr x hx
  have hle : hormanderLieBracketSpanAt (0 : E → E) (fun _ : κ ↦ (0 : E → E)) r x ≤ ⊥ := by
    rw [hormanderLieBracketSpanAt_def, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩; simp [hzero r W hW]
  rw [hr] at hle; exact top_ne_bot (le_bot_iff.1 hle)

end HormanderBracketCondition

/-! ### Elliptic Base Cases and Non-Elliptic Bracket-Spanning Examples -/

section BaseCasesAndWitnesses

private lemma span_fin2_eq_top_of_mem {S : Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    (h0 : -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S)
    (h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ S) : S = ⊤ :=
  top_unique fun v _ ↦ by
    rw [← sum_coord_smul_single v, Fin.sum_univ_two]
    exact Submodule.add_mem S (Submodule.smul_mem S (v 0) (by simpa using Submodule.neg_mem S h0))
      (Submodule.smul_mem S (v 1) h1)

private lemma span_single_ne_top_fin2 (i : Fin 2) :
    (ℝ ∙ EuclideanSpace.single i (1 : ℝ)) ≠ ⊤ := fun htop ↦ by
  have hmem : EuclideanSpace.single i.rev (1 : ℝ) ∈
      ℝ ∙ EuclideanSpace.single i (1 : ℝ) := by rw [htop]; trivial
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hmem
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i.rev) ht
  fin_cases i <;> simp at hcoord

/-- The Euclidean coordinate basis satisfies Hörmander's condition on `Ω ⊆ ℝⁿ` at depth `0`. -/
theorem satisfiesHormanderBracketOn_laplacian {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (fun (i : Fin n) (_ : EuclideanSpace ℝ (Fin n)) ↦ EuclideanSpace.single i (1 : ℝ)) := by
  refine satisfiesHormanderBracketOn_of_range_span fun _ _ ↦ top_unique fun v _ ↦ ?_
  rw [← sum_coord_smul_single v]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The sum-of-squares operator for `X₀ = 0`, `X_i = e_i`, `c = 0` coincides with the constant-
coefficient distributional Laplacian `constDiffOp` along `EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem sumOfSquaresDistCLM_laplacian_eq_constDiffOp {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : 𝓓'(Ω, ℂ)) :
    sumOfSquaresDistCLM (Ω := Ω) (X₀ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (X := fun (i : Fin n) _ ↦ EuclideanSpace.single i (1 : ℝ)) (c := fun _ ↦ (0 : ℂ))
      contDiffOn_const (fun _ ↦ contDiffOn_const) contDiffOn_const u =
    constDiffOp (k := fun _ : Fin n ↦ 2) Finset.univ
      (fun i (_ : Fin 2) ↦ EuclideanSpace.basisFun (Fin n) ℝ i) (fun _ ↦ 1) u := by
  rw [sumOfSquaresDistCLM_apply, vecFieldDistCLM_zero, smulLeftOnCLM_zero, zero_apply, zero_add,
    add_zero, constDiffOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_smul, vecFieldDistCLM_const_eq_lineDerivOp, vecFieldDistCLM_const_eq_lineDerivOp,
    iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, iteratedLineDerivOp_fin_zero]
  have hb : EuclideanSpace.basisFun (Fin n) ℝ i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.basisFun_apply]
  simp only [Fin.tail, hb]

/-- **Base Case 1 (Euclidean Laplacian):** for every `n : ℕ` and open `Ω ⊆ ℝⁿ`,
`singsupp(Δ u) = singsupp(u)` via constant-coefficient elliptic regularity. -/
theorem singularSupport_sumOfSquares_laplacian_eq {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM (Ω := Ω) (X₀ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (X := fun (i : Fin n) _ ↦ EuclideanSpace.single i (1 : ℝ)) (c := fun _ ↦ (0 : ℂ))
      contDiffOn_const (fun _ ↦ contDiffOn_const) contDiffOn_const u).singularSupport =
      u.singularSupport := by
  rw [sumOfSquaresDistCLM_laplacian_eq_constDiffOp]
  exact singularSupport_constDiffOp_eq (fun _ _ ↦ le_rfl)
    (isConstDiffElliptic_laplacian (EuclideanSpace.basisFun (Fin n) ℝ)) u

/-- In dimension `1`, constant transport `X₀ = e₀` satisfies Hörmander's condition at depth `0`. -/
theorem satisfiesHormanderBracketOn_transport_one (Ω : Opens (EuclideanSpace ℝ (Fin 1))) :
    SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) := by
  refine satisfiesHormanderBracketOn_of_step_zero fun x _ ↦ top_unique fun v _ ↦ ?_
  rw [← sum_coord_smul_single v, Fin.sum_univ_one]
  exact Submodule.smul_mem _ (v 0) (Submodule.subset_span ⟨_, Or.inl rfl, rfl⟩)

/-- **Base Case 2 (1D transport):** on any open `Ω ⊆ ℝ¹`, `singsupp(∂_{e₀} u) = singsupp(u)`
via first-order elliptic regularity. -/
theorem singularSupport_sumOfSquares_transport_one_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))} (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM (Ω := Ω) (X₀ := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (X := (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 1) → _)) (c := fun _ ↦ (0 : ℂ))
      contDiffOn_const (fun j : PEmpty ↦ j.elim) contDiffOn_const u).singularSupport =
      u.singularSupport := by
  have hop :
      sumOfSquaresDistCLM (Ω := Ω) (X₀ := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (X := (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 1) → _)) (c := fun _ ↦ (0 : ℂ))
        contDiffOn_const (fun j : PEmpty ↦ j.elim) contDiffOn_const u =
      constDiffOp (k := fun _ : Unit ↦ 1) {()}
        (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1) u := by
    rw [sumOfSquaresDistCLM_apply, vecFieldDistCLM_const_eq_lineDerivOp, smulLeftOnCLM_zero,
      zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_zero, constDiffOp_apply,
      Finset.sum_singleton, one_smul, iteratedLineDerivOp_one]
  have hell : IsConstDiffElliptic (k := fun _ : Unit ↦ 1) 1 {()}
      (fun _ (_ : Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (fun _ ↦ 1) := by
    intro ξ hξ
    rw [constDiffPrincipalSymbol_apply,
      show (({()} : Finset Unit).filter fun _ : Unit ↦ (1 : ℕ) = 1) = {()} by simp,
      Finset.sum_singleton, Fin.prod_univ_one, one_mul, EuclideanSpace.inner_single_left]
    have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ hξ <| by ext i; rw [Fin.eq_zero i]; exact h0
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ0]
  rw [hop]; exact singularSupport_constDiffOp_eq (fun _ _ ↦ le_rfl) hell u

/-- The heat operator `∂_{x₁}² - ∂_{x₀}` on `ℝ²` satisfies Hörmander's condition at depth `0`. -/
theorem satisfiesHormanderBracketOn_heat (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesHormanderBracketOn Ω
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ -EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun (_ : Unit) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
  satisfiesHormanderBracketOn_of_step_zero fun _ _ ↦ span_fin2_eq_top_of_mem
    (Submodule.subset_span ⟨_, Or.inl rfl, rfl⟩) (Submodule.subset_span ⟨_, Or.inr ⟨(), rfl⟩, rfl⟩)

/-- For the heat operator on `ℝ²`, the diffusion field `e₁` alone does not span `ℝ²`. -/
theorem span_range_heat_diffusion_ne_top :
    Submodule.span ℝ (Set.range (fun _ : Unit ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ≠
      ⊤ := by
  rw [show Set.range (fun _ : Unit ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} by ext w; simp]
  exact span_single_ne_top_fin2 1

/-- Explicit formula for the heat operator `sumOfSquaresDistCLM` on `Ω ⊆ ℝ²`:
`P u = ∂_{e₁}(∂_{e₁} u) - ∂_{e₀} u`. -/
theorem sumOfSquaresDistCLM_heat_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : 𝓓'(Ω, ℂ)) :
    sumOfSquaresDistCLM (Ω := Ω)
      (X₀ := fun _ ↦ -EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (X := fun (_ : Unit) _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (c := fun _ ↦ (0 : ℂ))
      contDiffOn_const (fun _ ↦ contDiffOn_const) contDiffOn_const u =
      ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
        (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} u) -
      ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} u := by
  rw [sumOfSquaresDistCLM_apply, vecFieldDistCLM_const_eq_lineDerivOp, smulLeftOnCLM_zero,
    zero_apply, add_zero, Finset.univ_unique, Finset.sum_singleton,
    vecFieldDistCLM_const_eq_lineDerivOp, vecFieldDistCLM_const_eq_lineDerivOp]
  have hneg : ∂_{-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} u =
      -∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} u := by
    rw [← neg_one_smul ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
      LineDerivLeftSMul.lineDerivOp_left_smul, neg_one_smul]
  rw [hneg, sub_eq_add_neg, add_comm]

/-- Smoothness of the Kolmogorov drift vector field `x ↦ x₁ • e₀` on `ℝ²`. -/
theorem contDiff_kolmogorovDrift :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
  (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).contDiff

/-- Lie bracket computation for Kolmogorov's operator on `ℝ²`: `[x₁ ∂_{x₀}, ∂_{x₁}] = -∂_{x₀}`. -/
theorem lieBracket_kolmogorov :
    VectorField.lieBracket ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun _ ↦ -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext x i
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hL : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      y 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = ⇑L := rfl
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [hL, L.hasFDerivAt.fderiv, (hasFDerivAt_const _ x).fderiv]; simp [L]

/-- At the origin `0 ∈ ℝ²`, the Kolmogorov vector fields fail to span `ℝ²` at depth `0`. -/
theorem hormanderLieBracketSpanAt_kolmogorov_zero_ne_top :
    hormanderLieBracketSpanAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun (_ : Unit) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 0 ≠ ⊤ := fun htop ↦
  span_single_ne_top_fin2 1 <| top_unique <| by
    rw [← htop, hormanderLieBracketSpanAt_def, Submodule.span_le]
    rintro _ ⟨W, rfl | ⟨_, rfl⟩, rfl⟩
    · simp
    · exact Submodule.mem_span_singleton_self _

/-- The Kolmogorov operator `x₁ ∂_{x₀} + ∂_{x₁}²` satisfies Hörmander's condition at depth `1`. -/
theorem satisfiesHormanderBracketOn_kolmogorov (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    SatisfiesHormanderBracketOn Ω
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (fun (_ : Unit) (_ : EuclideanSpace ℝ (Fin 2)) ↦
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := fun x _ ↦
  ⟨1, span_fin2_eq_top_of_mem
    (Submodule.subset_span ⟨_, Or.inr ⟨_, Or.inl rfl, _, Or.inr ⟨(), rfl⟩, rfl⟩,
      congrFun lieBracket_kolmogorov x⟩)
    (Submodule.subset_span ⟨_, Or.inl (Or.inr ⟨(), rfl⟩), rfl⟩)⟩

/-- Left-invariant generating vector fields `X₀ = ∂_{x₀} - (x₁ / 2) ∂_{x₂}` and
`X₁ = ∂_{x₁} + (x₀ / 2) ∂_{x₂}` of the three-dimensional Heisenberg group on `ℝ³`. -/
def heisenbergVecField : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0, x => EuclideanSpace.single 0 (1 : ℝ) - (x 1 / 2) • EuclideanSpace.single 2 (1 : ℝ)
  | 1, x => EuclideanSpace.single 1 (1 : ℝ) + (x 0 / 2) • EuclideanSpace.single 2 (1 : ℝ)

/-- Evaluation of the first Heisenberg generating vector field `X₀`. -/
@[simp, grind =] theorem heisenbergVecField_zero (x : EuclideanSpace ℝ (Fin 3)) :
    heisenbergVecField 0 x =
      EuclideanSpace.single 0 (1 : ℝ) - (x 1 / 2) • EuclideanSpace.single 2 (1 : ℝ) := by rfl

/-- Evaluation of the second Heisenberg generating vector field `X₁`. -/
@[simp, grind =] theorem heisenbergVecField_one (x : EuclideanSpace ℝ (Fin 3)) :
    heisenbergVecField 1 x =
      EuclideanSpace.single 1 (1 : ℝ) + (x 0 / 2) • EuclideanSpace.single 2 (1 : ℝ) := by rfl

/-- Both Heisenberg generating vector fields are globally smooth on `ℝ³`. -/
@[fun_prop] theorem contDiff_heisenbergVecField (j : Fin 2) :
    ContDiff ℝ ∞ (heisenbergVecField j) := by
  fin_cases j
  · exact contDiff_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.div_const 2).smul contDiff_const)
  · exact contDiff_const.add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.div_const 2).smul contDiff_const)

/-- Lie bracket computation for the three-dimensional Heisenberg fields: `[X₀, X₁] = ∂_{x₂}`. -/
theorem lieBracket_heisenbergVecField :
    VectorField.lieBracket ℝ (heisenbergVecField 0) (heisenbergVecField 1) =
      fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let L₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) •
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  let L₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) •
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have h0 : heisenbergVecField 0 = fun y ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - L₀ y := by
    ext y i; simp [L₀, div_eq_inv_mul, mul_smul]
  have h1 : heisenbergVecField 1 = fun y ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + L₁ y := by
    ext y i; simp [L₁, div_eq_inv_mul, mul_smul]
  ext x i; rw [VectorField.lieBracket_eq]; dsimp only
  have hdf0 : HasFDerivAt (heisenbergVecField 0) (-L₀) x := by
    rw [h0]; have h := (hasFDerivAt_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x).fun_sub
      L₀.hasFDerivAt; rwa [zero_sub] at h
  have hdf1 : HasFDerivAt (heisenbergVecField 1) L₁ x := by
    rw [h1]; have h := (hasFDerivAt_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) x).fun_add
      L₁.hasFDerivAt; rwa [zero_add] at h
  rw [hdf0.fderiv, hdf1.fderiv]
  simp only [L₀, L₁, heisenbergVecField_zero, heisenbergVecField_one, FunLike.coe_neg,
    FunLike.coe_smul, Pi.neg_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    sub_neg_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply]
  fin_cases i <;> norm_num

/-- At every point `x ∈ ℝ³`, the Heisenberg vector fields fail to span `ℝ³` at depth `0`. -/
theorem hormanderLieBracketSpanAt_heisenberg_zero_ne_top (x : EuclideanSpace ℝ (Fin 3)) :
    hormanderLieBracketSpanAt
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      heisenbergVecField 0 x ≠ ⊤ := by
  let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap +
      (x 1 / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap -
      (x 0 / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
  have hle : hormanderLieBracketSpanAt
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      heisenbergVecField 0 x ≤ LinearMap.ker φ := by
    rw [hormanderLieBracketSpanAt_def, Submodule.span_le]
    rintro _ ⟨W, rfl | ⟨j, rfl⟩, rfl⟩
    · simp
    · fin_cases j <;> simp [φ, LinearMap.mem_ker]
  intro htop
  have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ LinearMap.ker φ :=
    hle (by rw [htop]; trivial)
  simp [φ, LinearMap.mem_ker] at hmem

/-- The Heisenberg sub-Laplacian `X₀² + X₁²` satisfies Hörmander's condition at depth `1`. -/
theorem satisfiesHormanderBracketOn_heisenberg (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    SatisfiesHormanderBracketOn Ω
      (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      heisenbergVecField := by
  intro x _; refine ⟨1, top_unique fun v _ ↦ ?_⟩
  set S := hormanderLieBracketSpanAt
    (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3))) heisenbergVecField 1 x
  have hX0 : heisenbergVecField 0 x ∈ S :=
    Submodule.subset_span ⟨heisenbergVecField 0, Or.inl (Or.inr ⟨0, rfl⟩), rfl⟩
  have hX1 : heisenbergVecField 1 x ∈ S :=
    Submodule.subset_span ⟨heisenbergVecField 1, Or.inl (Or.inr ⟨1, rfl⟩), rfl⟩
  have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ S :=
    Submodule.subset_span ⟨_, Or.inr ⟨heisenbergVecField 0, Or.inr ⟨0, rfl⟩,
      heisenbergVecField 1, Or.inr ⟨1, rfl⟩, rfl⟩, congrFun lieBracket_heisenbergVecField x⟩
  have he0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ S := by
    simpa [heisenbergVecField_zero] using
      Submodule.add_mem S hX0 (Submodule.smul_mem S (x 1 / 2) he2)
  have he1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ S := by
    simpa [heisenbergVecField_one] using
      Submodule.sub_mem S hX1 (Submodule.smul_mem S (x 0 / 2) he2)
  rw [← sum_coord_smul_single v, Fin.sum_univ_three]
  exact Submodule.add_mem S
    (Submodule.add_mem S (Submodule.smul_mem S (v 0) he0) (Submodule.smul_mem S (v 1) he1))
    (Submodule.smul_mem S (v 2) he2)

end BaseCasesAndWitnesses

/-! ### Hypothesis-Sharpness Counterexamples -/

section HypothesisSharpness

private lemma lieBracket_const_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : VectorField.lieBracket ℝ (fun _ : E ↦ a) (fun _ : E ↦ b) = 0 := by
  ext x; simp [VectorField.lieBracket_eq]

private lemma hormanderLieBracketSet_const_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Type*} (v₀ : E) (v : κ → E) (r : ℕ) {W : E → E}
    (hW : W ∈ hormanderLieBracketSet (fun _ : E ↦ v₀) (fun j _ ↦ v j) r) :
    ∃ w ∈ Submodule.span ℝ ({v₀} ∪ Set.range v), W = fun _ ↦ w := by
  induction r generalizing W with
  | zero =>
    rcases hW with rfl | ⟨j, rfl⟩
    · exact ⟨v₀, Submodule.subset_span (Or.inl rfl), rfl⟩
    · exact ⟨v j, Submodule.subset_span (Or.inr ⟨j, rfl⟩), rfl⟩
  | succ r ih =>
    rcases hW with hW | ⟨Y, hY, Z, hZ, rfl⟩
    · exact ih hW
    · obtain ⟨wZ, _, rfl⟩ := ih hZ
      rcases hY with rfl | ⟨j, rfl⟩ <;>
        exact ⟨0, Submodule.zero_mem _, lieBracket_const_const _ wZ⟩

private lemma not_satisfiesHormanderBracketOn_const_of_span_ne_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}
    {Ω : Set E} (hΩ : Ω.Nonempty) (v₀ : E) (v : κ → E)
    (hspan : Submodule.span ℝ ({v₀} ∪ Set.range v) ≠ ⊤) :
    ¬SatisfiesHormanderBracketOn Ω (fun _ : E ↦ v₀) (fun j _ ↦ v j) := by
  intro hbr; obtain ⟨x, hx⟩ := hΩ; obtain ⟨r, hr⟩ := hbr x hx
  have hle : hormanderLieBracketSpanAt (fun _ : E ↦ v₀) (fun j _ ↦ v j) r x ≤
      Submodule.span ℝ ({v₀} ∪ Set.range v) := by
    rw [hormanderLieBracketSpanAt_def, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hormanderLieBracketSet_const_mem v₀ v r hW; exact hw
  rw [hr] at hle; exact hspan (top_unique hle)

private abbrev surfaceE0 : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) :=
  ofFun ⊤ (1 : EuclideanSpace ℝ (Fin 2) → ℂ)
    (volume.map ((↑) : (ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) → _)) ⊤

private lemma exists_nonHypoelliptic_of_annihilates_surfaceE0
    (P : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ) →L[ℝ]
      𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ)) (hP : P surfaceE0 = 0) :
    ∃ u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ),
      P u = 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ u.singularSupport ∧
      ¬(u.singularSupport ⊆ (P u).singularSupport) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ surfaceE0.singularSupport := by
    rw [← fst_image_waveFrontSet]
    exact ⟨(0, EuclideanSpace.single 1 (1 : ℝ)), waveFrontSet_surface_e0_nonempty, rfl⟩
  refine ⟨surfaceE0, hP, h0, fun hsub ↦ ?_⟩
  have hmem := hsub h0; rw [hP, singularSupport_zero] at hmem; exact notMem_empty _ hmem

/-- **Hypothesis sharpness (missing-bracket transport on `ℝ²`):** `∂_{e₀}` fails Hörmander's
bracket condition and is not hypoelliptic—there exists `u` on `ℝ²` with `∂_{e₀} u = 0` yet
`0 ∈ u.singularSupport`, refuting `u.singularSupport ⊆ (P u).singularSupport`. -/
theorem exists_transport_not_hypoelliptic :
    ¬SatisfiesHormanderBracketOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
    ∃ u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ),
      sumOfSquaresDistCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
          (X₀ := fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (X := (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 2) → _)) (c := fun _ ↦ (0 : ℂ))
          contDiffOn_const (fun j : PEmpty ↦ j.elim) contDiffOn_const u = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ u.singularSupport ∧
      ¬(u.singularSupport ⊆
        (sumOfSquaresDistCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
          (X₀ := fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (X := (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 2) → _)) (c := fun _ ↦ (0 : ℂ))
          contDiffOn_const (fun j : PEmpty ↦ j.elim) contDiffOn_const u).singularSupport) := by
  refine ⟨?_, exists_nonHypoelliptic_of_annihilates_surfaceE0 _ ?_⟩
  · rw [show (PEmpty.elim : PEmpty → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun j _ ↦ j.elim from funext fun j ↦ j.elim]
    refine not_satisfiesHormanderBracketOn_const_of_span_ne_top ⟨0, Set.mem_univ _⟩
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) PEmpty.elim ?_
    simpa [Set.range_eq_empty] using span_single_ne_top_fin2 0
  · rw [sumOfSquaresDistCLM_apply, vecFieldDistCLM_const_eq_lineDerivOp, smulLeftOnCLM_zero,
      zero_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_zero]
    exact lineDeriv_e0_surface_eq_zero

/-- **Hypothesis sharpness (degenerate second-order operator `∂_{e₀}²` on `ℝ²`):** `∂_{e₀}²` fails
Hörmander's bracket condition and is not hypoelliptic—there exists `u` on `ℝ²` with `∂_{e₀}² u = 0`
yet `0 ∈ u.singularSupport`, refuting `u.singularSupport ⊆ (P u).singularSupport`. -/
theorem exists_degenerate_secondOrder_not_hypoelliptic :
    ¬SatisfiesHormanderBracketOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun (_ : Unit) _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
    ∃ u : 𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℂ),
      sumOfSquaresDistCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
          (X₀ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (X := fun (_ : Unit) _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (c := fun _ ↦ (0 : ℂ)) contDiffOn_const (fun _ ↦ contDiffOn_const)
          contDiffOn_const u = 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ u.singularSupport ∧
      ¬(u.singularSupport ⊆
        (sumOfSquaresDistCLM (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin 2))))
          (X₀ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (X := fun (_ : Unit) _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (c := fun _ ↦ (0 : ℂ)) contDiffOn_const (fun _ ↦ contDiffOn_const)
          contDiffOn_const u).singularSupport) := by
  refine ⟨?_, exists_nonHypoelliptic_of_annihilates_surfaceE0 _ ?_⟩
  · refine not_satisfiesHormanderBracketOn_const_of_span_ne_top ⟨0, Set.mem_univ _⟩
      (0 : EuclideanSpace ℝ (Fin 2)) (fun _ : Unit ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ?_
    rw [show Set.range (fun _ : Unit ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} by ext w; simp,
      Submodule.span_union, Submodule.span_zero_singleton, bot_sup_eq]
    exact span_single_ne_top_fin2 0
  · rw [sumOfSquaresDistCLM_apply, vecFieldDistCLM_zero, smulLeftOnCLM_zero, zero_apply, zero_add,
      add_zero, Finset.univ_unique, Finset.sum_singleton, vecFieldDistCLM_const_eq_lineDerivOp,
      vecFieldDistCLM_const_eq_lineDerivOp, lineDeriv_e0_surface_eq_zero,
      lineDerivOp_eq_lineDerivCLM, map_zero]

end HypothesisSharpness

/-! ### Hörmander's Sum-of-Squares Hypoellipticity Theorem and Corollaries -/

section HormanderHypoellipticityTheorem

/-- **Hörmander's Sum-of-Squares Lie Bracket Hypoellipticity Theorem.**
Let `Ω ⊆ ℝⁿ` be open, let `X₀` and `X_j` (`j : κ`, `κ` finite) be smooth real vector fields on
`Ω`, and let `c : ℝⁿ → ℂ` be smooth on `Ω`. If the iterated Lie brackets of `X₀` and `X_j` span
`ℝⁿ` at every point of `Ω`, then the sum-of-squares operator `P = X₀ + ∑ j, X_j² + c` is
hypoelliptic on `Ω`: every distribution `u ∈ 𝓓'(Ω, ℂ)` satisfies `singsupp(u) ⊆ singsupp(P u)`.

Reference: L. Hörmander, *Hypoelliptic second order differential equations*, Acta Math. 119
(1967), 147–171; J. J. Kohn, *Pseudo-differential operators and hypoellipticity*, Proc. Symp. Pure
Math. 23 (1973), 61–69. -/
theorem hormander_sumOfSquares_hypoelliptic {n : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {X₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℂ}
    (hX₀ : ContDiffOn ℝ ∞ X₀ Ω)
    (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω)
    (hbr : SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n))) X₀ X)
    (u : 𝓓'(Ω, ℂ)) :
    u.singularSupport ⊆ (sumOfSquaresDistCLM hX₀ hX hc u).singularSupport := by
  intro x₀ hx₀u
  obtain ⟨hx₀, hns⟩ := mem_singularSupport_iff_not_isSmoothNear.1 hx₀u
  refine mem_singularSupport_iff_not_isSmoothNear.2 ⟨hx₀, fun hPu_sm ↦ hns ?_⟩
  obtain ⟨r, hr⟩ := hbr x₀ hx₀
  rw [hormanderLieBracketSpanAt_def] at hr
  exact Hormander.isSmoothNear_of_hormander_local hX₀ hX hc
    (hormanderLieBracketSet_zero X₀ X) (hormanderLieBracketSet_succ X₀ X)
    hx₀ hr (by simp only [sumOfSquaresDistCLM_apply, vecFieldDistCLM_apply]) hPu_sm

end HormanderHypoellipticityTheorem

section HormanderCorollaries

variable {n : ℕ} {κ : Type*} [Fintype κ] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {X₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {X : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : EuclideanSpace ℝ (Fin n) → ℂ}
  (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω) (hc : ContDiffOn ℝ ∞ c Ω)

/-- Under Hörmander's Lie-bracket condition on `Ω`, `singsupp(P u) = singsupp(u)`. -/
theorem singularSupport_sumOfSquaresDistCLM_eq
    (hbr : SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n))) X₀ X) (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM hX₀ hX hc u).singularSupport = u.singularSupport :=
  (singularSupport_sumOfSquaresDistCLM_subset hX₀ hX hc u).antisymm
    (hormander_sumOfSquares_hypoelliptic hX₀ hX hc hbr u)

/-- Local smoothness transfer: if `P u` is smooth near `x`, then `u` is smooth near `x`. -/
theorem isSmoothNear_of_sumOfSquaresDistCLM
    (hbr : SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n))) X₀ X)
    {u : 𝓓'(Ω, ℂ)} {x : EuclideanSpace ℝ (Fin n)}
    (hPu : (sumOfSquaresDistCLM hX₀ hX hc u).IsSmoothNear x) : u.IsSmoothNear x := by
  have hxΩ : x ∈ Ω := let ⟨_, _, hUΩ, hxU, _⟩ := hPu; hUΩ hxU
  by_contra hns
  exact (mem_singularSupport_iff_not_isSmoothNear.1
    (hormander_sumOfSquares_hypoelliptic hX₀ hX hc hbr u
      (mem_singularSupport_iff_not_isSmoothNear.2 ⟨hxΩ, hns⟩))).2 hPu

/-- Homogeneous equation singular-support vanishing: if `P u = 0`, then `u.singularSupport = ∅`. -/
theorem singularSupport_eq_empty_of_sumOfSquaresDistCLM_eq_zero
    (hbr : SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n))) X₀ X)
    {u : 𝓓'(Ω, ℂ)} (hPu : sumOfSquaresDistCLM hX₀ hX hc u = 0) : u.singularSupport = ∅ := by
  rw [← singularSupport_sumOfSquaresDistCLM_eq hX₀ hX hc hbr u, hPu, singularSupport_zero]

/-- Homogeneous equation smoothness: every solution of `P u = 0` is smooth near every `x ∈ Ω`. -/
theorem isSmoothNear_of_sumOfSquaresDistCLM_eq_zero
    (hbr : SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n))) X₀ X)
    {u : 𝓓'(Ω, ℂ)} (hPu : sumOfSquaresDistCLM hX₀ hX hc u = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : u.IsSmoothNear x := by
  by_contra hns
  have hmem : x ∈ u.singularSupport := mem_singularSupport_iff_not_isSmoothNear.2 ⟨hx, hns⟩
  rw [singularSupport_eq_empty_of_sumOfSquaresDistCLM_eq_zero hX₀ hX hc hbr hPu] at hmem
  exact notMem_empty _ hmem

/-- Open-set smooth-representation transfer: if `P u` admits a smooth representation on an open
subset `U ⊆ Ω`, then `u` is smooth near every point of `U`. -/
theorem isSmoothNear_of_hasSmoothRepOn_sumOfSquaresDistCLM
    (hbr : SatisfiesHormanderBracketOn (Ω : Set (EuclideanSpace ℝ (Fin n))) X₀ X)
    {u : 𝓓'(Ω, ℂ)} {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U) (hUΩ : U ⊆ Ω)
    (hrep : (sumOfSquaresDistCLM hX₀ hX hc u).HasSmoothRepOn U)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) : u.IsSmoothNear x :=
  isSmoothNear_of_sumOfSquaresDistCLM hX₀ hX hc hbr ⟨U, hUo, hUΩ, hxU, hrep⟩

end HormanderCorollaries

section ConcreteHypoellipticityCorollaries

/-- **Hypoellipticity of the heat operator:** on any open `Ω ⊆ ℝ²`,
`singsupp((∂_{e₁}² - ∂_{e₀}) u) = singsupp(u)`. -/
theorem singularSupport_heat_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : 𝓓'(Ω, ℂ)) :
    (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
        (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} u) -
      ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} u).singularSupport =
      u.singularSupport := by
  rw [← sumOfSquaresDistCLM_heat_apply]
  exact singularSupport_sumOfSquaresDistCLM_eq (Ω := Ω)
    (X₀ := fun _ ↦ -EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (X := fun (_ : Unit) _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (c := fun _ ↦ (0 : ℂ))
    contDiffOn_const (fun _ ↦ contDiffOn_const) contDiffOn_const
    (satisfiesHormanderBracketOn_heat Ω) u

/-- **Hypoellipticity of Kolmogorov's step-1 operator:** on any open `Ω ⊆ ℝ²`,
`x₁ ∂_{x₀} + ∂_{x₁}²` preserves the singular support of every distribution `u ∈ 𝓓'(Ω, ℂ)`. -/
theorem singularSupport_kolmogorov_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM (Ω := Ω)
      (X₀ := fun x ↦ x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (X := fun (_ : Unit) _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (c := fun _ ↦ (0 : ℂ))
      contDiff_kolmogorovDrift.contDiffOn (fun _ ↦ contDiffOn_const)
      contDiffOn_const u).singularSupport = u.singularSupport :=
  singularSupport_sumOfSquaresDistCLM_eq _ _ _ (satisfiesHormanderBracketOn_kolmogorov Ω) u

/-- **Hypoellipticity of the Heisenberg sub-Laplacian:** on any open `Ω ⊆ ℝ³`, `X₀² + X₁²`
preserves the singular support of every distribution `u ∈ 𝓓'(Ω, ℂ)`. -/
theorem singularSupport_heisenberg_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} (u : 𝓓'(Ω, ℂ)) :
    (sumOfSquaresDistCLM (Ω := Ω) (X₀ := fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)))
      (X := heisenbergVecField) (c := fun _ ↦ (0 : ℂ))
      contDiffOn_const (fun j : Fin 2 ↦ (contDiff_heisenbergVecField j).contDiffOn)
      contDiffOn_const u).singularSupport = u.singularSupport :=
  singularSupport_sumOfSquaresDistCLM_eq _ _ _ (satisfiesHormanderBracketOn_heisenberg Ω) u

end ConcreteHypoellipticityCorollaries

end PaperLib.Distribution
