/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StokesPressureCommutator
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic

import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complex Sobolev Spaces, Dual Norms, Green Identities, and Complex Helmholtz--Leray Bounds

This module develops (under standard Lean axioms) the complex Hilbert Sobolev framework,
`(H¹(Ω))^*` dual-norm bounds, complex Green integration-by-parts identities, sectoral `L²`
coercivity for `s u - Δ u`, and the complexified Helmholtz--Leray gradient projection duality
bound used in `PaperLib.Analysis.PDE.DirichletStokesResolvent.Resolvent`.

## Main definitions

* `PaperLib.Analysis.PDE.ComplexSobolevHk`, `PaperLib.Analysis.PDE.ComplexSobolevHkVec`,
  `PaperLib.Analysis.PDE.ComplexSobolevH1Vec`, `PaperLib.Analysis.PDE.ComplexVecL2`,
  `PaperLib.Analysis.PDE.ComplexGradL2`, `PaperLib.Analysis.PDE.ComplexHasZeroDirichletTrace`
* `PaperLib.Analysis.PDE.conjW12L`, `PaperLib.Analysis.PDE.complexSobolevHkVecCastLEL`,
  `PaperLib.Analysis.PDE.complexVecH1ValueL`, `PaperLib.Analysis.PDE.complexVecH2ValueL`,
  `PaperLib.Analysis.PDE.complexGradL`, `PaperLib.Analysis.PDE.complexVecGradL`,
  `PaperLib.Analysis.PDE.complexVecLaplacianL`, `PaperLib.Analysis.PDE.complexDivL`,
  `PaperLib.Analysis.PDE.complexDivGradSubLaplacianL`,
  `PaperLib.Analysis.PDE.complexGradProjectionL`
* `PaperLib.Analysis.PDE.complexH1DualFunctional`
* `PaperLib.Analysis.PDE.complexL2Inner`, `PaperLib.Analysis.PDE.complexVecL2Inner`

## Main results

* `PaperLib.Analysis.PDE.norm_complexH1DualFunctional_le`,
  `PaperLib.Analysis.PDE.norm_setIntegral_mul_conj_le_complexH1Dual`
* `PaperLib.Analysis.PDE.complexVecL2Inner_neg_laplacian_self`,
  `PaperLib.Analysis.PDE.complexVecL2Inner_grad_eq_neg_div`
* `PaperLib.Analysis.PDE.norm_sq_smul_sub_complexVecLaplacianL`,
  `PaperLib.Analysis.PDE.norm_sq_add_laplacian_le_smul_sub_complexVecLaplacianL`,
  `PaperLib.Analysis.PDE.norm_smul_value_le_smul_sub_complexVecLaplacianL`,
  `PaperLib.Analysis.PDE.norm_laplacian_le_smul_sub_complexVecLaplacianL`
* `PaperLib.Analysis.PDE.norm_complexGradProjectionL_le`,
  `PaperLib.Analysis.PDE.complexGradProjectionL_grad`,
  `PaperLib.Analysis.PDE.complexVecL2Inner_complexGradProjectionL_grad`,
  `PaperLib.Analysis.PDE.norm_complexGradProjectionL_value_le`

## References

* J.-G. Liu, J. Liu, and R. L. Pego, *Stability and convergence of efficient Navier-Stokes
  solvers via a commutator estimate*, Comm. Pure Appl. Math. **60** (2007), no. 10, 1443--1487.
  DOI: `10.1002/cpa.20178`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*, 2nd ed.,
  Springer Monographs in Mathematics, Springer, 2011. DOI: `10.1007/978-0-387-09620-9`.
* R. Temam, *Navier-Stokes Equations and Nonlinear Functional Analysis*, 2nd ed., SIAM, 1995.
  DOI: `10.1137/1.9781611970050`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal Real

namespace PaperLib.Analysis.PDE

/-! ### Section 1: Complex Sobolev Spaces, Differential Operators, and `(H¹(Ω))^*` Dual Norm -/

section ComplexSpacesAndDualNorm

variable {d : ℕ}

/-- Complex scalar Sobolev space `H^m(Ω; ℂ) = W^{m,2}(Ω; ℝ) × W^{m,2}(Ω; ℝ)` equipped with the
Hilbert norm `‖q‖ = √(‖q_re‖² + ‖q_im‖²)`. -/
abbrev ComplexSobolevHk (Ω : Opens (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Type _ :=
  WithLp 2 (Complexification (Wkp volume Ω 2 m))

/-- Complex vector Sobolev space `H^m(Ω; ℂ^d) = H^m(Ω; ℝ^d) × H^m(Ω; ℝ^d)` equipped with the
Hilbert norm `‖u‖ = √(‖u_re‖² + ‖u_im‖²)`. -/
abbrev ComplexSobolevHkVec (Ω : Opens (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Type _ :=
  WithLp 2 (Complexification (SobolevHkVec Ω m))

/-- Complex first-order vector Sobolev space `H¹(Ω; ℂ^d)`. -/
abbrev ComplexSobolevH1Vec (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  WithLp 2 (Complexification (SobolevH1Vec Ω))

/-- Complex `L²(Ω; ℂ^d)` vector field space. -/
abbrev ComplexVecL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  WithLp 2 (Complexification
    (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))

/-- Complex `L²(Ω; ℂ^{d × d})` weak-gradient tensor space. -/
abbrev ComplexGradL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  WithLp 2 (Complexification (PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))))

/-- Zero-trace predicate `u ∈ H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)`: each real and imaginary coordinate
component has zero Dirichlet trace in `W^{2,2}(Ω; ℝ)`. -/
@[expose]
def ComplexHasZeroDirichletTrace {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ComplexSobolevHkVec Ω 2) : Prop :=
  (∀ i : Fin d, HasZeroDirichletTrace (u.ofLp.re i)) ∧
    (∀ i : Fin d, HasZeroDirichletTrace (u.ofLp.im i))

/-- Definitional unfolding of `ComplexHasZeroDirichletTrace`. -/
theorem complexHasZeroDirichletTrace_def {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ComplexSobolevHkVec Ω 2) :
    ComplexHasZeroDirichletTrace u =
      ((∀ i : Fin d, HasZeroDirichletTrace (u.ofLp.re i)) ∧
        (∀ i : Fin d, HasZeroDirichletTrace (u.ofLp.im i))) :=
  rfl

/-- Logical equivalence characterization of `ComplexHasZeroDirichletTrace`. -/
theorem complexHasZeroDirichletTrace_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : ComplexSobolevHkVec Ω 2) :
    ComplexHasZeroDirichletTrace u ↔
      (∀ i : Fin d, HasZeroDirichletTrace (u.ofLp.re i)) ∧
        (∀ i : Fin d, HasZeroDirichletTrace (u.ofLp.im i)) :=
  Iff.rfl

private lemma w12Complex_smul_real_re {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    (q : W12Complex volume Ω) : (c • q).re = c • q.re := by
  rw [← IsScalarTower.algebraMap_smul ℂ c q, Complex.coe_algebraMap, W12Complex.re_smul]; simp

private lemma w12Complex_smul_real_im {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    (q : W12Complex volume Ω) : (c • q).im = c • q.im := by
  rw [← IsScalarTower.algebraMap_smul ℂ c q, Complex.coe_algebraMap, W12Complex.im_smul]; simp

/-- Complex conjugation `q ↦ q_re - i q_im` as an `ℝ`-linear map on `H¹(Ω; ℂ)`. -/
@[expose]
def conjW12L (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W12Complex volume Ω →L[ℝ] W12Complex volume Ω :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ W12Complex.mk q.re (-q.im)
      map_add' := fun q r ↦ W12Complex.ext rfl (by simp [add_comm])
      map_smul' := fun c q ↦ W12Complex.ext (by
        simp [w12Complex_smul_real_re]) (by
        simp [w12Complex_smul_real_im, smul_neg]) }
    1 fun q ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖W12Complex.mk q.re (-q.im)‖ ^ 2 ≤ ‖q‖ ^ 2
      rw [W12Complex.norm_sq_eq, W12Complex.norm_sq_eq, W12Complex.re_mk, W12Complex.im_mk,
        norm_neg]

@[simp]
theorem conjW12L_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W12Complex volume Ω) :
    conjW12L Ω q = W12Complex.mk q.re (-q.im) :=
  rfl

/-- Complex conjugation on `H¹(Ω; ℂ)` preserves the `H¹` norm. -/
theorem norm_conjW12L (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W12Complex volume Ω) :
    ‖conjW12L Ω q‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), conjW12L_apply, W12Complex.norm_sq_eq,
    W12Complex.norm_sq_eq, W12Complex.re_mk, W12Complex.im_mk, norm_neg]

/-- Almost everywhere on `Ω`, `W12Complex.value (conjW12L Ω q)` equals the pointwise complex
conjugate of `W12Complex.value q`. -/
theorem value_conjW12L_ae (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W12Complex volume Ω) :
    (W12Complex.value (conjW12L Ω q) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ starRingEnd ℂ (W12Complex.value q x) := by
  filter_upwards [W12Complex.value_apply_ae (conjW12L Ω q), W12Complex.value_apply_ae q,
    W1p.value_neg_ae q.im] with x h1 h2 hneg
  rw [h1, h2, conjW12L_apply, W12Complex.re_mk, W12Complex.im_mk, hneg, Pi.neg_apply]
  apply Complex.ext <;> simp

/-- Order-lowering embedding `H^m(Ω; ℂ^d) →L[ℂ] H^k(Ω; ℂ^d)` for `k ≤ m`. -/
def complexSobolevHkVecCastLEL (Ω : Opens (EuclideanSpace ℝ (Fin d))) {k m : ℕ} (hkm : k ≤ m) :
    ComplexSobolevHkVec Ω m →L[ℂ] ComplexSobolevHkVec Ω k :=
  (sobolevHkVecCastLEL (Ω := Ω) hkm).complexifyL2

/-- Continuous `ℂ`-linear value map `H¹(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexVecH1ValueL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexSobolevH1Vec Ω →L[ℂ] ComplexVecL2 Ω :=
  (((piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toContinuousLinearEquiv
    |>.toContinuousLinearMap).comp (sobolevH1VecValueL (Ω := Ω))).complexifyL2

/-- Continuous `ℂ`-linear value map `H²(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexVecH2ValueL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexSobolevHkVec Ω 2 →L[ℂ] ComplexVecL2 Ω :=
  (complexVecH1ValueL Ω).comp (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega))

/-- Continuous `ℂ`-linear gradient map `∇ : H¹(Ω; ℂ) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexGradL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W12Complex volume Ω →L[ℂ] ComplexVecL2 Ω :=
  (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).complexifyL2

/-- Continuous `ℂ`-linear weak Jacobian gradient `∇ : H¹(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^{d × d})`. -/
def complexVecGradL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexSobolevH1Vec Ω →L[ℂ] ComplexGradL2 Ω :=
  (sobolevGradL (Ω := Ω)).complexifyL2

/-- Complex weak Laplacian `Δ : H²(Ω; ℂ^d) →L[ℂ] L²(Ω; ℂ^d)`. -/
def complexVecLaplacianL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexSobolevHkVec Ω 2 →L[ℂ] ComplexVecL2 Ω :=
  (vecRealLaplacianL (Ω := Ω)).complexifyL2

/-- Complex weak divergence `div : H²(Ω; ℂ^d) →L[ℂ] H¹(Ω; ℂ)`. -/
def complexDivL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexSobolevHkVec Ω 2 →L[ℂ] W12Complex volume Ω :=
  ((wkpCastLEL (Ω := Ω) (le_refl 1)).comp (sobolevDivHkL (Ω := Ω) 1)).complexifyL2

/-- Complex differential operator `u ↦ Δ u - ∇(div u)` from `H²(Ω; ℂ^d)` to `L²(Ω; ℂ^d)`. -/
def complexDivGradSubLaplacianL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ComplexSobolevHkVec Ω 2 →L[ℂ] ComplexVecL2 Ω :=
  (divGradSubLaplacianL (Ω := Ω)).complexifyL2

theorem complexSobolevHkVecCastLEL_re (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {k m : ℕ} (hkm : k ≤ m) (u : ComplexSobolevHkVec Ω m) :
    (complexSobolevHkVecCastLEL Ω hkm u).ofLp.re = sobolevHkVecCastLEL hkm u.ofLp.re := by
  rw [complexSobolevHkVecCastLEL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

theorem complexSobolevHkVecCastLEL_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {k m : ℕ} (hkm : k ≤ m) (u : ComplexSobolevHkVec Ω m) :
    (complexSobolevHkVecCastLEL Ω hkm u).ofLp.im = sobolevHkVecCastLEL hkm u.ofLp.im := by
  rw [complexSobolevHkVecCastLEL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

theorem complexVecH1ValueL_re (Ω : Opens (EuclideanSpace ℝ (Fin d))) (v : ComplexSobolevH1Vec Ω) :
    (complexVecH1ValueL Ω v).ofLp.re =
      piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL v.ofLp.re) := by
  rw [complexVecH1ValueL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.comp_apply]; rfl

theorem complexVecH1ValueL_im (Ω : Opens (EuclideanSpace ℝ (Fin d))) (v : ComplexSobolevH1Vec Ω) :
    (complexVecH1ValueL Ω v).ofLp.im =
      piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL v.ofLp.im) := by
  rw [complexVecH1ValueL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im, ContinuousLinearMap.comp_apply]; rfl

theorem complexVecH2ValueL_re (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexVecH2ValueL Ω u).ofLp.re =
      piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.re)) :=
  (complexVecH1ValueL_re Ω _).trans
    (congrArg (fun x ↦ piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (sobolevH1VecValueL x)) (complexSobolevHkVecCastLEL_re Ω (show 1 ≤ 2 by omega) u))

theorem complexVecH2ValueL_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexVecH2ValueL Ω u).ofLp.im =
      piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.im)) :=
  (complexVecH1ValueL_im Ω _).trans
    (congrArg (fun x ↦ piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (sobolevH1VecValueL x)) (complexSobolevHkVecCastLEL_im Ω (show 1 ≤ 2 by omega) u))

theorem complexVecH2ValueL_norm_sq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    ‖complexVecH2ValueL Ω u‖ ^ 2 =
      ‖piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.re))‖ ^ 2 +
      ‖piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.im))‖ ^ 2 := by
  rw [WithLp.complexification_norm_sq_eq, complexVecH2ValueL_re, complexVecH2ValueL_im]

theorem complexGradL_re (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W12Complex volume Ω) :
    (complexGradL Ω q).ofLp.re = W1p.gradientL q.re := by
  rw [complexGradL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, W12Complex.re_def]

theorem complexGradL_im (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W12Complex volume Ω) :
    (complexGradL Ω q).ofLp.im = W1p.gradientL q.im := by
  rw [complexGradL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im, W12Complex.im_def]

theorem complexGradL_norm_sq (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : W12Complex volume Ω) :
    ‖complexGradL Ω q‖ ^ 2 = ‖W1p.gradient q.re‖ ^ 2 + ‖W1p.gradient q.im‖ ^ 2 := by
  rw [WithLp.complexification_norm_sq_eq, complexGradL_re, complexGradL_im,
    W1p.gradientL_apply, W1p.gradientL_apply]

theorem complexVecGradL_re (Ω : Opens (EuclideanSpace ℝ (Fin d))) (v : ComplexSobolevH1Vec Ω) :
    (complexVecGradL Ω v).ofLp.re = sobolevGradL v.ofLp.re := by
  rw [complexVecGradL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

theorem complexVecGradL_im (Ω : Opens (EuclideanSpace ℝ (Fin d))) (v : ComplexSobolevH1Vec Ω) :
    (complexVecGradL Ω v).ofLp.im = sobolevGradL v.ofLp.im := by
  rw [complexVecGradL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

theorem complexVecGradL_cast_re (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)).ofLp.re =
      sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.re) :=
  (complexVecGradL_re Ω _).trans
    (congrArg sobolevGradL (complexSobolevHkVecCastLEL_re Ω (show 1 ≤ 2 by omega) u))

theorem complexVecGradL_cast_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)).ofLp.im =
      sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.im) :=
  (complexVecGradL_im Ω _).trans
    (congrArg sobolevGradL (complexSobolevHkVecCastLEL_im Ω (show 1 ≤ 2 by omega) u))

theorem complexVecGradL_cast_norm_sq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 =
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.re)‖ ^ 2 +
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.im)‖ ^ 2 := by
  rw [WithLp.complexification_norm_sq_eq, complexVecGradL_cast_re, complexVecGradL_cast_im]

theorem complexVecLaplacianL_re (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexVecLaplacianL Ω u).ofLp.re = vecRealLaplacianL u.ofLp.re := by
  rw [complexVecLaplacianL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

theorem complexVecLaplacianL_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexVecLaplacianL Ω u).ofLp.im = vecRealLaplacianL u.ofLp.im := by
  rw [complexVecLaplacianL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

theorem complexVecLaplacianL_norm_sq (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    ‖complexVecLaplacianL Ω u‖ ^ 2 =
      ‖vecRealLaplacianL u.ofLp.re‖ ^ 2 + ‖vecRealLaplacianL u.ofLp.im‖ ^ 2 := by
  rw [WithLp.complexification_norm_sq_eq, complexVecLaplacianL_re, complexVecLaplacianL_im]

theorem complexDivL_re (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : ComplexSobolevHkVec Ω 2) :
    (complexDivL Ω u).re =
      wkpCastLEL (Ω := Ω) (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u.ofLp.re) := by
  let T : SobolevHkVec Ω 2 →L[ℝ] W1p volume Ω 2 :=
    (wkpCastLEL (Ω := Ω) (le_refl 1)).comp (sobolevDivHkL (Ω := Ω) 1)
  change (T.complexifyL2 u).ofLp.re = T u.ofLp.re
  rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]

theorem complexDivL_im (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : ComplexSobolevHkVec Ω 2) :
    (complexDivL Ω u).im =
      wkpCastLEL (Ω := Ω) (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 u.ofLp.im) := by
  let T : SobolevHkVec Ω 2 →L[ℝ] W1p volume Ω 2 :=
    (wkpCastLEL (Ω := Ω) (le_refl 1)).comp (sobolevDivHkL (Ω := Ω) 1)
  change (T.complexifyL2 u).ofLp.im = T u.ofLp.im
  rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]

theorem complexDivGradSubLaplacianL_re (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexDivGradSubLaplacianL Ω u).ofLp.re = divGradSubLaplacianL u.ofLp.re := by
  rw [complexDivGradSubLaplacianL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

theorem complexDivGradSubLaplacianL_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    (complexDivGradSubLaplacianL Ω u).ofLp.im = divGradSubLaplacianL u.ofLp.im := by
  rw [complexDivGradSubLaplacianL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

@[simp]
theorem complexDivGradSubLaplacianL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) :
    complexDivGradSubLaplacianL Ω u =
      complexVecLaplacianL Ω u - complexGradL Ω (complexDivL Ω u) := by
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · have hre := congrArg W1p.gradientL (complexDivL_re Ω u).symm
    rw [WithLp.ofLp_sub, Complexification.sub_re, complexDivGradSubLaplacianL_re,
      divGradSubLaplacianL_apply, complexVecLaplacianL_re, complexGradL_re, hre]
  · have him := congrArg W1p.gradientL (complexDivL_im Ω u).symm
    rw [WithLp.ofLp_sub, Complexification.sub_im, complexDivGradSubLaplacianL_im,
      divGradSubLaplacianL_apply, complexVecLaplacianL_im, complexGradL_im, him]

theorem gradientL_constW1p {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    W1p.gradientL (constW1p hfin c) = 0 := by
  rw [W1p.gradientL_apply, gradient_constW1p]

theorem norm_W12Complex_value_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : W12Complex volume Ω) :
    ‖W12Complex.value q‖ ≤ ‖q‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [W12Complex.norm_sq_eq_value_grad]
  linarith [sq_nonneg ‖W12Complex.gradRe q‖, sq_nonneg ‖W12Complex.gradIm q‖]

theorem norm_complexGradL_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : W12Complex volume Ω) :
    ‖complexGradL Ω q‖ ≤ ‖q‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [complexGradL_norm_sq, W12Complex.norm_sq_eq_value_grad,
    ← W12Complex.gradRe_def q, ← W12Complex.gradIm_def q]
  linarith [sq_nonneg ‖W12Complex.value q‖]

private lemma integrable_l2_mul_w12Value (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W12Complex volume Ω) :
    Integrable (fun x ↦ g x * W12Complex.value φ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Lp.memLp g).integrable_mul (Lp.memLp (W12Complex.value φ))

theorem norm_setIntegral_l2_mul_w12Value_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W12Complex volume Ω) :
    ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * W12Complex.value φ x‖ ≤
      ‖g‖ * ‖φ‖ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have h1 : ‖∫ x, g x * W12Complex.value φ x ∂μ‖ ≤
      ∫ x, ‖g x‖ * ‖W12Complex.value φ x‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_mul]
  have hp2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h2 : ∫ x, ‖g x‖ * ‖W12Complex.value φ x‖ ∂μ ≤
      ‖g‖ * ‖W12Complex.value φ‖ := by
    have hhl := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
      ⟨by norm_num, by norm_num, by norm_num⟩
      (Eventually.of_forall fun x ↦ norm_nonneg (g x))
      (Eventually.of_forall fun x ↦ norm_nonneg (W12Complex.value φ x))
      (hp2.symm ▸ (Lp.memLp g).norm) (hp2.symm ▸ (Lp.memLp (W12Complex.value φ)).norm)
    have hn_g : (∫ a, ‖g a‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖g‖ := by
      have hsq : ∫ a, ‖g a‖ ^ (2 : ℝ) ∂μ = ‖g‖ ^ 2 := by
        simpa [Real.rpow_two] using Lp.integral_norm_sq_eq_norm_sq g
      rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg g)]
    have hn_v : (∫ a, ‖W12Complex.value φ a‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        ‖W12Complex.value φ‖ := by
      have hsq : ∫ a, ‖W12Complex.value φ a‖ ^ (2 : ℝ) ∂μ = ‖W12Complex.value φ‖ ^ 2 := by
        simpa [Real.rpow_two] using Lp.integral_norm_sq_eq_norm_sq (W12Complex.value φ)
      rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    rwa [hn_g, hn_v] at hhl
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (norm_W12Complex_value_le Ω φ)
    (norm_nonneg g)))

/-- The induced continuous `ℂ`-linear functional `Λ_g : H¹(Ω; ℂ) →L[ℂ] ℂ`,
`Λ_g(φ) = ∫_Ω g(x) φ(x) dx`, for `g ∈ L²(Ω; ℂ)`. Its operator norm `‖complexH1DualFunctional Ω g‖`
is the `(H¹(Ω))^*` dual norm `‖g‖_{(H¹(Ω))^*}`. -/
@[expose]
def complexH1DualFunctional (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    W12Complex volume Ω →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * W12Complex.value φ x
      map_add' := fun φ ψ ↦ by
        have hcongr : ∫ x in (Ω : Set _), g x * W12Complex.value (φ + ψ) x =
            ∫ x in (Ω : Set _), (g x * W12Complex.value φ x + g x * W12Complex.value ψ x) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (W12Complex.value φ) (W12Complex.value ψ)] with x hx
          have hadd : W12Complex.value (φ + ψ) = W12Complex.value φ + W12Complex.value ψ := by
            rw [← W12Complex.valueL_apply, map_add,
              W12Complex.valueL_apply, W12Complex.valueL_apply]
          rw [hadd, hx, Pi.add_apply, mul_add]
        rw [hcongr, integral_add (integrable_l2_mul_w12Value Ω g φ)
          (integrable_l2_mul_w12Value Ω g ψ)]
      map_smul' := fun c φ ↦ by
        have hcongr : ∫ x in (Ω : Set _), g x * W12Complex.value (c • φ) x =
            ∫ x in (Ω : Set _), c * (g x * W12Complex.value φ x) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c (W12Complex.value φ)] with x hx
          have hsmul : W12Complex.value (c • φ) = c • W12Complex.value φ := by
            rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
          rw [hsmul, hx, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hcongr, RingHom.id_apply, integral_const_mul, smul_eq_mul] }
    ‖g‖ (norm_setIntegral_l2_mul_w12Value_le Ω g)

@[simp]
theorem complexH1DualFunctional_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W12Complex volume Ω) :
    complexH1DualFunctional Ω g φ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x * W12Complex.value φ x :=
  rfl

/-- **Dual norm bound (part (a))**: `‖g‖_{(H¹(Ω))^*} ≤ ‖g‖_{L²(Ω)}`. -/
theorem norm_complexH1DualFunctional_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖complexH1DualFunctional Ω g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- **Dual pairing bound against conjugates (part (b))**: for every `φ ∈ H¹(Ω; ℂ)`,
`|∫_Ω g(x) conj(φ(x)) dx| ≤ ‖g‖_{(H¹(Ω))^*} ‖φ‖_{H¹(Ω)}`. -/
theorem norm_setIntegral_mul_conj_le_complexH1Dual (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ : W12Complex volume Ω) :
    ‖∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        g x * starRingEnd ℂ (W12Complex.value φ x)‖ ≤
      ‖complexH1DualFunctional Ω g‖ * ‖φ‖ := by
  have hcongr : ∫ x in (Ω : Set _), g x * starRingEnd ℂ (W12Complex.value φ x) =
      complexH1DualFunctional Ω g (conjW12L Ω φ) := by
    rw [complexH1DualFunctional_apply]
    refine integral_congr_ae ?_
    filter_upwards [value_conjW12L_ae Ω φ] with x hx
    rw [hx]
  rw [hcongr, ← norm_conjW12L Ω φ]
  exact (complexH1DualFunctional Ω g).le_opNorm (conjW12L Ω φ)

end ComplexSpacesAndDualNorm

/-! ### Section 2: Complex Integration by Parts, Sectoral Coercivity, and Helmholtz--Leray -/

section ComplexIBPAndHelmholtz

variable {d : ℕ}

/-- Standard Hermitian `L²(Ω; ℂ)` inner product `⟨q, r⟩ = ∫_Ω q(x) conj(r(x)) dx`
(linear in `q`, conjugate-linear in `r`). -/
@[expose]
def complexL2Inner (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q r : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℂ :=
  ⟪r, q⟫_ℂ

/-- Integral formula for `complexL2Inner`. -/
theorem complexL2Inner_eq_integral (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q r : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    complexL2Inner Ω q r =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), q x * starRingEnd ℂ (r x) := by
  rw [complexL2Inner, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp

theorem complexL2Inner_neg_right (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q r : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    complexL2Inner Ω q (-r) = -complexL2Inner Ω q r := by
  rw [complexL2Inner, inner_neg_left, complexL2Inner]

theorem norm_complexL2Inner_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q r : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖complexL2Inner Ω q r‖ ≤ ‖q‖ * ‖r‖ := by
  rw [complexL2Inner]
  exact (norm_inner_le_norm r q).trans_eq (mul_comm _ _)

/-- Standard Hermitian `L²(Ω; ℂ^d)` inner product `⟨v, w⟩` (linear in `v`, conjugate-linear in
`w`). -/
@[expose]
def complexVecL2Inner (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v w : ComplexVecL2 Ω) : ℂ :=
  ⟪w, v⟫_ℂ

theorem complexVecL2Inner_add_left (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v₁ v₂ w : ComplexVecL2 Ω) :
    complexVecL2Inner Ω (v₁ + v₂) w = complexVecL2Inner Ω v₁ w + complexVecL2Inner Ω v₂ w := by
  rw [complexVecL2Inner, inner_add_right, complexVecL2Inner, complexVecL2Inner]

theorem complexVecL2Inner_smul_left (Ω : Opens (EuclideanSpace ℝ (Fin d))) (s : ℂ)
    (v w : ComplexVecL2 Ω) :
    complexVecL2Inner Ω (s • v) w = s * complexVecL2Inner Ω v w := by
  rw [complexVecL2Inner, inner_smul_right, complexVecL2Inner]

theorem complexVecL2Inner_self (Ω : Opens (EuclideanSpace ℝ (Fin d))) (v : ComplexVecL2 Ω) :
    complexVecL2Inner Ω v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexVecL2Inner]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).trans (by norm_cast)

theorem norm_complexVecL2Inner_le (Ω : Opens (EuclideanSpace ℝ (Fin d))) (v w : ComplexVecL2 Ω) :
    ‖complexVecL2Inner Ω v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [complexVecL2Inner]
  exact (norm_inner_le_norm w v).trans_eq (mul_comm _ _)

theorem complexVecL2Inner_eq_re_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v w : ComplexVecL2 Ω) :
    complexVecL2Inner Ω v w =
      ((⟪v.ofLp.re, w.ofLp.re⟫_ℝ + ⟪v.ofLp.im, w.ofLp.im⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪v.ofLp.im, w.ofLp.re⟫_ℝ - ⟪v.ofLp.re, w.ofLp.im⟫_ℝ : ℝ) : ℂ) := by
  rw [complexVecL2Inner]
  apply Complex.ext
  · change ⟪w.ofLp.re, v.ofLp.re⟫_ℝ + ⟪w.ofLp.im, v.ofLp.im⟫_ℝ = _
    simp [real_inner_comm]
  · change ⟪w.ofLp.re, v.ofLp.im⟫_ℝ - ⟪w.ofLp.im, v.ofLp.re⟫_ℝ = _
    simp [real_inner_comm]

theorem complexL2Inner_eq_re_im (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q r : W12Complex volume Ω) :
    complexL2Inner Ω (W12Complex.value q) (W12Complex.value r) =
      ((⟪W1p.value q.re, W1p.value r.re⟫_ℝ + ⟪W1p.value q.im, W1p.value r.im⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪W1p.value q.im, W1p.value r.re⟫_ℝ -
          ⟪W1p.value q.re, W1p.value r.im⟫_ℝ : ℝ) : ℂ) := by
  rw [complexL2Inner_eq_integral]
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have hint : ∀ a b : Lp ℝ 2 μ,
      Integrable (fun x ↦ a x * b x) μ := fun a b ↦ (Lp.memLp a).integrable_mul (Lp.memLp b)
  have hre : ∫ x, (W12Complex.value q x * starRingEnd ℂ (W12Complex.value r x)).re ∂μ =
      ⟪W1p.value q.re, W1p.value r.re⟫_ℝ + ⟪W1p.value q.im, W1p.value r.im⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← integral_add (hint (W1p.value r.re) (W1p.value q.re))
      (hint (W1p.value r.im) (W1p.value q.im))]
    refine integral_congr_ae ?_
    filter_upwards [W12Complex.value_apply_ae q, W12Complex.value_apply_ae r] with x hq hr
    rw [hq, hr]; simp; ring
  have him : ∫ x, (W12Complex.value q x * starRingEnd ℂ (W12Complex.value r x)).im ∂μ =
      ⟪W1p.value q.im, W1p.value r.re⟫_ℝ - ⟪W1p.value q.re, W1p.value r.im⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← integral_sub (hint (W1p.value r.re) (W1p.value q.im))
      (hint (W1p.value r.im) (W1p.value q.re))]
    refine integral_congr_ae ?_
    filter_upwards [W12Complex.value_apply_ae q, W12Complex.value_apply_ae r] with x hq hr
    rw [hq, hr]; simp; ring
  have hintC : Integrable (fun x ↦ W12Complex.value q x * starRingEnd ℂ (W12Complex.value r x))
      μ := (Lp.memLp (W12Complex.value q)).integrable_mul
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (Lp.memLp (W12Complex.value r)))
  have hreI := (Complex.reCLM.integral_comp_comm hintC).symm
  have himI := (Complex.imCLM.integral_comp_comm hintC).symm
  apply Complex.ext
  · change Complex.reCLM
        (∫ x, W12Complex.value q x * starRingEnd ℂ (W12Complex.value r x) ∂μ) = _
    rw [hreI]
    simpa [Complex.reCLM_apply] using hre
  · change Complex.imCLM
        (∫ x, W12Complex.value q x * starRingEnd ℂ (W12Complex.value r x) ∂μ) = _
    rw [himI]
    simpa [Complex.imCLM_apply] using him

private lemma real_inner_neg_vecRealLaplacianL_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v w : SobolevHkVec Ω 2) (hw : ∀ i : Fin d, HasZeroDirichletTrace (w i)) :
    ⟪-vecRealLaplacianL v,
      piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w))⟫_ℝ =
      ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) v),
        sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w)⟫_ℝ := by
  have hw_mem : ∀ i : Fin d, (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w) i ∈
      w1p0Submodule volume Ω 2 := fun i ↦ by
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    exact hasZeroDirichletTrace_iff.mp (hw i)
  have hloc := inner_sobolevGradL_eq_neg_laplacian_of_mem_w1p0 (Ω := Ω) 0 v hw_mem
  rw [inner_neg_left, hloc, vecRealLaplacianL_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.inner_map_map]

private lemma real_inner_neg_laplacian_pair_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v w : SobolevHkVec Ω 2) (hw : ∀ i : Fin d, HasZeroDirichletTrace (w i))
    {x y : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hx : x = -vecRealLaplacianL v)
    (hy : y = piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w))) :
    ⟪x, y⟫_ℝ =
      ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) v),
        sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w)⟫_ℝ := by
  subst hx hy
  exact real_inner_neg_vecRealLaplacianL_eq v w hw

private lemma real_inner_w1pPartialDerivL_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (i : Fin d) (q : W1p volume Ω 2) {w : W1p volume Ω 2}
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    ⟪w1pPartialDerivL i q, W1p.value w⟫_ℝ = -⟪W1p.value q, w1pPartialDerivL i w⟫_ℝ := by
  let Φ₁ : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (w1pPartialDerivL i q)).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
  let Φ₂ : W1p volume Ω 2 →L[ℝ] ℝ :=
    -((innerSL ℝ (W1p.value q)).comp (w1pPartialDerivL (Ω := Ω) i))
  have hsub : (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) ⊆ {u | Φ₁ u = Φ₂ u} :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq Φ₁.continuous Φ₂.continuous) fun ψ ↦ by
      simp only [Set.mem_ofPred_eq, Φ₁, Φ₂, ContinuousLinearMap.comp_apply, neg_apply,
        innerSL_apply_apply, W1p.valueL_apply]
      let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
      let φ := W1p.ofTestFunctionₗ volume Ω 2 ψ
      let eᵢ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
      have hL : ⟪w1pPartialDerivL i q, W1p.value φ⟫_ℝ =
          ∫ x, (ψ : _ → ℝ) x • ⟪W1p.gradient q x, eᵢ⟫_ℝ ∂volume := by
        rw [L2.inner_def]
        have hcongr : ∫ x, ⟪w1pPartialDerivL i q x, W1p.value φ x⟫_ℝ ∂μ =
            ∫ x, (ψ : _ → ℝ) x • ⟪W1p.gradient q x, eᵢ⟫_ℝ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [w1pPartialDerivL_apply_ae i q,
            W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ] with x h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
        rw [hcongr]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)]
      have hR : ⟪W1p.value q, w1pPartialDerivL i φ⟫_ℝ =
          ∫ x, lineDeriv ℝ (⇑ψ) x eᵢ • W1p.value q x ∂volume := by
        rw [L2.inner_def]
        have hgrad_φ : (W1p.gradient φ : _ → _) =ᵐ[μ] _root_.gradient (ψ : _ → ℝ) := by
          rw [show φ = W1p.ofTestFunctionₗ volume Ω 2 ψ from rfl, W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae 2 ψ
        have hcongr : ∫ x, ⟪W1p.value q x, w1pPartialDerivL i φ x⟫_ℝ ∂μ =
            ∫ x, lineDeriv ℝ (⇑ψ) x eᵢ • W1p.value q x ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [w1pPartialDerivL_apply_ae i φ, hgrad_φ] with x h1 h2
          have hdiff : DifferentiableAt ℝ (ψ : _ → ℝ) x :=
            (ψ.contDiff.differentiable (by simp)).differentiableAt
          rw [h1, h2, hdiff.lineDeriv_eq_fderiv, ← inner_gradient_left, real_inner_comm,
            RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
        rw [hcongr]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hsupp : x ∉ tsupport (ψ : _ → ℝ) := fun hm ↦ hx (ψ.tsupport_subset hm)
          have hnhds : (ψ : _ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hsupp
          rw [hnhds.lineDeriv_eq]; simp
      have hibp := ((W1p.hasWeakFDerivOn q).hasWeakLineDerivOn eᵢ)
        |>.integral_lineDeriv_smul_eq_neg_integral_smul ψ
      rw [hL, hR, hibp, neg_neg]
      simp only [innerSL_apply_apply]
  simpa [Φ₁, Φ₂] using hsub hw

private lemma real_inner_grad_eq_neg_div {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q : W1p volume Ω 2) (v : SobolevH1Vec Ω)
    (hv : ∀ i : Fin d, v i ∈ w1p0Submodule volume Ω 2) :
    ⟪W1p.gradientL q,
      piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL v)⟫_ℝ =
      -⟪W1p.value q, sobolevDivL v⟫_ℝ := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Ω : Set _)
  have h1 : ⟪W1p.gradientL q, piLpLpEquiv μ (sobolevH1VecValueL v)⟫_ℝ =
      ∑ i : Fin d, ⟪w1pPartialDerivL i q, W1p.value (v i)⟫_ℝ := by
    rw [← (piLpLpEquiv μ).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sobolevH1VecValueL_apply]
    congr 1
    refine Lp.ext ?_
    filter_upwards [piLpLpEquiv_symm_apply_ae (W1p.gradientL q) i,
      w1pPartialDerivL_apply_ae i q] with x hx1 hx2
    rw [hx1, hx2, W1p.gradientL_apply, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial]
  have h2 : -⟪W1p.value q, sobolevDivL v⟫_ℝ =
      ∑ i : Fin d, -⟪W1p.value q, w1pPartialDerivL i (v i)⟫_ℝ := by
    rw [sobolevDivL_apply, inner_sum, Finset.sum_neg_distrib]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_w1pPartialDerivL_eq_neg i q (hv i)

private lemma real_inner_gradL_pair_eq_neg_div {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q : W1p volume Ω 2) (w : SobolevHkVec Ω 2) (hw : ∀ i : Fin d, HasZeroDirichletTrace (w i))
    {x y : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {z : W1p volume Ω 2}
    (hx : x = W1p.gradientL q)
    (hy : y = piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w)))
    (hz : z = wkpCastLEL (Ω := Ω) (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 w)) :
    ⟪x, y⟫_ℝ = -⟪W1p.value q, W1p.value z⟫_ℝ := by
  subst hx hy hz
  let v : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w
  have hv : ∀ i : Fin d, v i ∈ w1p0Submodule volume Ω 2 := fun i ↦ by
    change (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w) i ∈ w1p0Submodule volume Ω 2
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    exact hasZeroDirichletTrace_iff.mp (hw i)
  have hdiv : W1p.value (wkpCastLEL (Ω := Ω) (le_refl 1) (sobolevDivHkL (Ω := Ω) 1 w)) =
      sobolevDivL v := by
    rw [wkpCastLEL_refl, ContinuousLinearMap.id_apply, ← Wkp.value_one]
    have h := value_wkpCastLEL (Nat.zero_le 1) (sobolevDivHkL (Ω := Ω) 1 w)
    rw [Wkp.value_zero] at h
    rw [← h]
    exact value_sobolevDivHkL_eq_sobolevDivL 1 w
  rw [hdiv]
  exact real_inner_grad_eq_neg_div q v hv

/-- **Complex Green identity (part (a))**: for every open `Ω ⊆ ℝ^d` and
`u ∈ H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)`,
`⟨-Δ u, u⟩_{L²(Ω)} = ‖∇ u‖_{L²(Ω)}² ∈ [0, ∞)`. -/
theorem complexVecL2Inner_neg_laplacian_self (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u) :
    complexVecL2Inner Ω (-complexVecLaplacianL Ω u) (complexVecH2ValueL Ω u) =
      ((‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 : ℝ) :
        ℂ) := by
  have hlre : (-complexVecLaplacianL Ω u).ofLp.re = -vecRealLaplacianL u.ofLp.re := by
    rw [WithLp.ofLp_neg, Complexification.neg_re, complexVecLaplacianL_re]
  have hlim : (-complexVecLaplacianL Ω u).ofLp.im = -vecRealLaplacianL u.ofLp.im := by
    rw [WithLp.ofLp_neg, Complexification.neg_im, complexVecLaplacianL_im]
  have hure := complexVecH2ValueL_re Ω u
  have huim := complexVecH2ValueL_im Ω u
  have hre_re : ⟪(-complexVecLaplacianL Ω u).ofLp.re, (complexVecH2ValueL Ω u).ofLp.re⟫_ℝ =
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.re)‖ ^ 2 :=
    (real_inner_neg_laplacian_pair_eq u.ofLp.re u.ofLp.re hu.1 hlre hure).trans
      (real_inner_self_eq_norm_sq _)
  have him_im : ⟪(-complexVecLaplacianL Ω u).ofLp.im, (complexVecH2ValueL Ω u).ofLp.im⟫_ℝ =
      ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) u.ofLp.im)‖ ^ 2 :=
    (real_inner_neg_laplacian_pair_eq u.ofLp.im u.ofLp.im hu.2 hlim huim).trans
      (real_inner_self_eq_norm_sq _)
  have h1 := real_inner_neg_laplacian_pair_eq u.ofLp.im u.ofLp.re hu.1 hlim hure
  have h2 := real_inner_neg_laplacian_pair_eq u.ofLp.re u.ofLp.im hu.2 hlre huim
  have hcross : ⟪(-complexVecLaplacianL Ω u).ofLp.im, (complexVecH2ValueL Ω u).ofLp.re⟫_ℝ -
      ⟪(-complexVecLaplacianL Ω u).ofLp.re, (complexVecH2ValueL Ω u).ofLp.im⟫_ℝ = 0 := by
    rw [h1, h2, real_inner_comm]
    exact sub_self _
  rw [complexVecL2Inner_eq_re_im]
  exact congrArg₂ (· + Complex.I * ·)
    (congrArg Complex.ofReal (congrArg₂ (· + ·) hre_re him_im))
    (congrArg Complex.ofReal hcross) |>.trans (by
      rw [Complex.ofReal_zero, mul_zero, add_zero, ← complexVecGradL_cast_norm_sq Ω u])

/-- **Complex gradient--divergence duality (part (b))**: for every open `Ω ⊆ ℝ^d`,
`u ∈ H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)`, and `p ∈ H¹(Ω; ℂ)`,
`⟨∇ p, u⟩_{L²(Ω)} = -⟨p, div u⟩_{L²(Ω)}`. -/
theorem complexVecL2Inner_grad_eq_neg_div (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    (p : W12Complex volume Ω) :
    complexVecL2Inner Ω (complexGradL Ω p) (complexVecH2ValueL Ω u) =
      -complexL2Inner Ω (W12Complex.value p) (W12Complex.value (complexDivL Ω u)) := by
  have hk1 := real_inner_gradL_pair_eq_neg_div p.re u.ofLp.re hu.1
    (complexGradL_re Ω p) (complexVecH2ValueL_re Ω u) (complexDivL_re Ω u)
  have hk2 := real_inner_gradL_pair_eq_neg_div p.im u.ofLp.im hu.2
    (complexGradL_im Ω p) (complexVecH2ValueL_im Ω u) (complexDivL_im Ω u)
  have hk3 := real_inner_gradL_pair_eq_neg_div p.im u.ofLp.re hu.1
    (complexGradL_im Ω p) (complexVecH2ValueL_re Ω u) (complexDivL_re Ω u)
  have hk4 := real_inner_gradL_pair_eq_neg_div p.re u.ofLp.im hu.2
    (complexGradL_re Ω p) (complexVecH2ValueL_im Ω u) (complexDivL_im Ω u)
  have hre : ⟪(complexGradL Ω p).ofLp.re, (complexVecH2ValueL Ω u).ofLp.re⟫_ℝ +
      ⟪(complexGradL Ω p).ofLp.im, (complexVecH2ValueL Ω u).ofLp.im⟫_ℝ =
      -(⟪W1p.value p.re, W1p.value (complexDivL Ω u).re⟫_ℝ +
        ⟪W1p.value p.im, W1p.value (complexDivL Ω u).im⟫_ℝ) :=
    (congrArg₂ (· + ·) hk1 hk2).trans (by ring)
  have him : ⟪(complexGradL Ω p).ofLp.im, (complexVecH2ValueL Ω u).ofLp.re⟫_ℝ -
      ⟪(complexGradL Ω p).ofLp.re, (complexVecH2ValueL Ω u).ofLp.im⟫_ℝ =
      -(⟪W1p.value p.im, W1p.value (complexDivL Ω u).re⟫_ℝ -
        ⟪W1p.value p.re, W1p.value (complexDivL Ω u).im⟫_ℝ) :=
    (congrArg₂ (· - ·) hk3 hk4).trans (by ring)
  rw [complexVecL2Inner_eq_re_im, complexL2Inner_eq_re_im]
  exact (congrArg₂ (· + Complex.I * ·) (congrArg Complex.ofReal hre)
    (congrArg Complex.ofReal him)).trans (by push_cast; ring)

/-- **Sectoral $L^2$ coercivity of $s u - \Delta u$**: for every open `Ω ⊆ ℝ^d`,
`u ∈ H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)`, and `s ∈ ℂ` with `0 ≤ s.re`,
`‖s u - Δ u‖² = |s|² ‖u‖² + 2 (Re s) ‖∇ u‖² + ‖Δ u‖²`. -/
theorem norm_sq_smul_sub_complexVecLaplacianL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    {s : ℂ} (_hs : 0 ≤ s.re) :
    ‖s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u‖ ^ 2 =
      ‖s‖ ^ 2 * ‖complexVecH2ValueL Ω u‖ ^ 2 +
        2 * s.re * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 +
        ‖complexVecLaplacianL Ω u‖ ^ 2 := by
  let x := complexVecH2ValueL Ω u
  let y := complexVecLaplacianL Ω u
  have hibp : ⟪x, -y⟫_ℂ =
      ((‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 : ℝ) :
        ℂ) := by
    have h := complexVecL2Inner_neg_laplacian_self Ω u hu
    simpa [complexVecL2Inner, x, y] using h
  have hcross : (⟪s • x, -y⟫_ℂ).re =
      s.re * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 := by
    rw [inner_smul_left, hibp, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [sub_eq_add_neg, @norm_add_sq ℂ, norm_smul, mul_pow, norm_neg, RCLike.re_eq_complex_re,
    hcross]
  ring

/-- Sectoral $L^2$ coercivity inequality:
`|s|² ‖u‖² + ‖Δ u‖² ≤ ‖s u - Δ u‖²` when `0 ≤ s.re`. -/
theorem norm_sq_add_laplacian_le_smul_sub_complexVecLaplacianL
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖s‖ ^ 2 * ‖complexVecH2ValueL Ω u‖ ^ 2 + ‖complexVecLaplacianL Ω u‖ ^ 2 ≤
      ‖s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u‖ ^ 2 := by
  rw [norm_sq_smul_sub_complexVecLaplacianL Ω u hu hs]
  have hpos : 0 ≤ 2 * s.re *
      ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 := by
    positivity
  linarith

/-- Sectoral $L^2$ lower bound for `|s| ‖u‖_{L²}` when `0 ≤ s.re`. -/
theorem norm_smul_value_le_smul_sub_complexVecLaplacianL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖s‖ * ‖complexVecH2ValueL Ω u‖ ≤
      ‖s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow]
  have h := norm_sq_add_laplacian_le_smul_sub_complexVecLaplacianL Ω u hu hs
  linarith [sq_nonneg ‖complexVecLaplacianL Ω u‖]

/-- Sectoral $L^2$ lower bound for `‖Δ u‖_{L²}` when `0 ≤ s.re`. -/
theorem norm_laplacian_le_smul_sub_complexVecLaplacianL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖complexVecLaplacianL Ω u‖ ≤
      ‖s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := norm_sq_add_laplacian_le_smul_sub_complexVecLaplacianL Ω u hu hs
  linarith [mul_nonneg (sq_nonneg ‖s‖) (sq_nonneg ‖complexVecH2ValueL Ω u‖)]

/-- Complex Helmholtz--Leray gradient orthogonal projection `𝒫_∇^ℂ` on `L²(Ω; ℂ^d)`,
defined by complexifying the real gradient orthogonal projection `gradProjectionL`. -/
def complexGradProjectionL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ComplexVecL2 Ω →L[ℂ] ComplexVecL2 Ω :=
  (gradProjectionL hd hΩ).complexifyL2

theorem complexGradProjectionL_re (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (F : ComplexVecL2 Ω) :
    (complexGradProjectionL hd hΩ F).ofLp.re = gradProjectionL hd hΩ F.ofLp.re := by
  rw [complexGradProjectionL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

theorem complexGradProjectionL_im (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (F : ComplexVecL2 Ω) :
    (complexGradProjectionL hd hΩ F).ofLp.im = gradProjectionL hd hΩ F.ofLp.im := by
  rw [complexGradProjectionL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

/-- **Contraction bound (part (a))**: `‖𝒫_∇^ℂ F‖_{L²(Ω)} ≤ ‖F‖_{L²(Ω)}`. -/
theorem norm_complexGradProjectionL_le (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (F : ComplexVecL2 Ω) :
    ‖complexGradProjectionL hd hΩ F‖ ≤ ‖F‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg F)
  rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq,
    complexGradProjectionL_re, complexGradProjectionL_im]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjectionL_le hd hΩ F.ofLp.re) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_gradProjectionL_le hd hΩ F.ofLp.im) 2)

/-- **Gradient invariance (part (b)(i))**: `𝒫_∇^ℂ(∇ q) = ∇ q` for all `q ∈ H¹(Ω; ℂ)`. -/
theorem complexGradProjectionL_grad (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (q : W12Complex volume Ω) :
    complexGradProjectionL hd hΩ (complexGradL Ω q) = complexGradL Ω q := by
  have : CompleteSpace ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range :
      Submodule ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
    (isClosed_range_w1p_gradientL_dim hd hΩ).completeSpace_coe
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · rw [complexGradProjectionL_re, complexGradL_re, gradProjectionL_def]
    exact (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range.starProjection_eq_self_iff.mpr
      ⟨q.re, rfl⟩
  · rw [complexGradProjectionL_im, complexGradL_im, gradProjectionL_def]
    exact (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).range.starProjection_eq_self_iff.mpr
      ⟨q.im, rfl⟩

/-- **Gradient inner-product preservation (part (b)(ii))**:
`⟨𝒫_∇^ℂ F, ∇ q⟩_{L²(Ω)} = ⟨F, ∇ q⟩_{L²(Ω)}` for all `q ∈ H¹(Ω; ℂ)` and `F ∈ L²(Ω; ℂ^d)`. -/
theorem complexVecL2Inner_complexGradProjectionL_grad (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (F : ComplexVecL2 Ω) (q : W12Complex volume Ω) :
    complexVecL2Inner Ω (complexGradProjectionL hd hΩ F) (complexGradL Ω q) =
      complexVecL2Inner Ω F (complexGradL Ω q) := by
  have hre : ⟪(complexGradProjectionL hd hΩ F).ofLp.re, (complexGradL Ω q).ofLp.re⟫_ℝ =
      ⟪F.ofLp.re, (complexGradL Ω q).ofLp.re⟫_ℝ := by
    rw [complexGradProjectionL_re, complexGradL_re]
    exact inner_gradProjectionL_gradient hd hΩ F.ofLp.re q.re
  have him : ⟪(complexGradProjectionL hd hΩ F).ofLp.im, (complexGradL Ω q).ofLp.im⟫_ℝ =
      ⟪F.ofLp.im, (complexGradL Ω q).ofLp.im⟫_ℝ := by
    rw [complexGradProjectionL_im, complexGradL_im]
    exact inner_gradProjectionL_gradient hd hΩ F.ofLp.im q.im
  have hir : ⟪(complexGradProjectionL hd hΩ F).ofLp.im, (complexGradL Ω q).ofLp.re⟫_ℝ =
      ⟪F.ofLp.im, (complexGradL Ω q).ofLp.re⟫_ℝ := by
    rw [complexGradProjectionL_im, complexGradL_re]
    exact inner_gradProjectionL_gradient hd hΩ F.ofLp.im q.re
  have hri : ⟪(complexGradProjectionL hd hΩ F).ofLp.re, (complexGradL Ω q).ofLp.im⟫_ℝ =
      ⟪F.ofLp.re, (complexGradL Ω q).ofLp.im⟫_ℝ := by
    rw [complexGradProjectionL_re, complexGradL_im]
    exact inner_gradProjectionL_gradient hd hΩ F.ofLp.re q.im
  rw [complexVecL2Inner_eq_re_im, complexVecL2Inner_eq_re_im]
  exact congrArg₂ (· + Complex.I * ·)
    (congrArg Complex.ofReal (congrArg₂ (· + ·) hre him))
    (congrArg Complex.ofReal (congrArg₂ (· - ·) hir hri))

private lemma norm_zeroMean_w12_le_of_gradL {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {C_PW : ℝ} (hC_PW : 0 < C_PW)
    (hPW : ∀ q : W1p volume Ω 2,
      ‖q - constW1p hfin (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_PW * ‖W1p.gradient q‖)
    (Pu : ComplexVecL2 Ω) (φt_re φt_im : W1p volume Ω 2)
    (hre : W1p.gradientL φt_re = Pu.ofLp.re) (him : W1p.gradientL φt_im = Pu.ofLp.im) :
    let φ_re := φt_re - constW1p hfin
      (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φt_re x)
    let φ_im := φt_im - constW1p hfin
      (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φt_im x)
    ‖W12Complex.mk φ_re φ_im‖ ≤ C_PW * ‖Pu‖ := by
  intro φ_re φ_im
  refine le_of_sq_le_sq ?_ (mul_nonneg hC_PW.le (norm_nonneg Pu))
  rw [W12Complex.norm_sq_eq, W12Complex.re_mk, W12Complex.im_mk, mul_pow]
  have hr1 := pow_le_pow_left₀ (norm_nonneg φ_re) (hPW φt_re) 2
  have hr2 := pow_le_pow_left₀ (norm_nonneg φ_im) (hPW φt_im) 2
  rw [mul_pow, ← W1p.gradientL_apply, hre] at hr1
  rw [mul_pow, ← W1p.gradientL_apply, him] at hr2
  have hPsq : ‖Pu‖ ^ 2 = ‖Pu.ofLp.re‖ ^ 2 + ‖Pu.ofLp.im‖ ^ 2 :=
    WithLp.complexification_norm_sq_eq Pu
  calc ‖φ_re‖ ^ 2 + ‖φ_im‖ ^ 2
      ≤ C_PW ^ 2 * ‖Pu.ofLp.re‖ ^ 2 + C_PW ^ 2 * ‖Pu.ofLp.im‖ ^ 2 := add_le_add hr1 hr2
    _ = C_PW ^ 2 * ‖Pu‖ ^ 2 := by rw [hPsq]; ring

private lemma norm_gradProjectionL_sq_le_dual (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    (Pu : ComplexVecL2 Ω) (hPu : Pu = complexGradProjectionL hd hΩ (complexVecH2ValueL Ω u))
    (φ : W12Complex volume Ω) (hgrad : complexGradL Ω φ = Pu) {C_PW : ℝ}
    (hφ : ‖φ‖ ≤ C_PW * ‖Pu‖) :
    ‖Pu‖ ^ 2 ≤ C_PW * ‖complexH1DualFunctional Ω (W12Complex.value (-complexDivL Ω u))‖ *
      ‖Pu‖ := by
  have h1 := complexVecL2Inner_complexGradProjectionL_grad hd hΩ (complexVecH2ValueL Ω u) φ
  have h2 := complexVecL2Inner_grad_eq_neg_div Ω u hu φ
  have hinner : ((‖Pu‖ ^ 2 : ℝ) : ℂ) =
      complexL2Inner Ω (W12Complex.value (-complexDivL Ω u)) (W12Complex.value φ) := by
    have h0 : complexVecL2Inner Ω Pu Pu = ((‖Pu‖ ^ 2 : ℝ) : ℂ) :=
      complexVecL2Inner_self Ω Pu
    have h3 : complexVecL2Inner Ω Pu Pu =
        complexVecL2Inner Ω (complexVecH2ValueL Ω u) (complexGradL Ω φ) := by
      calc complexVecL2Inner Ω Pu Pu = complexVecL2Inner Ω Pu (complexGradL Ω φ) := by rw [hgrad]
        _ = complexVecL2Inner Ω (complexVecH2ValueL Ω u) (complexGradL Ω φ) := by rw [hPu]; exact h1
    have h4 : complexVecL2Inner Ω (complexVecH2ValueL Ω u) (complexGradL Ω φ) =
        starRingEnd ℂ (complexVecL2Inner Ω (complexGradL Ω φ) (complexVecH2ValueL Ω u)) := by
      simp [complexVecL2Inner]
    have hneg_val : W12Complex.value (-complexDivL Ω u) = -W12Complex.value (complexDivL Ω u) := by
      rw [← W12Complex.valueL_apply, map_neg, W12Complex.valueL_apply]
    have h5 : starRingEnd ℂ (-complexL2Inner Ω (W12Complex.value φ)
          (W12Complex.value (complexDivL Ω u))) =
        complexL2Inner Ω (W12Complex.value (-complexDivL Ω u)) (W12Complex.value φ) := by
      rw [hneg_val, map_neg, complexL2Inner, complexL2Inner, inner_conj_symm, inner_neg_right]
    rw [← h0, h3, h4, h2, h5]
  have hre : ‖Pu‖ ^ 2 =
      (complexL2Inner Ω (W12Complex.value (-complexDivL Ω u)) (W12Complex.value φ)).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hinner
  calc ‖Pu‖ ^ 2
      = (∫ x in (Ω : Set _), W12Complex.value (-complexDivL Ω u) x *
          starRingEnd ℂ (W12Complex.value φ x)).re := by rw [hre, complexL2Inner_eq_integral]
    _ ≤ ‖∫ x in (Ω : Set _), W12Complex.value (-complexDivL Ω u) x *
          starRingEnd ℂ (W12Complex.value φ x)‖ := Complex.re_le_norm _
    _ ≤ ‖complexH1DualFunctional Ω (W12Complex.value (-complexDivL Ω u))‖ * ‖φ‖ :=
      norm_setIntegral_mul_conj_le_complexH1Dual Ω _ φ
    _ ≤ ‖complexH1DualFunctional Ω (W12Complex.value (-complexDivL Ω u))‖ * (C_PW * ‖Pu‖) :=
      mul_le_mul_of_nonneg_left hφ (norm_nonneg _)
    _ = C_PW * ‖complexH1DualFunctional Ω (W12Complex.value (-complexDivL Ω u))‖ * ‖Pu‖ := by ring

/-- **Gradient-projection divergence duality bound (part (c))**: on a connected bounded Lipschitz
domain with Poincaré--Wirtinger constant `C_PW > 0`, for every `u ∈ H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)`
with `g = -div u`, `‖𝒫_∇^ℂ u‖_{L²(Ω)} ≤ C_PW ‖g‖_{(H¹(Ω))^*}`. -/
theorem norm_complexGradProjectionL_value_le (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C_PW : ℝ} (hC_PW : 0 < C_PW)
    (hPW : ∀ q : W1p volume Ω 2,
      ‖q - constW1p ((isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top (μ := volume))
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_PW * ‖W1p.gradient q‖)
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u) :
    ‖complexGradProjectionL hd hΩ (complexVecH2ValueL Ω u)‖ ≤
      C_PW * ‖complexH1DualFunctional Ω (W12Complex.value (-complexDivL Ω u))‖ := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let Pu := complexGradProjectionL hd hΩ (complexVecH2ValueL Ω u)
  obtain ⟨φt_re, hφt_re⟩ := gradProjectionL_mem_range hd hΩ (complexVecH2ValueL Ω u).ofLp.re
  obtain ⟨φt_im, hφt_im⟩ := gradProjectionL_mem_range hd hΩ (complexVecH2ValueL Ω u).ofLp.im
  let φ_re := φt_re - constW1p hfin
    (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φt_re x)
  let φ_im := φt_im - constW1p hfin
    (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value φt_im x)
  let φ : W12Complex volume Ω := W12Complex.mk φ_re φ_im
  have hre : W1p.gradientL φt_re = Pu.ofLp.re := by
    rw [show Pu = complexGradProjectionL hd hΩ (complexVecH2ValueL Ω u) from rfl,
      complexGradProjectionL_re, hφt_re]
  have him : W1p.gradientL φt_im = Pu.ofLp.im := by
    rw [show Pu = complexGradProjectionL hd hΩ (complexVecH2ValueL Ω u) from rfl,
      complexGradProjectionL_im, hφt_im]
  have hgrad_φ : complexGradL Ω φ = Pu := by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · rw [complexGradL_re, W12Complex.re_mk]
      dsimp only [φ_re]
      rw [map_sub, gradientL_constW1p, sub_zero, hre]
    · rw [complexGradL_im, W12Complex.im_mk]
      dsimp only [φ_im]
      rw [map_sub, gradientL_constW1p, sub_zero, him]
  have hφ_norm := norm_zeroMean_w12_le_of_gradL hfin hC_PW hPW Pu φt_re φt_im hre him
  have hsq := norm_gradProjectionL_sq_le_dual hd hΩ u hu Pu rfl φ hgrad_φ hφ_norm
  by_cases h0 : ‖Pu‖ = 0
  · change ‖Pu‖ ≤ _; rw [h0]; positivity
  · have hpos : 0 < ‖Pu‖ := lt_of_le_of_ne (norm_nonneg Pu) (Ne.symm h0)
    exact le_of_mul_le_mul_right (by simpa [pow_two] using hsq) hpos

end ComplexIBPAndHelmholtz

end PaperLib.Analysis.PDE

end

end
