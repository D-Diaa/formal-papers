/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.SphereScale
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBilinear

import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Homogeneous Ball Harmonics, Orthogonality, and Exact Energy Identities

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ bounded by $S^d = \partial B_d$,
this module lifts spherical harmonics to homogeneous harmonic polynomials and computes their exact
$L^2(B_d)$ and $\nabla$-energy pairings:
* `PaperLib.SphereSobolev.ballHarmonicPoly`, `PaperLib.SphereSobolev.ballHarmonicModeWkp`,
  `PaperLib.SphereSobolev.ballHarmonicMode`: homogeneous harmonic polynomial representatives in
  `ComplexBallWkp d k` and `ComplexBallW12 d`.
* `PaperLib.SphereSobolev.complexBallLaplacianL_ballHarmonicModeWkp`,
  `PaperLib.SphereSobolev.complexBallTraceL2_ballHarmonicMode`: weak harmonicity and exact
  $L^2(S^d)$ boundary trace.
* `PaperLib.SphereSobolev.inner_ballHarmonicMode_value`,
  `PaperLib.SphereSobolev.inner_ballHarmonicMode_grad`,
  `PaperLib.SphereSobolev.inner_ballHarmonicMode`,
  `PaperLib.SphereSobolev.ell_eq_radial_angular_quot`: exact orthogonal Parseval identities.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Homogeneous Ball Harmonics, Orthogonality, and Exact Energy Identities -/

section BallHarmonics

/-- The unique harmonic homogeneous polynomial `P ∈ harmonicSubmodule (Fin (d + 1)) ℝ idx.1` whose
spherical restriction represents `MvPolynomial.sphericalHarmonicToSphereHilbertBasis idx`. -/
def ballHarmonicPoly (d : ℕ) (idx : SphereHarmonicIdx d) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
    (sphereHarmonicBasis_mem d idx)).choose

theorem ballHarmonicPoly_def (d : ℕ) (idx : SphereHarmonicIdx d) :
    ballHarmonicPoly d idx =
      (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (sphereHarmonicBasis_mem d idx)).choose := by
  unfold ballHarmonicPoly; rfl

theorem ballHarmonicPoly_mem (d : ℕ) (idx : SphereHarmonicIdx d) :
    ballHarmonicPoly d idx ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ idx.1 :=
  (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
    (sphereHarmonicBasis_mem d idx)).choose_spec.1

theorem ballHarmonicPoly_isHomogeneous (d : ℕ) (idx : SphereHarmonicIdx d) :
    (ballHarmonicPoly d idx).IsHomogeneous idx.1 :=
  (MvPolynomial.mem_harmonicSubmodule_iff.mp (ballHarmonicPoly_mem d idx)).1

theorem ballHarmonicPoly_laplacian (d : ℕ) (idx : SphereHarmonicIdx d) :
    MvPolynomial.laplacian (ballHarmonicPoly d idx) = 0 :=
  (MvPolynomial.mem_harmonicSubmodule_iff.mp (ballHarmonicPoly_mem d idx)).2

@[simp]
theorem sphereEval_ballHarmonicPoly (d : ℕ) (idx : SphereHarmonicIdx d) :
    MvPolynomial.sphereEval (ballHarmonicPoly d idx) = sphereHarmonicBasis d idx :=
  (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
    (sphereHarmonicBasis_mem d idx)).choose_spec.2

theorem toLp_sphereEval_ballHarmonicPoly (d : ℕ) (idx : SphereHarmonicIdx d) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere ℝ
        (MvPolynomial.sphereEval (ballHarmonicPoly d idx)) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx := by
  rw [sphereEval_ballHarmonicPoly, toLp_sphereHarmonicBasis]

theorem ballHarmonicPoly_unique {d : ℕ} {idx : SphereHarmonicIdx d}
    {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ idx.1)
    (hLp : ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere ℝ
        (MvPolynomial.sphereEval P) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin (d + 1)) idx) :
    P = ballHarmonicPoly d idx := by
  have h1 : MvPolynomial.sphereEval P = MvPolynomial.sphereEval (ballHarmonicPoly d idx) := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere
    exact hLp.trans (toLp_sphereEval_ballHarmonicPoly d idx).symm
  exact ((MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1.sphereEval_inj
    (ballHarmonicPoly_isHomogeneous d idx)).mp h1

private lemma contDiff_eval_ballHarmonicPoly (d : ℕ) (idx : SphereHarmonicIdx d) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      MvPolynomial.eval x (ballHarmonicPoly d idx)) :=
  ((AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap
    (ballHarmonicPoly d idx)).contDiff.of_le le_top)

private lemma contDiffOn_eval_ballHarmonicPoly (d k : ℕ) (idx : SphereHarmonicIdx d) :
    ContDiffOn ℝ k (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      MvPolynomial.eval x (ballHarmonicPoly d idx)) Set.univ :=
  ((contDiff_eval_ballHarmonicPoly d idx).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn

private def ballHarmonicModeRealWkp (d k : ℕ) (idx : SphereHarmonicIdx d) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (unitBallOpens d) 2 k :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (Omega := unitBallOpens d)
    (p := 2) k (U := Set.univ) (K := closedBall 0 1) isOpen_univ
    (contDiffOn_eval_ballHarmonicPoly d k idx)
    (isCompact_closedBall 0 1) ball_subset_closedBall (subset_univ _)).choose

private lemma value_ballHarmonicModeRealWkp_ae (d k : ℕ) (idx : SphereHarmonicIdx d) :
    (Wkp.value k (ballHarmonicModeRealWkp d k idx) :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (unitBallOpens d)]
      fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d idx) :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (Omega := unitBallOpens d)
    (p := 2) k (U := Set.univ) (K := closedBall 0 1) isOpen_univ
    (contDiffOn_eval_ballHarmonicPoly d k idx)
    (isCompact_closedBall 0 1) ball_subset_closedBall (subset_univ _)).choose_spec

/-- Lift of the `idx`-th spherical harmonic polynomial to the higher-order ball Sobolev space
`ComplexBallWkp d k` (purely real-valued, with zero imaginary part). -/
def ballHarmonicModeWkp (d k : ℕ) (idx : SphereHarmonicIdx d) : ComplexBallWkp d k :=
  ComplexBallWkp.ofPair (ballHarmonicModeRealWkp d k idx) 0

private lemma ballHarmonicModeWkp_def (d k : ℕ) (idx : SphereHarmonicIdx d) :
    ballHarmonicModeWkp d k idx =
      ComplexBallWkp.ofPair (ballHarmonicModeRealWkp d k idx) 0 := rfl

private lemma ballHarmonicModeWkp_re (d k : ℕ) (idx : SphereHarmonicIdx d) :
    (ballHarmonicModeWkp d k idx).re = ballHarmonicModeRealWkp d k idx := rfl

@[simp]
theorem ballHarmonicModeWkp_im (d k : ℕ) (idx : SphereHarmonicIdx d) :
    (ballHarmonicModeWkp d k idx).im = 0 := by
  rw [ballHarmonicModeWkp]; rfl

theorem ballHarmonicModeWkp_re_value_ae (d k : ℕ) (idx : SphereHarmonicIdx d) :
    (Wkp.value k (ballHarmonicModeWkp d k idx).re :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (ball 0 1)]
      fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d idx) := by
  rw [ballHarmonicModeWkp_re]
  exact value_ballHarmonicModeRealWkp_ae d k idx

theorem complexBallCastLEL_ballHarmonicModeWkp (d : ℕ) {k m : ℕ} (hkm : k ≤ m)
    (idx : SphereHarmonicIdx d) :
    complexBallCastLEL d hkm (ballHarmonicModeWkp d m idx) = ballHarmonicModeWkp d k idx := by
  apply ComplexBallWkp.ext_re_im
  · apply Wkp.ext k; apply Lp.ext
    rw [complexBallCastLEL_re, value_realWkpCastLEL d hkm, ballHarmonicModeWkp_re,
      ballHarmonicModeWkp_re]
    exact (value_ballHarmonicModeRealWkp_ae d m idx).trans
      (value_ballHarmonicModeRealWkp_ae d k idx).symm
  · rw [complexBallCastLEL_im, ballHarmonicModeWkp_im, ballHarmonicModeWkp_im, map_zero]

/-- Harmonic polynomial mode `ballHarmonicMode d idx` in `ComplexBallW12 d`. -/
def ballHarmonicMode (d : ℕ) (idx : SphereHarmonicIdx d) : ComplexBallW12 d :=
  complexBallFirstOrderL d 0 (ballHarmonicModeWkp d 1 idx)

theorem ballHarmonicMode_def (d : ℕ) (idx : SphereHarmonicIdx d) :
    ballHarmonicMode d idx = complexBallFirstOrderL d 0 (ballHarmonicModeWkp d 1 idx) := by
  rw [ballHarmonicMode]

@[simp]
theorem ballHarmonicMode_im (d : ℕ) (idx : SphereHarmonicIdx d) :
    (ballHarmonicMode d idx).im = 0 := by
  rw [ballHarmonicMode_def, complexBallFirstOrderL_im, ballHarmonicModeWkp_im,
    ← Wkp.firstOrderL_apply, map_zero]

theorem complexBallFirstOrderL_ballHarmonicModeWkp (d k : ℕ) (idx : SphereHarmonicIdx d) :
    complexBallFirstOrderL d k (ballHarmonicModeWkp d (k + 1) idx) = ballHarmonicMode d idx := by
  apply ComplexBallW12.ext_re_im
  · apply W1p.ext_value; apply Lp.ext
    rw [complexBallFirstOrderL_re, Wkp.value_firstOrder, ballHarmonicMode_def,
      complexBallFirstOrderL_re, Wkp.value_firstOrder, ballHarmonicModeWkp_re,
      ballHarmonicModeWkp_re]
    exact (value_ballHarmonicModeRealWkp_ae d (k + 1) idx).trans
      (value_ballHarmonicModeRealWkp_ae d 1 idx).symm
  · rw [complexBallFirstOrderL_im, ballHarmonicModeWkp_im, ballHarmonicMode_im,
      ← Wkp.firstOrderL_apply, map_zero]

theorem ballHarmonicMode_re_value_ae (d : ℕ) (idx : SphereHarmonicIdx d) :
    (W1p.value (ballHarmonicMode d idx).re :
      EuclideanSpace ℝ (Fin (d + 1)) → ℝ) =ᵐ[volume.restrict (ball 0 1)]
      fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d idx) := by
  rw [ballHarmonicMode_def, complexBallFirstOrderL_re, Wkp.value_firstOrder,
    ballHarmonicModeWkp_re]
  exact value_ballHarmonicModeRealWkp_ae d 1 idx

theorem ballHarmonicMode_re_gradient_ae (d : ℕ) (idx : SphereHarmonicIdx d) :
    (W1p.gradient (ballHarmonicMode d idx).re :
      EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)))
      =ᵐ[volume.restrict (ball 0 1)]
      _root_.gradient (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        MvPolynomial.eval x (ballHarmonicPoly d idx)) := by
  rw [ballHarmonicMode_def, complexBallFirstOrderL_re, Wkp.firstOrder_zero,
    ← Wkp.iteratedGradient_zero, ballHarmonicModeWkp_re]
  have h := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (ballHarmonicModeRealWkp d 1 idx)
    ((contDiffOn_eval_ballHarmonicPoly d 1 idx).mono (subset_univ _))
    (value_ballHarmonicModeRealWkp_ae d 1 idx)
  rw [iteratedGradientChain_zero] at h
  exact h

/-- Every lifted spherical harmonic polynomial mode is weakly harmonic in `ComplexBallWkp d 2`. -/
theorem complexBallLaplacianL_ballHarmonicModeWkp (d : ℕ) (idx : SphereHarmonicIdx d) :
    complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx) = 0 := by
  have hL := complexBallLaplacianL_zero_eq_weakLaplacian d (ballHarmonicModeWkp d 2 idx)
  apply ComplexBallWkp.ext_re_im
  · have hre : (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx)).re =
        realBallWeakLaplacianL d (ballHarmonicModeRealWkp d 2 idx) :=
      calc (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx)).re
        _ = (ComplexBallWkp.ofComplexL d 0 (complexifyCLM (realBallWeakLaplacianL d)
              (ComplexBallWkp.toComplexL d 2 (ballHarmonicModeWkp d 2 idx)))).re :=
          congrArg ComplexBallWkp.re hL
        _ = (ComplexBallWkp.ofComplexL d 0 (complexifyCLM (realBallWeakLaplacianL d)
              (ComplexBallWkp.toComplexL d 2 (ballHarmonicModeWkp d 2 idx)))).toComplex.ofLp.re :=
          rfl
        _ = (complexifyCLM (realBallWeakLaplacianL d)
              (ballHarmonicModeWkp d 2 idx).toComplex).ofLp.re := by
          rw [ComplexBallWkp.toComplex_ofComplexL, ComplexBallWkp.toComplexL_apply]
        _ = realBallWeakLaplacianL d (ballHarmonicModeWkp d 2 idx).re := by
          rw [complexifyCLM_apply_re]; rfl
        _ = realBallWeakLaplacianL d (ballHarmonicModeRealWkp d 2 idx) :=
          congrArg (realBallWeakLaplacianL d) (ballHarmonicModeWkp_re d 2 idx)
    rw [hre, ComplexBallWkp.re_zero]
    apply Lp.ext
    have h0_ae : ((0 : Lp ℝ 2 (volume.restrict (unitBallOpens d :
        Set (EuclideanSpace ℝ (Fin (d + 1)))))) : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
        =ᵐ[volume.restrict (unitBallOpens d : Set (EuclideanSpace ℝ (Fin (d + 1))))] 0 :=
      Lp.coeFn_zero ℝ 2 _
    filter_upwards [realBallWeakLaplacianL_ae_eq_of_contDiffOn d
        (ballHarmonicModeRealWkp d 2 idx)
        ((contDiffOn_eval_ballHarmonicPoly d 2 idx).mono (subset_univ _))
        (value_ballHarmonicModeRealWkp_ae d 2 idx),
      h0_ae] with x h1 h0
    rw [h1, h0, MvPolynomial.laplacian_eval_euclidean, ballHarmonicPoly_laplacian]
    simp
  · have him : (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx)).im =
        realBallWeakLaplacianL d 0 :=
      calc (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx)).im
        _ = (ComplexBallWkp.ofComplexL d 0 (complexifyCLM (realBallWeakLaplacianL d)
              (ComplexBallWkp.toComplexL d 2 (ballHarmonicModeWkp d 2 idx)))).im :=
          congrArg ComplexBallWkp.im hL
        _ = (ComplexBallWkp.ofComplexL d 0 (complexifyCLM (realBallWeakLaplacianL d)
              (ComplexBallWkp.toComplexL d 2 (ballHarmonicModeWkp d 2 idx)))).toComplex.ofLp.im :=
          rfl
        _ = (complexifyCLM (realBallWeakLaplacianL d)
              (ballHarmonicModeWkp d 2 idx).toComplex).ofLp.im := by
          rw [ComplexBallWkp.toComplex_ofComplexL, ComplexBallWkp.toComplexL_apply]
        _ = realBallWeakLaplacianL d (ballHarmonicModeWkp d 2 idx).im := by
          rw [complexifyCLM_apply_im]; rfl
        _ = realBallWeakLaplacianL d 0 :=
          congrArg (realBallWeakLaplacianL d) (ballHarmonicModeWkp_im d 2 idx)
    rw [him, map_zero, ComplexBallWkp.im_zero]

/-- Testing `ballHarmonicMode d idx` against any `ComplexBallW120 d` function vanishes. -/
theorem complexBallBilinearGrad_ballHarmonicMode_w120 (d : ℕ) (idx : SphereHarmonicIdx d)
    (v₀ : ComplexBallW120 d) :
    complexBallBilinearGrad (ballHarmonicMode d idx) (complexBallW120InclL d v₀) = 0 := by
  have h1 : ballHarmonicMode d idx = complexBallFirstOrderL d 1 (ballHarmonicModeWkp d 2 idx) :=
    (complexBallFirstOrderL_ballHarmonicModeWkp d 1 idx).symm
  have h2 := complexBallBilinearGrad_firstOrderL_w120 (ballHarmonicModeWkp d 2 idx) v₀
  have h3 : complexBallValueL d 0 (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx)) = 0 :=
    (congrArg (complexBallValueL d 0) (complexBallLaplacianL_ballHarmonicModeWkp d idx)).trans
      (map_zero _)
  have h4_map : ballL2ToHMinusOneL d
      (complexBallValueL d 0 (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx))) = 0 :=
    (congrArg (ballL2ToHMinusOneL d) h3).trans (map_zero _)
  have h4 : (-(ballL2ToHMinusOneL d
      (complexBallValueL d 0 (complexBallLaplacianL d 0 (ballHarmonicModeWkp d 2 idx))))) v₀ =
      0 :=
    (congrArg (fun f : ComplexBallHMinusOne d ↦ (-f) v₀) h4_map).trans <| by simp
  exact (congrArg (fun u ↦ complexBallBilinearGrad u (complexBallW120InclL d v₀)) h1).trans
    (h2.trans h4)

/-- At regularity `0`, `SphereHs.hilbertBasis` coincides with `SphereHs.basisVec`. -/
theorem sphereHs_hilbertBasis_zero_eq_basisVec (d : ℕ) (idx : SphereHarmonicIdx d) :
    SphereHs.hilbertBasis d 0 idx = SphereHs.basisVec d 0 idx := by
  rw [SphereHs.hilbertBasis_apply]
  ext j
  rw [SphereHs.coeff_basisVec, SphereHs.coeff_single]
  split_ifs <;> simp

/-- For `1 ≤ d`, the boundary trace of `ballHarmonicMode d idx` equals the pure-degree spherical
harmonic basis vector `SphereHs.basisVec d 0 idx` in $H^0(S^d; \mathbb{C})$. -/
@[simp]
theorem complexBallTraceL2_ballHarmonicMode {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicIdx d) :
    complexBallTraceL2 d hd (ballHarmonicMode d idx) = SphereHs.basisVec d 0 idx := by
  apply (SphereHs.toL2Equiv d).injective
  apply (sphereL2ComplexEquivLp d).injective
  have htr := complexBallTraceL2_ae_eq_of_continuousOn hd (ballHarmonicMode d idx)
    (fRe := fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d idx)) (fIm := fun _ ↦ 0)
    (contDiff_eval_ballHarmonicPoly d idx).continuous.continuousOn continuous_const.continuousOn
    (ballHarmonicMode_re_value_ae d idx)
    (by rw [ballHarmonicMode_im, ← W1p.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _)
  have hbasis : SphereHs.toL2Equiv d (SphereHs.basisVec d 0 idx) =
      sphericalHarmonicComplexHilbertBasis d idx := by
    rw [← sphereHs_hilbertBasis_zero_eq_basisVec, SphereHs.hilbertBasis_apply,
      SphereHs.toL2Equiv_def, LinearIsometryEquiv.trans_apply, SphereHs.toLpEquiv_single]
    exact (sphericalHarmonicComplexHilbertBasis d).repr_symm_single idx
  have hrhs : (sphereL2ComplexEquivLp d
      (SphereHs.toL2Equiv d (SphereHs.basisVec d 0 idx)) :
        sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℂ) =ᵐ[volume.toSphere]
      fun θ ↦ ((MvPolynomial.eval (θ : EuclideanSpace ℝ (Fin (d + 1)))
        (ballHarmonicPoly d idx) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    rw [hbasis, sphericalHarmonicComplexHilbertBasis_apply, sphereL2ComplexEquivLp_def,
      complexLpEquivComplexification_symm_toLp_ofReal, ← toLp_sphereEval_ballHarmonicPoly]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp
        (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere ℝ
          (MvPolynomial.sphereEval (ballHarmonicPoly d idx))),
      ContinuousMap.coeFn_toLp (p := 2)
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) (𝕜 := ℝ)
        (MvPolynomial.sphereEval (ballHarmonicPoly d idx))] with θ h1 h2
    rw [h1, Complex.ofRealCLM_apply, h2, MvPolynomial.sphereEval_apply]; simp
  exact Lp.ext (htr.trans hrhs.symm)

/-- Exact $L^2(B_d)$ orthogonality and norm identity for homogeneous ball harmonics:
`⟪val(ballHarmonicMode d i), val(ballHarmonicMode d j)⟫_ℂ = δ_{ij} (2 i.1 + d + 1)⁻¹`. -/
theorem inner_ballHarmonicMode_value (d : ℕ) (i j : SphereHarmonicIdx d) :
    ⟪complexBallW12ValueL d (ballHarmonicMode d i),
      complexBallW12ValueL d (ballHarmonicMode d j)⟫_ℂ =
      if i = j then (((2 * (i.1 : ℝ) + d + 1)⁻¹ : ℝ) : ℂ) else 0 := by
  classical
  have hRe : ⟪W1p.value (ballHarmonicMode d i).re,
      W1p.value (ballHarmonicMode d j).re⟫_ℝ =
      if i = j then (2 * (i.1 : ℝ) + d + 1)⁻¹ else 0 := by
    rw [W1p.inner_value_eq_setIntegral]
    change ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        W1p.value (ballHarmonicMode d i).re x *
          W1p.value (ballHarmonicMode d j).re x =
      if i = j then (2 * (i.1 : ℝ) + d + 1)⁻¹ else 0
    have hcongr : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        W1p.value (ballHarmonicMode d i).re x *
          W1p.value (ballHarmonicMode d j).re x =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          MvPolynomial.eval x (ballHarmonicPoly d i) *
            MvPolynomial.eval x (ballHarmonicPoly d j) := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (ballHarmonicMode_re_value_ae d i),
        (ae_restrict_iff' measurableSet_ball).mp (ballHarmonicMode_re_value_ae d j)]
        with x hxi hxj hx
      rw [hxi hx, hxj hx]
    have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        MvPolynomial.eval x (ballHarmonicPoly d i) *
          MvPolynomial.eval x (ballHarmonicPoly d j)) (ball 0 1) volume :=
      (((contDiff_eval_ballHarmonicPoly d i).continuous.mul
        (contDiff_eval_ballHarmonicPoly d j).continuous).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
    rw [hcongr, TauCeti.setIntegral_ball_eq_polar (Nat.succ_pos d) hint]
    have hslice : ∀ t ∈ Ioo (0 : ℝ) 1,
        t ^ (d + 1 - 1) * (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          MvPolynomial.eval (t • θ.1) (ballHarmonicPoly d i) *
            MvPolynomial.eval (t • θ.1) (ballHarmonicPoly d j)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere) =
        (if i = j then (1 : ℝ) else 0) * t ^ (i.1 + j.1 + d) := fun t _ ↦ by
      have hsph : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          MvPolynomial.eval (t • θ.1) (ballHarmonicPoly d i) *
            MvPolynomial.eval (t • θ.1) (ballHarmonicPoly d j) =
          t ^ (i.1 + j.1) * (sphereHarmonicBasis d i θ * sphereHarmonicBasis d j θ) := fun θ ↦ by
        have hc : (⇑(t • θ.1) : Fin (d + 1) → ℝ) = t • (⇑θ.1 : Fin (d + 1) → ℝ) := rfl
        change MvPolynomial.eval (⇑(t • θ.1)) (ballHarmonicPoly d i) *
            MvPolynomial.eval (⇑(t • θ.1)) (ballHarmonicPoly d j) = _
        rw [hc, (ballHarmonicPoly_isHomogeneous d i).eval_smul,
          (ballHarmonicPoly_isHomogeneous d j).eval_smul,
          ← sphereEval_ballHarmonicPoly d i, ← sphereEval_ballHarmonicPoly d j,
          MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply, pow_add]; ring
      simp_rw [hsph, integral_const_mul, integral_sphereHarmonicBasis_mul d i j]
      rw [Nat.add_sub_cancel]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hslice, integral_const_mul]
    have hpow : ∫ t in Ioo (0 : ℝ) 1, t ^ (i.1 + j.1 + d) =
        ((i.1 + j.1 + d : ℕ) + 1 : ℝ)⁻¹ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      simp [one_div]
    rw [hpow]
    split_ifs with hij
    · subst hij
      have hcast : (((i.1 + i.1 + d : ℕ) + 1 : ℝ)) = 2 * (i.1 : ℝ) + d + 1 := by push_cast; ring
      rw [one_mul, hcast]
    · simp
  have hval0 : W1p.value (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (unitBallOpens d) 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  apply Complex.ext
  · simp only [WithLp.complexification_re_inner, complexBallW12ValueL_apply_re,
      complexBallW12ValueL_apply_im, ballHarmonicMode_im, hval0, inner_zero_left, add_zero, hRe]
    split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re]
  · simp only [WithLp.complexification_im_inner, complexBallW12ValueL_apply_re,
      complexBallW12ValueL_apply_im, ballHarmonicMode_im, hval0, inner_zero_left,
      inner_zero_right, sub_zero]
    split_ifs <;> simp only [Complex.ofReal_im, Complex.zero_im]

private lemma integral_inner_gradient_mul_harmonic_eq_zero (d : ℕ)
    (φ f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ ∞ f) (hΔ : Laplacian.laplacian f = 0) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)), ⟪_root_.gradient φ x, _root_.gradient f x⟫_ℝ = 0 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let e : Fin (d + 1) → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hb : ∀ k : Fin (d + 1), b k = e k := fun k ↦ by
    ext j; simp [b, e, EuclideanSpace.basisFun_apply]
  have hexp : ∀ x : E, ⟪_root_.gradient φ x, _root_.gradient f x⟫_ℝ =
      ∑ k : Fin (d + 1), fderiv ℝ φ x (e k) * fderiv ℝ f x (e k) := fun x ↦ by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hb k, inner_gradient_left, inner_gradient_right, RCLike.conj_to_real]
  have hf' : ∀ k : Fin (d + 1), ContDiff ℝ ∞ (fun y : E ↦ fderiv ℝ f y (e k)) := fun k ↦
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hint : ∀ k : Fin (d + 1),
      Integrable (fun x : E ↦ fderiv ℝ φ x (e k) * fderiv ℝ f x (e k)) volume := fun k ↦
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (((hφc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ (e k)).map_zero).mul_right)
  have hint_rhs : ∀ k : Fin (d + 1),
      Integrable (fun x : E ↦ φ x * fderiv ℝ (fun y ↦ fderiv ℝ f y (e k)) x (e k)) volume :=
    fun k ↦
      (hφ.continuous.mul (((hf' k).continuous_fderiv (by simp)).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport hφc.mul_right
  have hibp : ∀ k : Fin (d + 1),
      ∫ x : E, fderiv ℝ φ x (e k) * fderiv ℝ f x (e k) =
        -∫ x : E, φ x * fderiv ℝ (fun y ↦ fderiv ℝ f y (e k)) x (e k) := fun k ↦ by
    have hint2 : Integrable (fun x : E ↦ φ x * fderiv ℝ f x (e k)) volume :=
      (hφ.continuous.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
        ).integrable_of_hasCompactSupport hφc.mul_right
    have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint k) (hint_rhs k) hint2
      (fun x _ ↦ (hφ.differentiable (by simp)) x)
      (fun x _ ↦ ((hf' k).differentiable (by simp)) x)
    linarith
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hint k)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun k _ ↦ hint_rhs k)]
  have hzero : (fun x : E ↦
      ∑ k : Fin (d + 1), φ x * fderiv ℝ (fun y ↦ fderiv ℝ f y (e k)) x (e k)) = fun _ ↦ 0 := by
    funext x
    rw [← Finset.mul_sum]
    have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      (((hf.fderiv_right (m := (1 : ℕ)) (by simp)).differentiable (by simp)) x)
    have hsum : ∑ k : Fin (d + 1), fderiv ℝ (fun y ↦ fderiv ℝ f y (e k)) x (e k) =
        Laplacian.laplacian f x := by
      rw [hlap]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hb k]
    rw [hsum, hΔ]; simp
  rw [hzero, integral_zero, neg_zero]

/-- Exact gradient-energy orthogonality and norm identity for homogeneous ball harmonics:
`complexBallBilinearGrad (ballHarmonicMode d i) (ballHarmonicMode d j) = δ_{ij} i.1`. -/
theorem inner_ballHarmonicMode_grad (d : ℕ) (i j : SphereHarmonicIdx d) :
    complexBallBilinearGrad (ballHarmonicMode d i) (ballHarmonicMode d j) =
      if i = j then (i.1 : ℂ) else 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let f : E → ℝ := fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d i)
  let g : E → ℝ := fun x ↦ MvPolynomial.eval x (ballHarmonicPoly d j)
  have hf_cd : ContDiff ℝ ∞ f := contDiff_eval_ballHarmonicPoly d i
  have hg_cd : ContDiff ℝ ∞ g := contDiff_eval_ballHarmonicPoly d j
  have hgrad_f : Continuous (_root_.gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf_cd.continuous_fderiv (by simp))
  have hgrad_g : Continuous (_root_.gradient g) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hg_cd.continuous_fderiv (by simp))
  have hΔg : Laplacian.laplacian g = 0 := by
    change Laplacian.laplacian (fun x : E ↦ MvPolynomial.eval x (ballHarmonicPoly d j)) = 0
    rw [MvPolynomial.laplacian_eval_euclidean, ballHarmonicPoly_laplacian]; rfl
  let F : E → E := fun x ↦ f x • _root_.gradient g x
  let divF : E → ℝ := fun x ↦ ⟪_root_.gradient f x, _root_.gradient g x⟫_ℝ
  have hF_cont : Continuous F := hf_cd.continuous.smul hgrad_g
  have hdiv_loc : LocallyIntegrable divF volume := (hgrad_f.inner hgrad_g).locallyIntegrable
  have hdiv : ∀ ψ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x : E, (ψ : E → ℝ) x * divF x = -∫ x : E, ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ := by
    intro ψ
    let φ : E → ℝ := fun x ↦ (ψ : E → ℝ) x * f x
    have hprod_grad : ∀ x : E, _root_.gradient φ x =
        f x • _root_.gradient (ψ : E → ℝ) x + (ψ : E → ℝ) x • _root_.gradient f x := fun x ↦ by
      apply (InnerProductSpace.toDual ℝ E).injective; ext v
      have h1 : HasFDerivAt (ψ : E → ℝ) (fderiv ℝ (ψ : E → ℝ) x) x :=
        (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt f (fderiv ℝ f x) x := (hf_cd.differentiable (by simp) x).hasFDerivAt
      have hfd : fderiv ℝ φ x = (ψ : E → ℝ) x • fderiv ℝ f x + f x • fderiv ℝ (ψ : E → ℝ) x :=
        (h1.fun_mul h2).fderiv
      simp_rw [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
        inner_gradient_left, starRingEnd_apply, star_trivial]
      rw [hfd]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hsplit : ∀ x : E, ⟪_root_.gradient φ x, _root_.gradient g x⟫_ℝ =
        ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ + (ψ : E → ℝ) x * divF x := fun x ↦ by
      rw [hprod_grad x, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right]
      simp only [divF, starRingEnd_apply, star_trivial]
    have hint1 : Integrable (fun x : E ↦ ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ) volume := by
      have hcont : Continuous (fun x : E ↦ ⟪_root_.gradient (ψ : E → ℝ) x, F x⟫_ℝ) :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          (ψ.contDiff.continuous_fderiv (by simp))).inner hF_cont
      refine hcont.integrable_of_hasCompactSupport ?_
      have hg_supp : HasCompactSupport (fun x ↦ _root_.gradient (ψ : E → ℝ) x) := by
        have hg_eq : _root_.gradient (ψ : E → ℝ) =
            fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ : E → ℝ) x) :=
          funext fun x ↦ (InnerProductSpace.toDual ℝ E).injective (by ext v; simp)
        rw [hg_eq]
        exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
      exact hg_supp.mono fun x hx ↦ by
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro h0; exact hx (by simp [h0])
    have hint2 : Integrable (fun x : E ↦ (ψ : E → ℝ) x * divF x) volume :=
      (ψ.continuous.mul (hgrad_f.inner hgrad_g)).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have h0 := integral_inner_gradient_mul_harmonic_eq_zero d φ g (ψ.contDiff.mul hf_cd)
      ψ.hasCompactSupport.mul_right hg_cd hΔg
    simp_rw [hsplit] at h0
    rw [integral_add hint1 hint2] at h0
    linarith
  have hrad := TauCeti.radial_divergence_ball (N := d + 1) (Nat.succ_pos d)
    hF_cont hdiv_loc hdiv (r := 1) zero_lt_one
  have hinner_real : ⟪W1p.gradient (ballHarmonicMode d i).re,
      W1p.gradient (ballHarmonicMode d j).re⟫_ℝ = if i = j then (i.1 : ℝ) else 0 := by
    rw [L2.inner_def]
    change ∫ x in ball (0 : E) 1,
        ⟪W1p.gradient (ballHarmonicMode d i).re x,
          W1p.gradient (ballHarmonicMode d j).re x⟫_ℝ = if i = j then (i.1 : ℝ) else 0
    have hcongr : ∫ x in ball (0 : E) 1,
        ⟪W1p.gradient (ballHarmonicMode d i).re x,
          W1p.gradient (ballHarmonicMode d j).re x⟫_ℝ =
        ∫ x in ball (0 : E) 1, divF x := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp
          (ballHarmonicMode_re_gradient_ae d i),
        (ae_restrict_iff' measurableSet_ball).mp (ballHarmonicMode_re_gradient_ae d j)]
        with x hxi hxj hx
      rw [hxi hx, hxj hx]
    rw [hcongr, hrad, one_pow, one_mul]
    have hbdry : ∀ θ : sphere (0 : E) 1, ⟪F ((1 : ℝ) • θ.1), θ.1⟫_ℝ =
        (j.1 : ℝ) * (sphereHarmonicBasis d i θ * sphereHarmonicBasis d j θ) := fun θ ↦ by
      rw [one_smul]
      have heuler : fderiv ℝ g θ.1 θ.1 = (j.1 : ℝ) * g θ.1 := by
        have hhom : ∀ t : ℝ, g (t • θ.1) = t ^ j.1 * g θ.1 := fun t ↦ by
          have hc : (⇑(t • θ.1) : Fin (d + 1) → ℝ) = t • (⇑θ.1 : Fin (d + 1) → ℝ) := rfl
          change MvPolynomial.eval (⇑(t • θ.1)) (ballHarmonicPoly d j) =
            t ^ j.1 * MvPolynomial.eval (⇑θ.1) (ballHarmonicPoly d j)
          rw [hc, (ballHarmonicPoly_isHomogeneous d j).eval_smul]
        have hline : HasDerivAt (fun t : ℝ ↦ t • θ.1) θ.1 (1 : ℝ) := by
          simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const θ.1
        have hd1 :=
          ((hg_cd.differentiable (by simp)) ((1 : ℝ) • θ.1)).hasFDerivAt.comp_hasDerivAt
            (1 : ℝ) hline
        rw [one_smul] at hd1
        have hd2 : HasDerivAt (g ∘ fun t : ℝ ↦ t • θ.1)
            ((j.1 : ℝ) * (1 : ℝ) ^ (j.1 - 1) * g θ.1) (1 : ℝ) := by
          have hfun : (g ∘ fun t : ℝ ↦ t • θ.1) = fun t : ℝ ↦ t ^ j.1 * g θ.1 :=
            funext hhom
          rw [hfun]
          exact (hasDerivAt_pow j.1 (1 : ℝ)).mul_const (g θ.1)
        have heq := hd1.unique hd2
        simpa only [one_pow, mul_one] using heq
      have hgrad_θ : ⟪_root_.gradient g θ.1, θ.1⟫_ℝ = fderiv ℝ g θ.1 θ.1 := by
        rw [inner_gradient_left]
      simp only [F]
      rw [real_inner_smul_left, hgrad_θ, heuler, ← sphereEval_ballHarmonicPoly d i,
        ← sphereEval_ballHarmonicPoly d j, MvPolynomial.sphereEval_apply,
        MvPolynomial.sphereEval_apply]
      change f θ.1 * ((j.1 : ℝ) * g θ.1) = (j.1 : ℝ) * (f θ.1 * g θ.1); ring
    simp_rw [hbdry, integral_const_mul, integral_sphereHarmonicBasis_mul d i j]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hgrad0 : W1p.gradient (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (unitBallOpens d) 2) = 0 := by rw [← W1p.gradientL_apply, map_zero]
  apply Complex.ext
  · simp only [complexBallBilinearGrad_re, ballHarmonicMode_im, hgrad0,
      inner_zero_left, sub_zero, hinner_real]
    split_ifs <;> simp
  · simp only [complexBallBilinearGrad_im, ballHarmonicMode_im, hgrad0,
      inner_zero_right, inner_zero_left, add_zero]
    split_ifs <;> simp

/-- Algebraic relation connecting the Dirichlet radial energy eigenvalue `ℓ` on $B_d$ with the
spherical Laplace--Beltrami eigenvalue `ℓ (ℓ + d - 1)`:
`ℓ = (ℓ² + ℓ(ℓ + d - 1)) / (2ℓ + d - 1)` whenever `0 < ℓ ∨ 2 ≤ d`. -/
theorem ell_eq_radial_angular_quot (d ℓ : ℕ) (h : 0 < ℓ ∨ 2 ≤ d) :
    (ℓ : ℝ) = ((ℓ : ℝ) ^ 2 + (ℓ : ℝ) * ((ℓ : ℝ) + d - 1)) / (2 * (ℓ : ℝ) + d - 1) := by
  have hden : (2 * (ℓ : ℝ) + d - 1) ≠ 0 := by
    rcases h with hℓ | hd
    · have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith [Nat.cast_nonneg (α := ℝ) d]
    · have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  rw [eq_div_iff hden]; ring

/-- Complete $W^{1,2}(B_d; \mathbb{C})$ orthogonality and norm-squared formula for
`ballHarmonicMode`: `⟪Φ_i, Φ_j⟫_{W^{1,2}(B_d)} = δ_{ij} ((2 i.1 + d + 1)⁻¹ + i.1)`. -/
theorem inner_ballHarmonicMode (d : ℕ) (i j : SphereHarmonicIdx d) :
    ⟪ballHarmonicMode d i, ballHarmonicMode d j⟫_ℂ =
      if i = j then (((2 * (i.1 : ℝ) + d + 1)⁻¹ + i.1 : ℝ) : ℂ) else 0 := by
  rw [inner_complexBallW12_eq_value_add_grad, inner_ballHarmonicMode_value]
  have hgrad : ⟪complexBallGradL d (ballHarmonicMode d i),
      complexBallGradL d (ballHarmonicMode d j)⟫_ℂ = if i = j then ((i.1 : ℝ) : ℂ) else 0 := by
    rw [← complexBallBilinearGrad_conj_left]
    have hc : complexBallW12Conj (ballHarmonicMode d i) = ballHarmonicMode d i := by
      apply ComplexBallW12.ext_re_im
      · exact complexBallW12Conj_apply_re _
      · rw [complexBallW12Conj_apply_im, ballHarmonicMode_im, neg_zero]
    rw [hc, inner_ballHarmonicMode_grad]
    split_ifs <;> simp
  rw [hgrad]
  split_ifs <;> simp

theorem norm_sq_ballHarmonicMode (d : ℕ) (idx : SphereHarmonicIdx d) :
    ‖ballHarmonicMode d idx‖ ^ 2 = (2 * (idx.1 : ℝ) + d + 1)⁻¹ + idx.1 := by
  have h := congrArg Complex.re (inner_ballHarmonicMode d idx idx)
  rw [← show ‖ballHarmonicMode d idx‖ ^ 2 =
    (⟪ballHarmonicMode d idx, ballHarmonicMode d idx⟫_ℂ).re from
      @norm_sq_eq_re_inner ℂ _ _ _ _ (ballHarmonicMode d idx)] at h
  split_ifs at h
  · simpa only [Complex.ofReal_re] using h
  · contradiction

theorem ballHarmonicMode_ne_zero (d : ℕ) (idx : SphereHarmonicIdx d) :
    ballHarmonicMode d idx ≠ 0 := by
  intro h
  have hsq := norm_sq_ballHarmonicMode d idx
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℝ) < (2 * (idx.1 : ℝ) + d + 1)⁻¹ := inv_pos.mpr (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) idx.1]

end BallHarmonics

end PaperLib.SphereSobolev

end

end
