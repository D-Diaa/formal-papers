/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBridge
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallRotation
public import PaperLib.Analysis.Sobolev.ComplexSphereScale.CollarMultiplier

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PaperLib.Analysis.EllipticPDE.DirichletPoisson
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallBilinear
import PaperLib.Analysis.Sobolev.ComplexSphereScale.BallPoisson
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication

/-!
# Real Unit-Ball Sobolev Calculus, Weak Uniqueness, and Euler--Casimir Adjoint Identities

On the open unit ball $B_d = B(0, 1) \subset \mathbb{R}^{d+1}$ ($d \ge 1$), this module develops the
real Sobolev and test-function differential calculus underlying the higher-order unit-ball
Dirichlet shift theorem:

1. **Real ball $W^{k,2}$ and test-function differential operators**:
   `PaperLib.SphereSobolev.realBallSMulL`, `PaperLib.SphereSobolev.realBallPDerivL`,
   `PaperLib.SphereSobolev.realBallLaplacianL`, `PaperLib.SphereSobolev.realBallRotL`,
   `PaperLib.SphereSobolev.realBallRadL`, and their test-function counterparts (`testDeriv`,
   `testMul`, `testLap`, `testRot`, `testRad`, `testRadAdj`) together with weak integration-by-parts
   identities.
2. **Weak-Laplacian uniqueness and $s = 0$ Dirichlet--Poisson base case**:
   `PaperLib.SphereSobolev.real_w1p0_eq_of_weak_laplacian`,
   `PaperLib.SphereSobolev.real_dirichlet_zero_unique`, and
   `PaperLib.SphereSobolev.exists_real_dirichlet_zero_base`.
3. **Smooth test-function commutation and Euler--Casimir adjoint identities**:
   `PaperLib.SphereSobolev.testLap_testRot`,
   `PaperLib.SphereSobolev.testLap_testMul_product_rule`,
   `PaperLib.SphereSobolev.test_euler_casimir_adjoint`, and smooth radial cutoffs on $B_d$.

* `\label{prop:css-ball-dirichlet-calculus}`:
  `PaperLib.SphereSobolev.real_w1p0_eq_of_weak_laplacian`,
  `PaperLib.SphereSobolev.real_dirichlet_zero_unique`,
  `PaperLib.SphereSobolev.exists_real_dirichlet_zero_base`,
  `PaperLib.SphereSobolev.test_euler_casimir_adjoint`.

## References

* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1972, Ch. 2, Theorem 5.1.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Theorem 8.13.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, SIAM, 2011, Theorem 2.5.1.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal InnerProductSpace

namespace PaperLib.SphereSobolev

/-! ### Section 1: Real Ball $W^{k,2}$ and Test-Function Differential Operators -/

section RealBallCalculus

/-- Euclidean ambient space `ℝ^{d+1}` for the unit ball `B_d`. -/
abbrev BallE (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- Real `W^{k,2}(B_d)` Sobolev space on the open unit ball. -/
abbrev RealBallWkp (d k : ℕ) :=
  Wkp (volume : Measure (BallE d)) (unitBallOpens d) 2 k

/-- Real `W^{1,2}(B_d)` Sobolev space on the open unit ball. -/
abbrev RealBallW12 (d : ℕ) :=
  W1p (volume : Measure (BallE d)) (unitBallOpens d) 2

/-- Compactly supported smooth test functions on the open unit ball `B_d`. -/
abbrev RealBallTest (d : ℕ) := 𝓓(unitBallOpens d, ℝ)

/-- Standard `j`-th unit basis vector in `BallE d`. -/
def ballEVec (d : ℕ) (j : Fin (d + 1)) : BallE d :=
  EuclideanSpace.single j (1 : ℝ)

theorem basisFun_eq_ballEVec (d : ℕ) (j : Fin (d + 1)) :
    EuclideanSpace.basisFun (Fin (d + 1)) ℝ j = ballEVec d j := by
  ext i; simp [ballEVec, EuclideanSpace.basisFun_apply]

theorem contDiff_coordReal (d : ℕ) (j : Fin (d + 1)) :
    ContDiff ℝ ∞ (fun x : BallE d ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

theorem contDiff_normSqReal (d : ℕ) :
    ContDiff ℝ ∞ (fun x : BallE d ↦ ‖x‖ ^ 2) := by
  have heq : (fun x : BallE d ↦ ‖x‖ ^ 2) = fun x ↦ ∑ j : Fin (d + 1), (x j) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun j _ ↦ (contDiff_coordReal d j).pow 2

theorem contDiff_fderiv_ballEVec {d : ℕ} {f : BallE d → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin (d + 1)) : ContDiff ℝ ∞ (fun x : BallE d ↦ fderiv ℝ f x (ballEVec d j)) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem lp_coeFn_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx, Pi.zero_apply, Finset.sum_empty]
  | cons a t ha ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_cons]

theorem test_finset_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RealBallTest d) (x : BallE d) :
    (∑ i ∈ s, f i : RealBallTest d) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]

/-- Smooth multiplication operator on `RealBallWkp d k`. -/
def realBallSMulL (d k : ℕ) {ψ : BallE d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    RealBallWkp d k →L[ℝ] RealBallWkp d k :=
  Wkp.contDiffOnSMulL (mu := volume) (Omega := unitBallOpens d) (p := 2) uniqueDiffOn_univ
    isBounded_ball.isCompact_closure (subset_univ _) k hψ.contDiffOn

theorem value_realBallSMulL_ae {d k : ℕ} {ψ : BallE d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (u : RealBallWkp d k) :
    (Wkp.value k (realBallSMulL d k hψ u) : BallE d → ℝ)
      =ᵐ[volume.restrict (unitBallOpens d : Set (BallE d))]
      fun x ↦ ψ x * Wkp.value k u x :=
  Wkp.value_contDiffOnSMulL_ae (mu := volume) (Omega := unitBallOpens d) (p := 2)
    uniqueDiffOn_univ isBounded_ball.isCompact_closure (subset_univ _) k hψ.contDiffOn u

theorem realWkpCastLEL_realBallSMulL {d k m : ℕ} (hkm : k ≤ m)
    {ψ : BallE d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (u : RealBallWkp d m) :
    realWkpCastLEL d hkm (realBallSMulL d m hψ u) =
      realBallSMulL d k hψ (realWkpCastLEL d hkm u) := by
  apply Wkp.ext k
  apply Lp.ext
  rw [value_realWkpCastLEL]
  filter_upwards [value_realBallSMulL_ae hψ u,
    value_realBallSMulL_ae hψ (realWkpCastLEL d hkm u)] with x h1 h2
  rw [h1, h2, value_realWkpCastLEL]

/-- Real coordinate partial derivative `∂_j : W^{k+1,2}(B_d) →L[ℝ] W^{k,2}(B_d)`. -/
def realBallPDerivL (d k : ℕ) (j : Fin (d + 1)) :
    RealBallWkp d (k + 1) →L[ℝ] RealBallWkp d k :=
  Wkp.lineDerivL (ballEVec d j) k

theorem realBallPDerivL_def (d k : ℕ) (j : Fin (d + 1)) :
    realBallPDerivL d k j = Wkp.lineDerivL (ballEVec d j) k := by rfl

/-- Real weak Laplacian `Δ = ∑_j ∂_j² : W^{k+2,2}(B_d) →L[ℝ] W^{k,2}(B_d)`. -/
def realBallLaplacianL (d k : ℕ) : RealBallWkp d (k + 2) →L[ℝ] RealBallWkp d k :=
  ∑ j : Fin (d + 1), (realBallPDerivL d k j).comp (realBallPDerivL d (k + 1) j)

/-- Real infinitesimal rotation generator `L_{ij} = x_i ∂_j - x_j ∂_i` on `RealBallWkp`. -/
def realBallRotL (d k : ℕ) (i j : Fin (d + 1)) :
    RealBallWkp d (k + 1) →L[ℝ] RealBallWkp d k :=
  (realBallSMulL d k (contDiff_coordReal d i)).comp (realBallPDerivL d k j) -
    (realBallSMulL d k (contDiff_coordReal d j)).comp (realBallPDerivL d k i)

theorem realBallRotL_apply (d k : ℕ) (i j : Fin (d + 1)) (u : RealBallWkp d (k + 1)) :
    realBallRotL d k i j u =
      realBallSMulL d k (contDiff_coordReal d i) (realBallPDerivL d k j u) -
        realBallSMulL d k (contDiff_coordReal d j) (realBallPDerivL d k i u) := by rfl

/-- Real Euler radial operator `R = ∑_j x_j ∂_j` on `RealBallWkp`. -/
def realBallRadL (d k : ℕ) : RealBallWkp d (k + 1) →L[ℝ] RealBallWkp d k :=
  ∑ j : Fin (d + 1), (realBallSMulL d k (contDiff_coordReal d j)).comp (realBallPDerivL d k j)

theorem realBallRadL_apply (d k : ℕ) (u : RealBallWkp d (k + 1)) :
    realBallRadL d k u =
      ∑ j : Fin (d + 1),
        realBallSMulL d k (contDiff_coordReal d j) (realBallPDerivL d k j u) := by
  simp [realBallRadL]

@[simp]
theorem complexBallLaplacianL_re (d k : ℕ) (u : ComplexBallWkp d (k + 2)) :
    (complexBallLaplacianL d k u).re = realBallLaplacianL d k u.re := by
  let reAdd : ComplexBallWkp d k →+ RealBallWkp d k := ⟨⟨ComplexBallWkp.re, rfl⟩, fun _ _ ↦ rfl⟩
  change reAdd (complexBallLaplacianL d k u) = _
  rw [complexBallLaplacianL_def, realBallLaplacianL, FunLike.coe_sum, Finset.sum_apply, map_sum,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (complexBallPartialDerivL d k j (complexBallPartialDerivL d (k + 1) j u)).re = _
  rw [complexBallPartialDerivL_re, complexBallPartialDerivL_re]
  rfl

@[simp]
theorem complexBallLaplacianL_im (d k : ℕ) (u : ComplexBallWkp d (k + 2)) :
    (complexBallLaplacianL d k u).im = realBallLaplacianL d k u.im := by
  let imAdd : ComplexBallWkp d k →+ RealBallWkp d k := ⟨⟨ComplexBallWkp.im, rfl⟩, fun _ _ ↦ rfl⟩
  change imAdd (complexBallLaplacianL d k u) = _
  rw [complexBallLaplacianL_def, realBallLaplacianL, FunLike.coe_sum, Finset.sum_apply, map_sum,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (complexBallPartialDerivL d k j (complexBallPartialDerivL d (k + 1) j u)).im = _
  rw [complexBallPartialDerivL_im, complexBallPartialDerivL_im]
  rfl

theorem realBallLaplacianL_zero_eq (d : ℕ) (u : RealBallWkp d 2) :
    Wkp.value 0 (realBallLaplacianL d 0 u) = realBallWeakLaplacianL d u := by
  have h := congrArg ComplexBallWkp.re
    (complexBallLaplacianL_zero_eq_weakLaplacian d (ComplexBallWkp.ofPair u 0))
  rw [complexBallLaplacianL_re] at h
  refine (congrArg (Wkp.value 0) h).trans ?_
  change Wkp.value 0 ((complexifyCLM (realBallWeakLaplacianL d)
    (ComplexBallWkp.ofPair u 0).toComplex).ofLp.re) = _
  rw [Wkp.value_zero, complexifyCLM_apply_re]
  rfl

theorem realWkpCastLEL_realBallLaplacianL {d k m : ℕ} (hkm : k ≤ m)
    (u : RealBallWkp d (m + 2)) :
    realWkpCastLEL d hkm (realBallLaplacianL d m u) =
      realBallLaplacianL d k (realWkpCastLEL d (Nat.add_le_add_right hkm 2) u) := by
  have h := congrArg ComplexBallWkp.re
    (complexBallCastLEL_complexBallLaplacianL d hkm (ComplexBallWkp.ofPair u 0))
  simpa [complexBallCastLEL_re, complexBallLaplacianL_re] using h

theorem realWkpCastLEL_realBallPDerivL {d k m : ℕ} (hkm : k ≤ m) (j : Fin (d + 1))
    (u : RealBallWkp d (m + 1)) :
    realWkpCastLEL d hkm (realBallPDerivL d m j u) =
      realBallPDerivL d k j (realWkpCastLEL d (Nat.add_le_add_right hkm 1) u) := by
  have h := congrArg ComplexBallWkp.re
    (complexBallCastLEL_complexBallPartialDerivL d hkm j (ComplexBallWkp.ofPair u 0))
  simpa [complexBallCastLEL_re, complexBallPartialDerivL_re, realBallPDerivL, ballEVec] using h

theorem realWkpCastLEL_realBallRotL {d k m : ℕ} (hkm : k ≤ m) (i j : Fin (d + 1))
    (u : RealBallWkp d (m + 1)) :
    realWkpCastLEL d hkm (realBallRotL d m i j u) =
      realBallRotL d k i j (realWkpCastLEL d (Nat.add_le_add_right hkm 1) u) := by
  simp only [realBallRotL, sub_apply, ContinuousLinearMap.comp_apply, map_sub,
    realWkpCastLEL_realBallSMulL, realWkpCastLEL_realBallPDerivL hkm]

theorem realWkpCastLEL_realBallRadL {d k m : ℕ} (hkm : k ≤ m)
    (u : RealBallWkp d (m + 1)) :
    realWkpCastLEL d hkm (realBallRadL d m u) =
      realBallRadL d k (realWkpCastLEL d (Nat.add_le_add_right hkm 1) u) := by
  simp only [realBallRadL, FunLike.coe_sum, Finset.sum_apply, map_sum,
    ContinuousLinearMap.comp_apply, realWkpCastLEL_realBallSMulL,
    realWkpCastLEL_realBallPDerivL hkm]

/-! #### Test-function differential operators and weak integration by parts -/

/-- Directional derivative `∂_j` on `RealBallTest d`. -/
def testDeriv (d : ℕ) (j : Fin (d + 1)) : RealBallTest d →L[ℝ] RealBallTest d :=
  TestFunction.lineDerivCLM ℝ (ballEVec d j)

theorem testDeriv_apply {d : ℕ} (j : Fin (d + 1)) (φ : RealBallTest d) (x : BallE d) :
    testDeriv d j φ x = lineDeriv ℝ (φ : BallE d → ℝ) x (ballEVec d j) :=
  TestFunction.lineDerivCLM_apply_of_le le_top

theorem testDeriv_apply_fderiv {d : ℕ} (j : Fin (d + 1)) (φ : RealBallTest d)
    (x : BallE d) :
    testDeriv d j φ x = fderiv ℝ (φ : BallE d → ℝ) x (ballEVec d j) := by
  rw [testDeriv_apply, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]

/-- Smooth multiplication by `ψ` on `RealBallTest d`. -/
def testMul {d : ℕ} {ψ : BallE d → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    RealBallTest d →L[ℝ] RealBallTest d :=
  TestFunction.smulLeftCLM hψ

theorem testMul_apply {d : ℕ} {ψ : BallE d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (φ : RealBallTest d) (x : BallE d) :
    testMul hψ φ x = ψ x * φ x :=
  TestFunction.smulLeftCLM_apply hψ φ x

/-- Laplacian `Δ = ∑_j ∂_j²` on `RealBallTest d`. -/
def testLap (d : ℕ) : RealBallTest d →L[ℝ] RealBallTest d :=
  ∑ j : Fin (d + 1), (testDeriv d j).comp (testDeriv d j)

theorem testLap_apply {d : ℕ} (φ : RealBallTest d) (x : BallE d) :
    testLap d φ x = ∑ j : Fin (d + 1), testDeriv d j (testDeriv d j φ) x := by
  rw [testLap, FunLike.coe_sum, Finset.sum_apply, test_finset_sum_apply]
  rfl

/-- Rotation generator `L_{ij} = x_i ∂_j - x_j ∂_i` on `RealBallTest d`. -/
def testRot (d : ℕ) (i j : Fin (d + 1)) : RealBallTest d →L[ℝ] RealBallTest d :=
  (testMul (contDiff_coordReal d i)).comp (testDeriv d j) -
    (testMul (contDiff_coordReal d j)).comp (testDeriv d i)

theorem testRot_apply {d : ℕ} (i j : Fin (d + 1)) (φ : RealBallTest d) (x : BallE d) :
    testRot d i j φ x = x i * testDeriv d j φ x - x j * testDeriv d i φ x := by
  simp only [testRot, sub_apply, ContinuousLinearMap.comp_apply, testMul_apply]

/-- Euler radial operator `R = ∑_k x_k ∂_k` on `RealBallTest d`. -/
def testRad (d : ℕ) : RealBallTest d →L[ℝ] RealBallTest d :=
  ∑ k : Fin (d + 1), (testMul (contDiff_coordReal d k)).comp (testDeriv d k)

theorem testRad_apply {d : ℕ} (φ : RealBallTest d) (x : BallE d) :
    testRad d φ x = ∑ k : Fin (d + 1), x k * testDeriv d k φ x := by
  rw [testRad, FunLike.coe_sum, Finset.sum_apply, test_finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ testMul_apply _ _ x

/-- Formal `L²` adjoint `R^* = -∑_k ∂_k (x_k ·)` of `R` on `RealBallTest d`. -/
def testRadAdj (d : ℕ) : RealBallTest d →L[ℝ] RealBallTest d :=
  -∑ k : Fin (d + 1), (testDeriv d k).comp (testMul (contDiff_coordReal d k))

theorem testRadAdj_apply {d : ℕ} (φ : RealBallTest d) (x : BallE d) :
    testRadAdj d φ x =
      -∑ k : Fin (d + 1), testDeriv d k (testMul (contDiff_coordReal d k) φ) x := by
  rw [testRadAdj, neg_apply, FunLike.coe_neg, Pi.neg_apply,
    FunLike.coe_sum, Finset.sum_apply, test_finset_sum_apply]
  rfl

theorem integral_test_eq_setIntegral {d : ℕ} (u : BallE d → ℝ) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * u x =
      ∫ x in (unitBallOpens d : Set (BallE d)), φ x * u x :=
  (setIntegral_smul_eq_integral_smul (μ := volume) (Ω := unitBallOpens d) φ).symm

theorem integrable_test_mul_wkp {d k : ℕ} (u : RealBallWkp d k) (φ : RealBallTest d) :
    Integrable (fun x : BallE d ↦ φ x * Wkp.value k u x) volume := by
  have h1 : IntegrableOn (fun x : BallE d ↦ φ x * Wkp.value k u x)
      (unitBallOpens d : Set (BallE d)) volume :=
    (memLp_testFunction (mu := volume) (Omega := unitBallOpens d) 2 φ).integrable_mul
      (Lp.memLp (Wkp.value k u))
  have hsupp : Function.support (fun x : BallE d ↦ φ x * Wkp.value k u x) ⊆
      (unitBallOpens d : Set (BallE d)) := fun x hx ↦
    φ.tsupport_subset (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  rwa [integrableOn_iff_integrable_of_support_subset hsupp] at h1

theorem integral_test_wkp_add {d k : ℕ} (A B : RealBallWkp d k) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (A + B) x =
      (∫ x : BallE d, φ x * Wkp.value k A x) + (∫ x : BallE d, φ x * Wkp.value k B x) := by
  rw [integral_test_eq_setIntegral, integral_test_eq_setIntegral, integral_test_eq_setIntegral,
    ← integral_add (integrable_test_mul_wkp A φ).integrableOn
      (integrable_test_mul_wkp B φ).integrableOn]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.value_add k A B ▸ Lp.coeFn_add (Wkp.value k A) (Wkp.value k B)] with x hx
  rw [hx, Pi.add_apply, mul_add]

theorem integral_test_wkp_sub {d k : ℕ} (A B : RealBallWkp d k) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (A - B) x =
      (∫ x : BallE d, φ x * Wkp.value k A x) - (∫ x : BallE d, φ x * Wkp.value k B x) := by
  rw [integral_test_eq_setIntegral, integral_test_eq_setIntegral, integral_test_eq_setIntegral,
    ← integral_sub (integrable_test_mul_wkp A φ).integrableOn
      (integrable_test_mul_wkp B φ).integrableOn]
  refine integral_congr_ae ?_
  have hval : Wkp.value k (A - B) = Wkp.value k A - Wkp.value k B := by
    rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
  filter_upwards [hval ▸ Lp.coeFn_sub (Wkp.value k A) (Wkp.value k B)] with x hx
  rw [hx, Pi.sub_apply, mul_sub]

theorem integral_test_wkp_smul {d k : ℕ} (c : ℝ) (A : RealBallWkp d k) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (c • A) x = c * ∫ x : BallE d, φ x * Wkp.value k A x := by
  rw [integral_test_eq_setIntegral, integral_test_eq_setIntegral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.value_smul k c A ▸ Lp.coeFn_smul c (Wkp.value k A)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

theorem integral_test_wkp_sum {d k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → RealBallWkp d k) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (∑ i ∈ s, f i) x =
      ∑ i ∈ s, ∫ x : BallE d, φ x * Wkp.value k (f i) x := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, integral_test_eq_setIntegral]
    have hv0 : Wkp.value k (0 : RealBallWkp d k) = 0 := by rw [← Wkp.valueL_apply, map_zero]
    rw [hv0]
    have hz : (fun x : BallE d ↦ φ x * (0 : Lp ℝ 2
        (volume.restrict (unitBallOpens d : Set (BallE d)))) x)
        =ᵐ[volume.restrict (unitBallOpens d : Set (BallE d))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (unitBallOpens d : Set (BallE d)))]
        with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hz, integral_zero]
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, integral_test_wkp_add, ih]

theorem integral_realBallPDerivL_mul_test {d k : ℕ} (j : Fin (d + 1))
    (u : RealBallWkp d (k + 1)) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (realBallPDerivL d k j u) x =
      -∫ x : BallE d, testDeriv d j φ x * Wkp.value (k + 1) u x := by
  have h := (Wkp.hasWeakLineDerivOn_lineDerivL (ballEVec d j) k u
    ).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simpa only [smul_eq_mul, testDeriv_apply, realBallPDerivL, neg_neg] using
    (neg_eq_iff_eq_neg.mpr h).symm

theorem integral_realBallSMulL_mul_test {d k : ℕ} {ψ : BallE d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (u : RealBallWkp d k) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (realBallSMulL d k hψ u) x =
      ∫ x : BallE d, testMul hψ φ x * Wkp.value k u x := by
  rw [integral_test_eq_setIntegral, integral_test_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [value_realBallSMulL_ae hψ u] with x hx
  rw [hx, testMul_apply]; ring

theorem testDeriv_testMul_apply {d : ℕ} {ψ : BallE d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (j : Fin (d + 1)) (φ : RealBallTest d) (x : BallE d) :
    testDeriv d j (testMul hψ φ) x =
      fderiv ℝ ψ x (ballEVec d j) * φ x + ψ x * testDeriv d j φ x := by
  rw [testDeriv_apply_fderiv, testDeriv_apply_fderiv]
  have hfn : (testMul hψ φ : BallE d → ℝ) = ψ * (φ : BallE d → ℝ) :=
    funext fun y ↦ testMul_apply hψ φ y
  rw [hfn]
  have hfd := (hψ.differentiable (by simp) x).hasFDerivAt.mul
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem testDeriv_coord_apply {d : ℕ} (a b : Fin (d + 1)) (x : BallE d) :
    fderiv ℝ (fun y : BallE d ↦ y a) x (ballEVec d b) = if a = b then 1 else 0 := by
  have heq : (fun y : BallE d ↦ y a) = (EuclideanSpace.proj (𝕜 := ℝ) a : BallE d → ℝ) := rfl
  rw [heq, (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.fderiv]
  change (EuclideanSpace.single b (1 : ℝ) : BallE d) a = _
  by_cases h : a = b
  · subst h; simp
  · simp [EuclideanSpace.single, h]

theorem testDeriv_testMul_coord_apply {d : ℕ} (a b : Fin (d + 1)) (φ : RealBallTest d)
    (x : BallE d) :
    testDeriv d b (testMul (contDiff_coordReal d a) φ) x =
      (if a = b then (1 : ℝ) else 0) * φ x + x a * testDeriv d b φ x := by
  rw [testDeriv_testMul_apply, testDeriv_coord_apply]

theorem integral_realBallLaplacianL_mul_test {d k : ℕ}
    (u : RealBallWkp d (k + 2)) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (realBallLaplacianL d k u) x =
      ∫ x : BallE d, testLap d φ x * Wkp.value (k + 2) u x := by
  have hdef : realBallLaplacianL d k u =
      ∑ j : Fin (d + 1), realBallPDerivL d k j (realBallPDerivL d (k + 1) j u) := by
    simp [realBallLaplacianL]
  rw [hdef, integral_test_wkp_sum]
  have hstep : ∀ j : Fin (d + 1),
      ∫ x : BallE d, φ x * Wkp.value k (realBallPDerivL d k j (realBallPDerivL d (k + 1) j u)) x =
        ∫ x : BallE d, testDeriv d j (testDeriv d j φ) x * Wkp.value (k + 2) u x := fun j ↦ by
    rw [integral_realBallPDerivL_mul_test, integral_realBallPDerivL_mul_test, neg_neg]
  simp_rw [hstep, ← integral_finsetSum Finset.univ fun j _ ↦
    integrable_test_mul_wkp u (testDeriv d j (testDeriv d j φ))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [testLap_apply, Finset.sum_mul]

theorem integral_realBallRotL_mul_test {d k : ℕ} (i j : Fin (d + 1))
    (u : RealBallWkp d (k + 1)) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (realBallRotL d k i j u) x =
      -∫ x : BallE d, testRot d i j φ x * Wkp.value (k + 1) u x := by
  have hdef : realBallRotL d k i j u =
      realBallSMulL d k (contDiff_coordReal d i) (realBallPDerivL d k j u) -
        realBallSMulL d k (contDiff_coordReal d j) (realBallPDerivL d k i u) := rfl
  rw [hdef, integral_test_wkp_sub, integral_realBallSMulL_mul_test, integral_realBallSMulL_mul_test,
    integral_realBallPDerivL_mul_test, integral_realBallPDerivL_mul_test]
  have h1 := integral_sub
    (integrable_test_mul_wkp u (testDeriv d j (testMul (contDiff_coordReal d i) φ)))
    (integrable_test_mul_wkp u (testDeriv d i (testMul (contDiff_coordReal d j) φ)))
  have hsub : (-∫ x : BallE d, testDeriv d j (testMul (contDiff_coordReal d i) φ) x *
        Wkp.value (k + 1) u x) -
      (-∫ x : BallE d, testDeriv d i (testMul (contDiff_coordReal d j) φ) x *
        Wkp.value (k + 1) u x) =
      -(∫ x : BallE d, (testDeriv d j (testMul (contDiff_coordReal d i) φ) x *
          Wkp.value (k + 1) u x -
        testDeriv d i (testMul (contDiff_coordReal d j) φ) x * Wkp.value (k + 1) u x)) := by
    rw [h1]; ring
  rw [hsub]; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [testDeriv_testMul_coord_apply, testDeriv_testMul_coord_apply, testRot_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]; ring

theorem integral_realBallRadL_mul_test {d k : ℕ}
    (u : RealBallWkp d (k + 1)) (φ : RealBallTest d) :
    ∫ x : BallE d, φ x * Wkp.value k (realBallRadL d k u) x =
      ∫ x : BallE d, testRadAdj d φ x * Wkp.value (k + 1) u x := by
  have hdef : realBallRadL d k u =
      ∑ j : Fin (d + 1), realBallSMulL d k (contDiff_coordReal d j) (realBallPDerivL d k j u) := by
    simp [realBallRadL]
  rw [hdef, integral_test_wkp_sum]
  have hstep : ∀ j : Fin (d + 1),
      ∫ x : BallE d, φ x * Wkp.value k
          (realBallSMulL d k (contDiff_coordReal d j) (realBallPDerivL d k j u)) x =
        -∫ x : BallE d, testDeriv d j (testMul (contDiff_coordReal d j) φ) x *
          Wkp.value (k + 1) u x := fun j ↦ by
    rw [integral_realBallSMulL_mul_test, integral_realBallPDerivL_mul_test]
  simp_rw [hstep, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ ↦
    integrable_test_mul_wkp u (testDeriv d j (testMul (contDiff_coordReal d j) φ))]
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [testRadAdj_apply, neg_mul, Finset.sum_mul]

private lemma real_w1p_inner_grad_test_eq_neg_lap {d : ℕ}
    (w : RealBallW12 d) (φ : RealBallTest d) :
    ⟪W1p.gradient w, W1p.gradient (W1p.ofTestFunctionₗ volume (unitBallOpens d) 2 φ)⟫_ℝ =
      -∫ x : BallE d, testLap d φ x * W1p.value w x := by
  let Ω := unitBallOpens d
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  have h1 : ⟪W1p.gradient w, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x in (Ω : Set (BallE d)), ∑ j : Fin (d + 1),
        testDeriv d j φ x * ⟪ballEVec d j, W1p.gradient w x⟫_ℝ := by
    rw [L2.inner_def, W1p.gradient_ofTestFunctionₗ]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [hx, real_inner_comm, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [basisFun_eq_ballEVec, inner_gradient_left, testDeriv_apply_fderiv]
  have hint_j : ∀ j : Fin (d + 1), Integrable (fun x ↦
      testDeriv d j φ x * ⟪ballEVec d j, W1p.gradient w x⟫_ℝ) (volume.restrict Ω) := fun j ↦
    (memLp_testFunction (mu := volume) (Omega := Ω) 2 (testDeriv d j φ)).integrable_mul
      ((Lp.memLp (W1p.gradient w)).const_inner (ballEVec d j))
  have hibp : ∀ j : Fin (d + 1),
      ∫ x in (Ω : Set (BallE d)), testDeriv d j φ x * ⟪ballEVec d j, W1p.gradient w x⟫_ℝ =
      -∫ x : BallE d, testDeriv d j (testDeriv d j φ) x * W1p.value w x := fun j ↦ by
    have hbase := (W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (ballEVec d j)
    have h := hbase.integral_lineDeriv_smul_eq_neg_integral_smul (testDeriv d j φ)
    have hleft : ∫ x in (Ω : Set (BallE d)),
          testDeriv d j φ x * ⟪ballEVec d j, W1p.gradient w x⟫_ℝ =
        ∫ x : BallE d, (testDeriv d j φ : BallE d → ℝ) x •
          ((innerSL ℝ (W1p.gradient w x)) (ballEVec d j)) := by
      rw [← setIntegral_smul_eq_integral_smul (μ := volume) (Ω := Ω) (testDeriv d j φ)]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [innerSL_apply_apply, smul_eq_mul, real_inner_comm]
    rw [hleft, neg_eq_iff_eq_neg.mp h.symm]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, testDeriv_apply]
  rw [h1, integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
  simp_rw [hibp, Finset.sum_neg_distrib]
  have hint_t : ∀ j : Fin (d + 1),
      Integrable (fun x : BallE d ↦ testDeriv d j (testDeriv d j φ) x * W1p.value w x) volume :=
    fun j ↦ by
      have h1 : IntegrableOn (fun x : BallE d ↦
          testDeriv d j (testDeriv d j φ) x * W1p.value w x) (Ω : Set (BallE d)) volume :=
        (memLp_testFunction (mu := volume) (Omega := Ω) 2 _).integrable_mul (Lp.memLp (W1p.value w))
      have hsupp : Function.support (fun x : BallE d ↦
          testDeriv d j (testDeriv d j φ) x * W1p.value w x) ⊆ (Ω : Set (BallE d)) := fun x hx ↦
        (testDeriv d j (testDeriv d j φ)).tsupport_subset
          (subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
      rwa [integrableOn_iff_integrable_of_support_subset hsupp] at h1
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_t j)]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [testLap_apply, Finset.sum_mul]

/-- If `w ∈ W^{1,2}_0(B_d)` satisfies `∫ (Δφ) w = 0` for all `φ ∈ C_c^∞(B_d)`, then `w = 0`. -/
theorem real_w1p0_eq_zero_of_forall_testLap {d : ℕ}
    (w : W1p0 (volume : Measure (BallE d)) (unitBallOpens d) 2)
    (hw : ∀ φ : RealBallTest d,
      ∫ x : BallE d, testLap d φ x * W1p.value (w : RealBallW12 d) x = 0) :
    (w : RealBallW12 d) = 0 := by
  let L : RealBallW12 d →L[ℝ] ℝ := (innerSL ℝ (W1p.gradient (w : RealBallW12 d))).comp W1p.gradientL
  have hL_apply : ∀ u : RealBallW12 d, L u = ⟪W1p.gradient (w : RealBallW12 d), W1p.gradient u⟫_ℝ :=
    fun u ↦ by simp [L, W1p.gradientL_apply]
  have hclosed : IsClosed {u : RealBallW12 d | L u = 0} :=
    isClosed_eq L.continuous continuous_const
  have h0 : ⟪W1p.gradient (w : RealBallW12 d), W1p.gradient (w : RealBallW12 d)⟫_ℝ = 0 := by
    have hmem : (w : RealBallW12 d) ∈ {u : RealBallW12 d | L u = 0} :=
      w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ by
        rw [Set.mem_ofPred_eq, hL_apply, real_w1p_inner_grad_test_eq_neg_lap, hw φ, neg_zero]) w.2
    rwa [Set.mem_ofPred_eq, hL_apply] at hmem
  have hgrad0 : ‖W1p.gradient (w : RealBallW12 d)‖ = 0 :=
    sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq]; exact h0)
  have hp : ‖W1p.value (w : RealBallW12 d)‖ ≤
      2 * (1 : ℝ) * ‖W1p.gradient (w : RealBallW12 d)‖ :=
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball (c := 0) (R := 1) subset_rfl w.2
  rw [hgrad0, mul_zero] at hp
  have hval0 : W1p.value (w : RealBallW12 d) = 0 :=
    norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  apply W1p.ext_value
  rw [hval0, ← W1p.valueL_apply, map_zero]

/-- Weak-Laplacian identification in `W^{1,2}_0(B_d)`: if `u ∈ W^{2,2}(B_d)` and
`w ∈ W^{1,2}_0(B_d)` both have vanishing trace and satisfy `∫ (Δφ) w = ∫ φ (Δu)` for all
`φ ∈ C_c^∞(B_d)`, then `w = u` in `L²(B_d)`. -/
theorem real_w1p0_eq_of_weak_laplacian {d : ℕ}
    (u : RealBallWkp d 2) (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume (unitBallOpens d) 2)
    (w : RealBallW12 d) (hw0 : w ∈ w1p0Submodule volume (unitBallOpens d) 2)
    (hweak : ∀ φ : RealBallTest d,
      ∫ x : BallE d, testLap d φ x * W1p.value w x =
        ∫ x : BallE d, φ x * Wkp.value 0 (realBallLaplacianL d 0 u) x) :
    W1p.value w = Wkp.value 2 u := by
  let diff : W1p0 (volume : Measure (BallE d)) (unitBallOpens d) 2 :=
    ⟨w - Wkp.firstOrder 1 u, Submodule.sub_mem _ hw0 hu0⟩
  have hdiff0 : (diff : RealBallW12 d) = 0 := by
    refine real_w1p0_eq_zero_of_forall_testLap diff fun φ ↦ ?_
    have hval : W1p.value (diff : RealBallW12 d) = W1p.value w - Wkp.value 2 u := by
      change W1p.value (w - Wkp.firstOrder 1 u) = _
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, Wkp.value_firstOrder]
    rw [integral_test_eq_setIntegral]
    have hc : ∫ x in (unitBallOpens d : Set (BallE d)),
          testLap d φ x * W1p.value (diff : RealBallW12 d) x =
        ∫ x in (unitBallOpens d : Set (BallE d)),
          (testLap d φ x * W1p.value w x - testLap d φ x * Wkp.value 2 u x) := by
      refine integral_congr_ae ?_
      filter_upwards [hval ▸ Lp.coeFn_sub (W1p.value w) (Wkp.value 2 u)] with x hx
      rw [hx, Pi.sub_apply, mul_sub]
    have hint1 : IntegrableOn (fun x ↦ testLap d φ x * W1p.value w x)
        (unitBallOpens d : Set (BallE d)) volume :=
      (memLp_testFunction (mu := volume) (Omega := unitBallOpens d) 2 _).integrable_mul
        (Lp.memLp (W1p.value w))
    rw [hc, integral_sub hint1 (integrable_test_mul_wkp u (testLap d φ)).integrableOn,
      ← integral_test_eq_setIntegral, ← integral_test_eq_setIntegral, hweak φ,
      integral_realBallLaplacianL_mul_test u φ, sub_self]
  rw [sub_eq_zero.mp hdiff0, Wkp.value_firstOrder]

end RealBallCalculus

/-! ### Section 2: Uniqueness and $s = 0$ Base Case for Homogeneous Dirichlet Problem -/

section BaseAndUniqueness

/-- Real uniqueness for the homogeneous Dirichlet--Poisson problem on `B_d`. -/
theorem real_dirichlet_zero_unique {d s : ℕ} (v : RealBallWkp d (s + 2))
    (hΔ : realBallLaplacianL d s v = 0)
    (h0 : Wkp.firstOrder 1 (realWkpCastLEL d (by omega : 2 ≤ s + 2) v) ∈
      w1p0Submodule volume (unitBallOpens d) 2) :
    v = 0 := by
  let v₂ : RealBallWkp d 2 := realWkpCastLEL d (by omega : 2 ≤ s + 2) v
  have hΔ₂ : realBallLaplacianL d 0 v₂ = 0 := by
    have h := realWkpCastLEL_realBallLaplacianL (Nat.zero_le s) v
    rw [hΔ, map_zero] at h
    exact h.symm
  have hw0 : (Wkp.firstOrder 1 v₂ : RealBallW12 d) = 0 := by
    refine real_w1p0_eq_zero_of_forall_testLap ⟨Wkp.firstOrder 1 v₂, h0⟩ fun φ ↦ ?_
    have h1 := integral_realBallLaplacianL_mul_test v₂ φ
    rw [hΔ₂] at h1
    have hv0 : Wkp.value 0 (0 : RealBallWkp d 0) = 0 := by rw [← Wkp.valueL_apply, map_zero]
    have hzero : ∫ x : BallE d, φ x * Wkp.value 0 (0 : RealBallWkp d 0) x = 0 := by
      rw [integral_test_eq_setIntegral, hv0]
      have hz : (fun x : BallE d ↦ φ x * (0 : Lp ℝ 2
          (volume.restrict (unitBallOpens d : Set (BallE d)))) x)
          =ᵐ[volume.restrict (unitBallOpens d : Set (BallE d))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (unitBallOpens d : Set (BallE d)))]
          with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hz, integral_zero]
    rw [Wkp.value_firstOrder 1 v₂, ← h1, hzero]
  apply Wkp.ext (s + 2)
  have h2 : Wkp.value (s + 2) v = Wkp.value 2 v₂ := (value_realWkpCastLEL d (by omega) v).symm
  rw [h2, ← Wkp.value_firstOrder 1 v₂, hw0, ← W1p.valueL_apply, map_zero, ← Wkp.valueL_apply,
    map_zero]

/-- Base case `s = 0` for the real homogeneous Dirichlet--Poisson problem on `B_d`, obtained from
`TauCeti.PDE.DirichletW2p.exists_poisson_h2_solution`. -/
theorem exists_real_dirichlet_zero_base (d : ℕ) (F : RealBallWkp d 0) :
    ∃ v : RealBallWkp d 2,
      realBallLaplacianL d 0 v = F ∧
      Wkp.firstOrder 1 v ∈ w1p0Submodule volume (unitBallOpens d) 2 := by
  have hΩ : TauCeti.PDE.IsC11Domain (Nat.succ_pos d) (unitBallOpens d : Set (BallE d)) :=
    TauCeti.PDE.isC11Domain_ball (Nat.succ_pos d) 0 zero_lt_one
  obtain ⟨u, hu⟩ := TauCeti.PDE.DirichletW2p.exists_poisson_h2_solution
    (Nat.succ_pos d) hΩ (Wkp.value 0 F)
  refine ⟨u.1, ?_, TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.1 u.2⟩
  apply Wkp.ext 0
  apply Lp.ext
  rw [realBallLaplacianL_zero_eq]
  filter_upwards [realBallWeakLaplacianL_apply_ae d u.1, hu] with x h1 h2
  rw [h1, ← h2]
  have hid : TauCeti.PDE.DirichletW2p.matrixToCLM (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      ContinuousLinearMap.id ℝ (BallE d) := by
    ext v i
    simp [TauCeti.PDE.DirichletW2p.matrixToCLM_apply, Matrix.one_apply]
  have htr := TauCeti.PDE.DirichletW2p.traceCLM_matrixToCLM_comp
    (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (Wkp.iteratedGradient 1 u.1 x)
  rw [hid, ContinuousLinearMap.id_comp, TauCeti.traceCLM_apply] at htr
  rw [TauCeti.PDE.strongNonDivergenceOp_apply, ← htr]
  simp

private lemma coeFn_complexLpEquivComplexification_symm_local {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (z : WithLp 2 (Complexification (Lp ℝ 2 μ))) :
    ((complexLpEquivComplexification μ).symm z : α → ℂ) =ᵐ[μ]
      fun x ↦ ((z.ofLp.re : α → ℝ) x : ℂ) + Complex.I * ((z.ofLp.im : α → ℝ) x : ℂ) := by
  change ((Complex.ofRealCLM.compLp z.ofLp.re +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im : Lp ℂ 2 μ) :
        _ → ℂ) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp z.ofLp.re)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLp z.ofLp.im),
    Complex.ofRealCLM.coeFn_compLp z.ofLp.re,
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLp z.ofLp.im] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp [Complex.real_smul, mul_comm Complex.I]

private lemma complexBallRotL_re {d k : ℕ} (i j : Fin (d + 1)) (u : ComplexBallWkp d (k + 1)) :
    (complexBallRotL d k i j u).re = realBallRotL d k i j u.re := by
  rw [complexBallRotL_def, realBallRotL, sub_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ComplexBallWkp.re_sub]
  have hterm : ∀ a b : Fin (d + 1),
      (complexBallSmoothSMulL d k (contDiff_coordComplex d a)
        (complexBallPartialDerivL d k b u)).re =
      realBallSMulL d k (contDiff_coordReal d a) (realBallPDerivL d k b u.re) := fun a b ↦ by
    apply Wkp.ext k; apply Lp.ext
    let w := complexBallPartialDerivL d k b u
    let z := complexBallSmoothSMulL d k (contDiff_coordComplex d a) w
    have hmul := complexBallSmoothSMulL_value_ae d k (contDiff_coordComplex d a) w
    filter_upwards [coeFn_complexLpEquivComplexification_symm_local _ (complexBallValueL d k z),
      coeFn_complexLpEquivComplexification_symm_local _ (complexBallValueL d k w),
      hmul, value_realBallSMulL_ae (contDiff_coordReal d a) (realBallPDerivL d k b u.re)]
      with x hz hw hmul hreal
    rw [ballL2ComplexEquivLp_def] at hmul
    have hre := congrArg Complex.re (hz.symm.trans (hmul.trans (by rw [hw])))
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, complexBallValueL_re] at hre
    rw [hre, hreal]
    have hpb : w.re = realBallPDerivL d k b u.re := by
      simp [w, complexBallPartialDerivL_re, realBallPDerivL, ballEVec]
    rw [hpb]
  rw [hterm i j, hterm j i]

/-- If `v ∈ W^{2,2}(B_d)` has vanishing trace, then `L_{ij} v ∈ W^{1,2}_0(B_d)`. -/
theorem realBallRotL_mem_w1p0 {d : ℕ} (hd : 1 ≤ d) (i j : Fin (d + 1))
    (v : RealBallWkp d 2)
    (hv0 : Wkp.firstOrder 1 v ∈ w1p0Submodule volume (unitBallOpens d) 2) :
    Wkp.firstOrder 0 (realBallRotL d 1 i j v) ∈ w1p0Submodule volume (unitBallOpens d) 2 := by
  let vc : ComplexBallWkp d 2 := ComplexBallWkp.ofPair v 0
  have htr_vc : complexBallTraceL2 d hd (complexBallFirstOrderL d 1 vc) = 0 := by
    let u := complexBallFirstOrderL d 1 vc
    have hre : u.re = Wkp.firstOrder 1 v := complexBallFirstOrderL_re vc
    have him : u.im = 0 := by
      rw [complexBallFirstOrderL_im]
      change Wkp.firstOrder 1 (0 : RealBallWkp d 2) = 0
      rw [← Wkp.firstOrderL_apply, map_zero]
    let w : ComplexBallW120 d :=
      ComplexBallW120.ofPair ⟨u.re, hre.symm ▸ hv0⟩ ⟨u.im, him.symm ▸ Submodule.zero_mem _⟩
    have hmem : u ∈ LinearMap.range (complexBallW120InclL d).toLinearMap :=
      ⟨w, ComplexBallW12.ext_re_im (complexBallW120InclL_re w) (complexBallW120InclL_im w)⟩
    rwa [← ker_complexBallTraceL2 d hd, LinearMap.mem_ker] at hmem
  have htr_rot : complexBallTraceL2 d hd
      (complexBallFirstOrderL d 0 (complexBallRotL d 1 i j vc)) = 0 := by
    apply SphereHs.ext
    funext idx
    rw [complexBallTraceL2_complexBallRotL hd i j vc idx, htr_vc, SphereHs.coeff_zero,
      sphereRotCoeff_apply]
    simp
  have hmem_rot : complexBallFirstOrderL d 0 (complexBallRotL d 1 i j vc) ∈
      LinearMap.range (complexBallW120InclL d).toLinearMap := by
    rwa [← ker_complexBallTraceL2 d hd, LinearMap.mem_ker]
  obtain ⟨w0, hw0⟩ := hmem_rot
  have h1 : (w0.re : RealBallW12 d) = Wkp.firstOrder 0 (realBallRotL d 1 i j v) :=
    (complexBallW120InclL_re w0).symm.trans <|
      (congrArg ComplexBallW12.re hw0).trans <|
        (complexBallFirstOrderL_re _).trans
          (congrArg (Wkp.firstOrder 0) (complexBallRotL_re i j vc))
  exact h1 ▸ w0.re.2

end BaseAndUniqueness

/-! ### Section 3: Pointwise Smooth Test-Function Identities and Euler--Casimir Adjoint -/

section TestIdentities

theorem testDeriv_comm {d : ℕ} (i j : Fin (d + 1)) (φ : RealBallTest d) :
    testDeriv d i (testDeriv d j φ) = testDeriv d j (testDeriv d i φ) := by
  ext x
  rw [testDeriv_apply_fderiv, testDeriv_apply_fderiv]
  have hfn : ∀ k : Fin (d + 1),
      (testDeriv d k φ : BallE d → ℝ) = fun y ↦ fderiv ℝ (φ : BallE d → ℝ) y (ballEVec d k) :=
    fun k ↦ funext fun y ↦ testDeriv_apply_fderiv k φ y
  rw [hfn j, hfn i]
  have h2 : ContDiffAt ℝ 2 (φ : BallE d → ℝ) x :=
    (φ.contDiff.of_le (by simp)).contDiffAt
  have hD : DifferentiableAt ℝ (fderiv ℝ (φ : BallE d → ℝ)) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hstep : ∀ a b : Fin (d + 1),
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : BallE d → ℝ) y (ballEVec d a)) x (ballEVec d b) =
        fderiv ℝ (fderiv ℝ (φ : BallE d → ℝ)) x (ballEVec d b) (ballEVec d a) := fun a b ↦ by
    rw [fderiv_clm_apply hD (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  rw [hstep j i, hstep i j]
  exact h2.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact le_rfl)
    (ballEVec d i) (ballEVec d j)

theorem testDeriv_testLap {d : ℕ} (a : Fin (d + 1)) (φ : RealBallTest d) :
    testDeriv d a (testLap d φ) = testLap d (testDeriv d a φ) := by
  ext x
  rw [testLap_apply, testLap, FunLike.coe_sum, Finset.sum_apply, map_sum, test_finset_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [testDeriv_comm a j, testDeriv_comm a j]

theorem testLap_testRot {d : ℕ} (i j : Fin (d + 1)) (φ : RealBallTest d) :
    testLap d (testRot d i j φ) = testRot d i j (testLap d φ) := by
  ext x
  have hcomm : ∀ a b : Fin (d + 1),
      testLap d (testMul (contDiff_coordReal d a) (testDeriv d b φ)) x =
        x a * testLap d (testDeriv d b φ) x + 2 * testDeriv d a (testDeriv d b φ) x := fun a b ↦ by
    rw [testLap_apply, testLap_apply, Finset.mul_sum]
    have hterm : ∀ k : Fin (d + 1),
        testDeriv d k (testDeriv d k (testMul (contDiff_coordReal d a) (testDeriv d b φ))) x =
          x a * testDeriv d k (testDeriv d k (testDeriv d b φ)) x +
            if k = a then 2 * testDeriv d a (testDeriv d b φ) x else 0 := fun k ↦ by
      have h1 : testDeriv d k (testMul (contDiff_coordReal d a) (testDeriv d b φ)) =
          (if a = k then (1 : ℝ) else 0) • testDeriv d b φ +
            testMul (contDiff_coordReal d a) (testDeriv d k (testDeriv d b φ)) := by
        ext y
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          testDeriv_testMul_coord_apply, testMul_apply]
      rw [h1, map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, testDeriv_testMul_coord_apply]
      by_cases hka : k = a
      · subst hka; simp; ring
      · have hak : a ≠ k := Ne.symm hka
        simp [hka, hak]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdef : testRot d i j φ =
      testMul (contDiff_coordReal d i) (testDeriv d j φ) -
        testMul (contDiff_coordReal d j) (testDeriv d i φ) := rfl
  rw [hdef, map_sub, FunLike.coe_sub, Pi.sub_apply, hcomm i j, hcomm j i, testRot_apply,
    testDeriv_testLap j φ, testDeriv_testLap i φ, testDeriv_comm j i φ]
  ring

theorem testLap_testMul_product_rule {d : ℕ} {χ : BallE d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (φ : RealBallTest d) :
    testLap d (testMul hχ φ) =
      testMul hχ (testLap d φ) +
      (2 : ℝ) • ∑ j : Fin (d + 1),
        testDeriv d j (testMul (contDiff_fderiv_ballEVec hχ j) φ) -
      testMul (ψ := fun x : BallE d ↦ ∑ j : Fin (d + 1),
          fderiv ℝ (fun y ↦ fderiv ℝ χ y (ballEVec d j)) x (ballEVec d j))
        (ContDiff.sum fun j _ ↦
          contDiff_fderiv_ballEVec (contDiff_fderiv_ballEVec hχ j) j) φ := by
  ext x
  have hd : ∀ j : Fin (d + 1),
      testDeriv d j (testMul hχ φ) =
        testMul (contDiff_fderiv_ballEVec hχ j) φ + testMul hχ (testDeriv d j φ) := fun j ↦ by
    ext y
    simp only [FunLike.coe_add, Pi.add_apply, testDeriv_testMul_apply, testMul_apply]
  have hd2 : ∀ j : Fin (d + 1),
      testDeriv d j (testDeriv d j (testMul hχ φ)) x =
        χ x * testDeriv d j (testDeriv d j φ) x +
        2 * testDeriv d j (testMul (contDiff_fderiv_ballEVec hχ j) φ) x -
        fderiv ℝ (fun y ↦ fderiv ℝ χ y (ballEVec d j)) x (ballEVec d j) * φ x := fun j ↦ by
    rw [hd j, map_add, FunLike.coe_add, Pi.add_apply,
      testDeriv_testMul_apply (contDiff_fderiv_ballEVec hχ j), testDeriv_testMul_apply hχ]
    ring
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, testLap_apply, testMul_apply, test_finset_sum_apply,
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [hd2, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma integral_testDeriv_mul_test {d : ℕ} (j : Fin (d + 1)) (u v : RealBallTest d) :
    ∫ x : BallE d, u x * testDeriv d j v x = -∫ x : BallE d, testDeriv d j u x * v x := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := ballEVec d j)
    ((((u.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).mul
        v.contDiff.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_left)
    ((u.contDiff.continuous.mul ((v.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right)
    ((u.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
        u.hasCompactSupport.mul_right)
    (fun x _ ↦ u.contDiff.differentiable (by simp) x)
    (fun x _ ↦ v.contDiff.differentiable (by simp) x)
  simpa only [testDeriv_apply_fderiv] using h

private lemma integrable_test_mul_test {d : ℕ} (u v : RealBallTest d) :
    Integrable (fun x : BallE d ↦ u x * v x) volume :=
  (u.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
    u.hasCompactSupport.mul_right

private lemma integral_testLap_mul_test {d : ℕ} (u v : RealBallTest d) :
    ∫ x : BallE d, testLap d u x * v x = ∫ x : BallE d, u x * testLap d v x := by
  have h1 : ∀ w : RealBallTest d,
      (fun x : BallE d ↦ testLap d w x * v x) =
        fun x ↦ ∑ j : Fin (d + 1), testDeriv d j (testDeriv d j w) x * v x := fun w ↦ by
    funext x; rw [testLap_apply, Finset.sum_mul]
  rw [h1 u, integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test _ v]
  have hstep : ∀ j : Fin (d + 1),
      ∫ x : BallE d, testDeriv d j (testDeriv d j u) x * v x =
        ∫ x : BallE d, u x * testDeriv d j (testDeriv d j v) x := fun j ↦ by
    have a := integral_testDeriv_mul_test j (testDeriv d j u) v
    have b := integral_testDeriv_mul_test j u (testDeriv d j v)
    linarith
  simp_rw [hstep, ← integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test u _]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [testLap_apply, Finset.mul_sum]

private lemma integral_testRot_mul_test {d : ℕ} (i j : Fin (d + 1)) (u v : RealBallTest d) :
    ∫ x : BallE d, testRot d i j u x * v x = -∫ x : BallE d, u x * testRot d i j v x := by
  have hterm : ∀ a b : Fin (d + 1),
      ∫ x : BallE d, (x a * testDeriv d b u x) * v x =
        -∫ x : BallE d, u x * testDeriv d b (testMul (contDiff_coordReal d a) v) x := fun a b ↦ by
    have h := integral_testDeriv_mul_test b u (testMul (contDiff_coordReal d a) v)
    have hl : ∫ x : BallE d, (x a * testDeriv d b u x) * v x =
        ∫ x : BallE d, testDeriv d b u x * (testMul (contDiff_coordReal d a) v) x := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [testMul_apply]; ring
    linarith
  have hsplit : ∫ x : BallE d, testRot d i j u x * v x =
      (∫ x : BallE d, (x i * testDeriv d j u x) * v x) -
        (∫ x : BallE d, (x j * testDeriv d i u x) * v x) := by
    have hint1 : Integrable (fun x : BallE d ↦ (x i * testDeriv d j u x) * v x) volume := by
      convert integrable_test_mul_test (testMul (contDiff_coordReal d i) (testDeriv d j u)) v
        using 1
      funext x; rw [testMul_apply]
    have hint2 : Integrable (fun x : BallE d ↦ (x j * testDeriv d i u x) * v x) volume := by
      convert integrable_test_mul_test (testMul (contDiff_coordReal d j) (testDeriv d i u)) v
        using 1
      funext x; rw [testMul_apply]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [testRot_apply]; ring
  rw [hsplit, hterm i j, hterm j i]
  have hcomb := integral_sub
    (integrable_test_mul_test u (testDeriv d j (testMul (contDiff_coordReal d i) v)))
    (integrable_test_mul_test u (testDeriv d i (testMul (contDiff_coordReal d j) v)))
  have h2 : (-∫ x : BallE d, u x * testDeriv d j (testMul (contDiff_coordReal d i) v) x) -
      (-∫ x : BallE d, u x * testDeriv d i (testMul (contDiff_coordReal d j) v) x) =
      -∫ x : BallE d, (u x * testDeriv d j (testMul (contDiff_coordReal d i) v) x -
        u x * testDeriv d i (testMul (contDiff_coordReal d j) v) x) := by
    rw [hcomb]; ring
  rw [h2]; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [testDeriv_testMul_coord_apply, testDeriv_testMul_coord_apply, testRot_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]; ring

private lemma integral_testRadAdj_mul_test {d : ℕ} (u v : RealBallTest d) :
    ∫ x : BallE d, testRadAdj d u x * v x = ∫ x : BallE d, u x * testRad d v x := by
  have h1 : (fun x : BallE d ↦ testRadAdj d u x * v x) =
      fun x ↦ -(∑ k : Fin (d + 1), testDeriv d k (testMul (contDiff_coordReal d k) u) x * v x) := by
    funext x; rw [testRadAdj_apply, neg_mul, Finset.sum_mul]
  rw [h1, integral_neg, integral_finsetSum Finset.univ fun k _ ↦ integrable_test_mul_test _ v,
    ← Finset.sum_neg_distrib]
  have hstep : ∀ k : Fin (d + 1),
      -∫ x : BallE d, testDeriv d k (testMul (contDiff_coordReal d k) u) x * v x =
        ∫ x : BallE d, u x * (testMul (contDiff_coordReal d k) (testDeriv d k v) x) := fun k ↦ by
    have h := integral_testDeriv_mul_test k (testMul (contDiff_coordReal d k) u) v
    have hr : ∫ x : BallE d, testMul (contDiff_coordReal d k) u x * testDeriv d k v x =
        ∫ x : BallE d, u x * (testMul (contDiff_coordReal d k) (testDeriv d k v) x) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
      rw [testMul_apply, testMul_apply]; ring
    linarith
  simp_rw [hstep]
  rw [← integral_finsetSum Finset.univ fun k _ ↦
    integrable_test_mul_test u (testMul (contDiff_coordReal d k) (testDeriv d k v))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [testRad_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [testMul_apply]

private lemma test_eq_zero_of_forall_integral_mul_eq_zero {d : ℕ} (Q : RealBallTest d)
    (hQ : ∀ u : RealBallTest d, ∫ x : BallE d, Q x * u x = 0) : Q = 0 := by
  have hsq : ∫ x : BallE d, Q x * Q x = 0 := hQ Q
  have hcont : Continuous (fun x : BallE d ↦ Q x * Q x) :=
    Q.contDiff.continuous.mul Q.contDiff.continuous
  have hnn : ∀ x : BallE d, 0 ≤ Q x * Q x := fun x ↦ mul_self_nonneg (Q x)
  have hae := (integral_eq_zero_iff_of_nonneg hnn (integrable_test_mul_test Q Q)).mp hsq
  have heq : (fun x : BallE d ↦ Q x * Q x) = fun _ ↦ 0 :=
    Measure.eq_of_ae_eq hae hcont continuous_const
  ext x
  exact mul_self_eq_zero.mp (congrFun heq x)

private lemma test_euler_casimir_forward {d : ℕ} (b : Fin (d + 1)) (u : RealBallTest d)
    (x : BallE d) :
    ‖x‖ ^ 2 * testDeriv d b (testRad d u) x =
      x b * (‖x‖ ^ 2 * testLap d u x -
        (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), testRot d i j (testRot d i j u) x -
        ((d : ℝ) - 1) * testRad d u x) +
      ∑ j : Fin (d + 1), x j * testRad d (testRot d j b u) x := by
  let U1 : Fin (d + 1) → ℝ := fun k ↦ testDeriv d k u x
  let U2 : Fin (d + 1) → Fin (d + 1) → ℝ := fun j k ↦ testDeriv d j (testDeriv d k u) x
  have hU2_symm : ∀ j k : Fin (d + 1), U2 j k = U2 k j := fun j k ↦
    congrArg (fun f : RealBallTest d ↦ f x) (testDeriv_comm j k u)
  have hnorm : ‖x‖ ^ 2 = ∑ k : Fin (d + 1), (x k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hRad : testRad d u x = ∑ k : Fin (d + 1), x k * U1 k := testRad_apply u x
  have hLap : testLap d u x = ∑ k : Fin (d + 1), U2 k k := testLap_apply u x
  have hdRad : testDeriv d b (testRad d u) x = U1 b + ∑ k : Fin (d + 1), x k * U2 b k := by
    simp only [testRad, FunLike.coe_sum, Finset.sum_apply, map_sum, test_finset_sum_apply,
      ContinuousLinearMap.comp_apply]
    have hstep : ∀ k : Fin (d + 1),
        testDeriv d b (testMul (contDiff_coordReal d k) (testDeriv d k u)) x =
          (if k = b then (1 : ℝ) else 0) * U1 k + x k * U2 b k := fun k ↦ by
      rw [testDeriv_testMul_coord_apply]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hRot2 : ∀ i j : Fin (d + 1),
      testRot d i j (testRot d i j u) x =
        x i * ((if i = j then (1 : ℝ) else 0) * U1 j + x i * U2 j j - U1 i - x j * U2 j i) -
        x j * (U1 j + x i * U2 i j - (if j = i then (1 : ℝ) else 0) * U1 i - x j * U2 i i) := by
    intro i j
    rw [testRot_apply]
    have hdef : testRot d i j u =
        testMul (contDiff_coordReal d i) (testDeriv d j u) -
          testMul (contDiff_coordReal d j) (testDeriv d i u) := rfl
    rw [hdef, map_sub, map_sub, FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply,
      testDeriv_testMul_coord_apply, testDeriv_testMul_coord_apply,
      testDeriv_testMul_coord_apply, testDeriv_testMul_coord_apply]
    simp only [↓reduceIte, one_mul, U1, U2]
    ring
  have hCasimir : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), testRot d i j (testRot d i j u) x =
      2 * (‖x‖ ^ 2 * testLap d u x -
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * x j * U2 i j -
        (d : ℝ) * testRad d u x) := by
    have hterm : ∀ i j : Fin (d + 1),
        testRot d i j (testRot d i j u) x =
          ((x i) ^ 2 * U2 j j + (x j) ^ 2 * U2 i i) -
          2 * (x i * x j * U2 i j) -
          (x i * U1 i + x j * U1 j) +
          (if i = j then x i * U1 j + x j * U1 i else 0) := fun i j ↦ by
      rw [hRot2 i j, hU2_symm j i]
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, zero_mul, zero_add, sub_zero]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), ((x i) ^ 2 * U2 j j + (x j) ^ 2 * U2 i i) =
        2 * (‖x‖ ^ 2 * testLap d u x) := by
      simp_rw [Finset.sum_add_distrib]
      have hA1 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (x i) ^ 2 * U2 j j =
          ‖x‖ ^ 2 * testLap d u x := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hnorm, hLap]
      have hA2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (x j) ^ 2 * U2 i i =
          ‖x‖ ^ 2 * testLap d u x := by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hnorm, hLap]
      rw [hA1, hA2]; ring
    have hB : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (2 * (x i * x j * U2 i j)) =
        2 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * x j * U2 i j := by
      simp_rw [← Finset.mul_sum]
    have hC : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (x i * U1 i + x j * U1 j) =
        2 * ((d + 1 : ℝ) * testRad d u x) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hRad]
      push_cast; ring
    have hD : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (if i = j then x i * U1 j + x j * U1 i else 0) = 2 * testRad d u x := by
      have hinner : ∀ i : Fin (d + 1),
          ∑ j : Fin (d + 1), (if i = j then x i * U1 j + x j * U1 i else 0) = 2 * (x i * U1 i) :=
        fun i ↦ by
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hinner, ← Finset.mul_sum, hRad]
    rw [hA, hB, hC, hD]; ring
  have hRadRot : ∀ j : Fin (d + 1),
      testRad d (testRot d j b u) x =
        x j * (U1 b + ∑ k : Fin (d + 1), x k * U2 b k) -
        x b * (U1 j + ∑ k : Fin (d + 1), x k * U2 j k) := fun j ↦ by
    rw [testRad_apply]
    have hdef : testRot d j b u =
        testMul (contDiff_coordReal d j) (testDeriv d b u) -
          testMul (contDiff_coordReal d b) (testDeriv d j u) := rfl
    have hstep : ∀ k : Fin (d + 1),
        x k * testDeriv d k (testRot d j b u) x =
          ((if j = k then (1 : ℝ) else 0) * (x k * U1 b) -
          (if b = k then (1 : ℝ) else 0) * (x k * U1 j)) +
          (x j * (x k * U2 b k) - x b * (x k * U2 j k)) := fun k ↦ by
      rw [hdef, map_sub, FunLike.coe_sub, Pi.sub_apply, testDeriv_testMul_coord_apply,
        testDeriv_testMul_coord_apply]
      have h1 : testDeriv d k (testDeriv d b u) x = U2 b k := hU2_symm k b
      have h2 : testDeriv d k (testDeriv d j u) x = U2 j k := hU2_symm k j
      rw [h1, h2]
      change x k * ((if j = k then (1 : ℝ) else 0) * U1 b + x j * U2 b k -
        ((if b = k then (1 : ℝ) else 0) * U1 j + x b * U2 j k)) = _
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hJ : ∑ k : Fin (d + 1), (if j = k then (1 : ℝ) else 0) * (x k * U1 b) = x j * U1 b := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hB : ∑ k : Fin (d + 1), (if b = k then (1 : ℝ) else 0) * (x k * U1 j) = x b * U1 j := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hJ, hB]; ring
  have hsumRadRot : ∑ j : Fin (d + 1), x j * testRad d (testRot d j b u) x =
      ‖x‖ ^ 2 * (U1 b + ∑ k : Fin (d + 1), x k * U2 b k) -
      x b * (testRad d u x + ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), x j * x k * U2 j k) := by
    have hstep : ∀ j : Fin (d + 1),
        x j * testRad d (testRot d j b u) x =
          (x j) ^ 2 * (U1 b + ∑ k : Fin (d + 1), x k * U2 b k) -
          x b * (x j * U1 j + ∑ k : Fin (d + 1), x j * x k * U2 j k) := fun j ↦ by
      rw [hRadRot j]
      have hmul : x j * (x b * (U1 j + ∑ k : Fin (d + 1), x k * U2 j k)) =
          x b * (x j * U1 j + ∑ k : Fin (d + 1), x j * x k * U2 j k) := by
        rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [hmul]
    simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    rw [hnorm, hRad]
  rw [hdRad, hCasimir, hsumRadRot]; ring

/-- Formal `L²` adjoint of the Euler--Casimir identity on `RealBallTest d`. -/
theorem test_euler_casimir_adjoint {d : ℕ} (b : Fin (d + 1)) (ψ : RealBallTest d) :
    let ψ_b := testMul (contDiff_coordReal d b) ψ
    let ψ_j := fun j ↦ testMul (contDiff_coordReal d j) ψ
    testRadAdj d (testDeriv d b (testMul (contDiff_normSqReal d) ψ)) +
      (testLap d (testMul (contDiff_normSqReal d) ψ_b) -
        (1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          testRot d i j (testRot d i j ψ_b) -
        ((d : ℝ) - 1) • testRadAdj d ψ_b -
        ∑ j : Fin (d + 1), testRot d j b (testRadAdj d (ψ_j j))) = 0 := by
  intro ψ_b ψ_j
  refine test_eq_zero_of_forall_integral_mul_eq_zero _ fun u ↦ ?_
  have hL : ∫ x : BallE d,
      testRadAdj d (testDeriv d b (testMul (contDiff_normSqReal d) ψ)) x * u x =
      -∫ x : BallE d, ψ x * (‖x‖ ^ 2 * testDeriv d b (testRad d u) x) := by
    rw [integral_testRadAdj_mul_test]
    have hsw := integral_testDeriv_mul_test b (testMul (contDiff_normSqReal d) ψ) (testRad d u)
    have hl : ∫ x : BallE d, testDeriv d b (testMul (contDiff_normSqReal d) ψ) x * testRad d u x =
        -∫ x : BallE d, testMul (contDiff_normSqReal d) ψ x * testDeriv d b (testRad d u) x := by
      linarith
    rw [hl]; congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [testMul_apply]; ring
  have hR1 : ∫ x : BallE d, testLap d (testMul (contDiff_normSqReal d) ψ_b) x * u x =
      ∫ x : BallE d, ψ x * (x b * (‖x‖ ^ 2 * testLap d u x)) := by
    rw [integral_testLap_mul_test]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp [ψ_b, testMul_apply]; ring
  have hR2 : ∫ x : BallE d,
      ((1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        testRot d i j (testRot d i j ψ_b)) x * u x =
      ∫ x : BallE d, ψ x * (x b * ((1 / 2 : ℝ) *
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), testRot d i j (testRot d i j u) x)) := by
    have hlin : ∫ x : BallE d,
        ((1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          testRot d i j (testRot d i j ψ_b)) x * u x =
        (1 / 2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          ∫ x : BallE d, testRot d i j (testRot d i j ψ_b) x * u x := by
      simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
        test_finset_sum_apply, Finset.sum_mul]
      congr 1
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test _ u]
      refine Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test _ u
    have hrot : ∀ i j : Fin (d + 1),
        ∫ x : BallE d, testRot d i j (testRot d i j ψ_b) x * u x =
          ∫ x : BallE d, ψ_b x * testRot d i j (testRot d i j u) x := fun i j ↦ by
      rw [integral_testRot_mul_test, integral_testRot_mul_test, neg_neg]
    rw [hlin]; simp_rw [hrot]
    have hsum_int : ∀ i : Fin (d + 1),
        ∑ j : Fin (d + 1), ∫ x : BallE d, ψ_b x * testRot d i j (testRot d i j u) x =
          ∫ x : BallE d, ∑ j : Fin (d + 1), ψ_b x * testRot d i j (testRot d i j u) x := fun i ↦
      (integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test ψ_b _).symm
    simp_rw [hsum_int]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test ψ_b _,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp only [ψ_b, testMul_apply, ← Finset.mul_sum]; ring
  have hR3 : ∫ x : BallE d, (((d : ℝ) - 1) • testRadAdj d ψ_b) x * u x =
      ∫ x : BallE d, ψ x * (x b * (((d : ℝ) - 1) * testRad d u x)) := by
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [integral_testRadAdj_mul_test, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp [ψ_b, testMul_apply]; ring
  have hR4 : ∫ x : BallE d,
      (∑ j : Fin (d + 1), testRot d j b (testRadAdj d (ψ_j j))) x * u x =
      -∫ x : BallE d, ψ x * ∑ j : Fin (d + 1), x j * testRad d (testRot d j b u) x := by
    simp_rw [test_finset_sum_apply, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test _ u]
    have hstep : ∀ j : Fin (d + 1),
        ∫ x : BallE d, testRot d j b (testRadAdj d (ψ_j j)) x * u x =
          -∫ x : BallE d, ψ_j j x * testRad d (testRot d j b u) x := fun j ↦ by
      rw [integral_testRot_mul_test, integral_testRadAdj_mul_test]
    simp_rw [hstep, Finset.sum_neg_distrib,
      ← integral_finsetSum Finset.univ fun j _ ↦ integrable_test_mul_test (ψ_j j) _]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; simp only [ψ_j, testMul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let T0 := testRadAdj d (testDeriv d b (testMul (contDiff_normSqReal d) ψ))
  let T1 := testLap d (testMul (contDiff_normSqReal d) ψ_b)
  let T2 := (1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), testRot d i j (testRot d i j ψ_b)
  let T3 := ((d : ℝ) - 1) • testRadAdj d ψ_b
  let T4 := ∑ j : Fin (d + 1), testRot d j b (testRadAdj d (ψ_j j))
  change ∫ x : BallE d, (T0 + (T1 - T2 - T3 - T4)) x * u x = 0
  have hadd : ∀ A B : RealBallTest d,
      ∫ x : BallE d, (A + B) x * u x = (∫ x : BallE d, A x * u x) + (∫ x : BallE d, B x * u x) := by
    intro A B
    rw [← integral_add (integrable_test_mul_test A u) (integrable_test_mul_test B u)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [add_mul]
  have hsub : ∀ A B : RealBallTest d,
      ∫ x : BallE d, (A - B) x * u x = (∫ x : BallE d, A x * u x) - (∫ x : BallE d, B x * u x) := by
    intro A B
    rw [← integral_sub (integrable_test_mul_test A u) (integrable_test_mul_test B u)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); simp [sub_mul]
  rw [hadd, hsub, hsub, hsub, hL, hR1, hR2, hR3, hR4]
  let fL : BallE d → ℝ := fun x ↦ ψ x * (‖x‖ ^ 2 * testDeriv d b (testRad d u) x)
  let f1 : BallE d → ℝ := fun x ↦ ψ x * (x b * (‖x‖ ^ 2 * testLap d u x))
  let f2 : BallE d → ℝ := fun x ↦ ψ x * (x b * ((1 / 2 : ℝ) *
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), testRot d i j (testRot d i j u) x))
  let f3 : BallE d → ℝ := fun x ↦ ψ x * (x b * (((d : ℝ) - 1) * testRad d u x))
  let f4 : BallE d → ℝ := fun x ↦ ψ x * ∑ j : Fin (d + 1), x j * testRad d (testRot d j b u) x
  have hintL : Integrable fL volume := by
    convert integrable_test_mul_test (testMul (contDiff_normSqReal d) ψ)
      (testDeriv d b (testRad d u)) using 1
    funext x; rw [testMul_apply]; ring
  have hintR1 : Integrable f1 volume := by
    convert integrable_test_mul_test (testMul (contDiff_normSqReal d) ψ_b) (testLap d u) using 1
    funext x; simp [ψ_b, testMul_apply]; ring
  have hintR2 : Integrable f2 volume := by
    convert integrable_test_mul_test ψ_b ((1 / 2 : ℝ) • ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      testRot d i j (testRot d i j u)) using 1
    funext x
    simp only [ψ_b, testMul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      test_finset_sum_apply]
    ring
  have hintR3 : Integrable f3 volume := by
    convert integrable_test_mul_test ψ_b (((d : ℝ) - 1) • testRad d u) using 1
    funext x; simp [ψ_b, testMul_apply]; ring
  have hintR4 : Integrable f4 volume := by
    convert integrable_finsetSum Finset.univ (fun j _ ↦
      integrable_test_mul_test (ψ_j j) (testRad d (testRot d j b u))) using 1
    funext x; simp only [f4, ψ_j, testMul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcomb : (-∫ x, fL x) + (((∫ x, f1 x) - (∫ x, f2 x) - (∫ x, f3 x)) - (-∫ x, f4 x)) =
      ∫ x, (-fL x + (f1 x - f2 x - f3 x + f4 x)) := by
    have ha1 : (∫ x, f1 x) - (∫ x, f2 x) = ∫ x, (f1 - f2) x := (integral_sub hintR1 hintR2).symm
    have ha2 : (∫ x, (f1 - f2) x) - (∫ x, f3 x) = ∫ x, ((f1 - f2) - f3) x :=
      (integral_sub (hintR1.sub hintR2) hintR3).symm
    have ha3 : (∫ x, ((f1 - f2) - f3) x) + (∫ x, f4 x) = ∫ x, (((f1 - f2) - f3) + f4) x :=
      (integral_add ((hintR1.sub hintR2).sub hintR3) hintR4).symm
    have ha4 : (∫ x, (-fL) x) + (∫ x, (((f1 - f2) - f3) + f4) x) =
        ∫ x, ((-fL) + (((f1 - f2) - f3) + f4)) x :=
      (integral_add hintL.neg (((hintR1.sub hintR2).sub hintR3).add hintR4)).symm
    have hneg : -(∫ x, fL x) = ∫ x, (-fL) x := (integral_neg fL).symm
    rw [sub_neg_eq_add, hneg, ha1, ha2, ha3, ha4]
    rfl
  change (-∫ x, fL x) + (((∫ x, f1 x) - (∫ x, f2 x) - (∫ x, f3 x)) - (-∫ x, f4 x)) = 0
  rw [hcomb]
  have hzero : (fun x : BallE d ↦ -fL x + (f1 x - f2 x - f3 x + f4 x)) = fun _ ↦ 0 := by
    funext x
    have hf := congrArg (fun t ↦ ψ x * t) (test_euler_casimir_forward b u x)
    dsimp only [fL, f1, f2, f3, f4]
    linarith [hf]
  rw [hzero, integral_zero]

end TestIdentities

/-! ### Section 4: Smooth Cutoffs on the Unit Ball -/

section BallCutoffs

/-- Smooth interior cutoff equal to `1` for `‖x‖² ≤ 1/2` and vanishing for `‖x‖² ≥ 3/4`. -/
def innerCutoff (d : ℕ) (x : BallE d) : ℝ :=
  Real.smoothTransition (4 * (3 / 4 - ‖x‖ ^ 2))

theorem contDiff_innerCutoff (d : ℕ) : ContDiff ℝ ∞ (innerCutoff d) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_normSqReal d)))

theorem innerCutoff_eq_zero {d : ℕ} {x : BallE d} (hx : 3 / 4 ≤ ‖x‖ ^ 2) :
    innerCutoff d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem innerCutoff_eq_one {d : ℕ} {x : BallE d} (hx : ‖x‖ ^ 2 ≤ 1 / 2) :
    innerCutoff d x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Complementary outer cutoff `1 - innerCutoff d`. -/
def outerCutoff (d : ℕ) (x : BallE d) : ℝ :=
  1 - innerCutoff d x

theorem outerCutoff_apply (d : ℕ) (x : BallE d) :
    outerCutoff d x = 1 - innerCutoff d x := by rfl

theorem contDiff_outerCutoff (d : ℕ) : ContDiff ℝ ∞ (outerCutoff d) :=
  contDiff_const.sub (contDiff_innerCutoff d)

/-- Smooth radial collar cutoff vanishing for `‖x‖² ≤ 1/4` and equal to `1` for `‖x‖² ≥ 3/8`. -/
def collarCutoff (d : ℕ) (x : BallE d) : ℝ :=
  Real.smoothTransition (8 * (‖x‖ ^ 2 - 1 / 4))

theorem contDiff_collarCutoff (d : ℕ) : ContDiff ℝ ∞ (collarCutoff d) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.mul ((contDiff_normSqReal d).sub contDiff_const))

theorem collarCutoff_eq_zero {d : ℕ} {x : BallE d} (hx : ‖x‖ ^ 2 ≤ 1 / 4) :
    collarCutoff d x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem collarCutoff_eq_one {d : ℕ} {x : BallE d} (hx : 3 / 8 ≤ ‖x‖ ^ 2) :
    collarCutoff d x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma contDiff_div_normSq_of_eq_zero_near_zero {d : ℕ} {f : BallE d → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) (hf0 : ∀ x, ‖x‖ ^ 2 ≤ r → f x = 0) :
    ContDiff ℝ ∞ (fun x : BallE d ↦ f x / ‖x‖ ^ 2) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ ^ 2 < r
  · have hev : (fun y : BallE d ↦ f y / ‖y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : BallE d | ‖y‖ ^ 2 < r} :=
        isOpen_lt (contDiff_normSqReal d).continuous continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [hf0 y (le_of_lt hy)]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · exact hf.contDiffAt.div (contDiff_normSqReal d).contDiffAt (by linarith)

/-- Smooth quotient `collarCutoff d x / ‖x‖²` on `BallE d`. -/
def collarInvNormSq (d : ℕ) (x : BallE d) : ℝ :=
  collarCutoff d x / ‖x‖ ^ 2

theorem contDiff_collarInvNormSq (d : ℕ) : ContDiff ℝ ∞ (collarInvNormSq d) :=
  contDiff_div_normSq_of_eq_zero_near_zero (contDiff_collarCutoff d) (by norm_num : (0 : ℝ) < 1 / 4)
    (fun _ hx ↦ collarCutoff_eq_zero hx)

@[simp]
theorem collarInvNormSq_mul_normSq (d : ℕ) (x : BallE d) :
    collarInvNormSq d x * ‖x‖ ^ 2 = collarCutoff d x := by
  by_cases hx : ‖x‖ ^ 2 = 0
  · rw [hx, mul_zero]; exact (collarCutoff_eq_zero (x := x) (by linarith)).symm
  · exact div_mul_cancel₀ _ hx

/-- Smooth quotient `outerCutoff d x / ‖x‖²` on `BallE d`. -/
def outerInvNormSq (d : ℕ) (x : BallE d) : ℝ :=
  outerCutoff d x / ‖x‖ ^ 2

theorem contDiff_outerInvNormSq (d : ℕ) : ContDiff ℝ ∞ (outerInvNormSq d) :=
  contDiff_div_normSq_of_eq_zero_near_zero (contDiff_outerCutoff d) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ hx ↦ by simp [outerCutoff, innerCutoff_eq_one hx])

@[simp]
theorem outerInvNormSq_mul_normSq (d : ℕ) (x : BallE d) :
    outerInvNormSq d x * ‖x‖ ^ 2 = outerCutoff d x := by
  by_cases hx : ‖x‖ ^ 2 = 0
  · rw [hx, mul_zero]; simp [outerCutoff, innerCutoff_eq_one (x := x) (by linarith)]
  · exact div_mul_cancel₀ _ hx

@[simp]
theorem outerInvNormSq_mul_collarCutoff (d : ℕ) (x : BallE d) :
    outerInvNormSq d x * collarCutoff d x = outerInvNormSq d x := by
  by_cases hx : ‖x‖ ^ 2 ≤ 1 / 2
  · simp [outerInvNormSq, outerCutoff, innerCutoff_eq_one hx]
  · rw [collarCutoff_eq_one (x := x) (by linarith), mul_one]

/-- Multiplying any `W^{1,2}(B_d)` element by `innerCutoff d` lands in `W^{1,2}_0(B_d)`. -/
theorem innerCutoff_smul_mem_w1p0 {d : ℕ} (w : RealBallWkp d 1) :
    Wkp.firstOrder 0 (realBallSMulL d 1 (contDiff_innerCutoff d) w) ∈
      w1p0Submodule volume (unitBallOpens d) 2 := by
  let r : ℝ := Real.sqrt (3 / 4)
  have hr_lt : r < 1 := by rw [Real.sqrt_lt' zero_lt_one]; norm_num
  refine W1p.mem_w1p0Submodule_of_isCompact (K := closedBall (0 : BallE d) r)
    (by norm_num) (isCompact_closedBall 0 r) (closedBall_subset_ball hr_lt) ?_
  filter_upwards [value_realBallSMulL_ae (contDiff_innerCutoff d) w] with x hx hxK
  rw [Wkp.value_firstOrder 0 _, hx]
  have hr_lt_x : r < ‖x‖ := by
    by_contra hle; push Not at hle
    exact hxK (mem_closedBall_zero_iff.mpr hle)
  have hxsq : (3 / 4 : ℝ) ≤ ‖x‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (3 / 4 : ℝ)]) hr_lt_x.le
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  rw [innerCutoff_eq_zero hxsq, zero_mul]

end BallCutoffs

end PaperLib.SphereSobolev

end

end
