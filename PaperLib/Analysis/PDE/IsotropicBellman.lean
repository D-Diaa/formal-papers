module

public import PaperLib.Analysis.PDE.FullyNonlinear.ConvexOperator
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.EllipticLiouville
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

/-!
# Isotropic Bellman Trace Operators, Quadratic Viscosity Reduction, and Viscosity Harmonicity

This module develops the local elliptic viscosity and harmonic-regularity engine underlying
improvement-of-flatness arguments for fully nonlinear equations:

1. **Isotropic two-slope Bellman trace operators** (`EllipticRegularity.isotropicBellmanOp`):
   `F_{c₊, c₋}(M) = c₊ max(tr M, 0) - c₋ max(-tr M, 0)`, representing autonomous two-slope
   Isaacs–Bellman operators built from multiples of the Laplacian. Whenever
   `0 < λ ≤ c₊, c₋ ≤ Λ`, `isotropicBellmanOp c₊ c₋` is `(λ, Λ)`-uniformly elliptic, and its
   zero/sign level sets coincide with those of the matrix trace, making viscosity
   subsolutions, supersolutions, and solutions of `-F_{c₊, c₋}(D² u) = 0` equivalent to those of
   `-tr(D² u) = 0`.
2. **Strict quadratic polynomial test-function characterization**
   (`isEllipticViscositySupersolutionOn_neg_iff_strict_quadratic`,
   `isEllipticViscositySubsolutionOn_neg_iff_strict_quadratic`): on any open Euclidean domain `Ω`
   and for any operator `F` continuous on symmetric matrices, viscosity supersolutions and
   subsolutions of `-F(D² u) = 0` are characterized by strict second-order quadratic polynomial
   touching `φ(x) ± ε ‖x - x₀‖²` on closed balls inside `Ω`.
3. **Viscosity-to-classical harmonicity and quantitative interior Taylor bounds**
   (`harmonicOnNhd_of_isEllipticViscositySolutionOn_trace`,
   `exists_interior_taylor_bound_of_viscosity_bellman`): continuous viscosity solutions of
   `-tr(D² u) = 0` (hence of `-F_{c₊, c₋}(D² u) = 0` for `c₊, c₋ > 0`) on open subsets of
   `ℝ^N` (`N ≥ 1`) coincide locally with Poisson harmonic extensions on balls, hence are classically
   harmonic, real analytic, and `C^∞`, and satisfy uniform dimensional `C^{1, 1}` and first-order
   Taylor remainder estimates on interior concentric balls.

## Main declarations

* `EllipticRegularity.isotropicBellmanOp` (`_def`, `_zero`, `_of_trace_nonneg`, `_of_trace_nonpos`,
  `_neg`, `_smul_of_nonneg`, `_eq_zero_iff`, `_nonneg_iff`, `_nonpos_iff`),
  `EllipticRegularity.continuous_isotropicBellmanOp`,
  `EllipticRegularity.isUniformlyElliptic_isotropicBellmanOp`.
* `EllipticRegularity.isEllipticViscositySubsolutionOn_neg_isotropicBellmanOp_iff`,
  `EllipticRegularity.isEllipticViscositySupersolutionOn_neg_isotropicBellmanOp_iff`,
  `EllipticRegularity.isEllipticViscositySolutionOn_neg_isotropicBellmanOp_iff`.
* `EllipticRegularity.isEllipticViscositySupersolutionOn_neg_iff_strict_quadratic`,
  `EllipticRegularity.isEllipticViscositySubsolutionOn_neg_iff_strict_quadratic`,
  `EllipticRegularity.isEllipticViscositySupersolutionOn_neg_of_strict_quadratic`,
  `EllipticRegularity.isEllipticViscositySubsolutionOn_neg_of_strict_quadratic`.
* `EllipticRegularity.trace_ellipticHessianMatrix_eq_laplacian`,
  `EllipticRegularity.trace_ellipticHessianMatrix_eq_zero_of_harmonicOnNhd`,
  `EllipticRegularity.ellipticHessianMatrix_norm_sub_sq`,
  `EllipticRegularity.trace_ellipticHessianMatrix_norm_sub_sq`,
  `EllipticRegularity.harmonicOnNhd_of_isEllipticViscositySolutionOn_trace`,
  `EllipticRegularity.exists_interior_taylor_bound_of_viscosity_bellman`.
* `EllipticRegularity.fin1_coord_isEllipticViscositySolutionOn_isotropicBellmanOp`,
  `EllipticRegularity.fin1_norm_sq_not_isEllipticViscositySupersolutionOn_isotropicBellmanOp`.
-/

public section

noncomputable section

namespace EllipticRegularity

open Filter InnerProductSpace Laplacian Matrix Metric Set PaperLib.FullyNonlinearElliptic
  TauCeti.PDE
open scoped ContDiff Gradient MatrixOrder RealInnerProductSpace Topology

/-! ### Section 1: Isotropic two-slope Bellman trace operator -/

section IsotropicBellmanBasic

variable {ι : Type*} [Fintype ι]

/-- Isotropic two-slope Bellman trace operator
`F_{c₊, c₋}(M) := c₊ max(tr M, 0) - c₋ max(-tr M, 0)` on `ι × ι` real matrices. -/
def isotropicBellmanOp (cPos cNeg : ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  cPos * max M.trace 0 - cNeg * max (-M.trace) 0

/-- Definitional unfolding of `EllipticRegularity.isotropicBellmanOp`. -/
theorem isotropicBellmanOp_def (cPos cNeg : ℝ) (M : Matrix ι ι ℝ) :
    isotropicBellmanOp cPos cNeg M = cPos * max M.trace 0 - cNeg * max (-M.trace) 0 := by
  rw [isotropicBellmanOp]

/-- The isotropic Bellman trace operator vanishes at the zero matrix. -/
@[simp, grind =]
theorem isotropicBellmanOp_zero (cPos cNeg : ℝ) :
    isotropicBellmanOp cPos cNeg (0 : Matrix ι ι ℝ) = 0 := by
  simp [isotropicBellmanOp_def]

/-- When `0 ≤ M.trace`, `isotropicBellmanOp cPos cNeg M = cPos * M.trace`. -/
theorem isotropicBellmanOp_of_trace_nonneg {cPos cNeg : ℝ} {M : Matrix ι ι ℝ}
    (h : 0 ≤ M.trace) :
    isotropicBellmanOp cPos cNeg M = cPos * M.trace := by
  rw [isotropicBellmanOp_def, max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, sub_zero]

/-- When `M.trace ≤ 0`, `isotropicBellmanOp cPos cNeg M = cNeg * M.trace`. -/
theorem isotropicBellmanOp_of_trace_nonpos {cPos cNeg : ℝ} {M : Matrix ι ι ℝ}
    (h : M.trace ≤ 0) :
    isotropicBellmanOp cPos cNeg M = cNeg * M.trace := by
  rw [isotropicBellmanOp_def, max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_sub,
    mul_neg, neg_neg]

/-- Negating the matrix swaps the positive and negative slopes and negates the operator value. -/
theorem isotropicBellmanOp_neg (cPos cNeg : ℝ) (M : Matrix ι ι ℝ) :
    isotropicBellmanOp cPos cNeg (-M) = -isotropicBellmanOp cNeg cPos M := by
  rw [isotropicBellmanOp_def, isotropicBellmanOp_def, trace_neg, neg_neg]
  ring

/-- Positive scalar homogeneity of `EllipticRegularity.isotropicBellmanOp` for `0 ≤ t`. -/
theorem isotropicBellmanOp_smul_of_nonneg (cPos cNeg : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (M : Matrix ι ι ℝ) :
    isotropicBellmanOp cPos cNeg (t • M) = t * isotropicBellmanOp cPos cNeg M := by
  have h1 : max (t * M.trace) 0 = t * max M.trace 0 := by
    simpa using (mul_max_of_nonneg M.trace 0 ht).symm
  have h2 : max (-(t * M.trace)) 0 = t * max (-M.trace) 0 := by
    rw [show -(t * M.trace) = t * (-M.trace) by ring]
    simpa using (mul_max_of_nonneg (-M.trace) 0 ht).symm
  rw [isotropicBellmanOp_def, isotropicBellmanOp_def, trace_smul, smul_eq_mul, h1, h2]
  ring

/-- For positive slopes `0 < cPos` and `0 < cNeg`, `isotropicBellmanOp` vanishes iff `tr M = 0`. -/
theorem isotropicBellmanOp_eq_zero_iff {cPos cNeg : ℝ} (hcPos : 0 < cPos) (hcNeg : 0 < cNeg)
    {M : Matrix ι ι ℝ} :
    isotropicBellmanOp cPos cNeg M = 0 ↔ M.trace = 0 := by
  rcases le_total 0 M.trace with h | h
  · rw [isotropicBellmanOp_of_trace_nonneg h, mul_eq_zero, or_iff_right hcPos.ne']
  · rw [isotropicBellmanOp_of_trace_nonpos h, mul_eq_zero, or_iff_right hcNeg.ne']

/-- For positive slopes `0 < cPos` and `0 < cNeg`, `isotropicBellmanOp` is nonnegative iff
`0 ≤ tr M`. -/
theorem isotropicBellmanOp_nonneg_iff {cPos cNeg : ℝ} (hcPos : 0 < cPos) (hcNeg : 0 < cNeg)
    {M : Matrix ι ι ℝ} :
    0 ≤ isotropicBellmanOp cPos cNeg M ↔ 0 ≤ M.trace := by
  rcases le_total 0 M.trace with h | h
  · rw [isotropicBellmanOp_of_trace_nonneg h]
    exact ⟨fun _ ↦ h, fun _ ↦ mul_nonneg hcPos.le h⟩
  · rw [isotropicBellmanOp_of_trace_nonpos h]
    exact ⟨fun h0 ↦ nonneg_of_mul_nonneg_right h0 hcNeg,
      fun h0 ↦ by rw [le_antisymm h h0, mul_zero]⟩

/-- For positive slopes `0 < cPos` and `0 < cNeg`, `isotropicBellmanOp` is nonpositive iff
`tr M ≤ 0`. -/
theorem isotropicBellmanOp_nonpos_iff {cPos cNeg : ℝ} (hcPos : 0 < cPos) (hcNeg : 0 < cNeg)
    {M : Matrix ι ι ℝ} :
    isotropicBellmanOp cPos cNeg M ≤ 0 ↔ M.trace ≤ 0 := by
  rcases le_total M.trace 0 with h | h
  · rw [isotropicBellmanOp_of_trace_nonpos h]
    exact ⟨fun _ ↦ h, fun _ ↦ mul_nonpos_of_nonneg_of_nonpos hcNeg.le h⟩
  · rw [isotropicBellmanOp_of_trace_nonneg h]
    exact ⟨fun h0 ↦ nonpos_of_mul_nonpos_right h0 hcPos,
      fun h0 ↦ by rw [le_antisymm h0 h, mul_zero]⟩

/-- Continuity of `EllipticRegularity.isotropicBellmanOp` in the matrix entries. -/
theorem continuous_isotropicBellmanOp (cPos cNeg : ℝ) :
    Continuous (isotropicBellmanOp (ι := ι) cPos cNeg) := by
  have heq : isotropicBellmanOp (ι := ι) cPos cNeg =
      fun M ↦ cPos * max (∑ i : ι, M i i) 0 - cNeg * max (-(∑ i : ι, M i i)) 0 := by
    ext M; rfl
  rw [heq]
  fun_prop

end IsotropicBellmanBasic

section IsotropicBellmanElliptic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whenever `0 < lam` and `cPos, cNeg ∈ [lam, Lam]`, `isotropicBellmanOp cPos cNeg` is
`(lam, Lam)`-uniformly elliptic. -/
theorem isUniformlyElliptic_isotropicBellmanOp {lam Lam cPos cNeg : ℝ}
    (hlam : 0 < lam) (hPos_lo : lam ≤ cPos) (hPos_hi : cPos ≤ Lam)
    (hNeg_lo : lam ≤ cNeg) (hNeg_hi : cNeg ≤ Lam) :
    IsUniformlyElliptic lam Lam (isotropicBellmanOp (ι := ι) cPos cNeg) := by
  rw [isUniformlyElliptic_iff_posSemidef]
  refine ⟨hlam, hPos_lo.trans hPos_hi, fun {M P} _ hP ↦ ?_⟩
  have hb : 0 ≤ P.trace := hP.trace_nonneg
  set a := M.trace
  set b := P.trace
  have htr_add : (M + P).trace = a + b := trace_add M P
  rcases le_total 0 a with ha | ha
  · rw [isotropicBellmanOp_of_trace_nonneg (htr_add ▸ add_nonneg ha hb),
      isotropicBellmanOp_of_trace_nonneg ha, htr_add]
    exact ⟨by nlinarith, by nlinarith⟩
  · rcases le_total (a + b) 0 with hab | hab
    · rw [isotropicBellmanOp_of_trace_nonpos (htr_add ▸ hab),
        isotropicBellmanOp_of_trace_nonpos ha, htr_add]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [isotropicBellmanOp_of_trace_nonneg (htr_add ▸ hab),
        isotropicBellmanOp_of_trace_nonpos ha, htr_add]
      exact ⟨by nlinarith, by nlinarith⟩

/-- Viscosity subsolutions of `-isotropicBellmanOp cPos cNeg (D² u) = 0` coincide with viscosity
subsolutions of `-tr(D² u) = 0` whenever `0 < cPos` and `0 < cNeg`. -/
theorem isEllipticViscositySubsolutionOn_neg_isotropicBellmanOp_iff
    {Ω : Set (EuclideanSpace ℝ ι)} {cPos cNeg : ℝ} (hcPos : 0 < cPos) (hcNeg : 0 < cNeg)
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -isotropicBellmanOp cPos cNeg M) u ↔
      IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -M.trace) u := by
  simp only [isEllipticViscositySubsolutionOn_iff, neg_nonpos,
    isotropicBellmanOp_nonneg_iff hcPos hcNeg]

/-- Viscosity supersolutions of `-isotropicBellmanOp cPos cNeg (D² u) = 0` coincide with viscosity
supersolutions of `-tr(D² u) = 0` whenever `0 < cPos` and `0 < cNeg`. -/
theorem isEllipticViscositySupersolutionOn_neg_isotropicBellmanOp_iff
    {Ω : Set (EuclideanSpace ℝ ι)} {cPos cNeg : ℝ} (hcPos : 0 < cPos) (hcNeg : 0 < cNeg)
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -isotropicBellmanOp cPos cNeg M) u ↔
      IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -M.trace) u := by
  simp only [isEllipticViscositySupersolutionOn_iff, Left.nonneg_neg_iff,
    isotropicBellmanOp_nonpos_iff hcPos hcNeg]

/-- Viscosity solutions of `-isotropicBellmanOp cPos cNeg (D² u) = 0` coincide with viscosity
solutions of `-tr(D² u) = 0` whenever `0 < cPos` and `0 < cNeg`. -/
theorem isEllipticViscositySolutionOn_neg_isotropicBellmanOp_iff
    {Ω : Set (EuclideanSpace ℝ ι)} {cPos cNeg : ℝ} (hcPos : 0 < cPos) (hcNeg : 0 < cNeg)
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySolutionOn Ω (fun _ _ _ M ↦ -isotropicBellmanOp cPos cNeg M) u ↔
      IsEllipticViscositySolutionOn Ω (fun _ _ _ M ↦ -M.trace) u := by
  rw [isEllipticViscositySolutionOn_iff, isEllipticViscositySolutionOn_iff,
    isEllipticViscositySubsolutionOn_neg_isotropicBellmanOp_iff hcPos hcNeg,
    isEllipticViscositySupersolutionOn_neg_isotropicBellmanOp_iff hcPos hcNeg]

end IsotropicBellmanElliptic

/-! ### Quadratic test calculus and strict quadratic polynomial touching reduction -/

section QuadraticJetContDiff

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin [DecidableEq ι] (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * (A *ᵥ v.ofLp) i = (A *ᵥ v.ofLp) i * v i
  ring

private lemma contDiff_quadraticJet (c : ℝ) (p x₀ : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ ι ↦
        c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * (z - x₀).ofLp ⬝ᵥ (A *ᵥ (z - x₀).ofLp)) := by
  classical
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hsub : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ ι ↦ z - x₀) :=
    contDiff_id.sub contDiff_const
  have hq :
      (fun z : EuclideanSpace ℝ ι ↦
          c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * (z - x₀).ofLp ⬝ᵥ (A *ᵥ (z - x₀).ofLp)) =
        fun z ↦ c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪z - x₀, L (z - x₀)⟫_ℝ := by
    ext z
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin A (z - x₀)]
    rfl
  rw [hq]
  exact (contDiff_const.add (contDiff_const.inner ℝ hsub)).add
    (contDiff_const.mul (hsub.inner ℝ (L.contDiff.comp hsub)))

private lemma touchesFromBelow_neg_of_touchesFromAbove
    {Ω : Set (EuclideanSpace ℝ ι)} {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromAbove Ω u φ y₀) :
    TouchesFromBelow Ω (-u) (-φ) y₀ := by
  rw [← neg_neg u, ← neg_neg φ] at h
  exact touchesFromAbove_neg_iff.mp h

private lemma touchesFromAbove_neg_of_touchesFromBelow
    {Ω : Set (EuclideanSpace ℝ ι)} {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromBelow Ω u φ y₀) :
    TouchesFromAbove Ω (-u) (-φ) y₀ :=
  touchesFromAbove_neg_iff.mpr h

end QuadraticJetContDiff

section BilinearBasisExt

private lemma fderiv_fderiv_eq_of_ellipticHessianMatrix_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    {B₁ B₂ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ}
    (h : ∀ i j : ι, B₁ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      B₂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :
    B₁ = B₂ := by
  have := Fintype.ofFinite ι
  set b := EuclideanSpace.basisFun ι ℝ
  ext u v
  have hu : u = ∑ i : ι, ⟪b i, u⟫_ℝ • EuclideanSpace.single i (1 : ℝ) := by
    simpa [b] using (b.sum_repr' u).symm
  have hv : v = ∑ j : ι, ⟪b j, v⟫_ℝ • EuclideanSpace.single j (1 : ℝ) := by
    simpa [b] using (b.sum_repr' v).symm
  rw [hu, hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h]

end BilinearBasisExt

section QuadraticTouchingReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ i, (A *ᵥ v.ofLp) i * u.ofLp i = ∑ j, v.ofLp j * (A *ᵥ u.ofLp) j
  simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j]
  ring

private lemma hasFDerivAt_quadraticJet (c : ℝ) (p x₀ : EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt
      (fun z ↦ c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * (z - x₀).ofLp ⬝ᵥ (A *ᵥ (z - x₀).ofLp))
      (innerSL ℝ (p + A.toEuclideanLin (x - x₀))) x := by
  set L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ⟪p, z - x₀⟫_ℝ) (innerSL ℝ p) x :=
    (((innerSL ℝ p).hasFDerivAt.comp x hsub).congr_fderiv (by ext v; simp))
  have hquad_raw := hsub.inner ℝ (L.hasFDerivAt.comp x hsub)
  have hquad_eq :
      (fun z : EuclideanSpace ℝ ι ↦
          c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * (z - x₀).ofLp ⬝ᵥ (A *ᵥ (z - x₀).ofLp)) =
        fun z ↦ c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪z - x₀, L (z - x₀)⟫_ℝ := by
    ext z
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin A (z - x₀)]
    rfl
  rw [hquad_eq]
  refine (((hasFDerivAt_const c x).add hlin).add (hquad_raw.const_smul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp only [add_apply, zero_add, smul_apply, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply, L,
    LinearMap.coe_toContinuousLinearMap']
  rw [inner_toEuclideanLin_symm hA (x - x₀) v,
    real_inner_comm (A.toEuclideanLin (x - x₀)) v, inner_add_left]
  ring

private lemma ellipticHessianMatrix_quadraticJet (c : ℝ) (p x₀ : EuclideanSpace ℝ ι)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix
      (fun z ↦ c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * (z - x₀).ofLp ⬝ᵥ (A *ᵥ (z - x₀).ofLp)) x = A := by
  set q : EuclideanSpace ℝ ι → ℝ :=
    fun z ↦ c + ⟪p, z - x₀⟫_ℝ + (1 / 2 : ℝ) * (z - x₀).ofLp ⬝ᵥ (A *ᵥ (z - x₀).ofLp)
  set B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (innerSL ℝ (E := EuclideanSpace ℝ ι)).comp A.toEuclideanLin.toContinuousLinearMap
  have hfderiv : fderiv ℝ q = fun z ↦ innerSL ℝ (p - A.toEuclideanLin x₀) + B z := by
    ext z v
    rw [(hasFDerivAt_quadraticJet c p x₀ hA z).fderiv]
    simp only [B, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, map_sub, inner_add_left,
      inner_sub_left]
    ring
  have hfderiv2 : fderiv ℝ (fderiv ℝ q) x = B := by
    rw [hfderiv]
    exact (B.hasFDerivAt.const_add (innerSL ℝ (p - A.toEuclideanLin x₀))).fderiv
  ext i j
  rw [ellipticHessianMatrix_apply, hfderiv2]
  simp only [B, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    one_mul]
  change (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) j = A i j
  simp [EuclideanSpace.single, mulVec, dotProduct, hA.apply j i]

private lemma second_order_taylor_bound {ψ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hψ : ContDiffAt ℝ 2 ψ x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁ > 0, ∀ ⦃x : EuclideanSpace ℝ ι⦄, ‖x - x₀‖ ≤ δ₁ →
      |ψ x - (ψ x₀ + ⟪∇ ψ x₀, x - x₀⟫_ℝ +
        (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (ellipticHessianMatrix ψ x₀ *ᵥ (x - x₀).ofLp))| ≤
          ε * ‖x - x₀‖ ^ 2 := by
  set H := ellipticHessianMatrix ψ x₀
  have hH : H.IsSymm := ellipticHessianMatrix_isSymm hψ
  set P₂ : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ ψ x₀ + ⟪∇ ψ x₀, x - x₀⟫_ℝ + (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp)
  set g : EuclideanSpace ℝ ι → ℝ := fun x ↦ ψ x - P₂ x
  have hP₂_cd : ContDiffAt ℝ 2 P₂ x₀ :=
    (contDiff_quadraticJet (ψ x₀) (∇ ψ x₀) x₀ H).contDiffAt.of_le (by simp)
  have hg_cd : ContDiffAt ℝ 2 g x₀ := hψ.sub hP₂_cd
  have hψ_diff : DifferentiableAt ℝ ψ x₀ := hψ.differentiableAt (by norm_num)
  have hP₂_fderiv : fderiv ℝ P₂ x₀ = fderiv ℝ ψ x₀ := by
    rw [(hasFDerivAt_quadraticJet (ψ x₀) (∇ ψ x₀) x₀ hH x₀).fderiv]
    ext v
    simp [sub_self, innerSL_apply_apply, inner_gradient_left]
  have hg_fderiv0 : fderiv ℝ g x₀ = 0 := by
    change fderiv ℝ (ψ - P₂) x₀ = 0
    rw [fderiv_sub hψ_diff (hP₂_cd.differentiableAt (by norm_num)), hP₂_fderiv, sub_self]
  have hg_hess0 : fderiv ℝ (fderiv ℝ g) x₀ = 0 := by
    refine fderiv_fderiv_eq_of_ellipticHessianMatrix_eq fun i j ↦ ?_
    have hsub_hess : ellipticHessianMatrix g x₀ =
        ellipticHessianMatrix ψ x₀ - ellipticHessianMatrix P₂ x₀ := by
      have h1 : ψ = g + P₂ := by ext z; simp [g]
      rw [h1, ellipticHessianMatrix_add hg_cd hP₂_cd, add_sub_cancel_right]
    have hentry : fderiv ℝ (fderiv ℝ g) x₀ (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = ellipticHessianMatrix g x₀ i j :=
      (ellipticHessianMatrix_apply g x₀ i j).symm
    rw [hentry, hsub_hess, ellipticHessianMatrix_quadraticJet (ψ x₀) (∇ ψ x₀) x₀ hH x₀,
      sub_self, Matrix.zero_apply]
    simp
  have hd2 : HasFDerivAt (fderiv ℝ g) (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
      x₀ := by
    rw [← hg_hess0]
    exact hg_cd.hasFDerivAt_fderiv le_rfl
  have hsmall_fderiv : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ g z‖ ≤ ε * ‖z - x₀‖ := by
    have ho := hd2.isLittleO.def hε
    simpa [hg_fderiv0] using ho
  have hdiff_ev : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ g z :=
    (hg_cd.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  obtain ⟨r₀, hr₀, hr₀_prop⟩ := Metric.eventually_nhds_iff.mp (hdiff_ev.and hsmall_fderiv)
  refine ⟨r₀ / 2, half_pos hr₀, fun x hx ↦ ?_⟩
  have hg0 : g x₀ = 0 := by simp [g, P₂]
  have hconv : Convex ℝ (closedBall x₀ ‖x - x₀‖) := convex_closedBall x₀ ‖x - x₀‖
  have hsub_ball : ∀ z ∈ closedBall x₀ ‖x - x₀‖, dist z x₀ < r₀ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [dist_eq_norm]
    linarith
  have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hr₀_prop (hsub_ball z hz)).1)
    (s := closedBall x₀ ‖x - x₀‖) (C := ε * ‖x - x₀‖)
    (fun z hz ↦ by
      have hz' : ‖z - x₀‖ ≤ ‖x - x₀‖ := by rwa [mem_closedBall, dist_eq_norm] at hz
      exact (hr₀_prop (hsub_ball z hz)).2.trans (mul_le_mul_of_nonneg_left hz' hε.le))
    (mem_closedBall_self (norm_nonneg _))
    (show x ∈ closedBall x₀ ‖x - x₀‖ by simp [mem_closedBall, dist_eq_norm])
  rw [hg0, sub_zero, Real.norm_eq_abs] at hmvt
  dsimp only [g, P₂, H] at hmvt
  linarith [show ε * ‖x - x₀‖ * ‖x - x₀‖ = ε * ‖x - x₀‖ ^ 2 by ring]

private lemma dotProduct_smul_one_mulVec (c : ℝ) (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ ((c • (1 : Matrix ι ι ℝ)) *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
  congr 1
  simp [dotProduct, sq]

/-- On an open domain `Ω`, `u` is a viscosity supersolution of `-F(D² u) = 0` (for `F` continuous
on symmetric matrices) if and only if `-F A ≥ 0` holds for every strict quadratic lower test
`φ(x) + ε ‖x - x₀‖² ≤ u(x)` on a closed ball `closedBall x₀ r ⊆ Ω`. -/
theorem isEllipticViscositySupersolutionOn_neg_iff_strict_quadratic
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {F : Matrix ι ι ℝ → ℝ}
    (hF_cont : ContinuousOn F {M : Matrix ι ι ℝ | M.IsSymm})
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -F M) u ↔
      ∀ ⦃x₀ : EuclideanSpace ℝ ι⦄, x₀ ∈ Ω → ∀ ⦃r : ℝ⦄, 0 < r → closedBall x₀ r ⊆ Ω →
        ∀ (p : EuclideanSpace ℝ ι) ⦃A : Matrix ι ι ℝ⦄, A.IsSymm → ∀ ⦃ε : ℝ⦄, 0 < ε →
          (∀ x ∈ closedBall x₀ r,
            u x₀ + ⟪p, x - x₀⟫_ℝ +
              (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (A *ᵥ (x - x₀).ofLp) + ε * ‖x - x₀‖ ^ 2 ≤ u x) →
          0 ≤ -F A := by
  constructor
  · intro hu x₀ hx₀ r hr _ p A hA ε hε hle
    set φ : EuclideanSpace ℝ ι → ℝ :=
      fun x ↦ u x₀ + ⟪p, x - x₀⟫_ℝ + (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (A *ᵥ (x - x₀).ofLp)
    have htouch : TouchesFromBelow Ω u φ x₀ := touchesFromBelow_iff.mpr
      ⟨by simp [φ], r, hr, fun x _ hx ↦ by
        have hx_cb : x ∈ closedBall x₀ r := by
          rw [mem_closedBall, dist_eq_norm]; exact hx.le
        dsimp only [φ]
        linarith [hle x hx_cb, mul_nonneg hε.le (sq_nonneg ‖x - x₀‖)]⟩
    have hφ_cd : ContDiffAt ℝ 2 φ x₀ :=
      (contDiff_quadraticJet (u x₀) p x₀ A).contDiffAt.of_le (by simp)
    have h := isEllipticViscositySupersolutionOn_iff.mp hu hx₀ hφ_cd htouch
    rwa [ellipticHessianMatrix_quadraticJet (u x₀) p x₀ hA x₀] at h
  · intro hquad
    rw [isEllipticViscositySupersolutionOn_iff]
    intro x₀ hx₀ ψ hψ htouch
    obtain ⟨huψ, δ₃, hδ₃, hψ_le⟩ := touchesFromBelow_iff.mp htouch
    obtain ⟨δ₂, hδ₂, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    set H := ellipticHessianMatrix ψ x₀
    have hH_symm : H.IsSymm := ellipticHessianMatrix_isSymm hψ
    have hev : ∀ ε : ℝ, 0 < ε → 0 ≤ -F (H - (4 * ε) • (1 : Matrix ι ι ℝ)) := fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, htay⟩ := second_order_taylor_bound hψ hε
      set r := min δ₁ (min (δ₂ / 2) (δ₃ / 2))
      have hr : 0 < r := lt_min hδ₁ (lt_min (half_pos hδ₂) (half_pos hδ₃))
      have hr_sub : closedBall x₀ r ⊆ Ω := fun x hx ↦ hball_Ω <| by
        rw [mem_closedBall] at hx
        rw [mem_ball]
        exact hx.trans_lt ((min_le_right _ _).trans_lt
          ((min_le_left _ _).trans_lt (half_lt_self hδ₂)))
      set A_ε : Matrix ι ι ℝ := H - (4 * ε) • (1 : Matrix ι ι ℝ)
      have hA_symm : A_ε.IsSymm := hH_symm.sub (isSymm_one.smul (4 * ε))
      refine hquad hx₀ hr hr_sub (∇ ψ x₀) hA_symm hε fun x hx ↦ ?_
      have hx_norm : ‖x - x₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hx
      have hx_δ₁ : ‖x - x₀‖ ≤ δ₁ := hx_norm.trans (min_le_left _ _)
      have hx_δ₃ : ‖x - x₀‖ < δ₃ := hx_norm.trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₃)))
      have htay_x := (abs_le.mp (htay hx_δ₁)).1
      have hψu_x := hψ_le (hr_sub hx) hx_δ₃
      have hquad_expand :
          (x - x₀).ofLp ⬝ᵥ (A_ε *ᵥ (x - x₀).ofLp) =
            (x - x₀).ofLp ⬝ᵥ (H *ᵥ (x - x₀).ofLp) - 4 * ε * ‖x - x₀‖ ^ 2 := by
        simp only [A_ε, sub_mulVec, dotProduct_sub, dotProduct_smul_one_mulVec]
      rw [huψ, hquad_expand]
      linarith
    have hpath : Continuous (fun ε : ℝ ↦ H - (4 * ε) • (1 : Matrix ι ι ℝ)) :=
      continuous_const.sub ((continuous_const.mul continuous_id).smul continuous_const)
    have hlim_mat : Tendsto (fun ε : ℝ ↦ H - (4 * ε) • (1 : Matrix ι ι ℝ)) (𝓝[>] 0)
        (𝓝[{M | M.IsSymm}] H) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun ε ↦
        hH_symm.sub (isSymm_one.smul (4 * ε))⟩
      simpa using (hpath.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_F : Tendsto (fun ε : ℝ ↦ -F (H - (4 * ε) • (1 : Matrix ι ι ℝ))) (𝓝[>] 0)
        (𝓝 (-F H)) :=
      ((hF_cont H hH_symm).tendsto.comp hlim_mat).neg
    exact ge_of_tendsto hlim_F (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hev))

/-- Dual strict quadratic touching characterization for viscosity subsolutions of `-F(D² u) = 0`
on an open domain `Ω`. -/
theorem isEllipticViscositySubsolutionOn_neg_iff_strict_quadratic
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {F : Matrix ι ι ℝ → ℝ}
    (hF_cont : ContinuousOn F {M : Matrix ι ι ℝ | M.IsSymm})
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -F M) u ↔
      ∀ ⦃x₀ : EuclideanSpace ℝ ι⦄, x₀ ∈ Ω → ∀ ⦃r : ℝ⦄, 0 < r → closedBall x₀ r ⊆ Ω →
        ∀ (p : EuclideanSpace ℝ ι) ⦃A : Matrix ι ι ℝ⦄, A.IsSymm → ∀ ⦃ε : ℝ⦄, 0 < ε →
          (∀ x ∈ closedBall x₀ r,
            u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ +
              (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (A *ᵥ (x - x₀).ofLp) - ε * ‖x - x₀‖ ^ 2) →
          -F A ≤ 0 := by
  set G : Matrix ι ι ℝ → ℝ := fun M ↦ -F (-M)
  have hG_cont : ContinuousOn G {M : Matrix ι ι ℝ | M.IsSymm} := by
    have hneg_maps : MapsTo Neg.neg {M : Matrix ι ι ℝ | M.IsSymm} {M : Matrix ι ι ℝ | M.IsSymm} :=
      fun _ hM ↦ hM.neg
    exact (hF_cont.comp continuous_neg.continuousOn hneg_maps).neg
  have hdual : IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -F M) u ↔
      IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -G M) (-u) := by
    rw [isEllipticViscositySubsolutionOn_iff, isEllipticViscositySupersolutionOn_iff]
    constructor
    · intro hsub y₀ hy₀ φ hφ htouch
      have ht' : TouchesFromAbove Ω u (-φ) y₀ := by
        rw [← neg_neg u]
        exact touchesFromAbove_neg_of_touchesFromBelow htouch
      have hφ_neg : ContDiffAt ℝ 2 (-φ) y₀ := hφ.neg
      have h := hsub hy₀ hφ_neg ht'
      rw [ellipticHessianMatrix_neg] at h
      dsimp only [G]
      linarith
    · intro hsup y₀ hy₀ φ hφ htouch
      have ht' : TouchesFromBelow Ω (-u) (-φ) y₀ :=
        touchesFromBelow_neg_of_touchesFromAbove htouch
      have hφ_neg : ContDiffAt ℝ 2 (-φ) y₀ := hφ.neg
      have h := hsup hy₀ hφ_neg ht'
      dsimp only [G] at h
      rw [ellipticHessianMatrix_neg, neg_neg, neg_neg] at h
      linarith
  rw [hdual, isEllipticViscositySupersolutionOn_neg_iff_strict_quadratic hΩ hG_cont]
  constructor
  · intro h x₀ hx₀ r hr hsub p A hA ε hε hle
    have h1 := h hx₀ hr hsub (-p) hA.neg hε fun x hx ↦ by
      have hx' := hle x hx
      simp only [Pi.neg_apply, inner_neg_left, neg_mulVec, dotProduct_neg]
      linarith
    simp only [G, neg_neg] at h1
    linarith
  · intro h x₀ hx₀ r hr hsub p A hA ε hε hle
    have h1 := h hx₀ hr hsub (-p) hA.neg hε fun x hx ↦ by
      have hx' := hle x hx
      simp only [Pi.neg_apply] at hx'
      simp only [inner_neg_left, neg_mulVec, dotProduct_neg]
      linarith
    simp only [G, neg_neg]
    linarith

/-- Sufficiency of strict quadratic polynomial touching from below for viscosity supersolutions of
`-F(D² u) = 0` when `F` is uniformly elliptic. -/
theorem isEllipticViscositySupersolutionOn_neg_of_strict_quadratic
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) {u : EuclideanSpace ℝ ι → ℝ}
    (hquad : ∀ ⦃x₀ : EuclideanSpace ℝ ι⦄, x₀ ∈ Ω → ∀ ⦃r : ℝ⦄, 0 < r → closedBall x₀ r ⊆ Ω →
      ∀ (p : EuclideanSpace ℝ ι) ⦃A : Matrix ι ι ℝ⦄, A.IsSymm → ∀ ⦃ε : ℝ⦄, 0 < ε →
        (∀ x ∈ closedBall x₀ r,
          u x₀ + ⟪p, x - x₀⟫_ℝ +
            (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (A *ᵥ (x - x₀).ofLp) + ε * ‖x - x₀‖ ^ 2 ≤ u x) →
        0 ≤ -F A) :
    IsEllipticViscositySupersolutionOn Ω (fun _ _ _ M ↦ -F M) u :=
  (isEllipticViscositySupersolutionOn_neg_iff_strict_quadratic hΩ hF.continuousOn_symm).mpr hquad

/-- Sufficiency of strict quadratic polynomial touching from above for viscosity subsolutions of
`-F(D² u) = 0` when `F` is uniformly elliptic. -/
theorem isEllipticViscositySubsolutionOn_neg_of_strict_quadratic
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {lam Lam : ℝ} {F : Matrix ι ι ℝ → ℝ}
    (hF : IsUniformlyElliptic lam Lam F) {u : EuclideanSpace ℝ ι → ℝ}
    (hquad : ∀ ⦃x₀ : EuclideanSpace ℝ ι⦄, x₀ ∈ Ω → ∀ ⦃r : ℝ⦄, 0 < r → closedBall x₀ r ⊆ Ω →
      ∀ (p : EuclideanSpace ℝ ι) ⦃A : Matrix ι ι ℝ⦄, A.IsSymm → ∀ ⦃ε : ℝ⦄, 0 < ε →
        (∀ x ∈ closedBall x₀ r,
          u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ +
            (1 / 2 : ℝ) * (x - x₀).ofLp ⬝ᵥ (A *ᵥ (x - x₀).ofLp) - ε * ‖x - x₀‖ ^ 2) →
        -F A ≤ 0) :
    IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -F M) u :=
  (isEllipticViscositySubsolutionOn_neg_iff_strict_quadratic hΩ hF.continuousOn_symm).mpr hquad

end QuadraticTouchingReduction

/-! ### Section 2: Viscosity-to-classical harmonicity and interior Taylor bounds -/

section ViscosityHarmonic

/-- On `EuclideanSpace ℝ ι`, the trace of `ellipticHessianMatrix h x` equals the Laplacian
`Δ h x` at every point `x`. -/
theorem trace_ellipticHessianMatrix_eq_laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    (ellipticHessianMatrix h x).trace = Δ h x := by
  have hlap := congrFun
    (laplacian_eq_iteratedFDeriv_orthonormalBasis h (EuclideanSpace.basisFun ι ℝ)) x
  rw [hlap, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, ellipticHessianMatrix_apply, iteratedFDeriv_two_apply,
    EuclideanSpace.basisFun_apply]
  simp

/-- For a function `h` harmonic on a neighborhood of `U`, the trace of `ellipticHessianMatrix h x`
vanishes at every `x ∈ U`. -/
theorem trace_ellipticHessianMatrix_eq_zero_of_harmonicOnNhd
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → ℝ} (hh : HarmonicOnNhd h U) {x : EuclideanSpace ℝ ι} (hx : x ∈ U) :
    (ellipticHessianMatrix h x).trace = 0 := by
  rw [trace_ellipticHessianMatrix_eq_laplacian]
  exact (hh x hx).2.eq_of_nhds

/-- The coordinate Hessian matrix of `x ↦ ‖x - c‖²` on `EuclideanSpace ℝ ι` is `2 • 1`. -/
theorem ellipticHessianMatrix_norm_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c x : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (fun z : EuclideanSpace ℝ ι ↦ ‖z - c‖ ^ 2) x =
      (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
  have heq : (fun z : EuclideanSpace ℝ ι ↦ ‖z - c‖ ^ 2) =
      fun z ↦ 0 + ⟪(0 : EuclideanSpace ℝ ι), z - c⟫_ℝ +
        (1 / 2 : ℝ) * (z - c).ofLp ⬝ᵥ (((2 : ℝ) • (1 : Matrix ι ι ℝ)) *ᵥ (z - c).ofLp) := by
    ext z
    rw [dotProduct_smul_one_mulVec]
    simp
  rw [heq]
  exact ellipticHessianMatrix_quadraticJet 0 0 c (isSymm_one.smul 2) x

/-- On `EuclideanSpace ℝ (Fin N)`, the coordinate Hessian trace of `x ↦ ‖x - c‖²` equals `2 * N`. -/
theorem trace_ellipticHessianMatrix_norm_sub_sq {N : ℕ} (c x : EuclideanSpace ℝ (Fin N)) :
    (ellipticHessianMatrix (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - c‖ ^ 2) x).trace =
      2 * (N : ℝ) := by
  rw [ellipticHessianMatrix_norm_sub_sq, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]

private lemma subsolution_le_harmonic_on_closedBall {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {c : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r)
    (hsub_Ω : closedBall c r ⊆ Ω)
    {u h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closedBall c r))
    (hu_sub : IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -M.trace) u)
    (hh_harm : HarmonicOnNhd h (ball c r))
    (hh_cont : ContinuousOn h (closedBall c r))
    (hh_eq : EqOn h u (sphere c r)) :
    ∀ x ∈ closedBall c r, u x ≤ h x := by
  intro z hz
  by_contra hlt
  push Not at hlt
  set δ_val : ℝ := u z - h z
  have hδ_pos : 0 < δ_val := sub_pos.mpr hlt
  set ε : ℝ := δ_val / (2 * r ^ 2)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  set w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x - (h x + ε * (r ^ 2 - ‖x - c‖ ^ 2))
  have hw_cont : ContinuousOn w (closedBall c r) :=
    hu_cont.sub (hh_cont.add (continuousOn_const.mul
      (continuousOn_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).pow
        2).continuousOn)))
  obtain ⟨y₀, hy₀_cb, hy₀_max⟩ :=
    (isCompact_closedBall c r).exists_isMaxOn ⟨c, mem_closedBall_self hr.le⟩ hw_cont
  have hw_z : δ_val / 2 ≤ w z := by
    have h_le : ε * (r ^ 2 - ‖z - c‖ ^ 2) ≤ δ_val / 2 := by
      calc ε * (r ^ 2 - ‖z - c‖ ^ 2)
          ≤ ε * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z - c‖]) hε_pos.le
        _ = δ_val / 2 := by simp [ε]; field_simp
    dsimp [w]
    linarith
  have hw_z_le_y₀ : w z ≤ w y₀ := isMaxOn_iff.mp hy₀_max z hz
  have hw_y₀_pos : 0 < w y₀ := by linarith
  have hy₀_not_sphere : y₀ ∉ sphere c r := fun hy₀_sp ↦ by
    have hnorm : ‖y₀ - c‖ = r := by rwa [mem_sphere_iff_norm] at hy₀_sp
    have hw_zero : w y₀ = 0 := by simp [w, hh_eq hy₀_sp, hnorm]
    linarith
  have hy₀_ball : y₀ ∈ ball c r := by
    by_contra hnb
    rw [mem_ball] at hnb
    have hsp : y₀ ∈ sphere c r :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy₀_cb) (not_lt.mp hnb))
    exact hy₀_not_sphere hsp
  set q_c : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖y - c‖ ^ 2
  set φ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ (h + (-ε) • q_c) x + (ε * r ^ 2 + w y₀)
  have hφ_eq_form : ∀ x, φ x = h x + ε * (r ^ 2 - ‖x - c‖ ^ 2) + w y₀ := fun x ↦ by
    simp [φ, q_c, smul_eq_mul]; ring
  have hφ_y₀ : u y₀ = φ y₀ := by
    rw [hφ_eq_form]; dsimp [w]; ring
  have hρ_pos : 0 < r - ‖y₀ - c‖ := sub_pos.mpr (by rwa [mem_ball_iff_norm] at hy₀_ball)
  have htouch : TouchesFromAbove Ω u φ y₀ := touchesFromAbove_iff.mpr
    ⟨hφ_y₀, r - ‖y₀ - c‖, hρ_pos, fun x _ hx ↦ by
      have hx_cb : x ∈ closedBall c r := by
        rw [mem_closedBall, dist_eq_norm]
        have htri : ‖x - c‖ ≤ ‖x - y₀‖ + ‖y₀ - c‖ := by
          simpa using norm_add_le (x - y₀) (y₀ - c)
        linarith
      have hwx : w x ≤ w y₀ := isMaxOn_iff.mp hy₀_max x hx_cb
      rw [hφ_eq_form]
      dsimp [w] at hwx ⊢
      linarith⟩
  have hq_cd : ContDiffAt ℝ 2 q_c y₀ :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hh_cd : ContDiffAt ℝ 2 h y₀ := (hh_harm y₀ hy₀_ball).1
  have hq_smul_cd : ContDiffAt ℝ 2 ((-ε) • q_c) y₀ := hq_cd.const_smul (-ε)
  have h_sum_cd : ContDiffAt ℝ 2 (h + (-ε) • q_c) y₀ := hh_cd.add hq_smul_cd
  have hφ_cd : ContDiffAt ℝ 2 φ y₀ := h_sum_cd.add contDiffAt_const
  have hvisc := isEllipticViscositySubsolutionOn_iff.mp hu_sub (hsub_Ω hy₀_cb) hφ_cd htouch
  have hhess : ellipticHessianMatrix φ y₀ =
      ellipticHessianMatrix h y₀ + (-ε) • ellipticHessianMatrix q_c y₀ := by
    rw [ellipticHessianMatrix_add_const (h + (-ε) • q_c) (ε * r ^ 2 + w y₀) y₀,
      ellipticHessianMatrix_add hh_cd hq_smul_cd,
      ellipticHessianMatrix_smul (-ε) q_c y₀]
  have htr : (ellipticHessianMatrix φ y₀).trace = -2 * ε * (N : ℝ) := by
    rw [hhess, trace_add, trace_ellipticHessianMatrix_eq_zero_of_harmonicOnNhd hh_harm hy₀_ball,
      trace_smul, trace_ellipticHessianMatrix_norm_sub_sq, zero_add, smul_eq_mul]
    ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [htr] at hvisc
  nlinarith

/-- Any continuous viscosity solution `u` of `-tr(D² u) = 0` on an open subset `Ω ⊆ ℝ^N` (`1 ≤ N`)
is classically harmonic (`HarmonicOnNhd u Ω`) and smooth (`ContDiffOn ℝ ∞ u Ω`). -/
theorem harmonicOnNhd_of_isEllipticViscositySolutionOn_trace {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_visc : IsEllipticViscositySolutionOn Ω (fun _ _ _ M ↦ -M.trace) u) :
    HarmonicOnNhd u Ω ∧ ContDiffOn ℝ ∞ u Ω := by
  obtain ⟨hu_sub, hu_sup⟩ := isEllipticViscositySolutionOn_iff.mp hu_visc
  have hneg_sub : IsEllipticViscositySubsolutionOn Ω (fun _ _ _ M ↦ -M.trace) (-u) := by
    rw [isEllipticViscositySubsolutionOn_iff]
    intro y₀ hy₀ φ hφ htouch
    have ht' : TouchesFromBelow Ω u (-φ) y₀ := by
      rw [← neg_neg φ] at htouch
      exact touchesFromAbove_neg_iff.mp htouch
    have hφ_neg : ContDiffAt ℝ 2 (-φ) y₀ := hφ.neg
    have h := isEllipticViscositySupersolutionOn_iff.mp hu_sup hy₀ hφ_neg ht'
    rw [ellipticHessianMatrix_neg, trace_neg, neg_neg] at h
    linarith
  have hharm : HarmonicOnNhd u Ω := fun x₀ hx₀ ↦ by
    obtain ⟨R, hR, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    set r := R / 2
    have hr : 0 < r := half_pos hR
    have hcb_Ω : closedBall x₀ r ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hR)).trans hball_Ω
    obtain ⟨h, hh_harm, hh_cont, hh_eq⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hu_cont.mono (sphere_subset_closedBall.trans hcb_Ω))
    have hle1 : ∀ x ∈ closedBall x₀ r, u x ≤ h x :=
      subsolution_le_harmonic_on_closedBall hN hr hcb_Ω (hu_cont.mono hcb_Ω) hu_sub
        hh_harm hh_cont hh_eq
    have hle2 : ∀ x ∈ closedBall x₀ r, -u x ≤ -h x :=
      subsolution_le_harmonic_on_closedBall hN hr hcb_Ω (hu_cont.neg.mono hcb_Ω) hneg_sub
        hh_harm.neg hh_cont.neg (fun x hx ↦ by simp [hh_eq hx])
    have heq_nhds : h =ᶠ[𝓝 x₀] u := by
      filter_upwards [ball_mem_nhds x₀ hr] with x hx
      have hxcb := ball_subset_closedBall hx
      linarith [hle1 x hxcb, hle2 x hxcb]
    exact (harmonicAt_congr_nhds heq_nhds).mp (hh_harm x₀ (mem_ball_self hr))
  exact ⟨hharm, hharm.analyticOnNhd.contDiffOn hΩ.uniqueDiffOn⟩

/-- Quantitative interior regularity and first-order Taylor bound on concentric balls for bounded
viscosity solutions of `-isotropicBellmanOp cPos cNeg (D² u) = 0` on `ball 0 (3 / 4)` in `ℝ^N`
(`1 ≤ N`), with a universal constant `C_harm ≥ 1` depending only on `N`. -/
theorem exists_interior_taylor_bound_of_viscosity_bellman {N : ℕ} (hN : 1 ≤ N) :
    ∃ C_harm : ℝ, 1 ≤ C_harm ∧
      ∀ ⦃cPos cNeg : ℝ⦄, 0 < cPos → 0 < cNeg →
        ∀ ⦃u : EuclideanSpace ℝ (Fin N) → ℝ⦄,
          ContinuousOn u (ball 0 (3 / 4)) →
          (∀ x ∈ ball 0 (3 / 4), |u x| ≤ 1) →
          IsEllipticViscositySolutionOn (ball 0 (3 / 4))
            (fun _ _ _ M ↦ -isotropicBellmanOp cPos cNeg M) u →
          HarmonicOnNhd u (ball 0 (3 / 4)) ∧
            ContDiffOn ℝ ∞ u (ball 0 (3 / 4)) ∧
            |u 0| + ‖∇ u 0‖ ≤ C_harm ∧
            (∀ ρ ∈ Ioo (0 : ℝ) (9 / 16), ∀ x ∈ ball 0 ρ,
              |u x - (u 0 + ⟪∇ u 0, x⟫_ℝ)| ≤ C_harm * ρ ^ 2) ∧
            (∀ α ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) (9 / 16), ∀ x ∈ ball 0 ρ,
              |u x - (u 0 + ⟪∇ u 0, x⟫_ℝ)| ≤ C_harm * ρ ^ (1 + α)) ∧
            (∀ x ∈ closedBall 0 (9 / 16), ‖∇ u x‖ ≤ C_harm) ∧
            (∀ x ∈ closedBall 0 (9 / 16), ∀ y ∈ closedBall 0 (9 / 16),
              ‖∇ u x - ∇ u y‖ ≤ C_harm * ‖x - y‖) := by
  set L₁ : ℝ := 32 * 2 ^ N * (N : ℝ)
  set L₂ : ℝ := 16 * 2 ^ N * (N : ℝ) * L₁
  set C_harm : ℝ := 1 + L₂
  have hN_one : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have h2N_one : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hL₁_ge : 1 ≤ L₁ := by
    have : (1 : ℝ) ≤ 2 ^ N * (N : ℝ) := one_le_mul_of_one_le_of_one_le h2N_one hN_one
    dsimp [L₁]; linarith
  have hL₂_ge_L₁ : L₁ ≤ L₂ := by
    have : (1 : ℝ) ≤ 16 * (2 ^ N * (N : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 2 ^ N * (N : ℝ) := one_le_mul_of_one_le_of_one_le h2N_one hN_one
      linarith
    calc L₁ = 1 * L₁ := (one_mul L₁).symm
      _ ≤ (16 * (2 ^ N * (N : ℝ))) * L₁ := mul_le_mul_of_nonneg_right this (by linarith)
      _ = L₂ := by dsimp [L₂]; ring
  refine ⟨C_harm, by dsimp [C_harm]; linarith,
    fun {cPos cNeg} hcPos hcNeg {u} hu_cont hu_bdd hu_visc ↦ ?_⟩
  have hu_tr : IsEllipticViscositySolutionOn (ball 0 (3 / 4)) (fun _ _ _ M ↦ -M.trace) u :=
    (isEllipticViscositySolutionOn_neg_isotropicBellmanOp_iff hcPos hcNeg).mp hu_visc
  obtain ⟨hu_harm, hu_smooth⟩ :=
    harmonicOnNhd_of_isEllipticViscositySolutionOn_trace hN isOpen_ball hu_cont hu_tr
  have hgrad_L₁ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (21 / 32), ‖∇ u y‖ ≤ L₁ := by
    intro y hy
    have hcb_y : closedBall y (1 / 32) ⊆ ball 0 (3 / 4) := fun w hw ↦ by
      rw [mem_ball_zero_iff] at hy ⊢
      rw [mem_closedBall, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - y) y
      linarith
    have hlip : ∀ᶠ z in 𝓝 y, ‖u z - u y‖ ≤ L₁ * ‖z - y‖ := by
      filter_upwards [ball_mem_nhds y (by norm_num : (0 : ℝ) < 1 / 32)] with z hz
      have hcb_z : closedBall z (1 / 32) ⊆ ball 0 (3 / 4) := fun w hw ↦ by
        rw [mem_ball_zero_iff] at hy ⊢
        rw [mem_ball, dist_eq_norm] at hz
        rw [mem_closedBall, dist_eq_norm] at hw
        have h1 : ‖w - y‖ ≤ ‖w - z‖ + ‖z - y‖ := by simpa using norm_add_le (w - z) (z - y)
        have h2 : ‖w‖ ≤ ‖w - y‖ + ‖y‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - y) y
        linarith
      have h := (hu_harm.mono hcb_z).norm_sub_le_of_norm_le (hu_harm.mono hcb_y)
        (M := 1) (fun w hw ↦ by
          rcases hw with hw | hw
          · exact hu_bdd w (hcb_z (ball_subset_closedBall hw))
          · exact hu_bdd w (hcb_y (ball_subset_closedBall hw)))
        (by norm_num : (0 : ℝ) < 1 / 32)
      rw [finrank_euclideanSpace_fin, dist_eq_norm] at h
      calc ‖u z - u y‖
          ≤ 2 ^ N * (N : ℝ) * 1 * ‖z - y‖ / (1 / 32) := h
        _ = L₁ * ‖z - y‖ := by dsimp [L₁]; ring
    have hfderiv_le : ‖fderiv ℝ u y‖ ≤ L₁ := norm_fderiv_le_of_lip' ℝ (by linarith) hlip
    simpa [gradient] using hfderiv_le
  have hgrad_lip : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (9 / 16),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (9 / 16),
      ‖∇ u x - ∇ u y‖ ≤ L₂ * ‖x - y‖ := by
    intro x hx y hy
    have hcb_sub {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ closedBall 0 (9 / 16)) :
        closedBall w (1 / 16) ⊆ ball 0 (21 / 32) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by simpa [sub_add_cancel] using norm_add_le (z - w) w
      linarith
    have hball_21_sub : ball (0 : EuclideanSpace ℝ (Fin N)) (21 / 32) ⊆ ball 0 (3 / 4) :=
      ball_subset_ball (by norm_num)
    have h := (hu_harm.gradient.mono ((hcb_sub hx).trans hball_21_sub)).norm_sub_le_of_norm_le
      (hu_harm.gradient.mono ((hcb_sub hy).trans hball_21_sub))
      (M := L₁) (fun z hz ↦ by
        rcases hz with hz | hz
        · exact hgrad_L₁ z (hcb_sub hx (ball_subset_closedBall hz))
        · exact hgrad_L₁ z (hcb_sub hy (ball_subset_closedBall hz)))
      (by norm_num : (0 : ℝ) < 1 / 16)
    rw [finrank_euclideanSpace_fin, dist_eq_norm] at h
    calc ‖∇ u x - ∇ u y‖
        ≤ 2 ^ N * (N : ℝ) * L₁ * ‖x - y‖ / (1 / 16) := h
      _ = L₂ * ‖x - y‖ := by dsimp [L₂]; ring
  have h0_bound : |u 0| + ‖∇ u 0‖ ≤ C_harm := by
    have hu0 : |u 0| ≤ 1 := hu_bdd 0 (mem_ball_self (by norm_num))
    have hgrad0 : ‖∇ u 0‖ ≤ L₁ := hgrad_L₁ 0 (mem_ball_self (by norm_num))
    dsimp [C_harm]
    linarith
  have htaylor_sq : ∀ ρ ∈ Ioo (0 : ℝ) (9 / 16), ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ρ,
      |u x - (u 0 + ⟪∇ u 0, x⟫_ℝ)| ≤ C_harm * ρ ^ 2 := by
    intro ρ ⟨hρ_pos, hρ_hi⟩ x hx
    set R₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦ u w - (u 0 + ⟪∇ u 0, w⟫_ℝ)
    have hR₀_diff : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ρ,
        HasFDerivAt R₀ (innerSL ℝ (∇ u w - ∇ u 0)) w := fun w hw ↦ by
      have hw_34 : w ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4) :=
        ball_subset_ball (by linarith) hw
      have hu_w : HasGradientAt u (∇ u w) w :=
        ((hu_harm w hw_34).1.differentiableAt (by norm_num)).hasGradientAt
      have hlin_w : HasFDerivAt (fun z ↦ u 0 + ⟪∇ u 0, z⟫_ℝ)
          (0 + innerSL ℝ (∇ u 0)) w :=
        (hasFDerivAt_const (u 0) w).add (innerSL ℝ (∇ u 0)).hasFDerivAt
      refine (hu_w.hasFDerivAt.sub hlin_w).congr_fderiv ?_
      ext v
      simp only [sub_apply, zero_add, toDual_apply_apply, innerSL_apply_apply, inner_sub_left]
    have hmvt := (convex_ball (0 : EuclideanSpace ℝ (Fin N)) ρ).norm_image_sub_le_of_norm_fderiv_le
      (f := R₀) (C := L₂ * ρ)
      (fun w hw ↦ (hR₀_diff w hw).differentiableAt)
      (fun w hw ↦ by
        rw [(hR₀_diff w hw).fderiv, innerSL_apply_norm]
        have hw_cb : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (9 / 16) :=
          (ball_subset_ball hρ_hi.le hw) |> ball_subset_closedBall
        have h0_cb : (0 : EuclideanSpace ℝ (Fin N)) ∈ closedBall 0 (9 / 16) :=
          mem_closedBall_self (by norm_num)
        have hw_norm : ‖w‖ ≤ ρ := (mem_ball_zero_iff.mp hw).le
        calc ‖∇ u w - ∇ u 0‖
            ≤ L₂ * ‖w - 0‖ := hgrad_lip w hw_cb 0 h0_cb
          _ ≤ L₂ * ρ := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hw_norm (by linarith))
      (mem_ball_self hρ_pos) hx
    have hx_norm : ‖x - 0‖ ≤ ρ := by rw [sub_zero]; exact (mem_ball_zero_iff.mp hx).le
    have hR₀_zero : R₀ 0 = 0 := by simp [R₀]
    calc |u x - (u 0 + ⟪∇ u 0, x⟫_ℝ)|
        = ‖R₀ x - R₀ 0‖ := by rw [hR₀_zero, sub_zero, Real.norm_eq_abs]
      _ ≤ (L₂ * ρ) * ‖x - 0‖ := hmvt
      _ ≤ (L₂ * ρ) * ρ := mul_le_mul_of_nonneg_left hx_norm (by positivity)
      _ = L₂ * ρ ^ 2 := by ring
      _ ≤ C_harm * ρ ^ 2 := by dsimp [C_harm]; nlinarith [sq_nonneg ρ]
  have htaylor_alpha : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) (9 / 16),
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ρ,
      |u x - (u 0 + ⟪∇ u 0, x⟫_ℝ)| ≤ C_harm * ρ ^ (1 + α) := by
    intro α ⟨_, hα_hi⟩ ρ hρ x hx
    have hρ_pos : 0 < ρ := hρ.1
    have hρ_le_one : ρ ≤ 1 := by linarith [hρ.2]
    have hpow : ρ ^ 2 ≤ ρ ^ (1 + α) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le_one (by linarith)
    exact (htaylor_sq ρ hρ x hx).trans
      (mul_le_mul_of_nonneg_left hpow (by dsimp [C_harm]; linarith))
  refine ⟨hu_harm, hu_smooth, h0_bound, htaylor_sq, htaylor_alpha,
    fun x hx ↦ (hgrad_L₁ x ?_).trans (hL₂_ge_L₁.trans (by dsimp [C_harm]; linarith)),
    fun x hx y hy ↦ (hgrad_lip x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_harm]; linarith) (norm_nonneg _))⟩
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_ball_zero_iff]
  linarith

end ViscosityHarmonic

/-! ### Section 3: Benchmark witnesses -/

section BenchmarkWitnesses

/-- Positive witness: the coordinate linear function `x ↦ x 0` on `EuclideanSpace ℝ (Fin 1)` is a
viscosity solution of `-isotropicBellmanOp 1 2 (D² u) = 0` on `Set.univ`. -/
theorem fin1_coord_isEllipticViscositySolutionOn_isotropicBellmanOp :
    IsEllipticViscositySolutionOn Set.univ
      (fun _ _ _ M ↦ -isotropicBellmanOp 1 2 M)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  rw [isEllipticViscositySolutionOn_neg_isotropicBellmanOp_iff zero_lt_one zero_lt_two]
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have hL_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = L := by
    ext x; simp [L, EuclideanSpace.inner_single_left]
  rw [hL_eq, isEllipticViscositySolutionOn_iff_classical isOpen_univ
    (fun _ _ _ _ {M N} _ _ hle ↦ neg_le_neg (by
      have hpsd : (N - M).PosSemidef := Matrix.le_iff.mp hle
      linarith [hpsd.trace_nonneg, trace_sub N M]))
    (fun _ _ ↦ L.contDiff.contDiffAt)]
  intro y _
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ L z) = fun _ ↦ L :=
    funext fun _ ↦ L.fderiv
  have hhess : ellipticHessianMatrix L y = 0 := by
    ext i j
    simp [ellipticHessianMatrix_apply, hf1, fderiv_const_apply]
  simp [hhess]

/-- Negative witness: the strict quadratic paraboloid `x ↦ ‖x‖²` on `EuclideanSpace ℝ (Fin 1)` is
not a viscosity supersolution of `-isotropicBellmanOp 1 2 (D² u) = 0` on `ball 0 1`. -/
theorem fin1_norm_sq_not_isEllipticViscositySupersolutionOn_isotropicBellmanOp :
    ¬IsEllipticViscositySupersolutionOn (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun _ _ _ M ↦ -isotropicBellmanOp 1 2 M)
      (fun x ↦ ‖x‖ ^ 2) := by
  intro hsup
  set q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hq_cd : ContDiffAt ℝ 2 q 0 := (contDiff_norm_sq ℝ).contDiffAt
  have htouch : TouchesFromBelow (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) q q 0 :=
    touchesFromBelow_iff.mpr ⟨rfl, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩
  have hvisc := isEllipticViscositySupersolutionOn_iff.mp hsup
    (mem_ball_self zero_lt_one) hq_cd htouch
  have htr : (ellipticHessianMatrix q 0).trace = 2 := by
    have hq_sub : q = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x - 0‖ ^ 2 := by ext x; simp [q]
    rw [hq_sub, trace_ellipticHessianMatrix_norm_sub_sq]
    norm_num
  rw [isotropicBellmanOp_of_trace_nonneg (by linarith : 0 ≤ (ellipticHessianMatrix q 0).trace),
    htr] at hvisc
  norm_num at hvisc

end BenchmarkWitnesses

end EllipticRegularity
