/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.DivergenceFree
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.MeasureTheory.Function.L2Space
import PaperLib.Analysis.PDE.AvellanedaLin.Regularity
import TauCeti.Analysis.Fourier.Monomial

/-!
# Nguetseng–Allaire Two-Scale Convergence, Periodic Correctors, and Avellaneda–Lin Regularity

Under standard Lean axioms, this module develops periodic elliptic cell correctors and `A_hom`,
Voigt–Reuss bounds, Nguetseng–Allaire two-scale convergence and quantitative corrector rates,
Avellaneda–Lin uniform interior Lipschitz regularity, and the exact 1D harmonic-mean formula.

## Main definitions

* `EllipticHomogenization.PeriodicEllipticMatrix`: uniformly elliptic
  `ℤ^d`-periodic measurable conductivity matrix field on `UnitAddTorus (Fin d)`.
* `EllipticHomogenization.periodicCellBilin`: coercive cell bilinear form on
  `UnitAddTorus.periodicZeroMeanSubspace d 1 1`.
* `EllipticHomogenization.periodicDirectionalCorrector`,
  `EllipticHomogenization.periodicCellCorrector`: Lax–Milgram cell correctors.
* `EllipticHomogenization.periodicHomogenizedMatrix`: homogenized tensor `A_hom`.
* `EllipticHomogenization.periodicRescale`,
  `EllipticHomogenization.TendstoTwoScaleOn`: fast torus rescaling and two-scale
  convergence.
* `EllipticHomogenization.periodicAntideriv1D`: explicit 1D Fourier antiderivative.

## Main results

* `EllipticHomogenization.existsUnique_periodicDirectionalCorrector`,
  `EllipticHomogenization.existsUnique_periodicCellCorrector`: well-posedness of the
  periodic cell problem.
* `EllipticHomogenization.periodicHomogenizedMatrix_elliptic_lower`,
  `EllipticHomogenization.periodicHomogenizedMatrix_isSymm`,
  `EllipticHomogenization.periodicHomogenizedMatrix_dirichlet_principle`,
  `EllipticHomogenization.periodicHomogenizedMatrix_voigt_upper`,
  `EllipticHomogenization.periodicHomogenizedMatrix_reuss_lower`: symmetry, Dirichlet
  principle, and Voigt–Reuss bounds.
* `EllipticHomogenization.periodic_homogenization_corrector_rate`: quantitative
  `O(ε^{1/2})` and `O(ε)` Dirichlet corrector error rates.
* `EllipticHomogenization.avellaneda_lin_periodic_lipschitz_estimate`,
  `EllipticHomogenization.avellaneda_lin_rescaled_ball_lipschitz`: Avellaneda–Lin
  uniform interior Lipschitz and oscillation estimates.
* `EllipticHomogenization.periodicHomogenizedMatrix_dim_one_apply`: exact 1D
  harmonic-mean homogenization formula.

## References

* A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  AMS Chelsea Publishing, 2011 (DOI: `10.1090/chel/374`).
* V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer, 1994 (DOI: `10.1007/978-3-642-84659-5`).
* G. Nguetseng, *A general convergence result for a functional related to the theory of
  homogenization*, SIAM J. Math. Anal. 20 (1989), 608–623 (DOI: `10.1137/0520043`).
* G. Allaire, *Homogenization and two-scale convergence*, SIAM J. Math. Anal. 23 (1992),
  1482–1518 (DOI: `10.1137/0523084`).
* M. Avellaneda and F.-H. Lin, *Compactness methods in the theory of homogenization*, Comm. Pure
  Appl. Math. 40 (1987), 803–847 (DOI: `10.1002/cpa.3160400607`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

namespace EllipticHomogenization

local instance instFactOnePosHomog : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev boxMeas (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  UnitAddTorus.periodicBoxMeasure d (1 : ℝ)

private abbrev ZMSub (d : ℕ) := UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1

private abbrev pGrad (d : ℕ) := UnitAddTorus.periodicGradL2 d (1 : ℝ)

/-! ### 1. Periodic Elliptic Matrices, Lax–Milgram Cell Correctors, and `A_hom` -/

section PeriodicCorrector

/-- Carrier for a measurable uniformly elliptic `ℤ^d`-periodic matrix field on
`UnitAddTorus (Fin d)` with lower ellipticity constant `lam > 0` and upper bound `Lam`. -/
@[ext]
structure PeriodicEllipticMatrix (d : ℕ) where
  /-- Measurable `ℤ^d`-periodic conductivity matrix field on `UnitAddTorus (Fin d)`. -/
  toFun : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ
  /-- Lower uniform ellipticity constant `0 < lam`. -/
  lam : ℝ
  /-- Upper uniform boundedness constant `lam ≤ Lam`. -/
  Lam : ℝ
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  measurable_entry : ∀ i j : Fin d, Measurable fun y ↦ toFun y i j
  elliptic_lower : ∀ (y : UnitAddTorus (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)),
    lam * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (toFun y) ξ, ξ⟫_ℝ
  elliptic_upper : ∀ (y : UnitAddTorus (Fin d)) (ξ η : EuclideanSpace ℝ (Fin d)),
    |⟪Matrix.toEuclideanLin (toFun y) ξ, η⟫_ℝ| ≤ Lam * ‖ξ‖ * ‖η‖

instance {d : ℕ} :
    CoeFun (PeriodicEllipticMatrix d) (fun _ ↦ UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) :=
  ⟨PeriodicEllipticMatrix.toFun⟩

@[simp]
theorem PeriodicEllipticMatrix.coe_mk {d : ℕ}
    (toFun : UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) (lam Lam : ℝ)
    (hpos : 0 < lam) (hle : lam ≤ Lam) (hm : ∀ i j : Fin d, Measurable fun y ↦ toFun y i j)
    (hlo : ∀ y ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (toFun y) ξ, ξ⟫_ℝ)
    (hhi : ∀ y ξ η, |⟪Matrix.toEuclideanLin (toFun y) ξ, η⟫_ℝ| ≤ Lam * ‖ξ‖ * ‖η‖) :
    ((⟨toFun, lam, Lam, hpos, hle, hm, hlo, hhi⟩ : PeriodicEllipticMatrix d) :
      UnitAddTorus (Fin d) → Matrix (Fin d) (Fin d) ℝ) = toFun := rfl

/-- Strict positivity `0 < A.Lam` of the upper ellipticity constant. -/
theorem PeriodicEllipticMatrix.Lam_pos {d : ℕ} (A : PeriodicEllipticMatrix d) : 0 < A.Lam :=
  A.lam_pos.trans_le A.lam_le_Lam

private lemma toEuclideanLin_one_apply {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) ξ = ξ := by
  ext i; change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) i = ξ i; rw [Matrix.one_mulVec]

private lemma toEuclideanLin_mul_apply {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) ξ = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N ξ) := by
  ext i; change ((M * N) *ᵥ ξ.ofLp) i = (M *ᵥ (N *ᵥ ξ.ofLp)) i; rw [Matrix.mulVec_mulVec]

/-- Canonical identity inhabitant of `PeriodicEllipticMatrix d`. -/
def identityPeriodicEllipticMatrix (d : ℕ) : PeriodicEllipticMatrix d where
  toFun _ := 1
  lam := 1
  Lam := 1
  lam_pos := zero_lt_one
  lam_le_Lam := le_rfl
  measurable_entry _ _ := measurable_const
  elliptic_lower _ ξ := by rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, one_mul]
  elliptic_upper _ ξ η := by
    rw [toEuclideanLin_one_apply, one_mul]; exact abs_real_inner_le_norm ξ η

instance {d : ℕ} : Inhabited (PeriodicEllipticMatrix d) := ⟨identityPeriodicEllipticMatrix d⟩

private lemma inner_toEuclideanLin_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin M ξ, η⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, M i j * ξ j * η i := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change η i * (M *ᵥ ξ.ofLp) i = _; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_single_one {d : ℕ} (j : Fin d) :
    ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]

/-- Entrywise bound `|A y i j| ≤ A.Lam` for every `PeriodicEllipticMatrix d`. -/
theorem PeriodicEllipticMatrix.abs_entry_le {d : ℕ} (A : PeriodicEllipticMatrix d)
    (y : UnitAddTorus (Fin d)) (i j : Fin d) : |A y i j| ≤ A.Lam := by
  have h := A.elliptic_upper y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  rw [norm_single_one j, norm_single_one i, mul_one, mul_one, inner_toEuclideanLin_eq_sum] at h
  simpa [EuclideanSpace.single] using h

private lemma aestronglyMeasurable_flux_inner {d : ℕ} (A : PeriodicEllipticMatrix d)
    {F G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : AEStronglyMeasurable F (boxMeas d)) (hG : AEStronglyMeasurable G (boxMeas d)) :
    AEStronglyMeasurable (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ) (boxMeas d) := by
  rw [funext fun y ↦ inner_toEuclideanLin_eq_sum (A y) (F y) (G y)]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact ((A.measurable_entry i j).aestronglyMeasurable.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable hF)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hG)

private lemma integrable_norm_sq_L2 {d : ℕ}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    Integrable (fun y ↦ ‖F y‖ ^ 2) (boxMeas d) := (Lp.memLp F).norm.integrable_sq

private lemma integral_norm_sq_L2 {d : ℕ}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    (∫ y, ‖F y‖ ^ 2 ∂(boxMeas d)) = ‖F‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℝ) F F; rw [real_inner_self_eq_norm_sq] at h
  exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)).trans h.symm

private lemma integrable_flux_of_memLp {d : ℕ} (A : PeriodicEllipticMatrix d)
    {f g : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (boxMeas d)) (hg : MemLp g 2 (boxMeas d)) :
    Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (f y), g y⟫_ℝ) (boxMeas d) := by
  refine ((hf.norm.integrable_sq.add hg.norm.integrable_sq).const_mul (A.Lam / 2)).mono'
    (aestronglyMeasurable_flux_inner A hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  change ‖⟪Matrix.toEuclideanLin (A y) (f y), g y⟫_ℝ‖ ≤ (A.Lam / 2) * (‖f y‖ ^ 2 + ‖g y‖ ^ 2)
  rw [Real.norm_eq_abs]
  calc |⟪Matrix.toEuclideanLin (A y) (f y), g y⟫_ℝ|
      ≤ A.Lam * ‖f y‖ * ‖g y‖ := A.elliptic_upper y (f y) (g y)
    _ = (A.Lam / 2) * (2 * ‖f y‖ * ‖g y‖) := by ring
    _ ≤ (A.Lam / 2) * (‖f y‖ ^ 2 + ‖g y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖f y‖ ‖g y‖)
          (div_nonneg A.Lam_pos.le zero_le_two)

private lemma integrable_flux_L2 {d : ℕ} (A : PeriodicEllipticMatrix d)
    (F G : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ) (boxMeas d) :=
  integrable_flux_of_memLp A (Lp.memLp F) (Lp.memLp G)

private lemma memLp_const_add_L2 {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d))
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    MemLp (fun y ↦ ξ + F y) 2 (boxMeas d) :=
  (memLp_const ξ).add (Lp.memLp F)

private lemma integrable_inner_L2_const {d : ℕ}
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ ⟪F y, ξ⟫_ℝ) (boxMeas d) := by
  have h := integrable_flux_of_memLp (identityPeriodicEllipticMatrix d) (Lp.memLp F) (memLp_const ξ)
  exact h.congr (Eventually.of_forall fun y ↦ by
    change ⟪Matrix.toEuclideanLin 1 (F y), ξ⟫_ℝ = ⟪F y, ξ⟫_ℝ
    rw [toEuclideanLin_one_apply])

private lemma abs_integral_flux_L2_le {d : ℕ} (A : PeriodicEllipticMatrix d)
    (F G : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
    |∫ y, ⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ ∂(boxMeas d)| ≤ A.Lam * ‖F‖ * ‖G‖ := by
  rcases eq_or_lt_of_le (norm_nonneg F) with hF0 | hF_pos
  · obtain rfl : F = 0 := norm_eq_zero.mp hF0.symm
    have hae : (fun y ↦ ⟪Matrix.toEuclideanLin (A y)
        ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) y), G y⟫_ℝ) =ᵐ[boxMeas d]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)] with y hy
      rw [hy, Pi.zero_apply, map_zero, inner_zero_left]
    rw [integral_congr_ae hae, integral_const, smul_zero, abs_zero, norm_zero]; simp
  rcases eq_or_lt_of_le (norm_nonneg G) with hG0 | hG_pos
  · obtain rfl : G = 0 := norm_eq_zero.mp hG0.symm
    have hae : (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (F y),
        ((0 : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) y)⟫_ℝ) =ᵐ[boxMeas d]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)] with y hy
      rw [hy, Pi.zero_apply, inner_zero_right]
    rw [integral_congr_ae hae, integral_const, smul_zero, abs_zero, norm_zero]; simp
  let α : ℝ := ‖G‖ / ‖F‖
  have hα_pos : 0 < α := div_pos hG_pos hF_pos
  have hdom : Integrable (fun y ↦ (A.Lam / 2) * (α * ‖F y‖ ^ 2 + α⁻¹ * ‖G y‖ ^ 2)) (boxMeas d) :=
    (((integrable_norm_sq_L2 F).const_mul α).add
      ((integrable_norm_sq_L2 G).const_mul α⁻¹)).const_mul (A.Lam / 2)
  have hpt : ∀ y, |⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ| ≤
      (A.Lam / 2) * (α * ‖F y‖ ^ 2 + α⁻¹ * ‖G y‖ ^ 2) := fun y ↦ by
    have hs1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα_pos.le
    have hs2 : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hs1]
    have hs12 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne'
    have hyoung : 2 * ‖F y‖ * ‖G y‖ ≤ α * ‖F y‖ ^ 2 + α⁻¹ * ‖G y‖ ^ 2 := by
      have hexp : (Real.sqrt α * ‖F y‖ - (Real.sqrt α)⁻¹ * ‖G y‖) ^ 2 =
          α * ‖F y‖ ^ 2 - 2 * ‖F y‖ * ‖G y‖ + α⁻¹ * ‖G y‖ ^ 2 := by
        calc (Real.sqrt α * ‖F y‖ - (Real.sqrt α)⁻¹ * ‖G y‖) ^ 2
            = (Real.sqrt α) ^ 2 * ‖F y‖ ^ 2 - 2 * (Real.sqrt α * (Real.sqrt α)⁻¹) *
                ‖F y‖ * ‖G y‖ + ((Real.sqrt α)⁻¹) ^ 2 * ‖G y‖ ^ 2 := by ring
          _ = α * ‖F y‖ ^ 2 - 2 * ‖F y‖ * ‖G y‖ + α⁻¹ * ‖G y‖ ^ 2 := by
                rw [hs1, hs2, hs12, mul_one]
      linarith [sq_nonneg (Real.sqrt α * ‖F y‖ - (Real.sqrt α)⁻¹ * ‖G y‖)]
    calc |⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ|
        ≤ A.Lam * ‖F y‖ * ‖G y‖ := A.elliptic_upper y (F y) (G y)
      _ = (A.Lam / 2) * (2 * ‖F y‖ * ‖G y‖) := by ring
      _ ≤ (A.Lam / 2) * (α * ‖F y‖ ^ 2 + α⁻¹ * ‖G y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung (div_nonneg A.Lam_pos.le zero_le_two)
  calc |∫ y, ⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ ∂(boxMeas d)|
      ≤ ∫ y, |⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ| ∂(boxMeas d) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, (A.Lam / 2) * (α * ‖F y‖ ^ 2 + α⁻¹ * ‖G y‖ ^ 2) ∂(boxMeas d) :=
        integral_mono (integrable_flux_L2 A F G).abs hdom hpt
    _ = (A.Lam / 2) * (α * ‖F‖ ^ 2 + α⁻¹ * ‖G‖ ^ 2) := by
        rw [integral_const_mul, integral_add ((integrable_norm_sq_L2 F).const_mul α)
            ((integrable_norm_sq_L2 G).const_mul α⁻¹),
          integral_const_mul, integral_const_mul, integral_norm_sq_L2 F, integral_norm_sq_L2 G]
    _ = A.Lam * ‖F‖ * ‖G‖ := by dsimp only [α]; field_simp [hF_pos.ne', hG_pos.ne']; ring

/-- Every periodic Sobolev gradient has zero integral over the unit torus. -/
theorem integral_periodicGradL2_coord_eq_zero {d : ℕ}
    (u : UnitAddTorus.PeriodicSobolev d (1 : ℝ) 1) (j : Fin d) :
    (∫ y, (UnitAddTorus.periodicGradL2 d 1 u y) j
      ∂(UnitAddTorus.periodicBoxMeasure d 1)) = 0 := by
  have hzm : UnitAddTorus.IsPeriodicZeroMean (UnitAddTorus.periodicPartialDerivL2 d (1 : ℝ) j u) :=
    by
    rw [UnitAddTorus.periodicPartialDerivL2_apply]
    exact UnitAddTorus.isPeriodicZeroMean_periodicPartialDeriv (L := 1) (m := 0) j u
  have hmean := UnitAddTorus.periodicMean_eq_inv_mul_integral zero_lt_one
    (UnitAddTorus.periodicPartialDerivL2 d (1 : ℝ) j u)
  rw [(UnitAddTorus.isPeriodicZeroMean_def _).mp hzm, one_pow, inv_one, one_mul] at hmean
  exact (integral_congr_ae ((UnitAddTorus.periodicGradL2_apply_ae u).mono fun y hy ↦ hy j)).trans
    hmean.symm

/-- Orthogonality of periodic gradients against constant vectors on `UnitAddTorus (Fin d)`. -/
theorem integral_inner_periodicGradL2_const_eq_zero {d : ℕ}
    (u : UnitAddTorus.PeriodicSobolev d (1 : ℝ) 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ y, ⟪UnitAddTorus.periodicGradL2 d 1 u y, ξ⟫_ℝ
      ∂(UnitAddTorus.periodicBoxMeasure d 1)) = 0 := by
  have hae : (fun y ↦ ⟪pGrad d u y, ξ⟫_ℝ) =ᵐ[boxMeas d]
      fun y ↦ ∑ j : Fin d, ξ j * (UnitAddTorus.periodicPartialDerivL2 d 1 j u y) := by
    filter_upwards [UnitAddTorus.periodicGradL2_apply_ae u] with y hy
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hy j]; simp [RCLike.inner_apply]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun j _ ↦
    ((Lp.memLp (UnitAddTorus.periodicPartialDerivL2 d 1 j u)).integrable one_le_two).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0' : (∫ y, UnitAddTorus.periodicPartialDerivL2 d 1 j u y ∂(boxMeas d)) = 0 :=
    (integral_congr_ae ((UnitAddTorus.periodicGradL2_apply_ae u).mono fun y hy ↦
      (hy j).symm)).trans (integral_periodicGradL2_coord_eq_zero u j)
  rw [integral_const_mul, h0', mul_zero]

private def fluxBilinL2 {d : ℕ} (A : PeriodicEllipticMatrix d) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun F ↦
        { toFun := fun G ↦ ∫ y, ⟪Matrix.toEuclideanLin (A y) (F y), G y⟫_ℝ ∂(boxMeas d)
          map_add' := fun G₁ G₂ ↦ (integral_congr_ae ((Lp.coeFn_add G₁ G₂).mono fun y hy ↦ by
            rw [hy, Pi.add_apply, inner_add_right])).trans
            (integral_add (integrable_flux_L2 A F G₁) (integrable_flux_L2 A F G₂))
          map_smul' := fun c G ↦ by
            rw [RingHom.id_apply, smul_eq_mul]
            exact (integral_congr_ae ((Lp.coeFn_smul c G).mono fun y hy ↦ by
              rw [hy, Pi.smul_apply, real_inner_smul_right])).trans (integral_const_mul c _) }
      map_add' := fun F₁ F₂ ↦ by
        ext G; exact (integral_congr_ae ((Lp.coeFn_add F₁ F₂).mono fun y hy ↦ by
          rw [hy, Pi.add_apply, map_add, inner_add_left])).trans
          (integral_add (integrable_flux_L2 A F₁ G) (integrable_flux_L2 A F₂ G))
      map_smul' := fun c F ↦ by
        ext G; exact (integral_congr_ae ((Lp.coeFn_smul c F).mono fun y hy ↦ by
          rw [hy, Pi.smul_apply, map_smul, real_inner_smul_left])).trans (integral_const_mul c _) }
    A.Lam fun F G ↦ by rw [Real.norm_eq_abs]; exact abs_integral_flux_L2_le A F G

private def zmGradCLM (d : ℕ) : ZMSub d →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d) :=
  (pGrad d).comp (ZMSub d).subtypeL

/-- Continuous bilinear form `(u, v) ↦ ∫_{𝕋^d} ⟪A(y) ∇u(y), ∇v(y)⟫ dy` on `H¹_per,0(𝕋^d)`. -/
def periodicCellBilin {d : ℕ} (A : PeriodicEllipticMatrix d) :
    UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1 →L[ℝ]
      UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1 →L[ℝ] ℝ :=
  ((fluxBilinL2 A).flip.comp (zmGradCLM d)).flip.comp (zmGradCLM d)

@[simp]
theorem periodicCellBilin_apply {d : ℕ} (A : PeriodicEllipticMatrix d)
    (u v : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1) :
    periodicCellBilin A u v =
      ∫ y, ⟪Matrix.toEuclideanLin (A y) (UnitAddTorus.periodicGradL2 d 1 u.1 y),
        UnitAddTorus.periodicGradL2 d 1 v.1 y⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1) := by
  rw [periodicCellBilin]; rfl

/-- Coercivity of `periodicCellBilin A` via the periodic Poincaré inequality. -/
theorem isCoercive_periodicCellBilin {d : ℕ} (A : PeriodicEllipticMatrix d) :
    IsCoercive (periodicCellBilin A) := by
  have hpi_pos : 0 < (2 * Real.pi) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  refine ⟨A.lam / (1 + 1 / (2 * Real.pi) ^ 2), div_pos A.lam_pos (by positivity), fun u ↦ ?_⟩
  have hpoinc := UnitAddTorus.periodicPoincare_zeroMeanSubspace (d := d) (L := 1) u
  rw [div_one, ← Submodule.norm_coe, UnitAddTorus.coe_periodicZeroMeanToL2] at hpoinc
  have hL2_le : ‖UnitAddTorus.PeriodicSobolev.toL2 u.1‖ ^ 2 ≤
      (1 / (2 * Real.pi) ^ 2) * ‖pGrad d u.1‖ ^ 2 := by rwa [one_div, le_inv_mul_iff₀ hpi_pos]
  have hu_norm : ‖u‖ ^ 2 ≤ (1 + 1 / (2 * Real.pi) ^ 2) * ‖pGrad d u.1‖ ^ 2 := by
    change ‖u.1‖ ^ 2 ≤ _; rw [UnitAddTorus.norm_sq_one_eq_L2_add_norm_sq_periodicGradL2]; linarith
  have hgrad_le : A.lam * ‖pGrad d u.1‖ ^ 2 ≤ periodicCellBilin A u u := by
    rw [periodicCellBilin_apply, ← integral_norm_sq_L2 (pGrad d u.1), ← integral_const_mul]
    exact integral_mono ((integrable_norm_sq_L2 _).const_mul A.lam)
      (integrable_flux_L2 A _ _) fun y ↦ A.elliptic_lower y _
  rw [show A.lam / (1 + 1 / (2 * Real.pi) ^ 2) * ‖u‖ * ‖u‖ =
      (A.lam * ‖u‖ ^ 2) / (1 + 1 / (2 * Real.pi) ^ 2) by ring, div_le_iff₀ (by positivity)]
  calc A.lam * ‖u‖ ^ 2
      ≤ A.lam * ((1 + 1 / (2 * Real.pi) ^ 2) * ‖pGrad d u.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu_norm A.lam_pos.le
    _ = (A.lam * ‖pGrad d u.1‖ ^ 2) * (1 + 1 / (2 * Real.pi) ^ 2) := by ring
    _ ≤ periodicCellBilin A u u * (1 + 1 / (2 * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_right hgrad_le (by positivity)

private def constToL2CLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ (memLp_const (p := 2) (μ := boxMeas d) ξ).toLp (fun _ ↦ ξ)
      map_add' := fun ξ₁ ξ₂ ↦ MemLp.toLp_add
        (memLp_const (p := 2) (μ := boxMeas d) ξ₁) (memLp_const (p := 2) (μ := boxMeas d) ξ₂)
      map_smul' := fun c ξ ↦ by
        rw [RingHom.id_apply]
        exact MemLp.toLp_const_smul c (memLp_const (p := 2) (μ := boxMeas d) ξ) }
    1 fun ξ ↦ by
      rw [one_mul]
      change ‖(memLp_const (p := 2) (μ := boxMeas d) ξ).toLp (fun _ ↦ ξ)‖ ≤ ‖ξ‖
      have hsq : ‖(memLp_const (p := 2) (μ := boxMeas d) ξ).toLp (fun _ ↦ ξ)‖ ^ 2 = ‖ξ‖ ^ 2 := by
        have hae_sq :
            (fun y ↦ ‖(memLp_const (p := 2) (μ := boxMeas d) ξ).toLp (fun _ ↦ ξ) y‖ ^ 2)
              =ᵐ[boxMeas d] fun _ ↦ ‖ξ‖ ^ 2 :=
          (memLp_const (p := 2) (μ := boxMeas d) ξ).coeFn_toLp.mono fun _ hy ↦ by
            dsimp only; rw [hy]
        rw [← integral_norm_sq_L2, integral_congr_ae hae_sq, integral_const,
          UnitAddTorus.periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul]
      exact le_of_sq_le_sq hsq.le (norm_nonneg ξ)

private def periodicCellForcing {d : ℕ} (A : PeriodicEllipticMatrix d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (ZMSub d) :=
  -(((fluxBilinL2 A).flip.comp (zmGradCLM d)).flip.comp (constToL2CLM d))

private lemma periodicCellForcing_apply {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ : EuclideanSpace ℝ (Fin d)) (v : ZMSub d) :
    periodicCellForcing A ξ v =
      -∫ y, ⟪Matrix.toEuclideanLin (A y) ξ, pGrad d v.1 y⟫_ℝ ∂(boxMeas d) := by
  have hcoe : constToL2CLM d ξ = (memLp_const (p := 2) (μ := boxMeas d) ξ).toLp (fun _ ↦ ξ) := rfl
  change -(∫ y, ⟪Matrix.toEuclideanLin (A y) (constToL2CLM d ξ y), pGrad d v.1 y⟫_ℝ ∂(boxMeas d)) =
    -∫ y, ⟪Matrix.toEuclideanLin (A y) ξ, pGrad d v.1 y⟫_ℝ ∂(boxMeas d)
  rw [hcoe]
  congr 1
  exact integral_congr_ae ((memLp_const (p := 2) (μ := boxMeas d) ξ).coeFn_toLp.mono fun _ hy ↦ by
    dsimp only; rw [hy])

/-- Continuous linear directional periodic cell corrector operator via Lax–Milgram. -/
def periodicDirectionalCorrector {d : ℕ} (A : PeriodicEllipticMatrix d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1 :=
  (isCoercive_periodicCellBilin A).solutionOfFunctional.comp (periodicCellForcing A)

/-- The `j`-th coordinate periodic cell corrector `χ_j ∈ H¹_per,0(𝕋^d)`. -/
def periodicCellCorrector {d : ℕ} (A : PeriodicEllipticMatrix d) (j : Fin d) :
    UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1 :=
  periodicDirectionalCorrector A (EuclideanSpace.single j 1)

/-- Variational equation satisfied by `periodicDirectionalCorrector A ξ`. -/
theorem periodicDirectionalCorrector_eq {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ : EuclideanSpace ℝ (Fin d)) (v : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1) :
    (∫ y, ⟪Matrix.toEuclideanLin (A y)
        (ξ + UnitAddTorus.periodicGradL2 d 1 (periodicDirectionalCorrector A ξ).1 y),
      UnitAddTorus.periodicGradL2 d 1 v.1 y⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1)) = 0 := by
  have hsol : periodicCellBilin A (periodicDirectionalCorrector A ξ) v =
      periodicCellForcing A ξ v := by
    dsimp only [periodicDirectionalCorrector, ContinuousLinearMap.comp_apply]
    exact (isCoercive_periodicCellBilin A).apply_solutionOfFunctional_eq (periodicCellForcing A ξ) v
  rw [periodicCellBilin_apply, periodicCellForcing_apply] at hsol
  have hsplit : (fun y ↦ ⟪Matrix.toEuclideanLin (A y)
        (ξ + pGrad d (periodicDirectionalCorrector A ξ).1 y), pGrad d v.1 y⟫_ℝ) =
      fun y ↦ ⟪Matrix.toEuclideanLin (A y) ξ, pGrad d v.1 y⟫_ℝ +
        ⟪Matrix.toEuclideanLin (A y) (pGrad d (periodicDirectionalCorrector A ξ).1 y),
          pGrad d v.1 y⟫_ℝ := by ext y; rw [map_add, inner_add_left]
  rw [hsplit, integral_add (integrable_flux_of_memLp A (memLp_const ξ) (Lp.memLp (pGrad d v.1)))
    (integrable_flux_L2 A (pGrad d (periodicDirectionalCorrector A ξ).1) (pGrad d v.1))]
  linarith

/-- Existence and uniqueness of the zero-mean directional cell corrector `χ_ξ`. -/
theorem existsUnique_periodicDirectionalCorrector {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃! χ : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1,
      ∀ v : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1,
        (∫ y, ⟪Matrix.toEuclideanLin (A y) (ξ + UnitAddTorus.periodicGradL2 d 1 χ.1 y),
          UnitAddTorus.periodicGradL2 d 1 v.1 y⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1)) = 0 := by
  refine ⟨periodicDirectionalCorrector A ξ, periodicDirectionalCorrector_eq A ξ, fun χ hχ ↦ ?_⟩
  dsimp only [periodicDirectionalCorrector, ContinuousLinearMap.comp_apply]
  refine (isCoercive_periodicCellBilin A).eq_solutionOfFunctional fun v ↦ ?_
  have hv := hχ v
  have hsplit : (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y), pGrad d v.1 y⟫_ℝ) =
      fun y ↦ ⟪Matrix.toEuclideanLin (A y) ξ, pGrad d v.1 y⟫_ℝ +
        ⟪Matrix.toEuclideanLin (A y) (pGrad d χ.1 y), pGrad d v.1 y⟫_ℝ := by
    ext y; rw [map_add, inner_add_left]
  rw [hsplit, integral_add (integrable_flux_of_memLp A (memLp_const ξ) (Lp.memLp (pGrad d v.1)))
    (integrable_flux_L2 A (pGrad d χ.1) (pGrad d v.1))] at hv
  rw [periodicCellBilin_apply, periodicCellForcing_apply]; linarith

/-- Existence and uniqueness of the `j`-th coordinate periodic cell corrector `χ_j`. -/
theorem existsUnique_periodicCellCorrector {d : ℕ} (A : PeriodicEllipticMatrix d) (j : Fin d) :
    ∃! χ : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1,
      ∀ v : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1,
        (∫ y, ⟪Matrix.toEuclideanLin (A y)
            (EuclideanSpace.single j 1 + UnitAddTorus.periodicGradL2 d 1 χ.1 y),
          UnitAddTorus.periodicGradL2 d 1 v.1 y⟫_ℝ
          ∂(UnitAddTorus.periodicBoxMeasure d 1)) = 0 :=
  existsUnique_periodicDirectionalCorrector A (EuclideanSpace.single j 1)

/-- Constant homogenized conductivity matrix `A_hom` of `A : PeriodicEllipticMatrix d`:
`(A_hom)_{i j} = ∫_{𝕋^d} ⟪A(y)(e_j + ∇χ_j(y)), e_i⟫ dy`. -/
def periodicHomogenizedMatrix {d : ℕ} (A : PeriodicEllipticMatrix d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ y, ⟪Matrix.toEuclideanLin (A y)
        (EuclideanSpace.single j 1 +
          UnitAddTorus.periodicGradL2 d 1 (periodicCellCorrector A j).1 y),
      EuclideanSpace.single i 1⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1)

@[simp]
theorem periodicHomogenizedMatrix_apply {d : ℕ} (A : PeriodicEllipticMatrix d) (i j : Fin d) :
    periodicHomogenizedMatrix A i j =
      ∫ y, ⟪Matrix.toEuclideanLin (A y)
          (EuclideanSpace.single j 1 +
            UnitAddTorus.periodicGradL2 d 1 (periodicCellCorrector A j).1 y),
        EuclideanSpace.single i 1⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1) := by
  rw [periodicHomogenizedMatrix, Matrix.of_apply]

private lemma integrable_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

/-- Bilinear flux representation:
`⟪A_hom ξ, η⟫ = ∫_{𝕋^d} ⟪A(y)(ξ + ∇χ_ξ(y)), η⟫ dy`. -/
theorem inner_periodicHomogenizedMatrix_eq_integral {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, η⟫_ℝ =
      ∫ y, ⟪Matrix.toEuclideanLin (A y)
          (ξ + UnitAddTorus.periodicGradL2 d 1 (periodicDirectionalCorrector A ξ).1 y), η⟫_ℝ
        ∂(UnitAddTorus.periodicBoxMeasure d 1) := by
  have hξ : ξ = ∑ j : Fin d, ξ j • EuclideanSpace.single j 1 := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]
  have hη : η = ∑ i : Fin d, η i • EuclideanSpace.single i 1 := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]
  have hcorr_sum : (periodicDirectionalCorrector A ξ).1 =
      ∑ j : Fin d, ξ j • (periodicCellCorrector A j).1 := by
    conv_lhs => rw [hξ, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, SetLike.val_smul]; rfl
  have hgrad_ae : pGrad d (periodicDirectionalCorrector A ξ).1 =ᵐ[boxMeas d]
      fun y ↦ ∑ j : Fin d, ξ j • pGrad d (periodicCellCorrector A j).1 y := by
    rw [hcorr_sum, map_sum]; simp_rw [map_smul]
    have hsum_lp : ∀ s : Finset (Fin d),
        ((∑ j ∈ s, ξ j • pGrad d (periodicCellCorrector A j).1 :
          Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)) :
            UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[boxMeas d]
          fun y ↦ ∑ j ∈ s, ξ j • pGrad d (periodicCellCorrector A j).1 y := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)] with y hy
        rw [Finset.sum_empty, Finset.sum_empty, hy]; rfl
      | insert a s ha ih =>
        filter_upwards [Lp.coeFn_add (ξ a • pGrad d (periodicCellCorrector A a).1)
            (∑ j ∈ s, ξ j • pGrad d (periodicCellCorrector A j).1),
          Lp.coeFn_smul (ξ a) (pGrad d (periodicCellCorrector A a).1), ih] with y hadd hsmul hih
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
          hih]
    exact hsum_lp Finset.univ
  have hae_rhs : (fun y ↦ ⟪Matrix.toEuclideanLin (A y)
        (ξ + pGrad d (periodicDirectionalCorrector A ξ).1 y), η⟫_ℝ) =ᵐ[boxMeas d]
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d, η i * ξ j *
        ⟪Matrix.toEuclideanLin (A y)
          (EuclideanSpace.single j 1 + pGrad d (periodicCellCorrector A j).1 y),
          EuclideanSpace.single i 1⟫_ℝ := by
    filter_upwards [hgrad_ae] with y hy
    have hvec : ξ + pGrad d (periodicDirectionalCorrector A ξ).1 y =
        ∑ j : Fin d,
          ξ j • (EuclideanSpace.single j 1 + pGrad d (periodicCellCorrector A j).1 y) := by
      have hhy : pGrad d (periodicDirectionalCorrector A ξ).1 y =
          ∑ j : Fin d, ξ j • pGrad d (periodicCellCorrector A j).1 y := hy
      rw [hhy]
      conv_lhs => enter [1]; rw [hξ]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_add _ _ _).symm
    change ⟪Matrix.toEuclideanLin (A y)
      (ξ + pGrad d (periodicDirectionalCorrector A ξ).1 y), η⟫_ℝ = _
    rw [hvec]; conv_lhs => rw [hη]
    rw [map_sum, inner_sum]
    simp_rw [sum_inner, map_smul, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hae_rhs, integral_finsetSum Finset.univ fun i _ ↦
    integrable_sum_fun Finset.univ fun j _ ↦
      (integrable_flux_of_memLp A (memLp_const_add_L2 _ _) (memLp_const _)).const_mul _,
    inner_toEuclideanLin_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_flux_of_memLp A (memLp_const_add_L2 _ _) (memLp_const _)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, periodicHomogenizedMatrix_apply]; ring

private lemma integral_corrected_flux_const_eq_energy {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    (∫ y, ⟪Matrix.toEuclideanLin (A y)
        (ξ + pGrad d (periodicDirectionalCorrector A ξ).1 y), η⟫_ℝ ∂(boxMeas d)) =
      ∫ y, ⟪Matrix.toEuclideanLin (A y)
          (ξ + pGrad d (periodicDirectionalCorrector A ξ).1 y),
        η + pGrad d (periodicDirectionalCorrector A η).1 y⟫_ℝ ∂(boxMeas d) := by
  let χ_ξ := periodicDirectionalCorrector A ξ
  let χ_η := periodicDirectionalCorrector A η
  have hs : (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ_ξ.1 y),
        η + pGrad d χ_η.1 y⟫_ℝ) =
      fun y ↦ ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ_ξ.1 y), η⟫_ℝ +
        ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ_ξ.1 y), pGrad d χ_η.1 y⟫_ℝ := by
    ext y; exact inner_add_right _ _ _
  rw [hs, integral_add (integrable_flux_of_memLp A (memLp_const_add_L2 ξ (pGrad d χ_ξ.1))
        (memLp_const η))
      (integrable_flux_of_memLp A (memLp_const_add_L2 ξ (pGrad d χ_ξ.1))
        (Lp.memLp (pGrad d χ_η.1))),
    periodicDirectionalCorrector_eq A ξ χ_η, add_zero]

/-- Quadratic energy identity: `⟪A_hom ξ, ξ⟫ = ∫_{𝕋^d} ⟪A(y)(ξ + ∇χ_ξ(y)), ξ + ∇χ_ξ(y)⟫ dy`. -/
theorem inner_periodicHomogenizedMatrix_self_eq_energy {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ =
      ∫ y, ⟪Matrix.toEuclideanLin (A y)
          (ξ + UnitAddTorus.periodicGradL2 d 1 (periodicDirectionalCorrector A ξ).1 y),
        ξ + UnitAddTorus.periodicGradL2 d 1 (periodicDirectionalCorrector A ξ).1 y⟫_ℝ
        ∂(UnitAddTorus.periodicBoxMeasure d 1) :=
  (inner_periodicHomogenizedMatrix_eq_integral A ξ ξ).trans
    (integral_corrected_flux_const_eq_energy A ξ ξ)

end PeriodicCorrector

/-! ### 2. Ellipticity, Symmetry, and Voigt–Reuss Variational Bounds -/

section VoigtReussBounds

private lemma inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (ξ η : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin M ξ, η⟫_ℝ = ⟪Matrix.toEuclideanLin M η, ξ⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM.apply j i]; ring

/-- Uniform ellipticity lower bound `A.lam * ‖ξ‖ ^ 2 ≤ ⟪A_hom ξ, ξ⟫` for all `ξ ∈ ℝ^d`. -/
theorem periodicHomogenizedMatrix_elliptic_lower {d : ℕ} (A : PeriodicEllipticMatrix d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    A.lam * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ := by
  let g := pGrad d (periodicDirectionalCorrector A ξ).1
  have hlin : Integrable (fun y ↦ 2 * ⟪g y, ξ⟫_ℝ) (boxMeas d) :=
    (integrable_inner_L2_const g ξ).const_mul 2
  have hc12 : Integrable (fun y ↦ ‖ξ‖ ^ 2 + 2 * ⟪g y, ξ⟫_ℝ) (boxMeas d) :=
    (integrable_const (‖ξ‖ ^ 2)).add hlin
  have hpyth : ‖ξ‖ ^ 2 ≤ ∫ y, ‖ξ + g y‖ ^ 2 ∂(boxMeas d) := by
    have heq : (fun y ↦ ‖ξ + g y‖ ^ 2) = fun y ↦ (‖ξ‖ ^ 2 + 2 * ⟪g y, ξ⟫_ℝ) + ‖g y‖ ^ 2 := by
      ext y; rw [norm_add_sq_real, real_inner_comm]
    rw [heq, integral_add hc12 (integrable_norm_sq_L2 g),
      integral_add (integrable_const _) hlin, integral_const,
      UnitAddTorus.periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul,
      integral_const_mul, integral_inner_periodicGradL2_const_eq_zero _ ξ, mul_zero, add_zero,
      integral_norm_sq_L2 g]
    linarith [sq_nonneg ‖g‖]
  rw [inner_periodicHomogenizedMatrix_self_eq_energy]
  calc A.lam * ‖ξ‖ ^ 2
      ≤ A.lam * ∫ y, ‖ξ + g y‖ ^ 2 ∂(boxMeas d) := mul_le_mul_of_nonneg_left hpyth A.lam_pos.le
    _ = ∫ y, A.lam * ‖ξ + g y‖ ^ 2 ∂(boxMeas d) := (integral_const_mul _ _).symm
    _ ≤ ∫ y, ⟪Matrix.toEuclideanLin (A y) (ξ + g y), ξ + g y⟫_ℝ ∂(boxMeas d) :=
        integral_mono ((memLp_const_add_L2 ξ g).norm.integrable_sq.const_mul A.lam)
          (integrable_flux_of_memLp A (memLp_const_add_L2 ξ g) (memLp_const_add_L2 ξ g))
          fun y ↦ A.elliptic_lower y _

/-- Symmetry preservation: if `A(y)` is symmetric for all `y`, then so is
`periodicHomogenizedMatrix A`. -/
theorem periodicHomogenizedMatrix_isSymm {d : ℕ} (A : PeriodicEllipticMatrix d)
    (hSymm : ∀ y : UnitAddTorus (Fin d), (A y).IsSymm) :
    (periodicHomogenizedMatrix A).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  have h1 : periodicHomogenizedMatrix A j i =
      ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A)
        (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_sum]; simp [EuclideanSpace.single]
  have h2 : periodicHomogenizedMatrix A i j =
      ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A)
        (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_sum]; simp [EuclideanSpace.single]
  rw [h1, h2, inner_periodicHomogenizedMatrix_eq_integral,
    inner_periodicHomogenizedMatrix_eq_integral,
    integral_corrected_flux_const_eq_energy, integral_corrected_flux_const_eq_energy]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ inner_toEuclideanLin_symm (hSymm y) _ _)

/-- **Periodic Cell Dirichlet Principle**: when `A(y)` is symmetric, the cell corrector
`periodicDirectionalCorrector A ξ` minimizes `v ↦ ∫_{𝕋^d} ⟪A(y)(ξ + ∇v(y)), ξ + ∇v(y)⟫ dy`. -/
theorem periodicHomogenizedMatrix_dirichlet_principle {d : ℕ} (A : PeriodicEllipticMatrix d)
    (hSymm : ∀ y : UnitAddTorus (Fin d), (A y).IsSymm) (ξ : EuclideanSpace ℝ (Fin d))
    (v : UnitAddTorus.periodicZeroMeanSubspace d (1 : ℝ) 1) :
    ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ ≤
      ∫ y, ⟪Matrix.toEuclideanLin (A y) (ξ + UnitAddTorus.periodicGradL2 d 1 v.1 y),
        ξ + UnitAddTorus.periodicGradL2 d 1 v.1 y⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1) := by
  let χ := periodicDirectionalCorrector A ξ
  let w : ZMSub d := v - χ
  have hae : (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d v.1 y),
        ξ + pGrad d v.1 y⟫_ℝ) =ᵐ[boxMeas d]
      fun y ↦ (⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y), ξ + pGrad d χ.1 y⟫_ℝ +
        2 * ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y), pGrad d w.1 y⟫_ℝ) +
        ⟪Matrix.toEuclideanLin (A y) (pGrad d w.1 y), pGrad d w.1 y⟫_ℝ := by
    have hw : v.1 = χ.1 + w.1 := by simp [w]
    rw [hw, map_add]
    filter_upwards [Lp.coeFn_add (pGrad d χ.1) (pGrad d w.1)] with y hy
    rw [hy, Pi.add_apply, ← add_assoc]
    generalize ξ + pGrad d χ.1 y = p, pGrad d w.1 y = q
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_symm (hSymm y) q p]; ring
  have hint_e : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y),
      ξ + pGrad d χ.1 y⟫_ℝ) (boxMeas d) :=
    integrable_flux_of_memLp A (memLp_const_add_L2 ξ (pGrad d χ.1))
      (memLp_const_add_L2 ξ (pGrad d χ.1))
  have hint_cross : Integrable (fun y ↦ 2 * ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y),
      pGrad d w.1 y⟫_ℝ) (boxMeas d) :=
    (integrable_flux_of_memLp A (memLp_const_add_L2 ξ (pGrad d χ.1))
      (Lp.memLp (pGrad d w.1))).const_mul 2
  have hint_ec : Integrable (fun y ↦
      ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y), ξ + pGrad d χ.1 y⟫_ℝ +
        2 * ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d χ.1 y), pGrad d w.1 y⟫_ℝ) (boxMeas d) :=
    hint_e.add hint_cross
  have hnn : 0 ≤ ∫ y, ⟪Matrix.toEuclideanLin (A y) (pGrad d w.1 y), pGrad d w.1 y⟫_ℝ
      ∂(boxMeas d) :=
    integral_nonneg fun y ↦ (mul_nonneg A.lam_pos.le (sq_nonneg _)).trans (A.elliptic_lower y _)
  rw [integral_congr_ae hae, integral_add hint_ec (integrable_flux_L2 A _ _),
    integral_add hint_e hint_cross, integral_const_mul,
    periodicDirectionalCorrector_eq A ξ w, mul_zero, add_zero,
    ← inner_periodicHomogenizedMatrix_self_eq_energy]
  linarith

/-- **Voigt Arithmetic-Mean Upper Bound**: when `A(y)` is symmetric for all `y ∈ 𝕋^d`,
`⟪A_hom ξ, ξ⟫ ≤ ∫_{𝕋^d} ⟪A(y) ξ, ξ⟫ dy ≤ A.Lam * ‖ξ‖ ^ 2`. -/
theorem periodicHomogenizedMatrix_voigt_upper {d : ℕ} (A : PeriodicEllipticMatrix d)
    (hSymm : ∀ y : UnitAddTorus (Fin d), (A y).IsSymm)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ ≤
        (∫ y, ⟪Matrix.toEuclideanLin (A y) ξ, ξ⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1)) ∧
      (∫ y, ⟪Matrix.toEuclideanLin (A y) ξ, ξ⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1)) ≤
        A.Lam * ‖ξ‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h0 := periodicHomogenizedMatrix_dirichlet_principle A hSymm ξ 0
    have hae : (fun y ↦ ⟪Matrix.toEuclideanLin (A y) (ξ + pGrad d (0 : ZMSub d).1 y),
          ξ + pGrad d (0 : ZMSub d).1 y⟫_ℝ) =ᵐ[boxMeas d]
        fun y ↦ ⟪Matrix.toEuclideanLin (A y) ξ, ξ⟫_ℝ := by
      rw [Submodule.coe_zero, map_zero]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d)] with y hy
      rw [hy, Pi.zero_apply, add_zero]
    exact h0.trans_eq (integral_congr_ae hae)
  · calc (∫ y, ⟪Matrix.toEuclideanLin (A y) ξ, ξ⟫_ℝ ∂(boxMeas d))
        ≤ ∫ _, A.Lam * ‖ξ‖ ^ 2 ∂(boxMeas d) :=
          integral_mono (integrable_flux_of_memLp A (memLp_const ξ) (memLp_const ξ))
            (integrable_const _) fun y ↦ by
              linarith [(le_abs_self _).trans (A.elliptic_upper y ξ ξ),
                show A.Lam * ‖ξ‖ * ‖ξ‖ = A.Lam * ‖ξ‖ ^ 2 by ring]
      _ = A.Lam * ‖ξ‖ ^ 2 := by
          rw [integral_const, UnitAddTorus.periodicBoxMeasure_real_univ d zero_le_one,
            one_pow, one_smul]

private lemma dotProduct_mulVec_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    η.ofLp ⬝ᵥ (M *ᵥ ξ.ofLp) = ⟪Matrix.toEuclideanLin M ξ, η⟫_ℝ := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change η i * (M *ᵥ ξ.ofLp) i = η i * (M *ᵥ ξ.ofLp) i; rfl

/-- `UniformlyEllipticOn` packaging for a symmetric `PeriodicEllipticMatrix d`'s homogenized
tensor `periodicHomogenizedMatrix A`. -/
theorem uniformlyEllipticOn_periodicHomogenizedMatrix {d : ℕ} (A : PeriodicEllipticMatrix d)
    (hSymm : ∀ y : UnitAddTorus (Fin d), (A y).IsSymm)
    (U : Set (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.UniformlyEllipticOn U (fun _ ↦ periodicHomogenizedMatrix A) A.lam
      (2 * A.Lam) := by
  let Ah := periodicHomogenizedMatrix A
  have hAh_symm : Ah.IsSymm := periodicHomogenizedMatrix_isSymm A hSymm
  have hquad_le : ∀ w : EuclideanSpace ℝ (Fin d),
      |⟪Matrix.toEuclideanLin Ah w, w⟫_ℝ| ≤ A.Lam * ‖w‖ ^ 2 := fun w ↦ by
    have hlo : 0 ≤ ⟪Matrix.toEuclideanLin Ah w, w⟫_ℝ :=
      (mul_nonneg A.lam_pos.le (sq_nonneg _)).trans (periodicHomogenizedMatrix_elliptic_lower A w)
    rw [abs_of_nonneg hlo]
    exact (periodicHomogenizedMatrix_voigt_upper A hSymm w).1.trans
      (periodicHomogenizedMatrix_voigt_upper A hSymm w).2
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds A.lam_pos
    (by linarith [A.lam_le_Lam, A.Lam_pos]) (fun {_} _ ξ ↦ ?_) (fun {_} _ η ξ ↦ ?_)
  · rw [Matrix.toQuadraticForm'_apply, dotProduct_mulVec_eq_inner]
    exact periodicHomogenizedMatrix_elliptic_lower A ξ
  · rw [dotProduct_mulVec_eq_inner]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξ_pos
    · rw [norm_eq_zero.mp hξ0.symm]; simp
    rcases eq_or_lt_of_le (norm_nonneg η) with hη0 | hη_pos
    · rw [norm_eq_zero.mp hη0.symm]; simp
    let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
    let v : EuclideanSpace ℝ (Fin d) := ‖η‖⁻¹ • η
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hξ_pos.ne']
    have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hη_pos.ne']
    have hpol : 4 * ⟪Matrix.toEuclideanLin Ah u, v⟫_ℝ =
        ⟪Matrix.toEuclideanLin Ah (u + v), u + v⟫_ℝ -
          ⟪Matrix.toEuclideanLin Ah (u - v), u - v⟫_ℝ := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, inner_toEuclideanLin_symm hAh_symm v u]
      ring
    have hp1 : ‖u + v‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans_eq (by rw [hu1, hv1]; norm_num)
    have hp2 : ‖u - v‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans_eq (by rw [hu1, hv1]; norm_num)
    have habs_uv : |⟪Matrix.toEuclideanLin Ah u, v⟫_ℝ| ≤ 2 * A.Lam := by
      have h1 := (hquad_le (u + v)).trans (mul_le_mul_of_nonneg_left hp1 A.Lam_pos.le)
      have h2 := (hquad_le (u - v)).trans (mul_le_mul_of_nonneg_left hp2 A.Lam_pos.le)
      have h3 : 4 * |⟪Matrix.toEuclideanLin Ah u, v⟫_ℝ| =
          |4 * ⟪Matrix.toEuclideanLin Ah u, v⟫_ℝ| := by rw [abs_mul]; norm_num
      have h4 := (hpol ▸ abs_sub _ _ : |4 * ⟪Matrix.toEuclideanLin Ah u, v⟫_ℝ| ≤ _)
      linarith
    have hscale : ⟪Matrix.toEuclideanLin Ah ξ, η⟫_ℝ =
        (‖ξ‖ * ‖η‖) * ⟪Matrix.toEuclideanLin Ah u, v⟫_ℝ := by
      conv_lhs => rw [show ξ = ‖ξ‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hξ_pos.ne'],
        show η = ‖η‖ • v by simp [v, smul_smul, mul_inv_cancel₀ hη_pos.ne']]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hscale, abs_mul, abs_of_pos (mul_pos hξ_pos hη_pos)]
    linarith [mul_le_mul_of_nonneg_left habs_uv (mul_pos hξ_pos hη_pos).le]

/-- **Reuss Harmonic-Mean Variational Lower Bound**: if `A, B : PeriodicEllipticMatrix d` are
pointwise symmetric inverses (`∀ y, A y * B y = 1`), then for every `ξ ∈ ℝ^d`,
`‖ξ‖ ^ 4 ≤ (∫_{𝕋^d} ⟪B(y) ξ, ξ⟫ dy) * ⟪A_hom ξ, ξ⟫`. -/
theorem periodicHomogenizedMatrix_reuss_lower {d : ℕ}
    (A B : PeriodicEllipticMatrix d)
    (hSymmA : ∀ y : UnitAddTorus (Fin d), (A y).IsSymm)
    (hInv : ∀ y : UnitAddTorus (Fin d), A y * B y = 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ^ 4 ≤
      (∫ y, ⟪Matrix.toEuclideanLin (B y) ξ, ξ⟫_ℝ ∂(UnitAddTorus.periodicBoxMeasure d 1)) *
        ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξ_pos
  · rw [norm_eq_zero.mp hξ0.symm]; simp
  set IB : ℝ := ∫ y, ⟪Matrix.toEuclideanLin (B y) ξ, ξ⟫_ℝ ∂(boxMeas d)
  have hIB_pos : 0 < IB := by
    have hlo : B.lam * ‖ξ‖ ^ 2 ≤ IB := by
      calc B.lam * ‖ξ‖ ^ 2 = ∫ _, B.lam * ‖ξ‖ ^ 2 ∂(boxMeas d) := by
              rw [integral_const, UnitAddTorus.periodicBoxMeasure_real_univ d zero_le_one,
                one_pow, one_smul]
        _ ≤ IB := integral_mono (integrable_const _)
              (integrable_flux_of_memLp B (memLp_const ξ) (memLp_const ξ))
              fun y ↦ B.elliptic_lower y ξ
    exact (mul_pos B.lam_pos (sq_pos_of_pos hξ_pos)).trans_le hlo
  let c : ℝ := ‖ξ‖ ^ 2 / IB
  let ζ : EuclideanSpace ℝ (Fin d) := c • ξ
  let g := pGrad d (periodicDirectionalCorrector A ξ).1
  have hyoung_pt : ∀ y : UnitAddTorus (Fin d),
      2 * ⟪ξ + g y, ζ⟫_ℝ - ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ ≤
        ⟪Matrix.toEuclideanLin (A y) (ξ + g y), ξ + g y⟫_ℝ := fun y ↦ by
    let w : EuclideanSpace ℝ (Fin d) := (ξ + g y) - Matrix.toEuclideanLin (B y) ζ
    have hnn := (mul_nonneg A.lam_pos.le (sq_nonneg ‖w‖)).trans (A.elliptic_lower y w)
    have hAB : Matrix.toEuclideanLin (A y) (Matrix.toEuclideanLin (B y) ζ) = ζ := by
      rw [← toEuclideanLin_mul_apply, hInv y, toEuclideanLin_one_apply]
    have hsymB : ⟪ζ, Matrix.toEuclideanLin (B y) ζ⟫_ℝ =
        ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ := real_inner_comm _ _
    have hexp : ⟪Matrix.toEuclideanLin (A y) w, w⟫_ℝ =
        ⟪Matrix.toEuclideanLin (A y) (ξ + g y), ξ + g y⟫_ℝ - 2 * ⟪ξ + g y, ζ⟫_ℝ +
          ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ := by
      dsimp only [w]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_toEuclideanLin_symm (hSymmA y) (ξ + g y) (Matrix.toEuclideanLin (B y) ζ),
        hAB, hsymB, real_inner_comm ζ (ξ + g y)]; ring
    linarith
  have hint_lhs1 : Integrable (fun y ↦ 2 * ⟪ξ + g y, ζ⟫_ℝ) (boxMeas d) := by
    have h := (integrable_flux_of_memLp (identityPeriodicEllipticMatrix d)
      (memLp_const_add_L2 ξ g) (memLp_const ζ)).const_mul 2
    exact h.congr (Eventually.of_forall fun y ↦ by
      change 2 * ⟪Matrix.toEuclideanLin 1 (ξ + g y), ζ⟫_ℝ = 2 * ⟪ξ + g y, ζ⟫_ℝ
      rw [toEuclideanLin_one_apply])
  have hint_Bζ : Integrable (fun y ↦ ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ) (boxMeas d) :=
    integrable_flux_of_memLp B (memLp_const ζ) (memLp_const ζ)
  have hint_diff : Integrable (fun y ↦ 2 * ⟪ξ + g y, ζ⟫_ℝ -
      ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ) (boxMeas d) := hint_lhs1.sub hint_Bζ
  have hint_le : (∫ y, 2 * ⟪ξ + g y, ζ⟫_ℝ - ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ
        ∂(boxMeas d)) ≤ ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ :=
    (integral_mono hint_diff
      (integrable_flux_of_memLp A (memLp_const_add_L2 ξ g) (memLp_const_add_L2 ξ g))
      hyoung_pt).trans_eq (inner_periodicHomogenizedMatrix_self_eq_energy A ξ).symm
  rw [integral_sub hint_lhs1 hint_Bζ] at hint_le
  have hint1_val : (∫ y, 2 * ⟪ξ + g y, ζ⟫_ℝ ∂(boxMeas d)) = 2 * c * ‖ξ‖ ^ 2 := by
    have heq : (fun y ↦ 2 * ⟪ξ + g y, ζ⟫_ℝ) = fun y ↦ 2 * ⟪ξ, ζ⟫_ℝ + 2 * ⟪g y, ζ⟫_ℝ := by
      ext y; rw [inner_add_left]; ring
    rw [heq, integral_add (integrable_const _) ((integrable_inner_L2_const g ζ).const_mul 2),
      integral_const, UnitAddTorus.periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul,
      integral_const_mul, integral_inner_periodicGradL2_const_eq_zero _ ζ, mul_zero, add_zero]
    dsimp only [ζ]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hint2_val : (∫ y, ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ ∂(boxMeas d)) = c ^ 2 * IB := by
    have heq : (fun y ↦ ⟪Matrix.toEuclideanLin (B y) ζ, ζ⟫_ℝ) =
        fun y ↦ c ^ 2 * ⟪Matrix.toEuclideanLin (B y) ξ, ξ⟫_ℝ := by
      ext y; dsimp only [ζ]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [heq, integral_const_mul]
  rw [hint1_val, hint2_val] at hint_le
  have hcalc : (2 * c * ‖ξ‖ ^ 2 - c ^ 2 * IB) * IB = ‖ξ‖ ^ 4 := by
    dsimp only [c]; field_simp [hIB_pos.ne']; ring
  calc ‖ξ‖ ^ 4 = IB * (2 * c * ‖ξ‖ ^ 2 - c ^ 2 * IB) := by linarith [hcalc]
    _ ≤ IB * ⟪Matrix.toEuclideanLin (periodicHomogenizedMatrix A) ξ, ξ⟫_ℝ :=
        mul_le_mul_of_nonneg_left hint_le hIB_pos.le

end VoigtReussBounds

/-! ### 3. Nguetseng–Allaire Two-Scale Convergence and Quantitative Corrector Error Rates -/

section TwoScaleAndCorrectorRate

/-- Fast microscopic torus coordinate `x ↦ (x / ε mod ℤ^d) ∈ UnitAddTorus (Fin d)`. -/
def periodicRescale {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ ((x i / ε : ℝ) : UnitAddCircle)

@[simp]
theorem periodicRescale_apply {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    periodicRescale ε x i = ((x i / ε : ℝ) : UnitAddCircle) := by
  rw [periodicRescale]

/-- **Nguetseng–Allaire Two-Scale Convergence** (`ε → 0⁺`) on `Ω ⊆ ℝ^d` against `φ ∈ C¹_c(Ω)`
and `ψ ∈ C(𝕋^d)`. -/
def TendstoTwoScaleOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u_fam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun ε : ℝ ↦ ∫ x in Ω, u_fam ε x * φ x * ψ (periodicRescale ε x)) (𝓝[>] 0)
        (𝓝 (∫ x in Ω, φ x * ∫ y, u₀ x y * ψ y ∂(UnitAddTorus.periodicBoxMeasure d 1)))

@[simp]
theorem tendstoTwoScaleOn_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    TendstoTwoScaleOn Ω (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro _ _ _ _ _; simp

/-- Linearity of `TendstoTwoScaleOn` under scalar multiplication. -/
theorem TendstoTwoScaleOn.const_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u_fam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d) → ℝ}
    (h : TendstoTwoScaleOn Ω u_fam u₀) (c : ℝ) :
    TendstoTwoScaleOn Ω (fun ε x ↦ c * u_fam ε x) (fun x y ↦ c * u₀ x y) := by
  intro φ hφ_cd hφ_cpt hφ_supp ψ
  have hlhs : (fun ε : ℝ ↦ ∫ x in Ω, (c * u_fam ε x) * φ x * ψ (periodicRescale ε x)) =
      fun ε : ℝ ↦ c * ∫ x in Ω, u_fam ε x * φ x * ψ (periodicRescale ε x) := by
    ext ε
    simp_rw [show ∀ x, (c * u_fam ε x) * φ x * ψ (periodicRescale ε x) =
      c * (u_fam ε x * φ x * ψ (periodicRescale ε x)) from fun _ ↦ by ring]
    exact integral_const_mul c _
  have hrhs : (∫ x in Ω, φ x * ∫ y, (c * u₀ x y) * ψ y ∂(boxMeas d)) =
      c * ∫ x in Ω, φ x * ∫ y, u₀ x y * ψ y ∂(boxMeas d) := by
    have hin : ∀ x, (∫ y, (c * u₀ x y) * ψ y ∂(boxMeas d)) =
        c * ∫ y, u₀ x y * ψ y ∂(boxMeas d) := fun _ ↦ by
      simp_rw [mul_assoc]; exact integral_const_mul c _
    simp_rw [hin, show ∀ x, φ x * (c * ∫ y, u₀ x y * ψ y ∂(boxMeas d)) =
      c * (φ x * ∫ y, u₀ x y * ψ y ∂(boxMeas d)) from fun _ ↦ by ring]
    exact integral_const_mul c _
  rw [hlhs, hrhs]
  exact (h φ hφ_cd hφ_cpt hφ_supp ψ).const_mul c

/-- Macroscopic weak convergence corollary (`ψ ≡ 1`) from `TendstoTwoScaleOn`. -/
theorem TendstoTwoScaleOn.tendsto_macroscopic {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u_fam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin d) → ℝ} (h : TendstoTwoScaleOn Ω u_fam u₀)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_cpt : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ Ω) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ω, u_fam ε x * φ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, φ x * ∫ y, u₀ x y ∂(UnitAddTorus.periodicBoxMeasure d 1))) := by
  simpa [mul_one] using h φ hφ_cd hφ_cpt hφ_supp (ContinuousMap.const _ (1 : ℝ))

private lemma le_of_inv_mul_sq_le {C₀ B x : ℝ} (hC₀ : 0 < C₀) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (h : C₀⁻¹ * x ^ 2 ≤ B * x) : x ≤ C₀ * B := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact mul_nonneg hC₀.le hB
  · have hdiv : C₀⁻¹ * x ≤ B := by nlinarith
    calc x = C₀ * (C₀⁻¹ * x) := by field_simp [hC₀.ne']
      _ ≤ C₀ * B := mul_le_mul_of_nonneg_left hdiv hC₀.le

/-- **Quantitative $O(\varepsilon)$ and $O(\varepsilon^{1/2})$ Corrector Error Rate**:
for `Ω ⊆ B(0, R) ⊆ ℝ^{n+1}`, `u_eps ε` solving `-div(A_eps ε ∇(u_eps ε)) = f` in `H¹_0(Ω)`, and
`w_corr ε` with `u_eps ε - w_corr ε ∈ H¹_0(Ω)` and `H⁻¹` residual `≤ C_int * ε + C_bdry * √ε`,
`C₀ = 2 * ((2 * R) ^ 2 + 1) / lam` bounds `‖u_eps ε - w_corr ε‖_{H¹(Ω)}` at `O(√ε)` and `O(ε)`. -/
theorem periodic_homogenization_corrector_rate {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {R : ℝ} (hR : 0 < R)
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R)
    {lam Lam : ℝ} (hlam : 0 < lam)
    {A_eps : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hEll : ∀ {ε : ℝ}, 0 < ε →
      TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (A_eps ε) lam Lam)
    (hMeas : ∀ {ε : ℝ}, 0 < ε →
      AEStronglyMeasurable (A_eps ε) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {u_eps : ℝ → W1p0 volume Ω 2}
    (hu_sol : ∀ {ε : ℝ}, 0 < ε → TauCeti.PDE.IsWeakSolutionDirichlet (A_eps ε) 0 0 f (u_eps ε))
    {w_corr : ℝ → W1p volume Ω 2}
    (hw_bc : ∀ {ε : ℝ}, 0 < ε →
      (u_eps ε : W1p volume Ω 2) - w_corr ε ∈ w1p0Submodule volume Ω 2)
    {C_int C_bdry : ℝ} (hC_int : 0 ≤ C_int) (hC_bdry : 0 ≤ C_bdry)
    (hres : ∀ {ε : ℝ}, 0 < ε → ∀ v : W1p0 volume Ω 2,
      |TauCeti.PDE.energyFormH1 (A_eps ε) 0 0 (w_corr ε) (v : W1p volume Ω 2) -
        TauCeti.PDE.dirichletForcing f v| ≤ (C_int * ε + C_bdry * Real.sqrt ε) * ‖v‖) :
    let C₀ : ℝ := 2 * ((2 * R) ^ 2 + 1) / lam
    0 < C₀ ∧
      (∀ {ε : ℝ}, 0 < ε →
        ‖(u_eps ε : W1p volume Ω 2) - w_corr ε‖ ≤ C₀ * (C_int * ε + C_bdry * Real.sqrt ε)) ∧
      (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ‖(u_eps ε : W1p volume Ω 2) - w_corr ε‖ ≤ C₀ * (C_int + C_bdry) * Real.sqrt ε) ∧
      (C_bdry = 0 → ∀ {ε : ℝ}, 0 < ε →
        ‖(u_eps ε : W1p volume Ω 2) - w_corr ε‖ ≤ (C₀ * C_int) * ε) := by
  intro C₀
  have hC₀_pos : 0 < C₀ := div_pos (by positivity) hlam
  have hmain : ∀ {ε : ℝ}, 0 < ε →
      ‖(u_eps ε : W1p volume Ω 2) - w_corr ε‖ ≤ C₀ * (C_int * ε + C_bdry * Real.sqrt ε) := by
    intro ε hε
    have hell := hEll hε
    have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Ω)
      (b := 0) (c := 0) (beta := 0) (gamma := 0) hell.upper_nonneg (hMeas hε)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hell.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    let r_err : W1p0 volume Ω 2 :=
      ⟨(u_eps ε : W1p volume Ω 2) - w_corr ε,
        (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (hw_bc hε)⟩
    have hnorm_eq : ‖r_err‖ = ‖(u_eps ε : W1p volume Ω 2) - w_corr ε‖ := Submodule.norm_coe r_err
    have hcoerc : C₀⁻¹ * ‖r_err‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 (A_eps ε) 0 0 (r_err : W1p volume Ω 2)
          (r_err : W1p volume Ω 2) := by
      have hc := TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
        (b := 0) (c := 0) (beta := 0) (gamma := 0)
        hell (hMeas hε) aestronglyMeasurable_const aestronglyMeasurable_const
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hball r_err.2
      rw [show (lam ^ 2 - 0 ^ 2 * (2 * R) ^ 2) / (2 * lam * ((2 * R) ^ 2 + 1)) = C₀⁻¹ by
        dsimp only [C₀]; field_simp [hlam.ne']; ring, ← hnorm_eq] at hc
      exact hc
    have hsub := TauCeti.PDE.energyFormH1_sub_left hcoeff (u_eps ε : W1p volume Ω 2)
      (r_err : W1p volume Ω 2) (w_corr ε)
    have hsol_r := (hu_sol hε).energyFormH1_eq_dirichletForcing r_err
    have hbilin : TauCeti.PDE.energyFormH1 (A_eps ε) 0 0 (r_err : W1p volume Ω 2)
        (r_err : W1p volume Ω 2) =
        TauCeti.PDE.dirichletForcing f r_err -
          TauCeti.PDE.energyFormH1 (A_eps ε) 0 0 (w_corr ε) (r_err : W1p volume Ω 2) :=
      hsub.trans (congrArg (· - TauCeti.PDE.energyFormH1 (A_eps ε) 0 0 (w_corr ε)
        (r_err : W1p volume Ω 2)) hsol_r)
    have hub : TauCeti.PDE.energyFormH1 (A_eps ε) 0 0 (r_err : W1p volume Ω 2)
        (r_err : W1p volume Ω 2) ≤ (C_int * ε + C_bdry * Real.sqrt ε) * ‖r_err‖ :=
      hbilin.le.trans ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hres hε r_err)))
    exact hnorm_eq.symm.trans_le (le_of_inv_mul_sq_le hC₀_pos
      (add_nonneg (mul_nonneg hC_int hε.le) (mul_nonneg hC_bdry (Real.sqrt_nonneg ε)))
      (norm_nonneg r_err) (hcoerc.trans hub))
  refine ⟨hC₀_pos, hmain, fun {ε} hε hε1 ↦ ?_,
    fun h0 {ε} hε ↦ (hmain hε).trans_eq (by rw [h0, zero_mul, add_zero, mul_assoc])⟩
  have hsqrt : ε ≤ Real.sqrt ε := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg ε)
    rw [Real.sq_sqrt hε.le, sq]
    exact mul_le_of_le_one_right hε.le hε1
  refine (hmain hε).trans ?_
  calc C₀ * (C_int * ε + C_bdry * Real.sqrt ε)
      ≤ C₀ * (C_int * Real.sqrt ε + C_bdry * Real.sqrt ε) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsqrt hC_int) le_rfl)
          hC₀_pos.le
    _ = C₀ * (C_int + C_bdry) * Real.sqrt ε := by ring

end TwoScaleAndCorrectorRate

/-! ### 4. Avellaneda–Lin Uniform Interior Lipschitz Regularity -/

section AvellanedaLinRegularity

/-- **Avellaneda–Lin Uniform Interior Lipschitz Estimate** (Avellaneda & Lin, Comm. Pure Appl.
Math. 40 (1987), 803–847, Lemma 16 / Theorem 1). -/
theorem avellaneda_lin_periodic_lipschitz_estimate
    {d : ℕ} (hd : 1 ≤ d) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ} (hlam : 0 < lam)
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {α M_hol : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {ε : ℝ} (_hε : 0 < ε)
        (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
        (∀ v : W1p0 volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
          TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x)) 0 0 u v.1 = 0) →
        ∃ u_rep : EuclideanSpace ℝ (Fin d) → ℝ,
          (u_rep =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] W1p.value u) ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              |u_rep x - u_rep y| ≤ C_lip * ‖W1p.value u‖ * dist x y :=
  PaperLib.AvellanedaLin.periodic_lipschitz_estimate hd hA_per hA_symm
    hlam hEll hα_pos hα_le hM_hol hA_hol

/-- Pointwise oscillation bound on `B_{1/2}(0)` from
`avellaneda_lin_periodic_lipschitz_estimate`. -/
theorem avellaneda_lin_rescaled_ball_lipschitz
    {d : ℕ} (hd : 1 ≤ d) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      A (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = A x)
    (hA_symm : ∀ x, (A x).IsSymm) {lam Lam : ℝ} (hlam : 0 < lam)
    (hEll : TauCeti.PDE.UniformlyEllipticOn Set.univ A lam Lam)
    {α M_hol : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM_hol : 0 ≤ M_hol)
    (hA_hol : ∀ (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      |A x i j - A y i j| ≤ M_hol * dist x y ^ α) :
    ∃ C_lip : ℝ, 0 < C_lip ∧
      ∀ {ε : ℝ} (_hε : 0 < ε)
        (u : W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2),
        (∀ v : W1p0 volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩) 2,
          TauCeti.PDE.energyFormH1 (fun x ↦ A (ε⁻¹ • x)) 0 0 u v.1 = 0) →
        ∃ u_rep : EuclideanSpace ℝ (Fin d) → ℝ,
          (u_rep =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] W1p.value u) ∧
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              |u_rep x - u_rep y| ≤ C_lip * ‖W1p.value u‖ * dist x y) ∧
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
              |u_rep x - u_rep y| ≤ C_lip * ‖W1p.value u‖ := by
  obtain ⟨C_lip, hC_pos, hAL⟩ := avellaneda_lin_periodic_lipschitz_estimate hd hA_per hA_symm
    hlam hEll hα_pos hα_le hM_hol hA_hol
  refine ⟨C_lip, hC_pos, fun {ε} hε u hu ↦ ?_⟩
  obtain ⟨u_rep, hae, hlip⟩ := hAL hε u hu
  refine ⟨u_rep, hae, hlip, fun x hx y hy ↦ (hlip x hx y hy).trans ?_⟩
  have hdist1 : dist x y ≤ 1 :=
    (dist_triangle_right x y 0).trans ((add_le_add (Metric.mem_ball.mp hx).le
      (Metric.mem_ball.mp hy).le).trans_eq (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num))
  exact mul_le_of_le_one_right (mul_nonneg hC_pos.le (norm_nonneg _)) hdist1

end AvellanedaLinRegularity

/-! ### 5. Non-Degenerate Witness: 1D Exact Harmonic Mean and Layered Conductivity -/

section OneDimHarmonicMeanWitness

open UnitAddTorus

/-- Exact 1D Fourier antiderivative in `UnitAddTorus.periodicZeroMeanSubspace 1 1 1` of any
zero-mean `g ∈ L²(𝕋¹)`. -/
def periodicAntideriv1D
    (g : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 (1 : ℝ)))
    (_hg : UnitAddTorus.IsPeriodicZeroMean g) :
    UnitAddTorus.periodicZeroMeanSubspace 1 (1 : ℝ) 1 := by
  let c : (Fin 1 → ℤ) → ℝ := fun k ↦
    if k = 0 then 0 else torusSinCoeff g k / (2 * Real.pi * (k 0 : ℝ))
  let s : (Fin 1 → ℤ) → ℝ := fun k ↦
    if k = 0 then 0 else -torusCosCoeff g k / (2 * Real.pi * (k 0 : ℝ))
  have hc_even : ∀ k, c (-k) = c k := fun k ↦ by
    dsimp only [c]; rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [hk, neg_ne_zero.mpr hk, ↓reduceIte, Pi.neg_apply, Int.cast_neg,
        torusSinCoeff_neg]; ring
  have hs_odd : ∀ k, s (-k) = -s k := fun k ↦ by
    dsimp only [s]; rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [hk, neg_ne_zero.mpr hk, ↓reduceIte, Pi.neg_apply, Int.cast_neg,
        torusCosCoeff_neg]; ring
  have hsum : Summable fun k : Fin 1 → ℤ ↦
      (1 + periodicFreqSq 1 k) ^ 1 * (c k ^ 2 + s k ^ 2) := by
    have hg_sum := (hasSum_norm_sq_periodicBoxMeasure zero_lt_one g).summable
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by rw [pow_one]; linarith [periodicFreqSq_nonneg (1 : ℝ) k])
        (by positivity))
      (fun k ↦ ?_) (hg_sum.mul_left (1 + 1 / (2 * Real.pi) ^ 2))
    rcases eq_or_ne k 0 with rfl | hk
    · have hc0 : c 0 = 0 := ite_eq_left rfl
      have hs0 : s 0 = 0 := ite_eq_left rfl
      rw [hc0, hs0, sq, mul_zero, add_zero, mul_zero]
      positivity
    · have hfreq_eq : periodicFreqSq 1 k = (2 * Real.pi * (k 0 : ℝ)) ^ 2 := by
        simp [periodicFreqSq_def]
      have hfreq_ge : (2 * Real.pi) ^ 2 ≤ periodicFreqSq 1 k := by
        simpa using two_pi_div_sq_le_periodicFreqSq 1 hk
      have hpi_sq : 0 < (2 * Real.pi) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      have hfreq_pos : 0 < periodicFreqSq 1 k := hpi_sq.trans_le hfreq_ge
      have hcs : c k ^ 2 + s k ^ 2 =
          (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2) / periodicFreqSq 1 k := by
        dsimp only [c, s]; simp only [hk, ↓reduceIte, hfreq_eq]; ring
      rw [pow_one, hcs]
      have hdiv_le : (1 + periodicFreqSq 1 k) / periodicFreqSq 1 k ≤
          1 + 1 / (2 * Real.pi) ^ 2 := by
        rw [add_div, div_self hfreq_pos.ne', add_comm (1 : ℝ)]
        exact add_le_add (one_div_le_one_div_of_le hpi_sq hfreq_ge) le_rfl
      calc (1 + periodicFreqSq 1 k) *
              ((torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2) / periodicFreqSq 1 k)
          = ((1 + periodicFreqSq 1 k) / periodicFreqSq 1 k) *
              (1 ^ 1 * (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2)) := by ring
        _ ≤ (1 + 1 / (2 * Real.pi) ^ 2) *
              (1 ^ 1 * (torusCosCoeff g k ^ 2 + torusSinCoeff g k ^ 2)) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
  refine ⟨PeriodicSobolev.ofRealFourierCoeffs (d := 1) (L := 1) (m := 1)
    c s hc_even hs_odd hsum, ?_⟩
  rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply,
    PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  simp [c]

/-- The periodic derivative `periodicPartialDerivL2 1 1 0` of `periodicAntideriv1D g hg` equals
`g` in `L²(𝕋¹)`. -/
theorem periodicPartialDerivL2_periodicAntideriv1D
    (g : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 1 (1 : ℝ)))
    (hg : UnitAddTorus.IsPeriodicZeroMean g) :
    UnitAddTorus.periodicPartialDerivL2 1 (1 : ℝ) 0 (periodicAntideriv1D g hg).1 = g := by
  refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_periodicPartialDerivL2]
    change -(2 * Real.pi * (k 0 : ℝ) / 1 *
      torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k) = _
    rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [(isPeriodicZeroMean_iff g).mp hg]
    · have hk0 : (k 0 : ℝ) ≠ 0 := fun h0 ↦ hk (by
        ext i; rw [Subsingleton.elim i 0]; exact Int.cast_eq_zero.mp h0)
      simp only [hk, ↓reduceIte, div_one]; field_simp [Real.pi_ne_zero, hk0]
  · rw [torusSinCoeff_periodicPartialDerivL2]
    change 2 * Real.pi * (k 0 : ℝ) / 1 *
      torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
    rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [torusSinCoeff_zero]
    · have hk0 : (k 0 : ℝ) ≠ 0 := fun h0 ↦ hk (by
        ext i; rw [Subsingleton.elim i 0]; exact Int.cast_eq_zero.mp h0)
      simp only [hk, ↓reduceIte, div_one]; field_simp [Real.pi_ne_zero, hk0]

/-- **Exact 1D Harmonic-Mean Homogenization Formula**: for any `1`-dimensional
`A : PeriodicEllipticMatrix 1`, `(periodicHomogenizedMatrix A) 0 0 =
(∫ y, (A y 0 0)⁻¹ ∂(periodicBoxMeasure 1 1))⁻¹`. -/
theorem periodicHomogenizedMatrix_dim_one_apply (A : PeriodicEllipticMatrix 1) :
    periodicHomogenizedMatrix A 0 0 =
      (∫ y, (A y 0 0)⁻¹ ∂(UnitAddTorus.periodicBoxMeasure 1 1))⁻¹ := by
  let μ := boxMeas 1
  let a : UnitAddTorus (Fin 1) → ℝ := fun y ↦ A y 0 0
  have ha_lo : ∀ y, A.lam ≤ a y := fun y ↦ by
    have h := A.elliptic_lower y (EuclideanSpace.single 0 1)
    rw [norm_single_one 0, one_pow, mul_one, inner_toEuclideanLin_eq_sum] at h
    simpa [a, EuclideanSpace.single] using h
  have ha_pos : ∀ y, 0 < a y := fun y ↦ A.lam_pos.trans_le (ha_lo y)
  have hinv_mem : MemLp (fun y ↦ (a y)⁻¹) 2 μ :=
    MemLp.of_bound (A.measurable_entry 0 0).inv.aestronglyMeasurable A.lam⁻¹
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha_pos y))]
        exact inv_anti₀ A.lam_pos (ha_lo y))
  have hinv_int : Integrable (fun y ↦ (a y)⁻¹) μ := hinv_mem.integrable one_le_two
  set I_inv : ℝ := ∫ y, (a y)⁻¹ ∂μ
  have hI_pos : 0 < I_inv := by
    have hle := integral_mono (integrable_const A.Lam⁻¹) hinv_int fun y ↦
      inv_anti₀ (ha_pos y) ((le_abs_self _).trans (A.abs_entry_le y 0 0))
    rw [integral_const, periodicBoxMeasure_real_univ 1 zero_le_one, one_pow, one_smul] at hle
    exact (inv_pos.mpr A.Lam_pos).trans_le hle
  let c_h : ℝ := I_inv⁻¹
  let g_raw : UnitAddTorus (Fin 1) → ℝ := fun y ↦ c_h * (a y)⁻¹ - 1
  have hg_mem : MemLp g_raw 2 μ := (hinv_mem.const_mul c_h).sub (memLp_const 1)
  let g_lp : Lp ℝ 2 μ := hg_mem.toLp g_raw
  have hg_zm : IsPeriodicZeroMean g_lp := by
    rw [isPeriodicZeroMean_def, periodicMean_eq_inv_mul_integral zero_lt_one,
      one_pow, inv_one, one_mul, integral_congr_ae hg_mem.coeFn_toLp,
      integral_sub (hinv_int.const_mul c_h) (integrable_const 1), integral_const_mul,
      integral_const, periodicBoxMeasure_real_univ 1 zero_le_one, one_pow, one_smul]
    dsimp only [c_h]; rw [inv_mul_cancel₀ hI_pos.ne', sub_self]
  let χ := periodicAntideriv1D g_lp hg_zm
  have hg_ae : periodicPartialDerivL2 1 (1 : ℝ) 0 χ.1 =ᵐ[μ] g_raw := by
    rw [periodicPartialDerivL2_periodicAntideriv1D g_lp hg_zm]; exact hg_mem.coeFn_toLp
  have hgrad_ae : ∀ᵐ y ∂μ, pGrad 1 χ.1 y 0 = c_h * (a y)⁻¹ - 1 := by
    filter_upwards [periodicGradL2_apply_ae χ.1, hg_ae] with y hy hg_y
    exact (hy 0).trans hg_y
  have hflux_ae : ∀ᵐ y ∂μ, Matrix.toEuclideanLin (A y)
      (EuclideanSpace.single 0 1 + pGrad 1 χ.1 y) = c_h • EuclideanSpace.single 0 1 := by
    filter_upwards [hgrad_ae] with y hy
    apply ext_inner_right ℝ; intro w
    have hw0 : ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), w⟫_ℝ = w 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [EuclideanSpace.single, RCLike.inner_apply]
    have he1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [inner_toEuclideanLin_eq_sum, real_inner_smul_left, Fin.sum_univ_one, Fin.sum_univ_one,
      hw0, PiLp.add_apply, hy, he1]
    have hcancel : a y * (1 + (c_h * (a y)⁻¹ - 1)) = c_h := by
      field_simp [(ha_pos y).ne']; ring
    change a y * (1 + (c_h * (a y)⁻¹ - 1)) * w 0 = c_h * w 0
    rw [hcancel]
  have hχ_eq : χ = periodicCellCorrector A 0 := by
    refine (existsUnique_periodicCellCorrector A 0).unique (fun v ↦ ?_)
      (fun v ↦ periodicDirectionalCorrector_eq A (EuclideanSpace.single 0 1) v)
    have hae : (fun y ↦ ⟪Matrix.toEuclideanLin (A y)
          (EuclideanSpace.single 0 1 + pGrad 1 χ.1 y), pGrad 1 v.1 y⟫_ℝ) =ᵐ[μ]
        fun y ↦ c_h * (pGrad 1 v.1 y) 0 := by
      filter_upwards [hflux_ae] with y hy
      rw [hy, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_one]
      simp [EuclideanSpace.single, RCLike.inner_apply]
    rw [integral_congr_ae hae, integral_const_mul,
      integral_periodicGradL2_coord_eq_zero v.1 0, mul_zero]
  rw [periodicHomogenizedMatrix_apply, ← hχ_eq]
  have hae_hom : (fun y ↦ ⟪Matrix.toEuclideanLin (A y)
        (EuclideanSpace.single 0 1 + pGrad 1 χ.1 y), EuclideanSpace.single 0 1⟫_ℝ) =ᵐ[μ]
      fun _ ↦ c_h := by
    filter_upwards [hflux_ae] with y hy
    rw [hy, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_single_one 0, one_pow, mul_one]
  rw [integral_congr_ae hae_hom, integral_const,
    periodicBoxMeasure_real_univ 1 zero_le_one, one_pow, one_smul]

/-- Half-torus subset `{y ∈ 𝕋¹ | 0 ≤ Im(e₁(y))}` (`y_0 ∈ [0, 1/2] mod ℤ`) of
`UnitAddTorus (Fin 1)`. -/
def halfTorus1D : Set (UnitAddTorus (Fin 1)) :=
  {y | 0 ≤ (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ)) y).im}

private lemma measurableSet_halfTorus1D : MeasurableSet halfTorus1D :=
  measurableSet_Ici.preimage
    (Complex.continuous_im.comp (UnitAddTorus.mFourier _).continuous).measurable

/-- Concrete 1-periodic two-phase layered conductivity `a(y) = 1` on `[0, 1/2]` and `a(y) = 3`
on `(1/2, 1)`. -/
def layeredConductivity1D : PeriodicEllipticMatrix 1 where
  toFun y := by
    classical exact (if y ∈ halfTorus1D then (1 : ℝ) else 3) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  lam := 1
  Lam := 3
  lam_pos := zero_lt_one
  lam_le_Lam := by norm_num
  measurable_entry i j := by
    classical
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have heq : (fun y : UnitAddTorus (Fin 1) ↦
        ((if y ∈ halfTorus1D then (1 : ℝ) else 3) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0) =
        halfTorus1D.indicator (fun _ ↦ (-2 : ℝ)) + fun _ ↦ (3 : ℝ) := by
      ext y; by_cases hy : y ∈ halfTorus1D <;> simp [hy]; norm_num
    rw [heq]; exact (measurable_const.indicator measurableSet_halfTorus1D).add measurable_const
  elliptic_lower y ξ := by
    classical
    have hval : (1 : ℝ) ≤ if y ∈ halfTorus1D then (1 : ℝ) else 3 := by split_ifs <;> norm_num
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hval (sq_nonneg _)
  elliptic_upper y ξ η := by
    classical
    have hval : |if y ∈ halfTorus1D then (1 : ℝ) else 3| ≤ 3 := by split_ifs <;> norm_num
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_left, abs_mul]
    calc |if y ∈ halfTorus1D then (1 : ℝ) else 3| * |⟪ξ, η⟫_ℝ|
        ≤ 3 * (‖ξ‖ * ‖η‖) :=
          mul_le_mul hval (abs_real_inner_le_norm ξ η) (abs_nonneg _) (by norm_num)
      _ = 3 * ‖ξ‖ * ‖η‖ := by ring

private lemma mem_halfTorus1D_of_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((fun _ : Fin 1 ↦ (t : UnitAddCircle)) ∈ halfTorus1D) ↔ t ≤ 1 / 2 := by
  have him : (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ))
      (fun _ : Fin 1 ↦ (t : UnitAddCircle))).im = Real.sin (2 * Real.pi * t) := by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    have harg : (2 * ↑Real.pi * Complex.I * ∑ _ : Fin 1, ((1 : ℤ) : ℂ) * (t : ℂ)) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      rw [Fin.sum_univ_one]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  change 0 ≤ (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ (1 : ℤ))
    (fun _ : Fin 1 ↦ (t : UnitAddCircle))).im ↔ t ≤ 1 / 2
  rw [him]
  refine ⟨fun hsin ↦ ?_, fun hle ↦ Real.sin_nonneg_of_nonneg_of_le_pi
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])⟩
  by_contra hgt; push Not at hgt
  have hpos : 0 < Real.sin (2 * Real.pi * t - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have heq : Real.sin ((2 * Real.pi * t - Real.pi) + Real.pi) =
      -Real.sin (2 * Real.pi * t - Real.pi) := Real.sin_add_pi _
  have harg2 : (2 * Real.pi * t - Real.pi) + Real.pi = 2 * Real.pi * t := by ring
  rw [harg2] at heq; linarith

private lemma integral_two_phase_1D (c₁ c₂ : ℝ) :
    (∫ y, (by classical exact if y ∈ halfTorus1D then c₁ else c₂) ∂(boxMeas 1)) =
      (c₁ + c₂) / 2 := by
  classical
  rw [integral_periodicBoxMeasure_eq_setIntegral_cube zero_lt_one]
  let Q1 : Set (Fin 1 → ℝ) := {y | ∀ i : Fin 1, y i ∈ Set.Ioc 0 1}
  have hstep1 :
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Ioc 0 1},
        if (fun i : Fin 1 ↦ ((x i / 1 : ℝ) : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂) =
      ∫ y in Q1,
        if (fun i : Fin 1 ↦ ((y i / 1 : ℝ) : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂ := by
    simpa [Q1] using (PiLp.volume_preserving_ofLp (Fin 1)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 1 → ℝ ↦
        if (fun i : Fin 1 ↦ ((y i / 1 : ℝ) : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂) Q1
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hstep2 : (∫ y in Q1,
        if (fun i : Fin 1 ↦ ((y i / 1 : ℝ) : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂) =
      ∫ t in Set.Ioc (0 : ℝ) 1,
        if (fun _ : Fin 1 ↦ (t : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂ := by
    have h2 := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      e1.measurableEmbedding
      (fun t : ℝ ↦ if (fun _ : Fin 1 ↦ (t : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂)
      (Set.Ioc 0 1)
    have hpre1 : e1 ⁻¹' Set.Ioc (0 : ℝ) 1 = Q1 := by ext y; simp [Q1, e1, Unique.forall_iff]
    rw [hpre1] at h2
    have hQ1_meas : MeasurableSet Q1 :=
      ((measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).preimage
        (continuous_apply (0 : Fin 1)).measurable).congr
        (by ext y; simp [Q1, Unique.forall_iff])
    refine Eq.trans ?_ h2
    refine setIntegral_congr_fun hQ1_meas fun y _ ↦ ?_
    have hfun : (fun i : Fin 1 ↦ ((y i / 1 : ℝ) : UnitAddCircle)) =
        fun _ : Fin 1 ↦ ((e1 y : ℝ) : UnitAddCircle) := by
      ext i; rw [Subsingleton.elim i 0, div_one]; rfl
    rw [hfun]
  rw [hstep1, hstep2, integral_Ioc_eq_integral_Ioo]
  have h12 : (volume : Measure ℝ) {(1 / 2 : ℝ)} = 0 := measure_singleton (1 / 2 : ℝ)
  have hae : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1),
      (if (fun _ : Fin 1 ↦ (t : UnitAddCircle)) ∈ halfTorus1D then c₁ else c₂) =
        (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ c₁ - c₂) t + c₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr h12)] with t ht hne
    rw [mem_halfTorus1D_of_Ioo ht.1 ht.2, Set.indicator_apply]
    have hne' : t ≠ 1 / 2 := hne
    by_cases hlt : t < 1 / 2
    · rw [ite_eq_left hlt.le, ite_eq_left ⟨ht.1, hlt⟩]; ring
    · have hnle : ¬ t ≤ 1 / 2 := fun hle ↦ hne' (le_antisymm hle (not_lt.mp hlt))
      have hnmem : t ∉ Set.Ioo (0 : ℝ) (1 / 2) := fun hm ↦ hlt hm.2
      rw [ite_eq_right hnle, ite_eq_right hnmem, zero_add]
  have hint1 : IntegrableOn ((Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ c₁ - c₂))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Ioo
  have hint2 : IntegrableOn (fun _ : ℝ ↦ c₂) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  rw [integral_congr_ae hae, integral_add hint1 hint2, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_right (by norm_num)),
    setIntegral_const, setIntegral_const, Measure.real, Measure.real,
    Real.volume_Ioo, Real.volume_Ioo]
  norm_num; ring

/-- **Non-Degenerate Witness: 1D Harmonic-Mean Exact Homogenization (`3/2 < 2`)** on
`layeredConductivity1D` (`a = 1` on `[0, 1/2]`, `a = 3` on `(1/2, 1)`). -/
private theorem onedim_harmonic_mean_homog_witness :
    periodicHomogenizedMatrix layeredConductivity1D 0 0 = 3 / 2 ∧
      (∫ y, layeredConductivity1D y 0 0 ∂(UnitAddTorus.periodicBoxMeasure 1 1)) = 2 ∧
      periodicHomogenizedMatrix layeredConductivity1D 0 0 <
        ∫ y, layeredConductivity1D y 0 0 ∂(UnitAddTorus.periodicBoxMeasure 1 1) := by
  classical
  have hval : ∀ y : UnitAddTorus (Fin 1),
      layeredConductivity1D y 0 0 = if y ∈ halfTorus1D then (1 : ℝ) else 3 := fun y ↦ by
    change ((if y ∈ halfTorus1D then (1 : ℝ) else 3) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = _
    simp
  have hinv : ∀ y : UnitAddTorus (Fin 1),
      (layeredConductivity1D y 0 0)⁻¹ = if y ∈ halfTorus1D then (1 : ℝ) else 1 / 3 := fun y ↦ by
    rw [hval y]; split_ifs <;> norm_num
  have harith : (∫ y, layeredConductivity1D y 0 0 ∂(boxMeas 1)) = 2 := by
    simp_rw [hval]; exact (integral_two_phase_1D 1 3).trans (by norm_num)
  have hharm : periodicHomogenizedMatrix layeredConductivity1D 0 0 = 3 / 2 := by
    rw [periodicHomogenizedMatrix_dim_one_apply]; simp_rw [hinv]
    rw [integral_two_phase_1D 1 (1 / 3)]; norm_num
  exact ⟨hharm, harith, by linarith⟩

end OneDimHarmonicMeanWitness
end EllipticHomogenization
end
