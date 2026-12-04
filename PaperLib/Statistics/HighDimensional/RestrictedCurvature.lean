module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Restricted Strong Convexity, Restricted Smoothness, and Spectral Bridges

Deterministic restricted strong convexity (`Matrix.HasRestrictedStrongConvexity`) and restricted
smoothness (`Matrix.HasRestrictedSmoothness`) conditions on the normalized empirical design
seminorm `Matrix.designNormSq`, together with order monotonicity, Rayleigh-quotient spectral
bridges, stacked-block bounds, measurability, and concrete boundary/identity witnesses.

## Main declarations

* `Matrix.HasRestrictedStrongConvexity`, `Matrix.HasRestrictedSmoothness`: quadratic RSC/RSM
  predicates on `Matrix M J ℝ` with curvature and $\ell_1$-penalty tolerances.
* `Matrix.hasRestrictedStrongConvexity_of_quad_form`,
  `Matrix.hasRestrictedSmoothness_of_quad_form`: Rayleigh eigenvalue bridges from population
  covariance quadratic forms to Euclidean $\ell_2$ RSC/RSM bounds.
* `Matrix.dotProduct_mulVec_eq_norm_sq_sqrt`,
  `Matrix.dotProduct_mulVec_le_supDiag_mul_vecL1Norm_sq`: PSD square-root quadratic identity and
  maximum-diagonal $\ell_1^2$ domination.
* `Matrix.designNormSq_block_le_card_mul`,
  `Matrix.HasRestrictedSmoothness.block_of_stacked`: stacked-block design inequalities for
  distributed matrix blocks.
* `Matrix.measurableSet_rsc_rsm`: Borel measurability of the joint quadratic RSC/RSM event.
* `Matrix.zero_hasRestrictedStrongConvexity`, `Matrix.zero_hasRestrictedSmoothness`,
  `Matrix.one_hasRestrictedStrongConvexity`, `Matrix.one_hasRestrictedSmoothness`: zero and
  identity non-vacuity/sharpness witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Definitions, Monotonicity, and Elementary Witnesses -/

section RestrictedCurvature

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Restricted strong convexity (RSC) of a real design matrix $X \in \mathbb{R}^{M \times J}$
with curvature $\mu$ and $\ell_1$-penalty $\tau$:
$\mu \|u\|_2^2 - \tau \|u\|_1^2 \le \|X u\|_n^2$ for all $u \in \mathbb{R}^J$. -/
def HasRestrictedStrongConvexity (X : Matrix M J ℝ) (μ τ : ℝ) : Prop :=
  ∀ u : J → ℝ, μ * vecL2NormSq u - τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u

/-- Definitional unfolding of `Matrix.HasRestrictedStrongConvexity`. -/
lemma hasRestrictedStrongConvexity_def (X : Matrix M J ℝ) (μ τ : ℝ) :
    X.HasRestrictedStrongConvexity μ τ =
      (∀ u : J → ℝ, μ * vecL2NormSq u - τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u) := rfl

/-- Characterization of `Matrix.HasRestrictedStrongConvexity`. -/
@[simp, grind =] lemma hasRestrictedStrongConvexity_iff {X : Matrix M J ℝ} {μ τ : ℝ} :
    X.HasRestrictedStrongConvexity μ τ ↔
      ∀ u : J → ℝ, μ * vecL2NormSq u - τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u := Iff.rfl

/-- Monotonicity of `Matrix.HasRestrictedStrongConvexity`: decreasing the curvature $\mu$ or
increasing the tolerance $\tau$ preserves RSC. -/
lemma HasRestrictedStrongConvexity.mono {X : Matrix M J ℝ} {μ₁ μ₂ τ₁ τ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hτ : τ₂ ≤ τ₁) (hRSC : X.HasRestrictedStrongConvexity μ₂ τ₂) :
    X.HasRestrictedStrongConvexity μ₁ τ₁ := fun u ↦ by
  have h1 := mul_le_mul_of_nonneg_right hμ (vecL2NormSq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg (vecL1Norm u))
  linarith [hRSC u]

/-- Restricted smoothness (RSM) of a real design matrix $X \in \mathbb{R}^{M \times J}$
with curvature $L$ and $\ell_1$-penalty $\tau$:
$\|X u\|_n^2 \le L \|u\|_2^2 + \tau \|u\|_1^2$ for all $u \in \mathbb{R}^J$. -/
def HasRestrictedSmoothness (X : Matrix M J ℝ) (L τ : ℝ) : Prop :=
  ∀ u : J → ℝ, designNormSq X u ≤ L * vecL2NormSq u + τ * (vecL1Norm u) ^ 2

/-- Definitional unfolding of `Matrix.HasRestrictedSmoothness`. -/
lemma hasRestrictedSmoothness_def (X : Matrix M J ℝ) (L τ : ℝ) :
    X.HasRestrictedSmoothness L τ =
      (∀ u : J → ℝ, designNormSq X u ≤ L * vecL2NormSq u + τ * (vecL1Norm u) ^ 2) := rfl

/-- Characterization of `Matrix.HasRestrictedSmoothness`. -/
@[simp, grind =] lemma hasRestrictedSmoothness_iff {X : Matrix M J ℝ} {L τ : ℝ} :
    X.HasRestrictedSmoothness L τ ↔
      ∀ u : J → ℝ, designNormSq X u ≤ L * vecL2NormSq u + τ * (vecL1Norm u) ^ 2 := Iff.rfl

/-- Monotonicity of `Matrix.HasRestrictedSmoothness`: increasing the smoothness parameter $L$ or
tolerance $\tau$ preserves RSM. -/
lemma HasRestrictedSmoothness.mono {X : Matrix M J ℝ} {L₁ L₂ τ₁ τ₂ : ℝ}
    (hL : L₁ ≤ L₂) (hτ : τ₁ ≤ τ₂) (hRSM : X.HasRestrictedSmoothness L₁ τ₁) :
    X.HasRestrictedSmoothness L₂ τ₂ := fun u ↦ by
  have h1 := mul_le_mul_of_nonneg_right hL (vecL2NormSq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_right hτ (sq_nonneg (vecL1Norm u))
  linarith [hRSM u]

/-- The zero design matrix satisfies RSC for all $\mu \le 0$ and $\tau \ge 0$. -/
lemma zero_hasRestrictedStrongConvexity {μ τ : ℝ} (hμ : μ ≤ 0) (hτ : 0 ≤ τ) :
    (0 : Matrix M J ℝ).HasRestrictedStrongConvexity μ τ := fun u ↦ by
  simp only [zero_designNormSq]
  have h1 : μ * vecL2NormSq u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ (vecL2NormSq_nonneg u)
  have h2 : 0 ≤ τ * (vecL1Norm u) ^ 2 := mul_nonneg hτ (sq_nonneg _)
  linarith

/-- The zero design matrix satisfies RSM for all $L \ge 0$ and $\tau \ge 0$. -/
lemma zero_hasRestrictedSmoothness {L τ : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ) :
    (0 : Matrix M J ℝ).HasRestrictedSmoothness L τ := fun u ↦ by
  simp only [zero_designNormSq]
  exact add_nonneg (mul_nonneg hL (vecL2NormSq_nonneg u)) (mul_nonneg hτ (sq_nonneg _))

/-- Exact identity-matrix RSC witness: `(1 : Matrix J J ℝ)` has curvature `1 / card J` with zero
$\ell_1$-penalty (`τ = 0`). -/
theorem one_hasRestrictedStrongConvexity [DecidableEq J] :
    (1 : Matrix J J ℝ).HasRestrictedStrongConvexity (1 / (Fintype.card J : ℝ)) 0 := fun u ↦ by
  rw [designNormSq_def, vecL2NormSq_def]
  simp only [Matrix.one_mulVec, zero_mul, sub_zero, le_refl]

/-- Exact identity-matrix RSM witness: `(1 : Matrix J J ℝ)` has smoothness `1 / card J` with zero
$\ell_1$-penalty (`τ = 0`). -/
theorem one_hasRestrictedSmoothness [DecidableEq J] :
    (1 : Matrix J J ℝ).HasRestrictedSmoothness (1 / (Fintype.card J : ℝ)) 0 := fun u ↦ by
  rw [designNormSq_def, vecL2NormSq_def]
  simp only [Matrix.one_mulVec, zero_mul, add_zero, le_refl]

end RestrictedCurvature

/-! ### 2. Spectral, Quadratic-Form, Stacked-Block, and Measurability Bridges -/

section SpectralAndBlockBridges

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (u : J → ℝ) :
    u ⬝ᵥ (A *ᵥ u) = ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma vecL2NormSq_eq_norm_sq_toLp {J : Type*} [Fintype J] (u : J → ℝ) :
    vecL2NormSq u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [vecL2NormSq_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Spectral bridge for RSC**: if `Cov` is Hermitian on a nonempty finite index type `J` and `X`
satisfies `α * (u ⬝ᵥ Cov *ᵥ u) - τ * ‖u‖₁^2 ≤ designNormSq X u` (`0 ≤ α`), then `X` satisfies RSC
with curvature `α * λ_min(Cov)`. -/
theorem hasRestrictedStrongConvexity_of_quad_form {M J : Type*} [Fintype M] [Fintype J]
    [DecidableEq J] [Nonempty J] {X : Matrix M J ℝ} {Cov : Matrix J J ℝ} (hCov : Cov.IsHermitian)
    {α τ : ℝ} (hα : 0 ≤ α)
    (hQuad : ∀ u : J → ℝ, α * (u ⬝ᵥ (Cov *ᵥ u)) - τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u) :
    X.HasRestrictedStrongConvexity
      (α * hCov.eigenvalues₀ ⟨Fintype.card J - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) τ :=
  fun u ↦ by
  have hray := hCov.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 u)
  rw [← dotProduct_mulVec_eq_inner_toEuclideanLin, ← vecL2NormSq_eq_norm_sq_toLp] at hray
  have hmul : α * (hCov.eigenvalues₀
      ⟨Fintype.card J - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * vecL2NormSq u) ≤
      α * (u ⬝ᵥ (Cov *ᵥ u)) := mul_le_mul_of_nonneg_left hray hα
  linarith [hQuad u]

/-- **Spectral bridge for RSM**: if `Cov` is Hermitian on a nonempty finite index type `J` and `X`
satisfies `designNormSq X u ≤ β * (u ⬝ᵥ Cov *ᵥ u) + τ * ‖u‖₁^2` (`0 ≤ β`), then `X` satisfies RSM
with smoothness `β * λ_max(Cov)`. -/
theorem hasRestrictedSmoothness_of_quad_form {M J : Type*} [Fintype M] [Fintype J]
    [DecidableEq J] [Nonempty J] {X : Matrix M J ℝ} {Cov : Matrix J J ℝ} (hCov : Cov.IsHermitian)
    {β τ : ℝ} (hβ : 0 ≤ β)
    (hQuad : ∀ u : J → ℝ, designNormSq X u ≤ β * (u ⬝ᵥ (Cov *ᵥ u)) + τ * (vecL1Norm u) ^ 2) :
    X.HasRestrictedSmoothness (β * hCov.eigenvalues₀ ⟨0, Fintype.card_pos⟩) τ := fun u ↦ by
  have hray := hCov.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 u)
  rw [← dotProduct_mulVec_eq_inner_toEuclideanLin, ← vecL2NormSq_eq_norm_sq_toLp] at hray
  have hmul : β * (u ⬝ᵥ (Cov *ᵥ u)) ≤
      β * (hCov.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * vecL2NormSq u) :=
    mul_le_mul_of_nonneg_left hray hβ
  linarith [hQuad u]

/-- For positive semidefinite `Cov`,
`u ⬝ᵥ Cov *ᵥ u = ‖(CFC.sqrt Cov).toEuclideanLin (toLp 2 u)‖ ^ 2`. -/
lemma dotProduct_mulVec_eq_norm_sq_sqrt {J : Type*} [Fintype J] [DecidableEq J]
    {Cov : Matrix J J ℝ} (hCov : Cov.PosSemidef) (u : J → ℝ) :
    u ⬝ᵥ (Cov *ᵥ u) = ‖(CFC.sqrt Cov).toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2 := by
  have hid := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin Cov (1 : Matrix J J ℝ)
    (WithLp.toLp 2 u)
  have hsq : CFC.sqrt Cov * 1 * CFC.sqrt Cov = Cov := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self Cov hCov.nonneg]
  rw [hsq] at hid
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin, ← hid]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]
  rfl

private lemma norm_toEuclideanLin_sqrt_single_sq {J : Type*} [Fintype J] [DecidableEq J]
    {Cov : Matrix J J ℝ} (hCov : Cov.PosSemidef) (j : J) :
    ‖(CFC.sqrt Cov).toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 = Cov j j := by
  have hsingle : EuclideanSpace.single j (1 : ℝ) = WithLp.toLp 2 (Pi.single j (1 : ℝ)) := rfl
  rw [hsingle, ← dotProduct_mulVec_eq_norm_sq_sqrt hCov]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- For positive semidefinite `Cov` on a nonempty finite index type `J`, the quadratic form
`u ⬝ᵥ Cov *ᵥ u` is bounded by `(max_j Cov j j) * ‖u‖₁^2`. -/
theorem dotProduct_mulVec_le_supDiag_mul_vecL1Norm_sq {J : Type*} [Fintype J] [Nonempty J]
    {Cov : Matrix J J ℝ} (hCov : Cov.PosSemidef) (u : J → ℝ) :
    u ⬝ᵥ (Cov *ᵥ u) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ Cov j j) * (vecL1Norm u) ^ 2 := by
  classical
  set ζ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ Cov j j
  have hζ_nonneg : 0 ≤ ζ :=
    (hCov.diag_nonneg (i := Classical.arbitrary J)).trans
      (Finset.le_sup' (fun j ↦ Cov j j) (Finset.mem_univ _))
  have hdecomp : WithLp.toLp 2 u = ∑ j : J, u j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hnorm_le : ‖(CFC.sqrt Cov).toEuclideanLin (WithLp.toLp 2 u)‖ ≤
      Real.sqrt ζ * vecL1Norm u := by
    rw [hdecomp, map_sum]
    calc ‖∑ j : J, (CFC.sqrt Cov).toEuclideanLin (u j • EuclideanSpace.single j (1 : ℝ))‖
        ≤ ∑ j : J, ‖u j • (CFC.sqrt Cov).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ := by
          simpa [map_smul] using norm_sum_le Finset.univ fun j : J ↦
            u j • (CFC.sqrt Cov).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))
      _ = ∑ j : J, |u j| * ‖(CFC.sqrt Cov).toEuclideanLin (EuclideanSpace.single j (1 : ℝ))‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : J, |u j| * Real.sqrt ζ := Finset.sum_le_sum fun j _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← Real.sqrt_sq (norm_nonneg _), norm_toEuclideanLin_sqrt_single_sq hCov j]
          exact Real.sqrt_le_sqrt (Finset.le_sup' (fun k ↦ Cov k k) (Finset.mem_univ j))
      _ = Real.sqrt ζ * vecL1Norm u := by
          rw [← Finset.sum_mul, mul_comm, vecL1Norm_def]
  rw [dotProduct_mulVec_eq_norm_sq_sqrt hCov]
  calc ‖(CFC.sqrt Cov).toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2
      ≤ (Real.sqrt ζ * vecL1Norm u) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ζ * (vecL1Norm u) ^ 2 := by rw [mul_pow, Real.sq_sqrt hζ_nonneg]

/-- Each local block's empirical design seminorm is bounded by `m` times the stacked global design
seminorm. -/
theorem designNormSq_block_le_card_mul {ι ν κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ν] [Fintype κ] (X : ι → Matrix ν κ ℝ) (i : ι) (u : κ → ℝ) :
    designNormSq (X i) u ≤ (Fintype.card ι : ℝ) *
      designNormSq (Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j) u := by
  let S : Matrix (ι × ν) κ ℝ := Matrix.of fun p j ↦ X p.1 p.2 j
  have hmulVec (p : ι × ν) : S.mulVec u p = (X p.1).mulVec u p.2 := rfl
  have hsum : ∑ p : ι × ν, (S.mulVec u p) ^ 2 = ∑ a : ι, ∑ r : ν, ((X a).mulVec u r) ^ 2 := by
    simp_rw [hmulVec, Fintype.sum_prod_type]
  have hsingle : ∑ r : ν, ((X i).mulVec u r) ^ 2 ≤ ∑ a : ι, ∑ r : ν, ((X a).mulVec u r) ^ 2 :=
    Finset.single_le_sum (f := fun a ↦ ∑ r : ν, ((X a).mulVec u r) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [designNormSq_def, designNormSq_def, hsum, Fintype.card_prod, Nat.cast_mul]
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcancel : (Fintype.card ι : ℝ) *
      ((1 / ((Fintype.card ι : ℝ) * (Fintype.card ν : ℝ))) *
        ∑ a : ι, ∑ r : ν, ((X a).mulVec u r) ^ 2) =
      (1 / (Fintype.card ν : ℝ)) * ∑ a : ι, ∑ r : ν, ((X a).mulVec u r) ^ 2 := by
    field_simp [hm.ne']
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left hsingle (one_div_nonneg.mpr (Nat.cast_nonneg _))

/-- Global RSM on a stacked matrix immediately yields local RSM on every block with parameters
scaled by `Fintype.card ι`. -/
theorem HasRestrictedSmoothness.block_of_stacked {ι ν κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ν] [Fintype κ] {X : ι → Matrix ν κ ℝ} {L τ : ℝ}
    (hS : (Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j).HasRestrictedSmoothness L τ)
    (i : ι) :
    (X i).HasRestrictedSmoothness ((Fintype.card ι : ℝ) * L) ((Fintype.card ι : ℝ) * τ) :=
  fun u ↦ by
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc designNormSq (X i) u
      ≤ (Fintype.card ι : ℝ) *
          designNormSq (Matrix.of fun p : ι × ν ↦ fun j : κ ↦ X p.1 p.2 j) u :=
        designNormSq_block_le_card_mul X i u
    _ ≤ (Fintype.card ι : ℝ) * (L * vecL2NormSq u + τ * (vecL1Norm u) ^ 2) :=
        mul_le_mul_of_nonneg_left (hS u) hm
    _ = ((Fintype.card ι : ℝ) * L) * vecL2NormSq u +
          ((Fintype.card ι : ℝ) * τ) * (vecL1Norm u) ^ 2 := by ring

/-- Borel measurability of the joint quadratic RSC/RSM event on `Matrix M J ℝ`. -/
theorem measurableSet_rsc_rsm {M J : Type*} [Fintype M] [Fintype J]
    (Cov : Matrix J J ℝ) (τ : ℝ) :
    MeasurableSet { X : Matrix M J ℝ |
      (∀ u : J → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
          τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u) ∧
      (∀ u : J → ℝ, designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
          τ * (vecL1Norm u) ^ 2) } := by
  have hcont (u : J → ℝ) : Continuous fun X : Matrix M J ℝ ↦ designNormSq X u := by
    simp_rw [designNormSq_def]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    have hmul : Continuous fun X : Matrix M J ℝ ↦ ∑ j : J, X i j * u j :=
      continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const
    exact hmul.pow 2
  have hset :
      { X : Matrix M J ℝ |
        (∀ u : J → ℝ, (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
            τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u) ∧
        (∀ u : J → ℝ, designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
            τ * (vecL1Norm u) ^ 2) } =
      (⋂ u : J → ℝ, { X : Matrix M J ℝ |
        (1 / 2 : ℝ) * (u ⬝ᵥ (Cov *ᵥ u)) -
          τ * (vecL1Norm u) ^ 2 ≤ designNormSq X u }) ∩
      (⋂ u : J → ℝ, { X : Matrix M J ℝ |
        designNormSq X u ≤ 2 * (u ⬝ᵥ (Cov *ᵥ u)) +
          τ * (vecL1Norm u) ^ 2 }) := by
    ext X; simp [Set.mem_iInter]
  rw [hset]
  refine ((isClosed_iInter fun u ↦ isClosed_le continuous_const (hcont u)).inter
    (isClosed_iInter fun u ↦ isClosed_le (hcont u) continuous_const)).measurableSet

end SpectralAndBlockBridges

end Matrix
