/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Coordinate-Free Trudinger Interior Gradient Estimate for $k$-Hessian Equations

This module proves `TauCeti.PDE.ball_trudinger_gradient_bound`: for any $C^3$ strictly
$k$-admissible solution $v$ of $S_k(D^2 v) = \delta > 0$ on $B(x_0, R)$ satisfying $m \le v \le M$,
every $x \in B(x_0, R/2)$ satisfies
`‖fderiv ℝ v x‖ ≤ 128 * Real.sqrt (n + 1 : ℝ) * (M - m) / R`,
with a constant completely independent of $\delta > 0$.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "Bilin" => (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
  EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)

private def flipEval (r : E) : Bilin →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => B.flip r
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl }

private theorem opNorm_sq_eq_sum_basis (L : E →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin (n + 1), (L (EuclideanSpace.single i 1)) ^ 2 := by
  let g : E := WithLp.toLp 2 (fun i => L (EuclideanSpace.single i 1))
  have hLg : ∀ v : E, L v = ⟪g, v⟫ := fun v => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr v]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, g]
  have hle1 : ‖L‖ ≤ ‖g‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v => by
      rw [hLg v, Real.norm_eq_abs]; exact abs_real_inner_le_norm g v
  have hle2 : ‖g‖ ≤ ‖L‖ := by
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
      have hsq : ‖g‖ ^ 2 ≤ ‖L‖ * ‖g‖ := by
        rw [← real_inner_self_eq_norm_sq, ← hLg g]
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using L.le_opNorm g)
      nlinarith only [hg_pos, hsq]
  have hnorm : ‖L‖ = ‖g‖ := le_antisymm hle1 hle2
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  simp [g]

private theorem psd_quadForm_le_trace_mul_sq {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hF : F.PosSemidef) (z : Fin (n + 1) → ℝ) :
    z ⬝ᵥ (F *ᵥ z) ≤ F.trace * (z ⬝ᵥ z) := by
  have hH : F.IsHermitian := hF.1
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (hH.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  set μ : Fin (n + 1) → ℝ := hH.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : F = U * Matrix.diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hH.spectral_theorem
  have hμ_nn : ∀ i : Fin (n + 1), 0 ≤ μ i := fun i => hF.eigenvalues_nonneg i
  have htr : F.trace = ∑ i : Fin (n + 1), μ i := hH.trace_eq_sum_eigenvalues
  have hq : z ⬝ᵥ (F *ᵥ z) = ∑ i : Fin (n + 1), μ i * (Uᵀ *ᵥ z) i ^ 2 := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      show z ᵥ* U = Uᵀ *ᵥ z from (Matrix.mulVec_transpose U z).symm]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnorm : (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) = z ⬝ᵥ z := by
    calc (Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z) = (z ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ z) := by
          rw [← Matrix.mulVec_transpose]
      _ = z ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ z)) := (dotProduct_mulVec z U (Uᵀ *ᵥ z)).symm
      _ = z ⬝ᵥ ((U * Uᵀ) *ᵥ z) := by rw [mulVec_mulVec]
      _ = z ⬝ᵥ z := by rw [hU_mul, one_mulVec]
  rw [hq, htr, ← hnorm]
  calc ∑ i : Fin (n + 1), μ i * (Uᵀ *ᵥ z) i ^ 2
      ≤ ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), μ j) * (Uᵀ *ᵥ z) i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hμ_nn j) (Finset.mem_univ i)) (sq_nonneg _)
    _ = (∑ j : Fin (n + 1), μ j) * ((Uᵀ *ᵥ z) ⬝ᵥ (Uᵀ *ᵥ z)) := by
        rw [← Finset.mul_sum]; simp [dotProduct, sq]

private theorem psd_quadForm_add_le {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hF : F.PosSemidef) (x y : Fin (n + 1) → ℝ) :
    (x + y) ⬝ᵥ (F *ᵥ (x + y)) ≤ 2 * (x ⬝ᵥ (F *ᵥ x)) + 2 * (y ⬝ᵥ (F *ᵥ y)) := by
  have hsub_nn : 0 ≤ (x - y) ⬝ᵥ (F *ᵥ (x - y)) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hF).2 (x - y)
  have hF_t : Fᵀ = F := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.1.eq
  have hsym : x ⬝ᵥ (F *ᵥ y) = y ⬝ᵥ (F *ᵥ x) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hF_t, dotProduct_comm]
  have h1 : (x + y) ⬝ᵥ (F *ᵥ (x + y)) =
      x ⬝ᵥ (F *ᵥ x) + 2 * (x ⬝ᵥ (F *ᵥ y)) + y ⬝ᵥ (F *ᵥ y) := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]; ring
  have h2 : (x - y) ⬝ᵥ (F *ᵥ (x - y)) =
      x ⬝ᵥ (F *ᵥ x) - 2 * (x ⬝ᵥ (F *ᵥ y)) + y ⬝ᵥ (F *ᵥ y) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
  linarith only [hsub_nn, h1, h2]

private theorem psd_quadForm_sum_le {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hF : F.PosSemidef) (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {u : Fin (n + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    (H *ᵥ u) ⬝ᵥ (F *ᵥ (H *ᵥ u)) ≤
      ∑ i : Fin (n + 1), (H *ᵥ Pi.single i 1) ⬝ᵥ (F *ᵥ (H *ᵥ Pi.single i 1)) := by
  have hH : F.IsHermitian := hF.1
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (hH.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  set μ : Fin (n + 1) → ℝ := hH.eigenvalues
  have hspec : F = U * Matrix.diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, RCLike.ofReal_real_eq_id]
      using hH.spectral_theorem
  have hq : ∀ z : Fin (n + 1) → ℝ,
      z ⬝ᵥ (F *ᵥ z) = ∑ m : Fin (n + 1), μ m * (Uᵀ *ᵥ z) m ^ 2 := fun z => by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      show z ᵥ* U = Uᵀ *ᵥ z from (Matrix.mulVec_transpose U z).symm]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hq (H *ᵥ u)]
  simp_rw [hq (H *ᵥ Pi.single _ 1)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hF.eigenvalues_nonneg m)
  have hlin : (Uᵀ *ᵥ (H *ᵥ u)) m =
      ∑ i : Fin (n + 1), u i * (Uᵀ *ᵥ (H *ᵥ Pi.single i 1)) m := by
    have hu_exp : u = ∑ i : Fin (n + 1), u i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu_exp]
    simp only [mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
    u (fun i => (Uᵀ *ᵥ (H *ᵥ Pi.single i 1)) m)
  have hu_sq : ∑ i : Fin (n + 1), u i ^ 2 = 1 := by simpa [dotProduct, sq] using hu
  rw [hu_sq, one_mul] at hcs
  exact hcs

private theorem exp_one_eighth_le : Real.exp (1 / 8 : ℝ) ≤ 3 / 2 := by
  have hpow : (Real.exp (1 / 8 : ℝ)) ^ 8 ≤ (3 / 2 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have h1 : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 := by norm_num
    rw [h1]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h32 : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ 8 := by norm_num
    linarith only [he, h32]
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 8 ≠ 0)).1 hpow

/-- Symmetry of the third Fréchet derivative of a `C³` function at a point. -/
private theorem thirdFDeriv_symm {w : E → ℝ} {y : E} (hw : ContDiffAt ℝ 3 w y) (a b c : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y a b c =
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y c b a := by
  have hD2_sym : ∀ᶠ z in 𝓝 y, ∀ u v : E,
      _root_.fderiv ℝ (_root_.fderiv ℝ w) z u v =
        _root_.fderiv ℝ (_root_.fderiv ℝ w) z v u := by
    filter_upwards [hw.eventually (by norm_num)] with z hz u v
    exact (hz.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) u v
  have hswap23 : ∀ p q r : E,
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y p q r =
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y p r q := fun p q r => by
    have hfd : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ w))
        (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y) y :=
      (((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z q r)
        (((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y).flip q).flip r) y :=
      ((hfd.clm_apply (hasFDerivAt_const q y)).clm_apply (hasFDerivAt_const r y)).congr_fderiv
        (by ext v; simp)
    have h2 : HasFDerivAt (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z r q)
        (((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y).flip r).flip q) y :=
      ((hfd.clm_apply (hasFDerivAt_const r y)).clm_apply (hasFDerivAt_const q y)).congr_fderiv
        (by ext v; simp)
    have hev : (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z q r) =ᶠ[𝓝 y]
        fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z r q :=
      hD2_sym.mono fun z hz => hz q r
    have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    have := congrArg (fun L : E →L[ℝ] ℝ => L p) huniq
    simpa using this
  have hswap12 : ∀ p q r : E,
      _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y p q r =
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y q p r := fun p q r => by
    have hfc2 : ContDiffAt ℝ 2 (fun z => _root_.fderiv ℝ w z r) y :=
      (hw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have hD1 : _root_.fderiv ℝ (fun t => _root_.fderiv ℝ w t r) =ᶠ[𝓝 y]
        fun z => (_root_.fderiv ℝ (_root_.fderiv ℝ w) z).flip r := by
      filter_upwards [(hw.fderiv_right (m := 2) (by norm_num)).eventually (by norm_num)] with z hz
      have hfd := (hz.differentiableAt (by norm_num)).hasFDerivAt
      rw [(hfd.clm_apply (hasFDerivAt_const r z)).fderiv]
      ext v; simp
    have hD2_apply : ∀ u v : E,
        _root_.fderiv ℝ (_root_.fderiv ℝ (fun t => _root_.fderiv ℝ w t r)) y u v =
          _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y u v r := fun u v => by
      rw [hD1.fderiv_eq]
      have hfd : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ w))
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y) y :=
        (((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have heq_f : (fun z => (_root_.fderiv ℝ (_root_.fderiv ℝ w) z).flip r) =
          (flipEval r) ∘ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) := rfl
      rw [heq_f, ((flipEval r).hasFDerivAt.comp y hfd).fderiv]
      rfl
    rw [← hD2_apply p q, ← hD2_apply q p]
    exact hfc2.isSymmSndFDerivAt (by simp) p q
  calc _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y a b c
      = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y a c b := hswap23 a b c
    _ = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y c a b := hswap12 a c b
    _ = _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y c b a := hswap23 c a b

/-- Differentiating `S_k(D²w) = δ` (constant) at `y` kills
`∑_{a,b} (T_{k-1})_{ab} ∂_a ∂_b ∂_i w`. -/
private theorem sum_newtonTensor_thirdFDeriv_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {w : E → ℝ} {y : E} {δ : ℝ} (hw : ContDiffAt ℝ 3 w y)
    (hpde : ∀ᶠ z in 𝓝 y, elemSymmMatrix k (euclidHessian w z) = δ) (i : Fin (n + 1)) :
    ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      newtonTensor (k - 1) (euclidHessian w y) a b *
        _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
          (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) (EuclideanSpace.single i 1) =
      0 := by
  have hconst : (fun z => elemSymmMatrix k (symMat (_root_.fderiv ℝ (_root_.fderiv ℝ w) z)))
      =ᶠ[𝓝 y] fun _ => δ := by
    filter_upwards [hpde, hw.eventually (by norm_num)] with z hz1 hz2
    rw [symMat_hessianMatrix (hz2.of_le (m := 2) (by norm_num)), hz1]
  have hfd_S := ((contDiff_elemSymmMatrix_symMat k).differentiable (by simp)
    (_root_.fderiv ℝ (_root_.fderiv ℝ w) y)).hasFDerivAt
  have hfd_D2 : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ w))
      (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y) y :=
    (((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := hfd_S.comp y hfd_D2
  have h0 : HasFDerivAt
      (fun z => elemSymmMatrix k (symMat (_root_.fderiv ℝ (_root_.fderiv ℝ w) z)))
      (0 : E →L[ℝ] ℝ) y := (hasFDerivAt_const (𝕜 := ℝ) δ y).congr_of_eventuallyEq hconst
  have heq := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (hcomp.unique h0)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at heq
  rw [fderiv_bilin_eq_sum_gradMat, gradMat_elemSymmMatrix_symMat hk1 hkN,
    symMat_hessianMatrix (hw.of_le (m := 2) (by norm_num))] at heq
  rw [← heq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [thirdFDeriv_symm hw (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
    (EuclideanSpace.single i 1)]

/-- First and second partial derivatives of `z ↦ Real.log (r ^ 2 - ‖z - x₀‖ ^ 2)`. -/
private lemma trudinger_log_cutoff_derivs {x₀ y : E} {r : ℝ}
    (hζ_pos : 0 < r ^ 2 - ‖y - x₀‖ ^ 2) :
    (∀ a : Fin (n + 1),
      _root_.fderiv ℝ (fun z => Real.log (r ^ 2 - ‖z - x₀‖ ^ 2)) y
          (EuclideanSpace.single a 1) =
        -2 * (y - x₀) a / (r ^ 2 - ‖y - x₀‖ ^ 2)) ∧
    (∀ a b : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => Real.log (r ^ 2 - ‖z - x₀‖ ^ 2))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        -(if a = b then (2 : ℝ) / (r ^ 2 - ‖y - x₀‖ ^ 2) else 0) -
          4 * ((y - x₀) a * (y - x₀) b) / (r ^ 2 - ‖y - x₀‖ ^ 2) ^ 2) := by
  set ζ : E → ℝ := fun z => r ^ 2 - ‖z - x₀‖ ^ 2
  have hζ_c2 : ContDiffAt ℝ 2 ζ y :=
    contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hζ_fd : ∀ z : E, HasFDerivAt ζ (-(2 : ℝ) • innerSL ℝ (z - x₀)) z := fun z => by
    have h1 : HasFDerivAt (fun t : E => ‖t - x₀‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (z - x₀)) z := by
      have hsub := (hasFDerivAt_id (𝕜 := ℝ) z).fun_sub (hasFDerivAt_const x₀ z)
      refine hsub.norm_sq.congr_fderiv ?_
      ext v; simp [two_smul]
    simpa [ζ] using (hasFDerivAt_const (r ^ 2) z).fun_sub h1
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have h := (hζ_fd y).log hζ_pos.ne'
    rw [h.fderiv]
    simp only [smul_apply, coe_innerSL_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    ring
  · have hev : _root_.fderiv ℝ (fun z => Real.log (ζ z)) =ᶠ[𝓝 y]
        fun z => (ζ z)⁻¹ • (-(2 : ℝ) • innerSL ℝ (z - x₀)) := by
      filter_upwards [hζ_c2.continuousAt.eventually (lt_mem_nhds hζ_pos)] with z hζz
      exact ((hζ_fd z).log hζz.ne').fderiv
    have hinv : HasFDerivAt (fun z : E => (ζ z)⁻¹)
        ((-(ζ y ^ 2)⁻¹) • (-(2 : ℝ) • innerSL ℝ (y - x₀))) y :=
      (hasDerivAt_inv hζ_pos.ne').comp_hasFDerivAt y (hζ_fd y)
    have hlin : HasFDerivAt (fun z : E => -(2 : ℝ) • innerSL ℝ (z - x₀))
        (-(2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y := by
      have hsub : HasFDerivAt (fun z : E => z - x₀) (ContinuousLinearMap.id ℝ E) y := by
        simpa using (hasFDerivAt_id (𝕜 := ℝ) y).fun_sub (hasFDerivAt_const x₀ y)
      let hbase : E →L[ℝ] E →L[ℝ] ℝ :=
        -(2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
      exact (hbase.hasFDerivAt.comp y hsub).congr_fderiv (by ext u v; simp [hbase])
    have hder := hinv.fun_smul hlin
    rw [hev.fderiv_eq, hder.fderiv]
    have hinner_ab :
        innerSL ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) =
          if a = b then 1 else 0 := by
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
      by_cases hab : a = b <;> simp [hab, EuclideanSpace.single]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      hinner_ab, coe_innerSL_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    change (ζ y)⁻¹ * (-2 * (if a = b then 1 else 0)) +
      (-(ζ y ^ 2)⁻¹ * (-2 * (y - x₀) a)) * (-2 * (y - x₀) b) =
      -(if a = b then (2 : ℝ) / ζ y else 0) - 4 * ((y - x₀) a * (y - x₀) b) / (ζ y) ^ 2
    have hζ_ne : ζ y ≠ 0 := hζ_pos.ne'
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; field_simp [hζ_ne]; ring
    · simp only [hab, ↓reduceIte]; field_simp [hζ_ne]; ring

/-- First and second partial derivatives of
`z ↦ (1 / 2) * Real.log (∑ i, (fderiv ℝ w z e_i) ^ 2)`. -/
private lemma trudinger_log_grad_sq_derivs {y : E} {w : E → ℝ}
    (hw_c3 : ContDiffAt ℝ 3 w y) (hp_pos : 0 < ‖_root_.fderiv ℝ w y‖) :
    let P : E → ℝ := fun z =>
      ∑ i : Fin (n + 1), (_root_.fderiv ℝ w z (EuclideanSpace.single i 1)) ^ 2
    let p : ℝ := ‖_root_.fderiv ℝ w y‖
    let gvec : Fin (n + 1) → ℝ := fun i => _root_.fderiv ℝ w y (EuclideanSpace.single i 1)
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := euclidHessian w y
    let q : Fin (n + 1) → ℝ := H *ᵥ (fun i => gvec i / p)
    (∀ a : Fin (n + 1),
      _root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z)) y (EuclideanSpace.single a 1) =
        q a / p) ∧
    (∀ a b : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        (1 / p ^ 2) * (∑ i : Fin (n + 1), H a i * H b i +
          ∑ i : Fin (n + 1), gvec i *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1)) -
        (2 / p ^ 2) * (q a * q b)) := by
  intro P p gvec H q
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hP_eq : ∀ z : E, P z = ‖_root_.fderiv ℝ w z‖ ^ 2 := fun z =>
    (opNorm_sq_eq_sum_basis (_root_.fderiv ℝ w z)).symm
  have hP_pos : 0 < P y := by rw [hP_eq]; exact sq_pos_of_pos hp_pos
  have hP_c2 : ContDiffAt ℝ 2 P y :=
    ContDiffAt.sum fun i _ =>
      ((hw_c3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).pow 2
  have hH_apply : ∀ a b : Fin (n + 1),
      H a b = _root_.fderiv ℝ (_root_.fderiv ℝ w) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b => by
    simp only [H]
    rw [← symMat_hessianMatrix (hw_c3.of_le (m := 2) (by norm_num))]
    exact symMat_apply_of_symm
      (fun u v => (hw_c3.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) u v) a b
  have hfd_P : ∀ z, ContDiffAt ℝ 3 w z →
      HasFDerivAt P (∑ i : Fin (n + 1),
        (2 * _root_.fderiv ℝ w z (EuclideanSpace.single i 1)) •
          ((_root_.fderiv ℝ (_root_.fderiv ℝ w) z).flip (EuclideanSpace.single i 1))) z := by
    intro z hz
    have hterm : ∀ i : Fin (n + 1),
        HasFDerivAt (fun t => (_root_.fderiv ℝ w t (EuclideanSpace.single i 1)) ^ 2)
          ((2 * _root_.fderiv ℝ w z (EuclideanSpace.single i 1)) •
            ((_root_.fderiv ℝ (_root_.fderiv ℝ w) z).flip (EuclideanSpace.single i 1))) z := by
      intro i
      have hfd_Dw := ((hz.fderiv_right (m := 2) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
      have hcomp := hfd_Dw.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) z)
      have hpow :=
        (hasDerivAt_pow 2 (_root_.fderiv ℝ w z (EuclideanSpace.single i 1))).comp_hasFDerivAt
          z hcomp
      refine hpow.congr_fderiv ?_
      ext v; simp
    exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1)))) (fun i _ => hterm i)
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · have hfd := ((hfd_P y hw_c3).log hP_pos.ne').const_mul (1 / 2 : ℝ)
    rw [hfd.fderiv]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.flip_apply,
      smul_eq_mul, hP_eq y]
    have hsum : ∑ i : Fin (n + 1),
        2 * gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1) = 2 * (p * q a) := by
      simp only [q, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hH_apply a i]
      field_simp [hp_ne]
    change (1 / 2 : ℝ) * ((p ^ 2)⁻¹ * (∑ i : Fin (n + 1),
      2 * gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single a 1)
        (EuclideanSpace.single i 1))) = q a / p
    rw [hsum]
    field_simp [hp_ne]
  · let S : E → E →L[ℝ] ℝ := fun z =>
      ∑ i : Fin (n + 1), (_root_.fderiv ℝ w z (EuclideanSpace.single i 1)) •
        ((_root_.fderiv ℝ (_root_.fderiv ℝ w) z).flip (EuclideanSpace.single i 1))
    have hev : _root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z)) =ᶠ[𝓝 y]
        fun z => (P z)⁻¹ • S z := by
      filter_upwards [hw_c3.eventually (by norm_num),
        hP_c2.continuousAt.eventually (lt_mem_nhds hP_pos)] with z hz hPz
      rw [(((hfd_P z hz).log hPz.ne').const_mul (1 / 2 : ℝ)).fderiv]
      ext v
      simp only [smul_apply, sum_apply, ContinuousLinearMap.flip_apply,
        smul_eq_mul, S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hfd_S : HasFDerivAt S
        (∑ i : Fin (n + 1),
          ((_root_.fderiv ℝ w y (EuclideanSpace.single i 1)) •
              ((flipEval (EuclideanSpace.single i 1)).comp
                (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y)) +
            ((_root_.fderiv ℝ (_root_.fderiv ℝ w) y).flip (EuclideanSpace.single i 1)).smulRight
              ((_root_.fderiv ℝ (_root_.fderiv ℝ w) y).flip
                (EuclideanSpace.single i 1)))) y := by
      refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1)))) fun i _ => ?_
      have hfd_Dw : HasFDerivAt (_root_.fderiv ℝ w)
          (_root_.fderiv ℝ (_root_.fderiv ℝ w) y) y :=
        ((hw_c3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hfd_D2w : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ w))
          (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y) y :=
        (((hw_c3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasFDerivAt (fun z => _root_.fderiv ℝ w z (EuclideanSpace.single i 1))
          ((_root_.fderiv ℝ (_root_.fderiv ℝ w) y).flip (EuclideanSpace.single i 1)) y :=
        (hfd_Dw.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) y)).congr_fderiv
          (by ext v; simp)
      have h2 : HasFDerivAt
          (fun z => (_root_.fderiv ℝ (_root_.fderiv ℝ w) z).flip (EuclideanSpace.single i 1))
          ((flipEval (EuclideanSpace.single i 1)).comp
            (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y)) y :=
        (flipEval (EuclideanSpace.single i 1)).hasFDerivAt.comp y hfd_D2w
      exact h1.fun_smul h2
    have hinv_P : HasFDerivAt (fun z => (P z)⁻¹)
        ((-(P y ^ 2)⁻¹) • ∑ i : Fin (n + 1),
          (2 * _root_.fderiv ℝ w y (EuclideanSpace.single i 1)) •
            ((_root_.fderiv ℝ (_root_.fderiv ℝ w) y).flip (EuclideanSpace.single i 1))) y :=
      (hasDerivAt_inv hP_pos.ne').comp_hasFDerivAt y (hfd_P y hw_c3)
    have hsm := hinv_P.fun_smul hfd_S
    rw [hev.fderiv_eq, hsm.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, S, hP_eq y]
    have hq_a : ∑ i : Fin (n + 1),
        2 * gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1) = 2 * (p * q a) := by
      simp only [q, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hH_apply a i]; field_simp [hp_ne]
    have hq_b : ∑ i : Fin (n + 1),
        gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single b 1)
          (EuclideanSpace.single i 1) = p * q b := by
      simp only [q, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hH_apply b i]; field_simp [hp_ne]
    have hsum1 : ∑ i : Fin (n + 1),
        (gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1) +
          _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single a 1)
            (EuclideanSpace.single i 1) *
          _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single b 1)
            (EuclideanSpace.single i 1)) =
        ∑ i : Fin (n + 1), H a i * H b i +
          ∑ i : Fin (n + 1), gvec i *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
              (EuclideanSpace.single i 1) := by
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hH_apply a i, hH_apply b i]
    change (p ^ 2)⁻¹ * (∑ i : Fin (n + 1),
        (gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1) +
          _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single a 1)
            (EuclideanSpace.single i 1) *
          _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single b 1)
            (EuclideanSpace.single i 1))) +
      (-((p ^ 2) ^ 2)⁻¹ * (∑ i : Fin (n + 1),
        2 * gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single a 1)
          (EuclideanSpace.single i 1))) *
        (∑ i : Fin (n + 1),
          gvec i * _root_.fderiv ℝ (_root_.fderiv ℝ w) y (EuclideanSpace.single b 1)
            (EuclideanSpace.single i 1)) = _
    rw [hsum1, hq_a, hq_b]
    field_simp [hp_ne]
    ring

/-- Pointwise Trudinger auxiliary maximum bound at an interior maximum `y*` of
`W(y) = (r² - ‖y - x₀‖²)² exp(2 φ(w(y))) ‖Dw(y)‖²`. -/
private theorem trudinger_interior_max_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ y : E} {r ω δ : ℝ} (hr : 0 < r) (hω : 0 < ω) (hδ : 0 < δ) {w : E → ℝ}
    (hw_c3 : ContDiffAt ℝ 3 w y)
    (hw_adm : IsStrictKAdmPV k (euclidHessian w y))
    (hw_pde : ∀ᶠ z in 𝓝 y, elemSymmMatrix k (euclidHessian w z) = δ)
    (hy_ball : ‖y - x₀‖ < r)
    (hw_range : ω ≤ w y ∧ w y ≤ 2 * ω)
    (hp_pos : 0 < ‖_root_.fderiv ℝ w y‖)
    (hmax : IsLocalMax
      (fun z => (r ^ 2 - ‖z - x₀‖ ^ 2) ^ 2 * Real.exp (2 * ((w z) ^ 2 / (32 * ω ^ 2))) *
        ‖_root_.fderiv ℝ w z‖ ^ 2) y) :
    (r ^ 2 - ‖y - x₀‖ ^ 2) * ‖_root_.fderiv ℝ w y‖ ≤
      32 * Real.sqrt (n + 1 : ℝ) * r * ω := by
  set ζ : E → ℝ := fun z => r ^ 2 - ‖z - x₀‖ ^ 2
  set φ : ℝ → ℝ := fun t => t ^ 2 / (32 * ω ^ 2)
  set P : E → ℝ := fun z =>
    ∑ i : Fin (n + 1), (_root_.fderiv ℝ w z (EuclideanSpace.single i 1)) ^ 2
  set p : ℝ := ‖_root_.fderiv ℝ w y‖
  have hζ_pos : 0 < ζ y := by
    simp only [ζ]; nlinarith only [hy_ball, norm_nonneg (y - x₀)]
  have hP_eq : ∀ z : E, P z = ‖_root_.fderiv ℝ w z‖ ^ 2 := fun z =>
    (opNorm_sq_eq_sum_basis (_root_.fderiv ℝ w z)).symm
  have hP_pos : 0 < P y := by rw [hP_eq]; exact sq_pos_of_pos hp_pos
  have hζ_le : ζ y ≤ r ^ 2 := by simp only [ζ]; linarith [sq_nonneg ‖y - x₀‖]
  -- If `ζ y * p ≤ 32 * r * ω`, we are done immediately since `1 ≤ √(n + 1)`.
  by_cases hsmall : ζ y * p ≤ 32 * r * ω
  · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n + 1 : ℝ) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; norm_cast; omega
    calc ζ y * p ≤ 32 * r * ω := hsmall
      _ = 32 * 1 * r * ω := by ring
      _ ≤ 32 * Real.sqrt (n + 1 : ℝ) * r * ω :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)) hr.le) hω.le
  have hsmall : 32 * r * ω < ζ y * p := lt_of_not_ge hsmall
  -- Define `g(z) = log(ζ z) + φ(w z) + (1/2) log(P z)`.
  set g : E → ℝ := fun z => Real.log (ζ z) + φ (w z) + (1 / 2 : ℝ) * Real.log (P z)
  have hζ_c2 : ContDiffAt ℝ 2 ζ y :=
    contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hP_c2 : ContDiffAt ℝ 2 P y :=
    ContDiffAt.sum fun i _ =>
      ((hw_c3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).pow 2
  have hg1_c2 : ContDiffAt ℝ 2 (fun z => Real.log (ζ z)) y := hζ_c2.log hζ_pos.ne'
  have hg2_c2 : ContDiffAt ℝ 2 (fun z => φ (w z)) y :=
    ((hw_c3.of_le (by norm_num)).pow 2).div_const (32 * ω ^ 2)
  have hg3_c2 : ContDiffAt ℝ 2 (fun z => (1 / 2 : ℝ) * Real.log (P z)) y :=
    contDiffAt_const.mul (hP_c2.log hP_pos.ne')
  have hg_c2 : ContDiffAt ℝ 2 g y := (hg1_c2.add hg2_c2).add hg3_c2
  have hg_max : IsLocalMax g y := by
    have hev_ζ : ∀ᶠ z in 𝓝 y, 0 < ζ z :=
      hζ_c2.continuousAt.eventually (lt_mem_nhds hζ_pos)
    have hev_P : ∀ᶠ z in 𝓝 y, 0 < P z := hP_c2.continuousAt.eventually (lt_mem_nhds hP_pos)
    filter_upwards [hmax, hev_ζ, hev_P] with z hz hζz hPz
    have hlog := Real.log_le_log (by rw [← hP_eq z]; positivity) hz
    have hW_log : ∀ t : E, 0 < ζ t → 0 < P t →
        Real.log ((ζ t) ^ 2 * Real.exp (2 * φ (w t)) * ‖_root_.fderiv ℝ w t‖ ^ 2) =
          2 * g t := by
      intro t hζt hPt
      rw [← hP_eq t, Real.log_mul (by positivity) hPt.ne',
        Real.log_mul (pow_pos hζt 2).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
      simp only [g, Nat.cast_ofNat]; ring
    rw [hW_log z hζz hPz, hW_log y hζ_pos hP_pos] at hlog
    linarith only [hlog]
  -- Introduce notation for first/second derivatives at `y`.
  set gvec : Fin (n + 1) → ℝ := fun i => _root_.fderiv ℝ w y (EuclideanSpace.single i 1)
  set u : Fin (n + 1) → ℝ := fun i => gvec i / p
  set H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := euclidHessian w y
  set F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := newtonTensor (k - 1) H
  set q : Fin (n + 1) → ℝ := H *ᵥ u
  have hF_pd : F.PosDef := newtonTensor_posDef hk1 hkN hw_adm
  have hF_psd : F.PosSemidef := hF_pd.posSemidef
  have hF_tr_pos : 0 < F.trace := by
    have htr : F.trace = ∑ i : Fin (n + 1), F i i := rfl
    rw [htr]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have h := hF_pd.2 (x := Finsupp.single i (1 : ℝ)) (by simp)
    simpa using h
  have hu_unit : u ⬝ᵥ u = 1 := by
    simp only [dotProduct, u]
    have h1 : ∑ i : Fin (n + 1), gvec i / p * (gvec i / p) = P y / p ^ 2 := by
      simp only [P, gvec, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hP_eq y, div_self (pow_pos hp_pos 2).ne']
  have hH_apply : ∀ a b : Fin (n + 1),
      H a b = _root_.fderiv ℝ (_root_.fderiv ℝ w) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b => by
    simp only [H]
    rw [← symMat_hessianMatrix (hw_c3.of_le (m := 2) (by norm_num))]
    exact symMat_apply_of_symm
      (fun u v => (hw_c3.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) u v) a b
  -- First and second directional derivatives of `log ζ`, `φ ∘ w`, `(1/2) log P`.
  obtain ⟨hD1_ζ, hD2_ζ⟩ :=
    trudinger_log_cutoff_derivs (x₀ := x₀) (y := y) (r := r) hζ_pos
  obtain ⟨hD1_P, hD2_P⟩ := trudinger_log_grad_sq_derivs hw_c3 hp_pos
  set φ' : ℝ := w y / (16 * ω ^ 2)
  set φ'' : ℝ := 1 / (16 * ω ^ 2)
  have hD1_φ : ∀ a : Fin (n + 1),
      _root_.fderiv ℝ (fun z => φ (w z)) y (EuclideanSpace.single a 1) =
        φ' * gvec a := fun a => by
    have hfd_w : HasFDerivAt w (_root_.fderiv ℝ w y) y :=
      (hw_c3.differentiableAt (by norm_num)).hasFDerivAt
    have hd_φ : HasDerivAt φ φ' (w y) := by
      have h := ((hasDerivAt_pow 2 (w y)).div_const (32 * ω ^ 2))
      convert h using 1
      simp only [φ']; field_simp [hω.ne']; ring
    change _root_.fderiv ℝ (φ ∘ w) y (EuclideanSpace.single a 1) = _
    rw [(hd_φ.comp_hasFDerivAt y hfd_w).fderiv]
    simp [gvec, smul_eq_mul]
  have hD2_φ : ∀ a b : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => φ (w z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        φ'' * gvec a * gvec b + φ' * H a b := fun a b => by
    have hev : _root_.fderiv ℝ (fun z => φ (w z)) =ᶠ[𝓝 y]
        fun z => ((1 / (16 * ω ^ 2)) * w z) • _root_.fderiv ℝ w z := by
      filter_upwards [hw_c3.eventually (by norm_num)] with z hz
      have hfd_w := (hz.differentiableAt (by norm_num)).hasFDerivAt
      have hd_φ : HasDerivAt φ ((1 / (16 * ω ^ 2)) * w z) (w z) := by
        convert (hasDerivAt_pow 2 (w z)).div_const (32 * ω ^ 2) using 1
        field_simp [hω.ne']; ring
      exact (hd_φ.comp_hasFDerivAt z hfd_w).fderiv
    have hfd_w : HasFDerivAt w (_root_.fderiv ℝ w y) y :=
      (hw_c3.differentiableAt (by norm_num)).hasFDerivAt
    have hfd_Dw : HasFDerivAt (_root_.fderiv ℝ w) (_root_.fderiv ℝ (_root_.fderiv ℝ w) y) y :=
      ((hw_c3.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hsm := (hfd_w.const_mul (1 / (16 * ω ^ 2))).fun_smul hfd_Dw
    rw [hev.fderiv_eq, hsm.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      ← hH_apply a b, φ', φ'', gvec]
    ring
  -- First-order optimality `fderiv ℝ g y e_a = 0` gives
  -- `q / p = -φ' * gvec + (2 / ζ y) * (y - x₀)`.
  have hq_eq : ∀ a : Fin (n + 1),
      q a / p = -φ' * gvec a + 2 * (y - x₀) a / ζ y := fun a => by
    have h0 : _root_.fderiv ℝ g y (EuclideanSpace.single a 1) = 0 := by
      rw [hg_max.fderiv_eq_zero]; rfl
    have hadd : _root_.fderiv ℝ g y =
        _root_.fderiv ℝ (fun z => Real.log (ζ z)) y +
        _root_.fderiv ℝ (fun z => φ (w z)) y +
        _root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z)) y := by
      have h1 := ((hg1_c2.differentiableAt (by norm_num)).hasFDerivAt.fun_add
        (hg2_c2.differentiableAt (by norm_num)).hasFDerivAt).fun_add
        (hg3_c2.differentiableAt (by norm_num)).hasFDerivAt
      exact h1.fderiv
    have hsum : _root_.fderiv ℝ (fun z => Real.log (ζ z)) y (EuclideanSpace.single a 1) +
        _root_.fderiv ℝ (fun z => φ (w z)) y (EuclideanSpace.single a 1) +
        _root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z)) y
          (EuclideanSpace.single a 1) = 0 := by
      simpa [hadd] using h0
    rw [hD1_ζ a, hD1_φ a, hD1_P a] at hsum
    have hneg_eq : -2 * (y - x₀) a / ζ y = -(2 * (y - x₀) a / ζ y) := by ring
    rw [hneg_eq] at hsum
    linarith only [hsum]
  -- Deduce `uᵀ H u ≤ 0` and apply `quadForm_newtonTensor_ge_of_nonpos`.
  have huHu_nonpos : u ⬝ᵥ (H *ᵥ u) ≤ 0 := by
    have h1 : u ⬝ᵥ (H *ᵥ u) = p * (u ⬝ᵥ (fun a => q a / p)) := by
      simp only [dotProduct, q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by field_simp [hp_pos.ne']
    rw [h1]
    have hdot : u ⬝ᵥ (fun a => q a / p) =
        -φ' * p + (2 / ζ y) * ⟪WithLp.toLp 2 u, y - x₀⟫ := by
      simp only [dotProduct, hq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have h2 : ∑ a : Fin (n + 1), u a * (-φ' * gvec a + 2 * (y - x₀) a / ζ y) =
          -φ' * p * (∑ a : Fin (n + 1), u a * u a) +
            (2 / ζ y) * ∑ a : Fin (n + 1), (y - x₀) a * u a := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp only [u]; field_simp [hp_pos.ne']
        · refine Finset.sum_congr rfl fun a _ => by ring
      rw [h2, show ∑ a : Fin (n + 1), u a * u a = u ⬝ᵥ u from rfl, hu_unit, mul_one]
    rw [hdot]
    have hφ'_ge : 1 / (16 * ω) ≤ φ' := by
      simp only [φ']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hw_range.1, hω]
    have hinner_le : ⟪WithLp.toLp 2 u, y - x₀⟫ ≤ r := by
      have hnorm_u : ‖(WithLp.toLp 2 u : E)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 u : E)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, sq] using hu_unit
        nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 u : E)]
      calc ⟪WithLp.toLp 2 u, y - x₀⟫ ≤ |⟪WithLp.toLp 2 u, y - x₀⟫| := le_abs_self _
        _ ≤ ‖(WithLp.toLp 2 u : E)‖ * ‖y - x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * r := by rw [hnorm_u]; exact mul_le_mul_of_nonneg_left hy_ball.le zero_le_one
        _ = r := one_mul r
    have hneg : -φ' * p + (2 / ζ y) * ⟪WithLp.toLp 2 u, y - x₀⟫ ≤ 0 := by
      have hstep1 : -φ' * p ≤ -(1 / (16 * ω)) * p := by
        nlinarith only [hφ'_ge, hp_pos]
      have hstep2 : (2 / ζ y) * ⟪WithLp.toLp 2 u, y - x₀⟫ ≤ 2 * r / ζ y := by
        calc (2 / ζ y) * ⟪WithLp.toLp 2 u, y - x₀⟫ ≤ (2 / ζ y) * r :=
              mul_le_mul_of_nonneg_left hinner_le (div_nonneg (by norm_num) hζ_pos.le)
          _ = 2 * r / ζ y := by ring
      have hstep3 : 2 * r / ζ y ≤ (1 / (16 * ω)) * p := by
        rw [div_le_iff₀ hζ_pos]
        have h32 : 32 * r * ω ≤ p * ζ y := by linarith only [hsmall]
        calc 2 * r = (32 * r * ω) / (16 * ω) := by field_simp [hω.ne']; ring
          _ ≤ (p * ζ y) / (16 * ω) := div_le_div_of_nonneg_right h32 (by positivity)
          _ = (1 / (16 * ω)) * p * ζ y := by ring
      linarith only [hstep1, hstep2, hstep3]
    exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le hneg
  have huFu_ge : (1 / (n + 1 : ℝ)) * F.trace ≤ u ⬝ᵥ (F *ᵥ u) := by
    have hqF := quadForm_newtonTensor_ge_of_nonpos hk1 hkN hw_adm.isKAdmissible hu_unit huHu_nonpos
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / ((n + 1 - k + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega))
        (by exact_mod_cast (by omega : n + 1 - k + 1 ≤ n + 1))
    exact (mul_le_mul_of_nonneg_right hle hF_tr_pos.le).trans hqF
  -- Second-order optimality `∑_{a,b} F_{ab} ∂_a ∂_b g(y) ≤ 0`.
  have hmax2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      F a b * _root_.fderiv ℝ (_root_.fderiv ℝ g) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) ≤ 0 :=
    sum_mul_fderiv_fderiv_nonpos_of_isLocalMax
      (fun ξ => by simpa [Matrix.toQuadraticForm'_apply, star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.1 hF_psd).2 ξ.ofLp)
      hg_c2 hg_max
  have hD2_split : ∀ a b : Fin (n + 1),
      _root_.fderiv ℝ (_root_.fderiv ℝ g) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => Real.log (ζ z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) +
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => φ (w z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) +
      _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b => by
    have hev : _root_.fderiv ℝ g =ᶠ[𝓝 y]
        fun z => _root_.fderiv ℝ (fun t => Real.log (ζ t)) z +
          _root_.fderiv ℝ (fun t => φ (w t)) z +
          _root_.fderiv ℝ (fun t => (1 / 2 : ℝ) * Real.log (P t)) z := by
      filter_upwards [hg1_c2.eventually (by norm_num), hg2_c2.eventually (by norm_num),
        hg3_c2.eventually (by norm_num)] with z h1 h2 h3
      exact (((h1.differentiableAt (by norm_num)).hasFDerivAt.fun_add
        (h2.differentiableAt (by norm_num)).hasFDerivAt).fun_add
        (h3.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hfd1 :=
      ((hg1_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hfd2 :=
      ((hg2_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hfd3 :=
      ((hg3_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    rw [hev.fderiv_eq, ((hfd1.fun_add hfd2).fun_add hfd3).fderiv]
    rfl
  -- Bound each of the three contracted pieces.
  have hpieceA : -6 * r ^ 2 / (ζ y) ^ 2 * F.trace ≤
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => Real.log (ζ z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have hrewA : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => Real.log (ζ z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          F a b * -(if a = b then (2 : ℝ) / ζ y else 0)) -
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          F a b * (4 * ((y - x₀) a * (y - x₀) b) / (ζ y) ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => Real.log (ζ z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        -(if a = b then (2 : ℝ) / ζ y else 0) -
          4 * ((y - x₀) a * (y - x₀) b) / (ζ y) ^ 2 from hD2_ζ a b, mul_sub]
    rw [hrewA]
    have h1 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * -(if a = b then (2 : ℝ) / ζ y else 0) = -(2 / ζ y) * F.trace := by
      simp [Matrix.trace, Matrix.diag, Finset.sum_mul, mul_comm]
    have h2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * (4 * ((y - x₀) a * (y - x₀) b) / (ζ y) ^ 2) =
        (4 / (ζ y) ^ 2) * ((y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2]
    have hinv : 1 / ζ y ≤ r ^ 2 / (ζ y) ^ 2 := by
      rw [div_le_div_iff₀ hζ_pos (sq_pos_of_pos hζ_pos)]
      nlinarith only [hζ_le, hζ_pos]
    have hq_le : (y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp) ≤ F.trace * r ^ 2 := by
      have hsq : (y - x₀).ofLp ⬝ᵥ (y - x₀).ofLp ≤ r ^ 2 := by
        have : (y - x₀).ofLp ⬝ᵥ (y - x₀).ofLp = ‖y - x₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
        rw [this]; nlinarith only [hy_ball, norm_nonneg (y - x₀)]
      exact (psd_quadForm_le_trace_mul_sq hF_psd (y - x₀).ofLp).trans
        (mul_le_mul_of_nonneg_left hsq hF_tr_pos.le)
    have h1_le : (2 / ζ y) * F.trace ≤ 2 * r ^ 2 / (ζ y) ^ 2 * F.trace := by
      have : 2 / ζ y ≤ 2 * r ^ 2 / (ζ y) ^ 2 := by
        calc 2 / ζ y = 2 * (1 / ζ y) := by ring
          _ ≤ 2 * (r ^ 2 / (ζ y) ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 2 * r ^ 2 / (ζ y) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right this hF_tr_pos.le
    have h2_le : (4 / (ζ y) ^ 2) * ((y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp)) ≤
        4 * r ^ 2 / (ζ y) ^ 2 * F.trace := by
      calc (4 / (ζ y) ^ 2) * ((y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp))
          ≤ (4 / (ζ y) ^ 2) * (F.trace * r ^ 2) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = 4 * r ^ 2 / (ζ y) ^ 2 * F.trace := by ring
    have h6 : -(2 * r ^ 2 / (ζ y) ^ 2 * F.trace) - 4 * r ^ 2 / (ζ y) ^ 2 * F.trace =
        -6 * r ^ 2 / (ζ y) ^ 2 * F.trace := by ring
    have hneg1 : -(2 / ζ y) * F.trace = -((2 / ζ y) * F.trace) := by ring
    linarith only [h1_le, h2_le, h6, hneg1]
  have hpieceB : φ'' * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) ≤
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => φ (w z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    simp_rw [hD2_φ, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), F a b * (φ'' * gvec a * gvec b) =
        φ'' * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) := by
      simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        field_simp [hp_pos.ne']
    have h2 : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), F a b * (φ' * H a b) =
        φ' * (F * H).trace := by
      have hHsym : ∀ a b : Fin (n + 1), H b a = H a b := fun a b => by
        have := congrFun (congrFun hw_adm.1 a) b
        simpa [H, Matrix.conjTranspose_apply] using this
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hHsym b a]; ring
    rw [h1, h2, trace_newtonTensor_mul_self hk1 hkN H, hw_pde.self_of_nhds]
    have hφ'_nn : 0 ≤ φ' := div_nonneg (by linarith only [hw_range.1, hω]) (by positivity)
    have hterm_nn : 0 ≤ φ' * ((k : ℝ) * δ) := by positivity
    linarith only [hterm_nn]
  have hpieceC : -2 * φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) - 8 * r ^ 2 / (ζ y) ^ 2 * F.trace ≤
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have hrewC : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        ((∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            F a b * ((1 / p ^ 2) * ∑ i : Fin (n + 1), H a i * H b i)) +
          (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            F a b * ((1 / p ^ 2) * ∑ i : Fin (n + 1), gvec i *
              _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
                (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
                (EuclideanSpace.single i 1)))) -
        (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), F a b * ((2 / p ^ 2) * (q a * q b))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z))) y
        (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
        (1 / p ^ 2) * (∑ i : Fin (n + 1), H a i * H b i +
          ∑ i : Fin (n + 1), gvec i *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1)) -
        (2 / p ^ 2) * (q a * q b) from hD2_P a b, mul_sub, mul_add, mul_add]
    rw [hrewC]
    have hthird : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * ((1 / p ^ 2) * ∑ i : Fin (n + 1), gvec i *
          _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1)) =
        0 := by
      have hrew : ∀ a b : Fin (n + 1),
          F a b * ((1 / p ^ 2) * ∑ i : Fin (n + 1), gvec i *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1)) =
          ∑ i : Fin (n + 1), ((1 / p ^ 2) * gvec i) * (F a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
              (EuclideanSpace.single i 1)) := by
        intro a b
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym := thirdFDeriv_symm hw_c3 (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)
          (EuclideanSpace.single b 1)
        -- Use `a ↔ b` symmetry from `hswap12`:
        have hba : _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single i 1) =
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
              (EuclideanSpace.single i 1) := by
          have h1 := thirdFDeriv_symm hw_c3 (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
            (EuclideanSpace.single i 1)
          have h2 := thirdFDeriv_symm hw_c3 (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
            (EuclideanSpace.single i 1)
          have h3 : _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) =
              _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
                (EuclideanSpace.single i 1) (EuclideanSpace.single a 1)
                (EuclideanSpace.single b 1) := by
            have hfd : HasFDerivAt (_root_.fderiv ℝ (_root_.fderiv ℝ w))
                (_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y) y :=
              (((hw_c3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
                (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
            have hev : (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z
                  (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)) =ᶠ[𝓝 y]
                fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z
                  (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
              filter_upwards [hw_c3.eventually (by norm_num)] with z hz
              exact (hz.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) _ _
            have h1' : HasFDerivAt (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z
                  (EuclideanSpace.single b 1) (EuclideanSpace.single a 1))
                (((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y).flip
                  (EuclideanSpace.single b 1)).flip (EuclideanSpace.single a 1)) y :=
              ((hfd.clm_apply (hasFDerivAt_const _ y)).clm_apply
                (hasFDerivAt_const _ y)).congr_fderiv (by ext v; simp)
            have h2' : HasFDerivAt (fun z => _root_.fderiv ℝ (_root_.fderiv ℝ w) z
                  (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
                (((_root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y).flip
                  (EuclideanSpace.single a 1)).flip (EuclideanSpace.single b 1)) y :=
              ((hfd.clm_apply (hasFDerivAt_const _ y)).clm_apply
                (hasFDerivAt_const _ y)).congr_fderiv (by ext v; simp)
            have := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
              ((h1'.congr_of_eventuallyEq hev.symm).unique h2')
            simpa using this
          rw [h1, h3, ← h2]
        rw [hba]; ring
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hswap : ∀ a : Fin (n + 1),
          ∑ b : Fin (n + 1), ∑ i : Fin (n + 1), ((1 / p ^ 2) * gvec i) * (F a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)) =
          ∑ i : Fin (n + 1), ∑ b : Fin (n + 1), ((1 / p ^ 2) * gvec i) * (F a b *
            _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
              (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
              (EuclideanSpace.single i 1)) :=
        fun _ => Finset.sum_comm
      calc ∑ b : Fin (n + 1), ∑ a : Fin (n + 1), ∑ i : Fin (n + 1),
              ((1 / p ^ 2) * gvec i) * (F a b *
                _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
                  (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
                  (EuclideanSpace.single i 1))
          = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ i : Fin (n + 1),
              ((1 / p ^ 2) * gvec i) * (F a b *
                _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
                  (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
                  (EuclideanSpace.single i 1)) := Finset.sum_comm
        _ = ∑ a : Fin (n + 1), ∑ i : Fin (n + 1), ∑ b : Fin (n + 1),
              ((1 / p ^ 2) * gvec i) * (F a b *
                _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
                  (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
                  (EuclideanSpace.single i 1)) := Finset.sum_congr rfl fun a _ => hswap a
        _ = ∑ i : Fin (n + 1), ((1 / p ^ 2) * gvec i) *
              (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), F a b *
                _root_.fderiv ℝ (_root_.fderiv ℝ (_root_.fderiv ℝ w)) y
                  (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
                  (EuclideanSpace.single i 1)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = 0 := Finset.sum_eq_zero fun i _ => by
            rw [sum_newtonTensor_thirdFDeriv_eq_zero hk1 hkN hw_c3 hw_pde i, mul_zero]
    have hfirst : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * ((1 / p ^ 2) * ∑ i : Fin (n + 1), H a i * H b i) =
        (1 / p ^ 2) * ∑ i : Fin (n + 1),
          (H *ᵥ Pi.single i 1) ⬝ᵥ (F *ᵥ (H *ᵥ Pi.single i 1)) := by
      have hcol : ∀ i a : Fin (n + 1), (H *ᵥ Pi.single i (1 : ℝ)) a = H a i := fun i a => by
        change ∑ j : Fin (n + 1), H a j * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j = H a i
        simp [Pi.single_apply]
      have hquad : ∀ i : Fin (n + 1),
          (H *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (F *ᵥ (H *ᵥ Pi.single i (1 : ℝ))) =
            ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), F a b * (H a i * H b i) := fun i => by
        calc (H *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (F *ᵥ (H *ᵥ Pi.single i (1 : ℝ)))
            = ∑ a : Fin (n + 1), (H *ᵥ Pi.single i (1 : ℝ)) a *
                (∑ b : Fin (n + 1), F a b * (H *ᵥ Pi.single i (1 : ℝ)) b) := rfl
          _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), F a b * (H a i * H b i) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [hcol, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by rw [hcol]; ring
      simp_rw [hquad]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsec : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * ((2 / p ^ 2) * (q a * q b)) = (2 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hthird, add_zero, hfirst, hsec]
    have hcs_F : q ⬝ᵥ (F *ᵥ q) ≤
        ∑ i : Fin (n + 1), (H *ᵥ Pi.single i 1) ⬝ᵥ (F *ᵥ (H *ᵥ Pi.single i 1)) :=
      psd_quadForm_sum_le hF_psd H hu_unit
    have hcomb : -(1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) ≤
        (1 / p ^ 2) * (∑ i : Fin (n + 1),
          (H *ᵥ Pi.single i 1) ⬝ᵥ (F *ᵥ (H *ᵥ Pi.single i 1))) -
          (2 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) := by
      have hmul := mul_le_mul_of_nonneg_left hcs_F (by positivity : 0 ≤ 1 / p ^ 2)
      have h2eq : (2 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) =
          (1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) + (1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) := by ring
      have hnegq : -(1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) =
          -((1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q))) := by ring
      linarith only [hmul, h2eq, hnegq]
    have hq_div : (1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) =
        (fun a => q a / p) ⬝ᵥ (F *ᵥ (fun a => q a / p)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        field_simp [hp_pos.ne']
    have hq_split : (fun a => q a / p) =
        (-φ' * p) • u + (2 / ζ y) • (y - x₀).ofLp := by
      ext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq_eq a, u]
      field_simp [hp_pos.ne']
    have hq_upper : (fun a => q a / p) ⬝ᵥ (F *ᵥ (fun a => q a / p)) ≤
        2 * φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) + 8 * r ^ 2 / (ζ y) ^ 2 * F.trace := by
      rw [hq_split]
      have hadd := psd_quadForm_add_le hF_psd ((-φ' * p) • u) ((2 / ζ y) • (y - x₀).ofLp)
      have hA_term : ((-φ' * p) • u) ⬝ᵥ (F *ᵥ ((-φ' * p) • u)) =
          φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) := by
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hB_term :
          ((2 / ζ y) • (y - x₀).ofLp) ⬝ᵥ (F *ᵥ ((2 / ζ y) • (y - x₀).ofLp)) ≤
          4 * r ^ 2 / (ζ y) ^ 2 * F.trace := by
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        have hq_le : (y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp) ≤ F.trace * r ^ 2 := by
          have hsq : (y - x₀).ofLp ⬝ᵥ (y - x₀).ofLp ≤ r ^ 2 := by
            have : (y - x₀).ofLp ⬝ᵥ (y - x₀).ofLp = ‖y - x₀‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
            rw [this]; nlinarith only [hy_ball, norm_nonneg (y - x₀)]
          exact (psd_quadForm_le_trace_mul_sq hF_psd (y - x₀).ofLp).trans
            (mul_le_mul_of_nonneg_left hsq hF_tr_pos.le)
        calc (2 / ζ y) * ((2 / ζ y) * ((y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp)))
            = (4 / (ζ y) ^ 2) * ((y - x₀).ofLp ⬝ᵥ (F *ᵥ (y - x₀).ofLp)) := by
                field_simp [hζ_pos.ne']; ring
          _ ≤ (4 / (ζ y) ^ 2) * (F.trace * r ^ 2) :=
              mul_le_mul_of_nonneg_left hq_le (by positivity)
          _ = 4 * r ^ 2 / (ζ y) ^ 2 * F.trace := by ring
      rw [hA_term] at hadd
      have h2B : 2 * (4 * r ^ 2 / (ζ y) ^ 2 * F.trace) = 8 * r ^ 2 / (ζ y) ^ 2 * F.trace := by
        ring
      have h2A : 2 * (φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u))) =
          2 * φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) := by ring
      linarith only [hadd, hB_term, h2B, h2A]
    have hneg_l : -(1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q)) =
        -((1 / p ^ 2) * (q ⬝ᵥ (F *ᵥ q))) := by ring
    have hneg_r : -2 * φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) =
        -(2 * φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u))) := by ring
    linarith only [hcomb, hq_div, hq_upper, hneg_l, hneg_r]
  -- Combine all three pieces with `hmax2 ≤ 0`.
  have hsum_all :
      (φ'' - 2 * φ' ^ 2) * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) -
        14 * r ^ 2 / (ζ y) ^ 2 * F.trace ≤ 0 := by
    have hsp : ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ g) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => Real.log (ζ z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) +
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => φ (w z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) +
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        F a b * _root_.fderiv ℝ (_root_.fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (P z))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) := by
      simp_rw [hD2_split, mul_add, Finset.sum_add_distrib]
    have hcomb_eq :
        -6 * r ^ 2 / (ζ y) ^ 2 * F.trace + φ'' * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) +
          (-2 * φ' ^ 2 * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) - 8 * r ^ 2 / (ζ y) ^ 2 * F.trace) =
        (φ'' - 2 * φ' ^ 2) * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) -
          14 * r ^ 2 / (ζ y) ^ 2 * F.trace := by
      ring
    linarith only [hmax2, hsp, hpieceA, hpieceB, hpieceC, hcomb_eq]
  have hφ_comb : 1 / (32 * ω ^ 2) ≤ φ'' - 2 * φ' ^ 2 := by
    have hw2 : (w y) ^ 2 ≤ 4 * ω ^ 2 := by nlinarith only [hw_range.1, hw_range.2, hω]
    have h1 : 2 * φ' ^ 2 ≤ 1 / (32 * ω ^ 2) := by
      simp only [φ']
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (w y) ^ 2 * (32 * ω ^ 2) ≤ 1 * (16 * ω ^ 2) ^ 2 := by
        nlinarith only [hw2, sq_nonneg ω]
      exact this
    simp only [φ'']
    have : 1 / (16 * ω ^ 2) - 1 / (32 * ω ^ 2) = 1 / (32 * ω ^ 2) := by
      field_simp [hω.ne']; ring
    linarith only [h1, this]
  have hcoeff_ge :
      (p ^ 2 / (32 * ω ^ 2 * (n + 1 : ℝ))) * F.trace ≤
        (φ'' - 2 * φ' ^ 2) * p ^ 2 * (u ⬝ᵥ (F *ᵥ u)) := by
    have hφ_nn : 0 ≤ φ'' - 2 * φ' ^ 2 :=
      le_trans (by positivity : (0 : ℝ) ≤ 1 / (32 * ω ^ 2)) hφ_comb
    calc (p ^ 2 / (32 * ω ^ 2 * (n + 1 : ℝ))) * F.trace
        = ((1 / (32 * ω ^ 2)) * p ^ 2) * ((1 / (n + 1 : ℝ)) * F.trace) := by field_simp
      _ ≤ ((φ'' - 2 * φ' ^ 2) * p ^ 2) * (u ⬝ᵥ (F *ᵥ u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hφ_comb (sq_nonneg p)) huFu_ge
            (by positivity) (mul_nonneg hφ_nn (sq_nonneg p))
  have hdiv_tr : p ^ 2 / (32 * ω ^ 2 * (n + 1 : ℝ)) ≤ 14 * r ^ 2 / (ζ y) ^ 2 := by
    nlinarith only [hsum_all, hcoeff_ge, hF_tr_pos]
  have hsq_bd : (ζ y * p) ^ 2 ≤ (32 * Real.sqrt (n + 1 : ℝ) * r * ω) ^ 2 := by
    have hmul := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 32 * ω ^ 2 * (n + 1 : ℝ))
      (sq_pos_of_pos hζ_pos)).1 hdiv_tr
    have hN_sq : (Real.sqrt (n + 1 : ℝ)) ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt (by positivity)
    have h448 : p ^ 2 * (ζ y) ^ 2 ≤ 448 * (n + 1 : ℝ) * r ^ 2 * ω ^ 2 := by
      linarith only [hmul]
    have h1024 : (32 * Real.sqrt (n + 1 : ℝ) * r * ω) ^ 2 =
        1024 * (n + 1 : ℝ) * r ^ 2 * ω ^ 2 := by
      calc (32 * Real.sqrt (n + 1 : ℝ) * r * ω) ^ 2
          = 1024 * (Real.sqrt (n + 1 : ℝ)) ^ 2 * r ^ 2 * ω ^ 2 := by ring
        _ = 1024 * (n + 1 : ℝ) * r ^ 2 * ω ^ 2 := by rw [hN_sq]
    rw [h1024]
    have hnn : 0 ≤ (n + 1 : ℝ) * r ^ 2 * ω ^ 2 := by positivity
    nlinarith only [h448, hnn]
  have hR_nn : 0 ≤ 32 * Real.sqrt (n + 1 : ℝ) * r * ω := by positivity
  exact (sq_le_sq₀ (mul_nonneg hζ_pos.le hp_pos.le) hR_nn).1 hsq_bd

/-- **Coordinate-free Trudinger interior gradient estimate**: for any `C³` strictly $k$-admissible
solution `v` of `S_k(D²v) = δ > 0` on `ball x₀ R` satisfying `m ≤ v ≤ M`, every
`x ∈ ball x₀ (R/2)` satisfies
`‖fderiv ℝ v x‖ ≤ 128 * √(n + 1) * (M - m) / R`, independently of `δ > 0`. -/
theorem ball_trudinger_gradient_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {x₀ : E} {R δ m M : ℝ} (hR : 0 < R) (hδ : 0 < δ) {v : E → ℝ}
    (hv_c3 : ContDiffOn ℝ 3 v (ball x₀ R))
    (hv_adm : ∀ y ∈ ball x₀ R, IsStrictKAdmPV k (euclidHessian v y))
    (hv_pde : ∀ y ∈ ball x₀ R, elemSymmMatrix k (euclidHessian v y) = δ)
    (hv_bd : ∀ y ∈ ball x₀ R, m ≤ v y ∧ v y ≤ M) :
    ∀ x ∈ ball x₀ (R / 2),
      ‖_root_.fderiv ℝ v x‖ ≤ 128 * Real.sqrt (n + 1 : ℝ) * (M - m) / R := by
  intro x hx
  have hmM : m ≤ M := by
    have h0 := hv_bd x₀ (mem_ball_self hR)
    linarith only [h0.1, h0.2]
  set ω : ℝ := M - m
  rcases eq_or_lt_of_le (sub_nonneg.2 hmM) with hω0 | hω_pos
  · have hconst : ∀ y ∈ ball x₀ R, v y = m := fun y hy => by
      have h := hv_bd y hy
      linarith only [h.1, h.2, hω0]
    have hx_ball : x ∈ ball x₀ R := ball_subset_ball (by linarith only [hR]) hx
    have hev : v =ᶠ[𝓝 x] fun _ => m :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hx_ball) hconst
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    have hω_zero : ω = 0 := hω0.symm
    rw [hω_zero]
    simp
  set r : ℝ := (3 / 4 : ℝ) * R
  have hr_pos : 0 < r := by positivity
  have hsub : closedBall x₀ r ⊆ ball x₀ R :=
    closedBall_subset_ball (by simp only [r]; linarith)
  set w : E → ℝ := fun y => v y - m + ω
  have hw_fderiv : ∀ y : E, _root_.fderiv ℝ w y = _root_.fderiv ℝ v y := fun y => by
    have heq : w = fun z => v z + (ω - m) := funext fun z => by simp only [w]; ring
    rw [heq, fderiv_add_const]
  have hw_hess : ∀ y : E, euclidHessian w y = euclidHessian v y := fun y => by
    ext i j
    simp only [euclidHessian_apply, hw_fderiv]
  set ζ : E → ℝ := fun y => r ^ 2 - ‖y - x₀‖ ^ 2
  set φ : ℝ → ℝ := fun t => t ^ 2 / (32 * ω ^ 2)
  set W : E → ℝ := fun y =>
    (ζ y) ^ 2 * Real.exp (2 * φ (w y)) * ‖_root_.fderiv ℝ w y‖ ^ 2
  have hW_cont : ContinuousOn W (closedBall x₀ r) := by
    have hv_cont : ContinuousOn v (closedBall x₀ r) := (hv_c3.continuousOn).mono hsub
    have hDv_cont : ContinuousOn (_root_.fderiv ℝ v) (closedBall x₀ r) :=
      ((hv_c3.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub)
    have hw_cont : ContinuousOn w (closedBall x₀ r) :=
      (hv_cont.sub continuousOn_const).add continuousOn_const
    have hDw_cont : ContinuousOn (_root_.fderiv ℝ w) (closedBall x₀ r) :=
      hDv_cont.congr fun y _ => hw_fderiv y
    have hζ_cont : ContinuousOn ζ (closedBall x₀ r) :=
      continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).norm.pow 2)
    have hφ_cont : ContinuousOn (fun y => Real.exp (2 * φ (w y))) (closedBall x₀ r) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((hw_cont.pow 2).div_const _))
    exact ((hζ_cont.pow 2).mul hφ_cont).mul (hDw_cont.norm.pow 2)
  obtain ⟨y, hy_mem, hy_max⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    (nonempty_closedBall.2 hr_pos.le) hW_cont
  have hx_mem : x ∈ closedBall x₀ r := by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm]
    simp only [r]; linarith only [hx, hR]
  have hWx_le : W x ≤ W y := hy_max hx_mem
  have hζx_ge : (5 / 16 : ℝ) * R ^ 2 ≤ ζ x := by
    rw [mem_ball, dist_eq_norm] at hx
    simp only [ζ, r]
    have hsq : ‖x - x₀‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith only [hx, norm_nonneg (x - x₀)]
    nlinarith only [hsq]
  have hζx_pos : 0 < ζ x := lt_of_lt_of_le (by positivity) hζx_ge
  by_cases hWy0 : W y ≤ 0
  · have hWx0 : W x ≤ 0 := hWx_le.trans hWy0
    have hDv0 : ‖_root_.fderiv ℝ v x‖ = 0 := by
      have hWnn : 0 ≤ (ζ x) ^ 2 * Real.exp (2 * φ (w x)) := by positivity
      have hpos : 0 < (ζ x) ^ 2 * Real.exp (2 * φ (w x)) :=
        mul_pos (sq_pos_of_pos hζx_pos) (Real.exp_pos _)
      have hsq0 : ‖_root_.fderiv ℝ w x‖ ^ 2 ≤ 0 := by
        nlinarith only [hWx0, hpos]
      have : ‖_root_.fderiv ℝ w x‖ = 0 := by
        nlinarith only [hsq0, norm_nonneg (_root_.fderiv ℝ w x)]
      rwa [hw_fderiv x] at this
    rw [hDv0]; positivity
  have hWy0 : 0 < W y := lt_of_not_ge hWy0
  have hζy_ne0 : ζ y ≠ 0 := fun h => by
    have : W y = 0 := by simp [W, h]
    linarith only [hWy0, this]
  have hy_lt : ‖y - x₀‖ < r := by
    have hle : ‖y - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy_mem
    refine lt_of_le_of_ne hle fun heq => hζy_ne0 ?_
    simp [ζ, heq]
  have hpy_pos : 0 < ‖_root_.fderiv ℝ w y‖ := by
    by_contra hle
    have h0 : ‖_root_.fderiv ℝ w y‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
    have : W y = 0 := by simp [W, h0]
    linarith only [hWy0, this]
  have hy_ball : y ∈ ball x₀ R := hsub hy_mem
  have hw_c3_y : ContDiffAt ℝ 3 w y :=
    (((hv_c3.contDiffAt (isOpen_ball.mem_nhds hy_ball)).sub contDiffAt_const).add contDiffAt_const)
  have hw_range_y : ω ≤ w y ∧ w y ≤ 2 * ω := by
    have h := hv_bd y hy_ball
    simp only [w, ω]; constructor <;> linarith only [h.1, h.2]
  have hw_range_x : ω ≤ w x ∧ w x ≤ 2 * ω := by
    have h := hv_bd x (hsub hx_mem)
    simp only [w, ω]; constructor <;> linarith only [h.1, h.2]
  have hy_locmax : IsLocalMax W y := by
    have hball_r : y ∈ ball x₀ r := by rwa [mem_ball, dist_eq_norm]
    exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hball_r) fun z hz =>
      hy_max (ball_subset_closedBall hz)
  have hmax_bd := trudinger_interior_max_bound hk1 hkN hr_pos hω_pos hδ hw_c3_y
    (by rw [hw_hess y]; exact hv_adm y hy_ball)
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy_ball) fun z hz => by
      rw [hw_hess z]; exact hv_pde z hz)
    hy_lt hw_range_y hpy_pos hy_locmax
  -- Transfer `W x ≤ W y` to `‖fderiv ℝ v x‖`.
  have hζy_pos : 0 < ζ y := by simp only [ζ]; nlinarith only [hy_lt, norm_nonneg (y - x₀)]
  have hφ_diff : φ (w y) - φ (w x) ≤ 1 / 8 := by
    have h1 : φ (w y) ≤ 1 / 8 := by
      simp only [φ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hw_range_y.1, hw_range_y.2, hω_pos]
    have h2 : 0 ≤ φ (w x) := div_nonneg (sq_nonneg _) (by positivity)
    linarith only [h1, h2]
  have hexp_le : Real.exp (φ (w y) - φ (w x)) ≤ 3 / 2 :=
    (Real.exp_le_exp.2 hφ_diff).trans exp_one_eighth_le
  have hsq_x : (ζ x * ‖_root_.fderiv ℝ v x‖) ^ 2 ≤
      (Real.exp (φ (w y) - φ (w x)) * (ζ y * ‖_root_.fderiv ℝ w y‖)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hWx_le (Real.exp_pos (-2 * φ (w x))).le
    have hL : Real.exp (-2 * φ (w x)) * W x = (ζ x * ‖_root_.fderiv ℝ v x‖) ^ 2 := by
      simp only [W, hw_fderiv x]
      calc Real.exp (-2 * φ (w x)) *
            (ζ x ^ 2 * Real.exp (2 * φ (w x)) * ‖_root_.fderiv ℝ v x‖ ^ 2)
          = (Real.exp (-2 * φ (w x)) * Real.exp (2 * φ (w x))) *
              (ζ x * ‖_root_.fderiv ℝ v x‖) ^ 2 := by ring
        _ = (ζ x * ‖_root_.fderiv ℝ v x‖) ^ 2 := by
            rw [← Real.exp_add]; simp
    have hR_eq : Real.exp (-2 * φ (w x)) * W y =
        (Real.exp (φ (w y) - φ (w x)) * (ζ y * ‖_root_.fderiv ℝ w y‖)) ^ 2 := by
      simp only [W]
      calc Real.exp (-2 * φ (w x)) *
            (ζ y ^ 2 * Real.exp (2 * φ (w y)) * ‖_root_.fderiv ℝ w y‖ ^ 2)
          = (Real.exp (-2 * φ (w x)) * Real.exp (2 * φ (w y))) *
              (ζ y * ‖_root_.fderiv ℝ w y‖) ^ 2 := by ring
        _ = Real.exp (2 * (φ (w y) - φ (w x))) * (ζ y * ‖_root_.fderiv ℝ w y‖) ^ 2 := by
            rw [← Real.exp_add]; congr 2; ring
        _ = (Real.exp (φ (w y) - φ (w x)) * (ζ y * ‖_root_.fderiv ℝ w y‖)) ^ 2 := by
            rw [show (Real.exp (φ (w y) - φ (w x)) * (ζ y * ‖_root_.fderiv ℝ w y‖)) ^ 2 =
                Real.exp (φ (w y) - φ (w x)) ^ 2 *
                  (ζ y * ‖_root_.fderiv ℝ w y‖) ^ 2 by ring,
              ← Real.exp_nat_mul]
            simp
    rwa [hL, hR_eq] at hmul
  have hlin_x : ζ x * ‖_root_.fderiv ℝ v x‖ ≤
      Real.exp (φ (w y) - φ (w x)) * (ζ y * ‖_root_.fderiv ℝ w y‖) :=
    (sq_le_sq₀ (mul_nonneg hζx_pos.le (norm_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg hζy_pos.le hpy_pos.le))).1 hsq_x
  have hfinal : ((5 / 16 : ℝ) * R ^ 2) * ‖_root_.fderiv ℝ v x‖ ≤
      (3 / 2 : ℝ) * (32 * Real.sqrt (n + 1 : ℝ) * r * ω) := by
    calc ((5 / 16 : ℝ) * R ^ 2) * ‖_root_.fderiv ℝ v x‖
        ≤ ζ x * ‖_root_.fderiv ℝ v x‖ := mul_le_mul_of_nonneg_right hζx_ge (norm_nonneg _)
      _ ≤ Real.exp (φ (w y) - φ (w x)) * (ζ y * ‖_root_.fderiv ℝ w y‖) := hlin_x
      _ ≤ (3 / 2 : ℝ) * (32 * Real.sqrt (n + 1 : ℝ) * r * ω) :=
          mul_le_mul hexp_le hmax_bd (mul_nonneg hζy_pos.le hpy_pos.le) (by norm_num)
  have hcoef : (3 / 2 : ℝ) * (32 * Real.sqrt (n + 1 : ℝ) * r * ω) ≤
      ((5 / 16 : ℝ) * R ^ 2) * (128 * Real.sqrt (n + 1 : ℝ) * ω / R) := by
    have hR_ne : R ≠ 0 := hR.ne'
    have hnn : 0 ≤ Real.sqrt (n + 1 : ℝ) * R * ω := by positivity
    have hL : (3 / 2 : ℝ) * (32 * Real.sqrt (n + 1 : ℝ) * r * ω) =
        36 * (Real.sqrt (n + 1 : ℝ) * R * ω) := by simp only [r]; ring
    have hR' : ((5 / 16 : ℝ) * R ^ 2) * (128 * Real.sqrt (n + 1 : ℝ) * ω / R) =
        40 * (Real.sqrt (n + 1 : ℝ) * R * ω) := by field_simp [hR_ne]; ring
    rw [hL, hR']
    linarith only [hnn]
  have hpos_516 : 0 < (5 / 16 : ℝ) * R ^ 2 := by positivity
  exact le_of_mul_le_mul_left (hfinal.trans hcoef) hpos_516

end TauCeti.PDE
