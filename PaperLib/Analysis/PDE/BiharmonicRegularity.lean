module

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.PDE.BiharmonicBootstrap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Quantitative Interior Biharmonic `C^{2, α}` Estimates and `C²` Compactness

This module establishes quantitative interior $C^{2, \alpha}$ Schauder estimates and
sequential $C^2$ compactness for biharmonic functions on balls in
`EuclideanSpace ℝ (Fin (n + 1))`, proved under standard Lean axioms.

## Main declarations

* `InnerProductSpace.exists_biharmonic_interior_c2_holder_estimate`: quantitative interior
  `C^{2, α}` estimate bounding `‖iteratedFDeriv ℝ k u‖` (`k ≤ 2`) and the `α`-Hölder constant
  of `iteratedFDeriv ℝ 2 u` on `closedBall x₀ r` in terms of `sup |u| + sup |biharmonic u|`
  on `ball x₀ R`.
* `InnerProductSpace.exists_subseq_tendsto_contDiff_two_of_biharmonic_bdd`: sequential `C²`
  compactness on `closedBall x₀ r` for `C⁴(ball x₀ R)` sequences with uniformly bounded
  `sup |u_j|` and `sup |biharmonic u_j|`.
* `InnerProductSpace.biharmonic_norm_pow_four` and
  `InnerProductSpace.not_exists_norm_iteratedFDeriv_two_le_of_biharmonic_eq_zero`: explicit
  non-vacuity and sharpness witnesses.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Theorem 6.17.
* F. Gazzola, H.-C. Grunau, and G. Sweers, *Polyharmonic Boundary Value Problems*, Lecture
  Notes in Mathematics, Vol. 1991, Springer, 2010, Theorem 2.20.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric
  PaperLib.Analysis.PDE Set TauCeti TauCeti.MeasureTheory TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### 1. Quantitative Interior Biharmonic `C^{2, α}` Estimate -/

section QuantitativeEstimate

private lemma contDiffOn_laplacian_two_of_four {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ 4 u U) :
    ContDiffOn ℝ 2 (Δ u) U := by
  intro x hx
  have h4 : ContDiffAt ℝ 4 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hEq : Δ u =ᶠ[𝓝 x] fun y ↦ ∑ j : Fin (n + 1), partialDeriv j (partialDeriv j u) y := by
    filter_upwards [h4.eventually (by simp)] with y hy
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt (hy.of_le (by norm_num))
  exact ((ContDiffAt.sum fun j _ ↦
    ContDiffAt.partialDeriv (ContDiffAt.partialDeriv h4 (m := 3) (by norm_num) j) (m := 2)
      (by norm_num) j).congr_of_eventuallyEq hEq).contDiffWithinAt

private lemma cthickening_closedBall_subset_ball {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 < τ) :
    cthickening (τ / 2) (closedBall x₀ ρ) ⊆ ball x₀ (ρ + τ) := by
  intro y hy
  have hne : (closedBall x₀ ρ).Nonempty := nonempty_closedBall.2 hρ
  have hle : infDist y (closedBall x₀ ρ) ≤ τ / 2 :=
    (mem_cthickening_iff_infDist_le hne (by positivity)).1 hy
  obtain ⟨z, hz, hyz⟩ :=
    (infDist_lt_iff hne).1 (hle.trans_lt (show τ / 2 < 3 * τ / 4 by linarith))
  rw [mem_ball]; linarith [dist_triangle y z x₀, mem_closedBall.1 hz]

private lemma holderOnWith_congr_eqOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {K α : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith K α f s) (hfg : EqOn g f s) :
    HolderOnWith K α g s := fun x hx y hy ↦ by
  rw [hfg hx, hfg hy]; exact hf x hx y hy

private lemma setIntegral_le_mul_vol {E : Type*} [MeasureSpace E]
    {s : Set E} (f : E → ℝ) (C : ℝ) (hs : volume s < ⊤)
    (hC : ∀ x ∈ s, |f x| ≤ C) :
    ∫ x in s, f x ≤ C * (volume s).toReal :=
  calc ∫ x in s, f x ≤ |∫ x in s, f x| := le_abs_self _
    _ = ‖∫ x in s, f x‖ := (Real.norm_eq_abs _).symm
    _ ≤ C * (volume s).toReal := by
        simpa only [Measure.real] using
          norm_setIntegral_le_of_norm_le_const (μ := volume) hs (fun x hx ↦
            (Real.norm_eq_abs _).symm ▸ hC x hx)

private lemma holderOnWith_mono_exp_closedBall {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ) {K α₀ α : ℝ≥0}
    (hα₀ : 0 < α₀) (hα : α ≤ α₀) {f : E → F} (hf : HolderOnWith K α₀ f (closedBall x₀ ρ)) :
    HolderOnWith ((max (2 * ρ) 1 ^ ((α₀ : ℝ) - (α : ℝ))).toNNReal * K) α f
      (closedBall x₀ ρ) := by
  let D : ℝ := max (2 * ρ) 1
  have hDpos : 0 < D := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rcases eq_or_ne (dist x y) 0 with hd0 | hd0
  · have h1 := hf.dist_le hx hy
    rw [hd0, Real.zero_rpow (NNReal.coe_pos.2 hα₀).ne', mul_zero] at h1
    exact h1.trans (by positivity)
  have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
  have hd_le : dist x y ≤ D := (dist_triangle_right x y x₀).trans (by
    linarith [mem_closedBall.1 hx, mem_closedBall.1 hy, le_max_left (2 * ρ) 1])
  have hpow : dist x y ^ (α₀ : ℝ) ≤ D ^ ((α₀ : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ) := by
    have hq := Real.rpow_le_rpow_of_exponent_ge (div_pos hd_pos hDpos)
      (div_le_one_of_le₀ hd_le hDpos.le) (NNReal.coe_le_coe.2 hα)
    rw [Real.div_rpow hd_pos.le hDpos.le, Real.div_rpow hd_pos.le hDpos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hDpos _) (Real.rpow_pos_of_pos hDpos _)] at hq
    rw [Real.rpow_sub hDpos, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hDpos _)]
    linarith
  calc dist (f x) (f y) ≤ K * dist x y ^ (α₀ : ℝ) := hf.dist_le hx hy
    _ ≤ K * (D ^ ((α₀ : ℝ) - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
    _ = ((D ^ ((α₀ : ℝ) - (α : ℝ))).toNNReal * K : ℝ≥0) * dist x y ^ (α : ℝ) := by
        push_cast; rw [Real.coe_toNNReal _ (by positivity)]; ring

private lemma abs_laplacian_cutoff_le {n : ℕ} {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {A : ℝ} (hhess : ∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ A)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : |Δ ψ x| ≤ ((n : ℝ) + 1) * A := by
  have h1 := norm_laplacian_le ψ x
  rw [Real.norm_eq_abs, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one] at h1
  let L := (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin (n + 1)))).toContinuousLinearEquiv.toContinuousLinearMap
  have h2 : ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ ‖fderiv ℝ (∇ ψ) x‖ := by
    have hfd : HasFDerivAt (fderiv ℝ ψ) (L.comp (fderiv ℝ (∇ ψ) x)) x :=
      (L.hasFDerivAt.comp x (((hψ.gradient_right (m := 1)
        (by simp)).differentiable one_ne_zero x).hasFDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ toDual_gradient.symm)
    rw [hfd.fderiv]
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ by simp [L]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hhess x)) (by positivity))

private lemma hasCompactSupport_pow_two {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)

private lemma integral_sum_hessian_sq_of_contDiff_four {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hv : ContDiff ℝ 4 v) (hsupp : HasCompactSupport v) :
    ∫ x, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)) x
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) ^ 2 = ∫ x, (Δ v x) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let d1 : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun j x ↦ fderiv ℝ v x (b j)
  let d2 : Fin (n + 1) → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun i j x ↦ fderiv ℝ (d1 j) x (b i)
  have hd1_cd : ∀ j, ContDiff ℝ 3 (d1 j) := fun j ↦
    (hv.fderiv_right (m := 3) (by norm_num)).clm_apply contDiff_const
  have hd1_cs : ∀ j, HasCompactSupport (d1 j) := fun j ↦ hsupp.fderiv_apply (𝕜 := ℝ) (b j)
  have hd2_cd : ∀ i j, ContDiff ℝ 2 (d2 i j) := fun i j ↦
    ((hd1_cd j).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd2_cs : ∀ i j, HasCompactSupport (d2 i j) := fun i j ↦
    (hd1_cs j).fderiv_apply (𝕜 := ℝ) (b i)
  have hpair : ∀ i j : Fin (n + 1), ∫ x, (d2 i j x) ^ 2 = ∫ x, d2 i i x * d2 j j x := by
    intro i j
    have hibp : ∀ p q r : Fin (n + 1), ∫ x, d2 p q x * fderiv ℝ (d1 j) x (b r) =
        -∫ x, fderiv ℝ (d2 p q) x (b r) * d1 j x := fun p q r ↦
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((((hd2_cd p q).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul
          (hd1_cd j).continuous).integrable_of_hasCompactSupport (hd1_cs j).mul_left)
        (((hd2_cd p q).continuous.mul (hd2_cd r j).continuous).integrable_of_hasCompactSupport
          (hd2_cs r j).mul_left)
        (((hd2_cd p q).continuous.mul (hd1_cd j).continuous).integrable_of_hasCompactSupport
          (hd1_cs j).mul_left)
        (fun x _ ↦ (hd2_cd p q).differentiable (by norm_num) x)
        (fun x _ ↦ (hd1_cd j).differentiable (by norm_num) x)
    have h_symm3 : ∀ x, fderiv ℝ (d2 i j) x (b i) = fderiv ℝ (d2 i i) x (b j) := fun x ↦ by
      have hcomm : d2 i j = d2 j i := funext fun y ↦
        fderiv_fderiv_apply_comm (n := 4) hv.contDiffAt (by norm_num) (b j) (b i)
      rw [hcomm]
      exact fderiv_fderiv_apply_comm (n := 3) (hd1_cd i).contDiffAt (by norm_num) (b j) (b i)
    calc ∫ x, (d2 i j x) ^ 2 = ∫ x, d2 i j x * fderiv ℝ (d1 j) x (b i) := by simp only [sq, d2]
      _ = -∫ x, fderiv ℝ (d2 i j) x (b i) * d1 j x := hibp i j i
      _ = -∫ x, fderiv ℝ (d2 i i) x (b j) * d1 j x := by simp_rw [h_symm3]
      _ = ∫ x, d2 i i x * d2 j j x := (hibp i i j).symm
  have hint_sq : ∀ i j, Integrable (fun x ↦ (d2 i j x) ^ 2) := fun i j ↦
    ((hd2_cd i j).continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_pow_two (hd2_cs i j))
  have hint_prod : ∀ i j, Integrable (fun x ↦ d2 i i x * d2 j j x) := fun i j ↦
    ((hd2_cd i i).continuous.mul (hd2_cd j j).continuous).integrable_of_hasCompactSupport
      (hd2_cs j j).mul_left
  calc ∫ x, ∑ i, ∑ j, (d2 i j x) ^ 2
      = ∑ i, ∑ j, ∫ x, (d2 i j x) ^ 2 := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_sq i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_sq i j
    _ = ∑ i, ∑ j, ∫ x, d2 i i x * d2 j j x :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
    _ = ∫ x, ∑ i, ∑ j, d2 i i x * d2 j j x := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum _ fun j _ ↦ hint_prod i j).symm
    _ = ∫ x, (Δ v x) ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hΔ := laplacian_eq_sum_fderiv_fderiv_apply b
          ((hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        dsimp only; rw [hΔ, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

private lemma gradient_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  have hd : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ f y * g y) x) = _
  rw [hd.fderiv, map_add, map_smul, map_smul]; rfl

private lemma caccioppoli_grad_step {n : ℕ}
    {u₀ ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {G₁ : ℝ} (_hG₁ : 0 ≤ G₁)
    (hu₀ : ContDiff ℝ 2 u₀) (hζ : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_g : ∀ x, ‖∇ ζ x‖ ≤ G₁) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x, ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2 ≤
      γ * (∫ x, ζ x ^ 4 * (Δ u₀ x) ^ 2) +
        (1 / γ + 4 * G₁ ^ 2) * ∫ x in tsupport ζ, (u₀ x) ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ζ x ^ 2
  have hψ_cd : ContDiff ℝ ∞ ψ := hζ.pow 2
  have hψ_cs : HasCompactSupport ψ := hasCompactSupport_pow_two hζ_cs
  have hgrad_ψ : ∀ x, ∇ ψ x = (2 * ζ x) • ∇ ζ x := fun x ↦ by
    have h1 := gradient_mul_apply (hζ.differentiable (by simp) x) (hζ.differentiable (by simp) x)
    have heq : ψ = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
    rw [heq, h1, two_mul, add_smul]
  let φ₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ψ x * u₀ x
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := (hψ_cd.of_le (by simp)).mul (hu₀.of_le one_le_two)
  have hφ₁_cs : HasCompactSupport φ₁ := hψ_cs.mul_right
  have hgreen₁ : ∫ x, ⟪∇ u₀ x, ∇ φ₁ x⟫_ℝ = -∫ x, φ₁ x * Δ u₀ x :=
    integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) hu₀ hφ₁_cd hφ₁_cs
  have hinner₁ : ∀ x, ⟪∇ u₀ x, ∇ φ₁ x⟫_ℝ =
      ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2 + 2 * ζ x * u₀ x * ⟪∇ u₀ x, ∇ ζ x⟫_ℝ := fun x ↦ by
    have h1 := gradient_mul_apply (hψ_cd.differentiable (by simp) x)
      (hu₀.differentiable (by norm_num) x)
    rw [h1, hgrad_ψ x, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [ψ]; ring
  have hu_g := (hu₀.gradient_right (m := 0) (by norm_num)).continuous
  have hζ_g_c := (hζ.gradient_right (m := 0) (by simp)).continuous
  have hI_w : Integrable (fun x ↦ ζ x ^ 4 * (Δ u₀ x) ^ 2) := by
    have heq : (fun x ↦ ζ x ^ 4 * (Δ u₀ x) ^ 2) = fun x ↦ (ψ x * ψ x) * (Δ u₀ x) ^ 2 := by
      funext x; simp only [ψ]; ring
    rw [heq]
    exact ((hψ_cd.continuous.mul hψ_cd.continuous).mul
      (hu₀.continuous_laplacian.pow 2)).integrable_of_hasCompactSupport
        (hψ_cs.mul_right.mul_right)
  have hI_g : Integrable (fun x ↦ ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) :=
    (hψ_cd.continuous.mul (hu_g.norm.pow 2)).integrable_of_hasCompactSupport hψ_cs.mul_right
  have hI_in1 : Integrable (fun x ↦ ⟪∇ u₀ x, ∇ φ₁ x⟫_ℝ) := by
    simp_rw [hinner₁]
    exact hI_g.fun_add ((((continuous_const.mul hζ.continuous).mul hu₀.continuous).mul
      (hu_g.inner hζ_g_c)).integrable_of_hasCompactSupport
      (((hζ_cs.mul_left).mul_right).mul_right))
  have hI_mul1 : Integrable (fun x ↦ φ₁ x * Δ u₀ x) :=
    (hφ₁_cd.continuous.mul hu₀.continuous_laplacian).integrable_of_hasCompactSupport
      hφ₁_cs.mul_right
  have hI_u2 : Integrable (fun x ↦ (tsupport ζ).indicator (fun y ↦ (u₀ y) ^ 2) x) :=
    ((hu₀.continuous.pow 2).continuousOn.integrableOn_compact hζ_cs).integrable_indicator
      (isClosed_tsupport ζ).measurableSet
  have hpt : ∀ x, (1 / 2 : ℝ) * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (γ * (ζ x ^ 4 * (Δ u₀ x) ^ 2)) +
      (1 / 2 : ℝ) * ((1 / γ + 4 * G₁ ^ 2) *
        (tsupport ζ).indicator (fun y ↦ (u₀ y) ^ 2) x) +
      (⟪∇ u₀ x, ∇ φ₁ x⟫_ℝ + φ₁ x * Δ u₀ x) := by
    intro x; rw [hinner₁ x]
    by_cases hx : x ∈ tsupport ζ
    · rw [indicator_of_mem hx]
      have hcs : |⟪∇ u₀ x, ∇ ζ x⟫_ℝ| ≤ ‖∇ u₀ x‖ * G₁ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hζ_g x) (norm_nonneg _))
      have h1 : -(2 * ζ x * u₀ x * ⟪∇ u₀ x, ∇ ζ x⟫_ℝ) ≤
          (1 / 2 : ℝ) * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) + 2 * G₁ ^ 2 * (u₀ x) ^ 2 := by
        have habs : -(2 * ζ x * u₀ x * ⟪∇ u₀ x, ∇ ζ x⟫_ℝ) ≤
            2 * (|ζ x| * ‖∇ u₀ x‖) * (|u₀ x| * G₁) :=
          (neg_le_abs _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            calc 2 * |ζ x| * |u₀ x| * |⟪∇ u₀ x, ∇ ζ x⟫_ℝ|
                ≤ 2 * |ζ x| * |u₀ x| * (‖∇ u₀ x‖ * G₁) := by gcongr
              _ = 2 * (|ζ x| * ‖∇ u₀ x‖) * (|u₀ x| * G₁) := by ring)
        nlinarith [sq_nonneg (|ζ x| * ‖∇ u₀ x‖ - 2 * (|u₀ x| * G₁)), sq_abs (ζ x), sq_abs (u₀ x)]
      have h2 : -(φ₁ x * Δ u₀ x) ≤
          (1 / 2 : ℝ) * (γ * (ζ x ^ 4 * (Δ u₀ x) ^ 2)) + (1 / 2 : ℝ) * (1 / γ * (u₀ x) ^ 2) := by
        have hsq : 0 ≤ (γ * (ζ x ^ 2 * Δ u₀ x) + u₀ x) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (γ * (ζ x ^ 2 * Δ u₀ x) + u₀ x) ^ 2 / (2 * γ) := by positivity
        have hident : (γ * (ζ x ^ 2 * Δ u₀ x) + u₀ x) ^ 2 / (2 * γ) =
            (1 / 2 : ℝ) * (γ * (ζ x ^ 4 * (Δ u₀ x) ^ 2)) + (1 / 2 : ℝ) * (1 / γ * (u₀ x) ^ 2) +
              φ₁ x * Δ u₀ x := by
          simp only [φ₁, ψ]; field_simp [hγ.ne']; ring
        linarith
      linarith
    · have hζ0 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hgrad0 : ∇ ζ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx <|
        ((tsupport_comp_subset (map_zero _) _).trans (tsupport_fderiv_subset ℝ)) h
      simp [φ₁, ψ, hζ0, hgrad0, indicator_of_notMem hx]
  have hI_t1 := (hI_w.const_mul γ).const_mul (1 / 2 : ℝ)
  have hI_t2 := (hI_u2.const_mul (1 / γ + 4 * G₁ ^ 2)).const_mul (1 / 2 : ℝ)
  have hI_φ₁ := hI_in1.fun_add hI_mul1
  have hint : ∫ x, (1 / 2 : ℝ) * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) ≤
      ∫ x, ((1 / 2 : ℝ) * (γ * (ζ x ^ 4 * (Δ u₀ x) ^ 2)) +
        (1 / 2 : ℝ) * ((1 / γ + 4 * G₁ ^ 2) * (tsupport ζ).indicator (fun y ↦ (u₀ y) ^ 2) x)) +
        (⟪∇ u₀ x, ∇ φ₁ x⟫_ℝ + φ₁ x * Δ u₀ x) :=
    integral_mono (hI_g.const_mul (1 / 2 : ℝ)) ((hI_t1.fun_add hI_t2).fun_add hI_φ₁) hpt
  rw [integral_add (hI_t1.fun_add hI_t2) hI_φ₁, integral_add hI_t1 hI_t2,
    integral_add hI_in1 hI_mul1, hgreen₁, neg_add_cancel, add_zero,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_indicator (isClosed_tsupport ζ).measurableSet] at hint
  linarith

private lemma biharmonic_caccioppoli_global {n : ℕ}
    {u₀ ζ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {G₁ D₂ : ℝ} (hG₁ : 0 ≤ G₁)
    (hu₀ : ContDiff ℝ 4 u₀) (hu₀_cs : HasCompactSupport u₀)
    (hζ : ContDiff ℝ ∞ ζ) (hζ_cs : HasCompactSupport ζ)
    (hζ_rng : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    (hζ_g : ∀ x, ‖∇ ζ x‖ ≤ G₁) (hζ_Δ : ∀ x, |Δ ζ x| ≤ D₂) :
    let K₁ : ℝ := 64 * G₁ ^ 2
    let B₂ : ℝ := 4 * D₂ + 12 * G₁ ^ 2
    let C_u : ℝ := 5 * (4 * K₁ ^ 2 + 4 * K₁ * G₁ ^ 2 + B₂ ^ 2) + 4 * G₁ ^ 2 + 4
    (∫ x, ζ x ^ 4 * (Δ u₀ x) ^ 2) + (∫ x, ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) ≤
      5 * (∫ x in tsupport ζ, |u₀ x * biharmonic u₀ x|) +
        C_u * ∫ x in tsupport ζ, (u₀ x) ^ 2 := by
  intro K₁ B₂ C_u
  let w₀ := Δ u₀
  have hw₀_cd : ContDiff ℝ 2 w₀ := hu₀.laplacian (by norm_num)
  have hw₀_cs : HasCompactSupport w₀ := hu₀_cs.laplacian
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ζ x ^ 2
  have hψ_cd : ContDiff ℝ ∞ ψ := hζ.pow 2
  have hψ_cs : HasCompactSupport ψ := hasCompactSupport_pow_two hζ_cs
  have hgrad_ψ : ∀ x, ∇ ψ x = (2 * ζ x) • ∇ ζ x := fun x ↦ by
    have h1 := gradient_mul_apply (hζ.differentiable (by simp) x) (hζ.differentiable (by simp) x)
    rw [show ψ = fun y ↦ ζ y * ζ y from funext fun y ↦ sq (ζ y), h1, two_mul, add_smul]
  have hΔ_ψ : ∀ x, Δ ψ x = 2 * ζ x * Δ ζ x + 2 * ‖∇ ζ x‖ ^ 2 := fun x ↦ by
    rw [show ψ = fun y ↦ ζ y * ζ y from funext fun y ↦ sq (ζ y),
      (hζ.contDiffAt.of_le (by simp)).laplacian_fun_mul (hζ.contDiffAt.of_le (by simp)),
      real_inner_self_eq_norm_sq]; ring
  let φ₂ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (ψ x * ψ x) * u₀ x
  have hψ2_cd : ContDiff ℝ ∞ (fun x ↦ ψ x * ψ x) := hψ_cd.mul hψ_cd
  have hψ2_cs : HasCompactSupport (fun x ↦ ψ x * ψ x) := hψ_cs.mul_right
  have hφ₂_cd : ContDiff ℝ 2 φ₂ := (hψ2_cd.of_le (by simp)).mul (hu₀.of_le (by norm_num))
  have hφ₂_cs : HasCompactSupport φ₂ := hψ2_cs.mul_right
  have hgreen₂ : ∫ x, w₀ x * Δ φ₂ x = ∫ x, φ₂ x * biharmonic u₀ x := by
    have ha := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) hw₀_cd
      (hφ₂_cd.of_le one_le_two) hφ₂_cs
    have hb := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) hφ₂_cd
      (hw₀_cd.of_le one_le_two) hw₀_cs
    have hcomm : (∫ x, ⟪∇ w₀ x, ∇ φ₂ x⟫_ℝ) = ∫ x, ⟪∇ φ₂ x, ∇ w₀ x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    change ∫ x, w₀ x * Δ φ₂ x = ∫ x, φ₂ x * Δ w₀ x; linarith
  have hgrad_ψ2 : ∀ x, ∇ (fun y ↦ ψ y * ψ y) x = (4 * ζ x ^ 3) • ∇ ζ x := fun x ↦ by
    rw [gradient_mul_apply (hψ_cd.differentiable (by simp) x) (hψ_cd.differentiable (by simp) x),
      hgrad_ψ x, smul_smul, ← add_smul]
    congr 1; simp only [ψ]; ring
  have hΔ_ψ2 : ∀ x, Δ (fun y ↦ ψ y * ψ y) x =
      ζ x ^ 2 * (4 * ζ x * Δ ζ x + 12 * ‖∇ ζ x‖ ^ 2) := fun x ↦ by
    rw [(hψ_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul (hψ_cd.contDiffAt.of_le (by simp)),
      hΔ_ψ x, hgrad_ψ x, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [ψ, conj_trivial]; ring
  have hΔ_φ₂ : ∀ x, w₀ x * Δ φ₂ x =
      ζ x ^ 4 * w₀ x ^ 2 + 8 * (ζ x ^ 2 * w₀ x) * (ζ x * ⟪∇ ζ x, ∇ u₀ x⟫_ℝ) +
        (ζ x ^ 2 * w₀ x) * (u₀ x * (4 * ζ x * Δ ζ x + 12 * ‖∇ ζ x‖ ^ 2)) := fun x ↦ by
    have hl := (hψ2_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul
      (hu₀.contDiffAt.of_le (by norm_num)) (x := x)
    change w₀ x * Δ (fun y ↦ (ψ y * ψ y) * u₀ y) x = _
    rw [hl, hgrad_ψ2 x, hΔ_ψ2 x, inner_smul_left]; simp only [ψ, w₀, conj_trivial]; ring
  have hbih_c : Continuous (biharmonic u₀) := by
    rw [biharmonic_def]; exact hw₀_cd.continuous_laplacian
  have hI_w : Integrable (fun x ↦ ζ x ^ 4 * w₀ x ^ 2) := by
    rw [show (fun x ↦ ζ x ^ 4 * w₀ x ^ 2) = fun x ↦ (ψ x * ψ x) * w₀ x ^ 2 from by
      funext x; simp only [ψ]; ring]
    exact (hψ2_cd.continuous.mul (hw₀_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      hψ2_cs.mul_right
  have hI_g : Integrable (fun x ↦ ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) :=
    (hψ_cd.continuous.mul ((hu₀.gradient_right (m := 0) (by norm_num)).continuous.norm.pow 2)
      ).integrable_of_hasCompactSupport hψ_cs.mul_right
  have hI_wΔ2 : Integrable (fun x ↦ w₀ x * Δ φ₂ x) :=
    (hw₀_cd.continuous.mul hφ₂_cd.continuous_laplacian).integrable_of_hasCompactSupport
      hφ₂_cs.laplacian.mul_left
  have hI_φ₂b : Integrable (fun x ↦ φ₂ x * biharmonic u₀ x) :=
    (hφ₂_cd.continuous.mul hbih_c).integrable_of_hasCompactSupport hφ₂_cs.mul_right
  have hI_ubih : Integrable
      (fun x ↦ (tsupport ζ).indicator (fun y ↦ |u₀ y * biharmonic u₀ y|) x) :=
    ((hu₀.continuous.mul hbih_c).abs.continuousOn.integrableOn_compact hζ_cs).integrable_indicator
      (isClosed_tsupport ζ).measurableSet
  have hI_u2 : Integrable (fun x ↦ (tsupport ζ).indicator (fun y ↦ (u₀ y) ^ 2) x) :=
    ((hu₀.continuous.pow 2).continuousOn.integrableOn_compact hζ_cs).integrable_indicator
      (isClosed_tsupport ζ).measurableSet
  have hstep2 : (1 / 2 : ℝ) * (∫ x, ζ x ^ 4 * w₀ x ^ 2) ≤
      (∫ x in tsupport ζ, |u₀ x * biharmonic u₀ x|) +
        K₁ * (∫ x, ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) +
        B₂ ^ 2 * ∫ x in tsupport ζ, (u₀ x) ^ 2 := by
    have hpt : ∀ x, (1 / 2 : ℝ) * (ζ x ^ 4 * w₀ x ^ 2) ≤
        ((tsupport ζ).indicator (fun y ↦ |u₀ y * biharmonic u₀ y|) x +
        K₁ * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) +
        B₂ ^ 2 * (tsupport ζ).indicator (fun y ↦ (u₀ y) ^ 2) x) +
        (w₀ x * Δ φ₂ x - φ₂ x * biharmonic u₀ x) := by
      intro x; rw [hΔ_φ₂ x]
      by_cases hx : x ∈ tsupport ζ
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        have hζ0 : 0 ≤ ζ x := (hζ_rng x).1
        have hζ1 : ζ x ≤ 1 := (hζ_rng x).2
        have hζ4 : ζ x ^ 4 ≤ 1 := pow_le_one₀ hζ0 hζ1
        have hφ₂_le : φ₂ x * biharmonic u₀ x ≤ |u₀ x * biharmonic u₀ x| := by
          calc φ₂ x * biharmonic u₀ x = ζ x ^ 4 * (u₀ x * biharmonic u₀ x) := by
                simp only [φ₂, ψ]; ring
            _ ≤ |ζ x ^ 4 * (u₀ x * biharmonic u₀ x)| := le_abs_self _
            _ = ζ x ^ 4 * |u₀ x * biharmonic u₀ x| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ 1 * |u₀ x * biharmonic u₀ x| := by gcongr
            _ = |u₀ x * biharmonic u₀ x| := one_mul _
        have hcs : |⟪∇ ζ x, ∇ u₀ x⟫_ℝ| ≤ G₁ * ‖∇ u₀ x‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hζ_g x) (norm_nonneg _))
        have hterm1 : -(8 * (ζ x ^ 2 * w₀ x) * (ζ x * ⟪∇ ζ x, ∇ u₀ x⟫_ℝ)) ≤
            (1 / 4 : ℝ) * (ζ x ^ 4 * w₀ x ^ 2) + K₁ * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) := by
          have habs : -(8 * (ζ x ^ 2 * w₀ x) * (ζ x * ⟪∇ ζ x, ∇ u₀ x⟫_ℝ)) ≤
              8 * |ζ x ^ 2 * w₀ x| * (|ζ x| * (G₁ * ‖∇ u₀ x‖)) :=
            (neg_le_abs _).trans (by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
              gcongr)
          have hsq1 : |ζ x ^ 2 * w₀ x| ^ 2 = ζ x ^ 4 * w₀ x ^ 2 := by rw [sq_abs]; ring
          have hsq2 : (|ζ x| * (G₁ * ‖∇ u₀ x‖)) ^ 2 = G₁ ^ 2 * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) := by
            rw [mul_pow, mul_pow, sq_abs]; ring
          simp only [K₁]
          nlinarith [habs, hsq1, hsq2,
            sq_nonneg ((1 / 2 : ℝ) * |ζ x ^ 2 * w₀ x| - 8 * (|ζ x| * (G₁ * ‖∇ u₀ x‖)))]
        have hB₂_le : |4 * ζ x * Δ ζ x + 12 * ‖∇ ζ x‖ ^ 2| ≤ B₂ := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hζ0,
            abs_of_nonneg (by positivity : 0 ≤ 12 * ‖∇ ζ x‖ ^ 2)]
          have h1 : 4 * ζ x * |Δ ζ x| ≤ 4 * 1 * D₂ := by gcongr; exact hζ_Δ x
          have h2 : 12 * ‖∇ ζ x‖ ^ 2 ≤ 12 * G₁ ^ 2 := by gcongr; exact hζ_g x
          simp only [B₂]; linarith
        have hterm2 : -((ζ x ^ 2 * w₀ x) * (u₀ x * (4 * ζ x * Δ ζ x + 12 * ‖∇ ζ x‖ ^ 2))) ≤
            (1 / 4 : ℝ) * (ζ x ^ 4 * w₀ x ^ 2) + B₂ ^ 2 * (u₀ x) ^ 2 := by
          have habs : -((ζ x ^ 2 * w₀ x) * (u₀ x * (4 * ζ x * Δ ζ x + 12 * ‖∇ ζ x‖ ^ 2))) ≤
              |ζ x ^ 2 * w₀ x| * (|u₀ x| * B₂) :=
            (neg_le_abs _).trans (by
              rw [abs_mul, abs_mul (u₀ x)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hB₂_le (abs_nonneg _)) (abs_nonneg _))
          have hsq1 : |ζ x ^ 2 * w₀ x| ^ 2 = ζ x ^ 4 * w₀ x ^ 2 := by rw [sq_abs]; ring
          have hsq2 : (|u₀ x| * B₂) ^ 2 = B₂ ^ 2 * (u₀ x) ^ 2 := by rw [mul_pow, sq_abs]; ring
          nlinarith [habs, sq_nonneg ((1 / 2 : ℝ) * |ζ x ^ 2 * w₀ x| - |u₀ x| * B₂), hsq1, hsq2]
        linarith
      · simp [φ₂, ψ, image_eq_zero_of_notMem_tsupport hx, indicator_of_notMem hx]
    have hI_12 := hI_ubih.fun_add (hI_g.const_mul K₁)
    have hI_123 := hI_12.fun_add (hI_u2.const_mul (B₂ ^ 2))
    have hI_φ₂ := hI_wΔ2.sub hI_φ₂b
    have hsub_zero : ∫ x, ((fun y ↦ w₀ y * Δ φ₂ y) - fun y ↦ φ₂ y * biharmonic u₀ y) x = 0 := by
      have heq : (fun x ↦ ((fun y ↦ w₀ y * Δ φ₂ y) - fun y ↦ φ₂ y * biharmonic u₀ y) x) =
          fun x ↦ w₀ x * Δ φ₂ x - φ₂ x * biharmonic u₀ x := rfl
      rw [heq, integral_sub hI_wΔ2 hI_φ₂b, hgreen₂, sub_self]
    have hint : ∫ x, (1 / 2 : ℝ) * (ζ x ^ 4 * w₀ x ^ 2) ≤
        ∫ x, ((tsupport ζ).indicator (fun y ↦ |u₀ y * biharmonic u₀ y|) x +
          K₁ * (ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) +
          B₂ ^ 2 * (tsupport ζ).indicator (fun y ↦ (u₀ y) ^ 2) x) +
          ((fun y ↦ w₀ y * Δ φ₂ y) - fun y ↦ φ₂ y * biharmonic u₀ y) x :=
      integral_mono (hI_w.const_mul (1 / 2 : ℝ)) (hI_123.fun_add hI_φ₂) hpt
    rw [integral_add hI_123 hI_φ₂, hsub_zero, add_zero,
      integral_add hI_12 (hI_u2.const_mul (B₂ ^ 2)), integral_add hI_ubih (hI_g.const_mul K₁),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator (isClosed_tsupport ζ).measurableSet,
      integral_indicator (isClosed_tsupport ζ).measurableSet] at hint
    exact hint
  have hstep1 := fun {γ : ℝ} (hγ : 0 < γ) ↦
    caccioppoli_grad_step hG₁ (hu₀.of_le (by norm_num)) hζ hζ_cs hζ_g hγ
  have hI_u2_nn : 0 ≤ ∫ x in tsupport ζ, (u₀ x) ^ 2 :=
    setIntegral_nonneg (isClosed_tsupport ζ).measurableSet fun _ _ ↦ sq_nonneg _
  have hI_ubih_nn : 0 ≤ ∫ x in tsupport ζ, |u₀ x * biharmonic u₀ x| :=
    setIntegral_nonneg (isClosed_tsupport ζ).measurableSet fun _ _ ↦ abs_nonneg _
  have hW_clean : ∫ x, ζ x ^ 4 * w₀ x ^ 2 ≤
      4 * (∫ x in tsupport ζ, |u₀ x * biharmonic u₀ x|) +
        4 * (4 * K₁ ^ 2 + 4 * K₁ * G₁ ^ 2 + B₂ ^ 2) *
          ∫ x in tsupport ζ, (u₀ x) ^ 2 := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ K₁) with hK0 | hKpos
    · have hK0' : K₁ = 0 := hK0.symm
      have hB₂_nn : 0 ≤ B₂ ^ 2 * ∫ x in tsupport ζ, (u₀ x) ^ 2 :=
        mul_nonneg (sq_nonneg _) hI_u2_nn
      rw [hK0', zero_mul, add_zero] at hstep2
      rw [hK0']; ring_nf at hstep2 ⊢; linarith
    · have h1_k := hstep1 (by positivity : 0 < 1 / (4 * K₁))
      rw [one_div_one_div] at h1_k
      have hK_mul := mul_le_mul_of_nonneg_left h1_k hKpos.le
      have hsimp : K₁ * (1 / (4 * K₁) * ∫ x, ζ x ^ 4 * w₀ x ^ 2) =
          (1 / 4 : ℝ) * ∫ x, ζ x ^ 4 * w₀ x ^ 2 := by field_simp [hKpos.ne']
      rw [mul_add, hsimp] at hK_mul
      have hcoef : K₁ * (4 * K₁ + 4 * G₁ ^ 2) = 4 * K₁ ^ 2 + 4 * K₁ * G₁ ^ 2 := by ring
      rw [← mul_assoc, hcoef] at hK_mul
      linarith
  have h1_q : ∫ x, ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2 ≤
      (1 / 4 : ℝ) * (∫ x, ζ x ^ 4 * w₀ x ^ 2) +
        (4 + 4 * G₁ ^ 2) * ∫ x in tsupport ζ, (u₀ x) ^ 2 := by
    have h := hstep1 (by norm_num : (0 : ℝ) < 1 / 4); norm_num at h; exact h
  have hC_u_eq : C_u = 5 * (4 * K₁ ^ 2 + 4 * K₁ * G₁ ^ 2 + B₂ ^ 2) + (4 + 4 * G₁ ^ 2) := by
    simp only [C_u]; ring
  rw [hC_u_eq]; linarith

private lemma eLpNorm_hessian_le_of_l2_laplacian_grad {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₂ r₃ R : ℝ}
    (hr₂ : 0 < r₂) (hr₂₃ : r₂ < r₃) (hr₃R : r₃ < R)
    {c_cut : ℝ} (_hc_cut0 : 0 ≤ c_cut)
    (hcut : ∀ (c : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ}, 0 ≤ a → a < b →
      ∃ ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
        EqOn ψ 1 (closedBall c a) ∧ tsupport ψ ⊆ closedBall c b ∧
        (∀ x, ‖∇ ψ x‖ ≤ c_cut / (b - a)) ∧ ∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ c_cut / (b - a) ^ 2)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu4 : ContDiffOn ℝ 4 u (ball x₀ R))
    {M : ℝ} (hM0 : 0 ≤ M) (huM : ∀ x ∈ ball x₀ R, |u x| ≤ M)
    {C_sq : ℝ} (hC_sq : 0 ≤ C_sq)
    (hΔ_L2 : ∫ x in ball x₀ r₃, (Δ u x) ^ 2 ≤ C_sq * M ^ 2)
    (hg_L2 : ∫ x in ball x₀ r₃, ‖∇ u x‖ ^ 2 ≤ C_sq * M ^ 2) :
    let δ : ℝ := r₃ - r₂
    let G_η : ℝ := 2 * c_cut / δ
    let D_η : ℝ := ((n : ℝ) + 1) * (4 * c_cut / δ ^ 2)
    let volR : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R)).toReal
    (eLpNorm (iteratedFDeriv ℝ 2 u) 2 (volume.restrict (ball x₀ r₂))).toReal ≤
      Real.sqrt (((n : ℝ) + 1) ^ 2 *
        (3 * C_sq + 12 * G_η ^ 2 * C_sq + 3 * D_η ^ 2 * volR)) * M := by
  intro δ G_η D_η volR
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hδ : 0 < δ := sub_pos.2 hr₂₃
  obtain ⟨η, hη_cd, hη_rng, hη_one, hη_ts, hη_g_raw, hη_h_raw⟩ :=
    hcut x₀ hr₂.le (show r₂ < r₂ + δ / 2 by linarith)
  have hη_cs : HasCompactSupport η :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport η) hη_ts
  have hη_in_r3 : tsupport η ⊆ ball x₀ r₃ :=
    hη_ts.trans (closedBall_subset_ball (by simp only [δ]; linarith))
  have hη_g : ∀ x, ‖∇ η x‖ ≤ G_η := fun x ↦
    (hη_g_raw x).trans_eq (by simp only [G_η]; ring_nf)
  have hη_Δ : ∀ x, |Δ η x| ≤ D_η := fun x ↦
    abs_laplacian_cutoff_le (A := 4 * c_cut / δ ^ 2) hη_cd
      (fun y ↦ (hη_h_raw y).trans_eq (by field_simp [hδ.ne']; ring)) x
  let v : E → ℝ := fun x ↦ η x * u x
  have hv_cd : ContDiff ℝ 4 v :=
    hu4.contDiff_smul_of_tsupport_subset isOpen_ball (hη_cd.contDiffOn.of_le (by simp))
      (hη_in_r3.trans (ball_subset_ball hr₃R.le))
  have hv_cs : HasCompactSupport v := hη_cs.mul_right
  have hv_ev : ∀ x ∈ ball x₀ r₂, v =ᶠ[𝓝 x] u := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [v, hη_one (ball_subset_closedBall hy), Pi.one_apply, one_mul]
  have hr2_cl : closedBall x₀ r₂ ⊆ ball x₀ R := closedBall_subset_ball (hr₂₃.trans hr₃R)
  have hr3_cl : closedBall x₀ r₃ ⊆ ball x₀ R := closedBall_subset_ball hr₃R
  have h_entry_sq : ∫ x in ball x₀ r₂, ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 ≤ ∫ x, (Δ v x) ^ 2 := by
    rw [← integral_sum_hessian_sq_of_contDiff_four hv_cd hv_cs]
    have hcongr : EqOn (fun x ↦ ∑ i, ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2)
        (fun x ↦ ∑ i, ∑ j, (fderiv ℝ (fun y ↦ fderiv ℝ v y (b j)) x (b i)) ^ 2) (ball x₀ r₂) :=
      fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hev1 : (fun y ↦ fderiv ℝ u y (b j)) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ v y (b j)) := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy; rw [(hv_ev y hy).fderiv_eq]
        rw [hev1.fderiv_eq]
    rw [setIntegral_congr_fun measurableSet_ball hcongr]
    refine setIntegral_le_integral (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ ?_)
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcd1 := (hv_cd.fderiv_right (m := 3) (by norm_num)).clm_apply (contDiff_const (c := b j))
    have hcd2 := (hcd1.fderiv_right (m := 2) (by norm_num)).clm_apply (contDiff_const (c := b i))
    exact (hcd2.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_pow_two ((hv_cs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _))
  have hΔv_le : ∫ x, (Δ v x) ^ 2 ≤
      (3 * C_sq + 12 * G_η ^ 2 * C_sq + 3 * D_η ^ 2 * volR) * M ^ 2 := by
    have hsupp_v : ∀ x ∉ ball x₀ r₃, (Δ v x) ^ 2 = 0 := fun x hx ↦ by
      have hx' : x ∉ tsupport η := fun h ↦ hx (hη_in_r3 h)
      have hv0 : Δ v x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx' <|
        ((tsupport_laplacian_subset v).trans (tsupport_mul_subset_left (f := η) (g := u))) h
      rw [hv0, zero_pow two_ne_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_v]
    have hI_Δu : IntegrableOn (fun x ↦ (Δ u x) ^ 2) (ball x₀ r₃) :=
      ((((hu4.of_le (by norm_num)).continuousOn_laplacian isOpen_ball).pow 2).mono hr3_cl
        ).integrableOn_compact (isCompact_closedBall x₀ r₃) |>.mono_set ball_subset_closedBall
    have hI_gu : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2) (ball x₀ r₃) := by
      have hcg : ContinuousOn (fun y ↦ ‖∇ u y‖ ^ 2) (ball x₀ R) :=
        (((hu4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).continuousOn_fderiv_of_isOpen
          isOpen_ball (by norm_num)).norm.pow 2).congr fun y _ ↦ by
            change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u y)‖ ^ 2 = ‖fderiv ℝ u y‖ ^ 2
            rw [LinearIsometryEquiv.norm_map]
      exact (hcg.mono hr3_cl).integrableOn_compact (isCompact_closedBall x₀ r₃)
        |>.mono_set ball_subset_closedBall
    have hI_u2 : IntegrableOn (fun x ↦ (u x) ^ 2) (ball x₀ r₃) :=
      ((hu4.continuousOn.pow 2).mono hr3_cl).integrableOn_compact
        (isCompact_closedBall x₀ r₃) |>.mono_set ball_subset_closedBall
    have hI_Δv : IntegrableOn (fun x ↦ (Δ v x) ^ 2) (ball x₀ r₃) :=
      (((hv_cd.of_le (by norm_num)).continuous_laplacian.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_pow_two hv_cs.laplacian)).integrableOn
    have hpt : ∀ x ∈ ball x₀ r₃, (Δ v x) ^ 2 ≤
        3 * (Δ u x) ^ 2 + 12 * G_η ^ 2 * ‖∇ u x‖ ^ 2 + 3 * D_η ^ 2 * (u x) ^ 2 := by
      intro x hx
      have hΔv_eq : Δ v x = η x * Δ u x + 2 * ⟪∇ η x, ∇ u x⟫_ℝ + u x * Δ η x :=
        (hη_cd.contDiffAt.of_le (by simp)).laplacian_fun_mul
          ((hu4.contDiffAt (isOpen_ball.mem_nhds
            (ball_subset_ball hr₃R.le hx))).of_le (by norm_num))
      have hη01 := hη_rng (mem_range_self x)
      have hη2 : η x ^ 2 ≤ 1 := by nlinarith [hη01.1, hη01.2]
      have hcs : (⟪∇ η x, ∇ u x⟫_ℝ) ^ 2 ≤ G_η ^ 2 * ‖∇ u x‖ ^ 2 := by
        have h1 : |⟪∇ η x, ∇ u x⟫_ℝ| ≤ G_η * ‖∇ u x‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hη_g x) (norm_nonneg _))
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hΔη2 : (Δ η x) ^ 2 ≤ D_η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη_Δ x) 2
      rw [hΔv_eq]
      nlinarith [sq_nonneg (η x * Δ u x - 2 * ⟪∇ η x, ∇ u x⟫_ℝ),
        sq_nonneg (2 * ⟪∇ η x, ∇ u x⟫_ℝ - u x * Δ η x),
        sq_nonneg (u x * Δ η x - η x * Δ u x), sq_nonneg (Δ u x), sq_nonneg (u x)]
    have hI_rhs := ((hI_Δu.const_mul 3).fun_add (hI_gu.const_mul (12 * G_η ^ 2))).fun_add
      (hI_u2.const_mul (3 * D_η ^ 2))
    have hint := setIntegral_mono_on hI_Δv hI_rhs measurableSet_ball hpt
    rw [integral_add ((hI_Δu.const_mul 3).fun_add (hI_gu.const_mul (12 * G_η ^ 2)))
        (hI_u2.const_mul (3 * D_η ^ 2)),
      integral_add (hI_Δu.const_mul 3) (hI_gu.const_mul (12 * G_η ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hint
    have hu2_r3 : ∫ x in ball x₀ r₃, (u x) ^ 2 ≤ M ^ 2 * volR := by
      have hle := setIntegral_le_mul_vol (fun x ↦ (u x) ^ 2) (M ^ 2) measure_ball_lt_top
        fun x hx ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (u x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (huM x (ball_subset_ball hr₃R.le hx)) 2
      have htr : volume (ball x₀ R) = volume (ball (0 : E) R) := by
        simpa using Measure.addHaar_ball_center (volume : Measure E) x₀ R
      have hvr : (volume (ball x₀ r₃)).toReal ≤ volR :=
        ENNReal.toReal_mono (htr ▸ measure_ball_lt_top.ne)
          ((measure_mono (ball_subset_ball hr₃R.le)).trans_eq htr)
      exact hle.trans (mul_le_mul_of_nonneg_left hvr (sq_nonneg M))
    have hG2_nn : 0 ≤ 12 * G_η ^ 2 := by positivity
    have hD2_nn : 0 ≤ 3 * D_η ^ 2 := by positivity
    nlinarith [hint, hΔ_L2, hg_L2, hu2_r3]
  have hD2_memLp : MemLp (iteratedFDeriv ℝ 2 u) 2 (volume.restrict (ball x₀ r₂)) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv (hu4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
      isOpen_ball le_rfl).mono hr2_cl).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall x₀ r₂) measurableSet_ball ball_subset_closedBall 2
  have hnorm_sq_pt : ∀ x ∈ ball x₀ r₂, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ≤
      ((n : ℝ) + 1) ^ 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 := by
    intro x hx
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu4.contDiffAt (isOpen_ball.mem_nhds (hr2_cl (ball_subset_closedBall hx)))
        ).hasFDerivAt_fderiv (by norm_num)).differentiableAt
    have hnorm2 : ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 = ‖fderiv ℝ (fderiv ℝ u) x‖ ^ 2 := by
      rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ) u x,
        LinearIsometryEquiv.norm_map]
    have h1 := (fderiv ℝ (fderiv ℝ u) x).opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis b
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h1
    have h2 : ∑ i : Fin (n + 1), ‖fderiv ℝ (fderiv ℝ u) x (b i)‖ ^ 2 ≤
        ((n : ℝ) + 1) * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi :=
        (fderiv ℝ (fderiv ℝ u) x (b i)).opNorm_sq_le_card_mul_sum_norm_apply_sq_orthonormalBasis b
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hi
      refine hi.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, TauCeti.fderiv_clm_apply_const_apply hdiff_fd]
    calc ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 = ‖fderiv ℝ (fderiv ℝ u) x‖ ^ 2 := hnorm2
      _ ≤ ((n : ℝ) + 1) * ∑ i, ‖fderiv ℝ (fderiv ℝ u) x (b i)‖ ^ 2 := h1
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * ∑ i, ∑ j,
            (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2) := by gcongr
      _ = ((n : ℝ) + 1) ^ 2 * ∑ i, ∑ j,
            (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2 := by ring
  have hI_sum : IntegrableOn (fun x ↦ ∑ i, ∑ j,
      (fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)) ^ 2) (ball x₀ r₂) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
      have hcd1 : ContDiffOn ℝ 3 (fun y ↦ fderiv ℝ u y (b j)) (ball x₀ R) :=
        (hu4.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
      have hcd2 : ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i))
          (ball x₀ R) :=
        (hcd1.fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
      exact ((hcd2.continuousOn.pow 2).mono hr2_cl).integrableOn_compact
        (isCompact_closedBall x₀ r₂) |>.mono_set ball_subset_closedBall
  have hD2_int_le : ∫ x in ball x₀ r₂, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 ≤
      (((n : ℝ) + 1) ^ 2 * (3 * C_sq + 12 * G_η ^ 2 * C_sq + 3 * D_η ^ 2 * volR)) * M ^ 2 := by
    have h1 := setIntegral_mono_on (hD2_memLp.integrable_norm_pow two_ne_zero)
      (hI_sum.const_mul (((n : ℝ) + 1) ^ 2)) measurableSet_ball hnorm_sq_pt
    rw [integral_const_mul] at h1
    exact h1.trans <|
      (mul_le_mul_of_nonneg_left (h_entry_sq.trans hΔv_le) (by positivity)).trans_eq (by ring)
  rw [hD2_memLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∫ x in ball x₀ r₂, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2)
      ≤ Real.sqrt ((((n : ℝ) + 1) ^ 2 *
          (3 * C_sq + 12 * G_η ^ 2 * C_sq + 3 * D_η ^ 2 * volR)) * M ^ 2) :=
        Real.sqrt_le_sqrt hD2_int_le
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0]

/-- **Quantitative interior biharmonic `C^{2, α}` estimate.**
For every dimension `n : ℕ` and radii `0 < r < R`, there exist an exponent `α : ℝ≥0`
(`0 < α ∧ α < 1`) and a constant `C > 0` such that for every center `x₀ : ℝ^{n+1}`, every
`M₀, M₄ ≥ 0`, and every `u ∈ C⁴(ball x₀ R)` with `|u| ≤ M₀` and `|biharmonic u| ≤ M₄` on
`ball x₀ R`, one has `‖iteratedFDeriv ℝ k u x‖ ≤ C * (M₀ + M₄)` for all `k ≤ 2` and
`x ∈ closedBall x₀ r`, and `HolderOnWith (C * (M₀ + M₄)).toNNReal α (iteratedFDeriv ℝ 2 u)
(closedBall x₀ r)`. -/
theorem exists_biharmonic_interior_c2_holder_estimate (n : ℕ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {M₀ M₄ : ℝ}, 0 ≤ M₀ → 0 ≤ M₄ →
        ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
          ContDiffOn ℝ 4 u (ball x₀ R) →
          (∀ x ∈ ball x₀ R, |u x| ≤ M₀) →
          (∀ x ∈ ball x₀ R, |biharmonic u x| ≤ M₄) →
          (∀ k ≤ 2, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ k u x‖ ≤ C * (M₀ + M₄)) ∧
          HolderOnWith (C * (M₀ + M₄)).toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall x₀ r) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let δ : ℝ := (R - r) / 6
  have hδ : 0 < δ := by positivity
  let r₁ : ℝ := r + δ; let r₂ : ℝ := r + 2 * δ; let r₃ : ℝ := r + 3 * δ
  let r₄ : ℝ := r + 4 * δ; let r₅ : ℝ := r + 5 * δ
  obtain ⟨c_cut, hc_cut0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  obtain ⟨α₀, C_DG, hα₀, hα₀1, hC_DG, hDG⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp
      (ι := Fin (n + 1)) (mu := volume) (lam := 1) (Lam := 1) (r := (n + 2 : ℝ≥0))
      (by exact_mod_cast (show 1 < n + 2 by omega))
      (by simp only [Fintype.card_fin]; push_cast; linarith)
  let α : ℝ≥0 := min α₀ (1 / 2 : ℝ≥0)
  have hα : 0 < α := lt_min hα₀ (by norm_num)
  have hα1 : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hα_le : α ≤ α₀ := min_le_left _ _
  obtain ⟨C_Sch, hC_Sch0, hSch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_of_laplacian (n := n) hα hα1
  let G₁ : ℝ := c_cut / δ
  let D₂ : ℝ := ((n : ℝ) + 1) * (c_cut / δ ^ 2)
  let G_η : ℝ := 2 * c_cut / (r₃ - r₂)
  let D_η : ℝ := ((n : ℝ) + 1) * (4 * c_cut / (r₃ - r₂) ^ 2)
  have hG₁ : 0 ≤ G₁ := by positivity
  let volR : ℝ := (volume (ball (0 : E) R)).toReal
  let K₁ : ℝ := 64 * G₁ ^ 2
  let B₂ : ℝ := 4 * D₂ + 12 * G₁ ^ 2
  let C_u_cacc : ℝ := 5 * (4 * K₁ ^ 2 + 4 * K₁ * G₁ ^ 2 + B₂ ^ 2) + 4 * G₁ ^ 2 + 4
  let C_cacc_sq : ℝ := (5 + C_u_cacc) * volR
  have hC_cacc_sq : 0 ≤ C_cacc_sq := by positivity
  let C₁ : ℝ := Real.sqrt C_cacc_sq
  let C_hess_sq : ℝ := ((n : ℝ) + 1) ^ 2 *
    (3 * C_cacc_sq + 12 * G_η ^ 2 * C_cacc_sq + 3 * D_η ^ 2 * volR)
  let C₂ : ℝ := Real.sqrt C_hess_sq
  let r_lp : ℝ≥0 := (n + 2 : ℝ≥0)
  let vol_r₃_rpow : ℝ := volR ^ ((r_lp : ℝ)⁻¹)
  let C_DG_raw : ℝ := C_DG * (δ / 2) ^ (-(α₀ : ℝ)) *
    ((δ / 2) ^ (-(((n : ℝ) + 1) / 2)) * C₁ +
      (δ / 2) ^ (2 - ((n : ℝ) + 1) / (r_lp : ℝ)) * vol_r₃_rpow)
  let C_exp : ℝ := max (2 * r₂) 1 ^ ((α₀ : ℝ) - (α : ℝ))
  let C₃ : ℝ := C_exp * C_DG_raw
  let C₄ : ℝ := C_Sch * (C₃ + (δ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * C₂)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  let C_d1 : ℝ := 1 / ε + C₄ * ε ^ (1 + (α : ℝ))
  let C_d2 : ℝ := 2 / ε ^ 2 + 3 * C₄ * ε ^ (α : ℝ)
  let C : ℝ := max (max 1 C₄) (max C_d1 C_d2)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos ((le_max_left 1 C₄).trans (le_max_left _ _))
  refine ⟨α, C, hα, hα1, hC_pos, fun x₀ {M₀ M₄} hM₀ hM₄ {u} hu4 huM₀ hbihM₄ ↦ ?_⟩
  let M : ℝ := M₀ + M₄
  have hM0 : 0 ≤ M := by positivity
  have hvol_sub : ∀ {s : Set E}, s ⊆ ball x₀ R → (volume s).toReal ≤ volR := fun {s} hs ↦ by
    have htr : volume (ball x₀ R) = volume (ball (0 : E) R) := by
      simpa using Measure.addHaar_ball_center (volume : Measure E) x₀ R
    exact ENNReal.toReal_mono (htr ▸ measure_ball_lt_top.ne) ((measure_mono hs).trans_eq htr)
  obtain ⟨χ₀, hχ₀_cd, -, hχ₀_one, hχ₀_ts, -, -⟩ :=
    hcut x₀ (by positivity : 0 ≤ r₅) (show r₅ < r₅ + δ / 2 by linarith)
  have hχ₀_in : tsupport χ₀ ⊆ ball x₀ R := hχ₀_ts.trans (closedBall_subset_ball (by
    simp only [r₅, δ]; linarith))
  have hχ₀_cs : HasCompactSupport χ₀ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport χ₀) hχ₀_ts
  obtain ⟨ζ, hζ_cd, hζ_rng, hζ_one, hζ_ts, hζ_g_raw, hζ_h_raw⟩ :=
    hcut x₀ (by positivity : 0 ≤ r₃) (show r₃ < r₄ by simp only [r₃, r₄]; linarith)
  have hζ_cs : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ r₄).of_isClosed_subset (isClosed_tsupport ζ) hζ_ts
  let u₀ : E → ℝ := fun x ↦ χ₀ x * u x
  have hu₀_cd : ContDiff ℝ 4 u₀ :=
    hu4.contDiff_smul_of_tsupport_subset isOpen_ball (hχ₀_cd.contDiffOn.of_le (by simp)) hχ₀_in
  have hu₀_cs : HasCompactSupport u₀ := hχ₀_cs.mul_right
  have hu₀_ev : ∀ x ∈ ball x₀ r₅, u₀ =ᶠ[𝓝 x] u := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [u₀, hχ₀_one (ball_subset_closedBall hy), Pi.one_apply, one_mul]
  -- Step 1: Biharmonic Caccioppoli estimate on `ball x₀ r₃`
  have hcacc_r3 : (∫ x in ball x₀ r₃, (Δ u x) ^ 2) + (∫ x in ball x₀ r₃, ‖∇ u x‖ ^ 2) ≤
      C_cacc_sq * M ^ 2 := by
    have hglob := biharmonic_caccioppoli_global hG₁ hu₀_cd hu₀_cs hζ_cd hζ_cs
      (fun x ↦ hζ_rng (mem_range_self x))
      (fun x ↦ (hζ_g_raw x).trans_eq (by simp only [G₁, r₄, r₃]; ring_nf))
      (fun x ↦ abs_laplacian_cutoff_le (A := c_cut / δ ^ 2) hζ_cd
        (fun y ↦ (hζ_h_raw y).trans_eq (by simp only [r₄, r₃]; ring)) x)
    have hts_r5 : tsupport ζ ⊆ ball x₀ r₅ :=
      hζ_ts.trans (closedBall_subset_ball (by simp only [r₄, r₅]; linarith))
    have hts_R : tsupport ζ ⊆ ball x₀ R :=
      hζ_ts.trans (closedBall_subset_ball (by simp only [r₄, δ]; linarith))
    have hint_ub : ∫ x in tsupport ζ, |u₀ x * biharmonic u₀ x| ≤ M ^ 2 * volR := by
      have hle := setIntegral_le_mul_vol (fun x ↦ |u₀ x * biharmonic u₀ x|) (M ^ 2)
          hζ_cs.measure_lt_top fun x hx ↦ by
        have hev := hu₀_ev x (hts_r5 hx)
        have hbih_eq : biharmonic u₀ x = biharmonic u x := by
          rw [biharmonic_apply, biharmonic_apply]
          exact (laplacian_congr_nhds (laplacian_congr_nhds hev)).eq_of_nhds
        rw [abs_abs, hev.eq_of_nhds, hbih_eq, abs_mul]
        calc |u x| * |biharmonic u x| ≤ M₀ * M₄ :=
              mul_le_mul (huM₀ x (hts_R hx)) (hbihM₄ x (hts_R hx)) (abs_nonneg _) hM₀
          _ ≤ M * M := mul_le_mul (by linarith) (by linarith) hM₄ hM0
          _ = M ^ 2 := (sq M).symm
      exact hle.trans (mul_le_mul_of_nonneg_left (hvol_sub hts_R) (sq_nonneg M))
    have hint_u2 : ∫ x in tsupport ζ, (u₀ x) ^ 2 ≤ M ^ 2 * volR := by
      have hle := setIntegral_le_mul_vol (fun x ↦ (u₀ x) ^ 2) (M ^ 2)
          hζ_cs.measure_lt_top fun x hx ↦ by
        rw [abs_of_nonneg (sq_nonneg _), (hu₀_ev x (hts_r5 hx)).eq_of_nhds, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((huM₀ x (hts_R hx)).trans (by linarith)) 2
      exact hle.trans (mul_le_mul_of_nonneg_left (hvol_sub hts_R) (sq_nonneg M))
    have hΔ_le : ∫ x in ball x₀ r₃, (Δ u x) ^ 2 ≤ ∫ x, ζ x ^ 4 * (Δ u₀ x) ^ 2 := by
      have hcongr : EqOn (fun x ↦ (Δ u x) ^ 2) (fun x ↦ ζ x ^ 4 * (Δ u₀ x) ^ 2) (ball x₀ r₃) := by
        intro x hx; dsimp only
        have hev := hu₀_ev x (ball_subset_ball (by simp only [r₃, r₅]; linarith) hx)
        rw [hζ_one (ball_subset_closedBall hx), Pi.one_apply, one_pow, one_mul,
          (laplacian_congr_nhds hev).eq_of_nhds]
      rw [setIntegral_congr_fun measurableSet_ball hcongr]
      refine setIntegral_le_integral ?_ (ae_of_all _ fun _ ↦ by positivity)
      rw [show (fun x ↦ ζ x ^ 4 * (Δ u₀ x) ^ 2) = fun x ↦ (ζ x ^ 2 * ζ x ^ 2) * (Δ u₀ x) ^ 2 from
        funext fun x ↦ by ring]
      exact (((hζ_cd.continuous.pow 2).mul (hζ_cd.continuous.pow 2)).mul
        ((hu₀_cd.of_le (by norm_num)).continuous_laplacian.pow 2)).integrable_of_hasCompactSupport
        ((hasCompactSupport_pow_two hζ_cs).mul_right.mul_right)
    have hg_le : ∫ x in ball x₀ r₃, ‖∇ u x‖ ^ 2 ≤ ∫ x, ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2 := by
      have hcongr : EqOn (fun x ↦ ‖∇ u x‖ ^ 2) (fun x ↦ ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) (ball x₀ r₃) := by
        intro x hx; dsimp only
        have hev := hu₀_ev x (ball_subset_ball (by simp only [r₃, r₅]; linarith) hx)
        have hgrad_eq : ∇ u₀ x = ∇ u x := by
          change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u₀ x) =
            (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u x)
          rw [hev.fderiv_eq]
        rw [hζ_one (ball_subset_closedBall hx), Pi.one_apply, one_pow, one_mul, hgrad_eq]
      rw [setIntegral_congr_fun measurableSet_ball hcongr]
      refine setIntegral_le_integral ?_ (ae_of_all _ fun _ ↦ by positivity)
      exact ((hζ_cd.continuous.pow 2).mul
        ((hu₀_cd.gradient_right (m := 0) (by norm_num)).continuous.norm.pow 2)
        ).integrable_of_hasCompactSupport (hasCompactSupport_pow_two hζ_cs).mul_right
    calc (∫ x in ball x₀ r₃, (Δ u x) ^ 2) + (∫ x in ball x₀ r₃, ‖∇ u x‖ ^ 2)
        ≤ (∫ x, ζ x ^ 4 * (Δ u₀ x) ^ 2) + (∫ x, ζ x ^ 2 * ‖∇ u₀ x‖ ^ 2) := add_le_add hΔ_le hg_le
      _ ≤ 5 * (∫ x in tsupport ζ, |u₀ x * biharmonic u₀ x|) +
            C_u_cacc * ∫ x in tsupport ζ, (u₀ x) ^ 2 := hglob
      _ ≤ 5 * (M ^ 2 * volR) + C_u_cacc * (M ^ 2 * volR) :=
            add_le_add (mul_le_mul_of_nonneg_left hint_ub (by norm_num))
              (mul_le_mul_of_nonneg_left hint_u2 (by positivity))
      _ = C_cacc_sq * M ^ 2 := by simp only [C_cacc_sq]; ring
  have hΔ_L2_r3 : ∫ x in ball x₀ r₃, (Δ u x) ^ 2 ≤ C_cacc_sq * M ^ 2 := by
    have hnn : 0 ≤ ∫ x in ball x₀ r₃, ‖∇ u x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    linarith
  have hg_L2_r3 : ∫ x in ball x₀ r₃, ‖∇ u x‖ ^ 2 ≤ C_cacc_sq * M ^ 2 := by
    have hnn : 0 ≤ ∫ x in ball x₀ r₃, (Δ u x) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    linarith
  -- Step 2: L² Hessian bound on `ball x₀ r₂`
  have hD2_L2_r2 : (eLpNorm (iteratedFDeriv ℝ 2 u) 2 (volume.restrict (ball x₀ r₂))).toReal ≤
      C₂ * M :=
    eLpNorm_hessian_le_of_l2_laplacian_grad (by positivity : 0 < r₂)
      (by simp only [r₂, r₃]; linarith) (by simp only [r₃, δ]; linarith) hc_cut0 hcut hu4 hM0
      (fun x hx ↦ (huM₀ x hx).trans (by linarith)) hC_cacc_sq hΔ_L2_r3 hg_L2_r3
  -- Step 3: De Giorgi α-Hölder bound on `w = Δ u` on `closedBall x₀ r₂`
  have hw_holder_r2 : HolderOnWith (C₃ * M).toNNReal α (Δ u) (closedBall x₀ r₂) := by
    let Ω₃ : Opens E := ⟨ball x₀ r₃, isOpen_ball⟩
    have hr3_sub_r4 : closedBall x₀ r₃ ⊆ ball x₀ r₄ :=
      closedBall_subset_ball (by simp only [r₃, r₄]; linarith)
    have hr4_sub_R : ball x₀ r₄ ⊆ ball x₀ R := ball_subset_ball (by simp only [r₄, δ]; linarith)
    have hw_c2_r4 : ContDiffOn ℝ 2 (Δ u) (ball x₀ r₄) :=
      (contDiffOn_laplacian_two_of_four isOpen_ball hu4).mono hr4_sub_R
    obtain ⟨w_W1p, hw_val, -⟩ :=
      W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
        (Omega := Ω₃) (p := 2) isOpen_ball (hw_c2_r4.of_le one_le_two)
        (isCompact_closedBall x₀ r₃) ball_subset_closedBall hr3_sub_r4
    have hbih_c_R : ContinuousOn (biharmonic u) (ball x₀ R) := by
      rw [biharmonic_def]
      exact (contDiffOn_laplacian_two_of_four isOpen_ball hu4).continuousOn_laplacian isOpen_ball
    have hbih_memLp_2 : MemLp (Δ (Δ u)) 2 (volume.restrict (Ω₃ : Set E)) :=
      (hbih_c_R.mono (hr3_sub_r4.trans hr4_sub_R)).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall x₀ r₃) measurableSet_ball ball_subset_closedBall 2
    have hbih_neg_memLp : MemLp (fun x ↦ -biharmonic u x) r_lp (volume.restrict (Ω₃ : Set E)) :=
      (hbih_c_R.neg.mono (hr3_sub_r4.trans hr4_sub_R)).memLp_restrict_of_subset_isCompact
        (isCompact_closedBall x₀ r₃) measurableSet_ball ball_subset_closedBall r_lp
    have hw_weak : ∀ v_test : W1p0 volume Ω₃ 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 w_W1p
          (v_test : W1p volume Ω₃ 2) =
        ∫ x in Ω₃, (-biharmonic u x) * W1p.value (v_test : W1p volume Ω₃ 2) x :=
      energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
        (hw_c2_r4.mono (ball_subset_closedBall.trans hr3_sub_r4)) hw_val hbih_memLp_2
    have hcthick_r2 : cthickening (δ / 2) (closedBall x₀ r₂) ⊆ (Ω₃ : Set E) := by
      have h := cthickening_closedBall_subset_ball x₀ (by positivity : 0 ≤ r₂) hδ
      rwa [show r₂ + δ = r₃ by simp only [r₂, r₃]; ring] at h
    have hDG_app := hDG (K := closedBall x₀ r₂) (R := δ / 2)
      (uniformlyEllipticOn_const_one_one _) aestronglyMeasurable_const
      hbih_neg_memLp hw_weak (half_pos hδ) hcthick_r2
    have hprec_eq : EqOn (preciseRepresentative volume (W1p.value w_W1p)) (Δ u) (ball x₀ r₃) :=
      eqOn_preciseRepresentative_of_continuousOn isOpen_ball
        (Lp.locallyIntegrableOn (W1p.value w_W1p) Fact.out) hw_val
        (hw_c2_r4.continuousOn.mono (ball_subset_closedBall.trans hr3_sub_r4))
    have hDG_Δu : HolderOnWith _ α₀ (Δ u) (closedBall x₀ r₂) :=
      holderOnWith_congr_eqOn hDG_app
        (hprec_eq.symm.mono (closedBall_subset_ball (by simp only [r₂, r₃]; linarith)))
    have hsqrt_w : Real.sqrt (∫ y in Ω₃, W1p.value w_W1p y ^ 2) ≤ C₁ * M := by
      have hw_sq_eq : ∫ y in Ω₃, W1p.value w_W1p y ^ 2 = ∫ y in ball x₀ r₃, (Δ u y) ^ 2 := by
        refine integral_congr_ae ?_; filter_upwards [hw_val] with y hy; rw [hy]
      rw [hw_sq_eq]
      exact (Real.sqrt_le_sqrt hΔ_L2_r3).trans_eq
        (by rw [Real.sqrt_mul hC_cacc_sq, Real.sqrt_sq hM0])
    have heLp_f : (eLpNorm (fun x ↦ -biharmonic u x) r_lp (volume.restrict (Ω₃ : Set E))).toReal ≤
        vol_r₃_rpow * M := by
      have hae : ∀ᵐ x ∂volume.restrict (Ω₃ : Set E), ‖-biharmonic u x‖ ≤ M :=
        ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
          rw [norm_neg, Real.norm_eq_abs]
          exact (hbihM₄ x (hr4_sub_R (hr3_sub_r4 (ball_subset_closedBall hx)))).trans (by linarith)
      have h1 := eLpNorm_le_of_ae_bound (p := (r_lp : ℝ≥0∞))
        hbih_neg_memLp.aestronglyMeasurable hae
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne))
        ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
        ENNReal.toReal_ofReal hM0, ENNReal.coe_toReal] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ENNReal.toReal_nonneg
          (hvol_sub ((ball_subset_closedBall.trans hr3_sub_r4).trans hr4_sub_R))
          (by positivity)) hM0)
    have hconst_DG : C_DG * (δ / 2) ^ (-(α₀ : ℝ)) *
        ((δ / 2) ^ (-(Fintype.card (Fin (n + 1)) : ℝ) / 2) *
          Real.sqrt (∫ y in Ω₃, W1p.value w_W1p y ^ 2) +
          (δ / 2) ^ (2 - (Fintype.card (Fin (n + 1)) : ℝ) / (r_lp : ℝ)) *
            (eLpNorm (fun x ↦ -biharmonic u x) r_lp (volume.restrict (Ω₃ : Set E))).toReal / 1) ≤
        C_DG_raw * M := by
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, div_one, neg_div]
      have hsum_le : (δ / 2) ^ (-(((n : ℝ) + 1) / 2)) *
            Real.sqrt (∫ y in Ω₃, W1p.value w_W1p y ^ 2) +
          (δ / 2) ^ (2 - ((n : ℝ) + 1) / (r_lp : ℝ)) *
            (eLpNorm (fun x ↦ -biharmonic u x) r_lp (volume.restrict (Ω₃ : Set E))).toReal ≤
          ((δ / 2) ^ (-(((n : ℝ) + 1) / 2)) * C₁ +
            (δ / 2) ^ (2 - ((n : ℝ) + 1) / (r_lp : ℝ)) * vol_r₃_rpow) * M := by
        have h_a := mul_le_mul_of_nonneg_left hsqrt_w
          (by positivity : 0 ≤ (δ / 2) ^ (-(((n : ℝ) + 1) / 2)))
        have h_b := mul_le_mul_of_nonneg_left heLp_f
          (by positivity : 0 ≤ (δ / 2) ^ (2 - ((n : ℝ) + 1) / (r_lp : ℝ)))
        linarith
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by simp only [C_DG_raw]; ring)
    refine (holderOnWith_mono_exp_closedBall (by positivity : 0 < r₂) hα₀ hα_le
      (hDG_Δu.mono_const (Real.toNNReal_mono hconst_DG))).mono_const ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq (by simp only [C₃, C_exp]; ring)
  -- Step 4: Interior Schauder estimate on `closedBall x₀ r₁` and Taylor interpolation
  have hcthick_r1 : cthickening (δ / 2) (closedBall x₀ r₁) ⊆ ball x₀ r₂ := by
    have h := cthickening_closedBall_subset_ball x₀ (by positivity : 0 ≤ r₁) hδ
    rwa [show r₁ + δ = r₂ by simp only [r₁, r₂]; ring] at h
  have hthick_r1 : thickening (δ / 2) (closedBall x₀ r₁) ⊆ ball x₀ r₂ :=
    (thickening_subset_cthickening _ _).trans hcthick_r1
  have hSch_app := hSch (U := ball x₀ r₂) (S := closedBall x₀ r₁) (u := u)
    (K := (C₃ * M).toNNReal) (R := δ / 2)
    isOpen_ball ((hu4.of_le (by norm_num)).mono (ball_subset_ball (by simp only [r₂, δ]; linarith)))
    isBounded_closedBall (half_pos hδ) hcthick_r1
    (hw_holder_r2.mono (hthick_r1.trans ball_subset_closedBall))
  have heLp_thick : (eLpNorm (iteratedFDeriv ℝ 2 u) 2
      (volume.restrict (thickening (δ / 2) (closedBall x₀ r₁)))).toReal ≤ C₂ * M := by
    have hD2_memLp : MemLp (iteratedFDeriv ℝ 2 u) 2 (volume.restrict (ball x₀ r₂)) :=
      ((ContinuousOn.continuousOn_iteratedFDeriv (hu4.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4))
        isOpen_ball le_rfl).mono (closedBall_subset_ball (by simp only [r₂, δ]; linarith))
        ).memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ r₂) measurableSet_ball
          ball_subset_closedBall 2
    exact (ENNReal.toReal_mono hD2_memLp.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hthick_r1 le_rfl))).trans hD2_L2_r2
  have hD2_holder_r1 : HolderOnWith (C₄ * M).toNNReal α (iteratedFDeriv ℝ 2 u)
      (closedBall x₀ r₁) := by
    refine hSch_app.mono_const (Real.toNNReal_mono ?_)
    rw [Real.coe_toNNReal _ (by positivity)]
    have h1 : (C₃ * M + (δ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) *
          (eLpNorm (iteratedFDeriv ℝ 2 u) 2
            (volume.restrict (thickening (δ / 2) (closedBall x₀ r₁)))).toReal) ≤
        (C₃ + (δ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))) * C₂) * M := by
      have hm := mul_le_mul_of_nonneg_left heLp_thick
        (by positivity : 0 ≤ (δ / 2) ^ (-(((n : ℝ) + 1) / 2 + (α : ℝ))))
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hC_Sch0).trans_eq (by simp only [C₄]; ring)
  have hD2_holder_r : HolderOnWith (C * M).toNNReal α (iteratedFDeriv ℝ 2 u)
      (closedBall x₀ r) :=
    (hD2_holder_r1.mono (closedBall_subset_closedBall (by simp only [r₁]; linarith))).mono_const
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_right
        ((le_max_right 1 C₄).trans (le_max_left _ _)) hM0))
  refine ⟨fun k hk x hx ↦ ?_, hD2_holder_r⟩
  have hr1_R : closedBall x₀ r₁ ⊆ ball x₀ R :=
    closedBall_subset_ball (by simp only [r₁, δ]; linarith)
  have hu_bdd_r1 : ∀ y ∈ closedBall x₀ r₁, ‖u y‖ ≤ M := fun y hy ↦ by
    rw [Real.norm_eq_abs]; exact (huM₀ y (hr1_R hy)).trans (by linarith)
  have hball_2ε : closedBall x (2 * ε) ⊆ closedBall x₀ r₁ := fun z hz ↦ by
    rw [mem_closedBall] at hz hx ⊢
    have h2ε : 2 * ε = δ := by simp only [ε]; ring
    linarith [dist_triangle z x x₀, h2ε]
  interval_cases k
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    calc |u x| ≤ M₀ :=
          huM₀ x (hr1_R (closedBall_subset_closedBall (by simp only [r₁]; linarith) hx))
      _ ≤ 1 * M := by linarith
      _ ≤ C * M := mul_le_mul_of_nonneg_right ((le_max_left 1 C₄).trans (le_max_left _ _)) hM0
  · rw [norm_iteratedFDeriv_one]
    have hd1 := hD2_holder_r1.norm_fderiv_le_of_contDiffOn isOpen_ball
      (hu4.of_le (by norm_num)) hr1_R hu_bdd_r1 hε
      ((closedBall_subset_closedBall (by linarith)).trans hball_2ε)
    rw [Real.coe_toNNReal _ (by positivity)] at hd1
    calc ‖fderiv ℝ u x‖ ≤ M / ε + C₄ * M * ε ^ (1 + (α : ℝ)) := hd1
      _ = C_d1 * M := by simp only [C_d1]; ring
      _ ≤ C * M :=
          mul_le_mul_of_nonneg_right ((le_max_left C_d1 C_d2).trans (le_max_right _ _)) hM0
  · have hd2 := hD2_holder_r1.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball
      (hu4.of_le (by norm_num)) hr1_R hu_bdd_r1 hε hball_2ε
    rw [Real.coe_toNNReal _ (by positivity)] at hd2
    calc ‖iteratedFDeriv ℝ 2 u x‖ ≤ 2 * M / ε ^ 2 + 3 * (C₄ * M) * ε ^ (α : ℝ) := hd2
      _ = C_d2 * M := by simp only [C_d2]; ring
      _ ≤ C * M :=
          mul_le_mul_of_nonneg_right ((le_max_right C_d1 C_d2).trans (le_max_right _ _)) hM0

end QuantitativeEstimate

/-! ### 2. Sequential `C²` and Locally Uniform `C⁴` Biharmonic Compactness -/

section Compactness

private lemma exists_subseq_tendstoUniformlyOn_of_holder
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    {K : Set X} (hK : IsCompact K) {α : ℝ≥0} (hα : 0 < α) {M : ℝ} {H : ℝ≥0}
    {f : ℕ → X → Y}
    (hbdd : ∀ k, ∀ x ∈ K, ‖f k x‖ ≤ M)
    (hhol : ∀ k, HolderOnWith H α (f k) K) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont_sub (k : ℕ) : Continuous (fun x : K ↦ f k x.1) :=
    ((hhol k).continuousOn hα).comp_continuous continuous_subtype_val fun x ↦ x.2
  let F : ℕ → BoundedContinuousFunction K Y := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K ↦ f k x.1, hcont_sub k⟩
  have hcomp_cl : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) (max M 0))
      (isCompact_closedBall _ _) (range F) ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hbdd k x.1 x.2).trans (le_max_left M 0))
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ (H : ℝ) * t ^ (α : ℝ)) ?_ _ ?_
      · have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα
        simpa [Real.zero_rpow hα_pos.ne'] using
          tendsto_const_nhds.mul
            (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα_pos.le)).tendsto
      · rintro x y ⟨_, k, rfl⟩
        exact (holderOnWith_iff_dist_le.mp (hhol k)) x.1 x.2 y.1 y.2
  obtain ⟨g_bcf, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  let g : X → Y := fun x ↦ if hx : x ∈ K then g_bcf ⟨x, hx⟩ else 0
  have hg_eq : ∀ x (hx : x ∈ K), g x = g_bcf ⟨x, hx⟩ := fun x hx ↦ by simp [g, hx]
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict g = g_bcf := funext fun x ↦ hg_eq x.1 x.2
    rw [heq]; exact g_bcf.continuous
  have hunif : TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_lim) ε hε
    filter_upwards [eventually_ge_atTop N] with k hk x hx
    rw [dist_comm, hg_eq x hx]
    exact (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : K)).trans_lt (hN k hk)
  exact ⟨φ, g, hφ_mono, hg_cont, hunif⟩

private lemma finiteDimensional_continuousMultilinearMap {n : ℕ} :
    ∀ k : ℕ, FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1)) [×k]→L[ℝ] ℝ)
  | 0 =>
      (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ
        ).symm.toLinearEquiv.finiteDimensional
  | k + 1 =>
      have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1)) [×k]→L[ℝ] ℝ) :=
        finiteDimensional_continuousMultilinearMap k
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin (n + 1))) ℝ
        ).symm.toLinearEquiv.finiteDimensional

private lemma properSpace_continuousMultilinearMap {n : ℕ} (k : ℕ) :
    ProperSpace (EuclideanSpace ℝ (Fin (n + 1)) [×k]→L[ℝ] ℝ) := by
  have := finiteDimensional_continuousMultilinearMap (n := n) k
  exact FiniteDimensional.proper ℝ _

private lemma contDiffOn_two_of_tendstoUniformlyOn {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hV : IsOpen V)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {L₁ : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    {L₂ : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) [×2]→L[ℝ] ℝ)}
    (hu_cd : ∀ j, ContDiffOn ℝ 2 (uSeq j) V)
    (h0 : TendstoUniformlyOn uSeq u atTop V)
    (h1 : TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq j)) L₁ atTop V)
    (h2 : TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq j)) L₂ atTop V) :
    ContDiffOn ℝ 2 u V ∧
      TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq j)) (fderiv ℝ u) atTop V ∧
      TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq j))
        (iteratedFDeriv ℝ 2 u) atTop V := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let cur2 := continuousMultilinearCurryFin2 ℝ E ℝ
  have hL2_cont : ContinuousOn L₂ V :=
    h2.continuousOn (Frequently.of_forall fun j ↦
      ContinuousOn.continuousOn_iteratedFDeriv (hu_cd j) hV le_rfl)
  have hfd1 : ∀ x ∈ V, HasFDerivAt u (L₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hV h1
      (fun j y hy ↦ ((hu_cd j).contDiffAt (hV.mem_nhds hy)).differentiableAt
        (by norm_num) |>.hasFDerivAt)
      (fun y hy ↦ h0.tendsto_at hy) hx
  have h1_eq : EqOn (fderiv ℝ u) L₁ V := fun x hx ↦ (hfd1 x hx).fderiv
  have h1' : TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq j)) (fderiv ℝ u) atTop V :=
    h1.congr_right fun x hx ↦ (h1_eq hx).symm
  have hfd2_lim : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (uSeq j)))
      (fun x ↦ cur2 (L₂ x)) atTop V :=
    (cur2.isometry.uniformContinuous.comp_tendstoUniformlyOn h2).congr
      (Eventually.of_forall fun j x _ ↦
        continuousMultilinearCurryFin2_iteratedFDeriv_two (uSeq j) x)
  have hfd2 : ∀ x ∈ V, HasFDerivAt (fderiv ℝ u) (cur2 (L₂ x)) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn hV hfd2_lim
      (fun j y hy ↦ ((((hu_cd j).fderiv_of_isOpen hV (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hV.mem_nhds hy)).hasFDerivAt)
      (fun y hy ↦ h1'.tendsto_at hy) hx
  have h2_eq : ∀ x ∈ V, iteratedFDeriv ℝ 2 u x = L₂ x := fun x hx ↦ by
    have heq : cur2 (iteratedFDeriv ℝ 2 u x) = cur2 (L₂ x) := by
      rw [continuousMultilinearCurryFin2_iteratedFDeriv_two, (hfd2 x hx).fderiv]
    exact cur2.injective heq
  have h2' : TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq j))
      (iteratedFDeriv ℝ 2 u) atTop V :=
    h2.congr_right fun x hx ↦ (h2_eq x hx).symm
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ u) V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun x hx ↦ (hfd2 x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact (cur2.continuous.comp_continuousOn hL2_cont).congr fun x hx ↦ (hfd2 x hx).fderiv
  have hu_c2 : ContDiffOn ℝ 2 u V := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hV]
    exact ⟨fun x hx ↦ (hfd1 x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hfd_c1⟩
  exact ⟨hu_c2, h1', h2'⟩

private lemma tendstoUniformlyOn_laplacian_of_tendstoUniformlyOn_iteratedFDeriv_two {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (h2 : TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq j)) (iteratedFDeriv ℝ 2 u) atTop s) :
    TendstoUniformlyOn (fun j ↦ Δ (uSeq j)) (Δ u) atTop s := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
  exact ((L.uniformContinuous.comp_tendstoUniformlyOn h2).congr
    (Eventually.of_forall fun j x _ ↦ (laplacian_eq_traceL_iteratedFDeriv (uSeq j) x).symm)
    ).congr_right fun x _ ↦ (laplacian_eq_traceL_iteratedFDeriv u x).symm

private lemma holderOnWith_one_of_norm_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : E} {r R B : ℝ} (hrR : r < R) (hB0 : 0 ≤ B) {f : E → F}
    (hf : DifferentiableOn ℝ f (ball x₀ R))
    (hbd : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ f x‖ ≤ B) :
    HolderOnWith B.toNNReal 1 f (closedBall x₀ r) := by
  rw [holderOnWith_one]
  refine (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx ↦ hf.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hx)))
    fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hB0]
  exact hbd x hx

private lemma extract_c1_raw_subseq {n : ℕ}
    {r' R : ℝ} (hr'R : r' < R)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {B : ℝ} (hB0 : 0 ≤ B)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu4 : ∀ j, ContDiffOn ℝ 4 (uSeq j) (ball x₀ R))
    (hbd : ∀ j, ∀ k ≤ 2, ∀ x ∈ closedBall x₀ r', ‖iteratedFDeriv ℝ k (uSeq j) x‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (L₁ : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)),
      StrictMono φ ∧
      TendstoUniformlyOn (fun j ↦ uSeq (φ j)) u atTop (closedBall x₀ r') ∧
      TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq (φ j))) L₁ atTop (closedBall x₀ r') := by
  have hK' : IsCompact (closedBall x₀ r') := isCompact_closedBall x₀ r'
  have hLip0 : ∀ j, HolderOnWith B.toNNReal 1 (uSeq j) (closedBall x₀ r') := fun j ↦
    holderOnWith_one_of_norm_fderiv_le hr'R hB0
      ((hu4 j).differentiableOn (by norm_num)) fun x hx ↦
        (norm_iteratedFDeriv_one (𝕜 := ℝ) (f := uSeq j) (x := x)).symm ▸ hbd j 1 (by omega) x hx
  have hLip1 : ∀ j, HolderOnWith B.toNNReal 1 (fderiv ℝ (uSeq j)) (closedBall x₀ r') := fun j ↦
    holderOnWith_one_of_norm_fderiv_le hr'R hB0
      (((hu4 j).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn one_ne_zero)
      fun x hx ↦ by
        rw [← norm_iteratedFDeriv_one (f := fderiv ℝ (uSeq j)), norm_iteratedFDeriv_fderiv]
        exact hbd j 2 le_rfl x hx
  obtain ⟨φ₀, u, hφ₀, -, hu_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holder (Y := ℝ) hK' one_pos
      (fun j x hx ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hbd j 0 (by omega) x hx)
      hLip0
  obtain ⟨φ₁, L₁, hφ₁, -, hL1_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holder
      (Y := EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) hK' one_pos
      (fun j x hx ↦ by
        simpa only [norm_iteratedFDeriv_one] using hbd (φ₀ j) 1 (by omega) x hx)
      (fun j ↦ hLip1 (φ₀ j))
  exact ⟨φ₀ ∘ φ₁, u, L₁, hφ₀.comp hφ₁,
    fun U hU ↦ hφ₁.tendsto_atTop.eventually (hu_lim U hU), hL1_lim⟩

private lemma extract_d2_subseq {n : ℕ} {r' : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {B : ℝ} {α : ℝ≥0} (hα : 0 < α)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hbd2 : ∀ j, ∀ x ∈ closedBall x₀ r', ‖iteratedFDeriv ℝ 2 (uSeq j) x‖ ≤ B)
    (hhol2 : ∀ j, HolderOnWith B.toNNReal α (iteratedFDeriv ℝ 2 (uSeq j)) (closedBall x₀ r')) :
    ∃ (φ : ℕ → ℕ)
      (L₂ : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) [×2]→L[ℝ] ℝ)),
      StrictMono φ ∧
      TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq (φ j))) L₂
        atTop (closedBall x₀ r') := by
  have _ : ProperSpace (EuclideanSpace ℝ (Fin (n + 1)) [×2]→L[ℝ] ℝ) :=
    properSpace_continuousMultilinearMap 2
  obtain ⟨φ, L₂, hφ, -, hL2⟩ :=
    exists_subseq_tendstoUniformlyOn_of_holder
      (Y := EuclideanSpace ℝ (Fin (n + 1)) [×2]→L[ℝ] ℝ) (isCompact_closedBall x₀ r') hα hbd2 hhol2
  exact ⟨φ, L₂, hφ, hL2⟩

private lemma extract_c2_subseq_of_c2_holder_bounds {n : ℕ}
    {r r' R : ℝ} (hrr' : r < r') (hr'R : r' < R)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {B : ℝ} (hB0 : 0 ≤ B) {α : ℝ≥0} (hα : 0 < α)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu4 : ∀ j, ContDiffOn ℝ 4 (uSeq j) (ball x₀ R))
    (hbd : ∀ j, (∀ k ≤ 2, ∀ x ∈ closedBall x₀ r', ‖iteratedFDeriv ℝ k (uSeq j) x‖ ≤ B) ∧
      HolderOnWith B.toNNReal α (iteratedFDeriv ℝ 2 (uSeq j)) (closedBall x₀ r')) :
    ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      StrictMono φ ∧
      ContDiffOn ℝ 2 u (ball x₀ r') ∧
      TendstoUniformlyOn (fun j ↦ uSeq (φ j)) u atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq (φ j))) (fderiv ℝ u) atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq (φ j)))
        (iteratedFDeriv ℝ 2 u) atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun j ↦ Δ (uSeq (φ j))) (Δ u) atTop (closedBall x₀ r) := by
  obtain ⟨φ₁, u, L₁, hφ₁, h0_K', h1_K'⟩ :=
    extract_c1_raw_subseq hr'R x₀ hB0 hu4 (fun j ↦ (hbd j).1)
  obtain ⟨φ₂, L₂, hφ₂, h2_K'⟩ :=
    extract_d2_subseq x₀ hα (fun j ↦ (hbd (φ₁ j)).1 2 le_rfl) (fun j ↦ (hbd (φ₁ j)).2)
  have h0_sub : TendstoUniformlyOn (fun j ↦ uSeq (φ₁ (φ₂ j))) u atTop (closedBall x₀ r') :=
    fun U hU ↦ hφ₂.tendsto_atTop.eventually (h0_K' U hU)
  have h1_sub : TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq (φ₁ (φ₂ j)))) L₁
      atTop (closedBall x₀ r') :=
    fun U hU ↦ hφ₂.tendsto_atTop.eventually (h1_K' U hU)
  obtain ⟨hu_c2, h1_ball, h2_ball⟩ := contDiffOn_two_of_tendstoUniformlyOn isOpen_ball
    (fun j ↦ ((hu4 (φ₁ (φ₂ j))).of_le (by norm_num)).mono (ball_subset_ball hr'R.le))
    (h0_sub.mono ball_subset_closedBall)
    (h1_sub.mono ball_subset_closedBall)
    (h2_K'.mono ball_subset_closedBall)
  have hsub_ball : closedBall x₀ r ⊆ ball x₀ r' := closedBall_subset_ball hrr'
  have hΔ_lim : TendstoUniformlyOn (fun j ↦ Δ (uSeq (φ₁ (φ₂ j)))) (Δ u) atTop (closedBall x₀ r) :=
    tendstoUniformlyOn_laplacian_of_tendstoUniformlyOn_iteratedFDeriv_two (h2_ball.mono hsub_ball)
  exact ⟨φ₁ ∘ φ₂, u, hφ₁.comp hφ₂, hu_c2,
    h0_sub.mono (closedBall_subset_closedBall hrr'.le),
    h1_ball.mono hsub_ball, h2_ball.mono hsub_ball, hΔ_lim⟩

/-- **Sequential `C²` compactness for bounded biharmonic sequences on balls.**
Given `0 < r < R`, `x₀ : ℝ^{n+1}`, `M₀, M₄ ≥ 0`, and a sequence `uSeq` of `C⁴(ball x₀ R)`
functions with `|uSeq j| ≤ M₀` and `|biharmonic (uSeq j)| ≤ M₄` on `ball x₀ R`, there exist a
strictly increasing `φ : ℕ → ℕ` and `u ∈ C²(ball x₀ ((r + R) / 2))` such that `uSeq (φ j) → u`,
`fderiv ℝ (uSeq (φ j)) → fderiv ℝ u`, `iteratedFDeriv ℝ 2 (uSeq (φ j)) → iteratedFDeriv ℝ 2 u`,
and `Δ (uSeq (φ j)) → Δ u` uniformly on `closedBall x₀ r`. -/
theorem exists_subseq_tendsto_contDiff_two_of_biharmonic_bdd {n : ℕ}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {M₀ M₄ : ℝ} (hM₀ : 0 ≤ M₀) (hM₄ : 0 ≤ M₄)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu4 : ∀ j, ContDiffOn ℝ 4 (uSeq j) (ball x₀ R))
    (huM₀ : ∀ j, ∀ x ∈ ball x₀ R, |uSeq j x| ≤ M₀)
    (hbihM₄ : ∀ j, ∀ x ∈ ball x₀ R, |biharmonic (uSeq j) x| ≤ M₄) :
    ∃ (φ : ℕ → ℕ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      StrictMono φ ∧
      ContDiffOn ℝ 2 u (ball x₀ ((r + R) / 2)) ∧
      TendstoUniformlyOn (fun j ↦ uSeq (φ j)) u atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun j ↦ fderiv ℝ (uSeq (φ j))) (fderiv ℝ u) atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun j ↦ iteratedFDeriv ℝ 2 (uSeq (φ j)))
        (iteratedFDeriv ℝ 2 u) atTop (closedBall x₀ r) ∧
      TendstoUniformlyOn (fun j ↦ Δ (uSeq (φ j))) (Δ u) atTop (closedBall x₀ r) := by
  let r' : ℝ := (r + R) / 2
  have hr' : 0 < r' := by simp only [r']; linarith
  have hr'R : r' < R := by simp only [r']; linarith
  have hrr' : r < r' := by simp only [r']; linarith
  obtain ⟨α, C, hα, -, hC_pos, hest⟩ :=
    exists_biharmonic_interior_c2_holder_estimate n hr' hr'R
  let B : ℝ := C * (M₀ + M₄)
  have hB0 : 0 ≤ B := mul_nonneg hC_pos.le (add_nonneg hM₀ hM₄)
  exact extract_c2_subseq_of_c2_holder_bounds hrr' hr'R x₀ hB0 hα hu4 fun j ↦
    hest x₀ hM₀ hM₄ (hu4 j) (huM₀ j) (hbihM₄ j)

end Compactness

/-! ### 3. Explicit Polynomial and Sharpness Witnesses -/

section Witnesses

private lemma proj0_single {n : ℕ} (i : Fin (n + 1)) :
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) (EuclideanSpace.single i (1 : ℝ)) =
      if i = 0 then 1 else 0 := by
  change (EuclideanSpace.single i (1 : ℝ)) 0 = _
  rw [PiLp.single_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · have h0i : (0 : Fin (n + 1)) ≠ i := Ne.symm hi
    simp [hi, h0i]

/-- **Quartic radial biharmonic witness.**
On `EuclideanSpace ℝ (Fin (n + 1))`, the radial quartic `x ↦ ‖x‖ ^ 4` is smooth and satisfies
`Δ (‖·‖ ^ 4) x = 4 * (n + 3) * ‖x‖ ^ 2` and `biharmonic (‖·‖ ^ 4) x = 8 * (n + 1) * (n + 3)`. -/
theorem biharmonic_norm_pow_four (n : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 4) ∧
    (∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      Δ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) x =
        4 * ((n : ℝ) + 3) * ‖x‖ ^ 2) ∧
    ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      biharmonic (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) x =
        8 * ((n : ℝ) + 1) * ((n : ℝ) + 3) := by
  let q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq_eq : q = fun y ↦ ∑ i : Fin (n + 1), (y i) ^ 2 := by
    funext y
    change ‖y‖ ^ 2 = ∑ i : Fin (n + 1), (y i) ^ 2
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hq_cd : ContDiff ℝ ∞ q := by
    rw [hq_eq]
    exact ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
  have hq4_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) := by
    have hmul : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) = fun y ↦ q y * q y := by
      funext y; simp only [q]; ring
    rw [hmul]; exact hq_cd.mul hq_cd
  have hΔq4 : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      Δ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) x =
        4 * ((n : ℝ) + 3) * ‖x‖ ^ 2 := by
    intro x
    let ρ : ℝ → ℝ := fun t ↦ t ^ 2
    have hρ : ContDiff ℝ 2 ρ := contDiff_id.pow 2
    have h1 := hρ.laplacian_comp_norm_sq x
    have hfun : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) = fun y ↦ ρ (‖y‖ ^ 2) := by
      funext y; simp only [ρ]; ring
    have hd1 : deriv ρ = fun t ↦ 2 * t := funext fun t ↦ by simp [ρ]
    have hd2 : deriv (deriv ρ) = fun _ ↦ 2 := by rw [hd1]; exact funext fun t ↦ by simp
    rw [hfun, h1, hd2, hd1, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hq4_cd, hΔq4, fun x ↦ ?_⟩
  rw [biharmonic_apply]
  let c : ℝ := 4 * ((n : ℝ) + 3)
  let σ : ℝ → ℝ := fun t ↦ c * t
  have hσ : ContDiff ℝ 2 σ := contDiff_const.mul contDiff_id
  have h1 := hσ.laplacian_comp_norm_sq x
  have hfun : Δ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ 4) = fun y ↦ σ (‖y‖ ^ 2) :=
    funext hΔq4
  have hd1 : deriv σ = fun _ ↦ c := funext fun t ↦ by simp [σ]
  have hd2 : deriv (deriv σ) = fun _ ↦ 0 := by rw [hd1]; exact funext fun t ↦ by simp
  rw [hfun, h1, hd2, hd1, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  simp only [c]; ring


/-- **Sharpness of the `L^∞` term in interior biharmonic `C²` estimates.**
There is no constant `C : ℝ` bounding `‖iteratedFDeriv ℝ 2 u 0‖ ≤ C` uniformly over all smooth
biharmonic functions `u` (`biharmonic u = 0`) on `ℝ^{n+1}`. -/
theorem not_exists_norm_iteratedFDeriv_two_le_of_biharmonic_eq_zero (n : ℕ) :
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiff ℝ ∞ u → (∀ x, biharmonic u x = 0) →
      ‖iteratedFDeriv ℝ 2 u 0‖ ≤ C := by
  rintro ⟨C, hC⟩
  let A : ℝ := max C 0 + 1
  have hA : 0 < A := by positivity
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))
  let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ A * (p0 x) ^ 2
  have hu_cd : ContDiff ℝ ∞ u := contDiff_const.mul (p0.contDiff.pow 2)
  have hfd1 : ∀ x, fderiv ℝ u x = ((2 * A * p0 x) : ℝ) • p0 := by
    intro x
    have hsq : HasFDerivAt (fun y ↦ p0 y * p0 y) ((2 * p0 x : ℝ) • p0) x := by
      convert p0.hasFDerivAt.mul p0.hasFDerivAt using 1
      ext w; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hd : HasFDerivAt u (((2 * A * p0 x) : ℝ) • p0) x := by
      have hu_eq : u = fun y ↦ A * (p0 y * p0 y) := by funext y; simp [u, sq]
      rw [hu_eq]
      convert hsq.const_mul A using 1
      ext w; simp only [smul_apply, smul_eq_mul]; ring
    exact hd.fderiv
  have hfd2 : ∀ x, fderiv ℝ (fderiv ℝ u) x = ((2 * A) : ℝ) • p0.smulRight p0 := by
    intro x
    have hfun : fderiv ℝ u = ⇑(((2 * A) : ℝ) • p0.smulRight p0) := by
      funext y; ext w
      rw [hfd1 y, smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hfun]
    exact (((2 * A) : ℝ) • p0.smulRight p0).hasFDerivAt.fderiv
  have hpd2 : ∀ (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))),
      partialDeriv i (partialDeriv i u) x = if i = 0 then 2 * A else 0 := by
    intro i x
    have hpd1_eq : partialDeriv i u = fun y ↦ 2 * A * p0 y * p0 (EuclideanSpace.single i 1) := by
      funext y
      rw [partialDeriv_apply, hfd1 y]
      simp [smul_eq_mul]
    rw [partialDeriv_apply, hpd1_eq]
    have hlin : (fun y ↦ 2 * A * p0 y * p0 (EuclideanSpace.single i 1)) =
        fun y ↦ (2 * A * p0 (EuclideanSpace.single i 1)) * p0 y := by
      funext y; ring
    rw [hlin, (p0.hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul, proj0_single i]
    split_ifs <;> ring
  have hΔu : ∀ x, Δ u x = 2 * A := by
    intro x
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hu_cd.contDiffAt.of_le (by simp))]
    simp [hpd2]
  have hbih : ∀ x, biharmonic u x = 0 := by
    intro x
    rw [biharmonic_apply, show Δ u = (fun _ ↦ 2 * A) from funext hΔu]
    exact congrFun (laplacian_const (c := 2 * A)) x
  have hbound := hC u hu_cd hbih
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have heval : ‖iteratedFDeriv ℝ 2 u 0 ![e0, e0]‖ ≤ ‖iteratedFDeriv ℝ 2 u 0‖ := by
    have h1 := (iteratedFDeriv ℝ 2 u 0).le_opNorm ![e0, e0]
    simpa [Fin.prod_univ_two, he0_norm] using h1
  have hval : iteratedFDeriv ℝ 2 u 0 ![e0, e0] = 2 * A := by
    rw [iteratedFDeriv_two_apply, hfd2 0]
    simp [e0, p0, ContinuousLinearMap.smulRight_apply]
  rw [hval, Real.norm_of_nonneg (by positivity)] at heval
  have : 2 * A ≤ C := heval.trans hbound
  linarith [le_max_left C 0]

end Witnesses

end InnerProductSpace
