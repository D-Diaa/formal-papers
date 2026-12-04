module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Multi-Invariant Nonlinear Homogeneous Generators and Pseudo-Projection Methods

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
multi-invariant nonlinear homogeneous generators, orthogonal minimum-norm projection generators,
local exact flow existence, scaling-equivariant time-1 local error bounds, single-step spatial
invariant contraction, and $r$-stage superlinear iterated pseudo-projection convergence in
`namespace PaperLib.NumericalAnalysis`.

## Main definitions

- `PaperLib.NumericalAnalysis.gradDirectionMatrix`: coupling matrix `⟪v_j(z), ∇ H_i(z)⟫`.
- `PaperLib.NumericalAnalysis.nonlinearHomGenerator`: nonlinear homogeneous generator `g_V(z; k)`.
- `PaperLib.NumericalAnalysis.nonlinearHomBasisField`: basis vector fields `g_{V, r}(z)`.
- `PaperLib.NumericalAnalysis.pseudoCorrectStep`: unit-time pseudo-homogeneous corrector step.
- `PaperLib.NumericalAnalysis.pseudoHomProjStep`: single-stage pseudo-homogeneous projection step.
- `PaperLib.NumericalAnalysis.iteratedPseudoHomProjStep`: `r`-stage iterated projection step.

## Main results

- `PaperLib.NumericalAnalysis.nonlinearHomGenerator_zero`,
  `PaperLib.NumericalAnalysis.nonlinearHomGenerator_add`,
  `PaperLib.NumericalAnalysis.nonlinearHomGenerator_smul`,
  `PaperLib.NumericalAnalysis.inner_nonlinearHomGenerator_gradient`,
  `PaperLib.NumericalAnalysis.isSymm_gradDirectionMatrix_gradient`,
  `PaperLib.NumericalAnalysis.isUnit_det_gradDirectionMatrix_of_linearIndependent`,
  `PaperLib.NumericalAnalysis.norm_nonlinearHomGenerator_gradient_le`,
  `PaperLib.NumericalAnalysis.norm_nonlinearHomGenerator_gradient_lt`: linearity, Euler identity,
  Gram symmetry/invertibility, and strict orthogonal minimum-norm optimality.
- `PaperLib.NumericalAnalysis.nonlinearHomGenerator_eq_sum_basisField`,
  `PaperLib.NumericalAnalysis.contDiffAt_nonlinearHomBasisField`,
  `PaperLib.NumericalAnalysis.contDiffAt_nonlinearHomGenerator`,
  `PaperLib.NumericalAnalysis.exists_localFlow_nonlinearHomGenerator`: basis decomposition,
  `ContDiffAt` regularity, and local exact flow with exponential scaling.
- `PaperLib.NumericalAnalysis.norm_forwardEulerStep_local_error_le`,
  `PaperLib.NumericalAnalysis.norm_oneStep_timeOne_sub_flow_le`,
  `PaperLib.NumericalAnalysis.norm_forwardEulerStep_nonlinearHomGenerator_sub_le`,
  `PaperLib.NumericalAnalysis.norm_heunStep_nonlinearHomGenerator_sub_le`: time-1 local error
  bounds for scaling-equivariant integrators, forward Euler (`q = 1`), and Heun (`q = 2`).
- `PaperLib.NumericalAnalysis.pseudoCorrectStep_spatial_contraction`,
  `PaperLib.NumericalAnalysis.iteratedPseudoHomProjStep_zero`,
  `PaperLib.NumericalAnalysis.iteratedPseudoHomProjStep_one`,
  `PaperLib.NumericalAnalysis.iteratedPseudoHomProjStep_succ`,
  `PaperLib.NumericalAnalysis.abs_apply_pseudoHomProjStep_sub_isBigO`,
  `PaperLib.NumericalAnalysis.norm_pseudoHomProjStep_sub_flow_isBigO`,
  `PaperLib.NumericalAnalysis.abs_apply_iteratedPseudoHomProjStep_sub_isBigO`,
  `PaperLib.NumericalAnalysis.norm_iteratedPseudoHomProjStep_sub_flow_isBigO`,
  `PaperLib.NumericalAnalysis.iteratedPseudoHomProjStep_heun_of_contDiffAt`: spatial contraction,
  $r$-stage $O(|h|^{(p+1)(q+1)^r})$ invariant preservation, order-`p` state retention, and Heun
  specialization (`O(|h|^{(p+1) 3^r})`).

## References

- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics
  **31**, Springer-Verlag, Berlin, 2002, doi:10.1007/978-3-662-05018-7.
- J. M. Sanz-Serna and M. P. Calvo, *Numerical Hamiltonian Problems*, Springer, 1994,
  doi:10.1007/978-1-4899-3093-4.
- M. Calvo, D. Hernández-Abreu, J. I. Montijano, and L. Rández, *On the Preservation of
  Invariants by Explicit Runge–Kutta Methods*, SIAM J. Sci. Comput., 2006,
  doi:10.1137/04061979x.
-/

public section

open Filter Metric Set
open scoped Asymptotics InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Multi-Invariant Nonlinear Homogeneous Generator -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient-direction coupling matrix `M_{ij}(z) = \langle v_j(z), \nabla H_i(z) \rangle`
associated with invariant functions `H : Fin m → E → ℝ` and direction fields
`v : Fin m → E → E` at `z : E`. -/
noncomputable def gradDirectionMatrix {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (z : E) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ⟪v j z, gradient (H i) z⟫_ℝ

/-- Definitional unfolding of `gradDirectionMatrix`. -/
lemma gradDirectionMatrix_def {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E) (z : E) :
    gradDirectionMatrix H v z = Matrix.of fun i j ↦ ⟪v j z, gradient (H i) z⟫_ℝ := by rfl

/-- Entrywise evaluation of `gradDirectionMatrix`. -/
@[simp, grind =] lemma gradDirectionMatrix_apply {m : ℕ} (H : Fin m → E → ℝ)
    (v : Fin m → E → E) (z : E) (i j : Fin m) :
    gradDirectionMatrix H v z i j = ⟪v j z, gradient (H i) z⟫_ℝ := by rfl

/-- Multi-invariant nonlinear homogeneous generator
`g_V(z; k) = \sum_l ((G(z)^{\mathsf{T}} V(z))^{-1} b)_l v_l(z)` with `b_j = k_j H_j(z)`. -/
noncomputable def nonlinearHomGenerator {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (k : Fin m → ℝ) (z : E) : E :=
  ∑ l : Fin m, ((gradDirectionMatrix H v z)⁻¹ *ᵥ (fun j ↦ k j * H j z)) l • v l z

/-- Definitional unfolding of `nonlinearHomGenerator`. -/
lemma nonlinearHomGenerator_def {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (k : Fin m → ℝ) (z : E) : nonlinearHomGenerator H v k z =
      ∑ l : Fin m, ((gradDirectionMatrix H v z)⁻¹ *ᵥ (fun j ↦ k j * H j z)) l • v l z := by rfl

/-- Evaluation formula for `nonlinearHomGenerator`. -/
@[simp, grind =] lemma nonlinearHomGenerator_apply {m : ℕ} (H : Fin m → E → ℝ)
    (v : Fin m → E → E) (k : Fin m → ℝ) (z : E) : nonlinearHomGenerator H v k z =
      ∑ l : Fin m, ((gradDirectionMatrix H v z)⁻¹ *ᵥ (fun j ↦ k j * H j z)) l • v l z := by rfl

/-- Vanishing of `nonlinearHomGenerator` at degree vector `k = 0`. -/
theorem nonlinearHomGenerator_zero {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E) (z : E) :
    nonlinearHomGenerator H v 0 z = 0 := by
  simp only [nonlinearHomGenerator_apply, Pi.zero_apply, zero_mul]
  change (∑ l : Fin m, ((gradDirectionMatrix H v z)⁻¹ *ᵥ (0 : Fin m → ℝ)) l • v l z) = 0
  simp [Matrix.mulVec_zero]

/-- Additivity of `nonlinearHomGenerator` in the target degree vector `k`. -/
theorem nonlinearHomGenerator_add {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (k₁ k₂ : Fin m → ℝ) (z : E) :
    nonlinearHomGenerator H v (k₁ + k₂) z =
      nonlinearHomGenerator H v k₁ z + nonlinearHomGenerator H v k₂ z := by
  rw [nonlinearHomGenerator_apply, nonlinearHomGenerator_apply, nonlinearHomGenerator_apply,
    show (fun j ↦ (k₁ + k₂) j * H j z) = (fun j ↦ k₁ j * H j z) + (fun j ↦ k₂ j * H j z) from
      funext fun j ↦ add_mul (k₁ j) (k₂ j) (H j z), Matrix.mulVec_add]
  simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `nonlinearHomGenerator` in the target degree vector `k`. -/
theorem nonlinearHomGenerator_smul {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (c : ℝ) (k : Fin m → ℝ) (z : E) :
    nonlinearHomGenerator H v (c • k) z = c • nonlinearHomGenerator H v k z := by
  rw [nonlinearHomGenerator_apply, nonlinearHomGenerator_apply,
    show (fun j ↦ (c • k) j * H j z) = c • (fun j ↦ k j * H j z) from
      funext fun j ↦ by simp [smul_eq_mul, mul_assoc], Matrix.mulVec_smul]
  simp_rw [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]

/-- Exact simultaneous infinitesimal Euler identity: when `gradDirectionMatrix H v z` is
invertible, `\langle g_V(z; k), \nabla H_i(z) \rangle = k_i H_i(z)` for every `i`. -/
theorem inner_nonlinearHomGenerator_gradient {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (k : Fin m → ℝ) (z : E) (hdet : IsUnit (gradDirectionMatrix H v z).det) (i : Fin m) :
    ⟪nonlinearHomGenerator H v k z, gradient (H i) z⟫_ℝ = k i * H i z := by
  rw [nonlinearHomGenerator_apply, sum_inner]
  have hrow : (∑ l : Fin m, ⟪((gradDirectionMatrix H v z)⁻¹ *ᵥ (fun j ↦ k j * H j z)) l • v l z,
      gradient (H i) z⟫_ℝ) = (gradDirectionMatrix H v z *ᵥ
        ((gradDirectionMatrix H v z)⁻¹ *ᵥ (fun j ↦ k j * H j z))) i := by
    simp only [inner_smul_left, RCLike.conj_to_real, Matrix.mulVec, dotProduct,
      gradDirectionMatrix_apply, mul_comm]
  rw [hrow, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Symmetry of the gradient Gram matrix `gradDirectionMatrix H (fun i ↦ gradient (H i)) z`. -/
theorem isSymm_gradDirectionMatrix_gradient {m : ℕ} (H : Fin m → E → ℝ) (z : E) :
    (gradDirectionMatrix H (fun i ↦ gradient (H i)) z).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gradDirectionMatrix_apply, gradDirectionMatrix_apply, real_inner_comm]

/-- Linear independence of `\nabla H_0(z), \dots, \nabla H_{m-1}(z)` implies invertibility of
the gradient Gram matrix `gradDirectionMatrix H (fun i ↦ gradient (H i)) z`. -/
theorem isUnit_det_gradDirectionMatrix_of_linearIndependent {m : ℕ} (H : Fin m → E → ℝ) (z : E)
    (hlin : LinearIndependent ℝ (fun i : Fin m ↦ gradient (H i) z)) :
    IsUnit (gradDirectionMatrix H (fun i ↦ gradient (H i)) z).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hnorm : ‖∑ j : Fin m, c j • gradient (H j) z‖ ^ 2 = 0 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
    have hi : (∑ j : Fin m, ⟪gradient (H i) z, c j • gradient (H j) z⟫_ℝ) = 0 := calc
      (∑ j : Fin m, ⟪gradient (H i) z, c j • gradient (H j) z⟫_ℝ)
          = ∑ j : Fin m, gradDirectionMatrix H (fun l ↦ gradient (H l)) z i j * c j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [inner_smul_right, gradDirectionMatrix_apply, real_inner_comm, mul_comm]
      _ = (gradDirectionMatrix H (fun l ↦ gradient (H l)) z *ᵥ c) i := rfl
      _ = 0 := congrFun hMc i
    rw [hi, mul_zero]
  exact hc0 (funext fun j ↦ Fintype.linearIndependent_iff.mp hlin c
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)) j)

private lemma pythagorean_nonlinearHomGenerator_gradient {m : ℕ} (H : Fin m → E → ℝ)
    (k : Fin m → ℝ) (z : E) (hdet : IsUnit (gradDirectionMatrix H (fun i ↦ gradient (H i)) z).det)
    {w : E} (hw : ∀ i : Fin m, ⟪w, gradient (H i) z⟫_ℝ = k i * H i z) :
    ‖w‖ ^ 2 = ‖nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z‖ ^ 2 +
      ‖w - nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z‖ ^ 2 := by
  set g := nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z with hg
  have horth : ⟪g, w - g⟫_ℝ = 0 := by
    rw [hg, nonlinearHomGenerator_apply, sum_inner]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h1 : ⟪gradient (H l) z, w⟫_ℝ = k l * H l z := by rw [real_inner_comm, hw l]
    have h2 : ⟪gradient (H l) z, g⟫_ℝ = k l * H l z := by
      rw [real_inner_comm, hg, inner_nonlinearHomGenerator_gradient H _ k z hdet l]
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, h1,
      ← nonlinearHomGenerator_apply, ← hg, h2, sub_self, mul_zero]
  nth_rw 1 [← add_sub_cancel g w]; rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Orthogonal minimum-norm property: for `v = fun i ↦ gradient (H i)` with invertible Gram
matrix, `nonlinearHomGenerator H v k z` has minimal norm among all `w : E` satisfying
`\langle w, \nabla H_i(z) \rangle = k_i H_i(z)` for all `i`. -/
theorem norm_nonlinearHomGenerator_gradient_le {m : ℕ} (H : Fin m → E → ℝ) (k : Fin m → ℝ) (z : E)
    (hdet : IsUnit (gradDirectionMatrix H (fun i ↦ gradient (H i)) z).det)
    {w : E} (hw : ∀ i : Fin m, ⟪w, gradient (H i) z⟫_ℝ = k i * H i z) :
    ‖nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z‖ ≤ ‖w‖ := by
  have hpyth := pythagorean_nonlinearHomGenerator_gradient H k z hdet hw
  have h0 : 0 ≤ ‖w - nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z‖ ^ 2 := sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).mp (by linarith)

/-- Strict orthogonal minimum-norm property: any competitor `w ≠ g_\perp(z; k)` solving the
simultaneous Euler constraints has strictly larger norm than `g_\perp(z; k)`. -/
theorem norm_nonlinearHomGenerator_gradient_lt {m : ℕ} (H : Fin m → E → ℝ) (k : Fin m → ℝ) (z : E)
    (hdet : IsUnit (gradDirectionMatrix H (fun i ↦ gradient (H i)) z).det)
    {w : E} (hw : ∀ i : Fin m, ⟪w, gradient (H i) z⟫_ℝ = k i * H i z)
    (hne : w ≠ nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z) :
    ‖nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z‖ < ‖w‖ := by
  have hpyth := pythagorean_nonlinearHomGenerator_gradient H k z hdet hw
  have hpos : 0 < ‖w - nonlinearHomGenerator H (fun i ↦ gradient (H i)) k z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg w)).mp (by linarith)

end Generator

/-! ### 2. Basis Field Expansion, Regularity, and Local Exact Flow -/

section NormedHelpers

private lemma norm_le_of_hasDerivWithinAt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u) (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) :
    ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_iteratedDerivWithin_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y : ℝ → E} {h : ℝ} {k n : ℕ} (hh : 0 < h)
    (hk : (k : WithTop ℕ∞) < n) (hy : ContDiffOn ℝ n y (Set.Icc 0 h))
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc 0 h))
      (iteratedDerivWithin (k + 1) y (Set.Icc 0 h) t) (Set.Icc 0 h) t := by
  rw [iteratedDerivWithin_succ]
  exact (hy.differentiableOn_iteratedDerivWithin hk (uniqueDiffOn_Icc hh) t ht).hasDerivWithinAt

private lemma mem_closedBall_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {x₀ z : E} {a b M : ℝ}
    (ha : 0 < a) (_hb : 0 ≤ b) (hz : z ∈ Metric.closedBall x₀ (a / 2)) (hM : 0 ≤ M)
    (hMb : M * b ≤ a / 4) (hf : ∀ w ∈ Metric.closedBall x₀ a, ‖f w‖ ≤ M)
    {γ : ℝ → E} (hγ0 : γ 0 = z)
    (hγ : ∀ t ∈ Set.Icc 0 b, HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 b) t) :
    (∀ t ∈ Set.Icc 0 b, γ t ∈ Metric.closedBall x₀ a) ∧
      (∀ t ∈ Set.Icc 0 b, ‖γ t - z‖ ≤ M * t) := by
  have hcont : ContinuousOn γ (Set.Icc 0 b) := HasDerivWithinAt.continuousOn hγ
  have hstay : ∀ t ∈ Set.Icc 0 b, γ t ∈ Metric.closedBall x₀ a := by
    by_contra! hout; rcases hout with ⟨t_out, ht_out, hout_mem⟩
    let S : Set ℝ := {t ∈ Set.Icc 0 b | a < dist (γ t) x₀}
    have ht_out_S : t_out ∈ S := ⟨ht_out, lt_of_not_ge hout_mem⟩
    have hS_ne : S.Nonempty := ⟨t_out, ht_out_S⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t₁ := sInf S
    have ht₁_mem : t₁ ∈ Set.Icc 0 b :=
      ⟨le_csInf hS_ne fun _ ht ↦ ht.1.1, (csInf_le hS_bdd ht_out_S).trans ht_out.2⟩
    have hpre : ∀ t ∈ Set.Ico 0 t₁, γ t ∈ Metric.closedBall x₀ a := fun t ht ↦
      le_of_not_gt fun hgt ↦ notMem_of_lt_csInf ht.2 hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.2⟩, hgt⟩
    have _ht₁_ball : γ t₁ ∈ Metric.closedBall x₀ a := by
      rcases ht₁_mem.1.eq_or_lt with ht₁0 | ht₁_pos
      · rw [← ht₁0, hγ0]; exact Metric.closedBall_subset_closedBall (half_le_self ha.le) hz
      · have hne_bot : (𝓝[Set.Ico 0 t₁] t₁).NeBot := right_nhdsWithin_Ico_neBot ht₁_pos
        exact Metric.isClosed_closedBall.mem_of_tendsto ((hcont t₁ ht₁_mem).tendsto.mono_left
          (nhdsWithin_mono t₁
            (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht₁_mem.2))))
          (eventually_nhdsWithin_of_forall fun t ht ↦ hpre t ht)
    have hnorm_t₁ : ‖γ t₁ - z‖ ≤ M * t₁ := norm_le_of_hasDerivWithinAt_le ht₁_mem.1
      (by simp [hγ0]) (by simp)
      (fun u hu ↦ ((hγ u ⟨hu.1, hu.2.trans ht₁_mem.2⟩).mono
        (Set.Icc_subset_Icc_right ht₁_mem.2)).sub_const z)
      (fun u ↦ ((hasDerivAt_id u).const_mul M).congr_deriv (by ring))
      (fun u hu ↦ hf (γ u) (hpre u hu))
    have hdist_lt : dist (γ t₁) x₀ < a := by
      have h1 : dist (γ t₁) z ≤ a / 4 := (dist_eq_norm (γ t₁) z).symm ▸
        hnorm_t₁.trans ((mul_le_mul_of_nonneg_left ht₁_mem.2 hM).trans hMb)
      linarith [dist_triangle (γ t₁) z x₀, Metric.mem_closedBall.mp hz]
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp
      ((hcont t₁ ht₁_mem).dist continuousWithinAt_const) (a - dist (γ t₁) x₀) (sub_pos.mpr hdist_lt)
    obtain ⟨t₂, ht₂S, ht₂_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₁ hη_pos)
    have hle : |dist (γ t₂) x₀ - dist (γ t₁) x₀| < a - dist (γ t₁) x₀ :=
      (Real.dist_eq (dist (γ t₂) x₀) (dist (γ t₁) x₀)).symm ▸ hη ht₂S.1 (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ht₂S))]; linarith)
    exact absurd ht₂S.2 (not_lt_of_ge (by linarith [le_abs_self (dist (γ t₂) x₀ - dist (γ t₁) x₀)]))
  refine ⟨hstay, fun t ht ↦ norm_le_of_hasDerivWithinAt_le ht.1 (by simp [hγ0]) (by simp)
    (fun u hu ↦ ((hγ u ⟨hu.1, hu.2.trans ht.2⟩).mono (Set.Icc_subset_Icc_right ht.2)).sub_const z)
    (fun u ↦ ((hasDerivAt_id u).const_mul M).congr_deriv (by ring))
    (fun u hu ↦ hf (γ u) (hstay u ⟨hu.1, hu.2.le.trans ht.2⟩))⟩

/-- Second-order local truncation error for `forwardEulerStep f` along any `C^2` solution `y`
of `y' = f ∘ y` on `[0, h]` (`0 < h`):
`‖forwardEulerStep f h (y 0) - y h‖ ≤ (M₂ / 2) * h ^ 2`. -/
theorem norm_forwardEulerStep_local_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {y : ℝ → E} {h M₂ : ℝ} (hh : 0 < h) (hy : ContDiffOn ℝ 2 y (Set.Icc 0 h))
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖forwardEulerStep f h (y 0) - y h‖ ≤ (M₂ / 2) * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h); let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let G : ℝ → E := fun u ↦ y (h - u) + u • y1 (h - u) - y h
  have hmaps : Set.MapsTo (fun s : ℝ ↦ h - s) (Set.Icc 0 h) (Set.Icc 0 h) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub_deriv : ∀ k : ℕ, (k : WithTop ℕ∞) < 2 → ∀ u ∈ Set.Icc 0 h,
      HasDerivWithinAt (fun s ↦ iteratedDerivWithin k y (Set.Icc 0 h) (h - s))
        ((-1 : ℝ) • iteratedDerivWithin (k + 1) y (Set.Icc 0 h) (h - u)) (Set.Icc 0 h) u :=
    fun k hk u hu ↦ (hasDerivWithinAt_iteratedDerivWithin_of_lt hh hk hy (hmaps hu)).scomp u
      (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).const_sub h) hmaps
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun u ↦ -(u • y2 (h - u)))
    (B := fun u ↦ M₂ * u ^ 2 / 2) (B' := fun u ↦ M₂ * u) (b := h) hh.le (by simp [G]) (by simp)
    (fun u hu ↦ by
      have h0 : HasDerivWithinAt (fun s ↦ y (h - s)) ((-1 : ℝ) • y1 (h - u)) (Set.Icc 0 h) u := by
        simpa [y1] using hsub_deriv 0 (by norm_num) u hu
      exact ((h0.add ((hasDerivWithinAt_id u _).smul (hsub_deriv 1 (by norm_num) u hu))).sub_const
        (y h)).congr_deriv (by dsimp only [y1, y2, id]; module))
    (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M₂).div_const 2).congr_deriv (by ring))
    (fun u hu ↦ by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm M₂ u]
      exact mul_le_mul_of_nonneg_left (hM₂ (h - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) hu.1)
  have hy1_0 : y1 0 = f (y 0) := by
    rw [show y1 0 = iteratedDerivWithin 1 y (Set.Icc 0 h) 0 from rfl, iteratedDerivWithin_one]
    exact (hy_ode 0 ⟨le_rfl, hh.le⟩).derivWithin (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩)
  rw [show forwardEulerStep f h (y 0) - y h = G h by simp [G, forwardEulerStep_apply, hy1_0]]
  exact hres.trans_eq (by ring)

end NormedHelpers

section BasisAndFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The `r`-th basis vector field `g_{V, r}(z) = H_r(z) \sum_l ((G(z)^{\mathsf{T}} V(z))^{-1})_{lr}
v_l(z)` in the linear decomposition `g_V(z; k) = \sum_r k_r g_{V, r}(z)`. -/
noncomputable def nonlinearHomBasisField {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (r : Fin m) (z : E) : E :=
  H r z • ∑ l : Fin m, (gradDirectionMatrix H v z)⁻¹ l r • v l z

/-- Definitional unfolding of `nonlinearHomBasisField`. -/
lemma nonlinearHomBasisField_def {m : ℕ} (H : Fin m → E → ℝ) (v : Fin m → E → E)
    (r : Fin m) (z : E) : nonlinearHomBasisField H v r z =
      H r z • ∑ l : Fin m, (gradDirectionMatrix H v z)⁻¹ l r • v l z := by rfl

/-- Evaluation formula for `nonlinearHomBasisField`. -/
@[simp, grind =] lemma nonlinearHomBasisField_apply {m : ℕ} (H : Fin m → E → ℝ)
    (v : Fin m → E → E) (r : Fin m) (z : E) : nonlinearHomBasisField H v r z =
      H r z • ∑ l : Fin m, (gradDirectionMatrix H v z)⁻¹ l r • v l z := by rfl

/-- Linear expansion of `nonlinearHomGenerator H v k z` in terms of `nonlinearHomBasisField`:
`g_V(z; k) = \sum_r k_r g_{V, r}(z)`. -/
theorem nonlinearHomGenerator_eq_sum_basisField {m : ℕ} (H : Fin m → E → ℝ)
    (v : Fin m → E → E) (k : Fin m → ℝ) (z : E) :
    nonlinearHomGenerator H v k z = ∑ r : Fin m, k r • nonlinearHomBasisField H v r z := by
  simp only [nonlinearHomGenerator_apply, nonlinearHomBasisField_apply, Matrix.mulVec, dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1; ring

private lemma contDiffAt_gradDirectionMatrix_entry {m : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ : E} {q : WithTop ℕ∞}
    (hH : ∀ i : Fin m, ContDiffAt ℝ (q + 1) (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ q (v j) x₀) (i j : Fin m) :
    ContDiffAt ℝ q (fun z ↦ gradDirectionMatrix H v z i j) x₀ := by
  have hdual_lin : IsBoundedLinearMap ℝ
      (fun ℓ : StrongDual ℝ E ↦ (InnerProductSpace.toDual ℝ E).symm ℓ) :=
    { map_add := fun x y ↦ map_add _ x y
      map_smul := fun c x ↦ by simp
      bound := ⟨1, zero_lt_one, fun ℓ ↦ by simp⟩ }
  have hdual : ContDiffAt ℝ q (fun ℓ : StrongDual ℝ E ↦ (InnerProductSpace.toDual ℝ E).symm ℓ)
      (fderiv ℝ (H i) x₀) := (hdual_lin.contDiff (n := ⊤)).contDiffAt.of_le le_top
  rw [show (fun z ↦ gradDirectionMatrix H v z i j) = fun z ↦ ⟪v j z, gradient (H i) z⟫_ℝ from rfl]
  convert (hv j).inner ℝ (hdual.comp x₀ ((hH i).fderiv_right le_rfl)); rfl

omit [CompleteSpace E] in
private lemma contDiffAt_det_of_entries {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    {x₀ : E} {q : WithTop ℕ∞} (hA : ∀ i j : Fin m, ContDiffAt ℝ q (fun z ↦ A z i j) x₀) :
    ContDiffAt ℝ q (fun z ↦ (A z).det) x₀ := by
  simp_rw [Matrix.det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun i _ ↦ hA (σ i) i)

/-- Pointwise `ContDiffAt ℝ q` regularity of `nonlinearHomBasisField H v r` around `x₀`
whenever `H_i` is `C^{q+1}` at `x₀`, `v_j` is `C^q` at `x₀`, and
`gradDirectionMatrix H v x₀` is invertible. -/
theorem contDiffAt_nonlinearHomBasisField {m : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ : E} {q : WithTop ℕ∞}
    (hH : ∀ i : Fin m, ContDiffAt ℝ (q + 1) (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ q (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (r : Fin m) :
    ContDiffAt ℝ q (nonlinearHomBasisField H v r) x₀ := by
  have hM := contDiffAt_gradDirectionMatrix_entry hH hv
  have hdet_inv := (contDiffAt_det_of_entries hM).inv hdet.ne_zero
  have hadj : ∀ l : Fin m,
      ContDiffAt ℝ q (fun z ↦ (gradDirectionMatrix H v z).adjugate l r) x₀ := fun l ↦ by
    simp_rw [Matrix.adjugate_apply]; refine contDiffAt_det_of_entries fun i j ↦ ?_
    by_cases hir : i = r
    · subst hir; simpa [Matrix.updateRow_self] using contDiffAt_const
    · simpa [Matrix.updateRow_ne hir] using hM i j
  have hinv_entry : ∀ l : Fin m,
      ContDiffAt ℝ q (fun z ↦ (gradDirectionMatrix H v z)⁻¹ l r) x₀ := fun l ↦
    (funext fun z ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv'] :
      (fun z ↦ (gradDirectionMatrix H v z)⁻¹ l r) =
        fun z ↦ ((gradDirectionMatrix H v z).det)⁻¹ * (gradDirectionMatrix H v z).adjugate l r) ▸
      hdet_inv.mul (hadj l)
  rw [show nonlinearHomBasisField H v r =
      fun z ↦ H r z • ∑ l : Fin m, (gradDirectionMatrix H v z)⁻¹ l r • v l z from
    funext (nonlinearHomBasisField_apply H v r)]
  exact ((hH r).of_le le_self_add).smul (ContDiffAt.sum fun l _ ↦ (hinv_entry l).smul (hv l))

/-- Pointwise `ContDiffAt ℝ q` regularity of `nonlinearHomGenerator H v k` around `x₀`. -/
theorem contDiffAt_nonlinearHomGenerator {m : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} (k : Fin m → ℝ) {x₀ : E} {q : WithTop ℕ∞}
    (hH : ∀ i : Fin m, ContDiffAt ℝ (q + 1) (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ q (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) :
    ContDiffAt ℝ q (nonlinearHomGenerator H v k) x₀ := by
  rw [show nonlinearHomGenerator H v k =
      fun z ↦ ∑ r : Fin m, k r • nonlinearHomBasisField H v r z from
    funext (nonlinearHomGenerator_eq_sum_basisField H v k)]
  exact ContDiffAt.sum fun r _ ↦
    contDiffAt_const.smul (contDiffAt_nonlinearHomBasisField hH hv hdet r)

private lemma exists_ball_basisField_C1 {m q : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ : E} (hq : 1 ≤ q)
    (hH : ∀ i : Fin m, ContDiffAt ℝ (q + 1) (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ q (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) :
    ∃ (R M₀ M₁ : ℝ), 0 < R ∧ 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ r : Fin m, ContDiffOn ℝ q (nonlinearHomBasisField H v r) (Metric.ball x₀ R)) ∧
      (∀ r : Fin m, ∀ w ∈ Metric.ball x₀ R, ‖nonlinearHomBasisField H v r w‖ ≤ M₀) ∧
      (∀ r : Fin m, ∀ w ∈ Metric.ball x₀ R,
        ‖fderiv ℝ (nonlinearHomBasisField H v r) w‖ ≤ M₁) ∧
      (∀ w ∈ Metric.ball x₀ R, IsUnit (gradDirectionMatrix H v w).det) ∧
      (∀ i : Fin m, ∀ w ∈ Metric.ball x₀ R, DifferentiableAt ℝ (H i) w) := by
  have hg := contDiffAt_nonlinearHomBasisField hH hv hdet
  have hq_ne : (q : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hev_g : ∀ᶠ w in 𝓝 x₀, ∀ r : Fin m,
      ContDiffAt ℝ q (nonlinearHomBasisField H v r) w ∧
      ‖nonlinearHomBasisField H v r w‖ ≤ ‖nonlinearHomBasisField H v r x₀‖ + 1 ∧
      ‖fderiv ℝ (nonlinearHomBasisField H v r) w‖ ≤
        ‖fderiv ℝ (nonlinearHomBasisField H v r) x₀‖ + 1 := by
    refine eventually_all.mpr fun r ↦ ?_
    have h1 : ∀ᶠ w in 𝓝 x₀,
        ‖nonlinearHomBasisField H v r w‖ ≤ ‖nonlinearHomBasisField H v r x₀‖ + 1 :=
      ((hg r).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
    have h2 : ∀ᶠ w in 𝓝 x₀, ‖fderiv ℝ (nonlinearHomBasisField H v r) w‖ ≤
        ‖fderiv ℝ (nonlinearHomBasisField H v r) x₀‖ + 1 :=
      (((hg r).continuousAt_fderiv hq_ne).norm.eventually (gt_mem_nhds (lt_add_one _))).mono
        fun _ h ↦ h.le
    exact ((hg r).eventually (by simp)).and (h1.and h2)
  have hev_det : ∀ᶠ w in 𝓝 x₀, IsUnit (gradDirectionMatrix H v w).det :=
    ((contDiffAt_det_of_entries
      (contDiffAt_gradDirectionMatrix_entry hH hv)).continuousAt.eventually_ne
      hdet.ne_zero).mono fun _ hw ↦ isUnit_iff_ne_zero.mpr hw
  have hev_H : ∀ᶠ w in 𝓝 x₀, ∀ i : Fin m, DifferentiableAt ℝ (H i) w :=
    eventually_all.mpr fun i ↦ ((hH i).eventually (by simp)).mono fun w hw ↦
      hw.differentiableAt (by exact_mod_cast (by omega : q + 1 ≠ 0))
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hev_g.and (hev_det.and hev_H))
  refine ⟨R, ∑ r : Fin m, (‖nonlinearHomBasisField H v r x₀‖ + 1),
    ∑ r : Fin m, (‖fderiv ℝ (nonlinearHomBasisField H v r) x₀‖ + 1), hR,
    Finset.sum_nonneg fun _ _ ↦ by positivity, Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun r w hw ↦ (hball hw).1 r |>.1.contDiffWithinAt,
    fun r w hw ↦ ((hball hw).1 r).2.1.trans (Finset.single_le_sum
      (f := fun s ↦ ‖nonlinearHomBasisField H v s x₀‖ + 1)
      (fun _ _ ↦ by positivity) (Finset.mem_univ r)),
    fun r w hw ↦ ((hball hw).1 r).2.2.trans (Finset.single_le_sum
      (f := fun s ↦ ‖fderiv ℝ (nonlinearHomBasisField H v s) x₀‖ + 1)
      (fun _ _ ↦ by positivity) (Finset.mem_univ r)),
    fun w hw ↦ (hball hw).2.1, fun i w hw ↦ (hball hw).2.2 i⟩

private lemma generator_norm_and_lipschitz {m q : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ : E} {R M₀ M₁ : ℝ} (hq : 1 ≤ q) (_hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hcd : ∀ r : Fin m, ContDiffOn ℝ q (nonlinearHomBasisField H v r) (Metric.ball x₀ R))
    (hb0 : ∀ r : Fin m, ∀ w ∈ Metric.ball x₀ R, ‖nonlinearHomBasisField H v r w‖ ≤ M₀)
    (hb1 : ∀ r : Fin m, ∀ w ∈ Metric.ball x₀ R, ‖fderiv ℝ (nonlinearHomBasisField H v r) w‖ ≤ M₁)
    (k : Fin m → ℝ) :
    (∀ w ∈ Metric.ball x₀ R, ‖nonlinearHomGenerator H v k w‖ ≤ (m : ℝ) * M₀ * ‖k‖) ∧
      (∀ w ∈ Metric.ball x₀ R,
        ‖fderiv ℝ (nonlinearHomGenerator H v k) w‖ ≤ (m : ℝ) * M₁ * ‖k‖) ∧
      LipschitzOnWith ⟨(m : ℝ) * M₁ * ‖k‖, by positivity⟩
        (nonlinearHomGenerator H v k) (Metric.ball x₀ R) := by
  have hsum_fn : nonlinearHomGenerator H v k =
      fun w ↦ ∑ r : Fin m, k r • nonlinearHomBasisField H v r w :=
    funext fun w ↦ nonlinearHomGenerator_eq_sum_basisField H v k w
  have hnorm : ∀ w ∈ Metric.ball x₀ R, ‖nonlinearHomGenerator H v k w‖ ≤ (m : ℝ) * M₀ * ‖k‖ := by
    intro w hw; rw [nonlinearHomGenerator_eq_sum_basisField]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ ‖k‖ * M₀) fun r _ ↦ ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm k r)
        (hb0 r w hw) (norm_nonneg _) (norm_nonneg k)
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hdiff_r : ∀ w ∈ Metric.ball x₀ R, ∀ r : Fin m,
      DifferentiableAt ℝ (nonlinearHomBasisField H v r) w := fun w hw r ↦
    ((hcd r w hw).differentiableWithinAt (by exact_mod_cast (by omega : q ≠ 0))).differentiableAt
      (Metric.isOpen_ball.mem_nhds hw)
  have hfderiv : ∀ w ∈ Metric.ball x₀ R,
      ‖fderiv ℝ (nonlinearHomGenerator H v k) w‖ ≤ (m : ℝ) * M₁ * ‖k‖ := by
    intro w hw
    rw [show fderiv ℝ (nonlinearHomGenerator H v k) w =
        ∑ r : Fin m, k r • fderiv ℝ (nonlinearHomBasisField H v r) w by
      rw [hsum_fn]
      exact (fderiv_fun_sum fun r _ ↦ (hdiff_r w hw r).const_smul (k r)).trans
        (Finset.sum_congr rfl fun r _ ↦ fderiv_const_smul (hdiff_r w hw r) (k r))]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ ‖k‖ * M₁) fun r _ ↦ ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm k r)
        (hb1 r w hw) (norm_nonneg _) (norm_nonneg k)
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  exact ⟨hnorm, hfderiv, (convex_ball x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun w hw ↦ hsum_fn ▸ DifferentiableAt.fun_sum fun r _ ↦ (hdiff_r w hw r).const_smul (k r))
    fun w hw ↦ by exact_mod_cast hfderiv w hw⟩

private lemma generator_mem_closedBall_of_bound {m : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ z : E} {a M₀ : ℝ} (ha : 0 < a) (hM₀ : 0 ≤ M₀)
    (hbound : ∀ k_hat : Fin m → ℝ, ‖k_hat‖ ≤ 1 →
      ∀ w ∈ Metric.closedBall x₀ a, ‖nonlinearHomGenerator H v k_hat w‖ ≤ M₀)
    {k : Fin m → ℝ} (hk : ‖k‖ ≤ (a / 4) / (M₀ + 1)) (hz : z ∈ Metric.closedBall x₀ (a / 2))
    {γ : ℝ → E} (hγ0 : γ 0 = z)
    (hγ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ Metric.closedBall x₀ a) ∧ ‖γ 1 - z‖ ≤ M₀ * ‖k‖ := by
  have hnorm_k : ∀ w ∈ Metric.closedBall x₀ a, ‖nonlinearHomGenerator H v k w‖ ≤ M₀ * ‖k‖ := by
    intro w hw
    by_cases hk0 : k = 0
    · subst hk0; rw [nonlinearHomGenerator_zero, norm_zero, norm_zero, mul_zero]
    · have hε : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      have hk_hat : ‖‖k‖⁻¹ • k‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_cancel₀ hε.ne']
      rw [show nonlinearHomGenerator H v k w = ‖k‖ • nonlinearHomGenerator H v (‖k‖⁻¹ • k) w by
        rw [← nonlinearHomGenerator_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound (‖k‖⁻¹ • k) hk_hat w hw) hε.le
  have hMk : M₀ * ‖k‖ ≤ a / 4 := calc
    M₀ * ‖k‖ ≤ M₀ * ((a / 4) / (M₀ + 1)) := mul_le_mul_of_nonneg_left hk hM₀
    _ = (M₀ / (M₀ + 1)) * (a / 4) := by ring
    _ ≤ 1 * (a / 4) := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity : (0 : ℝ) < M₀ + 1)).mpr (by linarith)) (by positivity)
    _ = a / 4 := one_mul _
  obtain ⟨hstay, hdisp⟩ := mem_closedBall_of_hasDerivWithinAt ha zero_le_one hz
    (mul_nonneg hM₀ (norm_nonneg k)) (by simpa using hMk) hnorm_k hγ0 hγ
  exact ⟨hstay, by simpa using hdisp 1 ⟨zero_le_one, le_rfl⟩⟩

/-- Local exact flow existence, uniqueness, displacement bound, and exact exponential invariant
scaling on `Set.Icc 0 1` for `nonlinearHomGenerator H v k` via `IsPicardLindelof`. -/
theorem exists_localFlow_nonlinearHomGenerator {m : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) :
    ∃ (a δ C : ℝ), 0 < a ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ → ∀ z ∈ Metric.closedBall x₀ (a / 2),
        ∃ γ : ℝ → E,
          γ 0 = z ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) ∧
          (∀ γ' : ℝ → E, γ' 0 = z →
            (∀ τ ∈ Set.Icc (0 : ℝ) 1,
              HasDerivWithinAt γ' (nonlinearHomGenerator H v k (γ' τ)) (Set.Icc 0 1) τ) →
            Set.EqOn γ' γ (Set.Icc 0 1)) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ Metric.closedBall x₀ a) ∧
          ‖γ 1 - z‖ ≤ C * ‖k‖ ∧
          (∀ i : Fin m, H i (γ 1) = Real.exp (k i) * H i z) := by
  obtain ⟨R, M₀, M₁, hR, hM₀, hM₁, hcd, hb0, hb1, hdet_ball, hH_diff⟩ :=
    exists_ball_basisField_C1 (q := 1) le_rfl hH hv hdet
  let a : ℝ := R / 2
  have ha : 0 < a := half_pos hR
  have hsub_ball : Metric.closedBall x₀ a ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  let L_g : ℝ := (m : ℝ) * M₀
  let K_g : ℝ := (m : ℝ) * M₁
  have hLg : 0 ≤ L_g := by positivity
  have hKg : 0 ≤ K_g := by positivity
  let δ : ℝ := (a / 4) / (L_g + 1)
  refine ⟨a, δ, L_g, ha, by positivity, hLg, fun k hk z hz ↦ ?_⟩
  obtain ⟨hnorm_ball, _, hlip_ball⟩ :=
    generator_norm_and_lipschitz (q := 1) le_rfl hM₀ hM₁ hcd hb0 hb1 k
  have hlip_cball : LipschitzOnWith ⟨K_g * ‖k‖, mul_nonneg hKg (norm_nonneg k)⟩
      (nonlinearHomGenerator H v k) (Metric.closedBall x₀ a) := hlip_ball.mono hsub_ball
  have hbound1 : ∀ k_hat : Fin m → ℝ, ‖k_hat‖ ≤ 1 →
      ∀ w ∈ Metric.closedBall x₀ a, ‖nonlinearHomGenerator H v k_hat w‖ ≤ L_g :=
    fun k_hat hk1 w hw ↦ ((generator_norm_and_lipschitz (q := 1) le_rfl hM₀ hM₁ hcd hb0 hb1 k_hat).1
      w (hsub_ball hw)).trans (mul_le_of_le_one_right hLg hk1)
  let a_nn : ℝ≥0 := ⟨a, ha.le⟩
  have hpl : IsPicardLindelof (fun _ ↦ nonlinearHomGenerator H v k) (tmin := 0) (tmax := 1)
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ x₀ a_nn (a_nn / 2) ⟨L_g * ‖k‖, mul_nonneg hLg (norm_nonneg k)⟩
      ⟨K_g * ‖k‖, mul_nonneg hKg (norm_nonneg k)⟩ :=
    IsPicardLindelof.of_time_independent (fun w hw ↦ hnorm_ball w (hsub_ball hw)) hlip_cball (by
      change (L_g * ‖k‖) * max (1 - 0) (0 - 0) ≤ (a_nn : ℝ) - ((a_nn / 2 : ℝ≥0) : ℝ)
      rw [NNReal.coe_div, NNReal.coe_two, show (a_nn : ℝ) = a from rfl, max_eq_left (by norm_num)]
      simp only [sub_zero, mul_one]
      have h1 : L_g * ‖k‖ ≤ a / 4 := (mul_le_mul_of_nonneg_left hk hLg).trans
        (by rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < L_g + 1)]; nlinarith)
      linarith)
  have hz_nn : nndist z x₀ ≤ a_nn / 2 := by
    have h1 : dist z x₀ ≤ a / 2 := Metric.mem_closedBall.mp hz
    rw [dist_nndist] at h1
    exact NNReal.coe_le_coe.mp (h1.trans_eq (by rw [NNReal.coe_div, NNReal.coe_ofNat]; rfl))
  obtain ⟨γ, hγ0, hγ_ode⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hz_nn
  obtain ⟨hγ_ball, hγ_disp⟩ :=
    generator_mem_closedBall_of_bound ha hLg hbound1 hk hz hγ0 hγ_ode
  refine ⟨γ, hγ0, hγ_ode, fun γ' hγ'0 hγ'_ode ↦ ?_, hγ_ball, hγ_disp, fun i ↦ ?_⟩
  · obtain ⟨hγ'_ball, _⟩ := generator_mem_closedBall_of_bound ha hLg hbound1 hk hz hγ'0 hγ'_ode
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hlip_cball)
      (HasDerivWithinAt.continuousOn hγ'_ode)
      (fun t ht ↦ (hγ'_ode t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht ↦ hγ'_ball t (Set.Ico_subset_Icc_self ht)) (HasDerivWithinAt.continuousOn hγ_ode)
      (fun t ht ↦ (hγ_ode t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht ↦ hγ_ball t (Set.Ico_subset_Icc_self ht)) (hγ'0.trans hγ0.symm)
  · let η : ℝ → ℝ := fun τ ↦ Real.exp (-k i * τ) * H i (γ τ)
    have hη_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt η 0 (Set.Icc 0 1) τ := fun τ hτ ↦ by
      have hτ_ball : γ τ ∈ Metric.ball x₀ R := hsub_ball (hγ_ball τ hτ)
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-k i * s))
          (Real.exp (-k i * τ) * -k i) (Set.Icc 0 1) τ := by
        simpa [Function.comp_def, mul_one] using
          ((Real.hasDerivAt_exp (-k i * τ)).comp τ
            ((hasDerivAt_id τ).const_mul (-k i))).hasDerivWithinAt
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ H i (γ s))
          ⟪nonlinearHomGenerator H v k (γ τ), gradient (H i) (γ τ)⟫_ℝ (Set.Icc 0 1) τ := by
        simpa [Function.comp_def, inner_gradient_right] using
          (hH_diff i (γ τ) hτ_ball).hasFDerivAt.comp_hasDerivWithinAt τ (hγ_ode τ hτ)
      refine (h1.mul h2).congr_deriv ?_
      rw [inner_nonlinearHomGenerator_gradient H v k (γ τ) (hdet_ball (γ τ) hτ_ball) i]; ring
    have hη_eq : η 1 = η 0 := sub_eq_zero.mp (norm_le_zero_iff.mp
      (norm_le_of_hasDerivWithinAt_le zero_le_one (by simp) (by simp)
        (fun τ hτ ↦ (hη_deriv τ hτ).sub_const (η 0))
        (fun _ ↦ hasDerivAt_const _ 0) (fun _ _ ↦ by simp)))
    simp only [η, mul_one, mul_zero, Real.exp_zero, one_mul, hγ0] at hη_eq
    calc H i (γ 1) = Real.exp (k i) * (Real.exp (-k i) * H i (γ 1)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (k i) * H i z := by rw [hη_eq]

end BasisAndFlow

/-! ### 3. Scaling-Equivariant One-Step Correctors, Forward Euler, and Heun Error -/

section OneStepTimeOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General scaling-equivariant order-`q` one-step corrector theorem: if `Ψ` is scaling-equivariant
(`Ψ (ε • w) 1 z = Ψ w ε z` for `ε > 0`, `Ψ 0 1 z = z`) and has local error `O(ε^{q+1})` along
unit-ball generator directions `‖k_hat‖ ≤ 1`, then `‖Ψ (g_V(·; k)) 1 z - γ 1‖ ≤ C * ‖k‖^{q+1}`
for all `‖k‖ ≤ δ`. -/
theorem norm_oneStep_timeOne_sub_flow_le {m q : ℕ}
    {H : Fin m → E → ℝ} {v : Fin m → E → E} {Ψ : (E → E) → ℝ → E → E}
    {x₀ : E} {a δ C : ℝ}
    (hΨ_zero : ∀ z : E, Ψ 0 1 z = z)
    (hΨ_scale : ∀ (w : E → E) {ε : ℝ}, 0 < ε → ∀ z : E, Ψ (ε • w) 1 z = Ψ w ε z)
    (hΨ_err : ∀ (k_hat : Fin m → ℝ), ‖k_hat‖ ≤ 1 → ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 δ →
      ∀ z ∈ Metric.closedBall x₀ (a / 2), ∀ γ_hat : ℝ → E,
        γ_hat 0 = z →
        (∀ t ∈ Set.Icc (0 : ℝ) ε,
          HasDerivWithinAt γ_hat (nonlinearHomGenerator H v k_hat (γ_hat t)) (Set.Icc 0 ε) t) →
        (∀ t ∈ Set.Icc (0 : ℝ) ε, γ_hat t ∈ Metric.closedBall x₀ a) →
        ‖Ψ (nonlinearHomGenerator H v k_hat) ε z - γ_hat ε‖ ≤ C * ε ^ (q + 1))
    {k : Fin m → ℝ} (hk : ‖k‖ ≤ δ)
    {z : E} (hz : z ∈ Metric.closedBall x₀ (a / 2))
    {γ : ℝ → E} (hγ0 : γ 0 = z)
    (hγ_ode : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ)
    (hγ_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ Metric.closedBall x₀ a) :
    ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C * ‖k‖ ^ (q + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hγ1 : γ 1 = z := sub_eq_zero.mp (norm_le_zero_iff.mp
      (norm_le_of_hasDerivWithinAt_le (G := fun τ ↦ γ τ - z) (G' := fun _ ↦ (0 : E))
        (B := fun _ ↦ (0 : ℝ)) (B' := fun _ ↦ (0 : ℝ)) zero_le_one (by simp [hγ0]) rfl
        (fun τ hτ ↦ (nonlinearHomGenerator_zero H v (γ τ)) ▸ (hγ_ode τ hτ).sub_const z)
        (fun _ ↦ hasDerivAt_const _ 0) (fun _ _ ↦ by simp)))
    rw [show nonlinearHomGenerator H v 0 = 0 from funext (nonlinearHomGenerator_zero H v),
      hΨ_zero, hγ1, sub_self, norm_zero]
    simp
  · set ε := ‖k‖
    have hε : 0 < ε := norm_pos_iff.mpr hk0
    let k_hat : Fin m → ℝ := ε⁻¹ • k
    have hk_hat : ‖k_hat‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), inv_mul_cancel₀ hε.ne']
    have hg_eq : nonlinearHomGenerator H v k = ε • nonlinearHomGenerator H v k_hat :=
      funext fun w ↦ by
        rw [Pi.smul_apply, ← nonlinearHomGenerator_smul, smul_smul,
          mul_inv_cancel₀ hε.ne', one_smul]
    let γ_hat : ℝ → E := fun t ↦ γ (t / ε)
    have hmaps : Set.MapsTo (fun t : ℝ ↦ t / ε) (Set.Icc 0 ε) (Set.Icc 0 1) :=
      fun t ht ↦ ⟨div_nonneg ht.1 hε.le, (div_le_one hε).mpr ht.2⟩
    have hγ_hat_ode : ∀ t ∈ Set.Icc (0 : ℝ) ε,
        HasDerivWithinAt γ_hat (nonlinearHomGenerator H v k_hat (γ_hat t)) (Set.Icc 0 ε) t := by
      intro t ht
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ s / ε) ε⁻¹ (Set.Icc 0 ε) t :=
        ((hasDerivWithinAt_id t (Set.Icc 0 ε)).div_const ε).congr_deriv (one_div ε)
      have hscomp := (hγ_ode (t / ε) (hmaps ht)).scomp t hlin hmaps
      change HasDerivWithinAt γ_hat
        (ε⁻¹ • nonlinearHomGenerator H v k (γ (t / ε))) (Set.Icc 0 ε) t at hscomp
      rw [← nonlinearHomGenerator_smul] at hscomp
      exact hscomp
    rw [hg_eq, hΨ_scale _ hε z]
    simpa [γ_hat, div_self hε.ne', ε] using hΨ_err k_hat hk_hat ⟨hε, hk⟩ z hz γ_hat
      (by simp [γ_hat, hγ0]) hγ_hat_ode (fun t ht ↦ hγ_ball (t / ε) (hmaps ht))

private lemma exists_unitDir_ode_bounds {m q : ℕ} {H : Fin m → E → ℝ}
    {v : Fin m → E → E} {x₀ : E} (hq : 2 ≤ q)
    (hH : ∀ i : Fin m, ContDiffAt ℝ (q + 1) (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ q (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) :
    ∃ (a M₀ : ℝ) (L_w : ℝ≥0) (M₂_w : ℝ), 0 < a ∧ 0 ≤ M₀ ∧ 0 ≤ M₂_w ∧
      (∀ k_hat : Fin m → ℝ, ‖k_hat‖ ≤ 1 →
        LipschitzOnWith L_w (nonlinearHomGenerator H v k_hat) (Metric.closedBall x₀ a)) ∧
      (∀ k_hat : Fin m → ℝ, ‖k_hat‖ ≤ 1 →
        ∀ w ∈ Metric.closedBall x₀ a, ‖nonlinearHomGenerator H v k_hat w‖ ≤ M₀) ∧
      (∀ k_hat : Fin m → ℝ, ‖k_hat‖ ≤ 1 → ∀ {ε : ℝ}, 0 < ε → ∀ γ_hat : ℝ → E,
        (∀ t ∈ Set.Icc 0 ε, γ_hat t ∈ Metric.closedBall x₀ a) →
        (∀ t ∈ Set.Icc 0 ε,
          HasDerivWithinAt γ_hat (nonlinearHomGenerator H v k_hat (γ_hat t)) (Set.Icc 0 ε) t) →
        ContDiffOn ℝ q γ_hat (Set.Icc 0 ε) ∧
          (∀ t ∈ Set.Icc 0 ε, ‖iteratedDerivWithin 2 γ_hat (Set.Icc 0 ε) t‖ ≤ (L_w : ℝ) * M₀) ∧
          (3 ≤ q → ∀ t ∈ Set.Icc 0 ε,
            ‖iteratedDerivWithin 3 γ_hat (Set.Icc 0 ε) t‖ ≤ (M₂_w * M₀ + (L_w : ℝ) ^ 2) * M₀)) := by
  obtain ⟨R₁, M₀, M₁, hR₁, hM₀, hM₁, hcd₁, hb0₁, hb1₁, _, _⟩ :=
    exists_ball_basisField_C1 (by omega : 1 ≤ q) hH hv hdet
  have hg := contDiffAt_nonlinearHomBasisField hH hv hdet
  obtain ⟨R₂, hR₂, hb2⟩ := Metric.nhds_basis_ball.eventually_iff.mp (eventually_all.mpr fun r ↦
    ((((hg r).of_le (by exact_mod_cast hq)).continuousAt_iteratedFDeriv le_rfl).norm.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le)
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  let a : ℝ := R / 2
  have ha : 0 < a := half_pos hR
  have hsub_R : Metric.ball x₀ R ⊆ Metric.ball x₀ R₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub_cball : Metric.closedBall x₀ a ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  let M₂ : ℝ := ∑ r : Fin m, (‖iteratedFDeriv ℝ 2 (nonlinearHomBasisField H v r) x₀‖ + 1)
  let M₀_w : ℝ := (m : ℝ) * M₀
  let L_w_r : ℝ := (m : ℝ) * M₁
  let M₂_w : ℝ := (m : ℝ) * M₂
  have hM₀_w : 0 ≤ M₀_w := by positivity
  have hL_w : 0 ≤ L_w_r := by positivity
  have hM₂_w : 0 ≤ M₂_w :=
    mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let L_w : ℝ≥0 := ⟨L_w_r, hL_w⟩
  have hcd_R : ∀ r : Fin m, ContDiffOn ℝ q (nonlinearHomBasisField H v r) (Metric.ball x₀ R) :=
    fun r ↦ (hcd₁ r).mono hsub_R
  have hwk_data : ∀ k_hat : Fin m → ℝ, ‖k_hat‖ ≤ 1 →
      ContDiffOn ℝ q (nonlinearHomGenerator H v k_hat) (Metric.ball x₀ R) ∧
      (∀ w ∈ Metric.ball x₀ R, ‖nonlinearHomGenerator H v k_hat w‖ ≤ M₀_w) ∧
      (∀ w ∈ Metric.ball x₀ R, ‖fderiv ℝ (nonlinearHomGenerator H v k_hat) w‖ ≤ L_w_r) ∧
      (∀ w ∈ Metric.ball x₀ R, ‖iteratedFDeriv ℝ 2 (nonlinearHomGenerator H v k_hat) w‖ ≤ M₂_w) ∧
      LipschitzOnWith L_w (nonlinearHomGenerator H v k_hat) (Metric.ball x₀ R) := by
    intro k_hat hk_hat
    have hsum_fn : nonlinearHomGenerator H v k_hat =
        fun w ↦ ∑ r : Fin m, k_hat r • nonlinearHomBasisField H v r w :=
      funext fun w ↦ nonlinearHomGenerator_eq_sum_basisField H v k_hat w
    obtain ⟨hn0, hn1, hlip⟩ := generator_norm_and_lipschitz (by omega : 1 ≤ q) hM₀ hM₁ hcd_R
      (fun r w hw ↦ hb0₁ r w (hsub_R hw)) (fun r w hw ↦ hb1₁ r w (hsub_R hw)) k_hat
    refine ⟨hsum_fn ▸ ContDiffOn.sum fun r _ ↦ contDiffOn_const.smul (hcd_R r),
      fun w hw ↦ (hn0 w hw).trans ((mul_le_mul_of_nonneg_left hk_hat hM₀_w).trans_eq (mul_one _)),
      fun w hw ↦ (hn1 w hw).trans ((mul_le_mul_of_nonneg_left hk_hat hL_w).trans_eq (mul_one _)),
      fun w hw ↦ ?_, hlip.weaken (Subtype.mk_le_mk.mpr
        ((mul_le_mul_of_nonneg_left hk_hat hL_w).trans_eq (mul_one _)))⟩
    have hcd_at : ∀ r : Fin m, ContDiffAt ℝ 2 (nonlinearHomBasisField H v r) w := fun r ↦
      ((hcd_R r w hw).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).of_le (by exact_mod_cast hq)
    rw [show iteratedFDeriv ℝ 2 (nonlinearHomGenerator H v k_hat) w =
        ∑ r : Fin m, k_hat r • iteratedFDeriv ℝ 2 (nonlinearHomBasisField H v r) w by
      rw [hsum_fn, iteratedFDeriv_fun_sum_apply fun r _ ↦ (hcd_at r).const_smul (k_hat r)]
      exact Finset.sum_congr rfl fun r _ ↦ iteratedFDeriv_const_smul_apply' (hcd_at r)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ M₂) fun r _ ↦ ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      have hr2 : ‖iteratedFDeriv ℝ 2 (nonlinearHomBasisField H v r) w‖ ≤ M₂ :=
        (hb2 (Metric.ball_subset_ball (min_le_right _ _) hw) r).trans (Finset.single_le_sum
          (f := fun s ↦ ‖iteratedFDeriv ℝ 2 (nonlinearHomBasisField H v s) x₀‖ + 1)
          (fun _ _ ↦ by positivity) (Finset.mem_univ r))
      exact (mul_le_mul ((norm_le_pi_norm k_hat r).trans hk_hat) hr2
        (norm_nonneg _) zero_le_one).trans_eq (one_mul M₂)
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine ⟨a, M₀_w, L_w, M₂_w, ha, hM₀_w, hM₂_w,
    fun k_hat hk ↦ (hwk_data k_hat hk).2.2.2.2.mono hsub_cball,
    fun k_hat hk w hw ↦ (hwk_data k_hat hk).2.1 w (hsub_cball hw),
    fun k_hat hk ε hε γ_hat hball hode ↦ ?_⟩
  obtain ⟨hwk_cd, hn0, hn1, hn2, _⟩ := hwk_data k_hat hk
  have hmaps_R : Set.MapsTo γ_hat (Set.Icc 0 ε) (Metric.ball x₀ R) :=
    fun t ht ↦ hsub_cball (hball t ht)
  have hy1_eq : Set.EqOn (iteratedDerivWithin 1 γ_hat (Set.Icc 0 ε))
      (fun s ↦ nonlinearHomGenerator H v k_hat (γ_hat s)) (Set.Icc 0 ε) := fun t ht ↦ by
    rw [iteratedDerivWithin_one]; exact (hode t ht).derivWithin (uniqueDiffOn_Icc hε t ht)
  have hy2_eq : Set.EqOn (iteratedDerivWithin 2 γ_hat (Set.Icc 0 ε))
      (fun s ↦ fderiv ℝ (nonlinearHomGenerator H v k_hat) (γ_hat s)
        (nonlinearHomGenerator H v k_hat (γ_hat s))) (Set.Icc 0 ε) := fun t ht ↦ by
    have hdiff_w : DifferentiableAt ℝ (nonlinearHomGenerator H v k_hat) (γ_hat t) :=
      ((hwk_cd _ (hmaps_R ht)).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmaps_R ht))).differentiableAt
        (by exact_mod_cast (by omega : q ≠ 0))
    rw [iteratedDerivWithin_succ]
    exact ((hdiff_w.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)).congr
      (fun _ hs ↦ hy1_eq hs) (hy1_eq ht)).derivWithin (uniqueDiffOn_Icc hε t ht)
  have hwk_cd' : ContDiffOn ℝ ((q : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry fun _ : ℝ ↦ nonlinearHomGenerator H v k_hat)
      (Set.Icc 0 ε ×ˢ Metric.ball x₀ R) :=
    (show ContDiffOn ℝ ((q : ℕ∞) : WithTop ℕ∞) (nonlinearHomGenerator H v k_hat)
      (Metric.ball x₀ R) from by exact_mod_cast hwk_cd).comp
      (contDiffOn_snd (s := Set.Icc 0 ε ×ˢ Metric.ball x₀ R)) fun _ hp ↦ hp.2
  refine ⟨ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hwk_cd' hode hmaps_R,
    fun t ht ↦ ?_, fun hq3 t ht ↦ ?_⟩
  · rw [hy2_eq ht]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hn1 _ (hmaps_R ht)) (hn0 _ (hmaps_R ht)) (norm_nonneg _) hL_w)
  · have hcd_w3 : ContDiffAt ℝ 3 (nonlinearHomGenerator H v k_hat) (γ_hat t) :=
      ((hwk_cd _ (hmaps_R ht)).contDiffAt (Metric.isOpen_ball.mem_nhds (hmaps_R ht))).of_le
        (by exact_mod_cast hq3)
    have hdiff_w := hcd_w3.differentiableAt (by norm_num)
    have hdiff_fd := (hcd_w3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt
      (by norm_num)
    rw [show iteratedDerivWithin 3 γ_hat (Set.Icc 0 ε) t =
        fderiv ℝ (fderiv ℝ (nonlinearHomGenerator H v k_hat)) (γ_hat t)
          (nonlinearHomGenerator H v k_hat (γ_hat t)) (nonlinearHomGenerator H v k_hat (γ_hat t)) +
        fderiv ℝ (nonlinearHomGenerator H v k_hat) (γ_hat t)
          (fderiv ℝ (nonlinearHomGenerator H v k_hat) (γ_hat t)
            (nonlinearHomGenerator H v k_hat (γ_hat t))) by
      rw [iteratedDerivWithin_succ]
      exact (((hdiff_fd.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)).clm_apply
        (hdiff_w.hasFDerivAt.comp_hasDerivWithinAt t (hode t ht))).congr
        (fun _ hs ↦ hy2_eq hs) (hy2_eq ht)).derivWithin (uniqueDiffOn_Icc hε t ht)]
    have hn_fd2 : ‖fderiv ℝ (fderiv ℝ (nonlinearHomGenerator H v k_hat)) (γ_hat t)‖ ≤ M₂_w := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hn2 _ (hmaps_R ht)
    have hterm1 := (ContinuousLinearMap.le_opNorm₂ _ _ _).trans
      (mul_le_mul (mul_le_mul hn_fd2 (hn0 _ (hmaps_R ht)) (norm_nonneg _) hM₂_w)
        (hn0 _ (hmaps_R ht)) (norm_nonneg _) (mul_nonneg hM₂_w hM₀_w))
    have hterm2 := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hn1 _ (hmaps_R ht)) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hn1 _ (hmaps_R ht)) (hn0 _ (hmaps_R ht)) (norm_nonneg _) hL_w))
        (norm_nonneg _) hL_w)
    rw [show (L_w : ℝ) = L_w_r from rfl]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Time-1 `O(‖k‖^2)` local truncation error bound along integral curves `γ` of
`nonlinearHomGenerator H v k` for `forwardEulerStep` (`q = 1`). -/
theorem norm_forwardEulerStep_nonlinearHomGenerator_sub_le {m : ℕ}
    {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 3 (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ 2 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) :
    ∃ (a δ C : ℝ), 0 < a ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ → ∀ z ∈ Metric.closedBall x₀ (a / 2),
        ∀ γ : ℝ → E, γ 0 = z →
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
          ‖forwardEulerStep (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C * ‖k‖ ^ 2 := by
  obtain ⟨a, M₀, L_w, _, ha, hM₀, _, _, hbound_w, hode_bounds⟩ :=
    exists_unitDir_ode_bounds (q := 2) le_rfl hH hv hdet
  let δ : ℝ := (a / 4) / (M₀ + 1)
  let C : ℝ := ((L_w : ℝ) * M₀) / 2
  refine ⟨a, δ, C, ha, by positivity, by positivity, fun k hk z hz γ hγ0 hγ_ode ↦ ?_⟩
  obtain ⟨hγ_ball, _⟩ := generator_mem_closedBall_of_bound ha hM₀ hbound_w hk hz hγ0 hγ_ode
  refine norm_oneStep_timeOne_sub_flow_le (q := 1)
    (fun z ↦ by simp [forwardEulerStep_apply])
    (fun w ε _ z ↦ by simp [forwardEulerStep_apply, smul_smul])
    (fun k_hat hk_hat ε hε z _ γ_hat hγ_hat0 hγ_hat_ode hγ_hat_ball ↦ ?_)
    hk hz hγ0 hγ_ode hγ_ball
  obtain ⟨hγ_cd, hy2, _⟩ := hode_bounds k_hat hk_hat hε.1 γ_hat hγ_hat_ball hγ_hat_ode
  simpa [C, hγ_hat0] using norm_forwardEulerStep_local_error_le hε.1 hγ_cd hγ_hat_ode hy2

/-- Time-1 `O(‖k‖^3)` local truncation error bound along integral curves `γ` of
`nonlinearHomGenerator H v k` for `heunStep` (`q = 2`). -/
theorem norm_heunStep_nonlinearHomGenerator_sub_le {m : ℕ}
    {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 4 (H i) x₀)
    (hv : ∀ j : Fin m, ContDiffAt ℝ 3 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) :
    ∃ (a δ C : ℝ), 0 < a ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ → ∀ z ∈ Metric.closedBall x₀ (a / 2),
        ∀ γ : ℝ → E, γ 0 = z →
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
          ‖heunStep (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C * ‖k‖ ^ 3 := by
  obtain ⟨a, M₀, L_w, M₂_w, ha, hM₀, hM₂_w, hlip_w, hbound_w, hode_bounds⟩ :=
    exists_unitDir_ode_bounds (q := 3) (by norm_num) hH hv hdet
  let δ : ℝ := (a / 4) / (M₀ + 1)
  let C : ℝ := (2 * (L_w : ℝ)) * ((L_w : ℝ) * M₀) / 4 + ((M₂_w * M₀ + (L_w : ℝ) ^ 2) * M₀) / 12
  refine ⟨a, δ, C, ha, by positivity, by positivity, fun k hk z hz γ hγ0 hγ_ode ↦ ?_⟩
  obtain ⟨hγ_ball, _⟩ := generator_mem_closedBall_of_bound ha hM₀ hbound_w hk hz hγ0 hγ_ode
  refine norm_oneStep_timeOne_sub_flow_le (q := 2) (fun z ↦ by simp [heunStep_apply])
    (fun w ε _ z ↦ by
      simp only [heunStep_apply, Pi.smul_apply, smul_add, smul_smul, div_eq_mul_inv,
        mul_one, one_mul, mul_comm])
    (fun k_hat hk_hat ε hε z hz_half γ_hat hγ_hat0 hγ_hat_ode hγ_hat_ball ↦ ?_)
    hk hz hγ0 hγ_ode hγ_ball
  obtain ⟨hγ_cd, hy2, hy3⟩ := hode_bounds k_hat hk_hat hε.1 γ_hat hγ_hat_ball hγ_hat_ode
  let g_cut : E → E := nonlinearHomGenerator H v k_hat ∘ TauCeti.centeredRadialRetraction x₀ a
  have hg_cut_lip : ∀ u w : E, ‖g_cut u - g_cut w‖ ≤ (2 * (L_w : ℝ)) * ‖u - w‖ := fun u w ↦ by
    simpa [g_cut, dist_eq_norm, mul_comm (L_w : ℝ) 2] using
      ((hlip_w k_hat hk_hat).comp_centeredRadialRetraction ha.le).dist_le_mul u w
  have hz_ball : z ∈ Metric.closedBall x₀ a :=
    Metric.closedBall_subset_closedBall (half_le_self ha.le) hz_half
  have hpred_ball : z + ε • nonlinearHomGenerator H v k_hat z ∈ Metric.closedBall x₀ a := by
    rw [mem_closedBall_iff_norm, show z + ε • nonlinearHomGenerator H v k_hat z - x₀ =
        (z - x₀) + ε • nonlinearHomGenerator H v k_hat z by abel]
    have hεM₀ : ε * M₀ ≤ a / 4 := (mul_le_mul_of_nonneg_right hε.2 hM₀).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < M₀ + 1)]; nlinarith)
    have htri := norm_add_le (z - x₀) (ε • nonlinearHomGenerator H v k_hat z)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1] at htri
    linarith [mem_closedBall_iff_norm.mp hz_half,
      mul_le_mul_of_nonneg_left (hbound_w k_hat hk_hat z hz_ball) hε.1.le]
  have hstep_eq : heunStep (nonlinearHomGenerator H v k_hat) ε z = heunStep g_cut ε z := by
    simp only [heunStep_apply, g_cut, Function.comp_apply,
      TauCeti.centeredRadialRetraction_of_mem_closedBall hz_ball,
      TauCeti.centeredRadialRetraction_of_mem_closedBall hpred_ball]
  have hcut_ode : ∀ t ∈ Set.Icc (0 : ℝ) ε,
      HasDerivWithinAt γ_hat (g_cut (γ_hat t)) (Set.Icc 0 ε) t := fun t ht ↦ by
    simpa [g_cut, Function.comp_apply,
      TauCeti.centeredRadialRetraction_of_mem_closedBall (hγ_hat_ball t ht)] using hγ_hat_ode t ht
  rw [hstep_eq, ← hγ_hat0]
  exact norm_heunStep_local_error_le hε.1 (by positivity) hg_cut_lip hγ_cd hcut_ode hy2 (hy3 le_rfl)

end OneStepTimeOne

/-! ### 4. Single-Iteration Spatial Invariant Contraction -/

section SpatialContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single-step pseudo-homogeneous corrector `Ψ(g_V(·; k(z; x)), 1, z)` with target degree
vector `k_i(z; x) = \ln(H_i(x) / H_i(z))`. -/
noncomputable def pseudoCorrectStep {m : ℕ} (Ψ : (E → E) → ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (x z : E) : E :=
  Ψ (nonlinearHomGenerator H v fun i ↦ Real.log (H i x / H i z)) 1 z

/-- Definitional unfolding of `pseudoCorrectStep`. -/
lemma pseudoCorrectStep_def {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (H : Fin m → E → ℝ)
    (v : Fin m → E → E) (x z : E) : pseudoCorrectStep Ψ H v x z =
      Ψ (nonlinearHomGenerator H v fun i ↦ Real.log (H i x / H i z)) 1 z := by rfl

/-- Evaluation formula for `pseudoCorrectStep`. -/
@[simp, grind =] lemma pseudoCorrectStep_apply {m : ℕ} (Ψ : (E → E) → ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (x z : E) : pseudoCorrectStep Ψ H v x z =
      Ψ (nonlinearHomGenerator H v fun i ↦ Real.log (H i x / H i z)) 1 z := by rfl

private lemma abs_log_one_add_le {u : ℝ} (hu : -1 / 2 ≤ u) : |Real.log (1 + u)| ≤ 2 * |u| := by
  have hpos : 0 < 1 + u := by linarith
  rcases le_total 0 u with hu_nn | hu_np
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu_nn]
    exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  · rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), abs_of_nonpos hu_np, ← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans ?_
    have h1 : (1 + u)⁻¹ - 1 = (-u) / (1 + u) := by field_simp [hpos.ne']; ring
    rw [h1, div_le_iff₀ hpos]; nlinarith

omit [CompleteSpace E] in
private lemma exists_lipschitz_invariants {m : ℕ} {H : Fin m → E → ℝ} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) :
    ∃ (R_H L_H : ℝ), 0 < R_H ∧ 0 ≤ L_H ∧
      ∀ i : Fin m, ∀ u ∈ Metric.ball x₀ R_H, ∀ w ∈ Metric.ball x₀ R_H,
        |H i u - H i w| ≤ L_H * ‖u - w‖ := by
  have hev : ∀ᶠ w in 𝓝 x₀, ∀ i : Fin m,
      DifferentiableAt ℝ (H i) w ∧ ‖fderiv ℝ (H i) w‖ ≤ ‖fderiv ℝ (H i) x₀‖ + 1 :=
    eventually_all.mpr fun i ↦ (((hH i).eventually (by simp)).and
      (((hH i).continuousAt_fderiv (by norm_num)).norm.eventually
        (gt_mem_nhds (lt_add_one _)))).mono fun w (hw : ContDiffAt ℝ 2 (H i) w ∧ _) ↦
      ⟨hw.1.differentiableAt (by norm_num), hw.2.le⟩
  obtain ⟨R_H, hR_H, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hev
  let L_H : ℝ := ∑ i : Fin m, (‖fderiv ℝ (H i) x₀‖ + 1)
  have hL_H : 0 ≤ L_H := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨R_H, L_H, hR_H, hL_H, fun i u hu w hw ↦ ?_⟩
  have hlip : LipschitzOnWith ⟨L_H, hL_H⟩ (H i) (Metric.ball x₀ R_H) :=
    (convex_ball x₀ R_H).lipschitzOnWith_of_nnNorm_fderiv_le (fun z hz ↦ (hball hz i).1)
      (fun z hz ↦ by exact_mod_cast (hball hz i).2.trans (Finset.single_le_sum
        (f := fun j ↦ ‖fderiv ℝ (H j) x₀‖ + 1) (fun _ _ ↦ by positivity) (Finset.mem_univ i)))
  have h := hlip.dist_le_mul u hu w hw
  rw [Real.dist_eq, dist_eq_norm] at h
  exact h

/-- Single-iteration spatial invariant contraction and displacement bound: for `z ∈ ball x₀ ρ`,
the invariant defect contracts to `O((sup_j |H_j(z) - H_j(x₀)|)^{q+1})` and the displacement
is `O(sup_j |H_j(z) - H_j(x₀)|)`. -/
theorem pseudoCorrectStep_spatial_contraction {m q : ℕ} {Ψ : (E → E) → ℝ → E → E}
    {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hΨ : ∃ (a₀ δ₀ C_Ψ : ℝ), 0 < a₀ ∧ 0 < δ₀ ∧ 0 ≤ C_Ψ ∧ ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ₀ →
      ∀ z ∈ Metric.closedBall x₀ a₀, ∀ γ : ℝ → E, γ 0 = z → (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
      ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1)) :
    ∃ (ρ C_inv C_disp : ℝ), 0 < ρ ∧ 0 ≤ C_inv ∧ 0 ≤ C_disp ∧
      ∀ z ∈ Metric.ball x₀ ρ,
        (∀ i : Fin m, |H i (pseudoCorrectStep Ψ H v x₀ z) - H i x₀| ≤
          C_inv * (⨆ j : Fin m, |H j z - H j x₀|) ^ (q + 1)) ∧
        ‖pseudoCorrectStep Ψ H v x₀ z - z‖ ≤ C_disp * (⨆ j : Fin m, |H j z - H j x₀|) := by
  obtain ⟨a₁, δ₁, C_flow, ha₁, hδ₁, hC_flow, hflow⟩ :=
    exists_localFlow_nonlinearHomGenerator hH hv hdet
  obtain ⟨a₀, δ₀, C_Ψ, ha₀, hδ₀, hC_Ψ, hΨ_err⟩ := hΨ
  obtain ⟨R_H, L_H, hR_H, hL_H, hH_lip⟩ := exists_lipschitz_invariants hH
  let m_H : ℝ := if hm : 0 < m then
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ |H i x₀|) else 1
  have hm_H_pos : 0 < m_H := by
    by_cases hm : 0 < m
    · simp only [m_H, hm, ↓reduceDIte]
      exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ abs_pos.mpr (hx₀ i)
    · simp [m_H, hm]
  have hm_H_le : ∀ i : Fin m, m_H ≤ |H i x₀| := fun i ↦ by
    have hm : 0 < m := Fin.pos i
    simp only [m_H, hm, ↓reduceDIte]
    exact Finset.inf'_le (fun j : Fin m ↦ |H j x₀|) (Finset.mem_univ i)
  let δ_eff : ℝ := min (min δ₁ δ₀) (min 1 ((R_H / 2) / (C_Ψ + C_flow + 1)))
  let a_eff : ℝ := min (min (a₁ / 2) a₀) (R_H / 2)
  let ρ : ℝ := min a_eff ((min (m_H / 2) ((m_H / 2) * δ_eff)) / (L_H + 1))
  refine ⟨ρ, L_H * C_Ψ * (2 / m_H) ^ (q + 1), (C_Ψ + C_flow) * (2 / m_H),
    by positivity, by positivity, by positivity, fun z hz ↦ ?_⟩
  have hz_ball_RH : z ∈ Metric.ball x₀ R_H := Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le
    ((min_le_left _ _).trans ((min_le_right _ _).trans (half_le_self hR_H.le))))
  let Δ : ℝ := ⨆ j : Fin m, |H j z - H j x₀|
  have hΔ_nn : 0 ≤ Δ := by
    by_cases hm : 0 < m
    · exact (abs_nonneg _).trans
        (le_ciSup (Finite.bddAbove_range (fun j : Fin m ↦ |H j z - H j x₀|)) ⟨0, hm⟩)
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; simp [Δ]
  have hΔ_bound : Δ ≤ min (m_H / 2) ((m_H / 2) * δ_eff) := calc
    Δ ≤ L_H * ‖z - x₀‖ :=
        Real.iSup_le (fun j ↦ hH_lip j z hz_ball_RH x₀ (Metric.mem_ball_self hR_H)) (by positivity)
    _ ≤ L_H * ((min (m_H / 2) ((m_H / 2) * δ_eff)) / (L_H + 1)) :=
        mul_le_mul_of_nonneg_left ((mem_ball_iff_norm.mp hz).le.trans (min_le_right _ _)) hL_H
    _ = (L_H / (L_H + 1)) * min (m_H / 2) ((m_H / 2) * δ_eff) := by ring
    _ ≤ 1 * min (m_H / 2) ((m_H / 2) * δ_eff) := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity : (0 : ℝ) < L_H + 1)).mpr (by linarith)) (by positivity)
    _ = min (m_H / 2) ((m_H / 2) * δ_eff) := one_mul _
  let k : Fin m → ℝ := fun i ↦ Real.log (H i x₀ / H i z)
  have hk_coord : ∀ i : Fin m, 0 < H i x₀ / H i z ∧ H i z ≠ 0 ∧ |k i| ≤ (2 / m_H) * Δ := by
    intro i
    have hi_le : |H i z - H i x₀| ≤ Δ :=
      le_ciSup (Finite.bddAbove_range (fun j : Fin m ↦ |H j z - H j x₀|)) i
    let u : ℝ := (H i z - H i x₀) / H i x₀
    have hu_abs : |u| ≤ 1 / 2 := by
      rw [abs_div]
      calc |H i z - H i x₀| / |H i x₀| ≤ Δ / m_H := div_le_div₀ hΔ_nn hi_le hm_H_pos (hm_H_le i)
        _ ≤ (m_H / 2) / m_H :=
            div_le_div_of_nonneg_right (hΔ_bound.trans (min_le_left _ _)) hm_H_pos.le
        _ = 1 / 2 := by field_simp [hm_H_pos.ne']
    have h1u_eq : 1 + u = H i z / H i x₀ := by dsimp only [u]; field_simp [hx₀ i]; ring
    have h1u_pos : 0 < 1 + u := by linarith [neg_abs_le u]
    have hdiv_eq : H i x₀ / H i z = (1 + u)⁻¹ := by rw [h1u_eq, inv_div]
    refine ⟨hdiv_eq ▸ inv_pos.mpr h1u_pos, fun h0 ↦ by rw [h0, zero_div] at h1u_eq; linarith, ?_⟩
    rw [show k i = -Real.log (1 + u) by dsimp only [k]; rw [hdiv_eq, Real.log_inv], abs_neg]
    calc |Real.log (1 + u)| ≤ 2 * |u| := abs_log_one_add_le (by linarith [neg_abs_le u])
      _ = 2 * (|H i z - H i x₀| / |H i x₀|) := by rw [abs_div]
      _ ≤ 2 * (Δ / m_H) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ hΔ_nn hi_le hm_H_pos (hm_H_le i)) zero_le_two
      _ = (2 / m_H) * Δ := by ring
  have hk_norm : ‖k‖ ≤ (2 / m_H) * Δ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ (hk_coord i).2.2
  have hk_eff : ‖k‖ ≤ δ_eff := calc
    ‖k‖ ≤ (2 / m_H) * Δ := hk_norm
    _ ≤ (2 / m_H) * ((m_H / 2) * δ_eff) :=
        mul_le_mul_of_nonneg_left (hΔ_bound.trans (min_le_right _ _)) (by positivity)
    _ = δ_eff := by field_simp [hm_H_pos.ne']
  have hk_le_1 : ‖k‖ ≤ 1 := hk_eff.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hz_a_eff : z ∈ Metric.closedBall x₀ a_eff :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (min_le_left _ _)) hz
  obtain ⟨γ, hγ0, hγ_ode, _, _, hγ_disp, hγ_exp⟩ := hflow k
    (hk_eff.trans ((min_le_left _ _).trans (min_le_left _ _))) z
    (Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _)) hz_a_eff)
  have herr_Ψ : ‖pseudoCorrectStep Ψ H v x₀ z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1) :=
    (pseudoCorrectStep_apply Ψ H v x₀ z).symm ▸ hΨ_err k
      (hk_eff.trans ((min_le_left _ _).trans (min_le_right _ _))) z
      (Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_right _ _)) hz_a_eff)
      γ hγ0 hγ_ode
  have hk_pow_le : ‖k‖ ^ (q + 1) ≤ ‖k‖ := (pow_succ' ‖k‖ q).symm ▸
    mul_le_of_le_one_right (norm_nonneg k) (pow_le_one₀ (norm_nonneg k) hk_le_1)
  have hk_disp_half : (C_Ψ + C_flow) * ‖k‖ ≤ R_H / 2 := calc
    (C_Ψ + C_flow) * ‖k‖ ≤ (C_Ψ + C_flow) * ((R_H / 2) / (C_Ψ + C_flow + 1)) :=
        mul_le_mul_of_nonneg_left (hk_eff.trans ((min_le_right _ _).trans (min_le_right _ _)))
          (by positivity)
    _ = ((C_Ψ + C_flow) / (C_Ψ + C_flow + 1)) * (R_H / 2) := by ring
    _ ≤ 1 * (R_H / 2) := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity : (0 : ℝ) < C_Ψ + C_flow + 1)).mpr (by linarith))
        (by positivity)
    _ = R_H / 2 := one_mul _
  have hz_RH_half : ‖z - x₀‖ < R_H / 2 :=
    (mem_ball_iff_norm.mp hz).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hγ1_ball : γ 1 ∈ Metric.ball x₀ R_H := by
    rw [mem_ball_iff_norm]; have h1 := norm_sub_le_norm_sub_add_norm_sub (γ 1) z x₀
    have h2 := mul_le_mul_of_nonneg_right (by linarith : C_flow ≤ C_Ψ + C_flow) (norm_nonneg k)
    linarith
  have hzhat_ball : pseudoCorrectStep Ψ H v x₀ z ∈ Metric.ball x₀ R_H := by
    rw [mem_ball_iff_norm]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (pseudoCorrectStep Ψ H v x₀ z) (γ 1) x₀
    have h2 := norm_sub_le_norm_sub_add_norm_sub (γ 1) z x₀
    have h3 := mul_le_mul_of_nonneg_left hk_pow_le hC_Ψ
    linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [← show H i (γ 1) = H i x₀ by
      rw [hγ_exp i, Real.exp_log (hk_coord i).1, div_mul_cancel₀ _ (hk_coord i).2.1]]
    calc |H i (pseudoCorrectStep Ψ H v x₀ z) - H i (γ 1)|
        ≤ L_H * ‖pseudoCorrectStep Ψ H v x₀ z - γ 1‖ := hH_lip i _ hzhat_ball _ hγ1_ball
      _ ≤ L_H * (C_Ψ * ((2 / m_H) * Δ) ^ (q + 1)) := mul_le_mul_of_nonneg_left
          (herr_Ψ.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg k) hk_norm (q + 1)) hC_Ψ)) hL_H
      _ = (L_H * C_Ψ * (2 / m_H) ^ (q + 1)) * Δ ^ (q + 1) := by rw [mul_pow]; ring
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (pseudoCorrectStep Ψ H v x₀ z) (γ 1) z
    have h2 := mul_le_mul_of_nonneg_left hk_pow_le hC_Ψ
    have h3 := mul_le_mul_of_nonneg_left hk_norm (by positivity : 0 ≤ C_Ψ + C_flow)
    linarith

end SpatialContraction

/-! ### 5. Pseudo-Invariant-Preserving and `r`-Stage Iterated Convergence -/

section IteratedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single-stage pseudo-homogeneous projection step
`\widehat{\Phi}_h(x) = \mathrm{pseudoCorrectStep}\,\Psi\,H\,v\,x\,(\Phi_h(x))`. -/
noncomputable def pseudoHomProjStep {m : ℕ} (Ψ : (E → E) → ℝ → E → E)
    (Φ : ℝ → E → E) (H : Fin m → E → ℝ) (v : Fin m → E → E) (h : ℝ) (x : E) : E :=
  pseudoCorrectStep Ψ H v x (Φ h x)

/-- Definitional unfolding of `pseudoHomProjStep`. -/
lemma pseudoHomProjStep_def {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (Φ : ℝ → E → E) (H : Fin m → E → ℝ)
    (v : Fin m → E → E) (h : ℝ) (x : E) :
    pseudoHomProjStep Ψ Φ H v h x = pseudoCorrectStep Ψ H v x (Φ h x) := by rfl

/-- Evaluation formula for `pseudoHomProjStep`. -/
@[simp, grind =] lemma pseudoHomProjStep_apply {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (Φ : ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (h : ℝ) (x : E) :
    pseudoHomProjStep Ψ Φ H v h x = pseudoCorrectStep Ψ H v x (Φ h x) := by rfl

/-- `r`-stage iterated pseudo-homogeneous projection step
`\widehat{\Phi}_h^{(r)}(x) = (\mathrm{pseudoCorrectStep}\,\Psi\,H\,v\,x)^{[r]}(\Phi_h(x))`. -/
noncomputable def iteratedPseudoHomProjStep {m : ℕ} (Ψ : (E → E) → ℝ → E → E)
    (Φ : ℝ → E → E) (H : Fin m → E → ℝ) (v : Fin m → E → E) (r : ℕ) (h : ℝ) (x : E) : E :=
  (pseudoCorrectStep Ψ H v x)^[r] (Φ h x)

/-- Definitional unfolding of `iteratedPseudoHomProjStep`. -/
lemma iteratedPseudoHomProjStep_def {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (Φ : ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (r : ℕ) (h : ℝ) (x : E) :
    iteratedPseudoHomProjStep Ψ Φ H v r h x = (pseudoCorrectStep Ψ H v x)^[r] (Φ h x) := by rfl

/-- Evaluation formula for `iteratedPseudoHomProjStep`. -/
@[simp, grind =] lemma iteratedPseudoHomProjStep_apply {m : ℕ} (Ψ : (E → E) → ℝ → E → E)
    (Φ : ℝ → E → E) (H : Fin m → E → ℝ) (v : Fin m → E → E) (r : ℕ) (h : ℝ) (x : E) :
    iteratedPseudoHomProjStep Ψ Φ H v r h x = (pseudoCorrectStep Ψ H v x)^[r] (Φ h x) := by rfl

/-- Zero stages of `iteratedPseudoHomProjStep` recover the base step `Φ h x`. -/
theorem iteratedPseudoHomProjStep_zero {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (Φ : ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (h : ℝ) (x : E) :
    iteratedPseudoHomProjStep Ψ Φ H v 0 h x = Φ h x := by rfl

/-- One stage of `iteratedPseudoHomProjStep` equals `pseudoHomProjStep Ψ Φ H v h x`. -/
theorem iteratedPseudoHomProjStep_one {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (Φ : ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (h : ℝ) (x : E) :
    iteratedPseudoHomProjStep Ψ Φ H v 1 h x = pseudoHomProjStep Ψ Φ H v h x := by rfl

/-- Stage recurrence for `iteratedPseudoHomProjStep`. -/
theorem iteratedPseudoHomProjStep_succ {m : ℕ} (Ψ : (E → E) → ℝ → E → E) (Φ : ℝ → E → E)
    (H : Fin m → E → ℝ) (v : Fin m → E → E) (r : ℕ) (h : ℝ) (x : E) :
    iteratedPseudoHomProjStep Ψ Φ H v (r + 1) h x =
      pseudoCorrectStep Ψ H v x (iteratedPseudoHomProjStep Ψ Φ H v r h x) :=
  Function.iterate_succ_apply' _ _ _

private def expSeq (q : ℕ) : ℕ → ℕ | 0 => 0 | s + 1 => (q + 1) * expSeq q s + 1

private lemma iteratedPseudoHomProjStep_bounds {m p q : ℕ} (hq : 1 ≤ q)
    {Ψ : (E → E) → ℝ → E → E} {Φ φ : ℝ → E → E} {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hΨ : ∃ (a₀ δ₀ C_Ψ : ℝ), 0 < a₀ ∧ 0 < δ₀ ∧ 0 ≤ C_Ψ ∧ ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ₀ →
      ∀ z ∈ Metric.closedBall x₀ a₀, ∀ γ : ℝ → E, γ 0 = z → (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
      ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1))
    (hφ_lim : Tendsto (fun h : ℝ ↦ φ h x₀) (𝓝 0) (𝓝 x₀))
    (hφ_inv : ∀ h : ℝ, ∀ i : Fin m, H i (φ h x₀) = H i x₀)
    (hΦ : (fun h : ℝ ↦ ‖Φ h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) :
    ∀ r : ℕ, (∀ i : Fin m, (fun h : ℝ ↦ |H i (iteratedPseudoHomProjStep Ψ Φ H v r h x₀) - H i x₀|)
        =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ ((p + 1) * (q + 1) ^ r)) ∧
      ((fun h : ℝ ↦ ‖iteratedPseudoHomProjStep Ψ Φ H v r h x₀ - φ h x₀‖)
        =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) := by
  obtain ⟨ρ, C_inv, C_disp, hρ, _hC_inv, hC_disp, hcontr⟩ :=
    pseudoCorrectStep_spatial_contraction hH hv hdet hx₀ hΨ
  obtain ⟨R_H, L_H, hR_H, hL_H, hH_lip⟩ := exists_lipschitz_invariants hH
  obtain ⟨C_Φ, hC_Φ_ev⟩ := hΦ.bound
  let C_Φ' : ℝ := max C_Φ 0
  have hΦ_bound : ∀ᶠ h : ℝ in 𝓝 0, ‖Φ h x₀ - φ h x₀‖ ≤ C_Φ' * |h| ^ (p + 1) :=
    hC_Φ_ev.mono fun h hh ↦ by
      have hnn : 0 ≤ |h| ^ (p + 1) := by positivity
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hnn] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  have hpow_lim : Tendsto (fun h : ℝ ↦ |h| ^ (p + 1)) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero p)] using
      (continuous_abs.continuousAt.tendsto (x := (0 : ℝ))).pow (p + 1)
  have hΦ_lim : Tendsto (fun h : ℝ ↦ Φ h x₀) (𝓝 0) (𝓝 x₀) := by
    simpa [sub_add_cancel] using (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hΦ_bound
      (by simpa using hpow_lim.const_mul C_Φ'))).add hφ_lim
  let C_inv' : ℝ := max C_inv 1
  have hC_inv'_pos : 0 < C_inv' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hall : ∀ᶠ h : ℝ in 𝓝 0, ∀ s : ℕ,
      let z_s := iteratedPseudoHomProjStep Ψ Φ H v s h x₀
      let Δ_s := ⨆ j : Fin m, |H j z_s - H j x₀|
      z_s ∈ Metric.ball x₀ ρ ∧
        ‖z_s - Φ h x₀‖ ≤ 2 * C_disp * (L_H * C_Φ' * |h| ^ (p + 1)) * (1 - (1 / 2 : ℝ) ^ s) ∧
        Δ_s ≤ (1 / 2 : ℝ) ^ s * (L_H * C_Φ' * |h| ^ (p + 1)) ∧
        Δ_s ≤ C_inv' ^ (expSeq q s) * (L_H * C_Φ' * |h| ^ (p + 1)) ^ ((q + 1) ^ s) := by
    filter_upwards [hΦ_bound, hφ_lim.eventually (Metric.ball_mem_nhds x₀ hR_H),
      hΦ_lim.eventually (Metric.ball_mem_nhds x₀ hR_H),
      hΦ_lim.eventually (Metric.ball_mem_nhds x₀ (half_pos hρ)),
      (hpow_lim.const_mul (L_H * C_Φ')).eventually
        (by convert ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C_inv')); ring),
      ((hpow_lim.const_mul (L_H * C_Φ')).const_mul (2 * C_disp)).eventually
        (by convert gt_mem_nhds (half_pos hρ); ring)] with h hΦh hφRH hΦRH hΦhalf hs1 hs2 s
    let Δ₀_ub : ℝ := L_H * C_Φ' * |h| ^ (p + 1)
    induction s with
    | zero =>
      simp only [iteratedPseudoHomProjStep_zero, expSeq, pow_zero, sub_self, mul_zero,
        norm_zero, le_refl, one_mul, pow_one]
      have hΔ0_le : (⨆ j : Fin m, |H j (Φ h x₀) - H j x₀|) ≤ Δ₀_ub :=
        Real.iSup_le (fun j ↦ by
          rw [← hφ_inv h j]
          exact (hH_lip j _ hΦRH _ hφRH).trans
            ((mul_le_mul_of_nonneg_left hΦh hL_H).trans_eq (by ring))) (by positivity)
      rw [dist_eq_norm] at hΦhalf; rw [Metric.mem_ball, dist_eq_norm]
      exact ⟨by linarith, trivial, hΔ0_le, hΔ0_le⟩
    | succ s ih =>
      rcases ih with ⟨hz_ball, hdisp_s, hΔ_half, hΔ_pow⟩
      rw [iteratedPseudoHomProjStep_succ]
      set z_s := iteratedPseudoHomProjStep Ψ Φ H v s h x₀
      set Δ_s := ⨆ j : Fin m, |H j z_s - H j x₀|
      have hΔ_s_nn : 0 ≤ Δ_s := by
        by_cases hm : 0 < m
        · exact (abs_nonneg _).trans
            (le_ciSup (Finite.bddAbove_range (fun j : Fin m ↦ |H j z_s - H j x₀|)) ⟨0, hm⟩)
        · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; simp [Δ_s]
      obtain ⟨hinv_step, hdisp_step⟩ := hcontr z_s hz_ball
      have hΔ_next_le : (⨆ j : Fin m, |H j (pseudoCorrectStep Ψ H v x₀ z_s) - H j x₀|) ≤
          C_inv' * Δ_s ^ (q + 1) := Real.iSup_le (fun j ↦
        (hinv_step j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        (by positivity)
      have hΔ_s_le_ub : Δ_s ≤ Δ₀_ub := hΔ_half.trans
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) (by norm_num)))
      have hΔ_s_le_1 : Δ_s ≤ 1 := hΔ_s_le_ub.trans (hs1.trans ((div_le_one
        (by linarith : (0 : ℝ) < 2 * C_inv')).mpr (by linarith [le_max_right C_inv (1 : ℝ)])))
      have hCΔ₀ : C_inv' * Δ₀_ub ≤ 1 / 2 := calc
        C_inv' * Δ₀_ub ≤ C_inv' * (1 / (2 * C_inv')) := mul_le_mul_of_nonneg_left hs1 hC_inv'_pos.le
        _ = 1 / 2 := by field_simp [hC_inv'_pos.ne']
      have hdisp1 : ‖pseudoCorrectStep Ψ H v x₀ z_s - Φ h x₀‖ ≤
          2 * C_disp * Δ₀_ub * (1 - (1 / 2 : ℝ) ^ (s + 1)) := calc
        ‖pseudoCorrectStep Ψ H v x₀ z_s - Φ h x₀‖
            ≤ ‖pseudoCorrectStep Ψ H v x₀ z_s - z_s‖ + ‖z_s - Φ h x₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C_disp * Δ_s + 2 * C_disp * Δ₀_ub * (1 - (1 / 2 : ℝ) ^ s) :=
              add_le_add hdisp_step hdisp_s
        _ ≤ C_disp * ((1 / 2 : ℝ) ^ s * Δ₀_ub) + 2 * C_disp * Δ₀_ub * (1 - (1 / 2 : ℝ) ^ s) :=
              add_le_add (mul_le_mul_of_nonneg_left hΔ_half hC_disp) le_rfl
        _ = 2 * C_disp * Δ₀_ub * (1 - (1 / 2 : ℝ) ^ (s + 1)) := by rw [pow_succ']; ring
      refine ⟨?_, hdisp1, ?_, ?_⟩
      · rw [dist_eq_norm] at hΦhalf; rw [Metric.mem_ball, dist_eq_norm]
        have htri := norm_sub_le_norm_sub_add_norm_sub (pseudoCorrectStep Ψ H v x₀ z_s) (Φ h x₀) x₀
        have hgeom := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * C_disp * Δ₀_ub)
          (sub_le_self (1 : ℝ) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s + 1)))
        linarith
      · calc (⨆ j : Fin m, |H j (pseudoCorrectStep Ψ H v x₀ z_s) - H j x₀|)
            ≤ C_inv' * Δ_s ^ (q + 1) := hΔ_next_le
          _ = (C_inv' * Δ_s ^ q) * Δ_s := by rw [pow_succ]; ring
          _ ≤ (C_inv' * Δ₀_ub) * Δ_s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((pow_le_pow_of_le_one hΔ_s_nn hΔ_s_le_1 hq).trans (by simpa using hΔ_s_le_ub))
              hC_inv'_pos.le) hΔ_s_nn
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ s * Δ₀_ub) :=
              mul_le_mul hCΔ₀ hΔ_half hΔ_s_nn (by positivity)
          _ = (1 / 2 : ℝ) ^ (s + 1) * Δ₀_ub := by rw [pow_succ']; ring
      · calc (⨆ j : Fin m, |H j (pseudoCorrectStep Ψ H v x₀ z_s) - H j x₀|)
            ≤ C_inv' * Δ_s ^ (q + 1) := hΔ_next_le
          _ ≤ C_inv' * (C_inv' ^ (expSeq q s) * Δ₀_ub ^ ((q + 1) ^ s)) ^ (q + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ_s_nn hΔ_pow (q + 1)) hC_inv'_pos.le
          _ = C_inv' ^ ((q + 1) * expSeq q s + 1) * Δ₀_ub ^ ((q + 1) ^ (s + 1)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ', pow_succ' (q + 1) s]; ring
  intro r
  refine ⟨fun i ↦ Asymptotics.IsBigO.of_bound
      (C_inv' ^ (expSeq q r) * (L_H * C_Φ') ^ ((q + 1) ^ r)) ?_,
    Asymptotics.IsBigO.of_bound ((2 * C_disp * L_H + 1) * C_Φ') ?_⟩
  · filter_upwards [hall] with h hh; rcases hh r with ⟨_, _, _, hpow⟩
    rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (by positivity)]
    calc |H i (iteratedPseudoHomProjStep Ψ Φ H v r h x₀) - H i x₀|
        ≤ ⨆ j : Fin m, |H j (iteratedPseudoHomProjStep Ψ Φ H v r h x₀) - H j x₀| :=
          le_ciSup (Finite.bddAbove_range
            (fun j : Fin m ↦ |H j (iteratedPseudoHomProjStep Ψ Φ H v r h x₀) - H j x₀|)) i
      _ ≤ C_inv' ^ (expSeq q r) * (L_H * C_Φ' * |h| ^ (p + 1)) ^ ((q + 1) ^ r) := hpow
      _ = (C_inv' ^ (expSeq q r) * (L_H * C_Φ') ^ ((q + 1) ^ r)) *
            |h| ^ ((p + 1) * (q + 1) ^ r) := by rw [mul_pow, ← pow_mul]; ring
  · filter_upwards [hall, hΦ_bound] with h hh hΦh; rcases hh r with ⟨_, hdisp, _, _⟩
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    have htri := (norm_sub_le_norm_sub_add_norm_sub
      (iteratedPseudoHomProjStep Ψ Φ H v r h x₀) (Φ h x₀) (φ h x₀)).trans (add_le_add hdisp hΦh)
    have hgeom := mul_le_of_le_one_right
      (by positivity : 0 ≤ 2 * C_disp * (L_H * C_Φ' * |h| ^ (p + 1)))
      (sub_le_self (1 : ℝ) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r))
    linarith [mul_le_mul_of_nonneg_left hΦh (by positivity : 0 ≤ 2 * C_disp * L_H)]

/-- `r`-stage superlinear invariant error bound:
`|H_i(\widehat{\Phi}_h^{(r)}(x₀)) - H_i(x₀)| = O(|h|^{(p+1)(q+1)^r})`. -/
theorem abs_apply_iteratedPseudoHomProjStep_sub_isBigO {m p q : ℕ} (hq : 1 ≤ q)
    {Ψ : (E → E) → ℝ → E → E} {Φ φ : ℝ → E → E} {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hΨ : ∃ (a₀ δ₀ C_Ψ : ℝ), 0 < a₀ ∧ 0 < δ₀ ∧ 0 ≤ C_Ψ ∧ ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ₀ →
      ∀ z ∈ Metric.closedBall x₀ a₀, ∀ γ : ℝ → E, γ 0 = z → (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
      ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1))
    (hφ_lim : Tendsto (fun h : ℝ ↦ φ h x₀) (𝓝 0) (𝓝 x₀))
    (hφ_inv : ∀ h : ℝ, ∀ i : Fin m, H i (φ h x₀) = H i x₀)
    (hΦ : (fun h : ℝ ↦ ‖Φ h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1))
    (r : ℕ) (i : Fin m) :
    (fun h : ℝ ↦ |H i (iteratedPseudoHomProjStep Ψ Φ H v r h x₀) - H i x₀|) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ |h| ^ ((p + 1) * (q + 1) ^ r) :=
  (iteratedPseudoHomProjStep_bounds hq hH hv hdet hx₀ hΨ hφ_lim hφ_inv hΦ r).1 i

/-- `r`-stage state local error order retention:
`‖\widehat{\Phi}_h^{(r)}(x₀) - \varphi_h(x₀)‖ = O(|h|^{p+1})`. -/
theorem norm_iteratedPseudoHomProjStep_sub_flow_isBigO {m p q : ℕ} (hq : 1 ≤ q)
    {Ψ : (E → E) → ℝ → E → E} {Φ φ : ℝ → E → E} {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hΨ : ∃ (a₀ δ₀ C_Ψ : ℝ), 0 < a₀ ∧ 0 < δ₀ ∧ 0 ≤ C_Ψ ∧ ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ₀ →
      ∀ z ∈ Metric.closedBall x₀ a₀, ∀ γ : ℝ → E, γ 0 = z → (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
      ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1))
    (hφ_lim : Tendsto (fun h : ℝ ↦ φ h x₀) (𝓝 0) (𝓝 x₀))
    (hφ_inv : ∀ h : ℝ, ∀ i : Fin m, H i (φ h x₀) = H i x₀)
    (hΦ : (fun h : ℝ ↦ ‖Φ h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) (r : ℕ) :
    (fun h : ℝ ↦ ‖iteratedPseudoHomProjStep Ψ Φ H v r h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ |h| ^ (p + 1) :=
  (iteratedPseudoHomProjStep_bounds hq hH hv hdet hx₀ hΨ hφ_lim hφ_inv hΦ r).2

/-- Single-stage pseudo-invariant preservation of order `(p + 1) * (q + 1)`:
`|H_i(\widehat{\Phi}_h(x₀)) - H_i(x₀)| = O(|h|^{(p+1)(q+1)})`. -/
theorem abs_apply_pseudoHomProjStep_sub_isBigO {m p q : ℕ} (hq : 1 ≤ q)
    {Ψ : (E → E) → ℝ → E → E} {Φ φ : ℝ → E → E} {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hΨ : ∃ (a₀ δ₀ C_Ψ : ℝ), 0 < a₀ ∧ 0 < δ₀ ∧ 0 ≤ C_Ψ ∧ ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ₀ →
      ∀ z ∈ Metric.closedBall x₀ a₀, ∀ γ : ℝ → E, γ 0 = z → (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
      ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1))
    (hφ_lim : Tendsto (fun h : ℝ ↦ φ h x₀) (𝓝 0) (𝓝 x₀))
    (hφ_inv : ∀ h : ℝ, ∀ i : Fin m, H i (φ h x₀) = H i x₀)
    (hΦ : (fun h : ℝ ↦ ‖Φ h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) (i : Fin m) :
    (fun h : ℝ ↦ |H i (pseudoHomProjStep Ψ Φ H v h x₀) - H i x₀|) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ |h| ^ ((p + 1) * (q + 1)) := by
  simpa using abs_apply_iteratedPseudoHomProjStep_sub_isBigO
    hq hH hv hdet hx₀ hΨ hφ_lim hφ_inv hΦ 1 i

/-- Single-stage state local error order retention:
`‖\widehat{\Phi}_h(x₀) - \varphi_h(x₀)‖ = O(|h|^{p+1})`. -/
theorem norm_pseudoHomProjStep_sub_flow_isBigO {m p q : ℕ} (hq : 1 ≤ q)
    {Ψ : (E → E) → ℝ → E → E} {Φ φ : ℝ → E → E} {H : Fin m → E → ℝ} {v : Fin m → E → E} {x₀ : E}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 2 (H i) x₀) (hv : ∀ j : Fin m, ContDiffAt ℝ 1 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hΨ : ∃ (a₀ δ₀ C_Ψ : ℝ), 0 < a₀ ∧ 0 < δ₀ ∧ 0 ≤ C_Ψ ∧ ∀ (k : Fin m → ℝ), ‖k‖ ≤ δ₀ →
      ∀ z ∈ Metric.closedBall x₀ a₀, ∀ γ : ℝ → E, γ 0 = z → (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (nonlinearHomGenerator H v k (γ τ)) (Set.Icc 0 1) τ) →
      ‖Ψ (nonlinearHomGenerator H v k) 1 z - γ 1‖ ≤ C_Ψ * ‖k‖ ^ (q + 1))
    (hφ_lim : Tendsto (fun h : ℝ ↦ φ h x₀) (𝓝 0) (𝓝 x₀))
    (hφ_inv : ∀ h : ℝ, ∀ i : Fin m, H i (φ h x₀) = H i x₀)
    (hΦ : (fun h : ℝ ↦ ‖Φ h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) :
    (fun h : ℝ ↦ ‖pseudoHomProjStep Ψ Φ H v h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)]
      fun h : ℝ ↦ |h| ^ (p + 1) :=
  norm_iteratedPseudoHomProjStep_sub_flow_isBigO hq hH hv hdet hx₀ hΨ hφ_lim hφ_inv hΦ 1

end IteratedConvergence

/-! ### 6. Finite-Dimensional `ContDiffAt` Wrapper and Concrete Orthogonal Witness -/

section WrapperAndWitness

/-- Finite-dimensional `ContDiffAt` end-to-end theorem on `EuclideanSpace ℝ (Fin n)`:
under `C^4` regularity of `H_i`, `H_i(x₀) ≠ 0`, `C^3` regularity of `v_j`, invertibility of
`gradDirectionMatrix H v x₀`, invariant preservation `H_i(\varphi_h(x₀)) = H_i(x₀)` with
`\varphi_h(x₀) \to x₀`, and order-`p` base accuracy `‖\Phi_h(x₀) - \varphi_h(x₀)‖ = O(|h|^{p+1})`,
the `r`-stage iterated Heun pseudo-projection method achieves `O(|h|^{(p+1) 3^r})` invariant error
and `O(|h|^{p+1})` state accuracy. -/
theorem iteratedPseudoHomProjStep_heun_of_contDiffAt {n m p r : ℕ}
    {H : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Φ φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hH : ∀ i : Fin m, ContDiffAt ℝ 4 (H i) x₀) (hx₀ : ∀ i : Fin m, H i x₀ ≠ 0)
    (hv : ∀ j : Fin m, ContDiffAt ℝ 3 (v j) x₀)
    (hdet : IsUnit (gradDirectionMatrix H v x₀).det)
    (hφ_lim : Tendsto (fun h : ℝ ↦ φ h x₀) (𝓝 0) (𝓝 x₀))
    (hφ_inv : ∀ h : ℝ, ∀ i : Fin m, H i (φ h x₀) = H i x₀)
    (hΦ : (fun h : ℝ ↦ ‖Φ h x₀ - φ h x₀‖) =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) :
    (∀ i : Fin m, (fun h : ℝ ↦ |H i (iteratedPseudoHomProjStep heunStep Φ H v r h x₀) - H i x₀|)
        =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ ((p + 1) * 3 ^ r)) ∧
      ((fun h : ℝ ↦ ‖iteratedPseudoHomProjStep heunStep Φ H v r h x₀ - φ h x₀‖)
        =O[𝓝 (0 : ℝ)] fun h : ℝ ↦ |h| ^ (p + 1)) := by
  obtain ⟨a, δ, C, ha, hδ, hC, hheun⟩ := norm_heunStep_nonlinearHomGenerator_sub_le hH hv hdet
  exact ⟨fun i ↦ abs_apply_iteratedPseudoHomProjStep_sub_isBigO (q := 2) (by norm_num)
      (fun j ↦ (hH j).of_le (by norm_num)) (fun j ↦ (hv j).of_le (by norm_num)) hdet hx₀
      ⟨a / 2, δ, C, half_pos ha, hδ, hC, hheun⟩ hφ_lim hφ_inv hΦ r i,
    norm_iteratedPseudoHomProjStep_sub_flow_isBigO (q := 2) (by norm_num)
      (fun j ↦ (hH j).of_le (by norm_num)) (fun j ↦ (hv j).of_le (by norm_num)) hdet hx₀
      ⟨a / 2, δ, C, half_pos ha, hδ, hC, hheun⟩ hφ_lim hφ_inv hΦ r⟩

private lemma hasGradientAt_witness_zero (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2))
      (WithLp.toLp 2 ![x 0, x 1, 0]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 _ 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 _ 1
  exact ((((p0.hasFDerivAt.pow 2).add (p1.hasFDerivAt.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by simp [p0, p1]) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2))
        ((1 / 2 : ℝ) • (((2 : ℝ) * x 0) • p0 + ((2 : ℝ) * x 1) • p1)) x).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [p0, p1, dotProduct, Fin.sum_univ_three]; ring)

private lemma hasGradientAt_witness_one (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (WithLp.toLp 2 ![0, 0, 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three])

/-- Concrete multi-invariant orthogonal minimum-norm witness on `EuclideanSpace ℝ (Fin 3)` with
two invariants `H_0(x) = \frac{1}{2}(x_0^2 + x_1^2)` and `H_1(x) = x_2`: at `x₀ = (3, 4, 2)` and
target degrees `k = (2, -1)`, the orthogonal generator `g_\perp(x₀; k) = (3, 4, -2)` satisfies
the exact Euler equations, has invertible Gram matrix `diag(25, 1)`, and strictly minimizes the
Euclidean norm against an explicit feasible competitor `w = (-1, 7, -2)`. -/
private theorem nonlinearHomGenerator_orthogonal_witness :
    let H : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      ![fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2), fun z ↦ z 2]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i ↦ gradient (H i)
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 4, 2]
    let k : Fin 2 → ℝ := ![2, -1]
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 7, -2]
    IsUnit (gradDirectionMatrix H v x₀).det ∧
      (∀ i : Fin 2, ⟪nonlinearHomGenerator H v k x₀, gradient (H i) x₀⟫_ℝ = k i * H i x₀) ∧
      (∀ i : Fin 2, ⟪w, gradient (H i) x₀⟫_ℝ = k i * H i x₀) ∧
      ‖nonlinearHomGenerator H v k x₀‖ < ‖w‖ := by
  intro H v x₀ k w
  have hg0 : ∀ x, gradient (H 0) x = WithLp.toLp 2 ![x 0, x 1, 0] :=
    fun x ↦ (hasGradientAt_witness_zero x).gradient
  have hg1 : ∀ x, gradient (H 1) x = WithLp.toLp 2 ![0, 0, 1] :=
    fun x ↦ (hasGradientAt_witness_one x).gradient
  have hM : gradDirectionMatrix H v x₀ = !![(25 : ℝ), 0; 0, 1] := by
    ext i j; simp only [gradDirectionMatrix_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct]; dsimp only [v]
    fin_cases i <;> fin_cases j <;> simp [hg0, hg1, x₀, dotProduct, Fin.sum_univ_three]
    norm_num
  have hdet : IsUnit (gradDirectionMatrix H v x₀).det := by rw [hM, Matrix.det_fin_two]; norm_num
  have hw : ∀ i : Fin 2, ⟪w, gradient (H i) x₀⟫_ℝ = k i * H i x₀ := by
    rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · rw [hg0, EuclideanSpace.inner_eq_star_dotProduct]
      simp [H, k, w, x₀, dotProduct, Fin.sum_univ_three]; norm_num
    · rw [hg1, EuclideanSpace.inner_eq_star_dotProduct]
      simp [H, k, w, x₀, dotProduct, Fin.sum_univ_three]
  have hg_val : nonlinearHomGenerator H v k x₀ = WithLp.toLp 2 ![3, 4, -2] := by
    have hMinv : (gradDirectionMatrix H v x₀)⁻¹ = !![(1 / 25 : ℝ), 0; 0, 1] := by
      rw [hM]; refine Matrix.inv_eq_right_inv ?_; ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ext idx; rw [nonlinearHomGenerator_apply, hMinv, Fin.sum_univ_two]; dsimp only [v]
    simp only [Fin.isValue, hg0, hg1]
    fin_cases idx <;> simp [H, k, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hne : w ≠ nonlinearHomGenerator H v k x₀ := by
    rw [hg_val]; intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq; simp [w] at h0; norm_num at h0
  exact ⟨hdet, inner_nonlinearHomGenerator_gradient H v k x₀ hdet, hw,
    norm_nonlinearHomGenerator_gradient_lt H k x₀ hdet hw hne⟩
end WrapperAndWitness
end PaperLib.NumericalAnalysis
