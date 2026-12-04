/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianSolver
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianCollar
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianRadial

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Global $k$-Hessian Comparison Principles and Cutoff Helpers

This module establishes global and local barrier comparison principles for bounded $C^2$
solutions of the perturbed whole-space $k$-Hessian equation
$F_k(D^2 u + (\varepsilon - c u + q) I) = f$, together with smooth cutoff and $C^2$-bound helpers
used by global $k$-admissible extensions and almost-$k$-harmonic replacements:

1. **Strict scalar-shift monotonicity** (`elemSymmMatrix_add_smul_one_ge`,
   `elemSymmMatrix_lt_add_smul_one`): $S_k(A) + \binom{N}{k} s^k \le S_k(A + s I)$ on
   $\overline{\Gamma}_k$.
2. **Global and local comparison principles** (`global_kHessian_le_of_upper_barrier`,
   `global_kHessian_ge_of_lower_barrier`, `local_kHessian_le_on_open`): comparison via the
   radially growing test function $\psi_0(x) = \sqrt{1 + \|x\|^2}$
   ($0 \preceq D^2 \psi_0 \preceq I$).
3. **Smooth $C^2$-bound and cutoff primitives** (`exists_c2_bounds_of_eq_const_outside_ball`,
   `smoothPosPart_nonneg`, `exists_deriv_smoothStep_bound`, `exists_smooth_cutoff_small_outer`).

## Main declarations

* `TauCeti.PDE.elemSymmMatrix_add_smul_one_ge`
* `TauCeti.PDE.elemSymmMatrix_lt_add_smul_one`
* `TauCeti.PDE.global_kHessian_le_of_upper_barrier`
* `TauCeti.PDE.global_kHessian_ge_of_lower_barrier`
* `TauCeti.PDE.local_kHessian_le_on_open`
* `TauCeti.PDE.exists_c2_bounds_of_eq_const_outside_ball`
* `TauCeti.PDE.smoothPosPart_nonneg`
* `TauCeti.PDE.exists_deriv_smoothStep_bound`
* `TauCeti.PDE.exists_smooth_cutoff_small_outer`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.Operator RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Matrix Cone, Local Maximum, and Growth-Barrier Helpers -/

section ComparisonHelpers

variable {N : ℕ}

/-- Strict monotonicity of $S_k$ under positive scalar shifts on $\overline{\Gamma}_k$:
$S_k(A) + \binom{N}{k} s^k \le S_k(A + s I)$ whenever $1 \le k \le N$, $A \in \overline{\Gamma}_k$,
and $s \ge 0$. -/
theorem elemSymmMatrix_add_smul_one_ge {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) {s : ℝ} (hs : 0 ≤ s) :
    elemSymmMatrix k A + (Nat.choose N k : ℝ) * s ^ k ≤ elemSymmMatrix k (A + s • 1) := by
  rw [kw_elemSymm_add_smul_one hkN A s, Finset.sum_range_succ]
  have hlast : (Nat.choose (N - k) (k - k) : ℝ) * s ^ (k - k) * elemSymmMatrix k A =
      elemSymmMatrix k A := by
    simp
  rw [hlast, add_comm]
  refine add_le_add_left ?_ _
  have hnonneg : ∀ m ∈ Finset.range k,
      0 ≤ (Nat.choose (N - m) (k - m) : ℝ) * s ^ (k - m) * elemSymmMatrix m A := fun m hm ↦ by
    have hmk : m < k := Finset.mem_range.mp hm
    have hSm : 0 ≤ elemSymmMatrix m A := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · exact ((isKAdmissibleMatrix_iff k A).mp hA).2 m (by omega) hmk.le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs _)) hSm
  have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have h0eq : (Nat.choose (N - 0) (k - 0) : ℝ) * s ^ (k - 0) * elemSymmMatrix 0 A =
      (Nat.choose N k : ℝ) * s ^ k := by simp
  rw [← h0eq]
  exact Finset.single_le_sum hnonneg h0mem

/-- Strict inequality $S_k(A) < S_k(A + s I)$ for $1 \le k \le N$, $A \in \overline{\Gamma}_k$,
and $s > 0$. -/
theorem elemSymmMatrix_lt_add_smul_one {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsKAdmissibleMatrix k A) {s : ℝ} (hs : 0 < s) :
    elemSymmMatrix k A < elemSymmMatrix k (A + s • 1) := by
  have hge := elemSymmMatrix_add_smul_one_ge hk1 hkN hA hs.le
  have hpos : 0 < (Nat.choose N k : ℝ) * s ^ k :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkN)) (pow_pos hs k)
  linarith

/-- At a local maximum $x_m$ of a $C^2$ function $w$, the Hessian quadratic form is nonpositive. -/
private lemma quadForm_hessianMatrix_nonpos_of_isLocalMax
    {w : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hw : ContDiffAt ℝ 2 w x) (hmax : IsLocalMax w x) (ξ : Fin N → ℝ) :
    ξ ⬝ᵥ (euclidHessian w x *ᵥ ξ) ≤ 0 := by
  have h := fderiv_fderiv_self_nonpos_of_isLocalMax
    (((hw.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt_one)
    hmax (WithLp.toLp 2 ξ)
  rwa [fderiv_fderiv_eq_dotProduct_hessianMatrix hw] at h

/-- Growth barrier $\psi_0(x) = \sqrt{1 + \|x\|^2}$: smooth, $\psi_0(x) \ge \max(1, \|x\|)$, and
$0 \preceq D^2 \psi_0(x) \preceq I$ everywhere on $\mathbb{R}^N$. -/
private lemma growthBarrier_props :
    let ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2)
    ContDiff ℝ 2 ψ₀ ∧
    (∀ x, 1 ≤ ψ₀ x) ∧
    (∀ x, ‖x‖ ≤ ψ₀ x) ∧
    (∀ x (ξ : Fin N → ℝ), 0 ≤ ξ ⬝ᵥ (euclidHessian ψ₀ x *ᵥ ξ) ∧
      ξ ⬝ᵥ (euclidHessian ψ₀ x *ᵥ ξ) ≤ ξ ⬝ᵥ ξ) := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t)
  let ψ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ g (‖x - (0 : EuclideanSpace ℝ (Fin N))‖ ^ 2)
  have hψ₀_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (1 + ‖x‖ ^ 2)) = ψ₀ := by
    ext x; simp [ψ₀, g]
  rw [hψ₀_eq]
  have hsqrt_cd : ∀ s : ℝ, s ≠ 0 → ContDiffAt ℝ 2 Real.sqrt s := fun s hs ↦ by
    have heq : Real.sqrt = fun u : ℝ ↦ u ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    rw [heq]
    exact Real.contDiffAt_rpow_const_of_ne hs
  have hsqrt_deriv : ∀ s : ℝ, 0 < s → HasDerivAt Real.sqrt ((2 * Real.sqrt s)⁻¹) s := fun s hs ↦ by
    have heq : Real.sqrt = fun u : ℝ ↦ u ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
    rw [heq]
    have h := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 2 : ℝ)) (Or.inl hs.ne')
    convert h using 1
    have hsq_pos : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
    have hneg : s ^ ((1 / 2 : ℝ) - 1) = (s ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le]
    dsimp only; rw [hneg]; field_simp [hsq_pos.ne']
  have hg_cd : ∀ t : ℝ, 0 ≤ t → ContDiffAt ℝ 2 g t := fun t ht ↦ by
    have h1 : (1 + t) ≠ 0 := by linarith
    have hadd : ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 + s) t :=
      (contDiff_const.add contDiff_id).contDiffAt
    exact (hsqrt_cd (1 + t) h1).comp t hadd
  have hnorm_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - 0‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x - 0‖ ^ 2) =
        fun x ↦ ∑ i : Fin N, (EuclideanSpace.proj i x) ^ 2 := by
      ext x
      rw [sub_zero, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ContDiff.sum fun i _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
  have hψ₀_cd : ContDiff ℝ 2 ψ₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    change ContDiffAt ℝ 2 (g ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y - 0‖ ^ 2) x
    exact (hg_cd (‖x - 0‖ ^ 2) (sq_nonneg _)).comp x hnorm_cd.contDiffAt
  have hg_d1 : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((2 * Real.sqrt (1 + t))⁻¹) t := fun t ht ↦ by
    have h1 : 0 < 1 + t := by linarith
    have h := (hsqrt_deriv (1 + t) h1).comp t ((hasDerivAt_id t).const_add 1)
    simpa [g, Function.comp_def, mul_one] using h
  have hg_d1_eq : ∀ t : ℝ, 0 ≤ t → deriv g t = (2 * Real.sqrt (1 + t))⁻¹ := fun t ht ↦
    (hg_d1 t ht).deriv
  have hg_d2 : ∀ t : ℝ, 0 ≤ t →
      deriv (deriv g) t = -(4 * (Real.sqrt (1 + t)) ^ 3)⁻¹ := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    have hsq_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr hpos
    have hev : deriv g =ᶠ[𝓝 t] fun s ↦ (2 * Real.sqrt (1 + s))⁻¹ := by
      have hopen : IsOpen (Set.Ioi (-1 / 2 : ℝ)) := isOpen_Ioi
      filter_upwards [hopen.mem_nhds (show (-1 / 2 : ℝ) < t by linarith)] with s hs
      have hs' : 0 < 1 + s := by
        have : -1 / 2 < s := hs
        linarith
      have hd := (hsqrt_deriv (1 + s) hs').comp s ((hasDerivAt_id s).const_add 1)
      exact (by simpa [g, Function.comp_def, mul_one] using hd :
        HasDerivAt g ((2 * Real.sqrt (1 + s))⁻¹) s).deriv
    rw [hev.deriv_eq]
    have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (1 + s)) ((2 * Real.sqrt (1 + t))⁻¹) t := by
      simpa [Function.comp_def, mul_one] using
        (hsqrt_deriv (1 + t) hpos).comp t ((hasDerivAt_id t).const_add 1)
    have hmul_d : HasDerivAt (fun s ↦ 2 * Real.sqrt (1 + s)) (2 * (2 * Real.sqrt (1 + t))⁻¹) t :=
      hsqrt_d.const_mul 2
    have hinv_d : HasDerivAt (fun s ↦ (2 * Real.sqrt (1 + s))⁻¹)
        (-(2 * (2 * Real.sqrt (1 + t))⁻¹) / (2 * Real.sqrt (1 + t)) ^ 2) t :=
      hmul_d.inv (by positivity : 2 * Real.sqrt (1 + t) ≠ 0)
    rw [hinv_d.deriv]
    field_simp [hsq_pos.ne']
    ring
  refine ⟨hψ₀_cd, fun x ↦ ?_, fun x ↦ ?_, fun x ξ ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖x - 0‖ ^ 2 := by linarith [sq_nonneg ‖x - 0‖]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖x - 0‖ ^ 2) := Real.sqrt_le_sqrt h1
  · have h1 : ‖x‖ ^ 2 ≤ 1 + ‖x - 0‖ ^ 2 := by rw [sub_zero]; linarith
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt (1 + ‖x - 0‖ ^ 2) := Real.sqrt_le_sqrt h1
  · have hhess := hessianMatrix_comp_norm_sq (0 : EuclideanSpace ℝ (Fin N)) x
      (hg_cd _ (sq_nonneg _))
    rw [hhess, hg_d1_eq _ (sq_nonneg _), hg_d2 _ (sq_nonneg _)]
    set r : ℝ := Real.sqrt (1 + ‖x - 0‖ ^ 2)
    have hr_ge1 : 1 ≤ r := by
      have h1 : (1 : ℝ) ≤ 1 + ‖x - 0‖ ^ 2 := by linarith [sq_nonneg ‖x - 0‖]
      exact Real.sqrt_one ▸ Real.sqrt_le_sqrt h1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
    have hr_sq : r ^ 2 = 1 + ‖x‖ ^ 2 := by
      dsimp only [r]; rw [sub_zero, Real.sq_sqrt (by positivity)]
    have hquad : ξ ⬝ᵥ (((2 * (2 * r)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℝ) +
          (4 * -(4 * r ^ 3)⁻¹) • Matrix.vecMulVec (x - 0).ofLp (x - 0).ofLp) *ᵥ ξ) =
        r⁻¹ * (ξ ⬝ᵥ ξ) - (r ^ 3)⁻¹ * (x.ofLp ⬝ᵥ ξ) ^ 2 := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hv : ξ ⬝ᵥ (Matrix.vecMulVec (x - 0).ofLp (x - 0).ofLp *ᵥ ξ) = (x.ofLp ⬝ᵥ ξ) ^ 2 := by
        simp only [sub_zero, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum]
        calc ∑ i : Fin N, ∑ j : Fin N, ξ i * (x.ofLp i * x.ofLp j * ξ j)
            = (∑ i : Fin N, x.ofLp i * ξ i) * (∑ j : Fin N, x.ofLp j * ξ j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin N, x.ofLp i * ξ i) ^ 2 := (sq _).symm
      rw [hv]
      have h1 : 2 * (2 * r)⁻¹ = r⁻¹ := by field_simp [hr_pos.ne']
      have h2 : 4 * -(4 * r ^ 3)⁻¹ = -(r ^ 3)⁻¹ := by field_simp [hr_pos.ne']
      rw [h1, h2]; ring
    rw [hquad]
    have hcs : (x.ofLp ⬝ᵥ ξ) ^ 2 ≤ ‖x‖ ^ 2 * (ξ ⬝ᵥ ξ) := by
      let vξ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ξ
      have h1 : x.ofLp ⬝ᵥ ξ = ⟪x, vξ⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have h2 : ξ ⬝ᵥ ξ = ‖vξ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial]
      rw [h1, h2]
      calc ⟪x, vξ⟫ ^ 2 ≤ (‖x‖ * ‖vξ‖) ^ 2 := by
              rw [← sq_abs ⟪x, vξ⟫]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x vξ) 2
        _ = ‖x‖ ^ 2 * ‖vξ‖ ^ 2 := mul_pow _ _ _
    have hξnn : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
    constructor
    · have hle : (r ^ 3)⁻¹ * (x.ofLp ⬝ᵥ ξ) ^ 2 ≤ (r ^ 3)⁻¹ * (‖x‖ ^ 2 * (ξ ⬝ᵥ ξ)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have hdiff : r⁻¹ * (ξ ⬝ᵥ ξ) - (r ^ 3)⁻¹ * (‖x‖ ^ 2 * (ξ ⬝ᵥ ξ)) =
          (r ^ 3)⁻¹ * (ξ ⬝ᵥ ξ) := by
        have hr3 : r ^ 3 = r * r ^ 2 := by ring
        field_simp [hr_pos.ne']
        nlinarith [hr_sq]
      have hpos_term : 0 ≤ (r ^ 3)⁻¹ * (ξ ⬝ᵥ ξ) := mul_nonneg (by positivity) hξnn
      linarith
    · have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge1
      have hsub_nn : 0 ≤ (r ^ 3)⁻¹ * (x.ofLp ⬝ᵥ ξ) ^ 2 := by positivity
      have hmul_le : r⁻¹ * (ξ ⬝ᵥ ξ) ≤ 1 * (ξ ⬝ᵥ ξ) := mul_le_mul_of_nonneg_right hinv_le hξnn
      linarith

/-- Helper: any bounded continuous function minus $\sigma \psi_0$ attains a global maximum on
$\mathbb{R}^N$. -/
private lemma exists_global_max_sub_growth {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_cont : Continuous w) {M σ : ℝ} (hσ : 0 < σ) (hM : ∀ x, w x ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ xₘ : EuclideanSpace ℝ (Fin N),
      ∀ x, w x - σ * Real.sqrt (1 + ‖x‖ ^ 2) ≤ w xₘ - σ * Real.sqrt (1 + ‖xₘ‖ ^ 2) := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ w x - σ * Real.sqrt (1 + ‖x‖ ^ 2)
  set R : ℝ := max ‖x₀‖ ((M - g x₀ + 1) / σ)
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg x₀) (le_max_left _ _)
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_max_left _ _
  have hg_cont : Continuous g :=
    hw_cont.sub (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).sqrt))
  obtain ⟨xₘ, _, hxₘ_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).exists_isMaxOn
    ⟨x₀, hx₀_mem⟩ hg_cont.continuousOn
  refine ⟨xₘ, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  · exact hxₘ_max hx
  · have hnorm_gt : R < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
    have hsqrt_ge : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hR_ge : (M - g x₀ + 1) / σ ≤ R := le_max_right _ _
    have hgx_lt : g x < g x₀ := by
      have h1 : M - g x₀ + 1 ≤ σ * R := by linarith [(div_le_iff₀ hσ).mp hR_ge]
      have h2 : σ * R < σ * Real.sqrt (1 + ‖x‖ ^ 2) :=
        mul_lt_mul_of_pos_left (hnorm_gt.trans_le hsqrt_ge) hσ
      have h3 := hM x
      dsimp only [g]; linarith
    exact hgx_lt.le.trans (hxₘ_max hx₀_mem)

/-- **Global upper-barrier comparison principle**: if $u \in C^2(\mathbb{R}^N)$ is bounded and
solves $F_k(D^2 u + (\varepsilon - c u + q) I) = f$ with $c \ge \gamma_0 > 0$, and $\psi \in C^2$
is bounded and satisfies $S_k(A_\psi(x)) \le f(x)^k$ whenever $A_\psi(x) \in \overline{\Gamma}_k$,
then $u \le \psi$ everywhere on $\mathbb{R}^N$. -/
theorem global_kHessian_le_of_upper_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {c q f u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_lo : ∀ x, γ₀ ≤ c x)
    (_hf_nn : ∀ x, 0 ≤ f x)
    (hu_cd : ContDiff ℝ 2 u) (hψ_cd : ContDiff ℝ 2 ψ)
    (hu_bdd : ∃ M : ℝ, ∀ x, |u x| ≤ M) (hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M)
    (hu_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian u x + (ε - c x * u x + q x) • 1))
    (hu_eq : ∀ x, kHessianRpow k (euclidHessian u x + (ε - c x * u x + q x) • 1) = f x)
    (hψ_bar : ∀ x,
      IsKAdmissibleMatrix k (euclidHessian ψ x + (ε - c x * ψ x + q x) • 1) →
        elemSymmMatrix k (euclidHessian ψ x + (ε - c x * ψ x + q x) • 1) ≤ f x ^ k) :
    ∀ x, u x ≤ ψ x := by
  obtain ⟨Mu, hMu⟩ := hu_bdd
  obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  obtain ⟨hψ₀_cd, hψ₀_ge1, -, hψ₀_hess⟩ := growthBarrier_props (N := N)
  intro x₀
  by_contra! hgt
  set δ : ℝ := u x₀ - ψ x₀
  have hδ : 0 < δ := sub_pos.mpr hgt
  set σ : ℝ := min (δ / (4 * Real.sqrt (1 + ‖x₀‖ ^ 2))) (γ₀ * δ / 4)
  have hσ_pos : 0 < σ := lt_min (div_pos hδ (by positivity)) (by positivity)
  have hbdd_diff : ∀ x, u x - ψ x ≤ Mu + Mψ := fun x ↦ by
    have h1 := (abs_le.mp (hMu x)).2
    have h2 := (abs_le.mp (hMψ x)).1
    linarith
  obtain ⟨xₘ, hxₘ_max⟩ := exists_global_max_sub_growth
    (hu_cd.continuous.sub hψ_cd.continuous) hσ_pos hbdd_diff x₀
  have hxₘ_ge : δ / 2 < u xₘ - ψ xₘ := by
    have h1 := hxₘ_max x₀
    have hσ1 : σ * Real.sqrt (1 + ‖x₀‖ ^ 2) ≤ δ / 4 := by
      have hle : σ ≤ δ / (4 * Real.sqrt (1 + ‖x₀‖ ^ 2)) := min_le_left _ _
      have hsqrt_pos : 0 < Real.sqrt (1 + ‖x₀‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      calc σ * Real.sqrt (1 + ‖x₀‖ ^ 2)
          ≤ δ / (4 * Real.sqrt (1 + ‖x₀‖ ^ 2)) * Real.sqrt (1 + ‖x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle hsqrt_pos.le
        _ = δ / 4 := by field_simp [hsqrt_pos.ne']
    have h2 : 0 ≤ σ * Real.sqrt (1 + ‖xₘ‖ ^ 2) := by positivity
    simp only [Pi.sub_apply] at h1
    dsimp only [δ] at h1 hσ1 ⊢
    linarith
  set s : ℝ := c xₘ * (u xₘ - ψ xₘ) - σ
  have hs_pos : 0 < s := by
    have hσ2 : σ ≤ γ₀ * δ / 4 := min_le_right _ _
    have hc := hc_lo xₘ
    dsimp only [s]
    nlinarith
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x - ψ x - σ * Real.sqrt (1 + ‖x‖ ^ 2)
  have hw_cd : ContDiff ℝ 2 w := (hu_cd.sub hψ_cd).sub (contDiff_const.mul hψ₀_cd)
  have hw_max : IsLocalMax w xₘ := Eventually.of_forall hxₘ_max
  set Au : Matrix (Fin N) (Fin N) ℝ := euclidHessian u xₘ + (ε - c xₘ * u xₘ + q xₘ) • 1
  set Aψ : Matrix (Fin N) (Fin N) ℝ := euclidHessian ψ xₘ + (ε - c xₘ * ψ xₘ + q xₘ) • 1
  set P : Matrix (Fin N) (Fin N) ℝ := Aψ - (Au + s • 1)
  have hP_eq : P = (euclidHessian ψ xₘ - euclidHessian u xₘ) + σ • 1 := by
    dsimp only [P, Aψ, Au, s]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hP_herm : P.IsHermitian := by
    rw [hP_eq]
    have h1 := (isHermitian_hessianMatrix_of_contDiffAt (hψ_cd.contDiffAt (x := xₘ))).sub
      (isHermitian_hessianMatrix_of_contDiffAt (hu_cd.contDiffAt (x := xₘ)))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, h1]
  have hP_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ) := fun ξ ↦ by
    have hw_hess : euclidHessian w xₘ =
        euclidHessian u xₘ - euclidHessian ψ xₘ -
          σ • euclidHessian (fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2)) xₘ := by
      have h1 := hessianMatrix_sub_of_contDiffAt (x := xₘ) (hu_cd.sub hψ_cd).contDiffAt
        ((contDiff_const (c := σ)).mul hψ₀_cd).contDiffAt
      have h2 := hessianMatrix_sub_of_contDiffAt (x := xₘ) hu_cd.contDiffAt hψ_cd.contDiffAt
      have h3 := hessianMatrix_smul_of_contDiffAt σ (hψ₀_cd.contDiffAt (x := xₘ))
      exact h1.trans (by rw [h2, h3])
    have hle0 := quadForm_hessianMatrix_nonpos_of_isLocalMax hw_cd.contDiffAt hw_max ξ
    rw [hw_hess, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle0
    rw [hP_eq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hle1 := (hψ₀_hess xₘ ξ).2
    nlinarith
  have hAψ_eq : Aψ = (Au + s • 1) + P := by dsimp only [P]; abel
  have hAus_adm : IsKAdmissibleMatrix k (Au + s • 1) :=
    (isStrictKAdmissibleMatrix_add_smul_one hkN (hu_adm xₘ) hs_pos).isKAdmissibleMatrix
  obtain ⟨hAψ_adm, hAψ_ge⟩ := elemSymmMatrix_le_add_posSemidef hkN hAus_adm hP_herm hP_psd
  rw [← hAψ_eq] at hAψ_adm hAψ_ge
  have hSk_u : elemSymmMatrix k Au = f xₘ ^ k := by
    have hSk_nn : 0 ≤ elemSymmMatrix k Au :=
      ((isKAdmissibleMatrix_iff k Au).mp (hu_adm xₘ)).2 k hk1 le_rfl
    have h := congrArg (fun t : ℝ ↦ t ^ k) (hu_eq xₘ)
    rw [kHessianRpow_def, ← Real.rpow_natCast, ← Real.rpow_mul hSk_nn,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h
    exact h
  have hstrict := elemSymmMatrix_lt_add_smul_one hk1 hkN (hu_adm xₘ) hs_pos
  have hle := hψ_bar xₘ hAψ_adm
  have hge := hAψ_ge k hk1 le_rfl
  linarith

/-- **Global lower-barrier comparison principle**: if $u \in C^2(\mathbb{R}^N)$ is bounded and
solves $F_k(D^2 u + (\varepsilon - c u + q) I) = f$ with $c \ge \gamma_0 > 0$, and $\psi \in C^2$
is bounded and satisfies $A_\psi(x) \in \overline{\Gamma}_k$ and $f(x)^k \le S_k(A_\psi(x))$
everywhere, then $\psi \le u$ everywhere on $\mathbb{R}^N$. -/
theorem global_kHessian_ge_of_lower_barrier {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {ε γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {c q f u ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_lo : ∀ x, γ₀ ≤ c x)
    (hu_cd : ContDiff ℝ 2 u) (hψ_cd : ContDiff ℝ 2 ψ)
    (hu_bdd : ∃ M : ℝ, ∀ x, |u x| ≤ M) (hψ_bdd : ∃ M : ℝ, ∀ x, |ψ x| ≤ M)
    (hu_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian u x + (ε - c x * u x + q x) • 1))
    (hu_eq : ∀ x, kHessianRpow k (euclidHessian u x + (ε - c x * u x + q x) • 1) = f x)
    (hψ_adm : ∀ x, IsKAdmissibleMatrix k (euclidHessian ψ x + (ε - c x * ψ x + q x) • 1))
    (hψ_ge : ∀ x, f x ^ k ≤ elemSymmMatrix k (euclidHessian ψ x + (ε - c x * ψ x + q x) • 1)) :
    ∀ x, ψ x ≤ u x := by
  obtain ⟨Mu, hMu⟩ := hu_bdd
  obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  obtain ⟨hψ₀_cd, -, -, hψ₀_hess⟩ := growthBarrier_props (N := N)
  intro x₀
  by_contra! hgt
  set δ : ℝ := ψ x₀ - u x₀
  have hδ : 0 < δ := sub_pos.mpr hgt
  set σ : ℝ := min (δ / (4 * Real.sqrt (1 + ‖x₀‖ ^ 2))) (γ₀ * δ / 4)
  have hσ_pos : 0 < σ := lt_min (div_pos hδ (by positivity)) (by positivity)
  have hbdd_diff : ∀ x, ψ x - u x ≤ Mψ + Mu := fun x ↦ by
    have h1 := (abs_le.mp (hMψ x)).2
    have h2 := (abs_le.mp (hMu x)).1
    linarith
  obtain ⟨xₘ, hxₘ_max⟩ := exists_global_max_sub_growth
    (hψ_cd.continuous.sub hu_cd.continuous) hσ_pos hbdd_diff x₀
  have hxₘ_ge : δ / 2 < ψ xₘ - u xₘ := by
    have h1 := hxₘ_max x₀
    have hσ1 : σ * Real.sqrt (1 + ‖x₀‖ ^ 2) ≤ δ / 4 := by
      have hle : σ ≤ δ / (4 * Real.sqrt (1 + ‖x₀‖ ^ 2)) := min_le_left _ _
      have hsqrt_pos : 0 < Real.sqrt (1 + ‖x₀‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      calc σ * Real.sqrt (1 + ‖x₀‖ ^ 2)
          ≤ δ / (4 * Real.sqrt (1 + ‖x₀‖ ^ 2)) * Real.sqrt (1 + ‖x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle hsqrt_pos.le
        _ = δ / 4 := by field_simp [hsqrt_pos.ne']
    have h2 : 0 ≤ σ * Real.sqrt (1 + ‖xₘ‖ ^ 2) := by positivity
    simp only [Pi.sub_apply] at h1
    dsimp only [δ] at h1 hσ1 ⊢
    linarith
  set s : ℝ := c xₘ * (ψ xₘ - u xₘ) - σ
  have hs_pos : 0 < s := by
    have hσ2 : σ ≤ γ₀ * δ / 4 := min_le_right _ _
    have hc := hc_lo xₘ
    dsimp only [s]
    nlinarith
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ψ x - u x - σ * Real.sqrt (1 + ‖x‖ ^ 2)
  have hw_cd : ContDiff ℝ 2 w := (hψ_cd.sub hu_cd).sub (contDiff_const.mul hψ₀_cd)
  have hw_max : IsLocalMax w xₘ := Eventually.of_forall hxₘ_max
  set Au : Matrix (Fin N) (Fin N) ℝ := euclidHessian u xₘ + (ε - c xₘ * u xₘ + q xₘ) • 1
  set Aψ : Matrix (Fin N) (Fin N) ℝ := euclidHessian ψ xₘ + (ε - c xₘ * ψ xₘ + q xₘ) • 1
  set P : Matrix (Fin N) (Fin N) ℝ := Au - (Aψ + s • 1)
  have hP_eq : P = (euclidHessian u xₘ - euclidHessian ψ xₘ) + σ • 1 := by
    dsimp only [P, Aψ, Au, s]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hP_herm : P.IsHermitian := by
    rw [hP_eq]
    have h1 := (isHermitian_hessianMatrix_of_contDiffAt (hu_cd.contDiffAt (x := xₘ))).sub
      (isHermitian_hessianMatrix_of_contDiffAt (hψ_cd.contDiffAt (x := xₘ)))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, h1]
  have hP_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ) := fun ξ ↦ by
    have hw_hess : euclidHessian w xₘ =
        euclidHessian ψ xₘ - euclidHessian u xₘ -
          σ • euclidHessian (fun x ↦ Real.sqrt (1 + ‖x‖ ^ 2)) xₘ := by
      have h1 := hessianMatrix_sub_of_contDiffAt (x := xₘ) (hψ_cd.sub hu_cd).contDiffAt
        ((contDiff_const (c := σ)).mul hψ₀_cd).contDiffAt
      have h2 := hessianMatrix_sub_of_contDiffAt (x := xₘ) hψ_cd.contDiffAt hu_cd.contDiffAt
      have h3 := hessianMatrix_smul_of_contDiffAt σ (hψ₀_cd.contDiffAt (x := xₘ))
      exact h1.trans (by rw [h2, h3])
    have hle0 := quadForm_hessianMatrix_nonpos_of_isLocalMax hw_cd.contDiffAt hw_max ξ
    rw [hw_hess, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle0
    rw [hP_eq, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hle1 := (hψ₀_hess xₘ ξ).2
    nlinarith
  have hAu_eq : Au = (Aψ + s • 1) + P := by dsimp only [P]; abel
  have hAψs_adm : IsKAdmissibleMatrix k (Aψ + s • 1) :=
    (isStrictKAdmissibleMatrix_add_smul_one hkN (hψ_adm xₘ) hs_pos).isKAdmissibleMatrix
  obtain ⟨_, hAu_ge⟩ := elemSymmMatrix_le_add_posSemidef hkN hAψs_adm hP_herm hP_psd
  rw [← hAu_eq] at hAu_ge
  have hSk_u : elemSymmMatrix k Au = f xₘ ^ k := by
    have hSk_nn : 0 ≤ elemSymmMatrix k Au :=
      ((isKAdmissibleMatrix_iff k Au).mp (hu_adm xₘ)).2 k hk1 le_rfl
    have h := congrArg (fun t : ℝ ↦ t ^ k) (hu_eq xₘ)
    rw [kHessianRpow_def, ← Real.rpow_natCast, ← Real.rpow_mul hSk_nn,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h
    exact h
  have hstrict := elemSymmMatrix_lt_add_smul_one hk1 hkN (hψ_adm xₘ) hs_pos
  have hge1 := hψ_ge xₘ
  have hge2 := hAu_ge k hk1 le_rfl
  linarith

/-- **Local comparison principle on a bounded open set $U$**: if $u \le w$ on $\partial U$,
$c > 0$ on $U$, $u$ solves $F_k(D^2 u + (\varepsilon - c u + q) I) = f$ on $U$, and
$S_k(A_w(x)) \le f(x)^k$ whenever $x \in U$ and $A_w(x) \in \overline{\Gamma}_k$, then
$u \le w$ on $U$. -/
theorem local_kHessian_le_on_open {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hUo : IsOpen U) (hUcomp : IsCompact (closure U))
    {ε : ℝ} {c q f u w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_pos : ∀ x ∈ U, 0 < c x)
    (hu_cd : ContDiff ℝ 2 u) (hw_cd : ContDiff ℝ 2 w)
    (hbdry : ∀ x ∈ frontier U, u x ≤ w x)
    (hu_adm : ∀ x ∈ U, IsKAdmissibleMatrix k (euclidHessian u x + (ε - c x * u x + q x) • 1))
    (hu_eq : ∀ x ∈ U, kHessianRpow k (euclidHessian u x + (ε - c x * u x + q x) • 1) = f x)
    (hw_bar : ∀ x ∈ U,
      IsKAdmissibleMatrix k (euclidHessian w x + (ε - c x * w x + q x) • 1) →
        elemSymmMatrix k (euclidHessian w x + (ε - c x * w x + q x) • 1) ≤ f x ^ k) :
    ∀ x ∈ U, u x ≤ w x := by
  intro x₀ hx₀
  by_contra! hgt
  obtain ⟨xₘ, hxₘ_cl, hxₘ_max⟩ := hUcomp.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩
    (hu_cd.continuous.sub hw_cd.continuous).continuousOn
  have hpos : 0 < u xₘ - w xₘ := by
    have hle : u x₀ - w x₀ ≤ u xₘ - w xₘ := hxₘ_max (subset_closure hx₀)
    linarith
  have hxₘ_U : xₘ ∈ U := by
    by_contra hnot
    have hfr : xₘ ∈ frontier U := ⟨hxₘ_cl, by rwa [hUo.interior_eq]⟩
    linarith [hbdry xₘ hfr]
  have hloc : IsLocalMax (fun x ↦ u x - w x) xₘ := by
    filter_upwards [hUo.mem_nhds hxₘ_U] with x hx
    exact hxₘ_max (subset_closure hx)
  set s : ℝ := c xₘ * (u xₘ - w xₘ)
  have hs_pos : 0 < s := mul_pos (hc_pos xₘ hxₘ_U) hpos
  set Au : Matrix (Fin N) (Fin N) ℝ := euclidHessian u xₘ + (ε - c xₘ * u xₘ + q xₘ) • 1
  set Aw : Matrix (Fin N) (Fin N) ℝ := euclidHessian w xₘ + (ε - c xₘ * w xₘ + q xₘ) • 1
  set P : Matrix (Fin N) (Fin N) ℝ := Aw - (Au + s • 1)
  have hP_eq : P = euclidHessian w xₘ - euclidHessian u xₘ := by
    dsimp only [P, Aw, Au, s]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hP_herm : P.IsHermitian := by
    rw [hP_eq]
    exact (isHermitian_hessianMatrix_of_contDiffAt hw_cd.contDiffAt).sub
      (isHermitian_hessianMatrix_of_contDiffAt hu_cd.contDiffAt)
  have hP_psd : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (P *ᵥ ξ) := fun ξ ↦ by
    have hle0 := quadForm_hessianMatrix_nonpos_of_isLocalMax (hu_cd.sub hw_cd).contDiffAt hloc ξ
    rw [hessianMatrix_sub_of_contDiffAt hu_cd.contDiffAt hw_cd.contDiffAt,
      Matrix.sub_mulVec, dotProduct_sub] at hle0
    rw [hP_eq, Matrix.sub_mulVec, dotProduct_sub]
    linarith
  have hAw_eq : Aw = (Au + s • 1) + P := by dsimp only [P]; abel
  have hAus_adm : IsKAdmissibleMatrix k (Au + s • 1) :=
    (isStrictKAdmissibleMatrix_add_smul_one hkN (hu_adm xₘ hxₘ_U) hs_pos).isKAdmissibleMatrix
  obtain ⟨hAw_adm, hAw_ge⟩ := elemSymmMatrix_le_add_posSemidef hkN hAus_adm hP_herm hP_psd
  rw [← hAw_eq] at hAw_adm hAw_ge
  have hSk_u : elemSymmMatrix k Au = f xₘ ^ k := by
    have hSk_nn : 0 ≤ elemSymmMatrix k Au :=
      ((isKAdmissibleMatrix_iff k Au).mp (hu_adm xₘ hxₘ_U)).2 k hk1 le_rfl
    have h := congrArg (fun t : ℝ ↦ t ^ k) (hu_eq xₘ hxₘ_U)
    rw [kHessianRpow_def, ← Real.rpow_natCast, ← Real.rpow_mul hSk_nn,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at h
    exact h
  have hstrict := elemSymmMatrix_lt_add_smul_one hk1 hkN (hu_adm xₘ hxₘ_U) hs_pos
  have hle := hw_bar xₘ hxₘ_U hAw_adm
  have hge := hAw_ge k hk1 le_rfl
  linarith

/-- Any $C^2(\mathbb{R}^N)$ function that is constant outside a closed ball has global $C^0$,
$C^1$, and $C^2$ operator-norm bounds. -/
theorem exists_c2_bounds_of_eq_const_outside_ball {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContDiff ℝ 2 g) {x₀ : EuclideanSpace ℝ (Fin N)} {R C₀ : ℝ}
    (hconst : ∀ x, R < ‖x - x₀‖ → g x = C₀) :
    ∃ B₀ B₁ B₂ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
      (∀ x, |g x| ≤ B₀) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ B₁) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B₂) := by
  set R' : ℝ := max R 0 + 1
  have hR'_gt : R < R' := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hK : IsCompact (Metric.closedBall x₀ R') := isCompact_closedBall x₀ R'
  have hg1_cd : ContDiff ℝ 1 (fderiv ℝ g) := ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2
  have hg2_cont : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1_cd.continuous_fderiv one_ne_zero
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ :=
    hK.exists_bound_of_continuousOn (hg.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hg2_cont.continuousOn
  have hout : ∀ x, R' < ‖x - x₀‖ → fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0 := fun x hx ↦ by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin N) | R < ‖y - x₀‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hmem : x ∈ {y : EuclideanSpace ℝ (Fin N) | R < ‖y - x₀‖} := lt_trans hR'_gt hx
    have hev : g =ᶠ[𝓝 x] fun _ ↦ C₀ := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact hconst y hy
    have hfd1 : fderiv ℝ g x = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hev1 : fderiv ℝ g =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hevy : g =ᶠ[𝓝 y] fun _ ↦ C₀ := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        exact hconst z hz
      rw [hevy.fderiv_eq, fderiv_const_apply]
    have hfd2 : fderiv ℝ (fderiv ℝ g) x = 0 := by
      rw [hev1.fderiv_eq, fderiv_const_apply]
    exact ⟨hfd1, hfd2⟩
  refine ⟨max (max M₀ |C₀|) 0, max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ Metric.closedBall x₀ R'
    · exact ((Real.norm_eq_abs (g x)) ▸ hM₀ x hx).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · have hgt : R' < ‖x - x₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx
      rw [hconst x (lt_trans hR'_gt hgt)]
      exact (le_max_right _ _).trans (le_max_left _ _)
  · by_cases hx : x ∈ Metric.closedBall x₀ R'
    · exact (hM₁ x hx).trans (le_max_left _ _)
    · have hgt : R' < ‖x - x₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx
      rw [(hout x hgt).1, norm_zero]
      exact le_max_right _ _
  · by_cases hx : x ∈ Metric.closedBall x₀ R'
    · exact (hM₂ x hx).trans (le_max_left _ _)
    · have hgt : R' < ‖x - x₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx
      rw [(hout x hgt).2, norm_zero]
      exact le_max_right _ _

/-- `smoothPosPart η t` is globally nonnegative for `η > 0`. -/
theorem smoothPosPart_nonneg {η : ℝ} (hη : 0 < η) (t : ℝ) :
    0 ≤ smoothPosPart η t := by
  have hmono : Monotone (smoothPosPart η) :=
    monotone_of_deriv_nonneg (fun s ↦ (hasDerivAt_smoothPosPart η s).differentiableAt)
      (fun s ↦ by rw [deriv_smoothPosPart]; exact (smoothStep_mem_Icc η s).1)
  by_cases ht : t ≤ -η
  · rw [smoothPosPart_eq_zero_of_le hη ht]
  · calc (0 : ℝ) = smoothPosPart η (-η) := (smoothPosPart_neg_self η).symm
      _ ≤ smoothPosPart η t := hmono (le_of_not_ge ht)

/-- Global derivative bound for `deriv (smoothStep η)` when `η > 0`. -/
theorem exists_deriv_smoothStep_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, deriv (smoothStep η) t ≤ C) ∧
      (∀ t : ℝ, t < -η → deriv (smoothStep η) t = 0) ∧
      (∀ t : ℝ, η < t → deriv (smoothStep η) t = 0) := by
  have hlo : ∀ t : ℝ, t < -η → deriv (smoothStep η) t = 0 := fun t ht ↦ by
    have hev : smoothStep η =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact smoothStep_eq_zero_of_le hη (Set.mem_Iio.mp hs).le
    rw [hev.deriv_eq, deriv_const]
  have hhi : ∀ t : ℝ, η < t → deriv (smoothStep η) t = 0 := fun t ht ↦ by
    have hev : smoothStep η =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact smoothStep_eq_one_of_le hη (Set.mem_Ioi.mp hs).le
    rw [hev.deriv_eq, deriv_const]
  have hcont : Continuous (deriv (smoothStep η)) :=
    (contDiff_smoothStep η).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -η) (b := η)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_, hlo, hhi⟩
  by_cases h1 : t < -η
  · rw [hlo t h1]; exact le_max_right _ _
  · by_cases h2 : η < t
    · rw [hhi t h2]; exact le_max_right _ _
    · have ht : t ∈ Set.Icc (-η) η := ⟨not_lt.mp h1, not_lt.mp h2⟩
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM t ht).trans (le_max_left _ _))

/-- Smooth cutoff $\chi_U \in C^\infty(\mathbb{R}^N)$ with $0 \le \chi_U \le 1$, $\chi_U = 1$ on
$\overline{U}$, $\mathrm{supp}\,\chi_U \subseteq D \cap B(x_0, \frac{7}{4} d)$, and arbitrarily
small outer integral $\int_{\mathbb{R}^N \setminus U} \chi_U \cdot g \le \eta_1$ whenever
$\mathrm{vol}(\partial U) = 0$. -/
theorem exists_smooth_cutoff_small_outer {U D : Set (EuclideanSpace ℝ (Fin N))}
    (hUo : IsOpen U) (hDo : IsOpen D) (hUcomp : IsCompact (closure U)) (hUsubD : closure U ⊆ D)
    (hfr : volume (frontier U) = 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} {d : ℝ} (hd : 0 < d)
    (hcl_ball : closure U ⊆ Metric.ball x₀ (3 * d / 2))
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x ∈ D, 0 ≤ g x)
    {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ closure U, χ x = 1) ∧
      (∀ x, x ∉ D ∩ Metric.ball x₀ (7 * d / 4) → χ x = 0) ∧
      (∫ x in Uᶜ, χ x * g x) ≤ η₁ := by
  set V : Set (EuclideanSpace ℝ (Fin N)) := D ∩ Metric.ball x₀ (7 * d / 4)
  have hVo : IsOpen V := hDo.inter isOpen_ball
  have hclV : closure U ⊆ V :=
    Set.subset_inter hUsubD (hcl_ball.trans (Metric.ball_subset_ball (by linarith)))
  -- Find `ρ₁ > 0` such that the `2 * ρ₁`-thickening of `closure U` sits inside `V`.
  have hthick_sub : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      Metric.thickening (2 * ρ₁) (closure U) ⊆ V := by
    by_cases hne : (closure U).Nonempty
    · have hsep : ∀ x ∈ closure U, ∃ r > 0, Metric.ball x r ⊆ V := fun x hx ↦
        Metric.isOpen_iff.mp hVo x (hclV hx)
      choose r hr_pos hr_sub using hsep
      obtain ⟨s, hs_sub⟩ := hUcomp.elim_finite_subcover
        (fun x : closure U ↦ Metric.ball x.1 (r x.1 x.2 / 2))
        (fun _ ↦ isOpen_ball)
        (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩)
      have hs_ne : s.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (hs_sub hx)
        exact ⟨y, hy_mem⟩
      set rmin : ℝ := s.inf' hs_ne fun y ↦ r y.1 y.2 / 2
      have hrmin_pos : 0 < rmin := by
        rw [Finset.lt_inf'_iff]; intro y _; exact half_pos (hr_pos y.1 y.2)
      refine ⟨rmin / 2, half_pos hrmin_pos, fun z hz ↦ ?_⟩
      rw [Metric.mem_thickening_iff] at hz
      obtain ⟨x, hx_cl, hzx⟩ := hz
      obtain ⟨y, hy_s, hxy⟩ := Set.mem_iUnion₂.mp (hs_sub hx_cl)
      have hrmin_le : rmin ≤ r y.1 y.2 / 2 := Finset.inf'_le _ hy_s
      have hzy : dist z y.1 < r y.1 y.2 := by
        have h1 := dist_triangle z x y.1
        have h2 : dist x y.1 < r y.1 y.2 / 2 := Metric.mem_ball.mp hxy
        linarith
      exact hr_sub y.1 y.2 (Metric.mem_ball.mpr hzy)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, ?_⟩
      simp [hne]
  obtain ⟨ρ₁, hρ₁_pos, hthick₁⟩ := hthick_sub
  -- Bound `g` on `closure (thickening (2 * ρ₁) (closure U)) ⊆ closedBall x₀ (7 * d / 4)`.
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x₀ (7 * d / 4)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  set G : ℝ := max Mg 0 + 1
  have hG_pos : 0 < G := by positivity
  have hg_le_G : ∀ x ∈ V, 0 ≤ g x ∧ g x ≤ G := fun x hx ↦ by
    refine ⟨hg_nn x hx.1, ?_⟩
    have hmem : x ∈ Metric.closedBall x₀ (7 * d / 4) := Metric.ball_subset_closedBall hx.2
    have hb := (le_abs_self (g x)).trans (Real.norm_eq_abs (g x) ▸ hMg x hmem)
    linarith [le_max_left Mg 0]
  -- Choose `ρ ∈ (0, ρ₁]` so that `volume (thickening (2 * ρ) (closure U) \ U) ≤ η₁ / G`.
  let T : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
    Metric.thickening (2 * (ρ₁ / ((m : ℝ) + 1))) (closure U) \ U
  have hT_anti : Antitone T := fun m n hmn ↦ by
    refine Set.sdiff_subset_sdiff_left (Metric.thickening_mono ?_ (closure U))
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : ((m : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hρ₁_pos.le hm1 hmn') (by norm_num)
  have hT_meas : ∀ m, NullMeasurableSet (T m) volume := fun m ↦
    (Metric.isOpen_thickening.measurableSet.diff hUo.measurableSet).nullMeasurableSet
  have hT_fin : volume (T 0) ≠ ⊤ := by
    have hsub : T 0 ⊆ Metric.ball x₀ (7 * d / 4) := by
      refine Set.sdiff_subset.trans ?_
      have h0 : 2 * (ρ₁ / ((0 : ℕ) + 1 : ℝ)) = 2 * ρ₁ := by norm_num
      rw [h0]
      exact hthick₁.trans Set.inter_subset_right
    exact ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hT_inter : ⋂ m : ℕ, T m = frontier U := by
    ext z
    simp only [Set.mem_iInter, T, Set.mem_sdiff]
    constructor
    · intro hz
      have hz_notU : z ∉ U := (hz 0).2
      have hz_cl : z ∈ closure U := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_gt (2 * ρ₁ / ε)
        have hlt : 2 * (ρ₁ / ((m : ℝ) + 1)) < ε := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hm1]
          have h1 : 2 * ρ₁ < ε * (m : ℝ) := by linarith [(div_lt_iff₀ hε).mp hm]
          nlinarith
        obtain ⟨y, hy_cl, hzy⟩ := Metric.mem_thickening_iff.mp (hz m).1
        have hlt2 : dist z y < ε := hzy.trans hlt
        obtain ⟨w, hw_U, hyw⟩ := Metric.mem_closure_iff.mp hy_cl (ε - dist z y) (sub_pos.mpr hlt2)
        exact ⟨w, hw_U, lt_of_le_of_lt (dist_triangle z y w) (by linarith)⟩
      exact ⟨hz_cl, by rwa [hUo.interior_eq]⟩
    · rintro ⟨hz_cl, hz_notInt⟩ m
      refine ⟨Metric.self_subset_thickening (by positivity) (closure U) hz_cl, ?_⟩
      rwa [hUo.interior_eq] at hz_notInt
  have htend : Tendsto (fun m ↦ volume (T m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hT_meas hT_anti ⟨0, hT_fin⟩
    rwa [hT_inter, hfr] at h
  have hev : ∀ᶠ m in atTop, volume (T m) < ENNReal.ofReal (η₁ / G) :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (div_pos hη₁ hG_pos)))
  obtain ⟨m, hm⟩ := hev.exists
  set ρ : ℝ := ρ₁ / ((m : ℝ) + 1)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le : ρ ≤ ρ₁ := div_le_self hρ₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  set S : Set (EuclideanSpace ℝ (Fin N)) := Metric.thickening ρ (closure U)
  have hS_sub_V : S ⊆ V :=
    (Metric.thickening_mono (by linarith) (closure U)).trans hthick₁
  have hS_int : Integrable (S.indicator fun _ ↦ ((1 : EReal).toReal)) volume := by
    have hS_fin : volume S < ⊤ :=
      (measure_mono (hS_sub_V.trans Set.inter_subset_right)).trans_lt measure_ball_lt_top
    simpa [EReal.toReal_one] using
      (integrableOn_const hS_fin.ne (C := (1 : ℝ))).integrable_indicator
        Metric.isOpen_thickening.measurableSet
  let χ : EuclideanSpace ℝ (Fin N) → ℝ := mollifyOnSet S (fun _ ↦ (1 : EReal)) (ρ / 2)
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_mollifyOnSet (half_pos hρ_pos) hS_int
  have hρmol_int : ∀ x, Integrable (fun y ↦ radialMollifier (ρ / 2) (x - y)) volume := fun x ↦
    ((contDiff_radialMollifier (N := N) (ρ / 2)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifier (N := N) (half_pos hρ_pos))).comp_sub_left x
  have hχ_01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦ by
    rw [show χ x = ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y) by
      simpa [χ, EReal.toReal_one] using mollifyOnSet_apply S (fun _ ↦ (1 : EReal)) (ρ / 2) x]
    constructor
    · refine integral_nonneg fun y ↦ mul_nonneg ?_ (radialMollifier_nonneg (half_pos hρ_pos) _)
      by_cases hy : y ∈ S <;> simp [hy]
    · have hprod_int : Integrable
          (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y)) volume := by
        refine (hρmol_int x).mono'
          ((measurable_const.indicator
            Metric.isOpen_thickening.measurableSet).aestronglyMeasurable.mul
            ((contDiff_radialMollifier (ρ / 2)).continuous.comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (radialMollifier_nonneg (half_pos hρ_pos) _)]
        have h1 : |S.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
          by_cases hy : y ∈ S <;> simp [hy]
        calc |S.indicator (fun _ ↦ (1 : ℝ)) y| * radialMollifier (ρ / 2) (x - y)
            ≤ 1 * radialMollifier (ρ / 2) (x - y) :=
              mul_le_mul_of_nonneg_right h1 (radialMollifier_nonneg (half_pos hρ_pos) _)
          _ = radialMollifier (ρ / 2) (x - y) := one_mul _
      calc ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y)
          ≤ ∫ y, radialMollifier (ρ / 2) (x - y) :=
            integral_mono hprod_int (hρmol_int x) fun y ↦ by
              by_cases hy : y ∈ S
              · simp [hy]
              · simp [hy, radialMollifier_nonneg (half_pos hρ_pos) _]
        _ = 1 := by
            rw [integral_sub_left_eq_self (radialMollifier (ρ / 2)) volume x,
              integral_radialMollifier_eq_one (half_pos hρ_pos)]
  have hχ_one : ∀ x ∈ closure U, χ x = 1 := fun x hx ↦ by
    rw [show χ x = ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y) by
      simpa [χ, EReal.toReal_one] using mollifyOnSet_apply S (fun _ ↦ (1 : EReal)) (ρ / 2) x]
    have hcongr : ∀ y, S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y) =
        radialMollifier (ρ / 2) (x - y) := fun y ↦ by
      by_cases hy : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (ρ / 2)
      · have hdist : dist y x < ρ / 2 := by
          rw [dist_comm, dist_eq_norm]; exact mem_ball_zero_iff.mp hy
        have hyS : y ∈ S := Metric.mem_thickening_iff.mpr ⟨x, hx, by linarith⟩
        simp [hyS]
      · rw [radialMollifier_eq_zero_of_notMem_ball (half_pos hρ_pos) hy, mul_zero]
    simp_rw [hcongr]
    rw [integral_sub_left_eq_self (radialMollifier (ρ / 2)) volume x,
      integral_radialMollifier_eq_one (half_pos hρ_pos)]
  have hχ_zero_out : ∀ x, x ∉ Metric.thickening (3 * ρ / 2) (closure U) → χ x = 0 := fun x hx ↦ by
    rw [show χ x = ∫ y, S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y) by
      simpa [χ, EReal.toReal_one] using mollifyOnSet_apply S (fun _ ↦ (1 : EReal)) (ρ / 2) x]
    have hcongr : ∀ y, S.indicator (fun _ ↦ (1 : ℝ)) y * radialMollifier (ρ / 2) (x - y) = 0 :=
        fun y ↦ by
      by_cases hy : x - y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (ρ / 2)
      · have hdist : dist x y < ρ / 2 := by rw [dist_eq_norm]; exact mem_ball_zero_iff.mp hy
        have hy_notS : y ∉ S := fun hyS ↦ by
          obtain ⟨z, hz_cl, hyz⟩ := Metric.mem_thickening_iff.mp hyS
          exact hx (Metric.mem_thickening_iff.mpr ⟨z, hz_cl,
            lt_of_le_of_lt (dist_triangle x y z) (by linarith)⟩)
        simp [hy_notS]
      · rw [radialMollifier_eq_zero_of_notMem_ball (half_pos hρ_pos) hy, mul_zero]
    simp_rw [hcongr, integral_zero]
  have h2ρ_sub_V : Metric.thickening (2 * ρ) (closure U) ⊆ V :=
    (Metric.thickening_mono (by linarith) (closure U)).trans hthick₁
  refine ⟨χ, hχ_cd, hχ_01, hχ_one, fun x hx ↦ hχ_zero_out x fun hm ↦
    hx (h2ρ_sub_V (Metric.thickening_mono (by linarith) (closure U) hm)), ?_⟩
  have hT_sub_ball : T m ⊆ Metric.ball x₀ (7 * d / 4) :=
    Set.sdiff_subset.trans (h2ρ_sub_V.trans Set.inter_subset_right)
  have hT_fin_m : volume (T m) < ⊤ := (measure_mono hT_sub_ball).trans_lt measure_ball_lt_top
  have hEq : ∫ x in Uᶜ, χ x * g x = ∫ x in T m, χ x * g x := by
    rw [← integral_indicator hUo.isClosed_compl.measurableSet,
      ← integral_indicator (Metric.isOpen_thickening.measurableSet.diff hUo.measurableSet)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxU : x ∈ U
    · have h1 : x ∉ Uᶜ := fun h ↦ h hxU
      have h2 : x ∉ T m := fun h ↦ h.2 hxU
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · by_cases hxT : x ∈ Metric.thickening (2 * ρ) (closure U)
      · have h1 : x ∈ Uᶜ := hxU
        have h2 : x ∈ T m := ⟨hxT, hxU⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : x ∈ Uᶜ := hxU
        have h2 : x ∉ T m := fun h ↦ hxT h.1
        have h3 : x ∉ Metric.thickening (3 * ρ / 2) (closure U) :=
          fun hm ↦ hxT (Metric.thickening_mono (by linarith) (closure U) hm)
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, hχ_zero_out x h3, zero_mul]
  rw [hEq]
  have hint_prod : IntegrableOn (fun x ↦ χ x * g x) (T m) volume := by
    have hcont : ContinuousOn (fun x ↦ χ x * g x) (Metric.closedBall x₀ (7 * d / 4)) :=
      (hχ_cd.continuous.mul hg_cont).continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall x₀ (7 * d / 4))).mono_set
      (hT_sub_ball.trans Metric.ball_subset_closedBall)
  have hle_G : ∫ x in T m, χ x * g x ≤ ∫ _ in T m, G := by
    refine setIntegral_mono_on hint_prod (integrableOn_const hT_fin_m.ne)
      (Metric.isOpen_thickening.measurableSet.diff hUo.measurableSet) fun x hx ↦ ?_
    have hgx := hg_le_G x (h2ρ_sub_V hx.1)
    calc χ x * g x ≤ 1 * g x := mul_le_mul_of_nonneg_right (hχ_01 x).2 hgx.1
      _ = g x := one_mul _
      _ ≤ G := hgx.2
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hle_G
  have hvol_le : (volume (T m)).toReal ≤ η₁ / G := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le
    rwa [ENNReal.toReal_ofReal (div_pos hη₁ hG_pos).le] at h1
  calc ∫ x in T m, χ x * g x ≤ (volume (T m)).toReal * G := hle_G
    _ ≤ (η₁ / G) * G := mul_le_mul_of_nonneg_right hvol_le hG_pos.le
    _ = η₁ := div_mul_cancel₀ η₁ hG_pos.ne'

end ComparisonHelpers


end TauCeti.PDE
