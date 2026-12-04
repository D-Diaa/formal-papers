/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.NonmonotoneGradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries

/-!
# Positive Realizations and Sharpness Witnesses for Zhang--Hager Non-Monotone Gradient

Non-vacuity and hypothesis-sharpness witnesses for
`PaperLib.Optimization.FirstOrder.NonmonotoneGradient.Basic`:

- `PaperLib.Optimization.exists_nonmonotone_zhRefVal_step`: strictly increasing objective step
  `f_seq 1 < f_seq 2` with strictly decreasing Zhang--Hager reference values at `α = 1 / 2`.
- `PaperLib.Optimization.exists_not_summable_of_alpha_one`: sharpness of `α < 1` for `Summable d`.
- `PaperLib.Optimization.exists_isNonmonotoneGradSeq_sphere_fin2`: curved-manifold realization on
  `S¹ ⊆ ℝ²`.
- `PaperLib.Optimization.exists_isNonmonotoneGradSeq_half_norm_sq`: realization for
  `(1 / 2) * ‖x‖ ^ 2` on any `[Nontrivial]` real inner product space.
- `PaperLib.Optimization.not_exists_isNonmonotoneArmijo_beta_one`: sharpness of `β < 1`.
- `PaperLib.Optimization.exists_isNonmonotoneGradSeq_tendsto_grad_ne_zero_of_not_mem`: sharpness
  of `(xStar, 0) ∈ U`.
- `PaperLib.Optimization.exists_isNonmonotoneGradSeq_tendsto_grad_ne_zero_of_discontinuous_tangent`:
  sharpness of gradient continuity at `xStar`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Optimization

section Witnesses

/-- Scalar non-monotone witness at `α = 1 / 2`: `f_seq 1 < f_seq 2`, yet `f_seq (k + 1) < c_k`
and `zhRefVal` strictly decreases (`c_0 = 4 > c_1 = 2 > c_2 = 12 / 7`). -/
theorem exists_nonmonotone_zhRefVal_step :
    let f_seq : ℕ → ℝ := fun n ↦ if n = 0 then 4 else if n = 1 then 1 else 3 / 2
    f_seq 1 < f_seq 2 ∧ f_seq 1 < zhRefVal (1 / 2) f_seq 0 ∧
      f_seq 2 < zhRefVal (1 / 2) f_seq 1 ∧ zhRefVal (1 / 2) f_seq 1 < zhRefVal (1 / 2) f_seq 0 ∧
      zhRefVal (1 / 2) f_seq 2 < zhRefVal (1 / 2) f_seq 1 := by
  intro f_seq
  have hc0 : zhRefVal (1 / 2) f_seq 0 = 4 := rfl
  have hc1 : zhRefVal (1 / 2) f_seq 1 = 2 := by simp [zhRefVal_succ, zhWeight_succ, f_seq]; norm_num
  have hc2 : zhRefVal (1 / 2) f_seq 2 = 12 / 7 := by
    rw [zhRefVal_succ, hc1, zhWeight_succ, zhWeight_succ, zhWeight_zero]
    simp only [f_seq]; norm_num
  refine ⟨by norm_num [f_seq], by rw [hc0]; norm_num [f_seq], by rw [hc1]; norm_num [f_seq],
    by rw [hc0, hc1]; norm_num, by rw [hc1, hc2]; norm_num⟩

/-- Sharpness of `α < 1` for `Summable d`: at `α = 1`, `d k = 1 / (k + 2)` yields a
bounded-below `zhRefVal 1 f_seq` sequence with `f_seq (k + 1) ≤ c_k - d_k` and `¬ Summable d`. -/
theorem exists_not_summable_of_alpha_one :
    ∃ f_seq d : ℕ → ℝ, (∀ k, 0 ≤ d k) ∧ (∀ k, f_seq (k + 1) ≤ zhRefVal 1 f_seq k - d k) ∧
      BddBelow (Set.range (zhRefVal 1 f_seq)) ∧ ¬ Summable d := by
  let d : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let c : ℕ → ℝ := Nat.rec 2 (fun k ck ↦ ck - d k / ((k : ℝ) + 2))
  let f_seq : ℕ → ℝ := fun n ↦ match n with | 0 => 2 | k + 1 => c k - d k
  have hc_eq (k : ℕ) : zhRefVal 1 f_seq k = c k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [zhRefVal_succ, ih, one_mul, zhWeight_one, zhWeight_one]
      change ((k + 1 : ℝ) * c k + (c k - d k)) / ((k + 1 : ℕ) + 1 : ℝ) = c k - d k / ((k : ℝ) + 2)
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp; ring
  have hc_lb (k : ℕ) : 1 + 1 / ((k : ℝ) + 1) ≤ c k := by
    induction k with
    | zero => norm_num [c]
    | succ k ih =>
      change 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ c k - d k / ((k : ℝ) + 2)
      have h1 : 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hid : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        field_simp; ring
      have hd_sq : d k / ((k : ℝ) + 2) = 1 / ((k : ℝ) + 2) ^ 2 := by
        dsimp only [d]; rw [one_div, div_eq_mul_inv, ← mul_inv, ← sq, one_div]
      have h2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [h2]; linarith
  refine ⟨f_seq, d, fun k ↦ by dsimp only [d]; positivity, fun k ↦ by rw [hc_eq k],
    ⟨1, by rintro _ ⟨k, rfl⟩; rw [hc_eq]; linarith [hc_lb k,
      show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]⟩, fun hsum ↦ ?_⟩
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 2).mp (hsum.congr fun k ↦ by simp only [d]; push_cast; ring_nf))

private lemma hasDerivAt_sphere_retraction {n : ℕ} {x v : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) (hv : ⟪x, v⟫ = 0) :
    HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖⁻¹ • (x + t • v)) v 0 := by
  let q : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * ‖v‖ ^ 2
  have hq_pos (t : ℝ) : 0 < q t := by positivity
  have hq_norm (t : ℝ) : ‖x + t • v‖ = Real.sqrt (q t) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hx, one_pow, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_right, hv, mul_zero, mul_zero, add_zero]
  have hq_deriv : HasDerivAt q 0 0 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).fun_pow 2
    simpa only [q, zero_mul] using (hsq.mul_const (‖v‖ ^ 2)).const_add 1
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ ‖x + t • v‖⁻¹) 0 0 := by
    have hsqrt : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (q t))⁻¹) 0 0 := by
      simpa only [zero_div, neg_zero] using (hq_deriv.sqrt (hq_pos 0).ne').fun_inv
        (Real.sqrt_ne_zero'.mpr (hq_pos 0))
    exact hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ congrArg Inv.inv (hq_norm t))
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa only [one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hsmul := hinv_deriv.fun_smul hpath
  have h0 : ‖x‖⁻¹ • v = v := by rw [hx, inv_one, one_smul]
  simpa only [zero_smul, add_zero, zero_add, h0] using hsmul

private lemma contDiffWithinAt_sphere_retraction {n : ℕ} :
    ContDiffOn ℝ 1 (Function.uncurry fun x v : EuclideanSpace ℝ (Fin n) ↦
      ‖x + v‖⁻¹ • (x + v)) {p | p.1 + p.2 ≠ 0} := fun p hp ↦ by
  have hcd_add : ContDiffAt ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ q.1 + q.2) p :=
    (contDiff_fst (𝕜 := ℝ)).add (contDiff_snd (𝕜 := ℝ)) |>.contDiffAt
  exact ((hcd_add.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul hcd_add |>.contDiffWithinAt

private lemma exists_isNonmonotoneGradSeq_sphere_fin2_aux :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let M : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let T : EuclideanSpace ℝ (Fin 2) → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦ (ℝ ∙ x)ᗮ
    let g := euclideanMetric (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪e₀, x⟫
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ e₀ - ⟪e₀, x⟫ • x
    let U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := {p | p.1 + p.2 ≠ 0}
    let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x v ↦ ‖x + v‖⁻¹ • (x + v)
    ∃ X τ ℓ, IsRiemannianGradOn M T g f grad ∧ IsLocalRetractionOn M T U U R ∧
      IsNonmonotoneGradSeq M g f grad U R (1 / 2) (1 / 2) (1 / 2) 1 1 X τ (fun _ ↦ 1) ℓ ∧
      ∃ xStar ∈ M, MapClusterPt xStar atTop X ∧ grad xStar = 0 := by
  intro e₀ M T g f grad U R
  have hg : IsRiemannianMetricOn M T g := isRiemannianMetricOn_euclideanMetric _ M T
  have hf_cd : ContDiff ℝ 1 f := (innerSL ℝ e₀).contDiff
  have hfd_f (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f x = innerSL ℝ e₀ :=
    (innerSL ℝ e₀).hasFDerivAt.fderiv
  have hgrad : IsRiemannianGradOn M T g f grad := by
    refine ⟨fun x hx ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_, fun x _ v hv ↦ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right] at hx
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one,
        real_inner_comm x e₀, sub_self]
    · have hxv := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv
      change ⟪e₀ - ⟪e₀, x⟫ • x, v⟫ = fderiv ℝ f x v
      rw [hfd_f x, innerSL_apply_apply, inner_sub_left, real_inner_smul_left,
        (real_inner_comm x v).symm, hxv, mul_zero, sub_zero]
  have hR : IsLocalRetractionOn M T U U R := by
    refine ⟨(continuous_fst.add continuous_snd).isOpen_preimage _ isOpen_ne, Subset.rfl,
      contDiffWithinAt_sphere_retraction, fun x hx ↦ ?_, fun x _ v _ hdom ↦ ?_,
      fun x hx v hv ↦ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right] at hx
      dsimp only [R]; rw [add_zero, hx, inv_one, one_smul]
    · rw [Metric.mem_sphere, dist_zero_right]; dsimp only [R]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom)]
    · rw [Metric.mem_sphere, dist_zero_right] at hx
      exact hasDerivAt_sphere_retraction hx
        ((real_inner_comm x v).symm ▸ Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv)
  have hU_mem : ∀ x ∈ M, (x, 0) ∈ U := fun x hx ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hx; simp only [U, mem_ofPred_eq, add_zero]
    exact norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  have he00 : ⟪e₀, e₀⟫ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he₀_mem : e₀ ∈ M := by
    rw [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg e₀, real_inner_self_eq_norm_sq e₀]
  obtain ⟨X, τ, ℓ, _, hseq⟩ := exists_isNonmonotoneGradSeq (α := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ))
    (δ := (1 / 2 : ℝ)) (γMin := 1) (γMax := 1) (γ := fun _ ↦ 1) hg hgrad hR
    (hf_cd.differentiable one_ne_zero) he₀_mem hU_mem (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hgrad_cont : ContinuousOn grad M :=
    ((continuous_const (y := e₀)).sub ((innerSL ℝ e₀).continuous.smul continuous_id)).continuousOn
  exact ⟨X, τ, ℓ, hgrad, hR, hseq, exists_clusterPt_and_grad_eq_zero_of_isCompact
    (α := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ)) (δ := (1 / 2 : ℝ)) (γMin := 1) (γMax := 1) hg hgrad hR
    hf_cd hseq (isCompact_sphere 0 1) hU_mem hgrad_cont (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)⟩

/-- Positive curved-manifold witness on `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` with normalization
retraction `R x v = ‖x + v‖⁻¹ • (x + v)` on `U = {(x, v) | x + v ≠ 0}`. -/
theorem exists_isNonmonotoneGradSeq_sphere_fin2 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let M : Set E2 := Metric.sphere 0 1
    let T : E2 → Submodule ℝ E2 := fun x ↦ (ℝ ∙ x)ᗮ
    let g := euclideanMetric E2
    let e₀ : E2 := EuclideanSpace.single 0 1
    let f : E2 → ℝ := fun x ↦ ⟪e₀, x⟫
    let grad : E2 → E2 := fun x ↦ e₀ - ⟪e₀, x⟫ • x
    let U : Set (E2 × E2) := {p | p.1 + p.2 ≠ 0}
    let R : E2 → E2 → E2 := fun x v ↦ ‖x + v‖⁻¹ • (x + v)
    ∃ X τ ℓ, IsRiemannianGradOn M T g f grad ∧ IsLocalRetractionOn M T U U R ∧
      IsNonmonotoneGradSeq M g f grad U R (1 / 2) (1 / 2) (1 / 2) 1 1 X τ (fun _ ↦ 1) ℓ ∧
      ∃ xStar ∈ M, MapClusterPt xStar atTop X ∧ grad xStar = 0 :=
  exists_isNonmonotoneGradSeq_sphere_fin2_aux

/-- Positive witness on any nontrivial real inner product space `E` for
`f x = (1 / 2) * ‖x‖ ^ 2`: an explicit unit-step sequence converges to `0`. -/
theorem exists_isNonmonotoneGradSeq_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    let f : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ∃ X τ ℓ, IsNonmonotoneGradSeq Set.univ (euclideanMetric E) f id Set.univ
        (fun x v ↦ x + v) (1 / 2) (1 / 2) (1 / 2) 1 1 X τ (fun _ ↦ 1) ℓ ∧
      ∃ x₀ ≠ (0 : E), X 0 = x₀ ∧ MapClusterPt (0 : E) atTop X := by
  intro f; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let X : ℕ → E := fun i ↦ if i = 0 then x₀ else 0
  have hc_nn (i : ℕ) : 0 ≤ zhRefVal (1 / 2) (f ∘ X) i := le_zhRefVal_of_forall_le (by norm_num)
    (fun _ ↦ by dsimp only [Function.comp_apply, f]; positivity) i
  refine ⟨X, fun _ ↦ 1, fun _ ↦ 0, ⟨mem_univ _, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ by simp,
    fun i ↦ ⟨mem_univ _, ?_⟩, fun _ _ hm ↦ absurd hm (Nat.not_lt_zero _),
    fun i ↦ by cases i <;> simp [X]⟩, x₀, hx₀, rfl,
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun i hi ↦ by
      simp [X, Nat.ne_zero_iff_zero_lt.mpr hi]).mapClusterPt⟩
  cases i with
  | zero =>
    have h0 : X 0 = x₀ := rfl
    have hc0 : zhRefVal (1 / 2) (f ∘ X) 0 = (1 / 2 : ℝ) * ‖x₀‖ ^ 2 := rfl
    rw [h0, hc0]
    simp only [one_smul, id_eq, add_neg_cancel, f, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, euclideanMetric_apply, inner_neg_right,
      real_inner_self_eq_norm_sq, mul_one]
    nlinarith [sq_nonneg ‖x₀‖]
  | succ i =>
    have hi : X (i + 1) = 0 := by simp [X]
    rw [hi]
    simp only [id_eq, neg_zero, smul_zero, add_zero, f, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, euclideanMetric_apply, inner_zero_left]
    linarith [hc_nn (i + 1)]

/-- Sharpness of `β < 1`: at `β = 1`, Armijo backtracking fails on `f x = (1 / 2) * ‖x‖ ^ 2`
at any `x ≠ 0` in any nontrivial inner product space `E`. -/
theorem not_exists_isNonmonotoneArmijo_beta_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {δ γ : ℝ} (hδ0 : 0 < δ) (hγ : 0 < γ) :
    ∃ x : E, x ≠ 0 ∧ ¬ ∃ ℓ : ℕ, IsNonmonotoneArmijo (euclideanMetric E)
      (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) id Set.univ (fun a v ↦ a + v) 1
      ((1 / 2 : ℝ) * ‖x‖ ^ 2) x (γ * δ ^ ℓ) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E); refine ⟨x, hx, ?_⟩
  rintro ⟨ℓ, _, harm⟩
  set t : ℝ := γ * δ ^ ℓ
  have ht : 0 < t := mul_pos hγ (pow_pos hδ0 ℓ)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  dsimp only [euclideanMetric_apply, id_eq] at harm
  rw [show x + t • (-x) = (1 - t) • x by rw [smul_neg, sub_smul, one_smul]; abel,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_neg_right, real_inner_self_eq_norm_sq,
    one_mul, mul_neg] at harm
  nlinarith [show 0 < (1 / 2 : ℝ) * t ^ 2 * ‖x‖ ^ 2 by positivity]

/-- Sharpness of `(xStar, 0) ∈ U`: restricting `R x v = x + v` to
`U = {p | 0 < ⟪e, p.1⟫} ∩ {p | 0 < ⟪e, p.1 + p.2⟫}` yields a valid `IsNonmonotoneGradSeq`
converging to `0` with `(0, 0) ∉ U` and `grad 0 = e ≠ 0`. -/
theorem exists_isNonmonotoneGradSeq_tendsto_grad_ne_zero_of_not_mem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (e : E) (U : Set (E × E)) (X : ℕ → E) (τ : ℕ → ℝ) (ℓ : ℕ → ℕ),
      IsOpen U ∧ (0, (0 : E)) ∉ U ∧
      IsNonmonotoneGradSeq Set.univ (euclideanMetric E) (fun x ↦ ⟪e, x⟫) (fun _ ↦ e) U
        (fun x v ↦ x + v) 0 (1 / 2) (1 / 2) 1 1 X τ (fun _ ↦ 1) ℓ ∧
      Tendsto X atTop (𝓝 0) ∧ e ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let e : E := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let U : Set (E × E) := {p | 0 < ⟪e, p.1⟫} ∩ {p | 0 < ⟪e, p.1 + p.2⟫}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_const.inner (continuous_fst.add continuous_snd)))
  let X : ℕ → E := fun i ↦ (1 / 2 : ℝ) ^ i • e
  let ℓ : ℕ → ℕ := fun i ↦ i + 1
  let τ : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1)
  have hX_tend : Tendsto X atTop (𝓝 0) := by
    simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).smul (tendsto_const_nhds (x := e))
  refine ⟨e, U, X, τ, ℓ, hU_open, by simp [U], ⟨mem_univ _, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    fun i ↦ by simp [τ, ℓ], fun i ↦ ?_, fun i m hm ⟨⟨_, hpos⟩, _⟩ ↦ ?_,
    fun i ↦ by simp only [X, τ, smul_neg]; rw [pow_succ']; module⟩,
    hX_tend, norm_ne_zero_iff.mp (by rw [he_norm]; norm_num)⟩
  · have hstep_vec : X i + τ i • (-e) = (1 / 2 : ℝ) ^ (i + 1) • e := by
      simp only [X, τ, smul_neg]; rw [pow_succ']; module
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 < ⟪e, (1 / 2 : ℝ) ^ i • e⟫
      rw [real_inner_smul_right, hee, mul_one]; positivity
    · change 0 < ⟪e, X i + τ i • (-e)⟫
      rw [hstep_vec, real_inner_smul_right, hee, mul_one]; positivity
    · dsimp only; rw [hstep_vec]
      simp only [zhRefVal_zero_left, Function.comp_apply, X, euclideanMetric_apply,
        real_inner_smul_right, inner_neg_right, hee, mul_one]
      have hp : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by rw [pow_succ']
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
      dsimp only [τ]; rw [hp]; nlinarith
  · change 0 < ⟪e, X i + ((1 : ℝ) * (1 / 2 : ℝ) ^ m) • (-e)⟫ at hpos
    have hinner : ⟪e, X i + ((1 : ℝ) * (1 / 2 : ℝ) ^ m) • (-e)⟫ =
        (1 / 2 : ℝ) ^ i - (1 / 2 : ℝ) ^ m := by
      dsimp only [X]
      rw [one_mul, inner_add_right, real_inner_smul_right e e ((1 / 2 : ℝ) ^ i),
        real_inner_smul_right e (-e) ((1 / 2 : ℝ) ^ m), inner_neg_right, hee, mul_one, mul_neg,
        mul_one, sub_eq_add_neg]
    rw [hinner] at hpos
    linarith [pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (Nat.lt_succ_iff.mp hm)]

/-- Sharpness of gradient continuity at `xStar`: on `EuclideanSpace ℝ (Fin 2)` with linear
objective `f x = x 0`, Euclidean metric, and `R x v = x + v`, discontinuous 1-dimensional tangent
lines `T (X k)` yield a valid `IsNonmonotoneGradSeq` converging to `xStar` with
`grad xStar ≠ 0`. -/
theorem exists_isNonmonotoneGradSeq_tendsto_grad_ne_zero_of_discontinuous_tangent :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e₀ : E2 := EuclideanSpace.single 0 1
    ∃ (T : E2 → Submodule ℝ E2) (grad : E2 → E2) (X : ℕ → E2) (τ : ℕ → ℝ) (ℓ : ℕ → ℕ)
      (xStar : E2), IsRiemannianGradOn Set.univ T (euclideanMetric E2) (fun x ↦ ⟪e₀, x⟫) grad ∧
      IsNonmonotoneGradSeq Set.univ (euclideanMetric E2) (fun x ↦ ⟪e₀, x⟫) grad Set.univ
        (fun x v ↦ x + v) 0 (1 / 2) (1 / 2) 1 1 X τ (fun _ ↦ 1) ℓ ∧
      Tendsto X atTop (𝓝 xStar) ∧ grad xStar ≠ 0 := by
  classical
  intro E2 e₀
  let e₁ : E2 := EuclideanSpace.single 1 1
  have he00 : ⟪e₀, e₀⟫ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₀]
  have he11 : ⟪e₁, e₁⟫ = 1 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have he01 : ⟪e₀, e₁⟫ = 0 := by rw [EuclideanSpace.inner_single_left]; simp [e₁]
  have hn0 : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀, real_inner_self_eq_norm_sq e₀]
  have hn1 : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁, real_inner_self_eq_norm_sq e₁]
  let x_seq : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
  let dx : ℕ → ℝ := fun k ↦ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)
  let dy : ℕ → ℝ := fun k ↦ Real.sqrt (dx k - (dx k) ^ 2)
  have hdx_pos (k : ℕ) : 0 < dx k := by positivity
  have hdx_lt (k : ℕ) : dx k < 1 := by
    have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [dx]; linarith
  have hdy_sq (k : ℕ) : dy k ^ 2 = dx k - (dx k) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [hdx_pos k, hdx_lt k]))
  have hdy_sum : Summable dy := by
    have hle (k : ℕ) : dy k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hpow : 0 ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      have h1 : dx k - (dx k) ^ 2 ≤ (1 / 4 : ℝ) ^ (k + 1) := by dsimp only [dx]; nlinarith
      have h2 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) ^ (k + 1) := by
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num
      linarith
    exact Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) hle
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective)
  let y_seq : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, dy j
  let X : ℕ → E2 := fun k ↦ x_seq k • e₀ + y_seq k • e₁
  have hinner_X (k : ℕ) : ⟪e₀, X k⟫ = x_seq k := by
    dsimp only [X]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he00, he01, mul_one,
      mul_zero, add_zero]
  have hX_inj : Function.Injective X := fun i j hij ↦
    StrictAnti.injective (fun a b hab ↦ pow_lt_pow_right_of_lt_one₀ (a := (1 / 4 : ℝ))
      (by norm_num) (by norm_num) (Nat.succ_lt_succ hab))
      (by simpa only [hinner_X] using congrArg (fun z : E2 ↦ ⟪e₀, z⟫) hij)
  let xStar : E2 := (∑' j, dy j) • e₁
  have hX_tend : Tendsto X atTop (𝓝 xStar) := by
    have hx0 : Tendsto x_seq atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [zero_smul, zero_add] using
      (hx0.smul (tendsto_const_nhds (x := e₀))).add
        (hdy_sum.tendsto_sum_tsum_nat.smul (tendsto_const_nhds (x := e₁)))
  let T : E2 → Submodule ℝ E2 := fun x ↦
    if h : ∃ k, X k = x then Submodule.span ℝ {X (Classical.choose h) - X (Classical.choose h + 1)}
    else ⊤
  let grad : E2 → E2 := fun x ↦
    if h : ∃ k, X k = x then X (Classical.choose h) - X (Classical.choose h + 1) else e₀
  have hgrad_X (i : ℕ) : grad (X i) = X i - X (i + 1) := by
    have hch : ∃ k, X k = X i := ⟨i, rfl⟩
    simp only [grad, hch, ↓reduceDIte, hX_inj (Classical.choose_spec hch)]
  have hdx_eq (k : ℕ) : x_seq k - x_seq (k + 1) = dx k := by simp only [x_seq, dx, pow_succ']; ring
  have hstep_norm (k : ℕ) : ‖X k - X (k + 1)‖ ^ 2 = dx k := by
    have hvec : X k - X (k + 1) = dx k • e₀ + (-dy k) • e₁ := by
      simp only [X, y_seq, Finset.sum_range_succ, neg_smul, ← hdx_eq k]; module
    rw [hvec, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, he01, mul_zero,
      mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hn0, hn1, mul_one, mul_one, sq_abs, sq_abs, neg_sq, hdy_sq k]; ring
  have he₀_fd (x : E2) : fderiv ℝ (fun z ↦ ⟪e₀, z⟫) x = innerSL ℝ e₀ :=
    (innerSL ℝ e₀).hasFDerivAt.fderiv
  refine ⟨T, grad, X, fun _ ↦ 1, fun _ ↦ 0, xStar, ⟨fun x _ ↦ ?_, fun x _ v hv ↦ ?_⟩,
    ⟨mem_univ _, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ by simp, fun i ↦ ⟨mem_univ _, ?_⟩,
      fun _ _ hm ↦ absurd hm (Nat.not_lt_zero _),
      fun i ↦ by dsimp only; rw [one_smul, hgrad_X]; abel⟩, hX_tend, ?_⟩
  · by_cases h : ∃ k, X k = x
    · simp only [T, grad, h, ↓reduceDIte]; exact Submodule.subset_span (mem_singleton _)
    · simp only [T, h, ↓reduceDIte]; trivial
  · by_cases h : ∃ k, X k = x
    · simp only [T, grad, h, ↓reduceDIte] at hv ⊢
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      set k := Classical.choose h
      have hinner_diff : ⟪e₀, X k - X (k + 1)⟫ = dx k := by
        rw [inner_sub_right, hinner_X, hinner_X, hdx_eq]
      simp only [euclideanMetric_apply, real_inner_smul_right, he₀_fd x, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hstep_norm k, hinner_diff]
    · simp only [grad, h, ↓reduceDIte, euclideanMetric_apply, he₀_fd x, innerSL_apply_apply]
  · dsimp only
    rw [show X i + (1 : ℝ) • (-grad (X i)) = X (i + 1) by rw [one_smul, hgrad_X]; abel]
    simp only [zhRefVal_zero_left, Function.comp_apply, hinner_X, euclideanMetric_apply, hgrad_X,
      inner_neg_right, real_inner_self_eq_norm_sq, hstep_norm i]
    linarith [hdx_eq i, hdx_pos i]
  · have hnot : ¬ ∃ k, X k = xStar := fun ⟨k, hk⟩ ↦ (by positivity : 0 < x_seq k).ne' <| by
      simpa only [hinner_X, xStar, real_inner_smul_right, he01, mul_zero] using
        congrArg (fun z : E2 ↦ ⟪e₀, z⟫) hk
    simp only [grad, hnot, ↓reduceDIte]
    exact fun h ↦ by simpa [e₀] using congrArg (fun z : E2 ↦ z 0) h

end Witnesses

end PaperLib.Optimization
