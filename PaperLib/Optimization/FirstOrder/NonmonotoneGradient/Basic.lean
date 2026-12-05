/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.PSeries

/-!
# Zhang--Hager Non-Monotone Riemannian Gradient Method

Zhang--Hager scalar calculus (`PaperLib.Optimization.zhWeight`, `PaperLib.Optimization.zhRefVal`),
embedded inner-product-space Riemannian metrics, gradients, and retractions, finite termination of
Armijo backtracking, the Global Criticality Theorem (Zhang--Hager 2004 /
Gao--Son--Absil--Stykel 2021), and $\alpha = 1$ liminf convergence. Positive and sharpness
witnesses live in `PaperLib.Optimization.FirstOrder.NonmonotoneGradient.Witnesses`.

## Main declarations

- **Scalar**: `PaperLib.Optimization.zhWeight`, `PaperLib.Optimization.zhRefVal`,
  `PaperLib.Optimization.zhWeight_pos`, `PaperLib.Optimization.zhWeight_le_inv`,
  `PaperLib.Optimization.apply_le_zhRefVal`, `PaperLib.Optimization.zhRefVal_antitone`,
  `PaperLib.Optimization.summable_div_zhWeight`,
  `PaperLib.Optimization.summable_div_zhWeight_mul`,
  `PaperLib.Optimization.summable_of_zhRefVal_bddBelow`,
  `PaperLib.Optimization.liminf_eq_zero_of_zhRefVal_one_bddBelow`.
- **Setup & backtracking**: `PaperLib.Optimization.IsRiemannianMetricOn`,
  `PaperLib.Optimization.euclideanMetric`, `PaperLib.Optimization.IsRiemannianGradOn`,
  `PaperLib.Optimization.continuousWithinAt_grad_of_proj`,
  `PaperLib.Optimization.IsLocalRetractionOn`, `PaperLib.Optimization.IsNonmonotoneArmijo`,
  `PaperLib.Optimization.exists_isNonmonotoneArmijo`,
  `PaperLib.Optimization.nonmonotoneArmijoExp`, `PaperLib.Optimization.IsNonmonotoneGradSeq`,
  `PaperLib.Optimization.exists_isNonmonotoneGradSeq`.
- **Convergence**: `PaperLib.Optimization.global_criticality`,
  `PaperLib.Optimization.global_criticality_of_continuousProj`,
  `PaperLib.Optimization.exists_clusterPt_and_grad_eq_zero_of_isCompact`,
  `PaperLib.Optimization.liminf_step_inner_grad_eq_zero_of_alpha_one`,
  `PaperLib.Optimization.grad_eq_zero_of_tendsto_alpha_one`,
  `PaperLib.Optimization.liminf_norm_grad_eq_zero_of_isCompact_alpha_one`.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Optimization

/-! ### 1. Zhang--Hager Non-Monotone Scalar Sequences -/

section ZhangHagerScalar

/-- Zhang--Hager normalization weights: `q_0 = 1`, `q_{k+1} = α * q_k + 1`. -/
@[expose] def zhWeight (α : ℝ) (k : ℕ) : ℝ := Nat.rec 1 (fun _ q ↦ α * q + 1) k

theorem zhWeight_def (α : ℝ) (k : ℕ) :
    zhWeight α k = Nat.rec 1 (fun _ q ↦ α * q + 1) k := rfl

@[simp, grind =] theorem zhWeight_zero (α : ℝ) : zhWeight α 0 = 1 := rfl

@[simp, grind =] theorem zhWeight_succ (α : ℝ) (k : ℕ) :
    zhWeight α (k + 1) = α * zhWeight α k + 1 := rfl

@[simp] theorem zhWeight_zero_left (k : ℕ) : zhWeight 0 k = 1 := by cases k <;> simp

@[simp] theorem zhWeight_one (k : ℕ) : zhWeight 1 k = (k : ℝ) + 1 := by
  induction k with | zero => simp | succ k ih => rw [zhWeight_succ, one_mul, ih, Nat.cast_succ]

theorem zhWeight_eq_sum (α : ℝ) (k : ℕ) : zhWeight α k = ∑ i ∈ Finset.range (k + 1), α ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [zhWeight_succ, ih, Finset.mul_sum]; conv_rhs => rw [Finset.sum_range_succ', pow_zero]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' α i).symm

/-- Lower bound `1 ≤ zhWeight α k` for `0 ≤ α`. -/
theorem one_le_zhWeight {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 1 ≤ zhWeight α k := by
  induction k with | zero => simp | succ k ih => rw [zhWeight_succ]; nlinarith

/-- Positivity `0 < zhWeight α k` for `0 ≤ α`. -/
theorem zhWeight_pos {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 0 < zhWeight α k :=
  zero_lt_one.trans_le (one_le_zhWeight hα k)

/-- Monotonicity of `zhWeight α` in `k` for `0 ≤ α`. -/
theorem zhWeight_monotone {α : ℝ} (hα : 0 ≤ α) : Monotone (zhWeight α) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with | zero => simp; linarith | succ k ih => rw [zhWeight_succ, zhWeight_succ]; gcongr

/-- Uniform geometric upper bound `zhWeight α k ≤ (1 - α)⁻¹` when `0 ≤ α < 1`. -/
theorem zhWeight_le_inv {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℕ) :
    zhWeight α k ≤ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  induction k with
  | zero => rw [zhWeight_zero, ← one_div, le_div_iff₀ h1α]; linarith
  | succ k ih =>
    calc zhWeight α (k + 1) ≤ α * (1 - α)⁻¹ + 1 := by rw [zhWeight_succ]; gcongr
      _ = (1 - α)⁻¹ := by field_simp [h1α.ne']; ring

/-- Uniform reciprocal lower bound `1 - α ≤ (zhWeight α k)⁻¹` when `0 ≤ α < 1`. -/
theorem one_sub_le_inv_zhWeight {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℕ) :
    1 - α ≤ (zhWeight α k)⁻¹ := by
  rw [← one_div, le_div_iff₀ (zhWeight_pos hα0 k), mul_comm, ← le_div_iff₀ (sub_pos.mpr hα1),
    one_div]
  exact zhWeight_le_inv hα0 hα1 k

/-- Zhang--Hager reference value sequence: `c_0 = f_seq 0`,
`c_{k+1} = (α * q_k * c_k + f_seq (k + 1)) / q_{k+1}`. -/
@[expose] def zhRefVal (α : ℝ) (f_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  Nat.rec (f_seq 0) (fun j c ↦ (α * zhWeight α j * c + f_seq (j + 1)) / zhWeight α (j + 1)) k

theorem zhRefVal_def (α : ℝ) (f_seq : ℕ → ℝ) (k : ℕ) : zhRefVal α f_seq k = Nat.rec (f_seq 0)
    (fun j c ↦ (α * zhWeight α j * c + f_seq (j + 1)) / zhWeight α (j + 1)) k := rfl

@[simp, grind =] theorem zhRefVal_zero (α : ℝ) (f_seq : ℕ → ℝ) :
    zhRefVal α f_seq 0 = f_seq 0 := rfl

@[simp, grind =] theorem zhRefVal_succ (α : ℝ) (f_seq : ℕ → ℝ) (k : ℕ) :
    zhRefVal α f_seq (k + 1) =
      (α * zhWeight α k * zhRefVal α f_seq k + f_seq (k + 1)) / zhWeight α (k + 1) := rfl

@[simp] theorem zhRefVal_zero_left (f_seq : ℕ → ℝ) (k : ℕ) : zhRefVal 0 f_seq k = f_seq k := by
  cases k <;> simp

/-- Uniform lower bounds on `f_seq` propagate to `zhRefVal α f_seq` for `0 ≤ α`. -/
theorem le_zhRefVal_of_forall_le {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ} {b : ℝ}
    (hb : ∀ k, b ≤ f_seq k) (k : ℕ) : b ≤ zhRefVal α f_seq k := by
  induction k with
  | zero => simpa using hb 0
  | succ k ih =>
    rw [zhRefVal_succ, le_div_iff₀ (zhWeight_pos hα (k + 1)), zhWeight_succ]
    nlinarith [mul_nonneg hα (zhWeight_pos hα k).le, hb (k + 1)]

/-- Boundedness below of `f_seq` implies boundedness below of `zhRefVal α f_seq`. -/
theorem bddBelow_zhRefVal_of_bddBelow {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ}
    (hbdd : BddBelow (Set.range f_seq)) : BddBelow (Set.range (zhRefVal α f_seq)) :=
  let ⟨b, hb⟩ := hbdd
  ⟨b, by rintro _ ⟨k, rfl⟩; exact le_zhRefVal_of_forall_le hα (fun j ↦ hb ⟨j, rfl⟩) k⟩

/-- One-step bound: `f_seq (k + 1) ≤ c_k` implies `f_seq (k + 1) ≤ c_{k+1}`. -/
theorem apply_succ_le_zhRefVal_succ {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ} {k : ℕ}
    (hk : f_seq (k + 1) ≤ zhRefVal α f_seq k) : f_seq (k + 1) ≤ zhRefVal α f_seq (k + 1) := by
  rw [zhRefVal_succ, le_div_iff₀ (zhWeight_pos hα (k + 1)), zhWeight_succ]
  nlinarith [mul_nonneg hα (zhWeight_pos hα k).le]

/-- `f_seq (k + 1) ≤ zhRefVal α f_seq k` implies `f_seq k ≤ zhRefVal α f_seq k`. -/
theorem apply_le_zhRefVal_of_le {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ}
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k) (k : ℕ) :
    f_seq k ≤ zhRefVal α f_seq k := by
  cases k with | zero => simp | succ k => exact apply_succ_le_zhRefVal_succ hα (hstep k)

/-- `f_seq (k + 1) ≤ c_k - d_k` with `0 ≤ d_k` implies `f_seq k ≤ c_k`. -/
theorem apply_le_zhRefVal {α : ℝ} (hα : 0 ≤ α) {f_seq d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k) (k : ℕ) :
    f_seq k ≤ zhRefVal α f_seq k :=
  apply_le_zhRefVal_of_le hα (fun j ↦ by linarith [hstep j, hd j]) k

/-- Quantitative reference decrease: `c_{k+1} ≤ c_k - d / q_{k+1}`. -/
theorem zhRefVal_succ_le_sub_div {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ} {k : ℕ} {d : ℝ}
    (hk : f_seq (k + 1) ≤ zhRefVal α f_seq k - d) :
    zhRefVal α f_seq (k + 1) ≤ zhRefVal α f_seq k - d / zhWeight α (k + 1) := by
  have hpos := zhWeight_pos hα (k + 1); rw [zhRefVal_succ, le_sub_iff_add_le]
  calc (α * zhWeight α k * zhRefVal α f_seq k + f_seq (k + 1)) / zhWeight α (k + 1) +
          d / zhWeight α (k + 1)
      = (α * zhWeight α k * zhRefVal α f_seq k + f_seq (k + 1) + d) / zhWeight α (k + 1) := by ring
    _ ≤ zhRefVal α f_seq k := by rw [div_le_iff₀ hpos, zhWeight_succ]; nlinarith

/-- Non-increasingness of `zhRefVal α f_seq` under `f_seq (k + 1) ≤ zhRefVal α f_seq k`. -/
theorem zhRefVal_antitone_of_le {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ}
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k) : Antitone (zhRefVal α f_seq) :=
  antitone_nat_of_succ_le fun k ↦ by
    simpa using zhRefVal_succ_le_sub_div hα (d := 0) (by simpa using hstep k)

/-- Non-increasingness of `zhRefVal α f_seq` under `f_seq (k + 1) ≤ c_k - d_k`, `0 ≤ d_k`. -/
theorem zhRefVal_antitone {α : ℝ} (hα : 0 ≤ α) {f_seq d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k) : Antitone (zhRefVal α f_seq) :=
  zhRefVal_antitone_of_le hα fun k ↦ by linarith [hstep k, hd k]

/-- Any cluster limit `L` of `f_seq ∘ φ` lower-bounds `zhRefVal α f_seq` everywhere. -/
theorem le_zhRefVal_of_subseq_tendsto {α : ℝ} (hα : 0 ≤ α) {f_seq : ℕ → ℝ}
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {L : ℝ} (hlim : Tendsto (f_seq ∘ φ) atTop (𝓝 L)) (k : ℕ) : L ≤ zhRefVal α f_seq k := by
  refine le_of_tendsto hlim ?_
  filter_upwards [hφ.eventually (eventually_ge_atTop k)] with n hn
  exact (apply_le_zhRefVal_of_le hα hstep (φ n)).trans (zhRefVal_antitone_of_le hα hstep hn)

/-- Telescoping partial-sum upper bound for `∑ k < N, d k / zhWeight α (k + 1)`. -/
theorem sum_div_zhWeight_le {α : ℝ} (hα : 0 ≤ α) {f_seq d : ℕ → ℝ}
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k) (N : ℕ) :
    ∑ k ∈ Finset.range N, d k / zhWeight α (k + 1) ≤ zhRefVal α f_seq 0 - zhRefVal α f_seq N := by
  have htele : ∑ k ∈ Finset.range N, (zhRefVal α f_seq k - zhRefVal α f_seq (k + 1)) =
      zhRefVal α f_seq 0 - zhRefVal α f_seq N := by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  calc ∑ k ∈ Finset.range N, d k / zhWeight α (k + 1)
      ≤ ∑ k ∈ Finset.range N, (zhRefVal α f_seq k - zhRefVal α f_seq (k + 1)) :=
        Finset.sum_le_sum fun k _ ↦ by linarith [zhRefVal_succ_le_sub_div hα (hstep k)]
    _ = zhRefVal α f_seq 0 - zhRefVal α f_seq N := htele

/-- Telescoping weighted summability `Summable (fun k ↦ d k / zhWeight α (k + 1))`. -/
theorem summable_div_zhWeight {α : ℝ} (hα : 0 ≤ α) {f_seq d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k)
    (hbdd : BddBelow (Set.range (zhRefVal α f_seq))) :
    Summable (fun k ↦ d k / zhWeight α (k + 1)) :=
  let ⟨L, hL⟩ := hbdd
  summable_of_sum_range_le (c := zhRefVal α f_seq 0 - L)
    (fun k ↦ div_nonneg (hd k) (zhWeight_pos hα (k + 1)).le)
    fun N ↦ (sum_div_zhWeight_le hα hstep N).trans (by linarith [hL ⟨N, rfl⟩])

/-- Telescoping weighted summability in product form `(zhWeight α (k + 1))⁻¹ * d k`. -/
theorem summable_div_zhWeight_mul {α : ℝ} (hα : 0 ≤ α) {f_seq d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k)
    (hbdd : BddBelow (Set.range (zhRefVal α f_seq))) :
    Summable (fun k ↦ (zhWeight α (k + 1))⁻¹ * d k) := by
  simpa only [div_eq_inv_mul] using summable_div_zhWeight hα hd hstep hbdd

/-- Summability of `d` when `0 ≤ α < 1` and `zhRefVal α f_seq` is bounded below. -/
theorem summable_of_zhRefVal_bddBelow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f_seq d : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k)
    (hbdd : BddBelow (Set.range (zhRefVal α f_seq))) : Summable d := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine Summable.of_nonneg_of_le hd (fun k ↦ ?_)
    ((summable_div_zhWeight hα0 hd hstep hbdd).mul_left (1 - α)⁻¹)
  have h1 : (1 - α) * d k ≤ d k / zhWeight α (k + 1) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (one_sub_le_inv_zhWeight hα0 hα1 _) (hd k)
  calc d k = (1 - α)⁻¹ * ((1 - α) * d k) := by field_simp [h1α.ne']
    _ ≤ (1 - α)⁻¹ * (d k / zhWeight α (k + 1)) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1α.le)

/-- Convergence `d k → 0` when `0 ≤ α < 1` and `zhRefVal α f_seq` is bounded below. -/
theorem tendsto_zero_of_zhRefVal_bddBelow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {f_seq d : ℕ → ℝ}
    (hd : ∀ k, 0 ≤ d k) (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal α f_seq k - d k)
    (hbdd : BddBelow (Set.range (zhRefVal α f_seq))) : Tendsto d atTop (𝓝 0) :=
  (summable_of_zhRefVal_bddBelow hα0 hα1 hd hstep hbdd).tendsto_atTop_zero

/-- For `α = 1`, if `zhRefVal 1 f_seq` is bounded below and `0 ≤ d k`, `d k < ε` frequently. -/
theorem frequently_lt_of_zhRefVal_one_bddBelow {f_seq d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal 1 f_seq k - d k)
    (hbdd : BddBelow (Set.range (zhRefVal 1 f_seq))) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, d k < ε := by
  by_contra hnot; rw [not_frequently, eventually_atTop] at hnot; obtain ⟨N, hN⟩ := hnot
  let g : ℕ → ℝ := fun k ↦ ε / ((k : ℝ) + 2)
  have hsum : Summable (fun k : ℕ ↦ d k / ((k : ℝ) + 2)) :=
    (summable_div_zhWeight zero_le_one hd hstep hbdd).congr fun k ↦ by
      rw [zhWeight_one, Nat.cast_succ]; ring_nf
  have hg_shift : Summable (fun k ↦ g (k + N)) := Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg hε.le (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (not_lt.mp (hN (k + N) (Nat.le_add_left N k)))
      (by positivity)) ((summable_nat_add_iff N).mpr hsum)
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) :=
    (((summable_nat_add_iff N).mp hg_shift).mul_left ε⁻¹).congr fun k ↦ by
      dsimp only [g]; field_simp [hε.ne']
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 2).mp (hharm.congr fun k ↦ by push_cast; ring_nf))

private lemma liminf_eq_zero_of_nonneg_frequently_lt {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hfreq : ∀ ε > 0, ∃ᶠ k in atTop, d k < ε) : liminf d atTop = 0 := by
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop d := ⟨1, fun a ha ↦
    let ⟨_, hka, hk1⟩ := ((eventually_map.mp ha).and_frequently (hfreq 1 one_pos)).exists
    le_trans hka hk1.le⟩
  refine le_antisymm ?_ (le_liminf_of_le hcobdd (eventually_map.mpr (Eventually.of_forall hd)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]; exact liminf_le_of_frequently_le ((hfreq ε hε).mono fun _ h ↦ h.le)
    ⟨0, eventually_map.mpr (Eventually.of_forall hd)⟩

/-- For `α = 1`, if `zhRefVal 1 f_seq` is bounded below and `0 ≤ d k`, `liminf d atTop = 0`. -/
theorem liminf_eq_zero_of_zhRefVal_one_bddBelow {f_seq d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, f_seq (k + 1) ≤ zhRefVal 1 f_seq k - d k)
    (hbdd : BddBelow (Set.range (zhRefVal 1 f_seq))) : liminf d atTop = 0 :=
  liminf_eq_zero_of_nonneg_frequently_lt hd
    (fun _ hε ↦ frequently_lt_of_zhRefVal_one_bddBelow hd hstep hbdd hε)

end ZhangHagerScalar

/-! ### 2. Embedded-Manifold Metric, Riemannian Gradient, and Local Retraction -/

section RiemannianSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embedded Riemannian metric on `M ⊆ E` with tangent field `T`. -/
@[expose]
def IsRiemannianMetricOn (M : Set E) (T : E → Submodule ℝ E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  (∀ x ∈ M, ∀ u ∈ T x, ∀ v ∈ T x, g x u v = g x v u) ∧
    (∀ x ∈ M, ∀ v ∈ T x, v ≠ 0 → 0 < g x v v) ∧ ContinuousOn g M

theorem isRiemannianMetricOn_def (M : Set E) (T : E → Submodule ℝ E)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) : IsRiemannianMetricOn M T g =
      ((∀ x ∈ M, ∀ u ∈ T x, ∀ v ∈ T x, g x u v = g x v u) ∧
        (∀ x ∈ M, ∀ v ∈ T x, v ≠ 0 → 0 < g x v v) ∧ ContinuousOn g M) := rfl

@[grind =] theorem isRiemannianMetricOn_iff {M : Set E} {T : E → Submodule ℝ E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} : IsRiemannianMetricOn M T g ↔
      (∀ x ∈ M, ∀ u ∈ T x, ∀ v ∈ T x, g x u v = g x v u) ∧
        (∀ x ∈ M, ∀ v ∈ T x, v ≠ 0 → 0 < g x v v) ∧ ContinuousOn g M := Iff.rfl

/-- Riemannian gradient of `f : E → ℝ` on `(M, T, g)`. -/
@[expose]
def IsRiemannianGradOn (M : Set E) (T : E → Submodule ℝ E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (f : E → ℝ) (grad : E → E) : Prop :=
  (∀ x ∈ M, grad x ∈ T x) ∧ (∀ x ∈ M, ∀ v ∈ T x, g x (grad x) v = fderiv ℝ f x v)

theorem isRiemannianGradOn_def (M : Set E) (T : E → Submodule ℝ E) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (f : E → ℝ) (grad : E → E) : IsRiemannianGradOn M T g f grad =
      ((∀ x ∈ M, grad x ∈ T x) ∧ (∀ x ∈ M, ∀ v ∈ T x, g x (grad x) v = fderiv ℝ f x v)) := rfl

@[grind =] theorem isRiemannianGradOn_iff {M : Set E} {T : E → Submodule ℝ E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E} : IsRiemannianGradOn M T g f grad ↔
      (∀ x ∈ M, grad x ∈ T x) ∧ (∀ x ∈ M, ∀ v ∈ T x, g x (grad x) v = fderiv ℝ f x v) := Iff.rfl

/-- Local retraction on `(M, T)` with domain `dom` and open `C¹` locus `U ⊆ dom`. -/
@[expose]
def IsLocalRetractionOn (M : Set E) (T : E → Submodule ℝ E) (dom U : Set (E × E))
    (R : E → E → E) : Prop :=
  IsOpen U ∧ U ⊆ dom ∧ ContDiffOn ℝ 1 (Function.uncurry R) U ∧ (∀ x ∈ M, R x 0 = x) ∧
    (∀ x ∈ M, ∀ v ∈ T x, (x, v) ∈ dom → R x v ∈ M) ∧
    (∀ x ∈ M, ∀ v ∈ T x, HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0)

theorem isLocalRetractionOn_def (M : Set E) (T : E → Submodule ℝ E) (dom U : Set (E × E))
    (R : E → E → E) : IsLocalRetractionOn M T dom U R = (IsOpen U ∧ U ⊆ dom ∧
      ContDiffOn ℝ 1 (Function.uncurry R) U ∧ (∀ x ∈ M, R x 0 = x) ∧
      (∀ x ∈ M, ∀ v ∈ T x, (x, v) ∈ dom → R x v ∈ M) ∧
      (∀ x ∈ M, ∀ v ∈ T x, HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0)) := rfl

@[grind =] theorem isLocalRetractionOn_iff {M : Set E} {T : E → Submodule ℝ E}
    {dom U : Set (E × E)} {R : E → E → E} : IsLocalRetractionOn M T dom U R ↔
      IsOpen U ∧ U ⊆ dom ∧ ContDiffOn ℝ 1 (Function.uncurry R) U ∧ (∀ x ∈ M, R x 0 = x) ∧
        (∀ x ∈ M, ∀ v ∈ T x, (x, v) ∈ dom → R x v ∈ M) ∧
        (∀ x ∈ M, ∀ v ∈ T x, HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0) := Iff.rfl

section SetupProjections
variable {M : Set E} {T : E → Submodule ℝ E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ}
  {grad : E → E} {dom U : Set (E × E)} {R : E → E → E}
theorem IsRiemannianMetricOn.symm (hg : IsRiemannianMetricOn M T g) {x : E} (hx : x ∈ M)
    {u v : E} (hu : u ∈ T x) (hv : v ∈ T x) : g x u v = g x v u := hg.1 x hx u hu v hv

theorem IsRiemannianMetricOn.pos (hg : IsRiemannianMetricOn M T g) {x : E} (hx : x ∈ M)
    {v : E} (hv : v ∈ T x) (hv0 : v ≠ 0) : 0 < g x v v := hg.2.1 x hx v hv hv0

theorem IsRiemannianMetricOn.nonneg (hg : IsRiemannianMetricOn M T g) {x : E} (hx : x ∈ M)
    {v : E} (hv : v ∈ T x) : 0 ≤ g x v v := by
  rcases eq_or_ne v 0 with rfl | hv0; exacts [by simp, (hg.pos hx hv hv0).le]

theorem IsRiemannianMetricOn.continuousOn (hg : IsRiemannianMetricOn M T g) : ContinuousOn g M :=
  hg.2.2

theorem IsRiemannianGradOn.mem_tangent (hgrad : IsRiemannianGradOn M T g f grad) {x : E}
    (hx : x ∈ M) : grad x ∈ T x := hgrad.1 x hx

theorem IsRiemannianGradOn.inner_eq_fderiv (hgrad : IsRiemannianGradOn M T g f grad) {x : E}
    (hx : x ∈ M) {v : E} (hv : v ∈ T x) : g x (grad x) v = fderiv ℝ f x v := hgrad.2 x hx v hv

theorem IsRiemannianGradOn.fderiv_neg_grad (hgrad : IsRiemannianGradOn M T g f grad) {x : E}
    (hx : x ∈ M) : fderiv ℝ f x (-grad x) = -g x (grad x) (grad x) := by
  rw [← hgrad.inner_eq_fderiv hx (Submodule.neg_mem _ (hgrad.mem_tangent hx)), map_neg]

theorem IsLocalRetractionOn.isOpen (hR : IsLocalRetractionOn M T dom U R) : IsOpen U := hR.1

theorem IsLocalRetractionOn.subset_dom (hR : IsLocalRetractionOn M T dom U R) : U ⊆ dom := hR.2.1

theorem IsLocalRetractionOn.contDiffOn (hR : IsLocalRetractionOn M T dom U R) :
    ContDiffOn ℝ 1 (Function.uncurry R) U := hR.2.2.1

theorem IsLocalRetractionOn.apply_zero (hR : IsLocalRetractionOn M T dom U R) {x : E}
    (hx : x ∈ M) : R x 0 = x := hR.2.2.2.1 x hx

theorem IsLocalRetractionOn.mem_manifold (hR : IsLocalRetractionOn M T dom U R) {x v : E}
    (hx : x ∈ M) (hv : v ∈ T x) (hdom : (x, v) ∈ dom) : R x v ∈ M := hR.2.2.2.2.1 x hx v hv hdom

theorem IsLocalRetractionOn.hasDerivAt (hR : IsLocalRetractionOn M T dom U R) {x v : E}
    (hx : x ∈ M) (hv : v ∈ T x) : HasDerivAt (fun t : ℝ ↦ R x (t • v)) v 0 := hR.2.2.2.2.2 x hx v hv
end SetupProjections

end RiemannianSetup

section MetricAndProjection

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Constant ambient Euclidean inner-product metric on `E`. -/
@[expose] def euclideanMetric : E → E →L[ℝ] E →L[ℝ] ℝ := fun _ ↦ innerSL ℝ

theorem euclideanMetric_def (x : E) : euclideanMetric E x = innerSL ℝ := rfl

@[simp, grind =] theorem euclideanMetric_apply (x u v : E) : euclideanMetric E x u v = ⟪u, v⟫ := rfl

/-- Constant ambient Euclidean metric satisfies `IsRiemannianMetricOn M T`. -/
theorem isRiemannianMetricOn_euclideanMetric (M : Set E) (T : E → Submodule ℝ E) :
    IsRiemannianMetricOn M T (euclideanMetric E) :=
  ⟨fun _ _ u _ v _ ↦ (real_inner_comm u v).symm, fun _ _ v _ hv0 ↦ by
    simpa only [euclideanMetric_apply, real_inner_self_eq_norm_sq] using
      sq_pos_of_pos (norm_pos_iff.mpr hv0), continuousOn_const⟩

variable {E} [FiniteDimensional ℝ E]

/-- In finite dimensions, if `T x` is the range of a continuous idempotent projection field `P`
on `M` near `xStar`, then `grad` is continuous at `xStar` within `M`. -/
theorem continuousWithinAt_grad_of_proj {M : Set E} {T : E → Submodule ℝ E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E} {P : E → E →L[ℝ] E} {xStar : E}
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hf : ContDiff ℝ 1 f) (hxStar : xStar ∈ M) (hP_cont : ContinuousWithinAt P M xStar)
    (hP_idem : ∀ᶠ x in 𝓝[M] xStar, P x ∘L P x = P x ∧ Set.range (P x) = (T x : Set E)) :
    ContinuousWithinAt grad M xStar := by
  let dualSymm := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  let compR := (ContinuousLinearMap.compL ℝ E E ℝ).flip
  let A : E → E →L[ℝ] E := fun x ↦ dualSymm ∘L ((compR (P x) ∘L g x ∘L P x) +
    (compR (ContinuousLinearMap.id ℝ E - P x) ∘L innerSL ℝ ∘L (ContinuousLinearMap.id ℝ E - P x)))
  let rhs : E → E := fun x ↦ dualSymm ((fderiv ℝ f x).comp (P x))
  have hA_cont : ContinuousWithinAt A M xStar := by
    have hq : ContinuousWithinAt (fun x : E ↦ ContinuousLinearMap.id ℝ E - P x) M xStar :=
      continuousWithinAt_const.sub hP_cont
    exact continuousWithinAt_const.clm_comp
      (((compR.continuous.continuousWithinAt.comp hP_cont (mapsTo_univ _ _)).clm_comp
          ((hg.continuousOn xStar hxStar).clm_comp hP_cont)).add
        ((compR.continuous.continuousWithinAt.comp hq (mapsTo_univ _ _)).clm_comp
          (continuousWithinAt_const.clm_comp hq)))
  have hrhs_cont : ContinuousWithinAt rhs M xStar := dualSymm.continuous.continuousWithinAt.comp
    (((hf.continuous_fderiv one_ne_zero).continuousWithinAt).clm_comp hP_cont) (mapsTo_univ _ _)
  have hA_inner (x w u : E) : ⟪A x w, u⟫ = g x (P x w) (P x u) + ⟪w - P x w, u - P x u⟫ := by
    have hdual (φ : E →L[ℝ] ℝ) : ⟪dualSymm φ, u⟫ = φ u := InnerProductSpace.toDual_symm_apply
    simp only [A, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, hdual]; rfl
  have hinj : Function.Injective (A xStar).toLinearMap := by
    intro w₁ w₂ hw
    have h0 := hA_inner xStar (w₁ - w₂) (w₁ - w₂)
    rw [show A xStar (w₁ - w₂) = 0 by rw [map_sub, show A xStar w₁ = A xStar w₂ from hw, sub_self],
      inner_zero_left, real_inner_self_eq_norm_sq] at h0
    obtain ⟨_, hrange⟩ := hP_idem.self_of_nhdsWithin hxStar
    have hPmem : P xStar (w₁ - w₂) ∈ T xStar := by
      change P xStar (w₁ - w₂) ∈ (T xStar : Set E); rw [← hrange]; exact ⟨w₁ - w₂, rfl⟩
    have hg_nn := hg.nonneg hxStar hPmem
    have hn0 : ‖(w₁ - w₂) - P xStar (w₁ - w₂)‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖(w₁ - w₂) - P xStar (w₁ - w₂)‖]
    have hPw0 : P xStar (w₁ - w₂) = 0 := by by_contra hne; linarith [hg.pos hxStar hPmem hne]
    have hsub0 : (w₁ - w₂) - P xStar (w₁ - w₂) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
    rw [hPw0, sub_zero] at hsub0; exact sub_eq_zero.mp hsub0
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (A xStar).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  let uA : (E →L[ℝ] E)ˣ := ⟨A xStar, (e.symm : E →L[ℝ] E),
    by ext v; exact e.apply_symm_apply v, by ext v; exact e.symm_apply_apply v⟩
  have hinv_at : ContinuousAt Ring.inverse (A xStar) := NormedRing.inverse_continuousAt uA
  have hev_eq : grad =ᶠ[𝓝[M] xStar] fun x ↦ Ring.inverse (A x) (rhs x) := by
    filter_upwards [self_mem_nhdsWithin, hP_idem,
      hA_cont.eventually (Units.isOpen.mem_nhds uA.isUnit)] with x hx ⟨hidem, hrange⟩ ⟨ux, hux⟩
    have hAx_eq : A x (grad x) = rhs x := by
      refine ext_inner_right ℝ fun u ↦ ?_; rw [hA_inner]
      have hgt : grad x ∈ (T x : Set E) := hgrad.mem_tangent hx
      rw [← hrange] at hgt; rcases hgt with ⟨w, hw⟩
      have hPgrad : P x (grad x) = grad x := by rw [← hw]; exact DFunLike.congr_fun hidem w
      have hPu : P x u ∈ T x := by change P x u ∈ (T x : Set E); rw [← hrange]; exact ⟨u, rfl⟩
      have hdual_rhs : ⟪rhs x, u⟫ = fderiv ℝ f x (P x u) := by
        change ⟪(InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ f x).comp (P x)), u⟫ = _
        rw [InnerProductSpace.toDual_symm_apply]; rfl
      rw [hPgrad, sub_self, inner_zero_left, add_zero, hgrad.inner_eq_fderiv hx hPu, hdual_rhs]
    symm; rw [← hux, Ring.inverse_unit, ← (hux.symm ▸ hAx_eq : (ux : E →L[ℝ] E) (grad x) = rhs x)]
    change ((ux⁻¹ * ux : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (grad x) = grad x; rw [inv_mul_cancel]; rfl
  exact ((hinv_at.comp_continuousWithinAt hA_cont).clm_apply hrhs_cont).congr_of_eventuallyEq
    hev_eq (hev_eq.self_of_nhdsWithin hxStar)

end MetricAndProjection

/-! ### 3. Non-Monotone Armijo Backtracking and Iteration Sequences -/

section BacktrackingAndSeq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step non-monotone Armijo condition at `(x, c)` with step `t`. -/
@[expose]
def IsNonmonotoneArmijo (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (grad : E → E)
    (dom : Set (E × E)) (R : E → E → E) (β c : ℝ) (x : E) (t : ℝ) : Prop :=
  (x, t • (-grad x)) ∈ dom ∧ f (R x (t • (-grad x))) ≤ c + β * t * g x (grad x) (-grad x)

theorem isNonmonotoneArmijo_def (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (grad : E → E)
    (dom : Set (E × E)) (R : E → E → E) (β c : ℝ) (x : E) (t : ℝ) :
    IsNonmonotoneArmijo g f grad dom R β c x t = ((x, t • (-grad x)) ∈ dom ∧
      f (R x (t • (-grad x))) ≤ c + β * t * g x (grad x) (-grad x)) := rfl

@[simp, grind =] theorem isNonmonotoneArmijo_iff {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ}
    {grad : E → E} {dom : Set (E × E)} {R : E → E → E} {β c : ℝ} {x : E} {t : ℝ} :
    IsNonmonotoneArmijo g f grad dom R β c x t ↔ (x, t • (-grad x)) ∈ dom ∧
      f (R x (t • (-grad x))) ≤ c + β * t * g x (grad x) (-grad x) := Iff.rfl

/-- **Finite termination of non-monotone Armijo backtracking**. -/
theorem exists_isNonmonotoneArmijo {M : Set E} {T : E → Submodule ℝ E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E} {dom U : Set (E × E)}
    {R : E → E → E} {β δ γ c : ℝ} {x : E}
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : DifferentiableAt ℝ f x) (hx : x ∈ M)
    (hxU : (x, 0) ∈ U) (hc : f x ≤ c) (hβ1 : β < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) :
    ∃ ℓ : ℕ, IsNonmonotoneArmijo g f grad dom R β c x (γ * δ ^ ℓ) := by
  by_cases hgx0 : grad x = 0
  · exact ⟨0, by simpa [hgx0] using hR.subset_dom hxU, by simp [hgx0, hR.apply_zero hx, hc]⟩
  · set v : E := -grad x; have hs0 := hg.pos hx (hgrad.mem_tangent hx) hgx0
    have hR0 : R x ((0 : ℝ) • v) = x := by rw [zero_smul, hR.apply_zero hx]
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (R x (t • v))) (-g x (grad x) (grad x)) 0 := by
      have hfd : HasFDerivAt f (fderiv ℝ f x) (R x ((0 : ℝ) • v)) := by
        simpa only [hR0] using hf.hasFDerivAt
      simpa only [Function.comp_def, v, hgrad.fderiv_neg_grad hx] using
        hfd.comp_hasDerivAt (0 : ℝ) (hR.hasDerivAt hx (Submodule.neg_mem _ (hgrad.mem_tangent hx)))
    have hslope := hderiv.tendsto_slope_zero_right; simp only [zero_add, hR0, smul_eq_mul] at hslope
    have ht_pos : ∀ ℓ : ℕ, 0 < γ * δ ^ ℓ := fun ℓ ↦ mul_pos hγ (pow_pos hδ0 ℓ)
    have ht_nhds : Tendsto (fun ℓ : ℕ ↦ γ * δ ^ ℓ) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_mul γ, Eventually.of_forall ht_pos⟩
    have harm_ev := (hslope.comp ht_nhds).eventually
      (Iio_mem_nhds (by nlinarith : -g x (grad x) (grad x) < -β * g x (grad x) (grad x)))
    have hdom_ev : ∀ᶠ ℓ : ℕ in atTop, (x, (γ * δ ^ ℓ) • v) ∈ U := by
      have hcont : Continuous (fun t : ℝ ↦ (x, t • v)) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      have hpath : Tendsto (fun t : ℝ ↦ (x, t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (x, 0)) := by
        simpa only [zero_smul] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      exact (hpath.comp ht_nhds).eventually (hR.isOpen.mem_nhds hxU)
    obtain ⟨ℓ, hUℓ, harmℓ⟩ := (hdom_ev.and harm_ev).exists; refine ⟨ℓ, hR.subset_dom hUℓ, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left harmℓ.le (ht_pos ℓ).le
    dsimp only [Function.comp_apply] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ (ht_pos ℓ).ne', one_mul] at hmul
    rw [show g x (grad x) v = -g x (grad x) (grad x) by simp [v, map_neg]]; nlinarith

/-- Smallest backtracking exponent `ℓ` satisfying `IsNonmonotoneArmijo` at `(x, c)`. -/
@[expose]
def nonmonotoneArmijoExp (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (grad : E → E)
    (dom : Set (E × E)) (R : E → E → E) (β δ γ c : ℝ) (x : E) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, IsNonmonotoneArmijo g f grad dom R β c x (γ * δ ^ ℓ) then Nat.find h else 0

theorem nonmonotoneArmijoExp_def (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (grad : E → E)
    (dom : Set (E × E)) (R : E → E → E) (β δ γ c : ℝ) (x : E) :
    nonmonotoneArmijoExp g f grad dom R β δ γ c x = by
      classical
      exact if h : ∃ ℓ : ℕ, IsNonmonotoneArmijo g f grad dom R β c x (γ * δ ^ ℓ)
        then Nat.find h else 0 := rfl

theorem nonmonotoneArmijoExp_spec {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E}
    {dom : Set (E × E)} {R : E → E → E} {β δ γ c : ℝ} {x : E}
    (h : ∃ ℓ : ℕ, IsNonmonotoneArmijo g f grad dom R β c x (γ * δ ^ ℓ)) :
    IsNonmonotoneArmijo g f grad dom R β c x
      (γ * δ ^ nonmonotoneArmijoExp g f grad dom R β δ γ c x) := by
  classical
  simp only [nonmonotoneArmijoExp_def, h, ↓reduceDIte]; exact Nat.find_spec h

theorem nonmonotoneArmijoExp_min {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E}
    {dom : Set (E × E)} {R : E → E → E} {β δ γ c : ℝ} {x : E} {m : ℕ}
    (hm : m < nonmonotoneArmijoExp g f grad dom R β δ γ c x) :
    ¬ IsNonmonotoneArmijo g f grad dom R β c x (γ * δ ^ m) := by
  classical
  by_cases h : ∃ ℓ : ℕ, IsNonmonotoneArmijo g f grad dom R β c x (γ * δ ^ ℓ)
  · simp only [nonmonotoneArmijoExp_def, h, ↓reduceDIte] at hm; exact Nat.find_min h hm
  · simp only [nonmonotoneArmijoExp_def, h, ↓reduceDIte] at hm; exact absurd hm (Nat.not_lt_zero m)

/-- **Zhang--Hager non-monotone Riemannian gradient sequence** `(X, τ, γ, ℓ)`. -/
@[expose]
def IsNonmonotoneGradSeq (M : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (grad : E → E)
    (dom : Set (E × E)) (R : E → E → E) (α β δ γMin γMax : ℝ) (X : ℕ → E) (τ γ : ℕ → ℝ)
    (ℓ : ℕ → ℕ) : Prop :=
  X 0 ∈ M ∧ (∀ i : ℕ, γMin ≤ γ i ∧ γ i ≤ γMax) ∧ (∀ i : ℕ, τ i = γ i * δ ^ ℓ i) ∧
    (∀ i : ℕ, IsNonmonotoneArmijo g f grad dom R β (zhRefVal α (f ∘ X) i) (X i) (τ i)) ∧
    (∀ i : ℕ, ∀ m < ℓ i,
      ¬ IsNonmonotoneArmijo g f grad dom R β (zhRefVal α (f ∘ X) i) (X i) (γ i * δ ^ m)) ∧
    (∀ i : ℕ, X (i + 1) = R (X i) (τ i • (-grad (X i))))

theorem isNonmonotoneGradSeq_def (M : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ)
    (grad : E → E) (dom : Set (E × E)) (R : E → E → E) (α β δ γMin γMax : ℝ)
    (X : ℕ → E) (τ γ : ℕ → ℝ) (ℓ : ℕ → ℕ) :
    IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ = (X 0 ∈ M ∧
      (∀ i : ℕ, γMin ≤ γ i ∧ γ i ≤ γMax) ∧ (∀ i : ℕ, τ i = γ i * δ ^ ℓ i) ∧
      (∀ i : ℕ, IsNonmonotoneArmijo g f grad dom R β (zhRefVal α (f ∘ X) i) (X i) (τ i)) ∧
      (∀ i : ℕ, ∀ m < ℓ i,
        ¬ IsNonmonotoneArmijo g f grad dom R β (zhRefVal α (f ∘ X) i) (X i) (γ i * δ ^ m)) ∧
      (∀ i : ℕ, X (i + 1) = R (X i) (τ i • (-grad (X i))))) := rfl

@[grind =] theorem isNonmonotoneGradSeq_iff {M : Set E} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {f : E → ℝ} {grad : E → E} {dom : Set (E × E)} {R : E → E → E} {α β δ γMin γMax : ℝ}
    {X : ℕ → E} {τ γ : ℕ → ℝ} {ℓ : ℕ → ℕ} :
    IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ ↔ X 0 ∈ M ∧
      (∀ i : ℕ, γMin ≤ γ i ∧ γ i ≤ γMax) ∧ (∀ i : ℕ, τ i = γ i * δ ^ ℓ i) ∧
      (∀ i : ℕ, IsNonmonotoneArmijo g f grad dom R β (zhRefVal α (f ∘ X) i) (X i) (τ i)) ∧
      (∀ i : ℕ, ∀ m < ℓ i,
        ¬ IsNonmonotoneArmijo g f grad dom R β (zhRefVal α (f ∘ X) i) (X i) (γ i * δ ^ m)) ∧
      (∀ i : ℕ, X (i + 1) = R (X i) (τ i • (-grad (X i)))) := Iff.rfl

section SeqProj
variable {M : Set E} {T : E → Submodule ℝ E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ}
  {grad : E → E} {dom U : Set (E × E)} {R : E → E → E} {α β δ γMin γMax : ℝ}
  {X : ℕ → E} {τ γ : ℕ → ℝ} {ℓ : ℕ → ℕ}
theorem IsNonmonotoneGradSeq.mem
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hgrad : IsRiemannianGradOn M T g f grad) (hR : IsLocalRetractionOn M T dom U R) (i : ℕ) :
    X i ∈ M := by
  induction i with
  | zero => exact hseq.1
  | succ i ih =>
    rw [hseq.2.2.2.2.2 i]
    exact hR.mem_manifold ih (Submodule.smul_mem _ _ (Submodule.neg_mem _ (hgrad.mem_tangent ih)))
      (hseq.2.2.2.1 i).1

theorem IsNonmonotoneGradSeq.tau_pos
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hγMin : 0 < γMin) (hδ0 : 0 < δ) (i : ℕ) : 0 < τ i := by
  rw [hseq.2.2.1 i]; exact mul_pos (hγMin.trans_le (hseq.2.1 i).1) (pow_pos hδ0 (ℓ i))

theorem IsNonmonotoneGradSeq.step_le
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ) (i : ℕ) :
    (f ∘ X) (i + 1) ≤ zhRefVal α (f ∘ X) i - β * τ i * g (X i) (grad (X i)) (grad (X i)) := by
  have harm := (hseq.2.2.2.1 i).2; rw [← hseq.2.2.2.2.2 i] at harm
  simpa only [Function.comp_apply, map_neg, mul_neg, sub_eq_add_neg] using harm

theorem IsNonmonotoneGradSeq.apply_le_zhRefVal
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ0 : 0 < δ)
    (hγMin : 0 < γMin) (i : ℕ) : (f ∘ X) i ≤ zhRefVal α (f ∘ X) i :=
  PaperLib.Optimization.apply_le_zhRefVal hα
    (fun k ↦ mul_nonneg (mul_nonneg hβ (hseq.tau_pos hγMin hδ0 k).le)
      (hg.nonneg (hseq.mem hgrad hR k) (hgrad.mem_tangent (hseq.mem hgrad hR k)))) hseq.step_le i

theorem IsNonmonotoneGradSeq.zhRefVal_antitone
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ0 : 0 < δ)
    (hγMin : 0 < γMin) : Antitone (zhRefVal α (f ∘ X)) :=
  PaperLib.Optimization.zhRefVal_antitone hα
    (fun k ↦ mul_nonneg (mul_nonneg hβ (hseq.tau_pos hγMin hδ0 k).le)
      (hg.nonneg (hseq.mem hgrad hR k) (hgrad.mem_tangent (hseq.mem hgrad hR k)))) hseq.step_le
end SeqProj

/-- Existence of a non-monotone Riemannian gradient sequence starting from `X₀ ∈ M`. -/
theorem exists_isNonmonotoneGradSeq {M : Set E} {T : E → Submodule ℝ E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E} {dom U : Set (E × E)}
    {R : E → E → E} {α β δ γMin γMax : ℝ} {X₀ : E} {γ : ℕ → ℝ}
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : Differentiable ℝ f)
    (hX₀ : X₀ ∈ M) (hU : ∀ x ∈ M, (x, 0) ∈ U) (hα : 0 ≤ α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγMin : 0 < γMin) (hγ : ∀ i, γMin ≤ γ i ∧ γ i ≤ γMax) :
    ∃ (X : ℕ → E) (τ : ℕ → ℝ) (ℓ : ℕ → ℕ),
      X 0 = X₀ ∧ IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ := by
  let step : ℕ → E × ℝ × ℝ → E × ℝ × ℝ := fun i s ↦
    let x' := R s.1 ((γ i * δ ^ nonmonotoneArmijoExp g f grad dom R β δ (γ i) s.2.2 s.1) •
      (-grad s.1))
    (x', α * s.2.1 + 1, (α * s.2.1 * s.2.2 + f x') / (α * s.2.1 + 1))
  let state : ℕ → E × ℝ × ℝ := Nat.rec (X₀, (1 : ℝ), f X₀) step
  let X : ℕ → E := fun i ↦ (state i).1
  let ℓ : ℕ → ℕ := fun i ↦ nonmonotoneArmijoExp g f grad dom R β δ (γ i) (state i).2.2 (X i)
  let τ : ℕ → ℝ := fun i ↦ γ i * δ ^ ℓ i
  have hinv : ∀ i, X i ∈ M ∧ (state i).2.1 = zhWeight α i ∧
      (state i).2.2 = zhRefVal α (f ∘ X) i ∧ f (X i) ≤ (state i).2.2 := by
    intro i; induction i with
    | zero => exact ⟨hX₀, rfl, rfl, le_rfl⟩
    | succ i ih =>
      rcases ih with ⟨hXi, hqi, hci, hfi⟩
      have harm := nonmonotoneArmijoExp_spec (exists_isNonmonotoneArmijo hg hgrad hR (hf (X i)) hXi
        (hU (X i) hXi) hfi hβ1 hδ0 hδ1 (hγMin.trans_le (hγ i).1))
      have hX_succ : X (i + 1) = R (X i) (τ i • (-grad (X i))) := rfl
      have hc_eq : (α * (state i).2.1 * (state i).2.2 + f (X (i + 1))) /
          (α * (state i).2.1 + 1) = zhRefVal α (f ∘ X) (i + 1) := by
        rw [hqi, hci, zhRefVal_succ, zhWeight_succ]; rfl
      refine ⟨by rw [hX_succ]; exact hR.mem_manifold hXi (Submodule.smul_mem _ _
          (Submodule.neg_mem _ (hgrad.mem_tangent hXi))) harm.1,
        by change α * (state i).2.1 + 1 = _; rw [hqi, zhWeight_succ], hc_eq, ?_⟩
      change f (X (i + 1)) ≤ (α * (state i).2.1 * (state i).2.2 + f (X (i + 1))) /
        (α * (state i).2.1 + 1)
      rw [hc_eq]
      have h1 : f (X (i + 1)) ≤ (state i).2.2 + β * τ i * g (X i) (grad (X i)) (-grad (X i)) :=
        by simpa only [← hX_succ] using harm.2
      have hτ_nn : 0 ≤ τ i := mul_nonneg (hγMin.trans_le (hγ i).1).le (pow_pos hδ0 (ℓ i)).le
      have hnn := mul_nonneg (mul_nonneg hβ0.le hτ_nn) (hg.nonneg hXi (hgrad.mem_tangent hXi))
      rw [hci, map_neg, mul_neg] at h1
      exact apply_succ_le_zhRefVal_succ hα
        (show (f ∘ X) (i + 1) ≤ zhRefVal α (f ∘ X) i by dsimp only [Function.comp_apply]; linarith)
  refine ⟨X, τ, ℓ, rfl, hX₀, hγ, fun _ ↦ rfl, fun i ↦ ?_, fun i m hm ↦ ?_, fun _ ↦ rfl⟩
  · rcases hinv i with ⟨hXi, _, hci, hfi⟩; rw [← hci]
    exact nonmonotoneArmijoExp_spec (exists_isNonmonotoneArmijo hg hgrad hR (hf (X i)) hXi
      (hU (X i) hXi) hfi hβ1 hδ0 hδ1 (hγMin.trans_le (hγ i).1))
  · rw [← (hinv i).2.2.1]; exact nonmonotoneArmijoExp_min hm

end BacktrackingAndSeq

/-! ### 4. Global Criticality Theorem and `α = 1` Liminf Convergence -/

section GlobalCriticality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Set E} {T : E → Submodule ℝ E} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ}
  {grad : E → E} {dom U : Set (E × E)} {R : E → E → E} {α β δ γMin γMax : ℝ}
  {X : ℕ → E} {τ γ : ℕ → ℝ} {ℓ : ℕ → ℕ}

private lemma tendsto_clm_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {u : ℕ → A →L[ℝ] B} {v : ℕ → A}
    {u₀ : A →L[ℝ] B} {v₀ : A} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k ↦ u k (v k)) atTop (𝓝 (u₀ v₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (u₀, v₀)).comp (hu.prodMk_nhds hv)

private lemma grad_eq_zero_of_subseq_prod_tendsto_zero
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : ContDiff ℝ 1 f)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hγMin : 0 < γMin)
    {xStar : E} (hxStar : xStar ∈ M) (hxStarU : (xStar, 0) ∈ U)
    (hgrad_cont : ContinuousWithinAt grad M xStar) {φ : ℕ → ℕ}
    (hXφ : Tendsto (X ∘ φ) atTop (𝓝 xStar))
    (hprod : Tendsto (fun k ↦ τ (φ k) * g (X (φ k)) (grad (X (φ k))) (grad (X (φ k))))
      atTop (𝓝 0)) : grad xStar = 0 := by
  classical
  by_contra hgrad0; have heta := hg.pos hxStar (hgrad.mem_tangent hxStar) hgrad0
  have hx_mem : ∀ k, X (φ k) ∈ M := fun k ↦ hseq.mem hgrad hR (φ k)
  have hXφ_w := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hXφ
    (Eventually.of_forall hx_mem)
  have hgrad_tend : Tendsto (fun k ↦ grad (X (φ k))) atTop (𝓝 (grad xStar)) :=
    hgrad_cont.tendsto.comp hXφ_w
  have hv_tend := hgrad_tend.neg
  have hg_tend := tendsto_clm_apply
    (tendsto_clm_apply ((hg.continuousOn xStar hxStar).tendsto.comp hXφ_w) hgrad_tend) hgrad_tend
  have hτφ : Tendsto (τ ∘ φ) atTop (𝓝 0) := by
    have hdiv := hprod.div hg_tend heta.ne'; rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hg_tend.eventually (Ioi_mem_nhds (half_lt_self heta))] with k hk
    exact mul_div_cancel_right₀ (τ (φ k)) ((lt_trans (half_pos heta) hk).ne')
  have hℓ_pos : ∀ᶠ k in atTop, 1 ≤ ℓ (φ k) := by
    filter_upwards [hτφ.eventually (Iio_mem_nhds hγMin)] with k hk
    dsimp only [Function.comp_apply] at hk; by_contra h0
    have hτk : τ (φ k) = γ (φ k) := by
      rw [hseq.2.2.1 (φ k), Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0), pow_zero, mul_one]
    linarith [(hseq.2.1 (φ k)).1]
  let t : ℕ → ℝ := fun k ↦ γ (φ k) * δ ^ (ℓ (φ k) - 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ mul_pos (hγMin.trans_le (hseq.2.1 (φ k)).1) (pow_pos hδ0 _)
  have ht_eq : ∀ᶠ k in atTop, t k = τ (φ k) / δ := by
    filter_upwards [hℓ_pos] with k hk
    have hτe : τ (φ k) = t k * δ := by
      rw [hseq.2.2.1 (φ k)]; dsimp only [t]; conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      ring
    rw [hτe, mul_div_cancel_right₀ _ hδ0.ne']
  have ht_tend : Tendsto t atTop (𝓝 0) := by
    have hdiv := (hτφ.div_const δ).congr' (ht_eq.mono fun _ h ↦ h.symm); rwa [zero_div] at hdiv
  obtain ⟨S₁, S₂, hS₁, hS₂, hxS₁, h0S₂, hS_sub⟩ := isOpen_prod_iff.mp hR.isOpen xStar 0 hxStarU
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hS₁ xStar hxS₁
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp hS₂ 0 h0S₂
  have htv_lim : Tendsto (fun k ↦ t k * ‖-grad (X (φ k))‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht_tend.mul hv_tend.norm
  have hseg_U : ∀ᶠ k in atTop, ∀ s ∈ Set.Icc (0 : ℝ) (t k),
      (X (φ k), s • (-grad (X (φ k)))) ∈ U := by
    filter_upwards [hXφ.eventually (Metric.ball_mem_nhds xStar hr₁),
      htv_lim.eventually (Iio_mem_nhds hr₂)] with k hxk htvk s hs
    refine hS_sub (Set.mk_mem_prod (hb₁ hxk) (hb₂ ?_))
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt htvk
  let mvtPred (k : ℕ) (c : ℝ) : Prop := c ∈ Set.Ioo (0 : ℝ) (t k) ∧
    -β * g (X (φ k)) (grad (X (φ k))) (grad (X (φ k))) <
      fderiv ℝ f (R (X (φ k)) (c • (-grad (X (φ k)))))
        (fderiv ℝ (Function.uncurry R) (X (φ k), c • (-grad (X (φ k)))) (0, -grad (X (φ k))))
  have hmvt : ∀ᶠ k in atTop, ∃ c, mvtPred k c := by
    filter_upwards [hℓ_pos, hseg_U] with k hkℓ hkU
    set x := X (φ k); set v := -grad x
    have hfail := hseq.2.2.2.2.1 (φ k) (ℓ (φ k) - 1) (Nat.sub_lt hkℓ one_pos)
    rw [isNonmonotoneArmijo_iff, not_and, not_le] at hfail
    have hgt_c := hfail (hR.subset_dom (hkU (t k) ⟨(ht_pos k).le, le_rfl⟩))
    have hfx_le := hseq.apply_le_zhRefVal hg hgrad hR hα hβ0 hδ0 hγMin (φ k)
    have hderiv_seg : ∀ s ∈ Set.Icc (0 : ℝ) (t k), HasDerivAt (fun u : ℝ ↦ f (R x (u • v)))
        (fderiv ℝ f (R x (s • v)) (fderiv ℝ (Function.uncurry R) (x, s • v) (0, v))) s :=
      fun s hs ↦ by
        have hpU := hkU s hs
        have hR_fd := ((hR.contDiffOn (x, s • v) hpU).contDiffAt
          (hR.isOpen.mem_nhds hpU)).differentiableAt one_ne_zero |>.hasFDerivAt
        have hpath : HasDerivAt (fun u : ℝ ↦ (x, u • v)) ((0 : E), v) s := by
          simpa only [one_smul] using
            HasDerivAt.prodMk (hasDerivAt_const s x) ((hasDerivAt_id' s).smul_const v)
        exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s
          (by simpa only [Function.comp_def, Function.uncurry_apply_pair] using
            hR_fd.comp_hasDerivAt s hpath)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ f (R x (u • v))) _
      (ht_pos k) (fun s hs ↦ (hderiv_seg s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv_seg s ⟨hs.1.le, hs.2.le⟩)
    refine ⟨c, hc, ?_⟩
    rw [hslope, zero_smul, hR.apply_zero (hx_mem k), sub_zero, lt_div_iff₀ (ht_pos k)]
    rw [show g x (grad x) v = -g x (grad x) (grad x) by simp [v, map_neg]] at hgt_c
    dsimp only [Function.comp_apply, x] at hfx_le hgt_c; nlinarith
  let ξ : ℕ → ℝ := fun k ↦ if h : ∃ c, mvtPred k c then Classical.choose h else 0
  have hξ_ev : ∀ᶠ k in atTop, mvtPred k (ξ k) := hmvt.mono fun k hk ↦ by
    dsimp only [ξ]; rw [dite_eq_left_of_eq_true (eq_true hk)]; exact Classical.choose_spec hk
  have hξ_tend := squeeze_zero' (hξ_ev.mono fun _ h ↦ h.1.1.le)
    (hξ_ev.mono fun _ h ↦ h.1.2.le) ht_tend
  have hpair_tend : Tendsto (fun k ↦ (X (φ k), ξ k • (-grad (X (φ k))))) atTop (𝓝 (xStar, 0)) :=
    by simpa only [Function.comp_apply, zero_smul] using hXφ.prodMk_nhds (hξ_tend.smul hv_tend)
  have hRcd := (hR.contDiffOn (xStar, 0) hxStarU).contDiffAt (hR.isOpen.mem_nhds hxStarU)
  have hRx_tend : Tendsto (fun k ↦ R (X (φ k)) (ξ k • (-grad (X (φ k))))) atTop (𝓝 xStar) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, hR.apply_zero hxStar] using
      (hRcd.continuousAt.tendsto).comp hpair_tend
  have hdR_star : fderiv ℝ (Function.uncurry R) (xStar, 0) (0, -grad xStar) = -grad xStar := by
    have hR0 : HasFDerivAt (Function.uncurry R) (fderiv ℝ (Function.uncurry R) (xStar, 0))
        (xStar, (0 : ℝ) • (-grad xStar)) := by
      simpa only [zero_smul] using (hRcd.differentiableAt one_ne_zero).hasFDerivAt
    have hpath0 : HasDerivAt (fun u : ℝ ↦ (xStar, u • (-grad xStar))) ((0 : E), -grad xStar) 0 := by
      simpa only [one_smul] using HasDerivAt.prodMk
        (hasDerivAt_const (0 : ℝ) xStar) ((hasDerivAt_id' (0 : ℝ)).smul_const (-grad xStar))
    have hcomp0 : HasDerivAt (fun u : ℝ ↦ R xStar (u • (-grad xStar)))
        (fderiv ℝ (Function.uncurry R) (xStar, 0) (0, -grad xStar)) 0 := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hR0.comp_hasDerivAt 0 hpath0
    exact hcomp0.unique (hR.hasDerivAt hxStar (Submodule.neg_mem _ (hgrad.mem_tangent hxStar)))
  have hvec_tend := tendsto_clm_apply
    ((hRcd.continuousAt_fderiv one_ne_zero).tendsto.comp hpair_tend)
    ((tendsto_const_nhds (x := (0 : E))).prodMk_nhds hv_tend)
  rw [hdR_star] at hvec_tend
  have hlhs_tend := tendsto_clm_apply
    (((hf.continuous_fderiv one_ne_zero).tendsto xStar).comp hRx_tend) hvec_tend
  rw [hgrad.fderiv_neg_grad hxStar] at hlhs_tend
  have hle := le_of_tendsto_of_tendsto (hg_tend.const_mul (-β)) hlhs_tend
    (hξ_ev.mono fun _ h ↦ h.2.le)
  nlinarith

private lemma bddBelow_zhRefVal_of_subseq
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : ContDiff ℝ 1 f)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hγMin : 0 < γMin) {xStar : E}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hXφ : Tendsto (X ∘ φ) atTop (𝓝 xStar)) :
    BddBelow (Set.range (zhRefVal α (f ∘ X))) := by
  have hstep_le : ∀ i, (f ∘ X) (i + 1) ≤ zhRefVal α (f ∘ X) i := fun i ↦ by
    have hnn := mul_nonneg (mul_nonneg hβ (hseq.tau_pos hγMin hδ0 i).le)
      (hg.nonneg (hseq.mem hgrad hR i) (hgrad.mem_tangent (hseq.mem hgrad hR i)))
    linarith [hseq.step_le i]
  exact ⟨f xStar, by
    rintro _ ⟨k, rfl⟩
    exact le_zhRefVal_of_subseq_tendsto hα hstep_le hφ ((hf.continuous.tendsto xStar).comp hXφ) k⟩

/-- **Global Criticality Theorem** (Zhang--Hager 2004 / Gao--Son--Absil--Stykel 2021, Thm. 5.7):
under `0 ≤ α < 1`, `0 < β < 1`, `0 < δ < 1`, `0 < γMin ≤ γMax`, if `xStar ∈ M` is an
accumulation point of `X`, `(xStar, 0) ∈ U`, and `grad` is continuous at `xStar` within `M`,
then `grad xStar = 0`. -/
theorem global_criticality (hg : IsRiemannianMetricOn M T g)
    (hgrad : IsRiemannianGradOn M T g f grad) (hR : IsLocalRetractionOn M T dom U R)
    (hf : ContDiff ℝ 1 f) (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hγMin : 0 < γMin)
    {xStar : E} (hxStar : xStar ∈ M) (hxStarU : (xStar, 0) ∈ U)
    (hgrad_cont : ContinuousWithinAt grad M xStar) (hclust : MapClusterPt xStar atTop X) :
    grad xStar = 0 := by
  obtain ⟨φ, hφ_mono, hXφ⟩ := hclust.tendsto_subseq
  have hbdd := bddBelow_zhRefVal_of_subseq hg hgrad hR hf hseq hα0 hβ0.le hδ0 hγMin
    hφ_mono.tendsto_atTop hXφ
  let d : ℕ → ℝ := fun i ↦ β * τ i * g (X i) (grad (X i)) (grad (X i))
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mul_nonneg (mul_nonneg hβ0.le (hseq.tau_pos hγMin hδ0 i).le)
    (hg.nonneg (hseq.mem hgrad hR i) (hgrad.mem_tangent (hseq.mem hgrad hR i)))
  have hd_tend := tendsto_zero_of_zhRefVal_bddBelow hα0 hα1 hd_nn hseq.step_le hbdd
  have hprod : Tendsto (fun k ↦ τ (φ k) * g (X (φ k)) (grad (X (φ k))) (grad (X (φ k))))
      atTop (𝓝 0) := by
    have h1 := ((hd_tend.comp hφ_mono.tendsto_atTop).const_mul β⁻¹); rw [mul_zero] at h1
    exact h1.congr fun k ↦ by simp only [d, Function.comp_apply]; field_simp [hβ0.ne']
  exact grad_eq_zero_of_subseq_prod_tendsto_zero hg hgrad hR hf hseq hα0 hβ0.le hβ1 hδ0 hγMin
    hxStar hxStarU hgrad_cont hXφ hprod

/-- Compact-manifold existence of a critical accumulation point when `0 ≤ α < 1`. -/
theorem exists_clusterPt_and_grad_eq_zero_of_isCompact
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : ContDiff ℝ 1 f)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hM : IsCompact M) (hU : ∀ x ∈ M, (x, 0) ∈ U) (hgrad_cont : ContinuousOn grad M)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hγMin : 0 < γMin) :
    ∃ xStar ∈ M, MapClusterPt xStar atTop X ∧ grad xStar = 0 := by
  obtain ⟨xStar, hxStar, φ, hφ_mono, hXφ⟩ := hM.tendsto_subseq fun i ↦ hseq.mem hgrad hR i
  have hclust : MapClusterPt xStar atTop X := hXφ.mapClusterPt.of_comp hφ_mono.tendsto_atTop
  exact ⟨xStar, hxStar, hclust, global_criticality hg hgrad hR hf hseq hα0 hα1 hβ0 hβ1 hδ0 hγMin
    hxStar (hU xStar hxStar) (hgrad_cont xStar hxStar) hclust⟩

/-- For `α = 1`, if `zhRefVal 1 (f ∘ X)` is bounded below, then
`liminf_{i → ∞} τ i * g (X i) (grad (X i)) (grad (X i)) = 0`. -/
theorem liminf_step_inner_grad_eq_zero_of_alpha_one
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R 1 β δ γMin γMax X τ γ ℓ)
    (hβ0 : 0 < β) (hδ0 : 0 < δ) (hγMin : 0 < γMin)
    (hbdd : BddBelow (Set.range (zhRefVal 1 (f ∘ X)))) :
    liminf (fun i ↦ τ i * g (X i) (grad (X i)) (grad (X i))) atTop = 0 := by
  let d : ℕ → ℝ := fun i ↦ β * τ i * g (X i) (grad (X i)) (grad (X i))
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mul_nonneg (mul_nonneg hβ0.le (hseq.tau_pos hγMin hδ0 i).le)
    (hg.nonneg (hseq.mem hgrad hR i) (hgrad.mem_tangent (hseq.mem hgrad hR i)))
  refine liminf_eq_zero_of_nonneg_frequently_lt (fun i ↦ mul_nonneg (hseq.tau_pos hγMin hδ0 i).le
    (hg.nonneg (hseq.mem hgrad hR i) (hgrad.mem_tangent (hseq.mem hgrad hR i)))) fun ε hε ↦ ?_
  refine (frequently_lt_of_zhRefVal_one_bddBelow hd_nn hseq.step_le hbdd (mul_pos hβ0 hε)).mono
    fun i hi ↦ ?_
  have hd_eq : d i = β * (τ i * g (X i) (grad (X i)) (grad (X i))) := by simp only [d]; ring
  nlinarith

private lemma exists_subseq_prod_tendsto_zero_alpha_one
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R 1 β δ γMin γMax X τ γ ℓ)
    (hβ0 : 0 < β) (hδ0 : 0 < δ) (hγMin : 0 < γMin)
    (hbdd : BddBelow (Set.range (zhRefVal 1 (f ∘ X)))) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun k ↦ τ (φ k) * g (X (φ k)) (grad (X (φ k))) (grad (X (φ k)))) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun i ↦ β * τ i * g (X i) (grad (X i)) (grad (X i))
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mul_nonneg (mul_nonneg hβ0.le (hseq.tau_pos hγMin hδ0 i).le)
    (hg.nonneg (hseq.mem hgrad hR i) (hgrad.mem_tangent (hseq.mem hgrad hR i)))
  have hex : ∀ k : ℕ, ∃ i ≥ k, τ i * g (X i) (grad (X i)) (grad (X i)) < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨i, hik, hi⟩ := frequently_atTop.mp (frequently_lt_of_zhRefVal_one_bddBelow hd_nn
      hseq.step_le hbdd (div_pos hβ0 (by positivity : (0 : ℝ) < (k : ℝ) + 1))) k
    dsimp only [d] at hi; rw [mul_assoc, div_eq_mul_one_div] at hi
    exact ⟨i, hik, (mul_lt_mul_iff_right₀ hβ0).mp hi⟩
  choose φ hφ_ge hφ_lt using hex
  exact ⟨φ, tendsto_atTop_mono hφ_ge tendsto_id, squeeze_zero (fun k ↦ mul_nonneg
    (hseq.tau_pos hγMin hδ0 (φ k)).le (hg.nonneg (hseq.mem hgrad hR (φ k))
      (hgrad.mem_tangent (hseq.mem hgrad hR (φ k))))) (fun k ↦ (hφ_lt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- For `α = 1`, if `X` converges to `xStar ∈ M` with `(xStar, 0) ∈ U` and `grad` continuous
within `M` at `xStar`, then `grad xStar = 0`. -/
theorem grad_eq_zero_of_tendsto_alpha_one
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : ContDiff ℝ 1 f)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R 1 β δ γMin γMax X τ γ ℓ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hγMin : 0 < γMin)
    {xStar : E} (hxStar : xStar ∈ M) (hxStarU : (xStar, 0) ∈ U)
    (hgrad_cont : ContinuousWithinAt grad M xStar) (hX : Tendsto X atTop (𝓝 xStar)) :
    grad xStar = 0 := by
  have hbdd := bddBelow_zhRefVal_of_subseq hg hgrad hR hf hseq zero_le_one hβ0.le hδ0 hγMin
    tendsto_id hX
  obtain ⟨φ, hφ_tend, hprod⟩ :=
    exists_subseq_prod_tendsto_zero_alpha_one hg hgrad hR hseq hβ0 hδ0 hγMin hbdd
  exact grad_eq_zero_of_subseq_prod_tendsto_zero hg hgrad hR hf hseq zero_le_one hβ0.le hβ1 hδ0
    hγMin hxStar hxStarU hgrad_cont (hX.comp hφ_tend) hprod

/-- For `α = 1`, on a compact manifold `M` with `M × {0} ⊆ U` and continuous gradient,
`liminf_{i → ∞} ‖grad (X i)‖ = 0`. -/
theorem liminf_norm_grad_eq_zero_of_isCompact_alpha_one
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : ContDiff ℝ 1 f)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R 1 β δ γMin γMax X τ γ ℓ)
    (hM : IsCompact M) (hU : ∀ x ∈ M, (x, 0) ∈ U) (hgrad_cont : ContinuousOn grad M)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hγMin : 0 < γMin) :
    liminf (fun i ↦ ‖grad (X i)‖) atTop = 0 := by
  obtain ⟨x₀, _, φ₀, hφ₀_mono, hXφ₀⟩ := hM.tendsto_subseq fun i ↦ hseq.mem hgrad hR i
  have hbdd := bddBelow_zhRefVal_of_subseq hg hgrad hR hf hseq zero_le_one hβ0.le hδ0 hγMin
    hφ₀_mono.tendsto_atTop hXφ₀
  obtain ⟨φ, hφ_tend, hprod⟩ :=
    exists_subseq_prod_tendsto_zero_alpha_one hg hgrad hR hseq hβ0 hδ0 hγMin hbdd
  obtain ⟨xStar, hxStar, ψ, hψ_mono, hXψ⟩ := hM.tendsto_subseq fun k ↦ hseq.mem hgrad hR (φ k)
  have hcrit := grad_eq_zero_of_subseq_prod_tendsto_zero hg hgrad hR hf hseq zero_le_one hβ0.le hβ1
    hδ0 hγMin hxStar (hU xStar hxStar) (hgrad_cont xStar hxStar) hXψ
    (hprod.comp hψ_mono.tendsto_atTop)
  have hnorm_tend : Tendsto (fun k ↦ ‖grad (X (φ (ψ k)))‖) atTop (𝓝 0) := by
    have hg_tend := (hgrad_cont xStar hxStar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hXψ
        (Eventually.of_forall fun k ↦ hseq.mem hgrad hR (φ (ψ k))))
    simpa only [Function.comp_apply, hcrit, norm_zero] using hg_tend.norm
  refine liminf_eq_zero_of_nonneg_frequently_lt (fun _ ↦ norm_nonneg _) fun ε hε ↦ ?_
  rw [frequently_atTop]; intro N
  obtain ⟨k, hkN, hkε⟩ := (((hφ_tend.comp hψ_mono.tendsto_atTop).eventually
    (eventually_ge_atTop N)).and (hnorm_tend.eventually (Iio_mem_nhds hε))).exists
  exact ⟨φ (ψ k), hkN, hkε⟩

end GlobalCriticality

section GlobalCriticalityProj

/-- Global Criticality Theorem with continuity of `grad` deduced from a continuous idempotent
tangent-projection field `P` on `M` near `xStar` in finite dimensions. -/
theorem global_criticality_of_continuousProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Set E} {T : E → Submodule ℝ E}
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {grad : E → E} {dom U : Set (E × E)}
    {R : E → E → E} {P : E → E →L[ℝ] E} {α β δ γMin γMax : ℝ} {X : ℕ → E}
    {τ γ : ℕ → ℝ} {ℓ : ℕ → ℕ}
    (hg : IsRiemannianMetricOn M T g) (hgrad : IsRiemannianGradOn M T g f grad)
    (hR : IsLocalRetractionOn M T dom U R) (hf : ContDiff ℝ 1 f)
    (hseq : IsNonmonotoneGradSeq M g f grad dom R α β δ γMin γMax X τ γ ℓ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hγMin : 0 < γMin)
    {xStar : E} (hxStar : xStar ∈ M) (hxStarU : (xStar, 0) ∈ U)
    (hP_cont : ContinuousWithinAt P M xStar)
    (hP_idem : ∀ᶠ x in 𝓝[M] xStar, P x ∘L P x = P x ∧ Set.range (P x) = (T x : Set E))
    (hclust : MapClusterPt xStar atTop X) : grad xStar = 0 :=
  global_criticality hg hgrad hR hf hseq hα0 hα1 hβ0 hβ1 hδ0 hγMin hxStar hxStarU
    (continuousWithinAt_grad_of_proj hg hgrad hf hxStar hP_cont hP_idem) hclust

end GlobalCriticalityProj

end PaperLib.Optimization
