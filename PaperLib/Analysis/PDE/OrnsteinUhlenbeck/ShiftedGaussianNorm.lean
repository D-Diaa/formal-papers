/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shifted Gaussian Norms $L^{q, r}_\rho$ on $\mathbb{R}^n$

Functional-analytic bounds and varying-radius continuity for the shifted Gaussian norms
$$\|f\|_{L^{q, r}_\rho} = \sup_{|\xi| \le r} \Bigl(\int_{\mathbb{R}^n} |f(y)|^q
\rho(y - \xi)\,dy\Bigr)^{1 / q}$$
defined directly against the unit-time Euclidean heat kernel $\rho(y) = (4\pi)^{-n/2}
e^{-|y|^2 / 4}$ (`TauCeti.heatKernel 1`), proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.shiftedGaussianNorm`: the shifted Gaussian norm $L^{q, r}_\rho$ on
  $\mathbb{R}^n$ relative to `TauCeti.heatKernel 1`.

## Main results

* `PaperLib.MeasureTheory.shiftedGaussianNorm_def`,
  `PaperLib.MeasureTheory.shiftedGaussianNorm_abs`: definitional unfolding and invariance under
  pointwise absolute value.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_zero_radius_heatKernel`: evaluation at radius
  $r = 0$.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_nonneg`: nonnegativity for $r \ge 0$.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_mono_radius`: monotonicity in the shift radius
  $0 \le r_1 \le r_2$.
* `PaperLib.MeasureTheory.bddAbove_shiftedGaussianNorm_of_bdd`: boundedness above of the shifted
  $L^q_\rho$ family for uniformly bounded measurable functions.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_le_of_bdd`: uniform $L^\infty$ upper bound.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_const`: exact value on constant functions.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_const_mul`: nonnegative scalar homogeneity.
* `PaperLib.MeasureTheory.shiftedGaussianNorm_comp_linearIsometryEquiv`: invariance under
  orthogonal linear isometry equivalences.
* `PaperLib.MeasureTheory.continuousOn_shiftedGaussianNorm_two`: time-continuity of
  `τ ↦ shiftedGaussianNorm 2 (r τ) (fun y ↦ q y τ)` along a continuous nonnegative shift radius.
* `PaperLib.MeasureTheory.intervalIntegrable_exp_mul_sq_div_one_sub_exp_rpow`: interval
  integrability of weakly singular Volterra kernels $e^{b - t} g(t)^2 / (1 - e^{-(b - t)})^\theta$
  for $0 < \theta < 1$.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 1 & Ch. 3
  (Dominated Convergence and L^p Bounds), ISBN 0-07-100276-6.
* [L. C. Evans and R. F. Gariepy, *Measure theory and fine properties of
  functions*][lawrenceronald2025] (2025), Boca Raton, FL: CRC Press, Ch. 1 (Measure and
  Integration), doi:10.1201/9781003583004, ISBN 978-1-032-94644-3, Zbl 1569.28001.

## Tags

shifted Gaussian norm, heat kernel, Ornstein-Uhlenbeck, weighted Lp space
-/

public section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Real Set
open scoped Topology

/-- The shifted Gaussian norm `‖f‖_{L^{q, r}_ρ} = sup_{ξ ∈ B̄(0, r)} (∫ |f(y)|^q ρ(y - ξ) dy)^{1/q}`
on `ℝ^n`, where `ρ = TauCeti.heatKernel 1` is the unit-time Gaussian heat kernel. -/
@[expose]
noncomputable def shiftedGaussianNorm {n : ℕ} (q r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sSup ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
    (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) '' Metric.closedBall 0 r)

/-- Definitional equation for `shiftedGaussianNorm`. -/
theorem shiftedGaussianNorm_def {n : ℕ} (q r : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedGaussianNorm q r f =
      sSup ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) '' Metric.closedBall 0 r) :=
  rfl

/-- `shiftedGaussianNorm` depends only on the pointwise absolute value `|f|`. -/
@[simp]
theorem shiftedGaussianNorm_abs {n : ℕ} (q r : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedGaussianNorm q r (fun y ↦ |f y|) = shiftedGaussianNorm q r f := by
  simp only [shiftedGaussianNorm, abs_abs]

/-- At radius `r = 0`, `shiftedGaussianNorm q 0 f` reduces to
`(∫ |f y|^q * TauCeti.heatKernel 1 y dy)^{1/q}`. -/
theorem shiftedGaussianNorm_zero_radius_heatKernel {n : ℕ} {q : ℝ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedGaussianNorm q 0 f = (∫ y, |f y| ^ q * TauCeti.heatKernel 1 y) ^ (1 / q) := by
  rw [shiftedGaussianNorm, Metric.closedBall_zero, Set.image_singleton, csSup_singleton]
  simp

/-- Nonnegativity of `shiftedGaussianNorm q r f` for any radius `0 ≤ r`. -/
theorem shiftedGaussianNorm_nonneg {n : ℕ} {q r : ℝ} (hr : 0 ≤ r)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : 0 ≤ shiftedGaussianNorm q r f := by
  rw [shiftedGaussianNorm]
  set S : Set ℝ := (fun ξ : EuclideanSpace ℝ (Fin n) ↦
    (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) '' Metric.closedBall 0 r
  by_cases hbdd : BddAbove S
  · exact (Real.rpow_nonneg (integral_nonneg fun _ ↦ mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le) _).trans
      (le_csSup hbdd ⟨0, Metric.mem_closedBall_self hr, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Monotonicity of `shiftedGaussianNorm` in the shift radius `0 ≤ r₁ ≤ r₂`. -/
theorem shiftedGaussianNorm_mono_radius {n : ℕ} {q r₁ r₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hbdd : BddAbove ((fun ξ ↦
      (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) ''
        Metric.closedBall 0 r₂)) :
    shiftedGaussianNorm q r₁ f ≤ shiftedGaussianNorm q r₂ f := by
  rw [shiftedGaussianNorm, shiftedGaussianNorm]
  exact csSup_le_csSup hbdd (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr₁⟩)
    (Set.image_mono (Metric.closedBall_subset_closedBall hr))

private theorem shifted_integral_rpow_le_of_bdd {n : ℕ} {q M : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf : ∀ y, |f y| ≤ M)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q) ≤ M := by
  have hdom : Integrable (fun y ↦ M ^ q * TauCeti.heatKernel 1 (y - ξ)) :=
    ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).comp_sub_right
      ξ).const_mul (M ^ q)
  have hmeas_q : AEStronglyMeasurable
      (fun y ↦ |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) volume :=
    ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hf_meas.norm).mul
      ((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin n)) (k := ⊤) 1).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hpw : ∀ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ) ≤
      M ^ q * TauCeti.heatKernel 1 (y - ξ) := fun y ↦
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hf y) hq.le)
      (TauCeti.heatKernel_pos one_pos _).le
  have hint : Integrable (fun y ↦ |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) :=
    hdom.mono' hmeas_q (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (TauCeti.heatKernel_pos one_pos _).le)]; exact hpw y)
  have hint_le : ∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ) ≤ M ^ q := by
    refine (integral_mono hint hdom hpw).trans_eq ?_
    rw [integral_const_mul,
      integral_sub_right_eq_self (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin n)) 1) ξ,
      TauCeti.integral_heatKernel one_pos, mul_one]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _) (TauCeti.heatKernel_pos one_pos _).le) hint_le
    (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul hM, mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Boundedness above of the shifted `L^q_ρ` family for any uniformly bounded measurable `f`. -/
theorem bddAbove_shiftedGaussianNorm_of_bdd {n : ℕ} {q r M : ℝ}
    (hq : 0 < q) (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf : ∀ y, |f y| ≤ M) :
    BddAbove ((fun ξ ↦ (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) ''
      Metric.closedBall 0 r) := by
  refine ⟨M, ?_⟩; rintro _ ⟨ξ, -, rfl⟩; exact shifted_integral_rpow_le_of_bdd hq hM hf_meas hf ξ

/-- Pointwise bound `|f(y)| ≤ M` implies `shiftedGaussianNorm q r f ≤ M` for `q > 0` and `r ≥ 0`. -/
theorem shiftedGaussianNorm_le_of_bdd {n : ℕ} {q r M : ℝ}
    (hq : 0 < q) (hr : 0 ≤ r) (hM : 0 ≤ M) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf : ∀ y, |f y| ≤ M) :
    shiftedGaussianNorm q r f ≤ M := by
  rw [shiftedGaussianNorm]
  refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) ?_
  rintro _ ⟨ξ, -, rfl⟩; exact shifted_integral_rpow_le_of_bdd hq hM hf_meas hf ξ

/-- Exact value of `shiftedGaussianNorm` on constant functions:
`shiftedGaussianNorm q r (fun _ ↦ c) = |c|` for `q > 0` and `r ≥ 0`. -/
theorem shiftedGaussianNorm_const {n : ℕ} {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (c : ℝ) :
    shiftedGaussianNorm (n := n) q r (fun _ ↦ c) = |c| := by
  rw [shiftedGaussianNorm]
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (∫ y, |c| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q) = |c| := fun ξ ↦ by
    rw [integral_const_mul,
      integral_sub_right_eq_self (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin n)) 1) ξ,
      TauCeti.integral_heatKernel one_pos, mul_one, ← Real.rpow_mul (abs_nonneg c),
      mul_one_div_cancel hq.ne', Real.rpow_one]
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr⟩
  simp_rw [hval]; rw [hne.image_const |c|, csSup_singleton]

/-- Nonnegative scalar homogeneity of `shiftedGaussianNorm`:
`shiftedGaussianNorm q r (fun y ↦ c * f y) = c * shiftedGaussianNorm q r f` for `q > 0`,
`c ≥ 0`, and `r ≥ 0`. -/
theorem shiftedGaussianNorm_const_mul {n : ℕ} {q r c : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedGaussianNorm q r (fun y ↦ c * f y) = c * shiftedGaussianNorm q r f := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [shiftedGaussianNorm_const hq hr 0]
  · rw [shiftedGaussianNorm, shiftedGaussianNorm]
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
        (∫ y, |c * f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q) =
          c * (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q) := fun ξ ↦ by
      have hint_nn : 0 ≤ ∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ) :=
        integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (TauCeti.heatKernel_pos one_pos _).le
      have heq : (fun y ↦ |c * f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) =
          fun y ↦ c ^ q * (|f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) := by
        funext y
        rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg _), mul_assoc]
      rw [heq, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc_pos.le q) hint_nn,
        ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hq.ne', Real.rpow_one]
    simp_rw [hpt]
    set S : Set ℝ := (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) '' Metric.closedBall 0 r
    have himg : ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        c * (∫ y, |f y| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) ''
        Metric.closedBall 0 r) = (fun x ↦ c * x) '' S := by
      rw [← Set.image_comp]; rfl
    rw [himg]
    by_cases hbdd : BddAbove S
    · refine le_antisymm ?_ ?_
      · refine csSup_le ((Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self hr⟩) fun x hx ↦ ?_
        rw [le_div_iff₀' hc_pos]
        have hbdd' : BddAbove ((fun x ↦ c * x) '' S) := by
          rcases hbdd with ⟨M, hM⟩
          refine ⟨c * M, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          exact mul_le_mul_of_nonneg_left (hM hy) hc
        exact le_csSup hbdd' ⟨x, hx, rfl⟩
    · have hnb : ¬ BddAbove ((fun x ↦ c * x) '' S) := fun ⟨M, hM⟩ ↦ hbdd ⟨M / c, fun x hx ↦ by
        exact (le_div_iff₀' hc_pos).mpr (hM ⟨x, hx, rfl⟩)⟩
      rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnb, mul_zero]

private lemma heatKernel_one_comp_linearIsometryEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.heatKernel 1 (T y) = TauCeti.heatKernel 1 y := by
  simp [TauCeti.heatKernel_apply, T.norm_map]

/-- Orthogonal invariance of `shiftedGaussianNorm`: precomposing `f` with a linear isometry
equivalence `T` leaves `shiftedGaussianNorm q r f` unchanged. -/
theorem shiftedGaussianNorm_comp_linearIsometryEquiv {n : ℕ} (q r : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedGaussianNorm q r (fun y ↦ f (T y)) = shiftedGaussianNorm q r f := by
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hme : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have hint_eq : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (∫ y, |f (T y)| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q) =
      (∫ z, |f z| ^ q * TauCeti.heatKernel 1 (z - T ξ)) ^ (1 / q) := fun ξ ↦ by
    congr 1
    have hcongr : (fun y : EuclideanSpace ℝ (Fin n) ↦
          |f (T y)| ^ q * TauCeti.heatKernel 1 (y - ξ)) =
        fun y ↦ |f (T y)| ^ q * TauCeti.heatKernel 1 (T y - T ξ) := by
      funext y
      rw [← map_sub T y ξ, heatKernel_one_comp_linearIsometryEquiv T (y - ξ)]
    rw [hcongr]
    exact hmp.integral_comp hme (fun z ↦ |f z| ^ q * TauCeti.heatKernel 1 (z - T ξ))
  have himg : ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (∫ y, |f (T y)| ^ q * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / q)) ''
        Metric.closedBall 0 r) =
      ((fun η : EuclideanSpace ℝ (Fin n) ↦
        (∫ z, |f z| ^ q * TauCeti.heatKernel 1 (z - η)) ^ (1 / q)) ''
        Metric.closedBall 0 r) := by
    have hball :
        T '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r = Metric.closedBall 0 r := by
      rw [T.image_closedBall 0 r, map_zero]
    nth_rw 2 [← hball]
    rw [Set.image_image]
    exact Set.image_congr fun ξ _ ↦ hint_eq ξ
  rw [shiftedGaussianNorm, shiftedGaussianNorm, himg]

private theorem closedBall_zero_eq_image_smul_closedBall_one {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      (fun u : EuclideanSpace ℝ (Fin n) ↦ r • u) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext ξ; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_image]
  constructor
  · intro hξ
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact ⟨0, by simp, (norm_le_zero_iff.mp hξ).symm ▸ zero_smul ℝ 0⟩
    · refine ⟨r⁻¹ • ξ, ?_, smul_inv_smul₀ hr_pos.ne' ξ⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
  · rintro ⟨u, hu, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]; exact mul_le_of_le_one_right hr hu

/-- **Time-continuity of the shifted `L^2_ρ` norm along a varying radius `r(τ)`**:
if `q_fn` is jointly continuous on `ℝ^n × [s₀, s₁]` and uniformly bounded by `M` on `[s₀, s₁]`,
and `r_fn` is continuous and nonnegative on `[s₀, s₁]`, then
`τ ↦ shiftedGaussianNorm 2 (r_fn τ) (fun y ↦ q_fn y τ)` is continuous on `[s₀, s₁]`. -/
theorem continuousOn_shiftedGaussianNorm_two {n : ℕ} {s₀ s₁ M : ℝ}
    {q_fn : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {r_fn : ℝ → ℝ}
    (hq_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ q_fn p.1 p.2)
      (Set.univ ×ˢ Set.Icc s₀ s₁))
    (hq_bdd : ∀ τ ∈ Set.Icc s₀ s₁, ∀ y, |q_fn y τ| ≤ M)
    (hr_cont : ContinuousOn r_fn (Set.Icc s₀ s₁))
    (hr_nonneg : ∀ τ ∈ Set.Icc s₀ s₁, 0 ≤ r_fn τ) :
    ContinuousOn (fun τ ↦ shiftedGaussianNorm 2 (r_fn τ) (fun y ↦ q_fn y τ)) (Set.Icc s₀ s₁) := by
  set I : Set ℝ := Set.Icc s₀ s₁
  set B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  have hB₁_ne : B₁.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall 0 1
  let F : (ℝ × EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p z ↦ |q_fn (z + r_fn p.1 • p.2) p.1| ^ (2 : ℝ) * TauCeti.heatKernel 1 z
  have hF_meas : ∀ p ∈ I ×ˢ B₁, AEStronglyMeasurable (F p) volume := fun p hp ↦ by
    have hq_z : Continuous (fun z ↦ q_fn (z + r_fn p.1 • p.2) p.1) :=
      hq_cont.comp_continuous ((continuous_id.add continuous_const).prodMk continuous_const)
        fun _ ↦ ⟨trivial, hp.1⟩
    exact (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp hq_z.abs).mul
      (TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin n)) (k := ⊤)
        1).continuous).aestronglyMeasurable
  have hF_bdd : ∀ p ∈ I ×ˢ B₁, ∀ᵐ z ∂volume,
      ‖F p z‖ ≤ M ^ 2 * TauCeti.heatKernel 1 z := fun p hp ↦
    Filter.Eventually.of_forall fun z ↦ by
      have hsq : |q_fn (z + r_fn p.1 • p.2) p.1| ^ (2 : ℝ) ≤ M ^ 2 := by
        rw [Real.rpow_two]
        exact pow_le_pow_left₀ (abs_nonneg _) (hq_bdd p.1 hp.1 (z + r_fn p.1 • p.2)) 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (TauCeti.heatKernel_pos one_pos z).le)]
      exact mul_le_mul_of_nonneg_right hsq (TauCeti.heatKernel_pos one_pos z).le
  have hF_cont : ∀ᵐ z ∂volume, ContinuousOn (fun p ↦ F p z) (I ×ˢ B₁) :=
    Filter.Eventually.of_forall fun z ↦ by
      have hr_fst : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ r_fn p.1) (I ×ˢ B₁) :=
        hr_cont.comp continuousOn_fst fun _ hp ↦ hp.1
      have harg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (z + r_fn p.1 • p.2, p.1)) (I ×ˢ B₁) :=
        (continuousOn_const.add (hr_fst.smul continuousOn_snd)).prodMk continuousOn_fst
      exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp_continuousOn
        (hq_cont.comp harg fun _ hp ↦ ⟨trivial, hp.1⟩).abs).mul continuousOn_const
  let Φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ (∫ z, F p z) ^ (1 / 2 : ℝ)
  have hΦ_cont : ContinuousOn Φ (I ×ˢ B₁) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).comp_continuousOn
      (_root_.MeasureTheory.continuousOn_of_dominated hF_meas hF_bdd
        ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).const_mul
          (M ^ 2)) hF_cont)
  have hΦ_uc := (isCompact_Icc.prod hB₁_comp).uniformContinuousOn_of_continuous hΦ_cont
  have hrep : ∀ τ ∈ I, shiftedGaussianNorm 2 (r_fn τ) (fun y ↦ q_fn y τ) =
      sSup ((fun u ↦ Φ (τ, u)) '' B₁) := fun τ hτ ↦ by
    rw [shiftedGaussianNorm,
      closedBall_zero_eq_image_smul_closedBall_one (hr_nonneg τ hτ), ← Set.image_comp]
    refine congrArg sSup (Set.image_congr fun u _ ↦ ?_)
    simp only [Function.comp_apply, Φ, F]; congr 1
    simpa [sub_add_cancel] using integral_sub_right_eq_self
      (fun z ↦ |q_fn (z + r_fn τ • u) τ| ^ (2 : ℝ) * TauCeti.heatKernel 1 z) (r_fn τ • u)
  rw [Metric.continuousOn_iff]
  intro τ₁ hτ₁ ε hε
  rcases Metric.uniformContinuousOn_iff.mp hΦ_uc (ε / 2) (half_pos hε) with ⟨δ, hδ, huc⟩
  have hstep : ∀ a ∈ I, ∀ b ∈ I, dist a b < δ →
      sSup ((fun u ↦ Φ (a, u)) '' B₁) ≤ sSup ((fun u ↦ Φ (b, u)) '' B₁) + ε / 2 :=
    fun a ha b hb hab ↦ by
      have hbdd : BddAbove ((fun u ↦ Φ (b, u)) '' B₁) :=
        (hB₁_comp.image_of_continuousOn
          (hΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨hb, hu⟩)).bddAbove
      refine csSup_le (hB₁_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hdiff := Real.dist_eq (Φ (a, u)) (Φ (b, u)) ▸
        huc (a, u) ⟨ha, hu⟩ (b, u) ⟨hb, hu⟩ (by simpa [Prod.dist_eq] using hab)
      linarith [(abs_lt.mp hdiff).2, le_csSup hbdd ⟨u, hu, rfl⟩]
  refine ⟨δ, hδ, fun τ₂ hτ₂ hdist ↦ ?_⟩
  rw [hrep τ₁ hτ₁, hrep τ₂ hτ₂, Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hstep τ₁ hτ₁ τ₂ hτ₂ (dist_comm τ₁ τ₂ ▸ hdist)],
    by linarith [hstep τ₂ hτ₂ τ₁ hτ₁ hdist]⟩

/-- Interval integrability of the weakly singular parabolic Volterra integrand
`t ↦ exp (b - t) * g(t)^2 / (1 - exp (-(b - t)))^θ` on `[a, b]` for `0 < θ < 1` and continuous
bounded nonnegative `g`. -/
theorem intervalIntegrable_exp_mul_sq_div_one_sub_exp_rpow {a b M θ : ℝ} (hab : a ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_nn : ∀ t ∈ Set.Icc a b, 0 ≤ g t) (hg_le : ∀ t ∈ Set.Icc a b, g t ≤ M) :
    IntervalIntegrable (fun t ↦ Real.exp (b - t) * (g t) ^ 2 /
      (1 - Real.exp (-(b - t))) ^ θ) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  have hL : 0 < 1 + (b - a) := by linarith
  let C : ℝ := Real.exp (b - a) * M ^ 2 * (1 + (b - a)) ^ θ
  have hbase : IntervalIntegrable (fun t ↦ C * (b - t) ^ (-θ)) volume a b := by
    have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-θ)) volume 0 (b - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcomp := hpow.comp_sub_left b
    simpa only [sub_sub_cancel, sub_zero] using hcomp.symm.const_mul C
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (b - t) * (g t) ^ 2 /
      (1 - Real.exp (-(b - t))) ^ θ) (volume.restrict (Set.uIoc a b)) := by
    have hcont : ContinuousOn (fun t ↦ Real.exp (b - t) * (g t) ^ 2 /
        (1 - Real.exp (-(b - t))) ^ θ) (Set.Ico a b) := by
      refine ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn.mul
        ((hg_cont.mono Set.Ico_subset_Icc_self).pow 2)).div
        ((Real.continuous_rpow_const hθ0.le).comp_continuousOn
          (continuous_const.sub (Real.continuous_exp.comp
            (continuous_const.sub continuous_id).neg)).continuousOn)
        fun t ht ↦ ne_of_gt (Real.rpow_pos_of_pos (sub_pos.mpr
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sub_pos.mpr ht.2)))) _)
    have hmeas_Ioo : AEStronglyMeasurable (fun t ↦ Real.exp (b - t) * (g t) ^ 2 /
        (1 - Real.exp (-(b - t))) ^ θ) (volume.restrict (Set.Ioo a b)) :=
      (hcont.mono Set.Ioo_subset_Ico_self).aestronglyMeasurable measurableSet_Ioo
    rwa [Set.uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine hbase.mono_fun' hmeas ?_
  rw [Filter.EventuallyLE, _root_.MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_iff.mpr (show volume {t : ℝ | ¬ t ≠ b} = 0 by simp)] with t ht_ne ht_mem
  rw [Set.uIoc_of_le hab] at ht_mem
  have ht_lt : t < b := lt_of_le_of_ne ht_mem.2 ht_ne
  have ht_Icc : t ∈ Set.Icc a b := ⟨ht_mem.1.le, ht_mem.2⟩
  have hu_pos : 0 < b - t := sub_pos.mpr ht_lt
  have h1m : (b - t) / (1 + (b - a)) ≤ 1 - Real.exp (-(b - t)) := by
    have hexp : 1 + (b - t) ≤ Real.exp (b - t) := by linarith [Real.add_one_le_exp (b - t)]
    have hinv : Real.exp (-(b - t)) ≤ 1 / (1 + (b - t)) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) hexp
    have hsub : (b - t) / (1 + (b - t)) ≤ 1 - Real.exp (-(b - t)) := by
      have : 1 - 1 / (1 + (b - t)) = (b - t) / (1 + (b - t)) := by field_simp; ring
      linarith
    exact (div_le_div_of_nonneg_left hu_pos.le (by linarith) (by linarith [ht_mem.1])).trans hsub
  have hden_pos : 0 < (1 - Real.exp (-(b - t))) ^ θ :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le (div_pos hu_pos hL) h1m) _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    hden_pos.le), div_le_iff₀ hden_pos]
  have hpow_le : ((b - t) / (1 + (b - a))) ^ θ ≤ (1 - Real.exp (-(b - t))) ^ θ :=
    Real.rpow_le_rpow (div_nonneg hu_pos.le hL.le) h1m hθ0.le
  have hnum : Real.exp (b - t) * (g t) ^ 2 ≤ Real.exp (b - a) * M ^ 2 :=
    mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht_mem.1]))
      (pow_le_pow_left₀ (hg_nn t ht_Icc) (hg_le t ht_Icc) 2) (sq_nonneg _) (Real.exp_pos _).le
  have hcancel : (1 + (b - a)) ^ θ * (b - t) ^ (-θ) * ((b - t) / (1 + (b - a))) ^ θ = 1 := by
    rw [Real.div_rpow hu_pos.le hL.le]
    have h1 : (b - t) ^ (-θ) * (b - t) ^ θ = 1 := by
      rw [← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : (1 + (b - a)) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    calc (1 + (b - a)) ^ θ * (b - t) ^ (-θ) * ((b - t) ^ θ / (1 + (b - a)) ^ θ)
        = ((1 + (b - a)) ^ θ / (1 + (b - a)) ^ θ) * ((b - t) ^ (-θ) * (b - t) ^ θ) := by ring
      _ = 1 := by rw [div_self h2, h1, mul_one]
  calc Real.exp (b - t) * (g t) ^ 2
      ≤ Real.exp (b - a) * M ^ 2 := hnum
    _ = C * (b - t) ^ (-θ) * ((b - t) / (1 + (b - a))) ^ θ := by
          dsimp only [C]; rw [mul_assoc, mul_assoc, ← mul_assoc ((1 + (b - a)) ^ θ),
            hcancel, mul_one]
    _ ≤ C * (b - t) ^ (-θ) * (1 - Real.exp (-(b - t))) ^ θ :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)

end PaperLib.MeasureTheory
