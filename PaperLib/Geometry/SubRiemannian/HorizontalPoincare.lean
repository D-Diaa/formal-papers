module

public import PaperLib.Geometry.SubRiemannian.HorizontalPerimeter

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Instances.ENNReal

/-!
# Weak Horizontal Poincaré and Unit-Ball Weak-Sobolev Inequalities in `ℍ¹`

Self-contained, pure-proofs under standard Lean axioms of the weak `(1, 1)`-Poincaré inequality on
Carnot–Carathéodory
balls and the weak-`L^{4/3}` Poincaré–Sobolev inequality on `ccBall 0 1` in `(ℝ × ℝ × ℝ, ccDist)`:

1. **Six-segment horizontal factorization and weak `(1, 1)`-Poincaré inequality**:
   every `w = (a, b, c)` factors into six pure `X`/`Y`-flow segments of length `≤ 3 * ccDist 0 w`
   within `ccClosedBall 0 (18 * ccDist 0 w)`. Applying the fundamental theorem of calculus and
   right-translation invariance of Lebesgue measure yields `weakPoincare_ccBall`:
   `∫⁻ x in ccBall p r, |u x - ⨍_{ccBall p r} u| ≤ 576 * r * ∫⁻ z in ccBall p (37 * r), |∇_ℍ u|`.
2. **Geodesic Whitney–Boman chain and weak-`L^{4/3}` bound on `ccBall 0 1`**:
   a Vitali Whitney cover of `ccBall 0 1`, unit-speed Carnot–Carathéodory geodesics from `0`, and
   dyadic shrinking balls yield `exists_weakSobolev_unitBall`:
   `∫⁻ x in S, |u x - ⨍_{ccBall 0 1} u| ≤ C * |S|^{1/4} * ∫⁻ z in ccBall 0 1, |∇_ℍ u|`.

## Main declarations

- `Heisenberg.isOpen_ccBall`, `Heisenberg.isCompact_ccClosedBall`, `Heisenberg.volume_ccBall_pos`,
  `Heisenberg.volume_ccBall_ne_top`, `Heisenberg.volume_image_symmLeftMul`.
- `Heisenberg.weakPoincare_ccBall`: weak `(1, 1)`-Poincaré inequality on `ccBall p r` (`r > 0`).
- `Heisenberg.exists_weakSobolev_unitBall`: weak-`L^{4/3}` Poincaré–Sobolev bound on `ccBall 0 1`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace Heisenberg

/-! ### 1. Six-Segment Horizontal Factorization and Weak `(1, 1)`-Poincaré Inequality -/

section WeakPoincare

private lemma ofReal_abs_sub_le_add (a b c : ℝ) :
    ENNReal.ofReal |a - c| ≤ ENNReal.ofReal |a - b| + ENNReal.ofReal |b - c| :=
  (ENNReal.ofReal_le_ofReal (abs_sub_le a b c)).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))

private lemma ennreal_ofReal_pow4_rpow34 {x : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal (x ^ 4)) ^ ((3 : ℝ) / 4) = ENNReal.ofReal (x ^ 3) := by
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos hx 4)]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

private lemma ennreal_tsum_nat_split (f : ℕ → ℝ≥0∞) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, f i) + ∑' j : ℕ, f (j + k) = ∑' n : ℕ, f n
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_assoc]
    have h0 : f k + ∑' j : ℕ, f (j + (k + 1)) = ∑' j : ℕ, f (j + k) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using
        (tsum_eq_zero_add' (f := fun j : ℕ ↦ f (j + k)) CompleteLattice.summable).symm
    rw [h0]; exact ennreal_tsum_nat_split f k

/-- Every open Carnot–Carathéodory ball `ccBall p r` is open in `ℝ × ℝ × ℝ`. -/
lemma isOpen_ccBall (p : ℝ × ℝ × ℝ) (r : ℝ) : IsOpen (ccBall p r) := by
  have heq : ccBall p r = WithCCMetric.homeomorphProd.symm ⁻¹' Metric.ball (toCC p) r := by
    ext q; simp [Metric.mem_ball, ccDist_comm]
  rw [heq]; exact Metric.isOpen_ball.preimage WithCCMetric.homeomorphProd.symm.continuous

/-- Every closed Carnot–Carathéodory ball `ccClosedBall p r` is compact in `ℝ × ℝ × ℝ`. -/
lemma isCompact_ccClosedBall (p : ℝ × ℝ × ℝ) (r : ℝ) : IsCompact (ccClosedBall p r) := by
  have heq : ccClosedBall p r = WithCCMetric.homeomorphProd '' Metric.closedBall (toCC p) r := by
    ext q; simp only [mem_ccClosedBall, mem_image, Metric.mem_closedBall,
      WithCCMetric.homeomorphProd_apply]
    exact ⟨fun h ↦ ⟨toCC q, by simpa [ccDist_comm] using h, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; simpa [dist_withCCMetric_def, ccDist_comm] using hx⟩
  rw [heq]; exact (isCompact_closedBall (toCC p) r).image WithCCMetric.homeomorphProd.continuous

/-- Every open Carnot–Carathéodory ball of positive radius has strictly positive Lebesgue
measure. -/
lemma volume_ccBall_pos (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    0 < volume (ccBall p r) := by
  rw [volume_ccBall p hr.le]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr 4)).ne' volume_ccBall_unit_pos.ne'

/-- Every open Carnot–Carathéodory ball has finite Lebesgue measure. -/
lemma volume_ccBall_ne_top (p : ℝ × ℝ × ℝ) (r : ℝ) : volume (ccBall p r) ≠ ⊤ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [volume_ccBall p hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ccBall_unit_ne_top
  · have hemp : ccBall p r = ∅ := by
      ext q; simp only [mem_ccBall, mem_empty_iff_false, iff_false, not_lt]
      exact hr.le.trans (ccDist_nonneg p q)
    simp [hemp]

private def symmLeftMulMeasEquiv (p : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun := symmLeftMul p
  invFun := symmLeftMul (symmInv p)
  left_inv := symmLeftMul_inv_cancel p
  right_inv := symmLeftMul_cancel_inv p
  measurable_toFun := (contDiff_symmLeftMul (n := 0) p).continuous.measurable
  measurable_invFun := (contDiff_symmLeftMul (n := 0) (symmInv p)).continuous.measurable

/-- Left Heisenberg translation preserves the Lebesgue measure of measurable sets. -/
lemma volume_image_symmLeftMul (p : ℝ × ℝ × ℝ) {S : Set (ℝ × ℝ × ℝ)}
    (hS : MeasurableSet S) : volume (symmLeftMul p '' S) = volume S := by
  have heq : symmLeftMul p '' S = symmLeftMul (symmInv p) ⁻¹' S := by
    ext q; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [symmLeftMul_inv_cancel] using hx,
      fun hq ↦ ⟨symmLeftMul (symmInv p) q, hq, symmLeftMul_cancel_inv p q⟩⟩
  rw [heq]
  exact (measurePreserving_symmLeftMul (symmInv p)).measure_preimage hS.nullMeasurableSet

private lemma measurable_symmMul :
    Measurable (fun ab : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul ab.1 ab.2) := by
  have h : (fun ab : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ symmMul ab.1 ab.2) =
      fun ab ↦ (ab.1.1 + ab.2.1, ab.1.2.1 + ab.2.2.1,
        ab.1.2.2 + ab.2.2.2 + (ab.1.1 * ab.2.2.1 - ab.2.1 * ab.1.2.1) / 2) :=
    funext fun ab ↦ symmMul_def ab.1 ab.2
  rw [h]; fun_prop

private lemma continuous_vecX : Continuous vecX := by
  change Continuous fun p : ℝ × ℝ × ℝ ↦ (1, 0, -p.2.1 / 2); fun_prop

private lemma continuous_vecY : Continuous vecY := by
  change Continuous fun p : ℝ × ℝ × ℝ ↦ (0, 1, p.1 / 2); fun_prop

private lemma continuous_horizNorm_horizGrad {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun p ↦ horizNorm (horizGrad u p)) :=
  continuous_horizNorm.comp
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_vecX).prodMk
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_vecY))

private lemma ofReal_abs_sub_horizFlow_le {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (isX : Bool) (q : ℝ × ℝ × ℝ) (d : ℝ) :
    ENNReal.ofReal |u (symmMul q (if isX then (d, 0, 0) else (0, d, 0))) - u q| ≤
      ENNReal.ofReal |d| * ∫⁻ τ in Icc (0 : ℝ) 1, ENNReal.ofReal
        (horizNorm (horizGrad u (symmMul q (if isX then (τ * d, 0, 0) else (0, τ * d, 0)))))
        ∂volume := by
  let flow : ℝ → ℝ × ℝ × ℝ := fun t ↦ symmMul q (if isX then (t, 0, 0) else (0, t, 0))
  have hflow_add : ∀ s t, symmMul (flow s) (if isX then (t, 0, 0) else (0, t, 0)) =
      flow (s + t) := fun s t ↦ by cases isX <;> (ext <;> simp [flow, symmMul_def] <;> ring)
  have hflow_cont : Continuous (fun τ : ℝ ↦ flow (τ * d)) := by
    cases isX
    · exact (show Continuous fun t : ℝ ↦ symmMul q (0, t, 0) by
        rw [show (fun t : ℝ ↦ symmMul q (0, t, 0)) =
            fun t ↦ (q.1, q.2.1 + t, q.2.2 + q.1 * t / 2) from
          funext fun t ↦ by ext <;> simp [symmMul_def]]
        fun_prop).comp (continuous_id.mul continuous_const)
    · exact (show Continuous fun t : ℝ ↦ symmMul q (t, 0, 0) by
        rw [show (fun t : ℝ ↦ symmMul q (t, 0, 0)) =
            fun t ↦ (q.1 + t, q.2.1, q.2.2 - q.2.1 * t / 2) from
          funext fun t ↦ by ext <;> simp [symmMul_def]; ring]
        fun_prop).comp (continuous_id.mul continuous_const)
  let D : ℝ × ℝ × ℝ → ℝ := fun p ↦ if isX then derivX u p else derivY u p
  have hD_cont : Continuous D := by
    cases isX
    · exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_vecY
    · exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_vecX
  have hD_le : ∀ p, |D p| ≤ horizNorm (horizGrad u p) := fun p ↦ by
    cases isX <;> simp only [D, Bool.false_eq_true, ↓reduceIte, horizNorm_def, horizGrad_def,
      ← Real.sqrt_sq_eq_abs]
    · exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hderiv : ∀ τ, HasDerivAt (fun s ↦ u (flow (s * d))) (d * D (flow (τ * d))) τ := fun τ ↦ by
    have h1 : HasDerivAt (fun t ↦ u (symmMul (flow (τ * d))
        (if isX then (t, 0, 0) else (0, t, 0)))) (D (flow (τ * d))) ((τ - τ) * d) := by
      rw [sub_self, zero_mul]
      cases isX
      · exact hasDerivAt_comp_symmMul_y _ (hu.differentiable one_ne_zero _)
      · exact hasDerivAt_comp_symmMul_x _ (hu.differentiable one_ne_zero _)
    have hcomp := h1.comp τ (by simpa using ((hasDerivAt_id τ).sub_const τ).mul_const d)
    have heq : ((fun t ↦ u (symmMul (flow (τ * d))
        (if isX then (t, 0, 0) else (0, t, 0)))) ∘ fun s ↦ (s - τ) * d) =
        fun s ↦ u (flow (s * d)) := funext fun s ↦ by
      simp only [Function.comp_apply, hflow_add]; congr 2; ring
    rw [heq, mul_comm] at hcomp; exact hcomp
  have hg' : Continuous (fun τ ↦ d * D (flow (τ * d))) :=
    continuous_const.mul (hD_cont.comp hflow_cont)
  have hb : Continuous (fun τ ↦ |d| * horizNorm (horizGrad u (flow (τ * d)))) :=
    continuous_const.mul ((continuous_horizNorm_horizGrad hu).comp hflow_cont)
  have hftc : ∫ τ in (0 : ℝ)..1, d * D (flow (τ * d)) = u (flow (1 * d)) - u (flow (0 * d)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ) (hg'.intervalIntegrable 0 1)
  have habs : |u (flow (1 * d)) - u (flow (0 * d))| ≤
      ∫ τ in Icc (0 : ℝ) 1, |d| * horizNorm (horizGrad u (flow (τ * d))) ∂volume := by
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hg'.abs.integrableOn_Ioc
      hb.integrableOn_Ioc measurableSet_Ioc fun τ _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD_le _) (abs_nonneg d)
  have hbound : ENNReal.ofReal |u (flow (1 * d)) - u (flow (0 * d))| ≤
      ∫⁻ τ in Icc (0 : ℝ) 1,
        ENNReal.ofReal (|d| * horizNorm (horizGrad u (flow (τ * d)))) ∂volume :=
    (ENNReal.ofReal_le_ofReal habs).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hb.integrableOn_Icc
        (ae_of_all _ fun _ ↦ mul_nonneg (abs_nonneg _) (horizNorm_nonneg _)))
  have h0 : flow (0 * d) = q := by
    cases isX <;> simp only [flow, zero_mul, Bool.false_eq_true, ↓reduceIte] <;>
      exact symmMul_zero q
  have h1 : flow (1 * d) = symmMul q (if isX then (d, 0, 0) else (0, d, 0)) := by simp [flow]
  rw [h0, h1] at hbound; refine hbound.trans_eq ?_
  simp_rw [ENNReal.ofReal_mul (abs_nonneg d)]
  exact lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
    ((continuous_horizNorm_horizGrad hu).comp hflow_cont).measurable)

private def horizFactorS (w : ℝ × ℝ × ℝ) : ℝ := √|w.2.2 - w.1 * w.2.1 / 2|

private def horizFactorSign (w : ℝ × ℝ × ℝ) : ℝ :=
  if 0 ≤ w.2.2 - w.1 * w.2.1 / 2 then 1 else -1

private lemma horizFactorSign_abs (w : ℝ × ℝ × ℝ) : |horizFactorSign w| = 1 := by
  unfold horizFactorSign; split_ifs <;> norm_num

private lemma horizFactorSign_mul_sq (w : ℝ × ℝ × ℝ) :
    horizFactorSign w * (horizFactorS w) ^ 2 = w.2.2 - w.1 * w.2.1 / 2 := by
  rw [horizFactorS, Real.sq_sqrt (abs_nonneg _)]
  unfold horizFactorSign; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]; ring

private lemma horizFactor_bounds (w : ℝ × ℝ × ℝ) :
    |w.1| ≤ 3 * ccDist 0 w ∧ |w.2.1| ≤ 3 * ccDist 0 w ∧ horizFactorS w ≤ 3 * ccDist 0 w := by
  have hbox : boxNorm w ≤ 3 * ccDist 0 w := by
    have hk := koranyiNormSymm_div_three_le_ccDist 0 w
    simp only [symmInv_zero, zero_symmMul] at hk
    linarith [boxNorm_le_koranyiNormSymm w]
  have hxy : √(w.1 ^ 2 + w.2.1 ^ 2) ≤ boxNorm w := by rw [boxNorm_def]; exact le_max_left _ _
  have hz : 2 * √|w.2.2| ≤ boxNorm w := by rw [boxNorm_def]; exact le_max_right _ _
  have ha : |w.1| ≤ boxNorm w := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans hxy
  have hb : |w.2.1| ≤ boxNorm w := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans hxy
  have hs : horizFactorS w ≤ boxNorm w := by
    rw [horizFactorS, Real.sqrt_le_left (boxNorm_nonneg w)]
    have h1 : |w.2.2| ≤ (boxNorm w) ^ 2 / 4 := by
      have hsq : (2 * √|w.2.2|) ^ 2 ≤ (boxNorm w) ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)] at hsq; linarith
    have h2 : |w.1 * w.2.1 / 2| ≤ (boxNorm w) ^ 2 / 2 := by
      rw [abs_div, abs_two, abs_mul]
      have := mul_le_mul ha hb (abs_nonneg _) (boxNorm_nonneg w); nlinarith
    have := abs_sub w.2.2 (w.1 * w.2.1 / 2); nlinarith [sq_nonneg (boxNorm w)]
  exact ⟨ha.trans hbox, hb.trans hbox, hs.trans hbox⟩

private def segStart (k : Fin 6) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := w.1; let b := w.2.1; let s := horizFactorS w; let σ := horizFactorSign w
  match k with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (a, 0, 0)
  | ⟨2, _⟩ => (a, b, a * b / 2)
  | ⟨3, _⟩ => (a + s, b, a * b / 2 - b * s / 2)
  | ⟨4, _⟩ => (a + s, b + σ * s, a * b / 2 - b * s / 2 + (a + s) * (σ * s) / 2)
  | ⟨5, _⟩ => (a, b + σ * s, a * b / 2 + a * (σ * s) / 2 + σ * s ^ 2)

private def segStep (k : Fin 6) (w : ℝ × ℝ × ℝ) : ℝ :=
  match k with
  | ⟨0, _⟩ => w.1
  | ⟨1, _⟩ => w.2.1
  | ⟨2, _⟩ => horizFactorS w
  | ⟨3, _⟩ => horizFactorSign w * horizFactorS w
  | ⟨4, _⟩ => -horizFactorS w
  | ⟨5, _⟩ => -(horizFactorSign w * horizFactorS w)

private def segPoint (k : Fin 6) (w : ℝ × ℝ × ℝ) (τ : ℝ) : ℝ × ℝ × ℝ :=
  symmMul (segStart k w)
    (if k.val % 2 = 0 then (τ * segStep k w, 0, 0) else (0, τ * segStep k w, 0))

private lemma segStep_abs_le (k : Fin 6) (w : ℝ × ℝ × ℝ) : |segStep k w| ≤ 3 * ccDist 0 w := by
  obtain ⟨ha, hb, hs⟩ := horizFactor_bounds w
  have hs0 : 0 ≤ horizFactorS w := Real.sqrt_nonneg _
  fin_cases k <;>
    simp only [segStep, abs_neg, abs_mul, horizFactorSign_abs, one_mul, abs_of_nonneg hs0] <;>
    assumption

private lemma segPoint_one (k : Fin 6) (w : ℝ × ℝ × ℝ) :
    segPoint k w 1 = if hk : k.val + 1 < 6 then segStart ⟨k.val + 1, hk⟩ w else w := by
  fin_cases k <;> (dsimp [segPoint, segStart, segStep]; rw [symmMul_def]; ext <;> dsimp)
  all_goals first | ring1 | linarith [horizFactorSign_mul_sq w]

private lemma ccDist_segPoint_le (k : Fin 6) (w : ℝ × ℝ × ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ccDist 0 (segPoint k w τ) ≤ 18 * ccDist 0 w := by
  have hstep : ∀ i : Fin 6, ∀ t ∈ Icc (0 : ℝ) 1,
      ccDist (segStart i w) (segPoint i w t) ≤ 3 * ccDist 0 w := fun i t ht ↦ by
    have hmul : |t * segStep i w| ≤ 3 * ccDist 0 w := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (segStep_abs_le i w) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    unfold segPoint; split_ifs
    · exact (ccDist_symmMul_x_le _ _).trans hmul
    · exact (ccDist_symmMul_y_le _ _).trans hmul
  have hstart : ∀ n : ℕ, ∀ hn : n < 6, ccDist 0 (segStart ⟨n, hn⟩ w) ≤ n * (3 * ccDist 0 w) := by
    intro n; induction n with
    | zero => intro _; simp [segStart]
    | succ m ih =>
      intro hm; have hm' : m < 6 := Nat.lt_of_succ_lt hm
      have h1 := hstep ⟨m, hm'⟩ 1 ⟨zero_le_one, le_rfl⟩
      rw [segPoint_one] at h1; simp only [hm, ↓reduceDIte] at h1
      calc ccDist 0 (segStart ⟨m + 1, hm⟩ w)
          ≤ ccDist 0 (segStart ⟨m, hm'⟩ w) +
              ccDist (segStart ⟨m, hm'⟩ w) (segStart ⟨m + 1, hm⟩ w) := ccDist_triangle _ _ _
        _ ≤ m * (3 * ccDist 0 w) + 3 * ccDist 0 w := add_le_add (ih hm') h1
        _ = (m + 1 : ℕ) * (3 * ccDist 0 w) := by push_cast; ring
  have hk : (k.val : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hdist : 0 ≤ ccDist 0 w := ccDist_nonneg 0 w
  calc ccDist 0 (segPoint k w τ)
      ≤ ccDist 0 (segStart k w) + ccDist (segStart k w) (segPoint k w τ) := ccDist_triangle _ _ _
    _ ≤ (k.val : ℝ) * (3 * ccDist 0 w) + 3 * ccDist 0 w :=
        add_le_add (hstart k.val k.isLt) (hstep k τ hτ)
    _ ≤ 18 * ccDist 0 w := by nlinarith

private lemma measurable_segPoint (k : Fin 6) :
    Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ segPoint k p.1 p.2) := by
  have hS : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ horizFactorS p.1) := by
    unfold horizFactorS; fun_prop
  have hσ : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ horizFactorSign p.1) :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const
  have hStart : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ segStart k p.1) := by
    fin_cases k <;> simp only [segStart] <;> fun_prop
  have hStep : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ ↦ segStep k p.1) := by
    fin_cases k <;> simp only [segStep] <;> fun_prop
  unfold segPoint; split_ifs
  · exact measurable_symmMul.comp (hStart.prodMk
      ((measurable_snd.mul hStep).prodMk (measurable_const.prodMk measurable_const)))
  · exact measurable_symmMul.comp (hStart.prodMk
      (measurable_const.prodMk ((measurable_snd.mul hStep).prodMk measurable_const)))

private def segLIntegral (u : ℝ × ℝ × ℝ → ℝ) (k : Fin 6) (x w : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Icc (0 : ℝ) 1,
    ENNReal.ofReal (horizNorm (horizGrad u (symmMul x (segPoint k w τ)))) ∂volume

private lemma measurable_segLIntegral {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (k : Fin 6) :
    Measurable (fun xw : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ segLIntegral u k xw.1 xw.2) :=
  ((ENNReal.continuous_ofReal.measurable.comp (continuous_horizNorm_horizGrad hu).measurable).comp
    (measurable_symmMul.comp (measurable_fst.fst.prodMk
      ((measurable_segPoint k).comp
        (measurable_fst.snd.prodMk measurable_snd))))).lintegral_prod_right'

private lemma measurable_segLIntegral_right {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) (k : Fin 6)
    (x : ℝ × ℝ × ℝ) : Measurable (fun w ↦ segLIntegral u k x w) :=
  ((ENNReal.continuous_ofReal.measurable.comp (continuous_horizNorm_horizGrad hu).measurable).comp
    (measurable_symmMul.comp
      (measurable_const.prodMk (measurable_segPoint k)))).lintegral_prod_right'

private lemma ofReal_abs_sub_symmMul_le_sum_seg {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (x w : ℝ × ℝ × ℝ) :
    ENNReal.ofReal |u (symmMul x w) - u x| ≤
      ∑ k : Fin 6, ENNReal.ofReal |segStep k w| * segLIntegral u k x w := by
  have hseg : ∀ k : Fin 6,
      ENNReal.ofReal |u (symmMul x (segPoint k w 1)) - u (symmMul x (segStart k w))| ≤
        ENNReal.ofReal |segStep k w| * segLIntegral u k x w := fun k ↦ by
    simpa only [segLIntegral, segPoint, symmMul_assoc, one_mul, decide_eq_true_eq] using
      ofReal_abs_sub_horizFlow_le hu (decide (k.val % 2 = 0))
        (symmMul x (segStart k w)) (segStep k w)
  have hsum : ∑ k : Fin 6, (u (symmMul x (segPoint k w 1)) - u (symmMul x (segStart k w))) =
      u (symmMul x w) - u x := by
    simp only [Fin.sum_univ_six, segPoint_one]; simp [segStart, symmMul_zero]
  calc ENNReal.ofReal |u (symmMul x w) - u x|
      ≤ ENNReal.ofReal (∑ k : Fin 6,
          |u (symmMul x (segPoint k w 1)) - u (symmMul x (segStart k w))|) :=
        ENNReal.ofReal_le_ofReal (by rw [← hsum]; exact Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k : Fin 6, ENNReal.ofReal
          |u (symmMul x (segPoint k w 1)) - u (symmMul x (segStart k w))| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hseg k

private lemma lintegral_segPoint_le {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (p : ℝ × ℝ × ℝ) (r : ℝ) (k : Fin 6) :
    ∫⁻ x in ccBall p r, ∫⁻ w in ccBall 0 (2 * r), segLIntegral u k x w ∂volume ∂volume ≤
      volume (ccBall 0 (2 * r)) *
        ∫⁻ z in ccBall p (37 * r), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
  let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (horizNorm (horizGrad u z))
  have hF_meas : Measurable F :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_horizNorm_horizGrad hu).measurable
  rw [lintegral_lintegral_swap (measurable_segLIntegral hu k).aemeasurable]
  have hbound_w : ∀ w ∈ ccBall 0 (2 * r),
      ∫⁻ x in ccBall p r, segLIntegral u k x w ∂volume ≤
        ∫⁻ z in ccBall p (37 * r), F z ∂volume := fun w hw ↦ by
    have hmeas_xτ : Measurable (fun xτ : (ℝ × ℝ × ℝ) × ℝ ↦ F (symmMul xτ.1 (segPoint k w xτ.2))) :=
      hF_meas.comp (measurable_symmMul.comp (measurable_fst.prodMk
        ((measurable_segPoint k).comp (measurable_const.prodMk measurable_snd))))
    rw [show (∫⁻ x in ccBall p r, segLIntegral u k x w ∂volume) =
        ∫⁻ x in ccBall p r, ∫⁻ τ in Icc (0 : ℝ) 1, F (symmMul x (segPoint k w τ)) ∂volume ∂volume
        from rfl, lintegral_lintegral_swap hmeas_xτ.aemeasurable]
    have hbound_τ : ∀ τ ∈ Icc (0 : ℝ) 1,
        ∫⁻ x in ccBall p r, F (symmMul x (segPoint k w τ)) ∂volume ≤
          ∫⁻ z in ccBall p (37 * r), F z ∂volume := fun τ hτ ↦ by
      let q := segPoint k w τ
      let eR : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
        { toFun := symmRightMul q, invFun := symmRightMul (symmInv q)
          left_inv x := by simp [symmRightMul_def, symmMul_assoc]
          right_inv x := by simp [symmRightMul_def, symmMul_assoc]
          measurable_toFun := measurable_symmMul.comp (measurable_id.prodMk measurable_const)
          measurable_invFun := measurable_symmMul.comp (measurable_id.prodMk measurable_const) }
      have hsub : eR '' ccBall p r ⊆ ccBall p (37 * r) := by
        rintro _ ⟨x, hx, rfl⟩
        have hshift : ccDist x (symmMul x q) = ccDist 0 q := by
          simpa [symmMul_zero] using ccDist_symmMul_left x 0 q
        change ccDist p (symmMul x q) < 37 * r
        linarith [ccDist_triangle p x (symmMul x q), hshift, ccDist_segPoint_le k w hτ,
          mem_ccBall.mp hx, mem_ccBall.mp hw]
      calc ∫⁻ x in ccBall p r, F (eR x) ∂volume
          = ∫⁻ z in eR '' ccBall p r, F z ∂volume := by
            rw [← (measurePreserving_symmRightMul q).setLIntegral_comp_preimage_emb
              eR.measurableEmbedding F (eR '' ccBall p r),
              show symmRightMul q = ⇑eR from rfl, eR.preimage_image]
        _ ≤ _ := lintegral_mono_set hsub
    calc _ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ∫⁻ z in ccBall p (37 * r), F z ∂volume ∂volume :=
          setLIntegral_mono' measurableSet_Icc hbound_τ
      _ = _ := by simp [Real.volume_Icc]
  calc _ ≤ ∫⁻ _ in ccBall 0 (2 * r), ∫⁻ z in ccBall p (37 * r), F z ∂volume ∂volume :=
        setLIntegral_mono' (isOpen_ccBall 0 (2 * r)).measurableSet hbound_w
    _ = _ := by rw [setLIntegral_const, mul_comm]

private lemma ofReal_abs_setAverage_sub_const_le {u : ℝ × ℝ × ℝ → ℝ} (hu : Continuous u)
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ENNReal.ofReal |(⨍ y in ccBall p r, u y ∂volume) - c| ≤
      (volume (ccBall p r))⁻¹ * ∫⁻ y in ccBall p r, ENNReal.ofReal |u y - c| ∂volume := by
  have hpos : 0 < volume (ccBall p r) := volume_ccBall_pos p hr
  have htop : volume (ccBall p r) ≠ ⊤ := volume_ccBall_ne_top p r
  have hint : IntegrableOn u (ccBall p r) volume :=
    (hu.continuousOn.integrableOn_compact (isCompact_ccClosedBall p r)).mono_set
      fun _ h ↦ le_of_lt (mem_ccBall.mp h)
  have hint_abs : IntegrableOn (fun y ↦ |u y - c|) (ccBall p r) volume :=
    (hint.sub (integrableOn_const htop)).abs
  have hvr_pos : 0 < volume.real (ccBall p r) := ENNReal.toReal_pos hpos.ne' htop
  have hdiff : (⨍ y in ccBall p r, u y ∂volume) - c =
      (volume.real (ccBall p r))⁻¹ * ∫ y in ccBall p r, (u y - c) ∂volume := by
    rw [setAverage_eq, smul_eq_mul, integral_sub hint (integrableOn_const htop),
      setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hvr_pos.ne', one_mul]
  have habs : |(⨍ y in ccBall p r, u y ∂volume) - c| ≤
      (volume.real (ccBall p r))⁻¹ * ∫ y in ccBall p r, |u y - c| ∂volume := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hvr_pos)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.mpr hvr_pos).le
  calc ENNReal.ofReal |(⨍ y in ccBall p r, u y ∂volume) - c|
      ≤ ENNReal.ofReal ((volume.real (ccBall p r))⁻¹ * ∫ y in ccBall p r, |u y - c| ∂volume) :=
        ENNReal.ofReal_le_ofReal habs
    _ = _ := by
        rw [ENNReal.ofReal_mul (inv_pos.mpr hvr_pos).le, ENNReal.ofReal_inv_of_pos hvr_pos,
          Measure.real_def, ENNReal.ofReal_toReal htop,
          ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]

private lemma lintegral_sum_const_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (c : ℝ≥0∞) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, c * f i a ∂μ = ∑ i ∈ s, c * ∫⁻ a, f i a ∂μ := by
  rw [lintegral_finsetSum s fun i hi ↦ (hf i hi).const_mul c]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_const_mul c (hf i hi)

/-- **Weak `(1, 1)`-Poincaré inequality on Carnot–Carathéodory balls** for globally `C¹` functions
on `ℝ × ℝ × ℝ`:
`∫⁻_{B(p, r)} |u - ⨍_{B(p, r)} u| ≤ 576 * r * ∫⁻_{B(p, 37 r)} |∇_ℍ u|`. -/
theorem weakPoincare_ccBall {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in ccBall p r, ENNReal.ofReal |u x - ⨍ y in ccBall p r, u y ∂volume| ∂volume ≤
      ENNReal.ofReal (576 * r) *
        ∫⁻ z in ccBall p (37 * r), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
  have hB_pos : 0 < volume (ccBall p r) := volume_ccBall_pos p hr
  have hB_top : volume (ccBall p r) ≠ ⊤ := volume_ccBall_ne_top p r
  have hstep1 : ∫⁻ x in ccBall p r, ENNReal.ofReal |u x - ⨍ y in ccBall p r, u y ∂volume| ∂volume ≤
      (volume (ccBall p r))⁻¹ *
        ∫⁻ x in ccBall p r, ∫⁻ y in ccBall p r, ENNReal.ofReal |u y - u x| ∂volume ∂volume :=
    (lintegral_mono fun x ↦ by
      rw [abs_sub_comm]; exact ofReal_abs_setAverage_sub_const_le hu.continuous p hr (u x)).trans_eq
      (lintegral_const_mul _ (Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.comp
        ((hu.continuous.comp continuous_snd).sub
          (hu.continuous.comp continuous_fst)).abs).measurable))
  have hchange_y : ∀ x ∈ ccBall p r,
      ∫⁻ y in ccBall p r, ENNReal.ofReal |u y - u x| ∂volume ≤
        ∫⁻ w in ccBall 0 (2 * r), ENNReal.ofReal |u (symmMul x w) - u x| ∂volume := fun x hx ↦ by
    let eL := symmLeftMulMeasEquiv (symmInv x)
    have hsub : eL '' ccBall p r ⊆ ccBall 0 (2 * r) := by
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ccDist 0 (symmMul (symmInv x) y) = ccDist x y := by
        simpa [symmInv_mul_self] using ccDist_symmMul_left (symmInv x) x y
      change ccDist 0 (symmMul (symmInv x) y) < 2 * r; rw [h1]
      have hx' : ccDist x p < r := by rw [ccDist_comm]; exact mem_ccBall.mp hx
      linarith [ccDist_triangle x p y, mem_ccBall.mp hy]
    calc _ = ∫⁻ y in ccBall p r, ENNReal.ofReal |u (symmMul x (eL y)) - u x| ∂volume := by
          congr 1; ext y; simp [eL, symmLeftMulMeasEquiv, symmLeftMul_def, ← symmMul_assoc]
      _ = ∫⁻ w in eL '' ccBall p r, ENNReal.ofReal |u (symmMul x w) - u x| ∂volume := by
          rw [← (measurePreserving_symmLeftMul (symmInv x)).setLIntegral_comp_preimage_emb
            eL.measurableEmbedding (fun w ↦ ENNReal.ofReal |u (symmMul x w) - u x|)
            (eL '' ccBall p r), show symmLeftMul (symmInv x) = ⇑eL from rfl, eL.preimage_image]
      _ ≤ _ := lintegral_mono_set hsub
  have hstep2 :
      ∫⁻ x in ccBall p r, ∫⁻ y in ccBall p r, ENNReal.ofReal |u y - u x| ∂volume ∂volume ≤
        ENNReal.ofReal (36 * r) * volume (ccBall 0 (2 * r)) *
          ∫⁻ z in ccBall p (37 * r), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
    have h6r : ∀ w ∈ ccBall 0 (2 * r), ∀ k : Fin 6,
        ENNReal.ofReal |segStep k w| ≤ ENNReal.ofReal (6 * r) := fun w hw k ↦
      ENNReal.ofReal_le_ofReal (by linarith [segStep_abs_le k w, mem_ccBall.mp hw])
    have hinner : ∀ x,
        ∫⁻ w in ccBall 0 (2 * r),
          ∑ k : Fin 6, ENNReal.ofReal (6 * r) * segLIntegral u k x w ∂volume =
        ∑ k : Fin 6, ENNReal.ofReal (6 * r) *
          ∫⁻ w in ccBall 0 (2 * r), segLIntegral u k x w ∂volume := fun x ↦
      lintegral_sum_const_mul (μ := volume.restrict (ccBall 0 (2 * r))) Finset.univ
        (ENNReal.ofReal (6 * r)) (fun k w ↦ segLIntegral u k x w)
        fun k _ ↦ measurable_segLIntegral_right hu k x
    have houter :
        ∫⁻ x in ccBall p r, ∑ k : Fin 6, ENNReal.ofReal (6 * r) *
            ∫⁻ w in ccBall 0 (2 * r), segLIntegral u k x w ∂volume ∂volume =
        ∑ k : Fin 6, ENNReal.ofReal (6 * r) *
          ∫⁻ x in ccBall p r, ∫⁻ w in ccBall 0 (2 * r), segLIntegral u k x w ∂volume ∂volume :=
      lintegral_sum_const_mul (μ := volume.restrict (ccBall p r)) Finset.univ
        (ENNReal.ofReal (6 * r)) (fun k x ↦ ∫⁻ w in ccBall 0 (2 * r), segLIntegral u k x w ∂volume)
        fun k _ ↦ (measurable_segLIntegral hu k).lintegral_prod_right'
          (ν := volume.restrict (ccBall 0 (2 * r)))
    calc _ ≤ ∫⁻ x in ccBall p r, ∫⁻ w in ccBall 0 (2 * r),
            ENNReal.ofReal |u (symmMul x w) - u x| ∂volume ∂volume :=
          setLIntegral_mono' (isOpen_ccBall p r).measurableSet hchange_y
      _ ≤ ∫⁻ x in ccBall p r, ∫⁻ w in ccBall 0 (2 * r),
            ∑ k : Fin 6, ENNReal.ofReal (6 * r) * segLIntegral u k x w ∂volume ∂volume :=
          setLIntegral_mono' (isOpen_ccBall p r).measurableSet fun x _ ↦
            setLIntegral_mono' (isOpen_ccBall 0 (2 * r)).measurableSet fun w hw ↦
              (ofReal_abs_sub_symmMul_le_sum_seg hu x w).trans
                (Finset.sum_le_sum fun k _ ↦ mul_le_mul_left (h6r w hw k) _)
      _ = ∑ k : Fin 6, ENNReal.ofReal (6 * r) *
            ∫⁻ x in ccBall p r, ∫⁻ w in ccBall 0 (2 * r), segLIntegral u k x w ∂volume ∂volume := by
          simp_rw [hinner]; exact houter
      _ ≤ ∑ _k : Fin 6, ENNReal.ofReal (6 * r) * (volume (ccBall 0 (2 * r)) *
            ∫⁻ z in ccBall p (37 * r), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_right (lintegral_segPoint_le hu p r k) (ENNReal.ofReal (6 * r))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
            ← mul_assoc, ← mul_assoc]
          congr 2
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hvol2 : volume (ccBall 0 (2 * r)) = ENNReal.ofReal 16 * volume (ccBall p r) := by
    rw [volume_ccBall 0 (by positivity), volume_ccBall p hr.le,
      show (2 * r) ^ 4 = 16 * r ^ 4 by ring, ENNReal.ofReal_mul (by norm_num), mul_assoc]
  calc _ ≤ (volume (ccBall p r))⁻¹ * (ENNReal.ofReal (36 * r) * volume (ccBall 0 (2 * r)) *
          ∫⁻ z in ccBall p (37 * r), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume) :=
        hstep1.trans (mul_le_mul_right hstep2 _)
    _ = _ := by
        rw [hvol2]
        have hmul : ENNReal.ofReal (36 * r) * (ENNReal.ofReal 16 * volume (ccBall p r)) =
            volume (ccBall p r) * ENNReal.ofReal (576 * r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm]; congr 2; ring
        rw [hmul, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hB_pos.ne' hB_top, one_mul]

private abbrev bAvg (u : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  ⨍ y in ccBall p r, u y ∂volume

private lemma ofReal_abs_bAvg_sub_parent_le {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {p₁ p : ℝ × ℝ × ℝ} {r₁ R : ℝ} (hr₁ : 0 < r₁) (hR : 0 < R)
    (hsub : ccBall p₁ r₁ ⊆ ccBall p R) :
    ENNReal.ofReal |bAvg u p₁ r₁ - bAvg u p R| ≤
      (volume (ccBall p₁ r₁))⁻¹ * ENNReal.ofReal (576 * R) *
        ∫⁻ z in ccBall p (37 * R), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume :=
  calc _ ≤ (volume (ccBall p₁ r₁))⁻¹ *
          ∫⁻ x in ccBall p₁ r₁, ENNReal.ofReal |u x - bAvg u p R| ∂volume :=
        ofReal_abs_setAverage_sub_const_le hu.continuous p₁ hr₁ _
    _ ≤ (volume (ccBall p₁ r₁))⁻¹ *
          ∫⁻ x in ccBall p R, ENNReal.ofReal |u x - bAvg u p R| ∂volume :=
        mul_le_mul_right (lintegral_mono_set hsub) _
    _ ≤ _ := by
        rw [mul_assoc]; exact mul_le_mul_right (weakPoincare_ccBall hu p hR) _

private lemma ofReal_abs_bAvg_sub_le {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {p₁ p₂ p : ℝ × ℝ × ℝ} {r₁ r₂ R c : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hR : 0 < R) (hc : 0 < c)
    (h1 : c * R ≤ r₁) (h2 : c * R ≤ r₂)
    (hsub1 : ccBall p₁ r₁ ⊆ ccBall p R) (hsub2 : ccBall p₂ r₂ ⊆ ccBall p R) :
    ENNReal.ofReal |bAvg u p₁ r₁ - bAvg u p₂ r₂| ≤
      (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal (1152 / c ^ 4) * ENNReal.ofReal (R⁻¹ ^ 3) *
        ∫⁻ z in ccBall p (37 * R), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
  have hinv : ∀ {q : ℝ × ℝ × ℝ} {rq : ℝ}, 0 < rq → c * R ≤ rq →
      (volume (ccBall q rq))⁻¹ ≤ (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal ((c * R)⁻¹ ^ 4) :=
    fun {q rq} hrq hle ↦ by
      have hvol : ENNReal.ofReal ((c * R) ^ 4) * volume (ccBall 0 1) ≤ volume (ccBall q rq) := by
        rw [volume_ccBall q hrq.le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hle 4)) _
      refine (ENNReal.inv_le_inv.mpr hvol).trans_eq ?_
      rw [ENNReal.mul_inv (Or.inr volume_ccBall_unit_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow]
  have htri : ENNReal.ofReal |bAvg u p₁ r₁ - bAvg u p₂ r₂| ≤
      ENNReal.ofReal |bAvg u p₁ r₁ - bAvg u p R| + ENNReal.ofReal |bAvg u p₂ r₂ - bAvg u p R| := by
    rw [abs_sub_comm (bAvg u p₂ r₂)]; exact ofReal_abs_sub_le_add _ _ _
  have hsum : (volume (ccBall p₁ r₁))⁻¹ + (volume (ccBall p₂ r₂))⁻¹ ≤
      (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal (2 * (c * R)⁻¹ ^ 4) :=
    (add_le_add (hinv hr₁ h1) (hinv hr₂ h2)).trans_eq (by
      rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring)
  calc _ ≤ ((volume (ccBall p₁ r₁))⁻¹ + (volume (ccBall p₂ r₂))⁻¹) * ENNReal.ofReal (576 * R) *
          ∫⁻ z in ccBall p (37 * R), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
        rw [add_mul, add_mul]
        exact htri.trans (add_le_add (ofReal_abs_bAvg_sub_parent_le hu hr₁ hR hsub1)
          (ofReal_abs_bAvg_sub_parent_le hu hr₂ hR hsub2))
    _ ≤ (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal (2 * (c * R)⁻¹ ^ 4) * ENNReal.ofReal (576 * R) *
          ∫⁻ z in ccBall p (37 * R), ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume :=
        mul_le_mul_left (mul_le_mul_left hsum _) _
    _ = _ := by
        congr 1; rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [hc.ne', hR.ne']; ring

end WeakPoincare

/-! ### 2. Geodesic Whitney–Boman Chain and Weak-`L^{4/3}` Bound on `ccBall 0 1` -/

section WhitneyChain

private def whitneyRad (z : ℝ × ℝ × ℝ) : ℝ := (1 - ccDist 0 z) / 1000

private lemma whitneyRad_pos {z : ℝ × ℝ × ℝ} (hz : z ∈ ccBall 0 1) : 0 < whitneyRad z := by
  have : ccDist 0 z < 1 := mem_ccBall.mp hz; unfold whitneyRad; linarith

private lemma whitneyRad_comparable {j y : ℝ × ℝ × ℝ} (hj : j ∈ ccBall 0 1)
    (hy : y ∈ ccBall j (250 * whitneyRad j)) :
    y ∈ ccBall 0 1 ∧
      (3 / 4 : ℝ) * whitneyRad j ≤ whitneyRad y ∧ whitneyRad y ≤ (5 / 4 : ℝ) * whitneyRad j := by
  have hj' : ccDist 0 j < 1 := mem_ccBall.mp hj
  have hy' : ccDist j y < 250 * whitneyRad j := mem_ccBall.mp hy
  have h1 : ccDist 0 y ≤ ccDist 0 j + ccDist j y := ccDist_triangle 0 j y
  have h2 : ccDist 0 j ≤ ccDist 0 y + ccDist j y := by
    rw [ccDist_comm j y]; exact ccDist_triangle 0 y j
  unfold whitneyRad at hy' ⊢; exact ⟨mem_ccBall.mpr (by linarith), by linarith, by linarith⟩

private lemma exists_whitneyCover_unitBall :
    ∃ J : Set (ℝ × ℝ × ℝ), J ⊆ ccBall 0 1 ∧ J.Countable ∧
      J.PairwiseDisjoint (fun j ↦ ccBall j (whitneyRad j / 5)) ∧
      ∀ z ∈ ccBall 0 1, ∃ j ∈ J, z ∈ ccBall j (whitneyRad j) := by
  have hrle : ∀ z ∈ ccBall 0 1, whitneyRad z / 5 ≤ (1 : ℝ) / 5000 := fun z _ ↦ by
    unfold whitneyRad; linarith [ccDist_nonneg 0 z]
  obtain ⟨J, hJsub, hJdisjM, hJcovM⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (ccBall 0 1) toCC
      (fun z ↦ whitneyRad z / 5) ((1 : ℝ) / 5000) hrle 5 (by norm_num)
  have hJdisj : J.PairwiseDisjoint (fun j ↦ ccBall j (whitneyRad j / 5)) := fun a ha b hb hab ↦ by
    change Disjoint _ _; rw [Set.disjoint_left]; intro q hqa hqb
    exact Set.disjoint_left.mp (hJdisjM ha hb hab)
      (show toCC q ∈ Metric.ball (toCC a) (whitneyRad a / 5) from by
        rw [Metric.mem_ball, dist_toCC, ccDist_comm]; exact mem_ccBall.mp hqa)
      (show toCC q ∈ Metric.ball (toCC b) (whitneyRad b / 5) from by
        rw [Metric.mem_ball, dist_toCC, ccDist_comm]; exact mem_ccBall.mp hqb)
  have hJcount : J.Countable := hJdisj.countable_of_isOpen (fun j _ ↦ isOpen_ccBall j _)
    fun j hj ↦ ⟨j, mem_ccBall.mpr (by rw [ccDist_self]; linarith [whitneyRad_pos (hJsub hj)])⟩
  have hJcov : ∀ z ∈ ccBall 0 1, ∃ j ∈ J, z ∈ ccBall j (whitneyRad j) := fun z hz ↦ by
    obtain ⟨j, hjJ, hsub⟩ := hJcovM z hz
    have hzj := hsub (Metric.mem_ball_self (div_pos (whitneyRad_pos hz) (by norm_num)))
    rw [Metric.mem_ball, dist_toCC, ccDist_comm, show 5 * (whitneyRad j / 5) = whitneyRad j by ring]
      at hzj
    exact ⟨j, hjJ, mem_ccBall.mpr hzj⟩
  exact ⟨J, hJsub, hJcount, hJdisj, hJcov⟩

private lemma whitneyCover_overlap_le {J : Set (ℝ × ℝ × ℝ)} (hJsub : J ⊆ ccBall 0 1)
    (hJdisj : J.PairwiseDisjoint (fun j ↦ ccBall j (whitneyRad j / 5)))
    {y : ℝ × ℝ × ℝ} (hy : y ∈ ccBall 0 1) :
    ∑' j : J, (ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤
      ENNReal.ofReal ((2125 : ℝ) ^ 4) := by
  classical
  rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
  let s' := s.filter (fun j : J ↦ y ∈ ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j))
  have hsum : ∑ j ∈ s,
      (ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y =
      (s'.card : ℝ≥0∞) := by simp only [Set.indicator, Finset.sum_boole, s']
  rw [hsum]
  have hry : 0 < whitneyRad y := whitneyRad_pos hy
  have hdisj' : (s' : Set J).PairwiseDisjoint
      (fun j : J ↦ ccBall (j : ℝ × ℝ × ℝ) (whitneyRad j / 5)) :=
    fun a _ b _ hab ↦ hJdisj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
  have hsub : ⋃ j ∈ s', ccBall (j : ℝ × ℝ × ℝ) (whitneyRad j / 5) ⊆
      ccBall y (340 * whitneyRad y) := iUnion₂_subset fun j hj q hq ↦ mem_ccBall.mpr (by
    have hjy := (Finset.mem_filter.mp hj).2
    have hcomp := whitneyRad_comparable (hJsub j.2) hjy
    have hdjy : ccDist y j < 250 * whitneyRad j := by rw [ccDist_comm]; exact mem_ccBall.mp hjy
    linarith [ccDist_triangle y j q, mem_ccBall.mp hq, hcomp.2.1])
  have hlow : ∀ j ∈ s', ENNReal.ofReal ((4 / 25 * whitneyRad y) ^ 4) * volume (ccBall 0 1) ≤
      volume (ccBall (j : ℝ × ℝ × ℝ) (whitneyRad j / 5)) := fun j hj ↦ by
    have hcomp := whitneyRad_comparable (hJsub j.2) (Finset.mem_filter.mp hj).2
    rw [volume_ccBall _ (div_nonneg (whitneyRad_pos (hJsub j.2)).le (by norm_num))]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity) (by linarith [hcomp.2.2]) 4)) _
  have hcard : (s'.card : ℝ≥0∞) *
      (ENNReal.ofReal ((4 / 25 * whitneyRad y) ^ 4) * volume (ccBall 0 1)) ≤
      ENNReal.ofReal ((2125 : ℝ) ^ 4) *
        (ENNReal.ofReal ((4 / 25 * whitneyRad y) ^ 4) * volume (ccBall 0 1)) :=
    calc _ = ∑ _j ∈ s', ENNReal.ofReal ((4 / 25 * whitneyRad y) ^ 4) * volume (ccBall 0 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s', volume (ccBall (j : ℝ × ℝ × ℝ) (whitneyRad j / 5)) := Finset.sum_le_sum hlow
      _ ≤ volume (ccBall y (340 * whitneyRad y)) := by
          rw [← measure_biUnion_finset hdisj' fun _ _ ↦ (isOpen_ccBall _ _).measurableSet]
          exact measure_mono hsub
      _ = ENNReal.ofReal ((340 * whitneyRad y) ^ 4) * volume (ccBall 0 1) :=
          volume_ccBall y (by positivity)
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hpos : ENNReal.ofReal ((4 / 25 * whitneyRad y) ^ 4) * volume (ccBall 0 1) ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' volume_ccBall_unit_pos.ne').ne'
  have htop : ENNReal.ofReal ((4 / 25 * whitneyRad y) ^ 4) * volume (ccBall 0 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ccBall_unit_ne_top
  exact (ENNReal.mul_le_mul_iff_left hpos htop).mp hcard

private lemma ofReal_abs_sub_le_sum_image {α : Type*} [DecidableEq α]
    (f : α → ℝ) (g : α → ℝ≥0∞) (a : ℕ → α) :
    ∀ n : ℕ, (∀ k < n, ENNReal.ofReal |f (a k) - f (a (k + 1))| ≤ g (a k)) →
      ENNReal.ofReal |f (a 0) - f (a n)| ≤ ∑ x ∈ (Finset.range n).image a, g x := by
  intro n; revert a; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a hstep; by_cases hn0 : n = 0
    · subst hn0; simp
    let S := (Finset.range (n + 1)).filter (fun k ↦ a k = a 0)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩
    let m := S.max' ⟨0, h0S⟩
    have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hmlen : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmS).1)
    have ham : a m = a 0 := (Finset.mem_filter.mp hmS).2
    rcases eq_or_lt_of_le hmlen with hmn | hmlt
    · rw [← hmn, ham]; simp
    let len := n - (m + 1); let b : ℕ → α := fun i ↦ a (m + 1 + i)
    have hblen : b len = a n := by simp [b, len]; congr 1; omega
    have hih := ih len (by omega) b fun k hk ↦ by
      simpa [b, Nat.add_assoc] using hstep (m + 1 + k) (by omega)
    rw [hblen] at hih
    have hnotmem : a 0 ∉ (Finset.range len).image b := fun hmem ↦ by
      obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hmem
      have hi' : i < len := Finset.mem_range.mp hi
      have hle := Finset.le_max' S (m + 1 + i)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbi⟩)
      omega
    have hsub : insert (a 0) ((Finset.range len).image b) ⊆ (Finset.range n).image a := fun x hx ↦
      (Finset.mem_insert.mp hx).elim
        (fun h ↦ Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmlt, h ▸ ham⟩)
        (fun hx' ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
          have hi' : i < len := Finset.mem_range.mp hi
          exact Finset.mem_image.mpr ⟨m + 1 + i, Finset.mem_range.mpr (by omega), rfl⟩)
    calc ENNReal.ofReal |f (a 0) - f (a n)|
        ≤ g (a m) + ∑ x ∈ (Finset.range len).image b, g x := by
          rw [← ham]; exact (ofReal_abs_sub_le_add _ _ _).trans (add_le_add (hstep m hmlt) hih)
      _ = ∑ x ∈ insert (a 0) ((Finset.range len).image b), g x := by
          rw [Finset.sum_insert hnotmem, ham]
      _ ≤ ∑ x ∈ (Finset.range n).image a, g x := Finset.sum_le_sum_of_subset hsub

private lemma tendsto_bAvg_ccBall_of_continuous {u : ℝ × ℝ × ℝ → ℝ} (hu : Continuous u)
    (x : ℝ × ℝ × ℝ) {r : ℕ → ℝ} (hrpos : ∀ m, 0 < r m) (hr0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun m ↦ bAvg u x (r m)) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
    (hu.comp WithCCMetric.homeomorphProd.continuous).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr0) δ hδpos
  refine ⟨N, fun m hm ↦ ?_⟩
  have hrm : r m < δ := by simpa [Real.dist_eq, abs_of_pos (hrpos m)] using hN m hm
  have h2 : ∫⁻ y in ccBall x (r m), ENNReal.ofReal |u y - u x| ∂volume ≤
      ENNReal.ofReal (ε / 2) * volume (ccBall x (r m)) :=
    (setLIntegral_mono' (isOpen_ccBall x (r m)).measurableSet fun y hy ↦
      ENNReal.ofReal_le_ofReal (by
        have hdy : dist (toCC y) (toCC x) < δ := by
          rw [dist_toCC, ccDist_comm]; exact (mem_ccBall.mp hy).trans hrm
        simpa [Real.dist_eq] using (hδ hdy).le)).trans_eq (setLIntegral_const _ _)
  have hbound : ENNReal.ofReal |bAvg u x (r m) - u x| ≤ ENNReal.ofReal (ε / 2) :=
    (ofReal_abs_setAverage_sub_const_le hu x (hrpos m) (u x)).trans
      ((mul_le_mul_right h2 _).trans_eq (by
        rw [mul_comm (ENNReal.ofReal (ε / 2)), ← mul_assoc,
          ENNReal.inv_mul_cancel (volume_ccBall_pos x (hrpos m)).ne' (volume_ccBall_ne_top x _),
          one_mul]))
  rw [Real.dist_eq]; linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hbound]

private lemma tsum_dyadic_min_le {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB0 : B ≠ 0) (hBtop : B ≠ ⊤) :
    ∑' k : ℕ, ENNReal.ofReal ((8 : ℝ) ^ k) * min A (B * ENNReal.ofReal (((1 : ℝ) / 16) ^ k)) ≤
      ENNReal.ofReal 4 * A ^ ((1 : ℝ) / 4) * B ^ ((3 : ℝ) / 4) := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  let a := A.toReal; let b := B.toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hA; have hb : 0 < b := ENNReal.toReal_pos hB0 hBtop
  let t := (a / b) ^ ((1 : ℝ) / 4); have ht : 0 < t := Real.rpow_pos_of_pos (div_pos ha hb) _
  have hbt4 : b * t ^ 4 = a := by
    rw [show t ^ 4 = a / b by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos ha hb).le]; norm_num,
      mul_div_cancel₀ _ hb.ne']
  have hbt : b * t = a ^ ((1 : ℝ) / 4) * b ^ ((3 : ℝ) / 4) := by
    have hb1 : b / b ^ ((1 : ℝ) / 4) = b ^ ((3 : ℝ) / 4) := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_sub hb]; norm_num
    dsimp only [t]; rw [Real.div_rpow ha.le hb.le, mul_div_left_comm, hb1, mul_comm]
  classical
  have hex : ∃ n : ℕ, ((1 : ℝ) / 2) ^ n < t := exists_pow_lt_of_lt_one ht (by norm_num)
  let M := Nat.find hex; have hM : ((1 : ℝ) / 2) ^ M < t := Nat.find_spec hex
  let f : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((8 : ℝ) ^ k) * min A (B * ENNReal.ofReal (((1 : ℝ) / 16) ^ k))
  rw [← ennreal_tsum_nat_split f M]
  have hhead : ∑ k ∈ Finset.range M, f k ≤ ENNReal.ofReal (2 * (b * t)) := by
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · simp [hM0]
    obtain ⟨m, hMm⟩ := Nat.exists_eq_succ_of_ne_zero hMpos.ne'
    have hm_le : t ≤ ((1 : ℝ) / 2) ^ m := le_of_not_gt (Nat.find_min hex (by omega))
    have h2m : (2 : ℝ) ^ m ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by positivity) ht]; simpa [one_div, inv_pow] using hm_le
    have h8m : (8 : ℝ) ^ m ≤ t⁻¹ ^ 3 :=
      (show (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num).trans_le
        (pow_le_pow_left₀ (by positivity) h2m 3)
    have hgeom : ∑ k ∈ Finset.range (m + 1), (8 : ℝ) ^ k ≤ 2 * (8 : ℝ) ^ m := by
      have hg := geom_sum_eq (by norm_num : (8 : ℝ) ≠ 1) (m + 1)
      have h8pos : (0 : ℝ) < 8 ^ m := by positivity
      rw [hg, pow_succ]; linarith
    rw [hMm]
    calc _ ≤ ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal ((8 : ℝ) ^ k) * A :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (min_le_left _ _) _
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range (m + 1), (8 : ℝ) ^ k) * a) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            ← ENNReal.ofReal_toReal hA,
            ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal (2 * (b * t)) := ENNReal.ofReal_le_ofReal (by
          calc _ ≤ (2 * t⁻¹ ^ 3) * (b * t ^ 4) := by
                rw [hbt4]
                exact mul_le_mul_of_nonneg_right (hgeom.trans (by linarith)) (by positivity)
            _ = _ := by field_simp [ht.ne'])
  have htail : ∑' j : ℕ, f (j + M) ≤ ENNReal.ofReal (2 * (b * t)) := by
    have hterm : ∀ j : ℕ, f (j + M) ≤
        ENNReal.ofReal (b * ((1 : ℝ) / 2) ^ M) * (ENNReal.ofReal ((1 : ℝ) / 2)) ^ j := fun j ↦
      (mul_le_mul_right (min_le_right _ _) _).trans_eq (by
        rw [← ENNReal.ofReal_toReal hBtop, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; change (8 : ℝ) ^ (j + M) * (b * ((1 : ℝ) / 16) ^ (j + M)) = _
        have hpow : (8 : ℝ) ^ (j + M) * ((1 : ℝ) / 16) ^ (j + M) = ((1 : ℝ) / 2) ^ (j + M) := by
          rw [← mul_pow]; norm_num
        rw [mul_left_comm, hpow, pow_add]; ring)
    calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (b * ((1 : ℝ) / 2) ^ M) *
            (ENNReal.ofReal ((1 : ℝ) / 2)) ^ j := tsum_le_tsum hterm
      _ = ENNReal.ofReal (b * ((1 : ℝ) / 2) ^ M) * ENNReal.ofReal 2 := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; congr 1
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
            ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      _ = ENNReal.ofReal (2 * (b * ((1 : ℝ) / 2) ^ M)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  calc _ ≤ ENNReal.ofReal (2 * (b * t)) + ENNReal.ofReal (2 * (b * t)) := add_le_add hhead htail
    _ = ENNReal.ofReal (4 * (a ^ ((1 : ℝ) / 4) * b ^ ((3 : ℝ) / 4))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← hbt]; congr 1; ring
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_pos ha, ← ENNReal.ofReal_rpow_of_pos hb,
          ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hBtop, mul_assoc]

private lemma dyadic_tail_pointwise_bound {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {x jN : ℝ × ℝ × ℝ} {rx : ℝ} (hrN : 0 < whitneyRad jN) (hrx_eq : rx = 3 * whitneyRad jN)
    (hrx_lt : rx < 1) (h37rx_sub : ccBall x (37 * rx) ⊆ ccBall 0 1)
    (hBN_sub : ccBall jN (whitneyRad jN) ⊆ ccBall x rx) :
    let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (horizNorm (horizGrad u z))
    ENNReal.ofReal |bAvg u jN (whitneyRad jN) - u x| ≤
      (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal (16 * 10 ^ 5) *
        ∑' k : ℕ, ENNReal.ofReal ((8 : ℝ) ^ k) *
          ∫⁻ z in ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ k), F z ∂volume := by
  classical
  intro F; let ω := volume (ccBall 0 1); have hrx_pos : 0 < rx := by linarith
  have hlink : ENNReal.ofReal |bAvg u jN (whitneyRad jN) - bAvg u x rx| ≤
      ω⁻¹ * ENNReal.ofReal (10 ^ 5) * ENNReal.ofReal (rx⁻¹ ^ 3) *
        ∫⁻ z in ccBall x (37 * rx), F z ∂volume :=
    (ofReal_abs_bAvg_sub_le hu hrN hrx_pos hrx_pos (by norm_num : (0 : ℝ) < 1 / 3)
      (by linarith) (by linarith) hBN_sub subset_rfl).trans
      (mul_le_mul_left (mul_le_mul_left
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by norm_num)) _) _) _)
  let rseq : ℕ → ℝ := fun m ↦ ((1 : ℝ) / 2) ^ m * rx
  have hrseq_pos : ∀ m, 0 < rseq m := fun m ↦ by dsimp only [rseq]; positivity
  let T : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal ((rseq m)⁻¹ ^ 3) * ∫⁻ z in ccBall x (37 * rseq m), F z ∂volume
  have hdyad_step : ∀ m : ℕ, ENNReal.ofReal |bAvg u x (rseq (m + 1)) - bAvg u x (rseq m)| ≤
      ω⁻¹ * ENNReal.ofReal (10 ^ 5) * T m := fun m ↦ by
    have hr_eq : rseq (m + 1) = rseq m / 2 := by dsimp only [rseq]; rw [pow_succ]; ring
    exact ((ofReal_abs_bAvg_sub_le (p := x) hu (hrseq_pos (m + 1)) (hrseq_pos m) (hrseq_pos m)
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [hr_eq, hrseq_pos m]) (by linarith [hrseq_pos m])
      (fun q hq ↦ mem_ccBall.mpr (by linarith [mem_ccBall.mp hq, hrseq_pos m])) subset_rfl).trans
      (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (by norm_num : (1152 : ℝ) / (1 / 2) ^ 4 ≤ 10 ^ 5)) _) _)
        _)).trans_eq (by dsimp only [ω, T, F]; rw [mul_assoc])
  have hdyad_lim : ENNReal.ofReal |bAvg u x rx - u x| ≤
      ∑' m : ℕ, ω⁻¹ * ENNReal.ofReal (10 ^ 5) * T m := by
    have hrseq0 : Tendsto rseq atTop (𝓝 0) := by
      simpa [rseq, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 : ℝ) / 2 < 1)).mul_const rx
    refine le_of_tendsto ((ENNReal.continuous_ofReal.comp
      (continuous_const.sub continuous_id).abs).continuousAt.tendsto.comp
      (tendsto_bAvg_ccBall_of_continuous hu.continuous x hrseq_pos hrseq0))
      (Eventually.of_forall fun M ↦ ?_)
    have hfin : ENNReal.ofReal |bAvg u x rx - bAvg u x (rseq M)| ≤
        ∑ m ∈ Finset.range M, ω⁻¹ * ENNReal.ofReal (10 ^ 5) * T m := by
      induction M with
      | zero => simp [rseq]
      | succ M ih =>
        rw [Finset.sum_range_succ]
        exact (ofReal_abs_sub_le_add _ (bAvg u x (rseq M)) _).trans
          (add_le_add ih (by rw [abs_sub_comm]; exact hdyad_step M))
    exact hfin.trans (sum_le_tsum _)
  have hex_k0 : ∃ k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) ≤ rx := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hrx_pos (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨k, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k 1)).trans hk.le⟩
  let k₀ := Nat.find hex_k0; have hk0_le : ((1 : ℝ) / 2) ^ (k₀ + 1) ≤ rx := Nat.find_spec hex_k0
  let H : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((8 : ℝ) ^ k) *
    ∫⁻ z in ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ k), F z ∂volume
  have hk0_lt : rx < ((1 : ℝ) / 2) ^ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with hk00 | hk0pos
    · simpa [hk00] using hrx_lt
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0pos.ne'
    rw [hm]; exact lt_of_not_ge (Nat.find_min hex_k0 (by omega))
  have htail_bucket : ∑' m : ℕ, T m ≤ ENNReal.ofReal 8 * ∑' k : ℕ, H k := by
    have hterm_m : ∀ m : ℕ, T m ≤ ENNReal.ofReal 8 * H (m + k₀) := fun m ↦ by
      have hrm_lo : ((1 : ℝ) / 2) ^ (m + k₀ + 1) ≤ rseq m := by
        dsimp only [rseq]; rw [show m + k₀ + 1 = m + (k₀ + 1) by omega, pow_add]
        exact mul_le_mul_of_nonneg_left hk0_le (by positivity)
      have hrm_hi : rseq m < ((1 : ℝ) / 2) ^ (m + k₀) := by
        dsimp only [rseq]; rw [pow_add]; exact mul_lt_mul_of_pos_left hk0_lt (by positivity)
      have hinv : (rseq m)⁻¹ ^ 3 ≤ 8 * (8 : ℝ) ^ (m + k₀) := by
        have h1 : (rseq m)⁻¹ ≤ 2 * (2 : ℝ) ^ (m + k₀) := by
          rw [inv_le_comm₀ (hrseq_pos m) (by positivity),
            show (2 * (2 : ℝ) ^ (m + k₀))⁻¹ = ((1 : ℝ) / 2) ^ (m + k₀ + 1) by
              rw [pow_succ, one_div, inv_pow, mul_inv, mul_comm]]
          exact hrm_lo
        calc (rseq m)⁻¹ ^ 3 ≤ (2 * (2 : ℝ) ^ (m + k₀)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = 8 * (8 : ℝ) ^ (m + k₀) := by
              rw [mul_pow, ← pow_mul, mul_comm (m + k₀) 3, pow_mul]; norm_num
      have hball_sub : ccBall x (37 * rseq m) ⊆
          ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ (m + k₀)) := fun z hz ↦ by
        have hle_rx : rseq m ≤ rx := mul_le_of_le_one_left hrx_pos.le
          (pow_le_one₀ (by norm_num) (by norm_num))
        exact ⟨h37rx_sub (mem_ccBall.mpr (by linarith [mem_ccBall.mp hz])),
          mem_ccBall.mpr (by linarith [mem_ccBall.mp hz])⟩
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) (lintegral_mono_set hball_sub)).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), mul_assoc])
    calc _ ≤ ∑' m : ℕ, ENNReal.ofReal 8 * H (m + k₀) := tsum_le_tsum hterm_m
      _ = ENNReal.ofReal 8 * ∑' m : ℕ, H (m + k₀) := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (le_add_self.trans_eq (ennreal_tsum_nat_split H k₀)) _
  have hT0 : T 0 = ENNReal.ofReal (rx⁻¹ ^ 3) * ∫⁻ z in ccBall x (37 * rx), F z ∂volume := by
    simp [T, rseq]
  have h16 : ENNReal.ofReal (10 ^ 5) * ENNReal.ofReal 2 * ENNReal.ofReal 8 =
      ENNReal.ofReal (16 * 10 ^ 5) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
  calc _ ≤ ω⁻¹ * ENNReal.ofReal (10 ^ 5) * T 0 + ∑' m : ℕ, ω⁻¹ * ENNReal.ofReal (10 ^ 5) * T m := by
        rw [hT0]; exact (ofReal_abs_sub_le_add _ (bAvg u x rx) _).trans
          (add_le_add (by simpa [mul_assoc] using hlink) hdyad_lim)
    _ = ω⁻¹ * ENNReal.ofReal (10 ^ 5) * (T 0 + ∑' m : ℕ, T m) := by
        rw [ENNReal.tsum_mul_left, ← mul_add]
    _ ≤ ω⁻¹ * ENNReal.ofReal (10 ^ 5) * (ENNReal.ofReal 2 * ∑' m : ℕ, T m) := mul_le_mul_right (by
        rw [show ENNReal.ofReal 2 = 2 by norm_num, two_mul]
        exact add_le_add (le_tsum T 0) le_rfl) _
    _ ≤ ω⁻¹ * ENNReal.ofReal (10 ^ 5) * (ENNReal.ofReal 2 * (ENNReal.ofReal 8 * ∑' k : ℕ, H k)) :=
        mul_le_mul_right (mul_le_mul_right htail_bucket _) _
    _ = _ := by rw [← h16]; ring

private lemma exists_unitSpeed_ccCurve (x : ℝ × ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ × ℝ, p 0 = 0 ∧ p (ccDist 0 x) = x ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ ccDist 0 x → ccDist (p s) (p t) = t - s := by
  let d := ccDist 0 x
  have hd0 : 0 ≤ d := ccDist_nonneg 0 x
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (toCC 0) (toCC x)
  refine ⟨fun t ↦ if d = 0 then 0 else ofCC (γ (t / d)), by split_ifs <;> simp [hγ.source], ?_,
    fun s t hs hst htd ↦ ?_⟩
  · split_ifs with h
    · exact ccDist_eq_zero.mp h
    · change ofCC (γ (d / d)) = x; simp [div_self h, hγ.target]
  · split_ifs with h
    · have : s = 0 := by linarith
      have : t = 0 := by linarith
      simp [*]
    · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h)
      have hsI : s / d ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs hdpos.le, (div_le_one hdpos).mpr (hst.trans htd)⟩
      have htI : t / d ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (hs.trans hst) hdpos.le, (div_le_one hdpos).mpr htd⟩
      change dist (γ (s / d)) (γ (t / d)) = t - s
      rw [hγ.dist_eq (s / d) hsI (t / d) htI, dist_toCC, ← sub_div, abs_div, abs_of_pos hdpos,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, div_mul_cancel₀ _ hdpos.ne']

private lemma whitney_pointwise_bound {J : Set (ℝ × ℝ × ℝ)} (hJsub : J ⊆ ccBall 0 1)
    (hJcov : ∀ z ∈ ccBall 0 1, ∃ j ∈ J, z ∈ ccBall j (whitneyRad j))
    {j₀ : ℝ × ℝ × ℝ} (hj₀J : j₀ ∈ J) (h0_mem : 0 ∈ ccBall j₀ (whitneyRad j₀))
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℝ × ℝ × ℝ} (hx : x ∈ ccBall 0 1) :
    let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (horizNorm (horizGrad u z))
    let G : J → ℝ≥0∞ := fun j ↦
      (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal (10 ^ 8) * ENNReal.ofReal ((whitneyRad j)⁻¹ ^ 3) *
        ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume
    ENNReal.ofReal |u x - bAvg u j₀ (whitneyRad j₀)| ≤
      (∑' j : J, (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator (fun _ ↦ G j) x) +
      (volume (ccBall 0 1))⁻¹ * ENNReal.ofReal (16 * 10 ^ 5) *
        ∑' k : ℕ, ENNReal.ofReal ((8 : ℝ) ^ k) *
          ∫⁻ z in ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ k), F z ∂volume := by
  classical
  intro F G; let d := ccDist 0 x; have hd0 : 0 ≤ d := ccDist_nonneg 0 x
  have hd1 : d < 1 := mem_ccBall.mp hx
  obtain ⟨p, hp0, hpd, hpdist⟩ := exists_unitSpeed_ccCurve x
  let tseq : ℕ → ℝ := fun k ↦ 1 - ((1999 : ℝ) / 2000) ^ k
  have htseq_lim : ∃ n : ℕ, d < tseq (n + 1) := by
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (sub_pos.mpr hd1) (by norm_num : (1999 : ℝ) / 2000 < 1)
    exact ⟨n, by
      have hle : ((1999 : ℝ) / 2000) ^ (n + 1) ≤ ((1999 : ℝ) / 2000) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n 1)
      dsimp only [tseq]; linarith⟩
  let N := Nat.find htseq_lim; have hN_gt : d < tseq (N + 1) := Nat.find_spec htseq_lim
  have hN_le : tseq N ≤ d := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · simp [hN0, tseq, hd0]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    rw [hm]; exact le_of_not_gt (Nat.find_min htseq_lim (by omega))
  have htseq_mono : ∀ k ≤ N, 0 ≤ tseq k ∧ tseq k ≤ d := fun k hk ↦ by
    have h1 : ((1999 : ℝ) / 2000) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : ((1999 : ℝ) / 2000) ^ N ≤ ((1999 : ℝ) / 2000) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    exact ⟨by dsimp only [tseq]; linarith, by dsimp only [tseq] at hN_le ⊢; linarith⟩
  have hp_mem : ∀ k ≤ N, p (tseq k) ∈ ccBall 0 1 ∧ ccDist 0 (p (tseq k)) = tseq k := fun k hk ↦ by
    have htk := htseq_mono k hk
    have hd_eq : ccDist 0 (p (tseq k)) = tseq k := by
      simpa [hp0, sub_zero] using hpdist 0 (tseq k) le_rfl htk.1 htk.2
    exact ⟨mem_ccBall.mpr (by linarith), hd_eq⟩
  let jseq : ℕ → J := fun k ↦
    if hk : k = 0 then ⟨j₀, hj₀J⟩
    else if hkN : k ≤ N then
      ⟨(hJcov (p (tseq k)) (hp_mem k hkN).1).choose,
        (hJcov (p (tseq k)) (hp_mem k hkN).1).choose_spec.1⟩
    else ⟨j₀, hj₀J⟩
  have hjseq_cov : ∀ k ≤ N, p (tseq k) ∈ ccBall (jseq k : ℝ × ℝ × ℝ) (whitneyRad (jseq k)) := by
    intro k hk; by_cases hk0 : k = 0
    · subst hk0; simpa [jseq, tseq, hp0] using h0_mem
    · simp only [jseq, hk0, hk, ↓reduceDIte]
      exact (hJcov (p (tseq k)) (hp_mem k hk).1).choose_spec.2
  have hcomp_k : ∀ k ≤ N,
      (3 / 4 : ℝ) * whitneyRad (jseq k) ≤ whitneyRad (p (tseq k)) ∧
      whitneyRad (p (tseq k)) ≤ (5 / 4 : ℝ) * whitneyRad (jseq k) := fun k hk ↦
    (whitneyRad_comparable (hJsub (jseq k).2) (mem_ccBall.mpr (by
      linarith [mem_ccBall.mp (hjseq_cov k hk), whitneyRad_pos (hJsub (jseq k).2)]))).2
  have havg_step : ∀ k < N,
      ENNReal.ofReal |bAvg u (jseq k) (whitneyRad (jseq k)) -
        bAvg u (jseq (k + 1)) (whitneyRad (jseq (k + 1)))| ≤ G (jseq k) := fun k hk ↦ by
    have hrk : 0 < whitneyRad (jseq k) := whitneyRad_pos (hJsub (jseq k).2)
    have hrk1 : 0 < whitneyRad (jseq (k + 1)) := whitneyRad_pos (hJsub (jseq (k + 1)).2)
    have hck := hcomp_k k hk.le; have hck1 := hcomp_k (k + 1) hk
    have hrp_eq : whitneyRad (p (tseq (k + 1))) = (1999 / 2000 : ℝ) * whitneyRad (p (tseq k)) := by
      unfold whitneyRad; rw [(hp_mem k hk.le).2, (hp_mem (k + 1) hk).2]
      dsimp only [tseq]; rw [pow_succ]; ring
    have hdist_pk : ccDist (p (tseq k)) (p (tseq (k + 1))) = whitneyRad (p (tseq k)) / 2 := by
      have htk := htseq_mono k hk.le; have htk1 := htseq_mono (k + 1) hk
      have hle : tseq k ≤ tseq (k + 1) := by
        have hpow : ((1999 : ℝ) / 2000) ^ (k + 1) ≤ ((1999 : ℝ) / 2000) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k 1)
        dsimp only [tseq]; linarith
      rw [hpdist (tseq k) (tseq (k + 1)) htk.1 hle htk1.2]
      unfold whitneyRad; rw [(hp_mem k hk.le).2]; dsimp only [tseq]; rw [pow_succ]; ring
    have hdist_jj : ccDist (jseq k : ℝ × ℝ × ℝ) (jseq (k + 1) : ℝ × ℝ × ℝ) <
        4 * whitneyRad (jseq k) := by
      have h1 := mem_ccBall.mp (hjseq_cov k hk.le)
      have h2 :
          ccDist (p (tseq (k + 1))) (jseq (k + 1) : ℝ × ℝ × ℝ) < whitneyRad (jseq (k + 1)) := by
        rw [ccDist_comm]; exact mem_ccBall.mp (hjseq_cov (k + 1) hk)
      linarith [ccDist_triangle (jseq k : ℝ × ℝ × ℝ) (p (tseq k)) (jseq (k + 1) : ℝ × ℝ × ℝ),
        ccDist_triangle (p (tseq k)) (p (tseq (k + 1))) (jseq (k + 1) : ℝ × ℝ × ℝ)]
    have hb := ofReal_abs_bAvg_sub_le hu (p := (jseq k : ℝ × ℝ × ℝ)) hrk hrk1
      (by positivity : 0 < 6 * whitneyRad (jseq k)) (by norm_num : (0 : ℝ) < 1 / 24)
      (by linarith) (by linarith) (fun q hq ↦ mem_ccBall.mpr (by linarith [mem_ccBall.mp hq]))
      (fun q hq ↦ mem_ccBall.mpr
        (by linarith [ccDist_triangle (jseq k) (jseq (k + 1)) q, mem_ccBall.mp hq]))
    refine (hb.trans (mul_le_mul' ?_ (lintegral_mono_set fun q hq ↦
      mem_ccBall.mpr (by linarith [mem_ccBall.mp hq]))))
    rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    rw [show (6 * whitneyRad (jseq k))⁻¹ ^ 3 = (whitneyRad (jseq k))⁻¹ ^ 3 / 216 by
      field_simp [hrk.ne']; ring]
    have : (0 : ℝ) ≤ (whitneyRad (jseq k))⁻¹ ^ 3 := by positivity
    nlinarith
  have hchain : ENNReal.ofReal |bAvg u j₀ (whitneyRad j₀) -
      bAvg u (jseq N) (whitneyRad (jseq N))| ≤
      ∑' j : J, (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator (fun _ ↦ G j) x := by
    have hdedup :=
      ofReal_abs_sub_le_sum_image (fun j : J ↦ bAvg u j (whitneyRad j)) G jseq N havg_step
    rw [show jseq 0 = ⟨j₀, hj₀J⟩ from by simp [jseq]] at hdedup
    have hmem_sh : ∀ j ∈ (Finset.range N).image jseq,
        x ∈ ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j) := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hkN : k ≤ N := (Finset.mem_range.mp hk).le; have htk := htseq_mono k hkN
      have hpx : ccDist (p (tseq k)) x = d - tseq k := by
        simpa [d, hpd] using hpdist (tseq k) d htk.1 htk.2 le_rfl
      have h1000 : 1 - tseq k = 1000 * whitneyRad (p (tseq k)) := by
        unfold whitneyRad; rw [(hp_mem k hkN).2]; ring
      rw [mem_ccBall]
      linarith [ccDist_triangle (jseq k : ℝ × ℝ × ℝ) (p (tseq k)) x,
        mem_ccBall.mp (hjseq_cov k hkN), (hcomp_k k hkN).2]
    calc _ ≤ ∑ j ∈ (Finset.range N).image jseq, G j := hdedup
      _ = ∑ j ∈ (Finset.range N).image jseq,
            (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator (fun _ ↦ G j) x :=
          Finset.sum_congr rfl fun j hj ↦ (indicator_of_mem (hmem_sh j hj) (fun _ ↦ G j)).symm
      _ ≤ _ := sum_le_tsum _
  have hrN : 0 < whitneyRad (jseq N) := whitneyRad_pos (hJsub (jseq N).2)
  have h1000N : 1 - tseq N = 1000 * whitneyRad (p (tseq N)) := by
    unfold whitneyRad; rw [(hp_mem N le_rfl).2]; ring
  have h1d_lo : (1999 / 2000 : ℝ) * (1 - tseq N) < 1 - d := by
    have : 1 - tseq (N + 1) < 1 - d := by linarith
    dsimp only [tseq] at this ⊢; rw [pow_succ] at this; linarith
  have hrN_lt_1d : whitneyRad (jseq N) < 2 * ((1 - d) / 1000) := by linarith [(hcomp_k N le_rfl).1]
  have h37rx_sub : ccBall x (37 * (3 * whitneyRad (jseq N))) ⊆ ccBall 0 1 := fun z hz ↦
    mem_ccBall.mpr (by linarith [ccDist_triangle 0 x z, mem_ccBall.mp hz])
  have hBN_sub : ccBall (jseq N : ℝ × ℝ × ℝ) (whitneyRad (jseq N)) ⊆
      ccBall x (3 * whitneyRad (jseq N)) := fun q hq ↦ by
    have htN := htseq_mono N le_rfl
    have hpx : ccDist (p (tseq N)) x = d - tseq N := by
      simpa [d, hpd] using hpdist (tseq N) d htN.1 htN.2 le_rfl
    have hd_gap : d - tseq N < (1 - tseq N) / 2000 := by
      dsimp only [tseq] at hN_gt ⊢; rw [pow_succ] at hN_gt; linarith
    have hxj : ccDist x (jseq N : ℝ × ℝ × ℝ) < 2 * whitneyRad (jseq N) := by
      rw [ccDist_comm]
      linarith [ccDist_triangle (jseq N : ℝ × ℝ × ℝ) (p (tseq N)) x,
        mem_ccBall.mp (hjseq_cov N le_rfl), (hcomp_k N le_rfl).2]
    exact mem_ccBall.mpr (by linarith [ccDist_triangle x (jseq N : ℝ × ℝ × ℝ) q, mem_ccBall.mp hq])
  have htail := dyadic_tail_pointwise_bound hu hrN rfl (by linarith) h37rx_sub hBN_sub
  rw [abs_sub_comm (u x)]
  exact (ofReal_abs_sub_le_add _ (bAvg u (jseq N) (whitneyRad (jseq N))) _).trans
    (add_le_add hchain htail)

private lemma whitney_chain_integral_le {J : Set (ℝ × ℝ × ℝ)} (hJsub : J ⊆ ccBall 0 1)
    (hJcount : J.Countable) (hJdisj : J.PairwiseDisjoint (fun j ↦ ccBall j (whitneyRad j / 5)))
    {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {S : Set (ℝ × ℝ × ℝ)} :
    let ω := volume (ccBall 0 1)
    let G : J → ℝ≥0∞ := fun j ↦
      ω⁻¹ * ENNReal.ofReal (10 ^ 8) * ENNReal.ofReal ((whitneyRad j)⁻¹ ^ 3) *
        ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume
    ∫⁻ x in S, (∑' j : J, (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator
        (fun _ ↦ G j) x) ∂volume ≤
      ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3 * 2125 ^ 4) *
        (volume S) ^ ((1 : ℝ) / 4) * ∫⁻ z in ccBall 0 1, F z ∂volume := by
  intro ω G; have : Countable J := hJcount.to_subtype
  rw [lintegral_tsum fun j : J ↦
    (measurable_const.indicator (isOpen_ccBall _ _).measurableSet).aemeasurable]
  have hterm_j : ∀ j : J,
      ∫⁻ x in S, (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator (fun _ ↦ G j) x ∂volume ≤
      ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3) *
        (volume S) ^ ((1 : ℝ) / 4) *
        ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume := fun j ↦ by
    rw [lintegral_indicator (isOpen_ccBall _ _).measurableSet,
      Measure.restrict_restrict (isOpen_ccBall _ _).measurableSet, setLIntegral_const]
    have hmin : volume (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j) ∩ S) ≤
        (volume S) ^ ((1 : ℝ) / 4) *
          (volume (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j))) ^ ((3 : ℝ) / 4) := by
      let v := volume (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j) ∩ S)
      have hv : v = v ^ ((1 : ℝ) / 4) * v ^ ((3 : ℝ) / 4) := by
        rw [← ENNReal.rpow_add_of_nonneg ((1 : ℝ) / 4) ((3 : ℝ) / 4) (by norm_num) (by norm_num)]
        norm_num
      change v ≤ _; rw [hv]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono inter_subset_right) (by norm_num))
        (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) (by norm_num))
    have hrj : 0 < whitneyRad j := whitneyRad_pos (hJsub j.2)
    have hvol_pow : (volume (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j))) ^ ((3 : ℝ) / 4) =
        ENNReal.ofReal ((1251 : ℝ) ^ 3 * (whitneyRad j) ^ 3) * ω ^ ((3 : ℝ) / 4) := by
      rw [volume_ccBall _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ennreal_ofReal_pow4_rpow34 (by positivity), mul_pow]
    have hcancel : ENNReal.ofReal (10 ^ 8) * ENNReal.ofReal ((whitneyRad j)⁻¹ ^ 3) *
        ENNReal.ofReal ((1251 : ℝ) ^ 3 * (whitneyRad j) ^ 3) =
        ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hrj.ne']
    calc G j * volume (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j) ∩ S)
        ≤ G j * ((volume S) ^ ((1 : ℝ) / 4) *
            (ENNReal.ofReal ((1251 : ℝ) ^ 3 * (whitneyRad j) ^ 3) * ω ^ ((3 : ℝ) / 4))) := by
          rw [← hvol_pow]; exact mul_le_mul_right hmin _
      _ = ω⁻¹ * ω ^ ((3 : ℝ) / 4) *
            (ENNReal.ofReal (10 ^ 8) * ENNReal.ofReal ((whitneyRad j)⁻¹ ^ 3) *
              ENNReal.ofReal ((1251 : ℝ) ^ 3 * (whitneyRad j) ^ 3)) *
            (volume S) ^ ((1 : ℝ) / 4) *
            ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume := by
          dsimp only [G]; ring
      _ = _ := by rw [hcancel]
  have hoverlap :
      ∑' j : J, ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume ≤
        ENNReal.ofReal ((2125 : ℝ) ^ 4) * ∫⁻ z in ccBall 0 1, F z ∂volume := by
    have heq_ind : ∀ j : J,
        ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume =
        ∫⁻ z in ccBall 0 1,
          (ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
            F z ∂volume := fun j ↦ by
      have hsub_j : ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j) ⊆ ccBall 0 1 :=
        fun z hz ↦ (whitneyRad_comparable (hJsub j.2) hz).1
      rw [← lintegral_indicator (isOpen_ccBall _ _).measurableSet,
        ← lintegral_indicator (isOpen_ccBall 0 1).measurableSet]
      congr 1; ext z; by_cases hzj : z ∈ ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j)
      · simp [hzj, hsub_j hzj]
      · by_cases hz0 : z ∈ ccBall 0 1 <;> simp [hzj, hz0]
    simp_rw [heq_ind]
    rw [← lintegral_tsum (f := fun (j : J) z ↦
      (ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z * F z)
      fun j ↦ ((measurable_const.indicator (isOpen_ccBall _ _).measurableSet).mul hF).aemeasurable]
    calc _ = ∫⁻ z in ccBall 0 1,
            (∑' j : J, (ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j)).indicator
              (fun _ ↦ (1 : ℝ≥0∞)) z) * F z ∂volume := by
          congr 1; ext z; exact ENNReal.tsum_mul_right
      _ ≤ ∫⁻ z in ccBall 0 1, ENNReal.ofReal ((2125 : ℝ) ^ 4) * F z ∂volume :=
          setLIntegral_mono' (isOpen_ccBall 0 1).measurableSet fun z hz ↦
            mul_le_mul_left (whitneyCover_overlap_le hJsub hJdisj hz) _
      _ = _ := lintegral_const_mul _ hF
  have hconst : ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3) * ENNReal.ofReal ((2125 : ℝ) ^ 4) =
      ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3 * 2125 ^ 4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
  calc _ ≤ ∑' j : J, ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3) *
          (volume S) ^ ((1 : ℝ) / 4) *
          ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume := tsum_le_tsum hterm_j
    _ = ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3) *
          (volume S) ^ ((1 : ℝ) / 4) *
          ∑' j : J, ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume :=
        ENNReal.tsum_mul_left
    _ ≤ ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3) *
          (volume S) ^ ((1 : ℝ) / 4) *
          (ENNReal.ofReal ((2125 : ℝ) ^ 4) * ∫⁻ z in ccBall 0 1, F z ∂volume) :=
        mul_le_mul_right hoverlap _
    _ = _ := by rw [← hconst]; ring

private lemma dyadic_tail_integral_le {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F)
    {S : Set (ℝ × ℝ × ℝ)} (hS_top : volume S ≠ ⊤) :
    let ω := volume (ccBall 0 1)
    ∫⁻ x in S, (ω⁻¹ * ENNReal.ofReal (16 * 10 ^ 5) * ∑' k : ℕ, ENNReal.ofReal ((8 : ℝ) ^ k) *
        ∫⁻ z in ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ k), F z ∂volume) ∂volume ≤
      ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (64 * 10 ^ 5 * 37 ^ 3) *
        (volume S) ^ ((1 : ℝ) / 4) * ∫⁻ z in ccBall 0 1, F z ∂volume := by
  intro ω
  have hccDist_cont : Continuous (fun xz : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ ccDist xz.1 xz.2) :=
    (WithCCMetric.homeomorphProd.symm.continuous.comp continuous_fst).dist
      (WithCCMetric.homeomorphProd.symm.continuous.comp continuous_snd)
  let K : ℕ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun k xz ↦
    ({p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | ccDist p.1 p.2 < 37 * ((1 : ℝ) / 2) ^ k}).indicator
      (fun p ↦ F p.2) xz
  have hK_meas : ∀ k, Measurable (K k) := fun k ↦
    (hF.comp measurable_snd).indicator (isOpen_lt hccDist_cont continuous_const).measurableSet
  have hK_eq : ∀ k x,
      ∫⁻ z in ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ k), F z ∂volume =
      ∫⁻ z in ccBall 0 1, K k (x, z) ∂volume := fun k x ↦ by
    rw [inter_comm, ← Measure.restrict_restrict (isOpen_ccBall x _).measurableSet,
      ← lintegral_indicator (isOpen_ccBall x _).measurableSet]; rfl
  simp_rw [hK_eq]
  have hK_int : ∀ k, Measurable (fun x ↦ ∫⁻ z in ccBall 0 1, K k (x, z) ∂volume) :=
    fun k ↦ (hK_meas k).lintegral_prod_right' (ν := volume.restrict (ccBall 0 1))
  rw [lintegral_const_mul _ (Measurable.tsum fun k ↦ (hK_int k).const_mul _),
    lintegral_tsum (f := fun k x ↦ ENNReal.ofReal ((8 : ℝ) ^ k) *
      ∫⁻ z in ccBall 0 1, K k (x, z) ∂volume)
      fun k ↦ ((hK_int k).const_mul _).aemeasurable]
  have hswap : ∀ k : ℕ,
      ∫⁻ x in S, ENNReal.ofReal ((8 : ℝ) ^ k) * ∫⁻ z in ccBall 0 1, K k (x, z) ∂volume ∂volume =
      ∫⁻ z in ccBall 0 1, ENNReal.ofReal ((8 : ℝ) ^ k) *
        volume (S ∩ ccBall z (37 * ((1 : ℝ) / 2) ^ k)) * F z ∂volume := fun k ↦ by
    rw [lintegral_const_mul _ (hK_int k), lintegral_lintegral_swap (hK_meas k).aemeasurable,
      ← lintegral_const_mul _ ((hK_meas k).lintegral_prod_left' (μ := volume.restrict S))]
    refine setLIntegral_congr_fun (isOpen_ccBall 0 1).measurableSet fun z _ ↦ ?_
    have hsec : (fun x ↦ K k (x, z)) =
        (ccBall z (37 * ((1 : ℝ) / 2) ^ k)).indicator (fun _ ↦ F z) := by
      ext x; simp only [K, Set.indicator, Set.mem_ofPred_eq, mem_ccBall, ccDist_comm]
    rw [hsec, lintegral_indicator (isOpen_ccBall z _).measurableSet,
      Measure.restrict_restrict (isOpen_ccBall z _).measurableSet, setLIntegral_const,
      inter_comm, mul_comm (F z), mul_assoc]
  simp_rw [hswap]
  have hmeas_vol : ∀ k : ℕ, Measurable (fun z ↦ volume (S ∩ ccBall z (37 * ((1 : ℝ) / 2) ^ k))) :=
    fun k ↦ by
      have heq : (fun z ↦ volume (S ∩ ccBall z (37 * ((1 : ℝ) / 2) ^ k))) =
          fun z ↦ ∫⁻ x in S, ({p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
            ccDist p.1 p.2 < 37 * ((1 : ℝ) / 2) ^ k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z)
              ∂volume := funext fun z ↦ by
        have h1 : (fun x ↦ ({p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) |
            ccDist p.1 p.2 < 37 * ((1 : ℝ) / 2) ^ k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z)) =
            (ccBall z (37 * ((1 : ℝ) / 2) ^ k)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext x; simp only [Set.indicator, Set.mem_ofPred_eq, mem_ccBall, ccDist_comm]
        rw [h1, lintegral_indicator (isOpen_ccBall z _).measurableSet,
          Measure.restrict_restrict (isOpen_ccBall z _).measurableSet, setLIntegral_const,
          one_mul, inter_comm]
      rw [heq]
      exact (measurable_const.indicator
        (isOpen_lt hccDist_cont continuous_const).measurableSet).lintegral_prod_left'
        (μ := volume.restrict S)
  rw [← lintegral_tsum (f := fun k z ↦ ENNReal.ofReal ((8 : ℝ) ^ k) *
      volume (S ∩ ccBall z (37 * ((1 : ℝ) / 2) ^ k)) * F z)
    fun k ↦ (((hmeas_vol k).const_mul _).mul hF).aemeasurable]
  let B : ℝ≥0∞ := ENNReal.ofReal ((37 : ℝ) ^ 4) * ω
  have hB0 : B ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' volume_ccBall_unit_pos.ne').ne'
  have hBtop : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_ccBall_unit_ne_top
  have hinner_z : ∀ z : ℝ × ℝ × ℝ,
      ∑' k : ℕ, ENNReal.ofReal ((8 : ℝ) ^ k) *
        volume (S ∩ ccBall z (37 * ((1 : ℝ) / 2) ^ k)) * F z ≤
      ENNReal.ofReal 4 * (volume S) ^ ((1 : ℝ) / 4) * B ^ ((3 : ℝ) / 4) * F z := fun z ↦ by
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left ((tsum_le_tsum fun k ↦ mul_le_mul_right
      (le_min (measure_mono inter_subset_left) ((measure_mono inter_subset_right).trans_eq (by
        rw [volume_ccBall z (by positivity), mul_pow,
          show (((1 : ℝ) / 2) ^ k) ^ 4 = ((1 : ℝ) / 16) ^ k by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num,
          ENNReal.ofReal_mul (by positivity)]
        dsimp only [B]; ring))) _).trans (tsum_dyadic_min_le hS_top hB0 hBtop)) _
  have hBpow : B ^ ((3 : ℝ) / 4) = ENNReal.ofReal ((37 : ℝ) ^ 3) * ω ^ ((3 : ℝ) / 4) := by
    dsimp only [B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ennreal_ofReal_pow4_rpow34 (by norm_num)]
  have hconst : ENNReal.ofReal (16 * 10 ^ 5) * ENNReal.ofReal 4 * ENNReal.ofReal ((37 : ℝ) ^ 3) =
      ENNReal.ofReal (64 * 10 ^ 5 * 37 ^ 3) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
  calc _ ≤ ω⁻¹ * ENNReal.ofReal (16 * 10 ^ 5) *
          ∫⁻ z in ccBall 0 1, ENNReal.ofReal 4 * (volume S) ^ ((1 : ℝ) / 4) *
            B ^ ((3 : ℝ) / 4) * F z ∂volume := mul_le_mul_right (lintegral_mono hinner_z) _
    _ = ω⁻¹ * ω ^ ((3 : ℝ) / 4) *
          (ENNReal.ofReal (16 * 10 ^ 5) * ENNReal.ofReal 4 * ENNReal.ofReal ((37 : ℝ) ^ 3)) *
          (volume S) ^ ((1 : ℝ) / 4) * ∫⁻ z in ccBall 0 1, F z ∂volume := by
        rw [lintegral_const_mul _ hF, hBpow]; ring
    _ = _ := by rw [hconst]

private lemma exists_weakSobolev_whitneyBall :
    ∃ (j₀ : ℝ × ℝ × ℝ) (C₀ : ℝ), j₀ ∈ ccBall 0 1 ∧ 0 < C₀ ∧
      ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u →
      ∀ {S : Set (ℝ × ℝ × ℝ)}, MeasurableSet S → S ⊆ ccBall 0 1 →
      ∫⁻ x in S, ENNReal.ofReal |u x - bAvg u j₀ (whitneyRad j₀)| ∂volume ≤
        ENNReal.ofReal C₀ * (volume S) ^ ((1 : ℝ) / 4) *
          ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
  obtain ⟨J, hJsub, hJcount, hJdisj, hJcov⟩ := exists_whitneyCover_unitBall
  have : Countable J := hJcount.to_subtype
  obtain ⟨j₀, hj₀J, h0_mem⟩ := hJcov 0 (by simp)
  let ω := volume (ccBall 0 1)
  have hωr : 0 < ω.toReal := ENNReal.toReal_pos volume_ccBall_unit_pos.ne' volume_ccBall_unit_ne_top
  let C₀ : ℝ := (10 ^ 8 * (1251 : ℝ) ^ 3 * 2125 ^ 4 + 64 * 10 ^ 5 * 37 ^ 3) *
    (ω.toReal) ^ (-(1 : ℝ) / 4)
  refine ⟨j₀, C₀, hJsub hj₀J, mul_pos (by positivity) (Real.rpow_pos_of_pos hωr _),
    fun {u} hu {S} hS hSsub ↦ ?_⟩
  let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (horizNorm (horizGrad u z))
  have hF : Measurable F :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_horizNorm_horizGrad hu).measurable
  let G : J → ℝ≥0∞ := fun j ↦
    ω⁻¹ * ENNReal.ofReal (10 ^ 8) * ENNReal.ofReal ((whitneyRad j)⁻¹ ^ 3) *
      ∫⁻ z in ccBall (j : ℝ × ℝ × ℝ) (250 * whitneyRad j), F z ∂volume
  have hS_top : volume S ≠ ⊤ := ((measure_mono hSsub).trans_lt volume_ccBall_unit_ne_top.lt_top).ne
  have h1_meas : Measurable (fun x ↦ ∑' j : J,
      (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator (fun _ ↦ G j) x) :=
    Measurable.tsum fun j ↦ measurable_const.indicator (isOpen_ccBall _ _).measurableSet
  have hsplit : ∫⁻ x in S, ENNReal.ofReal |u x - bAvg u j₀ (whitneyRad j₀)| ∂volume ≤
      (∫⁻ x in S, (∑' j : J, (ccBall (j : ℝ × ℝ × ℝ) (1251 * whitneyRad j)).indicator
        (fun _ ↦ G j) x) ∂volume) +
      ∫⁻ x in S, (ω⁻¹ * ENNReal.ofReal (16 * 10 ^ 5) * ∑' k : ℕ, ENNReal.ofReal ((8 : ℝ) ^ k) *
        ∫⁻ z in ccBall 0 1 ∩ ccBall x (37 * ((1 : ℝ) / 2) ^ k), F z ∂volume) ∂volume := by
    rw [← lintegral_add_left h1_meas]
    exact setLIntegral_mono' hS fun x hx ↦
      whitney_pointwise_bound hJsub hJcov hj₀J h0_mem hu (hSsub hx)
  have hω_rpow : ω⁻¹ * ω ^ ((3 : ℝ) / 4) = ENNReal.ofReal ((ω.toReal) ^ (-(1 : ℝ) / 4)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (a := ω) volume_ccBall_unit_ne_top]
    rw [← ENNReal.ofReal_inv_of_pos hωr, ENNReal.ofReal_rpow_of_pos hωr,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [← Real.rpow_neg_one, ← Real.rpow_add hωr]; norm_num
  have hsum_c : ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3 * 2125 ^ 4) +
      ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (64 * 10 ^ 5 * 37 ^ 3) = ENNReal.ofReal C₀ := by
    rw [hω_rpow, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [C₀]; ring
  calc _ ≤ ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (10 ^ 8 * (1251 : ℝ) ^ 3 * 2125 ^ 4) *
          (volume S) ^ ((1 : ℝ) / 4) * ∫⁻ z in ccBall 0 1, F z ∂volume +
        ω⁻¹ * ω ^ ((3 : ℝ) / 4) * ENNReal.ofReal (64 * 10 ^ 5 * 37 ^ 3) *
          (volume S) ^ ((1 : ℝ) / 4) * ∫⁻ z in ccBall 0 1, F z ∂volume :=
        hsplit.trans (add_le_add
          (whitney_chain_integral_le hJsub hJcount hJdisj hF) (dyadic_tail_integral_le hF hS_top))
    _ = _ := by rw [← hsum_c]; ring

/-- **Weak-`L^{4/3}` Poincaré–Sobolev inequality on the unit Carnot–Carathéodory ball in `ℍ¹`**:
there exists a universal constant `C > 0` such that for every globally `C¹` function
`u : ℝ × ℝ × ℝ → ℝ` and every measurable subset `S ⊆ ccBall 0 1`,
`∫⁻_{S} |u - ⨍_{B(0, 1)} u| ≤ C * |S|^{1/4} * ∫⁻_{B(0, 1)} |∇_ℍ u|`. -/
theorem exists_weakSobolev_unitBall :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u →
      ∀ {S : Set (ℝ × ℝ × ℝ)}, MeasurableSet S → S ⊆ ccBall 0 1 →
      ∫⁻ x in S, ENNReal.ofReal |u x - ⨍ y in ccBall 0 1, u y ∂volume| ∂volume ≤
        ENNReal.ofReal C * (volume S) ^ ((1 : ℝ) / 4) *
          ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume := by
  obtain ⟨j₀, C₀, -, hC₀, hPS₀⟩ := exists_weakSobolev_whitneyBall
  refine ⟨2 * C₀, by positivity, fun {u} hu {S} hS hSsub ↦ ?_⟩
  let c₀ := bAvg u j₀ (whitneyRad j₀); let c₁ := ⨍ y in ccBall 0 1, u y ∂volume
  let ω := volume (ccBall 0 1)
  let I := ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume
  have hm0 : Measurable (fun x ↦ ENNReal.ofReal |u x - c₀|) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp (hu.continuous.measurable.sub measurable_const))
  have htri : ∫⁻ x in S, ENNReal.ofReal |u x - c₁| ∂volume ≤
      (∫⁻ x in S, ENNReal.ofReal |u x - c₀| ∂volume) + ENNReal.ofReal |c₁ - c₀| * volume S := by
    rw [← setLIntegral_const, ← lintegral_add_left hm0]
    exact setLIntegral_mono' hS fun x _ ↦ by
      simpa [abs_sub_comm c₀ c₁] using ofReal_abs_sub_le_add (u x) c₀ c₁
  have hS_pow : volume S ≤ (volume S) ^ ((1 : ℝ) / 4) * ω ^ ((3 : ℝ) / 4) := by
    have hv : volume S = (volume S) ^ ((1 : ℝ) / 4) * (volume S) ^ ((3 : ℝ) / 4) := by
      rw [← ENNReal.rpow_add_of_nonneg ((1 : ℝ) / 4) ((3 : ℝ) / 4) (by norm_num) (by norm_num)]
      norm_num
    conv_lhs => rw [hv]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hSsub) (by norm_num)) _
  have hω_cancel : ω⁻¹ * ω ^ ((1 : ℝ) / 4) * ω ^ ((3 : ℝ) / 4) = 1 := by
    rw [mul_assoc,
      ← ENNReal.rpow_add_of_nonneg ((1 : ℝ) / 4) ((3 : ℝ) / 4) (by norm_num) (by norm_num)]
    norm_num; exact ENNReal.inv_mul_cancel volume_ccBall_unit_pos.ne' volume_ccBall_unit_ne_top
  have hshift : ENNReal.ofReal |c₁ - c₀| * volume S ≤
      ENNReal.ofReal C₀ * (volume S) ^ ((1 : ℝ) / 4) * I :=
    calc ENNReal.ofReal |c₁ - c₀| * volume S
        ≤ (ω⁻¹ * (ENNReal.ofReal C₀ * ω ^ ((1 : ℝ) / 4) * I)) *
            ((volume S) ^ ((1 : ℝ) / 4) * ω ^ ((3 : ℝ) / 4)) :=
          mul_le_mul' ((ofReal_abs_setAverage_sub_const_le hu.continuous 0 zero_lt_one c₀).trans
            (mul_le_mul_right (hPS₀ hu (isOpen_ccBall 0 1).measurableSet subset_rfl) _)) hS_pow
      _ = (ω⁻¹ * ω ^ ((1 : ℝ) / 4) * ω ^ ((3 : ℝ) / 4)) *
            (ENNReal.ofReal C₀ * (volume S) ^ ((1 : ℝ) / 4) * I) := by ring
      _ = _ := by rw [hω_cancel, one_mul]
  calc ∫⁻ x in S, ENNReal.ofReal |u x - c₁| ∂volume
      ≤ ENNReal.ofReal C₀ * (volume S) ^ ((1 : ℝ) / 4) * I +
          ENNReal.ofReal C₀ * (volume S) ^ ((1 : ℝ) / 4) * I :=
        htri.trans (add_le_add (hPS₀ hu hS hSsub) hshift)
    _ = ENNReal.ofReal (2 * C₀) * (volume S) ^ ((1 : ℝ) / 4) * I := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC₀.le hC₀.le, two_mul]

end WhitneyChain

end Heisenberg

end
