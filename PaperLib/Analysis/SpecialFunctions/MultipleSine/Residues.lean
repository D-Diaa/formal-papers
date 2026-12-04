module

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Analysis.SpecialFunctions.MultipleSine.Contour

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Higher-Moment Rank-1 Residue Evaluation for Multiple-Sine Contours

Evaluates all higher-moment rank-1 shifted tilted-line contour integrals
`∫ exp (z * s) / (exp (ω * s) - 1) * s ^ (2 * g - 3) ds` (`g : ℕ`) in closed form in terms of
`Complex.polylog (3 - 2 * g) (exp (2 * π * I * z / ω))` via Cauchy's residue theorem on growing
horizontal strips, under standard Lean axioms.

## Main declarations

- `MultipleSine.shiftedLineIntegral_rankOne_zpow`:
  all-orders rank-1 higher-moment residue evaluation in terms of `Complex.polylog`
- `MultipleSine.shiftedLineIntegral_multiSineKernel_one`:
  rank-1 specialization evaluating `shiftedLineIntegral (multiSineKernel z ![ω]) φ δ` as
  `-Complex.log (1 - exp (2 * π * I * z / ω))`
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace MultipleSine

private lemma re_mul_line (a : ℂ) (φ x y : ℝ) :
    (a * (Complex.exp ((φ : ℂ) * Complex.I) * ((x : ℂ) + (y : ℂ) * Complex.I))).re =
      (a * Complex.exp ((φ : ℂ) * Complex.I)).re * x -
      (a * Complex.exp ((φ : ℂ) * Complex.I)).im * y := by
  rw [← mul_assoc]; simp [Complex.mul_re]

private lemma norm_mul_exp_I (a : ℂ) (φ : ℝ) :
    ‖a * Complex.exp ((φ : ℂ) * Complex.I)‖ = ‖a‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun x : ℝ ↦ Real.exp (-η * |x|)) volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-η * |x|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-η * |x|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic hη 0).congr_fun
      (fun x hx ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

private lemma integrable_pow_mul_exp_neg_abs {η : ℝ} (hη : 0 < η) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (|x| + 1) ^ m * Real.exp (-η * |x|)) volume := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-(η / 2) * |x|)) volume :=
    integrable_exp_neg_mul_abs (half_pos hη)
  set K : ℝ := ((m.factorial : ℝ) * (2 / η) ^ m) * Real.exp (η / 2)
  have hcont : Continuous (fun x : ℝ ↦ (|x| + 1) ^ m * Real.exp (-η * |x|)) := by fun_prop
  refine (h0.const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ (η / 2) * (|x| + 1) := by positivity
  have hpow : ((η / 2) * (|x| + 1)) ^ m / (m.factorial : ℝ) ≤ Real.exp ((η / 2) * (|x| + 1)) :=
    Real.pow_div_factorial_le_exp _ hnn m
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hbd : (|x| + 1) ^ m ≤
      (m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1)) := by
    have hmul : ((η / 2) * (|x| + 1)) ^ m ≤ (m.factorial : ℝ) * Real.exp ((η / 2) * (|x| + 1)) :=
      ((div_le_iff₀ hfac).mp hpow).trans_eq (mul_comm _ _)
    rw [mul_pow] at hmul
    have hinv : (2 / η) ^ m * (η / 2) ^ m = 1 := by
      rw [← mul_pow]; field_simp [hη.ne']; simp
    calc (|x| + 1) ^ m = ((2 / η) ^ m * (η / 2) ^ m) * (|x| + 1) ^ m := by rw [hinv, one_mul]
      _ = (2 / η) ^ m * ((η / 2) ^ m * (|x| + 1) ^ m) := by ring
      _ ≤ (2 / η) ^ m * ((m.factorial : ℝ) * Real.exp ((η / 2) * (|x| + 1))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1)) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (|x| + 1) ^ m * Real.exp (-η * |x|)
      ≤ ((m.factorial : ℝ) * (2 / η) ^ m * Real.exp ((η / 2) * (|x| + 1))) *
          Real.exp (-η * |x|) := mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
    _ = K * Real.exp (-(η / 2) * |x|) := by
        dsimp only [K]
        rw [mul_assoc _ _ (Real.exp (-η * |x|)), mul_assoc _ (Real.exp _) (Real.exp _),
          ← Real.exp_add, show η / 2 * (|x| + 1) + -η * |x| = η / 2 + -(η / 2) * |x| by ring,
          Real.exp_add]

/-! ### Higher-Moment Rank-1 Residue Theorem -/

private noncomputable def rankOneF (z ω : ℂ) (φ : ℝ) (m : ℤ) (w : ℂ) : ℂ :=
  Complex.exp (z * (Complex.exp ((φ : ℂ) * Complex.I) * w)) /
      (Complex.exp (ω * (Complex.exp ((φ : ℂ) * Complex.I) * w)) - 1) *
    (Complex.exp ((φ : ℂ) * Complex.I) * w) ^ m *
    Complex.exp ((φ : ℂ) * Complex.I)

private noncomputable def rankOneWp (ω : ℂ) (φ : ℝ) (k : ℕ) : ℂ :=
  ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) /
    (ω * Complex.exp ((φ : ℂ) * Complex.I))

private noncomputable def rankOneYN (ω : ℂ) (φ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) + 1 / 2) * poleHeight ω φ

private lemma rankOneWp_im {ω : ℂ} {φ : ℝ}
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) (k : ℕ) :
    (rankOneWp ω φ k).im = ((k + 1 : ℕ) : ℝ) * poleHeight ω φ := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  have hα_ne : α ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at hω)
  have h1 : Complex.exp (ω * (eφ * rankOneWp ω φ k)) = 1 := by
    have hmul : ω * (eφ * rankOneWp ω φ k) =
        ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [rankOneWp]
      rw [← mul_assoc]
      exact mul_div_cancel₀ _ hα_ne
    rw [hmul, Complex.exp_eq_one_iff]
    exact ⟨(k + 1 : ℕ), by push_cast; rfl⟩
  obtain ⟨j, hjw, hjim⟩ := exp_mul_line_eq_one_iff_im hω h1
  have hmul1 : α * rankOneWp ω φ k = ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) :=
    mul_div_cancel₀ _ hα_ne
  have hmul2 : α * rankOneWp ω φ k = (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hjw]; exact mul_div_cancel₀ _ hα_ne
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hjk : (j : ℂ) = ((k + 1 : ℕ) : ℂ) :=
    mul_right_cancel₀ h2pi_ne (hmul2.symm.trans hmul1)
  have hjr : (j : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    have := congrArg Complex.re hjk; simpa using this
  rw [hjim, hjr]

private lemma rankOne_res_lim {z ω : ℂ} {φ : ℝ} (m : ℤ) (hω_ne : ω ≠ 0)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) (k : ℕ) :
    Tendsto (fun w : ℂ ↦ (w - rankOneWp ω φ k) * rankOneF z ω φ m w)
      (𝓝[≠] (rankOneWp ω φ k))
      (𝓝 (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω) ^ (k + 1) *
        (((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / ω) ^ m / ω)) := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)
  have hα_ne : α ≠ 0 := mul_ne_zero hω_ne (Complex.exp_ne_zero _)
  have hH_pos : 0 < poleHeight ω φ := poleHeight_pos hω
  have hα_exp : Complex.exp (α * rankOneWp ω φ k) = 1 := by
    rw [show α * rankOneWp ω φ k = ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) from
      mul_div_cancel₀ _ hα_ne, Complex.exp_eq_one_iff]
    exact ⟨(k + 1 : ℕ), by push_cast; rfl⟩
  have hslope : Tendsto (fun w : ℂ ↦ (Complex.exp (α * w) - 1) / (w - rankOneWp ω φ k))
      (𝓝[≠] (rankOneWp ω φ k)) (𝓝 α) := by
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (α * w))
        (Complex.exp (α * rankOneWp ω φ k) * α) (rankOneWp ω φ k) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ α * w) α (rankOneWp ω φ k) := by
        simpa using (hasDerivAt_id (rankOneWp ω φ k)).const_mul α
      exact (Complex.hasDerivAt_exp (α * rankOneWp ω φ k)).comp (rankOneWp ω φ k) h1
    rw [hα_exp, one_mul] at hd
    refine hd.tendsto_slope.congr fun w ↦ ?_
    simp [slope, vsub_eq_sub, hα_exp, div_eq_inv_mul]
  have hinv_slope : Tendsto (fun w : ℂ ↦ (w - rankOneWp ω φ k) / (Complex.exp (α * w) - 1))
      (𝓝[≠] (rankOneWp ω φ k)) (𝓝 α⁻¹) :=
    (hslope.inv₀ hα_ne).congr fun w ↦ by rw [inv_div]
  have hwp_ne : eφ * rankOneWp ω φ k ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    have him_k : 0 < (rankOneWp ω φ k).im := by
      rw [rankOneWp_im hω k]; positivity
    intro h0
    rw [h0, Complex.zero_im] at him_k
    exact lt_irrefl 0 him_k
  have hnum_t : Tendsto (fun w : ℂ ↦ Complex.exp (z * (eφ * w)) * (eφ * w) ^ m * eφ)
      (𝓝[≠] (rankOneWp ω φ k))
      (𝓝 (Complex.exp (z * (eφ * rankOneWp ω φ k)) * (eφ * rankOneWp ω φ k) ^ m * eφ)) := by
    have hc : ContinuousAt (fun w : ℂ ↦ Complex.exp (z * (eφ * w)) * (eφ * w) ^ m * eφ)
        (rankOneWp ω φ k) :=
      (((by fun_prop : ContinuousAt (fun w : ℂ ↦ Complex.exp (z * (eφ * w)))
          (rankOneWp ω φ k)).mul
        ((continuousAt_const.mul continuousAt_id).zpow₀ m (Or.inl hwp_ne))).mul
        continuousAt_const)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hinv_slope.mul hnum_t
  have heval_eq : α⁻¹ * (Complex.exp (z * (eφ * rankOneWp ω φ k)) *
      (eφ * rankOneWp ω φ k) ^ m * eφ) =
      q ^ (k + 1) * (((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / ω) ^ m / ω := by
    have heφ_wp : eφ * rankOneWp ω φ k =
        ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / ω := by
      dsimp only [rankOneWp, α]
      rw [mul_div_assoc', mul_comm ω eφ, div_mul_eq_div_div,
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hexp_q : Complex.exp (z * (eφ * rankOneWp ω φ k)) = q ^ (k + 1) := by
      rw [heφ_wp]; dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_q, heφ_wp]
    dsimp only [α]
    have heφ_ne : eφ ≠ 0 := Complex.exp_ne_zero _
    field_simp [hω_ne, heφ_ne]
  rw [heval_eq] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun w _ ↦ ?_)
  dsimp only [rankOneF]
  rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl, show α = ω * eφ from rfl,
    ← mul_assoc ω eφ w]
  ring

private lemma rankOne_shift_alg {ω : ℂ} {φ : ℝ} (hω_ne : ω ≠ 0)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) (N : ℕ) (t : ℝ) :
    let α := ω * Complex.exp ((φ : ℂ) * Complex.I)
    let shift : ℝ := rankOneYN ω φ N * (α.im / α.re)
    α * (((t + shift : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I) =
      α * (t : ℂ) + ((((2 * N + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
  set α : ℂ := ω * Complex.exp ((φ : ℂ) * Complex.I)
  have hα_re : 0 < α.re := hω
  dsimp only
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_add, add_zero, sub_zero]
    field_simp [hα_re.ne']; ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
      add_zero, sub_zero]
    have hH_mul : poleHeight ω φ * (α.re ^ 2 + α.im ^ 2) / α.re = 2 * Real.pi := by
      have hnsq : α.re ^ 2 + α.im ^ 2 = ‖ω‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul_exp_I]
      rw [hnsq, show poleHeight ω φ = 2 * Real.pi * α.re / ‖ω‖ ^ 2 from poleHeight_def ω φ]
      have hω0 : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω_ne)
      field_simp [hα_re.ne', hω0]
    dsimp only [rankOneYN]
    have h2N : (((2 * N + 1 : ℕ) : ℝ) * Real.pi) = ((N : ℝ) + 1 / 2) * (2 * Real.pi) := by
      push_cast; ring
    rw [h2N, ← hH_mul]
    field_simp [hα_re.ne']; ring

private lemma rankOne_exp_top {ω : ℂ} {φ : ℝ} (hω_ne : ω ≠ 0)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) (N : ℕ) (t : ℝ) :
    let α := ω * Complex.exp ((φ : ℂ) * Complex.I)
    Complex.exp (α * (((t + rankOneYN ω φ N * (α.im / α.re) : ℝ) : ℂ) +
        (rankOneYN ω φ N : ℂ) * Complex.I)) =
      -Complex.exp (α * (t : ℂ)) := by
  dsimp only
  rw [rankOne_shift_alg hω_ne hω N t, Complex.exp_add]
  have hodd : Complex.exp (((((2 * N + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    have h1 : (((((2 * N + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
        (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
    have h2 : Complex.exp ((N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.mpr ⟨N, by push_cast; rfl⟩
    rw [h2, one_mul]
  rw [hodd, mul_neg_one]

private lemma rankOne_top_lb {ω : ℂ} {φ : ℝ} (hω_ne : ω ≠ 0)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) :
    ∃ c > 0, ∀ t : ℝ,
      c * max 1 (Real.exp ((ω * Complex.exp ((φ : ℂ) * Complex.I)).re * t)) ≤
        ‖-Complex.exp ((ω * Complex.exp ((φ : ℂ) * Complex.I)) * (t : ℂ)) - 1‖ := by
  set α : ℂ := ω * Complex.exp ((φ : ℂ) * Complex.I)
  have hH_pos : 0 < poleHeight ω φ := poleHeight_pos hω
  have hav : ∀ t : ℝ, Complex.exp (ω * (Complex.exp ((φ : ℂ) * Complex.I) *
      ((t : ℂ) + ((poleHeight ω φ / 2 : ℝ) : ℂ) * Complex.I))) - 1 ≠ 0 :=
    fun t ↦ exp_mul_line_ne_one hω (by simpa using half_pos hH_pos) (by simp; linarith)
  obtain ⟨c, hc_pos, hbd⟩ := exists_pos_lower_bound_exp_sub_one_compact (ω := ω)
    (S := {(φ, poleHeight ω φ / 2)}) isCompact_singleton (singleton_nonempty _)
    (fun p hp ↦ by rcases hp with rfl; exact hω)
    (fun p hp t ↦ by rcases hp with rfl; exact hav t)
  have hy0 : rankOneYN ω φ 0 = poleHeight ω φ / 2 := by dsimp only [rankOneYN]; ring
  set sh0 : ℝ := (poleHeight ω φ / 2) * (α.im / α.re)
  refine ⟨c * min 1 (Real.exp (α.re * sh0)),
    mul_pos hc_pos (lt_min zero_lt_one (Real.exp_pos _)), fun t ↦ ?_⟩
  have h0 := hbd (φ, poleHeight ω φ / 2) rfl (t + sh0)
  have heq0 : Complex.exp (ω * (Complex.exp ((φ : ℂ) * Complex.I) *
      (((t + sh0 : ℝ) : ℂ) + ((poleHeight ω φ / 2 : ℝ) : ℂ) * Complex.I))) =
      -Complex.exp (α * (t : ℂ)) := by
    have := rankOne_exp_top hω_ne hω 0 t
    rw [hy0] at this
    simpa [α, sh0, mul_assoc] using this
  rw [heq0] at h0
  have hmax_le : min 1 (Real.exp (α.re * sh0)) * max 1 (Real.exp (α.re * t)) ≤
      max 1 (Real.exp (α.re * (t + sh0))) := by
    have hnn : 0 ≤ min 1 (Real.exp (α.re * sh0)) := le_min zero_le_one (Real.exp_pos _).le
    rw [mul_max_of_nonneg _ _ hnn]
    refine max_le
      (le_trans ((mul_one _).trans_le (min_le_left _ _)) (le_max_left _ _))
      (le_trans ?_ (le_max_right _ _))
    calc min 1 (Real.exp (α.re * sh0)) * Real.exp (α.re * t)
        ≤ Real.exp (α.re * sh0) * Real.exp (α.re * t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = Real.exp (α.re * (t + sh0)) := by rw [← Real.exp_add]; congr 1; ring
  calc c * min 1 (Real.exp (α.re * sh0)) * max 1 (Real.exp (α.re * t))
      = c * (min 1 (Real.exp (α.re * sh0)) * max 1 (Real.exp (α.re * t))) := by ring
    _ ≤ c * max 1 (Real.exp (α.re * (t + sh0))) := mul_le_mul_of_nonneg_left hmax_le hc_pos.le
    _ ≤ ‖-Complex.exp (α * (t : ℂ)) - 1‖ := h0

private lemma rankOne_re_z_top {z ω : ℂ} {φ : ℝ} (hω_ne : ω ≠ 0)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re) (N : ℕ) (t : ℝ) :
    let eφ := Complex.exp ((φ : ℂ) * Complex.I)
    let α := ω * eφ
    (z * (eφ * (((t + rankOneYN ω φ N * (α.im / α.re) : ℝ) : ℂ) +
        (rankOneYN ω φ N : ℂ) * Complex.I))).re =
      (z * eφ).re * t - (((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  have hmul : z * (eφ * (((t + rankOneYN ω φ N * (α.im / α.re) : ℝ) : ℂ) +
      (rankOneYN ω φ N : ℂ) * Complex.I)) =
      (z / ω) * (α * (((t + rankOneYN ω φ N * (α.im / α.re) : ℝ) : ℂ) +
        (rankOneYN ω φ N : ℂ) * Complex.I)) := by
    dsimp only [α]; field_simp [hω_ne]
  dsimp only
  rw [hmul, rankOne_shift_alg hω_ne hω N t, mul_add, Complex.add_re]
  have h1 : ((z / ω) * (α * (t : ℂ))).re = (z * eφ).re * t := by
    have h1' : (z / ω) * (α * (t : ℂ)) = (z * eφ) * (t : ℂ) := by
      dsimp only [α]; field_simp [hω_ne]
    rw [h1']; simp [Complex.mul_re]
  have h2 : ((z / ω) * (((((2 * N + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I)).re =
      -((((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) := by
    simp [Complex.mul_re]; ring
  rw [h1, h2]; ring

private lemma rankOne_exp_ratio_bound (z ω : ℂ) (φ t : ℝ) :
    let eφ := Complex.exp ((φ : ℂ) * Complex.I)
    let α := ω * eφ
    let η := min (z * eφ).re (α.re - (z * eφ).re)
    Real.exp ((z * eφ).re * t) / max 1 (Real.exp (α.re * t)) ≤ Real.exp (-η * |t|) := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set η : ℝ := min (z * eφ).re (α.re - (z * eφ).re)
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  by_cases ht : 0 ≤ t
  · calc Real.exp ((z * eφ).re * t)
        = Real.exp (-(α.re - (z * eφ).re) * t) * Real.exp (α.re * t) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-η * |t|) * Real.exp (α.re * t) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          rw [abs_of_nonneg ht]
          have hm : η ≤ α.re - (z * eφ).re := min_le_right _ _
          exact mul_le_mul_of_nonneg_right (by linarith) ht
      _ ≤ Real.exp (-η * |t|) * max 1 (Real.exp (α.re * t)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  · push Not at ht
    calc Real.exp ((z * eφ).re * t)
        ≤ Real.exp (-η * |t|) := by
          refine Real.exp_le_exp.mpr ?_; rw [abs_of_neg ht]
          have hm : η ≤ (z * eφ).re := min_le_left _ _
          have := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ -t by linarith)
          linarith
      _ = Real.exp (-η * |t|) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-η * |t|) * max 1 (Real.exp (α.re * t)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le

private lemma rankOne_zpow_bound {s : ℂ} {m : ℤ} {a b R : ℝ}
    (ha0 : 0 < a) (ha_le : a ≤ ‖s‖) (hs_le : ‖s‖ ≤ b * (R + 1)) (hR0 : 0 ≤ R) :
    ‖s ^ m‖ ≤ max (b ^ m.natAbs) (a⁻¹ ^ m.natAbs) * (R + 1) ^ m.natAbs := by
  set p : ℕ := m.natAbs
  rw [norm_zpow]
  rcases Int.natAbs_eq m with hm | hm
  · rw [hm, zpow_natCast]
    calc ‖s‖ ^ p ≤ (b * (R + 1)) ^ p := pow_le_pow_left₀ (norm_nonneg _) hs_le p
      _ = b ^ p * (R + 1) ^ p := mul_pow _ _ _
      _ ≤ max (b ^ p) (a⁻¹ ^ p) * (R + 1) ^ p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [hm, zpow_neg, zpow_natCast, ← inv_pow]
    have h1 : ‖s‖⁻¹ ^ p ≤ a⁻¹ ^ p :=
      pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ ha0 ha_le) p
    have h2 : (1 : ℝ) ≤ (R + 1) ^ p := one_le_pow₀ (by linarith)
    calc ‖s‖⁻¹ ^ p ≤ a⁻¹ ^ p * 1 := by linarith
      _ ≤ max (b ^ p) (a⁻¹ ^ p) * (R + 1) ^ p :=
          mul_le_mul (le_max_right _ _) h2 zero_le_one
            (le_trans (by positivity) (le_max_right _ _))

private lemma rankOne_integrable_top {z ω : ℂ} {φ : ℝ} (m : ℤ)
    (hω_ne : ω ≠ 0) (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    {c_top : ℝ} (hctop_pos : 0 < c_top)
    (htop_bd : ∀ t : ℝ, c_top * max 1 (Real.exp ((ω * Complex.exp ((φ : ℂ) * Complex.I)).re * t)) ≤
      ‖-Complex.exp ((ω * Complex.exp ((φ : ℂ) * Complex.I)) * (t : ℂ)) - 1‖)
    (N : ℕ) :
    Integrable (fun x : ℝ ↦ rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I))
      volume := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set η : ℝ := min (z * eφ).re (α.re - (z * eφ).re)
  have hη_pos : 0 < η := lt_min hz0 (sub_pos.mpr hz1)
  have hyN_pos : 0 < rankOneYN ω φ N := by
    have := poleHeight_pos hω; dsimp only [rankOneYN]; positivity
  set sh : ℝ := rankOneYN ω φ N * (α.im / α.re)
  suffices hsh : Integrable (fun t : ℝ ↦
      rankOneF z ω φ m (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) volume by
    exact (hsh.comp_sub_right sh).congr (Eventually.of_forall fun x ↦ by simp [sub_add_cancel])
  have hcont : Continuous (fun t : ℝ ↦
      rankOneF z ω φ m (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hden_ne : Complex.exp
        (ω * (eφ * (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I))) - 1 ≠ 0 := by
      have heq := rankOne_exp_top hω_ne hω N t
      rw [← mul_assoc ω eφ, show ω * eφ = α from rfl, heq]
      intro h0
      have hpos : 0 < c_top * max 1 (Real.exp (α.re * t)) :=
        mul_pos hctop_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hbd := htop_bd t
      rw [h0, norm_zero] at hbd
      linarith
    have hs_ne : eφ * (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
        have him := congrArg Complex.im h0; simp at him; linarith
    dsimp only [rankOneF]
    rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl]
    have h1 : ContinuousAt (fun u : ℝ ↦ Complex.exp (z * (eφ * (((u + sh : ℝ) : ℂ) +
        (rankOneYN ω φ N : ℂ) * Complex.I)))) t := by fun_prop
    have h2 : ContinuousAt (fun u : ℝ ↦ Complex.exp (ω * (eφ * (((u + sh : ℝ) : ℂ) +
        (rankOneYN ω φ N : ℂ) * Complex.I))) - 1) t := by fun_prop
    have h3 : ContinuousAt (fun u : ℝ ↦ (eφ * (((u + sh : ℝ) : ℂ) +
        (rankOneYN ω φ N : ℂ) * Complex.I)) ^ m) t :=
      ContinuousAt.zpow₀ (by fun_prop) m (Or.inl hs_ne)
    exact (((h1.div h2 hden_ne).mul h3).mul continuousAt_const)
  set p : ℕ := m.natAbs
  set rN : ℝ := max 1 (|sh| + rankOneYN ω φ N)
  set CN : ℝ := (Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top) *
    max (rN ^ p) ((rankOneYN ω φ N)⁻¹ ^ p)
  refine ((integrable_pow_mul_exp_neg_abs hη_pos p).const_mul CN).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := eφ * (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)
  have hsn : ‖s‖ = ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖ := by
    dsimp only [s, eφ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs_ge : rankOneYN ω φ N ≤ ‖s‖ := by
    rw [hsn]
    calc rankOneYN ω φ N ≤ |rankOneYN ω φ N| := le_abs_self _
      _ = |(((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖ :=
          Complex.abs_im_le_norm _
  have hs_le : ‖s‖ ≤ rN * (|t| + 1) := by
    rw [hsn]
    have h1 : ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖ ≤
        |t| + (|sh| + rankOneYN ω φ N) := by
      calc ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖
          ≤ |t + sh| + |rankOneYN ω φ N| := (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I,
              mul_one, Real.norm_eq_abs, Real.norm_eq_abs])
        _ ≤ (|t| + |sh|) + rankOneYN ω φ N := by
            rw [abs_of_pos hyN_pos]; linarith [abs_add_le t sh]
        _ = |t| + (|sh| + rankOneYN ω φ N) := by ring
    have h2 : |t| ≤ rN * |t| := le_mul_of_one_le_left (abs_nonneg t) (le_max_left _ _)
    linarith [le_max_right (1 : ℝ) (|sh| + rankOneYN ω φ N)]
  have hzpow_bd := rankOne_zpow_bound (m := m) hyN_pos hs_ge hs_le (abs_nonneg t)
  have hexp_ratio := rankOne_exp_ratio_bound z ω φ t
  dsimp only [rankOneF]
  rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl, norm_mul, norm_mul, norm_div,
    Complex.norm_exp, show ‖eφ‖ = 1 from Complex.norm_exp_ofReal_mul_I φ, mul_one,
    ← mul_assoc ω eφ, show ω * eφ = α from rfl, rankOne_exp_top hω_ne hω N t,
    rankOne_re_z_top hω_ne hω N t,
    show (z * eφ).re * t - (((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im =
      -(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im + (z * eφ).re * t by ring, Real.exp_add]
  have hden_pos : 0 < c_top * max 1 (Real.exp (α.re * t)) :=
    mul_pos hctop_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hfrac : Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
        Real.exp ((z * eφ).re * t) / ‖-Complex.exp (α * (t : ℂ)) - 1‖ ≤
      Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
        Real.exp (-η * |t|) := by
    calc Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
            Real.exp ((z * eφ).re * t) / ‖-Complex.exp (α * (t : ℂ)) - 1‖
        ≤ Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
            Real.exp ((z * eφ).re * t) / (c_top * max 1 (Real.exp (α.re * t))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos (htop_bd t)
      _ = Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
            (Real.exp ((z * eφ).re * t) / max 1 (Real.exp (α.re * t))) := by ring
      _ ≤ Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
            Real.exp (-η * |t|) := mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
  calc Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
          Real.exp ((z * eφ).re * t) / ‖-Complex.exp (α * (t : ℂ)) - 1‖ * ‖s ^ m‖
      ≤ (Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
          Real.exp (-η * |t|)) * (max (rN ^ p) ((rankOneYN ω φ N)⁻¹ ^ p) * (|t| + 1) ^ p) :=
        mul_le_mul hfrac hzpow_bd (norm_nonneg _) (by positivity)
    _ = CN * ((|t| + 1) ^ p * Real.exp (-η * |t|)) := by dsimp only [CN]; ring

private lemma rankOne_integrable_bot {z ω : ℂ} {φ δ : ℝ} (m : ℤ)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω φ) :
    Integrable (fun x : ℝ ↦ rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I)) volume := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set η : ℝ := min (z * eφ).re (α.re - (z * eφ).re)
  have hη_pos : 0 < η := lt_min hz0 (sub_pos.mpr hz1)
  obtain ⟨cδ, hcδ_pos, hδ_bd⟩ := exists_pos_lower_bound_exp_sub_one_compact (ω := ω)
    (S := {(φ, δ)}) isCompact_singleton (singleton_nonempty _)
    (fun p hp ↦ by rcases hp with rfl; exact hω)
    (fun p hp x ↦ by
      rcases hp with rfl; exact exp_mul_line_ne_one hω (by simpa using hδ0) (by simpa using hδ1))
  have hcont : Continuous (fun x : ℝ ↦ rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hden_ne := exp_mul_line_ne_one hω (w := (x : ℂ) + (δ : ℂ) * Complex.I)
      (by simpa using hδ0) (by simpa using hδ1)
    have hs_ne : eφ * ((x : ℂ) + (δ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
        have him := congrArg Complex.im h0; simp at him; linarith
    dsimp only [rankOneF]
    rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl]
    have h1 : ContinuousAt
        (fun u : ℝ ↦ Complex.exp (z * (eφ * ((u : ℂ) + (δ : ℂ) * Complex.I)))) x := by fun_prop
    exact (((h1.div (by fun_prop) hden_ne).mul
      (ContinuousAt.zpow₀ (by fun_prop) m (Or.inl hs_ne))).mul continuousAt_const)
  set p : ℕ := m.natAbs
  set r0 : ℝ := max 1 δ
  set C0 : ℝ := Real.exp (‖z‖ * |δ|) / cδ * max (r0 ^ p) (δ⁻¹ ^ p)
  refine ((integrable_pow_mul_exp_neg_abs hη_pos p).const_mul C0).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  set s : ℂ := eφ * ((x : ℂ) + (δ : ℂ) * Complex.I)
  have hsn : ‖s‖ = ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ := by
    dsimp only [s, eφ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs_ge : δ ≤ ‖s‖ := by
    rw [hsn]
    calc δ ≤ |δ| := le_abs_self _
      _ = |((x : ℂ) + (δ : ℂ) * Complex.I).im| := by simp
      _ ≤ ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have hs_le : ‖s‖ ≤ r0 * (|x| + 1) := by
    rw [hsn]
    have h1 : ‖(x : ℂ) + (δ : ℂ) * Complex.I‖ ≤ |x| + δ := by
      simpa [Complex.norm_real, abs_of_pos hδ0] using norm_add_le (x : ℂ) ((δ : ℂ) * Complex.I)
    have h2 : |x| ≤ r0 * |x| := le_mul_of_one_le_left (abs_nonneg x) (le_max_left _ _)
    linarith [le_max_right (1 : ℝ) δ]
  have hzpow_bd := rankOne_zpow_bound (m := m) hδ0 hs_ge hs_le (abs_nonneg x)
  have hnum_le : Real.exp (z * s).re ≤ Real.exp (‖z‖ * |δ|) * Real.exp ((z * eφ).re * x) := by
    rw [re_mul_line z φ x δ, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -((z * eφ).im * δ) ≤ |(z * eφ).im * δ| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right
      ((Complex.abs_im_le_norm _).trans_eq (norm_mul_exp_I z φ)) (abs_nonneg δ)
    linarith
  have hexp_ratio := rankOne_exp_ratio_bound z ω φ x
  dsimp only [rankOneF]
  rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl, norm_mul, norm_mul, norm_div,
    Complex.norm_exp, show ‖eφ‖ = 1 from Complex.norm_exp_ofReal_mul_I φ, mul_one]
  have hfrac : Real.exp (z * s).re / ‖Complex.exp (ω * s) - 1‖ ≤
      Real.exp (‖z‖ * |δ|) / cδ * Real.exp (-η * |x|) := by
    calc Real.exp (z * s).re / ‖Complex.exp (ω * s) - 1‖
        ≤ (Real.exp (‖z‖ * |δ|) * Real.exp ((z * eφ).re * x)) /
            (cδ * max 1 (Real.exp (α.re * x))) :=
          div_le_div₀ (by positivity) hnum_le
            (mul_pos hcδ_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
            (hδ_bd (φ, δ) rfl x)
      _ = Real.exp (‖z‖ * |δ|) / cδ *
            (Real.exp ((z * eφ).re * x) / max 1 (Real.exp (α.re * x))) := by ring
      _ ≤ Real.exp (‖z‖ * |δ|) / cδ * Real.exp (-η * |x|) :=
          mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
  calc Real.exp (z * s).re / ‖Complex.exp (ω * s) - 1‖ * ‖s ^ m‖
      ≤ (Real.exp (‖z‖ * |δ|) / cδ * Real.exp (-η * |x|)) *
          (max (r0 ^ p) (δ⁻¹ ^ p) * (|x| + 1) ^ p) :=
        mul_le_mul hfrac hzpow_bd (norm_nonneg _) (by positivity)
    _ = C0 * ((|x| + 1) ^ p * Real.exp (-η * |x|)) := by dsimp only [C0]; ring

private lemma rankOne_side_tendsto_zero {z ω : ℂ} {φ δ : ℝ} (m : ℤ)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) {N : ℕ} (hδ_lt_yN : δ < rankOneYN ω φ N)
    {R0 : ℝ} (hR0_pos : 0 < R0)
    (hM_lt : (‖ω‖ * rankOneYN ω φ N + 1) /
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re < R0)
    {σ : ℝ} (hσ : |σ| = 1) :
    Tendsto (fun R : ℝ ↦
      ∫ y in δ..rankOneYN ω φ N,
        rankOneF z ω φ m (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set η : ℝ := min (z * eφ).re (α.re - (z * eφ).re)
  have hη_pos : 0 < η := lt_min hz0 (sub_pos.mpr hz1)
  set p : ℕ := m.natAbs
  set yT : ℝ := rankOneYN ω φ N
  set M_y : ℝ := Real.exp (‖z‖ * yT)
  set c_side : ℝ := min (1 - Real.exp (-1)) (Real.exp (-‖ω‖ * yT) * (1 - Real.exp (-1)))
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hcs_pos : 0 < c_side := lt_min h1e (by positivity)
  set r_side : ℝ := max 1 yT
  set C_side : ℝ := (M_y / c_side) * max (r_side ^ p) (δ⁻¹ ^ p) * (yT - δ)
  refine squeeze_zero_norm'
    (a := fun R : ℝ ↦ C_side * ((R + 1) ^ p * Real.exp (-η * R))) ?_ ?_
  · filter_upwards [eventually_ge_atTop R0] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hR0_pos hR
    have hMR : (‖ω‖ * yT + 1) / α.re < R := lt_of_lt_of_le hM_lt hR
    have hle' : ‖∫ y in δ..yT,
        rankOneF z ω φ m (((σ * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        ((M_y / c_side) * max (r_side ^ p) (δ⁻¹ ^ p) *
          ((R + 1) ^ p * Real.exp (-η * R))) * |yT - δ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [Set.uIoc_of_le hδ_lt_yN.le] at hy
      set x : ℝ := σ * R
      have hx_abs : |x| = R := by rw [abs_mul, hσ, one_mul, abs_of_pos hR_pos]
      set s : ℂ := eφ * ((x : ℂ) + (y : ℂ) * Complex.I)
      have hsn : ‖s‖ = ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
        dsimp only [s, eφ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hs_ge : δ ≤ ‖s‖ := by
        rw [hsn]
        calc δ ≤ y := hy.1.le
          _ ≤ |y| := le_abs_self _
          _ = |((x : ℂ) + (y : ℂ) * Complex.I).im| := by simp
          _ ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
      have hs_le : ‖s‖ ≤ r_side * (R + 1) := by
        rw [hsn]
        have h1 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ R + yT := by
          have h2 : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ R + y :=
            (norm_add_le (x : ℂ) ((y : ℂ) * Complex.I)).trans_eq
              (by simp [Complex.norm_real, hx_abs, abs_of_pos (lt_trans hδ0 hy.1)])
          linarith [hy.2]
        have h2 : R ≤ r_side * R := le_mul_of_one_le_left hR_pos.le (le_max_left _ _)
        linarith [le_max_right (1 : ℝ) yT]
      have hzpow_bd := rankOne_zpow_bound (m := m) hδ0 hs_ge hs_le hR_pos.le
      have him_ω : |α.im * y| ≤ ‖ω‖ * yT := by
        rw [abs_mul, abs_of_pos (lt_trans hδ0 hy.1)]
        exact mul_le_mul ((Complex.abs_im_le_norm α).trans_eq (norm_mul_exp_I ω φ))
          hy.2 (lt_trans hδ0 hy.1).le (norm_nonneg _)
      have him_ω_ub : α.im * y ≤ ‖ω‖ * yT := (le_abs_self _).trans him_ω
      have him_ω_lb : -(‖ω‖ * yT) ≤ α.im * y := by linarith [(neg_le_abs _).trans him_ω]
      have hαM : α.re * ((‖ω‖ * yT + 1) / α.re) = ‖ω‖ * yT + 1 := mul_div_cancel₀ _ hω.ne'
      have hαR : ‖ω‖ * yT + 1 < α.re * R := by
        rw [← hαM]; exact mul_lt_mul_of_pos_left hMR hω
      have hden_lb : c_side * max 1 (Real.exp (α.re * x)) ≤ ‖Complex.exp (ω * s) - 1‖ := by
        have hre : (ω * s).re = α.re * x - α.im * y := re_mul_line ω φ x y
        rcases eq_or_eq_neg_of_abs_eq hσ with hσ1 | hσm1
        · have hxR : x = R := by dsimp only [x]; rw [hσ1, one_mul]
          have hre1 : 1 ≤ (ω * s).re := by rw [hre, hxR]; linarith
          have hlow : Real.exp (ω * s).re - 1 ≤ ‖Complex.exp (ω * s) - 1‖ := by
            have := norm_sub_norm_le (Complex.exp (ω * s)) 1
            rw [Complex.norm_exp, norm_one] at this; linarith
          rw [max_eq_right (Real.one_le_exp (by rw [hxR]; positivity))]
          have hfac : Real.exp (ω * s).re * (1 - Real.exp (-1)) ≤ Real.exp (ω * s).re - 1 := by
            have hsub : Real.exp (ω * s).re * Real.exp (-(ω * s).re) ≤
                Real.exp (ω * s).re * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hsub; linarith
          have hexp : Real.exp (-‖ω‖ * yT) * Real.exp (α.re * x) ≤ Real.exp (ω * s).re := by
            rw [← Real.exp_add, hre]; exact Real.exp_le_exp.mpr (by linarith)
          calc c_side * Real.exp (α.re * x)
              ≤ (Real.exp (-‖ω‖ * yT) * (1 - Real.exp (-1))) * Real.exp (α.re * x) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
            _ = (Real.exp (-‖ω‖ * yT) * Real.exp (α.re * x)) * (1 - Real.exp (-1)) := by ring
            _ ≤ Real.exp (ω * s).re * (1 - Real.exp (-1)) :=
                mul_le_mul_of_nonneg_right hexp h1e.le
            _ ≤ Real.exp (ω * s).re - 1 := hfac
            _ ≤ ‖Complex.exp (ω * s) - 1‖ := hlow
        · have hxR : x = -R := by dsimp only [x]; rw [hσm1, neg_one_mul]
          have hre_le : (ω * s).re ≤ -1 := by rw [hre, hxR]; linarith
          have hlow : 1 - Real.exp (ω * s).re ≤ ‖Complex.exp (ω * s) - 1‖ := by
            have := norm_sub_norm_le (1 : ℂ) (Complex.exp (ω * s))
            rw [norm_sub_rev, Complex.norm_exp, norm_one] at this; linarith
          rw [max_eq_left (Real.exp_le_one_iff.mpr (by
            rw [hxR]; exact mul_nonpos_of_nonneg_of_nonpos hω.le (neg_nonpos.mpr hR_pos.le))),
            mul_one]
          exact (min_le_left _ _).trans ((by linarith [Real.exp_le_exp.mpr hre_le] :
            1 - Real.exp (-1) ≤ 1 - Real.exp (ω * s).re).trans hlow)
      have hnum_le : Real.exp (z * s).re ≤ M_y * Real.exp ((z * eφ).re * x) := by
        rw [re_mul_line z φ x y, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : -((z * eφ).im * y) ≤ |(z * eφ).im * y| := neg_le_abs _
        rw [abs_mul, abs_of_pos (lt_trans hδ0 hy.1)] at h1
        have h2 := mul_le_mul ((Complex.abs_im_le_norm _).trans_eq (norm_mul_exp_I z φ))
          hy.2 (lt_trans hδ0 hy.1).le (norm_nonneg _)
        linarith
      have hexp_ratio : Real.exp ((z * eφ).re * x) / max 1 (Real.exp (α.re * x)) ≤
          Real.exp (-η * R) := by
        have h := rankOne_exp_ratio_bound z ω φ x
        dsimp only at h
        rwa [hx_abs] at h
      dsimp only [rankOneF]
      rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl, norm_mul, norm_mul, norm_div,
        Complex.norm_exp, show ‖eφ‖ = 1 from Complex.norm_exp_ofReal_mul_I φ, mul_one]
      have hfrac : Real.exp (z * s).re / ‖Complex.exp (ω * s) - 1‖ ≤
          (M_y / c_side) * Real.exp (-η * R) := by
        calc Real.exp (z * s).re / ‖Complex.exp (ω * s) - 1‖
            ≤ (M_y * Real.exp ((z * eφ).re * x)) / (c_side * max 1 (Real.exp (α.re * x))) :=
              div_le_div₀ (by positivity) hnum_le
                (mul_pos hcs_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hden_lb
          _ = (M_y / c_side) * (Real.exp ((z * eφ).re * x) / max 1 (Real.exp (α.re * x))) := by
              ring
          _ ≤ (M_y / c_side) * Real.exp (-η * R) :=
              mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
      calc Real.exp (z * s).re / ‖Complex.exp (ω * s) - 1‖ * ‖s ^ m‖
          ≤ ((M_y / c_side) * Real.exp (-η * R)) *
              (max (r_side ^ p) (δ⁻¹ ^ p) * (R + 1) ^ p) :=
            mul_le_mul hfrac hzpow_bd (norm_nonneg _) (by positivity)
        _ = (M_y / c_side) * max (r_side ^ p) (δ⁻¹ ^ p) *
              ((R + 1) ^ p * Real.exp (-η * R)) := by ring
    rw [abs_of_nonneg (sub_nonneg.mpr hδ_lt_yN.le)] at hle'
    linarith [show C_side * ((R + 1) ^ p * Real.exp (-η * R)) =
      (M_y / c_side) * max (r_side ^ p) (δ⁻¹ ^ p) *
        ((R + 1) ^ p * Real.exp (-η * R)) * (yT - δ) by dsimp only [C_side]; ring]
  · have hbase : Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
    have hlin : Tendsto (fun R : ℝ ↦ η * (R + 1)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hη_pos
    have hcomp := hbase.comp hlin
    have hrew : ∀ R : ℝ, (R + 1) ^ p * Real.exp (-η * R) =
        (Real.exp η / η ^ p) * ((η * (R + 1)) ^ p * Real.exp (-(η * (R + 1)))) := by
      intro R
      rw [mul_pow, show -(η * (R + 1)) = -η * R - η by ring, Real.exp_sub]
      field_simp [hη_pos.ne', (Real.exp_pos η).ne']
    simp_rw [hrew]
    simpa using (hcomp.const_mul (Real.exp η / η ^ p)).const_mul C_side

private lemma rankOne_strip_diff {z ω : ℂ} {φ δ : ℝ} (g : ℕ)
    (hω_ne : ω ≠ 0) (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω φ)
    (hF_int_bot : Integrable (fun x : ℝ ↦
      rankOneF z ω φ (2 * (g : ℤ) - 3) ((x : ℂ) + (δ : ℂ) * Complex.I)) volume)
    (hF_int_top : ∀ N : ℕ, Integrable (fun x : ℝ ↦
      rankOneF z ω φ (2 * (g : ℤ) - 3)
        ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) volume)
    {N : ℕ} (hN : 1 ≤ N) :
    let m : ℤ := 2 * (g : ℤ) - 3
    let q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)
    (∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I)) -
      (∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) =
    ∑ k ∈ Finset.range N,
      (2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2) *
        (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) ^ ((3 - 2 * (g : ℤ) : ℤ) : ℂ))) := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set H : ℝ := poleHeight ω φ
  have hH_pos : 0 < H := poleHeight_pos hω
  set m : ℤ := 2 * (g : ℤ) - 3
  set q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hδ_lt_yN : δ < rankOneYN ω φ N := by
    have hH_le : H ≤ rankOneYN ω φ N := by
      dsimp only [rankOneYN]; exact le_mul_of_one_le_left hH_pos.le (by linarith)
    exact lt_of_lt_of_le hδ1 hH_le
  set R0 : ℝ := max (1 + (‖ω‖ * rankOneYN ω φ N + 1) / α.re)
    (1 + (N : ℝ) * (2 * Real.pi * ‖α‖ / ‖ω‖ ^ 2) + 1)
  have hR0_pos : 0 < R0 := by positivity
  have hM_lt : (‖ω‖ * rankOneYN ω φ N + 1) / α.re < R0 := by
    have := le_max_left (1 + (‖ω‖ * rankOneYN ω φ N + 1) / α.re)
      (1 + (N : ℝ) * (2 * Real.pi * ‖α‖ / ‖ω‖ ^ 2) + 1)
    linarith
  have hpoles_in : ∀ k ∈ Finset.range N, ∀ R : ℝ, R0 ≤ R →
      rankOneWp ω φ k ∈ Ioo (-R) R ×ℂ Ioo δ (rankOneYN ω φ N) := by
    intro k hk R hR
    have hkN : k < N := Finset.mem_range.mp hk
    have hre_bd : |(rankOneWp ω φ k).re| ≤ (N : ℝ) * (2 * Real.pi * ‖α‖ / ‖ω‖ ^ 2) := by
      have h1 : |(rankOneWp ω φ k).re| ≤ ‖rankOneWp ω φ k‖ := Complex.abs_re_le_norm _
      have h2 : ‖rankOneWp ω φ k‖ = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) / ‖ω‖ := by
        dsimp only [rankOneWp]
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one, norm_mul_exp_I]
      have hαn : ‖α‖ = ‖ω‖ := norm_mul_exp_I ω φ
      have h3 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkN
      have h4 : 2 * Real.pi * ‖α‖ / ‖ω‖ ^ 2 = 2 * Real.pi / ‖ω‖ := by
        rw [hαn]; field_simp [norm_ne_zero_iff.mpr hω_ne]
      rw [h4]; rw [mul_div_assoc] at h2
      exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
    have hR_gt : |(rankOneWp ω φ k).re| < R := by
      have : (N : ℝ) * (2 * Real.pi * ‖α‖ / ‖ω‖ ^ 2) < R0 := by
        have := le_max_right (1 + (‖ω‖ * rankOneYN ω φ N + 1) / α.re)
          (1 + (N : ℝ) * (2 * Real.pi * ‖α‖ / ‖ω‖ ^ 2) + 1)
        linarith
      linarith
    refine ⟨abs_lt.mp hR_gt, ?_, ?_⟩
    · rw [rankOneWp_im hω k]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc δ < 1 * H := by simpa using hδ1
        _ ≤ ((k + 1 : ℕ) : ℝ) * H := mul_le_mul_of_nonneg_right hk1 hH_pos.le
    · rw [rankOneWp_im hω k]; dsimp only [rankOneYN]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkN
      exact mul_lt_mul_of_pos_right (by linarith) hH_pos
  set U : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < ((N + 1 : ℕ) : ℝ) * H}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  set S : Finset ℂ := (Finset.range N).image (rankOneWp ω φ)
  have hF_diff_U : DifferentiableOn ℂ (rankOneF z ω φ m) (U \ (S : Set ℂ)) := by
    intro w ⟨hwU, hwS⟩
    have hw_ne : eφ * w ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) fun h0 ↦ by
      have hw0 : 0 < w.im := hwU.1
      rw [h0, Complex.zero_im] at hw0
      exact lt_irrefl 0 hw0
    have hden_ne : Complex.exp (ω * (eφ * w)) - 1 ≠ 0 := by
      intro h0
      obtain ⟨k, hkw, hkim⟩ := exp_mul_line_eq_one_iff_im hω (sub_eq_zero.mp h0)
      have hk_pos : (0 : ℤ) < k := by
        have hk0 : (0 : ℝ) < (k : ℝ) :=
          pos_of_mul_pos_left (by rw [← hkim]; exact hwU.1) hH_pos.le
        exact_mod_cast hk0
      have hk_lt : k < (N + 1 : ℕ) := by
        have hkN : (k : ℝ) < ((N + 1 : ℕ) : ℝ) :=
          lt_of_mul_lt_mul_right (by rw [← hkim]; exact hwU.2) hH_pos.le
        exact_mod_cast hkN
      have hmemS : w ∈ (S : Set ℂ) := by
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨(k - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [rankOneWp]
        rw [hkw]
        congr 2
        have : (((k - 1).toNat + 1 : ℕ) : ℤ) = k := by omega
        exact_mod_cast this
      exact hwS hmemS
    change DifferentiableWithinAt ℂ
      (fun u ↦ Complex.exp (z * (eφ * u)) / (Complex.exp (ω * (eφ * u)) - 1) * (eφ * u) ^ m * eφ)
      (U \ (S : Set ℂ)) w
    have hd1 : DifferentiableAt ℂ (fun u ↦ Complex.exp (z * (eφ * u))) w := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun u ↦ Complex.exp (ω * (eφ * u)) - 1) w := by fun_prop
    have hd3 : DifferentiableAt ℂ (fun u ↦ (eφ * u) ^ m) w :=
      ((differentiableAt_const _).mul differentiableAt_id).zpow (Or.inl hw_ne)
    exact (((hd1.div hd2 hden_ne).mul hd3).mul (differentiableAt_const _)).differentiableWithinAt
  have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt (rankOneF z ω φ m) s := by
    intro s hs _
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hnhds : ∀ᶠ w in 𝓝[≠] (rankOneWp ω φ k), DifferentiableAt ℂ (rankOneF z ω φ m) w := by
      have hk_lt : ((k + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hk)
      have hU_mem : U ∈ 𝓝 (rankOneWp ω φ k) := hU_open.mem_nhds
        ⟨by rw [rankOneWp_im hω k]; positivity,
         by rw [rankOneWp_im hω k]; exact mul_lt_mul_of_pos_right hk_lt hH_pos⟩
      have hS_closed : IsClosed ((S.erase (rankOneWp ω φ k) : Finset ℂ) : Set ℂ) :=
        (Finset.finite_toSet _).isClosed
      have hnot : rankOneWp ω φ k ∉ ((S.erase (rankOneWp ω φ k) : Finset ℂ) : Set ℂ) := by simp
      have hopen2 : (((S.erase (rankOneWp ω φ k) : Finset ℂ) : Set ℂ)ᶜ) ∈
          𝓝 (rankOneWp ω φ k) :=
        hS_closed.isOpen_compl.mem_nhds hnot
      filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hU_mem hopen2),
        self_mem_nhdsWithin] with w ⟨hwU, hwnot⟩ hne
      have hw_notin_S : w ∉ (S : Set ℂ) := fun hmem ↦
        hwnot (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hmem⟩))
      have hopen_diff : IsOpen (U \ (S : Set ℂ)) := hU_open.sdiff (Finset.finite_toSet S).isClosed
      exact hF_diff_U.differentiableAt (hopen_diff.mem_nhds ⟨hwU, hw_notin_S⟩)
    exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hnhds (rankOne_res_lim m hω_ne hω k)
  have hrect_res : ∀ R : ℝ, R0 ≤ R →
      (∫ x in (-R)..R, rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I)) -
        (∫ x in (-R)..R, rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) +
        Complex.I * (∫ y in δ..rankOneYN ω φ N,
          rankOneF z ω φ m ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in δ..rankOneYN ω φ N,
          rankOneF z ω φ m ((-R : ℂ) + (y : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range N,
        (2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2) *
          (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) ^ ((3 - 2 * (g : ℤ) : ℤ) : ℂ))) := by
    intro R hR
    set z₀ : ℂ := (-R : ℂ) + (δ : ℂ) * Complex.I
    set w₀ : ℂ := (R : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I
    have hR_pos : 0 < R := lt_of_lt_of_le hR0_pos hR
    have hrect_sub : Complex.Rectangle z₀ w₀ ⊆ U := by
      intro w hw
      have him : w.im ∈ [[z₀.im, w₀.im]] := hw.2
      rw [show z₀.im = δ by simp [z₀], show w₀.im = rankOneYN ω φ N by simp [w₀],
        Set.uIcc_of_le hδ_lt_yN.le] at him
      refine ⟨lt_of_lt_of_le hδ0 him.1, lt_of_le_of_lt him.2 ?_⟩
      dsimp only [rankOneYN]
      have hlt : (N : ℝ) + 1 / 2 < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_lt_mul_of_pos_right hlt hH_pos
    have hz₀_re : z₀.re = -R := by simp [z₀]
    have hw₀_re : w₀.re = R := by simp [w₀]
    have hz₀_im : z₀.im = δ := by simp [z₀]
    have hw₀_im : w₀.im = rankOneYN ω φ N := by simp [w₀]
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (S : Set ℂ) := by
      intro t _ hmem
      obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      have hfr : rankOneWp ω φ k ∈ frontier (Complex.Rectangle z₀ w₀) :=
        hkw ▸ Complex.rectBoundary_mem_frontier t
      have hint : rankOneWp ω φ k ∈ interior (Complex.Rectangle z₀ w₀) := by
        rw [Complex.interior_rectangle (by rw [hz₀_re, hw₀_re]; linarith)
          (by rw [hz₀_im, hw₀_im]; exact hδ_lt_yN.le)]
        simpa [z₀, w₀] using hpoles_in k hk R hR
      exact Set.disjoint_left.mp disjoint_interior_frontier hint hfr
    have hres_thm :=
      TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff_U hmero
        (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
        (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
        (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    have hcont_fr : ContinuousOn (rankOneF z ω φ m) (frontier (Complex.Rectangle z₀ w₀)) :=
      fun w hw ↦ by
        have hopen_diff : IsOpen (U \ (S : Set ℂ)) := hU_open.sdiff (Finset.finite_toSet S).isClosed
        have hwU : w ∈ U := hrect_sub ((Complex.isClosed_rectangle z₀ w₀).frontier_subset hw)
        have hwS : w ∉ (S : Set ℂ) := fun hmem ↦ by
          obtain ⟨k, hk, hkw⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
          have hint : rankOneWp ω φ k ∈ interior (Complex.Rectangle z₀ w₀) := by
            rw [Complex.interior_rectangle (by rw [hz₀_re, hw₀_re]; linarith)
              (by rw [hz₀_im, hw₀_im]; exact hδ_lt_yN.le)]
            simpa [z₀, w₀] using hpoles_in k hk R hR
          exact Set.disjoint_left.mp disjoint_interior_frontier hint (hkw ▸ hw)
        exact (hF_diff_U.differentiableAt
          (hopen_diff.mem_nhds ⟨hwU, hwS⟩)).continuousAt.continuousWithinAt
    rw [Complex.integral_rectBoundary hcont_fr] at hres_thm
    have hwp_inj : Set.InjOn (rankOneWp ω φ) (Finset.range N : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      have him1 := congrArg Complex.im heq
      rw [rankOneWp_im hω k₁, rankOneWp_im hω k₂] at him1
      have : ((k₁ + 1 : ℕ) : ℝ) = ((k₂ + 1 : ℕ) : ℝ) := mul_right_cancel₀ hH_pos.ne' him1
      exact Nat.succ.inj (by exact_mod_cast this)
    rw [Finset.sum_image (fun a ha b hb h ↦ hwp_inj ha hb h), Finset.mul_sum] at hres_thm
    have hsum_eq :
        (∑ k ∈ Finset.range N,
          2 * (Real.pi : ℂ) * Complex.I *
            (TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 (rankOneWp ω φ k) *
              TauCeti.Contour.residue (rankOneF z ω φ m) (rankOneWp ω φ k))) =
        ∑ k ∈ Finset.range N,
          (2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2) *
            (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) ^ ((3 - 2 * (g : ℤ) : ℤ) : ℂ))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hwind : TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4
          (rankOneWp ω φ k) = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one
          (by simpa [z₀, w₀] using hpoles_in k hk R hR)
      have hk_lt : ((k + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hk)
      have hres_k : TauCeti.Contour.residue (rankOneF z ω φ m) (rankOneWp ω φ k) =
          q ^ (k + 1) *
            (((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / ω) ^ m / ω :=
        TauCeti.Contour.residue_eq_of_tendsto_sub_mul
          (hmero (rankOneWp ω φ k) (Finset.mem_image_of_mem (rankOneWp ω φ) hk)
            ⟨by rw [rankOneWp_im hω k]; positivity,
             by rw [rankOneWp_im hω k]; exact mul_lt_mul_of_pos_right hk_lt hH_pos⟩)
          (rankOne_res_lim m hω_ne hω k)
      rw [hwind, one_mul, hres_k]
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I / ω) ≠ 0 :=
        div_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hω_ne
      rw [mul_div_assoc ((k + 1 : ℕ) : ℂ) _ ω, mul_zpow, Complex.cpow_intCast,
        show (3 - 2 * (g : ℤ) : ℤ) = -m by dsimp only [m]; ring, zpow_neg, div_inv_eq_mul,
        show (2 * (g : ℤ) - 2 : ℤ) = 1 + m by dsimp only [m]; ring,
        zpow_add₀ h2pi_ne, zpow_one]
      ring
    rw [hsum_eq] at hres_thm
    simpa [z₀, w₀, smul_eq_mul] using hres_thm
  have ht1 := intervalIntegral_tendsto_integral hF_int_bot tendsto_neg_atTop_atBot tendsto_id
  have ht2 := intervalIntegral_tendsto_integral (hF_int_top N) tendsto_neg_atTop_atBot tendsto_id
  have hsr : Tendsto (fun R : ℝ ↦ Complex.I * ∫ y in δ..rankOneYN ω φ N,
      rankOneF z ω φ m ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := rankOne_side_tendsto_zero m hω hz0 hz1 hδ0 hδ_lt_yN hR0_pos hM_lt
      (σ := 1) (by norm_num)
    simpa using h.const_mul Complex.I
  have hsl : Tendsto (fun R : ℝ ↦ Complex.I * ∫ y in δ..rankOneYN ω φ N,
      rankOneF z ω φ m ((-R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have h := rankOne_side_tendsto_zero m hω hz0 hz1 hδ0 hδ_lt_yN hR0_pos hM_lt
      (σ := -1) (by norm_num)
    simpa [neg_one_mul] using h.const_mul Complex.I
  have hlim := tendsto_nhds_unique (((ht1.sub ht2).add hsr).sub hsl)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R0] with R hR; exact (hrect_res R hR).symm))
  simpa using hlim

private lemma rankOne_top_tendsto_zero {z ω : ℂ} {φ : ℝ} (m : ℤ)
    (hω_ne : ω ≠ 0) (him : 0 < (z / ω).im)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    {c_top : ℝ} (hctop_pos : 0 < c_top)
    (htop_bd : ∀ t : ℝ, c_top * max 1 (Real.exp ((ω * Complex.exp ((φ : ℂ) * Complex.I)).re * t)) ≤
      ‖-Complex.exp ((ω * Complex.exp ((φ : ℂ) * Complex.I)) * (t : ℂ)) - 1‖)
    (hF_int_top : ∀ N : ℕ, Integrable (fun x : ℝ ↦
      rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) volume) :
    Tendsto (fun N : ℕ ↦
      ∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  set eφ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  set α : ℂ := ω * eφ
  set H : ℝ := poleHeight ω φ
  have hH_pos : 0 < H := poleHeight_pos hω
  set η : ℝ := min (z * eφ).re (α.re - (z * eφ).re)
  have hη_pos : 0 < η := lt_min hz0 (sub_pos.mpr hz1)
  set p : ℕ := m.natAbs
  set a_im : ℝ := 2 * Real.pi * (z / ω).im
  have haim_pos : 0 < a_im := mul_pos Real.two_pi_pos him
  set I_p : ℝ := ∫ t : ℝ, (|t| + 1) ^ p * Real.exp (-η * |t|)
  set K_slope : ℝ := H * (|α.im / α.re| + 1)
  have hKsl_nn : 0 ≤ K_slope := by positivity
  set B_inv : ℝ := (H / 2)⁻¹ ^ p
  set C_poly : ℝ := max ((1 + K_slope) ^ p) B_inv
  set C_tot : ℝ := (C_poly * I_p / c_top) * Real.exp (-Real.pi * (z / ω).im)
  refine squeeze_zero_norm'
    (a := fun N : ℕ ↦ C_tot * (((N : ℝ) + 1) ^ p * Real.exp (-a_im * (N : ℝ)))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
    have hyN_pos : 0 < rankOneYN ω φ N := by dsimp only [rankOneYN]; positivity
    set sh : ℝ := rankOneYN ω φ N * (α.im / α.re)
    have htrans : (∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) =
        ∫ t : ℝ, rankOneF z ω φ m (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I) :=
      (integral_add_right_eq_self (fun x : ℝ ↦
        rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) sh).symm
    rw [htrans]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hyN_ge : H / 2 ≤ rankOneYN ω φ N := by
      dsimp only [rankOneYN]
      have h0 : (1 / 2 : ℝ) ≤ (N : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      calc H / 2 = (1 / 2 : ℝ) * H := by ring
        _ ≤ ((N : ℝ) + 1 / 2) * H := mul_le_mul_of_nonneg_right h0 hH_pos.le
    have hrN_le : max 1 (|sh| + rankOneYN ω φ N) ≤ (1 + K_slope) * ((N : ℝ) + 1) := by
      refine max_le ?_ ?_
      · calc (1 : ℝ) ≤ (1 + K_slope) * 1 := by linarith
          _ ≤ (1 + K_slope) * ((N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hN1 (by linarith)
      · have h1 : |sh| + rankOneYN ω φ N = rankOneYN ω φ N * (|α.im / α.re| + 1) := by
          dsimp only [sh]; rw [abs_mul, abs_of_pos hyN_pos]; ring
        rw [h1]
        have h2 : rankOneYN ω φ N * (|α.im / α.re| + 1) = K_slope * ((N : ℝ) + 1 / 2) := by
          dsimp only [rankOneYN, K_slope]; ring
        rw [h2]
        calc K_slope * ((N : ℝ) + 1 / 2)
            ≤ K_slope * ((N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hKsl_nn
          _ ≤ (1 + K_slope) * ((N : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hmax_le :
        max ((max 1 (|sh| + rankOneYN ω φ N)) ^ p) ((rankOneYN ω φ N)⁻¹ ^ p) ≤
          C_poly * ((N : ℝ) + 1) ^ p := by
      refine max_le ?_ ?_
      · calc (max 1 (|sh| + rankOneYN ω φ N)) ^ p
            ≤ ((1 + K_slope) * ((N : ℝ) + 1)) ^ p :=
              pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hrN_le p
          _ = (1 + K_slope) ^ p * ((N : ℝ) + 1) ^ p := mul_pow _ _ _
          _ ≤ C_poly * ((N : ℝ) + 1) ^ p :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hinv : (rankOneYN ω φ N)⁻¹ ^ p ≤ B_inv :=
          pow_le_pow_left₀ (inv_nonneg.mpr hyN_pos.le) (inv_anti₀ (half_pos hH_pos) hyN_ge) p
        calc (rankOneYN ω φ N)⁻¹ ^ p ≤ B_inv * 1 := by linarith
          _ ≤ C_poly * ((N : ℝ) + 1) ^ p :=
              mul_le_mul (le_max_right _ _) (one_le_pow₀ hN1) zero_le_one
                (le_trans (by positivity) (le_max_right _ _))
    set coeff : ℝ := Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
      (C_poly * ((N : ℝ) + 1) ^ p)
    have hint_dom : Integrable (fun t : ℝ ↦
        coeff * ((|t| + 1) ^ p * Real.exp (-η * |t|))) volume :=
      (integrable_pow_mul_exp_neg_abs hη_pos p).const_mul coeff
    have hpt : ∀ t : ℝ, ‖rankOneF z ω φ m
        (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)‖ ≤
        coeff * ((|t| + 1) ^ p * Real.exp (-η * |t|)) := by
      intro t
      set s : ℂ := eφ * (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)
      set rN : ℝ := max 1 (|sh| + rankOneYN ω φ N)
      have hsn : ‖s‖ = ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖ := by
        dsimp only [s, eφ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hs_ge : rankOneYN ω φ N ≤ ‖s‖ := by
        rw [hsn]
        calc rankOneYN ω φ N ≤ |rankOneYN ω φ N| := le_abs_self _
          _ = |(((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I).im| := by simp
          _ ≤ ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖ :=
              Complex.abs_im_le_norm _
      have hs_le : ‖s‖ ≤ rN * (|t| + 1) := by
        rw [hsn]
        have h1 : ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖ ≤
            |t| + (|sh| + rankOneYN ω φ N) := by
          calc ‖((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I‖
              ≤ |t + sh| + |rankOneYN ω φ N| := (norm_add_le _ _).trans_eq (by
                rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I,
                  mul_one, Real.norm_eq_abs, Real.norm_eq_abs])
            _ ≤ (|t| + |sh|) + rankOneYN ω φ N := by
                rw [abs_of_pos hyN_pos]; linarith [abs_add_le t sh]
            _ = |t| + (|sh| + rankOneYN ω φ N) := by ring
        have h2 : |t| ≤ rN * |t| := le_mul_of_one_le_left (abs_nonneg t) (le_max_left _ _)
        linarith [le_max_right (1 : ℝ) (|sh| + rankOneYN ω φ N)]
      have hzpow_bd : ‖s ^ m‖ ≤ C_poly * ((N : ℝ) + 1) ^ p * (|t| + 1) ^ p :=
        (rankOne_zpow_bound (m := m) hyN_pos hs_ge hs_le (abs_nonneg t)).trans
          (mul_le_mul_of_nonneg_right hmax_le (by positivity))
      have hexp_ratio := rankOne_exp_ratio_bound z ω φ t
      dsimp only [rankOneF]
      rw [show Complex.exp ((φ : ℂ) * Complex.I) = eφ from rfl, norm_mul, norm_mul, norm_div,
        Complex.norm_exp, show ‖eφ‖ = 1 from Complex.norm_exp_ofReal_mul_I φ, mul_one,
        ← mul_assoc ω eφ, show ω * eφ = α from rfl, rankOne_exp_top hω_ne hω N t,
        rankOne_re_z_top hω_ne hω N t,
        show (z * eφ).re * t - (((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im =
          -(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im + (z * eφ).re * t by ring,
        Real.exp_add]
      have hfrac : Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
            Real.exp ((z * eφ).re * t) / ‖-Complex.exp (α * (t : ℂ)) - 1‖ ≤
          Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
            Real.exp (-η * |t|) := by
        calc Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
                Real.exp ((z * eφ).re * t) / ‖-Complex.exp (α * (t : ℂ)) - 1‖
            ≤ Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
                Real.exp ((z * eφ).re * t) / (c_top * max 1 (Real.exp (α.re * t))) :=
              div_le_div_of_nonneg_left (by positivity)
                (mul_pos hctop_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (htop_bd t)
          _ = Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
                (Real.exp ((z * eφ).re * t) / max 1 (Real.exp (α.re * t))) := by ring
          _ ≤ Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
                Real.exp (-η * |t|) := mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
      calc Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) *
              Real.exp ((z * eφ).re * t) / ‖-Complex.exp (α * (t : ℂ)) - 1‖ * ‖s ^ m‖
          ≤ (Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) / c_top *
              Real.exp (-η * |t|)) * (C_poly * ((N : ℝ) + 1) ^ p * (|t| + 1) ^ p) :=
            mul_le_mul hfrac hzpow_bd (norm_nonneg _) (by positivity)
        _ = coeff * ((|t| + 1) ^ p * Real.exp (-η * |t|)) := by dsimp only [coeff]; ring
    have hnorm_le := (norm_integral_le_integral_norm _).trans
      (integral_mono ((hF_int_top N).comp_add_right sh).norm hint_dom hpt)
    rw [integral_const_mul] at hnorm_le
    have hexp_split : Real.exp (-(((2 * N + 1 : ℕ) : ℝ) * Real.pi) * (z / ω).im) =
        Real.exp (-Real.pi * (z / ω).im) * Real.exp (-a_im * (N : ℝ)) := by
      rw [← Real.exp_add]; dsimp only [a_im]; congr 1; push_cast; ring
    calc ‖∫ t : ℝ, rankOneF z ω φ m
            (((t + sh : ℝ) : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)‖
        ≤ coeff * I_p := hnorm_le
      _ = Real.exp (-Real.pi * (z / ω).im) * Real.exp (-a_im * (N : ℝ)) / c_top *
            (C_poly * ((N : ℝ) + 1) ^ p) * I_p := by
          dsimp only [coeff]; rw [hexp_split]
      _ = C_tot * (((N : ℝ) + 1) ^ p * Real.exp (-a_im * (N : ℝ))) := by
          dsimp only [C_tot]; ring
  · have hbase : Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
    have hlin : Tendsto (fun N : ℕ ↦ a_im * ((N : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop haim_pos)
    have hcomp := hbase.comp hlin
    have hrew : ∀ N : ℕ, ((N : ℝ) + 1) ^ p * Real.exp (-a_im * (N : ℝ)) =
        (Real.exp a_im / a_im ^ p) *
          ((a_im * ((N : ℝ) + 1)) ^ p * Real.exp (-(a_im * ((N : ℝ) + 1)))) := by
      intro N
      have ha : a_im ^ p ≠ 0 := pow_ne_zero p haim_pos.ne'
      have he : Real.exp a_im ≠ 0 := (Real.exp_pos a_im).ne'
      calc ((N : ℝ) + 1) ^ p * Real.exp (-a_im * (N : ℝ))
          = (Real.exp a_im / a_im ^ p) *
              ((a_im ^ p * ((N : ℝ) + 1) ^ p) *
                (Real.exp (-a_im * (N : ℝ)) / Real.exp a_im)) := by field_simp [ha, he]
        _ = (Real.exp a_im / a_im ^ p) *
              ((a_im * ((N : ℝ) + 1)) ^ p * Real.exp (-(a_im * ((N : ℝ) + 1)))) := by
            rw [← mul_pow, ← Real.exp_sub]; congr 3; ring
    simp_rw [hrew]
    simpa using (hcomp.const_mul (Real.exp a_im / a_im ^ p)).const_mul C_tot

/-- Exact residue evaluation of all higher-moment rank-1 shifted-line contour integrals:
for `ω ≠ 0`, `0 < (z / ω).im`, `0 < (ω * exp (φ * I)).re`,
`0 < (z * exp (φ * I)).re < (ω * exp (φ * I)).re`, `0 < δ < poleHeight ω φ`, and every `g : ℕ`,
`∫ r : ℝ, exp (z * s(r)) / (exp (ω * s(r)) - 1) * s(r) ^ (2 * g - 3) * exp (φ * I)
  = (2 * π * I / ω) ^ (2 * g - 2) * Complex.polylog (3 - 2 * g) (exp (2 * π * I * z / ω))`. -/
theorem shiftedLineIntegral_rankOne_zpow {z ω : ℂ} {φ δ : ℝ} (g : ℕ)
    (hω_ne : ω ≠ 0) (him : 0 < (z / ω).im)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω φ) :
    shiftedLineIntegral (fun s ↦ Complex.exp (z * s) / (Complex.exp (ω * s) - 1) *
        s ^ (2 * (g : ℤ) - 3)) φ δ =
      (2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2) *
        Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ)
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)) := by
  set m : ℤ := 2 * (g : ℤ) - 3
  set q : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)
  have hq_norm : ‖q‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * z / ω).re = -2 * Real.pi * (z / ω).im := by
      rw [mul_div_assoc]; simp [Complex.mul_re]
    rw [hre]; nlinarith [Real.pi_pos]
  obtain ⟨c_top, hctop_pos, htop_bd⟩ := rankOne_top_lb hω_ne hω
  have hF_int_top : ∀ N : ℕ, Integrable (fun x : ℝ ↦
      rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)) volume :=
    rankOne_integrable_top m hω_ne hω hz0 hz1 hctop_pos htop_bd
  have hF_int_bot : Integrable (fun x : ℝ ↦
      rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I)) volume :=
    rankOne_integrable_bot m hω hz0 hz1 hδ0 hδ1
  have htop_zero := rankOne_top_tendsto_zero m hω_ne him hω hz0 hz1 hctop_pos htop_bd hF_int_top
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2) *
        (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) ^ ((3 - 2 * (g : ℤ) : ℤ) : ℂ))))
      atTop (𝓝 ((2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2) *
        Complex.polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ) q)) := by
    have hpoly := (Complex.hasSum_polylog ((3 - 2 * (g : ℤ) : ℤ) : ℂ) hq_norm).mul_left
      ((2 * (Real.pi : ℂ) * Complex.I / ω) ^ (2 * (g : ℤ) - 2))
    simpa [Nat.cast_add, Nat.cast_one] using hpoly.tendsto_sum_nat
  have hlhs_lim : Tendsto (fun N : ℕ ↦
      (∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I)) -
        (∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (rankOneYN ω φ N : ℂ) * Complex.I)))
      atTop (𝓝 (∫ x : ℝ, rankOneF z ω φ m ((x : ℂ) + (δ : ℂ) * Complex.I))) := by
    simpa using (tendsto_const_nhds.sub htop_zero)
  have heq := tendsto_nhds_unique hlhs_lim
    (hsum_lim.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      exact (rankOne_strip_diff g hω_ne hω hz0 hz1 hδ0 hδ1 hF_int_bot hF_int_top hN).symm))
  simpa [shiftedLineIntegral_def, rankOneF, m] using heq

/-- Rank-1 evaluation of `MultipleSine.shiftedLineIntegral (multiSineKernel z ![ω]) φ δ` as
`Complex.polylog 1 (exp (2 * π * I * z / ω)) = -Complex.log (1 - exp (2 * π * I * z / ω))`. -/
theorem shiftedLineIntegral_multiSineKernel_one {z ω : ℂ} {φ δ : ℝ}
    (hω_ne : ω ≠ 0) (him : 0 < (z / ω).im)
    (hω : 0 < (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz0 : 0 < (z * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hz1 : (z * Complex.exp ((φ : ℂ) * Complex.I)).re <
      (ω * Complex.exp ((φ : ℂ) * Complex.I)).re)
    (hδ0 : 0 < δ) (hδ1 : δ < poleHeight ω φ) :
    shiftedLineIntegral (multiSineKernel z ![ω]) φ δ =
      -Complex.log (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)) := by
  have h1 := shiftedLineIntegral_rankOne_zpow 1 hω_ne him hω hz0 hz1 hδ0 hδ1
  have hq : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / ω)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * z / ω).re = -2 * Real.pi * (z / ω).im := by
      rw [mul_div_assoc]; simp [Complex.mul_re]
    rw [hre]; nlinarith [Real.pi_pos]
  simp only [Nat.cast_one] at h1
  rw [show (2 * (1 : ℤ) - 2 : ℤ) = 0 by decide, zpow_zero, one_mul,
    show (3 - 2 * (1 : ℤ) : ℤ) = 1 by decide, Int.cast_one, Complex.polylog_one_eq hq] at h1
  rw [← h1]
  refine shiftedLineIntegral_congr fun r ↦ ?_
  rw [multiSineKernel_def, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, show (2 * (1 : ℤ) - 3 : ℤ) = -1 by decide, zpow_neg_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end MultipleSine
