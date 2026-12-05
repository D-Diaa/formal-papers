module

public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Median-Shifted $L^1_1 \to L^{3/2}$ to $L^2_1 \to L^6$ Sobolev Transfer and Block Operator Bounds

This module develops domain-agnostic reusable inequalities over a finite-measure space `(α, μ)`
connecting the $(L^1_1, L^{3/2})$ median-free Sobolev constant to the $(L^2_1, L^6)$ Sobolev
embedding constant via Chavel's variational $L^{3/2}$-minimizer and Li's signed-square median shift,
together with $L^2$–$L^6 \to L^4$ Hölder/Gagliardo–Nirenberg interpolation and $3 \times 3$
arrow-type block continuous linear operator norm bounds on $\ell^2$ product spaces.

## Main declarations

* `Real.signedPow`: signed real power `t ↦ Real.sign t * |t| ^ p`, with `Real.signedPow_def`,
  `Real.signedPow_zero`, `Real.signedPow_neg`, `Real.abs_signedPow`, `Real.signedPow_two`,
  `Real.continuous_signedPow`, and Chavel's pointwise subgradient inequality
  `Real.abs_rpow_three_div_two_sub_le`.
* `MeasureTheory.integral_abs_rpow_three_div_two_le_sub`: Chavel's variational $L^{3/2}$-minimizer
  criterion when `∫ x, Real.signedPow (1 / 2) (h x) ∂μ = 0`.
* `MeasureTheory.exists_signed_sq_median`: existence of a signed-square median `k : ℝ` satisfying
  `∫ x, Real.signedPow 2 (f x - k) ∂μ = 0` for any square-integrable `f` on a finite-measure space.
* `MeasureTheory.integral_pow_six_sq_le_of_signed_sq_zero`,
  `MeasureTheory.sobolev_l6_le_of_pow_six_sq_le`, `MeasureTheory.sobolev_l6_le_of_signed_sq_zero`,
  `MeasureTheory.measureReal_univ_mul_sq_div_two_le_integral_sq`,
  `MeasureTheory.sobolev_median_transfer_l6`, `MeasureTheory.sobolev_l21_to_l6_le`,
  `MeasureTheory.sobolev_l21_to_l6_le_of_vol_ge`, `MeasureTheory.sobolev_l21_to_l6_le_of_kato`:
  Li's transfer of the $(L^1_1, L^{3/2})$ Sobolev constant to $L^2_1 \hookrightarrow L^6$.
* `MeasureTheory.integral_pow_four_rpow_le_measureReal_mul_pow_six`,
  `MeasureTheory.sq_integral_pow_four_le_integral_sq_mul_pow_six`,
  `MeasureTheory.integral_pow_four_rpow_le_rpow_sq_mul_pow_six`,
  `MeasureTheory.integral_pow_four_rpow_half_le_sq_quarter_mul_pow_six`,
  `Real.rpow_quarter_mul_rpow_three_quarters_le`: finite-volume $L^6 \to L^4$ Hölder bound,
  scale-free $L^2 \cap L^6 \to L^4$ interpolation, and weighted Young inequality.
* `ContinuousLinearMap.norm_blockOp3_arrow_le`,
  `ContinuousLinearMap.norm_blockOp3_arrow_le_two_max`,
  `ContinuousLinearMap.norm_blockOp3_arrow_zero_diag_le`: symmetric, sharp asymmetric, and
  off-diagonal Kato–Rellich norm bounds for `ContinuousLinearMap.blockOp3 0 0 B 0 0 C D E F`.
* `MeasureTheory.boolSignedMedianWitness`,
  `MeasureTheory.exists_bool_sobolev_median_transfer_witness`,
  `ContinuousLinearMap.exists_real_blockOp3_arrow_witness`: concrete `[Nontrivial]` witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Real

/-- The signed real power `t ↦ sign(t) |t|^p` on `ℝ`. -/
def signedPow (p t : ℝ) : ℝ := Real.sign t * |t| ^ p

/-- Unfolds `Real.signedPow` to `Real.sign t * |t| ^ p`. -/
theorem signedPow_def (p t : ℝ) : signedPow p t = Real.sign t * |t| ^ p := rfl

@[simp, grind =]
theorem signedPow_zero {p : ℝ} (hp : p ≠ 0) : signedPow p 0 = 0 := by
  simp [signedPow, Real.zero_rpow hp]

@[simp, grind =]
theorem signedPow_neg (p t : ℝ) : signedPow p (-t) = -signedPow p t := by
  simp [signedPow, Real.sign_neg]

/-- For `0 < p`, the absolute value of `Real.signedPow p t` equals `|t| ^ p` for every `t : ℝ`. -/
@[simp, grind =]
theorem abs_signedPow {p : ℝ} (hp : 0 < p) (t : ℝ) : |signedPow p t| = |t| ^ p := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPow, Real.sign_of_neg ht, abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
  · rw [signedPow_zero hp.ne', abs_zero, Real.zero_rpow hp.ne']
  · rw [signedPow, Real.sign_of_pos ht, abs_mul, abs_one, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]

/-- At exponent `p = 2`, the signed power simplifies everywhere to `t * |t|`. -/
@[simp, grind =]
theorem signedPow_two (t : ℝ) : signedPow 2 t = t * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedPow, Real.sign_of_neg ht, abs_of_neg ht, Real.rpow_two]; ring
  · simp [signedPow]
  · rw [signedPow, Real.sign_of_pos ht, abs_of_pos ht, Real.rpow_two]; ring

/-- Multiplying `t` by `Real.signedPow p t` gives `|t| ^ (p + 1)` whenever `0 ≤ p`. -/
theorem mul_signedPow {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    t * signedPow p t = |t| ^ (p + 1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [signedPow, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  · have hmul : t * Real.sign t = |t| := by
      rcases lt_or_gt_of_ne ht with hneg | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
    rw [signedPow, ← mul_assoc, hmul, ← Real.rpow_one_add' (abs_nonneg t) (by linarith), add_comm]

/-- Composition rule `signedPow p (signedPow q t) = signedPow (p * q) t` for positive exponents. -/
theorem signedPow_signedPow {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : ℝ) :
    signedPow p (signedPow q t) = signedPow (p * q) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hneg : signedPow q t < 0 := by
      rw [signedPow, Real.sign_of_neg ht]; linarith [Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) q]
    rw [signedPow, Real.sign_of_neg hneg, abs_signedPow hq, ← Real.rpow_mul (abs_nonneg t),
      mul_comm q p, signedPow, Real.sign_of_neg ht]
  · rw [signedPow_zero hq.ne', signedPow_zero hp.ne', signedPow_zero (mul_pos hp hq).ne']
  · have hpos : 0 < signedPow q t := by
      rw [signedPow, Real.sign_of_pos ht, one_mul]
      exact Real.rpow_pos_of_pos (abs_pos.mpr ht.ne') q
    rw [signedPow, Real.sign_of_pos hpos, abs_signedPow hq, ← Real.rpow_mul (abs_nonneg t),
      mul_comm q p, signedPow, Real.sign_of_pos ht]

/-- For `0 < p`, the signed power map `Real.signedPow p` is continuous on `ℝ`. -/
theorem continuous_signedPow {p : ℝ} (hp : 0 < p) : Continuous (signedPow p) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_eq : signedPow p =ᶠ[𝓝 x] fun t ↦ -((-t) ^ p) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [signedPow, Real.sign_of_neg ht, abs_of_neg ht]; ring
    exact ContinuousAt.congr
      ((continuousAt_id.neg.rpow continuousAt_const (Or.inl (neg_pos.mpr hx).ne')).neg) h_eq.symm
  · rw [ContinuousAt, signedPow_zero hp.ne', tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) := continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
    simpa [abs_signedPow hp, Real.zero_rpow hp.ne'] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto
  · have h_eq : signedPow p =ᶠ[𝓝 x] fun t ↦ t ^ p := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [signedPow, Real.sign_of_pos ht, abs_of_pos ht, one_mul]
    exact ContinuousAt.congr (continuousAt_id.rpow continuousAt_const (Or.inl hx.ne')) h_eq.symm

/-- Pointwise convexity subgradient inequality for `u ↦ |u| ^ (3 / 2)`:
for all `u, a : ℝ`, `|u| ^ (3 / 2) - (3 / 2) * a * signedPow (1 / 2) u ≤ |u - a| ^ (3 / 2)`. -/
theorem abs_rpow_three_div_two_sub_le (u a : ℝ) :
    |u| ^ ((3 : ℝ) / 2) - ((3 : ℝ) / 2) * a * signedPow ((1 : ℝ) / 2) u ≤
      |u - a| ^ ((3 : ℝ) / 2) := by
  have hyoung := Real.young_inequality_of_nonneg (abs_nonneg (u - a))
    (Real.rpow_nonneg (abs_nonneg u) ((1 : ℝ) / 2))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (3 / 2) 3)
  have hpow : (|u| ^ ((1 : ℝ) / 2)) ^ (3 : ℝ) = |u| ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_mul (abs_nonneg u)]; norm_num
  have hprod : (u - a) * signedPow ((1 : ℝ) / 2) u ≤ |u - a| * |u| ^ ((1 : ℝ) / 2) :=
    (le_abs_self _).trans <| by rw [abs_mul, abs_signedPow (by norm_num)]
  have hu_id : u * signedPow ((1 : ℝ) / 2) u = |u| ^ ((3 : ℝ) / 2) := by
    rw [mul_signedPow (by norm_num)]; norm_num
  rw [hpow] at hyoung; linarith [sub_mul u a (signedPow ((1 : ℝ) / 2) u)]

/-- Weighted Young inequality `a ^ (1 / 4) * b ^ (3 / 4) ≤ (27 / (256 * θ ^ 3)) * a + θ * b`
for `0 ≤ a`, `0 ≤ b`, and `0 < θ`. -/
theorem rpow_quarter_mul_rpow_three_quarters_le {a b θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    a ^ ((1 : ℝ) / 4) * b ^ ((3 : ℝ) / 4) ≤ (27 / (256 * θ ^ 3)) * a + θ * b := by
  set x := (4 * θ / 3) ^ (-(3 : ℝ) / 4) * a ^ ((1 : ℝ) / 4)
  set y := (4 * θ / 3) ^ ((3 : ℝ) / 4) * b ^ ((3 : ℝ) / 4)
  have hc : 0 < 4 * θ / 3 := by positivity
  have hyoung := Real.young_inequality_of_nonneg (by positivity : 0 ≤ x) (by positivity : 0 ≤ y)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate 4 (4 / 3))
  have hxy : x * y = a ^ ((1 : ℝ) / 4) * b ^ ((3 : ℝ) / 4) := by
    dsimp [x, y]
    have hcancel : (4 * θ / 3) ^ (-(3 : ℝ) / 4) * (4 * θ / 3) ^ ((3 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hc]; norm_num
    linear_combination (a ^ ((1 : ℝ) / 4) * b ^ ((3 : ℝ) / 4)) * hcancel
  have hx4 : x ^ (4 : ℝ) / 4 = (27 / (256 * θ ^ 3)) * a := by
    dsimp [x]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le, ← Real.rpow_mul ha,
      show -(3 : ℝ) / 4 * 4 = -(3 : ℝ) by norm_num, show (1 : ℝ) / 4 * 4 = 1 by norm_num,
      Real.rpow_one, Real.rpow_neg hc.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [hθ.ne']; ring
  have hy4 : y ^ ((4 : ℝ) / 3) / ((4 : ℝ) / 3) = θ * b := by
    dsimp [y]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le, ← Real.rpow_mul hb,
      show (3 : ℝ) / 4 * (4 / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one]; ring
  linarith

end Real

namespace MeasureTheory

/-- Cauchy–Schwarz reduction from `S * (∫ f ^ 6) ^ 2 ≤ (∫ 4 * |f| ^ 3 * g) ^ 3` to
`(S ^ (2 / 3) / 16) * (∫ x, (f x) ^ 6 ∂ν) ^ (1 / 3) ≤ ∫ x, (g x) ^ 2 ∂ν` on any measure space. -/
theorem sobolev_l6_le_of_pow_six_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hf_meas : AEStronglyMeasurable f ν) (hg_meas : AEStronglyMeasurable g ν)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) ν) (hg2 : Integrable (fun x ↦ (g x) ^ 2) ν)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hsob : S * (∫ x, (f x) ^ 6 ∂ν) ^ 2 ≤ (∫ x, 4 * |f x| ^ 3 * g x ∂ν) ^ 3) :
    (S ^ ((2 : ℝ) / 3) / 16) * (∫ x, (f x) ^ 6 ∂ν) ^ ((1 : ℝ) / 3) ≤
      ∫ x, (g x) ^ 2 ∂ν := by
  set I6 := ∫ x, (f x) ^ 6 ∂ν
  set G2 := ∫ x, (g x) ^ 2 ∂ν
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun x ↦ sq_nonneg _
  rcases eq_or_lt_of_le hI6_nn with hI6_zero | hI6_pos
  · rw [← hI6_zero, Real.zero_rpow (by norm_num), mul_zero]; exact hG2_nn
  have hf3_sq : (fun x ↦ (|f x| ^ 3) ^ 2) = fun x ↦ (f x) ^ 6 := by
    ext x; rw [← pow_mul, Even.pow_abs (by decide)]
  have hf3_mem : MemLp (fun x ↦ |f x| ^ 3) 2 ν :=
    (memLp_two_iff_integrable_sq (hf_meas.norm.pow 3)).mpr
      (by simpa only [Real.norm_eq_abs, Pi.pow_apply, hf3_sq] using hf6)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf3_mem
    ((memLp_two_iff_integrable_sq hg_meas).mpr hg2)
  rw [hf3_sq] at hcs
  have hint_nn : 0 ≤ ∫ x, |f x| ^ 3 * g x ∂ν :=
    integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg _) 3) (hg_nn x)
  have hprod_le : ∫ x, |f x| ^ 3 * g x ∂ν ≤ √(I6 * G2) := by
    rw [← Real.sqrt_sq hint_nn]; exact Real.sqrt_le_sqrt hcs
  have h4_eq : ∫ x, 4 * |f x| ^ 3 * g x ∂ν = 4 * ∫ x, |f x| ^ 3 * g x ∂ν := by
    have : (fun x ↦ 4 * |f x| ^ 3 * g x) = fun x ↦ 4 * (|f x| ^ 3 * g x) := by ext x; ring
    rw [this, integral_const_mul]
  have hcube : (∫ x, 4 * |f x| ^ 3 * g x ∂ν) ^ 3 ≤ 64 * (I6 * G2) ^ ((3 : ℝ) / 2) := by
    rw [h4_eq]
    have h1 : (4 * ∫ x, |f x| ^ 3 * g x ∂ν) ^ 3 ≤ (4 * √(I6 * G2)) ^ 3 := by gcongr
    calc
      (4 * ∫ x, |f x| ^ 3 * g x ∂ν) ^ 3 ≤ (64 : ℝ) * (√(I6 * G2)) ^ (3 : ℕ) :=
        (h1.trans_eq (by ring))
      _ = 64 * ((I6 * G2) ^ ((1 : ℝ) / 2)) ^ (3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]; norm_num
      _ = 64 * (I6 * G2) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_mul (mul_nonneg hI6_nn hG2_nn)]; norm_num
  have hcomb : S * I6 ^ 2 ≤ 64 * (I6 ^ ((3 : ℝ) / 2) * G2 ^ ((3 : ℝ) / 2)) := by
    simpa [Real.mul_rpow hI6_nn hG2_nn] using hsob.trans hcube
  have hcancel : S * I6 ^ ((1 : ℝ) / 2) ≤ 64 * G2 ^ ((3 : ℝ) / 2) := by
    have hsplit : I6 ^ (2 : ℕ) = I6 ^ ((1 : ℝ) / 2) * I6 ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_add hI6_pos, ← Real.rpow_natCast]; norm_num
    rw [hsplit] at hcomb
    exact le_of_mul_le_mul_right (a := I6 ^ ((3 : ℝ) / 2))
      (by linear_combination hcomb) (Real.rpow_pos_of_pos hI6_pos _)
  have hrpow := Real.rpow_le_rpow (by positivity) hcancel (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hlhs : (S * I6 ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) =
      S ^ ((2 : ℝ) / 3) * I6 ^ ((1 : ℝ) / 3) := by
    rw [Real.mul_rpow hS (by positivity), ← Real.rpow_mul hI6_nn]; norm_num
  have hrhs : (64 * G2 ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = 16 * G2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hG2_nn,
      show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num, Real.rpow_one]; norm_num
  rw [hlhs, hrhs] at hrpow
  have h16 := mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 1 / 16)
  exact (by ring : (S ^ ((2 : ℝ) / 3) / 16) * I6 ^ ((1 : ℝ) / 3) =
    (1 / 16) * (S ^ ((2 : ℝ) / 3) * I6 ^ ((1 : ℝ) / 3))).trans_le
    (h16.trans_eq (by ring))

section FiniteMeasureSobolev

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

private lemma integrable_of_bound_rpow {w : α → ℝ}
    (hw_meas : AEStronglyMeasurable w μ) {q : α → ℝ} (hq : Integrable q μ)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C + q x) : Integrable w μ :=
  Integrable.mono' ((integrable_const C).add hq) hw_meas
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma integrable_signedPow_two_sub {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x ↦ (f x) ^ 2) μ) (k : ℝ) :
    Integrable (fun x ↦ Real.signedPow 2 (f x - k)) μ := by
  have hcont : Continuous (fun t : ℝ ↦ Real.signedPow 2 (t - k)) :=
    (Real.continuous_signedPow (by norm_num)).comp (continuous_id.sub continuous_const)
  refine integrable_of_bound_rpow (hcont.comp_aestronglyMeasurable hf_meas)
    (hf_sq.const_mul 2) (C := 2 * k ^ 2) fun x ↦ ?_
  rw [Real.abs_signedPow (by norm_num), Real.rpow_two, sq_abs]; nlinarith [sq_nonneg (f x + k)]

private lemma conv_pow_six_add (x y : ℝ) : (x + y) ^ 6 ≤ 32 * (x ^ 6 + y ^ 6) := by
  have hsq : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have hcube : (x ^ 2 + y ^ 2) ^ 3 ≤ 4 * (x ^ 6 + y ^ 6) := by
    have : 0 ≤ (x ^ 2 - y ^ 2) ^ 2 * (x ^ 2 + y ^ 2) := by positivity
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg (y ^ 2)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) hsq 3]

private lemma integrable_pow_six_sub {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ) (k : ℝ) :
    Integrable (fun x ↦ (f x - k) ^ 6) μ := by
  refine integrable_of_bound_rpow
    (((continuous_pow 6).comp (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
      hf_meas) (hf6.const_mul 32) (C := 32 * k ^ 6) fun x ↦ ?_
  rw [abs_of_nonneg (Even.pow_nonneg (by decide) _)]
  have hconv := conv_pow_six_add (f x) (-k)
  rw [← sub_eq_add_neg, Even.neg_pow (by decide) k] at hconv; linarith

private lemma integrable_sq_of_integrable_pow_six {f : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ) :
    Integrable (fun x ↦ (f x) ^ 2) μ := by
  refine integrable_of_bound_rpow ((continuous_pow 2).comp_aestronglyMeasurable hf_meas) hf6
    (C := 1) fun x ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  rcases le_total |f x| 1 with hle | hge
  · have h2 : (f x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (f x)]
    linarith [Even.pow_nonneg (by decide : Even 6) (f x)]
  · have hsq1 : 1 ≤ (f x) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg ((f x) ^ 2)]

/-- Chavel's variational $L^{3/2}$-minimizer criterion: on a finite-measure space, if
`|h| ^ (3 / 2)` is integrable and `∫ x, Real.signedPow (1 / 2) (h x) ∂μ = 0`, then `a = 0`
minimizes `a ↦ ∫ x, |h x - a| ^ (3 / 2) ∂μ` over all `a : ℝ`. -/
theorem integral_abs_rpow_three_div_two_le_sub {h : α → ℝ} (hh_meas : AEStronglyMeasurable h μ)
    (hh_int : Integrable (fun x ↦ |h x| ^ ((3 : ℝ) / 2)) μ)
    (hbal : ∫ x, Real.signedPow ((1 : ℝ) / 2) (h x) ∂μ = 0) (a : ℝ) :
    ∫ x, |h x| ^ ((3 : ℝ) / 2) ∂μ ≤ ∫ x, |h x - a| ^ ((3 : ℝ) / 2) ∂μ := by
  have hsp_int : Integrable (fun x ↦ Real.signedPow ((1 : ℝ) / 2) (h x)) μ := by
    refine integrable_of_bound_rpow
      ((Real.continuous_signedPow (by norm_num)).comp_aestronglyMeasurable hh_meas) hh_int
      (C := 1) fun x ↦ ?_
    rw [Real.abs_signedPow (by norm_num)]
    rcases le_total |h x| 1 with hle | hge
    · have h1 : |h x| ^ ((1 : ℝ) / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow (abs_nonneg _) hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [Real.rpow_nonneg (abs_nonneg (h x)) ((3 : ℝ) / 2)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hge (by norm_num : (1 : ℝ) / 2 ≤ 3 / 2)]
  have hsub_int : Integrable (fun x ↦ |h x - a| ^ ((3 : ℝ) / 2)) μ := by
    have hcont : Continuous (fun t : ℝ ↦ |t - a| ^ ((3 : ℝ) / 2)) :=
      ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr (by norm_num)
    refine integrable_of_bound_rpow (hcont.comp_aestronglyMeasurable hh_meas)
      (hh_int.const_mul 4) (C := 4 * |a| ^ ((3 : ℝ) / 2)) fun x ↦ ?_
    have htri : |h x - a| ≤ 2 * max |h x| |a| := by
      have h1 : |h x - a| ≤ |h x| + |a| := by simpa [sub_eq_add_neg] using abs_add_le (h x) (-a)
      linarith [le_max_left |h x| |a|, le_max_right |h x| |a|]
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 : ℝ) / 2 ≤ 2)).trans_eq
        (by norm_num)
    have hrpow : |h x - a| ^ ((3 : ℝ) / 2) ≤ 4 * (max |h x| |a|) ^ ((3 : ℝ) / 2) :=
      (Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)).trans <| by
        rw [Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _))]
        exact mul_le_mul_of_nonneg_right h2
          (Real.rpow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
    have hmax_pow : (max |h x| |a|) ^ ((3 : ℝ) / 2) ≤
        |h x| ^ ((3 : ℝ) / 2) + |a| ^ ((3 : ℝ) / 2) := by
      rcases le_total |h x| |a| with hle | hle
      · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (abs_nonneg (h x)) ((3 : ℝ) / 2)]
      · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (abs_nonneg a) ((3 : ℝ) / 2)]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; linarith
  have hint_lhs : Integrable (fun x ↦ |h x| ^ ((3 : ℝ) / 2) -
      ((3 : ℝ) / 2) * a * Real.signedPow ((1 : ℝ) / 2) (h x)) μ :=
    hh_int.sub (hsp_int.const_mul (((3 : ℝ) / 2) * a))
  have hmono := integral_mono hint_lhs hsub_int fun x ↦ Real.abs_rpow_three_div_two_sub_le (h x) a
  rwa [integral_sub hh_int (hsp_int.const_mul _), integral_const_mul, hbal, mul_zero, sub_zero]
    at hmono

/-- Existence of a signed-square median `k : ℝ` satisfying
`∫ x, Real.signedPow 2 (f x - k) ∂μ = 0` for any square-integrable function `f` on a
finite-measure space `(α, μ)`. -/
theorem exists_signed_sq_median {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x ↦ (f x) ^ 2) μ) :
    ∃ k : ℝ, ∫ x, Real.signedPow 2 (f x - k) ∂μ = 0 := by
  rcases eq_or_ne (μ Set.univ) 0 with hμ0 | hμ_pos
  · exact ⟨0, by simp [Measure.measure_univ_eq_zero.mp hμ0]⟩
  have hV_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ_pos (measure_ne_top μ Set.univ)
  have hsub_int := integrable_signedPow_two_sub hf_meas hf_sq
  set Φ : ℝ → ℝ := fun k ↦ ∫ x, Real.signedPow 2 (f x - k) ∂μ
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]; intro k₀
    refine continuousAt_of_dominated (F := fun k x ↦ Real.signedPow 2 (f x - k))
      (bound := fun x ↦ 2 * (f x) ^ 2 + 2 * (|k₀| + 1) ^ 2)
      (Eventually.of_forall fun k ↦ (hsub_int k).aestronglyMeasurable) ?_
      ((hf_sq.const_mul 2).add (integrable_const _))
      (Eventually.of_forall fun _ ↦
        ((Real.continuous_signedPow (by norm_num)).comp
          (continuous_const.sub continuous_id)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds k₀ zero_lt_one] with k hk
    refine Eventually.of_forall fun x ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hk
    have hk_abs : |k| ≤ |k₀| + 1 := by linarith [abs_sub_abs_le_abs_sub k k₀]
    rw [Real.norm_eq_abs, Real.abs_signedPow (by norm_num), Real.rpow_two, sq_abs]
    have h2 : k ^ 2 ≤ (|k₀| + 1) ^ 2 := by
      rw [← sq_abs k]; exact pow_le_pow_left₀ (abs_nonneg k) hk_abs 2
    nlinarith [sq_nonneg (f x + k)]
  set A := ∫ x, (f x) ^ 2 ∂μ
  set K := √(2 * A / μ.real Set.univ) + 1
  have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  have hK_pos : 0 < K := by positivity
  have hAK : 2 * A < K ^ 2 * μ.real Set.univ := by
    refine (div_lt_iff₀ hV_pos).mp ?_; dsimp [K]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * A / μ.real Set.univ),
      Real.sqrt_nonneg (2 * A / μ.real Set.univ)]
  have hpt_negK : ∀ x, K ^ 2 / 2 - (f x) ^ 2 ≤ Real.signedPow 2 (f x - (-K)) := fun x ↦ by
    rw [Real.signedPow_two, sub_neg_eq_add]
    rcases le_or_gt 0 (f x + K) with hge | hlt
    · rw [abs_of_nonneg hge]; nlinarith [sq_nonneg (f x + K / 2)]
    · rw [abs_of_neg hlt]; nlinarith [sq_nonneg (f x + K), hK_pos]
  have hpt_posK : ∀ x, Real.signedPow 2 (f x - K) ≤ (f x) ^ 2 - K ^ 2 / 2 := fun x ↦ by
    rw [Real.signedPow_two]
    rcases le_or_gt 0 (f x - K) with hge | hlt
    · rw [abs_of_nonneg hge]; nlinarith [sq_nonneg (f x - K), hK_pos]
    · rw [abs_of_neg hlt]; nlinarith [sq_nonneg (f x - K / 2)]
  have hΦ_negK : 0 ≤ Φ (-K) := by
    have hle := integral_mono (f := fun _ ↦ K ^ 2 / 2 - _)
      ((integrable_const (K ^ 2 / 2)).sub hf_sq) (hsub_int (-K)) hpt_negK
    rw [integral_sub (integrable_const _) hf_sq, integral_const, smul_eq_mul] at hle
    dsimp [Φ]; dsimp [A] at hAK; linarith
  have hΦ_posK : Φ K ≤ 0 := by
    have hle := integral_mono (g := fun _ ↦ _ - K ^ 2 / 2)
      (hsub_int K) (hf_sq.sub (integrable_const (K ^ 2 / 2))) hpt_posK
    rw [integral_sub hf_sq (integrable_const _), integral_const, smul_eq_mul] at hle
    dsimp [Φ]; dsimp [A] at hAK; linarith
  obtain ⟨k, -, hk⟩ := intermediate_value_Icc' (by linarith : -K ≤ K)
    hΦ_cont.continuousOn ⟨hΦ_posK, hΦ_negK⟩
  exact ⟨k, hk⟩

/-- Evaluating Chavel's $(L^1_1, L^{3/2})$ Sobolev inequality on `Real.signedPow 4 (f x - k)` at
the signed-square median `k` (where `∫ x, Real.signedPow 2 (f x - k) ∂μ = 0`) eliminates the
infimum shift `a` and yields
`S * (∫ x, (f x - k) ^ 6 ∂μ) ^ 2 ≤ (∫ x, 4 * |f x - k| ^ 3 * g x ∂μ) ^ 3`. -/
theorem integral_pow_six_sq_le_of_signed_sq_zero {f g : α → ℝ} {S k : ℝ}
    (hS : 0 ≤ S) (hf_meas : AEStronglyMeasurable f μ)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ)
    (hmed : ∫ x, Real.signedPow 2 (f x - k) ∂μ = 0)
    (hsob : ∀ a : ℝ,
      S * (∫ x, |Real.signedPow 4 (f x - k) - a| ^ ((3 : ℝ) / 2) ∂μ) ^ 2 ≤
        (∫ x, 4 * |f x - k| ^ 3 * g x ∂μ) ^ 3) :
    S * (∫ x, (f x - k) ^ 6 ∂μ) ^ 2 ≤ (∫ x, 4 * |f x - k| ^ 3 * g x ∂μ) ^ 3 := by
  set h : α → ℝ := fun x ↦ Real.signedPow 4 (f x - k)
  have hh_meas : AEStronglyMeasurable h μ :=
    ((Real.continuous_signedPow (by norm_num)).comp
      (continuous_id.sub continuous_const)).comp_aestronglyMeasurable hf_meas
  have hh_pow : ∀ x, |h x| ^ ((3 : ℝ) / 2) = (f x - k) ^ 6 := fun x ↦ by
    dsimp [h]
    rw [Real.abs_signedPow (by norm_num), ← Real.rpow_mul (abs_nonneg _),
      show (4 : ℝ) * ((3 : ℝ) / 2) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) _
  have hh_int : Integrable (fun x ↦ |h x| ^ ((3 : ℝ) / 2)) μ := by
    simp_rw [hh_pow]; exact integrable_pow_six_sub hf_meas hf6 k
  have hh_bal : ∫ x, Real.signedPow ((1 : ℝ) / 2) (h x) ∂μ = 0 := by
    have hcomp : ∀ x, Real.signedPow ((1 : ℝ) / 2) (h x) = Real.signedPow 2 (f x - k) := fun x ↦ by
      dsimp [h]; rw [Real.signedPow_signedPow (by norm_num) (by norm_num)]; norm_num
    simp_rw [hcomp]; exact hmed
  have h0 : ∫ x, (f x - k) ^ 6 ∂μ ≤ ∫ x, |h x - 0| ^ ((3 : ℝ) / 2) ∂μ := by
    simpa only [hh_pow] using integral_abs_rpow_three_div_two_le_sub hh_meas hh_int hh_bal 0
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _) h0 2) hS).trans
    (hsob 0)

/-- Li's zero-signed-square $L^6$ gradient bound: on a finite-measure space, if
`∫ x, Real.signedPow 2 (f x) ∂μ = 0` and `(f, g)` satisfies Chavel's $(L^1_1, L^{3/2})$ Sobolev
inequality on `Real.signedPow 4 f`, then
`(S ^ (2 / 3) / 16) * (∫ x, (f x) ^ 6 ∂μ) ^ (1 / 3) ≤ ∫ x, (g x) ^ 2 ∂μ`. -/
theorem sobolev_l6_le_of_signed_sq_zero {f g : α → ℝ} {S : ℝ}
    (hS : 0 ≤ S) (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hmed : ∫ x, Real.signedPow 2 (f x) ∂μ = 0)
    (hsob : ∀ a : ℝ,
      S * (∫ x, |Real.signedPow 4 (f x) - a| ^ ((3 : ℝ) / 2) ∂μ) ^ 2 ≤
        (∫ x, 4 * |f x| ^ 3 * g x ∂μ) ^ 3) :
    (S ^ ((2 : ℝ) / 3) / 16) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) ≤
      ∫ x, (g x) ^ 2 ∂μ :=
  sobolev_l6_le_of_pow_six_sq_le hS hf_meas hg_meas hf6 hg2 hg_nn <| by
    simpa only [sub_zero] using integral_pow_six_sq_le_of_signed_sq_zero (k := 0) hS hf_meas hf6
      (by simpa only [sub_zero] using hmed) (by simpa only [sub_zero] using hsob)

private lemma measureReal_univ_mul_sq_div_two_le_of_nonneg {f : α → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_sq : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hmed : ∫ x, Real.signedPow 2 (f x - k) ∂μ = 0) :
    μ.real Set.univ * k ^ 2 / 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set S_pos : Set α := {x | k ≤ f x}
  have hS_null : NullMeasurableSet S_pos μ :=
    aestronglyMeasurable_const.nullMeasurableSet_le hf_meas
  have hsub_sq_int : Integrable (fun x ↦ (f x - k) ^ 2) μ := by
    refine integrable_of_bound_rpow
      (((continuous_pow 2).comp (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
        hf_meas) (hf_sq.const_mul 2) (C := 2 * k ^ 2) fun x ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (f x + k)]
  have hsplit_sp := integral_add_compl₀ hS_null (integrable_signedPow_two_sub hf_meas hf_sq k)
  rw [hmed] at hsplit_sp
  have h_on_pos : ∫ x in S_pos, Real.signedPow 2 (f x - k) ∂μ =
      ∫ x in S_pos, (f x - k) ^ 2 ∂μ :=
    setIntegral_congr_ae₀ hS_null (.of_forall fun x hx ↦ by
      rw [Real.signedPow_two, abs_of_nonneg (sub_nonneg.mpr hx), sq])
  have h_on_neg : ∫ x in S_posᶜ, Real.signedPow 2 (f x - k) ∂μ =
      -∫ x in S_posᶜ, (f x - k) ^ 2 ∂μ := by
    rw [← integral_neg]
    exact setIntegral_congr_ae₀ hS_null.compl (.of_forall fun x hx ↦ by
      rw [Real.signedPow_two, abs_of_neg (sub_neg.mpr (lt_of_not_ge hx))]; ring)
  have hbound_pos : ∫ x in S_pos, (f x - k) ^ 2 ∂μ ≤
      (∫ x in S_pos, (f x) ^ 2 ∂μ) - μ.real S_pos * k ^ 2 := by
    have hle : ∫ x in S_pos, (f x - k) ^ 2 ∂μ ≤ ∫ x in S_pos, ((f x) ^ 2 - k ^ 2) ∂μ := by
      refine setIntegral_mono_ae_restrict hsub_sq_int.integrableOn
        (hf_sq.sub (integrable_const (k ^ 2))).integrableOn ?_
      filter_upwards [ae_restrict_mem₀ hS_null] with x hx
      have hkx : k ≤ f x := hx; nlinarith
    rwa [integral_sub hf_sq.integrableOn (integrable_const _).integrableOn, setIntegral_const,
      smul_eq_mul] at hle
  have hbound_neg : μ.real S_posᶜ * (k ^ 2 / 2) - ∫ x in S_posᶜ, (f x) ^ 2 ∂μ ≤
      ∫ x in S_posᶜ, (f x - k) ^ 2 ∂μ := by
    have hle : ∫ x in S_posᶜ, (k ^ 2 / 2 - (f x) ^ 2) ∂μ ≤ ∫ x in S_posᶜ, (f x - k) ^ 2 ∂μ :=
      setIntegral_mono_ae_restrict ((integrable_const (k ^ 2 / 2)).sub hf_sq).integrableOn
        hsub_sq_int.integrableOn (.of_forall fun x ↦ by nlinarith [sq_nonneg (2 * f x - k)])
    rwa [integral_sub (integrable_const _).integrableOn hf_sq.integrableOn, setIntegral_const,
      smul_eq_mul] at hle
  have hsplit_f2 := integral_add_compl₀ hS_null hf_sq
  have hvol_split : μ.real S_pos + μ.real S_posᶜ = μ.real Set.univ := by
    simpa [setIntegral_const, integral_const] using
      integral_add_compl₀ hS_null (integrable_const (1 : ℝ))
  nlinarith [show 0 ≤ μ.real S_pos * (k ^ 2 / 2) by positivity]

/-- Symmetric signed-median $L^2$ lower bound: whenever `∫ x, Real.signedPow 2 (f x - k) ∂μ = 0` on
a finite-measure space `(α, μ)`, one has `μ.real Set.univ * k ^ 2 / 2 ≤ ∫ x, (f x) ^ 2 ∂μ` for both
`k ≥ 0` and `k < 0` (handling `k < 0` by sign symmetry `(f, k) ↦ (-f, -k)`). -/
theorem measureReal_univ_mul_sq_div_two_le_integral_sq {f : α → ℝ} {k : ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_sq : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hmed : ∫ x, Real.signedPow 2 (f x - k) ∂μ = 0) :
    μ.real Set.univ * k ^ 2 / 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  rcases le_or_gt 0 k with hk | hk
  · exact measureReal_univ_mul_sq_div_two_le_of_nonneg hk hf_meas hf_sq hmed
  · have hmed_neg : ∫ x, Real.signedPow 2 ((-f) x - (-k)) ∂μ = 0 := by
      have heq : (fun x ↦ Real.signedPow 2 ((-f) x - (-k))) =
          fun x ↦ -Real.signedPow 2 (f x - k) := by
        ext x; simpa only [Pi.neg_apply, show -f x - (-k) = -(f x - k) by ring] using
          Real.signedPow_neg 2 (f x - k)
      rw [heq, integral_neg, hmed, neg_zero]
    have hsq_neg : (fun x ↦ ((-f) x) ^ 2) = fun x ↦ (f x) ^ 2 := by ext x; simp
    simpa only [neg_sq, hsq_neg] using measureReal_univ_mul_sq_div_two_le_of_nonneg
      (neg_nonneg.mpr hk.le) hf_meas.neg (by rwa [hsq_neg]) hmed_neg

/-- Li's median-shifted $(L^1_1, L^{3/2}) \to (L^2_1, L^6)$ Sobolev transfer inequality: on a
finite-measure space of positive volume `V = μ.real Set.univ > 0`, if `(f, g)` satisfies Chavel's
$(L^1_1, L^{3/2})$ Sobolev inequality on `Real.signedPow 4 (f - k)` for every shift `k : ℝ`, then
`(S ^ (2 / 3) / 8) * ((1 / 2 ^ (8 / 3)) * (∫ f ^ 6) ^ (1 / 3) - V ^ (-2 / 3) * ∫ f ^ 2)`
is bounded above by `∫ g ^ 2`. -/
theorem sobolev_median_transfer_l6 {f g : α → ℝ} {S : ℝ}
    (hV : 0 < μ.real Set.univ) (hS : 0 ≤ S)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hsob : ∀ k a : ℝ,
      S * (∫ x, |Real.signedPow 4 (f x - k) - a| ^ ((3 : ℝ) / 2) ∂μ) ^ 2 ≤
        (∫ x, 4 * |f x - k| ^ 3 * g x ∂μ) ^ 3) :
    (S ^ ((2 : ℝ) / 3) / 8) *
        ((1 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) -
          (μ.real Set.univ) ^ (-(2 : ℝ) / 3) * ∫ x, (f x) ^ 2 ∂μ) ≤
      ∫ x, (g x) ^ 2 ∂μ := by
  have hf2 := integrable_sq_of_integrable_pow_six hf_meas hf6
  obtain ⟨k, hk_med⟩ := exists_signed_sq_median hf_meas hf2
  have hfk6 := integrable_pow_six_sub hf_meas hf6 k
  have hstep1 := sobolev_l6_le_of_signed_sq_zero (f := fun x ↦ f x - k) hS
    (hf_meas.sub aestronglyMeasurable_const) hg_meas hfk6 hg2 hg_nn hk_med (hsob k)
  set V := μ.real Set.univ
  set I6 := ∫ x, (f x) ^ 6 ∂μ
  set J6 := ∫ x, (f x - k) ^ 6 ∂μ
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have hJ6_nn : 0 ≤ J6 := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have halmost : I6 / 32 - k ^ 6 * V ≤ J6 := by
    have hle := integral_mono (g := fun x ↦ 32 * ((f x - k) ^ 6 + k ^ 6))
      hf6 ((hfk6.add (integrable_const (k ^ 6))).const_mul 32) fun x ↦ by
        simpa only [sub_add_cancel] using conv_pow_six_add (f x - k) k
    rw [integral_const_mul, integral_add hfk6 (integrable_const _), integral_const,
      smul_eq_mul, mul_comm V (k ^ 6)] at hle; linarith
  set A := (1 / (2 : ℝ) ^ ((5 : ℝ) / 3)) * I6 ^ ((1 : ℝ) / 3)
  set B := k ^ 2 * V ^ ((1 : ℝ) / 3)
  have hAB_diff : A - B ≤ J6 ^ ((1 : ℝ) / 3) := by
    rcases le_or_gt (A - B) 0 with hneg | hpos
    · exact hneg.trans (Real.rpow_nonneg hJ6_nn _)
    · have hA3 : A ^ 3 = I6 / 32 := by
        dsimp [A]
        rw [mul_pow, one_div, inv_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (I6 ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul hI6_nn]; norm_num; ring
      have hB3 : B ^ 3 = k ^ 6 * V := by
        dsimp [B]
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (V ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hV.le]
        norm_num
      have hB_nn : 0 ≤ B := by positivity
      have hcube_le : (A - B) ^ 3 ≤ J6 := by
        nlinarith [sq_nonneg A, sq_nonneg B, mul_nonneg hB_nn (by linarith : 0 ≤ A - B)]
      have hrpow :=
        Real.rpow_le_rpow (pow_nonneg hpos.le 3) hcube_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (A - B) 3, ← Real.rpow_mul hpos.le] at hrpow
      norm_num at hrpow; linarith
  have hk_l2 := measureReal_univ_mul_sq_div_two_le_integral_sq hf_meas hf2 hk_med
  have hB_le : B ≤ 2 * V ^ (-(2 : ℝ) / 3) * ∫ x, (f x) ^ 2 ∂μ := by
    have hV_split : V ^ ((1 : ℝ) / 3) = V ^ (-(2 : ℝ) / 3) * V := by
      rw [← Real.rpow_add_one hV.ne']; norm_num
    dsimp [B]; rw [hV_split]
    linarith [mul_le_mul_of_nonneg_left hk_l2
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hV.le (-(2 : ℝ) / 3)))]
  have hA_half : A / 2 = (1 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * I6 ^ ((1 : ℝ) / 3) := by
    have h2 : (2 : ℝ) ^ ((8 : ℝ) / 3) = (2 : ℝ) ^ ((5 : ℝ) / 3) * 2 := by
      rw [← Real.rpow_add_one (by norm_num)]; norm_num
    dsimp [A]; rw [h2]; ring
  have hmain_inner :
      (1 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * I6 ^ ((1 : ℝ) / 3) -
        V ^ (-(2 : ℝ) / 3) * ∫ x, (f x) ^ 2 ∂μ ≤ (J6 ^ ((1 : ℝ) / 3)) / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmain_inner (by positivity : 0 ≤ S ^ ((2 : ℝ) / 3) / 8)
  linarith [show (S ^ ((2 : ℝ) / 3) / 8) * (J6 ^ ((1 : ℝ) / 3) / 2) =
    (S ^ ((2 : ℝ) / 3) / 16) * J6 ^ ((1 : ℝ) / 3) by ring]

/-- Explicit $(L^2_1, L^6)$ Sobolev embedding bound for general positive finite volume
`V = μ.real Set.univ > 0`:
`(min (S ^ (2 / 3) / 8) (V ^ (2 / 3)) / 2 ^ (8 / 3)) * (∫ f ^ 6) ^ (1 / 3) ≤ ∫ f ^ 2 + ∫ g ^ 2`. -/
theorem sobolev_l21_to_l6_le {f g : α → ℝ} {S : ℝ}
    (hV : 0 < μ.real Set.univ) (hS : 0 ≤ S)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hsob : ∀ k a : ℝ,
      S * (∫ x, |Real.signedPow 4 (f x - k) - a| ^ ((3 : ℝ) / 2) ∂μ) ^ 2 ≤
        (∫ x, 4 * |f x - k| ^ 3 * g x ∂μ) ^ 3) :
    (min (S ^ ((2 : ℝ) / 3) / 8) ((μ.real Set.univ) ^ ((2 : ℝ) / 3)) /
        (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) ≤
      ∫ x, (f x) ^ 2 ∂μ + ∫ x, (g x) ^ 2 ∂μ := by
  have htrans := sobolev_median_transfer_l6 hV hS hf_meas hg_meas hf6 hg2 hg_nn hsob
  set V := μ.real Set.univ
  set C := min (S ^ ((2 : ℝ) / 3) / 8) (V ^ ((2 : ℝ) / 3))
  have hC_nn : 0 ≤ C := le_min (by positivity) (Real.rpow_nonneg hV.le _)
  have hf2_nn : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hg2_nn : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  set X := (1 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) -
      V ^ (-(2 : ℝ) / 3) * ∫ x, (f x) ^ 2 ∂μ
  have hCX : C * X ≤ ∫ x, (g x) ^ 2 ∂μ := by
    rcases le_or_gt X 0 with hX | hX
    · exact (mul_nonpos_of_nonneg_of_nonpos hC_nn hX).trans hg2_nn
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hX.le).trans htrans
  have hCV_le_one : C * V ^ (-(2 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hV.le _)).trans_eq
      (by rw [← Real.rpow_add hV]; norm_num)
  dsimp [X] at hCX
  nlinarith [show (C / (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) =
    C * ((1 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3)) by ring]

/-- Explicit $(L^2_1, L^6)$ Sobolev embedding bound when total volume satisfies
`0.94 ≤ μ.real Set.univ` (e.g., on any closed hyperbolic $3$-manifold):
`(min (S ^ (2 / 3) / 8) (1 / 1.05) / 2 ^ (8 / 3)) * (∫ f ^ 6) ^ (1 / 3) ≤ ∫ f ^ 2 + ∫ g ^ 2`. -/
theorem sobolev_l21_to_l6_le_of_vol_ge {f g : α → ℝ} {S : ℝ}
    (hV : (0.94 : ℝ) ≤ μ.real Set.univ) (hS : 0 ≤ S)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf6 : Integrable (fun x ↦ (f x) ^ 6) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hg_nn : ∀ x, 0 ≤ g x)
    (hsob : ∀ k a : ℝ,
      S * (∫ x, |Real.signedPow 4 (f x - k) - a| ^ ((3 : ℝ) / 2) ∂μ) ^ 2 ≤
        (∫ x, 4 * |f x - k| ^ 3 * g x ∂μ) ^ 3) :
    (min (S ^ ((2 : ℝ) / 3) / 8) (1 / 1.05) /
        (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (f x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) ≤
      ∫ x, (f x) ^ 2 ∂μ + ∫ x, (g x) ^ 2 ∂μ := by
  have hgen := sobolev_l21_to_l6_le (by linarith) hS hf_meas hg_meas hf6 hg2 hg_nn hsob
  have hnum : (1 / 1.05 : ℝ) ≤ (μ.real Set.univ) ^ ((2 : ℝ) / 3) := by
    have hcube : (1 / 1.05 : ℝ) ^ (3 : ℝ) ≤ (0.94 : ℝ) ^ (2 : ℝ) := by norm_num
    have hrpow := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num] at hrpow
    exact hrpow.trans (Real.rpow_le_rpow (by norm_num) hV (by norm_num))
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (min_le_min_left _ hnum) (by positivity))
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _) _)).trans hgen

/-- Kato-inequality $(L^2_1, L^6)$ Sobolev bound for vector/form/spinor norm pairs
`(u, du)` where `g` is a scalar gradient-norm density of `u` satisfying `0 ≤ g` and `g ≤ᵐ[μ] du`. -/
theorem sobolev_l21_to_l6_le_of_kato {u g du : α → ℝ} {S : ℝ}
    (hV : 0 < μ.real Set.univ) (hS : 0 ≤ S)
    (hu_meas : AEStronglyMeasurable u μ) (hg_meas : AEStronglyMeasurable g μ)
    (hu6 : Integrable (fun x ↦ (u x) ^ 6) μ) (hdu2 : Integrable (fun x ↦ (du x) ^ 2) μ)
    (hg_nn : ∀ x, 0 ≤ g x) (hkato : g ≤ᵐ[μ] du)
    (hsob : ∀ k a : ℝ,
      S * (∫ x, |Real.signedPow 4 (u x - k) - a| ^ ((3 : ℝ) / 2) ∂μ) ^ 2 ≤
        (∫ x, 4 * |u x - k| ^ 3 * g x ∂μ) ^ 3) :
    (min (S ^ ((2 : ℝ) / 3) / 8) ((μ.real Set.univ) ^ ((2 : ℝ) / 3)) /
        (2 : ℝ) ^ ((8 : ℝ) / 3)) * (∫ x, (u x) ^ 6 ∂μ) ^ ((1 : ℝ) / 3) ≤
      ∫ x, (u x) ^ 2 ∂μ + ∫ x, (du x) ^ 2 ∂μ := by
  have hg2_ae : (fun x ↦ (g x) ^ 2) ≤ᵐ[μ] fun x ↦ (du x) ^ 2 := by
    filter_upwards [hkato] with x hx using pow_le_pow_left₀ (hg_nn x) hx 2
  have hg2 : Integrable (fun x ↦ (g x) ^ 2) μ := by
    refine Integrable.mono' hdu2 (hg_meas.pow 2) ?_
    filter_upwards [hg2_ae] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  linarith [sobolev_l21_to_l6_le hV hS hu_meas hg_meas hu6 hg2 hg_nn hsob,
    integral_mono_ae hg2 hdu2 hg2_ae]

/-- Finite-volume Hölder $L^6 \to L^4$ inequality:
`(∫ x, (u x) ^ 4 ∂μ) ^ (1 / 4) ≤ (μ.real Set.univ) ^ (1 / 12) * (∫ x, (u x) ^ 6 ∂μ) ^ (1 / 6)`. -/
theorem integral_pow_four_rpow_le_measureReal_mul_pow_six {u : α → ℝ}
    (hu_meas : AEStronglyMeasurable u μ) (hu6 : Integrable (fun x ↦ (u x) ^ 6) μ) :
    (∫ x, (u x) ^ 4 ∂μ) ^ ((1 : ℝ) / 4) ≤
      (μ.real Set.univ) ^ ((1 : ℝ) / 12) * (∫ x, (u x) ^ 6 ∂μ) ^ ((1 : ℝ) / 6) := by
  have hu4_eq : ∀ x, ((u x) ^ 4) ^ ((3 : ℝ) / 2) = (u x) ^ 6 := fun x ↦ by
    have h4 : (u x) ^ 4 = |u x| ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]
    rw [h4, ← Real.rpow_mul (abs_nonneg _),
      show (4 : ℝ) * ((3 : ℝ) / 2) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Even.pow_abs (by decide)]
  have hu4_mem : MemLp (fun x ↦ (u x) ^ 4) (ENNReal.ofReal ((3 : ℝ) / 2)) μ := by
    refine (integrable_norm_rpow_iff (f := fun x ↦ (u x) ^ 4)
      (hu_meas.pow 4) (by simp) (by simp)).mp ?_
    have heq : (fun x ↦ ‖(u x) ^ 4‖ ^ (ENNReal.ofReal ((3 : ℝ) / 2)).toReal) =
        fun x ↦ (u x) ^ 6 := by
      ext x; rw [ENNReal.toReal_ofReal (by norm_num),
        Real.norm_of_nonneg (Even.pow_nonneg (by decide) _), hu4_eq x]
    rwa [heq]
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.HolderConjugate (3 / 2) 3)
    (.of_forall fun x ↦ Even.pow_nonneg (by decide) _) (.of_forall fun _ ↦ zero_le_one)
    hu4_mem (memLp_const 1)
  simp only [mul_one, hu4_eq, Real.one_rpow, integral_const, smul_eq_mul] at hhold
  have hu4_nn : 0 ≤ ∫ x, (u x) ^ 4 ∂μ := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have hu6_nn : 0 ≤ ∫ x, (u x) ^ 6 ∂μ := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have hrpow := Real.rpow_le_rpow hu4_nn hhold (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu6_nn,
    ← Real.rpow_mul measureReal_nonneg, show (1 : ℝ) / (3 / 2) * (1 / 4) = 1 / 6 by norm_num,
    show (1 : ℝ) / 3 * (1 / 4) = 1 / 12 by norm_num, mul_comm] at hrpow
  exact hrpow

end FiniteMeasureSobolev

section ScaleFreeInterpolation

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Scale-free $L^2 \cap L^6 \to L^4$ Cauchy–Schwarz interpolation on any measure space:
`(∫ x, (u x) ^ 4 ∂ν) ^ 2 ≤ (∫ x, (u x) ^ 2 ∂ν) * (∫ x, (u x) ^ 6 ∂ν)`. -/
theorem sq_integral_pow_four_le_integral_sq_mul_pow_six {u : α → ℝ}
    (hu_meas : AEStronglyMeasurable u ν)
    (hu2 : Integrable (fun x ↦ (u x) ^ 2) ν) (hu6 : Integrable (fun x ↦ (u x) ^ 6) ν) :
    (∫ x, (u x) ^ 4 ∂ν) ^ 2 ≤ (∫ x, (u x) ^ 2 ∂ν) * ∫ x, (u x) ^ 6 ∂ν := by
  have hu3_sq : (fun x ↦ ((u x) ^ 3) ^ 2) = fun x ↦ (u x) ^ 6 := by ext x; ring
  have hu3_mem : MemLp (fun x ↦ (u x) ^ 3) 2 ν :=
    (memLp_two_iff_integrable_sq (hu_meas.pow 3)).mpr
      (by simpa only [Pi.pow_apply, hu3_sq] using hu6)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq hu_meas).mpr hu2) hu3_mem
  have hu4_eq : (fun x ↦ u x * (u x) ^ 3) = fun x ↦ (u x) ^ 4 := by ext x; ring
  rwa [hu4_eq, hu3_sq] at hcs

/-- Rooted scale-free $L^2 \cap L^6 \to L^4$ interpolation on any measure space:
`(∫ x, (u x) ^ 4 ∂ν) ^ (1 / 4) ≤ (∫ x, (u x) ^ 2 ∂ν) ^ (1 / 8) * (∫ x, (u x) ^ 6 ∂ν) ^ (1 / 8)`. -/
theorem integral_pow_four_rpow_le_rpow_sq_mul_pow_six {u : α → ℝ}
    (hu_meas : AEStronglyMeasurable u ν)
    (hu2 : Integrable (fun x ↦ (u x) ^ 2) ν) (hu6 : Integrable (fun x ↦ (u x) ^ 6) ν) :
    (∫ x, (u x) ^ 4 ∂ν) ^ ((1 : ℝ) / 4) ≤
      (∫ x, (u x) ^ 2 ∂ν) ^ ((1 : ℝ) / 8) * (∫ x, (u x) ^ 6 ∂ν) ^ ((1 : ℝ) / 8) := by
  have hcs := sq_integral_pow_four_le_integral_sq_mul_pow_six hu_meas hu2 hu6
  have h4_nn : 0 ≤ ∫ x, (u x) ^ 4 ∂ν := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have h2_nn : 0 ≤ ∫ x, (u x) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  have h6_nn : 0 ≤ ∫ x, (u x) ^ 6 ∂ν := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hcs (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h4_nn, Real.mul_rpow h2_nn h6_nn] at hrpow
  norm_num at hrpow; exact hrpow

/-- Squared-$L^4$ Gagliardo–Nirenberg interpolation paired with weighted Young's inequality:
`‖u‖_{L^4}^2 = (∫ u^4)^{1/2} ≤ (∫ u^2)^{1/4} * ((∫ u^6)^{1/3})^{3/4}`. -/
theorem integral_pow_four_rpow_half_le_sq_quarter_mul_pow_six {u : α → ℝ}
    (hu_meas : AEStronglyMeasurable u ν)
    (hu2 : Integrable (fun x ↦ (u x) ^ 2) ν) (hu6 : Integrable (fun x ↦ (u x) ^ 6) ν) :
    (∫ x, (u x) ^ 4 ∂ν) ^ ((1 : ℝ) / 2) ≤
      (∫ x, (u x) ^ 2 ∂ν) ^ ((1 : ℝ) / 4) *
        ((∫ x, (u x) ^ 6 ∂ν) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
  have hcs := sq_integral_pow_four_le_integral_sq_mul_pow_six hu_meas hu2 hu6
  have h4_nn : 0 ≤ ∫ x, (u x) ^ 4 ∂ν := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have h2_nn : 0 ≤ ∫ x, (u x) ^ 2 ∂ν := integral_nonneg fun x ↦ sq_nonneg _
  have h6_nn : 0 ≤ ∫ x, (u x) ^ 6 ∂ν := integral_nonneg fun x ↦ Even.pow_nonneg (by decide) _
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hcs (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h4_nn, Real.mul_rpow h2_nn h6_nn] at hrpow
  rw [← Real.rpow_mul h6_nn]; norm_num at hrpow ⊢; exact hrpow

end ScaleFreeInterpolation

end MeasureTheory

namespace ContinuousLinearMap

section BlockOp3ArrowNorm

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup E₃]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂] [SeminormedAddCommGroup F₃]
  [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂] [NormedSpace 𝕜 E₃]
  [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜 F₃]

private lemma norm_sq_blockOp3_arrow_apply_le
    (B : E₃ →L[𝕜] F₁) (C : E₃ →L[𝕜] F₂)
    (D : E₁ →L[𝕜] F₃) (E : E₂ →L[𝕜] F₃) (F : E₃ →L[𝕜] F₃)
    (x : WithLp 2 (E₁ × WithLp 2 (E₂ × E₃))) :
    ‖blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
        (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E F x‖ ^ 2 ≤
      ‖B‖ ^ 2 * ‖x.snd.snd‖ ^ 2 + ‖C‖ ^ 2 * ‖x.snd.snd‖ ^ 2 +
        (‖D‖ * ‖x.fst‖ + ‖E‖ * ‖x.snd.fst‖ + ‖F‖ * ‖x.snd.snd‖) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    blockOp3_apply_fst, blockOp3_apply_snd_fst, blockOp3_apply_snd_snd]
  simp only [zero_apply, zero_add]
  have hB : ‖B x.snd.snd‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖x.snd.snd‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm x.snd.snd) 2
  have hC : ‖C x.snd.snd‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖x.snd.snd‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm x.snd.snd) 2
  have htri : ‖D x.fst + E x.snd.fst + F x.snd.snd‖ ≤
      ‖D‖ * ‖x.fst‖ + ‖E‖ * ‖x.snd.fst‖ + ‖F‖ * ‖x.snd.snd‖ :=
    (norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans (add_le_add (D.le_opNorm x.fst) (E.le_opNorm x.snd.fst)))
      (F.le_opNorm x.snd.snd)
  linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]

/-- Symmetric operator-norm bound for the $3 \times 3$ arrow-block operator
`blockOp3 0 0 B 0 0 C D E F`:
`‖blockOp3 0 0 B 0 0 C D E F‖ ≤ 3 * max ‖B‖ (max ‖C‖ (max ‖D‖ (max ‖E‖ ‖F‖)))`. -/
theorem norm_blockOp3_arrow_le
    (B : E₃ →L[𝕜] F₁) (C : E₃ →L[𝕜] F₂)
    (D : E₁ →L[𝕜] F₃) (E : E₂ →L[𝕜] F₃) (F : E₃ →L[𝕜] F₃) :
    ‖blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
        (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E F‖ ≤
      3 * max ‖B‖ (max ‖C‖ (max ‖D‖ (max ‖E‖ ‖F‖))) := by
  set M := max ‖B‖ (max ‖C‖ (max ‖D‖ (max ‖E‖ ‖F‖)))
  have hB : ‖B‖ ≤ M := le_max_left _ _
  have hC : ‖C‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hD : ‖D‖ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hE : ‖E‖ ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hF : ‖F‖ ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hM_nn : 0 ≤ M := (norm_nonneg B).trans hB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq := norm_sq_blockOp3_arrow_apply_le B C D E F x
  have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd.fst‖ ^ 2 + ‖x.snd.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; ring
  have hB2 : ‖B‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hC2 : ‖C‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hC 2
  have hlin : ‖D‖ * ‖x.fst‖ + ‖E‖ * ‖x.snd.fst‖ + ‖F‖ * ‖x.snd.snd‖ ≤
      M * (‖x.fst‖ + ‖x.snd.fst‖ + ‖x.snd.snd‖) := by
    nlinarith [norm_nonneg x.fst, norm_nonneg x.snd.fst, norm_nonneg x.snd.snd]
  have h1 := pow_le_pow_left₀ (by positivity) hlin 2
  have htot : ‖blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
      (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E F x‖ ^ 2 ≤ (3 * M * ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg M, sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.fst‖, sq_nonneg ‖x.snd.snd‖,
      sq_nonneg (‖x.fst‖ - ‖x.snd.fst‖), sq_nonneg (‖x.fst‖ - ‖x.snd.snd‖),
      sq_nonneg (‖x.snd.fst‖ - ‖x.snd.snd‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htot

/-- Sharp asymmetric operator-norm bound for `blockOp3 0 0 B 0 0 C D E F`: if `‖B‖ ≤ M`,
`‖C‖ ≤ √2 * M`, `‖D‖ ≤ M`, `‖E‖ ≤ M`, and `‖F‖ ≤ K` (`0 ≤ M`, `0 ≤ K`), then
`‖blockOp3 0 0 B 0 0 C D E F‖ ≤ 2 * max (√2 * M) K`. -/
theorem norm_blockOp3_arrow_le_two_max
    (B : E₃ →L[𝕜] F₁) (C : E₃ →L[𝕜] F₂)
    (D : E₁ →L[𝕜] F₃) (E : E₂ →L[𝕜] F₃) (F : E₃ →L[𝕜] F₃)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ √2 * M) (hD : ‖D‖ ≤ M) (hE : ‖E‖ ≤ M) (hF : ‖F‖ ≤ K) :
    ‖blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
        (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E F‖ ≤ 2 * max (√2 * M) K := by
  set R := max (√2 * M) K
  have hR_nn : 0 ≤ R := hK.trans (le_max_right _ _)
  have h2M2 : 2 * M ^ 2 ≤ R ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (le_max_left (√2 * M) K) 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hK2 : K ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hK (le_max_right _ _) 2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq := norm_sq_blockOp3_arrow_apply_le B C D E F x
  have hx_sq : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd.fst‖ ^ 2 + ‖x.snd.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; ring
  have hB2 : ‖B‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hC2 : ‖C‖ ^ 2 ≤ 2 * M ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hC 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
  have hlin : ‖D‖ * ‖x.fst‖ + ‖E‖ * ‖x.snd.fst‖ + ‖F‖ * ‖x.snd.snd‖ ≤
      M * (‖x.fst‖ + ‖x.snd.fst‖) + K * ‖x.snd.snd‖ := by
    nlinarith [norm_nonneg x.fst, norm_nonneg x.snd.fst, norm_nonneg x.snd.snd]
  have h1 := pow_le_pow_left₀ (by positivity) hlin 2
  have htot : ‖blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
      (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E F x‖ ^ 2 ≤ (2 * R * ‖x‖) ^ 2 := by
    nlinarith [sq_nonneg M, sq_nonneg ‖x.fst‖, sq_nonneg ‖x.snd.fst‖, sq_nonneg ‖x.snd.snd‖,
      sq_nonneg (M * (‖x.fst‖ + ‖x.snd.fst‖) - K * ‖x.snd.snd‖), sq_nonneg (‖x.fst‖ - ‖x.snd.fst‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htot

/-- Off-diagonal Kato–Rellich decomposition bound for `blockOp3 0 0 B 0 0 C D E 0`: when
`‖B‖, ‖D‖, ‖E‖ ≤ M` and `‖C‖ ≤ √2 * M` (`0 ≤ M`), one has
`‖blockOp3 0 0 B 0 0 C D E 0 x‖ ≤ 3 * M * ‖x‖` (in fact `≤ √3 * M * ‖x‖`). -/
theorem norm_blockOp3_arrow_zero_diag_le
    (B : E₃ →L[𝕜] F₁) (C : E₃ →L[𝕜] F₂)
    (D : E₁ →L[𝕜] F₃) (E : E₂ →L[𝕜] F₃)
    {M : ℝ} (hM : 0 ≤ M)
    (hB : ‖B‖ ≤ M) (hC : ‖C‖ ≤ √2 * M) (hD : ‖D‖ ≤ M) (hE : ‖E‖ ≤ M)
    (x : WithLp 2 (E₁ × WithLp 2 (E₂ × E₃))) :
    ‖blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
        (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E (0 : E₃ →L[𝕜] F₃) x‖ ≤
      3 * M * ‖x‖ := by
  have hop := norm_blockOp3_arrow_le_two_max B C D E (0 : E₃ →L[𝕜] F₃)
    hM le_rfl hB hC hD hE (by simp)
  rw [max_eq_left (by positivity)] at hop
  have h2sqrt2 : 2 * (√2 * M) ≤ 3 * M := by
    have hsq2 : √2 ≤ (3 : ℝ) / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  set T := blockOp3 (0 : E₁ →L[𝕜] F₁) (0 : E₂ →L[𝕜] F₁) B
      (0 : E₁ →L[𝕜] F₂) (0 : E₂ →L[𝕜] F₂) C D E (0 : E₃ →L[𝕜] F₃)
  exact (T.le_opNorm x).trans <|
    (mul_le_mul_of_nonneg_right hop (norm_nonneg x)).trans
      (mul_le_mul_of_nonneg_right h2sqrt2 (norm_nonneg x))

end BlockOp3ArrowNorm

end ContinuousLinearMap

/-! ### Concrete `[Nontrivial]` Witnesses -/

namespace MeasureTheory

/-- Concrete two-point test function `false ↦ -1`, `true ↦ 1` on `[Nontrivial] Bool`. -/
def boolSignedMedianWitness : Bool → ℝ
  | false => -1
  | true => 1

/-- Unfolds `boolSignedMedianWitness` on `Bool`. -/
theorem boolSignedMedianWitness_def (b : Bool) :
    boolSignedMedianWitness b = if b then 1 else -1 := by cases b <;> rfl

@[simp, grind =] theorem boolSignedMedianWitness_false : boolSignedMedianWitness false = -1 := rfl

@[simp, grind =] theorem boolSignedMedianWitness_true : boolSignedMedianWitness true = 1 := rfl

/-- Concrete `[Nontrivial]` two-point counting-measure witness on `Bool` (`V = 2 > 0`) verifying
`exists_signed_sq_median`, `sobolev_l6_le_of_pow_six_sq_le`, and `sobolev_median_transfer_l6`
with strictly positive $L^6$ and gradient $L^2$ norms. -/
theorem exists_bool_sobolev_median_transfer_witness :
    Nontrivial Bool ∧ (Measure.count : Measure Bool).real Set.univ = 2 ∧
      ∫ b, Real.signedPow 2 (boolSignedMedianWitness b - 0) ∂Measure.count = 0 ∧
      0 < ∫ b, (boolSignedMedianWitness b) ^ 6 ∂Measure.count ∧
      ((1 : ℝ) ^ ((2 : ℝ) / 3) / 16) *
          (∫ b, (boolSignedMedianWitness b) ^ 6 ∂Measure.count) ^ ((1 : ℝ) / 3) ≤
        ∫ _ : Bool, (1 : ℝ) ^ 2 ∂Measure.count := by
  have hvol : (Measure.count : Measure Bool).real Set.univ = 2 := by
    rw [Measure.count_real_univ]; norm_num
  have hmed : ∫ b, Real.signedPow 2 (boolSignedMedianWitness b - 0) ∂Measure.count = 0 := by
    rw [integral_fintype Integrable.of_finite]; simp
  have hf6_eq : ∫ b, (boolSignedMedianWitness b) ^ 6 ∂Measure.count = 2 := by
    rw [integral_fintype Integrable.of_finite]; simp; norm_num
  refine ⟨inferInstance, hvol, hmed, by linarith, ?_⟩
  have hrhs : ∫ b, 4 * |boolSignedMedianWitness b| ^ 3 * (1 : ℝ) ∂Measure.count = 8 := by
    rw [integral_fintype Integrable.of_finite]; simp; norm_num
  exact sobolev_l6_le_of_pow_six_sq_le zero_le_one Measurable.of_discrete.aestronglyMeasurable
    aestronglyMeasurable_const Integrable.of_finite Integrable.of_finite (fun _ ↦ zero_le_one)
    (by rw [hf6_eq, hrhs]; norm_num)

end MeasureTheory

namespace ContinuousLinearMap

/-- Concrete `[Nontrivial]` witness on `ℝ` exercising `blockOp3 0 0 B 0 0 C D E F` and both
symmetric and asymmetric operator-norm bounds with nonzero operator norm. -/
theorem exists_real_blockOp3_arrow_witness :
    ∃ A : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) →L[ℝ] WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)),
      A = blockOp3 0 0 (.id ℝ ℝ) 0 0 (.id ℝ ℝ) (.id ℝ ℝ) (.id ℝ ℝ) (.id ℝ ℝ) ∧
      0 < ‖A‖ ∧ ‖A‖ ≤ 2 * √2 ∧ ‖A‖ ≤ 3 := by
  let I := ContinuousLinearMap.id ℝ ℝ
  let A := blockOp3 (0 : ℝ →L[ℝ] ℝ) (0 : ℝ →L[ℝ] ℝ) I
      (0 : ℝ →L[ℝ] ℝ) (0 : ℝ →L[ℝ] ℝ) I I I I
  refine ⟨A, rfl, ?_, ?_, ?_⟩
  · set v : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) := WithLp.toLp 2 (1, WithLp.toLp 2 (0, 0))
    have hv_sq : ‖v‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp [v]
    have hAv_sq : ‖A v‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp [A, I, v]
    have hle := A.le_opNorm v
    rw [show ‖v‖ = 1 by nlinarith [norm_nonneg v], mul_one] at hle
    exact (by nlinarith [norm_nonneg (A v)] : 0 < ‖A v‖).trans_le hle
  · have hI : ‖I‖ ≤ 1 := by simp [I]
    have hsqrt2 : (1 : ℝ) ≤ √2 * 1 := by
      rw [mul_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    simpa only [A, show max (√2 * 1) 1 = √2 from by rw [mul_one]; exact max_eq_left (by linarith)]
      using norm_blockOp3_arrow_le_two_max I I I I I zero_le_one zero_le_one
        hI (hI.trans hsqrt2) hI hI hI
  · simpa [A, show ‖I‖ = 1 from ContinuousLinearMap.norm_id] using
      norm_blockOp3_arrow_le I I I I I

end ContinuousLinearMap
