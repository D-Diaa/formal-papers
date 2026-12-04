module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import Mathlib.Probability.CDF

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multi-Level Gaussian Parisi Cascades and Quadratic Closed Forms

This module formalizes product-space iterated `r`-level Parisi log-moment cascade operators
`parisiCascadeSeq` and exact closed-form evaluation of quadratic Gaussian cascades of arbitrary
replica-symmetry-breaking depth `r` across both positive and negative denominator regimes.

## Main declarations

- `ProbabilityTheory.parisiCascadeSeq`, `ProbabilityTheory.parisiCascadeSeq_zero`,
  `ProbabilityTheory.parisiCascadeSeq_succ`, `ProbabilityTheory.ParisiCascadeIntegrable`,
  `ProbabilityTheory.parisiCascadeSeq_const`, `ProbabilityTheory.parisiCascadeSeq_add_const`,
  `ProbabilityTheory.parisiCascadeSeq_mono`, `ProbabilityTheory.parisiCascadeSeq_mono_ae`,
  `ProbabilityTheory.parisiCascadeSeq_pi_sum`,
  `ProbabilityTheory.parisiCascadeSeq_pi_sum_const`,
  `ProbabilityTheory.integral_le_parisiCascadeSeq`,
  `ProbabilityTheory.parisiCascadeSeq_mono_exponent`,
  `ProbabilityTheory.tendsto_parisiLogMoment_nhdsGT_zero`,
  `ProbabilityTheory.parisiLogMoment_gaussianReal_abs`: multi-level Parisi cascade operator,
  factorized coordinate decoupling across product spaces, small-exponent limit, and half-normal
  log-moment evaluation.
- `ProbabilityTheory.parisiThetaSeq`, `ProbabilityTheory.parisiThetaLogSum`,
  `ProbabilityTheory.ParisiThetaAdmissible`, `ProbabilityTheory.parisiThetaSeq_eq_sub_sum`,
  `ProbabilityTheory.parisiThetaSeq_ne_zero_of_admissible`,
  `ProbabilityTheory.parisiThetaSeq_pos_of_sum_lt`, `ProbabilityTheory.parisiThetaSeq_neg_of_neg`,
  `ProbabilityTheory.parisiLogMoment_gaussianReal_add_mul_sq_div`,
  `ProbabilityTheory.parisiCascadeIntegrable_sq_div_two`,
  `ProbabilityTheory.parisiCascadeSeq_sq_div_two_eq`,
  `ProbabilityTheory.integral_parisiCascadeSeq_sq_div_two_eq`,
  `ProbabilityTheory.not_integrable_exp_sq_gaussianReal_threshold`: exact closed-form Gaussian
  quadratic cascade evaluation for arbitrary depth `r`, either sign of the denominator, and
  boundary integrability sharpness witness.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multi-level Parisi cascades, product decoupling, and Gaussian one-level identities -/

section ParisiCascade

private lemma abs_exp_sub_one_sub_le' (u : ℝ) :
    |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (t * u) - 1 - t * u
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (u * (Real.exp (t * u) - 1)) (Set.Icc 0 1) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * u) u t := by simpa using (hasDerivAt_id t).mul_const u
    exact (((h1.exp.sub (hasDerivAt_const t 1)).sub h1).congr_deriv (by ring)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖u * (Real.exp (t * u) - 1)‖ ≤ u ^ 2 * Real.exp |u| := by
    intro t ht
    have hMV : ‖Real.exp (t * u) - Real.exp 0‖ ≤ Real.exp |u| * ‖t * u - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := Real.exp) (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
          exact Real.exp_le_exp.mpr hs.2)
        (convex_Icc (-|u|) |u|) (by simp [abs_nonneg])
        ⟨by nlinarith [ht.1, ht.2, neg_le_abs u, le_abs_self u],
         by nlinarith [ht.1, ht.2, neg_le_abs u, le_abs_self u]⟩
    rw [Real.exp_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hMV
    rw [Real.norm_eq_abs, abs_mul]
    have htu : |t * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg u) ht.2
    calc
      |u| * |Real.exp (t * u) - 1|
        ≤ |u| * (Real.exp |u| * |t * u|) := mul_le_mul_of_nonneg_left hMV (abs_nonneg u)
      _ ≤ |u| * (Real.exp |u| * |u|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htu (Real.exp_pos _).le)
            (abs_nonneg u)
      _ = u ^ 2 * Real.exp |u| := by rw [← sq_abs u]; ring
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Small-exponent limit of `parisiLogMoment`: if `X` is a.e.-measurable and `exp (δ * |X|)` is
integrable for some `δ > 0`, then `parisiLogMoment μ m X → ∫ ω, X ω ∂μ` as `m → 0⁺`. -/
theorem tendsto_parisiLogMoment_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : AEMeasurable X μ) {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ω ↦ Real.exp (δ * |X ω|)) μ) :
    Tendsto (fun m ↦ parisiLogMoment μ m X) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  have hXm_s : AEStronglyMeasurable X μ := hXm.aestronglyMeasurable
  have hX_int : Integrable X μ := by
    refine (hint.const_mul δ⁻¹).mono' hXm_s (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : δ * |X ω| ≤ Real.exp (δ * |X ω|) := by linarith [Real.add_one_le_exp (δ * |X ω|)]
    calc |X ω| = δ⁻¹ * (δ * |X ω|) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * Real.exp (δ * |X ω|) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2 * Real.exp ((δ / 2) * |X ω|)) μ := by
    refine (hint.const_mul (8 / δ ^ 2)).mono'
      ((hXm_s.pow 2).mul (Real.measurable_exp.comp_aemeasurable
        (hXm.norm.const_mul (δ / 2))).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg (half_pos hδ).le (abs_nonneg (X ω))) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    have hpow : ((δ / 2) * |X ω|) ^ 2 / 2 ≤ Real.exp ((δ / 2) * |X ω|) := by
      have hnonneg : 0 ≤ (δ / 2) * |X ω| := by positivity
      linarith
    have hx2 : X ω ^ 2 ≤ (8 / δ ^ 2) * Real.exp ((δ / 2) * |X ω|) := by
      rw [show X ω ^ 2 = (8 / δ ^ 2) * (((δ / 2) * |X ω|) ^ 2 / 2) by
        rw [mul_pow, sq_abs]; field_simp [hδ.ne']; norm_num]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    calc X ω ^ 2 * Real.exp ((δ / 2) * |X ω|)
        ≤ (8 / δ ^ 2) * Real.exp ((δ / 2) * |X ω|) * Real.exp ((δ / 2) * |X ω|) :=
          mul_le_mul_of_nonneg_right hx2 (Real.exp_pos _).le
      _ = (8 / δ ^ 2) * Real.exp (δ * |X ω|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let g : ℝ → ℝ := fun m ↦ ∫ ω, (Real.exp (m * X ω) - 1) / m ∂μ
  let C : ℝ := ∫ ω, X ω ^ 2 * Real.exp ((δ / 2) * |X ω|) ∂μ
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
    have hbound : ∀ᶠ m in 𝓝[>] 0, |g m - ∫ ω, X ω ∂μ| ≤ m * C := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with m hm
      have hm0 : 0 < m := hm.1
      have hm_le : m ≤ δ / 2 := hm.2.le
      have hexp_m : Integrable (fun ω ↦ Real.exp (m * X ω)) μ := by
        refine hint.mono' (Real.measurable_exp.comp_aemeasurable
          (hXm.const_mul m)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (X ω)) hm0.le).trans
          (mul_le_mul_of_nonneg_right (hm_le.trans (half_le_self hδ.le)) (abs_nonneg _)))
      have hgm_int : Integrable (fun ω ↦ (Real.exp (m * X ω) - 1) / m) μ :=
        (hexp_m.sub (integrable_const 1)).div_const m
      rw [show g m - ∫ ω, X ω ∂μ = ∫ ω, ((Real.exp (m * X ω) - 1) / m - X ω) ∂μ from
        (integral_sub hgm_int hX_int).symm]
      calc |∫ ω, ((Real.exp (m * X ω) - 1) / m - X ω) ∂μ|
          ≤ ∫ ω, |(Real.exp (m * X ω) - 1) / m - X ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, m * (X ω ^ 2 * Real.exp ((δ / 2) * |X ω|)) ∂μ := by
            refine integral_mono (hgm_int.sub hX_int).abs (hX2_int.const_mul m) fun ω ↦ ?_
            rw [show (Real.exp (m * X ω) - 1) / m - X ω =
                (Real.exp (m * X ω) - 1 - m * X ω) / m by field_simp [hm0.ne'],
              abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
            refine (abs_exp_sub_one_sub_le' (m * X ω)).trans ?_
            rw [mul_pow, abs_mul, abs_of_pos hm0]
            have hexp_le : Real.exp (m * |X ω|) ≤ Real.exp ((δ / 2) * |X ω|) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_le (abs_nonneg _))
            exact (mul_le_mul_of_nonneg_left hexp_le
              (mul_nonneg (sq_nonneg m) (sq_nonneg (X ω)))).trans_eq (by ring)
        _ = m * C := integral_const_mul m _
    have hid : Tendsto (fun m : ℝ ↦ m) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (fun m : ℝ ↦ m * C) (𝓝[>] 0) (𝓝 0) := by simpa using hid.mul_const C
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) hbound hzero)
  let q : ℝ → ℝ := fun h ↦ if h = 0 then 1 else Real.log (1 + h) / h
  have hq_tend : Tendsto q (𝓝 0) (𝓝 1) := by
    have hd : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope_zero ε hε
    refine ⟨δ', hδ', fun {h} hh ↦ ?_⟩
    by_cases h0 : h = 0
    · subst h0; simpa [q] using hε
    · simpa [q, h0, slope_def_field, Real.dist_eq, div_eq_inv_mul] using hball h0 hh
  have hid : Tendsto (fun m : ℝ ↦ m) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod_zero : Tendsto (fun m ↦ m * g m) (𝓝[>] 0) (𝓝 0) := by simpa using hid.mul hg_tend
  have hfinal : Tendsto (fun m ↦ q (m * g m) * g m) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
    simpa using (hq_tend.comp hprod_zero).mul hg_tend
  refine hfinal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with m hm
  have hm0 : 0 < m := hm.1
  have hexp_m : Integrable (fun ω ↦ Real.exp (m * X ω)) μ := by
    refine hint.mono' (Real.measurable_exp.comp_aemeasurable
      (hXm.const_mul m)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (X ω)) hm0.le).trans
      (mul_le_mul_of_nonneg_right (hm.2.le.trans (half_le_self hδ.le)) (abs_nonneg _)))
  have h1g : 1 + m * g m = ∫ ω, Real.exp (m * X ω) ∂μ := by
    have hgm : m * g m = ∫ ω, (Real.exp (m * X ω) - 1) ∂μ := by
      dsimp only [g]; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by field_simp [hm0.ne'])
    rw [hgm, integral_sub hexp_m (integrable_const 1), integral_const, probReal_univ, one_smul]
    ring
  rw [parisiLogMoment_def, ← h1g]
  by_cases hgm0 : g m = 0
  · simp [q, hgm0]
  · have hmg0 : m * g m ≠ 0 := mul_ne_zero hm0.ne' hgm0
    simp only [q, ite_eq_right_iff.mpr (fun h ↦ (hmg0 h).elim)]
    field_simp [hm0.ne', hgm0]

/-- Exact closed-form evaluation of `parisiLogMoment` for `|c * x|` under the standard real
Gaussian law `gaussianReal 0 1` for all `m ≠ 0` and `c : ℝ`. -/
theorem parisiLogMoment_gaussianReal_abs {m : ℝ} (hm : m ≠ 0) (c : ℝ) :
    parisiLogMoment (gaussianReal 0 1) m (fun x ↦ |c * x|) =
      m * c ^ 2 / 2 + m⁻¹ * Real.log (2 * cdf (gaussianReal 0 1) (m * |c|)) := by
  have hrew : (fun x : ℝ ↦ Real.exp (m * |c * x|)) = fun x ↦ Real.exp ((m * |c|) * |x|) := by
    ext x; rw [abs_mul]; ring_nf
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) (m * |c|) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  rw [parisiLogMoment_def, hrew, TauCeti.Probability.integral_exp_mul_abs_gaussianReal (m * |c|),
    show 2 * Real.exp ((m * |c|) ^ 2 / 2) * cdf (gaussianReal 0 1) (m * |c|) =
        Real.exp ((m * |c|) ^ 2 / 2) * (2 * cdf (gaussianReal 0 1) (m * |c|)) by ring,
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, mul_pow, sq_abs, mul_add]
  congr 1
  field_simp [hm]

/-- Product-space iterated `r`-level Parisi log-moment cascade operator `parisiCascadeSeq`.
Coordinate `0` is the outermost `parisiLogMoment` and coordinate `k - 1` is the innermost. -/
@[expose] def parisiCascadeSeq :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)],
      (∀ i, Measure (Ω i)) → (Fin k → ℝ) → ((∀ i, Ω i) → ℝ) → ℝ
  | 0, _, _, _, _, F => F fun i ↦ Fin.elim0 i
  | _ + 1, _, _, μ, m, F =>
      parisiLogMoment (μ 0) (m 0) fun u ↦
        parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ) fun v ↦ F (Fin.cons u v)

/-- At depth `0`, `parisiCascadeSeq` evaluates `F` at the empty tuple. -/
@[simp]
lemma parisiCascadeSeq_zero {Ω : Fin 0 → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin 0 → ℝ) (F : (∀ i, Ω i) → ℝ) :
    parisiCascadeSeq μ m F = F (fun i ↦ Fin.elim0 i) := rfl

/-- At depth `k + 1`, `parisiCascadeSeq` peels off the outermost `parisiLogMoment` at `0`. -/
@[simp]
lemma parisiCascadeSeq_succ {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin (k + 1) → ℝ) (F : (∀ i, Ω i) → ℝ) :
    parisiCascadeSeq μ m F =
      parisiLogMoment (μ 0) (m 0) fun u ↦
        parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ) fun v ↦ F (Fin.cons u v) := rfl

/-- Recursive exponential-integrability predicate ensuring each nested `parisiLogMoment` step in
`parisiCascadeSeq μ m F` is well-posed. -/
@[expose] def ParisiCascadeIntegrable :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)],
      (∀ i, Measure (Ω i)) → (Fin k → ℝ) → ((∀ i, Ω i) → ℝ) → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, _, μ, m, F =>
      (∀ u, ParisiCascadeIntegrable (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        fun v ↦ F (Fin.cons u v)) ∧
      Integrable (fun u ↦ Real.exp (m 0 *
        parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ) fun v ↦ F (Fin.cons u v))) (μ 0)

@[simp]
lemma parisiCascadeIntegrable_zero {Ω : Fin 0 → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin 0 → ℝ) (F : (∀ i, Ω i) → ℝ) :
    ParisiCascadeIntegrable μ m F ↔ True := Iff.rfl

@[simp]
lemma parisiCascadeIntegrable_succ {k : ℕ} {Ω : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (m : Fin (k + 1) → ℝ) (F : (∀ i, Ω i) → ℝ) :
    ParisiCascadeIntegrable μ m F ↔
      (∀ u, ParisiCascadeIntegrable (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        fun v ↦ F (Fin.cons u v)) ∧
      Integrable (fun u ↦ Real.exp (m 0 *
        parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ) fun v ↦ F (Fin.cons u v)))
        (μ 0) := Iff.rfl

/-- Constant evaluation of `parisiCascadeSeq` on probability product spaces when `∀ i, m i ≠ 0`. -/
@[simp]
theorem parisiCascadeSeq_const :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, m i ≠ 0) (c : ℝ),
      parisiCascadeSeq μ m (fun _ ↦ c) = c
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, μ, _, m, hm, c => by
      rw [parisiCascadeSeq_succ]
      simp_rw [parisiCascadeSeq_const (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun i ↦ hm i.succ) c]
      exact parisiLogMoment_const (hm 0) c

/-- Constant observables satisfy `ParisiCascadeIntegrable` on probability spaces. -/
lemma parisiCascadeIntegrable_const :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, m i ≠ 0) (c : ℝ),
      ParisiCascadeIntegrable μ m (fun _ ↦ c)
  | 0, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, μ, _, m, hm, c => by
      refine ⟨fun _ ↦ parisiCascadeIntegrable_const _ _ (fun i ↦ hm i.succ) c, ?_⟩
      simp_rw [parisiCascadeSeq_const (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun i ↦ hm i.succ) c]
      exact integrable_const _

private theorem parisiCascadeSeq_add_const_aux :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, m i ≠ 0) {F : (∀ i, Ω i) → ℝ}
      (_ : ParisiCascadeIntegrable μ m F) (c : ℝ),
      ParisiCascadeIntegrable μ m (fun x ↦ F x + c) ∧
        parisiCascadeSeq μ m (fun x ↦ F x + c) = parisiCascadeSeq μ m F + c
  | 0, _, _, _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | _ + 1, _, _, μ, _, m, hm, F, hF, c => by
      have ih := fun u ↦ parisiCascadeSeq_add_const_aux (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
        (fun i ↦ hm i.succ) (hF.1 u) c
      have heq (u) : parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
          (fun v ↦ F (Fin.cons u v) + c) =
          parisiCascadeSeq (fun i ↦ μ i.succ) (fun i ↦ m i.succ)
            (fun v ↦ F (Fin.cons u v)) + c := (ih u).2
      refine ⟨⟨fun u ↦ (ih u).1, ?_⟩, ?_⟩
      · simp_rw [heq]
        have hsplit : (fun u ↦ Real.exp (m 0 * (parisiCascadeSeq (fun i ↦ μ i.succ)
            (fun i ↦ m i.succ) (fun v ↦ F (Fin.cons u v)) + c))) =
            fun u ↦ Real.exp (m 0 * parisiCascadeSeq (fun i ↦ μ i.succ)
              (fun i ↦ m i.succ) (fun v ↦ F (Fin.cons u v))) * Real.exp (m 0 * c) := by
          ext u; rw [mul_add, Real.exp_add]
        rw [hsplit]; exact hF.2.mul_const _
      · rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ]
        simp_rw [heq]
        exact parisiLogMoment_add_const (hm 0) hF.2 c

/-- Adding a constant `c` shifts `parisiCascadeSeq μ m` by `c`. -/
theorem parisiCascadeSeq_add_const {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin k → ℝ) (hm : ∀ i, m i ≠ 0) {F : (∀ i, Ω i) → ℝ}
    (hF : ParisiCascadeIntegrable μ m F) (c : ℝ) :
    parisiCascadeSeq μ m (fun x ↦ F x + c) = parisiCascadeSeq μ m F + c :=
  (parisiCascadeSeq_add_const_aux μ m hm hF c).2

/-- Adding a constant preserves `ParisiCascadeIntegrable`. -/
lemma parisiCascadeIntegrable_add_const {k : ℕ} {Ω : Fin k → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin k → ℝ) (hm : ∀ i, m i ≠ 0) {F : (∀ i, Ω i) → ℝ}
    (hF : ParisiCascadeIntegrable μ m F) (c : ℝ) :
    ParisiCascadeIntegrable μ m (fun x ↦ F x + c) :=
  (parisiCascadeSeq_add_const_aux μ m hm hF c).1

/-- Pointwise monotonicity of `parisiCascadeSeq` when `∀ i, 0 < m i`. -/
theorem parisiCascadeSeq_mono :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, 0 < m i) {F G : (∀ i, Ω i) → ℝ}
      (_ : ∀ x, F x ≤ G x) (_ : ParisiCascadeIntegrable μ m F) (_ : ParisiCascadeIntegrable μ m G),
      parisiCascadeSeq μ m F ≤ parisiCascadeSeq μ m G
  | 0, _, _, _, _, _, _, _, _, hFG, _, _ => hFG (fun i ↦ Fin.elim0 i)
  | _ + 1, _, _, μ, _, m, hm, F, G, hFG, hF, hG => by
      rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ]
      refine parisiLogMoment_mono_ae (hm 0) (ae_of_all _ fun u ↦ ?_) hF.2 hG.2
      exact parisiCascadeSeq_mono (fun i ↦ μ i.succ) (fun i ↦ m i.succ) (fun i ↦ hm i.succ)
        (fun v ↦ hFG (Fin.cons u v)) (hF.1 u) (hG.1 u)

/-- Almost-everywhere monotonicity of `parisiCascadeSeq` with respect to `Measure.pi μ`. -/
theorem parisiCascadeSeq_mono_ae :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, 0 < m i) {F G : (∀ i, Ω i) → ℝ}
      (_ : F ≤ᵐ[Measure.pi μ] G)
      (_ : ParisiCascadeIntegrable μ m F) (_ : ParisiCascadeIntegrable μ m G),
      parisiCascadeSeq μ m F ≤ parisiCascadeSeq μ m G
  | 0, _, _, μ, _, m, hm, F, G, hFG, _, _ => by
      obtain ⟨x, hx⟩ := Filter.Eventually.exists hFG
      simpa [parisiCascadeSeq_zero, show x = (fun i ↦ Fin.elim0 i) from funext fun i ↦ Fin.elim0 i]
        using hx
  | k + 1, Ω, _, μ, _, m, hm, F, G, hFG, hF, hG => by
      let μ' := fun i : Fin k ↦ μ i.succ
      have hmp : MeasurePreserving
          (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons p.1 p.2)
          ((μ 0).prod (Measure.pi μ')) (Measure.pi μ) := by
        rw [show (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons p.1 p.2) =
            (MeasurableEquiv.piFinSuccAbove Ω 0).symm from by
          ext p i; refine Fin.cases rfl (fun _ ↦ rfl) i]
        exact (measurePreserving_piFinSuccAbove μ 0).symm
      rw [parisiCascadeSeq_succ, parisiCascadeSeq_succ]
      refine parisiLogMoment_mono_ae (hm 0) ?_ hF.2 hG.2
      filter_upwards [Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hFG)] with u hu
      exact parisiCascadeSeq_mono_ae μ' (fun i ↦ m i.succ) (fun i ↦ hm i.succ) hu (hF.1 u) (hG.1 u)

/-- Iterated Jensen lower bound: for positive exponents `∀ i, 0 < m i` and integrable `F`,
`∫ x, F x ∂Measure.pi μ ≤ parisiCascadeSeq μ m F`. -/
theorem integral_le_parisiCascadeSeq :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m : Fin k → ℝ) (_ : ∀ i, 0 < m i) {F : (∀ i, Ω i) → ℝ}
      (_ : Integrable F (Measure.pi μ)) (_ : ParisiCascadeIntegrable μ m F),
      ∫ x, F x ∂Measure.pi μ ≤ parisiCascadeSeq μ m F
  | 0, _, _, μ, _, _, _, F, _, _ => by
      have hconst : F = fun _ ↦ F (fun i ↦ Fin.elim0 i) :=
        funext fun x ↦ congrArg F (funext fun i ↦ Fin.elim0 i)
      rw [hconst, integral_const, probReal_univ, one_smul, parisiCascadeSeq_zero]
  | k + 1, Ω, _, μ, _, m, hm, F, hF_int, hF => by
      let μ' := fun i : Fin k ↦ μ i.succ
      let m' := fun i : Fin k ↦ m i.succ
      have hmp : MeasurePreserving
          (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons p.1 p.2)
          ((μ 0).prod (Measure.pi μ')) (Measure.pi μ) := by
        rw [show (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons p.1 p.2) =
            (MeasurableEquiv.piFinSuccAbove Ω 0).symm from by
          ext p i; refine Fin.cases rfl (fun _ ↦ rfl) i]
        exact (measurePreserving_piFinSuccAbove μ 0).symm
      have hF_prod : Integrable (fun p : _ × (∀ i, _) ↦ F (Fin.cons p.1 p.2))
          ((μ 0).prod (Measure.pi μ')) := hmp.integrable_comp_of_integrable hF_int
      have hslice_int : ∀ᵐ u ∂μ 0, Integrable (fun v ↦ F (Fin.cons u v)) (Measure.pi μ') :=
        hF_prod.prod_right_ae
      have hint_u : Integrable (fun u ↦ ∫ v, F (Fin.cons u v) ∂Measure.pi μ') (μ 0) :=
        hF_prod.integral_prod_left
      let G := fun u ↦ parisiCascadeSeq μ' m' fun v ↦ F (Fin.cons u v)
      have hGm : AEMeasurable G (μ 0) :=
        aemeasurable_of_aemeasurable_exp_mul (hm 0).ne' hF.2.1.aemeasurable
      have hG_int : Integrable G (μ 0) := by
        refine (hint_u.abs.add (hF.2.const_mul (m 0)⁻¹).abs).mono' hGm.aestronglyMeasurable ?_
        filter_upwards [hslice_int] with u hu
        have hle := integral_le_parisiCascadeSeq μ' m' (fun i ↦ hm i.succ) hu (hF.1 u)
        have hup : G u ≤ (m 0)⁻¹ * Real.exp (m 0 * G u) := by
          have hlin : m 0 * G u ≤ Real.exp (m 0 * G u) := by
            linarith [Real.add_one_le_exp (m 0 * G u)]
          calc G u = (m 0)⁻¹ * (m 0 * G u) := by field_simp [(hm 0).ne']
            _ ≤ (m 0)⁻¹ * Real.exp (m 0 * G u) :=
              mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr (hm 0).le)
        rw [Real.norm_eq_abs, Pi.add_apply]
        rcases le_or_gt (G u) 0 with hG0 | hG0
        · rw [abs_of_nonpos hG0]
          linarith [(neg_le_neg hle).trans (neg_le_abs _),
            abs_nonneg ((m 0)⁻¹ * Real.exp (m 0 * G u))]
        · rw [abs_of_pos hG0]
          exact hup.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      have haesm : AEStronglyMeasurable F
          (Measure.map (fun p : Ω 0 × (∀ i : Fin k, Ω i.succ) ↦ Fin.cons p.1 p.2)
            ((μ 0).prod (Measure.pi μ'))) := by
        rw [hmp.map_eq]; exact hF_int.1
      calc ∫ x, F x ∂Measure.pi μ
          = ∫ p, F (Fin.cons p.1 p.2) ∂((μ 0).prod (Measure.pi μ')) := by
            rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable haesm]
        _ = ∫ u, (∫ v, F (Fin.cons u v) ∂Measure.pi μ') ∂(μ 0) := integral_prod _ hF_prod
        _ ≤ ∫ u, G u ∂(μ 0) := by
            refine integral_mono_ae hint_u hG_int ?_
            filter_upwards [hslice_int] with u hu
            exact integral_le_parisiCascadeSeq μ' m' (fun i ↦ hm i.succ) hu (hF.1 u)
        _ ≤ parisiLogMoment (μ 0) (m 0) G := integral_le_parisiLogMoment (hm 0) hG_int hF.2

/-- Exponent monotonicity of `parisiCascadeSeq`: if `0 < m₁ i ≤ m₂ i` for all `i`, then
`parisiCascadeSeq μ m₁ F ≤ parisiCascadeSeq μ m₂ F`. -/
theorem parisiCascadeSeq_mono_exponent :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (m₁ m₂ : Fin k → ℝ) (_ : ∀ i, 0 < m₁ i) (_ : ∀ i, m₁ i ≤ m₂ i)
      {F : (∀ i, Ω i) → ℝ} (_ : ParisiCascadeIntegrable μ m₁ F)
      (_ : ParisiCascadeIntegrable μ m₂ F),
      parisiCascadeSeq μ m₁ F ≤ parisiCascadeSeq μ m₂ F
  | 0, _, _, _, _, _, _, _, _, _, _, _ => le_rfl
  | k + 1, _, _, μ, _, m₁, m₂, hm₁, hm₁₂, F, h₁, h₂ => by
      let μ' := fun i : Fin k ↦ μ i.succ
      let G₁ := fun u ↦ parisiCascadeSeq μ' (fun i ↦ m₁ i.succ) fun v ↦ F (Fin.cons u v)
      let G₂ := fun u ↦ parisiCascadeSeq μ' (fun i ↦ m₂ i.succ) fun v ↦ F (Fin.cons u v)
      have hG₁₂ : ∀ u, G₁ u ≤ G₂ u := fun u ↦ parisiCascadeSeq_mono_exponent μ'
        (fun i ↦ m₁ i.succ) (fun i ↦ m₂ i.succ) (fun i ↦ hm₁ i.succ) (fun i ↦ hm₁₂ i.succ)
        (h₁.1 u) (h₂.1 u)
      have hm₂0 : 0 < m₂ 0 := lt_of_lt_of_le (hm₁ 0) (hm₁₂ 0)
      have hint₁₂ : Integrable (fun u ↦ Real.exp (m₂ 0 * G₁ u)) (μ 0) := by
        have hm1_ae : AEMeasurable G₁ (μ 0) :=
          aemeasurable_of_aemeasurable_exp_mul (hm₁ 0).ne' h₁.2.1.aemeasurable
        refine h₂.2.mono'
          (Real.measurable_exp.comp_aemeasurable (hm1_ae.const_mul (m₂ 0))).aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hG₁₂ u) hm₂0.le)
      exact (parisiLogMoment_mono_exponent (hm₁ 0) (hm₁₂ 0) h₁.2 hint₁₂).trans
        (parisiLogMoment_mono_ae hm₂0 (ae_of_all _ hG₁₂) hint₁₂ h₂.2)

private theorem parisiCascadeSeq_pi_sum_aux {ι : Type*} [Fintype ι] :
    ∀ {k : ℕ} {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
      (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
      (m : Fin k → ℝ) (_ : ∀ j, m j ≠ 0) (f : ι → (∀ j, Ω j) → ℝ)
      (_ : ∀ a, ParisiCascadeIntegrable μ m (f a)),
      ParisiCascadeIntegrable (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
          (fun u ↦ ∑ a : ι, f a fun j ↦ u j a) ∧
        parisiCascadeSeq (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
            (fun u ↦ ∑ a : ι, f a fun j ↦ u j a) =
          ∑ a : ι, parisiCascadeSeq μ m (f a)
  | 0, _, _, _, _, _, _, f, _ => by
      refine ⟨trivial, ?_⟩
      rw [parisiCascadeSeq_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [parisiCascadeSeq_zero]
      congr 1
      exact funext fun j ↦ j.elim0
  | k + 1, Ω, _, μ, _, m, hm, f, hf => by
      let μ' := fun i : Fin k ↦ μ i.succ
      let m' := fun i : Fin k ↦ m i.succ
      let μPi (j : Fin (k + 1)) : Measure (ι → Ω j) := Measure.pi fun _ : ι ↦ μ j
      let g : ι → Ω 0 → ℝ := fun a x ↦ parisiCascadeSeq μ' m' fun w ↦ f a (Fin.cons x w)
      have hslice (u₀ : ι → Ω 0) :
          ParisiCascadeIntegrable (fun i : Fin k ↦ μPi i.succ) m'
              (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) ∧
            parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
                (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
              ∑ a : ι, g a (u₀ a) := by
        rw [show (fun (v : ∀ i : Fin k, ι → Ω i.succ) ↦
              ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a) =
            fun v ↦ ∑ a : ι, f a (Fin.cons (α := Ω) (u₀ a) fun i : Fin k ↦ v i a) by
          ext v; refine Finset.sum_congr rfl fun a _ ↦ congrArg (f a) ?_
          ext j; refine Fin.cases rfl (fun _ ↦ rfl) j]
        exact parisiCascadeSeq_pi_sum_aux μ' m' (fun i ↦ hm i.succ)
          (fun a w ↦ f a (Fin.cons (u₀ a) w)) (fun a ↦ (hf a).1 (u₀ a))
      have hint_exp : Integrable (fun u₀ : ι → Ω 0 ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
            (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)))
          (μPi 0) := by
        rw [show (fun u₀ : ι → Ω 0 ↦ Real.exp (m 0 *
            parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
              (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a))) =
            fun u₀ ↦ ∏ a : ι, Real.exp (m 0 * g a (u₀ a)) by
          ext u₀; rw [(hslice u₀).2, Finset.mul_sum, Real.exp_sum]]
        exact Integrable.fintype_prod fun a ↦ (hf a).2
      refine ⟨⟨fun u₀ ↦ (hslice u₀).1, hint_exp⟩, ?_⟩
      rw [parisiCascadeSeq_succ, show (fun u₀ : ι → Ω 0 ↦
          parisiCascadeSeq (fun i : Fin k ↦ μPi i.succ) m'
            (fun v ↦ ∑ a : ι, f a fun j ↦ Fin.cons (α := fun j ↦ ι → Ω j) u₀ v j a)) =
          fun u₀ ↦ ∑ a : ι, g a (u₀ a) from funext fun u₀ ↦ (hslice u₀).2, parisiLogMoment_def]
      have hprod_int : (∫ u₀, Real.exp (m 0 * ∑ a : ι, g a (u₀ a)) ∂(μPi 0)) =
          ∏ a : ι, ∫ x, Real.exp (m 0 * g a x) ∂(μ 0) := by
        rw [show (fun u₀ : ι → Ω 0 ↦ Real.exp (m 0 * ∑ a : ι, g a (u₀ a))) =
            fun u₀ ↦ ∏ a : ι, Real.exp (m 0 * g a (u₀ a)) by
          ext u₀; rw [Finset.mul_sum, Real.exp_sum]]
        exact integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ μ 0)
          (f := fun a x ↦ Real.exp (m 0 * g a x))
      have hne : ∀ a ∈ (Finset.univ : Finset ι), (∫ x, Real.exp (m 0 * g a x) ∂(μ 0)) ≠ 0 :=
        fun a _ ↦ (mgf_pos (hf a).2).ne'
      rw [hprod_int, Real.log_prod hne, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- **Additive coordinate decoupling across finite product spaces**: the `parisiCascadeSeq` of a
sum `∑ a, f a (fun j ↦ u j a)` over i.i.d. coordinate copies `Measure.pi` equals the sum of the
one-copy cascades `∑ a, parisiCascadeSeq μ m (f a)`. -/
theorem parisiCascadeSeq_pi_sum {ι : Type*} [Fintype ι]
    {k : ℕ} {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (m : Fin k → ℝ) (hm : ∀ j, m j ≠ 0) (f : ι → (∀ j, Ω j) → ℝ)
    (hf : ∀ a, ParisiCascadeIntegrable μ m (f a)) :
    parisiCascadeSeq (fun j ↦ Measure.pi fun _ : ι ↦ μ j) m
        (fun u ↦ ∑ a : ι, f a fun j ↦ u j a) =
      ∑ a : ι, parisiCascadeSeq μ m (f a) :=
  (parisiCascadeSeq_pi_sum_aux μ m hm f hf).2

/-- Identical-copy coordinate decoupling for `n` i.i.d. coordinates. -/
theorem parisiCascadeSeq_pi_sum_const (n : ℕ)
    {k : ℕ} {Ω : Fin k → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (m : Fin k → ℝ) (hm : ∀ j, m j ≠ 0) (f : (∀ j, Ω j) → ℝ)
    (hf : ParisiCascadeIntegrable μ m f) :
    parisiCascadeSeq (fun j ↦ Measure.pi fun _ : Fin n ↦ μ j) m
        (fun u ↦ ∑ a : Fin n, f fun j ↦ u j a) =
      (n : ℝ) * parisiCascadeSeq μ m f := by
  rw [parisiCascadeSeq_pi_sum μ m hm (fun _ ↦ f) (fun _ ↦ hf)]; simp

end ParisiCascade

/-! ### 2. Closed-form Gaussian quadratic `Θ_k` cascade evaluation -/

section GaussianQuadraticCascade

/-- Recursive denominator sequence `Θ_k` for an `r`-level Gaussian quadratic Parisi cascade. -/
@[expose] def parisiThetaSeq : ∀ {r : ℕ}, ℝ → (Fin r → ℝ) → (Fin r → ℝ) → ℝ
  | 0, θ₀, _, _ => θ₀
  | _ + 1, θ₀, a, m =>
      parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) - m 0 * a 0 ^ 2

@[simp] lemma parisiThetaSeq_zero (θ₀ : ℝ) (a m : Fin 0 → ℝ) : parisiThetaSeq θ₀ a m = θ₀ := rfl

@[simp] lemma parisiThetaSeq_succ {r : ℕ} (θ₀ : ℝ) (a m : Fin (r + 1) → ℝ) :
    parisiThetaSeq θ₀ a m =
      parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) - m 0 * a 0 ^ 2 := rfl

/-- Closed-form sum representation `parisiThetaSeq θ₀ a m = θ₀ - ∑ i, m i * a i ^ 2`. -/
theorem parisiThetaSeq_eq_sub_sum :
    ∀ {r : ℕ} (θ₀ : ℝ) (a m : Fin r → ℝ),
      parisiThetaSeq θ₀ a m = θ₀ - ∑ i : Fin r, m i * a i ^ 2
  | 0, _, _, _ => by simp
  | _ + 1, θ₀, a, m => by
      rw [parisiThetaSeq_succ,
        parisiThetaSeq_eq_sub_sum θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ), Fin.sum_univ_succ]
      ring

/-- Recursive logarithmic term `∑ -(2 * m_k)⁻¹ * log (Θ_k / Θ_{k-1})`. -/
@[expose] def parisiThetaLogSum : ∀ {r : ℕ}, ℝ → (Fin r → ℝ) → (Fin r → ℝ) → ℝ
  | 0, _, _, _ => 0
  | _ + 1, θ₀, a, m =>
      -(2 * m 0)⁻¹ * Real.log (parisiThetaSeq θ₀ a m /
        parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)) +
        parisiThetaLogSum θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)

@[simp] lemma parisiThetaLogSum_zero (θ₀ : ℝ) (a m : Fin 0 → ℝ) :
    parisiThetaLogSum θ₀ a m = 0 := rfl

@[simp] lemma parisiThetaLogSum_succ {r : ℕ} (θ₀ : ℝ) (a m : Fin (r + 1) → ℝ) :
    parisiThetaLogSum θ₀ a m =
      -(2 * m 0)⁻¹ * Real.log (parisiThetaSeq θ₀ a m /
        parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)) +
        parisiThetaLogSum θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) := rfl

/-- Stepwise sign-preservation admissibility condition for `parisiThetaSeq`. -/
@[expose] def ParisiThetaAdmissible : ∀ {r : ℕ}, ℝ → (Fin r → ℝ) → (Fin r → ℝ) → Prop
  | 0, θ₀, _, _ => θ₀ ≠ 0
  | _ + 1, θ₀, a, m =>
      ParisiThetaAdmissible θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) ∧
        0 < parisiThetaSeq θ₀ a m / parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ)

@[simp] lemma parisiThetaAdmissible_zero (θ₀ : ℝ) (a m : Fin 0 → ℝ) :
    ParisiThetaAdmissible θ₀ a m ↔ θ₀ ≠ 0 := Iff.rfl

@[simp] lemma parisiThetaAdmissible_succ {r : ℕ} (θ₀ : ℝ) (a m : Fin (r + 1) → ℝ) :
    ParisiThetaAdmissible θ₀ a m ↔
      ParisiThetaAdmissible θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) ∧
        0 < parisiThetaSeq θ₀ a m /
          parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) :=
  Iff.rfl

/-- Admissibility guarantees that `parisiThetaSeq θ₀ a m` is nonzero. -/
lemma parisiThetaSeq_ne_zero_of_admissible :
    ∀ {r : ℕ} {θ₀ : ℝ} {a m : Fin r → ℝ},
      ParisiThetaAdmissible θ₀ a m → parisiThetaSeq θ₀ a m ≠ 0
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => fun h0 ↦ by
      have hpos := h.2; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos

/-- **Positive-denominator admissibility criterion**: if `0 < θ₀`, `∀ i, 0 ≤ m i`, and
`∑ i, m i * a i ^ 2 < θ₀`, then `ParisiThetaAdmissible θ₀ a m` and `0 < parisiThetaSeq θ₀ a m`. -/
theorem parisiThetaSeq_pos_of_sum_lt :
    ∀ {r : ℕ} {θ₀ : ℝ} (a m : Fin r → ℝ),
      0 < θ₀ → (∀ i, 0 ≤ m i) → ∑ i : Fin r, m i * a i ^ 2 < θ₀ →
      ParisiThetaAdmissible θ₀ a m ∧ 0 < parisiThetaSeq θ₀ a m
  | 0, _, _, _, hθ₀, _, _ => ⟨hθ₀.ne', hθ₀⟩
  | r + 1, θ₀, a, m, hθ₀, hm, hsum => by
      have hsub_sum : ∑ i : Fin r, m i.succ * a i.succ ^ 2 < θ₀ := by
        rw [Fin.sum_univ_succ] at hsum
        linarith [mul_nonneg (hm 0) (sq_nonneg (a 0))]
      obtain ⟨hadm_sub, hpos_sub⟩ := parisiThetaSeq_pos_of_sum_lt
        (fun i ↦ a i.succ) (fun i ↦ m i.succ) hθ₀ (fun i ↦ hm i.succ) hsub_sum
      have hpos : 0 < parisiThetaSeq θ₀ a m := by rw [parisiThetaSeq_eq_sub_sum]; linarith
      exact ⟨⟨hadm_sub, div_pos hpos hpos_sub⟩, hpos⟩

/-- **Negative-denominator unconditional admissibility criterion**: if `θ₀ < 0` and `∀ i, 0 ≤ m i`,
then `ParisiThetaAdmissible θ₀ a m` holds unconditionally and `parisiThetaSeq θ₀ a m ≤ θ₀ < 0`. -/
theorem parisiThetaSeq_neg_of_neg :
    ∀ {r : ℕ} {θ₀ : ℝ} (a m : Fin r → ℝ),
      θ₀ < 0 → (∀ i, 0 ≤ m i) →
      ParisiThetaAdmissible θ₀ a m ∧ parisiThetaSeq θ₀ a m ≤ θ₀
  | 0, _, _, _, hθ₀, _ => ⟨hθ₀.ne, le_rfl⟩
  | _ + 1, θ₀, a, m, hθ₀, hm => by
      obtain ⟨hadm_sub, hle_sub⟩ := parisiThetaSeq_neg_of_neg
        (fun i ↦ a i.succ) (fun i ↦ m i.succ) hθ₀ (fun i ↦ hm i.succ)
      have hneg_sub : parisiThetaSeq θ₀ (fun i ↦ a i.succ) (fun i ↦ m i.succ) < 0 :=
        lt_of_le_of_lt hle_sub hθ₀
      have hle : parisiThetaSeq θ₀ a m ≤ θ₀ := by
        rw [parisiThetaSeq_succ]; linarith [mul_nonneg (hm 0) (sq_nonneg (a 0))]
      exact ⟨⟨hadm_sub, div_pos_of_neg_of_neg (lt_of_le_of_lt hle hθ₀) hneg_sub⟩, hle⟩

private lemma integrable_exp_mul_add_sq_div_gaussianReal
    (u a θ c : ℝ) (hθ : θ ≠ 0) (hpos : 0 < (θ - c * a ^ 2) / θ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * ((u + a * z) ^ 2 / (2 * θ)))) (gaussianReal 0 1) := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul, add_zero]; exact integrable_const _
  set t : ℝ := c * a ^ 2 / (2 * θ)
  have h2t : 2 * t < 1 := by
    have : 2 * t = 1 - (θ - c * a ^ 2) / θ := by dsimp only [t]; field_simp [hθ]; ring
    linarith
  have hfn : (fun z : ℝ ↦ Real.exp (c * ((u + a * z) ^ 2 / (2 * θ)))) =
      fun z ↦ Real.exp (t * (z + u / a) ^ 2) := by
    ext z; congr 1; dsimp only [t]; field_simp [ha, hθ]; ring
  rw [hfn]
  have hcont : Continuous (fun z : ℝ ↦ Real.exp (t * (z + u / a) ^ 2)) := by fun_prop
  by_cases ht0 : t ≤ 0
  · refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _)
  · push Not at ht0
    set ε : ℝ := (2⁻¹ - t) / (2 * t)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    set t' : ℝ := (1 + ε) * t
    have h2t' : 2 * t' * 1 < 1 := by
      have : t' = (t + 2⁻¹) / 2 := by dsimp only [t', ε]; field_simp [ht0.ne']; ring
      linarith
    have hint_sq : Integrable (fun z : ℝ ↦ Real.exp (t' * z ^ 2)) (gaussianReal 0 1) := by
      have hmem : t' ∈ integrableExpSet (fun z : ℝ ↦ 1 * z ^ 2) (gaussianReal 0 1) :=
        (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 t').2 h2t'
      simpa only [one_mul] using integrable_of_mem_integrableExpSet hmem
    refine (hint_sq.const_mul (Real.exp (t * (1 + ε⁻¹) * (u / a) ^ 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcross : 2 * z * (u / a) ≤ ε * z ^ 2 + ε⁻¹ * (u / a) ^ 2 := by
      have hid : (√ε * z - (√ε)⁻¹ * (u / a)) ^ 2 =
          ε * z ^ 2 - 2 * z * (u / a) + ε⁻¹ * (u / a) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hε.le, inv_pow, Real.sq_sqrt hε.le]
        field_simp [(Real.sqrt_pos.mpr hε).ne']
      linarith [sq_nonneg (√ε * z - (√ε)⁻¹ * (u / a))]
    have hquad : (z + u / a) ^ 2 ≤ (1 + ε) * z ^ 2 + (1 + ε⁻¹) * (u / a) ^ 2 := by
      linarith [show (z + u / a) ^ 2 = z ^ 2 + 2 * z * (u / a) + (u / a) ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_left hquad ht0.le, show t * ((1 + ε) * z ^ 2 +
        (1 + ε⁻¹) * (u / a) ^ 2) = t * (1 + ε⁻¹) * (u / a) ^ 2 + t' * z ^ 2 by
      dsimp only [t']; ring]

/-- Single-level Gaussian quadratic Parisi identity across both positive and negative `θ`. -/
theorem parisiLogMoment_gaussianReal_add_mul_sq_div
    (u a θ c : ℝ) (hθ : θ ≠ 0) (hc : c ≠ 0) (hpos : 0 < (θ - c * a ^ 2) / θ) :
    parisiLogMoment (gaussianReal 0 1) c (fun z ↦ (u + a * z) ^ 2 / (2 * θ)) =
      -(2 * c)⁻¹ * Real.log ((θ - c * a ^ 2) / θ) + u ^ 2 / (2 * (θ - c * a ^ 2)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, add_zero, sq, mul_zero, sub_zero, div_self hθ, Real.log_one, mul_zero,
      zero_add]
    exact parisiLogMoment_const hc _
  set t : ℝ := c * a ^ 2 / (2 * θ)
  have ht : t < 2⁻¹ := by
    have : 2 * t = 1 - (θ - c * a ^ 2) / θ := by dsimp only [t]; field_simp [hθ]; ring
    linarith
  have hfn : (fun z : ℝ ↦ Real.exp (c * ((u + a * z) ^ 2 / (2 * θ)))) =
      fun z ↦ Real.exp (t * (z + u / a) ^ 2) := by
    ext z; congr 1; dsimp only [t]; field_simp [ha, hθ]; ring
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ z + u / a) = gaussianReal (u / a) 1 := by
    simpa [add_comm] using gaussianReal_map_add_const (μ := 0) (v := 1) (u / a)
  have hint_eq : ∫ z, Real.exp (c * ((u + a * z) ^ 2 / (2 * θ))) ∂gaussianReal 0 1 =
      mgf (fun x : ℝ ↦ x ^ 2) (gaussianReal (u / a) 1) t := by
    rw [hfn, mgf, ← hmap, integral_map (by fun_prop) (by fun_prop)]
  have h12t : 1 - 2 * t = (θ - c * a ^ 2) / θ := by dsimp only [t]; field_simp [hθ]
  have hθ'_ne : θ - c * a ^ 2 ≠ 0 := by
    intro h0; rw [h0, zero_div] at hpos; exact lt_irrefl 0 hpos
  have hexp_arg : (u / a) ^ 2 * t / (1 - 2 * t) = c * u ^ 2 / (2 * (θ - c * a ^ 2)) := by
    rw [h12t]; dsimp only [t]; field_simp [ha, hθ, hθ'_ne]
  rw [parisiLogMoment_def, hint_eq, TauCeti.Probability.mgf_sq_gaussianReal_one (u / a) ht,
    hexp_arg, h12t, Real.log_mul (Real.rpow_pos_of_pos hpos _).ne' (Real.exp_ne_zero _),
    Real.log_rpow hpos, Real.log_exp]
  field_simp [hc, hθ'_ne]

private theorem parisiCascadeSeq_sq_div_two_aux :
    ∀ {r : ℕ} (θ₀ u : ℝ) (a m : Fin r → ℝ),
      (∀ i, m i ≠ 0) → ParisiThetaAdmissible θ₀ a m →
      ParisiCascadeIntegrable (fun _ : Fin r ↦ gaussianReal 0 1) m
          (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀)) ∧
        parisiCascadeSeq (fun _ : Fin r ↦ gaussianReal 0 1) m
            (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀)) =
          parisiThetaLogSum θ₀ a m + u ^ 2 / (2 * parisiThetaSeq θ₀ a m)
  | 0, θ₀, u, _, _, _, _ => ⟨trivial, by simp⟩
  | r + 1, θ₀, u, a, m, hm, hadm => by
      let a' := fun i : Fin r ↦ a i.succ
      let m' := fun i : Fin r ↦ m i.succ
      have ih := fun z₀ : ℝ ↦ parisiCascadeSeq_sq_div_two_aux θ₀ (u + a 0 * z₀) a' m'
        (fun i ↦ hm i.succ) hadm.1
      have hsplit (z₀ : ℝ) (v : _) :
          (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀) =
            ((u + a 0 * z₀) + ∑ i, a' i * v i) ^ 2 / (2 * θ₀) := by
        rw [Fin.sum_univ_succ]; simp [a', add_assoc]
      have hinner_eq (z₀ : ℝ) : parisiCascadeSeq (fun _ ↦ gaussianReal 0 1) m'
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀)) =
          parisiThetaLogSum θ₀ a' m' +
            (u + a 0 * z₀) ^ 2 / (2 * parisiThetaSeq θ₀ a' m') := by
        simp_rw [hsplit z₀]; exact (ih z₀).2
      have hθ'_ne : parisiThetaSeq θ₀ a' m' ≠ 0 := parisiThetaSeq_ne_zero_of_admissible hadm.1
      have hratio : 0 < (parisiThetaSeq θ₀ a' m' - m 0 * a 0 ^ 2) / parisiThetaSeq θ₀ a' m' := by
        simpa [parisiThetaSeq_succ] using hadm.2
      have hint_quad : Integrable (fun z₀ : ℝ ↦ Real.exp
          (m 0 * ((u + a 0 * z₀) ^ 2 / (2 * parisiThetaSeq θ₀ a' m')))) (gaussianReal 0 1) :=
        integrable_exp_mul_add_sq_div_gaussianReal u (a 0) (parisiThetaSeq θ₀ a' m') (m 0)
          hθ'_ne hratio
      have hint_full : Integrable (fun z₀ : ℝ ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun _ ↦ gaussianReal 0 1) m'
            (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))))
          (gaussianReal 0 1) := by
        simp_rw [hinner_eq]
        rw [show (fun z₀ : ℝ ↦ Real.exp (m 0 * (parisiThetaLogSum θ₀ a' m' +
            (u + a 0 * z₀) ^ 2 / (2 * parisiThetaSeq θ₀ a' m')))) =
            fun z₀ ↦ Real.exp (m 0 * parisiThetaLogSum θ₀ a' m') *
              Real.exp (m 0 * ((u + a 0 * z₀) ^ 2 / (2 * parisiThetaSeq θ₀ a' m'))) by
          ext z₀; rw [mul_add, Real.exp_add]]
        exact hint_quad.const_mul _
      refine ⟨⟨fun z₀ ↦ by dsimp only; simp_rw [hsplit z₀]; exact (ih z₀).1, hint_full⟩, ?_⟩
      rw [parisiCascadeSeq_succ]
      have hcongr : (fun z₀ : ℝ ↦ parisiCascadeSeq (fun i ↦ (fun _ : Fin (r + 1) ↦
          gaussianReal 0 1) i.succ) (fun i ↦ m i.succ)
          (fun v ↦ (u + ∑ i, a i * Fin.cons (α := fun _ ↦ ℝ) z₀ v i) ^ 2 / (2 * θ₀))) =
          fun z₀ ↦ (u + a 0 * z₀) ^ 2 / (2 * parisiThetaSeq θ₀ a' m') +
            parisiThetaLogSum θ₀ a' m' := by
        ext z₀; rw [hinner_eq z₀, add_comm]
      rw [hcongr,
        parisiLogMoment_add_const (hm 0) hint_quad (parisiThetaLogSum θ₀ a' m'),
        parisiLogMoment_gaussianReal_add_mul_sq_div u (a 0) (parisiThetaSeq θ₀ a' m') (m 0)
          hθ'_ne (hm 0) hratio, parisiThetaLogSum_succ, parisiThetaSeq_succ]
      ring

/-- Admissibility guarantees `ParisiCascadeIntegrable` for the Gaussian quadratic observable. -/
lemma parisiCascadeIntegrable_sq_div_two {r : ℕ} (θ₀ u : ℝ) (a m : Fin r → ℝ)
    (hm : ∀ i, m i ≠ 0) (hadm : ParisiThetaAdmissible θ₀ a m) :
    ParisiCascadeIntegrable (fun _ : Fin r ↦ gaussianReal 0 1) m
        (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀)) :=
  (parisiCascadeSeq_sq_div_two_aux θ₀ u a m hm hadm).1

/-- **Exact closed-form evaluation of an `r`-level Gaussian quadratic Parisi cascade**. -/
theorem parisiCascadeSeq_sq_div_two_eq {r : ℕ} (θ₀ u : ℝ) (a m : Fin r → ℝ)
    (hm : ∀ i, m i ≠ 0) (hadm : ParisiThetaAdmissible θ₀ a m) :
    parisiCascadeSeq (fun _ : Fin r ↦ gaussianReal 0 1) m
        (fun z ↦ (u + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀)) =
      parisiThetaLogSum θ₀ a m + u ^ 2 / (2 * parisiThetaSeq θ₀ a m) :=
  (parisiCascadeSeq_sq_div_two_aux θ₀ u a m hm hadm).2

/-- **Full `(r + 1)`-level Gaussian quadratic Parisi cascade with outer Gaussian expectation**. -/
theorem integral_parisiCascadeSeq_sq_div_two_eq {r : ℕ} (θ₀ a_outer : ℝ) (a m : Fin r → ℝ)
    (hm : ∀ i, m i ≠ 0) (hadm : ParisiThetaAdmissible θ₀ a m) :
    ∫ z_out : ℝ, parisiCascadeSeq (fun _ : Fin r ↦ gaussianReal 0 1) m
        (fun z ↦ (a_outer * z_out + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀))
      ∂gaussianReal 0 1 =
      parisiThetaLogSum θ₀ a m + a_outer ^ 2 / (2 * parisiThetaSeq θ₀ a m) := by
  have heq : (fun z_out : ℝ ↦ parisiCascadeSeq (fun _ : Fin r ↦ gaussianReal 0 1) m
      (fun z ↦ (a_outer * z_out + ∑ i : Fin r, a i * z i) ^ 2 / (2 * θ₀))) =
      fun z_out ↦ parisiThetaLogSum θ₀ a m +
        (a_outer ^ 2 / (2 * parisiThetaSeq θ₀ a m)) * z_out ^ 2 := by
    ext z_out; rw [parisiCascadeSeq_sq_div_two_eq θ₀ (a_outer * z_out) a m hm hadm]; ring
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
  rw [heq, integral_add (integrable_const _) (hsq_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hsq : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [hsq, mul_one]

/-- **Threshold sharpness for `ParisiThetaAdmissible`.** At the boundary exponent
`c * a^2 / (2 * θ) = 1 / 2`, `z ↦ exp(z^2 / 2)` is not integrable under `gaussianReal 0 1`. -/
theorem not_integrable_exp_sq_gaussianReal_threshold :
    ¬ Integrable (fun z : ℝ ↦ Real.exp (z ^ 2 / 2)) (gaussianReal 0 1) := by
  intro hint
  have h1 : Integrable (fun z : ℝ ↦ Real.exp ((1 / 2 : ℝ) * (1 * z ^ 2))) (gaussianReal 0 1) := by
    convert hint using 3; ring
  have hmem : (1 / 2 : ℝ) ∈ integrableExpSet (fun z : ℝ ↦ 1 * z ^ 2) (gaussianReal 0 1) := h1
  rw [TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff] at hmem
  norm_num at hmem

end GaussianQuadraticCascade

end ProbabilityTheory
