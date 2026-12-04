module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleDifference
public import PaperLib.Probability.Diffusion.PolygonalTightness

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

/-!
# Self-Contained `ℱ₀`-Weighted Martingale CLT Under Fourth-Moment Control

This module proves a reusable `ℱ₀`-weighted martingale central limit theorem under fourth-moment
control (`ProbabilityTheory.tendsto_integral_exp_initial_add_martingale_sum_of_fourth_moment`).
Given a martingale difference array `ξ` with predictable quadratic variation converging in
probability to `v : ℝ≥0` and vanishing fourth-moment sum `∑_{j < k n} E[(ξ n j)^4] → 0`, together
with an `ℱ n 0`-measurable initial vector `Y₀ n` converging in distribution to `Y₀'`, the joint
characteristic function of `(Y₀ n, ∑_{j < k n} ξ n j)` factorizes asymptotically into the product of
the characteristic function of `Y₀'` and the Gaussian factor `exp(-v / 2)`.

## Main declarations

* `ProbabilityTheory.tendsto_integral_exp_initial_add_martingale_sum_of_fourth_moment`:
  asymptotic characteristic-function factorization for an `ℱ₀`-measurable initial vector plus a
  fourth-moment-controlled martingale difference sum.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section WeightedMartingaleCLT

private lemma norm_exp_neg_div_two_sub_one_add_le {a : ℝ} (ha : 0 ≤ a) :
    ‖Complex.exp (-(a : ℂ) / 2) - (1 - (a : ℂ) / 2)‖ ≤ a ^ 2 / 8 := by
  have hreal : Complex.exp (-(a : ℂ) / 2) - (1 - (a : ℂ) / 2) =
      ((Real.exp (-a / 2) - (1 - a / 2) : ℝ) : ℂ) := by
    push_cast; simp
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 1 - a / 2 ≤ Real.exp (-a / 2) := by linarith [Real.add_one_le_exp (-a / 2)]
  rw [abs_of_nonneg (by linarith)]
  have hexp_ge : 1 + (a / 2) + (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ a / 2 by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hprod : 1 ≤ Real.exp (a / 2) * (1 - a / 2 + (a / 2) ^ 2 / 2) := by
    have hnn : 0 ≤ 1 - a / 2 + (a / 2) ^ 2 / 2 := by nlinarith [sq_nonneg (a / 2 - 1)]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hnn
    have halg : (1 + a / 2 + (a / 2) ^ 2 / 2) * (1 - a / 2 + (a / 2) ^ 2 / 2) =
        1 + (a / 2) ^ 4 / 4 := by ring
    linarith [show 0 ≤ (a / 2) ^ 4 / 4 by positivity]
  have hinv : Real.exp (-a / 2) = (Real.exp (a / 2))⁻¹ := by rw [neg_div, Real.exp_neg]
  have hle : Real.exp (-a / 2) ≤ 1 - a / 2 + (a / 2) ^ 2 / 2 := by
    rw [hinv]
    have hinv1 := (inv_mul_le_iff₀ (Real.exp_pos (a / 2))).mpr
      (by simpa [mul_comm] using hprod)
    simpa only [mul_one] using hinv1
  linarith

private lemma abs_cube_le_sq_add_pow_four (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |x| ^ 3 ≤ (δ / 2) * x ^ 2 + x ^ 4 / (2 * δ) := by
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : 0 ≤ (|x| ^ 2 - δ * |x|) ^ 2 := sq_nonneg _
  have hdiv : 2 * δ * |x| ^ 3 ≤ x ^ 4 + δ ^ 2 * x ^ 2 := by
    have hpow4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [hx2]
        _ = x ^ 4 := by ring
    have hexp : (|x| ^ 2 - δ * |x|) ^ 2 = x ^ 4 - 2 * δ * |x| ^ 3 + δ ^ 2 * x ^ 2 := by
      rw [← hpow4, ← hx2]; ring
    linarith
  calc |x| ^ 3 = (2 * δ * |x| ^ 3) / (2 * δ) := by field_simp [hδ.ne']
    _ ≤ (x ^ 4 + δ ^ 2 * x ^ 2) / (2 * δ) := div_le_div_of_nonneg_right hdiv (by positivity)
    _ = (δ / 2) * x ^ 2 + x ^ 4 / (2 * δ) := by field_simp [hδ.ne']; ring

private lemma integral_condExp_sq_le {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {f : Ω₀ → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (μ[f | m] ω) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ := by
  have hce : MemLp (μ[f | m]) 2 μ := hf.condExp one_le_two
  have hce_int : Integrable (μ[f | m]) μ := integrable_condExp
  have hprod : Integrable (fun ω ↦ μ[f | m] ω * (f ω - μ[f | m] ω)) μ :=
    hce.integrable_mul (hf.sub hce)
  have horth : ∫ ω, μ[f | m] ω * (f ω - μ[f | m] ω) ∂μ = 0 := by
    rw [← integral_condExp hm]
    refine integral_eq_zero_of_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      ((hf.integrable one_le_two).sub hce_int)
    have hsub := condExp_sub (hf.integrable one_le_two) hce_int m
    have hce2 := condExp_condExp_of_le (μ := μ) (f := f) le_rfl hm
    filter_upwards [hpull, hsub, hce2] with ω hp hs hc
    change μ[μ[f | m] * fun ω' ↦ f ω' - μ[f | m] ω' | m] ω = 0
    rw [hp]; simp only [Pi.mul_apply]; change μ[f | m] ω * μ[f - μ[f | m] | m] ω = 0
    rw [hs]; simp [Pi.sub_apply, hc]
  have hid : (fun ω ↦ f ω ^ 2) = fun ω ↦
      ((μ[f | m] ω) ^ 2 + (f ω - μ[f | m] ω) ^ 2) + 2 * (μ[f | m] ω * (f ω - μ[f | m] ω)) := by
    ext ω; ring
  have hdiff_sq : Integrable (fun ω ↦ (f ω - μ[f | m] ω) ^ 2) μ := (hf.sub hce).integrable_sq
  have hint_eq : ∫ ω, f ω ^ 2 ∂μ =
      ∫ ω, (μ[f | m] ω) ^ 2 ∂μ + ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ := by
    rw [hid]
    have h1 := integral_add (μ := μ) (f := fun ω ↦ (μ[f | m] ω) ^ 2 + (f ω - μ[f | m] ω) ^ 2)
      (g := fun ω ↦ 2 * (μ[f | m] ω * (f ω - μ[f | m] ω)))
      (hce.integrable_sq.add hdiff_sq) (hprod.const_mul 2)
    have h2 := integral_add (μ := μ) (f := fun ω ↦ (μ[f | m] ω) ^ 2)
      (g := fun ω ↦ (f ω - μ[f | m] ω) ^ 2) hce.integrable_sq hdiff_sq
    rw [h1, h2, integral_const_mul, horth, mul_zero, add_zero]
  linarith [integral_nonneg (μ := μ) (f := fun ω ↦ (f ω - μ[f | m] ω) ^ 2) fun _ ↦ sq_nonneg _]

private lemma integral_mul_complex_eq_zero_of_condExp_zero {Ω₀ : Type*}
    {m m₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {F : Ω₀ → ℂ} (hF_sm : StronglyMeasurable[m] F) {C : ℝ} (hF_bd : ∀ ω, ‖F ω‖ ≤ C)
    {h : Ω₀ → ℝ} (hh_int : Integrable h μ) (hh_zero : μ[h | m] =ᵐ[μ] 0) :
    ∫ ω, F ω * (h ω : ℂ) ∂μ = 0 := by
  have hre_bd (ω : Ω₀) : |(F ω).re| ≤ C := (Complex.abs_re_le_norm (F ω)).trans (hF_bd ω)
  have him_bd (ω : Ω₀) : |(F ω).im| ≤ C := (Complex.abs_im_le_norm (F ω)).trans (hF_bd ω)
  have hre_sm : StronglyMeasurable[m] (fun ω ↦ (F ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hF_sm
  have him_sm : StronglyMeasurable[m] (fun ω ↦ (F ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hF_sm
  have hre_int : Integrable (fun ω ↦ (F ω).re * h ω) μ :=
    hh_int.bdd_mul (hre_sm.mono hm).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hre_bd ω)
  have him_int : Integrable (fun ω ↦ (F ω).im * h ω) μ :=
    hh_int.bdd_mul (him_sm.mono hm).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact him_bd ω)
  have hre0 : ∫ ω, (F ω).re * h ω ∂μ = 0 := by
    rw [← integral_condExp hm]; refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hre_sm hre_int hh_int, hh_zero]
      with ω hp h0
    change μ[(fun ω' ↦ (F ω').re) * h | m] ω = 0; rw [hp]; simp [h0]
  have him0 : ∫ ω, (F ω).im * h ω ∂μ = 0 := by
    rw [← integral_condExp hm]; refine integral_eq_zero_of_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left him_sm him_int hh_int, hh_zero]
      with ω hp h0
    change μ[(fun ω' ↦ (F ω').im) * h | m] ω = 0; rw [hp]; simp [h0]
  have hsplit : (fun ω ↦ F ω * (h ω : ℂ)) = fun ω ↦
      Complex.ofRealCLM ((F ω).re * h ω) + Complex.I * Complex.ofRealCLM ((F ω).im * h ω) := by
    ext ω; apply Complex.ext <;> simp
  rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp hre_int)
    ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int]
  simp [hre0, him0]

private lemma integral_exp_I_eq_cos_add_I_sin {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {θ : ℝ × ℝ → ℝ} (hθ : Continuous θ)
    {X : Ω₀ → ℝ × ℝ} (hX : AEMeasurable X μ) :
    ∫ ω, Complex.exp (Complex.I * ↑(θ (X ω))) ∂μ =
      ((∫ ω, Real.cos (θ (X ω)) ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ ω, Real.sin (θ (X ω)) ∂μ : ℝ) : ℂ) := by
  have hc : Integrable (fun ω ↦ Real.cos (θ (X ω))) μ :=
    Integrable.of_bound ((Real.continuous_cos.comp hθ).aestronglyMeasurable.comp_aemeasurable hX)
      1 (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hs : Integrable (fun ω ↦ Real.sin (θ (X ω))) μ :=
    Integrable.of_bound ((Real.continuous_sin.comp hθ).aestronglyMeasurable.comp_aemeasurable hX)
      1 (.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have heul : (fun ω ↦ Complex.exp (Complex.I * ↑(θ (X ω)))) = fun ω ↦
      Complex.ofRealCLM (Real.cos (θ (X ω))) +
        Complex.I * Complex.ofRealCLM (Real.sin (θ (X ω))) := by
    ext ω; simp only [Complex.ofRealCLM_apply]
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [heul, integral_add (Complex.ofRealCLM.integrable_comp hc)
    ((Complex.ofRealCLM.integrable_comp hs).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hc,
    Complex.ofRealCLM.integral_comp_comm hs]; rfl

private lemma tendsto_integral_exp_I_of_tendstoInDistribution
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y₀ : (n : ℕ) → Ω n → ℝ × ℝ} {Y₀' : Ω' → ℝ × ℝ}
    (hY₀_dist : TendstoInDistribution Y₀ atTop Y₀' P P')
    {θ : ℝ × ℝ → ℝ} (hθ : Continuous θ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * ↑(θ (Y₀ n ω))) ∂P n) atTop
      (𝓝 (∫ ω', Complex.exp (Complex.I * ↑(θ (Y₀' ω'))) ∂P')) := by
  have hre : Tendsto (fun n ↦ ∫ ω, Real.cos (θ (Y₀ n ω)) ∂P n) atTop
      (𝓝 (∫ ω', Real.cos (θ (Y₀' ω')) ∂P')) := by
    let b : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun x ↦ Real.cos (θ x), by fun_prop⟩ 2 fun x y ↦ by
        change dist (Real.cos (θ x)) (Real.cos (θ y)) ≤ 2
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [Real.neg_one_le_cos (θ x), Real.cos_le_one (θ x),
          Real.neg_one_le_cos (θ y), Real.cos_le_one (θ y)]
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hY₀_dist.tendsto b
    refine (hw.congr fun n ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · change ∫ x, Real.cos (θ x) ∂((P n).map (Y₀ n)) = _
      exact integral_map (hY₀_dist.forall_aemeasurable n)
        (Real.continuous_cos.comp hθ).aestronglyMeasurable
    · change ∫ x, Real.cos (θ x) ∂(P'.map Y₀') = _
      exact integral_map hY₀_dist.aemeasurable_limit
        (Real.continuous_cos.comp hθ).aestronglyMeasurable
  have him : Tendsto (fun n ↦ ∫ ω, Real.sin (θ (Y₀ n ω)) ∂P n) atTop
      (𝓝 (∫ ω', Real.sin (θ (Y₀' ω')) ∂P')) := by
    let b : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun x ↦ Real.sin (θ x), by fun_prop⟩ 2 fun x y ↦ by
        change dist (Real.sin (θ x)) (Real.sin (θ y)) ≤ 2
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [Real.neg_one_le_sin (θ x), Real.sin_le_one (θ x),
          Real.neg_one_le_sin (θ y), Real.sin_le_one (θ y)]
    have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hY₀_dist.tendsto b
    refine (hw.congr fun n ↦ ?_).trans_eq (congrArg 𝓝 ?_)
    · change ∫ x, Real.sin (θ x) ∂((P n).map (Y₀ n)) = _
      exact integral_map (hY₀_dist.forall_aemeasurable n)
        (Real.continuous_sin.comp hθ).aestronglyMeasurable
    · change ∫ x, Real.sin (θ x) ∂(P'.map Y₀') = _
      exact integral_map hY₀_dist.aemeasurable_limit
        (Real.continuous_sin.comp hθ).aestronglyMeasurable
  have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp him).const_mul Complex.I)
  rw [← integral_exp_I_eq_cos_add_I_sin hθ hY₀_dist.aemeasurable_limit] at hcomb
  exact hcomb.congr fun n ↦
    (integral_exp_I_eq_cos_add_I_sin hθ (hY₀_dist.forall_aemeasurable n)).symm

private lemma compensated_exp_step_bound
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω₀ → ℝ} {g : Ω₀ → ℂ} {K : ℝ} (hK : 0 < K)
    (hg_sm : StronglyMeasurable[ℱ 0] g) (hg_norm : ∀ ω, ‖g ω‖ = 1)
    {j : ℕ} (hξ_sm : ∀ i ≤ j, StronglyMeasurable[ℱ (i + 1)] (ξ i))
    (hξ_int : Integrable (ξ j) P) (hξ_sq : Integrable (fun ω ↦ ξ j ω ^ 2) P)
    (hξ_ce0 : P[ξ j | ℱ j] =ᵐ[P] 0) (hξ_lp4 : MemLp (ξ j) (4 : ℕ) P)
    {δ : ℝ} (hδ : 0 < δ) :
    let σsq (i : ℕ) (ω : Ω₀) : ℝ := max ((P[fun ω' ↦ ξ i ω' ^ 2 | ℱ i]) ω) 0
    let keep (i : ℕ) : Set Ω₀ := {ω | ∑ r ∈ Finset.range (i + 1), σsq r ω ≤ K}
    let ξs (i : ℕ) (ω : Ω₀) : ℝ := (keep i).indicator (ξ i) ω
    let vs (i : ℕ) (ω : Ω₀) : ℝ := (keep i).indicator (σsq i) ω
    let Ms (p : ℕ) (ω : Ω₀) : ℂ :=
      g ω * Complex.exp (Complex.I * ↑(∑ i ∈ Finset.range p, ξs i ω) +
        ↑(∑ i ∈ Finset.range p, vs i ω) / 2)
    ‖∫ ω, (Ms (j + 1) ω - Ms j ω) ∂P‖ ≤
      Real.exp (K / 2) *
        ((δ / 12) * ∫ ω, vs j ω ∂P + (1 / (12 * δ) + 1 / 8) * ∫ ω, ξ j ω ^ 4 ∂P) := by
  intro σsq keep ξs vs Ms
  have hσsq_sm (i : ℕ) : StronglyMeasurable[ℱ i] (σsq i) :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hσsq_ae : σsq j =ᵐ[P] P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] := by
    filter_upwards [condExp_nonneg (μ := P) (m := ℱ j)
      (.of_forall fun ω ↦ sq_nonneg (ξ j ω))] with ω hω
    exact max_eq_left hω
  have hkeep_meas (i : ℕ) : MeasurableSet[ℱ i] (keep i) := by
    have hV_sm : StronglyMeasurable[ℱ i] (fun ω ↦ ∑ r ∈ Finset.range (i + 1), σsq r ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun r hr ↦
        (hσsq_sm r).mono (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))
    exact hV_sm.measurable measurableSet_Iic
  have hVs_le (p : ℕ) (ω : Ω₀) : ∑ i ∈ Finset.range p, vs i ω ≤ K := by
    induction p with
    | zero => simp [hK.le]
    | succ p ih =>
      rw [Finset.sum_range_succ]
      by_cases hω : ω ∈ keep p
      · have hle : ∑ i ∈ Finset.range p, vs i ω + vs p ω ≤
            ∑ r ∈ Finset.range (p + 1), σsq r ω := by
          rw [Finset.sum_range_succ]
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (by simp [vs, hω])
          by_cases hi : ω ∈ keep i <;> simp [vs, hi, σsq]
        exact hle.trans hω
      · simp [vs, hω, ih]
  have hMs_int (p : ℕ) (hp : p ≤ j + 1) : Integrable (Ms p) P := by
    have hS_sm : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range p, ξs i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        ((hξ_sm i (Nat.lt_succ_iff.mp ((Finset.mem_range.mp hi).trans_le hp))).mono
          (ℱ.le (i + 1))).indicator (ℱ.le i _ (hkeep_meas i))
    have hV_sm : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range p, vs i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        ((hσsq_sm i).mono (ℱ.le i)).indicator (ℱ.le i _ (hkeep_meas i))
    have hdiv_sm : StronglyMeasurable (fun ω ↦ (↑(∑ i ∈ Finset.range p, vs i ω) : ℂ) / 2) :=
      (continuous_id.div_const 2).comp_stronglyMeasurable
        (Complex.continuous_ofReal.comp_stronglyMeasurable hV_sm)
    refine Integrable.of_bound
      ((((hg_sm.mono (ℱ.le 0)).mul
        (Complex.continuous_exp.comp_stronglyMeasurable
          (((Complex.continuous_ofReal.comp_stronglyMeasurable hS_sm).const_mul Complex.I).add
            hdiv_sm)))).aestronglyMeasurable)
      (Real.exp (K / 2)) (.of_forall fun ω ↦ ?_)
    dsimp only [Ms]; rw [norm_mul, hg_norm, one_mul, Complex.norm_exp]
    have hre : (Complex.I * ↑(∑ i ∈ Finset.range p, ξs i ω) +
        ↑(∑ i ∈ Finset.range p, vs i ω) / 2).re = (∑ i ∈ Finset.range p, vs i ω) / 2 := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith [hVs_le p ω])
  let F : Ω₀ → ℂ := fun ω ↦
    g ω * Complex.exp (Complex.I * ↑(∑ i ∈ Finset.range j, ξs i ω) +
      ↑(∑ i ∈ Finset.range (j + 1), vs i ω) / 2)
  have hF_sm : StronglyMeasurable[ℱ j] F := by
    have hS_sm : StronglyMeasurable[ℱ j] (fun ω ↦ ∑ i ∈ Finset.range j, ξs i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (((hξ_sm i (Finset.mem_range.mp hi).le).indicator
          (ℱ.mono (Nat.le_succ i) _ (hkeep_meas i))).mono
            (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))))
    have hV_sm : StronglyMeasurable[ℱ j] (fun ω ↦ ∑ i ∈ Finset.range (j + 1), vs i ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (((hσsq_sm i).indicator (hkeep_meas i)).mono
          (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    have hdiv_sm : StronglyMeasurable[ℱ j]
        (fun ω ↦ (↑(∑ i ∈ Finset.range (j + 1), vs i ω) : ℂ) / 2) :=
      (continuous_id.div_const 2).comp_stronglyMeasurable
        (Complex.continuous_ofReal.comp_stronglyMeasurable hV_sm)
    exact (hg_sm.mono (ℱ.mono (Nat.zero_le j))).mul <|
      Complex.continuous_exp.comp_stronglyMeasurable <|
        ((Complex.continuous_ofReal.comp_stronglyMeasurable hS_sm).const_mul Complex.I).add hdiv_sm
  have hF_norm (ω : Ω₀) : ‖F ω‖ ≤ Real.exp (K / 2) := by
    dsimp only [F]; rw [norm_mul, hg_norm, one_mul, Complex.norm_exp]
    have hre : (Complex.I * ↑(∑ i ∈ Finset.range j, ξs i ω) +
        ↑(∑ i ∈ Finset.range (j + 1), vs i ω) / 2).re =
        (∑ i ∈ Finset.range (j + 1), vs i ω) / 2 := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith [hVs_le (j + 1) ω])
  have hMs_diff (ω : Ω₀) : Ms (j + 1) ω - Ms j ω =
      F ω * (Complex.exp (Complex.I * ↑(ξs j ω)) - Complex.exp (-(vs j ω : ℂ) / 2)) := by
    dsimp only [Ms, F]
    rw [Finset.sum_range_succ (fun i ↦ ξs i ω) j,
      Finset.sum_range_succ (fun i ↦ vs i ω) j, mul_sub]
    congr 1
    · rw [mul_assoc (g ω), ← Complex.exp_add]; congr 2; push_cast; ring
    · rw [mul_assoc (g ω), ← Complex.exp_add]; congr 2; push_cast; ring
  let R₁ : Ω₀ → ℂ := fun ω ↦
    Complex.exp (Complex.I * ↑(ξs j ω)) - (1 + Complex.I * ↑(ξs j ω) - ↑(ξs j ω) ^ 2 / 2)
  let R₂ : Ω₀ → ℂ := fun ω ↦ Complex.exp (-(vs j ω : ℂ) / 2) - (1 - ↑(vs j ω) / 2)
  have hξs_sm : StronglyMeasurable (ξs j) :=
    ((hξ_sm j le_rfl).mono (ℱ.le (j + 1))).indicator (ℱ.le j _ (hkeep_meas j))
  have hξs_lp4 : MemLp (ξs j) (4 : ℕ) P :=
    hξ_lp4.mono hξs_sm.aestronglyMeasurable (.of_forall fun ω ↦ norm_indicator_le_norm_self _ _)
  have hξs_int : Integrable (ξs j) P :=
    (hξs_lp4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ (4 : ℕ))).integrable one_le_two
  have hξs_sq_int : Integrable (fun ω ↦ ξs j ω ^ 2) P :=
    (hξs_lp4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ (4 : ℕ))).integrable_sq
  have hξ4_int : Integrable (fun ω ↦ ξ j ω ^ 4) P :=
    (hξ_lp4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun ω ↦ by
      change ‖ξ j ω‖ ^ 4 = ξ j ω ^ 4; rw [Real.norm_eq_abs]
      calc |ξ j ω| ^ 4 = (|ξ j ω| ^ 2) ^ 2 := by ring
        _ = (ξ j ω ^ 2) ^ 2 := by rw [sq_abs]
        _ = ξ j ω ^ 4 := by ring)
  have hξ2_mem2 : MemLp (fun ω ↦ ξ j ω ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (hξ_lp4.aestronglyMeasurable.pow 2)).mpr <|
      hξ4_int.congr (.of_forall fun ω ↦ by change ξ j ω ^ 4 = (ξ j ω ^ 2) ^ 2; ring)
  have hvs_int : Integrable (vs j) P :=
    ((integrable_condExp (μ := P) (m := ℱ j) (f := fun ω' ↦ ξ j ω' ^ 2)).indicator
      (ℱ.le j _ (hkeep_meas j))).congr
      (hσsq_ae.mono fun ω hω ↦ by by_cases h : ω ∈ keep j <;> simp [vs, h, hω])
  have hvs_sq_int : Integrable (fun ω ↦ vs j ω ^ 2) P :=
    ((hξ2_mem2.condExp (m := ℱ j) one_le_two).indicator
      (ℱ.le j _ (hkeep_meas j)).nullMeasurableSet).integrable_sq.congr
      (hσsq_ae.mono fun ω hω ↦ by by_cases h : ω ∈ keep j <;> simp [vs, h, hω])
  have hvs_sq_le_ξ4 : ∫ ω, vs j ω ^ 2 ∂P ≤ ∫ ω, ξ j ω ^ 4 ∂P := by
    have hsq_le : ∀ᵐ ω ∂P, vs j ω ^ 2 ≤ (P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) ^ 2 := by
      filter_upwards [hσsq_ae] with ω hω
      by_cases h : ω ∈ keep j <;> simp [vs, h, hω, sq_nonneg]
    calc ∫ ω, vs j ω ^ 2 ∂P
        ≤ ∫ ω, (P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j] ω) ^ 2 ∂P :=
            integral_mono_ae hvs_sq_int (hξ2_mem2.condExp one_le_two).integrable_sq hsq_le
      _ ≤ ∫ ω, (ξ j ω ^ 2) ^ 2 ∂P := integral_condExp_sq_le (ℱ.le j) hξ2_mem2
      _ = ∫ ω, ξ j ω ^ 4 ∂P := integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hξs_cond0 : P[ξs j | ℱ j] =ᵐ[P] 0 := by
    filter_upwards [condExp_indicator (μ := P) hξ_int (hkeep_meas j), hξ_ce0] with ω h1 h2
    change P[(keep j).indicator (ξ j) | ℱ j] ω = 0
    rw [h1]; by_cases hω : ω ∈ keep j <;> simp [hω, h2]
  have hsq_diff_cond0 : P[fun ω ↦ ξs j ω ^ 2 - vs j ω | ℱ j] =ᵐ[P] 0 := by
    have hsq_ind : (fun ω ↦ ξs j ω ^ 2) = (keep j).indicator (fun ω ↦ ξ j ω ^ 2) := by
      ext ω; by_cases hω : ω ∈ keep j <;> simp [ξs, hω]
    have hce1 : P[fun ω ↦ ξs j ω ^ 2 | ℱ j] =ᵐ[P] vs j := by
      rw [hsq_ind]
      filter_upwards [condExp_indicator (μ := P) hξ_sq (hkeep_meas j), hσsq_ae] with ω h1 h2
      rw [h1]; by_cases hω : ω ∈ keep j <;> simp [vs, hω, h2]
    have hce2 : P[vs j | ℱ j] =ᵐ[P] vs j :=
      (condExp_of_stronglyMeasurable (ℱ.le j) ((hσsq_sm j).indicator (hkeep_meas j))
        hvs_int).eventuallyEq
    filter_upwards [condExp_sub hξs_sq_int hvs_int (ℱ j), hce1, hce2] with ω hs h1 h2
    simp only [Pi.sub_apply] at hs
    change P[(fun ω' ↦ ξs j ω' ^ 2) - vs j | ℱ j] ω = 0; rw [hs, h1, h2, sub_self]
  have hξs_sq_eq_vs : ∫ ω, ξs j ω ^ 2 ∂P = ∫ ω, vs j ω ∂P := by
    have h0 : ∫ ω, (ξs j ω ^ 2 - vs j ω) ∂P = 0 := by
      rw [← integral_condExp (ℱ.le j)]; exact integral_eq_zero_of_ae hsq_diff_cond0
    linarith [integral_sub hξs_sq_int hvs_int]
  have hFQ₁ : ∫ ω, (Complex.I * F ω) * (ξs j ω : ℂ) ∂P = 0 :=
    integral_mul_complex_eq_zero_of_condExp_zero (ℱ.le j) (hF_sm.const_mul Complex.I)
      (fun ω ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact hF_norm ω) hξs_int hξs_cond0
  have hFQ₂ : ∫ ω, (-(1 / 2 : ℂ) * F ω) * ((ξs j ω ^ 2 - vs j ω : ℝ) : ℂ) ∂P = 0 :=
    integral_mul_complex_eq_zero_of_condExp_zero (C := Real.exp (K / 2)) (ℱ.le j)
      (hF_sm.const_mul _)
      (fun ω ↦ by
        rw [norm_mul, norm_neg, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
        linarith [hF_norm ω, Real.exp_pos (K / 2)])
      (hξs_sq_int.sub hvs_int) hsq_diff_cond0
  have hbd_int_F (h : Ω₀ → ℝ) (hh : Integrable h P) :
      Integrable (fun ω ↦ F ω * (h ω : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp hh).bdd_mul (c := Real.exp (K / 2))
      (hF_sm.mono (ℱ.le j)).aestronglyMeasurable (.of_forall hF_norm)
  have hQ₁_int : Integrable (fun ω ↦ (Complex.I * F ω) * (ξs j ω : ℂ)) P :=
    ((hbd_int_F (ξs j) hξs_int).const_mul Complex.I).congr (.of_forall fun ω ↦ by ring)
  have hQ₂_int : Integrable (fun ω ↦ (-(1 / 2 : ℂ) * F ω) * ((ξs j ω ^ 2 - vs j ω : ℝ) : ℂ)) P :=
    ((hbd_int_F (fun ω ↦ ξs j ω ^ 2 - vs j ω) (hξs_sq_int.sub hvs_int)).const_mul
      (-(1 / 2 : ℂ))).congr (.of_forall fun ω ↦ by ring)
  have hdiff_eq : (fun ω ↦ Ms (j + 1) ω - Ms j ω) =
      fun ω ↦ ((Complex.I * F ω) * (ξs j ω : ℂ) +
          (-(1 / 2 : ℂ) * F ω) * ((ξs j ω ^ 2 - vs j ω : ℝ) : ℂ)) +
        F ω * (R₁ ω - R₂ ω) := by
    ext ω; rw [hMs_diff ω]; dsimp only [R₁, R₂]; push_cast; ring
  have hFR_int : Integrable (fun ω ↦ F ω * (R₁ ω - R₂ ω)) P :=
    (((hMs_int (j + 1) le_rfl).sub (hMs_int j (Nat.le_succ j))).sub (hQ₁_int.add hQ₂_int)).congr
      (.of_forall fun ω ↦ by simp only [Pi.sub_apply, Pi.add_apply]; rw [congrFun hdiff_eq ω]; ring)
  have hFR_eq : ∫ ω, (Ms (j + 1) ω - Ms j ω) ∂P = ∫ ω, F ω * (R₁ ω - R₂ ω) ∂P := by
    rw [hdiff_eq]
    have ha1 := integral_add (μ := P)
      (f := fun ω ↦ (Complex.I * F ω) * (ξs j ω : ℂ) +
        (-(1 / 2 : ℂ) * F ω) * ((ξs j ω ^ 2 - vs j ω : ℝ) : ℂ))
      (g := fun ω ↦ F ω * (R₁ ω - R₂ ω)) (hQ₁_int.add hQ₂_int) hFR_int
    have ha2 := integral_add (μ := P)
      (f := fun ω ↦ (Complex.I * F ω) * (ξs j ω : ℂ))
      (g := fun ω ↦ (-(1 / 2 : ℂ) * F ω) * ((ξs j ω ^ 2 - vs j ω : ℝ) : ℂ))
      hQ₁_int hQ₂_int
    rw [ha1, ha2, hFQ₁, hFQ₂, add_zero, zero_add]
  rw [hFR_eq]
  have hnorm_le (ω : Ω₀) : ‖F ω * (R₁ ω - R₂ ω)‖ ≤
      Real.exp (K / 2) *
        ((δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4 + (1 / 8) * vs j ω ^ 2) := by
    have hR₁ : ‖R₁ ω‖ ≤ |ξs j ω| ^ 3 / 6 := by
      simpa only [R₁, mul_comm Complex.I] using norm_exp_mul_I_sub_quadratic_le_cube (ξs j ω)
    have hvs_nn : 0 ≤ vs j ω := by by_cases h : ω ∈ keep j <;> simp [vs, h, σsq]
    have hR₂ : ‖R₂ ω‖ ≤ vs j ω ^ 2 / 8 := norm_exp_neg_div_two_sub_one_add_le hvs_nn
    have hξs4_le : ξs j ω ^ 4 ≤ ξ j ω ^ 4 := by
      by_cases h : ω ∈ keep j
      · simp [ξs, h]
      · simp only [ξs, Set.indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        positivity
    have hcube := abs_cube_le_sq_add_pow_four (ξs j ω) hδ
    have hR12 : ‖R₁ ω - R₂ ω‖ ≤
        (δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4 + (1 / 8) * vs j ω ^ 2 := by
      have htri := (norm_sub_le (R₁ ω) (R₂ ω)).trans (add_le_add hR₁ hR₂)
      have hstep : |ξs j ω| ^ 3 / 6 ≤
          (δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4 := by
        calc |ξs j ω| ^ 3 / 6
            ≤ ((δ / 2) * ξs j ω ^ 2 + ξs j ω ^ 4 / (2 * δ)) / 6 := by gcongr
          _ = (δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξs j ω ^ 4 := by
              field_simp [hδ.ne']; ring
          _ ≤ (δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4 := by gcongr
      linarith
    calc ‖F ω * (R₁ ω - R₂ ω)‖ = ‖F ω‖ * ‖R₁ ω - R₂ ω‖ := norm_mul _ _
      _ ≤ Real.exp (K / 2) *
            ((δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4 + (1 / 8) * vs j ω ^ 2) :=
          mul_le_mul (hF_norm ω) hR12 (norm_nonneg _) (Real.exp_nonneg _)
  have hdom_int : Integrable (fun ω ↦ Real.exp (K / 2) *
      (((δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4) + (1 / 8) * vs j ω ^ 2)) P :=
    (((hξs_sq_int.const_mul (δ / 12)).add (hξ4_int.const_mul (1 / (12 * δ)))).add
      (hvs_sq_int.const_mul (1 / 8))).const_mul (Real.exp (K / 2))
  calc ‖∫ ω, F ω * (R₁ ω - R₂ ω) ∂P‖
      ≤ ∫ ω, ‖F ω * (R₁ ω - R₂ ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Real.exp (K / 2) *
          (((δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4) + (1 / 8) * vs j ω ^ 2) ∂P :=
        integral_mono hFR_int.norm hdom_int fun ω ↦ by linarith [hnorm_le ω]
    _ = Real.exp (K / 2) *
          ((δ / 12) * ∫ ω, ξs j ω ^ 2 ∂P + (1 / (12 * δ)) * ∫ ω, ξ j ω ^ 4 ∂P +
            (1 / 8) * ∫ ω, vs j ω ^ 2 ∂P) := by
        have hb1 := integral_add (μ := P)
          (f := fun ω ↦ (δ / 12) * ξs j ω ^ 2 + (1 / (12 * δ)) * ξ j ω ^ 4)
          (g := fun ω ↦ (1 / 8) * vs j ω ^ 2)
          ((hξs_sq_int.const_mul (δ / 12)).add (hξ4_int.const_mul (1 / (12 * δ))))
          (hvs_sq_int.const_mul (1 / 8))
        have hb2 := integral_add (μ := P)
          (f := fun ω ↦ (δ / 12) * ξs j ω ^ 2)
          (g := fun ω ↦ (1 / (12 * δ)) * ξ j ω ^ 4)
          (hξs_sq_int.const_mul (δ / 12)) (hξ4_int.const_mul (1 / (12 * δ)))
        rw [integral_const_mul, hb1, hb2, integral_const_mul, integral_const_mul,
          integral_const_mul]
    _ ≤ Real.exp (K / 2) *
          ((δ / 12) * ∫ ω, vs j ω ∂P + (1 / (12 * δ) + 1 / 8) * ∫ ω, ξ j ω ^ 4 ∂P) := by
        rw [hξs_sq_eq_vs]; have hpos := Real.exp_pos (K / 2); nlinarith [hvs_sq_le_ξ4]

private lemma norm_compensated_exp_diff_le
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω₀ → ℝ} {g : Ω₀ → ℂ} {v : ℝ≥0} {k : ℕ}
    (hg_norm : ∀ ω, ‖g ω‖ = 1) {η : ℝ} (hη_pos : 0 < η) (hη_le_half : η ≤ 1 / 2) :
    let σsq (j : ℕ) (ω : Ω₀) : ℝ := max ((P[fun ω' ↦ ξ j ω' ^ 2 | ℱ j]) ω) 0
    let V (p : ℕ) (ω : Ω₀) : ℝ := ∑ j ∈ Finset.range p, σsq j ω
    let K : ℝ := (v : ℝ) + 1
    let keep (j : ℕ) : Set Ω₀ := {ω | V (j + 1) ω ≤ K}
    let ξs (j : ℕ) (ω : Ω₀) : ℝ := (keep j).indicator (ξ j) ω
    let vs (j : ℕ) (ω : Ω₀) : ℝ := (keep j).indicator (σsq j) ω
    let Ms (p : ℕ) (ω : Ω₀) : ℂ :=
      g ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range p, ξs j ω) +
        ↑(∑ j ∈ Finset.range p, vs j ω) / 2)
    let B : Set Ω₀ := {ω | η ≤ |V k ω - (v : ℝ)|}
    ∀ ω, ‖g ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range k, ξ j ω)) -
        Complex.exp (-(v : ℂ) / 2) * Ms k ω‖ ≤
      Real.exp (1 / 2) * (η / 2) + B.indicator (fun _ ↦ 1 + Real.exp (K / 2)) ω := by
  intro σsq V K keep ξs vs Ms B ω
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hVs_le (p : ℕ) : ∑ j ∈ Finset.range p, vs j ω ≤ K := by
    induction p with
    | zero => simp [hK_pos.le]
    | succ p ih =>
      rw [Finset.sum_range_succ]
      by_cases hω : ω ∈ keep p
      · have hle : ∑ j ∈ Finset.range p, vs j ω + vs p ω ≤ V (p + 1) ω := by
          rw [show V (p + 1) ω = ∑ j ∈ Finset.range p, σsq j ω + σsq p ω from
            Finset.sum_range_succ _ p]
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (by simp [vs, hω])
          by_cases hj : ω ∈ keep j <;> simp [vs, hj, σsq]
        exact hle.trans hω
      · simp [vs, hω, ih]
  by_cases hωB : ω ∈ B
  · simp only [Set.indicator_of_mem hωB]
    have h1 : ‖g ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range k, ξ j ω))‖ = 1 := by
      rw [norm_mul, hg_norm, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (-(v : ℂ) / 2) * Ms k ω‖ ≤ Real.exp (K / 2) := by
      dsimp only [Ms]; rw [norm_mul, norm_mul, hg_norm, one_mul, Complex.norm_exp,
        Complex.norm_exp]
      have hre1 : (-(v : ℂ) / 2).re = -(v : ℝ) / 2 := by simp
      have hre2 : (Complex.I * ↑(∑ j ∈ Finset.range k, ξs j ω) +
          ↑(∑ j ∈ Finset.range k, vs j ω) / 2).re =
          (∑ j ∈ Finset.range k, vs j ω) / 2 := by simp
      rw [hre1, hre2, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hVs_le k, v.coe_nonneg])
    calc ‖_‖ ≤ 1 + Real.exp (K / 2) := by
          linarith [norm_sub_le
            (g ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range k, ξ j ω)))
            (Complex.exp (-(v : ℂ) / 2) * Ms k ω)]
      _ ≤ Real.exp (1 / 2) * (η / 2) + (1 + Real.exp (K / 2)) := by
          linarith [show 0 ≤ Real.exp (1 / 2) * (η / 2) by positivity]
  · simp only [Set.indicator_of_notMem hωB, add_zero]
    have hlt : |V k ω - (v : ℝ)| < η := not_le.mp hωB
    have hV_le_K : V k ω ≤ K := by have := (abs_lt.mp hlt).2; dsimp only [K]; linarith
    have hkeep_all : ∀ j < k, ω ∈ keep j := fun j hj ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
        fun _ _ _ ↦ le_max_right _ _).trans hV_le_K
    have hS_eq : ∑ j ∈ Finset.range k, ξs j ω = ∑ j ∈ Finset.range k, ξ j ω :=
      Finset.sum_congr rfl fun j hj ↦ by simp [ξs, hkeep_all j (Finset.mem_range.mp hj)]
    have hV_eq : ∑ j ∈ Finset.range k, vs j ω = V k ω :=
      Finset.sum_congr rfl fun j hj ↦ by simp [vs, hkeep_all j (Finset.mem_range.mp hj)]
    have hfactor : g ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range k, ξ j ω)) -
        Complex.exp (-(v : ℂ) / 2) * Ms k ω =
        g ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range k, ξ j ω)) *
          (1 - Complex.exp (↑((V k ω - (v : ℝ)) / 2))) := by
      dsimp only [Ms]; rw [hS_eq, hV_eq, mul_sub, mul_one]
      congr 1
      rw [mul_left_comm (Complex.exp (-(v : ℂ) / 2)), ← Complex.exp_add,
        mul_assoc (g ω), ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfactor, norm_mul, norm_mul, hg_norm, one_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hr : (1 : ℂ) - Complex.exp (↑((V k ω - (v : ℝ)) / 2)) =
        ((1 - Real.exp ((V k ω - (v : ℝ)) / 2) : ℝ) : ℂ) := by
      push_cast; simp
    rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    let x : ℝ := (V k ω - (v : ℝ)) / 2
    have hx_le : |x| ≤ η / 2 := by
      dsimp only [x]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hexp_lip : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hx0))]
        have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2; linarith
      · rw [abs_of_nonpos hx0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0))]
        have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (neg_nonneg.mpr hx0)
        nlinarith
    calc |Real.exp x - 1| ≤ |x| * Real.exp |x| := hexp_lip
      _ ≤ (η / 2) * Real.exp (1 / 2) :=
          mul_le_mul hx_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
            (by positivity)
      _ = Real.exp (1 / 2) * (η / 2) := mul_comm _ _

/-- **`ℱ₀`-weighted martingale CLT under 4th-moment control**:
if `ξ` is a martingale difference array with predictable quadratic variation converging in
probability to `v : ℝ≥0` and `∑_{j < k n} E[(ξ n j)^4] → 0`, and `Y₀ n` is `ℱ n 0`-measurable
converging in distribution to `Y₀'`, then the joint characteristic function factorizes:
`∫ exp(i (⟨u, Y₀ n⟩ + ∑_{j < k n} ξ n j)) ∂P n → (∫ exp(i ⟨u, Y₀'⟩) ∂P') * exp(-v / 2)`. -/
theorem tendsto_integral_exp_initial_add_martingale_sum_of_fourth_moment
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {Y₀ : (n : ℕ) → Ω n → ℝ × ℝ} {Y₀' : Ω' → ℝ × ℝ}
    {v : ℝ≥0} (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k P n ω - (v : ℝ)|})
        atTop (𝓝 0))
    (hξ_lp4 : ∀ n, ∀ j < k n, MemLp (ξ n j) (4 : ℕ) (P n))
    (hfour_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, ξ n j ω ^ 4 ∂P n) atTop (𝓝 0))
    (hY₀_sm : ∀ n, StronglyMeasurable[ℱ n 0] (Y₀ n))
    (hY₀_dist : TendstoInDistribution Y₀ atTop Y₀' P P')
    (u : ℝ × ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp
        (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 + ∑ j ∈ Finset.range (k n), ξ n j ω))
        ∂P n)
      atTop
      (𝓝 ((∫ ω', Complex.exp (Complex.I * ↑(u.1 * (Y₀' ω').1 + u.2 * (Y₀' ω').2)) ∂P') *
        Complex.exp (-(v : ℂ) / 2))) := by
  let θ (x : ℝ × ℝ) : ℝ := u.1 * x.1 + u.2 * x.2
  have hθ_cont : Continuous θ := by fun_prop
  let g (n : ℕ) (ω : Ω n) : ℂ := Complex.exp (Complex.I * ↑(θ (Y₀ n ω)))
  have hg_sm (n : ℕ) : StronglyMeasurable[ℱ n 0] (g n) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hθ_cont))).comp_stronglyMeasurable
      (hY₀_sm n)
  have hg_norm (n : ℕ) (ω : Ω n) : ‖g n ω‖ = 1 := by
    dsimp only [g]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let σsq (n j : ℕ) (ω : Ω n) : ℝ := max (((P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j]) ω) 0
  have hσsq_sm (n j : ℕ) : StronglyMeasurable[ℱ n j] (σsq n j) :=
    (continuous_id.max continuous_const).comp_stronglyMeasurable stronglyMeasurable_condExp
  have hσsq_ae (n : ℕ) {j : ℕ} (_ : j < k n) :
      σsq n j =ᵐ[P n] (P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j] := by
    filter_upwards [condExp_nonneg (μ := P n) (m := ℱ n j)
      (.of_forall fun ω ↦ sq_nonneg (ξ n j ω))] with ω hω
    exact max_eq_left hω
  let V (n p : ℕ) (ω : Ω n) : ℝ := ∑ j ∈ Finset.range p, σsq n j ω
  let K : ℝ := (v : ℝ) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let keep (n j : ℕ) : Set (Ω n) := {ω | V n (j + 1) ω ≤ K}
  have hkeep_meas (n j : ℕ) : MeasurableSet[ℱ n j] (keep n j) := by
    have hV_sm : StronglyMeasurable[ℱ n j] (V n (j + 1)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hσsq_sm n i).mono ((ℱ n).mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    exact hV_sm.measurable measurableSet_Iic
  let ξs (n j : ℕ) (ω : Ω n) : ℝ := (keep n j).indicator (ξ n j) ω
  let vs (n j : ℕ) (ω : Ω n) : ℝ := (keep n j).indicator (σsq n j) ω
  let Ms (n p : ℕ) (ω : Ω n) : ℂ :=
    g n ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range p, ξs n j ω) +
      ↑(∑ j ∈ Finset.range p, vs n j ω) / 2)
  have hVs_le (n p : ℕ) (ω : Ω n) : ∑ j ∈ Finset.range p, vs n j ω ≤ K := by
    induction p with
    | zero => simp [hK_pos.le]
    | succ p ih =>
      rw [Finset.sum_range_succ]
      by_cases hω : ω ∈ keep n p
      · have hle : ∑ j ∈ Finset.range p, vs n j ω + vs n p ω ≤ V n (p + 1) ω := by
          rw [show V n (p + 1) ω = ∑ j ∈ Finset.range p, σsq n j ω + σsq n p ω from
            Finset.sum_range_succ _ p]
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (by simp [vs, hω])
          by_cases hj : ω ∈ keep n j <;> simp [vs, hj, σsq]
        exact hle.trans hω
      · simp [vs, hω, ih]
  have hMs_int (n p : ℕ) (hp : p ≤ k n) : Integrable (Ms n p) (P n) := by
    have hS_sm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range p, ξs n j ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        ((hξ.stronglyMeasurable n ((Finset.mem_range.mp hj).trans_le hp)).mono
          ((ℱ n).le (j + 1))).indicator ((ℱ n).le j _ (hkeep_meas n j))
    have hV_sm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range p, vs n j ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        ((hσsq_sm n j).mono ((ℱ n).le j)).indicator ((ℱ n).le j _ (hkeep_meas n j))
    have hdiv_sm : StronglyMeasurable (fun ω ↦ (↑(∑ j ∈ Finset.range p, vs n j ω) : ℂ) / 2) :=
      (continuous_id.div_const 2).comp_stronglyMeasurable
        (Complex.continuous_ofReal.comp_stronglyMeasurable hV_sm)
    refine Integrable.of_bound
      ((((hg_sm n).mono ((ℱ n).le 0)).mul
        (Complex.continuous_exp.comp_stronglyMeasurable
          (((Complex.continuous_ofReal.comp_stronglyMeasurable hS_sm).const_mul Complex.I).add
            hdiv_sm))).aestronglyMeasurable)
      (Real.exp (K / 2)) (.of_forall fun ω ↦ ?_)
    dsimp only [Ms]; rw [norm_mul, hg_norm, one_mul, Complex.norm_exp]
    have hre : (Complex.I * ↑(∑ j ∈ Finset.range p, ξs n j ω) +
        ↑(∑ j ∈ Finset.range p, vs n j ω) / 2).re = (∑ j ∈ Finset.range p, vs n j ω) / 2 := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith [hVs_le n p ω])
  have htelesc (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
      ‖∫ ω, Ms n (k n) ω ∂P n - ∫ ω, g n ω ∂P n‖ ≤
        Real.exp (K / 2) *
          ((δ / 12) * K + (1 / (12 * δ) + 1 / 8) *
            ∑ j ∈ Finset.range (k n), ∫ ω, ξ n j ω ^ 4 ∂P n) := by
    have h0 : Ms n 0 = g n := by ext ω; simp [Ms]
    have hsub : ∫ ω, Ms n (k n) ω ∂P n - ∫ ω, g n ω ∂P n =
        ∑ j ∈ Finset.range (k n), ∫ ω, (Ms n (j + 1) ω - Ms n j ω) ∂P n := by
      have hint_sum := integral_finsetSum (μ := P n) (Finset.range (k n))
        (f := fun j ω ↦ Ms n (j + 1) ω - Ms n j ω) fun j hj ↦
          (hMs_int n (j + 1) (Finset.mem_range.mp hj)).sub
            (hMs_int n j (Finset.mem_range.mp hj).le)
      rw [← h0, ← hint_sum]
      have htel (ω : Ω n) : ∑ j ∈ Finset.range (k n), (Ms n (j + 1) ω - Ms n j ω) =
          Ms n (k n) ω - Ms n 0 ω := Finset.sum_range_sub (fun p ↦ Ms n p ω) (k n)
      simp_rw [htel]
      exact (integral_sub (hMs_int n (k n) le_rfl) (hMs_int n 0 (Nat.zero_le _))).symm
    have hsum_vs_le : ∑ j ∈ Finset.range (k n), ∫ ω, vs n j ω ∂P n ≤ K := by
      have hvs_int_all (j : ℕ) (hj : j < k n) : Integrable (vs n j) (P n) :=
        ((integrable_condExp (μ := P n) (m := ℱ n j) (f := fun ω' ↦ ξ n j ω' ^ 2)).indicator
          ((ℱ n).le j _ (hkeep_meas n j))).congr
            ((hσsq_ae n hj).mono fun ω hω ↦ by by_cases h : ω ∈ keep n j <;> simp [vs, h, hω])
      rw [← integral_finsetSum _ fun j hj ↦ hvs_int_all j (Finset.mem_range.mp hj)]
      exact (integral_mono
        (integrable_finsetSum _ fun j hj ↦ hvs_int_all j (Finset.mem_range.mp hj))
        (integrable_const K) fun ω ↦ hVs_le n (k n) ω).trans_eq (by simp)
    rw [hsub]
    calc ‖∑ j ∈ Finset.range (k n), ∫ ω, (Ms n (j + 1) ω - Ms n j ω) ∂P n‖
        ≤ ∑ j ∈ Finset.range (k n), ‖∫ ω, (Ms n (j + 1) ω - Ms n j ω) ∂P n‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (k n), Real.exp (K / 2) *
            ((δ / 12) * ∫ ω, vs n j ω ∂P n +
              (1 / (12 * δ) + 1 / 8) * ∫ ω, ξ n j ω ^ 4 ∂P n) :=
            Finset.sum_le_sum fun j hj ↦
              compensated_exp_step_bound hK_pos (hg_sm n) (hg_norm n)
                (fun i hi ↦ hξ.stronglyMeasurable n (hi.trans_lt (Finset.mem_range.mp hj)))
                (hξ.integrable n (Finset.mem_range.mp hj))
                (hξ.integrable_sq n (Finset.mem_range.mp hj))
                (hξ.condExp_ae_eq_zero n (Finset.mem_range.mp hj))
                (hξ_lp4 n j (Finset.mem_range.mp hj)) hδ
      _ = Real.exp (K / 2) *
            ((δ / 12) * ∑ j ∈ Finset.range (k n), ∫ ω, vs n j ω ∂P n +
              (1 / (12 * δ) + 1 / 8) * ∑ j ∈ Finset.range (k n), ∫ ω, ξ n j ω ^ 4 ∂P n) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (K / 2) *
            ((δ / 12) * K +
              (1 / (12 * δ) + 1 / 8) * ∑ j ∈ Finset.range (k n), ∫ ω, ξ n j ω ^ 4 ∂P n) := by
            gcongr
  have hMs_sub_g_tendsto :
      Tendsto (fun n ↦ ∫ ω, Ms n (k n) ω ∂P n - ∫ ω, g n ω ∂P n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := (ε / 2) / (Real.exp (K / 2) * K / 12 + 1)
    have hδ_pos : 0 < δ := div_pos (half_pos hε) (by positivity)
    have hfour_scaled : Tendsto (fun n ↦ Real.exp (K / 2) * (1 / (12 * δ) + 1 / 8) *
        ∑ j ∈ Finset.range (k n), ∫ ω, ξ n j ω ^ 4 ∂P n) atTop (𝓝 0) := by
      simpa using hfour_sum.const_mul (Real.exp (K / 2) * (1 / (12 * δ) + 1 / 8))
    have htail := (tendsto_order.mp hfour_scaled).2 (ε / 2) (half_pos hε)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp htail
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have h1 : Real.exp (K / 2) * ((δ / 12) * K) < ε / 2 := by
      have hlt : Real.exp (K / 2) * K / 12 < Real.exp (K / 2) * K / 12 + 1 := by linarith
      calc Real.exp (K / 2) * ((δ / 12) * K)
          = δ * (Real.exp (K / 2) * K / 12) := by ring
        _ < δ * (Real.exp (K / 2) * K / 12 + 1) := mul_lt_mul_of_pos_left hlt hδ_pos
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    have h2 := hn₀ n hn
    have h3 := htelesc n hδ_pos
    rw [mul_add, ← mul_assoc] at h3; linarith
  have hcomp_tendsto :
      Tendsto (fun n ↦
        (∫ ω, g n ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range (k n), ξ n j ω)) ∂P n) -
          Complex.exp (-(v : ℂ) / 2) * ∫ ω, Ms n (k n) ω ∂P n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let η : ℝ := min (1 / 2 : ℝ) (min (ε / (4 * Real.exp (1 / 2))) 1)
    have hη_pos : 0 < η := by positivity
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hev := (tendsto_order.mp (hV_prob η hη_pos)).2
      (ε / (4 * (1 + Real.exp (K / 2)))) (by positivity)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hS_int : Integrable (fun ω ↦
        g n ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range (k n), ξ n j ω))) (P n) := by
      have hS_sm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
          (hξ.stronglyMeasurable n (Finset.mem_range.mp hj)).mono ((ℱ n).le (j + 1))
      refine Integrable.of_bound
        ((((hg_sm n).mono ((ℱ n).le 0)).mul
          (Complex.continuous_exp.comp_stronglyMeasurable
            ((Complex.continuous_ofReal.comp_stronglyMeasurable hS_sm).const_mul
              Complex.I))).aestronglyMeasurable)
        1 (.of_forall fun ω ↦ by
          rw [norm_mul, hg_norm, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    rw [← integral_const_mul, ← integral_sub hS_int ((hMs_int n (k n) le_rfl).const_mul _)]
    have hV_ae : V n (k n) =ᵐ[P n] rowPredictableQuadVar ξ ℱ k P n := by
      have hall : ∀ j : Fin (k n), σsq n j.1 =ᵐ[P n] (P n)[fun ω' ↦ ξ n j.1 ω' ^ 2 | ℱ n j.1] :=
        fun j ↦ hσsq_ae n j.2
      filter_upwards [eventually_all.mpr hall] with ω hω
      rw [rowPredictableQuadVar_def]
      exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    let B : Set (Ω n) := {ω | η ≤ |V n (k n) ω - (v : ℝ)|}
    have hB_meas : MeasurableSet B := by
      have hV_sm : StronglyMeasurable (V n (k n)) :=
        Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hσsq_sm n j).mono ((ℱ n).le j)
      exact (continuous_abs.comp_stronglyMeasurable
        (hV_sm.sub stronglyMeasurable_const)).measurable measurableSet_Ici
    have hB_prob : (P n).real B < ε / (4 * (1 + Real.exp (K / 2))) := by
      have hcongr : (P n).real B =
          (P n).real {ω | η ≤ |rowPredictableQuadVar ξ ℱ k P n ω - (v : ℝ)|} :=
        measureReal_congr (hV_ae.mono fun ω hω ↦ by simp [B, hω])
      rw [hcongr]; exact hn₀ n hn
    have hpt := norm_compensated_exp_diff_le (P := P n) (ℱ := ℱ n) (ξ := ξ n) (g := g n)
      (v := v) (k := k n) (hg_norm n) hη_pos hη_le_half
    have hdom_int : Integrable (fun ω ↦
        Real.exp (1 / 2) * (η / 2) + B.indicator (fun _ ↦ 1 + Real.exp (K / 2)) ω) (P n) :=
      (integrable_const _).add ((integrable_const _).indicator hB_meas)
    calc ‖∫ ω, (g n ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range (k n), ξ n j ω)) -
            Complex.exp (-(v : ℂ) / 2) * Ms n (k n) ω) ∂P n‖
        ≤ ∫ ω, ‖g n ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range (k n), ξ n j ω)) -
            Complex.exp (-(v : ℂ) / 2) * Ms n (k n) ω‖ ∂P n :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (Real.exp (1 / 2) * (η / 2) + B.indicator (fun _ ↦ 1 + Real.exp (K / 2)) ω) ∂P n :=
          integral_mono (hS_int.sub ((hMs_int n (k n) le_rfl).const_mul _)).norm hdom_int hpt
      _ = Real.exp (1 / 2) * (η / 2) + (P n).real B * (1 + Real.exp (K / 2)) := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hB_meas),
            integral_const, probReal_univ, one_smul, integral_indicator_const _ hB_meas,
            smul_eq_mul]
      _ < ε / 4 + ε / 4 := by
          have h1 : Real.exp (1 / 2) * (η / 2) ≤ ε / 8 := by
            have hη_bd : η ≤ ε / (4 * Real.exp (1 / 2)) :=
              (min_le_right _ _).trans (min_le_left _ _)
            calc Real.exp (1 / 2) * (η / 2)
                ≤ Real.exp (1 / 2) * ((ε / (4 * Real.exp (1 / 2))) / 2) := by gcongr
              _ = ε / 8 := by field_simp [(Real.exp_pos (1 / 2)).ne']; ring
          have h2 : (P n).real B * (1 + Real.exp (K / 2)) < ε / 4 :=
            (mul_lt_mul_of_pos_right hB_prob (by positivity)).trans_eq
              (by field_simp [show (1 + Real.exp (K / 2)) ≠ 0 by positivity])
          linarith
      _ < ε := by linarith
  have hg_tendsto := tendsto_integral_exp_I_of_tendstoInDistribution hY₀_dist hθ_cont
  have hfinal := hcomp_tendsto.add
    ((hMs_sub_g_tendsto.add hg_tendsto).const_mul (Complex.exp (-(v : ℂ) / 2)))
  have hlim : (0 : ℂ) + Complex.exp (-(v : ℂ) / 2) *
      (0 + ∫ ω', Complex.exp (Complex.I * ↑(θ (Y₀' ω'))) ∂P') =
      (∫ ω', Complex.exp (Complex.I * ↑(θ (Y₀' ω'))) ∂P') * Complex.exp (-(v : ℂ) / 2) := by ring
  rw [hlim] at hfinal
  refine hfinal.congr fun n ↦ ?_
  have heq_int : ∫ ω, g n ω * Complex.exp (Complex.I * ↑(∑ j ∈ Finset.range (k n), ξ n j ω)) ∂P n =
      ∫ ω, Complex.exp
        (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 + ∑ j ∈ Finset.range (k n), ξ n j ω))
        ∂P n := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [g, θ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← heq_int]; ring

end WeightedMartingaleCLT

end ProbabilityTheory
