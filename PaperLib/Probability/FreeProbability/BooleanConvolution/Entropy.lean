module

public import PaperLib.Probability.FreeProbability.BooleanConvolution.RealPower

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boolean Entropy, Boolean Fisher Information, and Relative Information Functionals

This module defines the Boolean logarithmic entropy `\Gamma(\mu) = \int \log |x|\,d\mu(x)`, the
extended-real exponential `erealExp`, the squared-variable Boolean Fisher information kernel
`K^{(2)}(u, v) = (\log u - \log v) / (u - v)` on `(0, \infty)^2` together with its Stieltjes
integral representation `\int_0^\infty (u + s)^{-1} (v + s)^{-1}\,ds`, the Boolean Fisher
information `\Psi(\mu) = \Psi^{(2)}(\mu^{(2)})`, and the relative Boolean entropy and Fisher
information with respect to the symmetric Rademacher distribution.

## Main declarations

* `PaperLib.ProbabilityTheory.HasFiniteBooleanEntropy`,
  `PaperLib.ProbabilityTheory.booleanEntropy`, `PaperLib.ProbabilityTheory.erealExp`:
  logarithmic integrability, Boolean entropy `\Gamma(\mu) \in [-\infty, \infty)`, and
  extended-real exponential `\exp(\Gamma(\mu))`.
* `PaperLib.ProbabilityTheory.hasFiniteIntegral_max_log_abs_of_integrable_sq`,
  `PaperLib.ProbabilityTheory.hasFiniteBooleanEntropy_of_booleanEntropy_ne_bot`: positive-part
  moment domination and finiteness extraction from `\Gamma(\mu) \ne -\infty`.
* `PaperLib.ProbabilityTheory.booleanEntropy_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.booleanEntropy_dirac`,
  `PaperLib.ProbabilityTheory.hasFiniteBooleanEntropy_map_mul`,
  `PaperLib.ProbabilityTheory.booleanEntropy_map_mul`: exact evaluations and dilation scaling.
* `PaperLib.ProbabilityTheory.fisherKernel2`,
  `PaperLib.ProbabilityTheory.fisherKernel2_eq_lintegral`,
  `PaperLib.ProbabilityTheory.booleanFisherInfoSq`,
  `PaperLib.ProbabilityTheory.booleanFisherInfo`:
  the Boolean Fisher kernel on `[0, \infty)^2`, its Stieltjes integral identity, and
  `\Psi^{(2)}` / `\Psi`.
* `PaperLib.ProbabilityTheory.booleanFisherInfoSq_dirac`,
  `PaperLib.ProbabilityTheory.booleanFisherInfo_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.booleanFisherInfo_map_mul`: Dirac evaluation, Rademacher
  normalization `\Psi(\mathbf{b}) = 1`, and homogeneous scaling `\Psi(D_c\mu) = c^{-2}\Psi(\mu)`.
* `PaperLib.ProbabilityTheory.relBooleanEntropy`,
  `PaperLib.ProbabilityTheory.relBooleanFisherInfo`:
  relative Boolean entropy and relative Boolean Fisher information with respect to Rademacher.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Boolean entropy and extended-real exponential -/

private lemma measurable_log_abs : Measurable (fun x : ℝ ↦ Real.log |x|) :=
  Real.measurable_log.comp measurable_norm

/-- A Borel measure `μ` on `ℝ` has **finite Boolean entropy** when `x ↦ Real.log |x|` is
`μ`-integrable. -/
def HasFiniteBooleanEntropy (μ : Measure ℝ) : Prop := Integrable (fun x : ℝ ↦ Real.log |x|) μ

/-- The **Boolean entropy** `\Gamma(\mu) = \int \log |x|\,d\mu(x) \in [-\infty, \infty)` of a
Borel measure `μ` on `ℝ`, equal to `⊥` when `x ↦ Real.log |x|` is not `μ`-integrable. -/
def booleanEntropy (μ : Measure ℝ) : EReal :=
  @dite _ (Integrable (fun x : ℝ ↦ Real.log |x|) μ) (Classical.propDecidable _)
    (fun _ ↦ ((∫ x : ℝ, Real.log |x| ∂μ : ℝ) : EReal))
    (fun _ ↦ ⊥)

theorem booleanEntropy_def (μ : Measure ℝ) :
    booleanEntropy μ =
      @dite _ (Integrable (fun x : ℝ ↦ Real.log |x|) μ) (Classical.propDecidable _)
        (fun _ ↦ ((∫ x : ℝ, Real.log |x| ∂μ : ℝ) : EReal))
        (fun _ ↦ ⊥) := by rw [booleanEntropy]

/-- When `μ` has finite Boolean entropy, `booleanEntropy μ` is the real integral
`∫ x, Real.log |x| ∂μ` coerced to `EReal`. -/
theorem booleanEntropy_eq_coe {μ : Measure ℝ} (h : HasFiniteBooleanEntropy μ) :
    booleanEntropy μ = ((∫ x : ℝ, Real.log |x| ∂μ : ℝ) : EReal) := by
  rw [HasFiniteBooleanEntropy] at h; rw [booleanEntropy_def, dite_eq_left h]

/-- When `μ` does not have finite Boolean entropy, `booleanEntropy μ = ⊥`. -/
theorem booleanEntropy_eq_bot {μ : Measure ℝ} (h : ¬HasFiniteBooleanEntropy μ) :
    booleanEntropy μ = ⊥ := by
  rw [HasFiniteBooleanEntropy] at h; rw [booleanEntropy_def, dite_eq_right h]

/-- Boolean entropy never takes the value `⊤`. -/
@[simp]
theorem booleanEntropy_lt_top (μ : Measure ℝ) : booleanEntropy μ < ⊤ := by
  rw [booleanEntropy_def]
  split_ifs <;> simp

private lemma max_log_abs_zero_le_sq (x : ℝ) : max (Real.log |x|) 0 ≤ x ^ 2 := by
  refine max_le ?_ (sq_nonneg x)
  by_cases hx0 : x = 0
  · simp [hx0]
  calc Real.log |x| ≤ |x| - 1 := Real.log_le_sub_one_of_pos (abs_pos.2 hx0)
    _ ≤ x ^ 2 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (|x| - 1)]

/-- If `μ` is a finite Borel measure on `ℝ` with finite second moment, then the positive part
`x ↦ max (Real.log |x|) 0` has finite `μ`-integral (dominated by `x ↦ x ^ 2`). -/
theorem hasFiniteIntegral_max_log_abs_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    HasFiniteIntegral (fun x : ℝ ↦ max (Real.log |x|) 0) μ := by
  have _ := ‹IsFiniteMeasure μ›
  have hint : Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) μ := by
    refine h2.mono' (measurable_log_abs.sup measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_log_abs_zero_le_sq x
  exact hint.hasFiniteIntegral

/-- If `booleanEntropy μ ≠ ⊥`, then `μ` has finite Boolean entropy. -/
theorem hasFiniteBooleanEntropy_of_booleanEntropy_ne_bot {μ : Measure ℝ}
    (h : booleanEntropy μ ≠ ⊥) : HasFiniteBooleanEntropy μ := by
  by_contra hn
  exact h (booleanEntropy_eq_bot hn)

/-- The **extended-real exponential** `erealExp : EReal → ℝ`, sending `⊥` and `⊤` to `0` and
`(r : ℝ)` to `Real.exp r`. -/
def erealExp (x : EReal) : ℝ :=
  match x with
  | ⊥ => 0
  | (r : ℝ) => Real.exp r
  | ⊤ => 0

/-- `erealExp ⊥ = 0`. -/
@[simp]
theorem erealExp_bot : erealExp ⊥ = 0 := by rw [erealExp.eq_def]; rfl

/-- `erealExp (r : EReal) = Real.exp r`. -/
@[simp]
theorem erealExp_coe (r : ℝ) : erealExp (r : EReal) = Real.exp r := by rw [erealExp.eq_def]; rfl

/-- `erealExp` is everywhere nonnegative. -/
@[simp]
theorem erealExp_nonneg (x : EReal) : 0 ≤ erealExp x := by
  cases x using EReal.rec
  · simp
  · simp [Real.exp_nonneg]
  · rw [erealExp.eq_def]; exact le_rfl

/-- `erealExp` is monotone on `[-∞, +∞)` (i.e. whenever the upper argument satisfies `y < ⊤`). -/
theorem erealExp_monotone {x y : EReal} (hy : y < ⊤) (hxy : x ≤ y) :
    erealExp x ≤ erealExp y := by
  cases x using EReal.rec with
  | bot => simp
  | coe a =>
      cases y using EReal.rec with
      | bot => simp at hxy
      | coe b =>
          simp only [erealExp_coe, Real.exp_le_exp]
          exact EReal.coe_le_coe_iff.1 hxy
      | top => simp at hy
  | top => exact False.elim (not_lt_of_ge hxy hy)

/-- The Boolean entropy of the symmetric Rademacher distribution is `0`. -/
@[simp]
theorem booleanEntropy_rademacherMeasure :
    booleanEntropy TauCeti.Probability.rademacherMeasure = 0 := by
  have hint : HasFiniteBooleanEntropy TauCeti.Probability.rademacherMeasure :=
    TauCeti.Probability.integrable_rademacherMeasure _
  rw [booleanEntropy_eq_coe hint, TauCeti.Probability.integral_rademacherMeasure]
  norm_num

/-- For `a ≠ 0`, the Boolean entropy of `Measure.dirac a` is `(Real.log |a| : EReal)`. -/
theorem booleanEntropy_dirac {a : ℝ} (_ha : a ≠ 0) :
    booleanEntropy (Measure.dirac a) = (Real.log |a| : EReal) := by
  have hint : HasFiniteBooleanEntropy (Measure.dirac a) := integrable_dirac (by simp)
  rw [booleanEntropy_eq_coe hint, integral_dirac]

/-- Nonzero dilation preserves `HasFiniteBooleanEntropy` for probability measures. -/
theorem hasFiniteBooleanEntropy_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c : ℝ} (hc : c ≠ 0) :
    HasFiniteBooleanEntropy (μ.map (fun x : ℝ ↦ c * x)) ↔ HasFiniteBooleanEntropy μ := by
  rw [HasFiniteBooleanEntropy, HasFiniteBooleanEntropy,
    integrable_map_measure measurable_log_abs.aestronglyMeasurable (by fun_prop)]
  have hdiff : Integrable (fun x : ℝ ↦ Real.log |c * x| - (Real.log |c| + Real.log |x|)) μ := by
    have hm : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.log |c * x| - (Real.log |c| + Real.log |x|)) μ :=
      ((measurable_log_abs.comp (measurable_const_mul c)).sub
        (measurable_const.add measurable_log_abs)).aestronglyMeasurable
    refine Integrable.of_bound hm (|Real.log (|c|)|) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · simp [hx]
    · rw [abs_mul, Real.log_mul (abs_ne_zero.2 hc) (abs_ne_zero.2 hx)]
      simp [abs_nonneg]
  change Integrable (fun x : ℝ ↦ Real.log |c * x|) μ ↔ Integrable (fun x : ℝ ↦ Real.log |x|) μ
  constructor
  · intro h1
    have h2 : Integrable (fun x : ℝ ↦ Real.log |c| + Real.log |x|) μ :=
      (h1.sub hdiff).congr (ae_of_all _ fun x ↦ by dsimp; ring)
    exact (h2.sub (integrable_const (Real.log |c|))).congr (ae_of_all _ fun x ↦ by dsimp; ring)
  · intro h1
    have h2 : Integrable (fun x : ℝ ↦ Real.log |c| + Real.log |x|) μ :=
      (integrable_const (Real.log |c|)).add h1
    exact (hdiff.add h2).congr (ae_of_all _ fun x ↦ by dsimp; ring)

/-- Dilation scaling of Boolean entropy for a probability measure without an atom at `0`:
`\Gamma(D_c\mu) = \Gamma(\mu) + \log |c|` for `c ≠ 0`. -/
theorem booleanEntropy_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) {c : ℝ} (hc : c ≠ 0) :
    booleanEntropy (μ.map (fun x : ℝ ↦ c * x)) = booleanEntropy μ + (Real.log |c| : EReal) := by
  by_cases hf : HasFiniteBooleanEntropy μ
  · have hfm : HasFiniteBooleanEntropy (μ.map (fun x : ℝ ↦ c * x)) :=
      (hasFiniteBooleanEntropy_map_mul μ hc).2 hf
    have hae0 : ∀ᵐ x ∂μ, x ≠ 0 := by rw [ae_iff]; simpa using h0
    have hae : ∀ᵐ x ∂μ, Real.log |c * x| = Real.log |c| + Real.log |x| := by
      filter_upwards [hae0] with x hx
      rw [abs_mul, Real.log_mul (abs_ne_zero.2 hc) (abs_ne_zero.2 hx)]
    rw [booleanEntropy_eq_coe hfm, booleanEntropy_eq_coe hf,
      integral_map (by fun_prop) measurable_log_abs.aestronglyMeasurable,
      integral_congr_ae hae, integral_add (integrable_const _) hf, integral_const,
      probReal_univ, one_smul, EReal.coe_add, add_comm]
  · have hfm : ¬HasFiniteBooleanEntropy (μ.map (fun x : ℝ ↦ c * x)) :=
      fun h ↦ hf ((hasFiniteBooleanEntropy_map_mul μ hc).1 h)
    rw [booleanEntropy_eq_bot hfm, booleanEntropy_eq_bot hf, EReal.bot_add]

/-! ### 2. Boolean Fisher information -/

/-- The **squared-variable Boolean Fisher kernel**
`K^{(2)}(u, v) = (\log u - \log v) / (u - v)` for `u \ne v` in `(0, \infty)`, `u^{-1}` for
`u = v > 0`, and `\top` outside `(0, \infty)^2`. -/
def fisherKernel2 (u v : ℝ) : ℝ≥0∞ :=
  if 0 < u ∧ 0 < v then
    if u = v then ENNReal.ofReal u⁻¹
    else ENNReal.ofReal ((Real.log u - Real.log v) / (u - v))
  else ⊤

theorem fisherKernel2_def (u v : ℝ) :
    fisherKernel2 u v =
      if 0 < u ∧ 0 < v then
        if u = v then ENNReal.ofReal u⁻¹
        else ENNReal.ofReal ((Real.log u - Real.log v) / (u - v))
      else ⊤ := by rw [fisherKernel2]

/-- Symmetry of `fisherKernel2`. -/
theorem fisherKernel2_symm (u v : ℝ) : fisherKernel2 u v = fisherKernel2 v u := by
  rw [fisherKernel2_def, fisherKernel2_def]
  by_cases huv_pos : 0 < u ∧ 0 < v
  · have hvu_pos : 0 < v ∧ 0 < u := ⟨huv_pos.2, huv_pos.1⟩
    rw [ite_eq_left huv_pos, ite_eq_left hvu_pos]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
      congr 1; rw [← neg_sub (Real.log v) (Real.log u), ← neg_sub v u, neg_div_neg_eq]
  · have hvu_pos : ¬(0 < v ∧ 0 < u) := fun h ↦ huv_pos ⟨h.2, h.1⟩
    rw [ite_eq_right huv_pos, ite_eq_right hvu_pos]

/-- Diagonal evaluation `fisherKernel2 u u = ENNReal.ofReal u⁻¹` for `0 < u`. -/
@[simp]
theorem fisherKernel2_self {u : ℝ} (hu : 0 < u) :
    fisherKernel2 u u = ENNReal.ofReal u⁻¹ := by
  simp [fisherKernel2_def, hu]

/-- Off-diagonal evaluation of `fisherKernel2` on `(0, ∞)^2`. -/
theorem fisherKernel2_ne {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    fisherKernel2 u v = ENNReal.ofReal ((Real.log u - Real.log v) / (u - v)) := by
  simp [fisherKernel2_def, hu, hv, huv]

private lemma measurable_fisherKernel2 : Measurable (fun p : ℝ × ℝ ↦ fisherKernel2 p.1 p.2) := by
  unfold fisherKernel2
  exact Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      (by fun_prop) (by fun_prop))
    measurable_const

private lemma fisherKernel2_mul {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    fisherKernel2 (a * u) (a * v) = ENNReal.ofReal a⁻¹ * fisherKernel2 u v := by
  by_cases huv_pos : 0 < u ∧ 0 < v
  · obtain ⟨hu, hv⟩ := huv_pos
    by_cases huv : u = v
    · subst huv
      rw [fisherKernel2_self (mul_pos ha hu), fisherKernel2_self hu, mul_inv,
        ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
    · rw [fisherKernel2_ne (mul_pos ha hu) (mul_pos ha hv) ((mul_right_injective₀ ha.ne').ne huv),
        fisherKernel2_ne hu hv huv, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
      congr 1; rw [Real.log_mul ha.ne' hu.ne', Real.log_mul ha.ne' hv.ne']
      field_simp [ha.ne', sub_ne_zero.2 huv]; ring
  · have hauv_pos : ¬(0 < a * u ∧ 0 < a * v) := fun h ↦
      huv_pos ⟨(mul_pos_iff_of_pos_left ha).1 h.1, (mul_pos_iff_of_pos_left ha).1 h.2⟩
    rw [fisherKernel2_def, ite_eq_right hauv_pos, fisherKernel2_def, ite_eq_right huv_pos,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 ha)).ne']

private lemma lintegral_Ioi_inv_self_mul_inv_add_eq_top {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s⁻¹ * (v + s)⁻¹) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  set c : ℝ := (1 / 2 : ℝ) * (v + 1)⁻¹
  have hc : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) / c)
  have hNc : (r : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc).1 hN
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)
  have hI_meas : ∀ k, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
  have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    refine Set.disjoint_left.2 fun s hs1 hs2 ↦ ?_
    have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith [hs1.1, hs2.2]
  have hstep : ∀ k, ENNReal.ofReal c ≤ ∫⁻ s in I k, ENNReal.ofReal (s⁻¹ * (v + s)⁻¹) := by
    intro k
    have hpk : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hcalc : (((1 / 2 : ℝ) ^ k)⁻¹ * (v + 1)⁻¹) *
        ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1)) = c := by
      rw [pow_succ]; have hne : (1 / 2 : ℝ) ^ k ≠ 0 := hpk.ne'; dsimp [c]; field_simp [hne]; ring
    calc ENNReal.ofReal c
        = ∫⁻ _ in I k, ENNReal.ofReal (((1 / 2 : ℝ) ^ k)⁻¹ * (v + 1)⁻¹) := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity), hcalc]
      _ ≤ ∫⁻ s in I k, ENNReal.ofReal (s⁻¹ * (v + s)⁻¹) := by
            refine setLIntegral_mono' (hI_meas k) fun s hs ↦ ?_
            have hs_pos : 0 < s := lt_trans (by positivity) hs.1
            have hs_le_one : s ≤ 1 := hs.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
            exact ENNReal.ofReal_le_ofReal (mul_le_mul (inv_anti₀ hs_pos hs.2)
              (inv_anti₀ (by linarith) (by linarith)) (inv_nonneg.2 (by linarith)) (by positivity))
  calc (r : ℝ≥0∞)
      = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((N : ℝ) * c) := ENNReal.ofReal_le_ofReal hNc.le
    _ = ∑ _ ∈ Finset.range N, ENNReal.ofReal c := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ s in I k, ENNReal.ofReal (s⁻¹ * (v + s)⁻¹) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ∫⁻ s in ⋃ k ∈ Finset.range N, I k, ENNReal.ofReal (s⁻¹ * (v + s)⁻¹) := by
          rw [← lintegral_biUnion_finset (hI_disj.set_pairwise _) (fun k _ ↦ hI_meas k)]
    _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s⁻¹ * (v + s)⁻¹) :=
          lintegral_mono_set (Set.iUnion₂_subset fun _ _ _ hs ↦ lt_trans (by positivity) hs.1)

private lemma lintegral_Ioi_of_hasDerivAt_tendsto_zero {g g' : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' s) s)
    (hg'nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g' s) (hlim : Tendsto g atTop (𝓝 0)) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (g' s) = ENNReal.ofReal (-g 0) := by
  have hint_eq : ∫ s in Set.Ioi (0 : ℝ), g' s = -g 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'nn hlim, zero_sub]
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hderiv hg'nn hlim)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hg'nn s hs)]

private lemma fisherKernel2_eq_lintegral_of_pos_of_ne {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) :
    fisherKernel2 u v = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((u + s)⁻¹ * (v + s)⁻¹) := by
  rw [fisherKernel2_ne hu hv huv]
  let g : ℝ → ℝ := fun s ↦ (Real.log (v + s) - Real.log (u + s)) / (u - v)
  let g' : ℝ → ℝ := fun s ↦ (u + s)⁻¹ * (v + s)⁻¹
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' s) s := fun s hs ↦ by
    have hus : 0 < u + s := by linarith [show 0 ≤ s from hs]
    have hvs : 0 < v + s := by linarith [show 0 ≤ s from hs]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (v + t)) (v + s)⁻¹ s := by
      simpa using (((hasDerivAt_id s).const_add v).log hvs.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (u + t)) (u + s)⁻¹ s := by
      simpa using (((hasDerivAt_id s).const_add u).log hus.ne')
    convert (h1.sub h2).div_const (u - v) using 1
    dsimp [g']; field_simp [hus.ne', hvs.ne', sub_ne_zero.2 huv]; ring
  have hg'nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g' s := fun s hs ↦ by
    dsimp [g']; have : 0 < s := hs; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hq : Tendsto (fun s : ℝ ↦ 1 + (v - u) / (u + s)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop u tendsto_id))
    have hdiv : Tendsto (fun s : ℝ ↦ Real.log (1 + (v - u) / (u + s)) / (u - v))
        atTop (𝓝 0) := by
      simpa using (((Real.continuousAt_log one_ne_zero).tendsto.comp hq).div_const (u - v))
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hus : 0 < u + s := by linarith
    have hvs : 0 < v + s := by linarith
    have hrat : (v + s) / (u + s) = 1 + (v - u) / (u + s) := by field_simp [hus.ne']; ring
    dsimp [g]; rw [← Real.log_div hvs.ne' hus.ne', hrat]
  rw [lintegral_Ioi_of_hasDerivAt_tendsto_zero hderiv hg'nn hlim]
  dsimp [g]; rw [add_zero, add_zero, ← neg_div, neg_sub]

private lemma fisherKernel2_eq_lintegral_of_pos_self {u : ℝ} (hu : 0 < u) :
    fisherKernel2 u u = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((u + s)⁻¹ * (u + s)⁻¹) := by
  rw [fisherKernel2_self hu]
  let g : ℝ → ℝ := fun s ↦ -(u + s)⁻¹
  let g' : ℝ → ℝ := fun s ↦ (u + s)⁻¹ * (u + s)⁻¹
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' s) s := fun s hs ↦ by
    have hus : 0 < u + s := by linarith [show 0 ≤ s from hs]
    refine (((hasDerivAt_id s).const_add u).inv hus.ne').neg.congr_deriv ?_
    dsimp [g']; rw [neg_div, neg_neg, one_div, sq, mul_inv]
  have hg'nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ g' s := fun s hs ↦ by
    dsimp [g']; have : 0 < s := hs; positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop u tendsto_id)).neg
  rw [lintegral_Ioi_of_hasDerivAt_tendsto_zero hderiv hg'nn hlim]
  dsimp [g]; rw [add_zero, neg_neg]

/-- **Stieltjes integral representation of `fisherKernel2`:**
for all `0 ≤ u` and `0 ≤ v`,
`K^{(2)}(u, v) = \int_0^\infty (u + s)^{-1}(v + s)^{-1}\,ds` in `ℝ≥0∞`. -/
theorem fisherKernel2_eq_lintegral {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    fisherKernel2 u v = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((u + s)⁻¹ * (v + s)⁻¹) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [fisherKernel2_def, ite_eq_right (by simp)]
    simpa only [zero_add] using (lintegral_Ioi_inv_self_mul_inv_add_eq_top hv).symm
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · rw [fisherKernel2_def, ite_eq_right (by simp)]
      have hcomm : (fun s : ℝ ↦ ENNReal.ofReal ((u + s)⁻¹ * (0 + s)⁻¹)) =
          fun s : ℝ ↦ ENNReal.ofReal (s⁻¹ * (u + s)⁻¹) := by ext s; rw [zero_add, mul_comm]
      rw [hcomm]
      exact (lintegral_Ioi_inv_self_mul_inv_add_eq_top hu_pos.le).symm
    · by_cases huv : u = v
      · subst huv; exact fisherKernel2_eq_lintegral_of_pos_self hu_pos
      · exact fisherKernel2_eq_lintegral_of_pos_of_ne hu_pos hv_pos huv

/-- The **squared-variable Boolean Fisher information**
`\Psi^{(2)}(\rho) = \iint K^{(2)}(u, v)\,\rho(du)\,\rho(dv) \in [0, \infty]` of a Borel measure `ρ`
on `ℝ`. -/
def booleanFisherInfoSq (ρ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, fisherKernel2 p.1 p.2 ∂(ρ.prod ρ)

theorem booleanFisherInfoSq_def (ρ : Measure ℝ) :
    booleanFisherInfoSq ρ = ∫⁻ p : ℝ × ℝ, fisherKernel2 p.1 p.2 ∂(ρ.prod ρ) := by
  rw [booleanFisherInfoSq]

/-- The **Boolean Fisher information** `\Psi(\mu) = \Psi^{(2)}(\mu^{(2)}) \in [0, \infty]` of a
Borel measure `μ` on `ℝ`. -/
def booleanFisherInfo (μ : Measure ℝ) : ℝ≥0∞ :=
  booleanFisherInfoSq (sqMap μ)

theorem booleanFisherInfo_def (μ : Measure ℝ) :
    booleanFisherInfo μ = booleanFisherInfoSq (sqMap μ) := by rw [booleanFisherInfo]

/-- For `0 < a`, `\Psi^{(2)}(\delta_a) = a^{-1}`. -/
@[simp]
theorem booleanFisherInfoSq_dirac {a : ℝ} (ha : 0 < a) :
    booleanFisherInfoSq (Measure.dirac a) = ENNReal.ofReal a⁻¹ := by
  rw [booleanFisherInfoSq_def, Measure.dirac_prod_dirac,
    lintegral_dirac' _ measurable_fisherKernel2, fisherKernel2_self ha]

/-- The Boolean Fisher information of the symmetric Rademacher distribution is `1`. -/
@[simp]
theorem booleanFisherInfo_rademacherMeasure :
    booleanFisherInfo TauCeti.Probability.rademacherMeasure = 1 := by
  rw [booleanFisherInfo_def, sqMap_rademacherMeasure, booleanFisherInfoSq_dirac zero_lt_one]
  simp

private lemma booleanFisherInfoSq_map_mul (ρ : Measure ℝ) {a : ℝ} (ha : 0 < a) :
    booleanFisherInfoSq (ρ.map (fun x : ℝ ↦ a * x)) =
      ENNReal.ofReal a⁻¹ * booleanFisherInfoSq ρ := by
  by_cases hS : SFinite ρ
  · have : SFinite ρ := hS
    rw [booleanFisherInfoSq_def, booleanFisherInfoSq_def,
      Measure.map_prod_map ρ ρ (by fun_prop) (by fun_prop),
      lintegral_map measurable_fisherKernel2 (by fun_prop),
      ← lintegral_const_mul _ measurable_fisherKernel2]
    exact lintegral_congr fun p ↦ fisherKernel2_mul ha p.1 p.2
  · have hSm : ¬SFinite (ρ.map (fun x : ℝ ↦ a * x)) := fun hm ↦ hS <| by
      have heq : ρ = (ρ.map (fun x : ℝ ↦ a * x)).map (fun x : ℝ ↦ a⁻¹ * x) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        have : ((fun x : ℝ ↦ a⁻¹ * x) ∘ fun x : ℝ ↦ a * x) = id := by ext x; simp [ha.ne']
        rw [this, Measure.map_id]
      rw [heq]; exact inferInstance
    rw [booleanFisherInfoSq_def, booleanFisherInfoSq_def,
      Measure.prod_eq_zero_of_not_sfinite hSm, Measure.prod_eq_zero_of_not_sfinite hS]
    simp

/-- Homogeneous dilation scaling of Boolean Fisher information:
`\Psi(D_c \mu) = c^{-2} \Psi(\mu)` for `c ≠ 0`. -/
theorem booleanFisherInfo_map_mul (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) :
    booleanFisherInfo (μ.map (fun x : ℝ ↦ c * x)) =
      ENNReal.ofReal (c ^ 2)⁻¹ * booleanFisherInfo μ := by
  rw [booleanFisherInfo_def, sqMap_map_mul,
    booleanFisherInfoSq_map_mul (sqMap μ) (sq_pos_of_ne_zero hc), booleanFisherInfo_def]

/-! ### 3. Relative Boolean entropy and relative Boolean Fisher information -/

/-- The **relative Boolean entropy** with respect to the symmetric Rademacher distribution:
`-\Gamma(\mu) + \frac{1}{2}(\int x^2\,d\mu(x) - 1) \in (-\infty, \infty]`. -/
def relBooleanEntropy (μ : Measure ℝ) : EReal :=
  -booleanEntropy μ + (((1 / 2 : ℝ) * ((∫ x : ℝ, x ^ 2 ∂μ) - 1) : ℝ) : EReal)

theorem relBooleanEntropy_def (μ : Measure ℝ) :
    relBooleanEntropy μ =
      -booleanEntropy μ + (((1 / 2 : ℝ) * ((∫ x : ℝ, x ^ 2 ∂μ) - 1) : ℝ) : EReal) := by
  rw [relBooleanEntropy]

/-- When `μ` has unit second moment, `relBooleanEntropy μ = -booleanEntropy μ`. -/
theorem relBooleanEntropy_eq_neg {μ : Measure ℝ} (hm2 : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    relBooleanEntropy μ = -booleanEntropy μ := by
  rw [relBooleanEntropy_def, hm2]; norm_num

/-- The relative Boolean entropy of the Rademacher distribution with respect to itself is `0`. -/
@[simp]
theorem relBooleanEntropy_rademacherMeasure :
    relBooleanEntropy TauCeti.Probability.rademacherMeasure = 0 := by
  rw [relBooleanEntropy_eq_neg
    (by simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]),
    booleanEntropy_rademacherMeasure, neg_zero]

/-- The **relative Boolean Fisher information** with respect to the symmetric Rademacher
distribution: `\Psi(\mu) + \int x^2\,d\mu(x) - 2 \in [0, \infty]`. -/
def relBooleanFisherInfo (μ : Measure ℝ) : ℝ≥0∞ :=
  booleanFisherInfo μ + ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂μ) - 2

theorem relBooleanFisherInfo_def (μ : Measure ℝ) :
    relBooleanFisherInfo μ =
      booleanFisherInfo μ + ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂μ) - 2 := by
  rw [relBooleanFisherInfo]

/-- When `μ` has unit second moment, `relBooleanFisherInfo μ = booleanFisherInfo μ - 1`. -/
theorem relBooleanFisherInfo_eq_sub_one {μ : Measure ℝ} (hm2 : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    relBooleanFisherInfo μ = booleanFisherInfo μ - 1 := by
  rw [relBooleanFisherInfo_def, hm2, ENNReal.ofReal_one,
    show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ← tsub_tsub,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

/-- The relative Boolean Fisher information of the Rademacher distribution with respect to
itself is `0`. -/
@[simp]
theorem relBooleanFisherInfo_rademacherMeasure :
    relBooleanFisherInfo TauCeti.Probability.rademacherMeasure = 0 := by
  rw [relBooleanFisherInfo_eq_sub_one
    (by simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]),
    booleanFisherInfo_rademacherMeasure]; simp

end PaperLib.ProbabilityTheory
