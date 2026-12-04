module

public import PaperLib.MeasureTheory.Function.VariableExponent.LebesgueSpace
public import PaperLib.MeasureTheory.Function.VariableExponent.LogHolder
public import PaperLib.MeasureTheory.Function.VariableExponent.PLogExtension
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Maximal Operator on Variable Exponent Lebesgue Spaces

This module establishes the boundedness theory of the centred Hardy–Littlewood maximal operator
`TauCeti.maximalFunction` on constant-exponent `L^p` (`1 < p ≤ ∞`) and variable-exponent
Lebesgue spaces `L^{p(·)}` when `p` belongs to the globally $\log$-Hölder class
$\mathcal{P}^{\log}$ with essential infimum `p⁻ > 1`.

Specifically, it proves:
1. **Constant-exponent `L^p` maximal bounds (`1 < p ≤ ∞`)**: uniform seminorm and `MemLp`
   estimates combining the `1 < p < ∞` Marcinkiewicz bound with the `p = ∞` endpoint.
2. **Diening's variable-exponent maximal theorem**: for `p ∈ \mathcal{P}^{\log}(E)` bounded above
   with `p⁻ > 1`, the Hardy–Littlewood maximal operator maps `L^{p(·)}(E)` boundedly into itself
   under standard Lean axioms, together with the subdomain extension corollary on measurable sets
   `Ω ⊆ E` via `MeasureTheory.exists_memPLogOnWith_univ_extension`.
3. **Concrete non-vacuity witness**: explicit verification on `ℝ` for
   `p(x) = 2 + (1 + ‖x‖ ^ 2)⁻¹` and `f = \mathbf{1}_{[0, 1]}`.

## Main declarations

* `MeasureTheory.exists_eLpNorm_maximalFunction_le`,
  `MeasureTheory.MemLp.maximalFunction_toReal`,
  `MeasureTheory.exists_memLp_and_eLpNorm_maximalFunction_le`: constant-exponent `L^p`
  boundedness for `1 < p ≤ ∞`.
* `MeasureTheory.exists_varExpModular_maximalFunction_le_of_le_one`,
  `MeasureTheory.ae_maximalFunction_lt_top_of_memPLogOnWith`,
  `MeasureTheory.exists_eVarExpNorm_maximalFunction_le_of_memPLogOnWith`,
  `MeasureTheory.ae_maximalFunction_lt_top_of_memPLog`,
  `MeasureTheory.exists_varExpNorm_maximalFunction_le_of_memPLog`,
  `MeasureTheory.memVarExpLp_maximalFunction_of_memPLog`: Diening's modular and Luxemburg-norm
  maximal inequalities on `E`.
* `MeasureTheory.exists_eVarExpNorm_maximalFunction_indicator_le_of_memPLogOn`,
  `MeasureTheory.exists_varExpNorm_maximalFunction_indicator_le_of_memPLogOn`: subdomain
  maximal inequalities via zero-extension `Ω.indicator f` and $\mathcal{P}^{\log}$ extension.
* `MeasureTheory.memVarExpLp_maximalFunction_two_add_inv_one_add_sq_real`: concrete witness on
  `ℝ`.

## References

* L. Diening, *Maximal function on generalized Lebesgue spaces $L^{p(\cdot)}$*, Math. Inequal.
  Appl. **7** (2004), 245–253
* D. Cruz-Uribe, A. Fiorenza, C. J. Neugebauer, *The maximal function on variable $L^p$ spaces*,
  Ann. Acad. Sci. Fenn. Math. **28** (2003), 223–238.
* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, Section 4.1 & Section 4.3.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  University Press, 1970, Chapter I.
-/

public noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Constant-Exponent Hardy–Littlewood Maximal Inequality (`1 < p ≤ ∞`) -/

section ConstantExponent

/-- Unified constant-exponent Hardy–Littlewood maximal inequality on `1 < p ≤ ∞`: there exists a
constant `C > 0`, depending only on `dim E` and `p`, such that
`eLpNorm (maximalFunction μ f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ` for every `μ`-almost
everywhere strongly measurable `f : E → F`. -/
theorem exists_eLpNorm_maximalFunction_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [TopologicalSpace F] [ContinuousENorm F] (f : E → F),
      AEStronglyMeasurable f μ →
      eLpNorm (TauCeti.maximalFunction μ f) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine ⟨1, zero_lt_one, fun f hf ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul,
      eLpNorm_exponent_top (TauCeti.measurable_maximalFunction μ f).aestronglyMeasurable,
      eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using TauCeti.maximalFunction_le_eLpNormEssSup μ f x)
  · have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
    have hsub : 0 < p.toReal - 1 := sub_pos.2 hpr
    let C : ℝ := ((2 * p.toReal * 2 ^ (p.toReal - 1) / (p.toReal - 1)) *
      (4 : ℝ) ^ finrank ℝ E) ^ (1 / p.toReal)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun f hf ↦
      (TauCeti.eLpNorm_maximalFunction_le μ hf.eNorm hp hp_top).trans_eq ?_⟩
    dsimp only [C]
    rw [TauCeti.maximalFunctionConst_def, ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]

private lemma memLp_maximalFunction
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [TopologicalSpace F] [ContinuousENorm F] {f : E → F} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 < p) :
    MemLp (TauCeti.maximalFunction μ f) p μ :=
  TauCeti.eLpNorm_maximalFunction_lt_top μ hf.aestronglyMeasurable.eNorm
    hf.eLpNorm_lt_top.ne hp

/-- If `f` belongs to `L^p(μ)` with `1 < p ≤ ∞`, the real-valued maximal function
`x ↦ (maximalFunction μ f x).toReal` belongs to `L^p(μ)`. -/
theorem MemLp.maximalFunction_toReal
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [TopologicalSpace F] [ContinuousENorm F] {f : E → F} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 < p) :
    MemLp (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) p μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ :=
    (TauCeti.measurable_maximalFunction μ f).ennreal_toReal.aestronglyMeasurable
  refine lt_of_le_of_lt (eLpNorm_mono_eNorm hmeas fun x ↦ ?_)
    (memLp_maximalFunction hf hp).eLpNorm_lt_top
  simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self,
    ENNReal.ofReal_toReal_le]

/-- Real-valued `L^p` boundedness of the Hardy–Littlewood maximal operator for `1 < p ≤ ∞`:
there exists `C > 0` depending only on `dim E` and `p` such that for every `f` in `L^p(μ)`,
`x ↦ (maximalFunction μ f x).toReal` belongs to `L^p(μ)` and satisfies the `eLpNorm` bound. -/
theorem exists_memLp_and_eLpNorm_maximalFunction_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [TopologicalSpace F] [ContinuousENorm F] (f : E → F),
      MemLp f p μ →
      MemLp (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) p μ ∧
        eLpNorm (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) p μ ≤
          ENNReal.ofReal C * eLpNorm f p μ := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_maximalFunction_le μ hp
  refine ⟨C, hC, fun f hf ↦ ⟨hf.maximalFunction_toReal hp, ?_⟩⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ :=
    (TauCeti.measurable_maximalFunction μ f).ennreal_toReal.aestronglyMeasurable
  refine (eLpNorm_mono_eNorm hmeas fun x ↦ ?_).trans (hbound f hf.aestronglyMeasurable)
  simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self,
    ENNReal.ofReal_toReal_le]

end ConstantExponent

/-! ### Diening's Variable Exponent Maximal Theorem -/

section DieningMaximal

private lemma log_exp_one_add_pos {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.log (Real.exp 1 + t) := by
  have h1 : 1 ≤ Real.log (Real.exp 1 + t) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_pos (1 : ℝ)])
  exact zero_lt_one.trans_le h1

private lemma ennreal_add_rpow_le {a b : ℝ≥0∞} {r pPlus : ℝ} (hr : 0 ≤ r) (hrP : r ≤ pPlus) :
    (a + b) ^ r ≤ ENNReal.ofReal (2 ^ pPlus) * (a ^ r + b ^ r) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left a b) (le_max_right a b)
  have h2 : (2 : ℝ≥0∞) ^ r ≤ ENNReal.ofReal (2 ^ pPlus) := by
    have h2ge1 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    calc (2 : ℝ≥0∞) ^ r ≤ (2 : ℝ≥0∞) ^ pPlus := ENNReal.rpow_le_rpow_of_exponent_le h2ge1 hrP
      _ = ENNReal.ofReal (2 ^ pPlus) := by
        rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos two_pos]
  have hmax : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_left le_rfl
    · rw [max_eq_left hba]; exact le_add_right le_rfl
  calc (a + b) ^ r ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow h1 hr
    _ = (2 : ℝ≥0∞) ^ r * (max a b) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr
    _ ≤ ENNReal.ofReal (2 ^ pPlus) * (a ^ r + b ^ r) := mul_le_mul' h2 hmax

/-- Symmetric $\log$-Hölder decay comparison for values `s ≤ 1`: if `|q₁ - q₂| ≤ D / log(e + R)`
with `0 < q₁`, `0 ≤ q₂`, `0 ≤ D`, `0 ≤ R`, and `0 < A`, then
`s ^ q₁ ≤ exp(A * D) * s ^ q₂ + (e + R) ^ (-A * q₁)`. -/
private lemma ennreal_rpow_le_add_of_le_one {s : ℝ≥0∞} (hs : s ≤ 1)
    {q₁ q₂ D R A : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) (hD : 0 ≤ D) (hR : 0 ≤ R) (hA : 0 < A)
    (hdiff : |q₁ - q₂| ≤ D / Real.log (Real.exp 1 + R)) :
    s ^ q₁ ≤ ENNReal.ofReal (Real.exp (A * D)) * s ^ q₂ +
      ENNReal.ofReal ((Real.exp 1 + R) ^ (-A * q₁)) := by
  have hs_ne_top : s ≠ ∞ := (lt_of_le_of_lt hs ENNReal.one_lt_top).ne
  let t : ℝ := s.toReal
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have ht1 : t ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hs
  have hs_eq : s = ENNReal.ofReal t := (ENNReal.ofReal_toReal hs_ne_top).symm
  have hreal : t ^ q₁ ≤ Real.exp (A * D) * t ^ q₂ + (Real.exp 1 + R) ^ (-A * q₁) := by
    have heR_pos : 0 < Real.exp 1 + R := by linarith [Real.exp_pos (1 : ℝ)]
    rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
    · rw [← ht_eq, Real.zero_rpow hq₁.ne']
      positivity
    rcases le_or_gt t ((Real.exp 1 + R) ^ (-A)) with hsmall | hlarge
    · have h1 : t ^ q₁ ≤ (Real.exp 1 + R) ^ (-A * q₁) :=
        (Real.rpow_le_rpow ht0 hsmall hq₁.le).trans_eq (Real.rpow_mul heR_pos.le (-A) q₁).symm
      linarith [mul_nonneg (Real.exp_pos (A * D)).le (Real.rpow_nonneg ht0 q₂)]
    · refine le_trans ?_ (le_add_of_nonneg_right (Real.rpow_nonneg heR_pos.le _))
      rcases le_or_gt q₂ q₁ with hq_le | hq_lt
      · have h1 : t ^ q₁ ≤ t ^ q₂ := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hq_le
        have hexp1 : 1 ≤ Real.exp (A * D) := Real.one_le_exp (mul_nonneg hA.le hD)
        nlinarith [Real.rpow_nonneg ht0 q₂]
      · have ht_inv_ge1 : 1 ≤ t⁻¹ := one_le_inv₀ ht_pos |>.2 ht1
        have ht_inv_le : t⁻¹ ≤ (Real.exp 1 + R) ^ A := by
          have h := inv_anti₀ (Real.rpow_pos_of_pos heR_pos (-A)) hlarge.le
          rwa [← Real.rpow_neg heR_pos.le, neg_neg] at h
        have hq_sub_nn : 0 ≤ q₂ - q₁ := sub_nonneg.2 hq_lt.le
        have hq_sub_le : q₂ - q₁ ≤ D / Real.log (Real.exp 1 + R) :=
          (abs_sub_comm q₁ q₂ ▸ le_abs_self (q₂ - q₁)).trans hdiff
        have hlog_pos : 0 < Real.log (Real.exp 1 + R) := log_exp_one_add_pos hR
        have hpow_bound : (t⁻¹) ^ (q₂ - q₁) ≤ Real.exp (A * D) := by
          calc (t⁻¹) ^ (q₂ - q₁)
              ≤ (t⁻¹) ^ (D / Real.log (Real.exp 1 + R)) :=
                Real.rpow_le_rpow_of_exponent_le ht_inv_ge1 hq_sub_le
            _ ≤ ((Real.exp 1 + R) ^ A) ^ (D / Real.log (Real.exp 1 + R)) :=
                Real.rpow_le_rpow (inv_nonneg.2 ht0) ht_inv_le (div_nonneg hD hlog_pos.le)
            _ = (Real.exp 1 + R) ^ (A * (D / Real.log (Real.exp 1 + R))) :=
                (Real.rpow_mul heR_pos.le _ _).symm
            _ = Real.exp (Real.log (Real.exp 1 + R) * (A * (D / Real.log (Real.exp 1 + R)))) :=
                Real.rpow_def_of_pos heR_pos _
            _ = Real.exp (A * D) := by congr 1; field_simp [hlog_pos.ne']
        have hsplit : t ^ q₁ = (t⁻¹) ^ (q₂ - q₁) * t ^ q₂ := by
          rw [Real.inv_rpow ht0, ← Real.rpow_neg ht0, ← Real.rpow_add ht_pos]
          congr 1; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow_bound (Real.rpow_nonneg ht0 q₂)
  rw [hs_eq, ENNReal.ofReal_rpow_of_nonneg ht0 hq₁.le,
    ENNReal.ofReal_rpow_of_nonneg ht0 hq₂,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Diening's modular maximal estimate** on the unit modular ball: given `1 < pMinus ≤ pPlus`
and `0 ≤ c`, there exists a constant `C_mod ≥ 1` depending only on `E`, `μ`, `pMinus`, `pPlus`,
and `c` such that for every exponent `p` with `MemPLogOnWith p Set.univ p_inf_inv c` and
`pMinus ≤ p ≤ pPlus`, and every `μ`-a.e. measurable `u : E → ℝ≥0∞` with `∫⁻ y, u y ^ p y ∂μ ≤ 1`,
one has `∫⁻ x, (maximalFunction μ u x) ^ p x ∂μ ≤ ENNReal.ofReal C_mod`. -/
theorem exists_varExpModular_maximalFunction_le_of_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {pMinus pPlus c : ℝ} (hpm : 1 < pMinus) (hpP : pMinus ≤ pPlus) (hc : 0 ≤ c) :
    ∃ C_mod : ℝ, 1 ≤ C_mod ∧
      ∀ {p : E → ℝ} {p_inf_inv : ℝ},
        MemPLogOnWith p Set.univ p_inf_inv c →
        (∀ x : E, pMinus ≤ p x ∧ p x ≤ pPlus) →
        ∀ (u : E → ℝ≥0∞), AEMeasurable u μ → (∫⁻ y, u y ^ p y ∂μ ≤ 1) →
          ∫⁻ x, (TauCeti.maximalFunction μ u x) ^ p x ∂μ ≤ ENNReal.ofReal C_mod := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · refine ⟨1, le_rfl, fun _ _ u _ hu_mod ↦ ?_⟩
    rw [ENNReal.ofReal_one]
    refine (lintegral_mono fun x ↦ ?_).trans hu_mod
    have hu_const : u = fun _ ↦ u x := funext fun y ↦ congrArg u (Subsingleton.elim y x)
    have hM : TauCeti.maximalFunction μ u x = u x := by
      nth_rw 1 [hu_const]
      simpa only [eNorm_eq_self] using TauCeti.maximalFunction_const μ (u x) x
    rw [hM]
  · let n : ℕ := finrank ℝ E
    have hn_pos : 1 ≤ n := finrank_pos
    have hpm_pos : 0 < pMinus := zero_lt_one.trans hpm
    have hpP_pos : 0 < pPlus := hpm_pos.trans_le hpP
    -- Parameters for Part A (large part `u₁ > 1`).
    let q₀ : ℝ := (1 + pMinus) / 2
    have hq₀_gt1 : 1 < q₀ := by dsimp [q₀]; linarith
    have hq₀_lt : q₀ < pMinus := by dsimp [q₀]; linarith
    have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_gt1
    have hm₀_pos : 0 < μ.real (ball (0 : E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
    let M_vol : ℝ := max 1 ((2 : ℝ) ^ n / μ.real (ball (0 : E) 1))
    have hM_vol_ge1 : 1 ≤ M_vol := le_max_left _ _
    let C_small : ℝ := M_vol ^ pPlus * Real.exp ((n : ℝ) * pPlus ^ 2 * c)
    have hC_small_pos : 0 < C_small := by positivity
    let C_q₀ : ℝ := (2 * q₀ * 2 ^ (q₀ - 1) / (q₀ - 1)) * (4 : ℝ) ^ n
    have hq₀_sub : 0 < q₀ - 1 := sub_pos.2 hq₀_gt1
    have hC_q₀_nn : 0 ≤ C_q₀ := by positivity
    -- Parameters for Part B (small part `u₂ ≤ 1`).
    let A : ℝ := 2 * (n : ℝ) / pMinus
    have hA_pos : 0 < A := by
      have : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      positivity
    let D : ℝ := pPlus ^ 2 * c
    have hD_nn : 0 ≤ D := by positivity
    let w : E → ℝ := fun z ↦ (Real.exp 1 + ‖z‖) ^ (-(2 * (n : ℝ)))
    have hw_nn : ∀ z : E, 0 ≤ w z := fun z ↦
      Real.rpow_nonneg (by linarith [Real.exp_pos (1 : ℝ), norm_nonneg z]) _
    have hw_cont : Continuous w :=
      Continuous.rpow_const (continuous_const.add continuous_norm) fun z ↦
        Or.inl (by linarith [Real.exp_pos (1 : ℝ), norm_nonneg z])
    have hw_int : Integrable w μ := by
      have hball : IntegrableOn w (closedBall (0 : E) 1) μ :=
        hw_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)
      have hcompl_norm : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-(2 * (n : ℝ))))
          (closedBall (0 : E) 1)ᶜ μ := by
        rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one]
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
        linarith
      have hcompl : IntegrableOn w (closedBall (0 : E) 1)ᶜ μ := by
        refine hcompl_norm.mono' hw_cont.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
        rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hz
        rw [Real.norm_of_nonneg (hw_nn z)]
        exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hz)
          (by linarith [Real.exp_pos (1 : ℝ)]) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa only [Set.union_compl_self, integrableOn_univ] using hball.union hcompl
    let W : ℝ := max 0 (∫ z, w z ∂μ)
    have hW_nn : 0 ≤ W := le_max_left _ _
    have hI_tail : ∫⁻ z, ENNReal.ofReal (w z) ∂μ ≤ ENNReal.ofReal W := by
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall hw_nn)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hp_sub : 0 < pMinus - 1 := sub_pos.2 hpm
    let C_pInf_max : ℝ := (2 * pPlus * 2 ^ (pPlus - 1) / (pMinus - 1)) * (4 : ℝ) ^ n
    have hC_pInf_nn : 0 ≤ C_pInf_max := by positivity
    let C_partA : ℝ := C_small * C_q₀
    let C_partB : ℝ := Real.exp (A * D) * (C_pInf_max * (Real.exp (A * D) + W)) + W
    let C_mod : ℝ := max 1 (2 ^ pPlus * (C_partA + C_partB))
    refine ⟨C_mod, le_max_left _ _, fun {p p_inf_inv} hp hbdd u hu_meas hu_mod ↦ ?_⟩
    have hp_meas : Measurable p := hp.memPLog.continuous.measurable
    -- Replace `u` by an everywhere-measurable representative `u'`.
    let u' : E → ℝ≥0∞ := hu_meas.mk u
    have hu'_meas : Measurable u' := hu_meas.measurable_mk
    have hu'_ae : u =ᵐ[μ] u' := hu_meas.ae_eq_mk
    have hu'_mod : ∫⁻ y, u' y ^ p y ∂μ ≤ 1 :=
      (lintegral_congr_ae (hu'_ae.mono fun y hy ↦ by rw [hy])).symm.trans_le hu_mod
    have hM_congr : ∀ x : E, TauCeti.maximalFunction μ u x = TauCeti.maximalFunction μ u' x :=
      fun x ↦ TauCeti.maximalFunction_congr_ae (hu'_ae.mono fun y hy ↦ by simp [hy])
    simp_rw [hM_congr]
    -- Split `u' = u₁ + u₂` into large (`> 1`) and small (`≤ 1`) parts.
    let u₁ : E → ℝ≥0∞ := fun y ↦ if 1 < u' y then u' y else 0
    let u₂ : E → ℝ≥0∞ := fun y ↦ if u' y ≤ 1 then u' y else 0
    have hu₁_meas : Measurable u₁ :=
      Measurable.ite (measurableSet_Ioi.preimage hu'_meas) hu'_meas measurable_const
    have hu₂_meas : Measurable u₂ :=
      Measurable.ite (measurableSet_Iic.preimage hu'_meas) hu'_meas measurable_const
    have hu_split : u' = u₁ + u₂ := by
      funext y
      rcases lt_or_ge 1 (u' y) with h | h
      · have h2 : ¬ u' y ≤ 1 := not_le.2 h; simp [u₁, u₂, h, h2]
      · have h1 : ¬ 1 < u' y := not_lt.2 h; simp [u₁, u₂, h, h1]
    have hu₁_le : ∀ y : E, u₁ y ≤ u' y := fun y ↦ by dsimp [u₁]; split_ifs <;> simp
    have hu₂_le : ∀ y : E, u₂ y ≤ u' y := fun y ↦ by dsimp [u₂]; split_ifs <;> simp
    have hu₁_mod : ∫⁻ y, u₁ y ^ p y ∂μ ≤ 1 :=
      (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hu₁_le y)
        (hpm_pos.le.trans (hbdd y).1)).trans hu'_mod
    have hu₂_mod : ∫⁻ y, u₂ y ^ p y ∂μ ≤ 1 :=
      (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hu₂_le y)
        (hpm_pos.le.trans (hbdd y).1)).trans hu'_mod
    -- Part A: Bound `∫⁻ x, (maximalFunction μ u₁ x) ^ p x ∂μ ≤ ENNReal.ofReal C_partA`.
    have hPartA : ∫⁻ x, (TauCeti.maximalFunction μ u₁ x) ^ p x ∂μ ≤ ENNReal.ofReal C_partA := by
      let v₁ : E → ℝ≥0∞ := fun y ↦ u₁ y ^ (p y / q₀)
      have hv₁_meas : Measurable v₁ := hu₁_meas.pow (hp_meas.div_const q₀)
      have hv₁_q₀ : ∫⁻ y, v₁ y ^ q₀ ∂μ ≤ 1 := by
        refine (lintegral_mono fun y ↦ ?_).trans hu₁_mod
        dsimp [v₁]; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hq₀_pos.ne']
      have hu₁_pow_mono : ∀ (y : E) {s t : ℝ}, 0 < s → s ≤ t → u₁ y ^ s ≤ u₁ y ^ t := by
        intro y s t hs hst; dsimp [u₁]
        split_ifs with hy
        · exact ENNReal.rpow_le_rpow_of_exponent_le hy.le hst
        · rw [ENNReal.zero_rpow_of_pos hs, ENNReal.zero_rpow_of_pos (hs.trans_le hst)]
      have hu₁_le_v₁ : ∀ y : E, u₁ y ≤ v₁ y := fun y ↦ by
        have h1 : (1 : ℝ) ≤ p y / q₀ := (one_le_div hq₀_pos).2 (hq₀_lt.le.trans (hbdd y).1)
        simpa only [ENNReal.rpow_one] using hu₁_pow_mono y zero_lt_one h1
      have hu₁_le_pow : ∀ y : E, u₁ y ≤ u₁ y ^ p y := fun y ↦ by
        simpa only [ENNReal.rpow_one] using hu₁_pow_mono y zero_lt_one (hpm.le.trans (hbdd y).1)
      -- Pointwise ball-average bound for every `x : E` and `r > 0`.
      have hball_bound : ∀ (x : E) {r : ℝ}, 0 < r →
          (⨍⁻ y in ball x r, u₁ y ∂μ) ^ p x ≤
            ENNReal.ofReal C_small * (TauCeti.maximalFunction μ v₁ x) ^ q₀ := by
        intro x r hr
        have hpx_pos : 0 < p x := hpm_pos.trans_le (hbdd x).1
        have hμ_ball : μ (ball x r) = ENNReal.ofReal (r ^ n * μ.real (ball (0 : E) 1)) := by
          rw [Measure.addHaar_ball_of_pos μ x hr, measureReal_def,
            ENNReal.ofReal_mul (pow_nonneg hr.le n), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        rcases lt_or_ge r (1 / 2) with hr_lt | hr_ge
        · -- Small balls `0 < r < 1 / 2`: Jensen at `pB / q₀` + local log-Hölder.
          let pB : ℝ := sInf (p '' ball x r)
          have hB_bdd : BddBelow (p '' ball x r) :=
            ⟨pMinus, by rintro _ ⟨y, _, rfl⟩; exact (hbdd y).1⟩
          have hpB_ge : pMinus ≤ pB :=
            le_csInf ⟨p x, x, mem_ball_self hr, rfl⟩ (by rintro _ ⟨y, _, rfl⟩; exact (hbdd y).1)
          have hpB_le : ∀ y ∈ ball x r, pB ≤ p y := fun y hy ↦ csInf_le hB_bdd ⟨y, hy, rfl⟩
          have hpB_le_px : pB ≤ p x := hpB_le x (mem_ball_self hr)
          have hpB_pos : 0 < pB := hpm_pos.trans_le hpB_ge
          have hs_ge1 : 1 ≤ pB / q₀ := (one_le_div hq₀_pos).2 (hq₀_lt.le.trans hpB_ge)
          have hpx_sub_pB : p x - pB ≤ pPlus ^ 2 * c / Real.log (Real.exp 1 + (2 * r)⁻¹) := by
            have hpB_lower : p x - pPlus ^ 2 * c / Real.log (Real.exp 1 + (2 * r)⁻¹) ≤ pB := by
              refine le_csInf ⟨p x, x, mem_ball_self hr, rfl⟩ ?_
              rintro _ ⟨y, hy, rfl⟩
              have hinv := hp.inv_sub_inv_le_of_mem_ball_univ hr x hy
              have hpy_pos : 0 < p y := hpm_pos.trans_le (hbdd y).1
              have hsub_eq : p x - p y = p y * p x * ((p y)⁻¹ - (p x)⁻¹) := by
                field_simp [hpy_pos.ne', hpx_pos.ne']
              have h1 : (p y)⁻¹ - (p x)⁻¹ ≤ c / Real.log (Real.exp 1 + (2 * r)⁻¹) :=
                (le_abs_self _).trans hinv
              have h2 : p y * p x ≤ pPlus ^ 2 := by
                rw [sq]; exact mul_le_mul (hbdd y).2 (hbdd x).2 hpx_pos.le hpP_pos.le
              have h3 : p x - p y ≤ pPlus ^ 2 * (c / Real.log (Real.exp 1 + (2 * r)⁻¹)) := by
                rw [hsub_eq]
                exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
                  (mul_le_mul_of_nonneg_right h2
                    (div_nonneg hc (log_exp_one_add_pos (by positivity)).le))
              rw [← mul_div_assoc] at h3; linarith
            linarith
          let J : ℝ≥0∞ := ⨍⁻ y in ball x r, v₁ y ∂μ
          have hA_le_J : (⨍⁻ y in ball x r, u₁ y ∂μ) ^ (pB / q₀) ≤ J := by
            refine (TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict (ball x r))
              hs_ge1).trans (laverage_mono_ae ?_)
            filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            exact hu₁_pow_mono y (zero_lt_one.trans_le hs_ge1)
              (div_le_div_of_nonneg_right (hpB_le y hy) hq₀_pos.le)
          have hJ_le_M : J ≤ TauCeti.maximalFunction μ v₁ x := by
            simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_maximalFunction μ v₁ x hr
          have hJ_q₀_le : J ^ q₀ ≤ (μ (ball x r))⁻¹ := by
            refine (TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict (ball x r))
              hq₀_gt1.le).trans ?_
            rw [setLAverage_eq, div_eq_mul_inv]
            have hint_le1 : ∫⁻ y in ball x r, v₁ y ^ q₀ ∂μ ≤ 1 :=
              (setLIntegral_le_lintegral _ _).trans hv₁_q₀
            simpa only [one_mul] using mul_le_mul_left hint_le1 (μ (ball x r))⁻¹
          have hμB_pos : 0 < r ^ n * μ.real (ball (0 : E) 1) := by positivity
          have hμB_inv : (μ (ball x r))⁻¹ =
              ENNReal.ofReal ((r ^ n * μ.real (ball (0 : E) 1))⁻¹) := by
            rw [hμ_ball, ENNReal.ofReal_inv_of_pos hμB_pos]
          have hJ_lt_top : J < ∞ := by
            have h1 : J ^ q₀ < ∞ := hJ_q₀_le.trans_lt (hμB_inv ▸ ENNReal.ofReal_lt_top)
            by_contra! htop
            rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos hq₀_pos] at h1; exact lt_irrefl _ h1
          have hJ_le_inv : J ≤ ENNReal.ofReal (((r ^ n * μ.real (ball (0 : E) 1))⁻¹) ^
              (1 / q₀)) := by
            have h1 := ENNReal.rpow_le_rpow hJ_q₀_le (by positivity : (0 : ℝ) ≤ 1 / q₀)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq₀_pos.ne', ENNReal.rpow_one,
              hμB_inv, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hμB_pos)] at h1
          have hexp_eq : (pB / q₀) * (q₀ * p x / pB) = p x := by
            field_simp [hq₀_pos.ne', hpB_pos.ne']
          have hA_px : (⨍⁻ y in ball x r, u₁ y ∂μ) ^ p x ≤ J ^ (q₀ * p x / pB) := by
            conv_lhs => rw [← hexp_eq, ENNReal.rpow_mul]
            exact ENNReal.rpow_le_rpow hA_le_J (by positivity : 0 ≤ q₀ * p x / pB)
          rcases eq_or_ne J 0 with hJ0 | hJ_ne0
          · refine hA_px.trans ?_; rw [hJ0, ENNReal.zero_rpow_of_pos (by positivity)]; simp
          let θ : ℝ := (p x - pB) / pB
          have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.2 hpB_le_px) hpB_pos.le
          have hθ_le_pP : θ ≤ pPlus :=
            (div_le_self (sub_nonneg.2 hpB_le_px) (hpm.le.trans hpB_ge)).trans
              (by linarith [(hbdd x).2])
          have hθ_le_log : θ ≤ pPlus ^ 2 * c / Real.log (Real.exp 1 + (2 * r)⁻¹) :=
            (div_le_self (sub_nonneg.2 hpB_le_px) (hpm.le.trans hpB_ge)).trans hpx_sub_pB
          have hsplit_exp : q₀ * p x / pB = q₀ + q₀ * θ := by
            dsimp [θ]; field_simp [hpB_pos.ne']; ring
          rw [hsplit_exp, ENNReal.rpow_add q₀ (q₀ * θ) hJ_ne0 hJ_lt_top.ne] at hA_px
          have hJ_θ : J ^ (q₀ * θ) ≤ ENNReal.ofReal C_small := by
            let t : ℝ := (2 * r)⁻¹
            have ht_gt1 : 1 < t := (one_lt_inv₀ (by positivity)).2 (by linarith)
            have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
            have hvol_bound : (r ^ n * μ.real (ball (0 : E) 1))⁻¹ ≤ M_vol * t ^ n := by
              have hr_eq : r = (2 * t)⁻¹ := by
                dsimp [t]
                rw [mul_inv_rev, inv_inv, mul_comm, ← mul_assoc,
                  inv_mul_cancel₀ two_ne_zero, one_mul]
              have h1 : (r ^ n * μ.real (ball (0 : E) 1))⁻¹ =
                  ((2 : ℝ) ^ n / μ.real (ball (0 : E) 1)) * t ^ n := by
                rw [hr_eq, inv_pow, mul_pow]; field_simp [hm₀_pos.ne', ht_pos.ne']
              rw [h1]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht_pos.le n)
            have hpow_θ : ((r ^ n * μ.real (ball (0 : E) 1))⁻¹) ^ θ ≤ C_small := by
              calc ((r ^ n * μ.real (ball (0 : E) 1))⁻¹) ^ θ
                  ≤ (M_vol * t ^ n) ^ θ :=
                    Real.rpow_le_rpow (inv_nonneg.2 hμB_pos.le) hvol_bound hθ_nn
                _ = M_vol ^ θ * (t ^ n) ^ θ :=
                    Real.mul_rpow (zero_le_one.trans hM_vol_ge1) (pow_nonneg ht_pos.le n)
                _ = M_vol ^ θ * t ^ ((n : ℝ) * θ) := by
                    rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht_pos.le]
                _ ≤ M_vol ^ pPlus *
                      t ^ (((n : ℝ) * pPlus ^ 2 * c) / Real.log (Real.exp 1 + t)) := by
                    refine mul_le_mul
                      (Real.rpow_le_rpow_of_exponent_le hM_vol_ge1 hθ_le_pP) ?_
                      (Real.rpow_nonneg ht_pos.le _) (by positivity)
                    refine Real.rpow_le_rpow_of_exponent_le ht_gt1.le ?_
                    calc (n : ℝ) * θ
                        ≤ (n : ℝ) * (pPlus ^ 2 * c / Real.log (Real.exp 1 + t)) :=
                          mul_le_mul_of_nonneg_left hθ_le_log (Nat.cast_nonneg n)
                      _ = ((n : ℝ) * pPlus ^ 2 * c) / Real.log (Real.exp 1 + t) := by ring
                _ ≤ M_vol ^ pPlus * Real.exp ((n : ℝ) * pPlus ^ 2 * c) :=
                    mul_le_mul_of_nonneg_left
                      (rpow_div_log_le_exp ht_gt1.le (by positivity)) (by positivity)
            calc J ^ (q₀ * θ)
                ≤ (ENNReal.ofReal (((r ^ n * μ.real (ball (0 : E) 1))⁻¹) ^
                    (1 / q₀))) ^ (q₀ * θ) :=
                  ENNReal.rpow_le_rpow hJ_le_inv (mul_nonneg hq₀_pos.le hθ_nn)
              _ = ENNReal.ofReal (((r ^ n * μ.real (ball (0 : E) 1))⁻¹) ^ θ) := by
                  rw [ENNReal.ofReal_rpow_of_pos (by positivity),
                    ← Real.rpow_mul (inv_nonneg.2 hμB_pos.le)]
                  congr 2; field_simp [hq₀_pos.ne']
              _ ≤ ENNReal.ofReal C_small := ENNReal.ofReal_le_ofReal hpow_θ
          calc (⨍⁻ y in ball x r, u₁ y ∂μ) ^ p x
              ≤ J ^ q₀ * J ^ (q₀ * θ) := hA_px
            _ ≤ (TauCeti.maximalFunction μ v₁ x) ^ q₀ * ENNReal.ofReal C_small :=
                mul_le_mul' (ENNReal.rpow_le_rpow hJ_le_M hq₀_pos.le) hJ_θ
            _ = ENNReal.ofReal C_small * (TauCeti.maximalFunction μ v₁ x) ^ q₀ := mul_comm _ _
        · -- Large balls `r ≥ 1 / 2`: `⨍_B u₁ ≤ M_vol` and `⨍_B u₁ ≤ M v₁ x`.
          let A_avg : ℝ≥0∞ := ⨍⁻ y in ball x r, u₁ y ∂μ
          have hA_le_M : A_avg ≤ TauCeti.maximalFunction μ v₁ x := by
            refine (laverage_mono_ae (.of_forall hu₁_le_v₁)).trans ?_
            simpa only [eNorm_eq_self] using TauCeti.setLAverage_le_maximalFunction μ v₁ x hr
          have hA_le_vol : A_avg ≤ ENNReal.ofReal M_vol := by
            dsimp only [A_avg]
            rw [setLAverage_eq]
            have hint_le1 : ∫⁻ y in ball x r, u₁ y ∂μ ≤ 1 :=
              ((lintegral_mono hu₁_le_pow).trans (setLIntegral_le_lintegral _ _)).trans hu₁_mod
            have hμ_ge : ENNReal.ofReal ((1 / 2 : ℝ) ^ n * μ.real (ball (0 : E) 1)) ≤
                μ (ball x r) := by
              rw [hμ_ball]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr_ge n) hm₀_pos.le)
            have hpos_half : 0 < (1 / 2 : ℝ) ^ n * μ.real (ball (0 : E) 1) := by positivity
            calc (∫⁻ y in ball x r, u₁ y ∂μ) / μ (ball x r)
                ≤ 1 / ENNReal.ofReal ((1 / 2 : ℝ) ^ n * μ.real (ball (0 : E) 1)) :=
                  ENNReal.div_le_div hint_le1 hμ_ge
              _ = ENNReal.ofReal ((2 : ℝ) ^ n / μ.real (ball (0 : E) 1)) := by
                  rw [one_div, ← ENNReal.ofReal_inv_of_pos hpos_half]
                  congr 1; rw [one_div, inv_pow]; field_simp [hm₀_pos.ne']
              _ ≤ ENNReal.ofReal M_vol := ENNReal.ofReal_le_ofReal (le_max_right _ _)
          rcases eq_or_ne A_avg 0 with hA0 | hA_ne0
          · change A_avg ^ p x ≤ _; rw [hA0, ENNReal.zero_rpow_of_pos hpx_pos]; simp
          have hA_ne_top : A_avg ≠ ∞ := (lt_of_le_of_lt hA_le_vol ENNReal.ofReal_lt_top).ne
          have hsplit : p x = q₀ + (p x - q₀) := by ring
          have hsub_nn : 0 ≤ p x - q₀ := sub_nonneg.2 (hq₀_lt.le.trans (hbdd x).1)
          have hsub_le : p x - q₀ ≤ pPlus := by linarith [(hbdd x).2]
          have hC_ge : ENNReal.ofReal (M_vol ^ pPlus) ≤ ENNReal.ofReal C_small := by
            refine ENNReal.ofReal_le_ofReal ?_; dsimp [C_small]
            have hexp1 : 1 ≤ Real.exp ((n : ℝ) * pPlus ^ 2 * c) := Real.one_le_exp (by positivity)
            nlinarith [Real.rpow_pos_of_pos (zero_lt_one.trans_le hM_vol_ge1) pPlus]
          change A_avg ^ p x ≤ _
          rw [hsplit, ENNReal.rpow_add q₀ (p x - q₀) hA_ne0 hA_ne_top, mul_comm]
          refine mul_le_mul' ?_ (ENNReal.rpow_le_rpow hA_le_M hq₀_pos.le)
          calc A_avg ^ (p x - q₀)
              ≤ (ENNReal.ofReal M_vol) ^ (p x - q₀) := ENNReal.rpow_le_rpow hA_le_vol hsub_nn
            _ ≤ (ENNReal.ofReal M_vol) ^ pPlus :=
                ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hM_vol_ge1) hsub_le
            _ = ENNReal.ofReal (M_vol ^ pPlus) :=
                ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hM_vol_ge1)
            _ ≤ ENNReal.ofReal C_small := hC_ge
      have hM_pt : ∀ x : E, (TauCeti.maximalFunction μ u₁ x) ^ p x ≤
          ENNReal.ofReal C_small * (TauCeti.maximalFunction μ v₁ x) ^ q₀ := by
        intro x
        have hpx_pos : 0 < p x := hpm_pos.trans_le (hbdd x).1
        have hle : TauCeti.maximalFunction μ u₁ x ≤
            (ENNReal.ofReal C_small * (TauCeti.maximalFunction μ v₁ x) ^ q₀) ^ (p x)⁻¹ := by
          refine TauCeti.maximalFunction_le fun r hr ↦ ?_
          simpa only [eNorm_eq_self, ← ENNReal.rpow_mul, mul_inv_cancel₀ hpx_pos.ne',
            ENNReal.rpow_one] using ENNReal.rpow_le_rpow (hball_bound x hr) (inv_pos.2 hpx_pos).le
        simpa only [← ENNReal.rpow_mul, inv_mul_cancel₀ hpx_pos.ne', ENNReal.rpow_one] using
          ENNReal.rpow_le_rpow hle hpx_pos.le
      have hM_v₁ : ∫⁻ x, (TauCeti.maximalFunction μ v₁ x) ^ q₀ ∂μ ≤ ENNReal.ofReal C_q₀ := by
        have h := TauCeti.lintegral_rpow_maximalFunction_le μ hv₁_meas.eNorm.aemeasurable hq₀_gt1
        refine h.trans ?_
        have h1 : ENNReal.ofReal (2 * q₀ * 2 ^ (q₀ - 1) / (q₀ - 1)) * 4 ^ n =
            ENNReal.ofReal C_q₀ := by
          dsimp [C_q₀]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [TauCeti.maximalFunctionConst_def]
        dsimp only [n] at h1
        rw [h1]
        simpa only [eNorm_eq_self, mul_one] using mul_le_mul_right hv₁_q₀ (ENNReal.ofReal C_q₀)
      calc ∫⁻ x, (TauCeti.maximalFunction μ u₁ x) ^ p x ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal C_small * (TauCeti.maximalFunction μ v₁ x) ^ q₀ ∂μ :=
            lintegral_mono hM_pt
        _ = ENNReal.ofReal C_small * ∫⁻ x, (TauCeti.maximalFunction μ v₁ x) ^ q₀ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal C_small * ENNReal.ofReal C_q₀ := by gcongr
        _ = ENNReal.ofReal C_partA := (ENNReal.ofReal_mul hC_small_pos.le).symm
    -- Part B: Bound `∫⁻ x, (maximalFunction μ u₂ x) ^ p x ∂μ ≤ ENNReal.ofReal C_partB`.
    have hPartB : ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ ≤ ENNReal.ofReal C_partB := by
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
      have htend_ray : Tendsto (fun k : ℕ ↦ (p ((k : ℝ) • v₀))⁻¹) atTop (𝓝 p_inf_inv) := by
        refine hp.hasLogHolderDecayOnWith.tendsto_comap_norm.comp (tendsto_comap_iff.2 ?_)
        have hnorm : (norm ∘ fun k : ℕ ↦ (k : ℝ) • v₀) = fun k : ℕ ↦ (k : ℝ) * ‖v₀‖ := by
          funext k; simp [norm_smul]
        rw [hnorm]; exact tendsto_natCast_atTop_atTop.atTop_mul_const hv₀_pos
      have hpinf_lo : pPlus⁻¹ ≤ p_inf_inv :=
        ge_of_tendsto' htend_ray fun k ↦ inv_anti₀ (hpm_pos.trans_le (hbdd _).1) (hbdd _).2
      have hpinf_hi : p_inf_inv ≤ pMinus⁻¹ :=
        le_of_tendsto' htend_ray fun k ↦ inv_anti₀ hpm_pos (hbdd _).1
      have hpinf_pos : 0 < p_inf_inv := (inv_pos.2 hpP_pos).trans_le hpinf_lo
      let pInf : ℝ := p_inf_inv⁻¹
      have hpInf_ge : pMinus ≤ pInf := by simpa only [inv_inv] using inv_anti₀ hpinf_pos hpinf_hi
      have hpInf_le : pInf ≤ pPlus :=
        by simpa only [inv_inv] using inv_anti₀ (inv_pos.2 hpP_pos) hpinf_lo
      have hpInf_gt1 : 1 < pInf := hpm.trans_le hpInf_ge
      have hpInf_pos : 0 < pInf := zero_lt_one.trans hpInf_gt1
      have hp_decay : ∀ z : E, |p z - pInf| ≤ D / Real.log (Real.exp 1 + ‖z‖) := by
        intro z
        have hpz_pos : 0 < p z := hpm_pos.trans_le (hbdd z).1
        have h1 := hp.hasLogHolderDecayOnWith.abs_sub_le (mem_univ z)
        have heq : p z - pInf = p z * pInf * (p_inf_inv - (p z)⁻¹) := by
          dsimp [pInf]; field_simp [hpz_pos.ne', hpinf_pos.ne']
        rw [heq, abs_mul, abs_of_pos (mul_pos hpz_pos hpInf_pos), abs_sub_comm]
        have hprod : p z * pInf ≤ pPlus ^ 2 := by
          rw [sq]; exact mul_le_mul (hbdd z).2 hpInf_le hpInf_pos.le hpP_pos.le
        calc p z * pInf * |(p z)⁻¹ - p_inf_inv|
            ≤ pPlus ^ 2 * (c / Real.log (Real.exp 1 + ‖z‖)) :=
              mul_le_mul hprod h1 (abs_nonneg _) (by positivity)
          _ = D / Real.log (Real.exp 1 + ‖z‖) := by dsimp [D]; ring
      have hu₂_le1 : ∀ y : E, u₂ y ≤ 1 := fun y ↦ by
        dsimp [u₂]; split_ifs with h
        · exact h
        · exact zero_le_one
      have hu₂_pInf_pt : ∀ y : E, u₂ y ^ pInf ≤
          ENNReal.ofReal (Real.exp (A * D)) * u₂ y ^ p y + ENNReal.ofReal (w y) := by
        intro y
        refine (ennreal_rpow_le_add_of_le_one (hu₂_le1 y) hpInf_pos
          (hpm_pos.le.trans (hbdd y).1) hD_nn (norm_nonneg y) hA_pos
          (abs_sub_comm (p y) pInf ▸ hp_decay y)).trans ?_
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.one_le_exp zero_le_one, norm_nonneg y]) ?_))
        have hAp : 2 * (n : ℝ) ≤ A * pInf := by
          dsimp [A]
          calc 2 * (n : ℝ) = (2 * (n : ℝ) / pMinus) * pMinus := (div_mul_cancel₀ _ hpm_pos.ne').symm
            _ ≤ (2 * (n : ℝ) / pMinus) * pInf := mul_le_mul_of_nonneg_left hpInf_ge (by positivity)
        linarith
      have hu₂_pInf_int : ∫⁻ y, u₂ y ^ pInf ∂μ ≤ ENNReal.ofReal (Real.exp (A * D) + W) := by
        calc ∫⁻ y, u₂ y ^ pInf ∂μ
            ≤ ∫⁻ y, (ENNReal.ofReal (Real.exp (A * D)) * u₂ y ^ p y +
                ENNReal.ofReal (w y)) ∂μ := lintegral_mono hu₂_pInf_pt
          _ = ENNReal.ofReal (Real.exp (A * D)) * (∫⁻ y, u₂ y ^ p y ∂μ) +
                ∫⁻ y, ENNReal.ofReal (w y) ∂μ := by
              rw [lintegral_add_left ((hu₂_meas.pow hp_meas).const_mul _),
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (Real.exp (A * D)) * 1 + ENNReal.ofReal W := by gcongr
          _ = ENNReal.ofReal (Real.exp (A * D) + W) := by
              rw [mul_one, ENNReal.ofReal_add (Real.exp_pos _).le hW_nn]
      have hC_pInf_le : ENNReal.ofReal (2 * pInf * 2 ^ (pInf - 1) / (pInf - 1)) * 4 ^ n ≤
          ENNReal.ofReal C_pInf_max := by
        have h1 : ENNReal.ofReal (2 * pInf * 2 ^ (pInf - 1) / (pInf - 1)) * 4 ^ n =
            ENNReal.ofReal ((2 * pInf * 2 ^ (pInf - 1) / (pInf - 1)) * (4 : ℝ) ^ n) := by
          have hpInf_sub : 0 < pInf - 1 := sub_pos.2 hpInf_gt1
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat]
        rw [h1]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hpow_le : (2 : ℝ) ^ (pInf - 1) ≤ (2 : ℝ) ^ (pPlus - 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_right hpInf_le 1)
        have hnum_le : 2 * pInf * 2 ^ (pInf - 1) ≤ 2 * pPlus * 2 ^ (pPlus - 1) :=
          mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
        exact div_le_div₀ (by positivity) hnum_le hp_sub (sub_le_sub_right hpInf_ge 1)
      have hM_u₂_pInf : ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ pInf ∂μ ≤
          ENNReal.ofReal (C_pInf_max * (Real.exp (A * D) + W)) := by
        have h := TauCeti.lintegral_rpow_maximalFunction_le μ hu₂_meas.eNorm.aemeasurable hpInf_gt1
        calc ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ pInf ∂μ
            ≤ ENNReal.ofReal (2 * pInf * 2 ^ (pInf - 1) / (pInf - 1)) * 4 ^ n *
                ∫⁻ y, u₂ y ^ pInf ∂μ := by
              simpa only [TauCeti.maximalFunctionConst_def, eNorm_eq_self] using h
          _ ≤ ENNReal.ofReal C_pInf_max * ENNReal.ofReal (Real.exp (A * D) + W) :=
              mul_le_mul' hC_pInf_le hu₂_pInf_int
          _ = ENNReal.ofReal (C_pInf_max * (Real.exp (A * D) + W)) :=
              (ENNReal.ofReal_mul hC_pInf_nn).symm
      have hM_u₂_le1 : ∀ x : E, TauCeti.maximalFunction μ u₂ x ≤ 1 := fun x ↦
        (TauCeti.maximalFunction_le_eLpNormEssSup μ u₂ x).trans
          (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun y ↦ by
            simpa only [eNorm_eq_self] using hu₂_le1 y))
      have hM_u₂_px_pt : ∀ x : E, (TauCeti.maximalFunction μ u₂ x) ^ p x ≤
          ENNReal.ofReal (Real.exp (A * D)) * (TauCeti.maximalFunction μ u₂ x) ^ pInf +
            ENNReal.ofReal (w x) := by
        intro x
        refine (ennreal_rpow_le_add_of_le_one (hM_u₂_le1 x) (hpm_pos.trans_le (hbdd x).1)
          hpInf_pos.le hD_nn (norm_nonneg x) hA_pos (hp_decay x)).trans ?_
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.one_le_exp zero_le_one, norm_nonneg x]) ?_))
        have hAp : 2 * (n : ℝ) ≤ A * p x := by
          dsimp [A]
          calc 2 * (n : ℝ) = (2 * (n : ℝ) / pMinus) * pMinus := (div_mul_cancel₀ _ hpm_pos.ne').symm
            _ ≤ (2 * (n : ℝ) / pMinus) * p x := mul_le_mul_of_nonneg_left (hbdd x).1 (by positivity)
        linarith
      calc ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp (A * D)) *
              (TauCeti.maximalFunction μ u₂ x) ^ pInf + ENNReal.ofReal (w x)) ∂μ :=
            lintegral_mono hM_u₂_px_pt
        _ = ENNReal.ofReal (Real.exp (A * D)) *
              (∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ pInf ∂μ) +
              ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
            rw [lintegral_add_left
              (((TauCeti.measurable_maximalFunction μ u₂).pow_const pInf).const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (Real.exp (A * D)) *
              ENNReal.ofReal (C_pInf_max * (Real.exp (A * D) + W)) + ENNReal.ofReal W := by gcongr
        _ = ENNReal.ofReal C_partB := by
            dsimp [C_partB]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_add (by positivity) hW_nn]
    -- Combine Parts A and B via `u' = u₁ + u₂` and subadditivity of `maximalFunction`.
    have hcomb_pt : ∀ x : E, (TauCeti.maximalFunction μ u' x) ^ p x ≤
        ENNReal.ofReal (2 ^ pPlus) *
          ((TauCeti.maximalFunction μ u₁ x) ^ p x + (TauCeti.maximalFunction μ u₂ x) ^ p x) := by
      intro x
      have hadd : TauCeti.maximalFunction μ u' x ≤
          TauCeti.maximalFunction μ u₁ x + TauCeti.maximalFunction μ u₂ x := by
        rw [hu_split]
        exact TauCeti.maximalFunction_add_le
          (by simpa only [eNorm_eq_self] using hu₁_meas.aemeasurable) x
      exact (ENNReal.rpow_le_rpow hadd (hpm_pos.le.trans (hbdd x).1)).trans
        (ennreal_add_rpow_le (hpm_pos.le.trans (hbdd x).1) (hbdd x).2)
    calc ∫⁻ x, (TauCeti.maximalFunction μ u' x) ^ p x ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ pPlus) *
            ((TauCeti.maximalFunction μ u₁ x) ^ p x +
              (TauCeti.maximalFunction μ u₂ x) ^ p x) ∂μ := lintegral_mono hcomb_pt
      _ = ENNReal.ofReal (2 ^ pPlus) *
            ((∫⁻ x, (TauCeti.maximalFunction μ u₁ x) ^ p x ∂μ) +
              ∫⁻ x, (TauCeti.maximalFunction μ u₂ x) ^ p x ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left ((TauCeti.measurable_maximalFunction μ u₁).pow hp_meas)]
      _ ≤ ENNReal.ofReal (2 ^ pPlus) * (ENNReal.ofReal C_partA + ENNReal.ofReal C_partB) := by
          gcongr
      _ = ENNReal.ofReal (2 ^ pPlus * (C_partA + C_partB)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal C_mod := ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma maximalFunction_div_const {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (f : X → F) {d : ℝ≥0} (hd : 0 < d) (x : X) :
    TauCeti.maximalFunction μ (fun y ↦ ‖f y‖ₑ / (d : ℝ≥0∞)) x =
      TauCeti.maximalFunction μ f x / (d : ℝ≥0∞) := by
  have hsmul : (fun y ↦ ‖f y‖ₑ / (d : ℝ≥0∞)) = d⁻¹ • (fun y ↦ ‖f y‖ₑ) := by
    funext y
    simp [div_eq_mul_inv, mul_comm, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv hd.ne']
  rw [hsmul, TauCeti.maximalFunction_const_smul, TauCeti.maximalFunction_enorm,
    div_eq_mul_inv, mul_comm]
  simp [ENNReal.coe_inv hd.ne']

/-- Almost-everywhere finiteness of `maximalFunction μ f` for `f ∈ L^{p(·)}(μ)` under quantitative
`MemPLogOnWith` and `1 < pMinus ≤ p ≤ pPlus` bounds. -/
theorem ae_maximalFunction_lt_top_of_memPLogOnWith
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] {p : E → ℝ} {p_inf_inv c pMinus pPlus : ℝ}
    (hp : MemPLogOnWith p Set.univ p_inf_inv c) (hpm : 1 < pMinus)
    (hbdd : ∀ x : E, pMinus ≤ p x ∧ p x ≤ pPlus) {f : E → F}
    (hf : MemVarExpLp p f μ) :
    ∀ᵐ x ∂μ, TauCeti.maximalFunction μ f x < ∞ := by
  have hp_meas : Measurable p := hp.memPLog.continuous.measurable
  have hpP : pMinus ≤ pPlus := (hbdd 0).1.trans (hbdd 0).2
  obtain ⟨C_mod, _, hmod⟩ := exists_varExpModular_maximalFunction_le_of_le_one μ hpm hpP hp.nonneg
  let d : ℝ≥0 := (eVarExpNorm p f μ).toNNReal + 1
  have hd_pos : 0 < d := by positivity
  have hnorm_le : eVarExpNorm p f μ ≤ d := by
    rw [← ENNReal.coe_toNNReal hf.eVarExpNorm_lt_top.ne]
    exact ENNReal.coe_le_coe.2 (le_add_of_nonneg_right zero_le_one)
  have hint_le1 : ∫⁻ y, (‖f y‖ₑ / (d : ℝ≥0∞)) ^ p y ∂μ ≤ 1 :=
    (eVarExpNorm_le_coe_iff hp_meas.aemeasurable
      (.of_forall fun x ↦ (zero_lt_one.trans hpm).le.trans (hbdd x).1)
      hf.aestronglyMeasurable hd_pos).1 hnorm_le
  have hM_int : ∫⁻ x, (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x ∂μ < ∞ := by
    have h := hmod hp hbdd (fun y ↦ ‖f y‖ₑ / (d : ℝ≥0∞)) (hf.aestronglyMeasurable.eNorm.div_const _)
      hint_le1
    simp_rw [maximalFunction_div_const μ f hd_pos] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hm : Measurable (fun x ↦ (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x) :=
    ((TauCeti.measurable_maximalFunction μ f).div_const _).pow hp_meas
  filter_upwards [ae_lt_top hm hM_int.ne] with x hx
  have hpx_pos : 0 < p x := (zero_lt_one.trans hpm).trans_le (hbdd x).1
  by_contra! htop
  rw [top_le_iff.1 htop, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top,
    ENNReal.top_rpow_of_pos hpx_pos] at hx
  exact lt_irrefl _ hx

/-- **Diening's variable-exponent maximal inequality (quantitative `eVarExpNorm` form)**: given
`1 < pMinus ≤ pPlus` and `0 ≤ c`, there exists `K > 0` depending only on `E`, `μ`, `pMinus`,
`pPlus`, and `c` such that for every `p` with `MemPLogOnWith p Set.univ p_inf_inv c` and
`pMinus ≤ p ≤ pPlus`, and every `μ`-a.e. strongly measurable `f : E → F`,
`eVarExpNorm p (fun x ↦ (maximalFunction μ f x).toReal) μ ≤ ENNReal.ofReal K * eVarExpNorm p f μ`.
-/
theorem exists_eVarExpNorm_maximalFunction_le_of_memPLogOnWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {pMinus pPlus c : ℝ} (hpm : 1 < pMinus) (hpP : pMinus ≤ pPlus) (hc : 0 ≤ c) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {p : E → ℝ} {p_inf_inv : ℝ},
        MemPLogOnWith p Set.univ p_inf_inv c →
        (∀ x : E, pMinus ≤ p x ∧ p x ≤ pPlus) →
        ∀ {F : Type*} [NormedAddCommGroup F] (f : E → F), AEStronglyMeasurable f μ →
          eVarExpNorm p (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ ≤
            ENNReal.ofReal K * eVarExpNorm p f μ := by
  obtain ⟨K, hK_ge1, hmod⟩ := exists_varExpModular_maximalFunction_le_of_le_one μ hpm hpP hc
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  refine ⟨K, hK_pos, fun {p p_inf_inv} hp hbdd {F} _ f hf ↦ ?_⟩
  have hp_meas : Measurable p := hp.memPLog.continuous.measurable
  have hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x := .of_forall fun x ↦ (zero_lt_one.trans hpm).le.trans (hbdd x).1
  let Mf : E → ℝ := fun x ↦ (TauCeti.maximalFunction μ f x).toReal
  have hMf_meas : AEStronglyMeasurable Mf μ :=
    (TauCeti.measurable_maximalFunction μ f).ennreal_toReal.aestronglyMeasurable
  rcases eq_or_ne (eVarExpNorm p f μ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK_pos).ne']; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let K_nn : ℝ≥0 := ⟨K, hK_pos.le⟩
  have hK_nn_pos : 0 < K_nn := hK_pos
  let δ : ℝ≥0 := ε / K_nn
  have hδ_pos : 0 < δ := div_pos hε hK_nn_pos
  let d : ℝ≥0 := (eVarExpNorm p f μ).toNNReal + δ
  have hd_pos : 0 < d := by positivity
  have hf_le_d : eVarExpNorm p f μ ≤ (d : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_le_coe.2 (le_add_of_nonneg_right hδ_pos.le)
  have hint_le1 : ∫⁻ y, (‖f y‖ₑ / (d : ℝ≥0∞)) ^ p y ∂μ ≤ 1 :=
    (eVarExpNorm_le_coe_iff hp_meas.aemeasurable hp_nn hf hd_pos).1 hf_le_d
  have hM_mod : ∫⁻ x, (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x ∂μ ≤
      ENNReal.ofReal K := by
    have h := hmod hp hbdd (fun y ↦ ‖f y‖ₑ / (d : ℝ≥0∞)) (hf.eNorm.div_const _) hint_le1
    simpa only [maximalFunction_div_const μ f hd_pos] using h
  let c' : ℝ≥0 := K_nn * d
  have hc'_pos : 0 < c' := mul_pos hK_nn_pos hd_pos
  have hc'_coe : (c' : ℝ≥0∞) = ENNReal.ofReal K * (d : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hK_pos.le]; dsimp only [c', K_nn]; exact ENNReal.coe_mul _ d
  have hMf_le_c' : eVarExpNorm p Mf μ ≤ (c' : ℝ≥0∞) := by
    rw [eVarExpNorm_le_coe_iff hp_meas.aemeasurable hp_nn hMf_meas hc'_pos]
    have hpt : ∀ x : E, (‖Mf x‖ₑ / (c' : ℝ≥0∞)) ^ p x ≤
        (ENNReal.ofReal K)⁻¹ * (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x := by
      intro x
      have h1 : ‖Mf x‖ₑ ≤ TauCeti.maximalFunction μ f x := by
        simp [Mf, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal_le]
      have h2 : ‖Mf x‖ₑ / (c' : ℝ≥0∞) ≤
          (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) * (ENNReal.ofReal K)⁻¹ := by
        rw [hc'_coe]
        refine (ENNReal.div_le_iff
          (mul_ne_zero (ENNReal.ofReal_pos.2 hK_pos).ne' (ENNReal.coe_ne_zero.2 hd_pos.ne'))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)).2 ?_
        calc ‖Mf x‖ₑ
            ≤ TauCeti.maximalFunction μ f x := h1
          _ = (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) * (d : ℝ≥0∞) :=
              (ENNReal.div_mul_cancel (ENNReal.coe_ne_zero.2 hd_pos.ne') ENNReal.coe_ne_top).symm
          _ = (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) *
                ((ENNReal.ofReal K)⁻¹ * ENNReal.ofReal K * (d : ℝ≥0∞)) := by
              rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK_pos).ne'
                ENNReal.ofReal_ne_top, one_mul]
          _ = (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) * (ENNReal.ofReal K)⁻¹ *
                (ENNReal.ofReal K * (d : ℝ≥0∞)) := by rw [mul_assoc (ENNReal.ofReal K)⁻¹, mul_assoc]
      have hK_inv_le1 : (ENNReal.ofReal K)⁻¹ ≤ 1 :=
        ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 hK_ge1)
      have hpx_ge1 : 1 ≤ p x := hpm.le.trans (hbdd x).1
      have hpx_nn : 0 ≤ p x := zero_le_one.trans hpx_ge1
      calc (‖Mf x‖ₑ / (c' : ℝ≥0∞)) ^ p x
          ≤ ((TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) * (ENNReal.ofReal K)⁻¹) ^ p x :=
            ENNReal.rpow_le_rpow h2 hpx_nn
        _ = (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x * ((ENNReal.ofReal K)⁻¹) ^ p x :=
            ENNReal.mul_rpow_of_nonneg _ _ hpx_nn
        _ ≤ (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x *
              ((ENNReal.ofReal K)⁻¹) ^ (1 : ℝ) := by
            have := ENNReal.rpow_le_rpow_of_exponent_ge hK_inv_le1 hpx_ge1; gcongr
        _ = (ENNReal.ofReal K)⁻¹ * (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x := by
            rw [ENNReal.rpow_one, mul_comm]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hK_pos).ne')]
    calc (ENNReal.ofReal K)⁻¹ * ∫⁻ x, (TauCeti.maximalFunction μ f x / (d : ℝ≥0∞)) ^ p x ∂μ
        ≤ (ENNReal.ofReal K)⁻¹ * ENNReal.ofReal K := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hK_pos).ne' ENNReal.ofReal_ne_top
  refine hMf_le_c'.trans_eq ?_
  rw [hc'_coe, ENNReal.ofReal_eq_coe_nnreal hK_pos.le]
  simp only [d, ENNReal.coe_add, mul_add, ENNReal.coe_toNNReal hfin]
  congr 1; rw [← ENNReal.coe_mul]; congr 1; exact mul_div_cancel₀ ε hK_nn_pos.ne'

private lemma memVarExpLp_and_varExpNorm_maximalFunction_toReal_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] {p : E → ℝ} {f g : E → F} {K : ℝ} (hK_pos : 0 < K)
    (hf : MemVarExpLp p f ν)
    (he : eVarExpNorm p (fun x ↦ (TauCeti.maximalFunction μ g x).toReal) ν ≤
      ENNReal.ofReal K * eVarExpNorm p f ν) :
    MemVarExpLp p (fun x ↦ (TauCeti.maximalFunction μ g x).toReal) ν ∧
      varExpNorm p (fun x ↦ (TauCeti.maximalFunction μ g x).toReal) ν ≤
        K * varExpNorm p f ν := by
  have hlt_top : eVarExpNorm p (fun x ↦ (TauCeti.maximalFunction μ g x).toReal) ν < ∞ :=
    he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eVarExpNorm_lt_top)
  rw [memVarExpLp_iff]
  refine ⟨⟨(TauCeti.measurable_maximalFunction μ g).ennreal_toReal.aestronglyMeasurable,
    hlt_top⟩, ?_⟩
  rw [varExpNorm_def, varExpNorm_def]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eVarExpNorm_lt_top).ne he
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_pos.le] at htoReal

/-- Almost-everywhere finiteness of `maximalFunction μ f` for `f ∈ L^{p(·)}(μ)` when
`p ∈ \mathcal{P}^{\log}(E)` is bounded above and `p⁻ > 1`. -/
theorem ae_maximalFunction_lt_top_of_memPLog
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] {p : E → ℝ}
    (hp : MemPLog p) (hbdd : BddAbove (Set.range p))
    (hpm : 1 < (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal)
    {f : E → F} (hf : MemVarExpLp p f μ) :
    ∀ᵐ x ∂μ, TauCeti.maximalFunction μ f x < ∞ := by
  rw [memPLog_iff, memPLogOn_iff] at hp
  obtain ⟨p_inf_inv, c, hp_with⟩ := hp
  exact ae_maximalFunction_lt_top_of_memPLogOnWith hp_with hpm
    (hp_with.memPLog.essInf_toReal_le_and_le_essSup_toReal hbdd) hf

/-- **Diening's variable-exponent maximal theorem**: for every bounded variable exponent
`p ∈ \mathcal{P}^{\log}(E)` with essential infimum `p⁻ > 1`, there exists a constant `K > 0`
such that for every `f ∈ L^{p(·)}(μ)`, the real-valued Hardy–Littlewood maximal function belongs
to `L^{p(·)}(μ)` and satisfies
`varExpNorm p (fun x ↦ (maximalFunction μ f x).toReal) μ ≤ K * varExpNorm p f μ`. -/
theorem exists_varExpNorm_maximalFunction_le_of_memPLog
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : E → ℝ} (hp : MemPLog p) (hbdd : BddAbove (Set.range p))
    (hpm : 1 < (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Type*} [NormedAddCommGroup F] (f : E → F),
      MemVarExpLp p f μ →
      MemVarExpLp p (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ ∧
        varExpNorm p (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ ≤
          K * varExpNorm p f μ := by
  rw [memPLog_iff, memPLogOn_iff] at hp
  obtain ⟨p_inf_inv, c, hp_with⟩ := hp
  have hbounds := hp_with.memPLog.essInf_toReal_le_and_le_essSup_toReal (μ := μ) hbdd
  have hpP := (hbounds 0).1.trans (hbounds 0).2
  obtain ⟨K, hK_pos, hK⟩ :=
    exists_eVarExpNorm_maximalFunction_le_of_memPLogOnWith μ hpm hpP hp_with.nonneg
  exact ⟨K, hK_pos, fun f hf ↦ memVarExpLp_and_varExpNorm_maximalFunction_toReal_le hK_pos hf
    (hK hp_with hbounds f hf.aestronglyMeasurable)⟩

/-- Membership corollary of Diening's theorem: `f ∈ L^{p(·)}(μ)` implies
`(fun x ↦ (maximalFunction μ f x).toReal) ∈ L^{p(·)}(μ)` whenever `p ∈ \mathcal{P}^{\log}(E)` is
bounded above and `p⁻ > 1`. -/
theorem memVarExpLp_maximalFunction_of_memPLog
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] {p : E → ℝ}
    (hp : MemPLog p) (hbdd : BddAbove (Set.range p))
    (hpm : 1 < (essInf (fun y ↦ ENNReal.ofReal (p y)) μ).toReal)
    {f : E → F} (hf : MemVarExpLp p f μ) :
    MemVarExpLp p (fun x ↦ (TauCeti.maximalFunction μ f x).toReal) μ := by
  obtain ⟨_, _, h⟩ := exists_varExpNorm_maximalFunction_le_of_memPLog μ hp hbdd hpm
  exact (h f hf).1

/-! ### Subdomain Extension Corollary (`Ω ⊆ E`) -/

/-- Subdomain `eVarExpNorm` maximal inequality: for any measurable set `Ω ⊆ E` and exponent
`p ∈ \mathcal{P}^{\log}(Ω)` satisfying `1 < pMinus ≤ p ≤ pPlus` on `Ω`, the ambient
Hardy–Littlewood maximal operator applied to the zero-extension `Ω.indicator f` is bounded on
`L^{p(·)}(μ.restrict Ω)` (taking ambient balls `ball x r` in `E`). -/
theorem exists_eVarExpNorm_maximalFunction_indicator_le_of_memPLogOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {p : E → ℝ} {pMinus pPlus : ℝ}
    (hp : MemPLogOn p Ω) (hpm : 1 < pMinus)
    (hbdd : ∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Type*} [NormedAddCommGroup F] (f : E → F),
      AEStronglyMeasurable f (μ.restrict Ω) →
      eVarExpNorm p (fun x ↦ (TauCeti.maximalFunction μ (Ω.indicator f) x).toReal)
          (μ.restrict Ω) ≤
        ENNReal.ofReal K * eVarExpNorm p f (μ.restrict Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · exact ⟨1, zero_lt_one, fun f _ ↦ by simp [Measure.restrict_empty, eVarExpNorm_zero_measure]⟩
  · rw [memPLogOn_iff] at hp
    obtain ⟨p_inf_inv, c, hp_with⟩ := hp
    obtain ⟨pExt, hp_eq, hpExt_bdd, hpExt_plog⟩ :=
      exists_memPLogOnWith_univ_extension hΩ hp_with hpm.le hbdd
    have hpP : pMinus ≤ pPlus := (hpExt_bdd 0).1.trans (hpExt_bdd 0).2
    obtain ⟨K, hK_pos, hK⟩ := exists_eVarExpNorm_maximalFunction_le_of_memPLogOnWith μ hpm hpP
      (by linarith [hp_with.nonneg] : 0 ≤ 2 * c)
    refine ⟨K, hK_pos, fun {F} _ f hf ↦ ?_⟩
    have hf_ind : AEStronglyMeasurable (Ω.indicator f) μ :=
      (aestronglyMeasurable_indicator_iff hΩ_meas).2 hf
    have hnorm_ind : eVarExpNorm pExt (Ω.indicator f) μ = eVarExpNorm p f (μ.restrict Ω) := by
      rw [eVarExpNorm_def, eVarExpNorm_def]; congr 1; funext d; congr 1; funext hd
      have hint_eq : (∫⁻ x, (‖Ω.indicator f x‖ₑ / (d : ℝ≥0∞)) ^ pExt x ∂μ) =
          ∫⁻ x in Ω, (‖f x‖ₑ / (d : ℝ≥0∞)) ^ p x ∂μ := by
        have hfn : (fun x ↦ (‖Ω.indicator f x‖ₑ / (d : ℝ≥0∞)) ^ pExt x) =
            Ω.indicator (fun x ↦ (‖f x‖ₑ / (d : ℝ≥0∞)) ^ p x) := by
          funext x; by_cases hx : x ∈ Ω
          · simp [Set.indicator_of_mem hx, hp_eq hx]
          · have hpos : 0 < pExt x := (zero_lt_one.trans hpm).trans_le (hpExt_bdd x).1
            simp [hx, ENNReal.zero_rpow_of_pos hpos]
        rw [hfn, lintegral_indicator hΩ_meas]
      rw [hint_eq]
    have hrestr_le : ∀ g : E → ℝ, eVarExpNorm p g (μ.restrict Ω) ≤ eVarExpNorm pExt g μ := by
      intro g; rw [eVarExpNorm_def, eVarExpNorm_def]
      refine le_iInf fun d ↦ le_iInf fun hd ↦ le_iInf fun hint ↦ ?_
      have hint_Ω : ∫⁻ x in Ω, (‖g x‖ₑ / (d : ℝ≥0∞)) ^ p x ∂μ ≤ 1 := by
        have hcongr : ∫⁻ x in Ω, (‖g x‖ₑ / (d : ℝ≥0∞)) ^ p x ∂μ =
            ∫⁻ x in Ω, (‖g x‖ₑ / (d : ℝ≥0∞)) ^ pExt x ∂μ :=
          setLIntegral_congr_fun hΩ_meas (fun x hx ↦ by rw [hp_eq hx])
        exact (hcongr.trans_le (setLIntegral_le_lintegral _ _)).trans hint
      exact iInf_le_of_le d (iInf_le_of_le hd (iInf_le _ hint_Ω))
    calc eVarExpNorm p (fun x ↦ (TauCeti.maximalFunction μ (Ω.indicator f) x).toReal)
            (μ.restrict Ω)
        ≤ eVarExpNorm pExt (fun x ↦ (TauCeti.maximalFunction μ (Ω.indicator f) x).toReal) μ :=
          hrestr_le _
      _ ≤ ENNReal.ofReal K * eVarExpNorm pExt (Ω.indicator f) μ :=
          hK hpExt_plog hpExt_bdd (Ω.indicator f) hf_ind
      _ = ENNReal.ofReal K * eVarExpNorm p f (μ.restrict Ω) := by rw [hnorm_ind]

/-- Subdomain `MemVarExpLp` and `varExpNorm` corollary of Diening's maximal theorem on any
measurable subset `Ω ⊆ E` (for the ambient Hardy–Littlewood maximal function of `Ω.indicator f`).
-/
theorem exists_varExpNorm_maximalFunction_indicator_le_of_memPLogOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {p : E → ℝ} {pMinus pPlus : ℝ}
    (hp : MemPLogOn p Ω) (hpm : 1 < pMinus)
    (hbdd : ∀ x ∈ Ω, pMinus ≤ p x ∧ p x ≤ pPlus) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Type*} [NormedAddCommGroup F] (f : E → F),
      MemVarExpLp p f (μ.restrict Ω) →
      MemVarExpLp p (fun x ↦ (TauCeti.maximalFunction μ (Ω.indicator f) x).toReal)
          (μ.restrict Ω) ∧
        varExpNorm p (fun x ↦ (TauCeti.maximalFunction μ (Ω.indicator f) x).toReal)
            (μ.restrict Ω) ≤
          K * varExpNorm p f (μ.restrict Ω) := by
  obtain ⟨K, hK_pos, hK⟩ :=
    exists_eVarExpNorm_maximalFunction_indicator_le_of_memPLogOn μ hΩ_meas hp hpm hbdd
  exact ⟨K, hK_pos, fun f hf ↦
    memVarExpLp_and_varExpNorm_maximalFunction_toReal_le (g := Ω.indicator f) hK_pos hf
      (hK f hf.aestronglyMeasurable)⟩

end DieningMaximal

/-! ### Concrete Non-Vacuity Witness on `ℝ` -/

section Witnesses

/-- Concrete non-vacuity witness on `ℝ`: for the smooth $\mathcal{P}^{\log}$ exponent
`p(x) = 2 + (1 + ‖x‖ ^ 2)⁻¹` and `f = \mathbf{1}_{[0, 1]}`, both `f` and its Hardy–Littlewood
maximal function belong to `L^{p(·)}(ℝ)` with strictly positive Luxemburg norm. -/
theorem memVarExpLp_maximalFunction_two_add_inv_one_add_sq_real :
    let p : ℝ → ℝ := fun x ↦ 2 + (1 + ‖x‖ ^ 2)⁻¹
    let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    MemVarExpLp p f volume ∧
      MemVarExpLp p (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) volume ∧
      0 < varExpNorm p (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) volume := by
  intro p f
  have hp : MemPLog p := memPLog_two_add_inv_one_add_sq
  have hp_ge2 : ∀ x : ℝ, 2 ≤ p x := fun x ↦ by
    have hinv : 0 < (1 + |x| ^ 2)⁻¹ := inv_pos.2 (by positivity)
    dsimp [p]; linarith
  have hp_le3 : ∀ x : ℝ, p x ≤ 3 := fun x ↦ by
    have hinv : (1 + |x| ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    dsimp [p]; linarith
  have hbdd : BddAbove (Set.range p) := ⟨3, by rintro _ ⟨x, rfl⟩; exact hp_le3 x⟩
  have hpm : 1 < (essInf (fun y ↦ ENNReal.ofReal (p y)) (volume : Measure ℝ)).toReal := by
    have h2 : (2 : ℝ≥0∞) ≤ essInf (fun y ↦ ENNReal.ofReal (p y)) (volume : Measure ℝ) :=
      le_essInf_of_ae_le 2 (.of_forall fun y ↦ by
        simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (hp_ge2 y))
    have htop : essInf (fun y ↦ ENNReal.ofReal (p y)) (volume : Measure ℝ) ≠ ⊤ := by
      intro h; have := (hp.essInf_toReal_le (μ := volume) 0).1
      rw [h, ENNReal.toReal_top] at this; linarith
    have h2_le := ENNReal.toReal_mono htop h2
    simp only [ENNReal.toReal_ofNat] at h2_le; linarith
  have hf_meas : AEStronglyMeasurable f volume :=
    (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  have hf_mem : MemVarExpLp p f volume := by
    rw [memVarExpLp_iff]
    refine ⟨hf_meas, eVarExpNorm_lt_top_of_varExpModular_lt_top
      (.of_forall fun x ↦ by linarith [hp_ge2 x]) ?_⟩
    rw [varExpModular_def]
    have hfn : (fun x : ℝ ↦ ‖f x‖ₑ ^ p x) =
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [f, hx]
      · simp [f, hx]; linarith [hp_ge2 x]
    rw [hfn, lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hMf_mem : MemVarExpLp p (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) volume :=
    memVarExpLp_maximalFunction_of_memPLog hp hbdd hpm hf_mem
  refine ⟨hf_mem, hMf_mem, ?_⟩
  let Mf : ℝ → ℝ := fun x ↦ (TauCeti.maximalFunction volume f x).toReal
  refine lt_of_le_of_ne (varExpNorm_nonneg p Mf volume) (fun h0 ↦ ?_)
  have he0 : eVarExpNorm p Mf volume = 0 := by
    rw [varExpNorm_def] at h0
    exact (ENNReal.toReal_eq_zero_iff _).1 h0.symm |>.resolve_right hMf_mem.eVarExpNorm_lt_top.ne
  have hae0 : Mf =ᵐ[volume] 0 :=
    (eVarExpNorm_eq_zero_iff_ae_eq_zero hp.continuous.measurable.aemeasurable
      (.of_forall fun x ↦ by linarith [hp_ge2 x]) hMf_mem.aestronglyMeasurable).1 he0
  have hpos_on : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ Mf x := by
    intro x hx
    have hM_le1 : TauCeti.maximalFunction volume f x ≤ 1 :=
      (TauCeti.maximalFunction_le_eLpNormEssSup volume f x).trans
        (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun y ↦ by
          by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, hy]))
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ ball x 2 := fun y hy ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, hy.1, hx.2, hy.2], by linarith [hx.1, hy.1, hx.2, hy.2]⟩
    have havg : ENNReal.ofReal (1 / 4 : ℝ) ≤ TauCeti.maximalFunction volume f x := by
      refine le_trans ?_ (TauCeti.setLAverage_le_maximalFunction volume f x two_pos)
      rw [setLAverage_eq, Real.volume_ball]
      have hint_ge : (1 : ℝ≥0∞) ≤ ∫⁻ y in ball x 2, ‖f y‖ₑ ∂volume := by
        have h1 : (1 : ℝ≥0∞) = ∫⁻ y in Set.Icc (0 : ℝ) 1, ‖f y‖ₑ ∂volume := by
          have hcongr : ∫⁻ y in Set.Icc (0 : ℝ) 1, ‖f y‖ₑ ∂volume =
              ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by simp [f, Set.indicator_of_mem hy]
          rw [hcongr, setLIntegral_one, Real.volume_Icc]; norm_num
        exact h1 ▸ lintegral_mono_set hsub
      have hdiv : ENNReal.ofReal (1 / 4 : ℝ) = 1 / ENNReal.ofReal (2 * 2) := by
        rw [show (1 / 4 : ℝ) = (2 * 2)⁻¹ by norm_num, one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
      rw [hdiv]; exact ENNReal.div_le_div_right hint_ge _
    have htr := ENNReal.toReal_mono (lt_of_le_of_lt hM_le1 ENNReal.one_lt_top).ne havg
    rwa [ENNReal.toReal_ofReal (by norm_num)] at htr
  have hnull : volume (Set.Icc (0 : ℝ) 1) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae0)
    change Mf x ≠ 0; linarith [hpos_on x hx]
  rw [Real.volume_Icc] at hnull; norm_num at hnull

end Witnesses

end MeasureTheory
