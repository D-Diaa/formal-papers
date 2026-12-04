module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Real-Valued Hölder Equality and Weighted Power-Mean Inequalities

This module develops real-valued Bochner and interval-integral forms of Hölder's inequality, its
complete equality characterization (both signed and nonnegative proportionality forms), and the
weighted $L^1$–$L^q$ power-mean inequality for all $q \ge 1$ (handling $q = 1$ and $q > 1$
uniformly), together with non-vacuity and sharpness witnesses on $[0, 1]$.

## Main declarations

- `MeasureTheory.integrable_abs_mul_of_integrable_rpow`,
  `MeasureTheory.integrable_mul_of_integrable_rpow`:
  integrability of $|f \cdot g|$ and $f \cdot g$ from $|f|^p, |g|^q \in L^1(\mu)$ for conjugate
  exponents $p, q$.
- `MeasureTheory.integral_abs_mul_le_rpow_mul_rpow`,
  `MeasureTheory.abs_integral_mul_le_rpow_mul_rpow`:
  real-valued Bochner Hölder inequalities.
- `MeasureTheory.integral_abs_mul_eq_rpow_mul_rpow_iff_nonneg`,
  `MeasureTheory.integral_abs_mul_eq_rpow_mul_rpow_iff`:
  necessary and sufficient proportionality conditions for equality in real Bochner Hölder.
- `MeasureTheory.integrable_mul_abs_of_integrable_mul_rpow`,
  `MeasureTheory.integral_mul_abs_le_weighted_power_mean`,
  `MeasureTheory.abs_integral_mul_le_weighted_power_mean`:
  integrability and weighted $L^1$–$L^q$ power-mean bounds for $q \ge 1$.
- `intervalIntegral.intervalIntegrable_abs_mul_of_rpow`,
  `intervalIntegral.intervalIntegrable_mul_of_rpow`,
  `intervalIntegral.integral_abs_mul_le_rpow_mul_rpow`,
  `intervalIntegral.abs_integral_mul_le_rpow_mul_rpow`,
  `intervalIntegral.integral_abs_mul_eq_rpow_mul_rpow_iff`,
  `intervalIntegral.integral_abs_mul_eq_rpow_mul_rpow_iff_Icc`:
  real interval-integral Hölder inequalities and equality characterizations on $(a, b]$ and
  $[a, b]$.
- `intervalIntegral.integral_mul_abs_le_weighted_power_mean`,
  `intervalIntegral.abs_integral_mul_le_weighted_power_mean`:
  real interval-integral weighted power-mean bounds for nonnegative and signed weights.
- `intervalIntegral.holder_eq_witness_id_Icc`,
  `intervalIntegral.holder_lt_witness_id_one_Icc`,
  `intervalIntegral.holder_zero_coeff_necessity_witness`,
  `intervalIntegral.weighted_power_mean_eq_witness_const`,
  `intervalIntegral.weighted_power_mean_lt_witness_id`:
  non-vacuity, strict inequality, and sharpness witnesses on $[0, 1]$.
-/

@[expose] public section

open Filter Set
open scoped ENNReal

/-! ### Part 1: General measure spaces -/

namespace MeasureTheory

section GeneralHolder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {f g : α → ℝ} {p q : ℝ}

/-- Helper converting a real Bochner integral of `|f x| ^ r` to the `toReal` of its `ℝ≥0∞`
Lebesgue integral. -/
private lemma integral_abs_rpow_eq_toReal_lintegral {r : ℝ} (hr : 0 ≤ r)
    (hf : AEStronglyMeasurable f μ) :
    ∫ x, |f x| ^ r ∂μ = (∫⁻ x, ENNReal.ofReal |f x| ^ r ∂μ).toReal := by
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| ^ r) μ :=
    ((continuous_abs.comp_aestronglyMeasurable hf).aemeasurable.pow_const r).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ by positivity) hmeas]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hr).symm

/-- Helper showing that `Integrable (fun x ↦ |f x| ^ r) μ` gives finite `ℝ≥0∞` `L^r` integral. -/
private lemma lintegral_ofReal_abs_rpow_ne_top {r : ℝ} (hr : 0 ≤ r)
    (hfr : Integrable (fun x ↦ |f x| ^ r) μ) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ r ∂μ ≠ ⊤ := by
  have hlt := hfr.hasFiniteIntegral
  refine ne_of_lt ?_
  calc
    ∫⁻ x, ENNReal.ofReal |f x| ^ r ∂μ
        = ∫⁻ x, ‖|f x| ^ r‖ₑ ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hr,
            Real.eNorm_eq_ofReal (by positivity)]
    _ < ⊤ := hlt

/-- Helper converting the Bochner integral of `|f x * g x|` to the `toReal` of the `ℝ≥0∞`
product Lebesgue integral. -/
private lemma integral_abs_mul_eq_toReal_lintegral
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫ x, |f x * g x| ∂μ =
      (∫⁻ x, ((fun y ↦ ENNReal.ofReal |f y|) * (fun y ↦ ENNReal.ofReal |g y|)) x ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ abs_nonneg _)
    (continuous_abs.comp_aestronglyMeasurable (hf.fun_mul hg))]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, abs_mul, ENNReal.ofReal_mul (abs_nonneg (f x))]

/-- If `f` and `g` are a.e. strongly measurable with `|f| ^ p` and `|g| ^ q` integrable for
conjugate exponents `p` and `q`, then `|f * g|` is integrable. -/
theorem integrable_abs_mul_of_integrable_rpow (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ) :
    Integrable (fun x ↦ |f x * g x|) μ := by
  refine ((hfp.div_const p).add (hgq.div_const q)).mono'
    (continuous_abs.comp_aestronglyMeasurable (hf.mul hg)) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
  exact Real.young_inequality_of_nonneg (abs_nonneg (f x)) (abs_nonneg (g x)) hpq

/-- If `f` and `g` are a.e. strongly measurable with `|f| ^ p` and `|g| ^ q` integrable for
conjugate exponents `p` and `q`, then `f * g` is integrable. -/
theorem integrable_mul_of_integrable_rpow (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (integrable_abs_mul_of_integrable_rpow hpq hf hg hfp hgq).mono' (hf.mul hg) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]

/-- Real-valued Bochner Hölder inequality for `|f * g|`: for conjugate exponents `p` and `q`,
`∫ |f * g| ∂μ ≤ (∫ |f| ^ p ∂μ) ^ (1 / p) * (∫ |g| ^ q ∂μ) ^ (1 / q)`. -/
theorem integral_abs_mul_le_rpow_mul_rpow (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ) :
    ∫ x, |f x * g x| ∂μ ≤
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  rw [integral_abs_mul_eq_toReal_lintegral hf hg,
    integral_abs_rpow_eq_toReal_lintegral hpq.nonneg hf,
    integral_abs_rpow_eq_toReal_lintegral hpq.symm.nonneg hg,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  have hf_top := lintegral_ofReal_abs_rpow_ne_top hpq.nonneg hfp
  have hg_top := lintegral_ofReal_abs_rpow_ne_top hpq.symm.nonneg hgq
  refine ENNReal.toReal_mono ?_ ?_
  · exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hg_top)
  · exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      ((continuous_abs.comp_aestronglyMeasurable hf).aemeasurable.ennreal_ofReal)
      ((continuous_abs.comp_aestronglyMeasurable hg).aemeasurable.ennreal_ofReal)

/-- Real-valued Bochner Hölder inequality for `|∫ f * g ∂μ|`: for conjugate exponents `p` and `q`,
`|∫ f * g ∂μ| ≤ (∫ |f| ^ p ∂μ) ^ (1 / p) * (∫ |g| ^ q ∂μ) ^ (1 / q)`. -/
theorem abs_integral_mul_le_rpow_mul_rpow (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) :=
  (abs_integral_le_integral_abs (f := fun x ↦ f x * g x)).trans
    (integral_abs_mul_le_rpow_mul_rpow hpq hf hg hfp hgq)

/-- Helper extracting `f = 0` a.e. from `∫ |f| ^ r ∂μ = 0`. -/
private lemma ae_eq_zero_of_integral_abs_rpow_eq_zero {r : ℝ}
    (hfr : Integrable (fun x ↦ |f x| ^ r) μ) (h0 : ∫ x, |f x| ^ r ∂μ = 0) :
    ∀ᵐ x ∂μ, f x = 0 := by
  have hae : ∀ᵐ x ∂μ, |f x| ^ r = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hfr).1 h0
  filter_upwards [hae] with x hx
  by_contra hne
  exact (Real.rpow_pos_of_pos (abs_pos.2 hne) r).ne' hx

/-- Equality characterization in real Bochner Hölder's inequality with nonnegative proportionality
constants: equality holds if and only if there exist `A ≥ 0`, `B ≥ 0`, not both zero, such that
`A * |f x| ^ p = B * |g x| ^ q` for `μ`-almost every `x`. -/
theorem integral_abs_mul_eq_rpow_mul_rpow_iff_nonneg (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ) :
    ∫ x, |f x * g x| ∂μ =
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) ↔
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (A, B) ≠ (0, 0) ∧
      ∀ᵐ x ∂μ, A * |f x| ^ p = B * |g x| ^ q := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  set If := ∫ x, |f x| ^ p ∂μ
  set Ig := ∫ x, |g x| ^ q ∂μ
  have hIf_nn : 0 ≤ If := integral_nonneg fun x ↦ by positivity
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun x ↦ by positivity
  by_cases hIf0 : If = 0
  · have hfx0 := ae_eq_zero_of_integral_abs_rpow_eq_zero hfp hIf0
    have hlhs : ∫ x, |f x * g x| ∂μ = 0 :=
      integral_eq_zero_of_ae (hfx0.mono fun x hx ↦ by simp [hx])
    have hrhs : If ^ (1 / p) * Ig ^ (1 / q) = 0 := by
      rw [hIf0, Real.zero_rpow (by positivity), zero_mul]
    rw [hlhs, hrhs]
    refine ⟨fun _ ↦ ⟨1, 0, zero_le_one, le_rfl, by simp, ?_⟩, fun _ ↦ rfl⟩
    exact hfx0.mono fun x hx ↦ by simp [hx, Real.zero_rpow hp_pos.ne']
  by_cases hIg0 : Ig = 0
  · have hgx0 := ae_eq_zero_of_integral_abs_rpow_eq_zero hgq hIg0
    have hlhs : ∫ x, |f x * g x| ∂μ = 0 :=
      integral_eq_zero_of_ae (hgx0.mono fun x hx ↦ by simp [hx])
    have hrhs : If ^ (1 / p) * Ig ^ (1 / q) = 0 := by
      rw [hIg0, Real.zero_rpow (by positivity), mul_zero]
    rw [hlhs, hrhs]
    refine ⟨fun _ ↦ ⟨0, 1, le_rfl, zero_le_one, by simp, ?_⟩, fun _ ↦ rfl⟩
    exact hgx0.mono fun x hx ↦ by simp [hx, Real.zero_rpow hq_pos.ne']
  have hIf_pos : 0 < If := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
  have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg_nn (Ne.symm hIg0)
  let F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  let G : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |g x|
  have hF_meas : AEMeasurable F μ :=
    (continuous_abs.comp_aestronglyMeasurable hf).aemeasurable.ennreal_ofReal
  have hG_meas : AEMeasurable G μ :=
    (continuous_abs.comp_aestronglyMeasurable hg).aemeasurable.ennreal_ofReal
  have hF_top : ∫⁻ x, F x ^ p ∂μ ≠ ⊤ := lintegral_ofReal_abs_rpow_ne_top hpq.nonneg hfp
  have hG_top : ∫⁻ x, G x ^ q ∂μ ≠ ⊤ := lintegral_ofReal_abs_rpow_ne_top hpq.symm.nonneg hgq
  have hIf_eq : If = (∫⁻ x, F x ^ p ∂μ).toReal :=
    integral_abs_rpow_eq_toReal_lintegral hpq.nonneg hf
  have hIg_eq : Ig = (∫⁻ x, G x ^ q ∂μ).toReal :=
    integral_abs_rpow_eq_toReal_lintegral hpq.symm.nonneg hg
  have hF_nz : ∫⁻ x, F x ^ p ∂μ ≠ 0 := by
    intro h0
    exact hIf0 (by rw [hIf_eq, h0, ENNReal.toReal_zero])
  have hG_nz : ∫⁻ x, G x ^ q ∂μ ≠ 0 := by
    intro h0
    exact hIg0 (by rw [hIg_eq, h0, ENNReal.toReal_zero])
  have hFG_top : ∫⁻ x, (F * G) x ∂μ ≠ ⊤ := by
    have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas hG_meas
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hF_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hG_top)
  have hrhs_top : (∫⁻ x, F x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, G x ^ q ∂μ) ^ (1 / q) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hF_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hG_top)
  have h_eq_iff :
      ∫ x, |f x * g x| ∂μ = If ^ (1 / p) * Ig ^ (1 / q) ↔
      (∫⁻ x, F x ^ p ∂μ)⁻¹ • F ^ p =ᵐ[μ] (∫⁻ x, G x ^ q ∂μ)⁻¹ • G ^ q := by
    rw [integral_abs_mul_eq_toReal_lintegral hf hg, hIf_eq, hIg_eq,
      ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul,
      ENNReal.toReal_eq_toReal_iff' hFG_top hrhs_top]
    exact ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hpq
      hF_meas hG_meas hF_top hG_top hF_nz hG_nz
  rw [h_eq_iff]
  constructor
  · intro hae
    refine ⟨If⁻¹, Ig⁻¹, by positivity, by positivity, ?_, ?_⟩
    · intro hpair
      have hA0 : If⁻¹ = 0 := congrArg Prod.fst hpair
      exact (inv_pos.2 hIf_pos).ne' hA0
    · filter_upwards [hae] with x hx
      have hx' := congrArg ENNReal.toReal hx
      simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, ENNReal.toReal_mul,
        ENNReal.toReal_inv, F, G] at hx'
      rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
        ← hIf_eq, ← hIg_eq] at hx'
      exact hx'
  · rintro ⟨A, B, hA, hB, hAB, hae⟩
    have hint : A * If = B * Ig := by
      calc
        A * If = ∫ x, A * |f x| ^ p ∂μ := (integral_const_mul A _).symm
        _ = ∫ x, B * |g x| ^ q ∂μ := integral_congr_ae hae
        _ = B * Ig := integral_const_mul B _
    have hA_ne : A ≠ 0 := by
      intro hA0
      have hB0 : B = 0 := by
        rw [hA0, zero_mul] at hint
        exact (mul_eq_zero.1 hint.symm).resolve_right hIg0
      exact hAB (Prod.ext hA0 hB0)
    have hB_ne : B ≠ 0 := by
      intro hB0
      have hA0 : A = 0 := by
        rw [hB0, zero_mul] at hint
        exact (mul_eq_zero.1 hint).resolve_right hIf0
      exact hAB (Prod.ext hA0 hB0)
    have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA_ne)
    have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB_ne)
    filter_upwards [hae] with x hx
    have hreal : If⁻¹ * |f x| ^ p = Ig⁻¹ * |g x| ^ q := by
      calc
        If⁻¹ * |f x| ^ p = (A * If)⁻¹ * (A * |f x| ^ p) := by field_simp [hA_pos.ne', hIf_pos.ne']
        _ = (B * Ig)⁻¹ * (B * |g x| ^ q) := by rw [hint, hx]
        _ = Ig⁻¹ * |g x| ^ q := by field_simp [hB_pos.ne', hIg_pos.ne']
    have hofReal := congrArg ENNReal.ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hIf_pos, ENNReal.ofReal_inv_of_pos hIg_pos,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpq.nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpq.symm.nonneg,
      hIf_eq, hIg_eq, ENNReal.ofReal_toReal hF_top, ENNReal.ofReal_toReal hG_top] at hofReal
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, F, G] using hofReal

/-- Equality characterization in real Bochner Hölder's inequality: equality holds if and only if
there exist `A, B : ℝ`, not both zero, such that `A * |f x| ^ p = B * |g x| ^ q` for
`μ`-almost every `x`. -/
theorem integral_abs_mul_eq_rpow_mul_rpow_iff (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : Integrable (fun x ↦ |f x| ^ p) μ) (hgq : Integrable (fun x ↦ |g x| ^ q) μ) :
    ∫ x, |f x * g x| ∂μ =
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) ↔
    ∃ A B : ℝ, (A, B) ≠ (0, 0) ∧ ∀ᵐ x ∂μ, A * |f x| ^ p = B * |g x| ^ q := by
  rw [integral_abs_mul_eq_rpow_mul_rpow_iff_nonneg hpq hf hg hfp hgq]
  constructor
  · rintro ⟨A, B, _, _, hAB, hae⟩
    exact ⟨A, B, hAB, hae⟩
  · rintro ⟨A, B, hAB, hae⟩
    rcases le_total 0 A with hA | hA <;> rcases le_total 0 B with hB | hB
    · exact ⟨A, B, hA, hB, hAB, hae⟩
    · rcases eq_or_lt_of_le hA with rfl | hApos
      · exact ⟨0, -B, le_rfl, neg_nonneg.2 hB,
          fun h ↦ hAB (Prod.ext rfl (neg_eq_zero.1 (congrArg Prod.snd h))),
          hae.mono fun x hx ↦ by linarith⟩
      · refine ⟨1, 0, zero_le_one, le_rfl, by simp, ?_⟩
        filter_upwards [hae] with x hx
        have h1 : 0 ≤ A * |f x| ^ p := by positivity
        have h2 : B * |g x| ^ q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB (by positivity)
        have h3 : A * |f x| ^ p = 0 := le_antisymm (hx.le.trans h2) h1
        have h4 : |f x| ^ p = 0 := (mul_eq_zero.1 h3).resolve_left hApos.ne'
        simp [h4]
    · rcases eq_or_lt_of_le hB with rfl | hBpos
      · exact ⟨-A, 0, neg_nonneg.2 hA, le_rfl,
          fun h ↦ hAB (Prod.ext (neg_eq_zero.1 (congrArg Prod.fst h)) rfl),
          hae.mono fun x hx ↦ by linarith⟩
      · refine ⟨0, 1, le_rfl, zero_le_one, by simp, ?_⟩
        filter_upwards [hae] with x hx
        have h1 : A * |f x| ^ p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (by positivity)
        have h2 : 0 ≤ B * |g x| ^ q := by positivity
        have h3 : B * |g x| ^ q = 0 := le_antisymm (hx.symm.le.trans h1) h2
        have h4 : |g x| ^ q = 0 := (mul_eq_zero.1 h3).resolve_left hBpos.ne'
        simp [h4]
    · refine ⟨-A, -B, neg_nonneg.2 hA, neg_nonneg.2 hB, ?_, ?_⟩
      · intro h
        exact hAB (Prod.ext (neg_eq_zero.1 (congrArg Prod.fst h))
          (neg_eq_zero.1 (congrArg Prod.snd h)))
      · filter_upwards [hae] with x hx
        linarith

end GeneralHolder

section WeightedPowerMean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {w h : α → ℝ} {q : ℝ}

/-- Helper decomposing a nonnegative weight `w` and function `|h|` into conjugate Hölder factors
when `1 < q`. -/
private lemma ae_rpow_factor_identities {p : ℝ} (hpq : p.HolderConjugate q)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) :
    (∀ᵐ x ∂μ, |w x ^ (1 / p)| ^ p = w x) ∧
    (∀ᵐ x ∂μ, |w x ^ (1 / q) * (|h x|)| ^ q = w x * |h x| ^ q) ∧
    (∀ᵐ x ∂μ, |(w x ^ (1 / p)) * (w x ^ (1 / q) * (|h x|))| = w x * |h x|) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hw] with x hwx
    rw [abs_of_nonneg (Real.rpow_nonneg hwx _), ← Real.rpow_mul hwx,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  · filter_upwards [hw] with x hwx
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hwx _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg hwx _) (abs_nonneg _), ← Real.rpow_mul hwx,
      one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  · filter_upwards [hw] with x hwx
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hwx _)
      (mul_nonneg (Real.rpow_nonneg hwx _) (abs_nonneg _))), ← mul_assoc]
    rcases eq_or_lt_of_le hwx with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul, zero_mul]
    · rw [← Real.rpow_add hpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]

/-- Integrability of `w * |h|` from `w ≥ 0` a.e., `w ∈ L^1(μ)`, and `w * |h| ^ q ∈ L^1(μ)`
for `q ≥ 1`. -/
theorem integrable_mul_abs_of_integrable_mul_rpow (hq : 1 ≤ q)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hw_int : Integrable w μ)
    (hh_meas : AEStronglyMeasurable h μ)
    (hwh_int : Integrable (fun x ↦ w x * |h x| ^ q) μ) :
    Integrable (fun x ↦ w x * |h x|) μ := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · simpa only [Real.rpow_one] using hwh_int
  · let p := q.conjExponent
    have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq_lt).symm
    obtain ⟨hf_ae, hg_ae, hfg_ae⟩ := ae_rpow_factor_identities (h := h) hpq hw
    have hf_meas : AEStronglyMeasurable (fun x ↦ w x ^ (1 / p)) μ :=
      (hw_int.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable (fun x ↦ w x ^ (1 / q) * |h x|) μ :=
      (hw_int.aestronglyMeasurable.aemeasurable.pow_const (1 / q)).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable hh_meas)
    have hfp : Integrable (fun x ↦ |w x ^ (1 / p)| ^ p) μ :=
      hw_int.congr (hf_ae.mono fun x hx ↦ hx.symm)
    have hgq : Integrable (fun x ↦ |w x ^ (1 / q) * (|h x|)| ^ q) μ :=
      hwh_int.congr (hg_ae.mono fun x hx ↦ hx.symm)
    exact (integrable_abs_mul_of_integrable_rpow hpq hf_meas hg_meas hfp hgq).congr hfg_ae

/-- Weighted `L^1`–`L^q` power-mean inequality for `q ≥ 1` and a nonnegative weight `w`:
`∫ w * |h| ∂μ ≤ (∫ w ∂μ) ^ (1 - 1 / q) * (∫ w * |h| ^ q ∂μ) ^ (1 / q)`. -/
theorem integral_mul_abs_le_weighted_power_mean (hq : 1 ≤ q)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hw_int : Integrable w μ)
    (hh_meas : AEStronglyMeasurable h μ)
    (hwh_int : Integrable (fun x ↦ w x * |h x| ^ q) μ) :
    ∫ x, w x * |h x| ∂μ ≤
      (∫ x, w x ∂μ) ^ (1 - 1 / q) * (∫ x, w x * |h x| ^ q ∂μ) ^ (1 / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · simp only [div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, le_rfl]
  · let p := q.conjExponent
    have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq_lt).symm
    have h1p : 1 / p = 1 - 1 / q := by
      have hsum : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
      linarith
    obtain ⟨hf_ae, hg_ae, hfg_ae⟩ := ae_rpow_factor_identities (h := h) hpq hw
    have hf_meas : AEStronglyMeasurable (fun x ↦ w x ^ (1 / p)) μ :=
      (hw_int.aestronglyMeasurable.aemeasurable.pow_const (1 / p)).aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable (fun x ↦ w x ^ (1 / q) * |h x|) μ :=
      (hw_int.aestronglyMeasurable.aemeasurable.pow_const (1 / q)).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable hh_meas)
    have hfp : Integrable (fun x ↦ |w x ^ (1 / p)| ^ p) μ :=
      hw_int.congr (hf_ae.mono fun x hx ↦ hx.symm)
    have hgq : Integrable (fun x ↦ |w x ^ (1 / q) * (|h x|)| ^ q) μ :=
      hwh_int.congr (hg_ae.mono fun x hx ↦ hx.symm)
    have hhold := integral_abs_mul_le_rpow_mul_rpow hpq hf_meas hg_meas hfp hgq
    rw [integral_congr_ae hfg_ae, integral_congr_ae hf_ae, integral_congr_ae hg_ae, h1p] at hhold
    exact hhold

/-- Weighted `L^1`–`L^q` power-mean inequality for `q ≥ 1` and an arbitrary signed weight `w`:
`|∫ w * h ∂μ| ≤ (∫ |w| ∂μ) ^ (1 - 1 / q) * (∫ |w| * |h| ^ q ∂μ) ^ (1 / q)`. -/
theorem abs_integral_mul_le_weighted_power_mean (hq : 1 ≤ q)
    (hw_int : Integrable w μ) (hh_meas : AEStronglyMeasurable h μ)
    (hwh_int : Integrable (fun x ↦ |w x| * |h x| ^ q) μ) :
    |∫ x, w x * h x ∂μ| ≤
      (∫ x, |w x| ∂μ) ^ (1 - 1 / q) * (∫ x, |w x| * |h x| ^ q ∂μ) ^ (1 / q) := by
  calc
    |∫ x, w x * h x ∂μ| ≤ ∫ x, |w x * h x| ∂μ :=
      abs_integral_le_integral_abs (f := fun x ↦ w x * h x)
    _ = ∫ x, |w x| * |h x| ∂μ := by simp_rw [abs_mul]
    _ ≤ (∫ x, |w x| ∂μ) ^ (1 - 1 / q) * (∫ x, |w x| * |h x| ^ q ∂μ) ^ (1 / q) :=
      integral_mul_abs_le_weighted_power_mean hq
        (Eventually.of_forall fun x ↦ abs_nonneg (w x)) hw_int.abs hh_meas hwh_int

end WeightedPowerMean

end MeasureTheory

/-! ### Part 2: Real interval-integral specializations -/

namespace intervalIntegral

open MeasureTheory

section IntervalHolder

variable {μ : Measure ℝ} {a b : ℝ} {f g w h : ℝ → ℝ} {p q : ℝ}

/-- If `a ≤ b` and `|f| ^ p`, `|g| ^ q` are interval-integrable on `a..b` for conjugate exponents
`p` and `q`, then `|f * g|` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_abs_mul_of_rpow (hab : a ≤ b) (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f (μ.restrict (Ioc a b)))
    (hg : AEStronglyMeasurable g (μ.restrict (Ioc a b)))
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) μ a b)
    (hgq : IntervalIntegrable (fun x ↦ |g x| ^ q) μ a b) :
    IntervalIntegrable (fun x ↦ |f x * g x|) μ a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 <|
    MeasureTheory.integrable_abs_mul_of_integrable_rpow hpq hf hg hfp.1 hgq.1

/-- If `a ≤ b` and `|f| ^ p`, `|g| ^ q` are interval-integrable on `a..b` for conjugate exponents
`p` and `q`, then `f * g` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_mul_of_rpow (hab : a ≤ b) (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f (μ.restrict (Ioc a b)))
    (hg : AEStronglyMeasurable g (μ.restrict (Ioc a b)))
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) μ a b)
    (hgq : IntervalIntegrable (fun x ↦ |g x| ^ q) μ a b) :
    IntervalIntegrable (fun x ↦ f x * g x) μ a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 <|
    MeasureTheory.integrable_mul_of_integrable_rpow hpq hf hg hfp.1 hgq.1

/-- Real interval-integral Hölder inequality for `|f * g|` on `a..b` (`a ≤ b`). -/
theorem integral_abs_mul_le_rpow_mul_rpow (hab : a ≤ b) (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f (μ.restrict (Ioc a b)))
    (hg : AEStronglyMeasurable g (μ.restrict (Ioc a b)))
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) μ a b)
    (hgq : IntervalIntegrable (fun x ↦ |g x| ^ q) μ a b) :
    ∫ x in a..b, |f x * g x| ∂μ ≤
      (∫ x in a..b, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x in a..b, |g x| ^ q ∂μ) ^ (1 / q) := by
  simp only [integral_of_le hab]
  exact MeasureTheory.integral_abs_mul_le_rpow_mul_rpow hpq hf hg hfp.1 hgq.1

/-- Real interval-integral Hölder inequality for `|∫ x in a..b, f x * g x ∂μ|` (`a ≤ b`). -/
theorem abs_integral_mul_le_rpow_mul_rpow (hab : a ≤ b) (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f (μ.restrict (Ioc a b)))
    (hg : AEStronglyMeasurable g (μ.restrict (Ioc a b)))
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) μ a b)
    (hgq : IntervalIntegrable (fun x ↦ |g x| ^ q) μ a b) :
    |∫ x in a..b, f x * g x ∂μ| ≤
      (∫ x in a..b, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x in a..b, |g x| ^ q ∂μ) ^ (1 / q) := by
  simp only [integral_of_le hab]
  exact MeasureTheory.abs_integral_mul_le_rpow_mul_rpow hpq hf hg hfp.1 hgq.1

/-- Equality characterization in real interval-integral Hölder's inequality on `Ioc a b`. -/
theorem integral_abs_mul_eq_rpow_mul_rpow_iff (hab : a ≤ b) (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f (μ.restrict (Ioc a b)))
    (hg : AEStronglyMeasurable g (μ.restrict (Ioc a b)))
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) μ a b)
    (hgq : IntervalIntegrable (fun x ↦ |g x| ^ q) μ a b) :
    ∫ x in a..b, |f x * g x| ∂μ =
      (∫ x in a..b, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x in a..b, |g x| ^ q ∂μ) ^ (1 / q) ↔
    ∃ A B : ℝ, (A, B) ≠ (0, 0) ∧
      ∀ᵐ x ∂(μ.restrict (Ioc a b)), A * |f x| ^ p = B * |g x| ^ q := by
  simp only [integral_of_le hab]
  exact MeasureTheory.integral_abs_mul_eq_rpow_mul_rpow_iff hpq hf hg hfp.1 hgq.1

/-- Equality characterization in real interval-integral Hölder's inequality on `Icc a b` for any
atomless measure `μ` (in particular, Lebesgue `volume`), using `μ {a} = 0`. -/
theorem integral_abs_mul_eq_rpow_mul_rpow_iff_Icc [NullSingletonClass μ] (hab : a ≤ b)
    (hpq : p.HolderConjugate q)
    (hf : AEStronglyMeasurable f (μ.restrict (Icc a b)))
    (hg : AEStronglyMeasurable g (μ.restrict (Icc a b)))
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) μ a b)
    (hgq : IntervalIntegrable (fun x ↦ |g x| ^ q) μ a b) :
    ∫ x in a..b, |f x * g x| ∂μ =
      (∫ x in a..b, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x in a..b, |g x| ^ q ∂μ) ^ (1 / q) ↔
    ∃ A B : ℝ, (A, B) ≠ (0, 0) ∧
      ∀ᵐ x ∂(μ.restrict (Icc a b)), A * |f x| ^ p = B * |g x| ^ q := by
  have hrest : μ.restrict (Ioc a b) = μ.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [← hrest] at hf hg ⊢
  exact integral_abs_mul_eq_rpow_mul_rpow_iff hab hpq hf hg hfp hgq

/-- Real interval-integral weighted `L^1`–`L^q` power-mean inequality for `q ≥ 1` and an a.e.
nonnegative weight `w` on `Ioc a b`. -/
theorem integral_mul_abs_le_weighted_power_mean (hab : a ≤ b) (hq : 1 ≤ q)
    (hw : ∀ᵐ x ∂(μ.restrict (Ioc a b)), 0 ≤ w x)
    (hw_int : IntervalIntegrable w μ a b)
    (hh_meas : AEStronglyMeasurable h (μ.restrict (Ioc a b)))
    (hwh_int : IntervalIntegrable (fun x ↦ w x * |h x| ^ q) μ a b) :
    ∫ x in a..b, w x * |h x| ∂μ ≤
      (∫ x in a..b, w x ∂μ) ^ (1 - 1 / q) * (∫ x in a..b, w x * |h x| ^ q ∂μ) ^ (1 / q) := by
  simp only [integral_of_le hab]
  exact MeasureTheory.integral_mul_abs_le_weighted_power_mean hq hw hw_int.1 hh_meas hwh_int.1

/-- Real interval-integral weighted `L^1`–`L^q` power-mean inequality for `q ≥ 1` and an arbitrary
signed weight `w` on `a..b` (`a ≤ b`). -/
theorem abs_integral_mul_le_weighted_power_mean (hab : a ≤ b) (hq : 1 ≤ q)
    (hw_int : IntervalIntegrable w μ a b)
    (hh_meas : AEStronglyMeasurable h (μ.restrict (Ioc a b)))
    (hwh_int : IntervalIntegrable (fun x ↦ |w x| * |h x| ^ q) μ a b) :
    |∫ x in a..b, w x * h x ∂μ| ≤
      (∫ x in a..b, |w x| ∂μ) ^ (1 - 1 / q) * (∫ x in a..b, |w x| * |h x| ^ q ∂μ) ^ (1 / q) := by
  simp only [integral_of_le hab]
  exact MeasureTheory.abs_integral_mul_le_weighted_power_mean hq hw_int.1 hh_meas hwh_int.1

end IntervalHolder

/-! ### Part 3: Non-vacuity and sharpness witnesses on `[0, 1]` -/

section Witnesses

private lemma integral_abs_id_01 : ∫ x in (0 : ℝ)..1, |x| = 1 / 2 := by
  have hcongr : ∫ x in (0 : ℝ)..1, |x| = ∫ x in (0 : ℝ)..1, x :=
    integral_congr fun x hx ↦ abs_of_nonneg (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1)
  rw [hcongr, integral_id]
  norm_num

private lemma integral_abs_sq_01 : ∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ) = 1 / 3 := by
  have hcongr : ∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ) = ∫ x in (0 : ℝ)..1, x ^ (2 : ℕ) :=
    integral_congr fun x _ ↦ by rw [Real.rpow_two, sq_abs]
  rw [hcongr, integral_pow]
  norm_num

/-- Non-vacuity equality witness for Hölder's inequality on `[0, 1]` with `p = q = 2` and
`f x = g x = x`. -/
theorem holder_eq_witness_id_Icc :
    ∫ x in (0 : ℝ)..1, |x * x| =
      (∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ x) (volume.restrict (Icc (0 : ℝ) 1)) :=
    continuous_id.aestronglyMeasurable
  have hfp : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) volume 0 1 := by
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ (2 : ℝ)) := by
      simpa only [Real.rpow_two, sq_abs] using continuous_pow 2
    exact hcont.intervalIntegrable 0 1
  exact (integral_abs_mul_eq_rpow_mul_rpow_iff_Icc zero_le_one Real.HolderConjugate.two_two
    hf hf hfp hfp).2 ⟨1, 1, by simp, Eventually.of_forall fun _ ↦ rfl⟩

/-- Strict inequality witness for Hölder's inequality on `[0, 1]` with `p = q = 2`, `f x = x`,
and `g x = 1`: `1 / 2 < (1 / 3) ^ (1 / 2)`. -/
theorem holder_lt_witness_id_one_Icc :
    ∫ x in (0 : ℝ)..1, |x * (1 : ℝ)| <
      (∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ _ in (0 : ℝ)..1, |(1 : ℝ)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  simp only [mul_one, abs_one, Real.one_rpow, integral_const, sub_zero, smul_eq_mul]
  rw [integral_abs_id_01, integral_abs_sq_01, ← Real.sqrt_eq_rpow]
  have hsq : ((1 / 2 : ℝ)) ^ 2 < (√(1 / 3 : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg (1 / 3 : ℝ)]

/-- Sharpness of `(A, B) ≠ (0, 0)` in the Hölder equality criterion: on `[0, 1]` with `p = q = 2`,
`f x = x`, and `g x = 1`, the trivial coefficients `(0, 0)` satisfy `0 * |x| ^ 2 = 0 * |1| ^ 2`
everywhere, yet Hölder equality fails and no nonzero pair `(A, B)` satisfies the a.e.
proportionality relation on `[0, 1]`. -/
theorem holder_zero_coeff_necessity_witness :
    (∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      (0 : ℝ) * |x| ^ (2 : ℝ) = (0 : ℝ) * |(1 : ℝ)| ^ (2 : ℝ)) ∧
    ∫ x in (0 : ℝ)..1, |x * (1 : ℝ)| ≠
      (∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ _ in (0 : ℝ)..1, |(1 : ℝ)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ∧
    ¬ ∃ A B : ℝ, (A, B) ≠ (0, 0) ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), A * |x| ^ (2 : ℝ) = B * |(1 : ℝ)| ^ (2 : ℝ) := by
  have hne : ∫ x in (0 : ℝ)..1, |x * (1 : ℝ)| ≠
      (∫ x in (0 : ℝ)..1, |x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ _ in (0 : ℝ)..1, |(1 : ℝ)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    ne_of_lt holder_lt_witness_id_one_Icc
  refine ⟨Eventually.of_forall fun _ ↦ by simp, hne, ?_⟩
  have hf : AEStronglyMeasurable (fun x : ℝ ↦ x) (volume.restrict (Icc (0 : ℝ) 1)) :=
    continuous_id.aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) :=
    continuous_const.aestronglyMeasurable
  have hfp : IntervalIntegrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) volume 0 1 := by
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ (2 : ℝ)) := by
      simpa only [Real.rpow_two, sq_abs] using continuous_pow 2
    exact hcont.intervalIntegrable 0 1
  have hgq : IntervalIntegrable (fun _ : ℝ ↦ |(1 : ℝ)| ^ (2 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rwa [← integral_abs_mul_eq_rpow_mul_rpow_iff_Icc zero_le_one Real.HolderConjugate.two_two
    hf hg hfp hgq]

/-- Equality witness for the weighted power-mean inequality on `[0, 1]` with weight `w = 1`,
constant function `h = c`, and any exponent `q ≥ 1`. -/
theorem weighted_power_mean_eq_witness_const (c : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    ∫ _ in (0 : ℝ)..1, (1 : ℝ) * |c| =
      (∫ _ in (0 : ℝ)..1, (1 : ℝ)) ^ (1 - 1 / q) *
        (∫ _ in (0 : ℝ)..1, (1 : ℝ) * |c| ^ q) ^ (1 / q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  simp only [one_mul, integral_const, sub_zero, smul_eq_mul, Real.one_rpow]
  rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Strict inequality witness for the weighted power-mean inequality on `[0, 1]` with `w = 1`,
`h = id`, and `q = 2`. -/
theorem weighted_power_mean_lt_witness_id :
    ∫ x in (0 : ℝ)..1, (1 : ℝ) * |x| <
      (∫ _ in (0 : ℝ)..1, (1 : ℝ)) ^ (1 - 1 / (2 : ℝ)) *
        (∫ x in (0 : ℝ)..1, (1 : ℝ) * |x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  simpa only [one_mul, mul_one, abs_one, Real.one_rpow, integral_const, sub_zero, smul_eq_mul]
    using holder_lt_witness_id_one_Icc

end Witnesses

end intervalIntegral
