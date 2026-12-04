module

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.MeasureTheory.Function.VariableLp.Completeness
public import PaperLib.MeasureTheory.Function.VariableLp.Defs
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Hölder Inequality and Finite-Measure Inclusions for Variable Lebesgue Spaces

Generalized three-exponent Hölder inequality, extended conjugate modular and scalar pairing,
finite-measure continuous inclusions `L^{p(·)}(μ) ↪ L^{q(·)}(μ)` and
`L^∞(μ) ↪ L^{p(·)}(μ) ↪ L^1(μ)`, and the general defect-integrability sufficiency criterion for
variable Lebesgue spaces.

## Main declarations

* `PaperLib.MeasureTheory.eVariableLpNorm_mul_le`, `PaperLib.MeasureTheory.MemVariableLp.mul`,
  `PaperLib.MeasureTheory.variableLpNorm_mul_le`.
* `PaperLib.MeasureTheory.conjVariableLpModular`, `PaperLib.MeasureTheory.eConjVariableLpNorm`,
  `PaperLib.MeasureTheory.eConjVariableLpNorm_eq_eVariableLpNorm`,
  `PaperLib.MeasureTheory.lintegral_enorm_mul_le_two_mul_eVariableLpNorm_mul_eConj`.
* `PaperLib.MeasureTheory.eVariableLpNorm_le_of_ae_le`,
  `PaperLib.MeasureTheory.MemVariableLp.mono_exponent`,
  `PaperLib.MeasureTheory.VariableExponentLp.inclusionOfLeCLM`,
  `PaperLib.MeasureTheory.VariableExponentLp.ofLpTopCLM`,
  `PaperLib.MeasureTheory.VariableExponentLp.toLpOneCLM`.
* `PaperLib.MeasureTheory.MemVariableLp.of_ae_le_of_lintegral_lt_top`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Generalized Three-Exponent Hölder Inequality -/

section HolderInequality

variable {α : Type*} [MeasurableSpace α]

private lemma rpow_mul_div_two_le_half_add {p q s u v : ℝ} (hp : 0 < p) (hq1 : 1 ≤ q)
    (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hinv : q⁻¹ = p⁻¹ + s⁻¹) :
    (u * v / 2) ^ q ≤ (1 / 2 : ℝ) * u ^ p + (1 / 2 : ℝ) * v ^ s := by
  have hq : 0 < q := zero_lt_one.trans_le hq1
  set w₁ : ℝ := q / p
  set w₂ : ℝ := q / s
  have hw₁ : 0 < w₁ := div_pos hq hp
  have hw₂ : 0 < w₂ := div_pos hq hs
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hinv, mul_inv_cancel₀ hq.ne']
  have hw₁_le : w₁ ≤ 1 := by linarith
  have hw₂_le : w₂ ≤ 1 := by linarith
  have hpow_u : (u ^ p) ^ w₁ = u ^ q := by
    rw [← Real.rpow_mul hu, mul_div_cancel₀ q hp.ne']
  have hpow_v : (v ^ s) ^ w₂ = v ^ q := by
    rw [← Real.rpow_mul hv, mul_div_cancel₀ q hs.ne']
  have hyoung' : (u * v) ^ q ≤ u ^ p + v ^ s := by
    calc (u * v) ^ q = u ^ q * v ^ q := Real.mul_rpow hu hv
      _ = (u ^ p) ^ w₁ * (v ^ s) ^ w₂ := by rw [hpow_u, hpow_v]
      _ ≤ w₁ * u ^ p + w₂ * v ^ s :=
          Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
            (Real.rpow_nonneg hu p) (Real.rpow_nonneg hv s) hw
      _ ≤ 1 * u ^ p + 1 * v ^ s :=
          add_le_add (mul_le_mul_of_nonneg_right hw₁_le (Real.rpow_nonneg hu p))
            (mul_le_mul_of_nonneg_right hw₂_le (Real.rpow_nonneg hv s))
      _ = u ^ p + v ^ s := by ring
  have hhalf_pow : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hq1
  calc (u * v / 2) ^ q
      = (1 / 2 : ℝ) ^ q * (u * v) ^ q := by
          rw [show u * v / 2 = (1 / 2 : ℝ) * (u * v) by ring,
            Real.mul_rpow (by positivity) (mul_nonneg hu hv)]
    _ ≤ (1 / 2 : ℝ) * (u ^ p + v ^ s) :=
        mul_le_mul hhalf_pow hyoung' (Real.rpow_nonneg (mul_nonneg hu hv) q) (by positivity)
    _ = (1 / 2 : ℝ) * u ^ p + (1 / 2 : ℝ) * v ^ s := by ring

/-- **Generalized three-exponent Hölder inequality** for the extended Luxemburg seminorm: if
`q⁻¹ = p⁻¹ + s⁻¹` `μ`-almost everywhere, then
`eVarLpNorm q (f * g) μ ≤ 2 * eVarLpNorm p f μ * eVarLpNorm s g μ`. -/
theorem eVariableLpNorm_mul_le {p q s : α → ℝ} [IsExponent p] [IsExponent q] [IsExponent s]
    {μ : Measure α} (hinv : ∀ᵐ t ∂μ, (q t)⁻¹ = (p t)⁻¹ + (s t)⁻¹) {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eVarLpNorm q (fun t ↦ f t * g t) μ ≤
      2 * eVarLpNorm p f μ * eVarLpNorm s g μ := by
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with hf0 | hf0
  · have hae : (fun t ↦ f t * g t) =ᵐ[μ] 0 :=
      ((eVarLpNorm_eq_zero_iff_of_isExponent hf).mp hf0).mono fun _ ht ↦ by simp [ht]
    rw [hf0, eVarLpNorm_congr_ae hae, eVarLpNorm_zero IsExponent.ae_pos]; simp
  rcases eq_or_ne (eVarLpNorm s g μ) 0 with hg0 | hg0
  · have hae : (fun t ↦ f t * g t) =ᵐ[μ] 0 :=
      ((eVarLpNorm_eq_zero_iff_of_isExponent hg).mp hg0).mono fun _ ht ↦ by simp [ht]
    rw [hg0, eVarLpNorm_congr_ae hae, eVarLpNorm_zero IsExponent.ae_pos]; simp
  rcases eq_or_ne (eVarLpNorm p f μ) ∞ with hftop | hffin
  · rw [hftop, ENNReal.mul_top two_ne_zero, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eVarLpNorm s g μ) ∞ with hgtop | hgfin
  · rw [hgtop, ENNReal.mul_top (mul_ne_zero two_ne_zero hf0)]; exact le_top
  lift eVarLpNorm p f μ to ℝ≥0 using hffin with a ha
  lift eVarLpNorm s g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hg0)
  have hab0 : 0 < 2 * a * b := by positivity
  have hcoe : (2 : ℝ≥0∞) * (a : ℝ≥0∞) * (b : ℝ≥0∞) = ((2 * a * b : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hcoe, eVarLpNorm_le_coe_iff_of_isExponent (p := q) (f := fun t ↦ f t * g t) (hf.mul hg) hab0]
  rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
  have hint_f := (eVarLpNorm_le_coe_iff_of_isExponent hf ha0).mp ha.symm.le
  have hint_g := (eVarLpNorm_le_coe_iff_of_isExponent hg hb0).mp hb.symm.le
  rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg] at hint_f hint_g
  have hae_le : ∀ᵐ t ∂μ, ENNReal.ofReal (|f t * g t / ((2 * a * b : ℝ≥0) : ℝ)| ^ q t) ≤
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (|f t / a| ^ p t) +
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (|g t / b| ^ s t) := by
    filter_upwards [hinv] with t ht
    have hrew : |f t * g t / ((2 * a * b : ℝ≥0) : ℝ)| = |f t / a| * |g t / b| / 2 := by
      push_cast; rw [abs_div, abs_mul, abs_div, abs_div, abs_of_pos (NNReal.coe_pos.mpr ha0),
        abs_of_pos (NNReal.coe_pos.mpr hb0), abs_of_pos (by positivity : (0 : ℝ) < 2 * a * b)]
      ring
    rw [hrew]
    have hpt := rpow_mul_div_two_le_half_add (IsExponent.pos t) (IsExponent.one_le t)
      (IsExponent.pos t) (abs_nonneg (f t / a)) (abs_nonneg (g t / b)) ht
    exact (ENNReal.ofReal_le_ofReal hpt).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)])
  have hf_div : AEStronglyMeasurable (fun t ↦ f t / (a : ℝ)) μ :=
    (hf.const_smul (a : ℝ)⁻¹).congr
      (Eventually.of_forall fun t ↦ (div_eq_inv_mul (f t) _).symm)
  have hm_f : AEMeasurable
      (fun t ↦ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (|f t / a| ^ p t)) μ :=
    (((hf_div.norm.aemeasurable.pow IsExponent.aemeasurable).ennreal_ofReal).const_mul _)
  refine (lintegral_mono_ae hae_le).trans ?_
  rw [lintegral_add_left' hm_f, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ t, ENNReal.ofReal (|f t / a| ^ p t) ∂μ +
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ t, ENNReal.ofReal (|g t / b| ^ s t) ∂μ
      ≤ ENNReal.ofReal (1 / 2 : ℝ) * 1 + ENNReal.ofReal (1 / 2 : ℝ) * 1 := by gcongr
    _ = 1 := by
        rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num

/-- Pointwise multiplication stability of `MemVarLp` under `q⁻¹ = p⁻¹ + s⁻¹` `μ`-a.e. -/
theorem MemVariableLp.mul {p q s : α → ℝ} [IsExponent p] [IsExponent q] [IsExponent s]
    {μ : Measure α} (hinv : ∀ᵐ t ∂μ, (q t)⁻¹ = (p t)⁻¹ + (s t)⁻¹) {f g : α → ℝ}
    (hf : MemVarLp p f μ) (hg : MemVarLp s g μ) :
    MemVarLp q (fun t ↦ f t * g t) μ :=
  ⟨hf.1.mul hg.1, (eVariableLpNorm_mul_le hinv hf.1 hg.1).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2) hg.2)⟩

/-- Real-valued Luxemburg seminorm generalized Hölder inequality under `q⁻¹ = p⁻¹ + s⁻¹`
`μ`-almost everywhere. -/
theorem variableLpNorm_mul_le {p q s : α → ℝ} [IsExponent p] [IsExponent q] [IsExponent s]
    {μ : Measure α} (hinv : ∀ᵐ t ∂μ, (q t)⁻¹ = (p t)⁻¹ + (s t)⁻¹) {f g : α → ℝ}
    (hf : MemVarLp p f μ) (hg : MemVarLp s g μ) :
    varLpNorm q (fun t ↦ f t * g t) μ ≤
      2 * varLpNorm p f μ * varLpNorm s g μ := by
  simp only [varLpNorm_def]
  have hfin : 2 * eVarLpNorm p f μ * eVarLpNorm s g μ ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2) hg.2).ne
  exact (ENNReal.toReal_mono hfin (eVariableLpNorm_mul_le hinv hf.1 hg.1)).trans_eq
    (by simp [ENNReal.toReal_mul])

end HolderInequality

/-! ### 2. Extended Conjugate Modular and Scalar Pairing -/

section ConjugatePairing

variable {α : Type*} [MeasurableSpace α]

/-- The extended conjugate Musielak–Orlicz modular associated with a variable exponent `p`:
integrates `|g t| ^ (p t / (p t - 1))` where `1 < p t`, and the `{0, ∞}` indicator of `|g t| ≤ 1`
where `p t ≤ 1`. -/
def conjVariableLpModular (p : α → ℝ) (g : α → ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ t, (if 1 < p t then ENNReal.ofReal (|g t| ^ (p t / (p t - 1)))
    else if |g t| ≤ 1 then 0 else ∞) ∂μ

/-- Definitional unfolding of `MeasureTheory.conjVariableLpModular`. -/
theorem conjVariableLpModular_def (p : α → ℝ) (g : α → ℝ) (μ : Measure α) :
    conjVariableLpModular p g μ =
      ∫⁻ t, (if 1 < p t then ENNReal.ofReal (|g t| ^ (p t / (p t - 1)))
        else if |g t| ≤ 1 then 0 else ∞) ∂μ := by
  rfl

/-- The extended Luxemburg seminorm associated with `MeasureTheory.conjVariableLpModular`. -/
def eConjVariableLpNorm (p : α → ℝ) (g : α → ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : conjVariableLpModular p (fun t ↦ g t / c) μ ≤ 1), (c : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.eConjVariableLpNorm`. -/
theorem eConjVariableLpNorm_def (p : α → ℝ) (g : α → ℝ) (μ : Measure α) :
    eConjVariableLpNorm p g μ =
      ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : conjVariableLpModular p (fun t ↦ g t / c) μ ≤ 1),
        (c : ℝ≥0∞) := by
  rfl

/-- When `1 < p t` and `q t = p t / (p t - 1)` `μ`-almost everywhere for a variable exponent `q`,
`eConjVariableLpNorm p g μ` coincides with `eVarLpNorm q g μ`. -/
theorem eConjVariableLpNorm_eq_eVariableLpNorm {p q : α → ℝ} [IsExponent q] {μ : Measure α}
    (hpq : ∀ᵐ t ∂μ, 1 < p t ∧ q t = p t / (p t - 1)) (g : α → ℝ) :
    eConjVariableLpNorm p g μ = eVarLpNorm q g μ := by
  have hmod : ∀ c : ℝ≥0, conjVariableLpModular p (fun t ↦ g t / c) μ =
      eVarLpModular q (fun t ↦ g t / c) μ := fun c ↦ by
    rw [conjVariableLpModular_def, eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    refine lintegral_congr_ae (hpq.mono fun t ⟨hp1, hq_eq⟩ ↦ ?_)
    simp [hp1, hq_eq]
  rw [eConjVariableLpNorm_def, eVarLpNorm_def]
  refine iInf_congr fun c ↦ iInf_congr fun hc ↦ ?_
  rw [hmod c, eVarLpModular_div_coe_eq q g μ hc]

private lemma aemeasurable_conjIntegrand {p : α → ℝ} [IsExponent p] {g : α → ℝ} {μ : Measure α}
    (hg : AEStronglyMeasurable g μ) :
    AEMeasurable (fun t ↦ if 1 < p t then ENNReal.ofReal (|g t| ^ (p t / (p t - 1)))
      else if |g t| ≤ 1 then (0 : ℝ≥0∞) else ∞) μ := by
  let g₀ : α → ℝ := hg.mk g
  have hg₀ : Measurable g₀ := hg.measurable_mk
  have hg₀_abs : Measurable (fun t ↦ |g₀ t|) := hg₀.norm
  have hm₀ : Measurable (fun t ↦ if 1 < p t then ENNReal.ofReal (|g₀ t| ^ (p t / (p t - 1)))
      else if |g₀ t| ≤ 1 then (0 : ℝ≥0∞) else ∞) := by
    refine Measurable.ite (measurableSet_lt measurable_const IsExponent.measurable) ?_ ?_
    · exact (hg₀_abs.pow (IsExponent.measurable.div
        (IsExponent.measurable.sub measurable_const))).ennreal_ofReal
    · exact Measurable.ite (measurableSet_le hg₀_abs measurable_const)
        measurable_const measurable_const
  exact hm₀.aemeasurable.congr (hg.ae_eq_mk.symm.mono fun t ht ↦ by simp [g₀, ht])

private lemma ae_eq_zero_of_eConjVariableLpNorm_eq_zero {p : α → ℝ} [IsExponent p] {g : α → ℝ}
    {μ : Measure α} (hg : AEStronglyMeasurable g μ) (h0 : eConjVariableLpNorm p g μ = 0) :
    g =ᵐ[μ] 0 := by
  have h_eps : ∀ ε : ℝ≥0, 0 < ε → μ {t | (ε : ℝ) ≤ |g t|} = 0 := fun ε hε ↦ by
    by_contra hμ_ne
    obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, 1 < (M : ℝ≥0∞) * μ {t | (ε : ℝ) ≤ |g t|} := by
      rcases eq_or_ne (μ {t | (ε : ℝ) ≤ |g t|}) ∞ with htop | hfin
      · exact ⟨1, by rw [htop, ENNReal.coe_one, one_mul]; exact ENNReal.one_lt_top⟩
      · lift μ {t | (ε : ℝ) ≤ |g t|} to ℝ≥0 using hfin with m
        have hm0 : 0 < m := pos_iff_ne_zero.mpr (by exact_mod_cast hμ_ne)
        exact ⟨2 / m, by rw [← ENNReal.coe_mul, div_mul_cancel₀ 2 hm0.ne']; norm_cast⟩
    let u : ℝ≥0 := max 2 (M + 1)
    have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast le_max_left 2 (M + 1)
    have hu0 : 0 < u := zero_lt_two.trans_le (le_max_left _ _)
    have hlt : eConjVariableLpNorm p g μ < ((ε / u : ℝ≥0) : ℝ≥0∞) := by
      rw [h0]; exact ENNReal.coe_pos.mpr (div_pos hε hu0)
    rw [eConjVariableLpNorm_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_mod, hd_lt⟩ := hlt
    have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.mpr hd0
    have hd_le : (d : ℝ) ≤ (ε : ℝ) / u := by
      exact_mod_cast (ENNReal.coe_lt_coe.mp hd_lt).le
    have hsub : {t | (ε : ℝ) ≤ |g t|} ⊆
        {t | (u : ℝ≥0∞) ≤ (if 1 < p t then ENNReal.ofReal (|g t / d| ^ (p t / (p t - 1)))
          else if |g t / d| ≤ 1 then 0 else ∞)} := by
      intro t (ht : (ε : ℝ) ≤ |g t|)
      have hquot : (u : ℝ) ≤ |g t / d| := by
        rw [abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]
        calc (u : ℝ) * d ≤ (u : ℝ) * ((ε : ℝ) / u) :=
              mul_le_mul_of_nonneg_left hd_le (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
          _ ≤ |g t| := ht
      by_cases hp1 : 1 < p t
      · simp only [mem_ofPred_eq, hp1, ↓reduceIte, ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp'1 : 1 ≤ p t / (p t - 1) := (one_le_div (sub_pos.mpr hp1)).mpr (by linarith)
        calc (u : ℝ) = (u : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (u : ℝ) ^ (p t / (p t - 1)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hp'1
          _ ≤ |g t / d| ^ (p t / (p t - 1)) :=
              Real.rpow_le_rpow (by positivity) hquot (by positivity)
      · have hnot1 : ¬ (|g t / d| ≤ 1) := by linarith
        simp [hp1, hnot1]
    have hMu : (M : ℝ≥0∞) ≤ u := by exact_mod_cast (le_self_add.trans (le_max_right 2 (M + 1)))
    have hg_div : AEStronglyMeasurable (fun t ↦ g t / (d : ℝ)) μ :=
      (hg.const_smul (d : ℝ)⁻¹).congr
        (Eventually.of_forall fun t ↦ (div_eq_inv_mul (g t) _).symm)
    have hge := (mul_le_mul_of_nonneg_right hMu zero_le).trans <|
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
        mul_meas_ge_le_lintegral₀ (aemeasurable_conjIntegrand hg_div) u
    rw [← conjVariableLpModular_def] at hge
    exact (hM.trans_le (hge.trans hd_mod)).false
  have hae : ∀ᵐ t ∂μ, ∀ n : ℕ, |g t| < (1 / ((n : ℝ≥0) + 1) : ℝ≥0) :=
    ae_all_iff.mpr fun n ↦ ae_iff.mpr (by simpa only [not_lt] using h_eps _ (by positivity))
  filter_upwards [hae] with t ht
  exact abs_eq_zero.mp <| le_antisymm (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
    (NNReal.continuous_coe.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
    fun n ↦ (ht n).le) (abs_nonneg _)

private lemma ofReal_mul_le_pow_add_conjIntegrand {p u v : ℝ} (hp1 : 1 ≤ p) (hu : 0 ≤ u)
    (hv : 0 ≤ v) :
    ENNReal.ofReal (u * v) ≤ ENNReal.ofReal (u ^ p) +
      (if 1 < p then ENNReal.ofReal (v ^ (p / (p - 1)))
        else if v ≤ 1 then 0 else ∞) := by
  rcases hp1.eq_or_lt with h1 | hgt
  · subst h1; simp only [lt_irrefl, ↓reduceIte, Real.rpow_one]
    by_cases hv1 : v ≤ 1
    · simp only [hv1, ↓reduceIte, add_zero]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hu hv1)
    · simp [hv1]
  · simp only [hgt, ↓reduceIte]
    have hsub : 0 < p - 1 := sub_pos.mpr hgt
    have hp0 : 0 < p := zero_lt_one.trans hgt
    set q : ℝ := p / (p - 1)
    have hq0 : 0 < q := div_pos hp0 hsub
    have hw : p⁻¹ + q⁻¹ = 1 := by
      dsimp [q]; rw [inv_div, ← one_div, ← add_div, add_sub_cancel, div_self hp0.ne']
    have hw₁_le : p⁻¹ ≤ 1 := by have := inv_pos.mpr hq0; linarith
    have hw₂_le : q⁻¹ ≤ 1 := by have := inv_pos.mpr hp0; linarith
    have hyoung := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp0.le)
      (inv_nonneg.mpr hq0.le) (Real.rpow_nonneg hu p) (Real.rpow_nonneg hv q) hw
    rw [← Real.rpow_mul hu, mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      ← Real.rpow_mul hv, mul_inv_cancel₀ hq0.ne', Real.rpow_one] at hyoung
    have hpt : u * v ≤ u ^ p + v ^ q := hyoung.trans <|
      (add_le_add (mul_le_mul_of_nonneg_right hw₁_le (Real.rpow_nonneg hu p))
        (mul_le_mul_of_nonneg_right hw₂_le (Real.rpow_nonneg hv q))).trans_eq (by ring)
    exact (ENNReal.ofReal_le_ofReal hpt).trans_eq
      (ENNReal.ofReal_add (Real.rpow_nonneg hu p) (Real.rpow_nonneg hv q))

/-- **Conjugate scalar pairing inequality**: for every variable exponent `p` and `μ`-a.e. strongly
measurable functions `f, g : α → ℝ`,
`∫⁻ t, ‖f t * g t‖ₑ ∂μ ≤ 2 * eVarLpNorm p f μ * eConjVariableLpNorm p g μ`. -/
theorem lintegral_enorm_mul_le_two_mul_eVariableLpNorm_mul_eConj {p : α → ℝ} [IsExponent p]
    {μ : Measure α} {f g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ t, ‖f t * g t‖ₑ ∂μ ≤ 2 * eVarLpNorm p f μ * eConjVariableLpNorm p g μ := by
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with hf0 | hf0
  · have hae : (fun t ↦ ‖f t * g t‖ₑ) =ᵐ[μ] 0 :=
      ((eVarLpNorm_eq_zero_iff_of_isExponent hf).mp hf0).mono fun _ ht ↦ by simp [ht]
    rw [hf0, lintegral_congr_ae hae]; simp
  rcases eq_or_ne (eConjVariableLpNorm p g μ) 0 with hg0 | hg0
  · have hae : (fun t ↦ ‖f t * g t‖ₑ) =ᵐ[μ] 0 :=
      (ae_eq_zero_of_eConjVariableLpNorm_eq_zero hg hg0).mono fun _ ht ↦ by simp [ht]
    rw [hg0, lintegral_congr_ae hae]; simp
  rcases eq_or_ne (eVarLpNorm p f μ) ∞ with hftop | hffin
  · rw [hftop, ENNReal.mul_top two_ne_zero, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eConjVariableLpNorm p g μ) ∞ with hgtop | hgfin
  · rw [hgtop, ENNReal.mul_top (mul_ne_zero two_ne_zero hf0)]; exact le_top
  have hpair : ∀ (c₁ c₂ : ℝ≥0), 0 < c₁ → 0 < c₂ →
      eVarLpModular p (fun t ↦ f t / c₁) μ ≤ 1 →
      conjVariableLpModular p (fun t ↦ g t / c₂) μ ≤ 1 →
      ∫⁻ t, ‖f t * g t‖ₑ ∂μ ≤ 2 * (c₁ : ℝ≥0∞) * (c₂ : ℝ≥0∞) := by
    intro c₁ c₂ hc₁ hc₂ hmod₁ hmod₂
    have hc₁_pos : (0 : ℝ) < c₁ := NNReal.coe_pos.mpr hc₁
    have hc₂_pos : (0 : ℝ) < c₂ := NNReal.coe_pos.mpr hc₂
    have hpt : ∀ t, ‖f t * g t‖ₑ ≤ ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) *
        (ENNReal.ofReal (|f t / c₁| ^ p t) +
          (if 1 < p t then ENNReal.ofReal (|g t / c₂| ^ (p t / (p t - 1)))
            else if |g t / c₂| ≤ 1 then 0 else ∞)) := fun t ↦ by
      have hrew : ‖f t * g t‖ₑ =
          ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (|f t / c₁| * |g t / c₂|) := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast
        rw [abs_mul, abs_div, abs_div, abs_of_pos hc₁_pos, abs_of_pos hc₂_pos]
        field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (ofReal_mul_le_pow_add_conjIntegrand (IsExponent.one_le t) (abs_nonneg _) (abs_nonneg _))
        zero_le
    have hf_div : AEStronglyMeasurable (fun t ↦ f t / (c₁ : ℝ)) μ :=
      (hf.const_smul (c₁ : ℝ)⁻¹).congr
        (Eventually.of_forall fun t ↦ (div_eq_inv_mul (f t) _).symm)
    have hm₁ : AEMeasurable (fun t ↦ ENNReal.ofReal (|f t / c₁| ^ p t)) μ :=
      (hf_div.norm.aemeasurable.pow IsExponent.aemeasurable).ennreal_ofReal
    calc ∫⁻ t, ‖f t * g t‖ₑ ∂μ
        ≤ ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) *
            (eVarLpModular p (fun t ↦ f t / c₁) μ +
              conjVariableLpModular p (fun t ↦ g t / c₂) μ) := by
            refine (lintegral_mono hpt).trans_eq ?_
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' hm₁,
              ← eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg,
              ← conjVariableLpModular_def]
      _ ≤ ((c₁ * c₂ : ℝ≥0) : ℝ≥0∞) * (1 + 1) := by gcongr
      _ = 2 * (c₁ : ℝ≥0∞) * (c₂ : ℝ≥0∞) := by
            push_cast; rw [show (1 : ℝ≥0∞) + 1 = 2 from by norm_num]; ring
  lift eVarLpNorm p f μ to ℝ≥0 using hffin with a ha
  lift eConjVariableLpNorm p g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hf0)
  have hmod_a := (eVarLpNorm_le_coe_iff_of_isExponent hf ha0).mp ha.symm.le
  have hle_seq : ∀ n : ℕ, ∫⁻ t, ‖f t * g t‖ₑ ∂μ ≤
      2 * (a : ℝ≥0∞) * ((b + (1 / ((n : ℝ≥0) + 1)) : ℝ≥0) : ℝ≥0∞) := fun n ↦ by
    set bₙ : ℝ≥0 := b + 1 / ((n : ℝ≥0) + 1)
    have hlt : eConjVariableLpNorm p g μ < bₙ := by
      rw [← hb]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right b (by positivity))
    rw [eConjVariableLpNorm_def] at hlt
    simp only [iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c₂, hc₂, hmod₂, hc₂_lt⟩ := hlt
    exact (hpair a c₂ ha0 hc₂ hmod_a hmod₂).trans (by gcongr)
  have htend : Tendsto (fun n : ℕ ↦
      2 * (a : ℝ≥0∞) * ((b + (1 / ((n : ℝ≥0) + 1)) : ℝ≥0) : ℝ≥0∞))
      atTop (𝓝 (2 * (a : ℝ≥0∞) * (b : ℝ≥0∞))) := by
    have h1 : Tendsto (fun n : ℕ ↦ b + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (b + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_coe.mpr (by simpa using h1)) (Or.inr (by finiteness))
  exact ge_of_tendsto htend (Eventually.of_forall hle_seq)

end ConjugatePairing

/-! ### 3. Finite-Measure Continuous Inclusions -/

section FiniteMeasureInclusions

variable {α : Type*} [MeasurableSpace α]

private lemma eVarLpModular_div_mul_le {q : α → ℝ} [IsExponent q]
    (f : α → ℝ) (μ : Measure α) (r : ℝ) {M : ℝ≥0} (hM : 1 ≤ M) :
    eVarLpModular q (fun t ↦ f t / ((M : ℝ) * r)) μ ≤
      (M : ℝ≥0∞)⁻¹ * eVarLpModular q (fun t ↦ f t / r) μ := by
  have hMne : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hM).ne'
  have hpt : ∀ t, (‖f t / ((M : ℝ) * r)‖ₑ) ^ q t ≤
      (M : ℝ≥0∞)⁻¹ * (‖f t / r‖ₑ) ^ q t := fun t ↦ by
    have hdiv : f t / ((M : ℝ) * r) = (f t / r) / (M : ℝ) := by rw [mul_comm (M : ℝ) r, div_div]
    have hinv_pow : ((M : ℝ≥0∞)⁻¹) ^ q t ≤ (M : ℝ≥0∞)⁻¹ := by
      have h1 : (M : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by exact_mod_cast hM)
      simpa using ENNReal.rpow_le_rpow_of_exponent_ge h1 (IsExponent.one_le t)
    rw [hdiv, eNorm_eq_nnNorm, nnNorm_div, NNReal.nnNorm_eq,
      ENNReal.coe_div (zero_lt_one.trans_le hM).ne', ← eNorm_eq_nnNorm, div_eq_mul_inv, mul_comm,
      ENNReal.mul_rpow_of_nonneg _ _ (IsExponent.nonneg t)]
    exact mul_le_mul_of_nonneg_right hinv_pow zero_le
  rw [eVarLpModular_def, eVarLpModular_def]
  exact (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hMne))

/-- **Finite-measure Luxemburg seminorm comparison**: when `μ univ < ∞` and `q ≤ᵐ[μ] p`,
`eVarLpNorm q f μ ≤ (1 + μ univ) * eVarLpNorm p f μ` for every `μ`-a.e. strongly
measurable `f`. -/
theorem eVariableLpNorm_le_of_ae_le {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eVarLpNorm q f μ ≤ (1 + μ univ) * eVarLpNorm p f μ := by
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with hf0 | hf0
  · rw [hf0, mul_zero, eVarLpNorm_congr_ae
      ((eVarLpNorm_eq_zero_iff_of_isExponent hf).mp hf0), eVarLpNorm_zero IsExponent.ae_pos]
  rcases eq_or_ne (eVarLpNorm p f μ) ∞ with hftop | hffin
  · rw [hftop, ENNReal.mul_top (by positivity)]; exact le_top
  lift eVarLpNorm p f μ to ℝ≥0 using hffin with a ha
  have ha0 : 0 < a := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hf0)
  let M : ℝ≥0 := 1 + (μ univ).toNNReal
  have hM1 : 1 ≤ M := le_self_add
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hM_coe : (1 : ℝ≥0∞) + μ univ = (M : ℝ≥0∞) := by
    change (1 : ℝ≥0∞) + μ univ = ((1 + (μ univ).toNNReal : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal (measure_ne_top μ univ)]
  rw [hM_coe, ← ENNReal.coe_mul, eVarLpNorm_le_coe_iff_of_isExponent hf (mul_pos hM0 ha0)]
  have hmod_p := (eVarLpNorm_le_coe_iff_of_isExponent hf ha0).mp ha.symm.le
  have hdom : ∀ᵐ t ∂μ, (‖f t / (a : ℝ)‖ₑ) ^ q t ≤
      1 + (‖f t / (a : ℝ)‖ₑ) ^ p t := hle.mono fun t hqp ↦ by
    rcases le_total (‖f t / (a : ℝ)‖ₑ) 1 with h1 | h1
    · exact (ENNReal.rpow_le_one h1 (IsExponent.nonneg t)).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 hqp).trans le_add_self
  have hmod_q : eVarLpModular q (fun t ↦ f t / (a : ℝ)) μ ≤ (M : ℝ≥0∞) := by
    calc eVarLpModular q (fun t ↦ f t / (a : ℝ)) μ
        ≤ ∫⁻ t, (1 + (‖f t / (a : ℝ)‖ₑ) ^ p t) ∂μ := by
            rw [eVarLpModular_def]; exact lintegral_mono_ae hdom
      _ = μ univ + eVarLpModular p (fun t ↦ f t / (a : ℝ)) μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, one_mul, eVarLpModular_def]
      _ ≤ μ univ + 1 := by gcongr
      _ = (M : ℝ≥0∞) := by rw [add_comm, hM_coe]
  calc eVarLpModular q (fun t ↦ f t / ((M * a : ℝ≥0) : ℝ)) μ
      ≤ (M : ℝ≥0∞)⁻¹ * eVarLpModular q (fun t ↦ f t / (a : ℝ)) μ := by
          simpa [NNReal.coe_mul] using eVarLpModular_div_mul_le f μ (a : ℝ) hM1
    _ ≤ (M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞) := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hM0.ne') ENNReal.coe_ne_top

/-- Monotonicity of `MemVarLp` in the variable exponent on finite measure spaces: if
`q ≤ᵐ[μ] p` and `[IsFiniteMeasure μ]`, then `MemVarLp p f μ → MemVarLp q f μ`. -/
theorem MemVariableLp.mono_exponent {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) {f : α → ℝ} (hf : MemVarLp p f μ) :
    MemVarLp q f μ :=
  ⟨hf.1, (eVariableLpNorm_le_of_ae_le hle hf.1).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, measure_lt_top μ univ⟩) hf.2⟩

namespace VariableExponentLp

/-- Continuous linear inclusion `VariableExponentLp p μ →L[ℝ] VariableExponentLp q μ` on a finite
measure space when `q ≤ᵐ[μ] p`. -/
def inclusionOfLeCLM {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) :
    VariableExponentLp p μ →L[ℝ] VariableExponentLp q μ :=
  inclusionCLM fun _ hf ↦ MemVariableLp.mono_exponent hle hf

@[simp, grind =]
theorem toAEEqFun_inclusionOfLeCLM {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) (u : VariableExponentLp p μ) :
    (inclusionOfLeCLM hle u).toAEEqFun = u.toAEEqFun := by
  rfl

/-- Almost-everywhere representative preservation for `VariableExponentLp.inclusionOfLeCLM`. -/
theorem coeFn_inclusionOfLeCLM {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) (u : VariableExponentLp p μ) :
    ⇑(inclusionOfLeCLM hle u) =ᵐ[μ] ⇑u :=
  coeFn_inclusionCLM _ u

/-- Commutation of `VariableExponentLp.inclusionOfLeCLM` with `VariableExponentLp.setRestrict`. -/
theorem inclusionOfLeCLM_setRestrict {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) (s : Set α) (hs : MeasurableSet s)
    (u : VariableExponentLp p μ) :
    inclusionOfLeCLM hle (setRestrict s hs u) = setRestrict s hs (inclusionOfLeCLM hle u) :=
  inclusionCLM_setRestrict _ s hs u

/-- Explicit norm bound `‖inclusionOfLeCLM hle u‖ ≤ (1 + μ.real univ) * ‖u‖` on finite measure
spaces. -/
theorem norm_inclusionOfLeCLM_le {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) (u : VariableExponentLp p μ) :
    ‖inclusionOfLeCLM hle u‖ ≤ (1 + μ.real univ) * ‖u‖ := by
  rw [norm_def, norm_def]
  have h1 : eVarLpNorm q (inclusionOfLeCLM hle u) μ = eVarLpNorm q u μ :=
    eVarLpNorm_congr_ae (coeFn_inclusionOfLeCLM hle u)
  rw [h1]
  have hfin : (1 + μ univ) * eVarLpNorm p u μ ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, measure_lt_top μ univ⟩)
      u.eVarLpNorm_lt_top).ne
  have hmono := ENNReal.toReal_mono hfin
    (eVariableLpNorm_le_of_ae_le hle u.aestronglyMeasurable)
  refine hmono.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top μ univ),
    ENNReal.toReal_one, Measure.real_def]

private lemma eVarLpNorm_le_max_mul_eLpNorm_top {p : α → ℝ} [IsExponent p]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eVarLpNorm p f μ ≤ max 1 (μ univ) * eLpNorm f ∞ μ := by
  rcases eq_or_ne (eLpNorm f ∞ μ) 0 with hf0 | hf0
  · rw [hf0, mul_zero, eVarLpNorm_congr_ae ((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hf0),
      eVarLpNorm_zero IsExponent.ae_pos]
  rcases eq_or_ne (eLpNorm f ∞ μ) ∞ with hftop | hffin
  · have hmax0 : max (1 : ℝ≥0∞) (μ univ) ≠ 0 :=
      (zero_lt_one.trans_le (le_max_left 1 (μ univ))).ne'
    rw [hftop, ENNReal.mul_top hmax0]; exact le_top
  lift eLpNorm f ∞ μ to ℝ≥0 using hffin with L hL
  have hL0 : 0 < L := ENNReal.coe_pos.mp (pos_iff_ne_zero.mpr hf0)
  let K : ℝ≥0 := max 1 (μ univ).toNNReal
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hK_coe : max (1 : ℝ≥0∞) (μ univ) = (K : ℝ≥0∞) := by
    change max (1 : ℝ≥0∞) (μ univ) = ((max 1 (μ univ).toNNReal : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_max, ENNReal.coe_one, ENNReal.coe_toNNReal (measure_ne_top μ univ)]
  rw [hK_coe, ← ENNReal.coe_mul, eVarLpNorm_le_coe_iff_of_isExponent hf (mul_pos hK0 hL0)]
  have hae_le : ∀ᵐ t ∂μ, (‖f t / (L : ℝ)‖ₑ) ^ p t ≤ 1 := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with t ht
    rw [← eLpNorm_exponent_top hf, ← hL] at ht
    have hdiv1 : (‖f t / (L : ℝ)‖ₑ) ≤ 1 := by
      rw [eNorm_eq_nnNorm, nnNorm_div, NNReal.nnNorm_eq, ENNReal.coe_div hL0.ne',
        ← eNorm_eq_nnNorm]
      exact ENNReal.div_le_of_le_mul (by simpa using ht)
    exact ENNReal.rpow_le_one hdiv1 (IsExponent.nonneg t)
  have hmod_L : eVarLpModular p (fun t ↦ f t / (L : ℝ)) μ ≤ (K : ℝ≥0∞) := by
    calc eVarLpModular p (fun t ↦ f t / (L : ℝ)) μ
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := by
            rw [eVarLpModular_def]; exact lintegral_mono_ae hae_le
      _ = μ univ := by simp
      _ ≤ max 1 (μ univ) := le_max_right _ _
      _ = (K : ℝ≥0∞) := hK_coe
  calc eVarLpModular p (fun t ↦ f t / ((K * L : ℝ≥0) : ℝ)) μ
      ≤ (K : ℝ≥0∞)⁻¹ * eVarLpModular p (fun t ↦ f t / (L : ℝ)) μ := by
          simpa [NNReal.coe_mul] using eVarLpModular_div_mul_le f μ (L : ℝ) hK1
    _ ≤ (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞) := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hK0.ne') ENNReal.coe_ne_top

private def ofLpTopLinearMap (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ] :
    Lp ℝ ∞ μ →ₗ[ℝ] VariableExponentLp p μ where
  toFun f := ⟨(f : α →ₘ[μ] ℝ),
    (eVarLpNorm_le_max_mul_eLpNorm_top (Lp.aestronglyMeasurable f)).trans_lt <|
      ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top (measure_lt_top μ univ))
        (Lp.memLp f).eLpNorm_lt_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical continuous linear embedding `Lp ℝ ∞ μ →L[ℝ] VariableExponentLp p μ` on a finite
measure space. -/
def ofLpTopCLM (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ] :
    Lp ℝ ∞ μ →L[ℝ] VariableExponentLp p μ :=
  (ofLpTopLinearMap p μ).mkContinuous (max 1 (μ.real univ)) fun f ↦ by
    change (eVarLpNorm p (f : α → ℝ) μ).toReal ≤ max 1 (μ.real univ) * ‖f‖
    rw [Lp.norm_def]
    have hfin : max 1 (μ univ) * eLpNorm f ∞ μ ≠ ∞ :=
      (ENNReal.mul_lt_top (max_lt ENNReal.one_lt_top (measure_lt_top μ univ))
        (Lp.memLp f).eLpNorm_lt_top).ne
    refine (ENNReal.toReal_mono hfin
      (eVarLpNorm_le_max_mul_eLpNorm_top (Lp.aestronglyMeasurable f))).trans_eq ?_
    rw [ENNReal.toReal_mul, Measure.real_def]
    congr 1
    rcases le_total (1 : ℝ≥0∞) (μ univ) with h1 | h1
    · have h1r : 1 ≤ (μ univ).toReal := by
        simpa using ENNReal.toReal_mono (measure_ne_top μ univ) h1
      rw [max_eq_right h1, max_eq_right h1r]
    · have h1r : (μ univ).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      rw [max_eq_left h1, ENNReal.toReal_one, max_eq_left h1r]

@[simp, grind =]
theorem toAEEqFun_ofLpTopCLM (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (f : Lp ℝ ∞ μ) : (ofLpTopCLM p μ f).toAEEqFun = (f : α →ₘ[μ] ℝ) := by
  rfl

/-- Almost-everywhere representative preservation for `VariableExponentLp.ofLpTopCLM`. -/
theorem coeFn_ofLpTopCLM (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (f : Lp ℝ ∞ μ) : ⇑(ofLpTopCLM p μ f) =ᵐ[μ] ⇑f :=
  EventuallyEq.rfl

/-- Commutation of `VariableExponentLp.ofLpTopCLM` with `setRestrict`. -/
theorem ofLpTopCLM_setRestrict (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Set α) (hs : MeasurableSet s) (f : Lp ℝ ∞ μ) :
    ofLpTopCLM p μ (Lp.setRestrict s hs f) = setRestrict s hs (ofLpTopCLM p μ f) := by
  refine coeFn_inj.mpr ?_
  filter_upwards [coeFn_ofLpTopCLM p μ (Lp.setRestrict s hs f), Lp.coeFn_setRestrict s hs f,
    coeFn_setRestrict s hs (ofLpTopCLM p μ f)] with t h1 h2 h3
  rw [h1, h2, h3]
  by_cases hts : t ∈ s <;> simp [hts]

/-- Explicit norm bound `‖ofLpTopCLM p μ f‖ ≤ max 1 (μ.real univ) * ‖f‖`. -/
theorem norm_ofLpTopCLM_le (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (f : Lp ℝ ∞ μ) : ‖ofLpTopCLM p μ f‖ ≤ max 1 (μ.real univ) * ‖f‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _
    (LinearMap.mkContinuous_norm_le _ (le_trans zero_le_one (le_max_left _ _)) _) f)

/-- Compatibility `inclusionOfLeCLM hle ∘ ofLpTopCLM p μ = ofLpTopCLM q μ` on finite measure
spaces. -/
@[simp, grind =]
theorem inclusionOfLeCLM_comp_ofLpTopCLM {μ : Measure α} [IsFiniteMeasure μ] {p q : α → ℝ}
    [IsExponent p] [IsExponent q] (hle : q ≤ᵐ[μ] p) :
    (inclusionOfLeCLM hle).comp (ofLpTopCLM p μ) = ofLpTopCLM q μ := by
  ext1 f; exact VariableExponentLp.ext (by simp)

/-- Canonical continuous linear embedding `VariableExponentLp p μ →L[ℝ] Lp ℝ 1 μ` on a finite
measure space. -/
def toLpOneCLM (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ] :
    VariableExponentLp p μ →L[ℝ] Lp ℝ 1 μ :=
  (oneEquivLp μ).toLinearIsometry.toContinuousLinearMap.comp
    (inclusionOfLeCLM (Eventually.of_forall (IsExponent.one_le (p := p))))

@[simp, grind =]
theorem toAEEqFun_toLpOneCLM (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (u : VariableExponentLp p μ) : ((toLpOneCLM p μ u : Lp ℝ 1 μ) : α →ₘ[μ] ℝ) = u.toAEEqFun := by
  rfl

/-- Almost-everywhere representative preservation for `VariableExponentLp.toLpOneCLM`. -/
theorem coeFn_toLpOneCLM (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (u : VariableExponentLp p μ) : ⇑(toLpOneCLM p μ u) =ᵐ[μ] ⇑u :=
  EventuallyEq.rfl

/-- Commutation of `VariableExponentLp.toLpOneCLM` with `setRestrict`. -/
theorem toLpOneCLM_setRestrict (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Set α) (hs : MeasurableSet s) (u : VariableExponentLp p μ) :
    toLpOneCLM p μ (setRestrict s hs u) = Lp.setRestrict s hs (toLpOneCLM p μ u) := by
  have h1 : (fun _ : α ↦ (1 : ℝ)) ≤ᵐ[μ] p := Eventually.of_forall (IsExponent.one_le (p := p))
  change oneEquivLp μ (inclusionOfLeCLM h1 (setRestrict s hs u)) =
    Lp.setRestrict s hs (oneEquivLp μ (inclusionOfLeCLM h1 u))
  rw [inclusionOfLeCLM_setRestrict, oneEquivLp_setRestrict]

/-- Explicit norm bound `‖toLpOneCLM p μ u‖ ≤ (1 + μ.real univ) * ‖u‖`. -/
theorem norm_toLpOneCLM_le (p : α → ℝ) [IsExponent p] (μ : Measure α) [IsFiniteMeasure μ]
    (u : VariableExponentLp p μ) : ‖toLpOneCLM p μ u‖ ≤ (1 + μ.real univ) * ‖u‖ := by
  have h1 : (fun _ : α ↦ (1 : ℝ)) ≤ᵐ[μ] p := Eventually.of_forall (IsExponent.one_le (p := p))
  change ‖oneEquivLp μ (inclusionOfLeCLM h1 u)‖ ≤ (1 + μ.real univ) * ‖u‖
  rw [(oneEquivLp μ).norm_map]
  exact norm_inclusionOfLeCLM_le _ u

end VariableExponentLp

end FiniteMeasureInclusions

/-! ### 4. General Defect-Integrability Sufficiency Criterion -/

section DefectSufficiency

variable {α : Type*} [MeasurableSpace α]

/-- **Defect-integrability sufficiency criterion**: if `q ≤ᵐ[μ] p` and there exists `r ∈ (0, 1)`
such that `∫⁻ t in {t | q t < p t}, ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) ∂μ < ∞`,
then `MemVarLp p f μ → MemVarLp q f μ`. -/
theorem MemVariableLp.of_ae_le_of_lintegral_lt_top {p q : α → ℝ} [IsExponent p] [IsExponent q]
    {μ : Measure α} (hle : q ≤ᵐ[μ] p) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hint : ∫⁻ t in {t | q t < p t},
      ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) ∂μ < ∞)
    {f : α → ℝ} (hf : MemVarLp p f μ) : MemVarLp q f μ := by
  rcases eq_or_ne (eVarLpNorm p f μ) 0 with hf0 | hf0
  · have hae : f =ᵐ[μ] 0 := (eVarLpNorm_eq_zero_iff_of_isExponent hf.1).mp hf0
    exact ⟨hf.1, (eVarLpNorm_congr_ae hae).trans_lt
      (by simp [eVarLpNorm_zero IsExponent.ae_pos])⟩
  have hfin : eVarLpNorm p f μ ≠ ∞ := hf.2.ne
  set a : ℝ := (eVarLpNorm p f μ).toReal
  have ha0 : 0 < a := ENNReal.toReal_pos hf0 hfin
  have hmod_a : eVarLpModular p (fun t ↦ f t / a) μ ≤ 1 :=
    eVarLpModular_div_eVarLpNorm_le_one_of_isExponent hf.1 hf0 hfin
  have hD_meas : MeasurableSet {t : α | q t < p t} :=
    measurableSet_lt IsExponent.measurable IsExponent.measurable
  let defTerm : α → ℝ≥0∞ := {t : α | q t < p t}.indicator
    fun t ↦ ENNReal.ofReal (r ^ (p t * q t / (p t - q t)))
  have hae_le : ∀ᵐ t ∂μ, ENNReal.ofReal (|(f t / (a / r))| ^ q t) ≤
      ENNReal.ofReal (|f t / a| ^ p t) + defTerm t := by
    filter_upwards [hle] with t hqp
    have hdiv_rew : |f t / (a / r)| = r * |f t / a| := by
      simp only [abs_div, abs_of_pos ha0, abs_of_pos hr0]
      field_simp
    rw [hdiv_rew]
    rcases hqp.eq_or_lt with heq | hlt
    · have hle_pow : (r * |f t / a|) ^ q t ≤ |f t / a| ^ p t := by
        rw [heq]
        exact Real.rpow_le_rpow (by positivity)
          (mul_le_of_le_one_left (abs_nonneg _) hr1.le) (IsExponent.nonneg t)
      exact (ENNReal.ofReal_le_ofReal hle_pow).trans le_self_add
    · have hp0 : 0 < p t := IsExponent.pos t
      have hq0 : 0 < q t := IsExponent.pos t
      set w₁ : ℝ := q t / p t
      set w₂ : ℝ := (p t - q t) / p t
      have hw₁ : 0 ≤ w₁ := by positivity
      have hw₂ : 0 ≤ w₂ := div_nonneg (sub_pos.mpr hlt).le hp0.le
      have hw : w₁ + w₂ = 1 := by
        dsimp [w₁, w₂]; rw [← add_div, add_sub_cancel, div_self hp0.ne']
      have hw₁_le : w₁ ≤ 1 := by linarith
      have hw₂_le : w₂ ≤ 1 := by linarith
      have hpow1 : (|f t / a| ^ p t) ^ w₁ = |f t / a| ^ q t := by
        dsimp [w₁]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne']
      have hpow2 : (r ^ (p t * q t / (p t - q t))) ^ w₂ = r ^ q t := by
        dsimp [w₂]; rw [← Real.rpow_mul hr0.le]; congr 1
        field_simp
      have hyoung : (r * |f t / a|) ^ q t ≤
          |f t / a| ^ p t + r ^ (p t * q t / (p t - q t)) := by
        calc (r * |f t / a|) ^ q t
            = |f t / a| ^ q t * r ^ q t := by
                rw [Real.mul_rpow hr0.le (abs_nonneg _), mul_comm]
          _ = (|f t / a| ^ p t) ^ w₁ * (r ^ (p t * q t / (p t - q t))) ^ w₂ := by
                rw [hpow1, hpow2]
          _ ≤ w₁ * |f t / a| ^ p t + w₂ * r ^ (p t * q t / (p t - q t)) :=
                Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
                  (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hr0.le _) hw
          _ ≤ 1 * |f t / a| ^ p t + 1 * r ^ (p t * q t / (p t - q t)) :=
                add_le_add (mul_le_mul_of_nonneg_right hw₁_le (Real.rpow_nonneg (abs_nonneg _) _))
                  (mul_le_mul_of_nonneg_right hw₂_le (Real.rpow_nonneg hr0.le _))
          _ = |f t / a| ^ p t + r ^ (p t * q t / (p t - q t)) := by ring
      have hdef : defTerm t = ENNReal.ofReal (r ^ (p t * q t / (p t - q t))) := by
        simp [defTerm, hlt]
      rw [hdef]
      exact (ENNReal.ofReal_le_ofReal hyoung).trans_eq
        (ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hr0.le _))
  have hf_div : AEStronglyMeasurable (fun t ↦ f t / a) μ :=
    (hf.1.const_smul a⁻¹).congr (Eventually.of_forall fun t ↦ (div_eq_inv_mul (f t) _).symm)
  have hm_f : AEMeasurable (fun t ↦ ENNReal.ofReal (|f t / a| ^ p t)) μ :=
    (hf_div.norm.aemeasurable.pow IsExponent.aemeasurable).ennreal_ofReal
  have hmod_lt : eVarLpModular q (fun t ↦ f t / (a / r)) μ < ∞ := by
    rw [eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg]
    refine (lintegral_mono_ae hae_le).trans_lt ?_
    rw [lintegral_add_left' hm_f, ← eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg,
      lintegral_indicator hD_meas]
    exact ENNReal.add_lt_top.mpr ⟨hmod_a.trans_lt ENNReal.one_lt_top, hint⟩
  exact ⟨hf.1, eVarLpNorm_lt_top_of_modular_div_lt_top (div_pos ha0 hr0) hmod_lt⟩

end DefectSufficiency

end PaperLib.MeasureTheory

end
