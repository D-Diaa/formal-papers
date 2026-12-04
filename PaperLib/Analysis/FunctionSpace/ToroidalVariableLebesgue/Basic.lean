/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.ToroidalVariableLebesgue.Defs
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_3P2.TorusSmooth

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
import PaperLib.Analysis.MetricMeasure.MaximalFunction
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average

/-!
# Toroidal Variable Lebesgue Calculus, Smooth Density, and Muckenhoupt Power Compression

Core analytical theorems on `UnitAddTorus (Fin n)` ($\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$)
equipped with normalized Haar probability measure `MeasureTheory.volume` and sup-norm metric,
proved under standard Lean axioms:

- **Embeddings, duality, and smooth density**:
  variable-exponent probability-space embeddings $L^{p(\cdot)}(\mathbb{T}^n) \hookrightarrow
  L^{q(\cdot)}(\mathbb{T}^n)$ for $q \le p$, generalized Hölder inequality, norming duality,
  and density of `UnitAddTorus.SmoothMap n` in $L^{p(\cdot)}(\mathbb{T}^n; \mathbb{C})$ for
  $p \in \mathcal{P}_0(\mathbb{T}^n)$.
- **Maximal comparability and class $\mathcal{B}(\mathbb{T}^n)$**:
  sharp $2^n$-domination of the uncentered maximal operator by the centered maximal operator,
  equivalent characterizations of `MemTorusClassB`, upward power-rescaling closure, and zero-dim
  and constant-exponent membership.
- **Muckenhoupt power compression**:
  compressed stability $w \in A_p(\mu) \implies w^\delta \in A_{\delta p + 1 - \delta}(\mu)$ with
  $[w^\delta]_{A_{\delta p + 1 - \delta}} \le [w]_{A_p}^\delta$.

## Main declarations

- `PaperLib.UnitAddTorus.memTorusVarLp_iff_torusVarLpNorm_lt_top`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_le_of_le_everywhere`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_le_torusExpSup`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_torusExpInf_le`,
  `PaperLib.UnitAddTorus.lintegral_mul_le_two_mul_torusVarLpNormENNReal`,
  `PaperLib.UnitAddTorus.torusVarLpNormENNReal_le_iSup_lintegral_mul`,
  `PaperLib.UnitAddTorus.exists_smoothMap_torusVarLpNorm_sub_lt`.
- `PaperLib.UnitAddTorus.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction`,
  `PaperLib.UnitAddTorus.memTorusClassB_iff_maximalFunction`,
  `PaperLib.UnitAddTorus.memTorusClassB_of_div_memTorusClassB`,
  `PaperLib.UnitAddTorus.memTorusClassB_const`.
- `PaperLib.MeasureTheory.muckenhouptConst_rpow_compressed_le`,
  `PaperLib.MeasureTheory.IsMuckenhouptWeight.rpow_compressed`.

## References

- D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio de
  Francia*, Birkhäuser / Springer Basel, 2011, DOI `10.1007/978-3-0348-0072-3`.
- D. Cruz-Uribe, L. Diening, and P. Hästö, *The maximal operator on weighted variable Lebesgue
  spaces*, Fract. Calc. Appl. Anal. **14** (2011), no. 3, 361–374,
  DOI `10.2478/s13540-011-0023-7`.
- X. Fan, J. Shen, and D. Zhao, *Sobolev embedding theorems for spaces $W^{k,p(x)}(\Omega)$*,
  J. Math. Anal. Appl. **262** (2001), no. 2, 749–760, DOI `10.1006/jmaa.2001.7618`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open UnitAddTorus

namespace PaperLib.UnitAddTorus

/-! ### 1. Embeddings, Duality, and Smooth Density in $L^{p(\cdot)}(\mathbb{T}^n)$ -/

section LuxemburgAndDensity

variable {n : ℕ} {p q : UnitAddTorus (Fin n) → ℝ}
  {g g₁ g₂ : UnitAddTorus (Fin n) → ℝ≥0∞}
  {f f₁ f₂ : UnitAddTorus (Fin n) → ℂ}

/-- Equivalence of `MemTorusVarLp p f` with norm finiteness `torusVarLpNorm p f < ⊤` for
$p \in \mathcal{P}_0(\mathbb{T}^n)$. -/
theorem memTorusVarLp_iff_torusVarLpNorm_lt_top (hp : MemTorusP0 p) :
    MemTorusVarLp p f ↔ AEStronglyMeasurable f volume ∧ torusVarLpNorm p f < ⊤ := by
  rw [memTorusVarLp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨η, hη, hmod⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · let M : ℝ := max 1 (torusVarModular p (fun x ↦ (η : ℂ)⁻¹ • f x)).toReal
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM0 : 0 < M := zero_lt_one.trans_le hM1
    let ξ : ℝ := η * M ^ (1 / torusExpInf p)
    have hξ0 : 0 < ξ := mul_pos hη (Real.rpow_pos_of_pos hM0 _)
    refine (torusVarLpNormENNReal_le_of_modular_le_one (ENNReal.ofReal_pos.mpr hξ0)
      ENNReal.ofReal_lt_top ?_).trans_lt ENNReal.ofReal_lt_top
    have hc_le : ∀ x, ENNReal.ofReal ((M ^ (1 / torusExpInf p))⁻¹) ^ p x ≤
        ENNReal.ofReal M⁻¹ := fun x ↦ by
      rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hM0 _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.inv_rpow (Real.rpow_nonneg hM0.le _), ← Real.rpow_mul hM0.le, ← Real.rpow_neg hM0.le,
        ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (neg_le_iff_add_nonneg.mpr (by
        have : 1 ≤ (1 / torusExpInf p) * p x := by
          rw [one_div_mul_eq_div]
          exact (one_le_div (memTorusP0_iff.mp hp).2.2.1).mpr (hp.torusExpInf_le x)
        linarith))
    rw [torusVarModularENNReal_def]
    calc ∫⁻ x, (‖f x‖ₑ / ENNReal.ofReal ξ) ^ p x
      _ ≤ ∫⁻ x, ENNReal.ofReal M⁻¹ * ‖(η : ℂ)⁻¹ • f x‖ₑ ^ p x := lintegral_mono fun x ↦ by
        have hn_η : ‖(η : ℂ)‖ₑ = ENNReal.ofReal η := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hη.le]
        have hdiv : ‖f x‖ₑ / ENNReal.ofReal ξ =
            ENNReal.ofReal (M ^ (1 / torusExpInf p))⁻¹ * ‖(η : ℂ)⁻¹ • f x‖ₑ := by
          dsimp [ξ]
          rw [eNorm_mul, eNorm_inv (by exact_mod_cast hη.ne'), hn_η,
            ENNReal.div_eq_inv_mul, ENNReal.ofReal_mul hη.le,
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hη).ne') (Or.inl ENNReal.ofReal_ne_top),
            ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hM0 _), mul_comm (ENNReal.ofReal η)⁻¹,
            mul_assoc]
        rw [hdiv, ENNReal.mul_rpow_of_nonneg _ _ (hp.pos x).le]
        exact mul_le_mul_left (hc_le x) _
      _ = ENNReal.ofReal M⁻¹ * torusVarModular p (fun x ↦ (η : ℂ)⁻¹ • f x) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, torusVarModular_def,
          torusVarModularENNReal_def]
      _ ≤ ENNReal.ofReal M⁻¹ * ENNReal.ofReal M := mul_le_mul_right
        (ENNReal.ofReal_toReal hmod.ne ▸ ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
      _ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM0.le), inv_mul_cancel₀ hM0.ne',
          ENNReal.ofReal_one]
  · rw [torusVarLpNorm_def, torusVarLpNormENNReal_def] at hlt
    obtain ⟨η, ⟨hη0, hηt, hmod⟩, _⟩ := sInf_lt_iff.mp hlt
    have hηr : 0 < η.toReal := ENNReal.toReal_pos hη0.ne' hηt.ne
    refine ⟨η.toReal, hηr, ?_⟩
    rw [torusVarModular_def, torusVarModularENNReal_congr_ae (g₂ := fun x ↦ ‖f x‖ₑ / η)
      (.of_forall fun x ↦ by
        have hn_η : ‖(η.toReal : ℂ)‖ₑ = η := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hηr.le,
            ENNReal.ofReal_toReal hηt.ne]
        change ‖(η.toReal : ℂ)⁻¹ • f x‖ₑ = ‖f x‖ₑ / η
        rw [smul_eq_mul, eNorm_mul, eNorm_inv (by exact_mod_cast hηr.ne'), hn_η,
          ENNReal.div_eq_inv_mul])]
    exact hmod.trans_lt ENNReal.one_lt_top

/-- Continuous probability-space variable-exponent embedding: if
$q, p \in \mathcal{P}_0(\mathbb{T}^n)$ and $q(x) \le p(x)$ everywhere on $\mathbb{T}^n$, then
$\|g\|_{L^{q(\cdot)}(\mathbb{T}^n)} \le 2^{1/q_-} \|g\|_{L^{p(\cdot)}(\mathbb{T}^n)}$. -/
theorem torusVarLpNormENNReal_le_of_le_everywhere (hq : MemTorusP0 q) (hp : MemTorusP0 p)
    (hqp : ∀ x, q x ≤ p x) :
    torusVarLpNormENNReal q g ≤
      (2 : ℝ≥0∞) ^ (1 / torusExpInf q) * torusVarLpNormENNReal p g := by
  set A := torusVarLpNormENNReal p g
  have hq_inf : 0 < torusExpInf q := (memTorusP0_iff.mp hq).2.2.1
  have hc0 : (2 : ℝ≥0∞) ^ (1 / torusExpInf q) ≠ 0 :=
    (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hc_top : (2 : ℝ≥0∞) ^ (1 / torusExpInf q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hq_inf.le) (by norm_num)
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.mul_top hc0]; exact le_top
  · refine ennreal_le_of_forall_pos_le_add (ENNReal.mul_ne_top hc_top hAt) fun ε hε ↦ ?_
    let c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / torusExpInf q)
    have hct : c < ⊤ := lt_top_iff_ne_top.mpr hc_top
    let B : ℝ≥0∞ := A + ENNReal.ofReal ε / c
    have hB0 : 0 < B :=
      (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' hct.ne).trans_le le_add_self
    have hBt : B < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hAt,
      lt_top_iff_ne_top.mpr (ENNReal.div_ne_top ENNReal.ofReal_ne_top hc0)⟩
    have hmB : ∫⁻ x, (g x / B) ^ p x ≤ 1 := (torusVarLpNormENNReal_le_one_iff hp).mp <| by
      simp_rw [ENNReal.div_eq_inv_mul]
      rw [torusVarLpNormENNReal_const_mul hp.pos (ENNReal.inv_ne_top.mpr hB0.ne')]
      exact (mul_le_mul_right (le_self_add : A ≤ B) _).trans_eq
        (ENNReal.inv_mul_cancel hB0.ne' hBt.ne)
    have hmod : torusVarModularENNReal q (fun x ↦ g x / (c * B)) ≤ 1 := by
      rw [torusVarModularENNReal_def]
      have hpt : ∀ x, (g x / (c * B)) ^ q x ≤ 2⁻¹ + 2⁻¹ * (g x / B) ^ p x := fun x ↦ by
        have hc_ge : 2 ≤ c ^ q x := by
          calc (2 : ℝ≥0∞) = c ^ torusExpInf q := by
                dsimp [c]
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_inf.ne', ENNReal.rpow_one]
            _ ≤ c ^ q x := ENNReal.rpow_le_rpow_of_exponent_le
              (ENNReal.one_le_rpow (by norm_num) (one_div_pos.mpr hq_inf))
              (hq.torusExpInf_le x)
        have h1 : (g x / B) ^ q x ≤ 1 + (g x / B) ^ p x := by
          rcases le_or_gt (g x / B) 1 with hle1 | hgt1
          · exact (ENNReal.rpow_le_one hle1 (hq.pos x).le).trans le_self_add
          · exact (ENNReal.rpow_le_rpow_of_exponent_le hgt1.le (hqp x)).trans le_add_self
        have hdiv : g x / (c * B) = c⁻¹ * (g x / B) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hc0) (Or.inl hc_top), mul_assoc]
        calc (g x / (c * B)) ^ q x
          _ = (c ^ q x)⁻¹ * (g x / B) ^ q x := by
            rw [hdiv, ENNReal.mul_rpow_of_nonneg _ _ (hq.pos x).le,
              ENNReal.inv_rpow]
          _ ≤ 2⁻¹ * (1 + (g x / B) ^ p x) :=
            mul_le_mul (ENNReal.inv_le_inv.mpr hc_ge) h1 zero_le zero_le
          _ = 2⁻¹ + 2⁻¹ * (g x / B) ^ p x := by ring
      calc ∫⁻ x, (g x / (c * B)) ^ q x
        _ ≤ ∫⁻ x, (2⁻¹ + 2⁻¹ * (g x / B) ^ p x) := lintegral_mono hpt
        _ = 2⁻¹ * 1 + 2⁻¹ * ∫⁻ x, (g x / B) ^ p x := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
            lintegral_const_mul' _ _ (by norm_num)]
        _ ≤ 2⁻¹ * 1 + 2⁻¹ * 1 := add_le_add_right (mul_le_mul_right hmB _) _
        _ = 1 := by simp [ENNReal.inv_two_add_inv_two]
    calc torusVarLpNormENNReal q g
      _ ≤ c * B := torusVarLpNormENNReal_le_of_modular_le_one
        (ENNReal.mul_pos hc0 hB0.ne') (ENNReal.mul_lt_top hct hBt) hmod
      _ = c * A + ENNReal.ofReal ε := by
        dsimp [B]; rw [mul_add, ENNReal.mul_div_cancel hc0 hc_top]

/-- Upper probability-space embedding
$L^{p_+}(\mathbb{T}^n) \hookrightarrow L^{p(\cdot)}(\mathbb{T}^n)$:
$\|g\|_{L^{p(\cdot)}(\mathbb{T}^n)} \le 2^{1/p_-} \|g\|_{L^{p_+}(\mathbb{T}^n)}$. -/
theorem torusVarLpNormENNReal_le_torusExpSup (hp : MemTorusP0 p) :
    torusVarLpNormENNReal p g ≤
      (2 : ℝ≥0∞) ^ (1 / torusExpInf p) * torusVarLpNormENNReal (fun _ ↦ torusExpSup p) g :=
  torusVarLpNormENNReal_le_of_le_everywhere hp (memTorusP0_const hp.torusExpSup_pos)
    fun x ↦ hp.le_torusExpSup x

/-- Lower probability-space embedding
$L^{p(\cdot)}(\mathbb{T}^n) \hookrightarrow L^{p_-}(\mathbb{T}^n)$:
$\|g\|_{L^{p_-}(\mathbb{T}^n)} \le 2^{1/p_-} \|g\|_{L^{p(\cdot)}(\mathbb{T}^n)}$. -/
theorem torusVarLpNormENNReal_torusExpInf_le (hp : MemTorusP0 p) :
    torusVarLpNormENNReal (fun _ ↦ torusExpInf p) g ≤
      (2 : ℝ≥0∞) ^ (1 / torusExpInf p) * torusVarLpNormENNReal p g := by
  simpa [torusExpInf_const] using
    torusVarLpNormENNReal_le_of_le_everywhere (memTorusP0_const (memTorusP0_iff.mp hp).2.2.1) hp
      fun x ↦ hp.torusExpInf_le x

/-- **Generalized Hölder inequality** on `UnitAddTorus (Fin n)` for
$p \in \mathcal{P}(\mathbb{T}^n)$:
$\int_{\mathbb{T}^n} g_1 g_2 \le 2\,\|g_1\|_{L^{p(\cdot)}} \|g_2\|_{L^{p'(\cdot)}}$. -/
theorem lintegral_mul_le_two_mul_torusVarLpNormENNReal (hp : MemTorusP p)
    (hg₁ : AEMeasurable g₁ volume) (hg₂ : AEMeasurable g₂ volume) :
    ∫⁻ x, g₁ x * g₂ x ≤
      2 * torusVarLpNormENNReal p g₁ * torusVarLpNormENNReal (torusConjExponent p) g₂ := by
  have hp0 := hp.memTorusP1.memTorusP0
  have hq0 := hp.torusConjExponent.memTorusP1.memTorusP0
  set A₁ := torusVarLpNormENNReal p g₁
  set A₂ := torusVarLpNormENNReal (torusConjExponent p) g₂
  have hae_zero_of_norm : ∀ {r : UnitAddTorus (Fin n) → ℝ} {h : UnitAddTorus (Fin n) → ℝ≥0∞},
      MemTorusP0 r → AEMeasurable h volume → torusVarLpNormENNReal r h = 0 → h =ᵐ[volume] 0 := by
    intro r h hr hhm hn0
    have hr_inf : 0 < torusExpInf r := (memTorusP0_iff.mp hr).2.2.1
    have hinf_lt : torusVarLpNormENNReal (fun _ ↦ torusExpInf r) h = 0 :=
      le_antisymm ((torusVarLpNormENNReal_torusExpInf_le hr).trans (by rw [hn0, mul_zero])) zero_le
    have hcon := (torusVarLpNormENNReal_const hr_inf h).symm
    rw [hinf_lt, ENNReal.rpow_eq_zero_iff] at hcon
    have hint0 : ∫⁻ x, h x ^ torusExpInf r = 0 := by
      rcases hcon with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact h0
      · exact absurd hneg (not_lt_of_ge (one_div_pos.mpr hr_inf).le)
    have hae_pow := (lintegral_eq_zero_iff' (hhm.pow_const _)).mp hint0
    exact hae_pow.mono fun x hx ↦ by
      have hx' : h x ^ torusExpInf r = 0 := hx
      rw [ENNReal.rpow_eq_zero_iff] at hx'
      rcases hx' with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact h0
      · exact absurd hneg (not_lt_of_ge hr_inf.le)
  by_cases hA₁0 : A₁ = 0
  · have hae : g₁ =ᵐ[volume] 0 := hae_zero_of_norm hp0 hg₁ hA₁0
    have hmul0 : (fun x ↦ g₁ x * g₂ x) =ᵐ[volume] 0 := hae.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae hmul0]
    simp [hA₁0]
  · by_cases hA₂0 : A₂ = 0
    · have hae : g₂ =ᵐ[volume] 0 := hae_zero_of_norm hq0 hg₂ hA₂0
      have hmul0 : (fun x ↦ g₁ x * g₂ x) =ᵐ[volume] 0 := hae.mono fun x hx ↦ by simp [hx]
      rw [lintegral_congr_ae hmul0]
      simp [hA₂0]
    · by_cases hA₁t : A₁ = ⊤
      · rw [hA₁t, ENNReal.mul_top (by norm_num), ENNReal.top_mul hA₂0]; exact le_top
      · by_cases hA₂t : A₂ = ⊤
        · rw [hA₂t, ENNReal.mul_top (mul_ne_zero (by norm_num) hA₁0)]; exact le_top
        · have hmod₁ := torusVarModularENNReal_div_norm_eq_one hp0 (pos_iff_ne_zero.mpr hA₁0)
            (lt_top_iff_ne_top.mpr hA₁t)
          have hmod₂ := torusVarModularENNReal_div_norm_eq_one hq0 (pos_iff_ne_zero.mpr hA₂0)
            (lt_top_iff_ne_top.mpr hA₂t)
          have hyoung : ∀ x, (g₁ x / A₁) * (g₂ x / A₂) ≤
              (g₁ x / A₁) ^ p x + (g₂ x / A₂) ^ torusConjExponent p x := fun x ↦ by
            have hpq := holderConjugate_torusConjExponent (hp.one_lt x)
            exact (ENNReal.young_inequality (g₁ x / A₁) (g₂ x / A₂) hpq).trans <| add_le_add
              (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right'
                (ENNReal.one_le_ofReal.mpr (hp.one_lt x).le)))
              (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right'
                (ENNReal.one_le_ofReal.mpr (hp.torusConjExponent.one_lt x).le)))
          have hdiv_int : ∫⁻ x, (g₁ x / A₁) * (g₂ x / A₂) ≤ 2 := by
            calc ∫⁻ x, (g₁ x / A₁) * (g₂ x / A₂)
              _ ≤ ∫⁻ x, ((g₁ x / A₁) ^ p x + (g₂ x / A₂) ^ torusConjExponent p x) :=
                lintegral_mono hyoung
              _ = torusVarModularENNReal p (fun x ↦ g₁ x / A₁) +
                    torusVarModularENNReal (torusConjExponent p) (fun x ↦ g₂ x / A₂) := by
                rw [lintegral_add_left' (aemeasurable_ennreal_rpow_of_pos (hg₁.div_const A₁)
                  (memTorusP_iff.mp hp).1 hp0.pos), torusVarModularENNReal_def,
                  torusVarModularENNReal_def]
              _ = 1 + 1 := by rw [hmod₁, hmod₂]
              _ = 2 := one_add_one_eq_two
          have hscale : ∫⁻ x, g₁ x * g₂ x =
              A₁ * A₂ * ∫⁻ x, (g₁ x / A₁) * (g₂ x / A₂) := by
            rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA₁t hA₂t)]
            refine lintegral_congr fun x ↦ ?_
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            calc g₁ x * g₂ x
              _ = (A₁ * A₁⁻¹) * (A₂ * A₂⁻¹) * (g₁ x * g₂ x) := by
                rw [ENNReal.mul_inv_cancel hA₁0 hA₁t, ENNReal.mul_inv_cancel hA₂0 hA₂t,
                  one_mul, one_mul]
              _ = (A₁ * A₂) * (A₁⁻¹ * g₁ x * (A₂⁻¹ * g₂ x)) := by ring
          calc ∫⁻ x, g₁ x * g₂ x
            _ = A₁ * A₂ * ∫⁻ x, (g₁ x / A₁) * (g₂ x / A₂) := hscale
            _ ≤ A₁ * A₂ * 2 := mul_le_mul_right hdiv_int _
            _ = 2 * A₁ * A₂ := by ring

/-- **Norming duality lower bound** on `UnitAddTorus (Fin n)` for $p \in \mathcal{P}(\mathbb{T}^n)$:
every measurable $u$ with $\|u\|_{L^{p(\cdot)}} < \infty$ is bounded above by the supremum of
$\int_{\mathbb{T}^n} u h$ over measurable finite-valued $h$ with $\|h\|_{L^{p'(\cdot)}} \le 1$. -/
theorem torusVarLpNormENNReal_le_iSup_lintegral_mul (hp : MemTorusP p)
    {u : UnitAddTorus (Fin n) → ℝ≥0∞} (hum : Measurable u)
    (hu_lt : torusVarLpNormENNReal p u < ⊤) :
    torusVarLpNormENNReal p u ≤
      ⨆ (h : UnitAddTorus (Fin n) → ℝ≥0∞) (_ : Measurable h) (_ : ∀ x, h x < ⊤)
        (_ : torusVarLpNormENNReal (torusConjExponent p) h ≤ 1), ∫⁻ x, u x * h x := by
  have hp0 := hp.memTorusP1.memTorusP0
  have hq0 := hp.torusConjExponent.memTorusP1.memTorusP0
  set A := torusVarLpNormENNReal p u
  by_cases hA0 : A = 0
  · rw [hA0]; exact zero_le
  · have hmod := torusVarModularENNReal_div_norm_eq_one hp0 (pos_iff_ne_zero.mpr hA0) hu_lt
    let h : UnitAddTorus (Fin n) → ℝ≥0∞ :=
      fun x ↦ if u x = ⊤ then 0 else (u x / A) ^ (p x - 1)
    have hhm : Measurable h := Measurable.ite (measurableSet_eq_fun hum measurable_const)
      measurable_const ((hum.div_const A).pow ((memTorusP_iff.mp hp).1.sub measurable_const))
    have hfin : ∀ x, h x < ⊤ := fun x ↦ by
      dsimp [h]; split_ifs with htop
      · exact ENNReal.zero_lt_top
      · exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (hp.one_lt x).le)
          (ENNReal.div_ne_top htop hA0)
    have hae_fin : ∀ᵐ x ∂volume, u x < ⊤ :=
      ae_lt_top_of_torusVarLpNormENNReal_lt_top hp0 hum.aemeasurable hu_lt
    have hae_eq : ∀ᵐ x ∂volume, h x ^ torusConjExponent p x = (u x / A) ^ p x :=
      hae_fin.mono fun x hx ↦ by
        dsimp [h]
        split_ifs with htop
        · exact absurd htop hx.ne
        · rw [torusConjExponent_apply, ← ENNReal.rpow_mul,
            mul_div_cancel₀ (p x) (sub_pos.mpr (hp.one_lt x)).ne']
    have hhq : torusVarLpNormENNReal (torusConjExponent p) h ≤ 1 := by
      refine (torusVarLpNormENNReal_le_one_iff hq0).mpr ?_
      rw [torusVarModularENNReal_def, lintegral_congr_ae hae_eq]
      exact hmod.le
    have hint_eq : ∫⁻ x, u x * h x = A := by
      have hae_prod : (fun x ↦ u x * h x) =ᵐ[volume] fun x ↦ A * (u x / A) ^ p x :=
        hae_fin.mono fun x hx ↦ by
          dsimp [h]
          split_ifs with htop
          · exact absurd htop hx.ne
          · calc u x * (u x / A) ^ (p x - 1)
              _ = A * (u x / A) * (u x / A) ^ (p x - 1) := by
                rw [ENNReal.mul_div_cancel' (fun h ↦ absurd h hA0) (fun h ↦ absurd h hu_lt.ne)]
              _ = A * ((u x / A) ^ (1 : ℝ) * (u x / A) ^ (p x - 1)) := by
                rw [ENNReal.rpow_one, mul_assoc]
              _ = A * (u x / A) ^ p x := by
                congr 1
                by_cases hu0 : u x = 0
                · simp [hu0, ENNReal.zero_rpow_of_pos (hp0.pos x)]
                · have hdiv0 : u x / A ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hu0, hu_lt.ne⟩
                  have hdiv_t : u x / A ≠ ⊤ := ENNReal.div_ne_top hx.ne hA0
                  rw [← ENNReal.rpow_add 1 (p x - 1) hdiv0 hdiv_t, add_sub_cancel]
      rw [lintegral_congr_ae hae_prod, lintegral_const_mul' _ _ hu_lt.ne,
        ← torusVarModularENNReal_def, hmod, mul_one]
    exact hint_eq ▸ le_iSup₂_of_le h hhm (le_iSup₂_of_le hfin hhq le_rfl)

/-- **Smooth density in $L^{p(\cdot)}(\mathbb{T}^n; \mathbb{C})$**: for every
$p \in \mathcal{P}_0(\mathbb{T}^n)$, $f \in L^{p(\cdot)}(\mathbb{T}^n; \mathbb{C})$, and
$\varepsilon > 0$, there exists a smooth function $\varphi \in C^\infty(\mathbb{T}^n; \mathbb{C})$
such that $\|f - \varphi\|_{L^{p(\cdot)}(\mathbb{T}^n)} < \varepsilon$. -/
theorem exists_smoothMap_torusVarLpNorm_sub_lt (hp : MemTorusP0 p) (hf : MemTorusVarLp p f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : SmoothMap n, torusVarLpNorm p (fun x ↦ f x - φ x) < ENNReal.ofReal ε := by
  have hfm : AEStronglyMeasurable f volume := (memTorusVarLp_iff.mp hf).1
  let f₀ : UnitAddTorus (Fin n) → ℂ := hfm.mk f
  have hf₀_ae : f =ᵐ[volume] f₀ := hfm.ae_eq_mk
  let s : ℝ := min 1 (torusExpInf p)
  let Cs : ℝ := (2 : ℝ) ^ (1 / s)
  have hCs0 : 0 < Cs := Real.rpow_pos_of_pos zero_lt_two _
  let δ : ℝ := ε / (3 * Cs)
  have hδ0 : 0 < δ := div_pos hε (mul_pos (by norm_num) hCs0)
  have hn_δ : ‖(δ : ℂ)‖ₑ = ENNReal.ofReal δ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  let trunc : ℕ → UnitAddTorus (Fin n) → ℂ := fun M x ↦ if ‖f₀ x‖ ≤ M then f₀ x else 0
  let rem : ℕ → UnitAddTorus (Fin n) → ℝ≥0∞ :=
    fun M x ↦ ‖(δ : ℂ)⁻¹ • (f₀ x - trunc M x)‖ₑ ^ p x
  have hrem_meas : ∀ M, Measurable (rem M) := fun M ↦ by
    have htm : Measurable (trunc M) := Measurable.ite
      (measurableSet_le hfm.stronglyMeasurable_mk.norm.measurable measurable_const)
      hfm.stronglyMeasurable_mk.measurable measurable_const
    exact ((hfm.stronglyMeasurable_mk.measurable.sub htm).const_smul
      ((δ : ℂ)⁻¹)).eNorm.pow (memTorusP0_iff.mp hp).1
  have hrem_bound : ∀ M x, rem M x ≤ ‖(δ : ℂ)⁻¹ • f₀ x‖ₑ ^ p x := fun M x ↦ by
    dsimp [rem, trunc]; split_ifs
    · simp [ENNReal.zero_rpow_of_pos (hp.pos x)]
    · rw [sub_zero]
  have hrem_anti : Antitone rem := fun M N hMN x ↦ by
    dsimp [rem, trunc]; split_ifs with h1 h2 h3
    · exact le_rfl
    · simp [ENNReal.zero_rpow_of_pos (hp.pos x)]
    · exact absurd (h3.trans (Nat.cast_le.mpr hMN)) h1
    · exact le_rfl
  obtain ⟨η, hη0, hmod_η⟩ := (memTorusVarLp_iff.mp hf).2
  have hη_norm : torusVarLpNorm p f < ⊤ :=
    (memTorusVarLp_iff_torusVarLpNorm_lt_top hp).mp hf |>.2
  have hrem_int0 : ∫⁻ x, rem 0 x < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (hrem_bound 0)) ?_
    have hc_le : ∀ x, ‖(δ : ℂ)⁻¹ • f₀ x‖ₑ ^ p x ≤
        ENNReal.ofReal ((max 1 (η / δ)) ^ torusExpSup p) * ‖(η : ℂ)⁻¹ • f₀ x‖ₑ ^ p x :=
      fun x ↦ by
        let r : ℝ := max 1 (η / δ)
        have hr1 : 1 ≤ r := le_max_left _ _
        have hr0 : 0 < r := zero_lt_one.trans_le hr1
        have hn_eq : ‖(δ : ℂ)⁻¹ • f₀ x‖ₑ = ENNReal.ofReal (η / δ) * ‖(η : ℂ)⁻¹ • f₀ x‖ₑ := by
          rw [smul_eq_mul, smul_eq_mul, eNorm_mul, eNorm_mul, eNorm_inv (by exact_mod_cast hδ0.ne'),
            eNorm_inv (by exact_mod_cast hη0.ne'), hn_δ,
            show ‖(η : ℂ)‖ₑ = ENNReal.ofReal η by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hη0.le],
            ENNReal.ofReal_div_of_pos hδ0, div_eq_mul_inv, mul_comm (ENNReal.ofReal η),
            mul_assoc (ENNReal.ofReal δ)⁻¹, ← mul_assoc (ENNReal.ofReal η),
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hη0).ne' ENNReal.ofReal_ne_top, one_mul,
            mul_comm (ENNReal.ofReal δ)⁻¹]
        calc ‖(δ : ℂ)⁻¹ • f₀ x‖ₑ ^ p x
          _ ≤ (ENNReal.ofReal r * ‖(η : ℂ)⁻¹ • f₀ x‖ₑ) ^ p x := by
            refine ENNReal.rpow_le_rpow ?_ (hp.pos x).le
            rw [hn_eq]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
          _ = ENNReal.ofReal r ^ p x * ‖(η : ℂ)⁻¹ • f₀ x‖ₑ ^ p x :=
            ENNReal.mul_rpow_of_nonneg _ _ (hp.pos x).le
          _ ≤ (ENNReal.ofReal r) ^ torusExpSup p * ‖(η : ℂ)⁻¹ • f₀ x‖ₑ ^ p x :=
            mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hr1)
              (hp.le_torusExpSup x)) _
          _ = ENNReal.ofReal (r ^ torusExpSup p) * ‖(η : ℂ)⁻¹ • f₀ x‖ₑ ^ p x := by
            rw [ENNReal.ofReal_rpow_of_pos hr0]
    refine (lintegral_mono hc_le).trans_lt ?_
    have hm_rhs : Measurable fun x ↦ ‖(η : ℂ)⁻¹ • f₀ x‖ₑ ^ p x :=
      ((hfm.stronglyMeasurable_mk.measurable.const_smul ((η : ℂ)⁻¹)).eNorm).pow
        (memTorusP0_iff.mp hp).1
    rw [lintegral_const_mul _ hm_rhs]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [torusVarModular_def, torusVarModularENNReal_def] at hmod_η
    exact (lintegral_congr_ae (hf₀_ae.symm.mono fun x hx ↦ by dsimp; rw [hx])).trans_lt hmod_η
  have hrem_iInf : (⨅ M : ℕ, ∫⁻ x, rem M x) = 0 := by
    rw [← lintegral_iInf (fun M ↦ hrem_meas M) hrem_anti hrem_int0.ne]
    refine (lintegral_eq_zero_iff' (AEMeasurable.iInf fun M ↦ (hrem_meas M).aemeasurable)).mpr
      (.of_forall fun x ↦ ?_)
    refine le_antisymm (iInf_le_of_le ⌈‖f₀ x‖⌉₊ ?_) zero_le
    have hceil : ‖f₀ x‖ ≤ (⌈‖f₀ x‖⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [rem, trunc]; simp [hceil, ENNReal.zero_rpow_of_pos (hp.pos x)]
  obtain ⟨M, hM_lt⟩ := iInf_lt_iff.mp (hrem_iInf ▸ (zero_lt_one : (0 : ℝ≥0∞) < 1))
  let fM := trunc M
  have hfM_sm : StronglyMeasurable fM := StronglyMeasurable.ite
    (measurableSet_le hfm.stronglyMeasurable_mk.norm.measurable measurable_const)
    hfm.stronglyMeasurable_mk stronglyMeasurable_const
  have hfM_diff : torusVarLpNorm p (f - fM) ≤ ENNReal.ofReal δ := by
    rw [torusVarLpNorm_def, torusVarLpNormENNReal_congr_ae
      (hf₀_ae.mono fun x hx ↦ by
        change ‖f x - fM x‖ₑ = ‖f₀ x - fM x‖ₑ
        rw [hx])]
    refine torusVarLpNormENNReal_le_of_modular_le_one (ENNReal.ofReal_pos.mpr hδ0)
      ENNReal.ofReal_lt_top ?_
    rw [torusVarModularENNReal_def]
    refine (lintegral_congr fun x ↦ ?_).trans_le hM_lt.le
    change (‖f₀ x - fM x‖ₑ / ENNReal.ofReal δ) ^ p x = ‖(δ : ℂ)⁻¹ • (f₀ x - fM x)‖ₑ ^ p x
    rw [smul_eq_mul, eNorm_mul, eNorm_inv (by exact_mod_cast hδ0.ne'), hn_δ, ENNReal.div_eq_inv_mul]
  let r : ℝ := max 1 (torusExpSup p)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_fact : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr1⟩
  have hfM_lp : MemLp fM (ENNReal.ofReal r) volume := MemLp.of_bound hfM_sm.aestronglyMeasurable M
    (.of_forall fun x ↦ by dsimp [fM, trunc]; split_ifs with hx; exacts [hx, by simp])
  let η₁ : ℝ := δ / (2 * 2 ^ (1 / torusExpInf p))
  have hη₁ : 0 < η₁ := div_pos hδ0 (mul_pos zero_lt_two (Real.rpow_pos_of_pos zero_lt_two _))
  obtain ⟨_, ⟨g, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp
    (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus (Fin n))) ℂ
      (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top (hfM_lp.toLp fM)) η₁ hη₁
  have hg_cl : g ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := Fin n))) :
      Set C(UnitAddTorus (Fin n), ℂ)) := by
    change g ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin n)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hg_cl η₁ hη₁
  have hP_smooth : ⇑P ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
    Submodule.span_induction
      (fun _ ⟨k, hk⟩ ↦ hk ▸ TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k)
      (TauCeti.UnitAddTorus.smoothFunctions (Fin n)).zero_mem
      (fun _ _ _ _ ha hb ↦ (TauCeti.UnitAddTorus.smoothFunctions (Fin n)).add_mem ha hb)
      (fun c _ _ ha ↦ (TauCeti.UnitAddTorus.smoothFunctions (Fin n)).smul_mem c ha) hP_mem
  let φ : SmoothMap n := ⟨⇑P, TauCeti.UnitAddTorus.mem_smoothFunctions.mp hP_smooth⟩
  have hfM_φ_lp : eLpNorm (fM - ⇑φ) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (2 * η₁) := by
    let uLp : Lp ℂ (ENNReal.ofReal r) volume :=
      hfM_lp.toLp fM - ContinuousMap.toLp (ENNReal.ofReal r) volume ℂ g
    have h1 : eLpNorm (fM - ⇑g) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal η₁ := by
      have hcongr : (fM - ⇑g) =ᵐ[volume] ⇑uLp :=
        (hfM_lp.coeFn_toLp.sub (ContinuousMap.coeFn_toLp volume g)).symm.trans
          (Lp.coeFn_sub _ _).symm
      rw [eLpNorm_congr_ae hcongr, ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top uLp).ne,
        ← Lp.norm_def]
      rw [dist_eq_norm] at hg_dist; exact ENNReal.ofReal_le_ofReal hg_dist.le
    have h2 : eLpNorm (⇑g - ⇑φ) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal η₁ := by
      refine (eLpNorm_le_of_ae_bound
        ((g.continuous.sub φ.continuous).aestronglyMeasurable) (C := η₁)
        (Filter.Eventually.of_forall fun x ↦
          (ContinuousMap.norm_coe_le_norm (g - P) x).trans
            (dist_eq_norm g P ▸ hP_dist.le))).trans_eq (by simp)
    rw [show (fM - ⇑φ) = (fM - ⇑g) + (⇑g - ⇑φ) from funext fun x ↦ (sub_add_sub_cancel _ _ _).symm,
      show 2 * η₁ = η₁ + η₁ by ring, ENNReal.ofReal_add hη₁.le hη₁.le]
    exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hr1)).trans (add_le_add h1 h2)
  have hfM_φ_var : torusVarLpNorm p (fM - ⇑φ) ≤ ENNReal.ofReal δ := by
    have hasm : AEStronglyMeasurable (fM - ⇑φ) volume :=
      hfM_sm.aestronglyMeasurable.sub φ.continuous.aestronglyMeasurable
    have hconst_eq : torusVarLpNormENNReal (fun _ ↦ torusExpSup p) (fun x ↦ ‖(fM - ⇑φ) x‖ₑ) =
        eLpNorm (fM - ⇑φ) (ENNReal.ofReal (torusExpSup p)) volume := by
      rw [torusVarLpNormENNReal_const hp.torusExpSup_pos,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp.torusExpSup_pos).ne'
          ENNReal.ofReal_ne_top hasm, ENNReal.toReal_ofReal hp.torusExpSup_pos.le]
    rw [torusVarLpNorm_def]
    calc torusVarLpNormENNReal p (fun x ↦ ‖(fM - ⇑φ) x‖ₑ)
      _ ≤ (2 : ℝ≥0∞) ^ (1 / torusExpInf p) * ENNReal.ofReal (2 * η₁) :=
        (torusVarLpNormENNReal_le_torusExpSup hp).trans <| mul_le_mul_right (hconst_eq ▸
          (eLpNorm_le_eLpNorm_of_exponent_le
            (ENNReal.ofReal_le_ofReal (le_max_right _ _))).trans hfM_φ_lp) _
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos zero_lt_two,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
        congr 1; dsimp [η₁]; field_simp [(Real.rpow_pos_of_pos zero_lt_two (1 / torusExpInf p)).ne']
  refine ⟨φ, ?_⟩
  rw [show (fun x ↦ f x - φ x) = (f - fM) + (fM - ⇑φ) from
    funext fun x ↦ (sub_add_sub_cancel _ _ _).symm]
  calc torusVarLpNorm p ((f - fM) + (fM - ⇑φ))
    _ ≤ (2 : ℝ≥0∞) ^ (1 / s) * (ENNReal.ofReal δ + ENNReal.ofReal δ) :=
      (torusVarLpNorm_add_le_rpow_two_mul hp (hfm.sub hfM_sm.aestronglyMeasurable)).trans
        (mul_le_mul_right (add_le_add hfM_diff hfM_φ_var) _)
    _ = ENNReal.ofReal (2 * ε / 3) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos zero_lt_two,
        ← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
      congr 1; dsimp [δ, Cs]; field_simp [hCs0.ne']; ring
    _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)

end LuxemburgAndDensity

/-! ### 2. Maximal Comparability and Class $\mathcal{B}(\mathbb{T}^n)$ -/

section MaximalAndClassB

/-- Sharp pointwise domination of the uncentered maximal operator on `UnitAddTorus (Fin n)` by
$2^n$ times the centered maximal operator. -/
theorem uncenteredMaximalFunction_le_two_pow_mul_maximalFunction {n : ℕ} {F : Type*} [ENorm F]
    (f : UnitAddTorus (Fin n) → F) (x : UnitAddTorus (Fin n)) :
    TauCeti.uncenteredMaximalFunction volume f x ≤
      (2 : ℝ≥0∞) ^ n * TauCeti.maximalFunction volume f x := by
  refine TauCeti.uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hr : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hx)
  have hsub : Metric.ball y r ⊆ Metric.ball x (2 * r) := fun z hz ↦
    mem_ball.mpr ((dist_triangle_right z x y).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hx)).trans_eq (two_mul r).symm))
  have hvol_le : volume (Metric.ball x (2 * r)) ≤ (2 : ℝ≥0∞) ^ n * volume (Metric.ball y r) := by
    rw [volume_ball x (by positivity), volume_ball y hr, ← mul_pow]
    refine pow_le_pow_left' ?_ n
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal
      (mul_min_of_nonneg 1 (2 * r) zero_le_two ▸ min_le_min (by norm_num) (by linarith))
  have hy := volume_ball_pos_and_lt_top y hr
  have hx_top := (volume_ball_pos_and_lt_top x (mul_pos zero_lt_two hr)).2.ne
  rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl hy.1.ne') (Or.inl hy.2.ne)]
  calc ∫⁻ z in Metric.ball y r, ‖f z‖ₑ
    _ ≤ ∫⁻ z in Metric.ball x (2 * r), ‖f z‖ₑ :=
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ = volume (Metric.ball x (2 * r)) * ⨍⁻ z in Metric.ball x (2 * r), ‖f z‖ₑ :=
      (measure_mul_setLAverage _ hx_top).symm
    _ ≤ ((2 : ℝ≥0∞) ^ n * volume (Metric.ball y r)) * TauCeti.maximalFunction volume f x :=
      mul_le_mul hvol_le (TauCeti.setLAverage_le_maximalFunction volume f x (by positivity))
        zero_le zero_le
    _ = (2 : ℝ≥0∞) ^ n * TauCeti.maximalFunction volume f x * volume (Metric.ball y r) := by ring

/-- Every `MemTorusClassB` bound holds unconditionally for all
$g \colon \mathbb{T}^n \to [0, \infty]$. -/
theorem MemTorusClassB.exists_bound_forall {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    (hp : MemTorusClassB p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g) ≤
        ENNReal.ofReal C * torusVarLpNormENNReal p g := by
  obtain ⟨_, C, hC, hbound⟩ := memTorusClassB_iff.mp hp
  refine ⟨C, hC, fun g ↦ ?_⟩
  by_cases hlt : torusVarLpNormENNReal p g < ⊤
  · exact hbound g hlt
  · rw [not_lt, top_le_iff] at hlt
    rw [hlt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top

/-- Equivalence of `MemTorusClassB` between the uncentered and centered Hardy–Littlewood maximal
operators on `UnitAddTorus (Fin n)`. -/
theorem memTorusClassB_iff_maximalFunction {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    MemTorusClassB p ↔ MemTorusP p ∧ ∃ C : ℝ, 0 < C ∧ ∀ g : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal p g < ⊤ →
        torusVarLpNormENNReal p (TauCeti.maximalFunction volume g) ≤
          ENNReal.ofReal C * torusVarLpNormENNReal p g := by
  rw [memTorusClassB_iff]
  refine and_congr_right fun hp ↦ ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun g hg ↦
    (torusVarLpNormENNReal_mono (fun x ↦ (hp.memTorusP1.memTorusP0.pos x).le) fun x ↦
      TauCeti.maximalFunction_le_uncenteredMaximalFunction volume g x).trans (hb g hg)⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨(2 : ℝ) ^ n * C, by positivity, fun g hg ↦ ?_⟩⟩
  calc torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g)
    _ ≤ (2 : ℝ≥0∞) ^ n * torusVarLpNormENNReal p (TauCeti.maximalFunction volume g) :=
      (torusVarLpNormENNReal_mono (fun x ↦ (hp.memTorusP1.memTorusP0.pos x).le) fun x ↦
        uncenteredMaximalFunction_le_two_pow_mul_maximalFunction g x).trans_eq
        (torusVarLpNormENNReal_const_mul hp.memTorusP1.memTorusP0.pos
          (ENNReal.pow_lt_top (by norm_num)).ne)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * C) * torusVarLpNormENNReal p g := by
      refine (mul_le_mul_right (hb g hg) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, mul_assoc]

/-- Measurable lower-envelope reduction for `TauCeti.uncenteredMaximalFunction` on
`UnitAddTorus (Fin n)`. -/
lemma exists_measurable_le_uncenteredMaximalFunction_eq {n : ℕ}
    (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    ∃ h : UnitAddTorus (Fin n) → ℝ≥0∞, Measurable h ∧ h ≤ g ∧
      TauCeti.uncenteredMaximalFunction volume h =
        TauCeti.uncenteredMaximalFunction volume g := by
  obtain ⟨h, hhm, hle, hset⟩ := exists_measurable_le_forall_setLIntegral_eq volume g
  refine ⟨h, hhm, hle, funext fun x ↦ ?_⟩
  rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
  refine iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  simp only [setLAverage_eq, eNorm_eq_self]; rw [hset (Metric.ball y r)]

/-- Equivalence of `MemTorusClassB p` with boundedness on complex-valued functions
`MemTorusVarLp p f`. -/
theorem memTorusClassB_iff_memTorusVarLp {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ} :
    MemTorusClassB p ↔ MemTorusP p ∧ ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin n) → ℂ,
      MemTorusVarLp p f →
        torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume f) ≤
          ENNReal.ofReal C * torusVarLpNorm p f := by
  rw [memTorusClassB_iff]
  refine and_congr_right fun hp ↦ ⟨fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun f hf ↦ ?_⟩,
    fun ⟨C, hC, hb⟩ ↦ ⟨C, hC, fun g hg ↦ ?_⟩⟩
  · simpa [torusVarLpNorm_def, TauCeti.uncenteredMaximalFunction_enorm] using
      hb (fun x ↦ ‖f x‖ₑ)
        ((memTorusVarLp_iff_torusVarLpNorm_lt_top hp.memTorusP1.memTorusP0).mp hf).2
  · obtain ⟨h, hhm, hle, hmax_eq⟩ := exists_measurable_le_uncenteredMaximalFunction_eq g
    have hh_lt :=
      (torusVarLpNormENNReal_mono (fun x ↦ (hp.memTorusP1.memTorusP0.pos x).le) hle).trans_lt hg
    have hae_fin := ae_lt_top_of_torusVarLpNormENNReal_lt_top hp.memTorusP1.memTorusP0
      hhm.aemeasurable hh_lt
    let f : UnitAddTorus (Fin n) → ℂ := fun x ↦ if h x = ⊤ then 0 else ((h x).toReal : ℂ)
    have hfm : Measurable f := Measurable.ite (measurableSet_eq_fun hhm measurable_const)
      measurable_const (Complex.measurable_ofReal.comp hhm.ennreal_toReal)
    have hae_enorm : (fun x ↦ ‖f x‖ₑ) =ᵐ[volume] h := hae_fin.mono fun x hx ↦ by
      dsimp [f]; split_ifs with htop
      · exact absurd htop hx.ne
      · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hx.ne]
    have hf_mem : MemTorusVarLp p f :=
      (memTorusVarLp_iff_torusVarLpNorm_lt_top hp.memTorusP1.memTorusP0).mpr
        ⟨hfm.aestronglyMeasurable, by
          rwa [torusVarLpNorm_def, torusVarLpNormENNReal_congr_ae hae_enorm]⟩
    have hmax_f : TauCeti.uncenteredMaximalFunction volume f =
        TauCeti.uncenteredMaximalFunction volume g :=
      (funext fun x ↦ by
        rw [TauCeti.uncenteredMaximalFunction_def, TauCeti.uncenteredMaximalFunction_def]
        exact iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦
          laverage_congr (ae_restrict_of_ae (hae_enorm.mono fun z hz ↦ by simpa using hz))
      ).trans hmax_eq
    calc torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g)
      _ ≤ ENNReal.ofReal C * torusVarLpNorm p f := hmax_f ▸ hb f hf_mem
      _ ≤ ENNReal.ofReal C * torusVarLpNormENNReal p g := by
        rw [torusVarLpNorm_def, torusVarLpNormENNReal_congr_ae hae_enorm]
        exact mul_le_mul_right (torusVarLpNormENNReal_mono
          (fun x ↦ (hp.memTorusP1.memTorusP0.pos x).le) hle) _

/-- Upward power-rescaling closure in $\mathcal{B}(\mathbb{T}^n)$: if $p_0 > 1$ and
$p / p_0 \in \mathcal{B}(\mathbb{T}^n)$, then $p \in \mathcal{B}(\mathbb{T}^n)$. -/
theorem memTorusClassB_of_div_memTorusClassB {n : ℕ} {p : UnitAddTorus (Fin n) → ℝ}
    {p₀ : ℝ} (hp₀ : 1 < p₀) (h : MemTorusClassB (fun x ↦ p x / p₀)) :
    MemTorusClassB p := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀
  obtain ⟨hq, C, hC, hbound⟩ := memTorusClassB_iff.mp h
  refine memTorusClassB_iff.mpr
    ⟨MemTorusP.of_div_const hp₀.le hq, C ^ (1 / p₀), Real.rpow_pos_of_pos hC _, fun g hg ↦ ?_⟩
  have hnorm_eq : ∀ u : UnitAddTorus (Fin n) → ℝ≥0∞,
      torusVarLpNormENNReal (fun x ↦ p x / p₀) (fun x ↦ u x ^ p₀) =
        torusVarLpNormENNReal p u ^ p₀ := fun u ↦ by
    rw [torusVarLpNormENNReal_rpow hp₀0,
      show (fun x ↦ p₀ * (p x / p₀)) = p from funext fun x ↦ mul_div_cancel₀ (p x) hp₀0.ne']
  have hjensen : ∀ x, TauCeti.uncenteredMaximalFunction volume g x ^ p₀ ≤
      TauCeti.uncenteredMaximalFunction volume (fun y ↦ g y ^ p₀) x := fun x ↦ by
    refine le_of_not_gt fun hlt ↦ ?_
    have hlt' : TauCeti.uncenteredMaximalFunction volume (fun y ↦ g y ^ p₀) x ^ (1 / p₀) <
        TauCeti.uncenteredMaximalFunction volume g x := by
      have h1 := ENNReal.rpow_lt_rpow hlt (one_div_pos.mpr hp₀0)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀0.ne', ENNReal.rpow_one] at h1
    obtain ⟨y, r, hx, havg_lt⟩ := TauCeti.lt_uncenteredMaximalFunction_iff.mp hlt'
    have havg_pow := (ENNReal.rpow_lt_rpow havg_lt hp₀0).trans_le
      (TauCeti.rpow_laverage_le_laverage_rpow hp₀.le)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀0.ne', ENNReal.rpow_one] at havg_pow
    exact havg_pow.not_ge (TauCeti.setLAverage_le_uncenteredMaximalFunction volume
      (fun z ↦ g z ^ p₀) hx)
  have hstep : torusVarLpNormENNReal p (TauCeti.uncenteredMaximalFunction volume g) ^ p₀ ≤
      ENNReal.ofReal C * torusVarLpNormENNReal p g ^ p₀ := by
    rw [← hnorm_eq, ← hnorm_eq]
    exact (torusVarLpNormENNReal_mono (fun x ↦ (hq.memTorusP1.memTorusP0.pos x).le) hjensen).trans
      (hbound _ (hnorm_eq g ▸ lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hp₀0.le hg.ne)))
  have hpow := ENNReal.rpow_le_rpow hstep (one_div_nonneg.mpr hp₀0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp₀0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp₀0.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hC] at hpow

/-- Every exponent $p \in \mathcal{P}(\mathbb{T}^0)$ in dimension $0$ belongs to
$\mathcal{B}(\mathbb{T}^0)$. -/
theorem memTorusClassB_zero_dim {p : UnitAddTorus (Fin 0) → ℝ} (hp : MemTorusP p) :
    MemTorusClassB p := by
  refine memTorusClassB_iff.mpr ⟨hp, 1, zero_lt_one, fun g _ ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  refine torusVarLpNormENNReal_mono (fun x ↦ (hp.memTorusP1.memTorusP0.pos x).le) fun x ↦ ?_
  refine TauCeti.uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hball : Metric.ball y r = Set.univ :=
    eq_univ_iff_forall.mpr fun z ↦ by rw [Subsingleton.elim z x]; exact hx
  rw [hball, setLAverage_eq, Measure.restrict_univ, measure_univ, div_one,
    show (fun z : UnitAddTorus (Fin 0) ↦ ‖g z‖ₑ) = fun _ ↦ g x from
      funext fun z ↦ by rw [Subsingleton.elim z x, eNorm_eq_self],
    lintegral_const, measure_univ, mul_one]

/-- Every constant exponent $c > 1$ belongs to $\mathcal{B}(\mathbb{T}^n)$. -/
theorem memTorusClassB_const {n : ℕ} {c : ℝ} (hc : 1 < c) :
    MemTorusClassB (fun _ : UnitAddTorus (Fin n) ↦ c) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hD := isDoublingMeasureWith_volume n
  let K₀ : ℝ := (c * 2 ^ c / (c - 1)) * (((2 : ℝ) ^ n) ^ 6)
  have hK₀ : 0 < K₀ :=
    mul_pos (div_pos (mul_pos hc0 (Real.rpow_pos_of_pos zero_lt_two c)) (sub_pos.mpr hc))
      (by positivity)
  refine memTorusClassB_iff.mpr
    ⟨memTorusP_const hc, K₀ ^ (1 / c), Real.rpow_pos_of_pos hK₀ _, fun g _ ↦ ?_⟩
  obtain ⟨h, hhm, hle, hmax_eq⟩ := exists_measurable_le_uncenteredMaximalFunction_eq g
  have hint := hmax_eq ▸ hD.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hhm.aemeasurable hc
  rw [torusVarLpNormENNReal_const hc0, torusVarLpNormENNReal_const hc0]
  have hpow := ENNReal.rpow_le_rpow hint (one_div_nonneg.mpr hc0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hc0.le)] at hpow
  refine hpow.trans (mul_le_mul ?_ (ENNReal.rpow_le_rpow
    (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hle x) hc0.le) (one_div_nonneg.mpr hc0.le))
    zero_le zero_le)
  rw [← ENNReal.ofReal_rpow_of_pos hK₀]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hc0.le)
  dsimp [K₀]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

end MaximalAndClassB

end PaperLib.UnitAddTorus

/-! ### 3. Muckenhoupt Power Compression -/

namespace PaperLib.MeasureTheory

section PowerCompression

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Muckenhoupt power-compression inequality**: for $1 < p$, $0 < \delta < 1$, and compressed
exponent $q = \delta p + 1 - \delta \in (1, p)$, every weight $w \colon X \to [0, \infty]$ satisfies
$[w^\delta]_{A_q(\mu)} \le [w]_{A_p(\mu)}^\delta$. -/
theorem muckenhouptConst_rpow_compressed_le (μ : Measure X) {p δ : ℝ} (hp : 1 < p)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (w : X → ℝ≥0∞) :
    muckenhouptConst μ (δ * p + 1 - δ) (fun x ↦ w x ^ δ) ≤ muckenhouptConst μ p w ^ δ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1_eq : δ * p + 1 - δ - 1 = δ * (p - 1) := by ring
  refine muckenhouptConst_le_iff.mpr fun x {r} hr ↦ ?_
  have hjensen : ⨍⁻ y in Metric.ball x r, w y ^ δ ∂μ ≤ (⨍⁻ y in Metric.ball x r, w y ∂μ) ^ δ := by
    have hpow := ENNReal.rpow_le_rpow (TauCeti.rpow_laverage_le_laverage_rpow
      (μ := μ.restrict (Metric.ball x r)) (u := fun y ↦ w y ^ δ) ((one_le_div hδ0).mpr hδ1.le))
      hδ0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hδ0.ne', ENNReal.rpow_one,
      show (fun y ↦ (w y ^ δ) ^ (1 / δ)) = w from funext fun y ↦ by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hδ0.ne', ENNReal.rpow_one]] at hpow
  have hdual : (⨍⁻ y in Metric.ball x r, (w y ^ δ) ^ (-(1 / (δ * p + 1 - δ - 1))) ∂μ) ^
      (δ * p + 1 - δ - 1) =
      ((⨍⁻ y in Metric.ball x r, w y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) ^ δ := by
    rw [hq1_eq, mul_comm δ (p - 1), ENNReal.rpow_mul]
    congr 2; refine laverage_congr (.of_forall fun y ↦ ?_)
    dsimp; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hδ0.ne', hp1.ne']
  rw [hdual]
  exact (mul_le_mul_left hjensen _).trans <|
    (ENNReal.mul_rpow_of_nonneg _ _ hδ0.le).symm.trans_le
      (ENNReal.rpow_le_rpow (mul_rpow_setLAverage_le_muckenhouptConst μ p w x hr) hδ0.le)

/-- Power-compression closure: if $w \in A_p(\mu)$, $1 < p$, and $0 < \delta < 1$, then
$w^\delta \in A_{\delta p + 1 - \delta}(\mu)$. -/
theorem IsMuckenhouptWeight.rpow_compressed [OpensMeasurableSpace X] {μ : Measure X} {p δ : ℝ}
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsMuckenhouptWeight μ (δ * p + 1 - δ) (fun x ↦ w x ^ δ) :=
  ⟨(hw.rpow hp hδ0.le hδ1.le).1, (hw.rpow hp hδ0.le hδ1.le).2.1,
    (muckenhouptConst_rpow_compressed_le μ hp hδ0 hδ1 w).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hδ0.le hw.2.2.ne)⟩

end PowerCompression

end PaperLib.MeasureTheory
