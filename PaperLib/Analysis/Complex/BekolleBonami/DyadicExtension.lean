module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicB1Extension
public import PaperLib.Analysis.Complex.BekolleBonami.ExtensionCore
public import PaperLib.Analysis.Complex.BekolleBonami.RubioDeFrancia
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicFactorization
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicOscillation

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Constructive Forward Dyadic Extension Theorems for $B_{1,\mathcal{D},\Omega}$ and
$B_{p,\mathcal{D},\Omega}$

This module provides the constructive quantitative forward dyadic extension theorems from unions
$\Omega \subseteq \mathbb{D}$ of dyadic $1/2$-top halves to the full open unit disc
`Metric.ball (0 : ℂ) 1` for both $p = 1$ (`Complex.dyadicB1Ext`, re-exported from
`DyadicB1Extension`) and $1 < p < \infty$ (`Complex.dyadicPowerExt`, built on `ExtensionCore`
for $1 < p \le 2$ and dualized for $p > 2$), preserving dyadic Békollé–Bonami membership,
**pointwise** dyadic bounded hyperbolic oscillation, explicit bounds at the origin $z = 0$, and
joint measurability in $(\alpha, z)$ across parameterized families.

## Main declarations

* `Complex.dyadicB1Ext`, `Complex.measurable_dyadicB1Ext_prod`, `Complex.dyadicB1Ext_extension`:
  re-exported from `PaperLib.Analysis.Complex.BekolleBonami.DyadicB1Extension`.
* `Complex.dyadicPowerExtCore`, `Complex.measurable_dyadicPowerExtCore_prod`,
  `Complex.dyadicPowerExtCore_extension`: re-exported from
  `PaperLib.Analysis.Complex.BekolleBonami.ExtensionCore`.
* `Complex.dyadicPowerExt`, `Complex.dyadicPowerExt_def`, `Complex.dyadicPowerExt_apply`,
  `Complex.dyadicPowerExt_of_mem`, `Complex.dyadicPowerExtCharBound`,
  `Complex.dyadicPowerExtOscBound`, `Complex.dyadicPowerExtZeroLower`,
  `Complex.dyadicPowerExtZeroUpper`, `Complex.measurable_dyadicPowerExt_prod`,
  `Complex.dyadicPowerExt_extension`: constructive $1 < p < \infty$ dyadic extension via
  pointwise Rubio de Francia factorization, Coifman–Rochberg maximal powers, and duality.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Constructive $1 < p < \infty$ dyadic extension (`dyadicPowerExt`) -/

/-- Constructive dyadic $B_p$ extension operator for all $1 < p < \infty$
(`\label{lem:dyadic-extension-formula}`, `\label{theo:extension}`), using `dyadicPowerExtCore`
for $1 < p \le 2$ and dualizing via $w^{-1/(p-1)}$ when $p > 2$. -/
noncomputable def dyadicPowerExt (α : ℝ) (Ω : Set ℂ) (p q : ℝ)
    (w : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  if p ≤ 2 then dyadicPowerExtCore α Ω p q w z
  else (dyadicPowerExtCore α Ω (p / (p - 1)) q
    (fun u ↦ w u ^ (-(1 / (p - 1)))) z) ^ (-(p - 1))

/-- Definitional unfolding of `dyadicPowerExt`. -/
lemma dyadicPowerExt_def (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) :
    dyadicPowerExt α Ω p q w = fun z ↦
      if p ≤ 2 then dyadicPowerExtCore α Ω p q w z
      else (dyadicPowerExtCore α Ω (p / (p - 1)) q
        (fun u ↦ w u ^ (-(1 / (p - 1)))) z) ^ (-(p - 1)) := rfl

/-- Pointwise evaluation formula for `dyadicPowerExt`. -/
lemma dyadicPowerExt_apply (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (z : ℂ) :
    dyadicPowerExt α Ω p q w z =
      if p ≤ 2 then dyadicPowerExtCore α Ω p q w z
      else (dyadicPowerExtCore α Ω (p / (p - 1)) q
        (fun u ↦ w u ^ (-(1 / (p - 1)))) z) ^ (-(p - 1)) := rfl

/-- On `Ω`, `dyadicPowerExt α Ω p q w` agrees everywhere with `w` for `1 < p`. -/
@[simp, grind =]
lemma dyadicPowerExt_of_mem {α : ℝ} {Ω : Set ℂ} {p q : ℝ} (hp : 1 < p)
    {w : ℂ → ℝ≥0∞} {z : ℂ} (hz : z ∈ Ω) :
    dyadicPowerExt α Ω p q w z = w z := by
  rw [dyadicPowerExt_apply]
  split_ifs with hp2
  · exact dyadicPowerExtCore_of_mem hz
  · rw [dyadicPowerExtCore_of_mem hz, ← ENNReal.rpow_mul]
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    rw [show -(1 / (p - 1)) * -(p - 1) = 1 by field_simp, ENNReal.rpow_one]

/-- Joint measurability of `dyadicPowerExt` in `(α, z)` for a parameterized family `(Ω, w)`. -/
theorem measurable_dyadicPowerExt_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1}) (p q : ℝ)
    {w : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun x : ℝ × ℂ ↦ dyadicPowerExt x.1 (Ω x.1) p q (w x.1) x.2) := by
  by_cases hp2 : p ≤ 2
  · simp only [dyadicPowerExt_apply, hp2, ↓reduceIte]
    exact measurable_dyadicPowerExtCore_prod hΩ p q hw
  · simp only [dyadicPowerExt_apply, hp2, ↓reduceIte]
    exact (measurable_dyadicPowerExtCore_prod hΩ (p / (p - 1)) q
      (w := fun α u ↦ w α u ^ (-(1 / (p - 1)))) (hw.pow_const _)).pow_const _

/-- Explicit `B_p` characteristic upper bound for `dyadicPowerExt` for all `1 < p`. -/
noncomputable def dyadicPowerExtCharBound (p q B L_w : ℝ) : ℝ :=
  if p ≤ 2 then dyadicPowerExtCoreCharBound p q B L_w
  else (dyadicPowerExtCoreCharBound (p / (p - 1)) q (B ^ (1 / (p - 1))) (L_w / (p - 1))) ^ (p - 1)

/-- Definitional unfolding of `dyadicPowerExtCharBound`. -/
lemma dyadicPowerExtCharBound_def (p q B L_w : ℝ) :
    dyadicPowerExtCharBound p q B L_w =
      if p ≤ 2 then dyadicPowerExtCoreCharBound p q B L_w
      else (dyadicPowerExtCoreCharBound (p / (p - 1)) q (B ^ (1 / (p - 1)))
        (L_w / (p - 1))) ^ (p - 1) := rfl

/-- Explicit dyadic oscillation bound for `dyadicPowerExt` for all `1 < p`. -/
noncomputable def dyadicPowerExtOscBound (p q B L_w : ℝ) : ℝ :=
  if p ≤ 2 then dyadicPowerExtCoreOscBound p q B L_w
  else (p - 1) * dyadicPowerExtCoreOscBound (p / (p - 1)) q (B ^ (1 / (p - 1))) (L_w / (p - 1))

/-- Definitional unfolding of `dyadicPowerExtOscBound`. -/
lemma dyadicPowerExtOscBound_def (p q B L_w : ℝ) :
    dyadicPowerExtOscBound p q B L_w =
      if p ≤ 2 then dyadicPowerExtCoreOscBound p q B L_w
      else (p - 1) * dyadicPowerExtCoreOscBound (p / (p - 1)) q (B ^ (1 / (p - 1)))
        (L_w / (p - 1)) := rfl

/-- Explicit `z = 0` lower bound constant (multiplying `(∫_Ω w^q)^(1/q)`) for `dyadicPowerExt`. -/
noncomputable def dyadicPowerExtZeroLower (p q B L_w A : ℝ) : ℝ :=
  if p ≤ 2 then dyadicPowerExtCoreZeroLower p q B L_w A
  else (dyadicPowerExtCoreZeroUpper (p / (p - 1)) q (B ^ (1 / (p - 1))) (L_w / (p - 1)) A) ^
      (-(p - 1)) * B ^ (-(1 / q))

/-- Definitional unfolding of `dyadicPowerExtZeroLower`. -/
lemma dyadicPowerExtZeroLower_def (p q B L_w A : ℝ) :
    dyadicPowerExtZeroLower p q B L_w A =
      if p ≤ 2 then dyadicPowerExtCoreZeroLower p q B L_w A
      else (dyadicPowerExtCoreZeroUpper (p / (p - 1)) q (B ^ (1 / (p - 1))) (L_w / (p - 1)) A) ^
          (-(p - 1)) * B ^ (-(1 / q)) := rfl

/-- Explicit `z = 0` upper bound constant (multiplying `(∫_Ω w^q)^(1/q)`) for `dyadicPowerExt`. -/
noncomputable def dyadicPowerExtZeroUpper (p q B L_w A : ℝ) : ℝ :=
  if p ≤ 2 then dyadicPowerExtCoreZeroUpper p q B L_w A
  else (dyadicPowerExtCoreZeroLower (p / (p - 1)) q (B ^ (1 / (p - 1))) (L_w / (p - 1)) A) ^
      (-(p - 1)) * A ^ (-(p / q))

/-- Definitional unfolding of `dyadicPowerExtZeroUpper`. -/
lemma dyadicPowerExtZeroUpper_def (p q B L_w A : ℝ) :
    dyadicPowerExtZeroUpper p q B L_w A =
      if p ≤ 2 then dyadicPowerExtCoreZeroUpper p q B L_w A
      else (dyadicPowerExtCoreZeroLower (p / (p - 1)) q (B ^ (1 / (p - 1))) (L_w / (p - 1)) A) ^
          (-(p - 1)) * A ^ (-(p / q)) := rfl

/-- **Constructive forward dyadic $B_p$ extension theorem** (`\label{lem:dyadic-extension-formula}`,
`\label{theo:extension}`): if `Ω` is a union of dyadic `1/2`-top halves with `0 < diskArea Ω`,
`1 < p`, `1 < q`, `w` is measurable with pointwise dyadic bounded hyperbolic oscillation `L_w` on
`Ω`, and `w ^ q ∈ B_{p, D(α), Ω}` with characteristic `≤ B`, then `W := dyadicPowerExt α Ω p q w`:
1. agrees everywhere with `w` on `Ω`,
2. satisfies `IsDyadicBekolleBonamiBp α (ball 0 1) p W` with characteristic controlled solely by
   `p`, `q`, `B`, and `L_w`,
3. satisfies pointwise `HasDyadicBddHypOscOnWith α (ball 0 1) L_out W` with `L_out` controlled
   solely by `p`, `q`, `B`, and `L_w`, and
4. satisfies explicit upper and lower bounds at `z = 0` in terms of `p`, `q`, `B`, `L_w`,
   `diskArea Ω`, and `(∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q)`. -/
theorem dyadicPowerExt_extension {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hΩ_pos : 0 < diskArea Ω) {p q L_w B : ℝ} (hp : 1 < p) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_Bp : IsDyadicBekolleBonamiBp α Ω p (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiChar α Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let W := dyadicPowerExt α Ω p q w
    let A := (diskArea Ω).toReal
    let I_w := ∫⁻ u in Ω, w u ^ q ∂diskArea
    (∀ z ∈ Ω, W z = w z) ∧
      IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p W ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W ≤
        ENNReal.ofReal (dyadicPowerExtCharBound p q B L_w) ∧
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (dyadicPowerExtOscBound p q B L_w) W ∧
      (ENNReal.ofReal (dyadicPowerExtZeroLower p q B L_w A) * I_w ^ (1 / q) ≤ W 0 ∧
        W 0 ≤ ENNReal.ofReal (dyadicPowerExtZeroUpper p q B L_w A) * I_w ^ (1 / q)) := by
  intro W A I_w
  by_cases hp2 : p ≤ 2
  · simp only [W, dyadicPowerExt_def, dyadicPowerExtCharBound, dyadicPowerExtOscBound,
      dyadicPowerExtZeroLower, dyadicPowerExtZeroUpper, hp2, ↓reduceIte]
    exact dyadicPowerExtCore_extension hΩ hΩ_pos hp hp2 hq hw_meas hw_osc hw_Bp hB
  · have h2p : 2 < p := lt_of_not_ge hp2
    have hΩ_meas := hΩ.measurableSet
    have hΩ_sub := hΩ.subset_ball
    have hΩ_ne_top : diskArea Ω ≠ ∞ := measure_ne_top diskArea Ω
    have hA_pos : 0 < A := ENNReal.toReal_pos hΩ_pos.ne' hΩ_ne_top
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hB0 : 0 < B :=
      dyadicBekolleBonamiBp_B_pos hΩ_meas hΩ_sub hΩ_pos hw_Bp (hw_meas.pow_const q) hB
    let p' := p / (p - 1)
    have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
    have hp'2 : p' ≤ 2 := (div_le_iff₀ hp1).mpr (by linarith)
    let w' : ℂ → ℝ≥0∞ := fun u ↦ w u ^ (-(1 / (p - 1)))
    have hw'_meas : Measurable w' := hw_meas.pow_const _
    have hw'_osc : HasDyadicBddHypOscOnWith α Ω (L_w / (p - 1)) w' := by
      have h := hasDyadicBddHypOscOnWith_rpow hw_osc (-(1 / (p - 1)))
      rwa [abs_neg, abs_of_nonneg (by positivity), one_div_mul_eq_div] at h
    have hw'q_eq : (fun u ↦ w' u ^ q) = fun u ↦ (w u ^ q) ^ (-1 / (p - 1)) := by
      ext u; dsimp [w']; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 1; ring
    have hw'_Bp : IsDyadicBekolleBonamiBp α Ω p' (fun u ↦ w' u ^ q) := by
      rw [hw'q_eq]
      exact hw_Bp.dual_general hΩ_meas hΩ_sub hΩ_pos (hw_meas.pow_const q)
    have hB' : dyadicBekolleBonamiChar α Ω p' (fun u ↦ w' u ^ q) ≤
        ENNReal.ofReal (B ^ (1 / (p - 1))) := by
      rw [hw'q_eq, dyadicBekolleBonamiChar_dual α Ω hp]
      refine (ENNReal.rpow_le_rpow hB (by positivity)).trans_eq ?_
      exact ENNReal.ofReal_rpow_of_pos hB0
    let W' := dyadicPowerExtCore α Ω p' q w'
    have hW'_meas : Measurable W' := by
      have hm := measurable_dyadicPowerExtCore_prod
        (Ω := fun _ ↦ Ω) (hΩ_meas.preimage measurable_snd) p' q
        (w := fun _ ↦ w') (hw'_meas.comp measurable_snd)
      exact hm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨_, hW'_Bp, hW'_char, hW'_osc, hW'0_lo, hW'0_hi⟩ :=
      dyadicPowerExtCore_extension hΩ hΩ_pos hp' hp'2 hq hw'_meas hw'_osc hw'_Bp hB'
    have hW_eq : W = fun z ↦ W' z ^ (-1 / (p' - 1)) := by
      ext z
      simp only [W, dyadicPowerExt_apply, hp2, ↓reduceIte, W', p', w']
      congr 1; field_simp; ring
    have hW_eq' : W = fun z ↦ W' z ^ (-(p - 1)) := by
      ext z; simp only [W, dyadicPowerExt_apply, hp2, ↓reduceIte, W', p', w']
    have hdual_p' : p' / (p' - 1) = p := by dsimp [p']; field_simp; ring
    have hW_Bp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p W := by
      rw [hW_eq, ← hdual_p']
      exact hW'_Bp.dual hW'_meas
    have hW_char : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W ≤
        ENNReal.ofReal (dyadicPowerExtCharBound p q B L_w) := by
      simp only [dyadicPowerExtCharBound, hp2, ↓reduceIte]
      conv_lhs => rw [hW_eq, ← hdual_p', dyadicBekolleBonamiChar_dual α (ball (0 : ℂ) 1) hp']
      have hnonneg : 0 ≤ dyadicPowerExtCoreCharBound p' q (B ^ (1 / (p - 1))) (L_w / (p - 1)) :=
        dyadicPowerExtCoreCharBound_nonneg hq (B ^ (1 / (p - 1))) (L_w / (p - 1))
      rw [show (1 / (p' - 1) : ℝ) = p - 1 by dsimp [p']; field_simp; ring]
      refine (ENNReal.rpow_le_rpow hW'_char hp1.le).trans_eq ?_
      exact ENNReal.ofReal_rpow_of_nonneg hnonneg hp1.le
    have hW_osc : HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1)
        (dyadicPowerExtOscBound p q B L_w) W := by
      simp only [dyadicPowerExtOscBound, hp2, ↓reduceIte]
      rw [hW_eq']
      have h := hasDyadicBddHypOscOnWith_rpow hW'_osc (-(p - 1))
      rwa [abs_neg, abs_of_pos hp1] at h
    -- Origin `W 0` bounds via `B_p` and Hölder between `I_w` and `I_w'`
    let I_w' := ∫⁻ u in Ω, w' u ^ q ∂diskArea
    have hw_ae_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞ :=
      (ae_restrict_mem hΩ_meas).mono fun u hu ↦
        (hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩
    have hI_w_pos : 0 < I_w :=
      setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos (hw_meas.pow_const q)
        (hw_ae_pos.mono fun _ h ↦ ENNReal.rpow_pos h.1 h.2.ne)
    have hI_w_fin : I_w < ∞ := (isDyadicBekolleBonamiBp_iff.mp hw_Bp).2.2.1
    have hI_w'_pos : 0 < I_w' :=
      setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos (hw'_meas.pow_const q)
        (hw_ae_pos.mono fun _ h ↦ ENNReal.rpow_pos (ENNReal.rpow_pos h.1 h.2.ne)
          (ENNReal.rpow_ne_top_of_ne_zero h.1.ne' h.2.ne))
    have hI_w'_fin : I_w' < ∞ := (isDyadicBekolleBonamiBp_iff.mp hw'_Bp).2.2.1
    have hdual_prod_hi : I_w * I_w' ^ (p - 1) ≤ ENNReal.ofReal B := by
      refine le_trans ?_ hB
      rw [dyadicBekolleBonamiChar_def]
      refine le_iSup₂_of_le 0 0 (le_iSup_of_le one_pos ?_)
      rw [dyadicSquare_zero_zero, Set.inter_eq_right.mpr hΩ_sub, diskArea_ball, inv_one,
        one_mul, one_mul, ← hw'q_eq]
    have hdual_prod_lo : diskArea Ω ^ p ≤ I_w * I_w' ^ (p - 1) := by
      have hconj_pp' : p.HolderConjugate (p / (p - 1)) :=
        Real.holderConjugate_iff.mpr ⟨hp, by field_simp; ring⟩
      have h1_int : diskArea Ω =
          ∫⁻ u in Ω, (w u ^ q) ^ (1 / p) * (w' u ^ q) ^ ((p - 1) / p) ∂diskArea := by
        rw [← setLIntegral_one]
        refine lintegral_congr_ae (hw_ae_pos.mono fun u hu ↦ ?_)
        dsimp [w']
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add _ _ hu.1.ne' hu.2.ne,
          show q * (1 / p) + -(1 / (p - 1)) * (q * ((p - 1) / p)) = 0 by field_simp; ring,
          ENNReal.rpow_zero]
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj_pp'
        ((hw_meas.pow_const q).pow_const (1 / p)).aemeasurable
        ((hw'_meas.pow_const q).pow_const ((p - 1) / p)).aemeasurable
      simp only [Pi.mul_apply, ← ENNReal.rpow_mul, mul_assoc] at hhold
      rw [one_div_mul_cancel (zero_lt_one.trans hp).ne', mul_one,
        show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, mul_one,
        show (1 / (p / (p - 1))) = (p - 1) / p by field_simp] at hhold
      have hlhs : (∫⁻ a in Ω, w a ^ (q * (1 / p)) * w' a ^ (q * ((p - 1) / p)) ∂diskArea) =
          ∫⁻ u in Ω, (w u ^ q) ^ (1 / p) * (w' u ^ q) ^ ((p - 1) / p) ∂diskArea :=
        setLIntegral_congr_fun hΩ_meas fun u _ ↦ by rw [ENNReal.rpow_mul, ENNReal.rpow_mul]
      rw [hlhs, ← h1_int] at hhold
      have hr := ENNReal.rpow_le_rpow hhold (zero_lt_one.trans hp).le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hp).le, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hp).ne',
        show ((p - 1) / p) * p = p - 1 by field_simp, ENNReal.rpow_one] at hr
    have hrpow_neg : ∀ {a b : ℝ≥0∞} {r : ℝ}, 0 ≤ r → a ≤ b → b ^ (-r) ≤ a ^ (-r) := by
      intro _ _ _ hr hab
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab hr)
    have hI'_pow_lo : ENNReal.ofReal (B ^ (-(1 / q))) * I_w ^ (1 / q) ≤
        (I_w' ^ (1 / q)) ^ (-(p - 1)) := by
      rw [← ENNReal.rpow_mul, show (1 / q) * (-(p - 1)) = (p - 1) * (-(1 / q)) by ring,
        ENNReal.rpow_mul]
      have hle : I_w' ^ (p - 1) ≤ ENNReal.ofReal B * I_w⁻¹ := by
        have hmul := mul_le_mul_right hdual_prod_hi I_w⁻¹
        rw [← mul_assoc, ENNReal.inv_mul_cancel hI_w_pos.ne' hI_w_fin.ne, one_mul,
          mul_comm I_w⁻¹] at hmul
        exact hmul
      have hr := hrpow_neg (by positivity : (0 : ℝ) ≤ 1 / q) hle
      rwa [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hI_w_pos.ne'),
        ENNReal.ofReal_rpow_of_pos hB0, ENNReal.rpow_neg, ENNReal.inv_rpow,
        ENNReal.rpow_neg, inv_inv, ← ENNReal.rpow_neg] at hr
    have hI'_pow_hi : (I_w' ^ (1 / q)) ^ (-(p - 1)) ≤
        ENNReal.ofReal (A ^ (-(p / q))) * I_w ^ (1 / q) := by
      rw [← ENNReal.rpow_mul, show (1 / q) * (-(p - 1)) = (p - 1) * (-(1 / q)) by ring,
        ENNReal.rpow_mul]
      have hle : diskArea Ω ^ p * I_w⁻¹ ≤ I_w' ^ (p - 1) := by
        have hmul := mul_le_mul_left hdual_prod_lo I_w⁻¹
        rw [mul_comm I_w _, mul_assoc, ENNReal.mul_inv_cancel hI_w_pos.ne' hI_w_fin.ne,
          mul_one] at hmul
        exact hmul
      have hr := hrpow_neg (by positivity : (0 : ℝ) ≤ 1 / q) hle
      rw [ENNReal.mul_rpow_of_ne_top (ENNReal.rpow_ne_top_of_ne_zero hΩ_pos.ne' hΩ_ne_top)
          (ENNReal.inv_ne_top.mpr hI_w_pos.ne')] at hr
      conv_rhs at hr =>
        rw [← ENNReal.rpow_mul, show p * (-(1 / q)) = -(p / q) by ring,
          ← ENNReal.ofReal_toReal hΩ_ne_top, show (diskArea Ω).toReal = A from rfl,
          ENNReal.ofReal_rpow_of_pos hA_pos,
          ENNReal.rpow_neg, ENNReal.inv_rpow, inv_inv]
      exact hr
    have hW0_lo : ENNReal.ofReal (dyadicPowerExtZeroLower p q B L_w A) * I_w ^ (1 / q) ≤ W 0 := by
      simp only [dyadicPowerExtZeroLower, hp2, ↓reduceIte]
      rw [hW_eq']
      have hc'0 : 0 < dyadicPowerExtCoreZeroUpper p' q (B ^ (1 / (p - 1))) (L_w / (p - 1)) A :=
        dyadicPowerExtCoreZeroUpper_pos p' q hA_pos (B ^ (1 / (p - 1))) (L_w / (p - 1))
      have hr := hrpow_neg hp1.le hW'0_hi
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_ne_zero hI_w'_pos.ne' hI_w'_fin.ne),
        ENNReal.ofReal_rpow_of_pos hc'0] at hr
      calc ENNReal.ofReal (dyadicPowerExtCoreZeroUpper p' q (B ^ (1 / (p - 1)))
              (L_w / (p - 1)) A ^ (-(p - 1)) * B ^ (-(1 / q))) * I_w ^ (1 / q)
          = ENNReal.ofReal (dyadicPowerExtCoreZeroUpper p' q (B ^ (1 / (p - 1)))
              (L_w / (p - 1)) A ^ (-(p - 1))) *
              (ENNReal.ofReal (B ^ (-(1 / q))) * I_w ^ (1 / q)) := by
            rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ ENNReal.ofReal (dyadicPowerExtCoreZeroUpper p' q (B ^ (1 / (p - 1)))
              (L_w / (p - 1)) A ^ (-(p - 1))) * (I_w' ^ (1 / q)) ^ (-(p - 1)) := by
            gcongr
        _ ≤ W' 0 ^ (-(p - 1)) := hr
    have hW0_hi : W 0 ≤ ENNReal.ofReal (dyadicPowerExtZeroUpper p q B L_w A) * I_w ^ (1 / q) := by
      simp only [dyadicPowerExtZeroUpper, hp2, ↓reduceIte]
      rw [hW_eq']
      have hc'0 : 0 < dyadicPowerExtCoreZeroLower p' q (B ^ (1 / (p - 1))) (L_w / (p - 1)) A :=
        dyadicPowerExtCoreZeroLower_pos p' q (Real.rpow_pos_of_pos hB0 _) hA_pos (L_w / (p - 1))
      have hr := hrpow_neg hp1.le hW'0_lo
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_ne_zero hI_w'_pos.ne' hI_w'_fin.ne),
        ENNReal.ofReal_rpow_of_pos hc'0] at hr
      calc W' 0 ^ (-(p - 1))
          ≤ ENNReal.ofReal (dyadicPowerExtCoreZeroLower p' q (B ^ (1 / (p - 1)))
              (L_w / (p - 1)) A ^ (-(p - 1))) * (I_w' ^ (1 / q)) ^ (-(p - 1)) := hr
        _ ≤ ENNReal.ofReal (dyadicPowerExtCoreZeroLower p' q (B ^ (1 / (p - 1)))
              (L_w / (p - 1)) A ^ (-(p - 1))) *
              (ENNReal.ofReal (A ^ (-(p / q))) * I_w ^ (1 / q)) := by gcongr
        _ = ENNReal.ofReal (dyadicPowerExtCoreZeroLower p' q (B ^ (1 / (p - 1)))
              (L_w / (p - 1)) A ^ (-(p - 1)) * A ^ (-(p / q))) * I_w ^ (1 / q) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact ⟨fun z hz ↦ dyadicPowerExt_of_mem hp hz, hW_Bp, hW_char, hW_osc, hW0_lo, hW0_hi⟩

end Complex
