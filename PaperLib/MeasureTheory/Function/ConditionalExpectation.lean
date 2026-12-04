module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Extended Conditional Expectation Beyond Global Integrability

This module extends conditional expectation to functions that need not be globally Bochner
integrable on the ambient measure space $(X, \mathcal{M}_0, \mu)$, provided their conditional
Lebesgue norm $\mu^-[\|g\| \mid \mathcal{M}]$ is $\mu$-almost everywhere finite relative to a
$\sigma$-finite sub-$\sigma$-algebra $\mathcal{M} \le \mathcal{M}_0$.

## Main declarations

- `MeasureTheory.Conditionable`, `MeasureTheory.conditionable_iff`: conditionability of a
  measurable function $g$ relative to $h_m : \mathcal{M} \le \mathcal{M}_0$, requiring
  a.e. strong measurability and $\mu^-[\|g\| \mid \mathcal{M}] < \infty$ $\mu$-a.e.
- `MeasureTheory.Integrable.conditionable`, `MeasureTheory.Conditionable.add`,
  `MeasureTheory.Conditionable.neg`, `MeasureTheory.Conditionable.sub`,
  `MeasureTheory.Conditionable.smul`, `MeasureTheory.Conditionable.const_smul`,
  `MeasureTheory.Conditionable.norm`, `MeasureTheory.Conditionable.mul_of_measurable_left`,
  `MeasureTheory.Conditionable.of_bound`: closure and structural API for conditionable functions.
- `MeasureTheory.condExpGen`, `MeasureTheory.condExpGen_def`: extended conditional expectation
  for $\mathbb{K}$-valued functions ($\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$) constructed via
  `condLExp` on positive and negative real and imaginary parts.
- `MeasureTheory.stronglyMeasurable_condExpGen`,
  `MeasureTheory.condExpGen_eq_condExp_of_integrable`,
  `MeasureTheory.condExpGen_eq_toReal_condLExp_of_nonneg`,
  `MeasureTheory.setIntegral_condExpGen_of_integrableOn`: measurability, coincidence with Bochner
  conditional expectation on $L^1$, nonnegative representation, and local set-integral identity.
- `MeasureTheory.condExpGen_add`, `MeasureTheory.condExpGen_neg`,
  `MeasureTheory.condExpGen_sub`, `MeasureTheory.condExpGen_const_smul`,
  `MeasureTheory.condExpGen_mul_of_measurable_left`, `MeasureTheory.condExpGen_nonneg`,
  `MeasureTheory.condExpGen_pos_ae`: linearity, pull-out property for unbounded
  $\mathcal{M}$-measurable multipliers, and positivity without global integrability.
- `MeasureTheory.norm_condExpGen_rpow_le`, `MeasureTheory.norm_condExpGen_mul_le`,
  `MeasureTheory.ae_mul_condExpGen_eq_zero_of_toReal_condLExp_rpow_mul_eq_zero`: conditional
  Jensen inequality, conditional Hölder inequality, and the vanishing bridge on
  $\mathcal{M}$-measurable sets.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Conditionable

variable {X E 𝕜 : Type*} [NormedAddCommGroup E] {m m₀ : MeasurableSpace X}
  {μ : Measure[m₀] X}

/-- A function `g : X → E` is conditionable with respect to `hm : m ≤ m₀` and `μ` if it is
`μ`-a.e. strongly measurable and its conditional Lebesgue norm `μ⁻[fun y ↦ ‖g y‖ₑ | m]` is
finite `μ`-almost everywhere. -/
def Conditionable (_hm : m ≤ m₀) (μ : Measure[m₀] X) (g : X → E) : Prop :=
  AEStronglyMeasurable g μ ∧ ∀ᵐ x ∂μ, μ⁻[fun y ↦ ‖g y‖ₑ | m] x < ∞

/-- Unfolding characterization of `Conditionable`. -/
@[simp, grind =]
theorem conditionable_iff {hm : m ≤ m₀} {g : X → E} :
    Conditionable hm μ g ↔
      AEStronglyMeasurable g μ ∧ ∀ᵐ x ∂μ, μ⁻[fun y ↦ ‖g y‖ₑ | m] x < ∞ :=
  Iff.rfl

/-- Every Bochner integrable function is conditionable relative to any sub-$\sigma$-algebra. -/
theorem Integrable.conditionable {hm : m ≤ m₀} {g : X → E} (hg : Integrable g μ) :
    Conditionable hm μ g :=
  ⟨hg.aestronglyMeasurable, condLExp_lt_top hg.hasFiniteIntegral.ne⟩

/-- Pointwise a.e. enorm domination transfers conditionability. -/
theorem Conditionable.mono_enorm {hm : m ≤ m₀} {E₂ : Type*} [NormedAddCommGroup E₂]
    {g₁ : X → E₂} {g₂ : X → E} (hg₁ : AEStronglyMeasurable g₁ μ)
    (hg₂ : Conditionable hm μ g₂) (hle : ∀ᵐ x ∂μ, ‖g₁ x‖ₑ ≤ ‖g₂ x‖ₑ) :
    Conditionable hm μ g₁ := by
  refine ⟨hg₁, ?_⟩
  filter_upwards [condLExp_mono (mΩ := m) (P := μ) hle, hg₂.2] with x hx hfin
  exact hx.trans_lt hfin

/-- The sum of two conditionable functions is conditionable. -/
theorem Conditionable.add {hm : m ≤ m₀} {g₁ g₂ : X → E}
    (hg₁ : Conditionable hm μ g₁) (hg₂ : Conditionable hm μ g₂) :
    Conditionable hm μ (g₁ + g₂) := by
  refine ⟨hg₁.1.add hg₂.1, ?_⟩
  have hle : (fun y ↦ ‖(g₁ + g₂) y‖ₑ) ≤ᵐ[μ]
      (fun y ↦ ‖g₁ y‖ₑ) + (fun y ↦ ‖g₂ y‖ₑ) :=
    Eventually.of_forall fun y ↦ eNorm_add_le (g₁ y) (g₂ y)
  filter_upwards [condLExp_mono (mΩ := m) (P := μ) hle,
    condLExp_add_left (mΩ := m) (P := μ) (fun y ↦ ‖g₂ y‖ₑ) hg₁.1.eNorm,
    hg₁.2, hg₂.2] with x h1 h2 hfin₁ hfin₂
  exact (h1.trans_eq h2).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin₁, hfin₂⟩)

/-- The negation of a conditionable function is conditionable. -/
theorem Conditionable.neg {hm : m ≤ m₀} {g : X → E} (hg : Conditionable hm μ g) :
    Conditionable hm μ (-g) :=
  hg.mono_enorm hg.1.neg (Eventually.of_forall fun y ↦ by simp)

/-- The difference of two conditionable functions is conditionable. -/
theorem Conditionable.sub {hm : m ≤ m₀} {g₁ g₂ : X → E}
    (hg₁ : Conditionable hm μ g₁) (hg₂ : Conditionable hm μ g₂) :
    Conditionable hm μ (g₁ - g₂) := by
  rw [sub_eq_add_neg]
  exact hg₁.add hg₂.neg

/-- Constant scalar multiplication preserves conditionability. -/
theorem Conditionable.const_smul {hm : m ≤ m₀} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {g : X → E} (hg : Conditionable hm μ g) :
    Conditionable hm μ (c • g) := by
  refine ⟨hg.1.const_smul c, ?_⟩
  have heq : (fun y ↦ ‖(c • g) y‖ₑ) = ‖c‖ₑ • (fun y ↦ ‖g y‖ₑ) := by
    ext y
    simp [eNorm_smul]
  rw [heq]
  filter_upwards [condLExp_smul' (mΩ := m) (P := μ) (fun y ↦ ‖g y‖ₑ)
    (eNorm_ne_top (x := c)), hg.2] with x hx hfin
  rw [hx, Pi.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top eNorm_lt_top hfin

/-- The pointwise norm of a conditionable function is conditionable. -/
theorem Conditionable.norm {hm : m ≤ m₀} {g : X → E} (hg : Conditionable hm μ g) :
    Conditionable hm μ (fun x ↦ ‖g x‖) :=
  hg.mono_enorm hg.1.norm (Eventually.of_forall fun y ↦ by simp)

/-- A conditionable function multiplied on the left by an `m`-measurable scalar function
remains conditionable when `μ.trim hm` is $\sigma$-finite. -/
theorem Conditionable.smul {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)] [RCLike 𝕜]
    [NormedSpace 𝕜 E] {h : X → 𝕜} (hh : Measurable[m] h)
    {g : X → E} (hg : Conditionable hm μ g) :
    Conditionable hm μ (h • g) := by
  have hh_meas : Measurable[m₀] h := hh.mono hm le_rfl
  refine ⟨hh_meas.aestronglyMeasurable.smul hg.1, ?_⟩
  have heq : (fun y ↦ ‖(h • g) y‖ₑ) = (fun y ↦ ‖h y‖ₑ) * (fun y ↦ ‖g y‖ₑ) := by
    ext y
    simp [eNorm_smul]
  rw [heq]
  have hh_enorm : Measurable[m] (fun y ↦ ‖h y‖ₑ) := continuous_eNorm.measurable.comp hh
  filter_upwards [TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm
    hh_enorm hg.1.eNorm, hg.2] with x hx hfin
  rw [hx, Pi.mul_apply]
  exact ENNReal.mul_lt_top eNorm_lt_top hfin

/-- Product with an `m`-measurable function on the left preserves conditionability when
`μ.trim hm` is $\sigma$-finite. -/
theorem Conditionable.mul_of_measurable_left {hm : m ≤ m₀} [SigmaFinite (μ.trim hm)]
    [RCLike 𝕜] {h g : X → 𝕜} (hh : Measurable[m] h) (hg : Conditionable hm μ g) :
    Conditionable hm μ (h * g) :=
  hg.smul hh

/-- Any `μ`-a.e. strongly measurable function that is `μ`-a.e. bounded in norm is
conditionable. -/
theorem Conditionable.of_bound {hm : m ≤ m₀} {g : X → E}
    (hg : AEStronglyMeasurable g μ) (C : ℝ) (hbdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    Conditionable hm μ g := by
  refine ⟨hg, ?_⟩
  have hle : (fun y ↦ ‖g y‖ₑ) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal C := by
    filter_upwards [hbdd] with y hy
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hy
  by_cases hσ : SigmaFinite (μ.trim hm)
  · filter_upwards [condLExp_mono (mΩ := m) (P := μ) hle] with x hx
    rw [condLExp_const hm μ (ENNReal.ofReal C)] at hx
    exact hx.trans_lt ENNReal.ofReal_lt_top
  · simp [condLExp_of_not_sigmaFinite hm hσ]

/-- Product with a `μ`-a.e. bounded measurable function on the left preserves
conditionability. -/
theorem Conditionable.mul_of_bound_left {hm : m ≤ m₀} [RCLike 𝕜] {h g : X → 𝕜}
    (hh : AEStronglyMeasurable h μ) (C : ℝ) (hbdd : ∀ᵐ x ∂μ, ‖h x‖ ≤ C)
    (hg : Conditionable hm μ g) :
    Conditionable hm μ (h * g) := by
  have hconst : Conditionable hm μ (((max C 0 : ℝ) : 𝕜) • g) :=
    hg.const_smul ((max C 0 : ℝ) : 𝕜)
  refine hconst.mono_enorm (hh.mul hg.1) ?_
  filter_upwards [hbdd] with y hy
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, eNorm_mul]
  have hle : ‖h y‖ₑ ≤ ‖((max C 0 : ℝ) : 𝕜)‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (le_max_right C 0)]
    exact ENNReal.ofReal_le_ofReal (hy.trans (le_max_left C 0))
  exact mul_le_mul hle le_rfl bot_le bot_le

end Conditionable

section CondExpGenDef

variable {X 𝕜 : Type*} [RCLike 𝕜] {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

/-- Extended conditional expectation of `g : X → 𝕜` given `hm : m ≤ m₀` and `μ`, defined via
`condLExp` on the positive and negative real and imaginary parts so that no global `L¹`
integrability hypothesis is required. -/
noncomputable def condExpGen (_hm : m ≤ m₀) (μ : Measure[m₀] X) (g : X → 𝕜) (x : X) : 𝕜 :=
  (((μ⁻[fun y ↦ ENNReal.ofReal (RCLike.re (g y)) | m] x).toReal -
    (μ⁻[fun y ↦ ENNReal.ofReal (-RCLike.re (g y)) | m] x).toReal : ℝ) : 𝕜) +
  (((μ⁻[fun y ↦ ENNReal.ofReal (RCLike.im (g y)) | m] x).toReal -
    (μ⁻[fun y ↦ ENNReal.ofReal (-RCLike.im (g y)) | m] x).toReal : ℝ) : 𝕜) * RCLike.I

private noncomputable abbrev realCondExpGen (_hm : m ≤ m₀) (μ : Measure[m₀] X)
    (u : X → ℝ) (x : X) : ℝ :=
  condExpGen _hm μ u x

/-- Defining formula for `condExpGen`. -/
theorem condExpGen_def (hm : m ≤ m₀) (μ : Measure[m₀] X) (g : X → 𝕜) (x : X) :
    condExpGen hm μ g x =
      (((μ⁻[fun y ↦ ENNReal.ofReal (RCLike.re (g y)) | m] x).toReal -
        (μ⁻[fun y ↦ ENNReal.ofReal (-RCLike.re (g y)) | m] x).toReal : ℝ) : 𝕜) +
      (((μ⁻[fun y ↦ ENNReal.ofReal (RCLike.im (g y)) | m] x).toReal -
        (μ⁻[fun y ↦ ENNReal.ofReal (-RCLike.im (g y)) | m] x).toReal : ℝ) : 𝕜) * RCLike.I :=
  rfl

private lemma condExpGen_eq_re_add_im (hm : m ≤ m₀) (μ : Measure[m₀] X) (g : X → 𝕜) (x : X) :
    condExpGen hm μ g x =
      ((realCondExpGen hm μ (fun y ↦ RCLike.re (g y)) x : ℝ) : 𝕜) +
        ((realCondExpGen hm μ (fun y ↦ RCLike.im (g y)) x : ℝ) : 𝕜) * RCLike.I := by
  simp only [condExpGen_def, realCondExpGen, RCLike.re_to_real, RCLike.im_to_real,
    RCLike.ofReal_real_eq_id, id_eq, RCLike.I_to_real, mul_zero, add_zero]

/-- `condExpGen hm μ g` is strongly measurable with respect to the sub-$\sigma$-algebra `m`. -/
@[fun_prop]
theorem stronglyMeasurable_condExpGen (hm : m ≤ m₀) (μ : Measure[m₀] X) (g : X → 𝕜) :
    StronglyMeasurable[m] (condExpGen hm μ g) := by
  have hre : StronglyMeasurable[m]
      (fun x ↦ (((μ⁻[fun y ↦ ENNReal.ofReal (RCLike.re (g y)) | m] x).toReal -
        (μ⁻[fun y ↦ ENNReal.ofReal (-RCLike.re (g y)) | m] x).toReal : ℝ) : 𝕜)) :=
    RCLike.continuous_ofReal.comp_stronglyMeasurable
      ((measurable_condLExp m μ _).ennreal_toReal.sub
        (measurable_condLExp m μ _).ennreal_toReal).stronglyMeasurable
  have him : StronglyMeasurable[m]
      (fun x ↦ (((μ⁻[fun y ↦ ENNReal.ofReal (RCLike.im (g y)) | m] x).toReal -
        (μ⁻[fun y ↦ ENNReal.ofReal (-RCLike.im (g y)) | m] x).toReal : ℝ) : 𝕜) * RCLike.I) :=
    (RCLike.continuous_ofReal.comp_stronglyMeasurable
      ((measurable_condLExp m μ _).ennreal_toReal.sub
        (measurable_condLExp m μ _).ennreal_toReal).stronglyMeasurable).mul_const RCLike.I
  exact hre.add him

/-- For a pointwise nonnegative real-valued function, `condExpGen` agrees everywhere with
`(μ⁻[fun y ↦ ENNReal.ofReal (f y) | m] ·).toReal`. -/
theorem condExpGen_eq_toReal_condLExp_of_nonneg (hm : m ≤ m₀) (μ : Measure[m₀] X)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    condExpGen hm μ f = fun x ↦ (μ⁻[fun y ↦ ENNReal.ofReal (f y) | m] x).toReal := by
  ext x
  have hneg : (fun y ↦ ENNReal.ofReal (-f y)) = 0 := by
    ext y
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hf y))
  simp [condExpGen_def, hneg]

/-- Extended conditional expectation of `0` vanishes everywhere. -/
@[simp]
theorem condExpGen_zero (hm : m ≤ m₀) (μ : Measure[m₀] X) :
    condExpGen hm μ (0 : X → 𝕜) = 0 := by
  ext x
  simp [condExpGen_def]

/-- Extended conditional expectation commutes pointwise with negation. -/
@[simp]
theorem condExpGen_neg (hm : m ≤ m₀) (μ : Measure[m₀] X) (g : X → 𝕜) :
    condExpGen hm μ (-g) = -condExpGen hm μ g := by
  ext x
  simp only [condExpGen_def, Pi.neg_apply, map_neg, neg_neg, map_sub]
  ring

end CondExpGenDef

section BridgeAndIntegrals

variable {X 𝕜 : Type*} [RCLike 𝕜] {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

private lemma realCondExpGen_eq_condExp_of_integrable (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {u : X → ℝ} (hu : Integrable u μ) :
    realCondExpGen hm μ u =ᵐ[μ] μ[u | m] := by
  have hpos_nonneg : ∀ y, 0 ≤ max (u y) 0 := fun y ↦ le_max_right _ _
  have hneg_nonneg : ∀ y, 0 ≤ max (-u y) 0 := fun y ↦ le_max_right _ _
  have hpos_int : Integrable (fun y ↦ max (u y) 0) μ := hu.pos_part
  have hneg_int : Integrable (fun y ↦ max (-u y) 0) μ := hu.neg_part
  have haux : ∀ {v : X → ℝ}, (∀ y, 0 ≤ v y) → Integrable v μ →
      (fun x ↦ (μ⁻[fun y ↦ ENNReal.ofReal (v y) | m] x).toReal) =ᵐ[μ] μ[v | m] := by
    intro v hv0 hv
    let V : X → ℝ := fun x ↦ (μ⁻[fun y ↦ ENNReal.ofReal (v y) | m] x).toReal
    have hV_meas : Measurable[m] V := (measurable_condLExp m μ _).ennreal_toReal
    have hL_lt : ∀ᵐ x ∂μ, μ⁻[fun y ↦ ENNReal.ofReal (v y) | m] x < ∞ := by
      refine condLExp_lt_top ?_
      have heq : (fun y ↦ ENNReal.ofReal (v y)) = fun y ↦ ‖v y‖ₑ := by
        ext y
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hv0 y)]
      rw [heq]
      exact hv.hasFiniteIntegral.ne
    have hV_int : Integrable V μ := by
      refine ⟨(hV_meas.mono hm le_rfl).aestronglyMeasurable, ?_⟩
      calc ∫⁻ x, ‖V x‖ₑ ∂μ
          = ∫⁻ x, ENNReal.ofReal (V x) ∂μ := by
              congr 1; ext x
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∫⁻ x, μ⁻[fun y ↦ ENNReal.ofReal (v y) | m] x ∂μ :=
              lintegral_mono fun x ↦ ENNReal.ofReal_toReal_le
        _ = ∫⁻ y, ENNReal.ofReal (v y) ∂μ := lintegral_condLExp hm μ _
        _ = ∫⁻ y, ‖v y‖ₑ ∂μ := by
              congr 1; ext y
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hv0 y)]
        _ < ∞ := hv.hasFiniteIntegral
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hv (fun _ _ _ ↦ hV_int.integrableOn)
      (fun s hs _ ↦ ?_) hV_meas.stronglyMeasurable.aestronglyMeasurable
    have hV_nonneg : 0 ≤ᵐ[μ.restrict s] V := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hv_nonneg : 0 ≤ᵐ[μ.restrict s] v := Eventually.of_forall hv0
    rw [integral_eq_lintegral_of_nonneg_ae hV_nonneg
        (hV_meas.mono hm le_rfl).aestronglyMeasurable.restrict,
      integral_eq_lintegral_of_nonneg_ae hv_nonneg hv.aestronglyMeasurable.restrict]
    congr 1
    have hV_ae : (fun x ↦ ENNReal.ofReal (V x)) =ᵐ[μ.restrict s]
        μ⁻[fun y ↦ ENNReal.ofReal (v y) | m] := by
      filter_upwards [ae_restrict_of_ae hL_lt] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [setLIntegral_congr_fun_ae (hm s hs) ((ae_restrict_iff' (hm s hs)).mp hV_ae)]
    exact setLIntegral_condLExp hm μ _ hs
  have hpos_neg : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
    cases le_total 0 r with
    | inl h => simp [max_eq_left h]
    | inr h => simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
  have hpos_ofReal : (fun y ↦ ENNReal.ofReal (u y)) =
      fun y ↦ ENNReal.ofReal (max (u y) 0) := funext fun y ↦ hpos_neg (u y)
  have hneg_ofReal : (fun y ↦ ENNReal.ofReal (-u y)) =
      fun y ↦ ENNReal.ofReal (max (-u y) 0) := funext fun y ↦ hpos_neg (-u y)
  have hu_eq : u = (fun y ↦ max (u y) 0) - fun y ↦ max (-u y) 0 := by
    ext y; simp [max_zero_sub_max_neg_zero_eq_self]
  filter_upwards [haux hpos_nonneg hpos_int, haux hneg_nonneg hneg_int,
    condExp_sub hpos_int hneg_int m] with x hx₁ hx₂ hsub
  simp only [realCondExpGen, condExpGen_def, RCLike.re_to_real, RCLike.im_to_real,
    RCLike.ofReal_real_eq_id, id_eq, RCLike.I_to_real, mul_zero, add_zero,
    hpos_ofReal, hneg_ofReal]
  rw [hx₁, hx₂, ← Pi.sub_apply, ← hsub, ← hu_eq]

/-- On Bochner integrable functions, `condExpGen` agrees `μ`-a.e. with Mathlib's
conditional expectation `μ[g | m]`. -/
theorem condExpGen_eq_condExp_of_integrable (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {g : X → 𝕜} (hg : Integrable g μ) :
    condExpGen hm μ g =ᵐ[μ] μ[g | m] := by
  have hre_int : Integrable (fun y ↦ RCLike.re (g y)) μ := RCLike.reCLM.integrable_comp hg
  have him_int : Integrable (fun y ↦ RCLike.im (g y)) μ := RCLike.imCLM.integrable_comp hg
  filter_upwards [realCondExpGen_eq_condExp_of_integrable hm hre_int,
    realCondExpGen_eq_condExp_of_integrable hm him_int,
    RCLike.reCLM.comp_condExp_comm (m := m) hg,
    RCLike.imCLM.comp_condExp_comm (m := m) hg] with x hre him hcre hcim
  have hcre' : RCLike.re (μ[g | m] x) = μ[fun y ↦ RCLike.re (g y) | m] x := hcre
  have hcim' : RCLike.im (μ[g | m] x) = μ[fun y ↦ RCLike.im (g y) | m] x := hcim
  rw [condExpGen_eq_re_add_im, hre, him, ← hcre', ← hcim']
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with hI | hI
  · apply RCLike.ext
    · simp [hI]
    · have hz := RCLike.re_add_im (μ[g | m] x)
      rw [hI, mul_zero, add_zero] at hz
      conv_rhs => rw [← hz]
      simp [hI]
  · apply RCLike.ext <;> simp

private lemma condLExp_indicator (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A : Set X} (hA : MeasurableSet[m] A) (f : X → ℝ≥0∞) :
    μ⁻[A.indicator f | m] =ᵐ[μ] A.indicator (μ⁻[f | m]) := by
  refine (ae_eq_condLExp hm μ _ ((measurable_condLExp m μ f).indicator hA) fun s hs ↦ ?_).symm
  rw [setLIntegral_indicator (hm A hA), setLIntegral_indicator (hm A hA), inter_comm A s,
    setLIntegral_condLExp hm μ f (hs.inter hA)]

/-- Conditioning commutes `μ`-a.e. with indicators of `m`-measurable sets. -/
theorem condExpGen_indicator (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A : Set X} (hA : MeasurableSet[m] A) (g : X → 𝕜) :
    condExpGen hm μ (A.indicator g) =ᵐ[μ] A.indicator (condExpGen hm μ g) := by
  have h1 : (fun y ↦ ENNReal.ofReal (RCLike.re (A.indicator g y))) =
      A.indicator (fun y ↦ ENNReal.ofReal (RCLike.re (g y))) := by
    ext y; by_cases hy : y ∈ A <;> simp [hy]
  have h2 : (fun y ↦ ENNReal.ofReal (-RCLike.re (A.indicator g y))) =
      A.indicator (fun y ↦ ENNReal.ofReal (-RCLike.re (g y))) := by
    ext y; by_cases hy : y ∈ A <;> simp [hy]
  have h3 : (fun y ↦ ENNReal.ofReal (RCLike.im (A.indicator g y))) =
      A.indicator (fun y ↦ ENNReal.ofReal (RCLike.im (g y))) := by
    ext y; by_cases hy : y ∈ A <;> simp [hy]
  have h4 : (fun y ↦ ENNReal.ofReal (-RCLike.im (A.indicator g y))) =
      A.indicator (fun y ↦ ENNReal.ofReal (-RCLike.im (g y))) := by
    ext y; by_cases hy : y ∈ A <;> simp [hy]
  filter_upwards [condLExp_indicator hm hA (fun y ↦ ENNReal.ofReal (RCLike.re (g y))),
    condLExp_indicator hm hA (fun y ↦ ENNReal.ofReal (-RCLike.re (g y))),
    condLExp_indicator hm hA (fun y ↦ ENNReal.ofReal (RCLike.im (g y))),
    condLExp_indicator hm hA (fun y ↦ ENNReal.ofReal (-RCLike.im (g y)))]
    with x hx1 hx2 hx3 hx4
  by_cases hx : x ∈ A
  · simp [condExpGen_def, h1, h2, h3, h4, hx, hx1, hx2, hx3, hx4]
  · simp [condExpGen_def, h1, h2, h3, h4, hx, hx1, hx2, hx3, hx4]

/-- On any `m`-measurable set `A` on which `g` is integrable, `condExpGen hm μ g` is also
integrable on `A` and has the same set integral over `A`. -/
theorem setIntegral_condExpGen_of_integrableOn (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {A : Set X} (hA : MeasurableSet[m] A) {g : X → 𝕜} (hgA : IntegrableOn g A μ) :
    IntegrableOn (condExpGen hm μ g) A μ ∧
      ∫ x in A, condExpGen hm μ g x ∂μ = ∫ x in A, g x ∂μ := by
  have hg_ind : Integrable (A.indicator g) μ := hgA.integrable_indicator (hm A hA)
  have hae : A.indicator (condExpGen hm μ g) =ᵐ[μ] μ[A.indicator g | m] :=
    (condExpGen_indicator hm hA g).symm.trans (condExpGen_eq_condExp_of_integrable hm hg_ind)
  have hint_ind : Integrable (A.indicator (condExpGen hm μ g)) μ :=
    integrable_condExp.congr hae.symm
  have hint : IntegrableOn (condExpGen hm μ g) A μ :=
    hint_ind.integrableOn.congr_fun_ae
      (ae_restrict_of_forall_mem (hm A hA) fun _ hx ↦ Set.indicator_of_mem hx _)
  refine ⟨hint, ?_⟩
  calc ∫ x in A, condExpGen hm μ g x ∂μ
      = ∫ x in A, A.indicator (condExpGen hm μ g) x ∂μ := by
          rw [setIntegral_indicator (hm A hA), inter_self]
    _ = ∫ x in A, μ[A.indicator g | m] x ∂μ :=
          setIntegral_congr_ae (hm A hA) (hae.mono fun _ hx _ ↦ hx)
    _ = ∫ x in A, A.indicator g x ∂μ := setIntegral_condExp hm hg_ind hA
    _ = ∫ x in A, g x ∂μ := by rw [setIntegral_indicator (hm A hA), inter_self]

end BridgeAndIntegrals

section LinearityAndPositivity

variable {X 𝕜 : Type*} [RCLike 𝕜] {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

private lemma conditionable_real_parts {hm : m ≤ m₀} {g : X → 𝕜} (hg : Conditionable hm μ g) :
    Conditionable hm μ (fun y ↦ RCLike.re (g y)) ∧
      Conditionable hm μ (fun y ↦ RCLike.im (g y)) := by
  refine ⟨hg.mono_enorm (g₁ := fun y ↦ RCLike.re (g y))
      (RCLike.continuous_re.comp_aestronglyMeasurable hg.1) (Eventually.of_forall fun y ↦ ?_),
    hg.mono_enorm (g₁ := fun y ↦ RCLike.im (g y))
      (RCLike.continuous_im.comp_aestronglyMeasurable hg.1) (Eventually.of_forall fun y ↦ ?_)⟩
  · simpa [Real.eNorm_eq_ofReal_abs, ← ofReal_norm] using
      ENNReal.ofReal_le_ofReal (RCLike.abs_re_le_norm (g y))
  · simpa [Real.eNorm_eq_ofReal_abs, ← ofReal_norm] using
      ENNReal.ofReal_le_ofReal (RCLike.abs_im_le_norm (g y))

private lemma condLExp_ofReal_lt_top_of_conditionable {hm : m ≤ m₀} {u : X → ℝ}
    (hu : Conditionable hm μ u) :
    (∀ᵐ x ∂μ, μ⁻[fun y ↦ ENNReal.ofReal (u y) | m] x < ∞) ∧
      (∀ᵐ x ∂μ, μ⁻[fun y ↦ ENNReal.ofReal (-u y) | m] x < ∞) := by
  have h1 : (fun y ↦ ENNReal.ofReal (u y)) ≤ fun y ↦ ‖u y‖ₑ := fun y ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h2 : (fun y ↦ ENNReal.ofReal (-u y)) ≤ fun y ↦ ‖u y‖ₑ := fun y ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  refine ⟨?_, ?_⟩
  · filter_upwards [condLExp_mono (mΩ := m) (P := μ) (Eventually.of_forall h1), hu.2]
      with x hx hfin
    exact hx.trans_lt hfin
  · filter_upwards [condLExp_mono (mΩ := m) (P := μ) (Eventually.of_forall h2), hu.2]
      with x hx hfin
    exact hx.trans_lt hfin

private lemma realCondExpGen_add {hm : m ≤ m₀} {u₁ u₂ : X → ℝ}
    (hu₁ : Conditionable hm μ u₁) (hu₂ : Conditionable hm μ u₂) :
    realCondExpGen hm μ (u₁ + u₂) =ᵐ[μ] realCondExpGen hm μ u₁ + realCondExpGen hm μ u₂ := by
  have hu₁₂ : Conditionable hm μ (u₁ + u₂) := hu₁.add hu₂
  obtain ⟨hp₁, hn₁⟩ := condLExp_ofReal_lt_top_of_conditionable hu₁
  obtain ⟨hp₂, hn₂⟩ := condLExp_ofReal_lt_top_of_conditionable hu₂
  obtain ⟨hp₁₂, hn₁₂⟩ := condLExp_ofReal_lt_top_of_conditionable hu₁₂
  have hpos_neg : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
    cases le_total 0 r with
    | inl h => simp [max_eq_left h]
    | inr h => simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
  have heq : (fun y ↦ ENNReal.ofReal (u₁ y + u₂ y)) +
      ((fun y ↦ ENNReal.ofReal (-u₁ y)) + fun y ↦ ENNReal.ofReal (-u₂ y)) =
      (fun y ↦ ENNReal.ofReal (-(u₁ y + u₂ y))) +
      ((fun y ↦ ENNReal.ofReal (u₁ y)) + fun y ↦ ENNReal.ofReal (u₂ y)) := by
    ext y
    simp only [Pi.add_apply]
    rw [hpos_neg (u₁ y + u₂ y), hpos_neg (-u₁ y), hpos_neg (-u₂ y),
      hpos_neg (-(u₁ y + u₂ y)), hpos_neg (u₁ y), hpos_neg (u₂ y)]
    repeat rw [← ENNReal.ofReal_add (le_max_right _ _) (by positivity)]
    congr 1
    have h1 := max_zero_sub_max_neg_zero_eq_self (u₁ y)
    have h2 := max_zero_sub_max_neg_zero_eq_self (u₂ y)
    have h12 := max_zero_sub_max_neg_zero_eq_self (u₁ y + u₂ y)
    linarith
  have hm₁ : AEMeasurable (fun y ↦ ENNReal.ofReal (u₁ y)) μ := hu₁.1.aemeasurable.ennreal_ofReal
  have hm₂ : AEMeasurable (fun y ↦ ENNReal.ofReal (u₂ y)) μ := hu₂.1.aemeasurable.ennreal_ofReal
  have hmn₁ : AEMeasurable (fun y ↦ ENNReal.ofReal (-u₁ y)) μ :=
    hu₁.1.neg.aemeasurable.ennreal_ofReal
  have hmn₂ : AEMeasurable (fun y ↦ ENNReal.ofReal (-u₂ y)) μ :=
    hu₂.1.neg.aemeasurable.ennreal_ofReal
  have hm₁₂ : AEMeasurable (fun y ↦ ENNReal.ofReal (u₁ y + u₂ y)) μ :=
    hu₁₂.1.aemeasurable.ennreal_ofReal
  have hmn₁₂ : AEMeasurable (fun y ↦ ENNReal.ofReal (-(u₁ y + u₂ y))) μ :=
    hu₁₂.1.neg.aemeasurable.ennreal_ofReal
  have hL := condLExp_congr_ae (mΩ := m) (P := μ) (Eventually.of_forall (congrFun heq))
  filter_upwards [hL,
    condLExp_add_left (mΩ := m) (P := μ)
      ((fun y ↦ ENNReal.ofReal (-u₁ y)) + fun y ↦ ENNReal.ofReal (-u₂ y)) hm₁₂,
    condLExp_add_left (mΩ := m) (P := μ) (fun y ↦ ENNReal.ofReal (-u₂ y)) hmn₁,
    condLExp_add_left (mΩ := m) (P := μ)
      ((fun y ↦ ENNReal.ofReal (u₁ y)) + fun y ↦ ENNReal.ofReal (u₂ y)) hmn₁₂,
    condLExp_add_left (mΩ := m) (P := μ) (fun y ↦ ENNReal.ofReal (u₂ y)) hm₁,
    hp₁, hn₁, hp₂, hn₂, hp₁₂, hn₁₂]
    with x hx ha1 ha2 hb1 hb2 fp1 fn1 fp2 fn2 fp12 fn12
  simp only [Pi.add_apply] at hx ha1 ha2 hb1 hb2
  rw [ha1, ha2, hb1, hb2] at hx
  have hreal := congrArg ENNReal.toReal hx
  have fp12' : μ⁻[fun y ↦ ENNReal.ofReal (u₁ y + u₂ y) | m] x < ∞ := fp12
  have fn12' : μ⁻[fun y ↦ ENNReal.ofReal (-(u₁ y + u₂ y)) | m] x < ∞ := fn12
  rw [ENNReal.toReal_add fp12'.ne (ENNReal.add_ne_top.mpr ⟨fn1.ne, fn2.ne⟩),
    ENNReal.toReal_add fn1.ne fn2.ne,
    ENNReal.toReal_add fn12'.ne (ENNReal.add_ne_top.mpr ⟨fp1.ne, fp2.ne⟩),
    ENNReal.toReal_add fp1.ne fp2.ne] at hreal
  simp only [realCondExpGen, Pi.add_apply, condExpGen_def, RCLike.re_to_real, RCLike.im_to_real,
    RCLike.ofReal_real_eq_id, id_eq, RCLike.I_to_real, mul_zero, add_zero]
  linarith

/-- Extended conditional expectation is additive on conditionable functions. -/
theorem condExpGen_add (hm : m ≤ m₀) {g₁ g₂ : X → 𝕜}
    (hg₁ : Conditionable hm μ g₁) (hg₂ : Conditionable hm μ g₂) :
    condExpGen hm μ (g₁ + g₂) =ᵐ[μ] condExpGen hm μ g₁ + condExpGen hm μ g₂ := by
  obtain ⟨hre₁, him₁⟩ := conditionable_real_parts hg₁
  obtain ⟨hre₂, him₂⟩ := conditionable_real_parts hg₂
  filter_upwards [realCondExpGen_add hre₁ hre₂, realCondExpGen_add him₁ him₂] with x hre him
  have hre_fn : (fun y ↦ RCLike.re ((g₁ + g₂) y)) =
      (fun y ↦ RCLike.re (g₁ y)) + fun y ↦ RCLike.re (g₂ y) := by
    ext y; simp
  have him_fn : (fun y ↦ RCLike.im ((g₁ + g₂) y)) =
      (fun y ↦ RCLike.im (g₁ y)) + fun y ↦ RCLike.im (g₂ y) := by
    ext y; simp
  rw [Pi.add_apply, condExpGen_eq_re_add_im, condExpGen_eq_re_add_im,
    condExpGen_eq_re_add_im, hre_fn, him_fn, hre, him, Pi.add_apply, Pi.add_apply,
    RCLike.ofReal_add, RCLike.ofReal_add]
  ring

/-- Extended conditional expectation is subtractive on conditionable functions. -/
theorem condExpGen_sub (hm : m ≤ m₀) {g₁ g₂ : X → 𝕜}
    (hg₁ : Conditionable hm μ g₁) (hg₂ : Conditionable hm μ g₂) :
    condExpGen hm μ (g₁ - g₂) =ᵐ[μ] condExpGen hm μ g₁ - condExpGen hm μ g₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← condExpGen_neg hm μ g₂]
  exact condExpGen_add hm hg₁ hg₂.neg

private lemma realCondExpGen_mul_of_measurable_left (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {a u : X → ℝ} (ha : Measurable[m] a) (hu : Conditionable hm μ u) :
    realCondExpGen hm μ (a * u) =ᵐ[μ] a * realCondExpGen hm μ u := by
  have hau : Conditionable hm μ (a * u) := hu.mul_of_measurable_left ha
  obtain ⟨hpu, hnu⟩ := condLExp_ofReal_lt_top_of_conditionable hu
  obtain ⟨hpau, hnau⟩ := condLExp_ofReal_lt_top_of_conditionable hau
  let ap : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (a y)
  let an : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (-a y)
  let up : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u y)
  let un : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (-u y)
  have hpos_neg : ∀ r : ℝ, ENNReal.ofReal r = ENNReal.ofReal (max r 0) := fun r ↦ by
    cases le_total 0 r with
    | inl h => simp [max_eq_left h]
    | inr h => simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
  have heq : (fun y ↦ ENNReal.ofReal (a y * u y)) + (ap * un + an * up) =
      (fun y ↦ ENNReal.ofReal (-(a y * u y))) + (ap * up + an * un) := by
    ext y
    simp only [Pi.add_apply, Pi.mul_apply, ap, an, up, un]
    rw [hpos_neg (a y), hpos_neg (-a y), hpos_neg (u y), hpos_neg (-u y),
      hpos_neg (a y * u y), hpos_neg (-(a y * u y))]
    repeat rw [← ENNReal.ofReal_mul (le_max_right _ _)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [max_def]
    split_ifs <;> nlinarith
  have hap_m : Measurable[m] ap := ENNReal.measurable_ofReal.comp ha
  have han_m : Measurable[m] an := ENNReal.measurable_ofReal.comp ha.neg
  have hap_m₀ : AEMeasurable ap μ := (hap_m.mono hm le_rfl).aemeasurable
  have hup_m : AEMeasurable up μ := hu.1.aemeasurable.ennreal_ofReal
  have hun_m : AEMeasurable un μ := hu.1.neg.aemeasurable.ennreal_ofReal
  have haup_m : AEMeasurable (fun y ↦ ENNReal.ofReal (a y * u y)) μ :=
    hau.1.aemeasurable.ennreal_ofReal
  have haun_m : AEMeasurable (fun y ↦ ENNReal.ofReal (-(a y * u y))) μ :=
    hau.1.neg.aemeasurable.ennreal_ofReal
  have hL := condLExp_congr_ae (mΩ := m) (P := μ) (Eventually.of_forall (congrFun heq))
  filter_upwards [hL,
    condLExp_add_left (mΩ := m) (P := μ) (ap * un + an * up) haup_m,
    condLExp_add_left (mΩ := m) (P := μ) (an * up) (hap_m₀.mul hun_m),
    condLExp_add_left (mΩ := m) (P := μ) (ap * up + an * un) haun_m,
    condLExp_add_left (mΩ := m) (P := μ) (an * un) (hap_m₀.mul hup_m),
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm hap_m hun_m,
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm han_m hup_m,
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm hap_m hup_m,
    TauCeti.MeasureTheory.condLExp_mul_of_measurable_left hm han_m hun_m,
    hpu, hnu, hpau, hnau]
    with x hx ha1 ha2 hb1 hb2 hm1 hm2 hm3 hm4 fpu fnu fpau fnau
  simp only [Pi.add_apply, Pi.mul_apply] at hx ha1 ha2 hb1 hb2 hm1 hm2 hm3 hm4 fpau fnau
  rw [ha1, ha2, hb1, hb2, hm1, hm2, hm3, hm4] at hx
  have ap_nt : ap x ≠ ∞ := ENNReal.ofReal_ne_top
  have an_nt : an x ≠ ∞ := ENNReal.ofReal_ne_top
  have fpau' : μ⁻[fun y ↦ ENNReal.ofReal (a y * u y) | m] x < ∞ := fpau
  have fnau' : μ⁻[fun y ↦ ENNReal.ofReal (-(a y * u y)) | m] x < ∞ := fnau
  have hreal := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_add fpau'.ne (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ap_nt fnu.ne, ENNReal.mul_ne_top an_nt fpu.ne⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top ap_nt fnu.ne) (ENNReal.mul_ne_top an_nt fpu.ne),
    ENNReal.toReal_add fnau'.ne (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ap_nt fpu.ne, ENNReal.mul_ne_top an_nt fnu.ne⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top ap_nt fpu.ne) (ENNReal.mul_ne_top an_nt fnu.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
  have ha_eq : (ap x).toReal - (an x).toReal = a x := by
    cases le_total 0 (a x) with
    | inl h => simp [ap, an, ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    | inr h => simp [ap, an, ENNReal.ofReal_of_nonpos h, ENNReal.toReal_ofReal (neg_nonneg.mpr h)]
  simp only [realCondExpGen, Pi.mul_apply, condExpGen_def, RCLike.re_to_real, RCLike.im_to_real,
    RCLike.ofReal_real_eq_id, id_eq, RCLike.I_to_real, mul_zero, add_zero]
  rw [← ha_eq]
  linarith

private lemma rclike_im_eq_zero_or_I_im_eq_one (z : 𝕜) :
    RCLike.im z = 0 ∨ RCLike.im (RCLike.I : 𝕜) = 1 := by
  rcases eq_or_ne (RCLike.I : 𝕜) 0 with hI | hI
  · left
    have hz := RCLike.re_add_im z
    rw [hI, mul_zero, add_zero] at hz
    rw [← hz, RCLike.ofReal_im]
  · right
    have h := RCLike.re_add_im (RCLike.I : 𝕜)
    rw [RCLike.I_re, RCLike.ofReal_zero, zero_add] at h
    have h1 : ((RCLike.im (RCLike.I : 𝕜) : ℝ) : 𝕜) = 1 :=
      mul_right_cancel₀ hI (by simpa using h)
    simpa using congrArg RCLike.re h1

/-- Pull-out property for `condExpGen`: an `m`-measurable function pulls out of `condExpGen`
without global integrability of either factor. -/
theorem condExpGen_mul_of_measurable_left (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {h g : X → 𝕜} (hh : Measurable[m] h) (hg : Conditionable hm μ g) :
    condExpGen hm μ (h * g) =ᵐ[μ] h * condExpGen hm μ g := by
  have _hhg : Conditionable hm μ (h * g) := hg.mul_of_measurable_left hh
  have hh_re : Measurable[m] (fun y ↦ RCLike.re (h y)) := RCLike.continuous_re.measurable.comp hh
  have hh_im : Measurable[m] (fun y ↦ RCLike.im (h y)) := RCLike.continuous_im.measurable.comp hh
  obtain ⟨hg_re, hg_im⟩ := conditionable_real_parts hg
  have hre_sub : (fun y ↦ RCLike.re ((h * g) y)) =
      (fun y ↦ RCLike.re (h y)) * (fun y ↦ RCLike.re (g y)) -
      (fun y ↦ RCLike.im (h y)) * (fun y ↦ RCLike.im (g y)) := by
    ext y; simp [RCLike.mul_re]
  have him_add : (fun y ↦ RCLike.im ((h * g) y)) =
      (fun y ↦ RCLike.re (h y)) * (fun y ↦ RCLike.im (g y)) +
      (fun y ↦ RCLike.im (h y)) * (fun y ↦ RCLike.re (g y)) := by
    ext y; simp [RCLike.mul_im]
  have hre_eq : realCondExpGen hm μ (fun y ↦ RCLike.re ((h * g) y)) =ᵐ[μ]
      (fun y ↦ RCLike.re (h y)) * realCondExpGen hm μ (fun y ↦ RCLike.re (g y)) -
      (fun y ↦ RCLike.im (h y)) * realCondExpGen hm μ (fun y ↦ RCLike.im (g y)) := by
    rw [hre_sub, sub_eq_add_neg]
    have hneg_im : -(fun y ↦ RCLike.im (h y)) * (fun y ↦ RCLike.im (g y)) =
        -((fun y ↦ RCLike.im (h y)) * (fun y ↦ RCLike.im (g y))) :=
      neg_mul (fun y ↦ RCLike.im (h y)) (fun y ↦ RCLike.im (g y))
    filter_upwards [realCondExpGen_add (hg_re.mul_of_measurable_left hh_re)
        (hg_im.mul_of_measurable_left hh_im).neg,
      realCondExpGen_mul_of_measurable_left hm hh_re hg_re,
      realCondExpGen_mul_of_measurable_left hm hh_im hg_im] with x hadd hm1 hm2
    have hneg_r : realCondExpGen hm μ (-((fun y ↦ RCLike.im (h y)) *
        fun y ↦ RCLike.im (g y))) x =
        -realCondExpGen hm μ ((fun y ↦ RCLike.im (h y)) * fun y ↦ RCLike.im (g y)) x :=
      congrFun (condExpGen_neg hm μ _) x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hadd hm1 hm2 hneg_r ⊢
    rw [hadd, hneg_r, hm1, hm2, ← sub_eq_add_neg]
  have him_eq : realCondExpGen hm μ (fun y ↦ RCLike.im ((h * g) y)) =ᵐ[μ]
      (fun y ↦ RCLike.re (h y)) * realCondExpGen hm μ (fun y ↦ RCLike.im (g y)) +
      (fun y ↦ RCLike.im (h y)) * realCondExpGen hm μ (fun y ↦ RCLike.re (g y)) := by
    rw [him_add]
    filter_upwards [realCondExpGen_add (hg_im.mul_of_measurable_left hh_re)
        (hg_re.mul_of_measurable_left hh_im),
      realCondExpGen_mul_of_measurable_left hm hh_re hg_im,
      realCondExpGen_mul_of_measurable_left hm hh_im hg_re] with x hadd hm1 hm2
    simp only [Pi.add_apply, Pi.mul_apply] at hadd hm1 hm2 ⊢
    rw [hadd, hm1, hm2]
  filter_upwards [hre_eq, him_eq] with x hre him
  have hre' : realCondExpGen hm μ (fun y ↦ RCLike.re ((h * g) y)) x =
      RCLike.re (h x) * realCondExpGen hm μ (fun y ↦ RCLike.re (g y)) x -
        RCLike.im (h x) * realCondExpGen hm μ (fun y ↦ RCLike.im (g y)) x := hre
  have him' : realCondExpGen hm μ (fun y ↦ RCLike.im ((h * g) y)) x =
      RCLike.re (h x) * realCondExpGen hm μ (fun y ↦ RCLike.im (g y)) x +
        RCLike.im (h x) * realCondExpGen hm μ (fun y ↦ RCLike.re (g y)) x := him
  simp only [Pi.mul_apply]
  rw [condExpGen_eq_re_add_im, condExpGen_eq_re_add_im, hre', him']
  rcases rclike_im_eq_zero_or_I_im_eq_one (h x) with him0 | hI1
  · apply RCLike.ext
    · simp [RCLike.mul_re, RCLike.I_re, him0]
    · simp [RCLike.mul_im, RCLike.I_re, him0, mul_assoc]
  · apply RCLike.ext
    · simp [RCLike.mul_re, RCLike.I_re, hI1]
    · simp [RCLike.mul_im, RCLike.I_re, hI1]

/-- Constant scalar multiplication pulls out of `condExpGen` on conditionable functions. -/
theorem condExpGen_const_smul (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (c : 𝕜) {g : X → 𝕜} (hg : Conditionable hm μ g) :
    condExpGen hm μ (c • g) =ᵐ[μ] c • condExpGen hm μ g := by
  have hmul : c • g = (fun _ ↦ c) * g := by ext y; simp
  have hmul2 : c • condExpGen hm μ g = (fun _ ↦ c) * condExpGen hm μ g := by ext y; simp
  rw [hmul, hmul2]
  exact condExpGen_mul_of_measurable_left hm measurable_const hg

/-- Extended conditional expectation preserves `μ`-a.e. nonnegativity. -/
theorem condExpGen_nonneg (hm : m ≤ m₀) {f : X → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    0 ≤ᵐ[μ] condExpGen hm μ f := by
  have hzero : (fun y ↦ ENNReal.ofReal (-f y)) =ᵐ[μ] 0 := by
    filter_upwards [hf] with y hy
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hy)
  filter_upwards [condLExp_congr_ae (mΩ := m) (P := μ) hzero] with x hx
  simp only [condExpGen_def, Pi.zero_apply, condLExp_zero, RCLike.re_to_real,
    RCLike.im_to_real] at hx ⊢
  rw [hx]
  simp [ENNReal.toReal_nonneg]

/-- Extended conditional expectation of a `μ`-a.e. strictly positive conditionable function is
strictly positive `μ`-almost everywhere. -/
theorem condExpGen_pos_ae (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {f : X → ℝ} (hf : Conditionable hm μ f) (hf_pos : ∀ᵐ x ∂μ, 0 < f x) :
    ∀ᵐ x ∂μ, 0 < condExpGen hm μ f x := by
  let L : X → ℝ≥0∞ := μ⁻[fun y ↦ ENNReal.ofReal (f y) | m]
  let A : Set X := {x | L x = 0}
  have hAm : MeasurableSet[m] A := (measurable_condLExp m μ _) (measurableSet_singleton 0)
  have hint0 : ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ = 0 := by
    rw [← setLIntegral_condLExp hm μ (fun y ↦ ENNReal.ofReal (f y)) hAm]
    exact lintegral_eq_zero_of_ae_eq_zero
      (ae_restrict_of_forall_mem (hm A hAm) fun x hx ↦ hx)
  have hae0 : ∀ᵐ y ∂μ, y ∈ A → ENNReal.ofReal (f y) = 0 :=
    (ae_restrict_iff' (hm A hAm)).mp
      ((lintegral_eq_zero_iff' hf.1.aemeasurable.ennreal_ofReal.restrict).mp hint0)
  have hL_pos : ∀ᵐ x ∂μ, 0 < L x := by
    filter_upwards [hae0, hf_pos] with x hxA hxpos
    by_contra hle
    have hx0 : L x = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hof0 : ENNReal.ofReal (f x) = 0 := hxA hx0
    exact hxpos.not_ge (ENNReal.ofReal_eq_zero.mp hof0)
  obtain ⟨hL_lt, _⟩ := condLExp_ofReal_lt_top_of_conditionable hf
  have hneg_zero : (fun y ↦ ENNReal.ofReal (-f y)) =ᵐ[μ] 0 := by
    filter_upwards [hf_pos] with y hy
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hy.le)
  filter_upwards [hL_pos, hL_lt, condLExp_congr_ae (mΩ := m) (P := μ) hneg_zero]
    with x hpos hlt hneg
  simp only [condExpGen_def, Pi.zero_apply, condLExp_zero, RCLike.re_to_real,
    RCLike.im_to_real] at hneg ⊢
  rw [hneg]
  simp only [ENNReal.toReal_zero, sub_zero, RCLike.ofReal_real_eq_id, id_eq, RCLike.I_to_real,
    mul_zero, add_zero]
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

end LinearityAndPositivity

section InequalitiesAndVanishing

variable {X 𝕜 : Type*} [RCLike 𝕜] {m m₀ : MeasurableSpace X} {μ : Measure[m₀] X}

private lemma exists_seq_covering_of_conditionable (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {g : X → 𝕜} (hg : Conditionable hm μ g) :
    ∃ B : ℕ → Set X, (∀ k, MeasurableSet[m] (B k)) ∧ Monotone B ∧
      (∀ k, IntegrableOn g (B k) μ) ∧ (∀ᵐ x ∂μ, x ∈ ⋃ k, B k) := by
  let S : ℕ → Set X := accumulate (@spanningSets X m (μ.trim hm) _)
  let L : X → ℝ≥0∞ := μ⁻[fun y ↦ ‖g y‖ₑ | m]
  let B : ℕ → Set X := fun k ↦ {x | L x ≤ (k : ℝ≥0∞)} ∩ S k
  have hL_meas : Measurable[m] L := measurable_condLExp m μ _
  have hS_meas : ∀ k, MeasurableSet[m] (S k) := fun k ↦
    MeasurableSet.biUnion (Set.to_countable _)
      fun i _ ↦ @measurableSet_spanningSets X m (μ.trim hm) _ i
  have hB_mono : Monotone B := by
    intro k l hkl x hx
    have hx1 : L x ≤ (k : ℝ≥0∞) := hx.1
    have hx2 : x ∈ S k := hx.2
    exact ⟨hx1.trans (Nat.cast_le.mpr hkl), monotone_accumulate hkl hx2⟩
  refine ⟨B, fun k ↦ (hL_meas measurableSet_Iic).inter (hS_meas k), hB_mono, fun k ↦ ?_, ?_⟩
  · refine ⟨hg.1.restrict, ?_⟩
    have hBm : MeasurableSet[m] (B k) := (hL_meas measurableSet_Iic).inter (hS_meas k)
    have hS_fin : μ (S k) < ∞ := by
      rw [← trim_measurableSet_eq hm (hS_meas k)]
      change μ.trim hm (⋃ i ∈ {i : ℕ | i ≤ k}, @spanningSets X m (μ.trim hm) _ i) < ∞
      exact @measure_biUnion_lt_top X ℕ m (μ.trim hm) _ _ (Set.finite_le_nat k)
        fun i _ ↦ @measure_spanningSets_lt_top X m (μ.trim hm) _ i
    have hB_fin : μ (B k) < ∞ := (measure_mono inter_subset_right).trans_lt hS_fin
    calc ∫⁻ y in B k, ‖g y‖ₑ ∂μ
        = ∫⁻ x in B k, L x ∂μ := (setLIntegral_condLExp hm μ (fun y ↦ ‖g y‖ₑ) hBm).symm
      _ ≤ ∫⁻ _ in B k, (k : ℝ≥0∞) ∂μ :=
          setLIntegral_mono_ae' (hm (B k) hBm) (Eventually.of_forall fun _ hx ↦ hx.1)
      _ = (k : ℝ≥0∞) * μ (B k) := setLIntegral_const (B k) k
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) hB_fin
  · have hS_univ : (⋃ k, S k) = Set.univ :=
      (Set.iUnion_accumulate (s := @spanningSets X m (μ.trim hm) _)).trans
        (@iUnion_spanningSets X m (μ.trim hm) _)
    filter_upwards [hg.2] with x hx
    obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt hx.ne
    have hxS : x ∈ ⋃ k, S k := hS_univ ▸ Set.mem_univ x
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hxS
    exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
      ⟨hn₁.le.trans (Nat.cast_le.mpr (le_max_left n₁ n₂)),
        monotone_accumulate (le_max_right n₁ n₂) hn₂⟩⟩

/-- **Conditional Jensen's inequality** for `condExpGen`: for $1 \le p$,
$\|\mathrm{condExpGen}(g)\|^p \le \mathrm{condExpGen}(\|g\|^p)$ $\mu$-almost everywhere whenever
both $g$ and $\|g\|^p$ are conditionable. -/
theorem norm_condExpGen_rpow_le (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {p : ℝ} (hp : 1 ≤ p) {g : X → 𝕜} (hg : Conditionable hm μ g)
    (hgp : Conditionable hm μ (fun y ↦ ‖g y‖ ^ p)) :
    ∀ᵐ x ∂μ, ‖condExpGen hm μ g x‖ ^ p ≤ condExpGen hm μ (fun y ↦ ‖g y‖ ^ p) x := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨B₁, hB₁m, hB₁_mono, hB₁int, hB₁cov⟩ := exists_seq_covering_of_conditionable hm hg
  obtain ⟨B₂, hB₂m, hB₂_mono, hB₂int, hB₂cov⟩ := exists_seq_covering_of_conditionable hm hgp
  let B : ℕ → Set X := fun k ↦ B₁ k ∩ B₂ k
  have hBm : ∀ k, MeasurableSet[m] (B k) := fun k ↦ (hB₁m k).inter (hB₂m k)
  have hstep : ∀ k : ℕ, ∀ᵐ x ∂μ, x ∈ B k →
      ‖condExpGen hm μ g x‖ ^ p ≤ condExpGen hm μ (fun y ↦ ‖g y‖ ^ p) x := by
    intro k
    let gk : X → 𝕜 := (B k).indicator g
    let gpk : X → ℝ := (B k).indicator (fun y ↦ ‖g y‖ ^ p)
    have hgk_int : Integrable gk μ :=
      (hB₁int k).mono_set inter_subset_left |>.integrable_indicator (hm (B k) (hBm k))
    have hgpk_eq : (fun y ↦ ‖gk y‖ ^ p) = gpk := by
      ext y
      by_cases hy : y ∈ B k
      · simp [gk, gpk, hy]
      · simp [gk, gpk, hy, Real.zero_rpow hp_pos.ne']
    have hgpk_int : Integrable (fun y ↦ ‖gk y‖ ^ p) μ := by
      rw [hgpk_eq]
      exact (hB₂int k).mono_set inter_subset_right |>.integrable_indicator (hm (B k) (hBm k))
    have hj := Integrable.norm_condExp_rpow_le (m := m) hp hgpk_int
    filter_upwards [hj, condExpGen_indicator hm (hBm k) g,
      condExpGen_eq_condExp_of_integrable hm hgk_int,
      condExpGen_indicator hm (hBm k) (fun y ↦ ‖g y‖ ^ p),
      condExpGen_eq_condExp_of_integrable hm (hgpk_eq ▸ hgpk_int)]
      with x hxj hi1 he1 hi2 he2 hxB
    have h1 : μ[gk | m] x = condExpGen hm μ g x := by
      rw [← he1, hi1, Set.indicator_of_mem hxB]
    have h2 : μ[fun y ↦ ‖gk y‖ ^ p | m] x = condExpGen hm μ (fun y ↦ ‖g y‖ ^ p) x := by
      rw [hgpk_eq, ← he2, hi2, Set.indicator_of_mem hxB]
    rwa [← h1, ← h2]
  have hcov : ∀ᵐ x ∂μ, ∃ k, x ∈ B k := by
    filter_upwards [hB₁cov, hB₂cov] with x hx1 hx2
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hx1
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hx2
    exact ⟨max k₁ k₂, hB₁_mono (le_max_left k₁ k₂) hk₁, hB₂_mono (le_max_right k₁ k₂) hk₂⟩
  filter_upwards [ae_all_iff.mpr hstep, hcov] with x hx ⟨k, hk⟩
  exact hx k hk

private lemma condLExp_mul_eq_zero_of_rpow_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {r : ℝ} (hr : 0 < r) {F G : X → ℝ≥0∞} (hF : AEMeasurable F μ) :
    ∀ᵐ x ∂μ, μ⁻[fun y ↦ F y ^ r | m] x = 0 → μ⁻[fun y ↦ F y * G y | m] x = 0 := by
  let E : Set X := {x | μ⁻[fun y ↦ F y ^ r | m] x = 0}
  have hEm : MeasurableSet[m] E := (measurable_condLExp m μ _) (measurableSet_singleton 0)
  have hint0 : ∫⁻ y in E, F y ^ r ∂μ = 0 := by
    rw [← setLIntegral_condLExp hm μ (fun y ↦ F y ^ r) hEm]
    exact lintegral_eq_zero_of_ae_eq_zero
      (ae_restrict_of_forall_mem (hm E hEm) fun _ hx ↦ hx)
  have haeF : ∀ᵐ y ∂μ, y ∈ E → F y = 0 := by
    have hFr := (ae_restrict_iff' (hm E hEm)).mp
      ((lintegral_eq_zero_iff' (hF.pow_const r).restrict).mp hint0)
    filter_upwards [hFr] with y hy hyE
    exact (ENNReal.rpow_eq_zero_iff.mp (hy hyE)).elim And.left
      fun ⟨_, hr0⟩ ↦ absurd hr hr0.not_gt
  have hFG : E.indicator (fun y ↦ F y * G y) =ᵐ[μ] 0 := by
    filter_upwards [haeF] with y hy
    by_cases hyE : y ∈ E
    · simp [hyE, hy]
    · simp [hyE]
  filter_upwards [condLExp_indicator hm hEm (fun y ↦ F y * G y),
    condLExp_congr_ae (mΩ := m) (P := μ) hFG] with x hi hc hxE
  have hxE' : x ∈ E := hxE
  simp only [Pi.zero_apply, condLExp_zero] at hc
  rw [← Set.indicator_of_mem hxE' (μ⁻[fun y ↦ F y * G y | m]), ← hi, hc]

private lemma ennreal_rpow_ne_zero_of_ne_zero {z : ℝ≥0∞} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    z ^ r ≠ 0 := by
  rcases eq_or_ne z ∞ with rfl | htop
  · simp [hr]
  · exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hz) htop).ne'

private lemma exists_seq_rat_tendsto_real (y : ℝ) :
    ∃ qn : ℕ → ℚ, Tendsto (fun n ↦ (qn n : ℝ)) atTop (𝓝 y) := by
  have hex : ∀ n : ℕ, ∃ q : ℚ, y - 1 / ((n : ℝ) + 1) < q ∧ (q : ℝ) < y :=
    fun n ↦ exists_rat_btwn (sub_lt_self y (by positivity))
  refine ⟨fun n ↦ Classical.choose (hex n), ?_⟩
  have ht1 : Tendsto (fun n : ℕ ↦ y - 1 / ((n : ℝ) + 1)) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 tendsto_const_nhds
    (fun n ↦ (Classical.choose_spec (hex n)).1.le)
    (fun n ↦ (Classical.choose_spec (hex n)).2.le)

private lemma toReal_ofReal_eq_max (r : ℝ) : (ENNReal.ofReal r).toReal = max r 0 := by
  cases le_total 0 r with
  | inl h => simp [ENNReal.toReal_ofReal h, max_eq_left h]
  | inr h => simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]

private lemma condLExp_mul_le_rpow (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {p q : ℝ} (hpq : p.HolderConjugate q) {F G : X → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∀ᵐ x ∂μ, μ⁻[fun y ↦ F y * G y | m] x ≤
      (μ⁻[fun y ↦ F y ^ p | m] x) ^ (1 / p) * (μ⁻[fun y ↦ G y ^ q | m] x) ^ (1 / q) := by
  let A : X → ℝ≥0∞ := μ⁻[fun y ↦ F y ^ p | m]
  let B : X → ℝ≥0∞ := μ⁻[fun y ↦ G y ^ q | m]
  let C : X → ℝ≥0∞ := μ⁻[fun y ↦ F y * G y | m]
  have hyoung : ∀ (t s : ℚ), ∀ᵐ x ∂μ,
      (ENNReal.ofReal t * ENNReal.ofReal s) * C x ≤
        (ENNReal.ofReal t ^ p / ENNReal.ofReal p) * A x +
        (ENNReal.ofReal s ^ q / ENNReal.ofReal q) * B x := by
    intro t s
    have hpt : (fun y ↦ (ENNReal.ofReal t * ENNReal.ofReal s) * (F y * G y)) ≤
        (ENNReal.ofReal t ^ p / ENNReal.ofReal p) • (fun y ↦ F y ^ p) +
        (ENNReal.ofReal s ^ q / ENNReal.ofReal q) • (fun y ↦ G y ^ q) := by
      intro y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (ENNReal.ofReal t * ENNReal.ofReal s) * (F y * G y)
          = (ENNReal.ofReal t * F y) * (ENNReal.ofReal s * G y) := by ring
        _ ≤ (ENNReal.ofReal t * F y) ^ p / ENNReal.ofReal p +
              (ENNReal.ofReal s * G y) ^ q / ENNReal.ofReal q :=
            ENNReal.young_inequality _ _ hpq
        _ = (ENNReal.ofReal t ^ p / ENNReal.ofReal p) * F y ^ p +
              (ENNReal.ofReal s ^ q / ENNReal.ofReal q) * G y ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg,
              ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg]
            simp only [div_eq_mul_inv, mul_right_comm]
    have hc₁ : ENNReal.ofReal t * ENNReal.ofReal s ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hc₂ : ENNReal.ofReal t ^ p / ENNReal.ofReal p ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr hpq.pos).ne'
    have hc₃ : ENNReal.ofReal s ^ q / ENNReal.ofReal q ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.symm.nonneg ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
    filter_upwards [condLExp_mono (mΩ := m) (P := μ) (Eventually.of_forall hpt),
      condLExp_smul' (mΩ := m) (P := μ) (fun y ↦ F y * G y) hc₁,
      condLExp_add_left (mΩ := m) (P := μ)
        ((ENNReal.ofReal s ^ q / ENNReal.ofReal q) • fun y ↦ G y ^ q)
        ((hF.pow_const p).const_mul _),
      condLExp_smul' (mΩ := m) (P := μ) (fun y ↦ F y ^ p) hc₂,
      condLExp_smul' (mΩ := m) (P := μ) (fun y ↦ G y ^ q) hc₃]
      with x hle hs1 hadd hs2 hs3
    have hs1' : μ⁻[fun y ↦ ENNReal.ofReal t * ENNReal.ofReal s * (F y * G y) | m] x =
        (ENNReal.ofReal t * ENNReal.ofReal s) * C x := hs1
    have hadd' : μ⁻[((ENNReal.ofReal t ^ p / ENNReal.ofReal p) • fun y ↦ F y ^ p) +
        (ENNReal.ofReal s ^ q / ENNReal.ofReal q) • fun y ↦ G y ^ q | m] x =
        μ⁻[(ENNReal.ofReal t ^ p / ENNReal.ofReal p) • fun y ↦ F y ^ p | m] x +
        μ⁻[(ENNReal.ofReal s ^ q / ENNReal.ofReal q) • fun y ↦ G y ^ q | m] x := hadd
    have hs2' : μ⁻[(ENNReal.ofReal t ^ p / ENNReal.ofReal p) • fun y ↦ F y ^ p | m] x =
        (ENNReal.ofReal t ^ p / ENNReal.ofReal p) * A x := hs2
    have hs3' : μ⁻[(ENNReal.ofReal s ^ q / ENNReal.ofReal q) • fun y ↦ G y ^ q | m] x =
        (ENNReal.ofReal s ^ q / ENNReal.ofReal q) * B x := hs3
    rw [hs1', hadd', hs2', hs3'] at hle
    exact hle
  have hzero_left : ∀ᵐ x ∂μ, A x = 0 → C x = 0 :=
    condLExp_mul_eq_zero_of_rpow_eq_zero hm hpq.pos hF
  have hzero_right : ∀ᵐ x ∂μ, B x = 0 → C x = 0 := by
    have hmul_comm : (fun y ↦ F y * G y) = fun y ↦ G y * F y := by ext y; ring
    simpa only [C, hmul_comm] using
      condLExp_mul_eq_zero_of_rpow_eq_zero hm hpq.symm.pos (G := F) hG
  filter_upwards [ae_all_iff.mpr fun t : ℚ ↦ ae_all_iff.mpr fun s : ℚ ↦ hyoung t s,
    hzero_left, hzero_right] with x hts hA0 hB0
  change C x ≤ A x ^ (1 / p) * B x ^ (1 / q)
  by_cases hAx0 : A x = 0
  · rw [hA0 hAx0]; simp
  by_cases hBx0 : B x = 0
  · rw [hB0 hBx0]; simp
  by_cases hAtop : A x = ∞
  · have hBq_pos : (B x) ^ (1 / q) ≠ 0 :=
      ennreal_rpow_ne_zero_of_ne_zero hBx0 (one_div_pos.mpr hpq.symm.pos)
    rw [hAtop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.pos), ENNReal.top_mul hBq_pos]
    exact le_top
  by_cases hBtop : B x = ∞
  · have hAp_pos : (A x) ^ (1 / p) ≠ 0 :=
      ennreal_rpow_ne_zero_of_ne_zero hAx0 (one_div_pos.mpr hpq.pos)
    rw [hBtop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.symm.pos), ENNReal.mul_top hAp_pos]
    exact le_top
  have hCtop : C x ≠ ∞ := by
    intro hC
    have h11 := hts 1 1
    simp only [Rat.cast_one, ENNReal.ofReal_one, one_mul, ENNReal.one_rpow, one_div] at h11
    rw [hC] at h11
    have hrhs : (ENNReal.ofReal p)⁻¹ * A x + (ENNReal.ofReal q)⁻¹ * B x < ∞ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr
          (ENNReal.ofReal_pos.mpr hpq.pos).ne').lt_top (lt_top_iff_ne_top.mpr hAtop),
        ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr
          (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne').lt_top (lt_top_iff_ne_top.mpr hBtop)⟩
    exact hrhs.not_ge h11
  set a : ℝ := (A x).toReal
  set b : ℝ := (B x).toReal
  set c : ℝ := (C x).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hAx0 hAtop
  have hb_pos : 0 < b := ENNReal.toReal_pos hBx0 hBtop
  obtain ⟨qn, hqn⟩ := exists_seq_rat_tendsto_real (a ^ (-(1 / p)))
  obtain ⟨rn, hrn⟩ := exists_seq_rat_tendsto_real (b ^ (-(1 / q)))
  have hreal_n : ∀ n : ℕ,
      max (qn n : ℝ) 0 * max (rn n : ℝ) 0 * c ≤
        (max (qn n : ℝ) 0) ^ p / p * a + (max (rn n : ℝ) 0) ^ q / q * b := by
    intro n
    have hq := hts (qn n) (rn n)
    have hq' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.div_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr hpq.pos).ne') hAtop,
      ENNReal.mul_ne_top (ENNReal.div_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hpq.symm.nonneg ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne') hBtop⟩) hq
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top (ENNReal.div_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr hpq.pos).ne') hAtop)
      (ENNReal.mul_ne_top (ENNReal.div_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hpq.symm.nonneg ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne') hBtop),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg,
      toReal_ofReal_eq_max, toReal_ofReal_eq_max] at hq'
    exact hq'
  have htnR : Tendsto (fun n ↦ max (qn n : ℝ) 0) atTop (𝓝 (a ^ (-(1 / p)))) := by
    have hmax : max (a ^ (-(1 / p))) 0 = a ^ (-(1 / p)) := max_eq_left (by positivity)
    rw [← hmax]
    exact hqn.max tendsto_const_nhds
  have hsnR : Tendsto (fun n ↦ max (rn n : ℝ) 0) atTop (𝓝 (b ^ (-(1 / q)))) := by
    have hmax : max (b ^ (-(1 / q))) 0 = b ^ (-(1 / q)) := max_eq_left (by positivity)
    rw [← hmax]
    exact hrn.max tendsto_const_nhds
  have hlhs : Tendsto (fun n ↦ max (qn n : ℝ) 0 * max (rn n : ℝ) 0 * c) atTop
      (𝓝 (a ^ (-(1 / p)) * b ^ (-(1 / q)) * c)) :=
    (htnR.mul hsnR).mul tendsto_const_nhds
  have hrhs : Tendsto
      (fun n ↦ (max (qn n : ℝ) 0) ^ p / p * a + (max (rn n : ℝ) 0) ^ q / q * b) atTop
      (𝓝 ((a ^ (-(1 / p))) ^ p / p * a + (b ^ (-(1 / q))) ^ q / q * b)) :=
    ((htnR.rpow_const (Or.inr hpq.nonneg)).div_const p |>.mul tendsto_const_nhds).add
      ((hsnR.rpow_const (Or.inr hpq.symm.nonneg)).div_const q |>.mul tendsto_const_nhds)
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hreal_n)
  have hap_inv : (a ^ (-(1 / p))) ^ p * a = 1 := by
    rw [← Real.rpow_mul ha_pos.le, neg_mul, one_div_mul_cancel hpq.pos.ne',
      Real.rpow_neg_one, inv_mul_cancel₀ ha_pos.ne']
  have hbq_inv : (b ^ (-(1 / q))) ^ q * b = 1 := by
    rw [← Real.rpow_mul hb_pos.le, neg_mul, one_div_mul_cancel hpq.symm.pos.ne',
      Real.rpow_neg_one, inv_mul_cancel₀ hb_pos.ne']
  have hrhs_one : (a ^ (-(1 / p))) ^ p / p * a + (b ^ (-(1 / q))) ^ q / q * b = 1 := by
    calc (a ^ (-(1 / p))) ^ p / p * a + (b ^ (-(1 / q))) ^ q / q * b
        = ((a ^ (-(1 / p))) ^ p * a) / p + ((b ^ (-(1 / q))) ^ q * b) / q := by ring
      _ = 1 / p + 1 / q := by rw [hap_inv, hbq_inv]
      _ = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  rw [hrhs_one] at hlim
  have hc_real : c ≤ a ^ (1 / p) * b ^ (1 / q) := by
    rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hb_pos.le] at hlim
    have hpos_prod : 0 < a ^ (1 / p) * b ^ (1 / q) := by positivity
    calc c = a ^ (1 / p) * b ^ (1 / q) * ((a ^ (1 / p))⁻¹ * (b ^ (1 / q))⁻¹ * c) := by
            field_simp
      _ ≤ a ^ (1 / p) * b ^ (1 / q) * 1 :=
          mul_le_mul_of_nonneg_left hlim hpos_prod.le
      _ = a ^ (1 / p) * b ^ (1 / q) := mul_one _
  have hc_enn : ENNReal.ofReal c ≤ ENNReal.ofReal (a ^ (1 / p) * b ^ (1 / q)) :=
    ENNReal.ofReal_le_ofReal hc_real
  rw [ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg ha_pos.le (one_div_nonneg.mpr hpq.nonneg),
    ← ENNReal.ofReal_rpow_of_nonneg hb_pos.le (one_div_nonneg.mpr hpq.symm.nonneg)] at hc_enn
  simpa only [a, b, c, ENNReal.ofReal_toReal hCtop, ENNReal.ofReal_toReal hAtop,
    ENNReal.ofReal_toReal hBtop] using hc_enn

private lemma enorm_condExpGen_le (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {g : X → 𝕜} (hg : Conditionable hm μ g) :
    ∀ᵐ x ∂μ, ‖condExpGen hm μ g x‖ₑ ≤ μ⁻[fun y ↦ ‖g y‖ₑ | m] x := by
  obtain ⟨B, hBm, _, hBint, hBcov⟩ := exists_seq_covering_of_conditionable hm hg
  have hstep : ∀ k : ℕ, ∀ᵐ x ∂μ, x ∈ B k →
      ‖condExpGen hm μ g x‖ₑ ≤ μ⁻[fun y ↦ ‖g y‖ₑ | m] x := by
    intro k
    let gk : X → 𝕜 := (B k).indicator g
    have hgk_int : Integrable gk μ := (hBint k).integrable_indicator (hm (B k) (hBm k))
    have hnorm := norm_condExp_le (μ := μ) (m := m) gk
    have hngk : (fun y ↦ ‖gk y‖) = (B k).indicator (fun y ↦ ‖g y‖) := by
      ext y; by_cases hy : y ∈ B k <;> simp [gk, hy]
    have hngk_int : Integrable (fun y ↦ ‖gk y‖) μ := hgk_int.norm
    have hcond_norm : (fun x ↦ (μ⁻[fun y ↦ ENNReal.ofReal ‖gk y‖ | m] x).toReal) =ᵐ[μ]
        μ[fun y ↦ ‖gk y‖ | m] := by
      rw [← condExpGen_eq_toReal_condLExp_of_nonneg hm μ (fun _ ↦ norm_nonneg _)]
      exact condExpGen_eq_condExp_of_integrable hm hngk_int
    have henorm_eq : (fun y ↦ ENNReal.ofReal ‖gk y‖) =
        (B k).indicator (fun y ↦ ‖g y‖ₑ) := by
      ext y; by_cases hy : y ∈ B k <;> simp [gk, hy, ofReal_norm]
    filter_upwards [hnorm, hcond_norm, condExpGen_indicator hm (hBm k) g,
      condExpGen_eq_condExp_of_integrable hm hgk_int,
      condLExp_indicator hm (hBm k) (fun y ↦ ‖g y‖ₑ)]
      with x hxnorm hxcond hi1 he1 hi2 hxB
    have hce : condExpGen hm μ g x = μ[gk | m] x := by
      rw [← he1, hi1, Set.indicator_of_mem hxB]
    have hle : ‖condExpGen hm μ g x‖ ≤ (μ⁻[(B k).indicator (fun y ↦ ‖g y‖ₑ) | m] x).toReal := by
      rw [hce, ← henorm_eq]
      exact hxnorm.trans_eq hxcond.symm
    rw [hi2, Set.indicator_of_mem hxB] at hle
    calc ‖condExpGen hm μ g x‖ₑ
        = ENNReal.ofReal ‖condExpGen hm μ g x‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (μ⁻[fun y ↦ ‖g y‖ₑ | m] x).toReal := ENNReal.ofReal_le_ofReal hle
      _ ≤ μ⁻[fun y ↦ ‖g y‖ₑ | m] x := ENNReal.ofReal_toReal_le
  filter_upwards [ae_all_iff.mpr hstep, hBcov] with x hx hcov
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov
  exact hx k hk

/-- **Conditional Hölder's inequality** for `condExpGen`: for real conjugate exponents
$p, q > 1$ with $1/p + 1/q = 1$,
$\|\mathrm{condExpGen}(f g)\| \le \mathrm{condExpGen}(\|f\|^p)^{1/p} \cdot
\mathrm{condExpGen}(\|g\|^q)^{1/q}$ $\mu$-almost everywhere whenever $fg$, $\|f\|^p$, and
$\|g\|^q$ are conditionable. -/
theorem norm_condExpGen_mul_le (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : X → 𝕜}
    (hfg : Conditionable hm μ (f * g))
    (hfp : Conditionable hm μ (fun y ↦ ‖f y‖ ^ p))
    (hgq : Conditionable hm μ (fun y ↦ ‖g y‖ ^ q)) :
    ∀ᵐ x ∂μ, ‖condExpGen hm μ (f * g) x‖ ≤
      condExpGen hm μ (fun y ↦ ‖f y‖ ^ p) x ^ (1 / p) *
        condExpGen hm μ (fun y ↦ ‖g y‖ ^ q) x ^ (1 / q) := by
  have hF_meas : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ := by
    refine AEMeasurable.congr (hfp.1.aemeasurable.pow_const (1 / p)).ennreal_ofReal
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpq.pos.ne', Real.rpow_one,
      ofReal_norm]
  have hG_meas : AEMeasurable (fun y ↦ ‖g y‖ₑ) μ := by
    refine AEMeasurable.congr (hgq.1.aemeasurable.pow_const (1 / q)).ennreal_ofReal
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one,
      ofReal_norm]
  have hFp_eq : (fun y ↦ ‖f y‖ₑ ^ p) = fun y ↦ ENNReal.ofReal (‖f y‖ ^ p) := by
    ext y; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg]
  have hGq_eq : (fun y ↦ ‖g y‖ₑ ^ q) = fun y ↦ ENNReal.ofReal (‖g y‖ ^ q) := by
    ext y; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.nonneg]
  obtain ⟨hFp_lt, _⟩ := condLExp_ofReal_lt_top_of_conditionable hfp
  obtain ⟨hGq_lt, _⟩ := condLExp_ofReal_lt_top_of_conditionable hgq
  rw [← hFp_eq] at hFp_lt
  rw [← hGq_eq] at hGq_lt
  rw [condExpGen_eq_toReal_condLExp_of_nonneg hm μ (fun _ ↦ by positivity),
    condExpGen_eq_toReal_condLExp_of_nonneg hm μ (fun _ ↦ by positivity)]
  filter_upwards [enorm_condExpGen_le hm hfg, condLExp_mul_le_rpow hm hpq hF_meas hG_meas,
    hFp_lt, hGq_lt] with x h1 h2 hfp_fin hgq_fin
  have hmul_eq : (fun y ↦ ‖f y‖ₑ * ‖g y‖ₑ) = fun y ↦ ‖(f * g) y‖ₑ := by
    ext y; simp [eNorm_mul]
  rw [hmul_eq] at h2
  have hle : ‖condExpGen hm μ (f * g) x‖ₑ ≤
      (μ⁻[fun y ↦ ‖f y‖ₑ ^ p | m] x) ^ (1 / p) *
        (μ⁻[fun y ↦ ‖g y‖ₑ ^ q | m] x) ^ (1 / q) := h1.trans h2
  have hrhs_ne_top : (μ⁻[fun y ↦ ‖f y‖ₑ ^ p | m] x) ^ (1 / p) *
      (μ⁻[fun y ↦ ‖g y‖ₑ ^ q | m] x) ^ (1 / q) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg) hfp_fin.ne)
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) hgq_fin.ne)
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hFp_eq, hGq_eq] at htoReal

/-- Extended conditional expectation respects `μ`-almost everywhere equality. -/
@[gcongr]
theorem condExpGen_congr_ae (hm : m ≤ m₀) {g₁ g₂ : X → 𝕜} (hg : g₁ =ᵐ[μ] g₂) :
    condExpGen hm μ g₁ =ᵐ[μ] condExpGen hm μ g₂ := by
  have h1 : (fun y ↦ ENNReal.ofReal (RCLike.re (g₁ y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (RCLike.re (g₂ y)) := hg.mono fun y hy ↦ congrArg _ (congrArg _ hy)
  have h2 : (fun y ↦ ENNReal.ofReal (-RCLike.re (g₁ y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (-RCLike.re (g₂ y)) :=
    hg.mono fun y hy ↦ congrArg _ (congrArg Neg.neg (congrArg _ hy))
  have h3 : (fun y ↦ ENNReal.ofReal (RCLike.im (g₁ y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (RCLike.im (g₂ y)) := hg.mono fun y hy ↦ congrArg _ (congrArg _ hy)
  have h4 : (fun y ↦ ENNReal.ofReal (-RCLike.im (g₁ y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (-RCLike.im (g₂ y)) :=
    hg.mono fun y hy ↦ congrArg _ (congrArg Neg.neg (congrArg _ hy))
  filter_upwards [condLExp_congr_ae (mΩ := m) (P := μ) h1,
    condLExp_congr_ae (mΩ := m) (P := μ) h2,
    condLExp_congr_ae (mΩ := m) (P := μ) h3,
    condLExp_congr_ae (mΩ := m) (P := μ) h4] with x hx1 hx2 hx3 hx4
  simp only [condExpGen_def, hx1, hx2, hx3, hx4]

private lemma ae_eq_zero_on_condLExp_rpow_eq_zero (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {p : ℝ} (hp : 0 < p) {u : X → 𝕜} (hu : AEStronglyMeasurable u μ)
    {B : Set X} (hB : MeasurableSet[m] B) :
    let E := B ∩ {x | μ⁻[fun y ↦ ‖u y‖ₑ ^ p | m] x = 0}
    MeasurableSet[m] E ∧ ∀ᵐ y ∂μ, y ∈ E → u y = 0 := by
  intro E
  have hEm : MeasurableSet[m] E :=
    hB.inter ((measurable_condLExp m μ _) (measurableSet_singleton 0))
  refine ⟨hEm, ?_⟩
  have hint0 : ∫⁻ y in E, ‖u y‖ₑ ^ p ∂μ = 0 := by
    rw [← setLIntegral_condLExp hm μ (fun y ↦ ‖u y‖ₑ ^ p) hEm]
    exact lintegral_eq_zero_of_ae_eq_zero
      (ae_restrict_of_forall_mem (hm E hEm) fun _ hx ↦ hx.2)
  have hae : ∀ᵐ y ∂μ, y ∈ E → ‖u y‖ₑ ^ p = 0 :=
    (ae_restrict_iff' (hm E hEm)).mp
      ((lintegral_eq_zero_iff' (hu.eNorm.pow_const p).restrict).mp hint0)
  filter_upwards [hae] with y hy hyE
  have hnorm0 : ‖u y‖ₑ = 0 :=
    (ENNReal.rpow_eq_zero_iff.mp (hy hyE)).elim And.left fun ⟨_, h0⟩ ↦ absurd hp h0.not_gt
  exact eNorm_eq_zero.mp hnorm0

/-- Vanishing bridge in $\mathbb{R}_{\ge 0}\infty$: if the conditional $L^{p'}$-norm of $u$
multiplied by the conditional $L^q$-norm of $w$ vanishes $\mu$-a.e. on an $m$-measurable set
$B$, then $w \cdot \mathrm{condExpGen}(u \cdot \mathbf{1}_B f) = 0$ $\mu$-almost everywhere. -/
theorem ae_mul_condExpGen_eq_zero_of_condLExp_rpow_mul_eq_zero
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {p' q : ℝ} (hpq : p'.HolderConjugate q)
    {B : Set X} (hB : MeasurableSet[m] B) {u w : X → 𝕜}
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ)
    (hzero : ∀ᵐ x ∂μ, x ∈ B →
      μ⁻[fun y ↦ ‖u y‖ₑ ^ p' | m] x ^ (1 / p') *
        μ⁻[fun y ↦ ‖w y‖ₑ ^ q | m] x ^ (1 / q) = 0)
    (f : X → 𝕜) :
    w * condExpGen hm μ (u * B.indicator f) =ᵐ[μ] 0 := by
  let E := B ∩ {x | μ⁻[fun y ↦ ‖u y‖ₑ ^ p' | m] x = 0}
  let F := B ∩ {x | μ⁻[fun y ↦ ‖w y‖ₑ ^ q | m] x = 0}
  obtain ⟨hEm, huE⟩ := ae_eq_zero_on_condLExp_rpow_eq_zero hm hpq.pos hu hB
  obtain ⟨hFm, hwF⟩ := ae_eq_zero_on_condLExp_rpow_eq_zero hm hpq.symm.pos hw hB
  have hE_ind : E.indicator (u * B.indicator f) =ᵐ[μ] 0 := by
    filter_upwards [huE] with y hy
    by_cases hyE : y ∈ E
    · have hyu : u y = 0 := hy hyE
      simp [hyE, hyu]
    · simp [hyE]
  have hB_eq : u * B.indicator f = B.indicator (u * f) := by
    ext y
    by_cases hy : y ∈ B
    · simp [hy]
    · simp [hy]
  filter_upwards [hzero, hwF,
    condExpGen_indicator hm hEm (u * B.indicator f),
    (condExpGen_congr_ae hm hE_ind).trans
      (Eventually.of_forall (congrFun (condExpGen_zero hm μ))),
    condExpGen_indicator hm hB (u * f)]
    with x hxzero hwxF hiE hcE hiB
  simp only [Pi.mul_apply, Pi.zero_apply] at hcE ⊢
  by_cases hxB : x ∈ B
  · have hprod := mul_eq_zero.mp (hxzero hxB)
    rcases hprod with hu0 | hw0
    · have hu0' : μ⁻[fun y ↦ ‖u y‖ₑ ^ p' | m] x = 0 :=
        (ENNReal.rpow_eq_zero_iff.mp hu0).elim And.left
          fun ⟨_, h0⟩ ↦ absurd (one_div_pos.mpr hpq.pos) h0.not_gt
      have hxE : x ∈ E := ⟨hxB, hu0'⟩
      have hce0 : condExpGen hm μ (u * B.indicator f) x = 0 := by
        rw [← Set.indicator_of_mem hxE (condExpGen hm μ (u * B.indicator f)), ← hiE, hcE]
      simp [hce0]
    · have hw0' : μ⁻[fun y ↦ ‖w y‖ₑ ^ q | m] x = 0 :=
        (ENNReal.rpow_eq_zero_iff.mp hw0).elim And.left
          fun ⟨_, h0⟩ ↦ absurd (one_div_pos.mpr hpq.symm.pos) h0.not_gt
      have hxF : x ∈ F := ⟨hxB, hw0'⟩
      simp [hwxF hxF]
  · have hce0 : condExpGen hm μ (u * B.indicator f) x = 0 := by
      rw [hB_eq, hiB, Set.indicator_of_notMem hxB]
    simp [hce0]

/-- Vanishing bridge on `m`-measurable sets in `.toReal` form: if the conditional $L^{p'}$-norm
of $u$ and conditional $L^q$-norm of $w$ are $\mu$-a.e. finite on an $m$-measurable set $B$ and
their product vanishes $\mu$-a.e. on $B$, then
$w \cdot \mathrm{condExpGen}(u \cdot \mathbf{1}_B f) = 0$ $\mu$-almost everywhere. -/
theorem ae_mul_condExpGen_eq_zero_of_toReal_condLExp_rpow_mul_eq_zero
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {p' q : ℝ} (hpq : p'.HolderConjugate q)
    {B : Set X} (hB : MeasurableSet[m] B) {u w : X → 𝕜}
    (hu : AEStronglyMeasurable u μ) (hw : AEStronglyMeasurable w μ)
    (hu_fin : ∀ᵐ x ∂μ, x ∈ B → μ⁻[fun y ↦ ‖u y‖ₑ ^ p' | m] x < ∞)
    (hw_fin : ∀ᵐ x ∂μ, x ∈ B → μ⁻[fun y ↦ ‖w y‖ₑ ^ q | m] x < ∞)
    (hzero : ∀ᵐ x ∂μ, x ∈ B →
      (μ⁻[fun y ↦ ‖u y‖ₑ ^ p' | m] x).toReal ^ (1 / p') *
        (μ⁻[fun y ↦ ‖w y‖ₑ ^ q | m] x).toReal ^ (1 / q) = 0)
    (f : X → 𝕜) :
    w * condExpGen hm μ (u * B.indicator f) =ᵐ[μ] 0 := by
  refine ae_mul_condExpGen_eq_zero_of_condLExp_rpow_mul_eq_zero hm hpq hB hu hw ?_ f
  filter_upwards [hu_fin, hw_fin, hzero] with x hufin hwfin hxz hxB
  have huf' := hufin hxB
  have hwf' := hwfin hxB
  rw [← ENNReal.ofReal_toReal huf'.ne, ← ENNReal.ofReal_toReal hwf'.ne,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hpq.nonneg),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hpq.symm.nonneg),
    ← ENNReal.ofReal_mul (by positivity), hxz hxB, ENNReal.ofReal_zero]

end InequalitiesAndVanishing

section RealBenchmarks

/-- Benchmark witness on $(\mathbb{R}, \mathcal{B}(\mathbb{R}), \mathrm{volume})$: the constant
function $1$ is conditionable (`Conditionable`) and satisfies
$\mathrm{condExpGen}(\mathrm{id}, \mathrm{volume}, 1) = 1$, even though $1$ is not Bochner
integrable on $\mathbb{R}$. -/
theorem conditionable_const_one_volume_real_and_not_integrable :
    Conditionable (le_rfl : Real.measurableSpace ≤ Real.measurableSpace)
        (volume : Measure ℝ) (fun _ ↦ (1 : ℝ)) ∧
      condExpGen (le_rfl : Real.measurableSpace ≤ Real.measurableSpace)
        (volume : Measure ℝ) (fun _ ↦ (1 : ℝ)) = (fun _ ↦ 1) ∧
      ¬ Integrable (fun _ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
  refine ⟨Conditionable.of_bound aestronglyMeasurable_const 1
      (Eventually.of_forall fun _ ↦ by simp), ?_, ?_⟩
  · rw [condExpGen_eq_toReal_condLExp_of_nonneg _ _ (fun _ ↦ zero_le_one)]
    ext x
    have hone : (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 := by ext _; simp
    have : SigmaFinite
        ((volume : Measure ℝ).trim (le_rfl : Real.measurableSpace ≤ Real.measurableSpace)) := by
      simpa using (inferInstance : SigmaFinite (volume : Measure ℝ))
    rw [hone, condLExp_one (le_rfl : Real.measurableSpace ≤ Real.measurableSpace)
      (volume : Measure ℝ)]
    simp
  · rw [integrable_const_iff, isFiniteMeasure_iff]
    simp

end RealBenchmarks

end MeasureTheory
