module

public import PaperLib.Optimization.Control.Passivity.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Dissipativity, Supply Rates, Available Storage, and System Indices

Coordinate-free foundations for continuous-time dissipativity theory of input–state–output systems
`ẋ = f(x, u)`, `y = h(x, u)` on real normed and inner product spaces:

1. **Quadratic supply rates**: `PaperLib.Dynamics.l2GainSupplyRate`,
   `PaperLib.Dynamics.passivitySupplyRate'`, `PaperLib.Dynamics.ifpSupplyRate`, and
   `PaperLib.Dynamics.ofpSupplyRate`, with monotonicity and the
   `ofpSupplyRate`-to-`l2GainSupplyRate` completion-of-squares bound.
2. **Admissible control trajectories**: `PaperLib.Dynamics.IsControlTrajectoryOn` on
   `[t₀, t₁] ⊆ [0, ∞)` with `AEStronglyMeasurable` and `L²`-integrable controls/outputs, bridged
   from `PaperLib.Dynamics.IsForwardControlTrajectoryOn`, with restriction (`mono`), shifting
   (`shift`), concatenation (`concat`), and interval integrability of inner products and supply
   rates.
3. **Dissipativity and available storage**: `PaperLib.Dynamics.IsSupplyRate`,
   `PaperLib.Dynamics.HasStorageFunction`, `PaperLib.Dynamics.IsDissipative`,
   `PaperLib.Dynamics.availableStorageSet`, and `PaperLib.Dynamics.availableStorage'`
   (nonnegativity, storage minimality, and Willems's storage-function theorems).
4. **System indices and differential criteria**: `PaperLib.Dynamics.HasL2GainStorage`,
   `PaperLib.Dynamics.HasL2Gain`, `PaperLib.Dynamics.IsPassiveStorage`,
   `PaperLib.Dynamics.IsPassive`, `PaperLib.Dynamics.HasIFPStorage`, `PaperLib.Dynamics.HasIFP`,
   `PaperLib.Dynamics.IsInputStrictlyPassive`, `PaperLib.Dynamics.HasOFPStorage`,
   `PaperLib.Dynamics.HasOFP`, `PaperLib.Dynamics.IsOutputStrictlyPassive`, OFP-to-`L₂`-gain
   (`HasL2GainStorage.of_hasOFPStorage`, `HasL2Gain.of_hasOFP`), and differential criteria via
   FTC-2.
5. **Concrete `EuclideanSpace ℝ (Fin 1)` witnesses**: positive certificates and negative sharpness
   counterexamples for `f x u = -x + u`, `h x u = x`.

## Main declarations

- `PaperLib.Dynamics.l2GainSupplyRate`, `PaperLib.Dynamics.passivitySupplyRate'`,
  `PaperLib.Dynamics.ifpSupplyRate`, `PaperLib.Dynamics.ofpSupplyRate`,
  `PaperLib.Dynamics.mul_ofpSupplyRate_le_l2GainSupplyRate`.
- `PaperLib.Dynamics.IsControlTrajectoryOn`,
  `PaperLib.Dynamics.IsForwardControlTrajectoryOn.isControlTrajectoryOn`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.mono`, `PaperLib.Dynamics.IsControlTrajectoryOn.shift`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.concat`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.intervalIntegrable_inner`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.intervalIntegrable_l2GainSupplyRate`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.intervalIntegrable_passivitySupplyRate`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.intervalIntegrable_ifpSupplyRate`,
  `PaperLib.Dynamics.IsControlTrajectoryOn.intervalIntegrable_ofpSupplyRate`.
- `PaperLib.Dynamics.IsSupplyRate`, `PaperLib.Dynamics.HasStorageFunction`,
  `PaperLib.Dynamics.IsDissipative`, `PaperLib.Dynamics.availableStorageSet`,
  `PaperLib.Dynamics.availableStorage'`, `PaperLib.Dynamics.zero_mem_availableStorageSet`,
  `PaperLib.Dynamics.availableStorage_nonneg`,
  `PaperLib.Dynamics.bddAbove_availableStorageSet_of_hasStorageFunction`,
  `PaperLib.Dynamics.availableStorage_le_storage`,
  `PaperLib.Dynamics.hasStorageFunction_availableStorage`,
  `PaperLib.Dynamics.hasStorageFunction_availableStorage_of_isDissipative`.
- `PaperLib.Dynamics.HasL2GainStorage`, `PaperLib.Dynamics.HasL2Gain`,
  `PaperLib.Dynamics.IsPassiveStorage`, `PaperLib.Dynamics.IsPassive`,
  `PaperLib.Dynamics.HasIFPStorage`, `PaperLib.Dynamics.HasIFP`,
  `PaperLib.Dynamics.IsInputStrictlyPassive`, `PaperLib.Dynamics.HasOFPStorage`,
  `PaperLib.Dynamics.HasOFP`, `PaperLib.Dynamics.IsOutputStrictlyPassive`,
  `PaperLib.Dynamics.HasL2GainStorage.of_hasOFPStorage`, `PaperLib.Dynamics.HasL2Gain.of_hasOFP`,
  `PaperLib.Dynamics.hasStorageFunction_of_hasDerivWithinAt_le`,
  `PaperLib.Dynamics.hasL2GainStorage_of_deriv`, `PaperLib.Dynamics.isPassiveStorage_of_deriv`,
  `PaperLib.Dynamics.hasIFPStorage_of_deriv`, `PaperLib.Dynamics.hasOFPStorage_of_deriv`.
- `PaperLib.Dynamics.not_hasL2Gain_firstOrderLag_half`,
  `PaperLib.Dynamics.not_hasIFP_firstOrderLag_one`,
  `PaperLib.Dynamics.not_hasOFP_firstOrderLag_two`.
-/

public section

open MeasureTheory Set

namespace PaperLib.Dynamics

/-! ### 1. Quadratic supply rates -/

section SupplyRates

/-- The `L₂`-gain supply rate `γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2`. -/
def l2GainSupplyRate {U Y : Type*} [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]
    (γ : ℝ) (u : U) (y : Y) : ℝ :=
  γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2

theorem l2GainSupplyRate_def {U Y : Type*} [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]
    (γ : ℝ) :
    l2GainSupplyRate (U := U) (Y := Y) γ = fun u y ↦ γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem l2GainSupplyRate_apply {U Y : Type*} [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]
    (γ : ℝ) (u : U) (y : Y) :
    l2GainSupplyRate γ u y = γ ^ 2 * ‖u‖ ^ 2 - ‖y‖ ^ 2 := by
  rfl

/-- Monotonicity of `l2GainSupplyRate` in `γ` for `0 ≤ γ₁ ≤ γ₂`. -/
theorem l2GainSupplyRate_mono {U Y : Type*} [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (u : U) (y : Y) :
    l2GainSupplyRate γ₁ u y ≤ l2GainSupplyRate γ₂ u y := by
  have hsq : γ₁ ^ 2 ≤ γ₂ ^ 2 := by nlinarith
  simp only [l2GainSupplyRate_apply]
  linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖u‖)]

section InnerSupplyRates
variable {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The standard passivity supply rate `inner ℝ u y`. -/
def passivitySupplyRate' (u y : U) : ℝ :=
  inner ℝ u y

@[simp, grind =]
theorem passivitySupplyRate_apply' (u y : U) :
    passivitySupplyRate' u y = inner ℝ u y := by
  rfl

/-- The input-feedforward passivity (IFP) supply rate `inner ℝ u y - ν * ‖u‖ ^ 2`. -/
def ifpSupplyRate (ν : ℝ) (u y : U) : ℝ :=
  inner ℝ u y - ν * ‖u‖ ^ 2

theorem ifpSupplyRate_def (ν : ℝ) :
    ifpSupplyRate (U := U) ν = fun u y ↦ inner ℝ u y - ν * ‖u‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem ifpSupplyRate_apply (ν : ℝ) (u y : U) :
    ifpSupplyRate ν u y = inner ℝ u y - ν * ‖u‖ ^ 2 := by
  rfl

/-- At zero index `ν = 0`, `ifpSupplyRate` coincides with `passivitySupplyRate'`. -/
theorem ifpSupplyRate_zero : ifpSupplyRate (U := U) 0 = passivitySupplyRate' := by
  ext u y; simp

/-- Antitonicity of `ifpSupplyRate` in the IFP index `ν`. -/
theorem ifpSupplyRate_mono {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) (u y : U) :
    ifpSupplyRate ν₂ u y ≤ ifpSupplyRate ν₁ u y := by
  simp only [ifpSupplyRate_apply]
  linarith [mul_le_mul_of_nonneg_right hν (sq_nonneg ‖u‖)]

/-- The output-feedback passivity (OFP) supply rate `inner ℝ u y - ρ * ‖y‖ ^ 2`. -/
def ofpSupplyRate (ρ : ℝ) (u y : U) : ℝ :=
  inner ℝ u y - ρ * ‖y‖ ^ 2

theorem ofpSupplyRate_def (ρ : ℝ) :
    ofpSupplyRate (U := U) ρ = fun u y ↦ inner ℝ u y - ρ * ‖y‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem ofpSupplyRate_apply (ρ : ℝ) (u y : U) :
    ofpSupplyRate ρ u y = inner ℝ u y - ρ * ‖y‖ ^ 2 := by
  rfl

/-- At zero index `ρ = 0`, `ofpSupplyRate` coincides with `passivitySupplyRate'`. -/
theorem ofpSupplyRate_zero : ofpSupplyRate (U := U) 0 = passivitySupplyRate' := by
  ext u y; simp

/-- Antitonicity of `ofpSupplyRate` in the OFP index `ρ`. -/
theorem ofpSupplyRate_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (u y : U) :
    ofpSupplyRate ρ₂ u y ≤ ofpSupplyRate ρ₁ u y := by
  simp only [ofpSupplyRate_apply]
  linarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg ‖y‖)]

/-- Completion-of-squares pointwise inequality relating `ofpSupplyRate ρ` and
`l2GainSupplyRate (1 / ρ)` for `0 < ρ`. -/
theorem mul_ofpSupplyRate_le_l2GainSupplyRate {ρ : ℝ} (hρ : 0 < ρ) (u y : U) :
    (2 / ρ) * ofpSupplyRate ρ u y ≤ l2GainSupplyRate (1 / ρ) u y := by
  have hsq : 0 ≤ ‖(1 / ρ) • u - y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hρ.le), mul_pow,
    real_inner_smul_left] at hsq
  simp only [ofpSupplyRate_apply, l2GainSupplyRate_apply]
  have hmul : (2 / ρ) * (inner ℝ u y - ρ * ‖y‖ ^ 2) =
      2 * ((1 / ρ) * inner ℝ u y) - 2 * ‖y‖ ^ 2 := by
    field_simp [hρ.ne']
  linarith

end InnerSupplyRates
end SupplyRates

/-! ### 2. Admissible continuous-time control trajectories -/

section ControlTrajectory

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]

/-- `(x, u)` is an admissible continuous-time control trajectory for `(f, h)` on `[t₀, t₁]` inside
`(Xset, Uset, Yset)` when `0 ≤ t₀ ≤ t₁`, `x` is continuous on `[t₀, t₁]`, `x` has right
derivative `f (x t) (u t)` at every `t ∈ [t₀, t₁)`, `(x t, u t, h (x t) (u t)) ∈ Xset × Uset × Yset`
on `[t₀, t₁]`, `u` and `t ↦ h (x t) (u t)` are a.e. strongly measurable on `(t₀, t₁]`, and
`‖u‖ ^ 2` and `‖h (x ·) (u ·)‖ ^ 2` are interval-integrable on `t₀..t₁`. -/
def IsControlTrajectoryOn (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (x : ℝ → X) (u : ℝ → U) (t₀ t₁ : ℝ) : Prop :=
  0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Ico t₀ t₁, HasDerivWithinAt x (f (x t) (u t)) (Ici t) t) ∧
    (∀ t ∈ Icc t₀ t₁, x t ∈ Xset ∧ u t ∈ Uset ∧ h (x t) (u t) ∈ Yset) ∧
    AEStronglyMeasurable u (volume.restrict (Ioc t₀ t₁)) ∧
    AEStronglyMeasurable (fun t ↦ h (x t) (u t)) (volume.restrict (Ioc t₀ t₁)) ∧
    IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume t₀ t₁ ∧
    IntervalIntegrable (fun t ↦ ‖h (x t) (u t)‖ ^ 2) volume t₀ t₁

theorem isControlTrajectoryOn_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (x : ℝ → X) (u : ℝ → U) (t₀ t₁ : ℝ) :
    IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ =
      (0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Ico t₀ t₁, HasDerivWithinAt x (f (x t) (u t)) (Ici t) t) ∧
        (∀ t ∈ Icc t₀ t₁, x t ∈ Xset ∧ u t ∈ Uset ∧ h (x t) (u t) ∈ Yset) ∧
        AEStronglyMeasurable u (volume.restrict (Ioc t₀ t₁)) ∧
        AEStronglyMeasurable (fun t ↦ h (x t) (u t)) (volume.restrict (Ioc t₀ t₁)) ∧
        IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ ‖h (x t) (u t)‖ ^ 2) volume t₀ t₁) := by
  rfl

@[grind =]
theorem isControlTrajectoryOn_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ} :
    IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ ↔
      0 ≤ t₀ ∧ t₀ ≤ t₁ ∧ ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Ico t₀ t₁, HasDerivWithinAt x (f (x t) (u t)) (Ici t) t) ∧
        (∀ t ∈ Icc t₀ t₁, x t ∈ Xset ∧ u t ∈ Uset ∧ h (x t) (u t) ∈ Yset) ∧
        AEStronglyMeasurable u (volume.restrict (Ioc t₀ t₁)) ∧
        AEStronglyMeasurable (fun t ↦ h (x t) (u t)) (volume.restrict (Ioc t₀ t₁)) ∧
        IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume t₀ t₁ ∧
        IntervalIntegrable (fun t ↦ ‖h (x t) (u t)‖ ^ 2) volume t₀ t₁ := by
  rfl

/-- Bridge from `PaperLib.Dynamics.IsForwardControlTrajectoryOn` on `[t₀, t₁]` together with set
membership, measurability, and `L²`-integrability to `IsControlTrajectoryOn`. -/
theorem IsForwardControlTrajectoryOn.isControlTrajectoryOn {f : X → U → X} (h : X → U → Y)
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}
    (hx : PaperLib.Dynamics.IsForwardControlTrajectoryOn f x u (Icc t₀ t₁)) (ht₀ : 0 ≤ t₀)
    (ht₀₁ : t₀ ≤ t₁)
    (hmem : ∀ t ∈ Icc t₀ t₁, x t ∈ Xset ∧ u t ∈ Uset ∧ h (x t) (u t) ∈ Yset)
    (hmeas_u : AEStronglyMeasurable u (volume.restrict (Ioc t₀ t₁)))
    (hmeas_y : AEStronglyMeasurable (fun t ↦ h (x t) (u t)) (volume.restrict (Ioc t₀ t₁)))
    (hint_u : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume t₀ t₁)
    (hint_y : IntervalIntegrable (fun t ↦ ‖h (x t) (u t)‖ ^ 2) volume t₀ t₁) :
    IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ := by
  refine ⟨ht₀, ht₀₁, hx.continuousOn, fun t ht ↦ ?_, hmem, hmeas_u, hmeas_y, hint_u, hint_y⟩
  have hsub : Ico t t₁ ⊆ Icc t₀ t₁ := Ico_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
  exact ((hx t (mem_Icc_of_Ico ht)).mono hsub).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE ht.2)

private lemma ae_lt_on_Ioc (t₀ t₁ : ℝ) : ∀ᵐ t ∂(volume.restrict (Ioc t₀ t₁)), t < t₁ := by
  have hdiff : Ioc t₀ t₁ \ Iio t₁ ⊆ {t₁} := fun t ht ↦ le_antisymm ht.1.2 (not_lt.mp ht.2)
  have hnull : volume (Ioc t₀ t₁ \ Iio t₁) = 0 := measure_mono_null hdiff Real.volume_singleton
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull' : volume {t | ¬ (t ∈ Ioc t₀ t₁ → t < t₁)} = 0 := by
    convert hnull using 2; ext t; simp [imp_iff_not_or, not_and]
  exact ae_iff.mpr hnull'

namespace IsControlTrajectoryOn

variable {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U} {Yset : Set Y}
  {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}

/-- Restriction of an admissible control trajectory to a subinterval `[s₀, s₁] ⊆ [t₀, t₁]`. -/
theorem mono (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) {s₀ s₁ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₀₁ : s₀ ≤ s₁) (hsub : Icc s₀ s₁ ⊆ Icc t₀ t₁) :
    IsControlTrajectoryOn f h Xset Uset Yset x u s₀ s₁ := by
  obtain ⟨_, ht₀₁, hcont, hderiv, hmem, hmu, hmy, hiu, hiy⟩ := htraj
  have hle := (Icc_subset_Icc_iff hs₀₁).mp hsub
  have hioc : Ioc s₀ s₁ ⊆ Ioc t₀ t₁ := Ioc_subset_Ioc hle.1 hle.2
  have huicc : uIcc s₀ s₁ ⊆ uIcc t₀ t₁ := by
    rwa [uIcc_of_le hs₀₁, uIcc_of_le ht₀₁]
  refine ⟨hs₀, hs₀₁, hcont.mono hsub, fun t ht ↦ hderiv t (Ico_subset_Ico hle.1 hle.2 ht),
    fun t ht ↦ hmem t (hsub ht), hmu.mono_measure (Measure.restrict_mono hioc le_rfl),
    hmy.mono_measure (Measure.restrict_mono hioc le_rfl), hiu.mono_set huicc, hiy.mono_set huicc⟩

/-- Time-shifting an admissible control trajectory on `[t₀, t₁]` by `τ : ℝ` to `[t₀ + τ, t₁ + τ]`
whenever `0 ≤ t₀ + τ`. -/
theorem shift (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) (τ : ℝ)
    (hshift : 0 ≤ t₀ + τ) :
    IsControlTrajectoryOn f h Xset Uset Yset (fun t ↦ x (t - τ)) (fun t ↦ u (t - τ))
      (t₀ + τ) (t₁ + τ) := by
  obtain ⟨_, ht₀₁, hcont, hderiv, hmem, hmu, hmy, hiu, hiy⟩ := htraj
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - τ) (volume.restrict (Ioc (t₀ + τ) (t₁ + τ)))
      (volume.restrict (Ioc t₀ t₁)) := by
    have hpre : (fun t : ℝ ↦ t - τ) ⁻¹' Ioc t₀ t₁ = Ioc (t₀ + τ) (t₁ + τ) := by
      ext t; simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact (measurePreserving_sub_right volume τ).restrict_preimage_emb
      (Homeomorph.subRight τ).isClosedEmbedding.measurableEmbedding (Ioc t₀ t₁)
  refine ⟨hshift, by linarith, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
    hmu.comp_measurePreserving hmp, hmy.comp_measurePreserving hmp,
    hiu.comp_sub_right τ, hiy.comp_sub_right τ⟩
  · refine hcont.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
    exact ⟨le_sub_iff_add_le.mpr ht.1, sub_le_iff_le_add.mpr ht.2⟩
  · have ht' : t - τ ∈ Ico t₀ t₁ :=
      ⟨le_sub_iff_add_le.mpr ht.1, sub_lt_iff_lt_add.mpr ht.2⟩
    have hsub : HasDerivWithinAt (fun r : ℝ ↦ r - τ) 1 (Ici t) t := by
      simpa using ((hasDerivAt_id t).sub_const τ).hasDerivWithinAt
    have hmaps : MapsTo (fun r : ℝ ↦ r - τ) (Ici t) (Ici (t - τ)) :=
      fun r hr ↦ sub_le_sub_right hr τ
    simpa only [Function.comp_def, one_smul] using (hderiv (t - τ) ht').scomp t hsub hmaps
  · exact hmem (t - τ) ⟨le_sub_iff_add_le.mpr ht.1, sub_le_iff_le_add.mpr ht.2⟩

/-- Concatenating two admissible control trajectories on `[t₀, t₁]` and `[t₁, t₂]` matching at
`x₁ t₁ = x₂ t₁`. -/
theorem concat {x₁ x₂ : ℝ → X} {u₁ u₂ : ℝ → U} {t₂ : ℝ}
    (h₁ : IsControlTrajectoryOn f h Xset Uset Yset x₁ u₁ t₀ t₁)
    (h₂ : IsControlTrajectoryOn f h Xset Uset Yset x₂ u₂ t₁ t₂) (hmatch : x₁ t₁ = x₂ t₁) :
    IsControlTrajectoryOn f h Xset Uset Yset
      (fun t ↦ if t < t₁ then x₁ t else x₂ t) (fun t ↦ if t < t₁ then u₁ t else u₂ t) t₀ t₂ := by
  obtain ⟨ht₀, ht₀₁, hc₁, hd₁, hm₁, hmu₁, hmy₁, hiu₁, hiy₁⟩ := h₁
  obtain ⟨_, ht₁₂, hc₂, hd₂, hm₂, hmu₂, hmy₂, hiu₂, hiy₂⟩ := h₂
  let xC : ℝ → X := fun t ↦ if t < t₁ then x₁ t else x₂ t
  let uC : ℝ → U := fun t ↦ if t < t₁ then u₁ t else u₂ t
  have hxC_eq₁ : EqOn xC x₁ (Icc t₀ t₁) := fun t ht ↦ by
    by_cases hlt : t < t₁
    · simp [xC, hlt]
    · have hteq : t = t₁ := le_antisymm ht.2 (not_lt.mp hlt)
      simp [xC, hteq, hmatch]
  have hxC_eq₂ : EqOn xC x₂ (Icc t₁ t₂) := fun t ht ↦ by simp [xC, not_lt.mpr ht.1]
  have hcont : ContinuousOn xC (Icc t₀ t₂) := by
    rw [← Icc_union_Icc_eq_Icc ht₀₁ ht₁₂]
    exact (hc₁.congr hxC_eq₁).union_of_isClosed (hc₂.congr hxC_eq₂) isClosed_Icc isClosed_Icc
  have hderiv : ∀ t ∈ Ico t₀ t₂, HasDerivWithinAt xC (f (xC t) (uC t)) (Ici t) t := by
    intro t ht
    by_cases hlt : t < t₁
    · have heq : xC =ᶠ[nhdsWithin t (Ici t)] x₁ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        simp [xC, mem_Iio.mp hs]
      have hdt := (hd₁ t ⟨ht.1, hlt⟩).congr_of_eventuallyEq heq (by simp [xC, hlt])
      simpa [xC, uC, hlt] using hdt
    · have ht₁t : t₁ ≤ t := not_lt.mp hlt
      have heq : EqOn xC x₂ (Ici t) := fun s hs ↦ by simp [xC, not_lt.mpr (ht₁t.trans hs)]
      have hdt := (hd₂ t ⟨ht₁t, ht.2⟩).congr heq (by simp [xC, hlt])
      simpa [xC, uC, hlt] using hdt
  have hmem : ∀ t ∈ Icc t₀ t₂, xC t ∈ Xset ∧ uC t ∈ Uset ∧ h (xC t) (uC t) ∈ Yset := by
    intro t ht
    by_cases hlt : t < t₁
    · simpa [xC, uC, hlt] using hm₁ t ⟨ht.1, hlt.le⟩
    · simpa [xC, uC, hlt] using hm₂ t ⟨not_lt.mp hlt, ht.2⟩
  have huC_ae₁ : uC =ᵐ[volume.restrict (Ioc t₀ t₁)] u₁ :=
    (ae_lt_on_Ioc t₀ t₁).mono fun t ht ↦ by simp [uC, ht]
  have hyC_ae₁ : (fun t ↦ h (xC t) (uC t)) =ᵐ[volume.restrict (Ioc t₀ t₁)]
      (fun t ↦ h (x₁ t) (u₁ t)) :=
    (ae_lt_on_Ioc t₀ t₁).mono fun t ht ↦ by simp [xC, uC, ht]
  have huC_ae₂ : ∀ᵐ t ∂(volume.restrict (Ioc t₁ t₂)), uC t = u₂ t :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by simp [uC, not_lt.mpr ht.1.le]
  have hyC_ae₂ : ∀ᵐ t ∂(volume.restrict (Ioc t₁ t₂)), h (xC t) (uC t) = h (x₂ t) (u₂ t) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by simp [xC, uC, not_lt.mpr ht.1.le]
  have hioc_eq : Ioc t₀ t₂ = Ioc t₀ t₁ ∪ Ioc t₁ t₂ := (Ioc_union_Ioc_eq_Ioc ht₀₁ ht₁₂).symm
  have hmuC : AEStronglyMeasurable uC (volume.restrict (Ioc t₀ t₂)) := by
    rw [hioc_eq, Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    exact AEStronglyMeasurable.add_measure (hmu₁.congr huC_ae₁.symm)
      (hmu₂.congr (Filter.Eventually.mono huC_ae₂ fun _ ht ↦ ht.symm))
  have hmyC : AEStronglyMeasurable (fun t ↦ h (xC t) (uC t)) (volume.restrict (Ioc t₀ t₂)) := by
    rw [hioc_eq, Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    exact AEStronglyMeasurable.add_measure (hmy₁.congr hyC_ae₁.symm)
      (hmy₂.congr (Filter.Eventually.mono hyC_ae₂ fun _ ht ↦ ht.symm))
  have hiuC : IntervalIntegrable (fun t ↦ ‖uC t‖ ^ 2) volume t₀ t₂ := by
    refine IntervalIntegrable.trans (b := t₁) ?_ ?_
    · refine hiu₁.congr_ae ?_
      rw [uIoc_of_le ht₀₁]
      exact huC_ae₁.symm.mono fun t ht ↦ by simp [ht]
    · refine hiu₂.congr_ae ?_
      rw [uIoc_of_le ht₁₂]
      exact Filter.Eventually.mono huC_ae₂ fun t ht ↦ by simp [ht]
  have hiyC : IntervalIntegrable (fun t ↦ ‖h (xC t) (uC t)‖ ^ 2) volume t₀ t₂ := by
    refine IntervalIntegrable.trans (b := t₁) ?_ ?_
    · refine hiy₁.congr_ae ?_
      rw [uIoc_of_le ht₀₁]
      exact hyC_ae₁.symm.mono fun t ht ↦ by simp [ht]
    · refine hiy₂.congr_ae ?_
      rw [uIoc_of_le ht₁₂]
      exact Filter.Eventually.mono hyC_ae₂ fun t ht ↦ by simp [ht]
  exact ⟨ht₀, ht₀₁.trans ht₁₂, hcont, hderiv, hmem, hmuC, hmyC, hiuC, hiyC⟩

/-- Interval integrability of `l2GainSupplyRate γ` along any admissible control trajectory. -/
theorem intervalIntegrable_l2GainSupplyRate
    (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) (γ : ℝ) :
    IntervalIntegrable (fun t ↦ l2GainSupplyRate γ (u t) (h (x t) (u t))) volume t₀ t₁ := by
  obtain ⟨_, _, _, _, _, _, _, hiu, hiy⟩ := htraj
  simpa only [l2GainSupplyRate_apply] using (hiu.const_mul (γ ^ 2)).sub hiy

end IsControlTrajectoryOn
end ControlTrajectory

section ControlTrajectoryInner

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

namespace IsControlTrajectoryOn

/-- Interval integrability of the inner product `inner ℝ (u t) (h (x t) (u t))` along any
admissible control trajectory in an inner product space. -/
theorem intervalIntegrable_inner {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}
    (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) :
    IntervalIntegrable (fun t ↦ inner ℝ (u t) (h (x t) (u t))) volume t₀ t₁ := by
  obtain ⟨_, ht₀₁, _, _, _, hmu, hmy, hiu, hiy⟩ := htraj
  refine (hiu.add hiy).mono_fun' ?_ (.of_forall fun t ↦ ?_)
  · rw [uIoc_of_le ht₀₁]
    exact continuous_inner.comp_aestronglyMeasurable₂ hmu hmy
  · dsimp only
    rw [Real.norm_eq_abs]
    have hcs : |inner ℝ (u t) (h (x t) (u t))| ≤ ‖u t‖ * ‖h (x t) (u t)‖ :=
      abs_real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖u t‖ - ‖h (x t) (u t)‖)]

/-- Interval integrability of `passivitySupplyRate` along any admissible control trajectory. -/
theorem intervalIntegrable_passivitySupplyRate {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}
    (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) :
    IntervalIntegrable (fun t ↦ passivitySupplyRate' (u t) (h (x t) (u t))) volume t₀ t₁ := by
  simpa only [passivitySupplyRate_apply'] using htraj.intervalIntegrable_inner

/-- Interval integrability of `ifpSupplyRate ν` along any admissible control trajectory. -/
theorem intervalIntegrable_ifpSupplyRate {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}
    (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) (ν : ℝ) :
    IntervalIntegrable (fun t ↦ ifpSupplyRate ν (u t) (h (x t) (u t))) volume t₀ t₁ := by
  simpa only [ifpSupplyRate_apply] using
    htraj.intervalIntegrable_inner.sub (htraj.2.2.2.2.2.2.2.1.const_mul ν)

/-- Interval integrability of `ofpSupplyRate ρ` along any admissible control trajectory. -/
theorem intervalIntegrable_ofpSupplyRate {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}
    (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁) (ρ : ℝ) :
    IntervalIntegrable (fun t ↦ ofpSupplyRate ρ (u t) (h (x t) (u t))) volume t₀ t₁ := by
  simpa only [ofpSupplyRate_apply] using
    htraj.intervalIntegrable_inner.sub (htraj.2.2.2.2.2.2.2.2.const_mul ρ)

end IsControlTrajectoryOn
end ControlTrajectoryInner

/-! ### 3. General dissipativity, storage functions, and available storage -/

section Dissipativity

section SupplyRateDef

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]

/-- `w` is an admissible supply rate for `(f, h)` on `(Xset, Uset, Yset)` when every admissible
control trajectory renders `t ↦ w (u t) (h (x t) (u t))` interval-integrable. -/
def IsSupplyRate (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U) (Yset : Set Y)
    (w : U → Y → ℝ) : Prop :=
  ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
    IntervalIntegrable (fun t ↦ w (u t) (h (x t) (u t))) volume t₀ t₁

theorem isSupplyRate_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) :
    IsSupplyRate f h Xset Uset Yset w =
      ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
        IntervalIntegrable (fun t ↦ w (u t) (h (x t) (u t))) volume t₀ t₁ := by
  rfl

@[grind =]
theorem isSupplyRate_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {w : U → Y → ℝ} :
    IsSupplyRate f h Xset Uset Yset w ↔
      ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
        IntervalIntegrable (fun t ↦ w (u t) (h (x t) (u t))) volume t₀ t₁ := by
  rfl

/-- `l2GainSupplyRate γ` is an admissible supply rate. -/
theorem isSupplyRate_l2GainSupplyRate (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (γ : ℝ) :
    IsSupplyRate f h Xset Uset Yset (l2GainSupplyRate γ) :=
  fun _ _ _ _ htraj ↦ htraj.intervalIntegrable_l2GainSupplyRate γ

end SupplyRateDef

section InnerSupplyRateAdmissibility

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `passivitySupplyRate` is an admissible supply rate. -/
theorem isSupplyRate_passivitySupplyRate (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) :
    IsSupplyRate f h Xset Uset Yset passivitySupplyRate' :=
  fun _ _ _ _ htraj ↦ htraj.intervalIntegrable_passivitySupplyRate

/-- `ifpSupplyRate ν` is an admissible supply rate. -/
theorem isSupplyRate_ifpSupplyRate (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) (ν : ℝ) :
    IsSupplyRate f h Xset Uset Yset (ifpSupplyRate ν) :=
  fun _ _ _ _ htraj ↦ htraj.intervalIntegrable_ifpSupplyRate ν

/-- `ofpSupplyRate ρ` is an admissible supply rate. -/
theorem isSupplyRate_ofpSupplyRate (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) (ρ : ℝ) :
    IsSupplyRate f h Xset Uset Yset (ofpSupplyRate ρ) :=
  fun _ _ _ _ htraj ↦ htraj.intervalIntegrable_ofpSupplyRate ρ

end InnerSupplyRateAdmissibility

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]

/-- `S : X → ℝ` is a storage function for `(f, h)` with respect to supply rate `w` on
`(Xset, Uset, Yset)` if `S ≥ 0` on `Xset` and every admissible trajectory satisfies
`S (x t₁) - S (x t₀) ≤ ∫ t in t₀..t₁, w (u t) (h (x t) (u t))` with integrable supply. -/
def HasStorageFunction (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (S : X → ℝ) : Prop :=
  (∀ x ∈ Xset, 0 ≤ S x) ∧
    ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
      IntervalIntegrable (fun t ↦ w (u t) (h (x t) (u t))) volume t₀ t₁ ∧
        S (x t₁) - S (x t₀) ≤ ∫ t in t₀..t₁, w (u t) (h (x t) (u t))

theorem hasStorageFunction_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (S : X → ℝ) :
    HasStorageFunction f h Xset Uset Yset w S =
      ((∀ x ∈ Xset, 0 ≤ S x) ∧
        ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
          IntervalIntegrable (fun t ↦ w (u t) (h (x t) (u t))) volume t₀ t₁ ∧
            S (x t₁) - S (x t₀) ≤ ∫ t in t₀..t₁, w (u t) (h (x t) (u t))) := by
  rfl

@[grind =]
theorem hasStorageFunction_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ} :
    HasStorageFunction f h Xset Uset Yset w S ↔
      (∀ x ∈ Xset, 0 ≤ S x) ∧
        ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
          IntervalIntegrable (fun t ↦ w (u t) (h (x t) (u t))) volume t₀ t₁ ∧
            S (x t₁) - S (x t₀) ≤ ∫ t in t₀..t₁, w (u t) (h (x t) (u t)) := by
  rfl

/-- Any storage function induces an admissible supply rate. -/
theorem HasStorageFunction.isSupplyRate {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasStorageFunction f h Xset Uset Yset w S) :
    IsSupplyRate f h Xset Uset Yset w :=
  fun x u t₀ t₁ htraj ↦ (hS.2 x u t₀ t₁ htraj).1

/-- `(f, h)` is dissipative with respect to supply rate `w` on `(Xset, Uset, Yset)` when it admits
a storage function. -/
def IsDissipative (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U) (Yset : Set Y)
    (w : U → Y → ℝ) : Prop :=
  ∃ S, HasStorageFunction f h Xset Uset Yset w S

theorem isDissipative_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) :
    IsDissipative f h Xset Uset Yset w = ∃ S, HasStorageFunction f h Xset Uset Yset w S := by
  rfl

@[grind =]
theorem isDissipative_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {w : U → Y → ℝ} :
    IsDissipative f h Xset Uset Yset w ↔ ∃ S, HasStorageFunction f h Xset Uset Yset w S := by
  rfl

/-- Promote an explicit storage function to `IsDissipative`. -/
theorem HasStorageFunction.isDissipative {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasStorageFunction f h Xset Uset Yset w S) :
    IsDissipative f h Xset Uset Yset w :=
  ⟨S, hS⟩

/-- Every dissipative supply rate is an admissible supply rate. -/
theorem IsDissipative.isSupplyRate {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} (hd : IsDissipative f h Xset Uset Yset w) :
    IsSupplyRate f h Xset Uset Yset w :=
  let ⟨_, hS⟩ := hd; hS.isSupplyRate

/-- The set of extractable energy values `-∫ t in 0..t₁, w (u t) (h (x t) (u t))` over all
admissible trajectories on `[0, t₁]` starting at `x 0 = x₀`. -/
def availableStorageSet (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) : Set ℝ :=
  {r : ℝ | ∃ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ ∧ x 0 = x₀ ∧
    r = -∫ t in (0 : ℝ)..t₁, w (u t) (h (x t) (u t))}

theorem availableStorageSet_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) :
    availableStorageSet f h Xset Uset Yset w x₀ =
      {r : ℝ | ∃ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ ∧ x 0 = x₀ ∧
        r = -∫ t in (0 : ℝ)..t₁, w (u t) (h (x t) (u t))} := by
  rfl

@[grind =]
theorem mem_availableStorageSet_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X} {r : ℝ} :
    r ∈ availableStorageSet f h Xset Uset Yset w x₀ ↔
      ∃ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ ∧ x 0 = x₀ ∧
        r = -∫ t in (0 : ℝ)..t₁, w (u t) (h (x t) (u t)) := by
  rfl

/-- Willems's available storage `Sₐ(x₀) := sSup (availableStorageSet ... x₀)`. -/
noncomputable def availableStorage' (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) : ℝ :=
  sSup (availableStorageSet f h Xset Uset Yset w x₀)

theorem availableStorage_def' (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) :
    availableStorage' f h Xset Uset Yset w x₀ =
      sSup (availableStorageSet f h Xset Uset Yset w x₀) := by
  rfl

private lemma isControlTrajectoryOn_point {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {x₀ : X} {u₀ : U} (hx₀ : x₀ ∈ Xset) (hu₀ : u₀ ∈ Uset)
    (hy₀ : h x₀ u₀ ∈ Yset) :
    IsControlTrajectoryOn f h Xset Uset Yset (fun _ ↦ x₀) (fun _ ↦ u₀) 0 0 :=
  ⟨le_rfl, le_rfl, continuousOn_const, fun _ ht ↦ (lt_irrefl _ (ht.1.trans_lt ht.2)).elim,
    fun _ _ ↦ ⟨hx₀, hu₀, hy₀⟩, aestronglyMeasurable_const, aestronglyMeasurable_const,
    intervalIntegrable_const, intervalIntegrable_const⟩

/-- Whenever `x₀ ∈ Xset` admits an input `u₀ ∈ Uset` with `h x₀ u₀ ∈ Yset`, the trivial `[0, 0]`
trajectory witnesses `0 ∈ availableStorageSet f h Xset Uset Yset w x₀`. -/
theorem zero_mem_availableStorageSet {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} (w : U → Y → ℝ) {x₀ : X} (hx₀ : x₀ ∈ Xset)
    (hu₀ : ∃ u₀ ∈ Uset, h x₀ u₀ ∈ Yset) :
    0 ∈ availableStorageSet f h Xset Uset Yset w x₀ := by
  obtain ⟨u₀, hu₀_mem, hy₀_mem⟩ := hu₀
  exact ⟨fun _ ↦ x₀, fun _ ↦ u₀, 0, isControlTrajectoryOn_point hx₀ hu₀_mem hy₀_mem, rfl, by simp⟩

private lemma zero_mem_availableStorageSet_of_nonempty {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X}
    (hne : (availableStorageSet f h Xset Uset Yset w x₀).Nonempty) :
    0 ∈ availableStorageSet f h Xset Uset Yset w x₀ := by
  obtain ⟨_, x, u, t₁, htraj, hx0, _⟩ := hne
  have hmem0 := htraj.2.2.2.2.1 0 ⟨le_rfl, htraj.2.1⟩
  rw [hx0] at hmem0
  exact zero_mem_availableStorageSet w hmem0.1 ⟨u 0, hmem0.2.1, hmem0.2.2⟩

/-- Available storage is nonnegative whenever `0 ∈ availableStorageSet` (in particular whenever
`x₀ ∈ Xset` and `∃ u₀ ∈ Uset, h x₀ u₀ ∈ Yset`). -/
theorem availableStorage_nonneg_of_zero_mem {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X}
    (h0 : 0 ∈ availableStorageSet f h Xset Uset Yset w x₀) :
    0 ≤ availableStorage' f h Xset Uset Yset w x₀ := by
  by_cases hbdd : BddAbove (availableStorageSet f h Xset Uset Yset w x₀)
  · exact le_csSup hbdd h0
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

/-- Available storage is nonnegative whenever `x₀ ∈ Xset` and `∃ u₀ ∈ Uset, h x₀ u₀ ∈ Yset`. -/
theorem availableStorage_nonneg {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} (w : U → Y → ℝ) {x₀ : X} (hx₀ : x₀ ∈ Xset)
    (hu₀ : ∃ u₀ ∈ Uset, h x₀ u₀ ∈ Yset) :
    0 ≤ availableStorage' f h Xset Uset Yset w x₀ :=
  availableStorage_nonneg_of_zero_mem (zero_mem_availableStorageSet w hx₀ hu₀)

/-- Every storage function `S` bounds `availableStorageSet ... x₀` above at `x₀ ∈ Xset`. -/
theorem bddAbove_availableStorageSet_of_hasStorageFunction {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasStorageFunction f h Xset Uset Yset w S) {x₀ : X} :
    BddAbove (availableStorageSet f h Xset Uset Yset w x₀) := by
  refine ⟨S x₀, fun r hr ↦ ?_⟩
  obtain ⟨x, u, t₁, htraj, hx0, rfl⟩ := hr
  have ht₁ : t₁ ∈ Icc 0 t₁ := ⟨htraj.2.1, le_rfl⟩
  have hS₁ : 0 ≤ S (x t₁) := hS.1 (x t₁) (htraj.2.2.2.2.1 t₁ ht₁).1
  have hdiss := (hS.2 x u 0 t₁ htraj).2
  rw [hx0] at hdiss
  linarith

/-- Available storage is pointwise bounded above by any storage function `S` on `Xset`. -/
theorem availableStorage_le_storage {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasStorageFunction f h Xset Uset Yset w S) {x₀ : X}
    (hne : (availableStorageSet f h Xset Uset Yset w x₀).Nonempty) :
    availableStorage' f h Xset Uset Yset w x₀ ≤ S x₀ := by
  refine csSup_le hne fun r hr ↦ ?_
  obtain ⟨x, u, t₁, htraj, hx0, rfl⟩ := hr
  have hS₁ : 0 ≤ S (x t₁) := hS.1 (x t₁) (htraj.2.2.2.2.1 t₁ ⟨htraj.2.1, le_rfl⟩).1
  have hdiss := (hS.2 x u 0 t₁ htraj).2
  rw [hx0] at hdiss
  linarith

private lemma availableStorage_dissipation_le {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ}
    (hw : IsSupplyRate f h Xset Uset Yset w) {x : ℝ → X} {u : ℝ → U} {t₀ t₁ : ℝ}
    (htraj : IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁)
    (hne₁ : (availableStorageSet f h Xset Uset Yset w (x t₁)).Nonempty)
    (hbdd₀ : BddAbove (availableStorageSet f h Xset Uset Yset w (x t₀))) :
    availableStorage' f h Xset Uset Yset w (x t₁) -
      availableStorage' f h Xset Uset Yset w (x t₀) ≤
        ∫ t in t₀..t₁, w (u t) (h (x t) (u t)) := by
  have hle : availableStorage' f h Xset Uset Yset w (x t₁) ≤
      availableStorage' f h Xset Uset Yset w (x t₀) +
        ∫ t in t₀..t₁, w (u t) (h (x t) (u t)) := by
    refine csSup_le hne₁ fun r hr ↦ ?_
    obtain ⟨x₂, u₂, T, htraj₂, hx₂0, rfl⟩ := hr
    have hshift₂ : IsControlTrajectoryOn f h Xset Uset Yset
        (fun t ↦ x₂ (t - t₁)) (fun t ↦ u₂ (t - t₁)) t₁ (T + t₁) := by
      simpa only [zero_add] using htraj₂.shift t₁ (by linarith [htraj.1, htraj.2.1])
    have hconcat := htraj.concat hshift₂ (by simp [hx₂0])
    let xCat : ℝ → X := fun t ↦ if t < t₁ then x t else x₂ (t - t₁)
    let uCat : ℝ → U := fun t ↦ if t < t₁ then u t else u₂ (t - t₁)
    have htraj₀ : IsControlTrajectoryOn f h Xset Uset Yset
        (fun t ↦ xCat (t + t₀)) (fun t ↦ uCat (t + t₀)) 0 (T + t₁ - t₀) := by
      simpa only [sub_neg_eq_add, add_neg_cancel, ← sub_eq_add_neg] using
        hconcat.shift (-t₀) (by linarith)
    have hx₀Cat : xCat (0 + t₀) = x t₀ := by
      by_cases hlt : t₀ < t₁
      · simp [xCat, hlt]
      · have hteq : t₀ = t₁ := le_antisymm htraj.2.1 (not_lt.mp hlt)
        simp [xCat, hteq, hx₂0]
    have hsup₀ : -∫ t in (0 : ℝ)..(T + t₁ - t₀),
        w (uCat (t + t₀)) (h (xCat (t + t₀)) (uCat (t + t₀))) ≤
        availableStorage' f h Xset Uset Yset w (x t₀) :=
      le_csSup hbdd₀
        ⟨fun t ↦ xCat (t + t₀), fun t ↦ uCat (t + t₀), T + t₁ - t₀, htraj₀, hx₀Cat, rfl⟩
    have hintCat : IntervalIntegrable (fun t ↦ w (uCat t) (h (xCat t) (uCat t)))
        volume t₀ (T + t₁) := hw _ _ _ _ hconcat
    have hint₁ : IntervalIntegrable (fun t ↦ w (uCat t) (h (xCat t) (uCat t))) volume t₀ t₁ := by
      refine hintCat.mono_set ?_
      rw [uIcc_of_le htraj.2.1, uIcc_of_le (by linarith [htraj.2.1, htraj₂.2.1])]
      exact Icc_subset_Icc_right (by linarith [htraj₂.2.1])
    have hint₂ : IntervalIntegrable (fun t ↦ w (uCat t) (h (xCat t) (uCat t)))
        volume t₁ (T + t₁) := by
      refine hintCat.mono_set ?_
      rw [uIcc_of_le (by linarith [htraj₂.2.1] : t₁ ≤ T + t₁),
        uIcc_of_le (by linarith [htraj.2.1, htraj₂.2.1])]
      exact Icc_subset_Icc_left htraj.2.1
    have hae₁ : ∀ᵐ t ∂volume, t ∈ uIoc t₀ t₁ →
        w (uCat t) (h (xCat t) (uCat t)) = w (u t) (h (x t) (u t)) := by
      rw [uIoc_of_le htraj.2.1, ← ae_restrict_iff' measurableSet_Ioc]
      exact (ae_lt_on_Ioc t₀ t₁).mono fun t ht ↦ by simp [xCat, uCat, ht]
    have hae₂ : ∀ᵐ t ∂volume, t ∈ uIoc t₁ (T + t₁) →
        w (uCat t) (h (xCat t) (uCat t)) =
          w (u₂ (t - t₁)) (h (x₂ (t - t₁)) (u₂ (t - t₁))) := by
      rw [uIoc_of_le (by linarith [htraj₂.2.1]), ← ae_restrict_iff' measurableSet_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        simp [xCat, uCat, not_lt.mpr ht.1.le]
    have heq_int : ∫ t in (0 : ℝ)..(T + t₁ - t₀),
        w (uCat (t + t₀)) (h (xCat (t + t₀)) (uCat (t + t₀))) =
        (∫ t in t₀..t₁, w (u t) (h (x t) (u t))) +
          ∫ t in (0 : ℝ)..T, w (u₂ t) (h (x₂ t) (u₂ t)) := by
      rw [intervalIntegral.integral_comp_add_right (fun t ↦ w (uCat t) (h (xCat t) (uCat t))) t₀,
        zero_add, sub_add_cancel, ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
        intervalIntegral.integral_congr_ae hae₁, intervalIntegral.integral_congr_ae hae₂,
        intervalIntegral.integral_comp_sub_right (fun t ↦ w (u₂ t) (h (x₂ t) (u₂ t))) t₁,
        sub_self, add_sub_cancel_right]
    linarith [hsup₀]
  linarith

/-- Willems's theorem: if `w` is an admissible supply rate and `availableStorageSet ... x` is
nonempty and bounded above for every `x ∈ Xset`, then `availableStorage` is a storage function. -/
theorem hasStorageFunction_availableStorage {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} (hw : IsSupplyRate f h Xset Uset Yset w)
    (hdom : ∀ x ∈ Xset, (availableStorageSet f h Xset Uset Yset w x).Nonempty ∧
      BddAbove (availableStorageSet f h Xset Uset Yset w x)) :
    HasStorageFunction f h Xset Uset Yset w (availableStorage' f h Xset Uset Yset w) := by
  refine ⟨fun x hx ↦ le_csSup (hdom x hx).2
    (zero_mem_availableStorageSet_of_nonempty (hdom x hx).1), fun x u t₀ t₁ htraj ↦ ?_⟩
  have hx₀_mem : x t₀ ∈ Xset := (htraj.2.2.2.2.1 t₀ ⟨le_rfl, htraj.2.1⟩).1
  have hx₁_mem : x t₁ ∈ Xset := (htraj.2.2.2.2.1 t₁ ⟨htraj.2.1, le_rfl⟩).1
  exact ⟨hw x u t₀ t₁ htraj,
    availableStorage_dissipation_le hw htraj (hdom (x t₁) hx₁_mem).1 (hdom (x t₀) hx₀_mem).2⟩

/-- Unconditionally, if `(f, h)` is dissipative with respect to `w`, then `availableStorage` is
itself a storage function. -/
theorem hasStorageFunction_availableStorage_of_isDissipative {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ}
    (hd : IsDissipative f h Xset Uset Yset w) :
    HasStorageFunction f h Xset Uset Yset w (availableStorage' f h Xset Uset Yset w) := by
  obtain ⟨S₀, hS₀⟩ := hd
  refine ⟨fun x _ ↦ ?_, fun x u t₀ t₁ htraj ↦ ?_⟩
  · by_cases hne : (availableStorageSet f h Xset Uset Yset w x).Nonempty
    · exact availableStorage_nonneg_of_zero_mem (zero_mem_availableStorageSet_of_nonempty hne)
    · simp [availableStorage_def', Set.not_nonempty_iff_eq_empty.mp hne]
  · have hm₁ := htraj.2.2.2.2.1 t₁ ⟨htraj.2.1, le_rfl⟩
    exact ⟨hS₀.isSupplyRate x u t₀ t₁ htraj, availableStorage_dissipation_le hS₀.isSupplyRate htraj
      ⟨0, zero_mem_availableStorageSet w hm₁.1 ⟨u t₁, hm₁.2.1, hm₁.2.2⟩⟩
      (bddAbove_availableStorageSet_of_hasStorageFunction hS₀)⟩

/-- Characterization of normalized storage (`S 0 = 0`): a storage function vanishing at `0` exists
iff the system is dissipative and every zero-initial-state trajectory has nonnegative integrated
supply. -/
theorem exists_storage_zero_iff_isDissipative {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} :
    (∃ S, S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset w S) ↔
      IsDissipative f h Xset Uset Yset w ∧
        ∀ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ → x 0 = 0 →
          0 ≤ ∫ t in (0 : ℝ)..t₁, w (u t) (h (x t) (u t)) := by
  constructor
  · rintro ⟨S, hS0, hS⟩
    refine ⟨hS.isDissipative, fun x u t₁ htraj hx0 ↦ ?_⟩
    have hS₁ : 0 ≤ S (x t₁) := hS.1 (x t₁) (htraj.2.2.2.2.1 t₁ ⟨htraj.2.1, le_rfl⟩).1
    have hdiss := (hS.2 x u 0 t₁ htraj).2
    rw [hx0, hS0, sub_zero] at hdiss
    exact hS₁.trans hdiss
  · rintro ⟨hd, hzero⟩
    refine ⟨availableStorage' f h Xset Uset Yset w, ?_,
      hasStorageFunction_availableStorage_of_isDissipative hd⟩
    by_cases hne : (availableStorageSet f h Xset Uset Yset w 0).Nonempty
    · refine le_antisymm ?_
        (availableStorage_nonneg_of_zero_mem (zero_mem_availableStorageSet_of_nonempty hne))
      refine csSup_le hne fun r hr ↦ ?_
      obtain ⟨x, u, t₁, htraj, hx0, rfl⟩ := hr
      exact neg_nonpos.mpr (hzero x u t₁ htraj hx0)
    · simp [availableStorage_def', Set.not_nonempty_iff_eq_empty.mp hne]

end Dissipativity

/-! ### 4. System indices and differential sufficient conditions -/

section SystemIndices

section L2Gain

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]

/-- `S` certifies `L₂`-gain `γ` for `(f, h)` on `(Xset, Uset, Yset)` when `0 ≤ γ`, `S 0 = 0`, and
`S` is a storage function for `l2GainSupplyRate γ`. -/
def HasL2GainStorage (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U) (Yset : Set Y)
    (γ : ℝ) (S : X → ℝ) : Prop :=
  0 ≤ γ ∧ S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (l2GainSupplyRate γ) S

theorem hasL2GainStorage_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (γ : ℝ) (S : X → ℝ) :
    HasL2GainStorage f h Xset Uset Yset γ S =
      (0 ≤ γ ∧ S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (l2GainSupplyRate γ) S) := by
  rfl

@[grind =]
theorem hasL2GainStorage_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} {S : X → ℝ} :
    HasL2GainStorage f h Xset Uset Yset γ S ↔
      0 ≤ γ ∧ S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (l2GainSupplyRate γ) S := by
  rfl

/-- `(f, h)` has `L₂`-gain `γ` on `(Xset, Uset, Yset)` when it admits an `L₂`-gain storage function
for `γ`. -/
def HasL2Gain (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U) (Yset : Set Y)
    (γ : ℝ) : Prop :=
  ∃ S, HasL2GainStorage f h Xset Uset Yset γ S

theorem hasL2Gain_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U) (Yset : Set Y)
    (γ : ℝ) :
    HasL2Gain f h Xset Uset Yset γ = ∃ S, HasL2GainStorage f h Xset Uset Yset γ S := by
  rfl

@[grind =]
theorem hasL2Gain_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} :
    HasL2Gain f h Xset Uset Yset γ ↔ ∃ S, HasL2GainStorage f h Xset Uset Yset γ S := by
  rfl

/-- Promote an explicit `HasL2GainStorage` certificate to `HasL2Gain`. -/
theorem HasL2GainStorage.hasL2Gain {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} {S : X → ℝ} (hS : HasL2GainStorage f h Xset Uset Yset γ S) :
    HasL2Gain f h Xset Uset Yset γ :=
  ⟨S, hS⟩

/-- Every system with `L₂`-gain `γ` is dissipative for `l2GainSupplyRate γ`. -/
theorem HasL2Gain.isDissipative {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} (hg : HasL2Gain f h Xset Uset Yset γ) :
    IsDissipative f h Xset Uset Yset (l2GainSupplyRate γ) :=
  let ⟨S, hS⟩ := hg; ⟨S, hS.2.2⟩

/-- Equivalence between `HasL2Gain` and dissipativity for `l2GainSupplyRate γ` together with
nonnegativity of `γ` and zero-initial-state supply nonnegativity. -/
theorem hasL2Gain_iff_isDissipative {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} :
    HasL2Gain f h Xset Uset Yset γ ↔
      0 ≤ γ ∧ IsDissipative f h Xset Uset Yset (l2GainSupplyRate γ) ∧
        ∀ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ → x 0 = 0 →
          0 ≤ ∫ t in (0 : ℝ)..t₁, l2GainSupplyRate γ (u t) (h (x t) (u t)) := by
  constructor
  · rintro ⟨S, hγ, hS0, hS⟩
    exact ⟨hγ, (exists_storage_zero_iff_isDissipative.mp ⟨S, hS0, hS⟩)⟩
  · rintro ⟨hγ, hd, hzero⟩
    obtain ⟨S, hS0, hS⟩ := exists_storage_zero_iff_isDissipative.mpr ⟨hd, hzero⟩
    exact ⟨S, hγ, hS0, hS⟩

/-- Monotonicity of `HasL2GainStorage` in `γ` (`γ₁ ≤ γ₂`). -/
theorem HasL2GainStorage.mono {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ₁ γ₂ : ℝ} {S : X → ℝ} (hS : HasL2GainStorage f h Xset Uset Yset γ₁ S)
    (hγ : γ₁ ≤ γ₂) :
    HasL2GainStorage f h Xset Uset Yset γ₂ S := by
  refine ⟨hS.1.trans hγ, hS.2.1, hS.2.2.1, fun x u t₀ t₁ htraj ↦ ?_⟩
  refine ⟨htraj.intervalIntegrable_l2GainSupplyRate γ₂, le_trans (hS.2.2.2 x u t₀ t₁ htraj).2 ?_⟩
  exact intervalIntegral.integral_mono_on htraj.2.1 (hS.2.2.2 x u t₀ t₁ htraj).1
    (htraj.intervalIntegrable_l2GainSupplyRate γ₂) fun t _ ↦
      l2GainSupplyRate_mono hS.1 hγ (u t) (h (x t) (u t))

/-- Monotonicity of `HasL2Gain` in `γ` (`γ₁ ≤ γ₂`). -/
theorem HasL2Gain.mono {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ₁ γ₂ : ℝ} (hg : HasL2Gain f h Xset Uset Yset γ₁) (hγ : γ₁ ≤ γ₂) :
    HasL2Gain f h Xset Uset Yset γ₂ :=
  let ⟨S, hS⟩ := hg; ⟨S, hS.mono hγ⟩

end L2Gain

section PassivityIndices

variable {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `S` certifies passivity for `(f, h)` on `(Xset, Uset, Yset)` when `S 0 = 0` and `S` is a
storage function for `passivitySupplyRate`. -/
def IsPassiveStorage (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (S : X → ℝ) : Prop :=
  S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset passivitySupplyRate' S

theorem isPassiveStorage_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (S : X → ℝ) :
    IsPassiveStorage f h Xset Uset Yset S =
      (S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset passivitySupplyRate' S) := by
  rfl

@[simp, grind =]
theorem isPassiveStorage_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {S : X → ℝ} :
    IsPassiveStorage f h Xset Uset Yset S ↔
      S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset passivitySupplyRate' S := by
  rfl

/-- `(f, h)` is passive on `(Xset, Uset, Yset)` when it admits a passivity storage function. -/
def IsPassive (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) : Prop :=
  ∃ S, IsPassiveStorage f h Xset Uset Yset S

theorem isPassive_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) :
    IsPassive f h Xset Uset Yset = ∃ S, IsPassiveStorage f h Xset Uset Yset S := by
  rfl

@[grind =]
theorem isPassive_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U} :
    IsPassive f h Xset Uset Yset ↔ ∃ S, IsPassiveStorage f h Xset Uset Yset S := by
  rfl

/-- Promote an explicit `IsPassiveStorage` certificate to `IsPassive`. -/
theorem IsPassiveStorage.isPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {S : X → ℝ} (hS : IsPassiveStorage f h Xset Uset Yset S) :
    IsPassive f h Xset Uset Yset :=
  ⟨S, hS⟩

/-- Every passive system is dissipative for `passivitySupplyRate`. -/
theorem IsPassive.isDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} (hp : IsPassive f h Xset Uset Yset) :
    IsDissipative f h Xset Uset Yset passivitySupplyRate' :=
  let ⟨S, hS⟩ := hp; ⟨S, hS.2⟩

/-- Equivalence between `IsPassive` and dissipativity for `passivitySupplyRate` together with
zero-initial-state supply nonnegativity. -/
theorem isPassive_iff_isDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsPassive f h Xset Uset Yset ↔
      IsDissipative f h Xset Uset Yset passivitySupplyRate' ∧
        ∀ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ → x 0 = 0 →
          0 ≤ ∫ t in (0 : ℝ)..t₁, passivitySupplyRate' (u t) (h (x t) (u t)) :=
  exists_storage_zero_iff_isDissipative

/-- `S` certifies input-feedforward passivity (IFP) with index `ν` when `S 0 = 0` and `S` is a
storage function for `ifpSupplyRate ν`. -/
def HasIFPStorage (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) (ν : ℝ)
    (S : X → ℝ) : Prop :=
  S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (ifpSupplyRate ν) S

theorem hasIFPStorage_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ν : ℝ) (S : X → ℝ) :
    HasIFPStorage f h Xset Uset Yset ν S =
      (S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (ifpSupplyRate ν) S) := by
  rfl

@[simp, grind =]
theorem hasIFPStorage_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν : ℝ} {S : X → ℝ} :
    HasIFPStorage f h Xset Uset Yset ν S ↔
      S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (ifpSupplyRate ν) S := by
  rfl

/-- `(f, h)` has input-feedforward passivity index `ν` on `(Xset, Uset, Yset)`. -/
def HasIFP (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) (ν : ℝ) : Prop :=
  ∃ S, HasIFPStorage f h Xset Uset Yset ν S

theorem hasIFP_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) (ν : ℝ) :
    HasIFP f h Xset Uset Yset ν = ∃ S, HasIFPStorage f h Xset Uset Yset ν S := by
  rfl

@[grind =]
theorem hasIFP_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U} {ν : ℝ} :
    HasIFP f h Xset Uset Yset ν ↔ ∃ S, HasIFPStorage f h Xset Uset Yset ν S := by
  rfl

/-- Promote an explicit `HasIFPStorage` certificate to `HasIFP`. -/
theorem HasIFPStorage.hasIFP {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν : ℝ} {S : X → ℝ} (hS : HasIFPStorage f h Xset Uset Yset ν S) :
    HasIFP f h Xset Uset Yset ν :=
  ⟨S, hS⟩

/-- Every system with IFP index `ν` is dissipative for `ifpSupplyRate ν`. -/
theorem HasIFP.isDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν : ℝ} (hifp : HasIFP f h Xset Uset Yset ν) :
    IsDissipative f h Xset Uset Yset (ifpSupplyRate ν) :=
  let ⟨S, hS⟩ := hifp; ⟨S, hS.2⟩

/-- Equivalence between `HasIFP` and dissipativity for `ifpSupplyRate ν` together with
zero-initial-state supply nonnegativity. -/
theorem hasIFP_iff_isDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} :
    HasIFP f h Xset Uset Yset ν ↔
      IsDissipative f h Xset Uset Yset (ifpSupplyRate ν) ∧
        ∀ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ → x 0 = 0 →
          0 ≤ ∫ t in (0 : ℝ)..t₁, ifpSupplyRate ν (u t) (h (x t) (u t)) :=
  exists_storage_zero_iff_isDissipative

/-- Monotonicity of `HasIFPStorage` in `ν` (`ν₁ ≤ ν₂`). -/
theorem HasIFPStorage.mono {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν₁ ν₂ : ℝ} {S : X → ℝ} (hS : HasIFPStorage f h Xset Uset Yset ν₂ S) (hν : ν₁ ≤ ν₂) :
    HasIFPStorage f h Xset Uset Yset ν₁ S := by
  refine ⟨hS.1, hS.2.1, fun x u t₀ t₁ htraj ↦ ?_⟩
  refine ⟨htraj.intervalIntegrable_ifpSupplyRate ν₁, le_trans (hS.2.2 x u t₀ t₁ htraj).2 ?_⟩
  exact intervalIntegral.integral_mono_on htraj.2.1 (hS.2.2 x u t₀ t₁ htraj).1
    (htraj.intervalIntegrable_ifpSupplyRate ν₁) fun t _ ↦
      ifpSupplyRate_mono hν (u t) (h (x t) (u t))

/-- Monotonicity of `HasIFP` in `ν` (`ν₁ ≤ ν₂`). -/
theorem HasIFP.mono {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν₁ ν₂ : ℝ} (hifp : HasIFP f h Xset Uset Yset ν₂) (hν : ν₁ ≤ ν₂) :
    HasIFP f h Xset Uset Yset ν₁ :=
  let ⟨S, hS⟩ := hifp; ⟨S, hS.mono hν⟩

/-- IFP storage with index `0` is equivalent to passivity storage. -/
theorem hasIFPStorage_zero_iff_isPassiveStorage {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {S : X → ℝ} :
    HasIFPStorage f h Xset Uset Yset 0 S ↔ IsPassiveStorage f h Xset Uset Yset S := by
  simp [HasIFPStorage, IsPassiveStorage, ifpSupplyRate_zero]

theorem hasIFP_zero_iff_isPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    HasIFP f h Xset Uset Yset 0 ↔ IsPassive f h Xset Uset Yset := by
  simp [HasIFP, IsPassive, ifpSupplyRate_zero]

/-- `(f, h)` is input strictly passive on `(Xset, Uset, Yset)` when it admits a strictly positive
IFP index `ν > 0`. -/
def IsInputStrictlyPassive (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) :
    Prop :=
  ∃ ν, 0 < ν ∧ HasIFP f h Xset Uset Yset ν

theorem isInputStrictlyPassive_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) :
    IsInputStrictlyPassive f h Xset Uset Yset = ∃ ν, 0 < ν ∧ HasIFP f h Xset Uset Yset ν := by
  rfl

@[grind =]
theorem isInputStrictlyPassive_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsInputStrictlyPassive f h Xset Uset Yset ↔ ∃ ν, 0 < ν ∧ HasIFP f h Xset Uset Yset ν := by
  rfl

/-- Any positive IFP index witnesses `IsInputStrictlyPassive`. -/
theorem HasIFP.isInputStrictlyPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} (hifp : HasIFP f h Xset Uset Yset ν) (hν : 0 < ν) :
    IsInputStrictlyPassive f h Xset Uset Yset :=
  ⟨ν, hν, hifp⟩

/-- Every input strictly passive system is passive. -/
theorem IsInputStrictlyPassive.isPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} (hisp : IsInputStrictlyPassive f h Xset Uset Yset) :
    IsPassive f h Xset Uset Yset :=
  let ⟨_, hν, hifp⟩ := hisp; hasIFP_zero_iff_isPassive.mp (hifp.mono hν.le)

/-- `S` certifies output-feedback passivity (OFP) with index `ρ` when `S 0 = 0` and `S` is a
storage function for `ofpSupplyRate ρ`. -/
def HasOFPStorage (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) (ρ : ℝ)
    (S : X → ℝ) : Prop :=
  S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (ofpSupplyRate ρ) S

theorem hasOFPStorage_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ρ : ℝ) (S : X → ℝ) :
    HasOFPStorage f h Xset Uset Yset ρ S =
      (S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (ofpSupplyRate ρ) S) := by
  rfl

@[simp, grind =]
theorem hasOFPStorage_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ : ℝ} {S : X → ℝ} :
    HasOFPStorage f h Xset Uset Yset ρ S ↔
      S 0 = 0 ∧ HasStorageFunction f h Xset Uset Yset (ofpSupplyRate ρ) S := by
  rfl

/-- `(f, h)` has output-feedback passivity index `ρ` on `(Xset, Uset, Yset)`. -/
def HasOFP (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) (ρ : ℝ) : Prop :=
  ∃ S, HasOFPStorage f h Xset Uset Yset ρ S

theorem hasOFP_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) (ρ : ℝ) :
    HasOFP f h Xset Uset Yset ρ = ∃ S, HasOFPStorage f h Xset Uset Yset ρ S := by
  rfl

@[grind =]
theorem hasOFP_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U} {ρ : ℝ} :
    HasOFP f h Xset Uset Yset ρ ↔ ∃ S, HasOFPStorage f h Xset Uset Yset ρ S := by
  rfl

/-- Promote an explicit `HasOFPStorage` certificate to `HasOFP`. -/
theorem HasOFPStorage.hasOFP {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ : ℝ} {S : X → ℝ} (hS : HasOFPStorage f h Xset Uset Yset ρ S) :
    HasOFP f h Xset Uset Yset ρ :=
  ⟨S, hS⟩

/-- Every system with OFP index `ρ` is dissipative for `ofpSupplyRate ρ`. -/
theorem HasOFP.isDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ : ℝ} (hofp : HasOFP f h Xset Uset Yset ρ) :
    IsDissipative f h Xset Uset Yset (ofpSupplyRate ρ) :=
  let ⟨S, hS⟩ := hofp; ⟨S, hS.2⟩

/-- Equivalence between `HasOFP` and dissipativity for `ofpSupplyRate ρ` together with
zero-initial-state supply nonnegativity. -/
theorem hasOFP_iff_isDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} :
    HasOFP f h Xset Uset Yset ρ ↔
      IsDissipative f h Xset Uset Yset (ofpSupplyRate ρ) ∧
        ∀ x u t₁, IsControlTrajectoryOn f h Xset Uset Yset x u 0 t₁ → x 0 = 0 →
          0 ≤ ∫ t in (0 : ℝ)..t₁, ofpSupplyRate ρ (u t) (h (x t) (u t)) :=
  exists_storage_zero_iff_isDissipative

/-- Monotonicity of `HasOFPStorage` in `ρ` (`ρ₁ ≤ ρ₂`). -/
theorem HasOFPStorage.mono {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ₁ ρ₂ : ℝ} {S : X → ℝ} (hS : HasOFPStorage f h Xset Uset Yset ρ₂ S) (hρ : ρ₁ ≤ ρ₂) :
    HasOFPStorage f h Xset Uset Yset ρ₁ S := by
  refine ⟨hS.1, hS.2.1, fun x u t₀ t₁ htraj ↦ ?_⟩
  refine ⟨htraj.intervalIntegrable_ofpSupplyRate ρ₁, le_trans (hS.2.2 x u t₀ t₁ htraj).2 ?_⟩
  exact intervalIntegral.integral_mono_on htraj.2.1 (hS.2.2 x u t₀ t₁ htraj).1
    (htraj.intervalIntegrable_ofpSupplyRate ρ₁) fun t _ ↦
      ofpSupplyRate_mono hρ (u t) (h (x t) (u t))

/-- Monotonicity of `HasOFP` in `ρ` (`ρ₁ ≤ ρ₂`). -/
theorem HasOFP.mono {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ₁ ρ₂ : ℝ} (hofp : HasOFP f h Xset Uset Yset ρ₂) (hρ : ρ₁ ≤ ρ₂) :
    HasOFP f h Xset Uset Yset ρ₁ :=
  let ⟨S, hS⟩ := hofp; ⟨S, hS.mono hρ⟩

/-- OFP storage with index `0` is equivalent to passivity storage. -/
theorem hasOFPStorage_zero_iff_isPassiveStorage {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {S : X → ℝ} :
    HasOFPStorage f h Xset Uset Yset 0 S ↔ IsPassiveStorage f h Xset Uset Yset S := by
  simp [HasOFPStorage, IsPassiveStorage, ofpSupplyRate_zero]

/-- `HasOFP` with index `0` is equivalent to `IsPassive`. -/
theorem hasOFP_zero_iff_isPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    HasOFP f h Xset Uset Yset 0 ↔ IsPassive f h Xset Uset Yset := by
  simp [HasOFP, IsPassive, ofpSupplyRate_zero]

/-- `(f, h)` is output strictly passive on `(Xset, Uset, Yset)` when it admits a strictly positive
OFP index `ρ > 0`. -/
def IsOutputStrictlyPassive (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) :
    Prop :=
  ∃ ρ, 0 < ρ ∧ HasOFP f h Xset Uset Yset ρ

theorem isOutputStrictlyPassive_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) :
    IsOutputStrictlyPassive f h Xset Uset Yset = ∃ ρ, 0 < ρ ∧ HasOFP f h Xset Uset Yset ρ := by
  rfl

@[grind =]
theorem isOutputStrictlyPassive_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsOutputStrictlyPassive f h Xset Uset Yset ↔ ∃ ρ, 0 < ρ ∧ HasOFP f h Xset Uset Yset ρ := by
  rfl

/-- Any positive OFP index witnesses `IsOutputStrictlyPassive`. -/
theorem HasOFP.isOutputStrictlyPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} (hofp : HasOFP f h Xset Uset Yset ρ) (hρ : 0 < ρ) :
    IsOutputStrictlyPassive f h Xset Uset Yset :=
  ⟨ρ, hρ, hofp⟩

/-- Every output strictly passive system is passive. -/
theorem IsOutputStrictlyPassive.isPassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} (hosp : IsOutputStrictlyPassive f h Xset Uset Yset) :
    IsPassive f h Xset Uset Yset :=
  let ⟨_, hρ, hofp⟩ := hosp; hasOFP_zero_iff_isPassive.mp (hofp.mono hρ.le)

/-- Output-feedback passivity with index `ρ > 0` and storage `S` implies `L₂`-gain `1 / ρ` with
rescaled storage `(2 / ρ) • S`. -/
theorem HasL2GainStorage.of_hasOFPStorage {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} {S : X → ℝ} (hρ : 0 < ρ)
    (hS : HasOFPStorage f h Xset Uset Yset ρ S) :
    HasL2GainStorage f h Xset Uset Yset (1 / ρ) ((2 / ρ) • S) := by
  have hc : 0 ≤ 2 / ρ := by positivity
  refine ⟨by positivity, by simp [hS.1], fun x hx ↦ mul_nonneg hc (hS.2.1 x hx),
    fun x u t₀ t₁ htraj ↦ ?_⟩
  refine ⟨htraj.intervalIntegrable_l2GainSupplyRate (1 / ρ), ?_⟩
  have hofp := hS.2.2 x u t₀ t₁ htraj
  have hscaled : ((2 / ρ) • S) (x t₁) - ((2 / ρ) • S) (x t₀) ≤
      ∫ t in t₀..t₁, (2 / ρ) * ofpSupplyRate ρ (u t) (h (x t) (u t)) := by
    simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left hofp.2 hc]
  refine hscaled.trans (intervalIntegral.integral_mono_on htraj.2.1 (hofp.1.const_mul (2 / ρ))
    (htraj.intervalIntegrable_l2GainSupplyRate (1 / ρ)) fun t _ ↦ ?_)
  exact mul_ofpSupplyRate_le_l2GainSupplyRate hρ (u t) (h (x t) (u t))

/-- Output-feedback passivity with index `ρ > 0` implies `L₂`-gain `1 / ρ`. -/
theorem HasL2Gain.of_hasOFP {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ : ℝ} (hρ : 0 < ρ) (hofp : HasOFP f h Xset Uset Yset ρ) :
    HasL2Gain f h Xset Uset Yset (1 / ρ) :=
  let ⟨S, hS⟩ := hofp; ⟨(2 / ρ) • S, HasL2GainStorage.of_hasOFPStorage hρ hS⟩

/-- Every output strictly passive system has finite `L₂`-gain `γ > 0`. -/
theorem IsOutputStrictlyPassive.exists_hasL2Gain {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} (hosp : IsOutputStrictlyPassive f h Xset Uset Yset) :
    ∃ γ > 0, HasL2Gain f h Xset Uset Yset γ :=
  let ⟨ρ, hρ, hofp⟩ := hosp; ⟨1 / ρ, one_div_pos.mpr hρ, HasL2Gain.of_hasOFP hρ hofp⟩

end PassivityIndices

section DifferentialCriteria

variable {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]

/-- Trajectory-level differential sufficient condition for `HasStorageFunction` via right
derivatives along admissible trajectories and FTC-2 (`sub_le_integral_of_hasDeriv_right_of_le`). -/
theorem hasStorageFunction_of_hasDerivWithinAt_le {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x) (hw : IsSupplyRate f h Xset Uset Yset w)
    (hcont : ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
      ContinuousOn (S ∘ x) (Icc t₀ t₁))
    (hderiv : ∀ x u t₀ t₁, IsControlTrajectoryOn f h Xset Uset Yset x u t₀ t₁ →
      ∀ t ∈ Ico t₀ t₁, ∃ d : ℝ,
        HasDerivWithinAt (S ∘ x) d (Ici t) t ∧ d ≤ w (u t) (h (x t) (u t))) :
    HasStorageFunction f h Xset Uset Yset w S := by
  refine ⟨hSnneg, fun x u t₀ t₁ htraj ↦ ⟨hw x u t₀ t₁ htraj, ?_⟩⟩
  have hint : IntegrableOn (fun t ↦ w (u t) (h (x t) (u t))) (Icc t₀ t₁) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htraj.2.1 eNorm_ne_top).mp
      (hw x u t₀ t₁ htraj)
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le htraj.2.1
    (hcont x u t₀ t₁ htraj) (g' := fun t ↦ derivWithin (S ∘ x) (Ici t) t) (fun t ht ↦ ?_)
    hint (fun t ht ↦ ?_)
  · obtain ⟨d, hd, _⟩ := hderiv x u t₀ t₁ htraj t (mem_Ico_of_Ioo ht)
    rw [hd.derivWithin (uniqueDiffWithinAt_Ici t)]
    exact hd.mono Ioi_subset_Ici_self
  · obtain ⟨d, hd, hle⟩ := hderiv x u t₀ t₁ htraj t (mem_Ico_of_Ioo ht)
    rwa [hd.derivWithin (uniqueDiffWithinAt_Ici t)]

/-- Pointwise Fréchet-derivative sufficient condition for `HasStorageFunction` on an arbitrary
state domain `Xset`. -/
theorem hasStorageFunction_of_hasFDerivWithinAt {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    {S' : X → X →L[ℝ] ℝ} (hSnneg : ∀ x ∈ Xset, 0 ≤ S x) (hw : IsSupplyRate f h Xset Uset Yset w)
    (hSfderiv : ∀ x ∈ Xset, HasFDerivWithinAt S (S' x) Xset x)
    (hle : ∀ x ∈ Xset, ∀ u ∈ Uset, h x u ∈ Yset → S' x (f x u) ≤ w u (h x u)) :
    HasStorageFunction f h Xset Uset Yset w S := by
  refine hasStorageFunction_of_hasDerivWithinAt_le hSnneg hw (fun x u t₀ t₁ htraj ↦ ?_)
    (fun x u t₀ t₁ htraj t ht ↦ ?_)
  · exact ContinuousOn.comp (fun z hz ↦ (hSfderiv z hz).continuousWithinAt) htraj.2.2.1
      fun t ht ↦ (htraj.2.2.2.2.1 t ht).1
  · have hmem := htraj.2.2.2.2.1 t (mem_Icc_of_Ico ht)
    have hcomp : HasDerivWithinAt (S ∘ x) (S' (x t) (f (x t) (u t))) (Ico t t₁) t :=
      (hSfderiv (x t) hmem.1).comp_hasDerivWithinAt t
        ((htraj.2.2.2.1 t ht).mono Ico_subset_Ici_self)
        fun s hs ↦ (htraj.2.2.2.2.1 s ⟨ht.1.trans hs.1, hs.2.le⟩).1
    exact ⟨S' (x t) (f (x t) (u t)), hcomp.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE ht.2),
      hle (x t) hmem.1 (u t) hmem.2.1 hmem.2.2⟩

/-- Pointwise differential sufficient condition for `HasL2GainStorage`. -/
theorem hasL2GainStorage_of_deriv {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} {S : X → ℝ} {S' : X → X →L[ℝ] ℝ} (hγ : 0 ≤ γ) (hS0 : S 0 = 0)
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x) (hSfderiv : ∀ x ∈ Xset, HasFDerivWithinAt S (S' x) Xset x)
    (hle : ∀ x ∈ Xset, ∀ u ∈ Uset, h x u ∈ Yset →
      S' x (f x u) ≤ γ ^ 2 * ‖u‖ ^ 2 - ‖h x u‖ ^ 2) :
    HasL2GainStorage f h Xset Uset Yset γ S :=
  ⟨hγ, hS0, hasStorageFunction_of_hasFDerivWithinAt hSnneg
    (isSupplyRate_l2GainSupplyRate f h Xset Uset Yset γ) hSfderiv hle⟩

section InnerDifferentialCriteria

variable {U' : Type*} [SeminormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- Pointwise differential sufficient condition for `IsPassiveStorage`. -/
theorem isPassiveStorage_of_deriv {f : X → U' → X} {h : X → U' → U'} {Xset : Set X}
    {Uset Yset : Set U'} {S : X → ℝ} {S' : X → X →L[ℝ] ℝ} (hS0 : S 0 = 0)
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x) (hSfderiv : ∀ x ∈ Xset, HasFDerivWithinAt S (S' x) Xset x)
    (hle : ∀ x ∈ Xset, ∀ u ∈ Uset, h x u ∈ Yset → S' x (f x u) ≤ inner ℝ u (h x u)) :
    IsPassiveStorage f h Xset Uset Yset S :=
  ⟨hS0, hasStorageFunction_of_hasFDerivWithinAt hSnneg
    (isSupplyRate_passivitySupplyRate f h Xset Uset Yset) hSfderiv hle⟩

/-- Pointwise differential sufficient condition for `HasIFPStorage`. -/
theorem hasIFPStorage_of_deriv {f : X → U' → X} {h : X → U' → U'} {Xset : Set X}
    {Uset Yset : Set U'} {ν : ℝ} {S : X → ℝ} {S' : X → X →L[ℝ] ℝ} (hS0 : S 0 = 0)
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x) (hSfderiv : ∀ x ∈ Xset, HasFDerivWithinAt S (S' x) Xset x)
    (hle : ∀ x ∈ Xset, ∀ u ∈ Uset, h x u ∈ Yset →
      S' x (f x u) ≤ inner ℝ u (h x u) - ν * ‖u‖ ^ 2) :
    HasIFPStorage f h Xset Uset Yset ν S :=
  ⟨hS0, hasStorageFunction_of_hasFDerivWithinAt hSnneg
    (isSupplyRate_ifpSupplyRate f h Xset Uset Yset ν) hSfderiv hle⟩

/-- Pointwise differential sufficient condition for `HasOFPStorage`. -/
theorem hasOFPStorage_of_deriv {f : X → U' → X} {h : X → U' → U'} {Xset : Set X}
    {Uset Yset : Set U'} {ρ : ℝ} {S : X → ℝ} {S' : X → X →L[ℝ] ℝ} (hS0 : S 0 = 0)
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x) (hSfderiv : ∀ x ∈ Xset, HasFDerivWithinAt S (S' x) Xset x)
    (hle : ∀ x ∈ Xset, ∀ u ∈ Uset, h x u ∈ Yset →
      S' x (f x u) ≤ inner ℝ u (h x u) - ρ * ‖h x u‖ ^ 2) :
    HasOFPStorage f h Xset Uset Yset ρ S :=
  ⟨hS0, hasStorageFunction_of_hasFDerivWithinAt hSnneg
    (isSupplyRate_ofpSupplyRate f h Xset Uset Yset ρ) hSfderiv hle⟩

end InnerDifferentialCriteria
end DifferentialCriteria
end SystemIndices

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 1)` witnesses and sharpness bounds -/

section Witnesses

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  have hsq : ‖unitVec1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; simp [unitVec1]
  nlinarith [norm_nonneg unitVec1]

private lemma norm_sq_unitVec1 : ‖unitVec1‖ ^ 2 = 1 := by simp [norm_unitVec1]

private lemma stepTraj_isControlTrajectoryOn (T : ℝ) (hT : 0 ≤ T) :
    IsControlTrajectoryOn (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ
      (fun t : ℝ ↦ (1 - Real.exp (-t)) • unitVec1) (fun _ ↦ unitVec1) 0 T := by
  refine ⟨le_rfl, hT, ?_, fun t _ ↦ ?_, fun _ _ ↦ ⟨mem_univ _, mem_univ _, mem_univ _⟩,
    aestronglyMeasurable_const, ?_, intervalIntegrable_const, ?_⟩
  · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).continuousOn
  · have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_sub 1
    have hsm : HasDerivAt (fun r : ℝ ↦ (1 - Real.exp (-r)) • unitVec1)
        (Real.exp (-t) • unitVec1) t := hd.smul_const unitVec1
    have heq : Real.exp (-t) • unitVec1 = -((1 - Real.exp (-t)) • unitVec1) + unitVec1 := by
      calc Real.exp (-t) • unitVec1 = (-(1 - Real.exp (-t)) + 1) • unitVec1 := by
            congr 1; ring
        _ = -((1 - Real.exp (-t)) • unitVec1) + unitVec1 := by
            rw [add_smul, neg_smul, one_smul]
    rw [heq] at hsm
    exact hsm.hasDerivWithinAt
  · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).aestronglyMeasurable
  · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
      continuous_const).norm.pow 2 |>.intervalIntegrable 0 T

/-- Positive `L₂`-gain witness on `EuclideanSpace ℝ (Fin 1)`: the first-order lag system
`f x u = -x + u`, `h x u = x` has `L₂`-gain `1` with quadratic storage `S x = ‖x‖ ^ 2`. -/
private theorem hasL2GainStorage_firstOrderLag_witness :
    HasL2GainStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ 1 (fun x ↦ ‖x‖ ^ 2) := by
  refine hasL2GainStorage_of_deriv zero_le_one (by simp) (fun x _ ↦ sq_nonneg ‖x‖)
    (fun x _ ↦ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.hasFDerivWithinAt)
    fun x _ u _ _ ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hsq : 0 ≤ ‖x - u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hid : (2 : ℝ) * inner ℝ x (-x + u) = -2 * ‖x‖ ^ 2 + 2 * inner ℝ x u := by
    rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]; ring
  rw [hid]; linarith

/-- Positive OFP witness on `EuclideanSpace ℝ (Fin 1)`: the first-order lag system
`f x u = -x + u`, `h x u = x` has OFP index `1` with storage `S x = ‖x‖ ^ 2 / 2`. -/
private theorem hasOFPStorage_firstOrderLag_witness :
    HasOFPStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ 1 (fun x ↦ ‖x‖ ^ 2 / 2) := by
  refine hasOFPStorage_of_deriv (S' := innerSL ℝ) (by simp) (fun x _ ↦ by positivity)
    (fun x _ ↦ ?_) fun x _ u _ _ ↦ ?_
  · convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2⁻¹ : ℝ)).hasFDerivWithinAt
      using 1
    · ext x; ring
    · ext v; simp [nsmul_eq_mul]
  · simp only [innerSL_apply_apply, one_mul]
    rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm x u]
    linarith

/-- Positive passivity witness on `EuclideanSpace ℝ (Fin 1)`: the first-order lag system
`f x u = -x + u`, `h x u = x` is passive with storage `S x = ‖x‖ ^ 2 / 2`. -/
private theorem isPassiveStorage_firstOrderLag_witness :
    IsPassiveStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ (fun x ↦ ‖x‖ ^ 2 / 2) :=
  hasOFPStorage_zero_iff_isPassiveStorage.mp (hasOFPStorage_firstOrderLag_witness.mono zero_le_one)

private lemma exp_neg_le_quarter {t : ℝ} (ht : 2 ≤ t) : Real.exp (-t) ≤ 1 / 4 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ = Real.exp 2 := by norm_num
  have hmono : Real.exp 2 ≤ Real.exp t := Real.exp_le_exp.mpr ht
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

/-- Negative sharpness witness: the first-order lag system `f x u = -x + u`, `h x u = x` on
`EuclideanSpace ℝ (Fin 1)` does not have `L₂`-gain `1 / 2`. -/
theorem not_hasL2Gain_firstOrderLag_half :
    ¬ HasL2Gain (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ (1 / 2) := by
  intro hg
  have hzero := (hasL2Gain_iff_isDissipative.mp hg).2.2 _ _ 4
    (stepTraj_isControlTrajectoryOn 4 (by norm_num)) (by simp)
  have hfun : (fun t : ℝ ↦ l2GainSupplyRate (1 / 2) unitVec1 ((1 - Real.exp (-t)) • unitVec1)) =
      fun t : ℝ ↦ (1 / 4 : ℝ) - (1 - Real.exp (-t)) ^ 2 := by
    ext t
    simp only [l2GainSupplyRate_apply, norm_smul, norm_unitVec1, mul_one, Real.norm_eq_abs]
    rw [sq_abs]; ring
  rw [hfun] at hzero
  have hint : Continuous fun t : ℝ ↦ (1 / 4 : ℝ) - (1 - Real.exp (-t)) ^ 2 :=
    continuous_const.sub ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow 2)
  have h02 : (∫ t in (0 : ℝ)..2, (1 / 4 : ℝ) - (1 - Real.exp (-t)) ^ 2) ≤ 1 / 2 := by
    calc (∫ t in (0 : ℝ)..2, (1 / 4 : ℝ) - (1 - Real.exp (-t)) ^ 2)
        ≤ ∫ _ in (0 : ℝ)..2, (1 / 4 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hint.intervalIntegrable 0 2) intervalIntegrable_const fun t _ ↦ by
            linarith [sq_nonneg (1 - Real.exp (-t))]
      _ = 1 / 2 := by simp; norm_num
  have h24 : (∫ t in (2 : ℝ)..4, (1 / 4 : ℝ) - (1 - Real.exp (-t)) ^ 2) ≤ -(5 / 8) := by
    calc (∫ t in (2 : ℝ)..4, (1 / 4 : ℝ) - (1 - Real.exp (-t)) ^ 2)
        ≤ ∫ _ in (2 : ℝ)..4, -(5 / 16 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hint.intervalIntegrable 2 4) intervalIntegrable_const fun t ht ↦ by
            have := exp_neg_le_quarter ht.1; nlinarith
      _ = -(5 / 8) := by simp; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable 0 2) (hint.intervalIntegrable 2 4)] at hzero
  linarith

/-- Negative sharpness witness: the first-order lag system `f x u = -x + u`, `h x u = x` on
`EuclideanSpace ℝ (Fin 1)` does not have IFP index `1` (or any positive index). -/
theorem not_hasIFP_firstOrderLag_one :
    ¬ HasIFP (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ 1 := by
  intro hifp
  have hzero := (hasIFP_iff_isDissipative.mp hifp).2 _ _ 1
    (stepTraj_isControlTrajectoryOn 1 zero_le_one) (by simp)
  have hfun : (fun t : ℝ ↦ ifpSupplyRate 1 unitVec1 ((1 - Real.exp (-t)) • unitVec1)) =
      fun t : ℝ ↦ -Real.exp (-t) := by
    ext t
    simp only [ifpSupplyRate_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sq_unitVec1]
    ring
  rw [hfun] at hzero
  have hint : IntervalIntegrable (fun t : ℝ ↦ -Real.exp (-t)) volume 0 1 :=
    (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 1
  have hbound : (∫ t in (0 : ℝ)..1, -Real.exp (-t)) ≤ -Real.exp (-1) := by
    calc (∫ t in (0 : ℝ)..1, -Real.exp (-t))
        ≤ ∫ _ in (0 : ℝ)..1, -Real.exp (-1) := intervalIntegral.integral_mono_on zero_le_one
          hint intervalIntegrable_const fun t ht ↦
            neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg ht.2))
      _ = -Real.exp (-1) := by simp
  linarith [Real.exp_pos (-1)]

/-- Negative sharpness witness: the first-order lag system `f x u = -x + u`, `h x u = x` on
`EuclideanSpace ℝ (Fin 1)` does not have OFP index `2`. -/
theorem not_hasOFP_firstOrderLag_two :
    ¬ HasOFP (fun x u : EuclideanSpace ℝ (Fin 1) ↦ -x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ 2 := by
  intro hofp
  have hzero := (hasOFP_iff_isDissipative.mp hofp).2 _ _ 4
    (stepTraj_isControlTrajectoryOn 4 (by norm_num)) (by simp)
  have hfun : (fun t : ℝ ↦ ofpSupplyRate 2 unitVec1 ((1 - Real.exp (-t)) • unitVec1)) =
      fun t : ℝ ↦ (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) ^ 2 := by
    ext t
    simp only [ofpSupplyRate_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, norm_unitVec1, mul_one, Real.norm_eq_abs]
    rw [sq_abs]; ring
  rw [hfun] at hzero
  have hint : Continuous fun t : ℝ ↦ (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) ^ 2 :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).sub
      (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow 2).const_mul 2)
  have h02 : (∫ t in (0 : ℝ)..2, (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) ^ 2) ≤ 1 / 4 := by
    calc (∫ t in (0 : ℝ)..2, (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) ^ 2)
        ≤ ∫ _ in (0 : ℝ)..2, (1 / 8 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hint.intervalIntegrable 0 2) intervalIntegrable_const fun t _ ↦ by
            nlinarith [sq_nonneg ((1 - Real.exp (-t)) - 1 / 4)]
      _ = 1 / 4 := by simp; norm_num
  have h24 : (∫ t in (2 : ℝ)..4, (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) ^ 2) ≤
      -(3 / 4) := by
    calc (∫ t in (2 : ℝ)..4, (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) ^ 2)
        ≤ ∫ _ in (2 : ℝ)..4, -(3 / 8 : ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hint.intervalIntegrable 2 4) intervalIntegrable_const fun t ht ↦ by
            have := exp_neg_le_quarter ht.1; nlinarith
      _ = -(3 / 4) := by simp; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable 0 2) (hint.intervalIntegrable 2 4)] at hzero
  linarith

end Witnesses

end PaperLib.Dynamics
