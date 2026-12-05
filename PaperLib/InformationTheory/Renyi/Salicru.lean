module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.Renyi.Divergence

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Count

/-!
# Salicrú-Family Symmetrized Rényi, Bhattacharyya, Hellinger, and KL Stochastic Distances

Abstract stochastic divergence and distance axioms on arbitrary carriers and subsets, measure-level
Bhattacharyya distance and symmetrized Rényi divergence in `ℝ≥0∞`, and the density-level Salicrú /
Nascimento–Frery–Cintra family of stochastic distances (symmetrized KL, symmetrized Rényi,
Bhattacharyya, and Hellinger contrast) on arbitrary measure spaces `(α, ν)`, with exact bridges to
`klDiv`, `jeffreysDiv`, `hellingerIntegral`, `ehellingerAffinity`, `ehellingerSq`,
`hellingerAffinity`, `hellingerSq`, and `renyiDiv`.

## Main declarations

* `InformationTheory.IsStochasticDivergence`, `InformationTheory.IsStochasticDivergenceOn`,
  `InformationTheory.IsStochasticDistance`, `InformationTheory.IsStochasticDistanceOn`,
  `InformationTheory.isStochasticDistanceOn_symmetrize`.
* `InformationTheory.IsProbDensity`,
  `InformationTheory.IsProbDensity.isProbabilityMeasure_withDensity`.
* `InformationTheory.bhattacharyyaDist`, `InformationTheory.symRenyiDiv`,
  `InformationTheory.two_mul_bhattacharyyaDist_eq_renyiDiv_half`,
  `InformationTheory.symRenyiDiv_half_eq_two_mul_bhattacharyyaDist`,
  `InformationTheory.symRenyiDiv_half_eq_renyiDiv_half`, `InformationTheory.symRenyiDiv_one_sub`.
* `InformationTheory.densityRelEntropy`, `InformationTheory.densitySymKL`,
  `InformationTheory.densityPowerAffinity`, `InformationTheory.densitySymRenyi`,
  `InformationTheory.densityBhattacharyya`, `InformationTheory.densityHellingerContrast`,
  their measure-level bridges, positive-definiteness, and `IsStochasticDistanceOn` theorems.
* `InformationTheory.exists_bool_salicru_density_distances_pos`,
  `InformationTheory.exists_bool_symRenyiDiv_and_bhattacharyyaDist_pos_lt_top`: active
  non-vacuity and non-tautology witnesses on `Bool` with `Measure.count`.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Stochastic divergence and distance axioms -/

section StochasticDistanceAxioms

variable {X : Type*} {S T : Set X} {d : X → X → ℝ}

/-- A real-valued **stochastic divergence** on `X`: nonnegative and zero on the diagonal. -/
def IsStochasticDivergence (d : X → X → ℝ) : Prop := (∀ x y, 0 ≤ d x y) ∧ ∀ x, d x x = 0

theorem isStochasticDivergence_def (d : X → X → ℝ) :
    IsStochasticDivergence d ↔ (∀ x y, 0 ≤ d x y) ∧ ∀ x, d x x = 0 := by rfl

@[simp, grind =] theorem isStochasticDivergence_iff :
    IsStochasticDivergence d ↔ (∀ x y, 0 ≤ d x y) ∧ ∀ x, d x x = 0 := by rfl

theorem IsStochasticDivergence.nonneg (hd : IsStochasticDivergence d) (x y : X) :
    0 ≤ d x y := hd.1 x y

theorem IsStochasticDivergence.self (hd : IsStochasticDivergence d) (x : X) :
    d x x = 0 := hd.2 x

/-- A real-valued **stochastic divergence restricted to `S : Set X`**. -/
def IsStochasticDivergenceOn (S : Set X) (d : X → X → ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, 0 ≤ d x y) ∧ ∀ x ∈ S, d x x = 0

theorem isStochasticDivergenceOn_def (S : Set X) (d : X → X → ℝ) :
    IsStochasticDivergenceOn S d ↔ (∀ x ∈ S, ∀ y ∈ S, 0 ≤ d x y) ∧ ∀ x ∈ S, d x x = 0 := by rfl

@[simp, grind =] theorem isStochasticDivergenceOn_iff :
    IsStochasticDivergenceOn S d ↔ (∀ x ∈ S, ∀ y ∈ S, 0 ≤ d x y) ∧ ∀ x ∈ S, d x x = 0 := by rfl

theorem IsStochasticDivergenceOn.nonneg (hd : IsStochasticDivergenceOn S d) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ d x y := hd.1 x hx y hy

theorem IsStochasticDivergenceOn.self (hd : IsStochasticDivergenceOn S d) {x : X} (hx : x ∈ S) :
    d x x = 0 := hd.2 x hx

theorem IsStochasticDivergenceOn.mono (hd : IsStochasticDivergenceOn T d) (hST : S ⊆ T) :
    IsStochasticDivergenceOn S d :=
  ⟨fun _ hx _ hy ↦ hd.1 _ (hST hx) _ (hST hy), fun _ hx ↦ hd.2 _ (hST hx)⟩

@[grind =] theorem isStochasticDivergenceOn_univ_iff :
    IsStochasticDivergenceOn Set.univ d ↔ IsStochasticDivergence d := by simp

/-- A real-valued **stochastic distance** on `X`: a symmetric stochastic divergence. -/
def IsStochasticDistance (d : X → X → ℝ) : Prop :=
  IsStochasticDivergence d ∧ ∀ x y, d x y = d y x

theorem isStochasticDistance_def (d : X → X → ℝ) :
    IsStochasticDistance d ↔ IsStochasticDivergence d ∧ ∀ x y, d x y = d y x := by rfl

@[simp, grind =] theorem isStochasticDistance_iff :
    IsStochasticDistance d ↔ IsStochasticDivergence d ∧ ∀ x y, d x y = d y x := by rfl

theorem IsStochasticDistance.nonneg (hd : IsStochasticDistance d) (x y : X) :
    0 ≤ d x y := hd.1.nonneg x y

theorem IsStochasticDistance.self (hd : IsStochasticDistance d) (x : X) :
    d x x = 0 := hd.1.self x

theorem IsStochasticDistance.comm (hd : IsStochasticDistance d) (x y : X) :
    d x y = d y x := hd.2 x y

/-- A real-valued **stochastic distance restricted to `S : Set X`**. -/
def IsStochasticDistanceOn (S : Set X) (d : X → X → ℝ) : Prop :=
  IsStochasticDivergenceOn S d ∧ ∀ x ∈ S, ∀ y ∈ S, d x y = d y x

theorem isStochasticDistanceOn_def (S : Set X) (d : X → X → ℝ) :
    IsStochasticDistanceOn S d ↔
      IsStochasticDivergenceOn S d ∧ ∀ x ∈ S, ∀ y ∈ S, d x y = d y x := by rfl

@[simp, grind =] theorem isStochasticDistanceOn_iff :
    IsStochasticDistanceOn S d ↔
      IsStochasticDivergenceOn S d ∧ ∀ x ∈ S, ∀ y ∈ S, d x y = d y x := by rfl

theorem IsStochasticDistanceOn.nonneg (hd : IsStochasticDistanceOn S d) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ d x y := hd.1.nonneg hx hy

theorem IsStochasticDistanceOn.self (hd : IsStochasticDistanceOn S d) {x : X} (hx : x ∈ S) :
    d x x = 0 := hd.1.self hx

theorem IsStochasticDistanceOn.comm (hd : IsStochasticDistanceOn S d) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : d x y = d y x := hd.2 x hx y hy

theorem IsStochasticDistanceOn.mono (hd : IsStochasticDistanceOn T d) (hST : S ⊆ T) :
    IsStochasticDistanceOn S d :=
  ⟨hd.1.mono hST, fun _ hx _ hy ↦ hd.2 _ (hST hx) _ (hST hy)⟩

@[grind =] theorem isStochasticDistanceOn_univ_iff :
    IsStochasticDistanceOn Set.univ d ↔ IsStochasticDistance d := by simp

/-- **Midpoint symmetrization on `S`**: `(x, y) ↦ (d x y + d y x) / 2` is a stochastic distance
on `S` whenever `d` is a stochastic divergence on `S`. -/
theorem isStochasticDistanceOn_symmetrize (hd : IsStochasticDivergenceOn S d) :
    IsStochasticDistanceOn S (fun x y ↦ (d x y + d y x) / 2) :=
  ⟨⟨fun _ hx _ hy ↦ div_nonneg (add_nonneg (hd.nonneg hx hy) (hd.nonneg hy hx)) zero_le_two,
    fun _ hx ↦ by simp [hd.self hx]⟩, fun _ _ _ _ ↦ by dsimp only; rw [add_comm]⟩

/-- **Unrestricted midpoint symmetrization** of a stochastic divergence. -/
theorem isStochasticDistance_symmetrize (hd : IsStochasticDivergence d) :
    IsStochasticDistance (fun x y ↦ (d x y + d y x) / 2) :=
  isStochasticDistanceOn_univ_iff.1
    (isStochasticDistanceOn_symmetrize (isStochasticDivergenceOn_univ_iff.2 hd))

end StochasticDistanceAxioms

/-! ### Probability densities with respect to a reference measure -/

section ProbDensity

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}

/-- A real-valued function `f : α → ℝ` is a **probability density** with respect to `ν` if it is
`ν`-a.e. measurable, `ν`-a.e. nonnegative, `ν`-integrable, and integrates to `1`. -/
def IsProbDensity (ν : Measure α) (f : α → ℝ) : Prop :=
  AEMeasurable f ν ∧ (∀ᵐ x ∂ν, 0 ≤ f x) ∧ Integrable f ν ∧ ∫ x, f x ∂ν = 1

theorem isProbDensity_def (ν : Measure α) (f : α → ℝ) :
    IsProbDensity ν f ↔
      AEMeasurable f ν ∧ (∀ᵐ x ∂ν, 0 ≤ f x) ∧ Integrable f ν ∧ ∫ x, f x ∂ν = 1 := by rfl

@[simp, grind =] theorem isProbDensity_iff :
    IsProbDensity ν f ↔
      AEMeasurable f ν ∧ (∀ᵐ x ∂ν, 0 ≤ f x) ∧ Integrable f ν ∧ ∫ x, f x ∂ν = 1 := by rfl

theorem IsProbDensity.aemeasurable (hf : IsProbDensity ν f) : AEMeasurable f ν := hf.1

theorem IsProbDensity.ae_nonneg (hf : IsProbDensity ν f) : ∀ᵐ x ∂ν, 0 ≤ f x := hf.2.1

theorem IsProbDensity.integrable (hf : IsProbDensity ν f) : Integrable f ν := hf.2.2.1

theorem IsProbDensity.integral_eq_one (hf : IsProbDensity ν f) : ∫ x, f x ∂ν = 1 := hf.2.2.2

theorem IsProbDensity.congr_ae (hf : IsProbDensity ν f) (hfg : f =ᵐ[ν] g) : IsProbDensity ν g :=
  ⟨hf.aemeasurable.congr hfg, hf.ae_nonneg.mp (hfg.mono fun _ hfgx hx ↦ hfgx ▸ hx),
    hf.integrable.congr hfg, (integral_congr_ae hfg).symm.trans hf.integral_eq_one⟩

/-- The measure `ν.withDensity (fun x ↦ ENNReal.ofReal (f x))` induced by a probability density `f`
with respect to `ν` is a probability measure. -/
theorem IsProbDensity.isProbabilityMeasure_withDensity (hf : IsProbDensity ν f) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf.integrable hf.ae_nonneg,
        hf.integral_eq_one, ENNReal.ofReal_one]⟩

private lemma IsProbDensity.rnDeriv_withDensity [SigmaFinite ν] (hf : IsProbDensity ν f) :
    (ν.withDensity fun x ↦ ENNReal.ofReal (f x)).rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (f x) :=
  Measure.rnDeriv_withDensity₀ ν (ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable)

end ProbDensity

/-! ### Measure-level Bhattacharyya distance and symmetrized Rényi divergence -/

section MeasureLevelDistances

variable {α : Type*} [MeasurableSpace α]

/-- The **Bhattacharyya distance** between measures `μ` and `ν` in `ℝ≥0∞`: `∞` when
`ehellingerAffinity μ ν = 0`, and `ENNReal.ofReal (-Real.log (ehellingerAffinity μ ν).toReal)`
otherwise. -/
noncomputable def bhattacharyyaDist (μ ν : Measure α) : ℝ≥0∞ :=
  if ehellingerAffinity μ ν = 0 then ∞
  else ENNReal.ofReal (-Real.log (ehellingerAffinity μ ν).toReal)

theorem bhattacharyyaDist_def (μ ν : Measure α) :
    bhattacharyyaDist μ ν = if ehellingerAffinity μ ν = 0 then ∞
      else ENNReal.ofReal (-Real.log (ehellingerAffinity μ ν).toReal) := by rfl

theorem bhattacharyyaDist_of_ehellingerAffinity_eq_zero {μ ν : Measure α}
    (h : ehellingerAffinity μ ν = 0) : bhattacharyyaDist μ ν = ∞ := by
  rw [bhattacharyyaDist_def, ite_eq_left h]

theorem bhattacharyyaDist_of_ehellingerAffinity_ne_zero {μ ν : Measure α}
    (h : ehellingerAffinity μ ν ≠ 0) :
    bhattacharyyaDist μ ν = ENNReal.ofReal (-Real.log (ehellingerAffinity μ ν).toReal) := by
  rw [bhattacharyyaDist_def, ite_eq_right h]

private lemma bhattacharyyaDist_eq_neg_log (μ ν : Measure α) :
    bhattacharyyaDist μ ν = (-ENNReal.log (ehellingerAffinity μ ν)).toENNReal := by
  by_cases h0 : ehellingerAffinity μ ν = 0
  · rw [bhattacharyyaDist_of_ehellingerAffinity_eq_zero h0, h0, ENNReal.log_zero]; simp
  · rw [bhattacharyyaDist_of_ehellingerAffinity_ne_zero h0]
    by_cases htop : ehellingerAffinity μ ν = ∞
    · rw [htop, ENNReal.toReal_top, Real.log_zero, neg_zero, ENNReal.ofReal_zero, ENNReal.log_top]
      simp
    · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      rw [ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos h0 htop),
        ← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- **Exact link between Bhattacharyya distance and order-`1/2` Rényi divergence**:
`2 * bhattacharyyaDist μ ν = renyiDiv (1 / 2) μ ν`. -/
theorem two_mul_bhattacharyyaDist_eq_renyiDiv_half (μ ν : Measure α) :
    2 * bhattacharyyaDist μ ν = renyiDiv (1 / 2) μ ν := by
  rw [renyiDiv_half, bhattacharyyaDist_eq_neg_log]

theorem bhattacharyyaDist_comm {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] :
    bhattacharyyaDist μ ν = bhattacharyyaDist ν μ := by
  rw [bhattacharyyaDist_def, bhattacharyyaDist_def, ehellingerAffinity_comm]

@[simp, grind =] theorem bhattacharyyaDist_self (μ : Measure α) [IsProbabilityMeasure μ] :
    bhattacharyyaDist μ μ = 0 := by simp [bhattacharyyaDist_def]

/-- Positive definiteness of Bhattacharyya distance for probability measures. -/
theorem bhattacharyyaDist_eq_zero_iff {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    bhattacharyyaDist μ ν = 0 ↔ μ = ν := by
  have hmul : 2 * bhattacharyyaDist μ ν = 0 ↔ bhattacharyyaDist μ ν = 0 := by simp [mul_eq_zero]
  rw [← hmul, two_mul_bhattacharyyaDist_eq_renyiDiv_half, renyiDiv_eq_zero_iff (by simp)]

/-- Singularity characterization of Bhattacharyya distance: `bhattacharyyaDist μ ν = ∞ ↔ μ ⟂ₘ ν`. -/
theorem bhattacharyyaDist_eq_top_iff_mutuallySingular {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    bhattacharyyaDist μ ν = ∞ ↔ μ ⟂ₘ ν := by
  rw [bhattacharyyaDist_def, ← hellingerIntegral_eq_zero_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num), ← ehellingerAffinity_def]
  split_ifs with h0 <;> simp [ENNReal.ofReal_ne_top, h0]

/-- The **symmetrized Rényi divergence** of order `β ∈ (0, 1)` between measures `μ` and `ν` in
`ℝ≥0∞`: `∞` when both `hellingerIntegral β μ ν = 0` and `hellingerIntegral (1 - β) μ ν = 0`,
`ENNReal.ofReal ((1 / (β - 1)) * Real.log ((1 / 2) * ((H_β).toReal + (H_{1-β}).toReal)))`
otherwise, and `0` outside `(0, 1)`. -/
noncomputable def symRenyiDiv (β : ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  if 0 < β ∧ β < 1 then
    if hellingerIntegral β μ ν = 0 ∧ hellingerIntegral (1 - β) μ ν = 0 then ∞
    else ENNReal.ofReal ((1 / (β - 1)) * Real.log
      ((1 / 2) * ((hellingerIntegral β μ ν).toReal + (hellingerIntegral (1 - β) μ ν).toReal)))
  else 0

theorem symRenyiDiv_def (β : ℝ) (μ ν : Measure α) :
    symRenyiDiv β μ ν = if 0 < β ∧ β < 1 then
        if hellingerIntegral β μ ν = 0 ∧ hellingerIntegral (1 - β) μ ν = 0 then ∞
        else ENNReal.ofReal ((1 / (β - 1)) * Real.log ((1 / 2) *
          ((hellingerIntegral β μ ν).toReal + (hellingerIntegral (1 - β) μ ν).toReal)))
      else 0 := by rfl

theorem symRenyiDiv_of_pos_of_lt_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (μ ν : Measure α) :
    symRenyiDiv β μ ν =
      if hellingerIntegral β μ ν = 0 ∧ hellingerIntegral (1 - β) μ ν = 0 then ∞
      else ENNReal.ofReal ((1 / (β - 1)) * Real.log ((1 / 2) *
        ((hellingerIntegral β μ ν).toReal + (hellingerIntegral (1 - β) μ ν).toReal))) := by
  rw [symRenyiDiv_def, ite_eq_left ⟨hβ₀, hβ₁⟩]

theorem symRenyiDiv_of_not_mem {β : ℝ} (hβ : ¬ (0 < β ∧ β < 1)) (μ ν : Measure α) :
    symRenyiDiv β μ ν = 0 := by rw [symRenyiDiv_def, ite_eq_right hβ]

/-- Symmetry of `symRenyiDiv` in the two measures for `σ`-finite measures. -/
theorem symRenyiDiv_comm {β : ℝ} {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] :
    symRenyiDiv β μ ν = symRenyiDiv β ν μ := by
  by_cases hβ : 0 < β ∧ β < 1
  · have h1 := hellingerIntegral_one_sub (μ := μ) (ν := ν) hβ.1 hβ.2
    have h2 := hellingerIntegral_one_sub (μ := ν) (ν := μ) hβ.1 hβ.2
    rw [symRenyiDiv_of_pos_of_lt_one hβ.1 hβ.2, symRenyiDiv_of_pos_of_lt_one hβ.1 hβ.2]
    simp only [h1, ← h2, and_comm, add_comm]
  · rw [symRenyiDiv_of_not_mem hβ, symRenyiDiv_of_not_mem hβ]

@[simp, grind =] theorem symRenyiDiv_self (β : ℝ) (μ : Measure α) [IsProbabilityMeasure μ] :
    symRenyiDiv β μ μ = 0 := by
  by_cases hβ : 0 < β ∧ β < 1
  · rw [symRenyiDiv_of_pos_of_lt_one hβ.1 hβ.2, hellingerIntegral_self μ hβ.1.le,
      hellingerIntegral_self μ (sub_pos.2 hβ.2).le, measure_univ]; norm_num
  · exact symRenyiDiv_of_not_mem hβ μ μ

/-- Positive definiteness of `symRenyiDiv` for probability measures and `0 < β < 1`. -/
theorem symRenyiDiv_eq_zero_iff {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : symRenyiDiv β μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ symRenyiDiv_self β μ⟩
  rw [symRenyiDiv_of_pos_of_lt_one hβ₀ hβ₁] at h0
  set a := hellingerIntegral β μ ν; set b := hellingerIntegral (1 - β) μ ν
  split_ifs at h0 with hab
  · exact absurd h0 ENNReal.top_ne_zero
  · have ha_le : a ≤ 1 := hellingerIntegral_le_one hβ₁.le
    have hb_le : b ≤ 1 := hellingerIntegral_le_one (sub_le_self 1 hβ₀.le)
    have ha_r : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha_le
    have hb_r : b.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb_le
    have hs_pos : 0 < (1 / 2 : ℝ) * (a.toReal + b.toReal) := by
      rcases not_and_or.1 hab with h | h
      · linarith [ENNReal.toReal_pos h (ha_le.trans_lt ENNReal.one_lt_top).ne,
          ENNReal.toReal_nonneg (a := b)]
      · linarith [ENNReal.toReal_pos h (hb_le.trans_lt ENNReal.one_lt_top).ne,
          ENNReal.toReal_nonneg (a := a)]
    have hcoef : 1 / (β - 1) < 0 := div_neg_of_pos_of_neg one_pos (sub_neg.2 hβ₁)
    have hlog0 := (mul_eq_zero.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
      (mul_nonneg_of_nonpos_of_nonpos hcoef.le
        (Real.log_nonpos hs_pos.le (by linarith))))).resolve_left hcoef.ne
    have hs1 : (1 / 2 : ℝ) * (a.toReal + b.toReal) = 1 :=
      (Real.log_eq_zero.1 hlog0).resolve_left hs_pos.ne' |>.resolve_right (by linarith)
    exact (hellingerIntegral_eq_one_iff hβ₀ hβ₁.ne).1
      ((ENNReal.toReal_eq_one_iff a).1 (by linarith))

/-- Singularity characterization of `symRenyiDiv` for `0 < β < 1`:
`symRenyiDiv β μ ν = ∞ ↔ μ ⟂ₘ ν`. -/
theorem symRenyiDiv_eq_top_iff_mutuallySingular {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    symRenyiDiv β μ ν = ∞ ↔ μ ⟂ₘ ν := by
  rw [symRenyiDiv_of_pos_of_lt_one hβ₀ hβ₁]
  split_ifs with hab
  · simp [(hellingerIntegral_eq_zero_iff hβ₀.le hβ₁.le).1 hab.1]
  · simp only [ENNReal.ofReal_ne_top, false_iff]
    exact fun hsing ↦ hab ⟨(hellingerIntegral_eq_zero_iff hβ₀.le hβ₁.le).2 hsing,
      (hellingerIntegral_eq_zero_iff (sub_pos.2 hβ₁).le (sub_lt_self 1 hβ₀).le).2 hsing⟩

/-- **Order reflection scaling law for `symRenyiDiv`**: for `0 < β < 1`,
`symRenyiDiv (1 - β) μ ν = ENNReal.ofReal ((1 - β) / β) * symRenyiDiv β μ ν`. -/
theorem symRenyiDiv_one_sub {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (μ ν : Measure α) :
    symRenyiDiv (1 - β) μ ν = ENNReal.ofReal ((1 - β) / β) * symRenyiDiv β μ ν := by
  have h1β₀ : 0 < 1 - β := sub_pos.2 hβ₁
  have hratio : 0 < (1 - β) / β := div_pos h1β₀ hβ₀
  rw [symRenyiDiv_of_pos_of_lt_one h1β₀ (sub_lt_self 1 hβ₀),
    symRenyiDiv_of_pos_of_lt_one hβ₀ hβ₁, sub_sub_cancel,
    add_comm (hellingerIntegral (1 - β) μ ν).toReal]
  split_ifs with h1 h2 h3
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hratio).ne']
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · rw [← ENNReal.ofReal_mul hratio.le]; congr 1
    have hcoef : 1 / (1 - β - 1) = (1 - β) / β * (1 / (β - 1)) := by
      field_simp [hβ₀.ne', (sub_neg.2 hβ₁).ne]; ring
    rw [hcoef, mul_assoc]

/-- **Skew-symmetry of `symRenyiDiv` under `β ↦ 1 - β`**. -/
theorem mul_symRenyiDiv_one_sub {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (μ ν : Measure α) :
    ENNReal.ofReal (1 - β) * symRenyiDiv β μ ν = ENNReal.ofReal β * symRenyiDiv (1 - β) μ ν := by
  rw [symRenyiDiv_one_sub hβ₀ hβ₁, ← mul_assoc, ← ENNReal.ofReal_mul hβ₀.le,
    mul_div_cancel₀ _ hβ₀.ne']

/-- At order `β = 1 / 2`, `symRenyiDiv (1 / 2) μ ν = 2 * bhattacharyyaDist μ ν`. -/
theorem symRenyiDiv_half_eq_two_mul_bhattacharyyaDist (μ ν : Measure α) :
    symRenyiDiv (1 / 2) μ ν = 2 * bhattacharyyaDist μ ν := by
  rw [symRenyiDiv_of_pos_of_lt_one (by norm_num) (by norm_num), bhattacharyyaDist_def]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12, ← ehellingerAffinity_def]
  split_ifs with h1 h2 h3
  · rw [ENNReal.mul_top two_ne_zero]
  · exact absurd h1.1 h2
  · exact absurd ⟨h3, h3⟩ h1
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring_nf

/-- At order `β = 1 / 2`, `symRenyiDiv (1 / 2) μ ν` agrees with `renyiDiv (1 / 2) μ ν`. -/
theorem symRenyiDiv_half_eq_renyiDiv_half (μ ν : Measure α) :
    symRenyiDiv (1 / 2) μ ν = renyiDiv (1 / 2) μ ν := by
  rw [symRenyiDiv_half_eq_two_mul_bhattacharyyaDist, two_mul_bhattacharyyaDist_eq_renyiDiv_half]

end MeasureLevelDistances

/-! ### Density-level Salicrú stochastic distances and measure-level bridges -/

section DensityDefs

variable {α : Type*} [MeasurableSpace α]

/-- The **density relative entropy** `∫ x, f₁ x * Real.log (f₁ x / f₂ x) ∂ν`. -/
noncomputable def densityRelEntropy (ν : Measure α) (f₁ f₂ : α → ℝ) : ℝ :=
  ∫ x, f₁ x * Real.log (f₁ x / f₂ x) ∂ν

theorem densityRelEntropy_def (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densityRelEntropy ν f₁ f₂ = ∫ x, f₁ x * Real.log (f₁ x / f₂ x) ∂ν := by rfl

/-- The **density symmetrized KL distance**
`(1 / 2) * ∫ x, (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x) ∂ν`. -/
noncomputable def densitySymKL (ν : Measure α) (f₁ f₂ : α → ℝ) : ℝ :=
  (1 / 2) * ∫ x, (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x) ∂ν

theorem densitySymKL_def (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densitySymKL ν f₁ f₂ = (1 / 2) * ∫ x, (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x) ∂ν := by rfl

/-- The **density power affinity** `∫ x, f₁ x ^ β * f₂ x ^ (1 - β) ∂ν`. -/
noncomputable def densityPowerAffinity (ν : Measure α) (β : ℝ) (f₁ f₂ : α → ℝ) : ℝ :=
  ∫ x, f₁ x ^ β * f₂ x ^ (1 - β) ∂ν

theorem densityPowerAffinity_def (ν : Measure α) (β : ℝ) (f₁ f₂ : α → ℝ) :
    densityPowerAffinity ν β f₁ f₂ = ∫ x, f₁ x ^ β * f₂ x ^ (1 - β) ∂ν := by rfl

/-- The **density symmetrized Rényi distance** (Salicrú / Nascimento–Frery–Cintra form) of order
`β` for densities `f₁` and `f₂` with respect to `ν`. -/
noncomputable def densitySymRenyi (ν : Measure α) (β : ℝ) (f₁ f₂ : α → ℝ) : ℝ :=
  (1 / (β - 1)) * Real.log
    ((1 / 2) * (densityPowerAffinity ν β f₁ f₂ + densityPowerAffinity ν β f₂ f₁))

theorem densitySymRenyi_def (ν : Measure α) (β : ℝ) (f₁ f₂ : α → ℝ) :
    densitySymRenyi ν β f₁ f₂ = (1 / (β - 1)) * Real.log
      ((1 / 2) * (densityPowerAffinity ν β f₁ f₂ + densityPowerAffinity ν β f₂ f₁)) := by rfl

/-- The **density Bhattacharyya distance** `-Real.log (∫ x, √(f₁ x * f₂ x) ∂ν)`. -/
noncomputable def densityBhattacharyya (ν : Measure α) (f₁ f₂ : α → ℝ) : ℝ :=
  -Real.log (∫ x, √(f₁ x * f₂ x) ∂ν)

theorem densityBhattacharyya_def (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densityBhattacharyya ν f₁ f₂ = -Real.log (∫ x, √(f₁ x * f₂ x) ∂ν) := by rfl

/-- The **density Hellinger contrast** `1 - ∫ x, √(f₁ x * f₂ x) ∂ν`. -/
noncomputable def densityHellingerContrast (ν : Measure α) (f₁ f₂ : α → ℝ) : ℝ :=
  1 - ∫ x, √(f₁ x * f₂ x) ∂ν

theorem densityHellingerContrast_def (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densityHellingerContrast ν f₁ f₂ = 1 - ∫ x, √(f₁ x * f₂ x) ∂ν := by rfl

end DensityDefs

section DensityPowerAffinityAndBridges

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {f f₁ f₂ : α → ℝ}

private lemma integrable_rpow_mul_rpow_of_isProbDensity {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    Integrable (fun x ↦ f₁ x ^ β * f₂ x ^ (1 - β)) ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f₁ x ^ β * f₂ x ^ (1 - β)) ν :=
    ((hf₁.aemeasurable.pow_const β).mul (hf₂.aemeasurable.pow_const (1 - β))).aestronglyMeasurable
  refine ((hf₁.integrable.const_mul β).add (hf₂.integrable.const_mul (1 - β))).mono' hmeas ?_
  filter_upwards [hf₁.ae_nonneg, hf₂.ae_nonneg] with x hx₁ hx₂
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _))]
  exact Real.geom_mean_le_arith_mean2_weighted hβ₀.le (sub_pos.2 hβ₁).le hx₁ hx₂
    (add_sub_cancel β 1)

private lemma integral_weighted_add_eq_one (β : ℝ) (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) : ∫ x, (β * f₁ x + (1 - β) * f₂ x) ∂ν = 1 := by
  rw [integral_add (hf₁.integrable.const_mul β) (hf₂.integrable.const_mul (1 - β)),
    integral_const_mul, integral_const_mul, hf₁.integral_eq_one, hf₂.integral_eq_one]; ring

theorem densityPowerAffinity_one_sub (ν : Measure α) (β : ℝ) (f₁ f₂ : α → ℝ) :
    densityPowerAffinity ν (1 - β) f₁ f₂ = densityPowerAffinity ν β f₂ f₁ := by
  simp only [densityPowerAffinity_def, sub_sub_cancel, mul_comm]

theorem densityPowerAffinity_nonneg (β : ℝ) (hf₁ : ∀ᵐ x ∂ν, 0 ≤ f₁ x) (hf₂ : ∀ᵐ x ∂ν, 0 ≤ f₂ x) :
    0 ≤ densityPowerAffinity ν β f₁ f₂ := by
  rw [densityPowerAffinity_def]
  exact integral_nonneg_of_ae (hf₁.mp (hf₂.mono fun _ hx₂ hx₁ ↦
    mul_nonneg (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _)))

theorem densityPowerAffinity_self {β : ℝ} (hβ : β ≠ 0) (hf : IsProbDensity ν f) :
    densityPowerAffinity ν β f f = 1 := by
  rw [densityPowerAffinity_def]
  have hae : (fun x ↦ f x ^ β * f x ^ (1 - β)) =ᵐ[ν] f := hf.ae_nonneg.mono fun _ hx ↦ by
    dsimp only; rcases hx.eq_or_lt with hx0 | hxpos
    · rw [← hx0, Real.zero_rpow hβ, zero_mul]
    · rw [← Real.rpow_add hxpos, add_sub_cancel, Real.rpow_one]
  rw [integral_congr_ae hae, hf.integral_eq_one]

/-- Upper bound `densityPowerAffinity ν β f₁ f₂ ≤ 1` for probability densities and `0 < β < 1`. -/
theorem densityPowerAffinity_le_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    densityPowerAffinity ν β f₁ f₂ ≤ 1 := by
  have hdom : Integrable (fun x ↦ β * f₁ x + (1 - β) * f₂ x) ν :=
    (hf₁.integrable.const_mul β).add (hf₂.integrable.const_mul (1 - β))
  rw [densityPowerAffinity_def]
  refine (integral_mono_ae (integrable_rpow_mul_rpow_of_isProbDensity hβ₀ hβ₁ hf₁ hf₂) hdom ?_)
    |>.trans_eq (integral_weighted_add_eq_one β hf₁ hf₂)
  filter_upwards [hf₁.ae_nonneg, hf₂.ae_nonneg] with x hx₁ hx₂
  exact geom_mean_le_arith_mean2_weighted hβ₀.le (sub_pos.2 hβ₁).le hx₁ hx₂ (add_sub_cancel β 1)

/-- **Rigidity of `densityPowerAffinity`**: for `0 < β < 1`,
`densityPowerAffinity ν β f₁ f₂ = 1 ↔ f₁ =ᵐ[ν] f₂`. -/
theorem densityPowerAffinity_eq_one_iff_ae_eq {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    densityPowerAffinity ν β f₁ f₂ = 1 ↔ f₁ =ᵐ[ν] f₂ := by
  refine ⟨fun h1 ↦ ?_, fun hae ↦ ?_⟩
  · have h1β : 0 < 1 - β := sub_pos.2 hβ₁
    have hdom : Integrable (fun x ↦ β * f₁ x + (1 - β) * f₂ x) ν :=
      (hf₁.integrable.const_mul β).add (hf₂.integrable.const_mul (1 - β))
    have hpow := integrable_rpow_mul_rpow_of_isProbDensity hβ₀ hβ₁ hf₁ hf₂
    have hdiff_nn : ∀ᵐ x ∂ν, 0 ≤ (β * f₁ x + (1 - β) * f₂ x) - f₁ x ^ β * f₂ x ^ (1 - β) :=
      hf₁.ae_nonneg.mp (hf₂.ae_nonneg.mono fun _ hx₂ hx₁ ↦ sub_nonneg.2
        (Real.geom_mean_le_arith_mean2_weighted hβ₀.le h1β.le hx₁ hx₂ (add_sub_cancel β 1)))
    have hdiff_int : ∫ x, ((β * f₁ x + (1 - β) * f₂ x) - f₁ x ^ β * f₂ x ^ (1 - β)) ∂ν = 0 := by
      rw [integral_sub hdom hpow, integral_weighted_add_eq_one β hf₁ hf₂,
        ← densityPowerAffinity_def, h1, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hdom.sub hpow)).1 hdiff_int,
      hf₁.ae_nonneg, hf₂.ae_nonneg] with x hx hx₁ hx₂
    exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hβ₀ h1β hx₁ hx₂
      (add_sub_cancel β 1)).1 (sub_eq_zero.1 hx).symm
  · rw [densityPowerAffinity_def, integral_congr_ae (g := fun x ↦ f₁ x ^ β * f₁ x ^ (1 - β))
      (hae.mono fun _ hx ↦ by dsimp only; rw [hx]), ← densityPowerAffinity_def]
    exact densityPowerAffinity_self hβ₀.ne' hf₁

/-- Strict positivity of `densityPowerAffinity` for a.e. positive probability densities. -/
theorem densityPowerAffinity_pos_of_ae_pos {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂)
    (hpos₁ : ∀ᵐ x ∂ν, 0 < f₁ x) (hpos₂ : ∀ᵐ x ∂ν, 0 < f₂ x) :
    0 < densityPowerAffinity ν β f₁ f₂ := by
  refine lt_of_le_of_ne (densityPowerAffinity_nonneg β hf₁.ae_nonneg hf₂.ae_nonneg) (fun h0 ↦ ?_)
  have hnn : ∀ᵐ x ∂ν, 0 ≤ f₁ x ^ β * f₂ x ^ (1 - β) := hf₁.ae_nonneg.mp (hf₂.ae_nonneg.mono
    fun _ hx₂ hx₁ ↦ mul_nonneg (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _))
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_rpow_mul_rpow_of_isProbDensity hβ₀ hβ₁ hf₁ hf₂)).1 h0.symm
  have hf₁0 : f₁ =ᵐ[ν] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae0, hpos₁, hpos₂] with x hx hx₁ hx₂
    exact absurd hx (mul_pos (Real.rpow_pos_of_pos hx₁ β) (Real.rpow_pos_of_pos hx₂ (1 - β))).ne'
  have h1 := hf₁.integral_eq_one
  rw [integral_congr_ae hf₁0, integral_zero] at h1; exact zero_ne_one h1

/-- At order `β = 1 / 2`, `densityPowerAffinity ν (1 / 2) f₁ f₂ = ∫ x, √(f₁ x * f₂ x) ∂ν`. -/
theorem densityPowerAffinity_half_eq_integral_sqrt (hf₁ : ∀ᵐ x ∂ν, 0 ≤ f₁ x)
    (hf₂ : ∀ᵐ x ∂ν, 0 ≤ f₂ x) :
    densityPowerAffinity ν (1 / 2) f₁ f₂ = ∫ x, √(f₁ x * f₂ x) ∂ν := by
  rw [densityPowerAffinity_def]
  refine integral_congr_ae (hf₁.mp (hf₂.mono fun x hx₂ hx₁ ↦ ?_))
  dsimp only; have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hx₁]

private lemma ofReal_densityPowerAffinity_eq_hellingerIntegral [SigmaFinite ν] {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    ENNReal.ofReal (densityPowerAffinity ν β f₁ f₂) =
      hellingerIntegral β (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  have hnn : ∀ᵐ x ∂ν, 0 ≤ f₁ x ^ β * f₂ x ^ (1 - β) := hf₁.ae_nonneg.mp (hf₂.ae_nonneg.mono
    fun _ hx₂ hx₁ ↦ mul_nonneg (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _))
  rw [densityPowerAffinity_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_rpow_mul_rpow_of_isProbDensity hβ₀ hβ₁ hf₁ hf₂)
      hnn,
    hellingerIntegral_eq_lintegral_rnDeriv_mul (withDensity_absolutelyContinuous ν _) hβ₀ hβ₁]
  refine lintegral_congr_ae ?_
  filter_upwards [hf₁.rnDeriv_withDensity, hf₂.rnDeriv_withDensity, hf₁.ae_nonneg, hf₂.ae_nonneg]
    with x hx₁ hx₂ hnn₁ hnn₂
  rw [hx₁, hx₂, ENNReal.ofReal_mul (Real.rpow_nonneg hnn₁ _),
    ENNReal.ofReal_rpow_of_nonneg hnn₁ hβ₀.le,
    ENNReal.ofReal_rpow_of_nonneg hnn₂ (sub_pos.2 hβ₁).le]

/-- **Bridge between `densityPowerAffinity` and `hellingerIntegral`**:
`densityPowerAffinity ν β f₁ f₂ = (hellingerIntegral β μ₁ μ₂).toReal`. -/
theorem densityPowerAffinity_eq_toReal_hellingerIntegral [SigmaFinite ν] {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    densityPowerAffinity ν β f₁ f₂ =
      (hellingerIntegral β (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  rw [← ofReal_densityPowerAffinity_eq_hellingerIntegral hβ₀ hβ₁ hf₁ hf₂,
    ENNReal.toReal_ofReal (densityPowerAffinity_nonneg β hf₁.ae_nonneg hf₂.ae_nonneg)]

/-- **Bridge between `densityPowerAffinity` at order `1/2` and `hellingerAffinity`**. -/
theorem densityPowerAffinity_half_eq_hellingerAffinity [SigmaFinite ν]
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    densityPowerAffinity ν (1 / 2) f₁ f₂ =
      hellingerAffinity (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  rw [densityPowerAffinity_eq_toReal_hellingerIntegral (by norm_num) (by norm_num) hf₁ hf₂,
    ← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.toReal_ofReal (hellingerAffinity_nonneg _ _)]

end DensityPowerAffinityAndBridges

/-! ### Hellinger contrast, Bhattacharyya, symmetrized Rényi, and symmetrized KL density theory -/

section DensityHellingerBhattacharyyaRenyi

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {f f₁ f₂ : α → ℝ}

theorem densityHellingerContrast_comm (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densityHellingerContrast ν f₁ f₂ = densityHellingerContrast ν f₂ f₁ := by
  simp only [densityHellingerContrast_def, mul_comm]

theorem densityHellingerContrast_self (hf : IsProbDensity ν f) :
    densityHellingerContrast ν f f = 0 := by
  rw [densityHellingerContrast_def, ← densityPowerAffinity_half_eq_integral_sqrt hf.ae_nonneg
    hf.ae_nonneg, densityPowerAffinity_self (by norm_num) hf, sub_self]

theorem densityHellingerContrast_nonneg (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    0 ≤ densityHellingerContrast ν f₁ f₂ := by
  rw [densityHellingerContrast_def, ← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg
    hf₂.ae_nonneg]
  linarith [densityPowerAffinity_le_one (β := 1 / 2) (by norm_num) (by norm_num) hf₁ hf₂]

theorem densityHellingerContrast_le_one (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densityHellingerContrast ν f₁ f₂ ≤ 1 := by
  have hnn : 0 ≤ ∫ x, √(f₁ x * f₂ x) ∂ν := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  rw [densityHellingerContrast_def]; linarith

/-- Almost-everywhere positive definiteness of `densityHellingerContrast`. -/
theorem densityHellingerContrast_eq_zero_iff_ae_eq (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) : densityHellingerContrast ν f₁ f₂ = 0 ↔ f₁ =ᵐ[ν] f₂ := by
  rw [densityHellingerContrast_def, ← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg
    hf₂.ae_nonneg, sub_eq_zero, eq_comm,
    densityPowerAffinity_eq_one_iff_ae_eq (β := 1 / 2) (by norm_num) (by norm_num) hf₁ hf₂]

/-- **Bridge between `densityHellingerContrast` and `ehellingerSq`**. -/
theorem densityHellingerContrast_eq_toReal_ehellingerSq [SigmaFinite ν]
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    densityHellingerContrast ν f₁ f₂ =
      (ehellingerSq (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  have hsum := ehellingerSq_add_ehellingerAffinity
    (μ := ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (ν := ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))
  have haff_le : ehellingerAffinity (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) ≤ 1 := by
    rw [ehellingerAffinity_def]; exact hellingerIntegral_le_one (by norm_num)
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add ((le_self_add.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne
    (haff_le.trans_lt ENNReal.one_lt_top).ne, ENNReal.toReal_one] at hreal
  rw [densityHellingerContrast_def, ← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg
    hf₂.ae_nonneg, densityPowerAffinity_eq_toReal_hellingerIntegral (by norm_num) (by norm_num)
    hf₁ hf₂, ← ehellingerAffinity_def]; linarith

/-- **Bridge between `densityHellingerContrast` and `hellingerSq`**. -/
theorem densityHellingerContrast_eq_half_hellingerSq [SigmaFinite ν]
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    densityHellingerContrast ν f₁ f₂ =
      (1 / 2) * hellingerSq (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  rw [densityHellingerContrast_def, ← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg
    hf₂.ae_nonneg, densityPowerAffinity_half_eq_hellingerAffinity hf₁ hf₂,
    hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; ring

/-- `densityHellingerContrast ν` is a stochastic distance on all `ν`-probability densities. -/
theorem isStochasticDistanceOn_densityHellingerContrast (ν : Measure α) :
    IsStochasticDistanceOn {f | IsProbDensity ν f} (densityHellingerContrast ν) :=
  ⟨⟨fun _ hf₁ _ hf₂ ↦ densityHellingerContrast_nonneg hf₁ hf₂,
    fun _ hf ↦ densityHellingerContrast_self hf⟩,
   fun f₁ _ f₂ _ ↦ densityHellingerContrast_comm ν f₁ f₂⟩

theorem densityBhattacharyya_comm (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densityBhattacharyya ν f₁ f₂ = densityBhattacharyya ν f₂ f₁ := by
  simp only [densityBhattacharyya_def, mul_comm]

theorem densityBhattacharyya_self (hf : IsProbDensity ν f) :
    densityBhattacharyya ν f f = 0 := by
  rw [densityBhattacharyya_def, ← densityPowerAffinity_half_eq_integral_sqrt hf.ae_nonneg
    hf.ae_nonneg, densityPowerAffinity_self (by norm_num) hf, Real.log_one, neg_zero]

theorem densityBhattacharyya_nonneg (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    0 ≤ densityBhattacharyya ν f₁ f₂ := by
  rw [densityBhattacharyya_def, ← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg
    hf₂.ae_nonneg, neg_nonneg]
  exact Real.log_nonpos (densityPowerAffinity_nonneg _ hf₁.ae_nonneg hf₂.ae_nonneg)
    (densityPowerAffinity_le_one (β := 1 / 2) (by norm_num) (by norm_num) hf₁ hf₂)

/-- Almost-everywhere positive definiteness of `densityBhattacharyya` under positive affinity. -/
theorem densityBhattacharyya_eq_zero_iff_ae_eq (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) (hpos : 0 < ∫ x, √(f₁ x * f₂ x) ∂ν) :
    densityBhattacharyya ν f₁ f₂ = 0 ↔ f₁ =ᵐ[ν] f₂ := by
  rw [densityBhattacharyya_def, neg_eq_zero,
    ← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg hf₂.ae_nonneg]
  rw [← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg hf₂.ae_nonneg] at hpos
  rw [← densityPowerAffinity_eq_one_iff_ae_eq (β := 1 / 2) (by norm_num) (by norm_num) hf₁ hf₂,
    Real.log_eq_zero]
  exact ⟨fun h ↦ (h.resolve_left hpos.ne').resolve_right (by linarith), fun h ↦ Or.inr (Or.inl h)⟩

/-- **Bridge between `densityBhattacharyya` and `bhattacharyyaDist`** under positive affinity. -/
theorem densityBhattacharyya_eq_toReal_bhattacharyyaDist [SigmaFinite ν]
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) (hpos : 0 < ∫ x, √(f₁ x * f₂ x) ∂ν) :
    densityBhattacharyya ν f₁ f₂ =
      (bhattacharyyaDist (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  have haff : ENNReal.ofReal (∫ x, √(f₁ x * f₂ x) ∂ν) =
      ehellingerAffinity (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
    rw [← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg hf₂.ae_nonneg,
      ofReal_densityPowerAffinity_eq_hellingerIntegral (by norm_num) (by norm_num) hf₁ hf₂,
      ehellingerAffinity_def]
  rw [bhattacharyyaDist_of_ehellingerAffinity_ne_zero (haff ▸ (ENNReal.ofReal_pos.2 hpos).ne'),
    ← haff, ENNReal.toReal_ofReal hpos.le, ← densityBhattacharyya_def,
    ENNReal.toReal_ofReal (densityBhattacharyya_nonneg hf₁ hf₂)]

/-- **Exact order-`1/2` identity**:
`2 * densityBhattacharyya ν f₁ f₂ = densitySymRenyi ν (1 / 2) f₁ f₂`. -/
theorem two_mul_densityBhattacharyya_eq_densitySymRenyi_half (hf₁ : ∀ᵐ x ∂ν, 0 ≤ f₁ x)
    (hf₂ : ∀ᵐ x ∂ν, 0 ≤ f₂ x) :
    2 * densityBhattacharyya ν f₁ f₂ = densitySymRenyi ν (1 / 2) f₁ f₂ := by
  rw [densityBhattacharyya_def, densitySymRenyi_def,
    densityPowerAffinity_half_eq_integral_sqrt hf₁ hf₂,
    densityPowerAffinity_half_eq_integral_sqrt hf₂ hf₁]
  have hcomm : ∫ x, √(f₂ x * f₁ x) ∂ν = ∫ x, √(f₁ x * f₂ x) ∂ν := by simp only [mul_comm]
  rw [hcomm]; ring_nf

/-- `densityBhattacharyya ν` is a stochastic distance on a.e. positive `ν`-probability densities. -/
theorem isStochasticDistanceOn_densityBhattacharyya (ν : Measure α) :
    IsStochasticDistanceOn {f | IsProbDensity ν f ∧ ∀ᵐ x ∂ν, 0 < f x} (densityBhattacharyya ν) :=
  ⟨⟨fun _ hf₁ _ hf₂ ↦ densityBhattacharyya_nonneg hf₁.1 hf₂.1,
    fun _ hf ↦ densityBhattacharyya_self hf.1⟩,
   fun f₁ _ f₂ _ ↦ densityBhattacharyya_comm ν f₁ f₂⟩

theorem densitySymRenyi_comm (ν : Measure α) (β : ℝ) (f₁ f₂ : α → ℝ) :
    densitySymRenyi ν β f₁ f₂ = densitySymRenyi ν β f₂ f₁ := by
  rw [densitySymRenyi_def, densitySymRenyi_def, add_comm]

theorem densitySymRenyi_one_sub {β : ℝ} (hβ₀ : β ≠ 0) (hβ₁ : β ≠ 1) (ν : Measure α)
    (f₁ f₂ : α → ℝ) :
    densitySymRenyi ν (1 - β) f₁ f₂ = ((1 - β) / β) * densitySymRenyi ν β f₁ f₂ := by
  rw [densitySymRenyi_def, densitySymRenyi_def,
    densityPowerAffinity_one_sub, densityPowerAffinity_one_sub, add_comm]
  have hcoef : 1 / (1 - β - 1) = (1 - β) / β * (1 / (β - 1)) := by
    field_simp [hβ₀, sub_ne_zero.2 hβ₁]; ring
  rw [hcoef, mul_assoc]

theorem densitySymRenyi_self {β : ℝ} (hβ₀ : 0 < β) (hf : IsProbDensity ν f) :
    densitySymRenyi ν β f f = 0 := by
  rw [densitySymRenyi_def, densityPowerAffinity_self hβ₀.ne' hf]; norm_num

theorem densitySymRenyi_nonneg {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂) :
    0 ≤ densitySymRenyi ν β f₁ f₂ := by
  rw [densitySymRenyi_def]
  have h1 := densityPowerAffinity_nonneg β hf₁.ae_nonneg hf₂.ae_nonneg
  have h2 := densityPowerAffinity_nonneg β hf₂.ae_nonneg hf₁.ae_nonneg
  have h1' := densityPowerAffinity_le_one hβ₀ hβ₁ hf₁ hf₂
  have h2' := densityPowerAffinity_le_one hβ₀ hβ₁ hf₂ hf₁
  exact mul_nonneg_of_nonpos_of_nonpos (div_neg_of_pos_of_neg one_pos (sub_neg.2 hβ₁)).le
    (Real.log_nonpos (by linarith) (by linarith))

/-- Almost-everywhere positive definiteness of `densitySymRenyi` for `0 < β < 1` and strictly
positive averaged power affinity. -/
theorem densitySymRenyi_eq_zero_iff_ae_eq {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂)
    (hpos : 0 < densityPowerAffinity ν β f₁ f₂ + densityPowerAffinity ν β f₂ f₁) :
    densitySymRenyi ν β f₁ f₂ = 0 ↔ f₁ =ᵐ[ν] f₂ := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · rw [densitySymRenyi_def, mul_eq_zero] at h0
    have hlog0 := h0.resolve_left (one_div_ne_zero (sub_neg.2 hβ₁).ne)
    have hs1 : (1 / 2 : ℝ) * (densityPowerAffinity ν β f₁ f₂ +
        densityPowerAffinity ν β f₂ f₁) = 1 :=
      (Real.log_eq_zero.1 hlog0).resolve_left (by linarith) |>.resolve_right (by linarith)
    have := densityPowerAffinity_le_one hβ₀ hβ₁ hf₁ hf₂
    have := densityPowerAffinity_le_one hβ₀ hβ₁ hf₂ hf₁
    exact (densityPowerAffinity_eq_one_iff_ae_eq hβ₀ hβ₁ hf₁ hf₂).1 (by linarith)
  · rw [densitySymRenyi_def, (densityPowerAffinity_eq_one_iff_ae_eq hβ₀ hβ₁ hf₁ hf₂).2 hae,
      (densityPowerAffinity_eq_one_iff_ae_eq hβ₀ hβ₁ hf₂ hf₁).2 hae.symm]; norm_num

/-- **Bridge between `densitySymRenyi` and `symRenyiDiv`** for `0 < β < 1` and strictly positive
averaged power affinity. -/
theorem densitySymRenyi_eq_toReal_symRenyiDiv [SigmaFinite ν] {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hf₁ : IsProbDensity ν f₁) (hf₂ : IsProbDensity ν f₂)
    (hpos : 0 < densityPowerAffinity ν β f₁ f₂ + densityPowerAffinity ν β f₂ f₁) :
    densitySymRenyi ν β f₁ f₂ =
      (symRenyiDiv β (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  have hA₁ := densityPowerAffinity_eq_toReal_hellingerIntegral hβ₀ hβ₁ hf₁ hf₂
  have hA₂ : densityPowerAffinity ν β f₂ f₁ =
      (hellingerIntegral (1 - β) (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
    rw [densityPowerAffinity_eq_toReal_hellingerIntegral hβ₀ hβ₁ hf₂ hf₁,
      hellingerIntegral_one_sub hβ₀ hβ₁]
  have hnot0 : ¬ (hellingerIntegral β (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) = 0 ∧
      hellingerIntegral (1 - β) (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) = 0) := by
    rintro ⟨h1, h2⟩; rw [hA₁, hA₂, h1, h2] at hpos; simp at hpos
  rw [symRenyiDiv_of_pos_of_lt_one hβ₀ hβ₁, ite_eq_right hnot0, ← hA₁, ← hA₂,
    ← densitySymRenyi_def, ENNReal.toReal_ofReal (densitySymRenyi_nonneg hβ₀ hβ₁ hf₁ hf₂)]

/-- `densitySymRenyi ν β` is a stochastic distance on a.e. positive `ν`-probability densities. -/
theorem isStochasticDistanceOn_densitySymRenyi (ν : Measure α) {β : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    IsStochasticDistanceOn {f | IsProbDensity ν f ∧ ∀ᵐ x ∂ν, 0 < f x} (densitySymRenyi ν β) :=
  ⟨⟨fun _ hf₁ _ hf₂ ↦ densitySymRenyi_nonneg hβ₀ hβ₁ hf₁.1 hf₂.1,
    fun _ hf ↦ densitySymRenyi_self hβ₀ hf.1⟩,
   fun f₁ _ f₂ _ ↦ densitySymRenyi_comm ν β f₁ f₂⟩

end DensityHellingerBhattacharyyaRenyi

section DensitySymKL

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {f₁ f₂ : α → ℝ}

private lemma sub_mul_log_div_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases le_total b a with hba | hab
  · exact mul_nonneg (sub_nonneg.2 hba) (Real.log_nonneg ((one_le_div hb).2 hba))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hab)
      (Real.log_nonpos (div_pos ha hb).le ((div_le_one hb).2 hab))

private lemma sub_mul_log_div_comm (a b : ℝ) :
    (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [Real.log_div ha hb, Real.log_div hb ha]; ring

theorem densitySymKL_comm (ν : Measure α) (f₁ f₂ : α → ℝ) :
    densitySymKL ν f₁ f₂ = densitySymKL ν f₂ f₁ := by
  rw [densitySymKL_def, densitySymKL_def]
  congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ sub_mul_log_div_comm (f₁ x) (f₂ x))

@[simp, grind =] theorem densitySymKL_self (ν : Measure α) (f : α → ℝ) :
    densitySymKL ν f f = 0 := by simp [densitySymKL_def]

theorem densitySymKL_nonneg (hf₁ : ∀ᵐ x ∂ν, 0 < f₁ x) (hf₂ : ∀ᵐ x ∂ν, 0 < f₂ x) :
    0 ≤ densitySymKL ν f₁ f₂ := by
  rw [densitySymKL_def]
  exact mul_nonneg (by positivity)
    (integral_nonneg_of_ae (hf₁.mp (hf₂.mono fun _ hx₂ hx₁ ↦ sub_mul_log_div_nonneg hx₁ hx₂)))

/-- Almost-everywhere positive definiteness of `densitySymKL`. -/
theorem densitySymKL_eq_zero_iff_ae_eq (hf₁ : ∀ᵐ x ∂ν, 0 < f₁ x) (hf₂ : ∀ᵐ x ∂ν, 0 < f₂ x)
    (hint : Integrable (fun x ↦ (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x)) ν) :
    densitySymKL ν f₁ f₂ = 0 ↔ f₁ =ᵐ[ν] f₂ := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · rw [densitySymKL_def, mul_eq_zero] at h0
    have hnn : ∀ᵐ x ∂ν, 0 ≤ (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x) :=
      hf₁.mp (hf₂.mono fun _ hx₂ hx₁ ↦ sub_mul_log_div_nonneg hx₁ hx₂)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).1 (h0.resolve_left (by norm_num)),
      hf₁, hf₂] with x hx hx₁ hx₂
    rcases mul_eq_zero.1 hx with hsub | hlog
    · exact sub_eq_zero.1 hsub
    · exact (div_eq_one_iff_eq hx₂.ne').1 ((Real.log_eq_zero.1 hlog).resolve_left
        (div_pos hx₁ hx₂).ne' |>.resolve_right (by linarith [div_pos hx₁ hx₂]))
  · rw [densitySymKL_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (hae.mono fun _ hx ↦ by dsimp only; simp [hx]), integral_zero, mul_zero]

/-- **Algebraic decomposition of `densitySymKL`**:
`densitySymKL ν f₁ f₂ = (1 / 2) * (densityRelEntropy ν f₁ f₂ + densityRelEntropy ν f₂ f₁)`. -/
theorem densitySymKL_eq_half_add_densityRelEntropy (hf₁ : ∀ᵐ x ∂ν, 0 < f₁ x)
    (hf₂ : ∀ᵐ x ∂ν, 0 < f₂ x)
    (h₁ : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) ν)
    (h₂ : Integrable (fun x ↦ f₂ x * Real.log (f₂ x / f₁ x)) ν) :
    densitySymKL ν f₁ f₂ =
      (1 / 2) * (densityRelEntropy ν f₁ f₂ + densityRelEntropy ν f₂ f₁) := by
  have hae : (fun x ↦ (f₁ x - f₂ x) * Real.log (f₁ x / f₂ x)) =ᵐ[ν]
      fun x ↦ f₁ x * Real.log (f₁ x / f₂ x) + f₂ x * Real.log (f₂ x / f₁ x) :=
    hf₁.mp (hf₂.mono fun _ hx₂ hx₁ ↦ by
      dsimp only; rw [Real.log_div hx₁.ne' hx₂.ne', Real.log_div hx₂.ne' hx₁.ne']; ring)
  rw [densitySymKL_def, integral_congr_ae hae, integral_add h₁ h₂,
    densityRelEntropy_def, densityRelEntropy_def]

private lemma ac_withDensity_of_ae_pos {f : α → ℝ} (hf_meas : AEMeasurable f ν)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) : ν ≪ ν.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_meas
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hmeas.restrict] at hμs
  exact measure_mono_null (fun _ hxs ↦ not_not.2 hxs) (ae_iff.1
    (hμs.mp (hf_pos.mono fun _ hxpos hx0 hxs ↦ (ENNReal.ofReal_pos.2 hxpos).ne' (hx0 hxs))))

private lemma rnDeriv_mul_llr_ae_eq [SigmaFinite ν] (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) (hf₂_pos : ∀ᵐ x ∂ν, 0 < f₂ x) :
    let μ₁ := ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
    let μ₂ := ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)
    (fun x ↦ (μ₁.rnDeriv ν x).toReal * llr μ₁ μ₂ x) =ᵐ[ν]
      fun x ↦ f₁ x * Real.log (f₁ x / f₂ x) := by
  intro μ₁ μ₂
  have _ : IsProbabilityMeasure μ₁ := hf₁.isProbabilityMeasure_withDensity
  have _ : IsProbabilityMeasure μ₂ := hf₂.isProbabilityMeasure_withDensity
  have hμ₁μ₂ : μ₁ ≪ μ₂ :=
    (withDensity_absolutelyContinuous ν _).trans (ac_withDensity_of_ae_pos hf₂.aemeasurable hf₂_pos)
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ν) hμ₁μ₂, hf₁.rnDeriv_withDensity,
    hf₂.rnDeriv_withDensity, hf₁.ae_nonneg, hf₂_pos] with x hch hx₁ hx₂ hnn₁ hpos₂
  have hmul : (μ₁.rnDeriv μ₂ x).toReal * (μ₂.rnDeriv ν x).toReal = (μ₁.rnDeriv ν x).toReal := by
    rw [← ENNReal.toReal_mul, ← Pi.mul_apply, hch]
  rw [hx₁, hx₂, ENNReal.toReal_ofReal hnn₁, ENNReal.toReal_ofReal hpos₂.le] at hmul
  rw [hx₁, ENNReal.toReal_ofReal hnn₁, llr_def]; dsimp only
  rw [eq_div_of_mul_eq hpos₂.ne' hmul]

/-- **Bridge between `densityRelEntropy` and `(klDiv ...).toReal`**. -/
theorem densityRelEntropy_eq_toReal_klDiv [SigmaFinite ν] (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) (hf₂_pos : ∀ᵐ x ∂ν, 0 < f₂ x) :
    densityRelEntropy ν f₁ f₂ =
      (klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  have hμ₁ν := withDensity_absolutelyContinuous ν (fun x ↦ ENNReal.ofReal (f₁ x))
  rw [toReal_klDiv_of_measure_eq (hμ₁ν.trans (ac_withDensity_of_ae_pos hf₂.aemeasurable hf₂_pos))
    (by simp), ← integral_toReal_rnDeriv_mul hμ₁ν,
    integral_congr_ae (rnDeriv_mul_llr_ae_eq hf₁ hf₂ hf₂_pos), densityRelEntropy_def]

/-- **Un-truncated `ℝ≥0∞` bridge between `densityRelEntropy` and `klDiv`** when the log-likelihood
integrand is `ν`-integrable (so `klDiv < ⊤`). -/
theorem ofReal_densityRelEntropy_eq_klDiv [SigmaFinite ν] (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) (hf₂_pos : ∀ᵐ x ∂ν, 0 < f₂ x)
    (h₁ : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) ν) :
    ENNReal.ofReal (densityRelEntropy ν f₁ f₂) =
      klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  have hμ₁ν := withDensity_absolutelyContinuous ν (fun x ↦ ENNReal.ofReal (f₁ x))
  have hllr := (integrable_toReal_rnDeriv_mul_iff hμ₁ν).1
    (h₁.congr (rnDeriv_mul_llr_ae_eq hf₁ hf₂ hf₂_pos).symm)
  rw [densityRelEntropy_eq_toReal_klDiv hf₁ hf₂ hf₂_pos, ENNReal.ofReal_toReal
    (klDiv_ne_top (hμ₁ν.trans (ac_withDensity_of_ae_pos hf₂.aemeasurable hf₂_pos)) hllr)]

/-- **Bridge between `densitySymKL` and `jeffreysDiv`**. -/
theorem densitySymKL_eq_half_toReal_jeffreysDiv [SigmaFinite ν] (hf₁ : IsProbDensity ν f₁)
    (hf₂ : IsProbDensity ν f₂) (hf₁_pos : ∀ᵐ x ∂ν, 0 < f₁ x) (hf₂_pos : ∀ᵐ x ∂ν, 0 < f₂ x)
    (h₁ : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) ν)
    (h₂ : Integrable (fun x ↦ f₂ x * Real.log (f₂ x / f₁ x)) ν) :
    densitySymKL ν f₁ f₂ =
      (1 / 2) * (jeffreysDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (f₂ x))).toReal := by
  have _ := hf₁.isProbabilityMeasure_withDensity; have _ := hf₂.isProbabilityMeasure_withDensity
  have hμ₁ν := withDensity_absolutelyContinuous ν (fun x ↦ ENNReal.ofReal (f₁ x))
  have hμ₂ν := withDensity_absolutelyContinuous ν (fun x ↦ ENNReal.ofReal (f₂ x))
  have hllr₁ := (integrable_toReal_rnDeriv_mul_iff hμ₁ν).1
    (h₁.congr (rnDeriv_mul_llr_ae_eq hf₁ hf₂ hf₂_pos).symm)
  have hllr₂ := (integrable_toReal_rnDeriv_mul_iff hμ₂ν).1
    (h₂.congr (rnDeriv_mul_llr_ae_eq hf₂ hf₁ hf₁_pos).symm)
  rw [jeffreysDiv_def,
    ENNReal.toReal_add
      (klDiv_ne_top (hμ₁ν.trans (ac_withDensity_of_ae_pos hf₂.aemeasurable hf₂_pos)) hllr₁)
      (klDiv_ne_top (hμ₂ν.trans (ac_withDensity_of_ae_pos hf₁.aemeasurable hf₁_pos)) hllr₂),
    ← densityRelEntropy_eq_toReal_klDiv hf₁ hf₂ hf₂_pos,
    ← densityRelEntropy_eq_toReal_klDiv hf₂ hf₁ hf₁_pos,
    densitySymKL_eq_half_add_densityRelEntropy hf₁_pos hf₂_pos h₁ h₂]

/-- `densitySymKL ν` is a stochastic distance on a.e. positive `ν`-probability densities. -/
theorem isStochasticDistanceOn_densitySymKL (ν : Measure α) :
    IsStochasticDistanceOn {f | IsProbDensity ν f ∧ ∀ᵐ x ∂ν, 0 < f x} (densitySymKL ν) :=
  ⟨⟨fun _ hf₁ _ hf₂ ↦ densitySymKL_nonneg hf₁.2 hf₂.2, fun f _ ↦ densitySymKL_self ν f⟩,
   fun f₁ _ f₂ _ ↦ densitySymKL_comm ν f₁ f₂⟩

end DensitySymKL

/-! ### Active non-vacuity and non-tautology witnesses on `Bool` -/

section Witnesses

/-- Non-vacuity and non-tautology witnesses for `IsStochasticDistance` on `ℝ`. -/
theorem isStochasticDistance_abs_sub : IsStochasticDistance (fun x y : ℝ ↦ |x - y|) :=
  ⟨⟨fun _ _ ↦ abs_nonneg _, fun _ ↦ by simp⟩, fun _ _ ↦ abs_sub_comm _ _⟩

theorem not_isStochasticDistance_sub : ¬ IsStochasticDistance (fun x y : ℝ ↦ x - y) := fun h ↦ by
  have h01 := h.nonneg 0 1; norm_num at h01

/-- Separation witness on `Bool`: a stochastic divergence that is not a stochastic distance. -/
theorem exists_isStochasticDivergence_not_isStochasticDistance :
    ∃ d : Bool → Bool → ℝ, IsStochasticDivergence d ∧ ¬ IsStochasticDistance d := by
  refine ⟨fun x y ↦ if x = y then 0 else if x then 1 else 2, ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · cases x <;> cases y <;> norm_num
  · simp
  · intro h; have hcomm := h.comm true false; norm_num at hcomm

/-- Non-tautology witnesses for `IsProbDensity` on `Bool` with counting measure. -/
theorem not_isProbDensity_bool_witnesses :
    ¬ IsProbDensity (Measure.count : Measure Bool) (fun _ ↦ (0 : ℝ)) ∧
      ¬ IsProbDensity (Measure.count : Measure Bool) (fun b ↦ if b then (-1 : ℝ) else 2) := by
  refine ⟨fun h ↦ by simpa using h.integral_eq_one, fun h ↦ ?_⟩
  have hnn : 0 ≤ (if true then (-1 : ℝ) else 2) := (Measure.ae_count_iff.1 h.ae_nonneg) true
  norm_num at hnn

private lemma isProbDensity_bool_count {f : Bool → ℝ} (ht : 0 ≤ f true) (hf : 0 ≤ f false)
    (hsum : f true + f false = 1) : IsProbDensity (Measure.count : Measure Bool) f := by
  refine ⟨(measurable_of_countable f).aemeasurable, ae_of_all _ fun b ↦ by cases b <;> assumption,
    Integrable.of_finite, ?_⟩
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; simp [Measure.real, hsum]

private lemma pos_and_lt_top_of_toReal_pos {x : ℝ≥0∞} (hx : 0 < x.toReal) : 0 < x ∧ x < ∞ :=
  ⟨by by_contra h; rw [nonpos_iff_eq_zero.1 (not_lt.1 h), ENNReal.toReal_zero] at hx; linarith,
   by by_contra h; rw [top_unique (not_lt.1 h), ENNReal.toReal_top] at hx; linarith⟩

/-- **Active non-vacuity witness for all four density stochastic distances on `Bool`**: `(1/2, 1/2)`
and `(1/4, 3/4)` with respect to `Measure.count` are strictly positive probability densities with
strictly positive Hellinger contrast, Bhattacharyya, symmetrized Rényi (`0 < β < 1`), and
symmetrized KL distances. -/
theorem exists_bool_salicru_density_distances_pos :
    ∃ f₁ f₂ : Bool → ℝ,
      IsProbDensity (Measure.count : Measure Bool) f₁ ∧
      IsProbDensity (Measure.count : Measure Bool) f₂ ∧
      (∀ b, 0 < f₁ b) ∧ (∀ b, 0 < f₂ b) ∧
      0 < densityHellingerContrast Measure.count f₁ f₂ ∧
      0 < densityBhattacharyya Measure.count f₁ f₂ ∧
      (∀ β : ℝ, 0 < β → β < 1 → 0 < densitySymRenyi Measure.count β f₁ f₂) ∧
      0 < densitySymKL Measure.count f₁ f₂ := by
  let f₁ : Bool → ℝ := fun _ ↦ 1 / 2
  let f₂ : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  have hf₁ := isProbDensity_bool_count (f := f₁) (by norm_num) (by norm_num) (by norm_num)
  have hf₂ := isProbDensity_bool_count (f := f₂)
    (by dsimp [f₂]; norm_num) (by dsimp [f₂]; norm_num) (by dsimp [f₂]; norm_num)
  have hpos₁ : ∀ b : Bool, 0 < f₁ b := fun _ ↦ by dsimp [f₁]; norm_num
  have hpos₂ : ∀ b : Bool, 0 < f₂ b := fun b ↦ by cases b <;> dsimp [f₂] <;> norm_num
  have hne : ¬ (f₁ =ᵐ[Measure.count] f₂) := fun hae ↦ by
    have ht : f₁ true = f₂ true := (Measure.ae_count_iff.1 hae) true
    dsimp [f₁, f₂] at ht; norm_num at ht
  have haff : 0 < ∫ x, √(f₁ x * f₂ x) ∂(Measure.count : Measure Bool) := by
    rw [← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg hf₂.ae_nonneg]
    exact densityPowerAffinity_pos_of_ae_pos (by norm_num) (by norm_num) hf₁ hf₂
      (ae_of_all _ hpos₁) (ae_of_all _ hpos₂)
  refine ⟨f₁, f₂, hf₁, hf₂, hpos₁, hpos₂,
    lt_of_le_of_ne (densityHellingerContrast_nonneg hf₁ hf₂)
      (Ne.symm (mt (densityHellingerContrast_eq_zero_iff_ae_eq hf₁ hf₂).1 hne)),
    lt_of_le_of_ne (densityBhattacharyya_nonneg hf₁ hf₂)
      (Ne.symm (mt (densityBhattacharyya_eq_zero_iff_ae_eq hf₁ hf₂ haff).1 hne)),
    fun β hβ₀ hβ₁ ↦ lt_of_le_of_ne (densitySymRenyi_nonneg hβ₀ hβ₁ hf₁ hf₂) (Ne.symm
      (mt (densitySymRenyi_eq_zero_iff_ae_eq hβ₀ hβ₁ hf₁ hf₂ (add_pos
        (densityPowerAffinity_pos_of_ae_pos hβ₀ hβ₁ hf₁ hf₂ (ae_of_all _ hpos₁) (ae_of_all _ hpos₂))
        (densityPowerAffinity_pos_of_ae_pos hβ₀ hβ₁ hf₂ hf₁ (ae_of_all _ hpos₂)
          (ae_of_all _ hpos₁)))).1 hne)),
    lt_of_le_of_ne (densitySymKL_nonneg (ae_of_all _ hpos₁) (ae_of_all _ hpos₂))
      (Ne.symm (mt (densitySymKL_eq_zero_iff_ae_eq (ae_of_all _ hpos₁) (ae_of_all _ hpos₂)
        Integrable.of_finite).1 hne))⟩

/-- **Active non-vacuity and singularity witnesses for `bhattacharyyaDist` and `symRenyiDiv`**:
probability measures on `Bool` with strictly positive finite distances (`0 < β < 1`), alongside
mutually singular Dirac measures where both distances equal `∞`. -/
theorem exists_bool_symRenyiDiv_and_bhattacharyyaDist_pos_lt_top :
    (∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < bhattacharyyaDist μ ν ∧ bhattacharyyaDist μ ν < ∞ ∧
      ∀ β : ℝ, 0 < β → β < 1 → 0 < symRenyiDiv β μ ν ∧ symRenyiDiv β μ ν < ∞) ∧
    (∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      bhattacharyyaDist μ ν = ∞ ∧ ∀ β : ℝ, 0 < β → β < 1 → symRenyiDiv β μ ν = ∞) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨f₁, f₂, hf₁, hf₂, hpos₁, hpos₂, _, hB_pos, hR_pos, _⟩ :=
      exists_bool_salicru_density_distances_pos
    have haff : 0 < ∫ x, √(f₁ x * f₂ x) ∂(Measure.count : Measure Bool) := by
      rw [← densityPowerAffinity_half_eq_integral_sqrt hf₁.ae_nonneg hf₂.ae_nonneg]
      exact densityPowerAffinity_pos_of_ae_pos (by norm_num) (by norm_num) hf₁ hf₂
        (ae_of_all _ hpos₁) (ae_of_all _ hpos₂)
    have hB := pos_and_lt_top_of_toReal_pos
      ((densityBhattacharyya_eq_toReal_bhattacharyyaDist hf₁ hf₂ haff).symm ▸ hB_pos)
    refine ⟨_, _, hf₁.isProbabilityMeasure_withDensity, hf₂.isProbabilityMeasure_withDensity,
      hB.1, hB.2, fun β hβ₀ hβ₁ ↦ pos_and_lt_top_of_toReal_pos
        ((densitySymRenyi_eq_toReal_symRenyiDiv hβ₀ hβ₁ hf₁ hf₂ (add_pos
          (densityPowerAffinity_pos_of_ae_pos hβ₀ hβ₁ hf₁ hf₂ (ae_of_all _ hpos₁)
            (ae_of_all _ hpos₂))
          (densityPowerAffinity_pos_of_ae_pos hβ₀ hβ₁ hf₂ hf₁ (ae_of_all _ hpos₂)
            (ae_of_all _ hpos₁)))).symm ▸ hR_pos β hβ₀ hβ₁)⟩
  · have hsing : (Measure.dirac true : Measure Bool) ⟂ₘ Measure.dirac false :=
      ⟨{false}, MeasurableSet.singleton false, by simp, by simp⟩
    exact ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance,
      bhattacharyyaDist_eq_top_iff_mutuallySingular.2 hsing,
      fun β hβ₀ hβ₁ ↦ (symRenyiDiv_eq_top_iff_mutuallySingular hβ₀ hβ₁).2 hsing⟩

end Witnesses

end InformationTheory
