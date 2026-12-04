module

public import PaperLib.Combinatorics.DenseGraphLimits.ChatterjeeVaradhan
public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import PaperLib.Combinatorics.DenseGraphLimits.WeightedSampling
public import PaperLib.MeasureTheory.MeasurableSpace.OrderedPartition
public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Constant

/-!
# Stochastic Block Models, Step Graphons, and Step-Matrix Rate Functions

General definitions and properties for $k$-step graphons, interval and ratio partitions of
$[0, 1]$, extended Bernoulli relative entropy `bernoulliKL`, step-matrix rate functionals
$J_{\alpha, p}$ and $R_p$, and finite stochastic block models $\mathbb{P}_{a, p}$.

## Main declarations

- `DenseGraphLimits.ell`, `DenseGraphLimits.bernoulliKL`: the entropy integrand $x \log x$ and
  extended binary Kullback–Leibler divergence $h_p(r) \in [0, \infty]$.
- `DenseGraphLimits.graphonRateENNReal_eq_half_lintegral_bernoulliKL`,
  `DenseGraphLimits.lintegral_bernoulliKL_eq_of_cutDist_eq_zero`: integral representation and
  weak-isomorphism invariance of the Chatterjee–Varadhan rate functional.
- `DenseGraphLimits.chiSet`, `DenseGraphLimits.chiPoint`: extended indicator rate functions on sets
  and singletons.
- `DenseGraphLimits.RatioPartition`, `DenseGraphLimits.intervalPartition`,
  `DenseGraphLimits.equipPartition`: ordered measurable partitions of $[0, 1]$ with prescribed part
  ratios and uniform equipartitions.
- `DenseGraphLimits.IsKStepGraphon`, `DenseGraphLimits.stepGraphonOfPartition`,
  `DenseGraphLimits.exists_isKStepGraphon_nonconstant`: $k$-step graphons on $[0, 1]$ and
  canonical representatives.
- `DenseGraphLimits.stepMatrixRate`, `DenseGraphLimits.stepRate`: fixed-ratio step-matrix rate
  $J_{\alpha, p}$ and simplex-infimized step-graphon rate $R_p$.
- `DenseGraphLimits.sbmBlockOf`, `DenseGraphLimits.sbmWeightedGraph`,
  `DenseGraphLimits.sbmGraphLaw`, `DenseGraphLimits.sbmQuotLaw`,
  `DenseGraphLimits.exists_sbmQuotLaw_nonconstant`: finite stochastic block models and non-vacuity
  witnesses.

## References

- S. Chatterjee and S. R. S. Varadhan, *The large deviation principle for the Erdős–Rényi random
  graph*, European J. Combin. 32 (2011), 1000–1017.
-/

public section
noncomputable section

open Filter Topology MeasureTheory InformationTheory Set
open TauCeti.DenseGraphLimits TauCeti.Probability TauCeti.unitInterval
open scoped ENNReal NNReal unitInterval

namespace DenseGraphLimits

/-! ### 1. Entropy integrand `ell` and extended binary relative entropy `bernoulliKL` -/

/-- The entropy integrand `x ↦ x * Real.log x`, extended by `0 * Real.log 0 = 0`. -/
def ell (x : ℝ) : ℝ := x * Real.log x

/-- Definitional expansion of `ell`. -/
theorem ell_def : ell = fun x ↦ x * Real.log x := by rfl

/-- Pointwise evaluation of `ell`. -/
theorem ell_apply (x : ℝ) : ell x = x * Real.log x := by rfl

/-- Value of `ell` at `0`. -/
@[simp] theorem ell_zero : ell 0 = 0 := by simp [ell]

/-- Value of `ell` at `1`. -/
@[simp] theorem ell_one : ell 1 = 0 := by simp [ell]

/-- For `1 ≤ x`, `ell x` is nonnegative. -/
theorem ell_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 ≤ ell x :=
  mul_nonneg (zero_le_one.trans hx) (Real.log_nonneg hx)

/-- Continuity of `ell` on `ℝ`. -/
@[continuity, fun_prop] theorem continuous_ell : Continuous ell := Real.continuous_mul_log

/-- Continuity of `ell` on `[0, ∞)`. -/
theorem continuousOn_ell : ContinuousOn ell (Set.Ici 0) := continuous_ell.continuousOn

/-- Measurability of `ell`. -/
@[fun_prop] theorem measurable_ell : Measurable ell := continuous_ell.measurable

/-- Strict convexity of `ell` on `[0, ∞)`. -/
theorem strictConvexOn_ell : StrictConvexOn ℝ (Set.Ici 0) ell := Real.strictConvexOn_mul_log

/-- Convexity of `ell` on `[0, ∞)`. -/
theorem convexOn_ell : ConvexOn ℝ (Set.Ici 0) ell := Real.convexOn_mul_log

/-- Global lower bound `-exp (-1) ≤ ell x` for all `x ≥ 0`. -/
theorem ell_ge_neg_exp_neg_one (x : ℝ) (hx : 0 ≤ x) : -Real.exp (-1) ≤ ell x := by
  have h := Real.mul_log_sub_mul_log_ge (Real.exp_pos (-1)) hx
  rw [Real.log_exp] at h; simp only [ell_apply]; linarith

/-- Extended binary relative entropy `h_p(r) ∈ [0, ∞]`, equal to `p * ell (r / p) +
(1 - p) * ell ((1 - r) / (1 - p))` for `p ∈ (0, 1), r ∈ [0, 1]`, and `0` on the diagonal `r = p`.
-/
def bernoulliKL (p r : ℝ) : ℝ≥0∞ :=
  if r = p then 0 else if p = 0 ∨ p = 1 then ∞
  else ENNReal.ofReal (2 * TauCeti.DenseGraphLimits.bernoulliRate p r)

/-- Definitional expansion of `bernoulliKL`. -/
theorem bernoulliKL_def :
    bernoulliKL = fun p r ↦ if r = p then 0 else if p = 0 ∨ p = 1 then ∞
      else ENNReal.ofReal (2 * TauCeti.DenseGraphLimits.bernoulliRate p r) := by rfl

/-- Pointwise evaluation of `bernoulliKL`. -/
theorem bernoulliKL_apply (p r : ℝ) :
    bernoulliKL p r = if r = p then 0 else if p = 0 ∨ p = 1 then ∞
      else ENNReal.ofReal (2 * TauCeti.DenseGraphLimits.bernoulliRate p r) := by rfl

/-- Diagonal vanishing of `bernoulliKL`. -/
@[simp] theorem bernoulliKL_self (p : ℝ) : bernoulliKL p p = 0 := by simp [bernoulliKL]

/-- Characterization of `bernoulliKL` for `p ∈ (0, 1)` in terms of `bernoulliRate`. -/
theorem bernoulliKL_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (r : ℝ) :
    bernoulliKL p r = ENNReal.ofReal (2 * TauCeti.DenseGraphLimits.bernoulliRate p r) := by
  by_cases hrp : r = p
  · subst hrp; simp [TauCeti.DenseGraphLimits.bernoulliRate_self hp]
  · have hp01 : ¬ (p = 0 ∨ p = 1) := by rintro (rfl | rfl) <;> linarith [hp.1, hp.2]
    simp [bernoulliKL, hrp, hp01]

/-- Equivalence of `bernoulliKL` with `p * ell (r / p) + (1 - p) * ell ((1 - r) / (1 - p))` on
`(0, 1) × [0, 1]`. -/
theorem bernoulliKL_eq_ell_of_mem_Ioo {p r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : r ∈ Set.Icc 0 1) :
    bernoulliKL p r =
      ENNReal.ofReal (p * ell (r / p) + (1 - p) * ell ((1 - r) / (1 - p))) := by
  rw [bernoulliKL_of_mem_Ioo hp, TauCeti.DenseGraphLimits.bernoulliRate_apply_of_mem_Icc hp hr]
  have hp0 : p ≠ 0 := hp.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  congr 1; simp only [ell_apply]; field_simp [hp0, hp1]

/-- Right-endpoint evaluation `bernoulliKL p 0` when `p ≠ 1`. -/
theorem bernoulliKL_zero_right {p : ℝ} (hp : p ≠ 1) :
    bernoulliKL p 0 = ENNReal.ofReal (-Real.log (1 - p)) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · simp only [bernoulliKL_apply, Ne.symm hp0, ↓reduceIte, hp0, hp, or_self,
      TauCeti.DenseGraphLimits.bernoulliRate_zero_right]; congr 1; ring

/-- Right-endpoint evaluation `bernoulliKL p 1` when `p ≠ 0`. -/
theorem bernoulliKL_one_right {p : ℝ} (hp : p ≠ 0) :
    bernoulliKL p 1 = ENNReal.ofReal (-Real.log p) := by
  by_cases hp1 : p = 1
  · subst hp1; simp
  · simp only [bernoulliKL_apply, Ne.symm hp1, ↓reduceIte, hp, hp1, or_self,
      TauCeti.DenseGraphLimits.bernoulliRate_one_right]; congr 1; ring

/-- Value of `bernoulliKL 0 1`. -/
@[simp] theorem bernoulliKL_zero_one : bernoulliKL 0 1 = ∞ := by simp [bernoulliKL]

/-- Value of `bernoulliKL 1 0`. -/
@[simp] theorem bernoulliKL_one_zero : bernoulliKL 1 0 = ∞ := by simp [bernoulliKL]

/-- Value of `bernoulliKL 0 r` for `r ≠ 0`. -/
theorem bernoulliKL_of_zero_left {r : ℝ} (hr : r ≠ 0) : bernoulliKL 0 r = ∞ := by
  simp [bernoulliKL, hr]

/-- Value of `bernoulliKL 1 r` for `r ≠ 1`. -/
theorem bernoulliKL_of_one_left {r : ℝ} (hr : r ≠ 1) : bernoulliKL 1 r = ∞ := by
  simp [bernoulliKL, hr]

/-- Zero-characterization of `bernoulliKL` for `p, r ∈ [0, 1]`. -/
theorem bernoulliKL_eq_zero_iff {p r : ℝ} (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) :
    bernoulliKL p r = 0 ↔ r = p := by
  rcases hp.1.eq_or_lt with rfl | hp0
  · exact ⟨fun h ↦ by_contra fun hne ↦ ENNReal.top_ne_zero (bernoulliKL_of_zero_left hne ▸ h),
      fun h ↦ by simp [h]⟩
  rcases hp.2.eq_or_lt with rfl | hp1
  · exact ⟨fun h ↦ by_contra fun hne ↦ ENNReal.top_ne_zero (bernoulliKL_of_one_left hne ▸ h),
      fun h ↦ by simp [h]⟩
  have hpIoo : p ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
  rw [bernoulliKL_of_mem_Ioo hpIoo, ENNReal.ofReal_eq_zero]
  refine ⟨fun hle ↦ (TauCeti.DenseGraphLimits.bernoulliRate_eq_zero_iff hpIoo hr).1
    (le_antisymm (by linarith) (TauCeti.DenseGraphLimits.bernoulliRate_nonneg hpIoo hr)),
    fun h ↦ by subst h; simp [TauCeti.DenseGraphLimits.bernoulliRate_self hpIoo]⟩

private theorem measurable_bernoulliRate_uncurry :
    Measurable (Function.uncurry TauCeti.DenseGraphLimits.bernoulliRate) := by
  have heq : Function.uncurry TauCeti.DenseGraphLimits.bernoulliRate = fun z : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (-Real.binEntropy z.2 - z.2 * Real.log z.1 -
        (1 - z.2) * Real.log (1 - z.1)) := by
    ext z; exact TauCeti.DenseGraphLimits.bernoulliRate_def z.1 z.2
  rw [heq]; fun_prop

/-- Joint measurability of `bernoulliKL` on `ℝ × ℝ`. -/
@[fun_prop] theorem measurable_bernoulliKL_uncurry : Measurable (Function.uncurry bernoulliKL) := by
  have heq : Function.uncurry bernoulliKL = fun z : ℝ × ℝ ↦
      if z.2 = z.1 then 0 else if z.1 = 0 ∨ z.1 = 1 then ∞
      else ENNReal.ofReal (2 * TauCeti.DenseGraphLimits.bernoulliRate z.1 z.2) := by
    ext z; exact bernoulliKL_apply z.1 z.2
  rw [heq]
  have hs1 : MeasurableSet {z : ℝ × ℝ | z.2 = z.1} :=
    (isClosed_eq continuous_snd continuous_fst).measurableSet
  have hs2 : MeasurableSet {z : ℝ × ℝ | z.1 = 0 ∨ z.1 = 1} :=
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)).measurableSet
  exact Measurable.ite hs1 measurable_const <| Measurable.ite hs2 measurable_const <|
    ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_bernoulliRate_uncurry)

/-- Measurability of `bernoulliKL p` for fixed `p : ℝ`. -/
@[fun_prop] theorem measurable_bernoulliKL (p : ℝ) : Measurable (bernoulliKL p) :=
  measurable_bernoulliKL_uncurry.comp (measurable_const.prodMk measurable_id)

/-! ### 2. Integral representation of `graphonRateENNReal` and indicator rates -/

/-- Integral representation of `graphonRateENNReal p [U]` as
`(1 / 2) * ∫⁻ z, bernoulliKL p (U z.1 z.2) dλ²`. -/
theorem graphonRateENNReal_eq_half_lintegral_bernoulliKL
    (p : I) (U : Graphon I (volume : Measure I)) :
    graphonRateENNReal p (SeparationQuotient.mk U) =
      (1 / 2 : ℝ≥0∞) * ∫⁻ z : I × I, bernoulliKL (p : ℝ) (U z.1 z.2) ∂(volume.prod volume) := by
  by_cases hp : (p : ℝ) ∈ Set.Ioo 0 1
  · rw [graphonRateENNReal_of_mem_Ioo hp, graphonRateOnSpace_mk,
      TauCeti.DenseGraphLimits.graphonRate_def]
    have hfun : (fun z : I × I ↦ bernoulliKL (p : ℝ) (U z.1 z.2)) =
        fun z : I × I ↦ ENNReal.ofReal (2 * bernoulliRate (p : ℝ) (U z.1 z.2)) :=
      funext fun z ↦ bernoulliKL_of_mem_Ioo hp (U z.1 z.2)
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_bernoulliRate_graphon (p : ℝ) U).const_mul 2)
      (Eventually.of_forall fun z ↦ mul_nonneg two_pos.le
        (bernoulliRate_nonneg hp (U.mem_Icc z.1 z.2)))]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [integral_const_mul, hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  · have hp01 : (p : ℝ) = 0 ∨ (p : ℝ) = 1 := by
      rcases p.2.1.eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      · rcases p.2.2.eq_or_lt with h1 | h1
        · exact Or.inr h1
        · exact absurd ⟨h0, h1⟩ hp
    have hconst_ae : (fun z : I × I ↦ U z.1 z.2) =ᵐ[volume.prod volume] (fun _ ↦ (p : ℝ)) ↔
        dist (SeparationQuotient.mk U : GraphonSpaceI)
          (SeparationQuotient.mk (Graphon.const (volume : Measure I) p)) = 0 := by
      rw [dist_graphonSpace_mk_mk, cutDist_const_right]
      constructor
      · intro hae; refine le_antisymm ?_ (cutNorm_nonneg _ _)
        rw [cutNorm_congr_ae (L := 0) (hae.mono fun z hz ↦ by simp [hz])]; simp
      · intro hnorm
        have hrect0 : (U.toSymmKernel -
            (Graphon.const (volume : Measure I) p).toSymmKernel).rectIntegral
            volume Set.univ Set.univ = 0 := by
          have hle := abs_rectIntegral_le_cutNorm volume
            (U.toSymmKernel - (Graphon.const (volume : Measure I) p).toSymmKernel) Set.univ Set.univ
          rw [hnorm, abs_nonpos_iff] at hle; exact hle
        rw [SymmKernel.rectIntegral_univ_univ] at hrect0
        simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
          Graphon.const_apply] at hrect0
        have hUint : Integrable (fun z : I × I ↦ U z.1 z.2) (volume.prod volume) := by
          simpa only [Graphon.coe_toSymmKernel] using U.toSymmKernel.integrable_uncurry
        rcases hp01 with hp0 | hp1
        · have hae := (integral_eq_zero_iff_of_nonneg_ae
            (Eventually.of_forall fun z : I × I ↦ U.nonneg z.1 z.2) hUint).1
            (by simpa [hp0] using hrect0)
          exact hae.mono fun z hz ↦ by simpa [hp0] using hz
        · have hint0 : ∫ z : I × I, (1 - U z.1 z.2) ∂(volume.prod volume) = 0 := by
            have heq : (∫ z : I × I, (U z.1 z.2 - 1) ∂(volume.prod volume)) = 0 := by
              simpa [hp1] using hrect0
            rw [integral_sub hUint (integrable_const 1), integral_const, probReal_univ,
              one_smul] at heq
            rw [integral_sub (integrable_const 1) hUint, integral_const, probReal_univ, one_smul]
            linarith
          have hae := (integral_eq_zero_iff_of_nonneg_ae
            (Eventually.of_forall fun z : I × I ↦ sub_nonneg.2 (U.le_one z.1 z.2))
            ((integrable_const 1).sub hUint)).1 hint0
          exact hae.mono fun z hz ↦ by simp only [Pi.zero_apply, sub_eq_zero] at hz; rw [hp1, hz]
    rw [graphonRateENNReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    split_ifs with hd
    · rw [lintegral_congr_ae (g := 0) ((hconst_ae.2 hd).mono fun z hz ↦ by simp [hz])]; simp
    · symm; rw [ENNReal.mul_eq_top]; refine Or.inl ⟨by norm_num, ?_⟩; by_contra hnt
      have hmeas : Measurable fun z : I × I ↦ bernoulliKL (p : ℝ) (U z.1 z.2) :=
        (measurable_bernoulliKL (p : ℝ)).comp U.measurable
      have hae_eq : (fun z : I × I ↦ U z.1 z.2) =ᵐ[volume.prod volume] fun _ ↦ (p : ℝ) := by
        refine (ae_lt_top hmeas hnt).mono fun z hz ↦ ?_; by_contra hne
        rcases hp01 with hp0 | hp1
        · exact hz.ne (hp0 ▸ bernoulliKL_of_zero_left (by simpa [hp0] using hne))
        · exact hz.ne (hp1 ▸ bernoulliKL_of_one_left (by simpa [hp1] using hne))
      exact hd (hconst_ae.1 hae_eq)

/-- Weakly isomorphic graphons have the same integrated binary relative entropy
`(1 / 2) * ∫⁻ bernoulliKL p (·) dλ²`. -/
theorem lintegral_bernoulliKL_eq_of_cutDist_eq_zero (p : I)
    {U V : Graphon I (volume : Measure I)} (h : cutDist U V = 0) :
    (1 / 2 : ℝ≥0∞) * ∫⁻ z : I × I, bernoulliKL (p : ℝ) (U z.1 z.2) ∂(volume.prod volume) =
      (1 / 2 : ℝ≥0∞) * ∫⁻ z : I × I, bernoulliKL (p : ℝ) (V z.1 z.2) ∂(volume.prod volume) := by
  rw [← graphonRateENNReal_eq_half_lintegral_bernoulliKL,
    ← graphonRateENNReal_eq_half_lintegral_bernoulliKL,
    (graphonSpace_mk_eq_mk_iff U V).2 h]

/-- Extended-real indicator function `χ_Y`, equal to `0` on `Y` and `∞` on `Yᶜ`. -/
@[expose] def chiSet {X : Type*} (Y : Set X) (x : X) : ℝ≥0∞ := Set.indicator Yᶜ (fun _ ↦ ∞) x

/-- Definitional expansion of `chiSet`. -/
theorem chiSet_def {X : Type*} (Y : Set X) :
    chiSet Y = Set.indicator Yᶜ (fun _ ↦ ∞) := by rfl

/-- Pointwise evaluation of `chiSet`. -/
theorem chiSet_apply {X : Type*} (Y : Set X) (x : X) :
    chiSet Y x = Set.indicator Yᶜ (fun _ ↦ ∞) x := by rfl

/-- Value of `chiSet Y` on a member of `Y`. -/
@[simp] theorem chiSet_of_mem {X : Type*} {Y : Set X} {x : X} (hx : x ∈ Y) :
    chiSet Y x = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx) _

/-- Value of `chiSet Y` outside `Y`. -/
@[simp] theorem chiSet_of_notMem {X : Type*} {Y : Set X} {x : X} (hx : x ∉ Y) :
    chiSet Y x = ∞ := Set.indicator_of_mem (Set.mem_compl hx) _

/-- `chiSet Y` is lower semicontinuous whenever `Y` is closed. -/
theorem lowerSemicontinuous_chiSet {X : Type*} [TopologicalSpace X] {Y : Set X}
    (hY : IsClosed Y) : LowerSemicontinuous (chiSet Y) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  rcases eq_or_ne y ⊤ with rfl | hy
  · convert isOpen_empty; ext x; simp
  · rw [show chiSet Y ⁻¹' Set.Ioi y = Yᶜ by ext x; by_cases hx : x ∈ Y <;> simp [hx, hy.lt_top]]
    exact hY.isOpen_compl

/-- Singleton indicator rate `χ_{x₀} = χ_{ {x₀} }`. -/
@[expose] def chiPoint {X : Type*} (x₀ x : X) : ℝ≥0∞ := chiSet {x₀} x

/-- Definitional expansion of `chiPoint`. -/
theorem chiPoint_def {X : Type*} (x₀ : X) : chiPoint x₀ = chiSet {x₀} := by rfl

/-- Pointwise evaluation of `chiPoint`. -/
theorem chiPoint_apply {X : Type*} (x₀ x : X) : chiPoint x₀ x = chiSet {x₀} x := by rfl

/-- Value of `chiPoint x₀` at `x₀`. -/
@[simp] theorem chiPoint_self {X : Type*} (x₀ : X) : chiPoint x₀ x₀ = 0 :=
  chiSet_of_mem (Set.mem_singleton x₀)

/-- Value of `chiPoint x₀` away from `x₀`. -/
@[simp] theorem chiPoint_of_ne {X : Type*} {x₀ x : X} (hx : x ≠ x₀) : chiPoint x₀ x = ∞ :=
  chiSet_of_notMem (Set.mem_singleton_iff.not.2 hx)

/-- `chiPoint x₀` is lower semicontinuous on any `T1Space`. -/
theorem lowerSemicontinuous_chiPoint {X : Type*} [TopologicalSpace X] [T1Space X] (x₀ : X) :
    LowerSemicontinuous (chiPoint x₀) :=
  lowerSemicontinuous_chiSet (Y := {x₀}) isClosed_singleton

/-! ### 3. Ratio partitions, interval partitions, and equipartitions of `[0, 1]` -/

private def posSupp {k : ℕ} (α : Fin k → ℝ≥0) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦ α i ≠ 0

private theorem posSupp_nonempty {k : ℕ} {α : Fin k → ℝ≥0} (hα : α ≠ 0) :
    (posSupp α).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hα (funext fun i ↦ by_contra fun hi ↦
    Finset.notMem_empty i (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))

private def lastPosIdx {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) : Fin k :=
  (posSupp α).max' (posSupp_nonempty hα)

private theorem ne_zero_lastPosIdx {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) :
    α (lastPosIdx α hα) ≠ 0 :=
  (Finset.mem_filter.1 (Finset.max'_mem (posSupp α) (posSupp_nonempty hα))).2

private theorem eq_zero_of_lastPosIdx_lt {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) {j : Fin k}
    (hj : lastPosIdx α hα < j) : α j = 0 :=
  by_contra fun hne ↦ not_lt_of_ge
    (Finset.le_max' (posSupp α) j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)) hj

private theorem sum_coe_pos {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) :
    0 < ∑ j : Fin k, (α j : ℝ) :=
  lt_of_lt_of_le (NNReal.coe_pos.2 (lt_of_le_of_ne zero_le (ne_zero_lastPosIdx α hα).symm))
    (Finset.single_le_sum (fun j _ ↦ (α j).coe_nonneg) (Finset.mem_univ _))

/-- The set of ordered measurable partitions of `[0, 1]` whose `i`-th part has Lebesgue measure
`α_i / ‖α‖₁`. -/
def RatioPartition {k : ℕ} (α : Fin k → ℝ≥0) : Set (OrderedPartition I (Fin k)) :=
  {A | ∀ i : Fin k, volume (A.parts i) = (α i : ℝ≥0∞) / ∑ j : Fin k, (α j : ℝ≥0∞)}

/-- Definitional expansion of `RatioPartition`. -/
theorem ratioPartition_def {k : ℕ} (α : Fin k → ℝ≥0) :
    RatioPartition α = {A : OrderedPartition I (Fin k) |
      ∀ i : Fin k, volume (A.parts i) = (α i : ℝ≥0∞) / ∑ j : Fin k, (α j : ℝ≥0∞)} := by rfl

/-- Membership characterization of `RatioPartition`. -/
@[simp] theorem mem_ratioPartition_iff {k : ℕ} (α : Fin k → ℝ≥0)
    (A : OrderedPartition I (Fin k)) :
    A ∈ RatioPartition α ↔
      ∀ i : Fin k, volume (A.parts i) = (α i : ℝ≥0∞) / ∑ j : Fin k, (α j : ℝ≥0∞) := by rfl

/-- Real-division form of membership in `RatioPartition α` when `α ≠ 0`. -/
theorem mem_ratioPartition_iff_ofReal {k : ℕ} {α : Fin k → ℝ≥0} (hα : α ≠ 0)
    (A : OrderedPartition I (Fin k)) :
    A ∈ RatioPartition α ↔
      ∀ i : Fin k, volume (A.parts i) = ENNReal.ofReal ((α i : ℝ) / ∑ j : Fin k, (α j : ℝ)) := by
  have hcoe : ∀ i : Fin k, ENNReal.ofReal ((α i : ℝ) / ∑ j : Fin k, (α j : ℝ)) =
      (α i : ℝ≥0∞) / ∑ j : Fin k, (α j : ℝ≥0∞) := fun i ↦ by
    rw [ENNReal.ofReal_div_of_pos (sum_coe_pos α hα), ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (α j).coe_nonneg]
    simp_rw [ENNReal.ofReal_coe_nnreal]
  simp_rw [mem_ratioPartition_iff, hcoe]

private def leftEnd {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (i : Fin k) : I :=
  ⟨(∑ j ∈ Finset.univ.filter (· < i), (α j : ℝ)) / ∑ j : Fin k, (α j : ℝ),
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (sum_coe_pos α hα).le,
      (div_le_one (sum_coe_pos α hα)).2 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        NNReal.coe_nonneg _)⟩⟩

private def rightEnd {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (i : Fin k) : I :=
  ⟨(∑ j ∈ Finset.univ.filter (· ≤ i), (α j : ℝ)) / ∑ j : Fin k, (α j : ℝ),
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _) (sum_coe_pos α hα).le,
      (div_le_one (sum_coe_pos α hα)).2 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        NNReal.coe_nonneg _)⟩⟩

private theorem rightEnd_sub_leftEnd {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (i : Fin k) :
    (rightEnd α hα i : ℝ) - (leftEnd α hα i : ℝ) = (α i : ℝ) / ∑ j : Fin k, (α j : ℝ) := by
  have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  dsimp only [rightEnd, leftEnd]
  rw [hfilt, Finset.sum_insert (by simp), add_div, add_sub_cancel_right]

private theorem rightEnd_le_leftEnd {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) {i j : Fin k}
    (hij : i < j) : rightEnd α hα i ≤ leftEnd α hα j :=
  Subtype.coe_le_coe.1 <| div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ Finset.mem_filter.2 ⟨Finset.mem_univ m, (Finset.mem_filter.1 hm).2.trans_lt hij⟩)
      fun _ _ _ ↦ NNReal.coe_nonneg _)
    (sum_coe_pos α hα).le

private theorem rightEnd_lastPosIdx {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) :
    rightEnd α hα (lastPosIdx α hα) = 1 := by
  ext; dsimp only [rightEnd, Set.Icc.coe_one]
  have hsum : ∑ j ∈ Finset.univ.filter (· ≤ lastPosIdx α hα), (α j : ℝ) =
      ∑ j : Fin k, (α j : ℝ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
    simp [eq_zero_of_lastPosIdx_lt α hα hj]
  rw [hsum, div_self (sum_coe_pos α hα).ne']

private theorem intervalPartition_parts_empty_of_zero {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0)
    {i : Fin k} (hi : α i = 0) :
    (if i = lastPosIdx α hα then Set.Icc (leftEnd α hα i) 1
      else Set.Ico (leftEnd α hα i) (rightEnd α hα i)) = ∅ := by
  have hne : i ≠ lastPosIdx α hα := fun h ↦ ne_zero_lastPosIdx α hα (h ▸ hi)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Set.Ico_eq_empty_iff, not_lt]
  refine Subtype.coe_le_coe.1 ?_
  have h := rightEnd_sub_leftEnd α hα i
  rw [hi, NNReal.coe_zero, zero_div, sub_eq_zero] at h; exact h.le

/-- Consecutive-interval partition `(I^α_0, ..., I^α_{k-1})` of `[0, 1]` with lengths
`α_i / ‖α‖₁`, closing the last positive-weight interval at `1`. -/
def intervalPartition {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) : OrderedPartition I (Fin k) where
  parts i := if i = lastPosIdx α hα then Set.Icc (leftEnd α hα i) 1
    else Set.Ico (leftEnd α hα i) (rightEnd α hα i)
  measurable i := by split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  pairwiseDisjoint := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    rcases lt_trichotomy i (lastPosIdx α hα) with hil | rfl | hli
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hil.ne]
      refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
      have hle : leftEnd α hα j ≤ x := by split_ifs at hxj <;> exact hxj.1
      exact not_le_of_gt (hxi.2.trans_le (rightEnd_le_leftEnd α hα hlt)) hle
    · rw [intervalPartition_parts_empty_of_zero α hα (eq_zero_of_lastPosIdx_lt α hα hlt)]
      exact disjoint_bot_right
    · rw [intervalPartition_parts_empty_of_zero α hα (eq_zero_of_lastPosIdx_lt α hα hli)]
      exact disjoint_bot_left
  iUnion_eq := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ α i ≠ 0 ∧ leftEnd α hα i ≤ x
    have hSne : S.Nonempty := by
      let i₀ : Fin k := (posSupp α).min' (posSupp_nonempty hα)
      have hi₀ : α i₀ ≠ 0 :=
        (Finset.mem_filter.1 (Finset.min'_mem (posSupp α) (posSupp_nonempty hα))).2
      have hle : leftEnd α hα i₀ = 0 := Subtype.ext <| by
        dsimp only [leftEnd, Set.Icc.coe_zero]
        rw [Finset.sum_eq_zero fun j hj ↦ by_contra fun hnz ↦ not_lt_of_ge
          (Finset.min'_le (posSupp α) j
            (Finset.mem_filter.2 ⟨Finset.mem_univ j, NNReal.coe_ne_zero.1 hnz⟩))
          (Finset.mem_filter.1 hj).2, zero_div]
      exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀, hle.symm ▸ x.2.1⟩⟩
    let i := S.max' hSne
    have hi_mem := Finset.mem_filter.1 (Finset.max'_mem S hSne)
    refine ⟨i, ?_⟩
    by_cases hil : i = lastPosIdx α hα
    · simp only [hil, ↓reduceIte, Set.mem_Icc]; exact ⟨hil ▸ hi_mem.2.2, x.2.2⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hil, Set.mem_Ico]
      refine ⟨hi_mem.2.2, ?_⟩
      have hi_lt : i < lastPosIdx α hα := lt_of_le_of_ne (Finset.le_max' (posSupp α) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_mem.2.1⟩)) hil
      let T : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ i < j ∧ α j ≠ 0
      have hTne : T.Nonempty := ⟨lastPosIdx α hα,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi_lt, ne_zero_lastPosIdx α hα⟩⟩
      let j := T.min' hTne
      have hj_mem := Finset.mem_filter.1 (Finset.min'_mem T hTne)
      have hx_lt : x < leftEnd α hα j := by_contra fun hnot ↦ not_lt_of_ge
        (Finset.le_max' S j
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_mem.2.2, not_lt.1 hnot⟩)) hj_mem.2.1
      have hsame : leftEnd α hα j = rightEnd α hα i := Subtype.ext <| by
        dsimp only [leftEnd, rightEnd]; congr 1
        refine (Finset.sum_subset (fun m hm ↦ Finset.mem_filter.2
          ⟨Finset.mem_univ m, (Finset.mem_filter.1 hm).2.trans_lt hj_mem.2.1⟩)
          fun m hm hnot ↦ ?_).symm
        have hm1 : i < m := by simpa [Finset.mem_filter, not_le] using hnot
        exact by_contra fun hnz ↦ not_lt_of_ge (Finset.min'_le T m
          (Finset.mem_filter.2 ⟨Finset.mem_univ m, hm1, NNReal.coe_ne_zero.1 hnz⟩))
          (Finset.mem_filter.1 hm).2
      exact hsame ▸ hx_lt

/-- When `α i = 0`, the `i`-th part of `intervalPartition α hα` is empty. -/
@[simp] theorem intervalPartition_parts_eq_empty_of_zero {k : ℕ} {α : Fin k → ℝ≥0}
    (hα : α ≠ 0) {i : Fin k} (hi : α i = 0) : (intervalPartition α hα).parts i = ∅ :=
  intervalPartition_parts_empty_of_zero α hα hi

/-- Real-valued Lebesgue measure of each part of `intervalPartition α hα`. -/
theorem volume_intervalPartition_ofReal {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (i : Fin k) :
    volume ((intervalPartition α hα).parts i) =
      ENNReal.ofReal ((α i : ℝ) / ∑ j : Fin k, (α j : ℝ)) := by
  dsimp only [intervalPartition]; split_ifs with hil
  · rw [hil, _root_.unitInterval.volume_Icc, Set.Icc.coe_one,
      ← show (rightEnd α hα (lastPosIdx α hα) : ℝ) = 1 from
        congrArg Subtype.val (rightEnd_lastPosIdx α hα), rightEnd_sub_leftEnd]
  · rw [_root_.unitInterval.volume_Ico, rightEnd_sub_leftEnd]

/-- Extended-nonnegative-real Lebesgue measure of each part of `intervalPartition α hα`. -/
@[simp] theorem volume_intervalPartition {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (i : Fin k) :
    volume ((intervalPartition α hα).parts i) = (α i : ℝ≥0∞) / ∑ j : Fin k, (α j : ℝ≥0∞) := by
  rw [volume_intervalPartition_ofReal, ENNReal.ofReal_div_of_pos (sum_coe_pos α hα),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (α j).coe_nonneg]
  simp_rw [ENNReal.ofReal_coe_nnreal]

/-- `intervalPartition α hα` belongs to `RatioPartition α`. -/
theorem intervalPartition_mem_ratioPartition {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) :
    intervalPartition α hα ∈ RatioPartition α := volume_intervalPartition α hα

private theorem smul_ne_zero_of_pos {k : ℕ} {c : ℝ≥0} (hc : 0 < c) {α : Fin k → ℝ≥0}
    (hα : α ≠ 0) : c • α ≠ 0 := fun h ↦ hα (funext fun i ↦ by
  have hi : c * α i = 0 := congrFun h i
  exact (mul_eq_zero.1 hi).resolve_left hc.ne')

private theorem posSupp_smul {k : ℕ} {c : ℝ≥0} (hc : 0 < c) (α : Fin k → ℝ≥0) :
    posSupp (c • α) = posSupp α := by
  ext i; simp [posSupp, hc.ne']

private theorem lastPosIdx_smul {k : ℕ} {c : ℝ≥0} (hc : 0 < c) (α : Fin k → ℝ≥0) (hα : α ≠ 0) :
    lastPosIdx (c • α) (smul_ne_zero_of_pos hc hα) = lastPosIdx α hα := by
  simp only [lastPosIdx, posSupp_smul hc]

private theorem leftEnd_smul {k : ℕ} {c : ℝ≥0} (hc : 0 < c) (α : Fin k → ℝ≥0) (hα : α ≠ 0)
    (i : Fin k) : leftEnd (c • α) (smul_ne_zero_of_pos hc hα) i = leftEnd α hα i := by
  ext; dsimp only [leftEnd]
  have h1 : ∀ s : Finset (Fin k), ∑ j ∈ s, ((c • α) j : ℝ) = (c : ℝ) * ∑ j ∈ s, (α j : ℝ) :=
    fun s ↦ by simp_rw [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum]
  rw [h1, h1, mul_div_mul_left _ _ (NNReal.coe_pos.2 hc).ne']

private theorem rightEnd_smul {k : ℕ} {c : ℝ≥0} (hc : 0 < c) (α : Fin k → ℝ≥0) (hα : α ≠ 0)
    (i : Fin k) : rightEnd (c • α) (smul_ne_zero_of_pos hc hα) i = rightEnd α hα i := by
  ext; dsimp only [rightEnd]
  have h1 : ∀ s : Finset (Fin k), ∑ j ∈ s, ((c • α) j : ℝ) = (c : ℝ) * ∑ j ∈ s, (α j : ℝ) :=
    fun s ↦ by simp_rw [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum]
  rw [h1, h1, mul_div_mul_left _ _ (NNReal.coe_pos.2 hc).ne']

/-- Multiplying `α` by a positive scalar leaves `intervalPartition` unchanged. -/
theorem intervalPartition_smul {k : ℕ} {c : ℝ≥0} (hc : 0 < c) (α : Fin k → ℝ≥0) (hα : α ≠ 0)
    {hca : c • α ≠ 0} : intervalPartition (c • α) hca = intervalPartition α hα := by
  refine MeasureTheory.OrderedPartition.ext fun i ↦ ?_
  dsimp only [intervalPartition]
  rw [lastPosIdx_smul hc α hα, leftEnd_smul hc α hα, rightEnd_smul hc α hα]

/-- The `n`-fold equipartition `(I^n_0, ..., I^n_{n-1})` of `[0, 1]` via `cellIdx n`. -/
def equipPartition (n : ℕ) (hn : 0 < n) : OrderedPartition I (Fin n) where
  parts i := cellIdx n ⁻¹' {(i : ℕ)}
  measurable i := measurableSet_preimage_cellIdx n i
  pairwiseDisjoint i j hij := Set.disjoint_left.2 fun x hxi hxj ↦ hij (Fin.ext (by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hxi hxj; exact hxi.symm.trans hxj))
  iUnion_eq := by
    ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]; exact ⟨⟨cellIdx n x, cellIdx_lt hn x⟩, rfl⟩

/-- The parts of `equipPartition n hn` are the `cellIdx n` fibres. -/
theorem equipPartition_parts (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (equipPartition n hn).parts i = cellIdx n ⁻¹' {(i : ℕ)} := by rfl

/-- Each part of `equipPartition n hn` has Lebesgue measure `1 / n`. -/
@[simp] theorem volume_equipPartition (n : ℕ) (hn : 0 < n) (i : Fin n) :
    volume ((equipPartition n hn).parts i) = (n : ℝ≥0∞)⁻¹ := by
  rw [equipPartition_parts, volume_preimage_cellIdx i.isLt]

/-- `equipPartition n hn` coincides with `intervalPartition` for the constant weight vector `1`. -/
theorem equipPartition_eq_intervalPartition (n : ℕ) (hn : 0 < n) :
    equipPartition n hn = intervalPartition (fun _ : Fin n ↦ (1 : ℝ≥0))
      (fun h ↦ by simpa using congrFun h ⟨0, hn⟩) := by
  let α : Fin n → ℝ≥0 := fun _ ↦ 1
  have hα : α ≠ 0 := fun h ↦ by simpa [α] using congrFun h ⟨0, hn⟩
  have hlast : lastPosIdx α hα = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    le_antisymm (Finset.max'_le _ _ _ fun j _ ↦ Nat.le_sub_one_of_lt j.isLt)
      (Finset.le_max' (posSupp α) _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [α]⟩))
  have hsum : ∑ j : Fin n, (α j : ℝ) = n := by simp [α]
  have hleft : ∀ i : Fin n, (leftEnd α hα i : ℝ) = (i : ℝ) / n := fun i ↦ by
    dsimp only [leftEnd]; rw [hsum]
    rw [show Finset.univ.filter (· < i) = Finset.Iio i by ext; simp]
    simp [α, Fin.card_Iio]
  have hright : ∀ i : Fin n, (rightEnd α hα i : ℝ) = ((i : ℝ) + 1) / n := fun i ↦ by
    have h := rightEnd_sub_leftEnd α hα i
    rw [hsum, hleft i] at h; simp only [α, NNReal.coe_one] at h; linarith [add_div (i : ℝ) 1 n]
  ext i x; simp only [equipPartition_parts, Set.mem_preimage, Set.mem_singleton_iff]
  dsimp only [intervalPartition]
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · have hi_eq : (i : ℕ) = n - 1 := congrArg Fin.val hi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hi.trans hlast.symm) h, Set.mem_Icc,
      ← Subtype.coe_le_coe, ← Subtype.coe_le_coe, hleft i, Set.Icc.coe_one, hi_eq,
      cellIdx_eq_sub_one_iff hn x, Nat.cast_sub hn, Nat.cast_one]
    exact ⟨fun h ↦ ⟨h, x.2.2⟩, fun h ↦ h.1⟩
  · have hlt : (i : ℕ) + 1 < n := by
      have : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h); have := i.isLt; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h fun h' ↦ hi (h'.trans hlast), Set.mem_Ico,
      ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe, hleft i, hright i,
      cellIdx_eq_iff_of_succ_lt hlt x]

/-! ### 4. `k`-step graphons and rate functionals `J_{α,p}` and `R_p` -/

/-- A graphon `W` on `(I, volume)` is a `k`-step graphon on `(A, p)` if `p` is symmetric, each
part `A.parts i` has positive measure, and `W x y = p i j` for all `x ∈ A.parts i, y ∈ A.parts j`.
-/
def IsKStepGraphon {k : ℕ} (W : Graphon I (volume : Measure I))
    (A : OrderedPartition I (Fin k)) (p : Fin k → Fin k → I) : Prop :=
  (∀ i j : Fin k, p i j = p j i) ∧ (∀ i : Fin k, 0 < volume (A.parts i)) ∧
    (∀ (i j : Fin k) (x y : I), x ∈ A.parts i → y ∈ A.parts j → W x y = (p i j : ℝ))

/-- Definitional expansion of `IsKStepGraphon`. -/
theorem isKStepGraphon_def {k : ℕ} (W : Graphon I (volume : Measure I))
    (A : OrderedPartition I (Fin k)) (p : Fin k → Fin k → I) :
    IsKStepGraphon W A p = ((∀ i j : Fin k, p i j = p j i) ∧ (∀ i : Fin k, 0 < volume (A.parts i)) ∧
      (∀ (i j : Fin k) (x y : I), x ∈ A.parts i → y ∈ A.parts j → W x y = (p i j : ℝ))) := by rfl

/-- Characterization of `IsKStepGraphon`. -/
@[simp] theorem isKStepGraphon_iff {k : ℕ} (W : Graphon I (volume : Measure I))
    (A : OrderedPartition I (Fin k)) (p : Fin k → Fin k → I) :
    IsKStepGraphon W A p ↔ (∀ i j : Fin k, p i j = p j i) ∧ (∀ i : Fin k, 0 < volume (A.parts i)) ∧
      (∀ (i j : Fin k) (x y : I), x ∈ A.parts i → y ∈ A.parts j → W x y = (p i j : ℝ)) := by rfl

/-- Symmetry of the matrix `p` from `IsKStepGraphon`. -/
theorem IsKStepGraphon.symm {k : ℕ} {W : Graphon I (volume : Measure I)}
    {A : OrderedPartition I (Fin k)} {p : Fin k → Fin k → I}
    (h : IsKStepGraphon W A p) (i j : Fin k) : p i j = p j i := h.1 i j

/-- Positivity of part measures from `IsKStepGraphon`. -/
theorem IsKStepGraphon.volume_pos {k : ℕ} {W : Graphon I (volume : Measure I)}
    {A : OrderedPartition I (Fin k)} {p : Fin k → Fin k → I}
    (h : IsKStepGraphon W A p) (i : Fin k) : 0 < volume (A.parts i) := h.2.1 i

/-- Block constancy of `W` from `IsKStepGraphon`. -/
theorem IsKStepGraphon.apply_of_mem {k : ℕ} {W : Graphon I (volume : Measure I)}
    {A : OrderedPartition I (Fin k)} {p : Fin k → Fin k → I}
    (h : IsKStepGraphon W A p) {i j : Fin k} {x y : I}
    (hx : x ∈ A.parts i) (hy : y ∈ A.parts j) : W x y = (p i j : ℝ) := h.2.2 i j x y hx hy

/-- Canonical `k`-step graphon built from an ordered partition `A` and symmetric matrix `p`. -/
def stepGraphonOfPartition {k : ℕ} (A : OrderedPartition I (Fin k)) (p : Fin k → Fin k → I)
    (hp : ∀ i j : Fin k, p i j = p j i) : Graphon I (volume : Measure I) where
  toFun x y := (p (A.partOf x) (A.partOf y) : ℝ)
  symm' x y := congrArg Subtype.val (hp (A.partOf x) (A.partOf y))
  meas' := (measurable_of_countable fun q : Fin k × Fin k ↦ (p q.1 q.2 : ℝ)).comp
    ((A.measurable_partOf.comp measurable_fst).prodMk (A.measurable_partOf.comp measurable_snd))
  bdd' := ⟨1, fun x y ↦ by rw [abs_of_nonneg (p _ _).2.1]; exact (p _ _).2.2⟩
  mem01' x y := (p (A.partOf x) (A.partOf y)).2

/-- Pointwise evaluation of `stepGraphonOfPartition`. -/
@[simp] theorem stepGraphonOfPartition_apply {k : ℕ} (A : OrderedPartition I (Fin k))
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i) (x y : I) :
    stepGraphonOfPartition A p hp x y = (p (A.partOf x) (A.partOf y) : ℝ) := by rfl

/-- Block evaluation of `stepGraphonOfPartition`. -/
theorem stepGraphonOfPartition_apply_of_mem {k : ℕ} (A : OrderedPartition I (Fin k))
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i) {i j : Fin k} {x y : I}
    (hx : x ∈ A.parts i) (hy : y ∈ A.parts j) :
    stepGraphonOfPartition A p hp x y = (p i j : ℝ) := by
  rw [stepGraphonOfPartition_apply, (A.partOf_eq_iff x i).2 hx, (A.partOf_eq_iff y j).2 hy]

/-- `stepGraphonOfPartition A p hp` satisfies `IsKStepGraphon` when every part is non-null. -/
theorem isKStepGraphon_stepGraphonOfPartition {k : ℕ} (A : OrderedPartition I (Fin k))
    (p : Fin k → Fin k → I) (hp : ∀ i j : Fin k, p i j = p j i)
    (hpos : ∀ i : Fin k, 0 < volume (A.parts i)) :
    IsKStepGraphon (stepGraphonOfPartition A p hp) A p :=
  ⟨hp, hpos, fun _ _ _ _ hx hy ↦ stepGraphonOfPartition_apply_of_mem A p hp hx hy⟩

/-- Any `IsKStepGraphon W A p` equals `stepGraphonOfPartition A p h.symm`. -/
theorem IsKStepGraphon.eq_stepGraphonOfPartition {k : ℕ} {W : Graphon I (volume : Measure I)}
    {A : OrderedPartition I (Fin k)} {p : Fin k → Fin k → I} (h : IsKStepGraphon W A p) :
    W = stepGraphonOfPartition A p h.symm := by
  ext x y; rw [h.apply_of_mem (A.mem_parts_partOf x) (A.mem_parts_partOf y),
    stepGraphonOfPartition_apply_of_mem A p h.symm (A.mem_parts_partOf x) (A.mem_parts_partOf y)]

/-- Every `k`-step matrix on `equipPartition n hn` realizes `IsKStepGraphon`. -/
theorem isKStepGraphon_equipPartition {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n → I)
    (hp : ∀ i j : Fin n, p i j = p j i) :
    IsKStepGraphon (stepGraphonOfPartition (equipPartition n hn) p hp)
      (equipPartition n hn) p :=
  isKStepGraphon_stepGraphonOfPartition _ p hp fun i ↦ by
    rw [volume_equipPartition]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)

/-- Non-vacuity witness: there exists a `2`-step graphon separating diagonal `0` and off-diagonal
`1` entries. -/
theorem exists_isKStepGraphon_nonconstant :
    ∃ (W : Graphon I (volume : Measure I)) (A : OrderedPartition I (Fin 2))
      (p : Fin 2 → Fin 2 → I), IsKStepGraphon W A p ∧ p 0 0 ≠ p 0 1 := by
  let p : Fin 2 → Fin 2 → I := fun i j ↦ if i = j then 0 else 1
  have hp : ∀ i j : Fin 2, p i j = p j i := fun i j ↦ by
    by_cases hij : i = j <;> simp [p, hij, Ne.symm]
  exact ⟨stepGraphonOfPartition (equipPartition 2 (by decide)) p hp, equipPartition 2 (by decide),
    p, isKStepGraphon_equipPartition (by decide) p hp, by simp [p]⟩

/-- The fixed-ratio block-model rate function `J_{α,p}(U)`. -/
def stepMatrixRate {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (p : Fin k → Fin k → I)
    (U : GraphonSpaceI) : ℝ≥0∞ :=
  ⨅ V ∈ {V : Graphon I (volume : Measure I) | (SeparationQuotient.mk V : GraphonSpaceI) = U},
    (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
      ∫⁻ z in (intervalPartition α hα).parts i ×ˢ (intervalPartition α hα).parts j,
        bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)

/-- Definitional expansion of `stepMatrixRate`. -/
theorem stepMatrixRate_def {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0) (p : Fin k → Fin k → I)
    (U : GraphonSpaceI) :
    stepMatrixRate α hα p U =
      ⨅ V ∈ {V : Graphon I (volume : Measure I) | (SeparationQuotient.mk V : GraphonSpaceI) = U},
        (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
          ∫⁻ z in (intervalPartition α hα).parts i ×ˢ (intervalPartition α hα).parts j,
            bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) := by rfl

/-- Any representative `V` of `U` bounds `stepMatrixRate α hα p U` above. -/
theorem stepMatrixRate_le_of_mk_eq {k : ℕ} (α : Fin k → ℝ≥0) (hα : α ≠ 0)
    (p : Fin k → Fin k → I) {U : GraphonSpaceI} {V : Graphon I (volume : Measure I)}
    (hV : (SeparationQuotient.mk V : GraphonSpaceI) = U) :
    stepMatrixRate α hα p U ≤ (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
      ∫⁻ z in (intervalPartition α hα).parts i ×ˢ (intervalPartition α hα).parts j,
        bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) := iInf₂_le V hV

/-- Lower-bound characterization for `stepMatrixRate α hα p U`. -/
theorem le_stepMatrixRate_iff {k : ℕ} {a : ℝ≥0∞} {α : Fin k → ℝ≥0} {hα : α ≠ 0}
    {p : Fin k → Fin k → I} {U : GraphonSpaceI} :
    a ≤ stepMatrixRate α hα p U ↔ ∀ V : Graphon I (volume : Measure I),
      (SeparationQuotient.mk V : GraphonSpaceI) = U →
      a ≤ (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, ∑ j : Fin k,
        ∫⁻ z in (intervalPartition α hα).parts i ×ˢ (intervalPartition α hα).parts j,
          bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume) := by
  simp only [stepMatrixRate_def, le_iInf_iff, Set.mem_ofPred_eq]

/-- Positive scalar invariance of `stepMatrixRate`: `J_{c α, p} = J_{α, p}` for `c > 0`. -/
theorem stepMatrixRate_smul {k : ℕ} {c : ℝ≥0} (hc : 0 < c) (α : Fin k → ℝ≥0) (hα : α ≠ 0)
    {hca : c • α ≠ 0} (p : Fin k → Fin k → I) (U : GraphonSpaceI) :
    stepMatrixRate (c • α) hca p U = stepMatrixRate α hα p U := by
  simp_rw [stepMatrixRate_def, intervalPartition_smul hc α hα]

/-- For `k = 1`, `stepMatrixRate α hα p U` coincides with `graphonRateENNReal (p 0 0) U`. -/
theorem stepMatrixRate_one_eq_graphonRate (α : Fin 1 → ℝ≥0) (hα : α ≠ 0)
    (p : Fin 1 → Fin 1 → I) (U : GraphonSpaceI) :
    stepMatrixRate α hα p U = graphonRateENNReal (p 0 0) U := by
  have huniv : (intervalPartition α hα).parts 0 = Set.univ := Set.eq_univ_iff_forall.2 fun x ↦ by
    obtain ⟨i, hi⟩ := (intervalPartition α hα).exists_mem x; rwa [Subsingleton.elim i 0] at hi
  have hterm : ∀ V : Graphon I (volume : Measure I), ((1 / 2 : ℝ≥0∞) * ∑ i : Fin 1, ∑ j : Fin 1,
        ∫⁻ z in (intervalPartition α hα).parts i ×ˢ (intervalPartition α hα).parts j,
          bernoulliKL (p i j : ℝ) (V z.1 z.2) ∂(volume.prod volume)) =
      graphonRateENNReal (p 0 0) (SeparationQuotient.mk V) := fun V ↦ by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, huniv, Set.univ_prod_univ, Measure.restrict_univ,
      graphonRateENNReal_eq_half_lintegral_bernoulliKL]
  obtain ⟨U₀, rfl⟩ := SeparationQuotient.surjective_mk U
  refine le_antisymm ((stepMatrixRate_le_of_mk_eq α hα p rfl).trans_eq (hterm U₀)) ?_
  rw [le_stepMatrixRate_iff]; intro V hV; rw [hterm V, hV]

/-- The step-graphon rate function `R_p(U)`, minimizing `J_{α,p}(U)` over the probability simplex
`{α : Fin k → ℝ≥0 | ∑ i, α i = 1}`. -/
def stepRate {k : ℕ} (_hk : 0 < k) (p : Fin k → Fin k → I) (U : GraphonSpaceI) : ℝ≥0∞ :=
  ⨅ α : {α : Fin k → ℝ≥0 // ∑ i : Fin k, α i = 1},
    stepMatrixRate α.1 (fun h ↦ by have h1 := α.2; simp [h] at h1) p U

/-- Definitional expansion of `stepRate`. -/
theorem stepRate_def {k : ℕ} (hk : 0 < k) (p : Fin k → Fin k → I) (U : GraphonSpaceI) :
    stepRate hk p U = ⨅ α : {α : Fin k → ℝ≥0 // ∑ i : Fin k, α i = 1},
      stepMatrixRate α.1 (fun h ↦ by have h1 := α.2; simp [h] at h1) p U := by rfl

/-- Any simplex vector `α` yields `stepRate hk p U ≤ stepMatrixRate α hα p U`. -/
theorem stepRate_le_of_sum_eq_one {k : ℕ} (hk : 0 < k) (p : Fin k → Fin k → I)
    (U : GraphonSpaceI) {α : Fin k → ℝ≥0} (hsum : ∑ i : Fin k, α i = 1) :
    stepRate hk p U ≤ stepMatrixRate α (fun h ↦ by simp [h] at hsum) p U :=
  iInf_le (fun β : {β : Fin k → ℝ≥0 // ∑ i, β i = 1} ↦
    stepMatrixRate β.1 (fun h ↦ by have h1 := β.2; simp [h] at h1) p U) ⟨α, hsum⟩

/-- Lower-bound characterization for `stepRate hk p U`. -/
theorem le_stepRate_iff {k : ℕ} {a : ℝ≥0∞} {hk : 0 < k} {p : Fin k → Fin k → I}
    {U : GraphonSpaceI} :
    a ≤ stepRate hk p U ↔ ∀ (α : Fin k → ℝ≥0) (hsum : ∑ i : Fin k, α i = 1),
      a ≤ stepMatrixRate α (fun h ↦ by simp [h] at hsum) p U := by
  simp only [stepRate_def, le_iInf_iff, Subtype.forall]

/-- Minimizing `stepMatrixRate` over the simplex agrees with minimizing over all nonzero vectors
`α : Fin k → ℝ≥0`. -/
theorem stepRate_eq_iInf_ne_zero {k : ℕ} (hk : 0 < k) (p : Fin k → Fin k → I) (U : GraphonSpaceI) :
    stepRate hk p U = ⨅ α : {α : Fin k → ℝ≥0 // α ≠ 0}, stepMatrixRate α.1 α.2 p U := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨α, hα⟩ ↦ ?_
    have hs_pos : (0 : ℝ≥0) < ∑ j : Fin k, α j := by
      rw [← NNReal.coe_pos, NNReal.coe_sum]; exact sum_coe_pos α hα
    let c : ℝ≥0 := (∑ j : Fin k, α j)⁻¹
    have hc : 0 < c := inv_pos.2 hs_pos
    have hsum : ∑ i : Fin k, (c • α) i = 1 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, c, inv_mul_cancel₀ hs_pos.ne']
    exact (stepRate_le_of_sum_eq_one hk p U hsum).trans_eq (stepMatrixRate_smul hc α hα p U)
  · refine le_stepRate_iff.2 fun α hsum ↦ iInf_le (fun β : {β : Fin k → ℝ≥0 // β ≠ 0} ↦
      stepMatrixRate β.1 β.2 p U) ⟨α, fun h ↦ by simp [h] at hsum⟩

/-- For `k = 1`, `stepRate` reduces to `graphonRateENNReal (p 0 0)`. -/
theorem stepRate_one_eq_graphonRate (p : Fin 1 → Fin 1 → I) (U : GraphonSpaceI) :
    stepRate zero_lt_one p U = graphonRateENNReal (p 0 0) U :=
  le_antisymm ((stepRate_le_of_sum_eq_one zero_lt_one p U
      (by simp : ∑ _ : Fin 1, (1 : ℝ≥0) = 1)).trans_eq (stepMatrixRate_one_eq_graphonRate _ _ p U))
    (le_stepRate_iff.2 fun α _ ↦ by rw [stepMatrixRate_one_eq_graphonRate])

/-! ### 5. Stochastic block models `\mathbb{P}_{a, p}` and Borgs–Chayes–Gaudio–Petti–Sen LDP -/

/-- The consecutive-interval block assignment `Fin (∑ i, a i) → Fin k` with block `i` of size
`a i`. -/
def sbmBlockOf {k : ℕ} (a : Fin k → ℕ) (x : Fin (∑ i : Fin k, a i)) : Fin k :=
  (finSigmaFinEquiv.symm x).1

/-- Definitional expansion of `sbmBlockOf`. -/
theorem sbmBlockOf_def {k : ℕ} (a : Fin k → ℕ) :
    sbmBlockOf a = fun x ↦ (finSigmaFinEquiv.symm x).1 := by rfl

/-- Evaluating `sbmBlockOf a` on the lexicographic block embedding `finSigmaFinEquiv`. -/
@[simp] theorem sbmBlockOf_finSigmaFinEquiv {k : ℕ} (a : Fin k → ℕ) (i : Fin k)
    (t : Fin (a i)) : sbmBlockOf a (finSigmaFinEquiv ⟨i, t⟩) = i := by simp [sbmBlockOf]

/-- Block `i` under `sbmBlockOf a` has cardinality `a i`. -/
theorem sbmBlockOf_preimage_card {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    (Finset.univ.filter fun x : Fin (∑ j, a j) ↦ sbmBlockOf a x = i).card = a i := by
  have heq : (Finset.univ.filter fun x : Fin (∑ j, a j) ↦ sbmBlockOf a x = i) =
      Finset.univ.image fun t : Fin (a i) ↦ finSigmaFinEquiv ⟨i, t⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hx ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ sbmBlockOf_finSigmaFinEquiv a i t⟩
    rcases h : finSigmaFinEquiv.symm x with ⟨j, s⟩
    obtain rfl : j = i := by simpa [sbmBlockOf, h] using hx
    exact ⟨s, by simpa [h] using finSigmaFinEquiv.apply_symm_apply x⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (by
    simpa using congrArg (fun q : (j : Fin k) × Fin (a j) ↦ (q.2 : ℕ))
      (finSigmaFinEquiv.injective h)), Finset.card_fin]

/-- For `k = 1`, `sbmBlockOf a x` is constantly `0`. -/
@[simp] theorem sbmBlockOf_fin_one (a : Fin 1 → ℕ) (x : Fin (∑ i : Fin 1, a i)) :
    sbmBlockOf a x = 0 := Subsingleton.elim _ _

private theorem sum_castLE_eq_sum_filter_lt {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    (∑ m : Fin i, a (Fin.castLE i.isLt.le m)) =
      ∑ j ∈ Finset.univ.filter (· < i), a j := by
  refine Finset.sum_bij (fun (m : Fin i) _ ↦ Fin.castLE i.isLt.le m) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro m _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castLE]
    exact m.isLt
  · intro m₁ _ m₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem sum_filter_lt_add_eq_sum_filter_le {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    (∑ j ∈ Finset.univ.filter (· < i), a j) + a i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), a j := by
  have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Interval characterization of `sbmBlockOf a x = i`. -/
theorem sbmBlockOf_eq_iff {k : ℕ} (a : Fin k → ℕ) (x : Fin (∑ j : Fin k, a j)) (i : Fin k) :
    sbmBlockOf a x = i ↔
      (∑ j ∈ Finset.univ.filter (· < i), a j) ≤ (x : ℕ) ∧
        (x : ℕ) < ∑ j ∈ Finset.univ.filter (· ≤ i), a j := by
  constructor
  · intro h
    rcases hx : finSigmaFinEquiv.symm x with ⟨j, t⟩
    have hji : j = i := by simpa [sbmBlockOf, hx] using h
    have hval : (x : ℕ) = (∑ m : Fin j, a (Fin.castLE j.isLt.le m)) + (t : ℕ) := by
      have happ := congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply x)
      rw [hx, finSigmaFinEquiv_apply] at happ
      exact happ.symm
    subst hji
    rw [hval, sum_castLE_eq_sum_filter_lt]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [← sum_filter_lt_add_eq_sum_filter_le]
    exact Nat.add_lt_add_left t.isLt _
  · rintro ⟨hle, hlt⟩
    rw [← sum_filter_lt_add_eq_sum_filter_le] at hlt
    let t : Fin (a i) := ⟨(x : ℕ) - ∑ j ∈ Finset.univ.filter (· < i), a j, by omega⟩
    have heq : finSigmaFinEquiv ⟨i, t⟩ = x := Fin.ext <| by
      rw [finSigmaFinEquiv_apply, sum_castLE_eq_sum_filter_lt]
      dsimp only [t]; omega
    rw [← heq, sbmBlockOf_finSigmaFinEquiv]

private theorem sum_filter_le_lt_of_lt_lastPosIdx {k : ℕ} (α : Fin k → ℕ) (hα : α ≠ 0)
    {i : Fin k} (hi : i < lastPosIdx (fun j ↦ (α j : ℝ≥0))
      (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), α j < ∑ j : Fin k, α j := by
  let αNN : Fin k → ℝ≥0 := fun j ↦ (α j : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j))
  have hpos : 0 < α (lastPosIdx αNN hαNN) := by
    by_contra h0
    have h0' : α (lastPosIdx αNN hαNN) = 0 := by omega
    exact ne_zero_lastPosIdx αNN hαNN (by simp [αNN, h0'])
  have hnot : lastPosIdx αNN hαNN ∉ Finset.univ.filter (· ≤ i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hi
  calc ∑ j ∈ Finset.univ.filter (· ≤ i), α j
      < ∑ j ∈ insert (lastPosIdx αNN hαNN) (Finset.univ.filter (· ≤ i)), α j := by
        rw [Finset.sum_insert hnot]; omega
    _ ≤ ∑ j : Fin k, α j := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Under `cellIdx (∑ j, n * α j)`, `sbmBlockOf (n * α)` coincides with `intervalPartition α`. -/
theorem sbmBlockOf_cellIdx_eq_iff {k n : ℕ} (hn : 0 < n) (α : Fin k → ℕ) (hα : α ≠ 0)
    (x : I) (i : Fin k) :
    let a : Fin k → ℕ := fun j ↦ n * α j
    let hN : 0 < ∑ j : Fin k, a j := by
      rcases Function.ne_iff.1 hα with ⟨j₀, hj₀⟩
      exact lt_of_lt_of_le (Nat.mul_pos hn (Nat.pos_of_ne_zero hj₀))
        (Finset.single_le_sum (f := fun j ↦ n * α j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j₀))
    sbmBlockOf a ⟨cellIdx (∑ j : Fin k, a j) x, cellIdx_lt hN x⟩ = i ↔
      x ∈ (intervalPartition (fun j ↦ (α j : ℝ≥0))
        (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i := by
  intro a hN
  let αNN : Fin k → ℝ≥0 := fun j ↦ (α j : ℝ≥0)
  have hαNN : αNN ≠ 0 := fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j))
  let N : ℕ := ∑ j : Fin k, a j
  let A : ℝ := ∑ j : Fin k, (αNN j : ℝ)
  have hA_pos : 0 < A := sum_coe_pos αNN hαNN
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN_eq : (N : ℝ) = (n : ℝ) * A := by
    simp only [N, a, A, αNN, Nat.cast_sum, Nat.cast_mul, NNReal.coe_natCast, Finset.mul_sum]
  have hflt : ∀ s : Finset (Fin k),
      ((∑ j ∈ s, a j : ℕ) : ℝ) / (N : ℝ) = (∑ j ∈ s, (αNN j : ℝ)) / A := fun s ↦ by
    have hs : ((∑ j ∈ s, a j : ℕ) : ℝ) = (n : ℝ) * ∑ j ∈ s, (αNN j : ℝ) := by
      simp only [a, αNN, Nat.cast_sum, Nat.cast_mul, NNReal.coe_natCast, Finset.mul_sum]
    rw [hs, hN_eq, mul_div_mul_left _ _ hn_pos.ne']
  have hleft_eq : (leftEnd αNN hαNN i : ℝ) =
      ((∑ j ∈ Finset.univ.filter (· < i), a j : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [leftEnd]; exact (hflt _).symm
  have hright_eq : (rightEnd αNN hαNN i : ℝ) =
      ((∑ j ∈ Finset.univ.filter (· ≤ i), a j : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [rightEnd]; exact (hflt _).symm
  have hcell_lo : ∀ {m : ℕ}, m ≤ cellIdx N x → (m : ℝ) / (N : ℝ) ≤ (x : ℝ) := fun hm ↦
    le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 hm) hN_pos.le) (cellIdx_div_le N x)
  have hcell_hi : ∀ {m : ℕ}, m < N → (m : ℝ) / (N : ℝ) ≤ (x : ℝ) → m ≤ cellIdx N x := by
    intro m hm hle
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with htop | hlt
    · have hm_eq : m = N - 1 := by omega
      rw [hm_eq]; rw [hm_eq] at hle
      exact ((cellIdx_eq_sub_one_iff hN x).2 hle).ge
    · by_contra hnot
      have hlt_c : cellIdx N x < m := lt_of_not_ge hnot
      have hle_c1 : (cellIdx N x : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt_c
      have hx_le := le_cellIdx_add_one_div hN x
      have hx_lt : (x : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
        hx_le.trans (div_le_div_of_nonneg_right hle_c1 hN_pos.le)
      have hxeq : (x : ℝ) = (m : ℝ) / (N : ℝ) := le_antisymm hx_lt hle
      have hlt' : cellIdx N x + 1 < N := lt_of_le_of_lt hlt_c hm
      have hc := (cellIdx_eq_iff_of_succ_lt hlt' x).1 rfl
      rw [hxeq] at hc
      have hlt_real : (m : ℝ) < ((cellIdx N x : ℝ) + 1) :=
        (div_lt_div_iff_of_pos_right hN_pos).1 hc.2
      exact absurd hlt_real (not_lt.2 hle_c1)
  have hcell_lt : ∀ {m : ℕ}, m < N → (cellIdx N x < m ↔ (x : ℝ) < (m : ℝ) / (N : ℝ)) := by
    intro m hm_lt
    constructor
    · intro hcm
      have hlt' : cellIdx N x + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hcm) hm_lt
      have hc := (cellIdx_eq_iff_of_succ_lt hlt' x).1 rfl
      have hle1 : ((cellIdx N x : ℝ) + 1) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hcm
      exact hc.2.trans_le (div_le_div_of_nonneg_right hle1 hN_pos.le)
    · intro hx
      by_contra hnot
      exact absurd (hcell_lo (le_of_not_gt hnot)) (not_le.2 hx)
  rw [sbmBlockOf_eq_iff]
  change (∑ j ∈ Finset.univ.filter (· < i), a j) ≤ cellIdx N x ∧
      cellIdx N x < ∑ j ∈ Finset.univ.filter (· ≤ i), a j ↔
    x ∈ if i = lastPosIdx αNN hαNN then Set.Icc (leftEnd αNN hαNN i) 1
      else Set.Ico (leftEnd αNN hαNN i) (rightEnd αNN hαNN i)
  rcases lt_trichotomy i (lastPosIdx αNN hαNN) with hlt_last | rfl | hgt_last
  · have hne : i ≠ lastPosIdx αNN hαNN := hlt_last.ne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Set.mem_Ico,
      ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe, hleft_eq, hright_eq]
    have hltN : ∑ j ∈ Finset.univ.filter (· ≤ i), a j < N := by
      simp only [N, a, ← Finset.mul_sum]
      exact Nat.mul_lt_mul_of_pos_left (sum_filter_le_lt_of_lt_lastPosIdx α hα hlt_last) hn
    have hltN_left : ∑ j ∈ Finset.univ.filter (· < i), a j < N :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset fun j hj ↦ by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.le⟩) hltN
    rw [hcell_lt hltN]
    exact and_congr ⟨fun h ↦ hcell_lo h, fun h ↦ hcell_hi hltN_left h⟩ Iff.rfl
  · simp only [↓reduceIte, Set.mem_Icc, ← Subtype.coe_le_coe, hleft_eq]
    have hlast_pos : 0 < a (lastPosIdx αNN hαNN) := by
      have hne0 : αNN (lastPosIdx αNN hαNN) ≠ 0 := ne_zero_lastPosIdx αNN hαNN
      have hα_pos : 0 < α (lastPosIdx αNN hαNN) := Nat.pos_of_ne_zero (by
        simpa [αNN] using hne0)
      exact Nat.mul_pos hn hα_pos
    have hsum_eq : ∑ j ∈ Finset.univ.filter (· ≤ lastPosIdx αNN hαNN), a j = N := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      have h0 : αNN j = 0 := eq_zero_of_lastPosIdx_lt αNN hαNN hj
      have h0' : α j = 0 := Nat.cast_eq_zero.1 h0
      simp [a, h0']
    have ha_add : (∑ j ∈ Finset.univ.filter (· < lastPosIdx αNN hαNN), a j) +
        a (lastPosIdx αNN hαNN) = N :=
      (sum_filter_lt_add_eq_sum_filter_le a _).trans hsum_eq
    have hltN_left : ∑ j ∈ Finset.univ.filter (· < lastPosIdx αNN hαNN), a j < N := by omega
    rw [hsum_eq]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨hcell_lo h1, x.2.2⟩,
      fun ⟨h1, _⟩ ↦ ⟨hcell_hi hltN_left h1, cellIdx_lt hN x⟩⟩
  · have hα_zero : αNN i = 0 := eq_zero_of_lastPosIdx_lt αNN hαNN hgt_last
    have ha_zero : a i = 0 := by
      have hi0 : α i = 0 := Nat.cast_eq_zero.1 hα_zero
      simp [a, hi0]
    have hle_false : ¬ ((∑ j ∈ Finset.univ.filter (· < i), a j) ≤ cellIdx N x ∧
        cellIdx N x < ∑ j ∈ Finset.univ.filter (· ≤ i), a j) := by
      rw [← sum_filter_lt_add_eq_sum_filter_le, ha_zero, add_zero]; omega
    have hmem_false : ¬ x ∈ (if i = lastPosIdx αNN hαNN then Set.Icc (leftEnd αNN hαNN i) 1
        else Set.Ico (leftEnd αNN hαNN i) (rightEnd αNN hαNN i)) := by
      rw [intervalPartition_parts_empty_of_zero αNN hαNN hα_zero]; simp
    exact iff_of_false hle_false hmem_false

/-- `cellFin`-form of `sbmBlockOf_cellIdx_eq_iff`. -/
theorem sbmBlockOf_cellFin_eq_iff {k n : ℕ} (hn : 0 < n) (α : Fin k → ℕ) (hα : α ≠ 0)
    [NeZero (∑ j : Fin k, n * α j)] (x : I) (i : Fin k) :
    sbmBlockOf (fun j ↦ n * α j) (cellFin (∑ j : Fin k, n * α j) x) = i ↔
      x ∈ (intervalPartition (fun j ↦ (α j : ℝ≥0))
        (fun h ↦ hα (funext fun j ↦ Nat.cast_eq_zero.1 (congrFun h j)))).parts i := by
  have hfin : cellFin (∑ j : Fin k, n * α j) x =
      ⟨cellIdx (∑ j : Fin k, n * α j) x, cellIdx_lt (NeZero.pos _) x⟩ :=
    Fin.ext (coe_cellFin x)
  rw [hfin]
  exact sbmBlockOf_cellIdx_eq_iff hn α hα x i

/-- The symmetric loopless weighted graph on `Fin (∑ i, a i)` encoding the SBM edge
probabilities between blocks of sizes `a`. -/
def sbmWeightedGraph {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) :
    WeightedGraph (Fin (∑ i : Fin k, a i)) where
  weight u v := if u = v then 0 else p (sbmBlockOf a (min u v)) (sbmBlockOf a (max u v))
  symm' u v := by by_cases huv : u = v <;> simp [huv, Ne.symm, min_comm, max_comm]
  loopless' v := by simp

/-- Definitional expansion of `sbmWeightedGraph` weights. -/
theorem sbmWeightedGraph_weight {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I)
    (u v : Fin (∑ i : Fin k, a i)) : (sbmWeightedGraph a p).weight u v =
      if u = v then 0 else p (sbmBlockOf a (min u v)) (sbmBlockOf a (max u v)) := by rfl

/-- Off-diagonal weights of `sbmWeightedGraph` when `p` is symmetric. -/
@[simp] theorem sbmWeightedGraph_weight_of_ne_symm {k : ℕ} (a : Fin k → ℕ)
    {p : Fin k → Fin k → I} (hp : ∀ i j : Fin k, p i j = p j i) {u v : Fin (∑ i : Fin k, a i)}
    (huv : u ≠ v) : (sbmWeightedGraph a p).weight u v = p (sbmBlockOf a u) (sbmBlockOf a v) := by
  rw [sbmWeightedGraph_weight, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, hp]

/-- For `k = 1`, `sbmWeightedGraph a p` is `WeightedGraph.const _ (p 0 0)`. -/
@[simp] theorem sbmWeightedGraph_one_eq_const (a : Fin 1 → ℕ) (p : Fin 1 → Fin 1 → I) :
    sbmWeightedGraph a p = WeightedGraph.const (Fin (∑ i : Fin 1, a i)) (p 0 0) := by
  ext u v; by_cases huv : u = v <;> simp [huv]

/-- Law of the stochastic block model random graph `G(a, p)` on `Fin (∑ i, a i)`. -/
def sbmGraphLaw {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) :
    Measure (SimpleGraph (Fin (∑ i : Fin k, a i))) := roundingMeasure (sbmWeightedGraph a p)

/-- Definitional expansion of `sbmGraphLaw`. -/
theorem sbmGraphLaw_def {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) :
    sbmGraphLaw a p = roundingMeasure (sbmWeightedGraph a p) := by rfl

/-- Singleton probability mass of a graph `G` under `sbmGraphLaw a p`. -/
@[simp] theorem sbmGraphLaw_singleton {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I)
    (G : SimpleGraph (Fin (∑ i : Fin k, a i))) :
    sbmGraphLaw a p {G} = ENNReal.ofReal (roundingWeight (sbmWeightedGraph a p) G) :=
  roundingMeasure_singleton (sbmWeightedGraph a p) G

/-- `sbmGraphLaw a p` is a probability measure. -/
instance instIsProbabilityMeasureSbmGraphLaw {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) :
    IsProbabilityMeasure (sbmGraphLaw a p) := by rw [sbmGraphLaw_def]; infer_instance

/-- For `k = 1`, `sbmGraphLaw a p` coincides with `SimpleGraph.binomialRandom`. -/
theorem sbmGraphLaw_one_eq_binomial (a : Fin 1 → ℕ) (p : Fin 1 → Fin 1 → I) :
    sbmGraphLaw a p = SimpleGraph.binomialRandom (Fin (∑ i : Fin 1, a i)) (p 0 0) := by
  rw [sbmGraphLaw_def, sbmWeightedGraph_one_eq_const, roundingMeasure_const]

/-- Law of the SBM random graph `G(a, p)` pushed forward to `GraphonSpaceI`. -/
def sbmQuotLaw {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) : Measure GraphonSpaceI :=
  (sbmGraphLaw a p).map fun G ↦ (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)

/-- Definitional expansion of `sbmQuotLaw`. -/
theorem sbmQuotLaw_def {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) : sbmQuotLaw a p =
    (sbmGraphLaw a p).map fun G ↦ (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI) :=
  by rfl

/-- Measure evaluation of `sbmQuotLaw`. -/
@[simp] theorem sbmQuotLaw_apply {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I)
    {s : Set GraphonSpaceI} (hs : MeasurableSet s) : sbmQuotLaw a p s = sbmGraphLaw a p
      {G | SeparationQuotient.mk (finiteGraphGraphon G) ∈ s} := by
  rw [sbmQuotLaw_def, Measure.map_apply (measurable_mk_finiteGraphGraphon _) hs]; rfl

/-- `sbmQuotLaw a p` is a probability measure. -/
instance instIsProbabilityMeasureSbmQuotLaw {k : ℕ} (a : Fin k → ℕ) (p : Fin k → Fin k → I) :
    IsProbabilityMeasure (sbmQuotLaw a p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mk_finiteGraphGraphon _).aemeasurable).2
    inferInstance

/-- For `k = 1`, `sbmQuotLaw a p` coincides with `binomialRandomGraphonLaw (p 0 0) (a 0)`. -/
@[simp] theorem sbmQuotLaw_one_eq_binomial (a : Fin 1 → ℕ) (p : Fin 1 → Fin 1 → I) :
    sbmQuotLaw a p = binomialRandomGraphonLaw (p 0 0) (a 0) := by
  rw [sbmQuotLaw_def, sbmGraphLaw_one_eq_binomial]
  exact ((binomialRandomGraphonLaw_def (p 0 0) _).symm).trans (by rw [Fin.sum_univ_one])

/-- Non-vacuity witness: there exists a `2`-block stochastic block model with distinct block
probabilities and a positive-probability `2`-vertex graph realizing the off-diagonal edge weight. -/
theorem exists_sbmQuotLaw_nonconstant :
    ∃ (a : Fin 2 → ℕ) (p : Fin 2 → Fin 2 → I) (G : SimpleGraph (Fin (∑ i, a i))),
      a ≠ 0 ∧ (∀ i j, p i j = p j i) ∧ p 0 0 ≠ p 0 1 ∧ 0 < sbmGraphLaw a p {G} := by
  classical
  let a : Fin 2 → ℕ := fun _ ↦ 1
  let q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → Fin 2 → I := fun i j ↦ if i = j then 0 else q
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  have hp : ∀ i j : Fin 2, p i j = p j i := fun i j ↦ by
    by_cases hij : i = j <;> simp [p, hij, Ne.symm]
  have h0q : (0 : I) ≠ q := fun h ↦ by
    have hval : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
    norm_num at hval
  let G : SimpleGraph (Fin (∑ i, a i)) := ⊤
  refine ⟨a, p, G, ha, hp, by simpa [p] using h0q, ?_⟩
  rw [sbmGraphLaw_singleton, ENNReal.ofReal_pos, roundingWeight_def]
  have h1 : ∀ e ∈ G.edgeFinset, 0 < edgeWeight (sbmWeightedGraph a p) e := by
    intro e he
    have hnd : ¬ e.IsDiag :=
      SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.1 he)
    induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.IsDiag] using hnd
      rw [edgeWeight_mk, sbmWeightedGraph_weight_of_ne_symm a hp huv]
      have hne_blk : sbmBlockOf a u ≠ sbmBlockOf a v := fun heq ↦ by
        rcases h1 : finSigmaFinEquiv.symm u with ⟨i₁, t₁⟩
        rcases h2 : finSigmaFinEquiv.symm v with ⟨i₂, t₂⟩
        have hi : i₁ = i₂ := by simpa [sbmBlockOf, h1, h2] using heq
        subst hi
        have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
        subst ht
        exact huv (finSigmaFinEquiv.symm.injective (h1.trans h2.symm))
      simp only [p, hne_blk, ↓reduceIte, q]; norm_num
  have h2 : (⊤ : SimpleGraph (Fin (∑ i, a i))).edgeFinset \ G.edgeFinset = ∅ := by simp [G]
  rw [h2, Finset.prod_empty, mul_one]
  exact Finset.prod_pos h1

end DenseGraphLimits
end
end
