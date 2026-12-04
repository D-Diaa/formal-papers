module

public import PaperLib.MeasureTheory.Integral.FiniteMeasureCone
public import PaperLib.MeasureTheory.Integral.IntegrableCone
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Integrable Cone of Finite Measures and Dirac Paths

This module proves that the measurable cone `MeasureTheory.finiteMeasureMeasurableCone Ctx X`
of finite measures on any measurable space `X` over any measurability context
`MeasureTheory.MeasurabilityBase` is integrable, packages it as
`MeasureTheory.finiteMeasureIntegrableCone Ctx X : MeasureTheory.IntegrableCone Ctx`, lifts
measurable pushforwards to a functor `MeasureTheory.finiteMeasureIntegrableFunctor Ctx` into
`MeasureTheory.IntegrableCone Ctx`, and constructs the Dirac measurable path
`MeasureTheory.finiteMeasureDiracPath Ctx X` together with its cone-integral reproduction
identity and non-vacuity witnesses. All definitions and results are universe-polymorphic and
proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.measurable_lintegral_finiteMeasure`,
  `MeasureTheory.measurable_toNNReal_lintegral_finiteMeasure`,
  `MeasureTheory.measurable_lintegral_finiteMeasurePath`: measurability of kernel Lebesgue
  integration against families and measurable paths of finite measures.
- `MeasureTheory.finiteMeasureIntegralMeasure`, `MeasureTheory.hasConeIntegral_finiteMeasure`,
  `MeasureTheory.isIntegrableCone_finiteMeasure`, `MeasureTheory.finiteMeasureIntegrableCone`,
  `MeasureTheory.finiteMeasureIntegrableCone_coneIntegral_apply`: explicit setwise measure
  construction via `Measure.ofMeasurable` and integrability of `finiteMeasureMeasurableCone`.
- `MeasureTheory.finiteMeasurePushforwardIntegrable`,
  `MeasureTheory.finiteMeasureIntegrableFunctor`: pushforward morphisms of integrable cones and
  the covariant functor `Ctx.Obj ⥤ IntegrableCone Ctx`.
- `MeasureTheory.finiteMeasureDiracPath`,
  `MeasureTheory.finiteMeasureIntegrableCone_coneIntegral_diracPath`,
  `MeasureTheory.finiteMeasureIntegrableCone_dirac_integral_punit`,
  `MeasureTheory.finiteMeasureIntegrableCone_dirac_integral_bool`: Dirac measurable paths,
  reproduction of finite measures by integrating along `finiteMeasureDiracPath`, and
  non-vacuity witnesses.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped ENNReal NNReal

namespace MeasureTheory

universe u

/-! ### 1. Measurability of Kernel Integration -/

private theorem measurable_lintegral_kernel_of_finite {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (K : ProbabilityTheory.Kernel Y X) (hK : ∀ s, IsFiniteMeasure (K s))
    {f : Y × X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun s ↦ ∫⁻ r, f (s, r) ∂K s := by
  have hind : ∀ (t : Set (Y × X)) (ht : MeasurableSet t) (c : ℝ≥0∞),
      Measurable fun s ↦ ∫⁻ r, t.indicator (Function.const (Y × X) c) (s, r) ∂K s := by
    intro t ht c
    have heq : (fun s ↦ ∫⁻ r, t.indicator (Function.const (Y × X) c) (s, r) ∂K s) =
        fun s ↦ c * K s (Prod.mk s ⁻¹' t) := funext fun s ↦
      lintegral_indicator_const_comp measurable_prodMk_left ht c
    rw [heq]
    exact (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite ht hK).const_mul c
  have hsimp : ∀ g : SimpleFunc (Y × X) ℝ≥0∞, Measurable fun s ↦ ∫⁻ r, g (s, r) ∂K s := by
    intro g
    refine SimpleFunc.induction
      (motive := fun g : SimpleFunc (Y × X) ℝ≥0∞ ↦
        Measurable fun s ↦ ∫⁻ r, g (s, r) ∂K s) ?_ ?_ g
    · intro c t ht
      simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, Set.piecewise_eq_indicator]
      exact hind t ht c
    · intro g₁ g₂ _ hm₁ hm₂
      simp only [FunLike.coe_add, Pi.add_apply]
      have hadd : (fun s ↦ ∫⁻ r, g₁ (s, r) + g₂ (s, r) ∂K s) =
          (fun s ↦ ∫⁻ r, g₁ (s, r) ∂K s) + fun s ↦ ∫⁻ r, g₂ (s, r) ∂K s := by
        ext1 s
        exact lintegral_add_left (g₁.measurable.comp measurable_prodMk_left) (fun r ↦ g₂ (s, r))
      rw [hadd]
      exact hm₁.add hm₂
  let F : ℕ → SimpleFunc (Y × X) ℝ≥0∞ := SimpleFunc.eapprox f
  have heq : (fun s ↦ ∫⁻ r, f (s, r) ∂K s) = fun s ↦ ⨆ n, ∫⁻ r, F n (s, r) ∂K s := by
    funext s
    have hs : (fun r ↦ f (s, r)) = fun r ↦ ⨆ n, F n (s, r) :=
      funext fun r ↦ (SimpleFunc.iSup_eapprox_apply hf (s, r)).symm
    rw [hs]
    exact lintegral_iSup (fun n ↦ (F n).measurable.comp measurable_prodMk_left)
      (fun i j hij r ↦ SimpleFunc.monotone_eapprox f hij (s, r))
  rw [heq]
  exact .iSup fun n ↦ hsimp (F n)

/-- Integrating a jointly measurable `ℝ≥0`-valued function against a measurable family of finite
measures produces a measurable `ℝ≥0∞`-valued function. -/
theorem measurable_lintegral_finiteMeasure {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (φ : Y × X → ℝ≥0) (hφ : Measurable φ) (κ : Y → FiniteMeasureCone X)
    (hκ : ∀ U : Set X, MeasurableSet U → Measurable fun s ↦ (κ s).toFiniteMeasure U) :
    Measurable fun s ↦ ∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure := by
  let K : ProbabilityTheory.Kernel Y X :=
    { toFun := fun s ↦ ((κ s).toFiniteMeasure : Measure X)
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
        have h1 : (fun s ↦ ((κ s).toFiniteMeasure : Measure X) U) =
            fun s ↦ ((κ s).toFiniteMeasure U : ℝ≥0∞) := funext fun s ↦
          (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure (κ s).toFiniteMeasure U).symm
        rw [h1]
        exact ENNReal.continuous_coe.measurable.comp (hκ U hU) }
  exact measurable_lintegral_kernel_of_finite K (fun s ↦ (κ s).toFiniteMeasure.prop)
    (ENNReal.continuous_coe.measurable.comp hφ)

/-- Uniform `ℝ≥0∞` upper bound for kernel integration when both `φ` and `κ` are bounded. -/
theorem lintegral_finiteMeasure_le {Y X : Type*} [MeasurableSpace X]
    (φ : Y × X → ℝ≥0) {M : ℝ≥0} (hφ : ∀ p, φ p ≤ M) (κ : Y → FiniteMeasureCone X)
    {C : ℝ≥0} (hκ : ∀ s, coneNorm (κ s) ≤ C) (s : Y) :
    ∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure ≤ ((M * C : ℝ≥0) : ℝ≥0∞) := by
  calc
    ∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure
      ≤ ∫⁻ _, (M : ℝ≥0∞) ∂((κ s).toFiniteMeasure : Measure X) :=
        lintegral_mono fun r ↦ ENNReal.coe_le_coe.mpr (hφ (s, r))
    _ = (M : ℝ≥0∞) * ((κ s).toFiniteMeasure : Measure X) Set.univ := lintegral_const _
    _ = (M : ℝ≥0∞) * ((κ s).toFiniteMeasure Set.univ : ℝ≥0∞) := by
        rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    _ ≤ (M : ℝ≥0∞) * (C : ℝ≥0∞) :=
        mul_le_mul_right (ENNReal.coe_le_coe.mpr (hκ s)) (M : ℝ≥0∞)
    _ = ((M * C : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul M C).symm

/-- Uniform `ℝ≥0` upper bound for `ENNReal.toNNReal` kernel integration when `φ` and `κ` are
bounded. -/
theorem toNNReal_lintegral_finiteMeasure_le {Y X : Type*} [MeasurableSpace X]
    (φ : Y × X → ℝ≥0) {M : ℝ≥0} (hφ : ∀ p, φ p ≤ M)
    (κ : Y → FiniteMeasureCone X) {C : ℝ≥0} (hκ : ∀ s, coneNorm (κ s) ≤ C) (s : Y) :
    (∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure).toNNReal ≤ M * C := by
  rw [← ENNReal.coe_le_coe]
  exact ENNReal.coe_toNNReal_le_self.trans (lintegral_finiteMeasure_le φ hφ κ hκ s)

/-- Measurability of the `ℝ≥0`-valued kernel integral obtained via `ENNReal.toNNReal`. -/
theorem measurable_toNNReal_lintegral_finiteMeasure {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (φ : Y × X → ℝ≥0) (hφ : Measurable φ)
    (κ : Y → FiniteMeasureCone X)
    (hκ : ∀ U : Set X, MeasurableSet U → Measurable fun s ↦ (κ s).toFiniteMeasure U) :
    Measurable fun s ↦ (∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure).toNNReal :=
  ENNReal.measurable_toNNReal.comp (measurable_lintegral_finiteMeasure φ hφ κ hκ)

/-- Characterization of measurable paths into `finiteMeasureMeasurableCone Ctx X` as uniformly
mass-bounded, setwise measurable kernels. -/
theorem isMeasurablePath_finiteMeasure_iff {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj} {γ : Ctx.Carrier Y → FiniteMeasureCone X} :
    IsMeasurablePath (finiteMeasureMeasurableCone Ctx X) Y γ ↔
      (∃ c : ℝ≥0, ∀ s : Ctx.Carrier Y, (γ s).toFiniteMeasure.mass ≤ c) ∧
        ∀ U : Set X, MeasurableSet U →
          Measurable fun s : Ctx.Carrier Y ↦ (γ s).toFiniteMeasure U := by
  constructor
  · intro hγ
    obtain ⟨hbdd, hmeas⟩ := isMeasurablePath_iff.mp hγ
    refine ⟨?_, fun U hU ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hbdd with ⟨c, hc⟩
      exact ⟨c, fun s ↦ hc _ ⟨s, rfl⟩⟩
    · have hm :
          (fun _ : Ctx.Carrier Ctx.zero ↦ finiteMeasureDualEval X U hU) ∈
            (finiteMeasureMeasurabilityStructure Ctx X).tests Ctx.zero := by
        rw [finiteMeasureMeasurabilityStructure_tests]
        exact ⟨U, hU, rfl⟩
      have hpair' : Measurable fun p : Ctx.Carrier Ctx.zero × Ctx.Carrier Y ↦
          finiteMeasureDualEval X U hU (γ p.2 : FiniteMeasureCone X) :=
        hmeas Ctx.zero _ hm
      simp only [finiteMeasureDualEval_apply] at hpair'
      exact hpair'.comp
        ((measurable_const (a := (default : Ctx.Carrier Ctx.zero))).prodMk measurable_id)
  · rintro ⟨⟨c, hc⟩, hmeas⟩
    refine isMeasurablePath_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨c, ?_⟩, fun Z m hm ↦ ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact hc s
    · change m ∈ (finiteMeasureMeasurabilityStructure Ctx X).tests Z at hm
      rw [finiteMeasureMeasurabilityStructure_tests] at hm
      rcases hm with ⟨U, hU, rfl⟩
      change Measurable fun p : Ctx.Carrier Z × Ctx.Carrier Y ↦
        finiteMeasureDualEval X U hU (γ p.2 : FiniteMeasureCone X)
      simp only [finiteMeasureDualEval_apply]
      exact (hmeas U hU).comp measurable_snd

/-- Evaluating a measurable path into `finiteMeasureMeasurableCone Ctx X` at any measurable set `U`
yields a measurable function `Ctx.Carrier Y → ℝ≥0`. -/
theorem measurable_finiteMeasure_apply_of_measurablePath {Ctx : MeasurabilityBase.{u}}
    {X : Type u} [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    {U : Set X} (hU : MeasurableSet U) :
    Measurable fun s : Ctx.Carrier Y ↦ (κ s).toFiniteMeasure U :=
  (isMeasurablePath_finiteMeasure_iff.mp κ.isMeasurablePath).2 U hU

/-- Integrating a jointly measurable function `φ : Ctx.Carrier Y × X → ℝ≥0` against a measurable
path `κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y` yields a measurable `ℝ≥0∞`-valued
function. -/
theorem measurable_lintegral_finiteMeasurePath {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj} (φ : Ctx.Carrier Y × X → ℝ≥0) (hφ : Measurable φ)
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y) :
    Measurable fun s : Ctx.Carrier Y ↦ ∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure :=
  measurable_lintegral_finiteMeasure φ hφ κ
    (fun _ hU ↦ measurable_finiteMeasure_apply_of_measurablePath κ hU)

/-- Integrating a jointly measurable function `φ : Ctx.Carrier Y × X → ℝ≥0` against a measurable
path `κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y` yields a measurable `ℝ≥0`-valued
function via `ENNReal.toNNReal`. -/
theorem measurable_toNNReal_lintegral_finiteMeasurePath {Ctx : MeasurabilityBase.{u}}
    {X : Type u} [MeasurableSpace X] {Y : Ctx.Obj} (φ : Ctx.Carrier Y × X → ℝ≥0)
    (hφ : Measurable φ) (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y) :
    Measurable fun s : Ctx.Carrier Y ↦
      (∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure).toNNReal :=
  ENNReal.measurable_toNNReal.comp (measurable_lintegral_finiteMeasurePath φ hφ κ)

/-- Uniform `ℝ≥0` bound by `M * κ.pathNorm` for integrating a bounded function against a measurable
path in `finiteMeasureMeasurableCone Ctx X`. -/
theorem toNNReal_lintegral_finiteMeasurePath_le {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj} (φ : Ctx.Carrier Y × X → ℝ≥0) {M : ℝ≥0}
    (hφ : ∀ p, φ p ≤ M) (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (s : Ctx.Carrier Y) :
    (∫⁻ r, (φ (s, r) : ℝ≥0∞) ∂(κ s).toFiniteMeasure).toNNReal ≤ M * κ.pathNorm :=
  toNNReal_lintegral_finiteMeasure_le φ hφ κ (fun r ↦ κ.coneNorm_apply_le_pathNorm r) s

/-! ### 2. Integrability of `FiniteMeasureCone` -/

/-- Countable additivity of the setwise integral of a measurable path in
`finiteMeasureMeasurableCone Ctx X` over pairwise disjoint measurable sets. -/
theorem lintegral_finiteMeasurePath_iUnion {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) ⦃f : ℕ → Set X⦄ (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) :
    (∫⁻ s, ((κ s).toFiniteMeasure (⋃ i, f i) : ℝ≥0∞) ∂ν) =
      ∑' i, ∫⁻ s, ((κ s).toFiniteMeasure (f i) : ℝ≥0∞) ∂ν := by
  have hpt :
      (fun s : Ctx.Carrier Y ↦ ((κ s).toFiniteMeasure (⋃ i, f i) : ℝ≥0∞)) =
        fun s : Ctx.Carrier Y ↦ ∑' i, ((κ s).toFiniteMeasure (f i) : ℝ≥0∞) := by
    funext s
    let νs : FiniteMeasure X := (κ s : FiniteMeasureCone X).toFiniteMeasure
    change (νs (⋃ i, f i) : ℝ≥0∞) = ∑' i, (νs (f i) : ℝ≥0∞)
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, measure_iUnion hdisj hf]
    exact tsum_congr fun i ↦ (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure νs (f i)).symm
  rw [hpt]
  exact lintegral_tsum fun i ↦
    (ENNReal.continuous_coe.measurable.comp
      (measurable_finiteMeasure_apply_of_measurablePath κ (hf i))).aemeasurable

/-- The finite measure on `X` obtained by integrating a measurable path `κ` of finite measures
against a finite measure `ν`, constructed via `Measure.ofMeasurable`. -/
noncomputable def finiteMeasureIntegralMeasure {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] : FiniteMeasure X :=
  let m : ∀ U : Set X, MeasurableSet U → ℝ≥0∞ :=
    fun U _ ↦ ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  let μ : Measure X := Measure.ofMeasurable m hm0 (lintegral_finiteMeasurePath_iUnion κ ν)
  have hμ_univ : μ Set.univ ≤ (κ.pathNorm : ℝ≥0∞) * ν Set.univ := by
    rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
    calc
      ∫⁻ s, ((κ s).toFiniteMeasure Set.univ : ℝ≥0∞) ∂ν
        ≤ ∫⁻ _, (κ.pathNorm : ℝ≥0∞) ∂ν :=
          lintegral_mono fun s ↦ ENNReal.coe_le_coe.mpr (κ.coneNorm_apply_le_pathNorm s)
      _ = (κ.pathNorm : ℝ≥0∞) * ν Set.univ := lintegral_const _
  have hfin : IsFiniteMeasure μ :=
    ⟨lt_of_le_of_lt hμ_univ (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ))⟩
  ⟨μ, hfin⟩

/-- Unfolding identity for `MeasureTheory.finiteMeasureIntegralMeasure`. -/
theorem finiteMeasureIntegralMeasure_def {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    (finiteMeasureIntegralMeasure κ ν : Measure X) =
      Measure.ofMeasurable (fun U _ ↦ ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν)
        (by simp) (lintegral_finiteMeasurePath_iUnion κ ν) := by
  rfl

/-- Setwise evaluation of `MeasureTheory.finiteMeasureIntegralMeasure` at measurable sets. -/
theorem finiteMeasureIntegralMeasure_apply {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] {U : Set X}
    (hU : MeasurableSet U) :
    ((finiteMeasureIntegralMeasure κ ν) U : ℝ≥0∞) =
      ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν := by
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, finiteMeasureIntegralMeasure_def]
  exact Measure.ofMeasurable_apply
    (m := fun S _ ↦ ∫⁻ s, ((κ s).toFiniteMeasure S : ℝ≥0∞) ∂ν)
    (m0 := by simp) (mU := lintegral_finiteMeasurePath_iUnion κ ν) U hU

/-- Characterization of `HasConeIntegral` in `finiteMeasureMeasurableCone Ctx X` by setwise
integration on measurable subsets of `X`. -/
theorem hasConeIntegral_finiteMeasure_iff {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) (ξ : FiniteMeasureCone X) :
    HasConeIntegral (finiteMeasureMeasurableCone Ctx X) κ ν ξ ↔
      ∀ U : Set X, MeasurableSet U →
        (ξ.toFiniteMeasure U : ℝ≥0∞) = ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν := by
  have hcongr : ∀ (U : Set X) (hU : MeasurableSet U),
      (∫⁻ r, (finiteMeasureDualEval X U hU (κ r) : ℝ≥0∞) ∂ν) =
        ∫⁻ r, ((κ r).toFiniteMeasure U : ℝ≥0∞) ∂ν := fun U hU ↦
    lintegral_congr fun r ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (finiteMeasureDualEval_apply U hU (κ r))
  constructor
  · intro h U hU
    have hm :
        (fun _ : Ctx.Carrier Ctx.zero ↦ finiteMeasureDualEval X U hU) ∈
          (finiteMeasureMeasurableCone Ctx X).ms.tests Ctx.zero := by
      change (fun _ : Ctx.Carrier Ctx.zero ↦ finiteMeasureDualEval X U hU) ∈
        (finiteMeasureMeasurabilityStructure Ctx X).tests Ctx.zero
      rw [finiteMeasureMeasurabilityStructure_tests]
      exact ⟨U, hU, rfl⟩
    exact (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (finiteMeasureDualEval_apply U hU ξ)).symm.trans
      (((hasConeIntegral_iff.mp h) _ hm).trans (hcongr U hU))
  · intro h
    refine hasConeIntegral_iff.mpr fun m hm ↦ ?_
    change m ∈ (finiteMeasureMeasurabilityStructure Ctx X).tests Ctx.zero at hm
    rw [finiteMeasureMeasurabilityStructure_tests] at hm
    rcases hm with ⟨U, hU, rfl⟩
    exact (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (finiteMeasureDualEval_apply U hU ξ)).trans
      ((h U hU).trans (hcongr U hU).symm)

/-- Any finite measure `μ` whose setwise evaluation agrees with `∫⁻ s, (κ s).toFiniteMeasure U ∂ν`
witnesses `HasConeIntegral` for `κ` against `ν`. -/
theorem hasConeIntegral_finiteMeasure_of_apply {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) (μ : FiniteMeasure X)
    (hμ : ∀ U : Set X, MeasurableSet U →
      (μ U : ℝ≥0∞) = ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν) :
    HasConeIntegral (finiteMeasureMeasurableCone Ctx X) κ ν (FiniteMeasureCone.of μ) :=
  (hasConeIntegral_finiteMeasure_iff κ ν (FiniteMeasureCone.of μ)).mpr hμ

/-- The constructed finite measure `finiteMeasureIntegralMeasure κ ν` is the Gelfand--Pettis cone
integral of `κ` against `ν` in `finiteMeasureMeasurableCone Ctx X`. -/
theorem hasConeIntegral_finiteMeasure {Ctx : MeasurabilityBase.{u}} {X : Type u}
    [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    HasConeIntegral (finiteMeasureMeasurableCone Ctx X) κ ν
      (FiniteMeasureCone.of (finiteMeasureIntegralMeasure κ ν)) :=
  hasConeIntegral_finiteMeasure_of_apply κ ν (finiteMeasureIntegralMeasure κ ν)
    fun _ hU ↦ finiteMeasureIntegralMeasure_apply κ ν hU

/-- For every measurable space `X` and context `Ctx`, `finiteMeasureMeasurableCone Ctx X` is
integrable. -/
theorem isIntegrableCone_finiteMeasure (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    IsIntegrableCone (finiteMeasureMeasurableCone Ctx X) :=
  isIntegrableCone_iff.mpr fun _ κ ν _ ↦ ⟨_, hasConeIntegral_finiteMeasure κ ν⟩

/-- The integrable cone of finite measures on a measurable space `X` over `Ctx`. -/
@[expose]
noncomputable def finiteMeasureIntegrableCone (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] : IntegrableCone Ctx :=
  IntegrableCone.of (finiteMeasureMeasurableCone Ctx X) (isIntegrableCone_finiteMeasure Ctx X)

/-- Unfolding identity for `MeasureTheory.finiteMeasureIntegrableCone`. -/
theorem finiteMeasureIntegrableCone_def (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    finiteMeasureIntegrableCone Ctx X =
      IntegrableCone.of (finiteMeasureMeasurableCone Ctx X)
        (isIntegrableCone_finiteMeasure Ctx X) := by
  rfl

/-- The underlying type of `MeasureTheory.finiteMeasureIntegrableCone Ctx X` is
`MeasureTheory.FiniteMeasureCone X`. -/
theorem finiteMeasureIntegrableCone_carrier (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    (finiteMeasureIntegrableCone Ctx X : Type u) = FiniteMeasureCone X := by
  rfl

/-- The underlying measurable cone of `MeasureTheory.finiteMeasureIntegrableCone Ctx X`. -/
@[simp]
theorem finiteMeasureIntegrableCone_toMeasurableCone (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    (finiteMeasureIntegrableCone Ctx X).toMeasurableCone = finiteMeasureMeasurableCone Ctx X := by
  rfl

/-- Explicit equality identifying the cone integral in `finiteMeasureIntegrableCone Ctx X` with
`FiniteMeasureCone.of (finiteMeasureIntegralMeasure κ ν)`. -/
theorem finiteMeasureIntegrableCone_coneIntegral_eq (Ctx : MeasurabilityBase.{u})
    (X : Type u) [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    (finiteMeasureIntegrableCone Ctx X).coneIntegral κ ν =
      FiniteMeasureCone.of (finiteMeasureIntegralMeasure κ ν) :=
  (finiteMeasureIntegrableCone Ctx X).coneIntegral_eq_of_hasConeIntegral
    (hasConeIntegral_finiteMeasure κ ν)

/-- Explicit setwise formula for the cone integral in `finiteMeasureIntegrableCone Ctx X`:
evaluating the integral at a measurable set `U` integrates `(κ s).toFiniteMeasure U` against
`ν`. -/
theorem finiteMeasureIntegrableCone_coneIntegral_apply (Ctx : MeasurabilityBase.{u})
    (X : Type u) [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] {U : Set X}
    (hU : MeasurableSet U) :
    (((finiteMeasureIntegrableCone Ctx X).coneIntegral κ ν).toFiniteMeasure U : ℝ≥0∞) =
      ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν :=
  (hasConeIntegral_finiteMeasure_iff κ ν _).mp
    ((finiteMeasureIntegrableCone Ctx X).hasConeIntegral_coneIntegral κ ν) U hU

/-- `ℝ≥0`-valued setwise formula for the cone integral in `finiteMeasureIntegrableCone Ctx X`. -/
theorem finiteMeasureIntegrableCone_coneIntegral_apply_nnreal (Ctx : MeasurabilityBase.{u})
    (X : Type u) [MeasurableSpace X] {Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] {U : Set X}
    (hU : MeasurableSet U) :
    ((finiteMeasureIntegrableCone Ctx X).coneIntegral κ ν).toFiniteMeasure U =
      (∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν).toNNReal := by
  rw [← ENNReal.coe_inj, finiteMeasureIntegrableCone_coneIntegral_apply Ctx X κ ν hU,
    ENNReal.coe_toNNReal]
  have hle :
      (∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν) ≤ (κ.pathNorm : ℝ≥0∞) * ν Set.univ := by
    calc
      ∫⁻ s, ((κ s).toFiniteMeasure U : ℝ≥0∞) ∂ν
        ≤ ∫⁻ _, (κ.pathNorm : ℝ≥0∞) ∂ν :=
          lintegral_mono fun s ↦ ENNReal.coe_le_coe.mpr
            (((κ s).toFiniteMeasure.apply_le_mass U).trans (κ.coneNorm_apply_le_pathNorm s))
      _ = (κ.pathNorm : ℝ≥0∞) * ν Set.univ := lintegral_const _
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν Set.univ)) hle

/-! ### 3. Pushforward Functor into `IntegrableCone Ctx` -/

/-- Pushforward of finite measures along a measurable map `φ : X → Y` lifted to a morphism in
`IntegrableCone Ctx`. -/
noncomputable def finiteMeasurePushforwardIntegrable (Ctx : MeasurabilityBase.{u}) {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] (φ : X → Y) (hφ : Measurable φ) :
    IntegrableConeHom (finiteMeasureIntegrableCone Ctx X)
      (finiteMeasureIntegrableCone Ctx Y) where
  toMeasurableConeHom := finiteMeasurePushforward Ctx φ hφ
  map_coneIntegral' Z κ ν _ := by
    refine ((finiteMeasureIntegrableCone Ctx Y).coneIntegral_eq_of_hasConeIntegral ?_).symm
    let ξ : FiniteMeasureCone X := (finiteMeasureIntegrableCone Ctx X).coneIntegral κ ν
    let κ' : MeasurablePath (finiteMeasureMeasurableCone Ctx X) Z := ⟨κ, κ.isMeasurablePath⟩
    have hpush :
        (finiteMeasurePushforward Ctx φ hφ) ξ = FiniteMeasureCone.of (ξ.toFiniteMeasure.map φ) :=
      finiteMeasurePushforward_apply Ctx φ hφ ξ
    change HasConeIntegral (finiteMeasureMeasurableCone Ctx Y)
      ((finiteMeasurePushforward Ctx φ hφ).mapPath κ') ν
      ((finiteMeasurePushforward Ctx φ hφ) ξ)
    rw [hpush]
    refine hasConeIntegral_finiteMeasure_of_apply _ ν _ fun V hV ↦ ?_
    rw [FiniteMeasure.map_apply _ hφ hV,
      finiteMeasureIntegrableCone_coneIntegral_apply Ctx X κ ν (hV.preimage hφ)]
    refine lintegral_congr fun s ↦ ?_
    rw [MeasurableConeHom.mapPath_apply]
    let μs : FiniteMeasureCone X := κ' s
    change ((μs.toFiniteMeasure (φ ⁻¹' V) : ℝ≥0) : ℝ≥0∞) =
      (((finiteMeasurePushforward Ctx φ hφ μs).toFiniteMeasure V : ℝ≥0) : ℝ≥0∞)
    rw [finiteMeasurePushforward_apply, FiniteMeasureCone.toFiniteMeasure_of,
      FiniteMeasure.map_apply _ hφ hV]

/-- Unfolding identity for `MeasureTheory.finiteMeasurePushforwardIntegrable`. -/
theorem finiteMeasurePushforwardIntegrable_def (Ctx : MeasurabilityBase.{u}) {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] (φ : X → Y) (hφ : Measurable φ) :
    (finiteMeasurePushforwardIntegrable Ctx φ hφ).toMeasurableConeHom =
      finiteMeasurePushforward Ctx φ hφ := by
  rfl

/-- Evaluation of `MeasureTheory.finiteMeasurePushforwardIntegrable`. -/
@[simp]
theorem finiteMeasurePushforwardIntegrable_apply (Ctx : MeasurabilityBase.{u}) {X Y : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] (φ : X → Y) (hφ : Measurable φ)
    (μ : FiniteMeasureCone X) :
    finiteMeasurePushforwardIntegrable Ctx φ hφ μ =
      FiniteMeasureCone.of (μ.toFiniteMeasure.map φ) :=
  finiteMeasurePushforward_apply Ctx φ hφ μ

/-- Pushforward along the identity map is the identity morphism in `IntegrableCone Ctx`. -/
theorem finiteMeasurePushforwardIntegrable_id (Ctx : MeasurabilityBase.{u}) (X : Type u)
    [MeasurableSpace X] :
    finiteMeasurePushforwardIntegrable Ctx (id : X → X) measurable_id =
      IntegrableConeHom.id (finiteMeasureIntegrableCone Ctx X) :=
  IntegrableConeHom.ext fun μ ↦ DFunLike.congr_fun (finiteMeasurePushforward_id Ctx X) μ

/-- Pushforward of integrable measure cones preserves composition of measurable maps. -/
theorem finiteMeasurePushforwardIntegrable_comp (Ctx : MeasurabilityBase.{u}) {X Y Z : Type u}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {φ : X → Y} (hφ : Measurable φ) {ψ : Y → Z} (hψ : Measurable ψ) :
    finiteMeasurePushforwardIntegrable Ctx (ψ ∘ φ) (hψ.comp hφ) =
      (finiteMeasurePushforwardIntegrable Ctx ψ hψ).comp
        (finiteMeasurePushforwardIntegrable Ctx φ hφ) :=
  IntegrableConeHom.ext fun μ ↦ DFunLike.congr_fun (finiteMeasurePushforward_comp Ctx hφ hψ) μ

/-- The covariant finite-measure pushforward functor `Ctx.Obj ⥤ IntegrableCone Ctx`. -/
@[expose]
noncomputable def finiteMeasureIntegrableFunctor (Ctx : MeasurabilityBase.{u}) :
    Ctx.Obj ⥤ IntegrableCone Ctx where
  obj X := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
  map φ := finiteMeasurePushforwardIntegrable Ctx φ.toFun φ.measurable
  map_id X := finiteMeasurePushforwardIntegrable_id Ctx (Ctx.Carrier X)
  map_comp f g := finiteMeasurePushforwardIntegrable_comp Ctx f.measurable g.measurable

/-- Unfolding identity for `MeasureTheory.finiteMeasureIntegrableFunctor`. -/
theorem finiteMeasureIntegrableFunctor_def (Ctx : MeasurabilityBase.{u}) :
    finiteMeasureIntegrableFunctor Ctx =
      { obj := fun X ↦ finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
        map := fun φ ↦ finiteMeasurePushforwardIntegrable Ctx φ.toFun φ.measurable
        map_id := fun X ↦ finiteMeasurePushforwardIntegrable_id Ctx (Ctx.Carrier X)
        map_comp := fun f g ↦
          finiteMeasurePushforwardIntegrable_comp Ctx f.measurable g.measurable } := by
  rfl

/-- Object action of `MeasureTheory.finiteMeasureIntegrableFunctor`. -/
@[simp]
theorem finiteMeasureIntegrableFunctor_obj (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    (finiteMeasureIntegrableFunctor Ctx).obj X =
      finiteMeasureIntegrableCone Ctx (Ctx.Carrier X) := by
  rfl

/-- Morphism action of `MeasureTheory.finiteMeasureIntegrableFunctor`. -/
@[simp]
theorem finiteMeasureIntegrableFunctor_map (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj}
    (φ : X ⟶ Y) :
    (finiteMeasureIntegrableFunctor Ctx).map φ =
      finiteMeasurePushforwardIntegrable Ctx φ.toFun φ.measurable := by
  rfl

/-- Composing `finiteMeasureIntegrableFunctor` with the forgetful functor recovers
`finiteMeasureFunctor`. -/
theorem forgetToMeasurableCone_comp_finiteMeasureIntegrableFunctor
    (Ctx : MeasurabilityBase.{u}) :
    finiteMeasureIntegrableFunctor Ctx ⋙ IntegrableCone.forgetToMeasurableCone Ctx =
      finiteMeasureFunctor Ctx := by
  rfl

/-! ### 4. Dirac Measurable Path and Non-Vacuity Witnesses -/

/-- The assignment `r ↦ finiteMeasureDirac r` is a measurable path into
`finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)`. -/
theorem isMeasurablePath_finiteMeasureDirac (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    IsMeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) X
      (fun r : Ctx.Carrier X ↦ finiteMeasureDirac r) := by
  refine isMeasurablePath_finiteMeasure_iff.mpr
    ⟨⟨1, fun r ↦ (coneNorm_finiteMeasureDirac r).le⟩, fun U hU ↦ ?_⟩
  have heq :
      (fun r : Ctx.Carrier X ↦ (finiteMeasureDirac r).toFiniteMeasure U) =
        fun r : Ctx.Carrier X ↦ by classical exact if r ∈ U then 1 else 0 :=
    funext fun r ↦ finiteMeasureDirac_apply r hU
  rw [heq]
  classical
  exact Measurable.ite hU measurable_const measurable_const

/-- The canonical Dirac measurable path `Dirac X : MeasurablePath (finiteMeasureMeasurableCone Ctx
(Ctx.Carrier X)) X`. -/
@[expose]
noncomputable def finiteMeasureDiracPath (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) X where
  toFun r := finiteMeasureDirac r
  isMeasurablePath' := isMeasurablePath_finiteMeasureDirac Ctx X

/-- Unfolding identity for `MeasureTheory.finiteMeasureDiracPath`. -/
theorem finiteMeasureDiracPath_def (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    finiteMeasureDiracPath Ctx X =
      ⟨fun r ↦ finiteMeasureDirac r, isMeasurablePath_finiteMeasureDirac Ctx X⟩ := by
  rfl

/-- Evaluation of `MeasureTheory.finiteMeasureDiracPath` at `r : Ctx.Carrier X`. -/
@[simp]
theorem finiteMeasureDiracPath_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (r : Ctx.Carrier X) :
    finiteMeasureDiracPath Ctx X r = finiteMeasureDirac r := by
  rfl

/-- The path norm of `MeasureTheory.finiteMeasureDiracPath Ctx X` equals `1`. -/
@[simp]
theorem pathNorm_finiteMeasureDiracPath (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    (finiteMeasureDiracPath Ctx X).pathNorm = 1 := by
  apply le_antisymm
  · refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
    change coneNorm (finiteMeasureDirac r) ≤ 1
    rw [coneNorm_finiteMeasureDirac]
  · obtain ⟨r₀⟩ := Ctx.nonempty X
    calc
      (1 : ℝ≥0) = coneNorm (finiteMeasureDirac r₀) := (coneNorm_finiteMeasureDirac r₀).symm
      _ ≤ (finiteMeasureDiracPath Ctx X).pathNorm :=
        (finiteMeasureDiracPath Ctx X).coneNorm_apply_le_pathNorm r₀

/-- Integrating the Dirac measurable path `finiteMeasureDiracPath Ctx X` against any finite measure
`μ` reproduces `μ` in `finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)`. -/
@[simp]
theorem finiteMeasureIntegrableCone_coneIntegral_diracPath (Ctx : MeasurabilityBase.{u})
    (X : Ctx.Obj) (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)).coneIntegral
        (finiteMeasureDiracPath Ctx X) μ =
      FiniteMeasureCone.of ⟨μ, inferInstance⟩ := by
  refine (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)).coneIntegral_eq_of_hasConeIntegral ?_
  let μf : FiniteMeasure (Ctx.Carrier X) := ⟨μ, inferInstance⟩
  refine hasConeIntegral_finiteMeasure_of_apply _ μ μf fun U hU ↦ ?_
  have hind :
      (fun s : Ctx.Carrier X ↦
        ((finiteMeasureDiracPath Ctx X s).toFiniteMeasure U : ℝ≥0∞)) =
        U.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext s
    classical
    rw [finiteMeasureDiracPath_apply, finiteMeasureDirac_apply s hU]
    by_cases hs : s ∈ U <;> simp [hs]
  have hlhs : (μf U : ℝ≥0∞) = μ U :=
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure μf U
  rw [hlhs, hind, lintegral_indicator_const hU 1, one_mul]

/-- Integrating `finiteMeasureDiracPath Ctx X` against a bundled `FiniteMeasure (Ctx.Carrier X)`
reproduces `FiniteMeasureCone.of μ`. -/
theorem finiteMeasureIntegrableCone_coneIntegral_diracPath_finiteMeasure
    (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) (μ : FiniteMeasure (Ctx.Carrier X)) :
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)).coneIntegral
        (finiteMeasureDiracPath Ctx X) (μ : Measure (Ctx.Carrier X)) =
      FiniteMeasureCone.of μ :=
  finiteMeasureIntegrableCone_coneIntegral_diracPath Ctx X (μ : Measure (Ctx.Carrier X))

/-- Non-vacuity witness: integrating `finiteMeasureDiracPath` on `MeasurabilityBase.unit.{u}`
against `Measure.dirac default` reproduces `finiteMeasureDirac default ≠ 0`. -/
theorem finiteMeasureIntegrableCone_dirac_integral_punit :
    (finiteMeasureIntegrableCone MeasurabilityBase.unit.{u}
        (MeasurabilityBase.unit.{u}.Carrier MeasurabilityBase.unit.{u}.zero)).coneIntegral
        (finiteMeasureDiracPath MeasurabilityBase.unit.{u} MeasurabilityBase.unit.{u}.zero)
        (Measure.dirac (default :
          MeasurabilityBase.unit.{u}.Carrier MeasurabilityBase.unit.{u}.zero)) =
      finiteMeasureDirac (default :
        MeasurabilityBase.unit.{u}.Carrier MeasurabilityBase.unit.{u}.zero) ∧
      (finiteMeasureDirac (default :
        MeasurabilityBase.unit.{u}.Carrier MeasurabilityBase.unit.{u}.zero) :
        finiteMeasureIntegrableCone MeasurabilityBase.unit.{u}
          (MeasurabilityBase.unit.{u}.Carrier MeasurabilityBase.unit.{u}.zero)) ≠ 0 := by
  refine ⟨?_, finiteMeasureDirac_ne_zero _⟩
  rw [finiteMeasureIntegrableCone_coneIntegral_diracPath, ← finiteMeasureDirac_def]

/-- Non-vacuity witness: integrating the constant path at `finiteMeasureDirac (ULift.up true)` in
`finiteMeasureIntegrableCone Ctx (ULift.{u} Bool)` against `Measure.dirac default` yields a
nonzero element of cone norm `1`. -/
theorem finiteMeasureIntegrableCone_dirac_integral_bool (Ctx : MeasurabilityBase.{u}) :
    (finiteMeasureIntegrableCone Ctx (ULift.{u} Bool)).coneIntegral
        (MeasurablePath.const
          (finiteMeasureIntegrableCone Ctx (ULift.{u} Bool)).toMeasurableCone Ctx.zero
          (finiteMeasureDirac (ULift.up true)))
        (Measure.dirac default) =
      finiteMeasureDirac (ULift.up true) ∧
      (finiteMeasureDirac (ULift.up true) :
        finiteMeasureIntegrableCone Ctx (ULift.{u} Bool)) ≠ 0 ∧
      coneNorm
        (finiteMeasureDirac (ULift.up true) :
          finiteMeasureIntegrableCone Ctx (ULift.{u} Bool)) = 1 :=
  ⟨IntegrableCone.coneIntegral_dirac (finiteMeasureIntegrableCone Ctx (ULift.{u} Bool)) _ default,
    finiteMeasureDirac_ne_zero (ULift.up true), coneNorm_finiteMeasureDirac (ULift.up true)⟩

/-- General non-vacuity witness: for any `Ctx`, `X`, and `r₀ : Ctx.Carrier X`, integrating
`finiteMeasureDiracPath Ctx X` against `Measure.dirac r₀` yields `finiteMeasureDirac r₀ ≠ 0`. -/
theorem finiteMeasureIntegrableCone_dirac_integral_witness (Ctx : MeasurabilityBase.{u})
    (X : Ctx.Obj) (r₀ : Ctx.Carrier X) :
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)).coneIntegral
        (finiteMeasureDiracPath Ctx X) (Measure.dirac r₀) =
      finiteMeasureDirac r₀ ∧
      (finiteMeasureDirac r₀ :
        finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) ≠ 0 ∧
      coneNorm
        (finiteMeasureDirac r₀ :
          finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) = 1 := by
  refine ⟨?_, finiteMeasureDirac_ne_zero r₀, coneNorm_finiteMeasureDirac r₀⟩
  rw [finiteMeasureIntegrableCone_coneIntegral_diracPath, ← finiteMeasureDirac_def]

end MeasureTheory
