module

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Locally Finite Complex Borel Measures and Total Variation

Develops locally finite complex measures on a measurable space $(X, \Sigma)$ without requiring
global finiteness on `Set.univ`, represented via the four-component Jordan-style decomposition
$\nu = (\mu_{\mathrm{re}}^+ - \mu_{\mathrm{re}}^-) + i(\mu_{\mathrm{im}}^+ -
\mu_{\mathrm{im}}^-)$ into positive measures, together with the total-variation measure
$|\nu|$ constructed via the Radon–Nikodym density with respect to the dominating positive measure
$\sigma_\nu = \mu_{\mathrm{re}}^+ + \mu_{\mathrm{re}}^- + \mu_{\mathrm{im}}^+ +
\mu_{\mathrm{im}}^-$.

1. **Core representation and local finiteness (`PaperLib.MeasureTheory.LocallyFiniteComplexMeasure`,
   `PaperLib.MeasureTheory.IsLocallyFiniteComplexMeasure`)**: defines the four-component carrier,
   the componentwise local-finiteness predicate class on topological spaces, and the algebraic
   operations (`0`, `+`, `-`, real and complex scalar multiplication) preserving local finiteness.
2. **Canonical embeddings and operations**: constructs `ofMeasure`, `ofSignedMeasure`,
   `ofComplexMeasure`, `withDensity`, `restrict`, and `map`, establishing local-finiteness
   preservation under each construction.
3. **Total variation via Radon–Nikodym
   (`PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation`)**: defines the dominating
   measure $\sigma_\nu$, the complex Radon–Nikodym polar density $h_\nu = d\nu / d\sigma_\nu$, and
   $|\nu| = \lVert h_\nu \rVert \, \sigma_\nu$; establishes change-of-dominating-measure
   invariance, local finiteness of $|\nu|$, $\sigma$-finiteness of $\sigma_\nu$ on
   second-countable spaces, exact formulas on positive measures, signed measures, and
   `withDensity`, homogeneity under complex scalar multiplication, subadditivity under addition
   and subtraction, additivity for mutually singular complex measures, compatibility with
   restriction, and pushforward monotonicity and equivalence invariance.

## Main definitions

- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure`: four-component positive-measure
  representation of a (potentially infinite-variation) complex measure.
- `PaperLib.MeasureTheory.IsLocallyFiniteComplexMeasure`: local finiteness of all four positive
  components on a topological space.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.ofMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.ofSignedMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.ofComplexMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.withDensity`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.restrict`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.map`: canonical constructors and functorial
  operations.
- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.dominatingMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.polarDensity`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation`: dominating positive measure,
  complex Radon–Nikodym density, and total-variation measure $|\nu|$.

## Main results

- `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_le_dominatingMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.isLocallyFiniteMeasure_totalVariation`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.sigmaFinite_dominatingMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_ofMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_ofSignedMeasure`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_withDensity`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_neg`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_smul`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_add_le`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_sub_le`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_add_of_mutuallySingular`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_restrict`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_map_le`,
  `PaperLib.MeasureTheory.LocallyFiniteComplexMeasure.totalVariation_map_equiv`: total-variation
  calculus.

## References

- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, ISBN 0-07-100276-6,
  Chapter 6.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley,
  1999, Chapter 3 & Section 7.3.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

complex measure, locally finite measure, total variation, Radon-Nikodym derivative, Jordan
decomposition
-/

public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Core structure and local finiteness -/

/-- A complex measure on $(X, \Sigma)$ represented via its four positive Jordan components
$(\mu_{\mathrm{re}}^+, \mu_{\mathrm{re}}^-, \mu_{\mathrm{im}}^+, \mu_{\mathrm{im}}^-)$,
modeling $\nu = (\mu_{\mathrm{re}}^+ - \mu_{\mathrm{re}}^-) +
i(\mu_{\mathrm{im}}^+ - \mu_{\mathrm{im}}^-)$ without assuming finite total variation on
`Set.univ`. -/
@[ext]
structure LocallyFiniteComplexMeasure (X : Type*) [MeasurableSpace X] where
  /-- Positive part of the real component. -/
  rePos : Measure X
  /-- Negative part of the real component. -/
  reNeg : Measure X
  /-- Positive part of the imaginary component. -/
  imPos : Measure X
  /-- Negative part of the imaginary component. -/
  imNeg : Measure X

/-- Predicate class asserting that all four positive Jordan components of `ν` are locally finite
measures on the topological space `X`. -/
class IsLocallyFiniteComplexMeasure {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) : Prop where
  /-- Local finiteness of the positive real component. -/
  rePos_locallyFinite : IsLocallyFiniteMeasure ν.rePos
  /-- Local finiteness of the negative real component. -/
  reNeg_locallyFinite : IsLocallyFiniteMeasure ν.reNeg
  /-- Local finiteness of the positive imaginary component. -/
  imPos_locallyFinite : IsLocallyFiniteMeasure ν.imPos
  /-- Local finiteness of the negative imaginary component. -/
  imNeg_locallyFinite : IsLocallyFiniteMeasure ν.imNeg

/-- Definitional characterization of `IsLocallyFiniteComplexMeasure ν`. -/
theorem isLocallyFiniteComplexMeasure_def {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) :
    IsLocallyFiniteComplexMeasure ν ↔
      IsLocallyFiniteMeasure ν.rePos ∧ IsLocallyFiniteMeasure ν.reNeg ∧
      IsLocallyFiniteMeasure ν.imPos ∧ IsLocallyFiniteMeasure ν.imNeg :=
  ⟨fun h ↦ ⟨h.rePos_locallyFinite, h.reNeg_locallyFinite,
    h.imPos_locallyFinite, h.imNeg_locallyFinite⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- `IsLocallyFiniteComplexMeasure ν` holds iff all four components are locally finite. -/
@[grind =]
theorem isLocallyFiniteComplexMeasure_iff {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {ν : LocallyFiniteComplexMeasure X} :
    IsLocallyFiniteComplexMeasure ν ↔
      IsLocallyFiniteMeasure ν.rePos ∧ IsLocallyFiniteMeasure ν.reNeg ∧
      IsLocallyFiniteMeasure ν.imPos ∧ IsLocallyFiniteMeasure ν.imNeg :=
  isLocallyFiniteComplexMeasure_def ν

instance instIsLocallyFiniteMeasureRePos {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [h : IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteMeasure ν.rePos :=
  h.rePos_locallyFinite

instance instIsLocallyFiniteMeasureReNeg {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [h : IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteMeasure ν.reNeg :=
  h.reNeg_locallyFinite

instance instIsLocallyFiniteMeasureImPos {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [h : IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteMeasure ν.imPos :=
  h.imPos_locallyFinite

instance instIsLocallyFiniteMeasureImNeg {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [h : IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteMeasure ν.imNeg :=
  h.imNeg_locallyFinite

private theorem isLocallyFiniteMeasure_add {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ₁ μ₂ : Measure X) [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] :
    IsLocallyFiniteMeasure (μ₁ + μ₂) where
  finiteAtNhds x := by
    obtain ⟨U, hxU, hUo, hμ₁⟩ := μ₁.exists_isOpen_measure_lt_top x
    obtain ⟨V, hxV, hVo, hμ₂⟩ := μ₂.exists_isOpen_measure_lt_top x
    refine ⟨U ∩ V, (hUo.inter hVo).mem_nhds ⟨hxU, hxV⟩, ?_⟩
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hμ₁,
      (measure_mono inter_subset_right).trans_lt hμ₂⟩

namespace LocallyFiniteComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-! ### 2. Algebraic instances -/

instance instZero : Zero (LocallyFiniteComplexMeasure X) where
  zero := ⟨0, 0, 0, 0⟩

instance instInhabited : Inhabited (LocallyFiniteComplexMeasure X) where
  default := 0

@[simp]
theorem zero_rePos : (0 : LocallyFiniteComplexMeasure X).rePos = 0 := rfl

@[simp]
theorem zero_reNeg : (0 : LocallyFiniteComplexMeasure X).reNeg = 0 := rfl

@[simp]
theorem zero_imPos : (0 : LocallyFiniteComplexMeasure X).imPos = 0 := rfl

@[simp]
theorem zero_imNeg : (0 : LocallyFiniteComplexMeasure X).imNeg = 0 := rfl

instance instIsLocallyFiniteComplexMeasureZero [TopologicalSpace X] :
    IsLocallyFiniteComplexMeasure (0 : LocallyFiniteComplexMeasure X) where
  rePos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))
  reNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))
  imPos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))
  imNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))

instance instAdd : Add (LocallyFiniteComplexMeasure X) where
  add ν₁ ν₂ :=
    ⟨ν₁.rePos + ν₂.rePos, ν₁.reNeg + ν₂.reNeg, ν₁.imPos + ν₂.imPos, ν₁.imNeg + ν₂.imNeg⟩

@[simp]
theorem add_rePos (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ + ν₂).rePos = ν₁.rePos + ν₂.rePos := rfl

@[simp]
theorem add_reNeg (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ + ν₂).reNeg = ν₁.reNeg + ν₂.reNeg := rfl

@[simp]
theorem add_imPos (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ + ν₂).imPos = ν₁.imPos + ν₂.imPos := rfl

@[simp]
theorem add_imNeg (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ + ν₂).imNeg = ν₁.imNeg + ν₂.imNeg := rfl

instance instIsLocallyFiniteComplexMeasureAdd [TopologicalSpace X]
    (ν₁ ν₂ : LocallyFiniteComplexMeasure X)
    [IsLocallyFiniteComplexMeasure ν₁] [IsLocallyFiniteComplexMeasure ν₂] :
    IsLocallyFiniteComplexMeasure (ν₁ + ν₂) where
  rePos_locallyFinite := isLocallyFiniteMeasure_add ν₁.rePos ν₂.rePos
  reNeg_locallyFinite := isLocallyFiniteMeasure_add ν₁.reNeg ν₂.reNeg
  imPos_locallyFinite := isLocallyFiniteMeasure_add ν₁.imPos ν₂.imPos
  imNeg_locallyFinite := isLocallyFiniteMeasure_add ν₁.imNeg ν₂.imNeg

instance instInvolutiveNeg : InvolutiveNeg (LocallyFiniteComplexMeasure X) where
  neg ν := ⟨ν.reNeg, ν.rePos, ν.imNeg, ν.imPos⟩
  neg_neg _ := rfl

@[simp]
theorem neg_rePos (ν : LocallyFiniteComplexMeasure X) : (-ν).rePos = ν.reNeg := rfl

@[simp]
theorem neg_reNeg (ν : LocallyFiniteComplexMeasure X) : (-ν).reNeg = ν.rePos := rfl

@[simp]
theorem neg_imPos (ν : LocallyFiniteComplexMeasure X) : (-ν).imPos = ν.imNeg := rfl

@[simp]
theorem neg_imNeg (ν : LocallyFiniteComplexMeasure X) : (-ν).imNeg = ν.imPos := rfl

instance instIsLocallyFiniteComplexMeasureNeg [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteComplexMeasure (-ν) where
  rePos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure ν.reNeg)
  reNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure ν.rePos)
  imPos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure ν.imNeg)
  imNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure ν.imPos)

instance instSub : Sub (LocallyFiniteComplexMeasure X) where
  sub ν₁ ν₂ := ν₁ + -ν₂

theorem sub_eq_add_neg (ν₁ ν₂ : LocallyFiniteComplexMeasure X) : ν₁ - ν₂ = ν₁ + -ν₂ := rfl

@[simp]
theorem sub_rePos (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ - ν₂).rePos = ν₁.rePos + ν₂.reNeg := rfl

@[simp]
theorem sub_reNeg (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ - ν₂).reNeg = ν₁.reNeg + ν₂.rePos := rfl

@[simp]
theorem sub_imPos (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ - ν₂).imPos = ν₁.imPos + ν₂.imNeg := rfl

@[simp]
theorem sub_imNeg (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ - ν₂).imNeg = ν₁.imNeg + ν₂.imPos := rfl

instance instIsLocallyFiniteComplexMeasureSub [TopologicalSpace X]
    (ν₁ ν₂ : LocallyFiniteComplexMeasure X)
    [IsLocallyFiniteComplexMeasure ν₁] [IsLocallyFiniteComplexMeasure ν₂] :
    IsLocallyFiniteComplexMeasure (ν₁ - ν₂) :=
  instIsLocallyFiniteComplexMeasureAdd ν₁ (-ν₂)

instance instSMulReal : SMul ℝ (LocallyFiniteComplexMeasure X) where
  smul r ν :=
    let rp := ENNReal.ofReal (max r 0)
    let rn := ENNReal.ofReal (max (-r) 0)
    ⟨rp • ν.rePos + rn • ν.reNeg, rp • ν.reNeg + rn • ν.rePos,
     rp • ν.imPos + rn • ν.imNeg, rp • ν.imNeg + rn • ν.imPos⟩

theorem real_smul_rePos (r : ℝ) (ν : LocallyFiniteComplexMeasure X) :
    (r • ν).rePos =
      ENNReal.ofReal (max r 0) • ν.rePos + ENNReal.ofReal (max (-r) 0) • ν.reNeg := rfl

theorem real_smul_reNeg (r : ℝ) (ν : LocallyFiniteComplexMeasure X) :
    (r • ν).reNeg =
      ENNReal.ofReal (max r 0) • ν.reNeg + ENNReal.ofReal (max (-r) 0) • ν.rePos := rfl

theorem real_smul_imPos (r : ℝ) (ν : LocallyFiniteComplexMeasure X) :
    (r • ν).imPos =
      ENNReal.ofReal (max r 0) • ν.imPos + ENNReal.ofReal (max (-r) 0) • ν.imNeg := rfl

theorem real_smul_imNeg (r : ℝ) (ν : LocallyFiniteComplexMeasure X) :
    (r • ν).imNeg =
      ENNReal.ofReal (max r 0) • ν.imNeg + ENNReal.ofReal (max (-r) 0) • ν.imPos := rfl

instance instIsLocallyFiniteComplexMeasureSMulReal [TopologicalSpace X]
    (r : ℝ) (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteComplexMeasure (r • ν) where
  rePos_locallyFinite := by
    have := ν.rePos.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max r 0)) ENNReal.ofReal_ne_top
    have := ν.reNeg.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max (-r) 0)) ENNReal.ofReal_ne_top
    exact isLocallyFiniteMeasure_add _ _
  reNeg_locallyFinite := by
    have := ν.reNeg.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max r 0)) ENNReal.ofReal_ne_top
    have := ν.rePos.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max (-r) 0)) ENNReal.ofReal_ne_top
    exact isLocallyFiniteMeasure_add _ _
  imPos_locallyFinite := by
    have := ν.imPos.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max r 0)) ENNReal.ofReal_ne_top
    have := ν.imNeg.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max (-r) 0)) ENNReal.ofReal_ne_top
    exact isLocallyFiniteMeasure_add _ _
  imNeg_locallyFinite := by
    have := ν.imNeg.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max r 0)) ENNReal.ofReal_ne_top
    have := ν.imPos.isLocallyFiniteMeasure_smul
      (c := ENNReal.ofReal (max (-r) 0)) ENNReal.ofReal_ne_top
    exact isLocallyFiniteMeasure_add _ _

instance instSMulComplex : SMul ℂ (LocallyFiniteComplexMeasure X) where
  smul c ν :=
    let ap := ENNReal.ofReal (max c.re 0)
    let an := ENNReal.ofReal (max (-c.re) 0)
    let bp := ENNReal.ofReal (max c.im 0)
    let bn := ENNReal.ofReal (max (-c.im) 0)
    ⟨ap • ν.rePos + an • ν.reNeg + bn • ν.imPos + bp • ν.imNeg,
     an • ν.rePos + ap • ν.reNeg + bp • ν.imPos + bn • ν.imNeg,
     bp • ν.rePos + bn • ν.reNeg + ap • ν.imPos + an • ν.imNeg,
     bn • ν.rePos + bp • ν.reNeg + an • ν.imPos + ap • ν.imNeg⟩

theorem complex_smul_rePos (c : ℂ) (ν : LocallyFiniteComplexMeasure X) :
    (c • ν).rePos =
      ENNReal.ofReal (max c.re 0) • ν.rePos + ENNReal.ofReal (max (-c.re) 0) • ν.reNeg +
      ENNReal.ofReal (max (-c.im) 0) • ν.imPos + ENNReal.ofReal (max c.im 0) • ν.imNeg := rfl

theorem complex_smul_reNeg (c : ℂ) (ν : LocallyFiniteComplexMeasure X) :
    (c • ν).reNeg =
      ENNReal.ofReal (max (-c.re) 0) • ν.rePos + ENNReal.ofReal (max c.re 0) • ν.reNeg +
      ENNReal.ofReal (max c.im 0) • ν.imPos + ENNReal.ofReal (max (-c.im) 0) • ν.imNeg := rfl

theorem complex_smul_imPos (c : ℂ) (ν : LocallyFiniteComplexMeasure X) :
    (c • ν).imPos =
      ENNReal.ofReal (max c.im 0) • ν.rePos + ENNReal.ofReal (max (-c.im) 0) • ν.reNeg +
      ENNReal.ofReal (max c.re 0) • ν.imPos + ENNReal.ofReal (max (-c.re) 0) • ν.imNeg := rfl

theorem complex_smul_imNeg (c : ℂ) (ν : LocallyFiniteComplexMeasure X) :
    (c • ν).imNeg =
      ENNReal.ofReal (max (-c.im) 0) • ν.rePos + ENNReal.ofReal (max c.im 0) • ν.reNeg +
      ENNReal.ofReal (max (-c.re) 0) • ν.imPos + ENNReal.ofReal (max c.re 0) • ν.imNeg := rfl

private theorem isLocallyFiniteMeasure_four_comb [TopologicalSpace X]
    {μ₁ μ₂ μ₃ μ₄ : Measure X}
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂]
    [IsLocallyFiniteMeasure μ₃] [IsLocallyFiniteMeasure μ₄]
    {r₁ r₂ r₃ r₄ : ℝ} :
    IsLocallyFiniteMeasure
      (ENNReal.ofReal r₁ • μ₁ + ENNReal.ofReal r₂ • μ₂ +
       ENNReal.ofReal r₃ • μ₃ + ENNReal.ofReal r₄ • μ₄) := by
  have := μ₁.isLocallyFiniteMeasure_smul (c := ENNReal.ofReal r₁) ENNReal.ofReal_ne_top
  have := μ₂.isLocallyFiniteMeasure_smul (c := ENNReal.ofReal r₂) ENNReal.ofReal_ne_top
  have := μ₃.isLocallyFiniteMeasure_smul (c := ENNReal.ofReal r₃) ENNReal.ofReal_ne_top
  have := μ₄.isLocallyFiniteMeasure_smul (c := ENNReal.ofReal r₄) ENNReal.ofReal_ne_top
  have := isLocallyFiniteMeasure_add (ENNReal.ofReal r₁ • μ₁) (ENNReal.ofReal r₂ • μ₂)
  have := isLocallyFiniteMeasure_add
    (ENNReal.ofReal r₁ • μ₁ + ENNReal.ofReal r₂ • μ₂) (ENNReal.ofReal r₃ • μ₃)
  exact isLocallyFiniteMeasure_add _ _

instance instIsLocallyFiniteComplexMeasureSMulComplex [TopologicalSpace X]
    (c : ℂ) (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteComplexMeasure (c • ν) where
  rePos_locallyFinite := isLocallyFiniteMeasure_four_comb
  reNeg_locallyFinite := isLocallyFiniteMeasure_four_comb
  imPos_locallyFinite := isLocallyFiniteMeasure_four_comb
  imNeg_locallyFinite := isLocallyFiniteMeasure_four_comb

/-! ### 3. Constructors and functorial operations -/

/-- Embed a nonnegative measure `μ` as a complex measure `⟨μ, 0, 0, 0⟩`. -/
def ofMeasure (μ : Measure X) : LocallyFiniteComplexMeasure X :=
  ⟨μ, 0, 0, 0⟩

@[simp]
theorem ofMeasure_rePos (μ : Measure X) : (ofMeasure μ).rePos = μ := by rfl

@[simp]
theorem ofMeasure_reNeg (μ : Measure X) : (ofMeasure μ).reNeg = 0 := by rfl

@[simp]
theorem ofMeasure_imPos (μ : Measure X) : (ofMeasure μ).imPos = 0 := by rfl

@[simp]
theorem ofMeasure_imNeg (μ : Measure X) : (ofMeasure μ).imNeg = 0 := by rfl

@[simp]
theorem ofMeasure_zero : ofMeasure (0 : Measure X) = 0 := by rfl

theorem ofMeasure_add (μ₁ μ₂ : Measure X) :
    ofMeasure (μ₁ + μ₂) = ofMeasure μ₁ + ofMeasure μ₂ := by
  ext <;> simp

instance instIsLocallyFiniteComplexMeasureOfMeasure [TopologicalSpace X]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteComplexMeasure (ofMeasure μ) where
  rePos_locallyFinite := ‹IsLocallyFiniteMeasure μ›
  reNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))
  imPos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))
  imNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))

/-- Embed a finite `SignedMeasure` via its Jordan decomposition `(s⁺, s⁻, 0, 0)`. -/
def ofSignedMeasure (s : SignedMeasure X) : LocallyFiniteComplexMeasure X :=
  ⟨s.toJordanDecomposition.posPart, s.toJordanDecomposition.negPart, 0, 0⟩

@[simp]
theorem ofSignedMeasure_rePos (s : SignedMeasure X) :
    (ofSignedMeasure s).rePos = s.toJordanDecomposition.posPart := by rfl

@[simp]
theorem ofSignedMeasure_reNeg (s : SignedMeasure X) :
    (ofSignedMeasure s).reNeg = s.toJordanDecomposition.negPart := by rfl

@[simp]
theorem ofSignedMeasure_imPos (s : SignedMeasure X) : (ofSignedMeasure s).imPos = 0 := by rfl

@[simp]
theorem ofSignedMeasure_imNeg (s : SignedMeasure X) : (ofSignedMeasure s).imNeg = 0 := by rfl

instance instIsLocallyFiniteComplexMeasureOfSignedMeasure [TopologicalSpace X]
    (s : SignedMeasure X) : IsLocallyFiniteComplexMeasure (ofSignedMeasure s) where
  rePos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure s.toJordanDecomposition.posPart)
  reNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure s.toJordanDecomposition.negPart)
  imPos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))
  imNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (0 : Measure X))

/-- Embed a finite `ComplexMeasure` via the Jordan decompositions of its real and imaginary
parts. -/
def ofComplexMeasure (c : ComplexMeasure X) : LocallyFiniteComplexMeasure X :=
  ⟨c.re.toJordanDecomposition.posPart, c.re.toJordanDecomposition.negPart,
   c.im.toJordanDecomposition.posPart, c.im.toJordanDecomposition.negPart⟩

@[simp]
theorem ofComplexMeasure_rePos (c : ComplexMeasure X) :
    (ofComplexMeasure c).rePos = c.re.toJordanDecomposition.posPart := by rfl

@[simp]
theorem ofComplexMeasure_reNeg (c : ComplexMeasure X) :
    (ofComplexMeasure c).reNeg = c.re.toJordanDecomposition.negPart := by rfl

@[simp]
theorem ofComplexMeasure_imPos (c : ComplexMeasure X) :
    (ofComplexMeasure c).imPos = c.im.toJordanDecomposition.posPart := by rfl

@[simp]
theorem ofComplexMeasure_imNeg (c : ComplexMeasure X) :
    (ofComplexMeasure c).imNeg = c.im.toJordanDecomposition.negPart := by rfl

instance instIsLocallyFiniteComplexMeasureOfComplexMeasure [TopologicalSpace X]
    (c : ComplexMeasure X) : IsLocallyFiniteComplexMeasure (ofComplexMeasure c) where
  rePos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure c.re.toJordanDecomposition.posPart)
  reNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure c.re.toJordanDecomposition.negPart)
  imPos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure c.im.toJordanDecomposition.posPart)
  imNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure c.im.toJordanDecomposition.negPart)

/-- Complex measure `f · μ` with complex-valued density `f : X → ℂ` against a positive base
measure `μ`, decomposed into positive and negative real and imaginary densities. -/
def withDensity (μ : Measure X) (f : X → ℂ) : LocallyFiniteComplexMeasure X where
  rePos := μ.withDensity (fun x ↦ ENNReal.ofReal (max (f x).re 0))
  reNeg := μ.withDensity (fun x ↦ ENNReal.ofReal (max (-(f x).re) 0))
  imPos := μ.withDensity (fun x ↦ ENNReal.ofReal (max (f x).im 0))
  imNeg := μ.withDensity (fun x ↦ ENNReal.ofReal (max (-(f x).im) 0))

@[simp]
theorem withDensity_rePos (μ : Measure X) (f : X → ℂ) :
    (withDensity μ f).rePos = μ.withDensity (fun x ↦ ENNReal.ofReal (max (f x).re 0)) := by rfl

@[simp]
theorem withDensity_reNeg (μ : Measure X) (f : X → ℂ) :
    (withDensity μ f).reNeg = μ.withDensity (fun x ↦ ENNReal.ofReal (max (-(f x).re) 0)) := by rfl

@[simp]
theorem withDensity_imPos (μ : Measure X) (f : X → ℂ) :
    (withDensity μ f).imPos = μ.withDensity (fun x ↦ ENNReal.ofReal (max (f x).im 0)) := by rfl

@[simp]
theorem withDensity_imNeg (μ : Measure X) (f : X → ℂ) :
    (withDensity μ f).imNeg = μ.withDensity (fun x ↦ ENNReal.ofReal (max (-(f x).im) 0)) := by rfl

instance instIsLocallyFiniteComplexMeasureWithDensity [TopologicalSpace X]
    (μ : Measure X) (f : X → ℂ)
    [IsLocallyFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal ‖f x‖))] :
    IsLocallyFiniteComplexMeasure (withDensity μ f) where
  rePos_locallyFinite := Measure.isLocallyFiniteMeasure_of_le <|
    withDensity_mono <| ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal <|
      max_le ((le_abs_self _).trans (Complex.abs_re_le_norm (f x))) (norm_nonneg _)
  reNeg_locallyFinite := Measure.isLocallyFiniteMeasure_of_le <|
    withDensity_mono <| ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal <|
      max_le ((le_abs_self _).trans ((abs_neg _).trans_le (Complex.abs_re_le_norm (f x))))
        (norm_nonneg _)
  imPos_locallyFinite := Measure.isLocallyFiniteMeasure_of_le <|
    withDensity_mono <| ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal <|
      max_le ((le_abs_self _).trans (Complex.abs_im_le_norm (f x))) (norm_nonneg _)
  imNeg_locallyFinite := Measure.isLocallyFiniteMeasure_of_le <|
    withDensity_mono <| ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal <|
      max_le ((le_abs_self _).trans ((abs_neg _).trans_le (Complex.abs_im_le_norm (f x))))
        (norm_nonneg _)

/-- Restriction of a complex measure `ν` to a subset `s : Set X`. -/
def restrict (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    LocallyFiniteComplexMeasure X where
  rePos := ν.rePos.restrict s
  reNeg := ν.reNeg.restrict s
  imPos := ν.imPos.restrict s
  imNeg := ν.imNeg.restrict s

@[simp]
theorem restrict_rePos (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    (ν.restrict s).rePos = ν.rePos.restrict s := by rfl

@[simp]
theorem restrict_reNeg (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    (ν.restrict s).reNeg = ν.reNeg.restrict s := by rfl

@[simp]
theorem restrict_imPos (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    (ν.restrict s).imPos = ν.imPos.restrict s := by rfl

@[simp]
theorem restrict_imNeg (ν : LocallyFiniteComplexMeasure X) (s : Set X) :
    (ν.restrict s).imNeg = ν.imNeg.restrict s := by rfl

@[simp]
theorem restrict_univ (ν : LocallyFiniteComplexMeasure X) : ν.restrict Set.univ = ν := by
  ext <;> simp

@[simp]
theorem restrict_empty (ν : LocallyFiniteComplexMeasure X) : ν.restrict ∅ = 0 := by
  ext <;> simp

instance instIsLocallyFiniteComplexMeasureRestrict [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] (s : Set X) :
    IsLocallyFiniteComplexMeasure (ν.restrict s) where
  rePos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (ν.rePos.restrict s))
  reNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (ν.reNeg.restrict s))
  imPos_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (ν.imPos.restrict s))
  imNeg_locallyFinite := inferInstanceAs (IsLocallyFiniteMeasure (ν.imNeg.restrict s))

/-- Pushforward of a complex measure `ν` along a map `φ : X → Y`. -/
def map {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X) (φ : X → Y) :
    LocallyFiniteComplexMeasure Y where
  rePos := ν.rePos.map φ
  reNeg := ν.reNeg.map φ
  imPos := ν.imPos.map φ
  imNeg := ν.imNeg.map φ

@[simp]
theorem map_rePos {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X) (φ : X → Y) :
    (ν.map φ).rePos = ν.rePos.map φ := by rfl

@[simp]
theorem map_reNeg {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X) (φ : X → Y) :
    (ν.map φ).reNeg = ν.reNeg.map φ := by rfl

@[simp]
theorem map_imPos {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X) (φ : X → Y) :
    (ν.map φ).imPos = ν.imPos.map φ := by rfl

@[simp]
theorem map_imNeg {Y : Type*} [MeasurableSpace Y] (ν : LocallyFiniteComplexMeasure X) (φ : X → Y) :
    (ν.map φ).imNeg = ν.imNeg.map φ := by rfl

@[simp]
theorem map_id (ν : LocallyFiniteComplexMeasure X) : ν.map id = ν := by
  ext <;> simp

/-! ### 4. Dominating measure, polar density, and total variation -/

/-- Canonical positive dominating measure
$\sigma_\nu = \mu_{\mathrm{re}}^+ + \mu_{\mathrm{re}}^- + \mu_{\mathrm{im}}^+ +
\mu_{\mathrm{im}}^-$. -/
def dominatingMeasure (ν : LocallyFiniteComplexMeasure X) : Measure X :=
  ν.rePos + ν.reNeg + ν.imPos + ν.imNeg

theorem dominatingMeasure_def (ν : LocallyFiniteComplexMeasure X) :
    ν.dominatingMeasure = ν.rePos + ν.reNeg + ν.imPos + ν.imNeg := by rfl

theorem rePos_le_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.rePos ≤ ν.dominatingMeasure :=
  Measure.le_add_right (Measure.le_add_right (Measure.le_add_right le_rfl))

theorem reNeg_le_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.reNeg ≤ ν.dominatingMeasure :=
  Measure.le_add_right (Measure.le_add_right (Measure.le_add_left le_rfl))

theorem imPos_le_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.imPos ≤ ν.dominatingMeasure :=
  Measure.le_add_right (Measure.le_add_left le_rfl)

theorem imNeg_le_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.imNeg ≤ ν.dominatingMeasure :=
  Measure.le_add_left le_rfl

theorem rePos_absolutelyContinuous_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.rePos ≪ ν.dominatingMeasure :=
  Measure.absolutelyContinuous_of_le (rePos_le_dominatingMeasure ν)

theorem reNeg_absolutelyContinuous_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.reNeg ≪ ν.dominatingMeasure :=
  Measure.absolutelyContinuous_of_le (reNeg_le_dominatingMeasure ν)

theorem imPos_absolutelyContinuous_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.imPos ≪ ν.dominatingMeasure :=
  Measure.absolutelyContinuous_of_le (imPos_le_dominatingMeasure ν)

theorem imNeg_absolutelyContinuous_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.imNeg ≪ ν.dominatingMeasure :=
  Measure.absolutelyContinuous_of_le (imNeg_le_dominatingMeasure ν)

private theorem sigmaFinite_components (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] :
    SigmaFinite ν.rePos ∧ SigmaFinite ν.reNeg ∧
    SigmaFinite ν.imPos ∧ SigmaFinite ν.imNeg :=
  ⟨Measure.sigmaFinite_of_le ν.dominatingMeasure (rePos_le_dominatingMeasure ν),
   Measure.sigmaFinite_of_le ν.dominatingMeasure (reNeg_le_dominatingMeasure ν),
   Measure.sigmaFinite_of_le ν.dominatingMeasure (imPos_le_dominatingMeasure ν),
   Measure.sigmaFinite_of_le ν.dominatingMeasure (imNeg_le_dominatingMeasure ν)⟩

private theorem sigmaFinite_of_components {ν : LocallyFiniteComplexMeasure X}
    (h1 : SigmaFinite ν.rePos) (h2 : SigmaFinite ν.reNeg)
    (h3 : SigmaFinite ν.imPos) (h4 : SigmaFinite ν.imNeg) :
    SigmaFinite ν.dominatingMeasure := by
  unfold dominatingMeasure
  exact Add.sigmaFinite _ _

/-- The dominating measure of a locally finite complex measure is locally finite. -/
theorem isLocallyFiniteMeasure_dominatingMeasure [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteMeasure ν.dominatingMeasure := by
  unfold dominatingMeasure
  have h12 := isLocallyFiniteMeasure_add ν.rePos ν.reNeg
  have h123 := isLocallyFiniteMeasure_add (ν.rePos + ν.reNeg) ν.imPos
  exact isLocallyFiniteMeasure_add (ν.rePos + ν.reNeg + ν.imPos) ν.imNeg

/-- On a second-countable topological space, the dominating measure of a locally finite complex
measure is $\sigma$-finite. -/
theorem sigmaFinite_dominatingMeasure [TopologicalSpace X] [SecondCountableTopology X]
    (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] :
    SigmaFinite ν.dominatingMeasure := by
  have := isLocallyFiniteMeasure_dominatingMeasure ν
  infer_instance

/-- Complex Radon–Nikodym density $h_\nu = d\nu / d\sigma_\nu : X \to \mathbb{C}$ with respect
to the canonical dominating measure $\sigma_\nu$. -/
def polarDensity (ν : LocallyFiniteComplexMeasure X) (x : X) : ℂ :=
  ⟨(ν.rePos.rnDeriv ν.dominatingMeasure x).toReal -
      (ν.reNeg.rnDeriv ν.dominatingMeasure x).toReal,
   (ν.imPos.rnDeriv ν.dominatingMeasure x).toReal -
      (ν.imNeg.rnDeriv ν.dominatingMeasure x).toReal⟩

theorem polarDensity_def (ν : LocallyFiniteComplexMeasure X) (x : X) :
    ν.polarDensity x =
      ⟨(ν.rePos.rnDeriv ν.dominatingMeasure x).toReal -
          (ν.reNeg.rnDeriv ν.dominatingMeasure x).toReal,
       (ν.imPos.rnDeriv ν.dominatingMeasure x).toReal -
          (ν.imNeg.rnDeriv ν.dominatingMeasure x).toReal⟩ := by rfl

private theorem measurable_complex_mk {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x ↦ (⟨f x, g x⟩ : ℂ)) =
      fun x ↦ (f x : ℂ) + (g x : ℂ) * Complex.I := by
    ext x
    refine Complex.ext ?_ ?_ <;> simp
  rw [heq]
  fun_prop

@[fun_prop]
theorem measurable_polarDensity (ν : LocallyFiniteComplexMeasure X) :
    Measurable ν.polarDensity :=
  measurable_complex_mk
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal))
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal))

/-- Total-variation measure $|\nu| = \lVert h_\nu \rVert \, \sigma_\nu$ of a complex measure
`ν`, defined via the Radon–Nikodym derivative with respect to its dominating measure. -/
def totalVariation (ν : LocallyFiniteComplexMeasure X) : Measure X :=
  ν.dominatingMeasure.withDensity (fun x ↦ ENNReal.ofReal ‖ν.polarDensity x‖)

theorem totalVariation_def (ν : LocallyFiniteComplexMeasure X) :
    ν.totalVariation =
      ν.dominatingMeasure.withDensity (fun x ↦ ENNReal.ofReal ‖ν.polarDensity x‖) := by rfl

/-- The total variation of any complex measure is bounded above by its dominating measure. -/
theorem totalVariation_le_dominatingMeasure (ν : LocallyFiniteComplexMeasure X) :
    ν.totalVariation ≤ ν.dominatingMeasure := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [totalVariation_def, withDensity_apply _ hs]
  set σ := ν.dominatingMeasure
  have hpt : ∀ x : X, ENNReal.ofReal ‖ν.polarDensity x‖ ≤
      ν.rePos.rnDeriv σ x + ν.reNeg.rnDeriv σ x + ν.imPos.rnDeriv σ x + ν.imNeg.rnDeriv σ x := by
    intro x
    have hnorm : ‖ν.polarDensity x‖ ≤
        (ν.rePos.rnDeriv σ x).toReal + (ν.reNeg.rnDeriv σ x).toReal +
        (ν.imPos.rnDeriv σ x).toReal + (ν.imNeg.rnDeriv σ x).toReal := by
      calc ‖ν.polarDensity x‖
          ≤ |(ν.polarDensity x).re| + |(ν.polarDensity x).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ ((ν.rePos.rnDeriv σ x).toReal + (ν.reNeg.rnDeriv σ x).toReal) +
            ((ν.imPos.rnDeriv σ x).toReal + (ν.imNeg.rnDeriv σ x).toReal) := by
            gcongr
            · exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
            · exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
        _ = _ := by ring
    calc ENNReal.ofReal ‖ν.polarDensity x‖
        ≤ ENNReal.ofReal ((ν.rePos.rnDeriv σ x).toReal + (ν.reNeg.rnDeriv σ x).toReal +
            (ν.imPos.rnDeriv σ x).toReal + (ν.imNeg.rnDeriv σ x).toReal) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal (ν.rePos.rnDeriv σ x).toReal +
          ENNReal.ofReal (ν.reNeg.rnDeriv σ x).toReal +
          ENNReal.ofReal (ν.imPos.rnDeriv σ x).toReal +
          ENNReal.ofReal (ν.imNeg.rnDeriv σ x).toReal := by
          rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
              ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
              ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      _ ≤ ν.rePos.rnDeriv σ x + ν.reNeg.rnDeriv σ x +
          ν.imPos.rnDeriv σ x + ν.imNeg.rnDeriv σ x :=
          add_le_add (add_le_add (add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le)
            ENNReal.ofReal_toReal_le) ENNReal.ofReal_toReal_le
  calc ∫⁻ x in s, ENNReal.ofReal ‖ν.polarDensity x‖ ∂σ
      ≤ ∫⁻ x in s, (ν.rePos.rnDeriv σ x + ν.reNeg.rnDeriv σ x +
          ν.imPos.rnDeriv σ x + ν.imNeg.rnDeriv σ x) ∂σ :=
        setLIntegral_mono' hs fun x _ ↦ hpt x
    _ = (∫⁻ x in s, ν.rePos.rnDeriv σ x ∂σ) + (∫⁻ x in s, ν.reNeg.rnDeriv σ x ∂σ) +
        (∫⁻ x in s, ν.imPos.rnDeriv σ x ∂σ) + (∫⁻ x in s, ν.imNeg.rnDeriv σ x ∂σ) := by
        have hm1 : Measurable (ν.rePos.rnDeriv σ) := Measure.measurable_rnDeriv _ _
        rw [lintegral_add_left (by fun_prop : Measurable fun x ↦
              ν.rePos.rnDeriv σ x + ν.reNeg.rnDeriv σ x + ν.imPos.rnDeriv σ x),
            lintegral_add_left (by fun_prop : Measurable fun x ↦
              ν.rePos.rnDeriv σ x + ν.reNeg.rnDeriv σ x),
            lintegral_add_left hm1]
    _ ≤ ν.rePos s + ν.reNeg s + ν.imPos s + ν.imNeg s :=
        add_le_add (add_le_add (add_le_add (Measure.setLIntegral_rnDeriv_le s)
          (Measure.setLIntegral_rnDeriv_le s)) (Measure.setLIntegral_rnDeriv_le s))
          (Measure.setLIntegral_rnDeriv_le s)
    _ = σ s := rfl

/-- The total-variation measure of a locally finite complex measure is locally finite. -/
theorem isLocallyFiniteMeasure_totalVariation [TopologicalSpace X]
    (ν : LocallyFiniteComplexMeasure X) [IsLocallyFiniteComplexMeasure ν] :
    IsLocallyFiniteMeasure ν.totalVariation := by
  have := isLocallyFiniteMeasure_dominatingMeasure ν
  exact Measure.isLocallyFiniteMeasure_of_le (totalVariation_le_dominatingMeasure ν)

/-- Change of dominating measure: whenever `τ` is a $\sigma$-finite measure dominating
`ν.dominatingMeasure` (and `ν.dominatingMeasure` is $\sigma$-finite), `ν.totalVariation` equals
$\lVert d\nu / d\tau \rVert \, \tau$. -/
theorem totalVariation_eq_withDensity_of_dominating
    (ν : LocallyFiniteComplexMeasure X) [SigmaFinite ν.dominatingMeasure]
    (τ : Measure X) [SigmaFinite τ] (hdom : ν.dominatingMeasure ≪ τ) :
    ν.totalVariation = τ.withDensity (fun x ↦ ENNReal.ofReal ‖(
      ⟨(ν.rePos.rnDeriv τ x).toReal - (ν.reNeg.rnDeriv τ x).toReal,
       (ν.imPos.rnDeriv τ x).toReal - (ν.imNeg.rnDeriv τ x).toReal⟩ : ℂ)‖) := by
  set σ := ν.dominatingMeasure
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν
  have h1 := Measure.rnDeriv_mul_rnDeriv (κ := τ) (rePos_absolutelyContinuous_dominatingMeasure ν)
  have h2 := Measure.rnDeriv_mul_rnDeriv (κ := τ) (reNeg_absolutelyContinuous_dominatingMeasure ν)
  have h3 := Measure.rnDeriv_mul_rnDeriv (κ := τ) (imPos_absolutelyContinuous_dominatingMeasure ν)
  have h4 := Measure.rnDeriv_mul_rnDeriv (κ := τ) (imNeg_absolutelyContinuous_dominatingMeasure ν)
  have hσ_top : ∀ᵐ x ∂τ, σ.rnDeriv τ x ≠ ∞ := Measure.rnDeriv_ne_top σ τ
  have hae : (fun x ↦ ENNReal.ofReal ‖(
      ⟨(ν.rePos.rnDeriv τ x).toReal - (ν.reNeg.rnDeriv τ x).toReal,
       (ν.imPos.rnDeriv τ x).toReal - (ν.imNeg.rnDeriv τ x).toReal⟩ : ℂ)‖) =ᵐ[τ]
      fun x ↦ σ.rnDeriv τ x * ENNReal.ofReal ‖ν.polarDensity x‖ := by
    filter_upwards [h1, h2, h3, h4, hσ_top] with x hx1 hx2 hx3 hx4 hxσ
    have hcx : (⟨(ν.rePos.rnDeriv τ x).toReal - (ν.reNeg.rnDeriv τ x).toReal,
        (ν.imPos.rnDeriv τ x).toReal - (ν.imNeg.rnDeriv τ x).toReal⟩ : ℂ) =
        ((σ.rnDeriv τ x).toReal : ℂ) * ν.polarDensity x := by
      rw [← hx1, ← hx2, ← hx3, ← hx4]
      simp only [Pi.mul_apply, ENNReal.toReal_mul, polarDensity]
      refine Complex.ext ?_ ?_ <;> simp <;> ring
    rw [hcx, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hxσ]
  rw [withDensity_congr_ae hae]
  change _ = τ.withDensity (σ.rnDeriv τ * (ENNReal.ofReal ∘ fun a ↦ ‖ν.polarDensity a‖))
  rw [withDensity_mul τ (Measure.measurable_rnDeriv σ τ)
      (ENNReal.measurable_ofReal.comp (measurable_polarDensity ν).norm),
    Measure.withDensity_rnDeriv_eq σ τ hdom, totalVariation_def]
  rfl

@[simp]
theorem totalVariation_zero : (0 : LocallyFiniteComplexMeasure X).totalVariation = 0 := by
  refine le_antisymm ?_ (Measure.zero_le _)
  have hdom : (0 : LocallyFiniteComplexMeasure X).dominatingMeasure = 0 := by
    simp [dominatingMeasure]
  exact hdom ▸ totalVariation_le_dominatingMeasure 0

/-- The total variation of a positive measure embedded via `ofMeasure` is the measure itself. -/
theorem totalVariation_ofMeasure (μ : Measure X) [SigmaFinite μ] :
    (ofMeasure μ).totalVariation = μ := by
  have hdom : (ofMeasure μ).dominatingMeasure = μ := by simp [dominatingMeasure]
  have hsf : SigmaFinite (ofMeasure μ).dominatingMeasure := by rw [hdom]; infer_instance
  rw [totalVariation_eq_withDensity_of_dominating (ofMeasure μ) μ (by rw [hdom])]
  have hae : (fun x ↦ ENNReal.ofReal ‖(
      ⟨((ofMeasure μ).rePos.rnDeriv μ x).toReal - ((ofMeasure μ).reNeg.rnDeriv μ x).toReal,
       ((ofMeasure μ).imPos.rnDeriv μ x).toReal - ((ofMeasure μ).imNeg.rnDeriv μ x).toReal⟩ :
        ℂ)‖) =ᵐ[μ] 1 := by
    filter_upwards [Measure.rnDeriv_self μ, Measure.rnDeriv_zero μ] with x hx1 hx0
    simp only [ofMeasure_rePos, ofMeasure_reNeg, ofMeasure_imPos, ofMeasure_imNeg,
      hx1, hx0, Pi.zero_apply, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero, Pi.one_apply]
    change ENNReal.ofReal ‖(1 : ℂ)‖ = 1
    simp
  rw [withDensity_congr_ae hae, withDensity_one]

/-- The total variation of `withDensity μ f` is `μ.withDensity (fun x ↦ ENNReal.ofReal ‖f x‖)`. -/
theorem totalVariation_withDensity (μ : Measure X) [SigmaFinite μ]
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    (withDensity μ f).totalVariation = μ.withDensity (fun x ↦ ENNReal.ofReal ‖f x‖) := by
  set ν := withDensity μ f
  have hre : AEMeasurable (fun x ↦ (f x).re) μ :=
    Complex.measurable_re.comp_aemeasurable hf.aemeasurable
  have him : AEMeasurable (fun x ↦ (f x).im) μ :=
    Complex.measurable_im.comp_aemeasurable hf.aemeasurable
  have : SigmaFinite ν.dominatingMeasure :=
    sigmaFinite_of_components (SigmaFinite.withDensity_ofReal _) (SigmaFinite.withDensity_ofReal _)
      (SigmaFinite.withDensity_ofReal _) (SigmaFinite.withDensity_ofReal _)
  have hdom : ν.dominatingMeasure ≪ μ := by
    unfold dominatingMeasure
    exact (((withDensity_absolutelyContinuous μ _).add_left
      (withDensity_absolutelyContinuous μ _)).add_left
      (withDensity_absolutelyContinuous μ _)).add_left
      (withDensity_absolutelyContinuous μ _)
  rw [totalVariation_eq_withDensity_of_dominating ν μ hdom]
  have h1 := Measure.rnDeriv_withDensity₀ μ
    (ENNReal.measurable_ofReal.comp_aemeasurable (hre.sup (aemeasurable_const (b := (0 : ℝ)))))
  have h2 := Measure.rnDeriv_withDensity₀ μ
    (ENNReal.measurable_ofReal.comp_aemeasurable (hre.neg.sup (aemeasurable_const (b := (0 : ℝ)))))
  have h3 := Measure.rnDeriv_withDensity₀ μ
    (ENNReal.measurable_ofReal.comp_aemeasurable (him.sup (aemeasurable_const (b := (0 : ℝ)))))
  have h4 := Measure.rnDeriv_withDensity₀ μ
    (ENNReal.measurable_ofReal.comp_aemeasurable (him.neg.sup (aemeasurable_const (b := (0 : ℝ)))))
  refine withDensity_congr_ae ?_
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change (μ.withDensity fun x ↦ ENNReal.ofReal (max (f x).re 0)).rnDeriv μ x =
    ENNReal.ofReal (max (f x).re 0) at hx1
  change (μ.withDensity fun x ↦ ENNReal.ofReal (max (-(f x).re) 0)).rnDeriv μ x =
    ENNReal.ofReal (max (-(f x).re) 0) at hx2
  change (μ.withDensity fun x ↦ ENNReal.ofReal (max (f x).im 0)).rnDeriv μ x =
    ENNReal.ofReal (max (f x).im 0) at hx3
  change (μ.withDensity fun x ↦ ENNReal.ofReal (max (-(f x).im) 0)).rnDeriv μ x =
    ENNReal.ofReal (max (-(f x).im) 0) at hx4
  have hfc : (⟨(ν.rePos.rnDeriv μ x).toReal - (ν.reNeg.rnDeriv μ x).toReal,
      (ν.imPos.rnDeriv μ x).toReal - (ν.imNeg.rnDeriv μ x).toReal⟩ : ℂ) = f x := by
    simp only [ν, withDensity_rePos, withDensity_reNeg, withDensity_imPos, withDensity_imNeg] at *
    rw [hx1, hx2, hx3, hx4,
      ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _), ENNReal.toReal_ofReal (le_max_right _ _)]
    refine Complex.ext ?_ ?_
    · dsimp; cases le_total 0 (f x).re <;> simp [*]
    · dsimp; cases le_total 0 (f x).im <;> simp [*]
  rw [hfc]

/-- Negation preserves the total-variation measure. -/
@[simp]
theorem totalVariation_neg (ν : LocallyFiniteComplexMeasure X) :
    (-ν).totalVariation = ν.totalVariation := by
  have hdom : (-ν).dominatingMeasure = ν.dominatingMeasure := by
    simp only [dominatingMeasure, neg_rePos, neg_reNeg, neg_imPos, neg_imNeg]
    abel
  have hpolar : ∀ x, (-ν).polarDensity x = -ν.polarDensity x := by
    intro x
    simp only [polarDensity, neg_rePos, neg_reNeg, neg_imPos, neg_imNeg, hdom]
    refine Complex.ext ?_ ?_ <;> simp
  simp only [totalVariation_def, hdom, hpolar, norm_neg]

/-- Complex scalar multiplication scales the total-variation measure by `‖c‖`. -/
theorem totalVariation_smul (c : ℂ) (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] :
    (c • ν).totalVariation = ν.totalVariation.withDensity (fun _ ↦ ENNReal.ofReal ‖c‖) := by
  set σ := ν.dominatingMeasure
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν
  have hsmul_sf (r : ℝ) (μ : Measure X) [SigmaFinite μ] :
      SigmaFinite (ENNReal.ofReal r • μ) := by
    have : ENNReal.ofReal r • μ = (ENNReal.ofReal r).toNNReal • μ := by
      simp [ENNReal.smul_def, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    rw [this]; infer_instance
  have hcomb_sf (r₁ r₂ r₃ r₄ : ℝ) :
      SigmaFinite (ENNReal.ofReal r₁ • ν.rePos + ENNReal.ofReal r₂ • ν.reNeg +
        ENNReal.ofReal r₃ • ν.imPos + ENNReal.ofReal r₄ • ν.imNeg) := by
    have := hsmul_sf r₁ ν.rePos; have := hsmul_sf r₂ ν.reNeg
    have := hsmul_sf r₃ ν.imPos; have := hsmul_sf r₄ ν.imNeg
    exact Add.sigmaFinite _ _
  have : SigmaFinite (c • ν).dominatingMeasure :=
    sigmaFinite_of_components (hcomb_sf _ _ _ _) (hcomb_sf _ _ _ _)
      (hcomb_sf _ _ _ _) (hcomb_sf _ _ _ _)
  have hcomb_ac (r₁ r₂ r₃ r₄ : ℝ) :
      (ENNReal.ofReal r₁ • ν.rePos + ENNReal.ofReal r₂ • ν.reNeg +
       ENNReal.ofReal r₃ • ν.imPos + ENNReal.ofReal r₄ • ν.imNeg) ≪ σ :=
    ((((rePos_absolutelyContinuous_dominatingMeasure ν).smul_left _).add_left
      ((reNeg_absolutelyContinuous_dominatingMeasure ν).smul_left _)).add_left
      ((imPos_absolutelyContinuous_dominatingMeasure ν).smul_left _)).add_left
      ((imNeg_absolutelyContinuous_dominatingMeasure ν).smul_left _)
  have hdom : (c • ν).dominatingMeasure ≪ σ := by
    unfold dominatingMeasure
    exact (((hcomb_ac _ _ _ _).add_left (hcomb_ac _ _ _ _)).add_left
      (hcomb_ac _ _ _ _)).add_left (hcomb_ac _ _ _ _)
  rw [totalVariation_eq_withDensity_of_dominating (c • ν) σ hdom]
  have hcomb_rn (r₁ r₂ r₃ r₄ : ℝ) :
      (ENNReal.ofReal r₁ • ν.rePos + ENNReal.ofReal r₂ • ν.reNeg +
       ENNReal.ofReal r₃ • ν.imPos + ENNReal.ofReal r₄ • ν.imNeg).rnDeriv σ =ᵐ[σ]
      fun x ↦ ENNReal.ofReal r₁ * ν.rePos.rnDeriv σ x +
        ENNReal.ofReal r₂ * ν.reNeg.rnDeriv σ x +
        ENNReal.ofReal r₃ * ν.imPos.rnDeriv σ x +
        ENNReal.ofReal r₄ * ν.imNeg.rnDeriv σ x := by
    have := hsmul_sf r₁ ν.rePos; have := hsmul_sf r₂ ν.reNeg
    have := hsmul_sf r₃ ν.imPos; have := hsmul_sf r₄ ν.imNeg
    filter_upwards [Measure.rnDeriv_add'
        (ENNReal.ofReal r₁ • ν.rePos + ENNReal.ofReal r₂ • ν.reNeg + ENNReal.ofReal r₃ • ν.imPos)
        (ENNReal.ofReal r₄ • ν.imNeg) σ,
      Measure.rnDeriv_add'
        (ENNReal.ofReal r₁ • ν.rePos + ENNReal.ofReal r₂ • ν.reNeg)
        (ENNReal.ofReal r₃ • ν.imPos) σ,
      Measure.rnDeriv_add'
        (ENNReal.ofReal r₁ • ν.rePos) (ENNReal.ofReal r₂ • ν.reNeg) σ,
      Measure.rnDeriv_smul_left_of_ne_top' ν.rePos σ ENNReal.ofReal_ne_top,
      Measure.rnDeriv_smul_left_of_ne_top' ν.reNeg σ ENNReal.ofReal_ne_top,
      Measure.rnDeriv_smul_left_of_ne_top' ν.imPos σ ENNReal.ofReal_ne_top,
      Measure.rnDeriv_smul_left_of_ne_top' ν.imNeg σ ENNReal.ofReal_ne_top]
      with x ha1 ha2 ha3 hs1 hs2 hs3 hs4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [ha1, ha2, ha3, hs1, hs2, hs3, hs4]
  have hae : (fun x ↦ ENNReal.ofReal ‖(
      ⟨((c • ν).rePos.rnDeriv σ x).toReal - ((c • ν).reNeg.rnDeriv σ x).toReal,
       ((c • ν).imPos.rnDeriv σ x).toReal - ((c • ν).imNeg.rnDeriv σ x).toReal⟩ : ℂ)‖) =ᵐ[σ]
      fun x ↦ ENNReal.ofReal ‖ν.polarDensity x‖ * ENNReal.ofReal ‖c‖ := by
    filter_upwards [hcomb_rn (max c.re 0) (max (-c.re) 0) (max (-c.im) 0) (max c.im 0),
      hcomb_rn (max (-c.re) 0) (max c.re 0) (max c.im 0) (max (-c.im) 0),
      hcomb_rn (max c.im 0) (max (-c.im) 0) (max c.re 0) (max (-c.re) 0),
      hcomb_rn (max (-c.im) 0) (max c.im 0) (max (-c.re) 0) (max c.re 0),
      Measure.rnDeriv_ne_top ν.rePos σ, Measure.rnDeriv_ne_top ν.reNeg σ,
      Measure.rnDeriv_ne_top ν.imPos σ, Measure.rnDeriv_ne_top ν.imNeg σ]
      with x hrp hrn hip hin hf1 hf2 hf3 hf4
    have hprod : (⟨((c • ν).rePos.rnDeriv σ x).toReal - ((c • ν).reNeg.rnDeriv σ x).toReal,
        ((c • ν).imPos.rnDeriv σ x).toReal - ((c • ν).imNeg.rnDeriv σ x).toReal⟩ : ℂ) =
        c * ν.polarDensity x := by
      simp only [complex_smul_rePos, complex_smul_reNeg, complex_smul_imPos, complex_smul_imNeg]
      rw [hrp, hrn, hip, hin]
      have hmul_ne (r : ℝ) {a : ℝ≥0∞} (ha : a ≠ ∞) : ENNReal.ofReal r * a ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
      have hadd_ne {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) : a + b ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ha, hb⟩
      have hcomp_ne {r₁ r₂ r₃ r₄ : ℝ} :
          (ENNReal.ofReal r₁ * ν.rePos.rnDeriv σ x + ENNReal.ofReal r₂ * ν.reNeg.rnDeriv σ x +
           ENNReal.ofReal r₃ * ν.imPos.rnDeriv σ x +
           ENNReal.ofReal r₄ * ν.imNeg.rnDeriv σ x).toReal =
          (ENNReal.ofReal r₁).toReal * (ν.rePos.rnDeriv σ x).toReal +
          (ENNReal.ofReal r₂).toReal * (ν.reNeg.rnDeriv σ x).toReal +
          (ENNReal.ofReal r₃).toReal * (ν.imPos.rnDeriv σ x).toReal +
          (ENNReal.ofReal r₄).toReal * (ν.imNeg.rnDeriv σ x).toReal := by
        rw [ENNReal.toReal_add
              (hadd_ne (hadd_ne (hmul_ne _ hf1) (hmul_ne _ hf2)) (hmul_ne _ hf3)) (hmul_ne _ hf4),
            ENNReal.toReal_add (hadd_ne (hmul_ne _ hf1) (hmul_ne _ hf2)) (hmul_ne _ hf3),
            ENNReal.toReal_add (hmul_ne _ hf1) (hmul_ne _ hf2)]
        simp only [ENNReal.toReal_mul]
      rw [hcomp_ne, hcomp_ne, hcomp_ne, hcomp_ne]
      simp only [ENNReal.toReal_ofReal (le_max_right _ _)]
      have hmax (t : ℝ) : max t 0 - max (-t) 0 = t := by
        cases le_total 0 t <;> simp [*]
      refine Complex.ext ?_ ?_
      · dsimp [σ, polarDensity]
        simp only [Complex.mul_re]
        linear_combination
          ((ν.rePos.rnDeriv σ x).toReal - (ν.reNeg.rnDeriv σ x).toReal) * hmax c.re -
          ((ν.imPos.rnDeriv σ x).toReal - (ν.imNeg.rnDeriv σ x).toReal) * hmax c.im
      · dsimp [σ, polarDensity]
        simp only [Complex.mul_im]
        linear_combination
          ((ν.imPos.rnDeriv σ x).toReal - (ν.imNeg.rnDeriv σ x).toReal) * hmax c.re +
          ((ν.rePos.rnDeriv σ x).toReal - (ν.reNeg.rnDeriv σ x).toReal) * hmax c.im
    rw [hprod, norm_mul, mul_comm ‖c‖, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [withDensity_congr_ae hae]
  change σ.withDensity ((fun x ↦ ENNReal.ofReal ‖ν.polarDensity x‖) *
    (fun _ ↦ ENNReal.ofReal ‖c‖)) = _
  rw [withDensity_mul σ (by fun_prop) measurable_const]
  rfl

private theorem add_dominatingMeasure_eq (ν₁ ν₂ : LocallyFiniteComplexMeasure X) :
    (ν₁ + ν₂).dominatingMeasure = ν₁.dominatingMeasure + ν₂.dominatingMeasure := by
  simp only [dominatingMeasure, add_rePos, add_reNeg, add_imPos, add_imNeg]
  abel

private theorem add_totalVariation_withDensity_pair
    (ν₁ ν₂ : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν₁.dominatingMeasure] [SigmaFinite ν₂.dominatingMeasure] :
    let τ := ν₁.dominatingMeasure + ν₂.dominatingMeasure
    let g₁ := fun x ↦ (⟨(ν₁.rePos.rnDeriv τ x).toReal - (ν₁.reNeg.rnDeriv τ x).toReal,
      (ν₁.imPos.rnDeriv τ x).toReal - (ν₁.imNeg.rnDeriv τ x).toReal⟩ : ℂ)
    let g₂ := fun x ↦ (⟨(ν₂.rePos.rnDeriv τ x).toReal - (ν₂.reNeg.rnDeriv τ x).toReal,
      (ν₂.imPos.rnDeriv τ x).toReal - (ν₂.imNeg.rnDeriv τ x).toReal⟩ : ℂ)
    ν₁.totalVariation = τ.withDensity (fun x ↦ ENNReal.ofReal ‖g₁ x‖) ∧
    ν₂.totalVariation = τ.withDensity (fun x ↦ ENNReal.ofReal ‖g₂ x‖) ∧
    (ν₁ + ν₂).totalVariation = τ.withDensity (fun x ↦ ENNReal.ofReal ‖g₁ x + g₂ x‖) := by
  intro τ g₁ g₂
  have : SigmaFinite τ := Add.sigmaFinite _ _
  have : SigmaFinite (ν₁ + ν₂).dominatingMeasure := by
    rw [add_dominatingMeasure_eq]; infer_instance
  have h1 := totalVariation_eq_withDensity_of_dominating ν₁ τ
    (Measure.AbsolutelyContinuous.rfl.add_right ν₂.dominatingMeasure)
  have h2 := totalVariation_eq_withDensity_of_dominating ν₂ τ
    (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      simp only [τ, add_apply, add_eq_zero] at hs
      exact hs.2)
  have h12 := totalVariation_eq_withDensity_of_dominating (ν₁ + ν₂) τ
    ((add_dominatingMeasure_eq ν₁ ν₂) ▸ Measure.AbsolutelyContinuous.rfl)
  refine ⟨h1, h2, ?_⟩
  rw [h12]
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν₁
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν₂
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_add' ν₁.rePos ν₂.rePos τ,
    Measure.rnDeriv_add' ν₁.reNeg ν₂.reNeg τ,
    Measure.rnDeriv_add' ν₁.imPos ν₂.imPos τ,
    Measure.rnDeriv_add' ν₁.imNeg ν₂.imNeg τ,
    Measure.rnDeriv_ne_top ν₁.rePos τ, Measure.rnDeriv_ne_top ν₂.rePos τ,
    Measure.rnDeriv_ne_top ν₁.reNeg τ, Measure.rnDeriv_ne_top ν₂.reNeg τ,
    Measure.rnDeriv_ne_top ν₁.imPos τ, Measure.rnDeriv_ne_top ν₂.imPos τ,
    Measure.rnDeriv_ne_top ν₁.imNeg τ, Measure.rnDeriv_ne_top ν₂.imNeg τ]
    with x hrp hrn hip hin hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
  have hsum : (⟨((ν₁ + ν₂).rePos.rnDeriv τ x).toReal - ((ν₁ + ν₂).reNeg.rnDeriv τ x).toReal,
      ((ν₁ + ν₂).imPos.rnDeriv τ x).toReal - ((ν₁ + ν₂).imNeg.rnDeriv τ x).toReal⟩ : ℂ) =
      g₁ x + g₂ x := by
    simp only [add_rePos, add_reNeg, add_imPos, add_imNeg]
    rw [hrp, hrn, hip, hin]
    simp only [Pi.add_apply, ENNReal.toReal_add hf1 hf2, ENNReal.toReal_add hf3 hf4,
      ENNReal.toReal_add hf5 hf6, ENNReal.toReal_add hf7 hf8, g₁, g₂]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  rw [hsum]

/-- Triangle inequality `|ν₁ + ν₂| ≤ |ν₁| + |ν₂|` for total variation. -/
theorem totalVariation_add_le (ν₁ ν₂ : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν₁.dominatingMeasure] [SigmaFinite ν₂.dominatingMeasure] :
    (ν₁ + ν₂).totalVariation ≤ ν₁.totalVariation + ν₂.totalVariation := by
  obtain ⟨h1, h2, h12⟩ := add_totalVariation_withDensity_pair ν₁ ν₂
  set τ := ν₁.dominatingMeasure + ν₂.dominatingMeasure
  set g₁ := fun x ↦ (⟨(ν₁.rePos.rnDeriv τ x).toReal - (ν₁.reNeg.rnDeriv τ x).toReal,
    (ν₁.imPos.rnDeriv τ x).toReal - (ν₁.imNeg.rnDeriv τ x).toReal⟩ : ℂ)
  have hg₁_meas : Measurable g₁ := measurable_complex_mk (by fun_prop) (by fun_prop)
  rw [h1, h2, h12, ← withDensity_add_left (by fun_prop : Measurable fun x ↦ ENNReal.ofReal ‖g₁ x‖)]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq
    (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))

/-- Triangle inequality `|ν₁ - ν₂| ≤ |ν₁| + |ν₂|` for total variation. -/
theorem totalVariation_sub_le (ν₁ ν₂ : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν₁.dominatingMeasure] [SigmaFinite ν₂.dominatingMeasure] :
    (ν₁ - ν₂).totalVariation ≤ ν₁.totalVariation + ν₂.totalVariation := by
  have hdom : (-ν₂).dominatingMeasure = ν₂.dominatingMeasure := by
    simp only [dominatingMeasure, neg_rePos, neg_reNeg, neg_imPos, neg_imNeg]
    abel
  have : SigmaFinite (-ν₂).dominatingMeasure := hdom ▸ ‹SigmaFinite ν₂.dominatingMeasure›
  rw [sub_eq_add_neg, ← totalVariation_neg ν₂]
  exact totalVariation_add_le ν₁ (-ν₂)

/-- Additivity of total variation `|ν₁ + ν₂| = |ν₁| + |ν₂|` when `|ν₁| ⟂ₘ |ν₂|`. -/
theorem totalVariation_add_of_mutuallySingular (ν₁ ν₂ : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν₁.dominatingMeasure] [SigmaFinite ν₂.dominatingMeasure]
    (h : ν₁.totalVariation ⟂ₘ ν₂.totalVariation) :
    (ν₁ + ν₂).totalVariation = ν₁.totalVariation + ν₂.totalVariation := by
  obtain ⟨h1, h2, h12⟩ := add_totalVariation_withDensity_pair ν₁ ν₂
  set τ := ν₁.dominatingMeasure + ν₂.dominatingMeasure
  set g₁ := fun x ↦ (⟨(ν₁.rePos.rnDeriv τ x).toReal - (ν₁.reNeg.rnDeriv τ x).toReal,
    (ν₁.imPos.rnDeriv τ x).toReal - (ν₁.imNeg.rnDeriv τ x).toReal⟩ : ℂ)
  set g₂ := fun x ↦ (⟨(ν₂.rePos.rnDeriv τ x).toReal - (ν₂.reNeg.rnDeriv τ x).toReal,
    (ν₂.imPos.rnDeriv τ x).toReal - (ν₂.imNeg.rnDeriv τ x).toReal⟩ : ℂ)
  have hg₁_meas : Measurable g₁ := measurable_complex_mk (by fun_prop) (by fun_prop)
  have hg₂_meas : Measurable g₂ := measurable_complex_mk (by fun_prop) (by fun_prop)
  rw [h1, h2, h12, ← withDensity_add_left (by fun_prop : Measurable fun x ↦ ENNReal.ofReal ‖g₁ x‖)]
  set S := h.nullSet
  have hS : MeasurableSet S := h.measurableSet_nullSet
  have hg₁S : ∀ᵐ x ∂τ.restrict S, g₁ x = 0 := by
    have h0 : (τ.withDensity (fun x ↦ ENNReal.ofReal ‖g₁ x‖)) S = 0 := h1 ▸ h.measure_nullSet
    rw [withDensity_apply _ hS,
      lintegral_eq_zero_iff (by fun_prop : Measurable fun x ↦ ENNReal.ofReal ‖g₁ x‖)] at h0
    filter_upwards [h0] with x hx
    simpa [ENNReal.ofReal_eq_zero] using hx
  have hg₂S : ∀ᵐ x ∂τ.restrict Sᶜ, g₂ x = 0 := by
    have h0 : (τ.withDensity (fun x ↦ ENNReal.ofReal ‖g₂ x‖)) Sᶜ = 0 :=
      h2 ▸ h.measure_compl_nullSet
    rw [withDensity_apply _ hS.compl,
      lintegral_eq_zero_iff (by fun_prop : Measurable fun x ↦ ENNReal.ofReal ‖g₂ x‖)] at h0
    filter_upwards [h0] with x hx
    simpa [ENNReal.ofReal_eq_zero] using hx
  refine withDensity_congr_ae ?_
  refine ae_of_ae_restrict_of_ae_restrict_compl S ?_ ?_
  · filter_upwards [hg₁S] with x hx
    simp [hx]
  · filter_upwards [hg₂S] with x hx
    simp [hx]

/-- The total variation of `ofSignedMeasure s` agrees with Mathlib's
`SignedMeasure.totalVariation`. -/
theorem totalVariation_ofSignedMeasure (s : SignedMeasure X) :
    (ofSignedMeasure s).totalVariation = s.totalVariation := by
  set p := s.toJordanDecomposition.posPart
  set n := s.toJordanDecomposition.negPart
  have heq : ofSignedMeasure s = ofMeasure p + -ofMeasure n := by
    ext <;> simp [ofSignedMeasure, p, n]
  have hp : (ofMeasure p).totalVariation = p := totalVariation_ofMeasure p
  have hn : (-ofMeasure n).totalVariation = n := by
    rw [totalVariation_neg, totalVariation_ofMeasure]
  have hms : (ofMeasure p).totalVariation ⟂ₘ (-ofMeasure n).totalVariation := by
    rw [hp, hn]
    exact s.toJordanDecomposition.mutuallySingular
  have : SigmaFinite (ofMeasure p).dominatingMeasure := by
    have : (ofMeasure p).dominatingMeasure = p := by simp [dominatingMeasure]
    rw [this]; infer_instance
  have : SigmaFinite (-ofMeasure n).dominatingMeasure := by
    have : (-ofMeasure n).dominatingMeasure = n := by simp [dominatingMeasure]
    rw [this]; infer_instance
  rw [heq, totalVariation_add_of_mutuallySingular (ofMeasure p) (-ofMeasure n) hms, hp, hn]
  rfl

/-- Total variation of `ofComplexMeasure c` is bounded by `|c.re| + |c.im|`. -/
theorem totalVariation_ofComplexMeasure_le (c : ComplexMeasure X) :
    (ofComplexMeasure c).totalVariation ≤ c.re.totalVariation + c.im.totalVariation := by
  have heq : ofComplexMeasure c =
      ofSignedMeasure c.re + Complex.I • ofSignedMeasure c.im := by
    ext <;> simp [ofComplexMeasure, ofSignedMeasure, complex_smul_rePos, complex_smul_reNeg,
      complex_smul_imPos, complex_smul_imNeg]
  have hdom_re : (ofSignedMeasure c.re).dominatingMeasure = c.re.totalVariation := by
    simp [dominatingMeasure, ofSignedMeasure, SignedMeasure.totalVariation]
  have hdom_im : (ofSignedMeasure c.im).dominatingMeasure = c.im.totalVariation := by
    simp [dominatingMeasure, ofSignedMeasure, SignedMeasure.totalVariation]
  have : SigmaFinite (ofSignedMeasure c.re).dominatingMeasure := hdom_re ▸ inferInstance
  have : SigmaFinite (ofSignedMeasure c.im).dominatingMeasure := hdom_im ▸ inferInstance
  have : SigmaFinite (Complex.I • ofSignedMeasure c.im).dominatingMeasure := by
    have : (Complex.I • ofSignedMeasure c.im).dominatingMeasure = c.im.totalVariation := by
      simp [dominatingMeasure, ofSignedMeasure, complex_smul_rePos, complex_smul_reNeg,
        complex_smul_imPos, complex_smul_imNeg, SignedMeasure.totalVariation]
    rw [this]; infer_instance
  rw [heq]
  calc (ofSignedMeasure c.re + Complex.I • ofSignedMeasure c.im).totalVariation
      ≤ (ofSignedMeasure c.re).totalVariation +
          (Complex.I • ofSignedMeasure c.im).totalVariation :=
        totalVariation_add_le _ _
    _ = c.re.totalVariation + c.im.totalVariation := by
        rw [totalVariation_ofSignedMeasure, totalVariation_smul, totalVariation_ofSignedMeasure]
        simp

/-- Total variation commutes with restriction to a measurable set `s`. -/
theorem totalVariation_restrict (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] {s : Set X} (hs : MeasurableSet s) :
    (ν.restrict s).totalVariation = ν.totalVariation.restrict s := by
  set σ := ν.dominatingMeasure
  have hdom_eq : (ν.restrict s).dominatingMeasure = σ.restrict s := by
    ext t _
    simp [σ, dominatingMeasure]
  have : SigmaFinite (ν.restrict s).dominatingMeasure := hdom_eq ▸ inferInstance
  have hdom : (ν.restrict s).dominatingMeasure ≪ σ :=
    hdom_eq ▸ Measure.restrict_le_self.absolutelyContinuous
  rw [totalVariation_eq_withDensity_of_dominating (ν.restrict s) σ hdom]
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν
  have hae : (fun x ↦ ENNReal.ofReal ‖(
      ⟨((ν.restrict s).rePos.rnDeriv σ x).toReal - ((ν.restrict s).reNeg.rnDeriv σ x).toReal,
       ((ν.restrict s).imPos.rnDeriv σ x).toReal - ((ν.restrict s).imNeg.rnDeriv σ x).toReal⟩ :
        ℂ)‖) =ᵐ[σ] s.indicator (fun x ↦ ENNReal.ofReal ‖ν.polarDensity x‖) := by
    filter_upwards [Measure.rnDeriv_restrict ν.rePos σ hs,
      Measure.rnDeriv_restrict ν.reNeg σ hs,
      Measure.rnDeriv_restrict ν.imPos σ hs,
      Measure.rnDeriv_restrict ν.imNeg σ hs] with x h1 h2 h3 h4
    simp only [restrict_rePos, restrict_reNeg, restrict_imPos, restrict_imNeg]
    rw [h1, h2, h3, h4]
    by_cases hx : x ∈ s
    · dsimp [σ, polarDensity]
      simp [hx]
    · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, ENNReal.toReal_zero, sub_self,
        ENNReal.ofReal_eq_zero, norm_le_zero_iff]
      refine Complex.ext rfl rfl
  rw [withDensity_congr_ae hae, withDensity_indicator hs, ← restrict_withDensity hs]
  rfl

/-- The polar density $h_\nu = d\nu / d\sigma_\nu$ satisfies $\lVert h_\nu(x) \rVert \le 1$
$\sigma_\nu$-almost everywhere whenever $\sigma_\nu$ is $\sigma$-finite. -/
theorem norm_polarDensity_ae_le_one (ν : LocallyFiniteComplexMeasure X)
    [SigmaFinite ν.dominatingMeasure] :
    ∀ᵐ x ∂ν.dominatingMeasure, ‖ν.polarDensity x‖ ≤ 1 := by
  have h1 := Measure.rnDeriv_le_one_of_le (totalVariation_le_dominatingMeasure ν)
  have h2 := Measure.rnDeriv_withDensity ν.dominatingMeasure
    (ENNReal.measurable_ofReal.comp (measurable_polarDensity ν).norm)
  filter_upwards [h1, h2] with x hx1 hx2
  change (ν.dominatingMeasure.withDensity
    (fun a ↦ ENNReal.ofReal ‖ν.polarDensity a‖)).rnDeriv ν.dominatingMeasure x ≤ 1 at hx1
  change (ν.dominatingMeasure.withDensity
    (fun a ↦ ENNReal.ofReal ‖ν.polarDensity a‖)).rnDeriv ν.dominatingMeasure x =
    ENNReal.ofReal ‖ν.polarDensity x‖ at hx2
  rw [hx2] at hx1
  exact ENNReal.ofReal_le_one.mp hx1

private theorem integrableOn_weighted_rnDeriv {Z : Type*} [MeasurableSpace Z]
    {μ τ : Measure Z} {s : Set Z} (hμτ : μ ≤ τ) (hτs : τ s < ∞)
    {w : Z → ℝ} (hw_meas : Measurable w) (hw_bdd : ∀ z, |w z| ≤ 1) :
    IntegrableOn (fun z ↦ w z * (μ.rnDeriv τ z).toReal) s τ := by
  have : IsFiniteMeasure (τ.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hτs⟩
  have hrn_le : μ.rnDeriv τ ≤ᵐ[τ.restrict s] 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun A hA _ ↦ ?_
    simp only [Pi.one_apply, _root_.MeasureTheory.setLIntegral_one]
    rw [Measure.restrict_restrict hA, Measure.restrict_apply hA]
    exact (Measure.setLIntegral_rnDeriv_le _).trans (hμτ _)
  refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (hs := hτs.ne))
    (hw_meas.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards [hrn_le] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hto : (μ.rnDeriv τ z).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hz).trans_eq ENNReal.toReal_one
  exact (mul_le_mul (hw_bdd z) hto ENNReal.toReal_nonneg zero_le_one).trans_eq (mul_one 1)

private theorem integrableOn_norm_polarDensity
    (ν : LocallyFiniteComplexMeasure X) [SigmaFinite ν.dominatingMeasure]
    {s : Set X} (hs : ν.dominatingMeasure s < ∞) :
    IntegrableOn (fun x ↦ ‖ν.polarDensity x‖) s ν.dominatingMeasure := by
  have : IsFiniteMeasure (ν.dominatingMeasure.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs⟩
  refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (hs := hs.ne))
    (measurable_polarDensity ν).norm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (norm_polarDensity_ae_le_one ν)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hx

/-- Total variation of a pushforward is bounded by the pushforward of the total variation:
`|(φ_* ν)| ≤ φ_* |ν|`. -/
theorem totalVariation_map_le {Y : Type*} [MeasurableSpace Y]
    (ν : LocallyFiniteComplexMeasure X) [SigmaFinite ν.dominatingMeasure]
    {φ : X → Y} (hφ : Measurable φ) [SigmaFinite (ν.map φ).dominatingMeasure] :
    (ν.map φ).totalVariation ≤ ν.totalVariation.map φ := by
  set σ := ν.dominatingMeasure
  set σY := (ν.map φ).dominatingMeasure
  have hσY : σY = σ.map φ := by
    simp only [σY, σ, dominatingMeasure, map_rePos, map_reNeg, map_imPos, map_imNeg,
      Measure.map_add _ _ hφ]
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components (ν.map φ)
  let hY := (ν.map φ).polarDensity
  let u : Y → ℂ := fun y ↦ if hY y = 0 then 0 else (starRingEnd ℂ (hY y)) / (‖hY y‖ : ℂ)
  have hu_meas : Measurable u := by
    refine Measurable.ite ((measurable_polarDensity (ν.map φ)) (measurableSet_singleton 0))
      measurable_const ?_
    exact (Complex.continuous_conj.measurable.comp (measurable_polarDensity (ν.map φ))).div
      (Complex.continuous_ofReal.measurable.comp (measurable_polarDensity (ν.map φ)).norm)
  have hu_norm : ∀ y, ‖u y‖ ≤ 1 := by
    intro y; dsimp [u]; split_ifs with hy
    · simp
    · rw [norm_div, RingHomIsometric.norm_map, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hy)]
  have hu_mul : ∀ y, (u y * hY y).re = ‖hY y‖ := by
    intro y; dsimp [u]; split_ifs with hy
    · simp [hy]
    · have hconj : starRingEnd ℂ (hY y) * hY y = ((‖hY y‖ : ℂ) ^ 2) := by
        rw [Complex.conj_mul', sq]
      rw [div_mul_eq_mul_div, hconj, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)),
        Complex.ofReal_re]
  have hw_re_bdd : ∀ y, |(u y).re| ≤ 1 := fun y ↦
    (Complex.abs_re_le_norm (u y)).trans (hu_norm y)
  have hw_im_bdd : ∀ y, |-(u y).im| ≤ 1 := fun y ↦ by
    rw [abs_neg]; exact (Complex.abs_im_le_norm (u y)).trans (hu_norm y)
  have hfin : ∀ t : Set Y, MeasurableSet t → σY t < ∞ →
      (ν.map φ).totalVariation t ≤ (ν.totalVariation.map φ) t := by
    intro t ht ht_fin
    have hσt : σ (φ ⁻¹' t) < ∞ := by rwa [hσY, Measure.map_apply hφ ht] at ht_fin
    have hpair (μ : Measure X) [SigmaFinite μ] (hμσ : μ ≤ σ) (w : Y → ℝ)
        (hw_meas : Measurable w) :
        ∫ y in t, w y * ((μ.map φ).rnDeriv σY y).toReal ∂σY =
          ∫ x in φ ⁻¹' t, w (φ x) * (μ.rnDeriv σ x).toReal ∂σ := by
      have hμY_le : μ.map φ ≤ σY := hσY ▸ Measure.map_mono hμσ hφ
      have : SigmaFinite (μ.map φ) := Measure.sigmaFinite_of_le σY hμY_le
      simp_rw [mul_comm (w _)]
      rw [setIntegral_toReal_rnDeriv_mul hμY_le.absolutelyContinuous ht,
        setIntegral_map ht hw_meas.aestronglyMeasurable hφ.aemeasurable,
        setIntegral_toReal_rnDeriv_mul hμσ.absolutelyContinuous (hφ ht)]
    have hY1 := integrableOn_weighted_rnDeriv (rePos_le_dominatingMeasure (ν.map φ)) ht_fin
      (w := fun y ↦ (u y).re) (by fun_prop) hw_re_bdd
    have hY2 := integrableOn_weighted_rnDeriv (reNeg_le_dominatingMeasure (ν.map φ)) ht_fin
      (w := fun y ↦ (u y).re) (by fun_prop) hw_re_bdd
    have hY3 := integrableOn_weighted_rnDeriv (imPos_le_dominatingMeasure (ν.map φ)) ht_fin
      (w := fun y ↦ -(u y).im) (by fun_prop) hw_im_bdd
    have hY4 := integrableOn_weighted_rnDeriv (imNeg_le_dominatingMeasure (ν.map φ)) ht_fin
      (w := fun y ↦ -(u y).im) (by fun_prop) hw_im_bdd
    have hX1 := integrableOn_weighted_rnDeriv (rePos_le_dominatingMeasure ν) hσt
      (w := fun x ↦ (u (φ x)).re) (by fun_prop) (fun x ↦ hw_re_bdd (φ x))
    have hX2 := integrableOn_weighted_rnDeriv (reNeg_le_dominatingMeasure ν) hσt
      (w := fun x ↦ (u (φ x)).re) (by fun_prop) (fun x ↦ hw_re_bdd (φ x))
    have hX3 := integrableOn_weighted_rnDeriv (imPos_le_dominatingMeasure ν) hσt
      (w := fun x ↦ -(u (φ x)).im) (by fun_prop) (fun x ↦ hw_im_bdd (φ x))
    have hX4 := integrableOn_weighted_rnDeriv (imNeg_le_dominatingMeasure ν) hσt
      (w := fun x ↦ -(u (φ x)).im) (by fun_prop) (fun x ↦ hw_im_bdd (φ x))
    have hid_int : ∫ y in t, ‖hY y‖ ∂σY =
        ∫ x in φ ⁻¹' t, (u (φ x) * ν.polarDensity x).re ∂σ := by
      have hlhs : ∫ y in t, ‖hY y‖ ∂σY =
          ((∫ y in t, (u y).re * ((ν.map φ).rePos.rnDeriv σY y).toReal ∂σY) -
           (∫ y in t, (u y).re * ((ν.map φ).reNeg.rnDeriv σY y).toReal ∂σY)) +
          ((∫ y in t, -(u y).im * ((ν.map φ).imPos.rnDeriv σY y).toReal ∂σY) -
           (∫ y in t, -(u y).im * ((ν.map φ).imNeg.rnDeriv σY y).toReal ∂σY)) := by
        rw [← integral_sub hY1 hY2, ← integral_sub hY3 hY4]
        have hadd := integral_add (hY1.sub hY2) (hY3.sub hY4)
        simp only [Pi.sub_apply] at hadd
        rw [← hadd]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [← hu_mul y]
        simp only [hY, polarDensity, Complex.mul_re]
        ring
      have hrhs : ∫ x in φ ⁻¹' t, (u (φ x) * ν.polarDensity x).re ∂σ =
          ((∫ x in φ ⁻¹' t, (u (φ x)).re * (ν.rePos.rnDeriv σ x).toReal ∂σ) -
           (∫ x in φ ⁻¹' t, (u (φ x)).re * (ν.reNeg.rnDeriv σ x).toReal ∂σ)) +
          ((∫ x in φ ⁻¹' t, -(u (φ x)).im * (ν.imPos.rnDeriv σ x).toReal ∂σ) -
           (∫ x in φ ⁻¹' t, -(u (φ x)).im * (ν.imNeg.rnDeriv σ x).toReal ∂σ)) := by
        rw [← integral_sub hX1 hX2, ← integral_sub hX3 hX4]
        have hadd := integral_add (hX1.sub hX2) (hX3.sub hX4)
        simp only [Pi.sub_apply] at hadd
        rw [← hadd]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        simp only [polarDensity, Complex.mul_re]
        ring
      rw [hlhs, hrhs]
      simp only [map_rePos, map_reNeg, map_imPos, map_imNeg]
      rw [hpair ν.rePos (rePos_le_dominatingMeasure ν) (fun y ↦ (u y).re) (by fun_prop),
          hpair ν.reNeg (reNeg_le_dominatingMeasure ν) (fun y ↦ (u y).re) (by fun_prop),
          hpair ν.imPos (imPos_le_dominatingMeasure ν) (fun y ↦ -(u y).im) (by fun_prop),
          hpair ν.imNeg (imNeg_le_dominatingMeasure ν) (fun y ↦ -(u y).im) (by fun_prop)]
    have hdom_X := integrableOn_norm_polarDensity ν hσt
    have hdom_Y := integrableOn_norm_polarDensity (ν.map φ) ht_fin
    have hreal_le : ∫ y in t, ‖hY y‖ ∂σY ≤ ∫ x in φ ⁻¹' t, ‖ν.polarDensity x‖ ∂σ := by
      rw [hid_int]
      refine setIntegral_mono_on ?_ hdom_X (hφ ht) fun x _ ↦ ?_
      · refine Integrable.mono' (g := fun x ↦ ‖ν.polarDensity x‖) hdom_X
          ((Complex.measurable_re.comp ((hu_meas.comp hφ).mul
            (measurable_polarDensity ν))).aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
        calc |(u (φ x) * ν.polarDensity x).re|
            ≤ ‖u (φ x) * ν.polarDensity x‖ := Complex.abs_re_le_norm _
          _ = ‖u (φ x)‖ * ‖ν.polarDensity x‖ := norm_mul _ _
          _ ≤ 1 * ‖ν.polarDensity x‖ := mul_le_mul_of_nonneg_right (hu_norm _) (norm_nonneg _)
          _ = ‖ν.polarDensity x‖ := one_mul _
      · calc (u (φ x) * ν.polarDensity x).re
            ≤ ‖u (φ x) * ν.polarDensity x‖ := Complex.re_le_norm _
          _ = ‖u (φ x)‖ * ‖ν.polarDensity x‖ := norm_mul _ _
          _ ≤ 1 * ‖ν.polarDensity x‖ := mul_le_mul_of_nonneg_right (hu_norm _) (norm_nonneg _)
          _ = ‖ν.polarDensity x‖ := one_mul _
    rw [totalVariation_def, withDensity_apply _ ht,
      Measure.map_apply hφ ht, totalVariation_def, withDensity_apply _ (hφ ht)]
    rw [← ofReal_integral_eq_lintegral_ofReal hdom_Y (ae_of_all _ fun _ ↦ norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hdom_X (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine Measure.le_iff.mpr fun t ht ↦ ?_
  have hunion : (⋃ n, t ∩ spanningSets σY n) = t := by
    rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hmono : Monotone (fun n ↦ t ∩ spanningSets σY n) :=
    fun _ _ hmn ↦ inter_subset_inter_right t (fun _ hx ↦ spanningSets_mono hmn hx)
  conv_lhs => rw [← hunion, hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  calc (ν.map φ).totalVariation (t ∩ spanningSets σY n)
      ≤ (ν.totalVariation.map φ) (t ∩ spanningSets σY n) :=
        hfin _ (ht.inter (measurableSet_spanningSets σY n))
          ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top σY n))
    _ ≤ (ν.totalVariation.map φ) t := measure_mono inter_subset_left

/-- Total variation commutes with pushforward along a measurable equivalence `e : X ≃ᵐ Y`. -/
theorem totalVariation_map_equiv {Y : Type*} [MeasurableSpace Y]
    (ν : LocallyFiniteComplexMeasure X) [SigmaFinite ν.dominatingMeasure] (e : X ≃ᵐ Y) :
    (ν.map e).totalVariation = ν.totalVariation.map e := by
  set σ := ν.dominatingMeasure
  have hσY : (ν.map e).dominatingMeasure = σ.map e := by
    simp only [σ, dominatingMeasure, map_rePos, map_reNeg, map_imPos, map_imNeg,
      Measure.map_add _ _ e.measurable]
  obtain ⟨_, _, _, _⟩ := sigmaFinite_components ν
  have : SigmaFinite (σ.map e) := e.sigmaFinite_map
  have hae : (fun x ↦ (ν.map e).polarDensity (e x)) =ᵐ[σ] ν.polarDensity := by
    filter_upwards [e.measurableEmbedding.rnDeriv_map ν.rePos σ,
      e.measurableEmbedding.rnDeriv_map ν.reNeg σ,
      e.measurableEmbedding.rnDeriv_map ν.imPos σ,
      e.measurableEmbedding.rnDeriv_map ν.imNeg σ] with x h1 h2 h3 h4
    simp only [polarDensity, map_rePos, map_reNeg, map_imPos, map_imNeg, hσY]
    rw [h1, h2, h3, h4]
  ext t ht
  rw [totalVariation_def, withDensity_apply _ ht, hσY,
    setLIntegral_map ht (by fun_prop) e.measurable,
    Measure.map_apply e.measurable ht, totalVariation_def, withDensity_apply _ (e.measurable ht)]
  refine setLIntegral_congr_fun_ae (e.measurable ht) ?_
  filter_upwards [hae] with x hx _
  simp [hx]

end LocallyFiniteComplexMeasure

end PaperLib.MeasureTheory
