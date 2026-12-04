/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric

/-!
# The Cheeger Constant, Cheeger Sets, and Prescribed Mean Curvature Energy

This module develops the variational foundation for Cheeger problems and the associated prescribed
mean curvature functional on finite-dimensional real inner product spaces:

1. **Cheeger ratio, Cheeger constant, and Cheeger sets**: for a set `D ⊆ E`, we define the
   perimeter-to-volume ratio `PaperLib.Analysis.BoundedVariation.cheegerRatio D = P(D) / volume D`,
   the Cheeger constant `PaperLib.Analysis.BoundedVariation.cheegerConstantOn D` as the infimum of
   `cheegerRatio Ω` over all null-measurable subsets `Ω ⊆ D` of strictly positive finite volume
   (`0 < volume Ω` and `volume Ω < ⊤`), Cheeger sets
   `PaperLib.Analysis.BoundedVariation.IsCheegerSet D Ω`, self-Cheeger sets
   `PaperLib.Analysis.BoundedVariation.IsSelfCheeger D`, and maximal Cheeger sets
   `PaperLib.Analysis.BoundedVariation.IsMaximalCheegerSet D M` (requiring `IsCheegerSet D M` and
   `Ω ≤ᵐ[volume] M` for every Cheeger set `Ω` of `D`, yielding essential uniqueness). Restricting
   competitors to null-measurable finite-volume sets guarantees compatibility with De Giorgi's
   distributional perimeter and avoids `⊤ / ⊤ = 0` collapse on infinite-volume domains.
2. **Prescribed mean curvature energy functional**: for a curvature parameter `lam : ℝ` and a set
   `Ω ⊆ E`, we define the extended-real functional
   `PaperLib.Analysis.BoundedVariation.prescribedCurvatureEnergy lam Ω`, equal to
   `P(Ω) - lam * volume.real Ω` when `volume Ω < ⊤` and `P(Ω) < ⊤` and `⊤` otherwise (avoiding
   indeterminate `∞ - ∞` forms and totalized-volume artifacts at `⊤`), together with the infimal
   energy `PaperLib.Analysis.BoundedVariation.cheegerMinEnergy lam D` over null-measurable
   finite-volume subsets `Ω ⊆ D` and its minimizers
   `PaperLib.Analysis.BoundedVariation.IsCheegerEnergyMinimizer lam D Ω`.
3. **Foundational properties**: monotonicity in both `D` and `lam`, explicit finite lower bounds on
   finite-measure ambient sets, exact threshold characterizations
   `cheegerMinEnergy lam D = 0 ↔ ENNReal.ofReal lam ≤ cheegerConstantOn D` and
   `cheegerMinEnergy lam D < 0 ↔ cheegerConstantOn D < ENNReal.ofReal lam` (valid on arbitrary
   domains including infinite-volume sets), equivalence between Cheeger sets and positive-volume
   minimizers at `lam = (cheegerConstantOn D).toReal`, concavity of
   `lam ↦ (cheegerMinEnergy lam D).toReal`, and exact computation
   `cheegerConstantOn (Metric.ball c r) = ENNReal.ofReal (Module.finrank ℝ E / r)` with
   self-Cheeger and maximal Cheeger properties on Euclidean balls.
4. **Concrete Euclidean witnesses**: explicit computations on the planar unit disk verifying
   non-vacuity and sharpness.

## Main definitions

* `PaperLib.Analysis.BoundedVariation.cheegerRatio`
* `PaperLib.Analysis.BoundedVariation.cheegerConstantOn`
* `PaperLib.Analysis.BoundedVariation.IsCheegerSet`
* `PaperLib.Analysis.BoundedVariation.IsSelfCheeger`
* `PaperLib.Analysis.BoundedVariation.IsMaximalCheegerSet`
* `PaperLib.Analysis.BoundedVariation.prescribedCurvatureEnergy`
* `PaperLib.Analysis.BoundedVariation.cheegerMinEnergy`
* `PaperLib.Analysis.BoundedVariation.IsCheegerEnergyMinimizer`

## Main results

* `PaperLib.Analysis.BoundedVariation.cheegerConstantOn_mul_volume_le_perimeter`
* `PaperLib.Analysis.BoundedVariation.cheegerConstantOn_ball`,
  `PaperLib.Analysis.BoundedVariation.isSelfCheeger_ball`,
  `PaperLib.Analysis.BoundedVariation.isMaximalCheegerSet_ball`
* `PaperLib.Analysis.BoundedVariation.IsMaximalCheegerSet.ae_eq`
* `PaperLib.Analysis.BoundedVariation.neg_posPart_sub_mul_volume_le_cheegerMinEnergy`
* `PaperLib.Analysis.BoundedVariation.cheegerMinEnergy_eq_zero_iff`,
  `PaperLib.Analysis.BoundedVariation.cheegerMinEnergy_lt_zero_iff`
* `PaperLib.Analysis.BoundedVariation.IsCheegerSet.isCheegerEnergyMinimizer`,
  `PaperLib.Analysis.BoundedVariation.IsCheegerEnergyMinimizer.isCheegerSet`
* `PaperLib.Analysis.BoundedVariation.concaveOn_univ_cheegerMinEnergy_toReal`

## References

* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, doi:10.1017/cbo9781139108133.
* E. Giusti, *Minimal Surfaces and Functions of Bounded Variation*, Birkhäuser, 1984,
  doi:10.1007/978-1-4684-9486-0.
* B. Kawohl and T. Lachand-Robert, *Characterization of Cheeger sets for convex subsets of the
  plane*, Pacific J. Math. 225 (2006), 103–118, doi:10.2140/pjm.2006.225.103.
* G. Buttazzo, G. Carlier, and M. Comte, *On the selection of maximal Cheeger sets*, Differential
  Integral Equations 20 (2007), 991–1004, doi:10.57262/die/1356039307.
* A. Figalli, F. Maggi, and A. Pratelli, *A note on Cheeger sets*, Proc. Amer. Math. Soc. 137
  (2009), 2057–2062, doi:10.1090/s0002-9939-09-09795-0.
* V. Caselles, A. Chambolle, and M. Novaga, *Some remarks on uniqueness and regularity of Cheeger
  sets*, Rend. Semin. Mat. Univ. Padova 123 (2010), 191–201, doi:10.4171/rsmup/123-9.

All results are proved under standard Lean axioms without additional axioms.
-/

open Set Filter TopologicalSpace MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.Analysis.BoundedVariation

public section

noncomputable section

section GeneralMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E]

/-! ### Cheeger Ratio, Cheeger Constant, and Cheeger Sets -/

/-- The **Cheeger ratio** (perimeter-to-volume ratio) `P(D) / |D|` of a set `D ⊆ E`, computed with
respect to the ambient `volume` measure and the global De Giorgi perimeter
`TauCeti.perimeter volume ⊤ D` (under `ENNReal` division, so `0 / 0 = 0` and `a / ⊤ = 0`). -/
def cheegerRatio (D : Set E) : ℝ≥0∞ :=
  TauCeti.perimeter volume ⊤ D / volume D

/-- Definitional unfolding of `cheegerRatio`. -/
theorem cheegerRatio_def (D : Set E) :
    cheegerRatio D = TauCeti.perimeter volume ⊤ D / volume D := by
  rw [cheegerRatio]

/-- The Cheeger ratio of the empty set is `0`. -/
@[simp]
theorem cheegerRatio_empty : cheegerRatio (∅ : Set E) = 0 := by
  rw [cheegerRatio_def, TauCeti.perimeter_empty, measure_empty, ENNReal.zero_div]

/-- Almost-everywhere equal sets have the same Cheeger ratio. -/
theorem cheegerRatio_congr_ae {D₁ D₂ : Set E} (h : D₁ =ᵐ[volume] D₂) :
    cheegerRatio D₁ = cheegerRatio D₂ := by
  rw [cheegerRatio_def, cheegerRatio_def,
    TauCeti.perimeter_congr_ae (ae_restrict_of_ae h), measure_congr h]

/-- A null set has Cheeger ratio `0`. -/
theorem cheegerRatio_of_volume_eq_zero {D : Set E} (hD : volume D = 0) :
    cheegerRatio D = 0 := by
  rw [cheegerRatio_congr_ae (ae_eq_empty.2 hD), cheegerRatio_empty]

/-- Under `ENNReal` division, a set of infinite volume has Cheeger ratio `0`. -/
theorem cheegerRatio_of_volume_eq_top {D : Set E} (hD : volume D = ⊤) :
    cheegerRatio D = 0 := by
  rw [cheegerRatio_def, hD, ENNReal.div_top]

/-- The Cheeger ratio of an open ball `Metric.ball c r` of radius `r > 0` equals
`finrank ℝ E / r`. -/
theorem cheegerRatio_ball [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (c : E) {r : ℝ}
    (hr : 0 < r) :
    cheegerRatio (Metric.ball c r) = ENNReal.ofReal (Module.finrank ℝ E / r) := by
  rw [cheegerRatio_def, TauCeti.perimeter_ball_eq_ofReal_div_mul]
  exact ENNReal.mul_div_cancel_right (Metric.measure_ball_pos volume c hr).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne

/-- The **Cheeger constant** of a set `D ⊆ E`, defined as the infimum of the Cheeger ratios
`P(Ω) / |Ω|` over all null-measurable subsets `Ω ⊆ D` of strictly positive finite volume. -/
def cheegerConstantOn (D : Set E) : ℝ≥0∞ :=
  ⨅ (Ω : Set E) (_ : Ω ⊆ D) (_ : NullMeasurableSet Ω volume) (_ : 0 < volume Ω)
    (_ : volume Ω < ⊤), cheegerRatio Ω

/-- Definitional unfolding of `cheegerConstantOn`. -/
theorem cheegerConstantOn_def (D : Set E) :
    cheegerConstantOn D =
      ⨅ (Ω : Set E) (_ : Ω ⊆ D) (_ : NullMeasurableSet Ω volume) (_ : 0 < volume Ω)
        (_ : volume Ω < ⊤), cheegerRatio Ω := by
  rw [cheegerConstantOn]

/-- The Cheeger constant of the empty set is `⊤` (there are no positive-volume competitors). -/
@[simp]
theorem cheegerConstantOn_empty : cheegerConstantOn (∅ : Set E) = ⊤ := by
  rw [cheegerConstantOn_def]
  refine le_antisymm le_top (le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun _ ↦
    le_iInf fun hpos ↦ ?_)
  rw [subset_empty_iff.mp hΩ, measure_empty] at hpos
  exact False.elim (lt_irrefl 0 hpos)

/-- The Cheeger constant of `D` is bounded above by the Cheeger ratio of any null-measurable
subset `Ω ⊆ D` of strictly positive finite volume. -/
theorem cheegerConstantOn_le_of_subset {D Ω : Set E} (hΩ : Ω ⊆ D)
    (hm : NullMeasurableSet Ω volume) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    cheegerConstantOn D ≤ cheegerRatio Ω := by
  rw [cheegerConstantOn_def]
  exact iInf_le_of_le Ω <| iInf_le_of_le hΩ <| iInf_le_of_le hm <|
    iInf_le_of_le hpos <| iInf_le_of_le hfin le_rfl

/-- The Cheeger constant of a null-measurable set `D` of strictly positive finite volume is at most
its own Cheeger ratio. -/
theorem cheegerConstantOn_le_cheegerRatio {D : Set E} (hm : NullMeasurableSet D volume)
    (hD : 0 < volume D) (hfin : volume D < ⊤) :
    cheegerConstantOn D ≤ cheegerRatio D :=
  cheegerConstantOn_le_of_subset Subset.rfl hm hD hfin

/-- The Cheeger constant is antitone with respect to set inclusion. -/
theorem cheegerConstantOn_anti {D₁ D₂ : Set E} (h : D₁ ⊆ D₂) :
    cheegerConstantOn D₂ ≤ cheegerConstantOn D₁ := by
  rw [cheegerConstantOn_def (D := D₁)]
  exact le_iInf fun _ ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hpos ↦
    le_iInf fun hfin ↦ cheegerConstantOn_le_of_subset (hΩ.trans h) hm hpos hfin

/-- Fundamental Cheeger inequality: every null-measurable finite-volume subset `Ω ⊆ D` satisfies
`cheegerConstantOn D * volume Ω ≤ P(Ω)`. -/
theorem cheegerConstantOn_mul_volume_le_perimeter {D Ω : Set E} (hΩ : Ω ⊆ D)
    (hm : NullMeasurableSet Ω volume) (hfin : volume Ω < ⊤) :
    cheegerConstantOn D * volume Ω ≤ TauCeti.perimeter volume ⊤ Ω := by
  by_cases h0 : volume Ω = 0
  · simp [h0]
  have hpos : 0 < volume Ω := pos_iff_ne_zero.2 h0
  calc cheegerConstantOn D * volume Ω
      ≤ cheegerRatio Ω * volume Ω :=
        mul_le_mul_left (cheegerConstantOn_le_of_subset hΩ hm hpos hfin) (volume Ω)
    _ = TauCeti.perimeter volume ⊤ Ω / volume Ω * volume Ω := rfl
    _ = TauCeti.perimeter volume ⊤ Ω := ENNReal.div_mul_cancel h0 hfin.ne

/-- Upper bound for the Cheeger constant of an open ball of radius `r > 0`. -/
theorem cheegerConstantOn_ball_le [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (c : E)
    {r : ℝ} (hr : 0 < r) :
    cheegerConstantOn (Metric.ball c r) ≤ ENNReal.ofReal (Module.finrank ℝ E / r) := by
  rw [← cheegerRatio_ball c hr]
  exact cheegerConstantOn_le_cheegerRatio Metric.isOpen_ball.nullMeasurableSet
    (Metric.measure_ball_pos volume c hr) measure_ball_lt_top

/-- The Cheeger constant of any open ball of positive radius is finite. -/
theorem cheegerConstantOn_ball_lt_top [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (c : E) {r : ℝ} (hr : 0 < r) :
    cheegerConstantOn (Metric.ball c r) < ⊤ :=
  (cheegerConstantOn_ball_le c hr).trans_lt ENNReal.ofReal_lt_top

/-- A null-measurable subset `Ω ⊆ D` of strictly positive finite volume is a **Cheeger set** of
`D` if its Cheeger ratio attains `cheegerConstantOn D`. -/
def IsCheegerSet (D Ω : Set E) : Prop :=
  Ω ⊆ D ∧ NullMeasurableSet Ω volume ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
    cheegerRatio Ω = cheegerConstantOn D

/-- Characterization of `IsCheegerSet`. -/
theorem isCheegerSet_iff {D Ω : Set E} :
    IsCheegerSet D Ω ↔
      Ω ⊆ D ∧ NullMeasurableSet Ω volume ∧ 0 < volume Ω ∧ volume Ω < ⊤ ∧
        cheegerRatio Ω = cheegerConstantOn D :=
  Iff.rfl

/-- A Cheeger set of `D` is a subset of `D`. -/
theorem IsCheegerSet.subset {D Ω : Set E} (h : IsCheegerSet D Ω) : Ω ⊆ D :=
  h.1

/-- A Cheeger set of `D` is null-measurable. -/
theorem IsCheegerSet.nullMeasurableSet {D Ω : Set E} (h : IsCheegerSet D Ω) :
    NullMeasurableSet Ω volume :=
  h.2.1

/-- A Cheeger set of `D` has strictly positive volume. -/
theorem IsCheegerSet.volume_pos {D Ω : Set E} (h : IsCheegerSet D Ω) : 0 < volume Ω :=
  h.2.2.1

/-- A Cheeger set of `D` has finite volume. -/
theorem IsCheegerSet.volume_lt_top {D Ω : Set E} (h : IsCheegerSet D Ω) : volume Ω < ⊤ :=
  h.2.2.2.1

/-- The Cheeger ratio of a Cheeger set equals `cheegerConstantOn D`. -/
theorem IsCheegerSet.cheegerRatio_eq {D Ω : Set E} (h : IsCheegerSet D Ω) :
    cheegerRatio Ω = cheegerConstantOn D :=
  h.2.2.2.2

/-- Being a Cheeger set of `D` is preserved under `volume`-a.e. equality within `D`. -/
theorem IsCheegerSet.congr_ae {D Ω₁ Ω₂ : Set E} (h : IsCheegerSet D Ω₁) (hsub : Ω₂ ⊆ D)
    (hae : Ω₁ =ᵐ[volume] Ω₂) : IsCheegerSet D Ω₂ := by
  refine ⟨hsub, h.nullMeasurableSet.congr hae, ?_, ?_, ?_⟩
  · simpa only [← measure_congr hae] using h.volume_pos
  · simpa only [← measure_congr hae] using h.volume_lt_top
  · rw [← cheegerRatio_congr_ae hae, h.cheegerRatio_eq]

/-- A set `D ⊆ E` is **self-Cheeger** if `D` is a Cheeger set of itself. -/
def IsSelfCheeger (D : Set E) : Prop :=
  IsCheegerSet D D

/-- Characterization of `IsSelfCheeger`. -/
@[simp]
theorem isSelfCheeger_iff {D : Set E} : IsSelfCheeger D ↔ IsCheegerSet D D :=
  Iff.rfl

/-- A subset `M ⊆ D` is a **maximal Cheeger set** of `D` if `M` is a Cheeger set of `D` and
contains every Cheeger set of `D` up to a `volume`-null set (`Ω ≤ᵐ[volume] M`). -/
def IsMaximalCheegerSet (D M : Set E) : Prop :=
  IsCheegerSet D M ∧ ∀ Ω : Set E, IsCheegerSet D Ω → Ω ≤ᵐ[volume] M

/-- Characterization of `IsMaximalCheegerSet`. -/
theorem isMaximalCheegerSet_iff {D M : Set E} :
    IsMaximalCheegerSet D M ↔
      IsCheegerSet D M ∧ ∀ Ω : Set E, IsCheegerSet D Ω → Ω ≤ᵐ[volume] M :=
  Iff.rfl

/-- Any maximal Cheeger set of `D` is a Cheeger set of `D`. -/
theorem IsMaximalCheegerSet.isCheegerSet {D M : Set E} (hM : IsMaximalCheegerSet D M) :
    IsCheegerSet D M :=
  hM.1

/-- Any maximal Cheeger set of `D` is contained in `D`. -/
theorem IsMaximalCheegerSet.subset {D M : Set E} (hM : IsMaximalCheegerSet D M) : M ⊆ D :=
  hM.1.subset

/-- Every Cheeger set of `D` is almost everywhere contained in any maximal Cheeger set `M`. -/
theorem IsMaximalCheegerSet.ae_subset {D M Ω : Set E} (hM : IsMaximalCheegerSet D M)
    (hΩ : IsCheegerSet D Ω) : Ω ≤ᵐ[volume] M :=
  hM.2 Ω hΩ

/-- Every Cheeger set of `D` has null difference with any maximal Cheeger set `M`. -/
theorem IsMaximalCheegerSet.measure_diff_eq_zero {D M Ω : Set E} (hM : IsMaximalCheegerSet D M)
    (hΩ : IsCheegerSet D Ω) : volume (Ω \ M) = 0 :=
  MeasureTheory.ae_subset.mp (hM.ae_subset hΩ)

/-- Essential uniqueness of maximal Cheeger sets: any two maximal Cheeger sets of `D` agree
`volume`-almost everywhere. -/
theorem IsMaximalCheegerSet.ae_eq {D M₁ M₂ : Set E} (h₁ : IsMaximalCheegerSet D M₁)
    (h₂ : IsMaximalCheegerSet D M₂) : M₁ =ᵐ[volume] M₂ :=
  (h₂.ae_subset h₁.isCheegerSet).antisymm (h₁.ae_subset h₂.isCheegerSet)

/-- Being a maximal Cheeger set of `D` is preserved under `volume`-a.e. equality within `D`. -/
theorem IsMaximalCheegerSet.congr_ae {D M₁ M₂ : Set E} (hM : IsMaximalCheegerSet D M₁)
    (hsub : M₂ ⊆ D) (hae : M₁ =ᵐ[volume] M₂) : IsMaximalCheegerSet D M₂ := by
  refine ⟨hM.isCheegerSet.congr_ae hsub hae, fun _ hΩ ↦ ?_⟩
  filter_upwards [hM.ae_subset hΩ, hae] with x hx hxy
  exact fun h ↦ hxy.mp (hx h)

/-- Every self-Cheeger set is a maximal Cheeger set of itself. -/
theorem IsSelfCheeger.isMaximalCheegerSet {D : Set E} (hD : IsSelfCheeger D) :
    IsMaximalCheegerSet D D :=
  ⟨hD, fun _ hΩ ↦ Filter.Eventually.of_forall fun _ hx ↦ hΩ.subset hx⟩

/-- The empty set is never a maximal Cheeger set. -/
theorem not_isMaximalCheegerSet_empty (D : Set E) : ¬ IsMaximalCheegerSet D ∅ := by
  intro h
  have hpos := h.isCheegerSet.volume_pos
  simp at hpos

/-! ### Prescribed Mean Curvature Energy Functional -/

/-- The **prescribed mean curvature functional** (also called the Cheeger-type shape functional)
`J_lam(Ω) = P(Ω) - lam * |Ω|`, taking values in `EReal`: equal to
`(P(Ω) : EReal) - ((lam * volume.real Ω : ℝ) : EReal)` when `volume Ω < ⊤`, and `⊤` when
`volume Ω = ⊤`, avoiding both indeterminate `∞ - ∞` forms and totalized-volume artifacts. -/
def prescribedCurvatureEnergy (lam : ℝ) (Ω : Set E) : EReal :=
  if volume Ω = ⊤ then ⊤
  else (TauCeti.perimeter volume ⊤ Ω : EReal) - ((lam * volume.real Ω : ℝ) : EReal)

/-- Definitional unfolding of `prescribedCurvatureEnergy`. -/
theorem prescribedCurvatureEnergy_def (lam : ℝ) (Ω : Set E) :
    prescribedCurvatureEnergy lam Ω =
      if volume Ω = ⊤ then ⊤
      else (TauCeti.perimeter volume ⊤ Ω : EReal) - ((lam * volume.real Ω : ℝ) : EReal) := by
  rw [prescribedCurvatureEnergy]

/-- The prescribed mean curvature energy of the empty set is `0`. -/
@[simp]
theorem prescribedCurvatureEnergy_empty (lam : ℝ) :
    prescribedCurvatureEnergy lam (∅ : Set E) = 0 := by
  simp [prescribedCurvatureEnergy_def]

/-- Almost-everywhere equal sets have the same prescribed mean curvature energy. -/
theorem prescribedCurvatureEnergy_congr_ae (lam : ℝ) {Ω₁ Ω₂ : Set E} (h : Ω₁ =ᵐ[volume] Ω₂) :
    prescribedCurvatureEnergy lam Ω₁ = prescribedCurvatureEnergy lam Ω₂ := by
  rw [prescribedCurvatureEnergy_def, prescribedCurvatureEnergy_def, measure_congr h,
    TauCeti.perimeter_congr_ae (ae_restrict_of_ae h), measureReal_congr h]

/-- Every null set has prescribed mean curvature energy `0`. -/
theorem prescribedCurvatureEnergy_of_volume_eq_zero (lam : ℝ) {Ω : Set E}
    (hΩ : volume Ω = 0) :
    prescribedCurvatureEnergy lam Ω = 0 := by
  rw [prescribedCurvatureEnergy_congr_ae lam (ae_eq_empty.2 hΩ), prescribedCurvatureEnergy_empty]

/-- A set of infinite volume has prescribed mean curvature energy `⊤`. -/
theorem prescribedCurvatureEnergy_eq_top_of_volume_eq_top (lam : ℝ) {Ω : Set E}
    (hV : volume Ω = ⊤) :
    prescribedCurvatureEnergy lam Ω = ⊤ := by
  simp [prescribedCurvatureEnergy_def, hV]

/-- A set of infinite perimeter has prescribed mean curvature energy `⊤`. -/
theorem prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top (lam : ℝ) {Ω : Set E}
    (hP : TauCeti.perimeter volume ⊤ Ω = ⊤) :
    prescribedCurvatureEnergy lam Ω = ⊤ := by
  rw [prescribedCurvatureEnergy_def]
  split_ifs
  · rfl
  · rw [hP, EReal.coe_ennreal_top]
    exact EReal.top_sub_coe _

/-- For a set of finite perimeter and finite volume, the prescribed mean curvature energy equals the
coerced real difference `P(Ω).toReal - lam * volume.real Ω`. -/
theorem prescribedCurvatureEnergy_eq_sub_of_lt_top (lam : ℝ) {Ω : Set E}
    (hP : TauCeti.perimeter volume ⊤ Ω < ⊤) (hV : volume Ω < ⊤) :
    prescribedCurvatureEnergy lam Ω =
      (((TauCeti.perimeter volume ⊤ Ω).toReal - lam * volume.real Ω : ℝ) : EReal) := by
  simp [prescribedCurvatureEnergy_def, hV.ne, ← EReal.coe_ennreal_toReal hP.ne, EReal.coe_sub]

/-- The prescribed mean curvature energy never takes the value `⊥`. -/
theorem prescribedCurvatureEnergy_ne_bot (lam : ℝ) (Ω : Set E) :
    prescribedCurvatureEnergy lam Ω ≠ ⊥ := by
  by_cases hV : volume Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_volume_eq_top lam hV]
    simp
  · by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
    · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam hP]
      simp
    · rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam (lt_top_iff_ne_top.2 hP)
        (lt_top_iff_ne_top.2 hV)]
      exact EReal.coe_ne_bot _

/-- The prescribed mean curvature energy is antitone in the curvature parameter `lam`. -/
theorem prescribedCurvatureEnergy_anti_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (Ω : Set E) :
    prescribedCurvatureEnergy lam₂ Ω ≤ prescribedCurvatureEnergy lam₁ Ω := by
  by_cases hV : volume Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_volume_eq_top lam₂ hV,
      prescribedCurvatureEnergy_eq_top_of_volume_eq_top lam₁ hV]
  · by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
    · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam₂ hP,
        prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam₁ hP]
    · have hlt : TauCeti.perimeter volume ⊤ Ω < ⊤ := lt_top_iff_ne_top.2 hP
      have hVlt : volume Ω < ⊤ := lt_top_iff_ne_top.2 hV
      rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam₂ hlt hVlt,
        prescribedCurvatureEnergy_eq_sub_of_lt_top lam₁ hlt hVlt, EReal.coe_le_coe_iff]
      have hmul : lam₁ * volume.real Ω ≤ lam₂ * volume.real Ω :=
        mul_le_mul_of_nonneg_right hlam measureReal_nonneg
      linarith

/-- The **minimum prescribed curvature energy** on a set `D ⊆ E` at curvature parameter `lam : ℝ`,
defined as `m(lam, D) = inf { J_lam(Ω) | Ω ⊆ D, Ω null-measurable, volume Ω < ⊤ }`. -/
def cheegerMinEnergy (lam : ℝ) (D : Set E) : EReal :=
  ⨅ (Ω : Set E) (_ : Ω ⊆ D) (_ : NullMeasurableSet Ω volume) (_ : volume Ω < ⊤),
    prescribedCurvatureEnergy lam Ω

/-- Definitional unfolding of `cheegerMinEnergy`. -/
theorem cheegerMinEnergy_def (lam : ℝ) (D : Set E) :
    cheegerMinEnergy lam D =
      ⨅ (Ω : Set E) (_ : Ω ⊆ D) (_ : NullMeasurableSet Ω volume) (_ : volume Ω < ⊤),
        prescribedCurvatureEnergy lam Ω := by
  rw [cheegerMinEnergy]

/-- A null-measurable finite-volume subset `Ω ⊆ D` is a **Cheeger energy minimizer** at parameter
`lam` if it attains `cheegerMinEnergy lam D`. -/
def IsCheegerEnergyMinimizer (lam : ℝ) (D Ω : Set E) : Prop :=
  Ω ⊆ D ∧ NullMeasurableSet Ω volume ∧ volume Ω < ⊤ ∧
    prescribedCurvatureEnergy lam Ω = cheegerMinEnergy lam D

/-- Characterization of `IsCheegerEnergyMinimizer`. -/
theorem isCheegerEnergyMinimizer_iff {lam : ℝ} {D Ω : Set E} :
    IsCheegerEnergyMinimizer lam D Ω ↔
      Ω ⊆ D ∧ NullMeasurableSet Ω volume ∧ volume Ω < ⊤ ∧
        prescribedCurvatureEnergy lam Ω = cheegerMinEnergy lam D :=
  Iff.rfl

/-- A Cheeger energy minimizer of `D` is contained in `D`. -/
theorem IsCheegerEnergyMinimizer.subset {lam : ℝ} {D Ω : Set E}
    (h : IsCheegerEnergyMinimizer lam D Ω) : Ω ⊆ D :=
  h.1

/-- A Cheeger energy minimizer is null-measurable. -/
theorem IsCheegerEnergyMinimizer.nullMeasurableSet {lam : ℝ} {D Ω : Set E}
    (h : IsCheegerEnergyMinimizer lam D Ω) : NullMeasurableSet Ω volume :=
  h.2.1

/-- A Cheeger energy minimizer has finite volume. -/
theorem IsCheegerEnergyMinimizer.volume_lt_top {lam : ℝ} {D Ω : Set E}
    (h : IsCheegerEnergyMinimizer lam D Ω) : volume Ω < ⊤ :=
  h.2.2.1

/-- A Cheeger energy minimizer attains `cheegerMinEnergy lam D`. -/
theorem IsCheegerEnergyMinimizer.energy_eq {lam : ℝ} {D Ω : Set E}
    (h : IsCheegerEnergyMinimizer lam D Ω) :
    prescribedCurvatureEnergy lam Ω = cheegerMinEnergy lam D :=
  h.2.2.2

/-! ### Foundational Properties of `cheegerMinEnergy` -/

/-- The minimum energy on `D` is at most the energy of any null-measurable finite-volume subset
`Ω ⊆ D`. -/
theorem cheegerMinEnergy_le_of_subset {lam : ℝ} {D Ω : Set E} (hΩ : Ω ⊆ D)
    (hm : NullMeasurableSet Ω volume) (hfin : volume Ω < ⊤) :
    cheegerMinEnergy lam D ≤ prescribedCurvatureEnergy lam Ω := by
  rw [cheegerMinEnergy_def]
  exact iInf_le_of_le Ω <| iInf_le_of_le hΩ <| iInf_le_of_le hm <| iInf_le_of_le hfin le_rfl

/-- The minimum energy is always nonpositive (taking `Ω = ∅`). -/
theorem cheegerMinEnergy_le_zero (lam : ℝ) (D : Set E) :
    cheegerMinEnergy lam D ≤ 0 := by
  simpa using cheegerMinEnergy_le_of_subset (lam := lam) (empty_subset D)
    nullMeasurableSet_empty (by simp)

/-- The minimum energy is never `⊤`. -/
theorem cheegerMinEnergy_ne_top (lam : ℝ) (D : Set E) :
    cheegerMinEnergy lam D ≠ ⊤ :=
  ((cheegerMinEnergy_le_zero lam D).trans_lt EReal.zero_lt_top).ne

/-- For a null-measurable set `D`, the minimum energy on `D` is at most the energy of `D`. -/
theorem cheegerMinEnergy_le_self (lam : ℝ) {D : Set E} (hm : NullMeasurableSet D volume) :
    cheegerMinEnergy lam D ≤ prescribedCurvatureEnergy lam D := by
  by_cases hfin : volume D < ⊤
  · exact cheegerMinEnergy_le_of_subset Subset.rfl hm hfin
  · rw [prescribedCurvatureEnergy_eq_top_of_volume_eq_top lam (top_le_iff.1 (not_lt.1 hfin))]
    exact le_top

/-- The minimum energy is antitone with respect to the ambient domain `D`. -/
theorem cheegerMinEnergy_anti_set {lam : ℝ} {D₁ D₂ : Set E} (h : D₁ ⊆ D₂) :
    cheegerMinEnergy lam D₂ ≤ cheegerMinEnergy lam D₁ := by
  rw [cheegerMinEnergy_def (D := D₁)]
  exact le_iInf fun _ ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hfin ↦
    cheegerMinEnergy_le_of_subset (hΩ.trans h) hm hfin

/-- The minimum energy is antitone with respect to the curvature parameter `lam`. -/
theorem cheegerMinEnergy_anti_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (D : Set E) :
    cheegerMinEnergy lam₂ D ≤ cheegerMinEnergy lam₁ D := by
  rw [cheegerMinEnergy_def (lam := lam₁)]
  exact le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hfin ↦
    (cheegerMinEnergy_le_of_subset hΩ hm hfin).trans (prescribedCurvatureEnergy_anti_lam hlam Ω)

/-- Unconditional finite lower bound on `cheegerMinEnergy lam D` for finite-volume domains:
`-(max lam 0 * volume.real D) ≤ cheegerMinEnergy lam D`. -/
theorem neg_max_zero_mul_volume_le_cheegerMinEnergy (lam : ℝ) {D : Set E}
    (hD : volume D < ⊤) :
    ((-(max lam 0 * volume.real D) : ℝ) : EReal) ≤ cheegerMinEnergy lam D := by
  rw [cheegerMinEnergy_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun _ ↦ le_iInf fun hfin ↦ ?_
  by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam hP]
    exact le_top
  · rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam (lt_top_iff_ne_top.2 hP) hfin,
      EReal.coe_le_coe_iff]
    have hvol : volume.real Ω ≤ volume.real D := measureReal_mono hΩ hD.ne
    have h1 : lam * volume.real Ω ≤ max lam 0 * volume.real Ω :=
      mul_le_mul_of_nonneg_right (le_max_left lam 0) measureReal_nonneg
    have h2 : max lam 0 * volume.real Ω ≤ max lam 0 * volume.real D :=
      mul_le_mul_of_nonneg_left hvol (le_max_right lam 0)
    have hP0 : 0 ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := ENNReal.toReal_nonneg
    linarith

/-- On a finite-volume domain, the minimum energy is never `⊥`. -/
theorem cheegerMinEnergy_ne_bot (lam : ℝ) {D : Set E} (hD : volume D < ⊤) :
    cheegerMinEnergy lam D ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (neg_max_zero_mul_volume_le_cheegerMinEnergy lam hD)).ne'

/-- On a finite-volume domain, `cheegerMinEnergy lam D` equals the coercion of its `.toReal`. -/
theorem coe_toReal_cheegerMinEnergy (lam : ℝ) {D : Set E} (hD : volume D < ⊤) :
    ((cheegerMinEnergy lam D).toReal : EReal) = cheegerMinEnergy lam D :=
  EReal.coe_toReal (cheegerMinEnergy_ne_top lam D) (cheegerMinEnergy_ne_bot lam hD)

/-- Sharp lower bound in terms of the Cheeger constant `h_D`: whenever `volume D < ⊤` and
`cheegerConstantOn D < ⊤`, we have
`-max (lam - h_D.toReal) 0 * volume.real D ≤ cheegerMinEnergy lam D`. -/
theorem neg_posPart_sub_mul_volume_le_cheegerMinEnergy (lam : ℝ) {D : Set E}
    (hD : volume D < ⊤) (hh : cheegerConstantOn D < ⊤) :
    ((-max (lam - (cheegerConstantOn D).toReal) 0 * volume.real D : ℝ) : EReal) ≤
      cheegerMinEnergy lam D := by
  rw [cheegerMinEnergy_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hΩ_fin ↦ ?_
  by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam hP]
    exact le_top
  · have hP_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := lt_top_iff_ne_top.2 hP
    rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam hP_lt hΩ_fin, EReal.coe_le_coe_iff]
    have hmul_enn : cheegerConstantOn D * volume Ω ≤ TauCeti.perimeter volume ⊤ Ω :=
      cheegerConstantOn_mul_volume_le_perimeter hΩ hm hΩ_fin
    have hmul_real :
        (cheegerConstantOn D).toReal * volume.real Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := by
      have h1 : ENNReal.ofReal ((cheegerConstantOn D).toReal * volume.real Ω) ≤
          ENNReal.ofReal (TauCeti.perimeter volume ⊤ Ω).toReal := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, Measure.real_def,
          ENNReal.ofReal_toReal hh.ne, ENNReal.ofReal_toReal hΩ_fin.ne,
          ENNReal.ofReal_toReal hP_lt.ne]
        exact hmul_enn
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
    have hvol : volume.real Ω ≤ volume.real D := measureReal_mono hΩ hD.ne
    have h1 :
        (lam - (cheegerConstantOn D).toReal) * volume.real Ω ≤
          max (lam - (cheegerConstantOn D).toReal) 0 * volume.real Ω :=
      mul_le_mul_of_nonneg_right (le_max_left _ 0) measureReal_nonneg
    have h2 :
        max (lam - (cheegerConstantOn D).toReal) 0 * volume.real Ω ≤
          max (lam - (cheegerConstantOn D).toReal) 0 * volume.real D :=
      mul_le_mul_of_nonneg_left hvol (le_max_right _ 0)
    linarith

/-- For any nonpositive curvature parameter `lam ≤ 0`, the minimum energy vanishes identically. -/
theorem cheegerMinEnergy_eq_zero_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (D : Set E) :
    cheegerMinEnergy lam D = 0 := by
  refine le_antisymm (cheegerMinEnergy_le_zero lam D) ?_
  rw [cheegerMinEnergy_def]
  refine le_iInf fun Ω ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hfin ↦ ?_
  by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam hP]
    exact le_top
  · rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam (lt_top_iff_ne_top.2 hP) hfin,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hmul : lam * volume.real Ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam measureReal_nonneg
    have hP0 : 0 ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := ENNReal.toReal_nonneg
    linarith

/-- Below or at the Cheeger constant (`ENNReal.ofReal lam ≤ cheegerConstantOn D`), the minimum
energy vanishes on any domain `D` (including infinite-volume domains). -/
theorem cheegerMinEnergy_eq_zero_of_le_cheegerConstantOn {lam : ℝ} {D : Set E}
    (hlam : ENNReal.ofReal lam ≤ cheegerConstantOn D) :
    cheegerMinEnergy lam D = 0 := by
  by_cases hlam0 : lam ≤ 0
  · exact cheegerMinEnergy_eq_zero_of_nonpos hlam0 D
  have hlam_pos : 0 ≤ lam := le_of_not_ge hlam0
  refine le_antisymm (cheegerMinEnergy_le_zero lam D) ?_
  rw [cheegerMinEnergy_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hΩ_fin ↦ ?_
  by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top lam hP]
    exact le_top
  · have hP_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := lt_top_iff_ne_top.2 hP
    rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam hP_lt hΩ_fin, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    have hmul_enn : ENNReal.ofReal lam * volume Ω ≤ TauCeti.perimeter volume ⊤ Ω :=
      (mul_le_mul_left hlam (volume Ω)).trans
        (cheegerConstantOn_mul_volume_le_perimeter hΩ hm hΩ_fin)
    have hmul_real : lam * volume.real Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := by
      have h := ENNReal.toReal_mono hP_lt.ne hmul_enn
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam_pos, Measure.real] using h
    linarith

/-- Strictly above the Cheeger constant (`cheegerConstantOn D < ENNReal.ofReal lam`), the minimum
energy is strictly negative on any domain `D` (including infinite-volume domains). -/
theorem cheegerMinEnergy_lt_zero_of_cheegerConstantOn_lt {lam : ℝ} {D : Set E}
    (hlam : cheegerConstantOn D < ENNReal.ofReal lam) :
    cheegerMinEnergy lam D < 0 := by
  have hlam_pos : 0 < lam := by
    by_contra h
    have hle : lam ≤ 0 := not_lt.1 h
    rw [ENNReal.ofReal_of_nonpos hle] at hlam
    exact not_lt_zero hlam
  rw [cheegerConstantOn_def] at hlam
  obtain ⟨Ω, hΩ, hm, hpos, hΩ_fin, hratio⟩ := by
    simpa only [iInf_lt_iff] using hlam
  have hP_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := by
    by_contra hP
    have hP_top : TauCeti.perimeter volume ⊤ Ω = ⊤ := top_le_iff.1 (not_lt.1 hP)
    have hratio_top : cheegerRatio Ω = ⊤ := by
      rw [cheegerRatio_def, hP_top, ENNReal.top_div_of_ne_top hΩ_fin.ne]
    rw [hratio_top] at hratio
    exact not_top_lt hratio
  have hmul_lt : TauCeti.perimeter volume ⊤ Ω < ENNReal.ofReal lam * volume Ω := by
    rw [cheegerRatio_def] at hratio
    exact (ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl hΩ_fin.ne)).1 hratio
  have hmul_fin : ENNReal.ofReal lam * volume Ω ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_fin.ne
  have hreal_lt : (TauCeti.perimeter volume ⊤ Ω).toReal < lam * volume.real Ω := by
    have h := ENNReal.toReal_strict_mono hmul_fin hmul_lt
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam_pos.le, Measure.real] using h
  have henergy_lt : prescribedCurvatureEnergy lam Ω < 0 := by
    rw [prescribedCurvatureEnergy_eq_sub_of_lt_top lam hP_lt hΩ_fin, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff]
    linarith
  exact (cheegerMinEnergy_le_of_subset hΩ hm hΩ_fin).trans_lt henergy_lt

/-- Exact threshold characterization of the vanishing regime of `cheegerMinEnergy`. -/
theorem cheegerMinEnergy_eq_zero_iff {lam : ℝ} {D : Set E} :
    cheegerMinEnergy lam D = 0 ↔ ENNReal.ofReal lam ≤ cheegerConstantOn D := by
  refine ⟨fun h0 ↦ ?_, cheegerMinEnergy_eq_zero_of_le_cheegerConstantOn⟩
  by_contra h
  exact (cheegerMinEnergy_lt_zero_of_cheegerConstantOn_lt (not_le.1 h)).ne h0

/-- Exact threshold characterization of the strictly negative regime of `cheegerMinEnergy`. -/
theorem cheegerMinEnergy_lt_zero_iff {lam : ℝ} {D : Set E} :
    cheegerMinEnergy lam D < 0 ↔ cheegerConstantOn D < ENNReal.ofReal lam := by
  rw [lt_iff_le_and_ne, and_iff_right (cheegerMinEnergy_le_zero lam D), ne_eq,
    cheegerMinEnergy_eq_zero_iff, not_le]

/-- Every Cheeger set of a domain `D` with finite Cheeger constant is a minimizer of the
prescribed curvature energy at `lam = (cheegerConstantOn D).toReal`. -/
theorem IsCheegerSet.isCheegerEnergyMinimizer {D Ω : Set E}
    (hh : cheegerConstantOn D < ⊤) (hΩ : IsCheegerSet D Ω) :
    IsCheegerEnergyMinimizer (cheegerConstantOn D).toReal D Ω := by
  rcases hΩ with ⟨hsub, hm, hpos, hΩ_fin, hratio⟩
  refine ⟨hsub, hm, hΩ_fin, ?_⟩
  have hP_eq : TauCeti.perimeter volume ⊤ Ω = cheegerConstantOn D * volume Ω := by
    rw [← hratio, cheegerRatio_def, ENNReal.div_mul_cancel hpos.ne' hΩ_fin.ne]
  have hP_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := by
    rw [hP_eq]
    exact ENNReal.mul_lt_top hh hΩ_fin
  have hmin0 : cheegerMinEnergy (cheegerConstantOn D).toReal D = 0 :=
    cheegerMinEnergy_eq_zero_of_le_cheegerConstantOn (by rw [ENNReal.ofReal_toReal hh.ne])
  rw [hmin0, prescribedCurvatureEnergy_eq_sub_of_lt_top _ hP_lt hΩ_fin, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff]
  have hreal :
      (TauCeti.perimeter volume ⊤ Ω).toReal = (cheegerConstantOn D).toReal * volume.real Ω := by
    rw [hP_eq, ENNReal.toReal_mul, Measure.real]
  linarith

/-- Conversely, every positive-volume minimizer of the prescribed curvature energy at
`lam = (cheegerConstantOn D).toReal` on a domain with finite Cheeger constant is a Cheeger set
of `D`. -/
theorem IsCheegerEnergyMinimizer.isCheegerSet {D Ω : Set E}
    (hh : cheegerConstantOn D < ⊤)
    (hΩ : IsCheegerEnergyMinimizer (cheegerConstantOn D).toReal D Ω) (hpos : 0 < volume Ω) :
    IsCheegerSet D Ω := by
  rcases hΩ with ⟨hsub, hm, hΩ_fin, heq⟩
  refine ⟨hsub, hm, hpos, hΩ_fin, ?_⟩
  have hmin0 : cheegerMinEnergy (cheegerConstantOn D).toReal D = 0 :=
    cheegerMinEnergy_eq_zero_of_le_cheegerConstantOn (by rw [ENNReal.ofReal_toReal hh.ne])
  rw [hmin0] at heq
  have hP_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := by
    by_contra hP
    have hP_top : TauCeti.perimeter volume ⊤ Ω = ⊤ := top_le_iff.1 (not_lt.1 hP)
    rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top _ hP_top] at heq
    exact EReal.top_ne_zero heq
  rw [prescribedCurvatureEnergy_eq_sub_of_lt_top _ hP_lt hΩ_fin, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at heq
  have hP_real :
      (TauCeti.perimeter volume ⊤ Ω).toReal = (cheegerConstantOn D).toReal * volume.real Ω := by
    linarith
  have hP_eq : TauCeti.perimeter volume ⊤ Ω = cheegerConstantOn D * volume Ω := by
    rw [← ENNReal.ofReal_toReal hP_lt.ne, hP_real,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hh.ne,
      Measure.real, ENNReal.ofReal_toReal hΩ_fin.ne]
  rw [cheegerRatio_def, hP_eq, ENNReal.mul_div_cancel_right hpos.ne' hΩ_fin.ne]

/-! ### Concavity of the Minimum Energy Functional -/

/-- For any finite-volume domain `D`, the real-valued minimum energy function
`lam ↦ (cheegerMinEnergy lam D).toReal` is concave on all of `ℝ` (as an infimum of affine
functions of `lam`). -/
theorem concaveOn_univ_cheegerMinEnergy_toReal {D : Set E} (hD : volume D < ⊤) :
    ConcaveOn ℝ Set.univ (fun lam ↦ (cheegerMinEnergy lam D).toReal) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [← EReal.coe_le_coe_iff, coe_toReal_cheegerMinEnergy _ hD, cheegerMinEnergy_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hΩ_fin ↦ ?_
  by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
  · rw [prescribedCurvatureEnergy_eq_top_of_perimeter_eq_top _ hP]
    exact le_top
  · have hP_lt : TauCeti.perimeter volume ⊤ Ω < ⊤ := lt_top_iff_ne_top.2 hP
    rw [prescribedCurvatureEnergy_eq_sub_of_lt_top _ hP_lt hΩ_fin, EReal.coe_le_coe_iff]
    have h1 :
        (cheegerMinEnergy lam₁ D).toReal ≤
          (TauCeti.perimeter volume ⊤ Ω).toReal - lam₁ * volume.real Ω := by
      have hle := cheegerMinEnergy_le_of_subset (lam := lam₁) hΩ hm hΩ_fin
      rw [← coe_toReal_cheegerMinEnergy lam₁ hD,
        prescribedCurvatureEnergy_eq_sub_of_lt_top lam₁ hP_lt hΩ_fin, EReal.coe_le_coe_iff] at hle
      exact hle
    have h2 :
        (cheegerMinEnergy lam₂ D).toReal ≤
          (TauCeti.perimeter volume ⊤ Ω).toReal - lam₂ * volume.real Ω := by
      have hle := cheegerMinEnergy_le_of_subset (lam := lam₂) hΩ hm hΩ_fin
      rw [← coe_toReal_cheegerMinEnergy lam₂ hD,
        prescribedCurvatureEnergy_eq_sub_of_lt_top lam₂ hP_lt hΩ_fin, EReal.coe_le_coe_iff] at hle
      exact hle
    have hcomb :
        a * (cheegerMinEnergy lam₁ D).toReal + b * (cheegerMinEnergy lam₂ D).toReal ≤
          a * ((TauCeti.perimeter volume ⊤ Ω).toReal - lam₁ * volume.real Ω) +
            b * ((TauCeti.perimeter volume ⊤ Ω).toReal - lam₂ * volume.real Ω) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hident :
        a * ((TauCeti.perimeter volume ⊤ Ω).toReal - lam₁ * volume.real Ω) +
            b * ((TauCeti.perimeter volume ⊤ Ω).toReal - lam₂ * volume.real Ω) =
          (TauCeti.perimeter volume ⊤ Ω).toReal - (a * lam₁ + b * lam₂) * volume.real Ω := by
      calc a * ((TauCeti.perimeter volume ⊤ Ω).toReal - lam₁ * volume.real Ω) +
              b * ((TauCeti.perimeter volume ⊤ Ω).toReal - lam₂ * volume.real Ω)
          = (a + b) * (TauCeti.perimeter volume ⊤ Ω).toReal -
              (a * lam₁ + b * lam₂) * volume.real Ω := by ring
        _ = (TauCeti.perimeter volume ⊤ Ω).toReal - (a * lam₁ + b * lam₂) * volume.real Ω := by
            rw [hab, one_mul]
    exact hcomb.trans_eq hident

/-- For any finite-volume domain `D`, the minimum energy function
`lam ↦ (cheegerMinEnergy lam D).toReal` is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_cheegerMinEnergy_toReal {D : Set E} (hD : volume D < ⊤) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun lam ↦ (cheegerMinEnergy lam D).toReal) :=
  (concaveOn_univ_cheegerMinEnergy_toReal hD).subset (subset_univ _) (convex_Ici 0)

end GeneralMeasure

/-! ### Sharp Ball Evaluation and Self-Cheeger Property under Canonical Volume -/

section CanonicalBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sharp evaluation of the Cheeger constant of an open ball `Metric.ball c r` (`r > 0`) in
dimension `Module.finrank ℝ E ≥ 1`: `cheegerConstantOn (Metric.ball c r) = finrank ℝ E / r`. -/
theorem cheegerConstantOn_ball
    (hdim : 1 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    cheegerConstantOn (Metric.ball c r) = ENNReal.ofReal (Module.finrank ℝ E / r) := by
  refine le_antisymm (cheegerConstantOn_ball_le c hr) ?_
  rw [cheegerConstantOn_def]
  refine le_iInf fun Ω ↦ le_iInf fun hΩ ↦ le_iInf fun hm ↦ le_iInf fun hpos ↦
    le_iInf fun hfin ↦ ?_
  by_cases hP : TauCeti.perimeter volume ⊤ Ω = ⊤
  · rw [cheegerRatio_def, hP, ENNReal.top_div_of_ne_top hfin.ne]
    exact le_top
  have hPfin : TauCeti.perimeter volume ⊤ Ω < ⊤ := lt_top_iff_ne_top.2 hP
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (Nat.pos_of_ne_zero (by omega))
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  have h01_pos : 0 < volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
      measure_ball_lt_top.ne
  have hΩ_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hiso := hm.mul_volume_real_rpow_mul_le_perimeter_toReal hfin.ne hpos.ne' hP
  have hvol_le : volume.real Ω ≤ volume.real (Metric.ball c r) :=
    measureReal_mono hΩ measure_ball_lt_top.ne
  have hball_vol :
      volume.real (Metric.ball c r) =
        r ^ Module.finrank ℝ E * volume.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume c hr.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hpow_le :
      r⁻¹ ≤ (volume.real (Metric.ball (0 : E) 1) / volume.real Ω) ^ (Module.finrank ℝ E : ℝ)⁻¹ := by
    have hbase : r ^ (-(Module.finrank ℝ E : ℝ)) ≤
        volume.real (Metric.ball (0 : E) 1) / volume.real Ω := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos hr _) hΩ_pos, one_mul]
      rw [hball_vol] at hvol_le
      nlinarith
    have hmono := Real.rpow_le_rpow (by positivity) hbase (by positivity :
      (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ)⁻¹)
    rwa [← Real.rpow_mul hr.le, neg_mul, mul_inv_cancel₀ hd_pos.ne', Real.rpow_neg_one] at hmono
  have hreal_le :
      (Module.finrank ℝ E : ℝ) / r ≤ (TauCeti.perimeter volume ⊤ Ω).toReal / volume.real Ω := by
    rw [le_div_iff₀ hΩ_pos]
    calc (Module.finrank ℝ E : ℝ) / r * volume.real Ω
        = (Module.finrank ℝ E : ℝ) * r⁻¹ * volume.real Ω := by rw [div_eq_mul_inv]
      _ ≤ (Module.finrank ℝ E : ℝ) *
            (volume.real (Metric.ball (0 : E) 1) / volume.real Ω) ^ (Module.finrank ℝ E : ℝ)⁻¹ *
            volume.real Ω := by
          gcongr
      _ = (Module.finrank ℝ E : ℝ) *
            volume.real (Metric.ball (0 : E) 1) ^ (Module.finrank ℝ E : ℝ)⁻¹ *
            (volume.real Ω ^ (-(Module.finrank ℝ E : ℝ)⁻¹) * volume.real Ω ^ (1 : ℝ)) := by
          rw [Real.div_rpow h01_pos.le hΩ_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hΩ_pos.le, Real.rpow_one]
          ring
      _ = (Module.finrank ℝ E : ℝ) *
            volume.real (Metric.ball (0 : E) 1) ^ (Module.finrank ℝ E : ℝ)⁻¹ *
            volume.real Ω ^ (1 - (Module.finrank ℝ E : ℝ)⁻¹) := by
          rw [← Real.rpow_add hΩ_pos]
          congr 2
          ring
      _ ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := hiso
  rw [cheegerRatio_def, ← ENNReal.ofReal_toReal hPfin.ne, ← ENNReal.ofReal_toReal hfin.ne,
    ← Measure.real_def, ← ENNReal.ofReal_div_of_pos hΩ_pos]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Every open ball `Metric.ball c r` (`r > 0`) in dimension `Module.finrank ℝ E ≥ 1` is
self-Cheeger. -/
theorem isSelfCheeger_ball
    (hdim : 1 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsSelfCheeger (Metric.ball c r) := by
  refine ⟨Subset.rfl, Metric.isOpen_ball.nullMeasurableSet,
    Metric.measure_ball_pos volume c hr, measure_ball_lt_top, ?_⟩
  rw [cheegerRatio_ball c hr, cheegerConstantOn_ball hdim c hr]

/-- Every open ball `Metric.ball c r` (`r > 0`) in dimension `Module.finrank ℝ E ≥ 1` is a
maximal Cheeger set of itself. -/
theorem isMaximalCheegerSet_ball
    (hdim : 1 ≤ Module.finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsMaximalCheegerSet (Metric.ball c r) (Metric.ball c r) :=
  (isSelfCheeger_ball hdim c hr).isMaximalCheegerSet

end CanonicalBall

/-! ### Concrete Witnesses on the Planar Unit Disk -/

/-- The planar unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` has Cheeger ratio `2`. -/
theorem cheegerRatio_unitBall_fin2 :
    cheegerRatio (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) = 2 := by
  rw [cheegerRatio_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one]
  simp

/-- The planar unit disk has strictly positive Cheeger ratio. -/
theorem cheegerRatio_unitBall_fin2_pos :
    0 < cheegerRatio (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
  rw [cheegerRatio_unitBall_fin2]
  exact two_pos

/-- The planar unit disk has Cheeger constant `2`. -/
theorem cheegerConstantOn_unitBall_fin2 :
    cheegerConstantOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) = 2 := by
  rw [cheegerConstantOn_ball (by simp) (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one]
  simp

/-- Positive witness: the planar unit disk is self-Cheeger. -/
theorem isSelfCheeger_unitBall_fin2 :
    IsSelfCheeger (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :=
  isSelfCheeger_ball (by simp) (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one

/-- Positive witness: the planar unit disk is its own maximal Cheeger set. -/
theorem isMaximalCheegerSet_unitBall_fin2 :
    IsMaximalCheegerSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :=
  isMaximalCheegerSet_ball (by simp) (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one

/-- At `lam = 3`, the minimum prescribed curvature energy on the planar unit disk is strictly
negative (since `h_B = 2 < 3`). -/
theorem cheegerMinEnergy_three_unitBall_fin2_lt_zero :
    cheegerMinEnergy (3 : ℝ) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) < 0 := by
  refine cheegerMinEnergy_lt_zero_of_cheegerConstantOn_lt ?_
  rw [cheegerConstantOn_unitBall_fin2]
  norm_num

/-- Negative sharpness witness: the empty set is not a Cheeger set of the planar unit disk. -/
theorem not_isCheegerSet_unitBall_fin2_empty :
    ¬ IsCheegerSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) ∅ := by
  intro h
  have hpos := h.volume_pos
  simp at hpos

/-- Negative sharpness witness: the empty set is not a maximal Cheeger set of the planar unit
disk. -/
theorem not_isMaximalCheegerSet_unitBall_fin2_empty :
    ¬ IsMaximalCheegerSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) ∅ :=
  not_isMaximalCheegerSet_empty _

end

end

end PaperLib.Analysis.BoundedVariation
