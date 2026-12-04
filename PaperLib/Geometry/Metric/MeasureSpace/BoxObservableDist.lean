module

public import PaperLib.Geometry.Metric.MeasureSpace.Basic
public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import PaperLib.MeasureTheory.OptimalTransport.Concentration.Representation
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Gromov Box Distance, Observable Diameter, Observable Distance, and Lévy Families

This module develops Gromov's metric geometry of metric measure spaces (mm-spaces) on top of
`GromovMM.MetricMeasureSpace` and `GromovMM.MMClass`: Lebesgue parameterizations from `[0, 1)`,
Gromov's weighted and unweighted box distances `□_λ` and `□_1`, metrization of `MMClass` with
nullity equivalent to `IsMMIsomorphic`, partial and observable diameters via `1`-Lipschitz
pushforwards, separation distances, the Ky Fan metric on `1`-Lipschitz pullbacks, Gromov's
observable distance `d_conc`, and the concentration characterization of Lévy families.

## Main declarations

* `GromovMM.ParamDomain`, `GromovMM.paramMeasure`, and `GromovMM.Parameterization`: the half-open
  interval `[0, 1)` equipped with Lebesgue probability measure and bundled Borel parameterizations
  `φ : [0, 1) → X` pushing `paramMeasure` forward to `X.measure`, together with
  `GromovMM.exists_parameterization`.
* `GromovMM.boxDistWeighted` and `GromovMM.boxDist`: Gromov's box distance `□_λ(X, Y)` and
  `□_1(X, Y)`, proved symmetric, satisfying the triangle inequality across arbitrary universes,
  comparable to Lévy–Prokhorov distances on ambient Polish spaces and on `k`-point distance-matrix
  laws, and satisfying `GromovMM.boxDist_eq_zero_iff : boxDist X Y = 0 ↔ IsMMIsomorphic X Y`,
  yielding `MetricSpace GromovMM.MMClass`.
* `GromovMM.partialDiameter`, `GromovMM.observableEDiameter`, `GromovMM.observableDiameter`,
  `GromovMM.separationDistMM`, and `GromovMM.separationDistTwo`: partial, observable, and
  separation diameters of mm-spaces with finiteness for `κ > 0`, `1`-Lipschitz functorial
  monotonicity, isomorphism invariance, and Gromov–Shioya two-sided comparison.
* `GromovMM.kyFanParamDist`, `GromovMM.kyFanPullbackHausdorffDist`, and
  `GromovMM.observableDist`: the Ky Fan metric on `[0, 1)` pullbacks of `1`-Lipschitz functions and
  Gromov's observable distance `d_conc(X, Y)`, with symmetry, triangle inequality, and the bound
  `observableDist X Y ≤ boxDist X Y`.
* `GromovMM.IsLevyFamily` and `GromovMM.isLevyFamily_iff_tendsto_observableDist_pointSpace`:
  Lévy concentration families characterized by `observableDist (X n) pointSpace → 0`, with
  shrinking and non-concentrating two-point witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace GromovMM

universe u v w u'

/-! ### 1. Half-Open Parameterizations `φ : [0, 1) → X` -/

/-- The half-open unit interval `[0, 1) ⊆ ℝ` serving as Gromov's standard parameter space. -/
abbrev ParamDomain : Type := Set.Ico (0 : ℝ) 1

instance instNonemptyParamDomain : Nonempty ParamDomain := ⟨⟨0, le_rfl, zero_lt_one⟩⟩

/-- Lebesgue probability measure restricted to `ParamDomain = [0, 1)`. -/
def paramMeasure : Measure ParamDomain :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).comap Subtype.val

theorem paramMeasure_apply (s : Set ParamDomain) :
    paramMeasure s = volume (Subtype.val '' s) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [paramMeasure, hemb.comap_apply,
    Measure.restrict_eq_self _ (Subtype.coe_image_subset (Set.Ico (0 : ℝ) 1) s)]

instance instIsProbabilityMeasureParamMeasure : IsProbabilityMeasure paramMeasure where
  measure_univ := by
    rw [paramMeasure_apply, image_univ, Subtype.range_coe, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one]

/-- Canonical inclusion `[0, 1) → [0, 1]`. -/
def paramToUnitInterval (t : ParamDomain) : I := ⟨t.1, t.2.1, t.2.2.le⟩

@[simp] theorem coe_paramToUnitInterval (t : ParamDomain) :
    (paramToUnitInterval t : ℝ) = (t : ℝ) := rfl

@[fun_prop] theorem continuous_paramToUnitInterval : Continuous paramToUnitInterval :=
  Continuous.subtype_mk continuous_subtype_val _

@[fun_prop] theorem measurable_paramToUnitInterval : Measurable paramToUnitInterval :=
  continuous_paramToUnitInterval.measurable

/-- Borel retraction `[0, 1] → [0, 1)` sending `1` to `0` and acting as the identity on `[0, 1)`. -/
def unitIntervalToParam (s : I) : ParamDomain :=
  ⟨if (s : ℝ) < 1 then (s : ℝ) else 0,
    by split_ifs <;> [exact s.2.1; exact le_rfl],
    by split_ifs with h <;> [exact h; exact zero_lt_one]⟩

@[simp] theorem unitIntervalToParam_comp_paramToUnitInterval (t : ParamDomain) :
    unitIntervalToParam (paramToUnitInterval t) = t := by
  ext; simp [unitIntervalToParam, paramToUnitInterval, t.2.2]

@[fun_prop] theorem measurable_unitIntervalToParam : Measurable unitIntervalToParam :=
  (measurable_subtype_coe.ite (isOpen_lt continuous_subtype_val continuous_const).measurableSet
    measurable_const).subtype_mk

/-- `paramToUnitInterval` pushes `paramMeasure` on `[0, 1)` forward to Lebesgue measure on `[0, 1]`.
-/
theorem measurePreserving_paramToUnitInterval :
    MeasurePreserving paramToUnitInterval paramMeasure (volume : Measure I) := by
  refine ⟨measurable_paramToUnitInterval, Measure.ext fun s hs ↦ ?_⟩
  have hembI := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rw [Measure.map_apply measurable_paramToUnitInterval hs, paramMeasure_apply]
  change volume (Subtype.val '' (paramToUnitInterval ⁻¹' s)) =
    (Measure.comap (Subtype.val : I → ℝ) volume) s
  rw [hembI.comap_apply]
  have himg : Subtype.val '' (paramToUnitInterval ⁻¹' s) =
      (Subtype.val '' s) ∩ Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_preimage, mem_inter_iff, mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨paramToUnitInterval t, ht, rfl⟩, t.2.1, t.2.2⟩
    · rintro ⟨⟨u, hu, hux⟩, hx0, hx1⟩
      subst hux
      exact ⟨⟨u.1, hx0, hx1⟩, by simpa [paramToUnitInterval] using hu, rfl⟩
  rw [himg]
  have hnull : volume ((Subtype.val '' s) \ ((Subtype.val '' s) ∩ Set.Ico (0 : ℝ) 1)) = 0 := by
    refine measure_mono_null (t := {(1 : ℝ)}) (fun x ⟨⟨u, _, hux⟩, hnot⟩ ↦ ?_)
      Real.volume_singleton
    subst hux
    have hnot1 : ¬ (u : ℝ) < 1 := fun hlt ↦ hnot ⟨⟨u, ‹_›, rfl⟩, u.2.1, hlt⟩
    exact mem_singleton_iff.mpr (le_antisymm u.2.2 (not_lt.mp hnot1))
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have hcov : Subtype.val '' s ⊆
      ((Subtype.val '' s) ∩ Set.Ico (0 : ℝ) 1) ∪
        ((Subtype.val '' s) \ ((Subtype.val '' s) ∩ Set.Ico (0 : ℝ) 1)) :=
    fun x hx ↦ (em (x ∈ Set.Ico (0 : ℝ) 1)).elim
      (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, fun hc ↦ h hc.2⟩)
  exact ((measure_mono hcov).trans (measure_union_le _ _)).trans_eq (by rw [hnull, add_zero])

/-- `unitIntervalToParam` pushes Lebesgue measure on `[0, 1]` forward to `paramMeasure` on `[0, 1)`.
-/
theorem measurePreserving_unitIntervalToParam :
    MeasurePreserving unitIntervalToParam (volume : Measure I) paramMeasure := by
  refine ⟨measurable_unitIntervalToParam, ?_⟩
  rw [← measurePreserving_paramToUnitInterval.map_eq,
    Measure.map_map measurable_unitIntervalToParam measurable_paramToUnitInterval,
    show unitIntervalToParam ∘ paramToUnitInterval = id from
      funext unitIntervalToParam_comp_paramToUnitInterval,
    Measure.map_id]

/-- A **Gromov parameterization** of an mm-space `X` is a Borel map `φ : [0, 1) → X` pushing
Lebesgue probability measure on `[0, 1)` forward to `X.measure`. -/
structure Parameterization (X : MetricMeasureSpace.{u}) : Type u where
  /-- The underlying Borel map `[0, 1) → X`. -/
  toFun : ParamDomain → X
  /-- Pushforward preservation of Lebesgue measure on `[0, 1)` to `X.measure`. -/
  measurePreserving : MeasurePreserving toFun paramMeasure X.measure

namespace Parameterization

variable {X : MetricMeasureSpace.{u}}

instance instFunLike : FunLike (Parameterization X) ParamDomain X where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

@[simp] theorem toFun_eq_coe (φ : Parameterization X) : φ.toFun = ⇑φ := rfl

@[simp] theorem coe_mk (f : ParamDomain → X) (hf : MeasurePreserving f paramMeasure X.measure) :
    ⇑(Parameterization.mk f hf) = f := rfl

@[ext] theorem ext {φ₁ φ₂ : Parameterization X} (h : ∀ t, φ₁ t = φ₂ t) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

@[fun_prop] theorem measurable (φ : Parameterization X) : Measurable φ :=
  φ.measurePreserving.measurable

theorem measurePreserving_coe (φ : Parameterization X) :
    MeasurePreserving (⇑φ) paramMeasure X.measure := φ.measurePreserving

@[simp] theorem map_paramMeasure (φ : Parameterization X) :
    paramMeasure.map φ = X.measure := φ.measurePreserving.map_eq

/-- Convert a unit-interval measure-preserving map `I → X` into a `[0, 1)` parameterization. -/
def ofUnitInterval {f : I → X} (hf : MeasurePreserving f volume X.measure) :
    Parameterization X :=
  ⟨f ∘ paramToUnitInterval, hf.comp measurePreserving_paramToUnitInterval⟩

/-- Convert a `[0, 1)` parameterization `φ` into a measure-preserving map `I → X`. -/
def toUnitIntervalMap (φ : Parameterization X) : I → X := φ ∘ unitIntervalToParam

theorem measurePreserving_toUnitIntervalMap (φ : Parameterization X) :
    MeasurePreserving φ.toUnitIntervalMap volume X.measure :=
  φ.measurePreserving_coe.comp measurePreserving_unitIntervalToParam

/-- Composing a parameterization of `X` with a `1`-Lipschitz map `f : X → α` yields a
parameterization of `X.mapLipschitz f hf`. -/
def mapLipschitz (φ : Parameterization X) {α : Type v} [MetricSpace α] [CompleteSpace α]
    [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (f : X → α) (hf : LipschitzWith 1 f) : Parameterization (X.mapLipschitz f hf) where
  toFun := f ∘ φ
  measurePreserving :=
    ⟨hf.continuous.measurable.comp φ.measurable, by
      change paramMeasure.map (f ∘ φ) = X.measure.map f
      rw [← Measure.map_map hf.continuous.measurable φ.measurable, φ.map_paramMeasure]⟩

end Parameterization

/-- Every Gromov metric measure space admits a Borel parameterization `φ : [0, 1) → X`
(atoms and proper closed supports allowed). -/
theorem exists_parameterization (X : MetricMeasureSpace.{u}) : Nonempty (Parameterization X) :=
  let ⟨_, hf⟩ := Measure.exists_measurePreserving_from_unitInterval X.measure
  ⟨Parameterization.ofUnitInterval hf⟩

instance instNonemptyParameterization (X : MetricMeasureSpace.{u}) :
    Nonempty (Parameterization X) := exists_parameterization X

/-! ### 2. Gromov's Box Distance `□_λ` and `□_1` -/

/-- Set of admissible error thresholds `ε ≥ 0` for Gromov's weighted box distance `□_λ(X, Y)`. -/
def boxAdmissibleSet (lam : ℝ) (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    Set ℝ :=
  {ε : ℝ | 0 ≤ ε ∧ ∃ (φ : Parameterization X) (ψ : Parameterization Y)
    (I₀ : Set ParamDomain), MeasurableSet I₀ ∧
    paramMeasure I₀ᶜ ≤ ENNReal.ofReal (lam * ε) ∧
    ∀ s ∈ I₀, ∀ t ∈ I₀, |dist (φ s) (φ t) - dist (ψ s) (ψ t)| ≤ ε}

theorem bddBelow_boxAdmissibleSet (lam : ℝ) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : BddBelow (boxAdmissibleSet lam X Y) :=
  ⟨0, fun _ hε ↦ hε.1⟩

theorem boxAdmissibleSet_nonempty {lam : ℝ} (hlam : 0 < lam) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : (boxAdmissibleSet lam X Y).Nonempty := by
  obtain ⟨φ⟩ := exists_parameterization X
  obtain ⟨ψ⟩ := exists_parameterization Y
  refine ⟨1 / lam, by positivity, φ, ψ, ∅, MeasurableSet.empty, ?_, fun _ h ↦ h.elim⟩
  rw [compl_empty, measure_univ, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one]

/-- **Gromov's weighted box distance** `□_λ(X, Y)` (`λ > 0`) between two mm-spaces `X` and `Y`. -/
def boxDistWeighted (lam : ℝ) (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) : ℝ :=
  sInf (boxAdmissibleSet lam X Y)

/-- **Gromov's box distance** `□_1(X, Y)` between two mm-spaces `X` and `Y`. -/
def boxDist (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) : ℝ :=
  boxDistWeighted 1 X Y

theorem boxDist_def (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    boxDist X Y = boxDistWeighted 1 X Y := rfl

theorem boxDistWeighted_le_of_mem {lam : ℝ} {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} {ε : ℝ} (hε : ε ∈ boxAdmissibleSet lam X Y) :
    boxDistWeighted lam X Y ≤ ε :=
  csInf_le (bddBelow_boxAdmissibleSet lam X Y) hε

theorem boxDistWeighted_nonneg {lam : ℝ} (hlam : 0 < lam) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : 0 ≤ boxDistWeighted lam X Y :=
  le_csInf (boxAdmissibleSet_nonempty hlam X Y) fun _ h ↦ h.1

theorem boxDist_nonneg (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    0 ≤ boxDist X Y :=
  boxDistWeighted_nonneg zero_lt_one X Y

theorem boxDistWeighted_le_inv_lam {lam : ℝ} (hlam : 0 < lam) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : boxDistWeighted lam X Y ≤ 1 / lam := by
  obtain ⟨φ⟩ := exists_parameterization X
  obtain ⟨ψ⟩ := exists_parameterization Y
  refine boxDistWeighted_le_of_mem ⟨by positivity, φ, ψ, ∅, MeasurableSet.empty, ?_,
    fun _ h ↦ h.elim⟩
  rw [compl_empty, measure_univ, mul_one_div_cancel hlam.ne', ENNReal.ofReal_one]

theorem boxDist_le_one (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    boxDist X Y ≤ 1 := by
  rw [boxDist_def]
  simpa using boxDistWeighted_le_inv_lam zero_lt_one X Y

@[simp]
theorem boxDistWeighted_self {lam : ℝ} (hlam : 0 < lam) (X : MetricMeasureSpace.{u}) :
    boxDistWeighted lam X X = 0 := by
  obtain ⟨φ⟩ := exists_parameterization X
  refine le_antisymm ?_ (boxDistWeighted_nonneg hlam X X)
  exact boxDistWeighted_le_of_mem ⟨le_rfl, φ, φ, Set.univ, MeasurableSet.univ, by simp,
    fun _ _ _ _ ↦ by simp⟩

@[simp]
theorem boxDist_self (X : MetricMeasureSpace.{u}) : boxDist X X = 0 :=
  boxDistWeighted_self zero_lt_one X

/-- Symmetry of Gromov's weighted box distance `□_λ`. -/
theorem boxDistWeighted_symm (lam : ℝ) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : boxDistWeighted lam X Y = boxDistWeighted lam Y X := by
  have heq : boxAdmissibleSet lam X Y = boxAdmissibleSet lam Y X := by
    ext ε; refine ⟨?_, ?_⟩ <;> rintro ⟨hε, φ, ψ, I₀, hI₀, hvol, hdist⟩ <;>
      exact ⟨hε, ψ, φ, I₀, hI₀, hvol, fun s hs t ht ↦ by
        rw [abs_sub_comm]; exact hdist s hs t ht⟩
  simp only [boxDistWeighted, heq]

/-- Symmetry of Gromov's box distance `□_1`. -/
theorem boxDist_symm (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    boxDist X Y = boxDist Y X :=
  boxDistWeighted_symm 1 X Y

/-- Upper scaling bound comparing `boxDistWeighted lam` with `boxDist`. -/
theorem boxDistWeighted_le_max_inv_mul_boxDist {lam : ℝ} (hlam : 0 < lam)
    (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    boxDistWeighted lam X Y ≤ max 1 (1 / lam) * boxDist X Y := by
  set c := max 1 (1 / lam)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : boxDist X Y < boxDist X Y + δ / c := by linarith [div_pos hδ hc_pos]
  obtain ⟨ε, ⟨hε0, φ, ψ, I₀, hI₀, hvol, hdist⟩, hε_lt⟩ :=
    (csInf_lt_iff (bddBelow_boxAdmissibleSet 1 X Y)
      (boxAdmissibleSet_nonempty zero_lt_one X Y)).mp hlt
  have hmem : c * ε ∈ boxAdmissibleSet lam X Y := by
    refine ⟨by positivity, φ, ψ, I₀, hI₀, ?_, fun s hs t ht ↦ ?_⟩
    · have hvol1 : paramMeasure I₀ᶜ ≤ ENNReal.ofReal ε := by simpa only [one_mul] using hvol
      refine hvol1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 1 ≤ lam * c := by
        have hlc : 1 / lam ≤ c := le_max_right _ _
        have := mul_le_mul_of_nonneg_left hlc hlam.le
        rwa [mul_one_div_cancel hlam.ne'] at this
      nlinarith
    · exact (hdist s hs t ht).trans (by nlinarith [le_max_left 1 (1 / lam)])
  refine (boxDistWeighted_le_of_mem hmem).trans ?_
  have := mul_le_mul_of_nonneg_left hε_lt.le hc_pos.le
  rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at this
  exact this

/-- Lower scaling bound comparing `boxDist` with `boxDistWeighted lam`. -/
theorem boxDist_le_max_mul_boxDistWeighted {lam : ℝ} (hlam : 0 < lam)
    (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    boxDist X Y ≤ max 1 lam * boxDistWeighted lam X Y := by
  set c := max 1 lam
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : boxDistWeighted lam X Y < boxDistWeighted lam X Y + δ / c := by
    linarith [div_pos hδ hc_pos]
  obtain ⟨ε, ⟨hε0, φ, ψ, I₀, hI₀, hvol, hdist⟩, hε_lt⟩ :=
    (csInf_lt_iff (bddBelow_boxAdmissibleSet lam X Y)
      (boxAdmissibleSet_nonempty hlam X Y)).mp hlt
  have hmem : c * ε ∈ boxAdmissibleSet 1 X Y := by
    refine ⟨by positivity, φ, ψ, I₀, hI₀, ?_, fun s hs t ht ↦ ?_⟩
    · refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [le_max_right 1 lam]
    · exact (hdist s hs t ht).trans (by nlinarith [le_max_left 1 lam])
  refine (boxDistWeighted_le_of_mem hmem).trans ?_
  have := mul_le_mul_of_nonneg_left hε_lt.le hc_pos.le
  rw [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at this
  exact this

/-- Exact identification of `GromovMM.boxDist X Y` with
`(MeasureTheory.boxEDist X.measure Y.measure).toReal`. -/
theorem boxDist_eq_toReal_boxEDist (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    boxDist X Y = (MeasureTheory.boxEDist X.measure Y.measure).toReal := by
  have hfin : MeasureTheory.boxEDist X.measure Y.measure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (MeasureTheory.boxEDist_le_one X.measure Y.measure)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
    have hlt := ENNReal.lt_add_right hfin hδ'.ne'
    have hlt' : (⨅ (ε : ℝ≥0∞) (φ : I → X) (ψ : I → Y) (_ : MeasurePreserving φ volume X.measure)
        (_ : MeasurePreserving ψ volume Y.measure) (J₀ : Set I) (_ : MeasurableSet J₀)
        (_ : 1 - ε ≤ volume J₀)
        (_ : ∀ s ∈ J₀, ∀ t ∈ J₀,
          max (edist (φ s) (φ t) - edist (ψ s) (ψ t))
            (edist (ψ s) (ψ t) - edist (φ s) (φ t)) ≤ ε), ε) <
        MeasureTheory.boxEDist X.measure Y.measure + ENNReal.ofReal δ := hlt
    obtain ⟨ε, φ, ψ, hφ, hψ, J₀, hJ₀, hvol, hdist, hε_lt⟩ := by
      simpa only [iInf_lt_iff, exists_prop] using hlt'
    have hε_ne : ε ≠ ∞ :=
      ne_of_lt (lt_trans hε_lt (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩))
    let φp : Parameterization X := ⟨φ ∘ paramToUnitInterval,
      hφ.comp measurePreserving_paramToUnitInterval⟩
    let ψp : Parameterization Y := ⟨ψ ∘ paramToUnitInterval,
      hψ.comp measurePreserving_paramToUnitInterval⟩
    let I₀ : Set ParamDomain := paramToUnitInterval ⁻¹' J₀
    have hI₀_meas : MeasurableSet I₀ := measurable_paramToUnitInterval hJ₀
    have hI₀_compl : paramMeasure I₀ᶜ ≤ ENNReal.ofReal (1 * ε.toReal) := by
      rw [one_mul, ENNReal.ofReal_toReal hε_ne, ← preimage_compl,
        measurePreserving_paramToUnitInterval.measure_preimage hJ₀.compl.nullMeasurableSet,
        prob_compl_eq_one_sub hJ₀]
      exact tsub_le_iff_left.mpr (tsub_le_iff_right.mp hvol)
    have hmem : ε.toReal ∈ boxAdmissibleSet 1 X Y := by
      refine ⟨ENNReal.toReal_nonneg, φp, ψp, I₀, hI₀_meas, hI₀_compl, fun s hs t ht ↦ ?_⟩
      have hd := hdist (paramToUnitInterval s) hs (paramToUnitInterval t) ht
      rw [max_le_iff] at hd
      have h1 : ENNReal.ofReal (dist (φp s) (φp t)) ≤
          ENNReal.ofReal (ε.toReal + dist (ψp s) (ψp t)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg dist_nonneg, ENNReal.ofReal_toReal hε_ne,
          ← edist_dist, ← edist_dist]
        exact tsub_le_iff_right.mp hd.1
      have h2 : ENNReal.ofReal (dist (ψp s) (ψp t)) ≤
          ENNReal.ofReal (ε.toReal + dist (φp s) (φp t)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg dist_nonneg, ENNReal.ofReal_toReal hε_ne,
          ← edist_dist, ← edist_dist]
        exact tsub_le_iff_right.mp hd.2
      rw [abs_sub_le_iff]
      exact ⟨by linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1],
        by linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2]⟩
    refine (boxDistWeighted_le_of_mem hmem).trans ?_
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hε_lt.le
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at htr
  · refine le_csInf (boxAdmissibleSet_nonempty zero_lt_one X Y) ?_
    rintro ε ⟨hε0, φ, ψ, I₀, hI₀, hvol, hdist⟩
    let J₀ : Set I := unitIntervalToParam ⁻¹' I₀
    have hJ₀ : MeasurableSet J₀ := measurable_unitIntervalToParam hI₀
    have hvol' : 1 - ENNReal.ofReal ε ≤ volume J₀ := by
      have hc : volume J₀ᶜ ≤ ENNReal.ofReal ε := by
        rw [← preimage_compl,
          measurePreserving_unitIntervalToParam.measure_preimage hI₀.compl.nullMeasurableSet]
        simpa only [one_mul] using hvol
      have hadd := measure_add_measure_compl (μ := (volume : Measure I)) hJ₀
      rw [measure_univ] at hadd
      exact tsub_le_iff_right.mpr (hadd.symm.trans_le (add_le_add le_rfl hc))
    have hle : MeasureTheory.boxEDist X.measure Y.measure ≤ ENNReal.ofReal ε :=
      MeasureTheory.boxEDist_le (φ.measurePreserving_coe.comp measurePreserving_unitIntervalToParam)
        (ψ.measurePreserving_coe.comp measurePreserving_unitIntervalToParam) hJ₀ hvol'
        fun s hs t ht ↦ by
          have hd := abs_sub_le_iff.mp (hdist (unitIntervalToParam s) hs (unitIntervalToParam t) ht)
          refine max_le (tsub_le_iff_right.mpr ?_) (tsub_le_iff_right.mpr ?_)
          · rw [edist_dist, edist_dist, ← ENNReal.ofReal_add hε0 dist_nonneg]
            dsimp only [Function.comp_apply]
            exact ENNReal.ofReal_le_ofReal (by linarith [hd.1])
          · rw [edist_dist, edist_dist, ← ENNReal.ofReal_add hε0 dist_nonneg]
            dsimp only [Function.comp_apply]
            exact ENNReal.ofReal_le_ofReal (by linarith [hd.2])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε0)

/-- `ENNReal.ofReal (boxDist X Y)` recovers `MeasureTheory.boxEDist X.measure Y.measure`. -/
theorem ofReal_boxDist_eq_boxEDist (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    ENNReal.ofReal (boxDist X Y) = MeasureTheory.boxEDist X.measure Y.measure := by
  rw [boxDist_eq_toReal_boxEDist]
  exact ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (MeasureTheory.boxEDist_le_one X.measure Y.measure))

/-- **Triangle inequality for Gromov's weighted box distance `□_λ`** across arbitrary universes,
proved by gluing parameterizations over `(Y, μ_Y)` via
`MeasureTheory.Measure.exists_glue_of_standardBorel_right`. -/
theorem boxDistWeighted_triangle {lam : ℝ} (hlam : 0 < lam) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) (Z : MetricMeasureSpace.{w}) :
    boxDistWeighted lam X Z ≤ boxDistWeighted lam X Y + boxDistWeighted lam Y Z := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨ε₁, ⟨hε₁0, φ₁, ψ₁, I₁, hI₁, hvol₁, hdist₁⟩, hlt₁⟩ :=
    (csInf_lt_iff (bddBelow_boxAdmissibleSet lam X Y)
      (boxAdmissibleSet_nonempty hlam X Y)).mp (by linarith :
        boxDistWeighted lam X Y < boxDistWeighted lam X Y + δ / 2)
  obtain ⟨ε₂, ⟨hε₂0, φ₂, ψ₂, I₂, hI₂, hvol₂, hdist₂⟩, hlt₂⟩ :=
    (csInf_lt_iff (bddBelow_boxAdmissibleSet lam Y Z)
      (boxAdmissibleSet_nonempty hlam Y Z)).mp (by linarith :
        boxDistWeighted lam Y Z < boxDistWeighted lam Y Z + δ / 2)
  let φ₁' : I → X := φ₁ ∘ unitIntervalToParam
  let ψ₁' : I → Y := ψ₁ ∘ unitIntervalToParam
  let φ₂' : I → Y := φ₂ ∘ unitIntervalToParam
  let ψ₂' : I → Z := ψ₂ ∘ unitIntervalToParam
  have hφ₁' : MeasurePreserving φ₁' volume X.measure :=
    φ₁.measurePreserving.comp measurePreserving_unitIntervalToParam
  have hψ₁' : MeasurePreserving ψ₁' volume Y.measure :=
    ψ₁.measurePreserving.comp measurePreserving_unitIntervalToParam
  have hφ₂' : MeasurePreserving φ₂' volume Y.measure :=
    φ₂.measurePreserving.comp measurePreserving_unitIntervalToParam
  have hψ₂' : MeasurePreserving ψ₂' volume Z.measure :=
    ψ₂.measurePreserving.comp measurePreserving_unitIntervalToParam
  let π₁ : Measure (I × Y) := volume.map fun s : I ↦ (s, ψ₁' s)
  let π₂ : Measure (Y × I) := volume.map fun t : I ↦ (φ₂' t, t)
  obtain ⟨γ, hγ₁, hγ₂⟩ := Measure.exists_glue_of_standardBorel_right π₁ π₂ (by
    dsimp only [π₁, π₂]
    rw [Measure.snd, Measure.fst,
      Measure.map_map measurable_snd (measurable_id'.prodMk hψ₁'.measurable),
      Measure.map_map measurable_fst (hφ₂'.measurable.prodMk measurable_id')]
    exact hψ₁'.map_eq.trans hφ₂'.map_eq.symm)
  have : IsProbabilityMeasure γ := ⟨by
    have h1 := congrArg (fun m : Measure (I × Y) ↦ m univ) hγ₁
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      preimage_univ] at h1
    exact h1.trans (by
      dsimp only [π₁]
      rw [Measure.map_apply (measurable_id'.prodMk hψ₁'.measurable) MeasurableSet.univ,
        preimage_univ, measure_univ])⟩
  obtain ⟨Φ, hΦ⟩ := Measure.exists_measurePreserving_from_unitInterval γ
  let Ψ : ParamDomain → I × Y × I := Φ ∘ paramToUnitInterval
  have hΨ : MeasurePreserving Ψ paramMeasure γ := hΦ.comp measurePreserving_paramToUnitInterval
  let α : ParamDomain → I := fun u ↦ (Ψ u).1
  let ym : ParamDomain → Y := fun u ↦ (Ψ u).2.1
  let β : ParamDomain → I := fun u ↦ (Ψ u).2.2
  have hαm : Measurable α := hΨ.measurable.fst
  have hym : Measurable ym := hΨ.measurable.snd.fst
  have hβm : Measurable β := hΨ.measurable.snd.snd
  have hmap_π₁ : paramMeasure.map (fun u ↦ (α u, ym u)) = π₁ := by
    rw [← hγ₁, ← hΨ.map_eq, Measure.map_map (measurable_id.prodMap measurable_fst) hΨ.measurable]
    rfl
  have hmap_π₂ : paramMeasure.map (fun u ↦ (ym u, β u)) = π₂ := by
    rw [← hγ₂, Measure.snd, ← hΨ.map_eq, Measure.map_map measurable_snd hΨ.measurable]; rfl
  have hα_mp : MeasurePreserving α paramMeasure volume := ⟨hαm, by
    have h1 := congrArg Measure.fst hmap_π₁
    rw [Measure.fst, Measure.map_map measurable_fst (hαm.prodMk hym)] at h1
    exact h1.trans (by
      dsimp only [π₁]
      rw [Measure.fst, Measure.map_map measurable_fst (measurable_id'.prodMk hψ₁'.measurable)]
      exact Measure.map_id)⟩
  have hβ_mp : MeasurePreserving β paramMeasure volume := ⟨hβm, by
    have h2 := congrArg Measure.snd hmap_π₂
    rw [Measure.snd, Measure.map_map measurable_snd (hym.prodMk hβm)] at h2
    exact h2.trans (by
      dsimp only [π₂]
      rw [Measure.snd, Measure.map_map measurable_snd (hφ₂'.measurable.prodMk measurable_id')]
      exact Measure.map_id)⟩
  let J₁ : Set I := unitIntervalToParam ⁻¹' I₁
  let J₂ : Set I := unitIntervalToParam ⁻¹' I₂
  have hJ₁ : MeasurableSet J₁ := measurable_unitIntervalToParam hI₁
  have hJ₂ : MeasurableSet J₂ := measurable_unitIntervalToParam hI₂
  let G₁ : Set (I × Y) := {p | dist p.2 (ψ₁' p.1) = 0}
  let G₂ : Set (Y × I) := {p | dist p.1 (φ₂' p.2) = 0}
  have hG₁_meas : MeasurableSet G₁ := measurableSet_eq_fun
    (continuous_dist.measurable.comp (measurable_snd.prodMk (hψ₁'.measurable.comp measurable_fst)))
    measurable_const
  have hG₂_meas : MeasurableSet G₂ := measurableSet_eq_fun
    (continuous_dist.measurable.comp (measurable_fst.prodMk (hφ₂'.measurable.comp measurable_snd)))
    measurable_const
  let E₁ : Set ParamDomain := (fun u ↦ (α u, ym u)) ⁻¹' G₁
  let E₂ : Set ParamDomain := (fun u ↦ (ym u, β u)) ⁻¹' G₂
  have hE₁_null : paramMeasure E₁ᶜ = 0 := by
    rw [← preimage_compl, ← Measure.map_apply (hαm.prodMk hym) hG₁_meas.compl, hmap_π₁]
    dsimp only [π₁]
    rw [Measure.map_apply (measurable_id'.prodMk hψ₁'.measurable) hG₁_meas.compl]
    exact measure_mono_null (t := ∅) (fun s hs ↦ hs (dist_self (ψ₁' s))) measure_empty
  have hE₂_null : paramMeasure E₂ᶜ = 0 := by
    rw [← preimage_compl, ← Measure.map_apply (hym.prodMk hβm) hG₂_meas.compl, hmap_π₂]
    dsimp only [π₂]
    rw [Measure.map_apply (hφ₂'.measurable.prodMk measurable_id') hG₂_meas.compl]
    exact measure_mono_null (t := ∅) (fun s hs ↦ hs (dist_self (φ₂' s))) measure_empty
  let I₃ : Set ParamDomain := (α ⁻¹' J₁ ∩ β ⁻¹' J₂) ∩ (E₁ ∩ E₂)
  have hI₃_meas : MeasurableSet I₃ :=
    ((hαm hJ₁).inter (hβm hJ₂)).inter
      (((hαm.prodMk hym) hG₁_meas).inter ((hym.prodMk hβm) hG₂_meas))
  have hI₃_compl : paramMeasure I₃ᶜ ≤ ENNReal.ofReal (lam * (ε₁ + ε₂)) := by
    have hsub : I₃ᶜ ⊆ ((α ⁻¹' J₁)ᶜ ∪ (β ⁻¹' J₂)ᶜ) ∪ (E₁ᶜ ∪ E₂ᶜ) := fun u hu ↦ by
      simp only [I₃, compl_inter] at hu; exact hu
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have hnull_sum : paramMeasure (E₁ᶜ ∪ E₂ᶜ) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_union_le E₁ᶜ E₂ᶜ).trans (by simp [hE₁_null, hE₂_null]))
    rw [hnull_sum, add_zero]
    refine (measure_union_le _ _).trans ?_
    have hc₁ : paramMeasure (α ⁻¹' J₁)ᶜ ≤ ENNReal.ofReal (lam * ε₁) := by
      rw [← preimage_compl, hα_mp.measure_preimage hJ₁.compl.nullMeasurableSet, ← preimage_compl,
        measurePreserving_unitIntervalToParam.measure_preimage hI₁.compl.nullMeasurableSet]
      exact hvol₁
    have hc₂ : paramMeasure (β ⁻¹' J₂)ᶜ ≤ ENNReal.ofReal (lam * ε₂) := by
      rw [← preimage_compl, hβ_mp.measure_preimage hJ₂.compl.nullMeasurableSet, ← preimage_compl,
        measurePreserving_unitIntervalToParam.measure_preimage hI₂.compl.nullMeasurableSet]
      exact hvol₂
    exact (add_le_add hc₁ hc₂).trans_eq <| by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  let φ₃ : Parameterization X := ⟨φ₁' ∘ α, hφ₁'.comp hα_mp⟩
  let ψ₃ : Parameterization Z := ⟨ψ₂' ∘ β, hψ₂'.comp hβ_mp⟩
  have hmem : ε₁ + ε₂ ∈ boxAdmissibleSet lam X Z := by
    refine ⟨add_nonneg hε₁0 hε₂0, φ₃, ψ₃, I₃, hI₃_meas, hI₃_compl, fun u hu v hv ↦ ?_⟩
    have hyu₁ : ym u = ψ₁' (α u) := dist_eq_zero.mp hu.2.1
    have hyu₂ : ym u = φ₂' (β u) := dist_eq_zero.mp hu.2.2
    have hyv₁ : ym v = ψ₁' (α v) := dist_eq_zero.mp hv.2.1
    have hyv₂ : ym v = φ₂' (β v) := dist_eq_zero.mp hv.2.2
    have hmid : dist (ψ₁' (α u)) (ψ₁' (α v)) = dist (φ₂' (β u)) (φ₂' (β v)) := by
      rw [← hyu₁, ← hyv₁, hyu₂, hyv₂]
    have hd₁ := hdist₁ (unitIntervalToParam (α u)) hu.1.1 (unitIntervalToParam (α v)) hv.1.1
    have hd₂ := hdist₂ (unitIntervalToParam (β u)) hu.1.2 (unitIntervalToParam (β v)) hv.1.2
    change |dist (φ₁' (α u)) (φ₁' (α v)) - dist (ψ₂' (β u)) (ψ₂' (β v))| ≤ ε₁ + ε₂
    have hsplit : dist (φ₁' (α u)) (φ₁' (α v)) - dist (ψ₂' (β u)) (ψ₂' (β v)) =
        (dist (φ₁' (α u)) (φ₁' (α v)) - dist (ψ₁' (α u)) (ψ₁' (α v))) +
        (dist (φ₂' (β u)) (φ₂' (β v)) - dist (ψ₂' (β u)) (ψ₂' (β v))) := by linarith
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hd₁ hd₂)
  linarith [boxDistWeighted_le_of_mem hmem]

/-- **Triangle inequality for Gromov's box distance `□_1`** across arbitrary universes. -/
theorem boxDist_triangle (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v})
    (Z : MetricMeasureSpace.{w}) : boxDist X Z ≤ boxDist X Y + boxDist Y Z :=
  boxDistWeighted_triangle zero_lt_one X Y Z

/-! ### 3. Prokhorov Compatibility, `boxDist = 0 ↔ IsMMIsomorphic`, and `MetricSpace MMClass` -/

/-- **Box–Prokhorov inequality**: for two Borel probability measures `μ, ν` on a common Polish
metric space `α`, `boxDist` is bounded by `2 * levyProkhorovDist μ ν`. -/
theorem boxDist_ofProbabilityMeasure_le_two_mul_levyProkhorovDist {α : Type u} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    boxDist (MetricMeasureSpace.ofProbabilityMeasure μ)
      (MetricMeasureSpace.ofProbabilityMeasure ν) ≤ 2 * levyProkhorovDist μ ν := by
  have : SecondCountableTopology α := UniformSpace.secondCountable_of_separable α
  rw [boxDist_eq_toReal_boxEDist, levyProkhorovDist]
  have hle := MeasureTheory.boxEDist_le_two_mul_levyProkhorovEDist μ ν
  have hLP_ne : levyProkhorovEDist μ ν ≠ ∞ := levyProkhorovEDist_ne_top μ ν
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hLP_ne) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-- Weak convergence of Borel probability measures on a common Polish metric space implies
convergence in `GromovMM.boxDist`. -/
theorem tendsto_boxDist_of_tendsto_probabilityMeasure {α : Type u} [MetricSpace α]
    [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α] [BorelSpace α]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ boxDist (MetricMeasureSpace.ofProbabilityMeasure (μs i : Measure α))
      (MetricMeasureSpace.ofProbabilityMeasure (μ : Measure α))) l (𝓝 0) := by
  have : SecondCountableTopology α := UniformSpace.secondCountable_of_separable α
  have he := MeasureTheory.tendsto_boxEDist_of_tendsto_probabilityMeasure h
  have htr : Tendsto (fun i ↦ (MeasureTheory.boxEDist (μs i : Measure α) (μ : Measure α)).toReal)
      l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  exact htr.congr fun i ↦ (boxDist_eq_toReal_boxEDist _ _).symm

/-- The `k`-point distance table `(i, j) ↦ dist (x i) (x j)` viewed in the function space
`Fin k → Fin k → ℝ` carrying Mathlib's sup metric. -/
def distanceTableLaw (k : ℕ) (X : MetricMeasureSpace.{u}) : Measure (Fin k → Fin k → ℝ) :=
  (distanceMatrixLaw k X).map (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm

/-- Definitional unfolding of `GromovMM.distanceTableLaw`. -/
theorem distanceTableLaw_def (k : ℕ) (X : MetricMeasureSpace.{u}) :
    distanceTableLaw k X =
      (distanceMatrixLaw k X).map (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm := rfl

instance instIsProbabilityMeasureDistanceTableLaw (k : ℕ) (X : MetricMeasureSpace.{u}) :
    IsProbabilityMeasure (distanceTableLaw k X) :=
  (Measure.isProbabilityMeasure_map_iff
    (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm.measurable.aemeasurable).mpr inferInstance

theorem distanceTableLaw_eq_iff (k : ℕ) {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} :
    distanceTableLaw k X = distanceTableLaw k Y ↔
      distanceMatrixLaw k X = distanceMatrixLaw k Y :=
  (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm.map_measurableEquiv_injective.eq_iff

private theorem pi_paramMeasure_map_distanceTableLaw (k : ℕ) (Z : MetricMeasureSpace.{u})
    (ξ : Parameterization Z) :
    (Measure.pi fun _ : Fin k ↦ paramMeasure).map
        (fun u : Fin k → ParamDomain ↦ fun i j : Fin k ↦ dist (ξ (u i)) (ξ (u j))) =
      distanceTableLaw k Z := by
  let Ω := Fin k → ParamDomain
  let μk : Measure Ω := Measure.pi fun _ : Fin k ↦ paramMeasure
  have hξ_pi : Measurable (fun u : Ω ↦ ξ ∘ u) :=
    measurable_pi_iff.mpr fun i ↦ ξ.measurable.comp (measurable_pi_apply i)
  have hmp_pi : μk.map (fun u : Ω ↦ ξ ∘ u) = sampleMeasureFin k Z := by
    have : IsProbabilityMeasure (μk.map fun u : Ω ↦ ξ ∘ u) :=
      (Measure.isProbabilityMeasure_map_iff hξ_pi.aemeasurable).mpr inferInstance
    rw [sampleMeasureFin_def]
    symm
    refine Measure.pi_eq fun A hA ↦ ?_
    rw [Measure.map_apply hξ_pi (MeasurableSet.univ_pi hA),
      show (fun u : Ω ↦ ξ ∘ u) ⁻¹' Set.univ.pi A = Set.univ.pi (fun i ↦ ξ ⁻¹' A i) from rfl,
      Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ ξ.measurePreserving_coe.measure_preimage
      (hA i).nullMeasurableSet
  rw [distanceTableLaw, distanceMatrixLaw_def, ← hmp_pi,
    Measure.map_map (measurable_distanceMatrix k) hξ_pi,
    Measure.map_map (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm.measurable
      ((measurable_distanceMatrix k).comp hξ_pi)]
  rfl

/-- **Distance-matrix law Lipschitz continuity under `boxDist`**: for every `k : ℕ`, the
Lévy–Prokhorov distance between the `k`-point distance-table laws of `X` and `Y` is at most
`max 1 k * boxDist X Y`. -/
theorem levyProkhorovDist_distanceTableLaw_le (k : ℕ) (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) :
    levyProkhorovDist (distanceTableLaw k X) (distanceTableLaw k Y) ≤
      max 1 (k : ℝ) * boxDist X Y := by
  set c : ℝ := max 1 (k : ℝ)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ε, ⟨hε0, φ, ψ, I₀, hI₀, hvol, hdist⟩, hε_lt⟩ :=
    (csInf_lt_iff (bddBelow_boxAdmissibleSet 1 X Y)
      (boxAdmissibleSet_nonempty zero_lt_one X Y)).mp
      (by linarith [div_pos hδ hc_pos] : boxDist X Y < boxDist X Y + δ / c)
  let Ω := Fin k → ParamDomain
  let μk : Measure Ω := Measure.pi fun _ : Fin k ↦ paramMeasure
  let dX : Ω → Fin k → Fin k → ℝ := fun u i j ↦ dist (φ (u i)) (φ (u j))
  let dY : Ω → Fin k → Fin k → ℝ := fun u i j ↦ dist (ψ (u i)) (ψ (u j))
  have hdX_mp : MeasurePreserving dX μk (distanceTableLaw k X) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      continuous_dist.measurable.comp
        ((φ.measurable.comp (measurable_pi_apply i)).prodMk
          (φ.measurable.comp (measurable_pi_apply j))),
      pi_paramMeasure_map_distanceTableLaw k X φ⟩
  have hdY_mp : MeasurePreserving dY μk (distanceTableLaw k Y) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      continuous_dist.measurable.comp
        ((ψ.measurable.comp (measurable_pi_apply i)).prodMk
          (ψ.measurable.comp (measurable_pi_apply j))),
      pi_paramMeasure_map_distanceTableLaw k Y ψ⟩
  let G : Set Ω := Set.univ.pi fun _ : Fin k ↦ I₀
  have hGc : μk Gᶜ ≤ ENNReal.ofReal (c * ε) := by
    have hsub : Gᶜ ⊆ ⋃ i : Fin k, (fun u : Ω ↦ u i) ⁻¹' I₀ᶜ := fun u hu ↦ by
      rw [Set.mem_compl_iff] at hu
      have hnot : ¬ ∀ i : Fin k, u i ∈ I₀ := fun hall ↦ hu fun i _ ↦ hall i
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact mem_iUnion.mpr ⟨i, hi⟩
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    have heval : ∀ i : Fin k, μk ((fun u : Ω ↦ u i) ⁻¹' I₀ᶜ) ≤ ENNReal.ofReal ε := fun i ↦ by
      rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ paramMeasure) i).measure_preimage
        hI₀.compl.nullMeasurableSet]
      simpa only [one_mul] using hvol
    refine (Finset.sum_le_sum fun i _ ↦ heval i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [le_max_right 1 (k : ℝ)])
  have hLP_le : levyProkhorovDist (distanceTableLaw k X) (distanceTableLaw k Y) ≤ c * ε := by
    refine levyProkhorovDist_le_of_forall_le _ _ (by positivity) fun r B hr hB ↦ ?_
    rw [← hdX_mp.measure_preimage hB.nullMeasurableSet,
      ← hdY_mp.measure_preimage Metric.isOpen_thickening.measurableSet.nullMeasurableSet]
    refine (measure_mono (t := dY ⁻¹' Metric.thickening r B ∪ Gᶜ) fun u hu ↦ ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl
        (hGc.trans (ENNReal.ofReal_le_ofReal hr.le))))
    by_cases huG : u ∈ G
    · refine Or.inl (Metric.mem_thickening_iff.mpr ⟨dX u, hu, ?_⟩)
      rw [dist_comm]
      have hle_u : dist (dX u) (dY u) ≤ c * ε :=
        (dist_pi_le_iff (by positivity)).mpr fun i ↦ (dist_pi_le_iff (by positivity)).mpr fun j ↦ by
          rw [Real.dist_eq]
          exact (hdist (u i) (huG i trivial) (u j) (huG j trivial)).trans
            (by nlinarith [le_max_left 1 (k : ℝ)])
      exact hle_u.trans_lt hr
    · exact Or.inr huG
  refine hLP_le.trans ?_
  have := mul_le_mul_of_nonneg_left hε_lt.le hc_pos.le
  rwa [mul_add, mul_div_cancel₀ _ hc_pos.ne'] at this

/-- MM-isomorphic spaces are at box distance `0`. -/
theorem IsMMIsomorphic.boxDist_eq_zero {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : IsMMIsomorphic X Y) : boxDist X Y = 0 := by
  obtain ⟨e⟩ := h
  obtain ⟨φ⟩ := exists_parameterization X
  let ψ : Parameterization Y :=
    ⟨e.toAmbientMap ∘ φ, e.measurePreserving_toAmbientMap.comp φ.measurePreserving⟩
  let I₀ : Set ParamDomain := φ ⁻¹' X.support
  have hI₀ : MeasurableSet I₀ := φ.measurable X.measurableSet_support
  have hI₀_compl : paramMeasure I₀ᶜ ≤ ENNReal.ofReal (1 * (0 : ℝ)) := by
    rw [← preimage_compl,
      φ.measurePreserving_coe.measure_preimage X.measurableSet_support.compl.nullMeasurableSet,
      X.measure_compl_support]
    simp
  refine le_antisymm ?_ (boxDist_nonneg X Y)
  refine boxDistWeighted_le_of_mem ⟨le_rfl, φ, ψ, I₀, hI₀, hI₀_compl, fun s hs t ht ↦ ?_⟩
  change |dist (φ s) (φ t) - dist (e.toAmbientMap (φ s)) (e.toAmbientMap (φ t))| ≤ 0
  rw [e.dist_toAmbientMap_eq hs ht, sub_self, abs_zero]

/-- **Nullity characterization of Gromov's box distance**: `boxDist X Y = 0` if and only if `X` and
`Y` are mm-isomorphic (`IsMMIsomorphic X Y`). -/
theorem boxDist_eq_zero_iff {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}} :
    boxDist X Y = 0 ↔ IsMMIsomorphic X Y := by
  refine ⟨fun h0 ↦ isMMIsomorphic_of_forall_distanceMatrixLaw_eq fun k ↦ ?_,
    IsMMIsomorphic.boxDist_eq_zero⟩
  rw [← distanceTableLaw_eq_iff]
  have hLP_le := levyProkhorovDist_distanceTableLaw_le k X Y
  rw [h0, mul_zero] at hLP_le
  let pX : ProbabilityMeasure (Fin k → Fin k → ℝ) := ⟨distanceTableLaw k X, inferInstance⟩
  let pY : ProbabilityMeasure (Fin k → Fin k → ℝ) := ⟨distanceTableLaw k Y, inferInstance⟩
  have hdist0 : dist (LevyProkhorov.ofMeasure pX) (LevyProkhorov.ofMeasure pY) = 0 :=
    le_antisymm (by simpa [LevyProkhorov.dist_probabilityMeasure_def, pX, pY] using hLP_le)
      dist_nonneg
  have hp_eq : pX = pY := congrArg LevyProkhorov.toMeasure (eq_of_dist_eq_zero hdist0)
  exact congrArg ProbabilityMeasure.toMeasure hp_eq

/-- Weighted box distance nullity characterization for every `λ > 0`. -/
theorem boxDistWeighted_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} :
    boxDistWeighted lam X Y = 0 ↔ IsMMIsomorphic X Y := by
  rw [← boxDist_eq_zero_iff]
  refine ⟨fun h ↦ le_antisymm ?_ (boxDist_nonneg X Y), fun h ↦ le_antisymm ?_
    (boxDistWeighted_nonneg hlam X Y)⟩
  · simpa [h] using boxDist_le_max_mul_boxDistWeighted hlam X Y
  · simpa [h] using boxDistWeighted_le_max_inv_mul_boxDist hlam X Y

/-- Congruence invariance of `boxDist` under `IsMMIsomorphic` on both arguments. -/
theorem boxDist_congr {X₁ : MetricMeasureSpace.{u}} {X₂ : MetricMeasureSpace.{v}}
    {Y₁ : MetricMeasureSpace.{w}} {Y₂ : MetricMeasureSpace.{u'}}
    (hX : IsMMIsomorphic X₁ X₂) (hY : IsMMIsomorphic Y₁ Y₂) :
    boxDist X₁ Y₁ = boxDist X₂ Y₂ := by
  refine le_antisymm ?_ ?_
  · calc boxDist X₁ Y₁ ≤ boxDist X₁ X₂ + boxDist X₂ Y₁ := boxDist_triangle X₁ X₂ Y₁
      _ ≤ boxDist X₁ X₂ + (boxDist X₂ Y₂ + boxDist Y₂ Y₁) :=
          add_le_add le_rfl (boxDist_triangle X₂ Y₂ Y₁)
      _ = boxDist X₂ Y₂ := by rw [hX.boxDist_eq_zero, hY.symm.boxDist_eq_zero]; ring
  · calc boxDist X₂ Y₂ ≤ boxDist X₂ X₁ + boxDist X₁ Y₂ := boxDist_triangle X₂ X₁ Y₂
      _ ≤ boxDist X₂ X₁ + (boxDist X₁ Y₁ + boxDist Y₁ Y₂) :=
          add_le_add le_rfl (boxDist_triangle X₁ Y₁ Y₂)
      _ = boxDist X₁ Y₁ := by rw [hX.symm.boxDist_eq_zero, hY.boxDist_eq_zero]; ring

/-- Gromov's box distance `□_1` turns the quotient `MMClass.{u}` of mm-isomorphism classes into a
genuine `MetricSpace`. -/
instance MMClass.instMetricSpace : MetricSpace MMClass.{u} where
  dist := Quotient.lift₂ boxDist fun _ _ _ _ h₁ h₂ ↦ boxDist_congr h₁ h₂
  dist_self := Quotient.ind fun X ↦ boxDist_self X
  dist_comm := Quotient.ind₂ fun X Y ↦ boxDist_symm X Y
  dist_triangle a b c := Quotient.inductionOn₃ a b c fun X Y Z ↦ boxDist_triangle X Y Z
  eq_of_dist_eq_zero := @fun a b ↦ Quotient.inductionOn₂ a b fun X Y h ↦
    Quotient.sound (boxDist_eq_zero_iff.mp h)

@[simp]
theorem MMClass.dist_mk (X Y : MetricMeasureSpace.{u}) :
    dist (⟦X⟧ : MMClass.{u}) ⟦Y⟧ = boxDist X Y := rfl

theorem MMClass.dist_le_one (a b : MMClass.{u}) : dist a b ≤ 1 :=
  Quotient.inductionOn₂ a b fun X Y ↦ boxDist_le_one X Y

/-! ### 4. Partial Diameter, Observable Diameter, and Separation Distance -/

/-- The `α`-partial diameter `Diam(X; α)` of an mm-space `X`. -/
def partialDiameter (X : MetricMeasureSpace.{u}) (α : ℝ) : ℝ :=
  (MeasureTheory.partialDiam X.measure (ENNReal.ofReal α)).toReal

/-- Extended observable diameter `ObsDiam(X; -κ) ∈ [0, ∞]` via `1`-Lipschitz pushforwards to `ℝ`. -/
def observableEDiameter (X : MetricMeasureSpace.{u}) (κ : ℝ) : ℝ≥0∞ :=
  MeasureTheory.obsDiam X.measure (ENNReal.ofReal κ)

/-- **Gromov's observable diameter** `ObsDiam(X; -κ) ∈ [0, ∞)` of an mm-space `X` for parameter
`κ : ℝ`, defined via `1`-Lipschitz pushforwards `X → ℝ`. -/
def observableDiameter (X : MetricMeasureSpace.{u}) (κ : ℝ) : ℝ :=
  (observableEDiameter X κ).toReal

theorem observableDiameter_def (X : MetricMeasureSpace.{u}) (κ : ℝ) :
    observableDiameter X κ = (MeasureTheory.obsDiam X.measure (ENNReal.ofReal κ)).toReal := rfl

theorem observableDiameter_nonneg (X : MetricMeasureSpace.{u}) (κ : ℝ) :
    0 ≤ observableDiameter X κ := ENNReal.toReal_nonneg

/-- Presentation of `observableEDiameter X κ` via `1`-Lipschitz pushforward mm-spaces
`X.mapLipschitz f hf`. -/
theorem observableEDiameter_eq_iSup_mapLipschitz (X : MetricMeasureSpace.{u}) (κ : ℝ) :
    observableEDiameter X κ = ⨆ (f : X → ℝ) (hf : LipschitzWith 1 f),
      MeasureTheory.partialDiam (X.mapLipschitz f hf).measure (1 - ENNReal.ofReal κ) := rfl

/-- For every `κ > 0`, the extended observable diameter of any Gromov mm-space (bounded or
unbounded) is strictly finite (`< ∞`). -/
theorem observableEDiameter_lt_top_of_pos (X : MetricMeasureSpace.{u}) {κ : ℝ} (hκ : 0 < κ) :
    observableEDiameter X κ < ∞ := by
  by_cases hκ1 : 1 ≤ κ
  · rw [observableEDiameter,
      MeasureTheory.obsDiam_of_one_le _ (ENNReal.one_le_ofReal.mpr hκ1)]
    exact ENNReal.zero_lt_top
  push Not at hκ1
  obtain ⟨x₀⟩ := X.instNonempty
  have hlim : Tendsto (fun n : ℕ ↦ X.measure (Metric.closedBall x₀ (n : ℝ))) atTop (𝓝 1) := by
    have hu : (⋃ n : ℕ, Metric.closedBall x₀ (n : ℝ)) = Set.univ :=
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr (exists_nat_ge (dist x x₀))
    have ht := tendsto_measure_iUnion_atTop (μ := X.measure)
      (s := fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ))
      (fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h))
    simpa only [Function.comp_def, hu, measure_univ] using ht
  have hlt1 : 1 - ENNReal.ofReal κ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hκ).ne'
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hlt1)).exists
  refine lt_of_le_of_lt (MeasureTheory.obsDiam_le fun f hf ↦ ?_)
    (ENNReal.ofReal_lt_top : ENNReal.ofReal (2 * (N : ℝ)) < ∞)
  have hfm : Measurable f := hf.continuous.measurable
  refine (MeasureTheory.partialDiam_le (A := Metric.closedBall (f x₀) (N : ℝ))
    Metric.isClosed_closedBall.measurableSet ?_).trans ?_
  · rw [Measure.map_apply hfm Metric.isClosed_closedBall.measurableSet]
    refine hN.le.trans (measure_mono fun x hx ↦ ?_)
    rw [mem_preimage, Metric.mem_closedBall]
    exact (by simpa using hf.dist_le_mul x x₀ : dist (f x) (f x₀) ≤ dist x x₀).trans hx
  · refine Metric.ediam_le fun a ha b hb ↦ ?_
    rw [edist_dist]
    have ha' : dist a (f x₀) ≤ (N : ℝ) := Metric.mem_closedBall.mp ha
    have hb' : dist b (f x₀) ≤ (N : ℝ) := Metric.mem_closedBall.mp hb
    have hd : dist a b ≤ 2 * (N : ℝ) := (dist_triangle_right a b (f x₀)).trans (by linarith)
    exact ENNReal.ofReal_le_ofReal hd

theorem ofReal_observableDiameter_eq {X : MetricMeasureSpace.{u}} {κ : ℝ} (hκ : 0 < κ) :
    ENNReal.ofReal (observableDiameter X κ) = observableEDiameter X κ :=
  ENNReal.ofReal_toReal (observableEDiameter_lt_top_of_pos X hκ).ne

theorem observableDiameter_of_one_le (X : MetricMeasureSpace.{u}) {κ : ℝ} (hκ : 1 ≤ κ) :
    observableDiameter X κ = 0 := by
  rw [observableDiameter, observableEDiameter,
    MeasureTheory.obsDiam_of_one_le _ (ENNReal.one_le_ofReal.mpr hκ), ENNReal.toReal_zero]

theorem observableDiameter_antitone_pos (X : MetricMeasureSpace.{u}) {κ₁ κ₂ : ℝ}
    (hκ₁ : 0 < κ₁) (h12 : κ₁ ≤ κ₂) : observableDiameter X κ₂ ≤ observableDiameter X κ₁ :=
  ENNReal.toReal_mono (observableEDiameter_lt_top_of_pos X hκ₁).ne
    (MeasureTheory.obsDiam_antitone X.measure (ENNReal.ofReal_le_ofReal h12))

/-- **1-Lipschitz pushforward monotonicity of `observableEDiameter`**. -/
theorem observableEDiameter_mapLipschitz_le (X : MetricMeasureSpace.{u}) {α : Type v}
    [MetricSpace α] [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α]
    [BorelSpace α] (F : X → α) (hF : LipschitzWith 1 F) (κ : ℝ) :
    observableEDiameter (X.mapLipschitz F hF) κ ≤ observableEDiameter X κ := by
  refine MeasureTheory.obsDiam_le fun g hg ↦ ?_
  have hgF : LipschitzWith 1 (g ∘ F) := by simpa using hg.comp hF
  have hmap : (X.mapLipschitz F hF).measure.map g = X.measure.map (g ∘ F) :=
    Measure.map_map hg.continuous.measurable hF.continuous.measurable
  rw [hmap]
  exact MeasureTheory.partialDiam_map_le_obsDiam hgF

/-- **1-Lipschitz pushforward monotonicity of `observableDiameter`** for `κ > 0`. -/
theorem observableDiameter_mapLipschitz_le (X : MetricMeasureSpace.{u}) {α : Type v}
    [MetricSpace α] [CompleteSpace α] [TopologicalSpace.SeparableSpace α] [MeasurableSpace α]
    [BorelSpace α] (F : X → α) (hF : LipschitzWith 1 F) {κ : ℝ} (hκ : 0 < κ) :
    observableDiameter (X.mapLipschitz F hF) κ ≤ observableDiameter X κ :=
  ENNReal.toReal_mono (observableEDiameter_lt_top_of_pos X hκ).ne
    (observableEDiameter_mapLipschitz_le X F hF κ)

/-- Support reduction preserves `observableEDiameter`. -/
@[simp]
theorem observableEDiameter_supportSpace (X : MetricMeasureSpace.{u}) (κ : ℝ) :
    observableEDiameter X.supportSpace κ = observableEDiameter X κ := by
  classical
  change MeasureTheory.obsDiam X.supportMeasure (ENNReal.ofReal κ) =
    MeasureTheory.obsDiam X.measure (ENNReal.ofReal κ)
  refine le_antisymm ?_ ?_
  · refine MeasureTheory.obsDiam_le fun f hf ↦ ?_
    let f₀ : X → ℝ := fun x ↦ if hx : x ∈ X.support then f ⟨x, hx⟩ else 0
    have hf_on : LipschitzOnWith 1 f₀ X.support :=
      LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
        simp only [f₀, hx₁, hx₂, ↓reduceDIte, NNReal.coe_one, one_mul]
        exact (hf.dist_le_mul ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).trans_eq
          (by rw [NNReal.coe_one, one_mul, Subtype.dist_eq])
    obtain ⟨g, hg_lip, hg_eq⟩ := hf_on.extend_real
    have hmap : X.supportMeasure.map f = X.measure.map g := by
      rw [← X.map_supportMeasure,
        Measure.map_map hg_lip.continuous.measurable measurable_subtype_coe]
      congr 1; ext z
      simpa only [Function.comp_apply, f₀, z.2, ↓reduceDIte, Subtype.eta] using hg_eq z.2
    rw [hmap]
    exact MeasureTheory.partialDiam_map_le_obsDiam hg_lip
  · refine MeasureTheory.obsDiam_le fun g hg ↦ ?_
    have hg_sub : LipschitzWith 1 (g ∘ (Subtype.val : X.support → X)) :=
      by simpa using hg.comp (LipschitzWith.subtype_val X.support)
    have hmap : X.measure.map g = X.supportMeasure.map (g ∘ Subtype.val) := by
      rw [← X.map_supportMeasure, Measure.map_map hg.continuous.measurable measurable_subtype_coe]
    rw [hmap]
    exact MeasureTheory.partialDiam_map_le_obsDiam hg_sub

/-- MM-isomorphic spaces have equal `observableDiameter` for every `κ : ℝ`. -/
theorem IsMMIsomorphic.observableDiameter_eq {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : IsMMIsomorphic X Y) (κ : ℝ) :
    observableDiameter X κ = observableDiameter Y κ := by
  suffices observableEDiameter X κ = observableEDiameter Y κ by simp [observableDiameter, this]
  obtain ⟨e⟩ := h
  rw [← observableEDiameter_supportSpace X, ← observableEDiameter_supportSpace Y]
  refine le_antisymm ?_ ?_
  · refine MeasureTheory.obsDiam_le fun (f : X.support → ℝ) hf ↦ ?_
    have hfe : LipschitzWith 1 (f ∘ e.symm) := by simpa using hf.comp e.symm.isometry.lipschitzWith
    have hfem : @Measurable Y.support ℝ _ _ (f ∘ e.symm) := hfe.continuous.measurable
    have hmap : X.supportMeasure.map f = Y.supportMeasure.map (f ∘ e.symm) := by
      rw [← e.map_supportMeasure, Measure.map_map hfem e.measurable]
      congr 1; ext x; exact (congrArg f (e.symm_apply_apply x)).symm
    change MeasureTheory.partialDiam (X.supportMeasure.map f) _ ≤ _
    rw [hmap]; exact MeasureTheory.partialDiam_map_le_obsDiam hfe
  · refine MeasureTheory.obsDiam_le fun (g : Y.support → ℝ) hg ↦ ?_
    have hge : LipschitzWith 1 (g ∘ e) := by simpa using hg.comp e.isometry.lipschitzWith
    have hgm : @Measurable Y.support ℝ _ _ g := hg.continuous.measurable
    have hmap : Y.supportMeasure.map g = X.supportMeasure.map (g ∘ e) := by
      rw [← e.map_supportMeasure, Measure.map_map hgm e.measurable]
    change MeasureTheory.partialDiam (Y.supportMeasure.map g) _ ≤ _
    rw [hmap]; exact MeasureTheory.partialDiam_map_le_obsDiam hge

/-- Extended `(k + 1)`-set separation distance of an mm-space `X`. -/
def separationEDist (X : MetricMeasureSpace.{u}) {k : ℕ} (κ : Fin (k + 1) → ℝ) : ℝ≥0∞ :=
  MeasureTheory.separationDist X.measure (fun i ↦ ENNReal.ofReal (κ i))

/-- Real-valued `(k + 1)`-set separation distance `Sep(X; κ_0, …, κ_k)` of an mm-space `X`. -/
def separationDistMM (X : MetricMeasureSpace.{u}) {k : ℕ} (κ : Fin (k + 1) → ℝ) : ℝ :=
  (separationEDist X κ).toReal

/-- Real-valued two-set separation distance `Sep(X; κ_0, κ_1)` of an mm-space `X`. -/
def separationDistTwo (X : MetricMeasureSpace.{u}) (κ₀ κ₁ : ℝ) : ℝ :=
  (MeasureTheory.separationDist₂ X.measure (ENNReal.ofReal κ₀) (ENNReal.ofReal κ₁)).toReal

theorem separationDistTwo_lt_top_of_pos (X : MetricMeasureSpace.{u}) {κ : ℝ} (hκ : 0 < κ) :
    MeasureTheory.separationDist₂ X.measure (ENNReal.ofReal κ) (ENNReal.ofReal κ) < ∞ := by
  have hlt : ENNReal.ofReal (κ / 2) < ENNReal.ofReal κ :=
    (ENNReal.ofReal_lt_ofReal_iff hκ).mpr (half_lt_self hκ)
  exact lt_of_le_of_lt (MeasureTheory.separationDist₂_le_obsDiam X.measure hlt)
    (observableEDiameter_lt_top_of_pos X (half_pos hκ))

/-- **Gromov–Shioya comparison (upper bound)**: `ObsDiam(X; -2κ) ≤ Sep(X; κ, κ)` for `κ > 0`. -/
theorem observableDiameter_two_mul_le_separationDistTwo (X : MetricMeasureSpace.{u}) {κ : ℝ}
    (hκ : 0 < κ) : observableDiameter X (2 * κ) ≤ separationDistTwo X κ κ := by
  rw [observableDiameter, observableEDiameter, separationDistTwo,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact ENNReal.toReal_mono (separationDistTwo_lt_top_of_pos X hκ).ne
    (MeasureTheory.obsDiam_two_mul_le_separationDist₂ X.measure (ENNReal.ofReal_pos.mpr hκ))

/-- **Gromov–Shioya comparison (lower bound)**: `Sep(X; κ, κ) ≤ ObsDiam(X; -κ')` for
`0 < κ' < κ`. -/
theorem separationDistTwo_le_observableDiameter (X : MetricMeasureSpace.{u}) {κ κ' : ℝ}
    (hκ' : 0 < κ') (hlt : κ' < κ) : separationDistTwo X κ κ ≤ observableDiameter X κ' := by
  have hlt_enn : ENNReal.ofReal κ' < ENNReal.ofReal κ :=
    (ENNReal.ofReal_lt_ofReal_iff (hκ'.trans hlt)).mpr hlt
  exact ENNReal.toReal_mono (observableEDiameter_lt_top_of_pos X hκ').ne
    (MeasureTheory.separationDist₂_le_obsDiam X.measure hlt_enn)

/-! ### 5. Ky Fan Pullback Metric, Observable Distance `d_conc`, and Lévy Families -/

/-- The Ky Fan distance `d_KF` on functions `[0, 1) → ℝ` with respect to `paramMeasure`. -/
def kyFanParamDist (f g : ParamDomain → ℝ) : ℝ :=
  (MeasureTheory.kyFanEDist paramMeasure f g).toReal

theorem kyFanParamDist_self (f : ParamDomain → ℝ) : kyFanParamDist f f = 0 := by
  simp [kyFanParamDist]

theorem kyFanParamDist_comm (f g : ParamDomain → ℝ) : kyFanParamDist f g = kyFanParamDist g f := by
  simp [kyFanParamDist, MeasureTheory.kyFanEDist_comm]

theorem kyFanParamDist_le_one (f g : ParamDomain → ℝ) : kyFanParamDist f g ≤ 1 := by
  rw [kyFanParamDist]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    ((MeasureTheory.kyFanEDist_le_measure_univ paramMeasure f g).trans_eq measure_univ)).trans_eq
    ENNReal.toReal_one

theorem kyFanParamDist_triangle (f g h : ParamDomain → ℝ) :
    kyFanParamDist f h ≤ kyFanParamDist f g + kyFanParamDist g h := by
  have hfg := MeasureTheory.kyFanEDist_ne_top paramMeasure f g
  have hgh := MeasureTheory.kyFanEDist_ne_top paramMeasure g h
  rw [kyFanParamDist, kyFanParamDist, kyFanParamDist, ← ENNReal.toReal_add hfg hgh]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg, hgh⟩)
    (MeasureTheory.kyFanEDist_triangle paramMeasure f g h)

/-- The set `φ^* Lip_1(X)` of `[0, 1)` pullbacks of `1`-Lipschitz functions on `X`. -/
def lipschitzPullbacks {X : MetricMeasureSpace.{u}} (φ : Parameterization X) :
    Set (ParamDomain → ℝ) :=
  (· ∘ φ) '' {f : X → ℝ | LipschitzWith 1 f}

/-- Hausdorff Ky Fan distance on `[0, 1)` between the `1`-Lipschitz pullback families of two
parameterizations `φ : [0, 1) → X` and `ψ : [0, 1) → Y`. -/
def kyFanPullbackHausdorffDist {X : MetricMeasureSpace.{u}} {Y : MetricMeasureSpace.{v}}
    (φ : Parameterization X) (ψ : Parameterization Y) : ℝ :=
  (MeasureTheory.kyFanHausdorffEDist paramMeasure (lipschitzPullbacks φ)
    (lipschitzPullbacks ψ)).toReal

/-- **Gromov's observable distance** `d_conc(X, Y)` between two mm-spaces `X` and `Y`. -/
def observableDist (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) : ℝ :=
  (MeasureTheory.obsEDist X.measure Y.measure).toReal

theorem observableDist_def (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    observableDist X Y = (MeasureTheory.obsEDist X.measure Y.measure).toReal := rfl

theorem ofReal_observableDist_eq_obsEDist (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) :
    ENNReal.ofReal (observableDist X Y) = MeasureTheory.obsEDist X.measure Y.measure :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (MeasureTheory.obsEDist_le_one X.measure Y.measure))

/-- Set of `[0, 1)` pullback Hausdorff distances over all parameterizations of `X` and `Y`. -/
def observablePullbackSet (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) : Set ℝ :=
  {r : ℝ | ∃ (φ : Parameterization X) (ψ : Parameterization Y),
    r = kyFanPullbackHausdorffDist φ ψ}

theorem bddBelow_observablePullbackSet (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : BddBelow (observablePullbackSet X Y) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩

theorem observablePullbackSet_nonempty (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) : (observablePullbackSet X Y).Nonempty :=
  let ⟨φ⟩ := exists_parameterization X
  let ⟨ψ⟩ := exists_parameterization Y
  ⟨kyFanPullbackHausdorffDist φ ψ, φ, ψ, rfl⟩

private theorem kyFanEDist_pullback_sup_eq {α β γ₁ γ₂ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [PseudoMetricSpace γ₁] [PseudoMetricSpace γ₂]
    {μ : Measure α} {ν : Measure β} {h : α → β} (a : β → γ₁) (b : β → γ₂)
    (hp : ∀ (f : γ₁ → ℝ) (_ : LipschitzWith 1 f) (g : γ₂ → ℝ) (_ : LipschitzWith 1 g),
      MeasureTheory.kyFanEDist μ (f ∘ (a ∘ h)) (g ∘ (b ∘ h)) =
        MeasureTheory.kyFanEDist ν (f ∘ a) (g ∘ b)) :
    (⨆ u ∈ (· ∘ (a ∘ h)) '' {f : γ₁ → ℝ | LipschitzWith 1 f},
        ⨅ v ∈ (· ∘ (b ∘ h)) '' {g : γ₂ → ℝ | LipschitzWith 1 g},
          MeasureTheory.kyFanEDist μ u v) =
      ⨆ u ∈ (· ∘ a) '' {f : γ₁ → ℝ | LipschitzWith 1 f},
        ⨅ v ∈ (· ∘ b) '' {g : γ₂ → ℝ | LipschitzWith 1 g},
          MeasureTheory.kyFanEDist ν u v := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_iSup₂_of_le (f ∘ a) ⟨f, hf, rfl⟩ (le_iInf₂ ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact (iInf₂_le (g ∘ (b ∘ h)) ⟨g, hg, rfl⟩).trans_eq (hp f hf g hg)
  · refine iSup₂_le ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_iSup₂_of_le (f ∘ (a ∘ h)) ⟨f, hf, rfl⟩ (le_iInf₂ ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact (iInf₂_le (g ∘ b) ⟨g, hg, rfl⟩).trans_eq (hp f hf g hg).symm

private theorem kyFanHausdorffEDist_pullback_comp {α β γ₁ γ₂ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [PseudoMetricSpace γ₁] [MeasurableSpace γ₁] [OpensMeasurableSpace γ₁]
    [PseudoMetricSpace γ₂] [MeasurableSpace γ₂] [OpensMeasurableSpace γ₂]
    {μ : Measure α} {ν : Measure β} {h : α → β} (hh : MeasurePreserving h μ ν)
    {φ : β → γ₁} (hφ : Measurable φ) {ψ : β → γ₂} (hψ : Measurable ψ) :
    MeasureTheory.kyFanHausdorffEDist μ
        ((· ∘ (φ ∘ h)) '' {f : γ₁ → ℝ | LipschitzWith 1 f})
        ((· ∘ (ψ ∘ h)) '' {g : γ₂ → ℝ | LipschitzWith 1 g}) =
      MeasureTheory.kyFanHausdorffEDist ν
        ((· ∘ φ) '' {f : γ₁ → ℝ | LipschitzWith 1 f})
        ((· ∘ ψ) '' {g : γ₂ → ℝ | LipschitzWith 1 g}) := by
  have hpair : ∀ (f : γ₁ → ℝ) (_ : LipschitzWith 1 f) (g : γ₂ → ℝ) (_ : LipschitzWith 1 g),
      MeasureTheory.kyFanEDist μ (f ∘ (φ ∘ h)) (g ∘ (ψ ∘ h)) =
        MeasureTheory.kyFanEDist ν (f ∘ φ) (g ∘ ψ) := fun f hf g hg ↦ by
    rw [← Function.comp_assoc f φ h, ← Function.comp_assoc g ψ h]
    exact MeasureTheory.kyFanEDist_comp_measurePreserving hh
      (hf.continuous.measurable.comp hφ) (hg.continuous.measurable.comp hψ)
  rw [MeasureTheory.kyFanHausdorffEDist_def, MeasureTheory.kyFanHausdorffEDist_def]
  have h1 := kyFanEDist_pullback_sup_eq φ ψ hpair
  have h2 := kyFanEDist_pullback_sup_eq ψ φ fun g hg f hf ↦ by
    rw [MeasureTheory.kyFanEDist_comm μ, hpair f hf g hg, MeasureTheory.kyFanEDist_comm ν]
  have h2' : (⨆ v ∈ (· ∘ (ψ ∘ h)) '' {g : γ₂ → ℝ | LipschitzWith 1 g},
        ⨅ u ∈ (· ∘ (φ ∘ h)) '' {f : γ₁ → ℝ | LipschitzWith 1 f},
          MeasureTheory.kyFanEDist μ u v) =
      ⨆ v ∈ (· ∘ ψ) '' {g : γ₂ → ℝ | LipschitzWith 1 g},
        ⨅ u ∈ (· ∘ φ) '' {f : γ₁ → ℝ | LipschitzWith 1 f},
          MeasureTheory.kyFanEDist ν u v := by
    simp_rw [MeasureTheory.kyFanEDist_comm μ, MeasureTheory.kyFanEDist_comm ν]
    exact h2
  rw [h1, h2']

/-- Exact presentation of `GromovMM.observableDist X Y` as the infimum of
`kyFanPullbackHausdorffDist φ ψ` over `[0, 1)` parameterizations `φ, ψ`. -/
theorem observableDist_eq_sInf_parameterization (X : MetricMeasureSpace.{u})
    (Y : MetricMeasureSpace.{v}) :
    observableDist X Y = sInf (observablePullbackSet X Y) := by
  have hH_le_one : ∀ (φ : Parameterization X) (ψ : Parameterization Y),
      MeasureTheory.kyFanHausdorffEDist paramMeasure (lipschitzPullbacks φ)
        (lipschitzPullbacks ψ) ≤ 1 := fun φ ψ ↦ by
    refine MeasureTheory.kyFanHausdorffEDist_le ?_ ?_ <;>
      rintro _ ⟨_, -, rfl⟩ <;>
      exact ⟨(fun _ ↦ 0) ∘ _, ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, rfl⟩,
        (MeasureTheory.kyFanEDist_le_measure_univ paramMeasure _ _).trans_eq measure_univ⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (observablePullbackSet_nonempty X Y) ?_
    rintro _ ⟨φ, ψ, rfl⟩
    have hkf_eq : MeasureTheory.kyFanHausdorffEDist volume
        ((· ∘ (φ ∘ unitIntervalToParam)) '' {f : X → ℝ | LipschitzWith 1 f})
        ((· ∘ (ψ ∘ unitIntervalToParam)) '' {g : Y → ℝ | LipschitzWith 1 g}) =
        MeasureTheory.kyFanHausdorffEDist paramMeasure (lipschitzPullbacks φ)
          (lipschitzPullbacks ψ) :=
      kyFanHausdorffEDist_pullback_comp measurePreserving_unitIntervalToParam
        φ.measurable ψ.measurable
    have hle := (MeasureTheory.obsEDist_le
      (φ.measurePreserving_coe.comp measurePreserving_unitIntervalToParam)
      (ψ.measurePreserving_coe.comp measurePreserving_unitIntervalToParam)).trans_eq hkf_eq
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hH_le_one φ ψ)) hle
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hfin : MeasureTheory.obsEDist X.measure Y.measure ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (MeasureTheory.obsEDist_le_one X.measure Y.measure)
    have hlt := ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨φ', ψ', hφ', hψ', hH⟩ := by
      simpa only [MeasureTheory.obsEDist_def, iInf_lt_iff, exists_prop] using hlt
    let φ : Parameterization X := ⟨φ' ∘ paramToUnitInterval,
      hφ'.comp measurePreserving_paramToUnitInterval⟩
    let ψ : Parameterization Y := ⟨ψ' ∘ paramToUnitInterval,
      hψ'.comp measurePreserving_paramToUnitInterval⟩
    have hkf_eq : MeasureTheory.kyFanHausdorffEDist paramMeasure (lipschitzPullbacks φ)
        (lipschitzPullbacks ψ) =
        MeasureTheory.kyFanHausdorffEDist volume
          ((· ∘ φ') '' {f : X → ℝ | LipschitzWith 1 f})
          ((· ∘ ψ') '' {g : Y → ℝ | LipschitzWith 1 g}) :=
      kyFanHausdorffEDist_pullback_comp measurePreserving_paramToUnitInterval
        hφ'.measurable hψ'.measurable
    have hle_sInf : sInf (observablePullbackSet X Y) ≤ kyFanPullbackHausdorffDist φ ψ :=
      csInf_le (bddBelow_observablePullbackSet X Y) ⟨φ, ψ, rfl⟩
    refine hle_sInf.trans ?_
    rw [kyFanPullbackHausdorffDist, hkf_eq]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hH.le
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le] at htr

theorem observableDist_nonneg (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    0 ≤ observableDist X Y := ENNReal.toReal_nonneg

theorem observableDist_le_one (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    observableDist X Y ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top
    (MeasureTheory.obsEDist_le_one X.measure Y.measure)).trans_eq ENNReal.toReal_one

@[simp]
theorem observableDist_self (X : MetricMeasureSpace.{u}) : observableDist X X = 0 := by
  simp [observableDist]

theorem observableDist_symm (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    observableDist X Y = observableDist Y X := by
  rw [observableDist, observableDist, MeasureTheory.obsEDist_comm]

/-- **Triangle inequality for Gromov's observable distance `d_conc`** across arbitrary universes. -/
theorem observableDist_triangle (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v})
    (Z : MetricMeasureSpace.{w}) :
    observableDist X Z ≤ observableDist X Y + observableDist Y Z := by
  have hXY : MeasureTheory.obsEDist X.measure Y.measure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (MeasureTheory.obsEDist_le_one X.measure Y.measure)
  have hYZ : MeasureTheory.obsEDist Y.measure Z.measure ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (MeasureTheory.obsEDist_le_one Y.measure Z.measure)
  rw [observableDist, observableDist, observableDist, ← ENNReal.toReal_add hXY hYZ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hXY, hYZ⟩)
    (MeasureTheory.obsEDist_triangle X.measure Y.measure Z.measure)

/-- **Observable distance is bounded above by box distance**: `observableDist X Y ≤ boxDist X Y`. -/
theorem observableDist_le_boxDist (X : MetricMeasureSpace.{u}) (Y : MetricMeasureSpace.{v}) :
    observableDist X Y ≤ boxDist X Y := by
  rw [observableDist, boxDist_eq_toReal_boxEDist]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (MeasureTheory.boxEDist_le_one X.measure Y.measure))
    (MeasureTheory.obsEDist_le_boxEDist X.measure Y.measure)

/-- MM-isomorphic spaces have observable distance `0`. -/
theorem IsMMIsomorphic.observableDist_eq_zero {X : MetricMeasureSpace.{u}}
    {Y : MetricMeasureSpace.{v}} (h : IsMMIsomorphic X Y) : observableDist X Y = 0 :=
  le_antisymm ((observableDist_le_boxDist X Y).trans_eq h.boxDist_eq_zero)
    (observableDist_nonneg X Y)

/-- Congruence invariance of `observableDist` under `IsMMIsomorphic` on both arguments. -/
theorem observableDist_congr {X₁ : MetricMeasureSpace.{u}} {X₂ : MetricMeasureSpace.{v}}
    {Y₁ : MetricMeasureSpace.{w}} {Y₂ : MetricMeasureSpace.{u'}}
    (hX : IsMMIsomorphic X₁ X₂) (hY : IsMMIsomorphic Y₁ Y₂) :
    observableDist X₁ Y₁ = observableDist X₂ Y₂ := by
  refine le_antisymm ?_ ?_
  · calc observableDist X₁ Y₁ ≤ observableDist X₁ X₂ + observableDist X₂ Y₁ :=
          observableDist_triangle X₁ X₂ Y₁
      _ ≤ observableDist X₁ X₂ + (observableDist X₂ Y₂ + observableDist Y₂ Y₁) :=
          add_le_add le_rfl (observableDist_triangle X₂ Y₂ Y₁)
      _ = observableDist X₂ Y₂ := by
          rw [hX.observableDist_eq_zero, hY.symm.observableDist_eq_zero]; ring
  · calc observableDist X₂ Y₂ ≤ observableDist X₂ X₁ + observableDist X₁ Y₂ :=
          observableDist_triangle X₂ X₁ Y₂
      _ ≤ observableDist X₂ X₁ + (observableDist X₁ Y₁ + observableDist Y₁ Y₂) :=
          add_le_add le_rfl (observableDist_triangle X₁ Y₁ Y₂)
      _ = observableDist X₁ Y₁ := by
          rw [hX.symm.observableDist_eq_zero, hY.observableDist_eq_zero]; ring

/-- All one-point Gromov mm-spaces across arbitrary universes are mm-isomorphic. -/
theorem isMMIsomorphic_pointSpace_unitPointSpace :
    IsMMIsomorphic pointSpace.{u} unitPointSpace := by
  let f : pointSpace.{u} → unitPointSpace := fun _ ↦ (() : unitPointSpace)
  refine isMMIsomorphic_of_measurePreserving_isometry (X := pointSpace.{u}) (Y := unitPointSpace)
    (f := f) (Isometry.of_dist_eq fun x y ↦ by
      have hxy : x = y := Subsingleton.elim (α := PUnit) x y
      rw [hxy, dist_self, dist_self])
    ⟨measurable_const, ?_⟩
  change (Measure.dirac PUnit.unit).map (fun _ : PUnit ↦ ()) = Measure.dirac ()
  rw [Measure.map_const, measure_univ, one_smul]

/-- A sequence `X : ℕ → MetricMeasureSpace.{u}` is a **Lévy concentration family** if for every
`κ > 0`, its observable diameter `observableDiameter (X n) κ` converges to `0` as `n → ∞`. -/
def IsLevyFamily (X : ℕ → MetricMeasureSpace.{u}) : Prop :=
  ∀ κ : ℝ, 0 < κ → Tendsto (fun n ↦ observableDiameter (X n) κ) atTop (𝓝 0)

theorem isLevyFamily_def (X : ℕ → MetricMeasureSpace.{u}) :
    IsLevyFamily X =
      (∀ κ : ℝ, 0 < κ → Tendsto (fun n ↦ observableDiameter (X n) κ) atTop (𝓝 0)) := rfl

/-- Exact equivalence between `GromovMM.IsLevyFamily X` and
`MeasureTheory.IsLevyFamily (fun n ↦ (X n).measure)`. -/
theorem isLevyFamily_iff_measureTheory {X : ℕ → MetricMeasureSpace.{u}} :
    IsLevyFamily X ↔ MeasureTheory.IsLevyFamily (fun n ↦ (X n).measure) := by
  rw [MeasureTheory.isLevyFamily_iff_forall_obsDiam]
  refine ⟨fun h κ hκ ↦ ?_, fun h κ hκ ↦ ?_⟩
  · set r : ℝ := (min κ 1).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos (lt_min hκ zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    have hof : ENNReal.ofReal r = min κ 1 := ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (observableDiameter (X n) r)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (h r hr_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun n ↦ ?_
    rw [ofReal_observableDiameter_eq hr_pos, observableEDiameter, hof]
    exact MeasureTheory.obsDiam_antitone (X n).measure (min_le_left _ _)
  · have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (h (ENNReal.ofReal κ) (ENNReal.ofReal_pos.mpr hκ))
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← observableDiameter_def] using hlim

/-- **Gromov's concentration characterization of Lévy families**: a sequence `X_n` of mm-spaces is
a Lévy family if and only if `observableDist (X n) pointSpace → 0` as `n → ∞`. -/
theorem isLevyFamily_iff_tendsto_observableDist_pointSpace {X : ℕ → MetricMeasureSpace.{u}} :
    IsLevyFamily X ↔ Tendsto (fun n ↦ observableDist (X n) pointSpace.{v}) atTop (𝓝 0) := by
  rw [isLevyFamily_iff_measureTheory,
    ← MeasureTheory.tendsto_obsEDist_dirac_unit_iff_isLevyFamily]
  have heq : ∀ n, observableDist (X n) pointSpace.{v} =
      (MeasureTheory.obsEDist (X n).measure (Measure.dirac ())).toReal := fun n ↦
    observableDist_congr (X₂ := X n) (Y₂ := unitPointSpace)
      (IsMMIsomorphic.refl (X n)) isMMIsomorphic_pointSpace_unitPointSpace
  simp_rw [heq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun n ↦ ?_
    simpa only [Function.comp_def] using ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top
        (MeasureTheory.obsEDist_le_one (X n).measure (Measure.dirac ())))

/-- Non-vacuity witness: the shrinking two-point sequence `twoPointSpace (1 / (n + 1))` forms a
genuine non-constant Lévy concentration family. -/
theorem isLevyFamily_shrinking_twoPointSpace :
    IsLevyFamily (fun n : ℕ ↦ twoPointSpace (1 / ((n : ℝ) + 1))) := by
  rw [isLevyFamily_iff_tendsto_observableDist_pointSpace.{0, 0}]
  have hbox_le : ∀ n : ℕ,
      boxDist (twoPointSpace (1 / ((n : ℝ) + 1))) pointSpace.{0} ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have heq : boxDist (twoPointSpace (1 / ((n : ℝ) + 1))) pointSpace.{0} =
        boxDist (twoPointSpace (1 / ((n : ℝ) + 1))) (twoPointSpace 0) := by
      refine boxDist_congr (IsMMIsomorphic.refl _) ?_
      let fpt : pointSpace.{0} → twoPointSpace 0 := fun _ ↦ ((0 : ℝ) : twoPointSpace 0)
      refine isMMIsomorphic_of_measurePreserving_isometry (X := pointSpace.{0})
        (Y := twoPointSpace 0) (f := fpt)
        (Isometry.of_dist_eq fun x y ↦ by
          have hxy : x = y := Subsingleton.elim (α := PUnit) x y
          rw [hxy, dist_self, dist_self])
        ⟨measurable_const, ?_⟩
      change (Measure.dirac PUnit.unit).map (fun _ : PUnit ↦ (0 : ℝ)) =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ)
      rw [Measure.map_const, measure_univ, one_smul, ← add_smul, ENNReal.inv_two_add_inv_two,
        one_smul]
    rw [heq]
    set d : ℝ := 1 / ((n : ℝ) + 1)
    have hd_pos : 0 < d := by positivity
    let f₁ : ParamDomain → ℝ := fun t ↦ if (t : ℝ) < 1 / 2 then 0 else d
    let f₀ : ParamDomain → ℝ := fun _ ↦ 0
    have hf₀_mp : MeasurePreserving f₀ paramMeasure (twoPointSpace 0).measure := by
      refine ⟨measurable_const, ?_⟩
      change paramMeasure.map (fun _ : ParamDomain ↦ (0 : ℝ)) =
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ)
      rw [Measure.map_const, measure_univ, one_smul, ← add_smul, ENNReal.inv_two_add_inv_two,
        one_smul]
    have hhalf_meas : MeasurableSet {t : ParamDomain | (t : ℝ) < 1 / 2} :=
      (isOpen_lt continuous_subtype_val continuous_const).measurableSet
    have hhalf_vol : paramMeasure {t : ParamDomain | (t : ℝ) < 1 / 2} = (2 : ℝ≥0∞)⁻¹ := by
      rw [paramMeasure_apply, show Subtype.val '' {t : ParamDomain | (t : ℝ) < 1 / 2} =
          Set.Ico (0 : ℝ) (1 / 2) by
        ext x; simp only [mem_image, mem_ofPred_eq, mem_Ico]
        exact ⟨fun ⟨t, ht, htx⟩ ↦ ⟨htx ▸ t.2.1, htx ▸ ht⟩,
          fun ⟨hx0, hx2⟩ ↦ ⟨⟨x, hx0, by linarith⟩, hx2, rfl⟩⟩,
        Real.volume_Ico, sub_zero, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    have hf₁_meas : Measurable f₁ := measurable_const.ite hhalf_meas measurable_const
    let μd : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac d
    have hf₁_mp' : MeasurePreserving f₁ paramMeasure μd := by
      refine ⟨hf₁_meas, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply hf₁_meas hs]
      have hcompl_vol : paramMeasure {t : ParamDomain | (t : ℝ) < 1 / 2}ᶜ = (2 : ℝ≥0∞)⁻¹ := by
        rw [prob_compl_eq_one_sub hhalf_meas, hhalf_vol, ← ENNReal.inv_two_add_inv_two,
          ENNReal.add_sub_cancel_left (by simp)]
      by_cases h0s : (0 : ℝ) ∈ s <;> by_cases hds : d ∈ s
      · have hpre : f₁ ⁻¹' s = Set.univ := eq_univ_of_forall fun t ↦ by
          rw [mem_preimage]; dsimp only [f₁]; split_ifs <;> assumption
        simp [μd, hpre, Measure.dirac_apply' _ hs, h0s, hds, ENNReal.inv_two_add_inv_two]
      · have hpre : f₁ ⁻¹' s = {t : ParamDomain | (t : ℝ) < 1 / 2} := by
          ext t; simp only [mem_preimage, mem_ofPred_eq, f₁]
          split_ifs with ht
          · exact iff_of_true h0s ht
          · exact iff_of_false hds ht
        rw [hpre, hhalf_vol]
        simp [μd, Measure.dirac_apply' _ hs, h0s, hds]
      · have hpre : f₁ ⁻¹' s = {t : ParamDomain | (t : ℝ) < 1 / 2}ᶜ := by
          ext t; simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, f₁]
          split_ifs with ht
          · exact iff_of_false h0s (not_not.mpr ht)
          · exact iff_of_true hds ht
        rw [hpre, hcompl_vol]
        simp [μd, Measure.dirac_apply' _ hs, h0s, hds]
      · have hpre : f₁ ⁻¹' s = ∅ := by
          ext t; rw [mem_preimage, mem_empty_iff_false]; dsimp only [f₁]
          split_ifs <;> simp [h0s, hds]
        simp [μd, hpre, Measure.dirac_apply' _ hs, h0s, hds]
    refine boxDistWeighted_le_of_mem ⟨hd_pos.le, ⟨f₁, hf₁_mp'⟩, ⟨f₀, hf₀_mp⟩, Set.univ,
      MeasurableSet.univ, by simp, fun s _ t _ ↦ ?_⟩
    change |dist (f₁ s) (f₁ t) - dist (0 : ℝ) 0| ≤ d
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg]
    dsimp only [f₁]
    split_ifs <;> simp [Real.dist_eq, abs_of_pos hd_pos, hd_pos.le]
  have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (fun n ↦ observableDist_nonneg _ _)
    (fun n ↦ (observableDist_le_boxDist _ _).trans (hbox_le n)) hlim

/-- Negative witness: the constant two-point sequence `twoPointSpace 1` is not a Lévy family. -/
theorem not_isLevyFamily_const_twoPointSpace :
    ¬ IsLevyFamily (fun _ : ℕ ↦ twoPointSpace 1) := by
  rw [isLevyFamily_iff_measureTheory]
  exact MeasureTheory.not_isLevyFamily_twoPointUniformMeasure

end GromovMM
