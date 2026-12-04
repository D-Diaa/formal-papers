module

public import PaperLib.Dynamics.IntervalMap.PiecewiseC1Map
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The Baire Space of Continuous Measure-Preserving Interval Maps

Formalizes the complete metric space $C(\lambda)$ of continuous Lebesgue measure-preserving
self-maps of $[0, 1]$ and the Bobok–Troubetzkoy density of continuous piecewise affine maps,
under standard Lean axioms:

1. `Dynamics.ContinuousMeasurePreserving` ($C(\lambda)$): continuous measure-preserving self-maps
   of `unitInterval`, uniform sup metric from `C(unitInterval, unitInterval)`, closedness,
   completeness, Baire property, nontriviality, and extension to `ℝ` preserving
   `ProbabilityTheory.unitUniformMeasure`.
2. `Dynamics.IsContinuousPiecewiseAffineOnIcc` /
   `Dynamics.ContinuousMeasurePreserving.IsContinuousPiecewiseAffine`: continuous piecewise affine
   maps with nonzero slopes (`Dynamics.IsAffineOnIcc`) and bridge to `Dynamics.IsPiecewiseC1` with
   bounded derivative.
3. `Dynamics.dense_continuousPiecewiseAffine`: Bobok–Troubetzkoy approximation via the three-sweep
   piecewise affine construction on the image-extrema range grid.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology unitInterval

namespace Dynamics

/-! ### 1. The Complete Metric Space `ContinuousMeasurePreserving` -/

/-- A continuous self-map of `unitInterval` preserving the canonical Lebesgue probability measure
`volume`. -/
@[ext]
structure ContinuousMeasurePreserving where
  /-- The underlying continuous map `unitInterval → unitInterval`. -/
  toContinuousMap : C(I, I)
  /-- Preservation of the Lebesgue probability measure on `unitInterval`. -/
  measurePreserving_volume : MeasurePreserving toContinuousMap (volume : Measure I) volume

namespace ContinuousMeasurePreserving

/-- Injection of `ContinuousMeasurePreserving` into `C(unitInterval, unitInterval)`. -/
theorem toContinuousMap_injective : Function.Injective toContinuousMap :=
  fun _ _ h ↦ ContinuousMeasurePreserving.ext h

instance : FunLike ContinuousMeasurePreserving I I where
  coe f := f.toContinuousMap
  coe_injective _ _ h := toContinuousMap_injective (DFunLike.coe_injective h)

instance : ContinuousMapClass ContinuousMeasurePreserving I I where
  map_continuous f := f.toContinuousMap.continuous

/-- Evaluation of `toContinuousMap` agrees with function coercion. -/
@[simp, grind =]
theorem coe_toContinuousMap (f : ContinuousMeasurePreserving) (x : I) :
    f.toContinuousMap x = f x := by rfl

/-- Canonical continuous extension of `f : ContinuousMeasurePreserving` to `ℝ` via `Set.IccExtend`
(constant outside `[0, 1]`). -/
def extend (f : ContinuousMeasurePreserving) : ℝ → ℝ :=
  Set.IccExtend zero_le_one fun x : I ↦ (f x : ℝ)

/-- Definitional unfolding of `Dynamics.ContinuousMeasurePreserving.extend`. -/
theorem extend_def (f : ContinuousMeasurePreserving) :
    f.extend = Set.IccExtend zero_le_one fun x : I ↦ (f x : ℝ) := by rfl

/-- On `unitInterval`, `f.extend` agrees with `f`. -/
@[simp, grind =]
theorem extend_coe (f : ContinuousMeasurePreserving) (x : I) : f.extend x = (f x : ℝ) := by
  simpa only [extend] using Set.IccExtend_of_mem zero_le_one (fun y : I ↦ (f y : ℝ)) x.2

/-- The extension `f.extend : ℝ → ℝ` is continuous everywhere on `ℝ`. -/
theorem continuous_extend (f : ContinuousMeasurePreserving) : Continuous f.extend :=
  (continuous_subtype_val.comp (map_continuous f)).Icc_extend'

/-- The extension `f.extend` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_extend (f : ContinuousMeasurePreserving) :
    MapsTo f.extend (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
  (f.extend_coe ⟨x, hx⟩) ▸ (f ⟨x, hx⟩).2

/-- The extension `f.extend : ℝ → ℝ` preserves `unitUniformMeasure`. -/
theorem measurePreserving_extend (f : ContinuousMeasurePreserving) :
    MeasurePreserving f.extend unitUniformMeasure unitUniformMeasure :=
  (measurePreserving_unitUniformMeasure_iff_restrict
    f.continuous_extend.measurable f.mapsTo_extend).mpr <|
    (show f.mapsTo_extend.restrict f.extend (Set.Icc 0 1) (Set.Icc 0 1) = f.toContinuousMap from
      funext fun x ↦ Subtype.ext (f.extend_coe x)) ▸ f.measurePreserving_volume

/-- Construct a `ContinuousMeasurePreserving` map from a real function continuous on `[0, 1]`,
mapping `[0, 1]` into `[0, 1]`, and preserving `unitUniformMeasure`. -/
def ofReal (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmaps : MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) :
    ContinuousMeasurePreserving where
  toContinuousMap :=
    ⟨hmaps.restrict f (Set.Icc 0 1) (Set.Icc 0 1), hcont.domRestrict.subtype_mk _⟩
  measurePreserving_volume :=
    (measurePreserving_unitUniformMeasure_iff_restrict hmp.measurable hmaps).mp hmp

/-- Evaluation of `ofReal` on `x : unitInterval`. -/
@[simp, grind =]
theorem ofReal_apply (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmaps : MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure) (x : I) :
    ((ofReal f hcont hmaps hmp x : I) : ℝ) = f x := by rfl

/-- On `[0, 1]`, `(ofReal f ...).extend` agrees with `f`. -/
theorem ofReal_extend_of_mem (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmaps : MapsTo f (Set.Icc 0 1) (Set.Icc 0 1))
    (hmp : MeasurePreserving f unitUniformMeasure unitUniformMeasure)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : (ofReal f hcont hmaps hmp).extend x = f x :=
  (ofReal f hcont hmaps hmp).extend_coe ⟨x, hx⟩

instance instMetricSpace : MetricSpace ContinuousMeasurePreserving :=
  MetricSpace.induced toContinuousMap toContinuousMap_injective inferInstance

/-- The metric on `ContinuousMeasurePreserving` is the uniform sup distance in
`C(unitInterval, unitInterval)`. -/
theorem dist_eq (f g : ContinuousMeasurePreserving) :
    dist f g = dist f.toContinuousMap g.toContinuousMap := rfl

/-- Strict uniform-distance characterization on `ContinuousMeasurePreserving`. -/
theorem dist_lt_iff {f g : ContinuousMeasurePreserving} {C : ℝ} (hC : 0 < C) :
    dist f g < C ↔ ∀ x : I, |(f x : ℝ) - (g x : ℝ)| < C := by
  rw [dist_eq, ContinuousMap.dist_lt_iff hC]
  exact forall_congr' fun x ↦ by rw [Subtype.dist_eq, Real.dist_eq]; rfl

/-- Nonstrict uniform-distance characterization on `ContinuousMeasurePreserving`. -/
theorem dist_le_iff {f g : ContinuousMeasurePreserving} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ x : I, |(f x : ℝ) - (g x : ℝ)| ≤ C := by
  rw [dist_eq, ContinuousMap.dist_le hC]
  exact forall_congr' fun x ↦ by rw [Subtype.dist_eq, Real.dist_eq]; rfl

/-- The space of measure-preserving maps is closed inside `C(unitInterval, unitInterval)`. -/
theorem isClosed_range_toContinuousMap : IsClosed (Set.range toContinuousMap) := by
  rw [← isSeqClosed_iff_isClosed]; intro u f hu_mem hu_tend
  choose fn hfn using hu_mem
  refine ⟨⟨f, f.continuous.measurable,
    MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_⟩, rfl⟩
  rw [integral_map (μ := (volume : Measure I)) f.continuous.measurable.aemeasurable
    φ.continuous.aestronglyMeasurable]
  have hconst (n : ℕ) : ∫ x : I, φ (u n x) ∂volume = ∫ y : I, φ y ∂volume := by
    have hmap := integral_map (μ := (volume : Measure I))
      (u n).continuous.measurable.aemeasurable φ.continuous.aestronglyMeasurable
    rw [show (volume : Measure I).map (u n) = volume by
      rw [← hfn n]; exact (fn n).measurePreserving_volume.map_eq] at hmap
    exact hmap.symm
  have heval (x : I) : Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ (Metric.tendsto_atTop.mp hu_tend ε hε).imp
      fun _ hN n hn ↦ (ContinuousMap.dist_lt_iff hε).mp (hN n hn) x
  have hlim : Tendsto (fun n ↦ ∫ x : I, φ (u n x) ∂volume) atTop
      (𝓝 (∫ x : I, φ (f x) ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖)
      (fun n ↦ (φ.continuous.comp (u n).continuous).aestronglyMeasurable) (integrable_const ‖φ‖)
      (fun n ↦ Eventually.of_forall fun x ↦ φ.norm_coe_le_norm (u n x))
      (Eventually.of_forall fun x ↦ (φ.continuous.continuousAt.tendsto).comp (heval x))
  exact tendsto_nhds_unique hlim (by simpa only [hconst] using tendsto_const_nhds)

instance instCompleteSpace : CompleteSpace ContinuousMeasurePreserving := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε :
      CauchySeq (toContinuousMap ∘ u))
  obtain ⟨f, rfl⟩ := isClosed_range_toContinuousMap.mem_of_tendsto hg
    (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  exact ⟨f, by rw [Metric.tendsto_atTop] at hg ⊢; exact hg⟩

/-- `ContinuousMeasurePreserving` is a Baire space. -/
theorem baireSpace : BaireSpace ContinuousMeasurePreserving := inferInstance

/-- The identity map in `ContinuousMeasurePreserving`. -/
def id : ContinuousMeasurePreserving where
  toContinuousMap := ContinuousMap.id I
  measurePreserving_volume := MeasurePreserving.id (volume : Measure I)

/-- Evaluation of `ContinuousMeasurePreserving.id`. -/
@[simp, grind =]
theorem id_apply (x : I) : id x = x := by rfl

/-- The symmetric tent map as an element of `ContinuousMeasurePreserving`. -/
def tent : ContinuousMeasurePreserving :=
  ofReal tentMap continuous_tentMap.continuousOn mapsTo_tentMap_Icc
    measurePreserving_tentMap_unitUniformMeasure

/-- Evaluation of `ContinuousMeasurePreserving.tent`. -/
@[simp, grind =]
theorem tent_apply (x : I) : ((tent x : I) : ℝ) = tentMap x := by rfl

/-- On `[0, 1]`, `tent.extend` agrees with `tentMap`. -/
theorem tent_extend_of_mem {x : ℝ} (hx : x ∈ Set.Icc 0 1) : tent.extend x = tentMap x :=
  (tent.extend_coe ⟨x, hx⟩).trans (tent_apply ⟨x, hx⟩)

instance instNontrivial : Nontrivial ContinuousMeasurePreserving := by
  refine ⟨⟨id, tent, fun h ↦ ?_⟩⟩
  have h12 := congrArg (fun g : ContinuousMeasurePreserving ↦
    ((g ⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ)) h
  simp only [id_apply, tent_apply, tentMap_half] at h12; norm_num at h12

end ContinuousMeasurePreserving

/-! ### 2. Continuous Piecewise Affine Maps and Bridge to Piecewise $C^1$ Maps -/

/-- A map `f : ℝ → ℝ` is continuous piecewise affine on `[0, 1]` with respect to a strictly
increasing breakpoint grid `0 = t 0 < t 1 < ... < t m = 1` if it is continuous on `[0, 1]`,
maps `[0, 1]` into `[0, 1]`, and is affine with nonzero slope (`Dynamics.IsAffineOnIcc`) on every
closed subinterval `[t i.castSucc, t i.succ]`. -/
def IsContinuousPiecewiseAffineOnIcc (f : ℝ → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) : Prop :=
  t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧ ContinuousOn f (Set.Icc 0 1) ∧
    MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
    ∀ i : Fin m, IsAffineOnIcc f (t i.castSucc) (t i.succ)

/-- Definitional unfolding of `Dynamics.IsContinuousPiecewiseAffineOnIcc`. -/
theorem isContinuousPiecewiseAffineOnIcc_def (f : ℝ → ℝ) {m : ℕ} (t : Fin (m + 1) → ℝ) :
    IsContinuousPiecewiseAffineOnIcc f t =
      (t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧ ContinuousOn f (Set.Icc 0 1) ∧
        MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
        ∀ i : Fin m, IsAffineOnIcc f (t i.castSucc) (t i.succ)) := by rfl

/-- Logical characterization of `Dynamics.IsContinuousPiecewiseAffineOnIcc`. -/
theorem isContinuousPiecewiseAffineOnIcc_iff {f : ℝ → ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ} :
    IsContinuousPiecewiseAffineOnIcc f t ↔
      t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧ ContinuousOn f (Set.Icc 0 1) ∧
        MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) ∧
        ∀ i : Fin m, IsAffineOnIcc f (t i.castSucc) (t i.succ) := by rfl

namespace IsContinuousPiecewiseAffineOnIcc

variable {f : ℝ → ℝ} {m : ℕ} {t : Fin (m + 1) → ℝ}

/-- Every continuous piecewise affine map on `[0, 1]` is piecewise $C^1$ on the same grid. -/
theorem isPiecewiseC1OnIcc (hf : IsContinuousPiecewiseAffineOnIcc f t) :
    IsPiecewiseC1OnIcc f t := by
  refine isPiecewiseC1OnIcc_iff.mpr ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, fun i ↦ ?_⟩
  obtain ⟨s, -, hs⟩ := isAffineOnIcc_iff.mp (hf.2.2.2.2.2 i)
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ f (t i.castSucc) + s * (x - t i.castSucc)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact hcd.contDiffOn.congr fun x hx ↦ hs x (Set.Ioo_subset_Icc_self hx)

/-- Every continuous piecewise affine map on `[0, 1]` has uniformly bounded derivative across all
open branches. -/
theorem exists_abs_deriv_le (hf : IsContinuousPiecewiseAffineOnIcc f t) :
    ∃ M : ℝ, ∀ i : Fin m, ∀ x ∈ Set.Ioo (t i.castSucc) (t i.succ), |deriv f x| ≤ M := by
  classical
  choose s _ hs using fun i : Fin m ↦ isAffineOnIcc_iff.mp (hf.2.2.2.2.2 i)
  refine ⟨∑ i : Fin m, |s i|, fun i x hx ↦ ?_⟩
  have hev : f =ᶠ[𝓝 x] fun z : ℝ ↦ f (t i.castSucc) + s i * (z - t i.castSucc) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun z hz ↦
      hs i z (Set.Ioo_subset_Icc_self hz)
  have hderiv : deriv f x = s i := by
    rw [hev.deriv_eq, deriv_const_add, deriv_const_mul _ (differentiableAt_id.sub_const _),
      deriv_sub_const, deriv_id'', mul_one]
  rw [hderiv]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ i)

end IsContinuousPiecewiseAffineOnIcc

/-- A `ContinuousMeasurePreserving` map `f` is continuous piecewise affine if its canonical
extension `f.extend` is `IsContinuousPiecewiseAffineOnIcc` for some finite breakpoint grid. -/
def ContinuousMeasurePreserving.IsContinuousPiecewiseAffine
    (f : ContinuousMeasurePreserving) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), IsContinuousPiecewiseAffineOnIcc f.extend t

/-- Definitional unfolding of `ContinuousMeasurePreserving.IsContinuousPiecewiseAffine`. -/
theorem ContinuousMeasurePreserving.isContinuousPiecewiseAffine_def
    (f : ContinuousMeasurePreserving) :
    f.IsContinuousPiecewiseAffine =
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), IsContinuousPiecewiseAffineOnIcc f.extend t := by rfl

/-- Logical characterization of `ContinuousMeasurePreserving.IsContinuousPiecewiseAffine`. -/
theorem ContinuousMeasurePreserving.isContinuousPiecewiseAffine_iff
    {f : ContinuousMeasurePreserving} :
    f.IsContinuousPiecewiseAffine ↔
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), IsContinuousPiecewiseAffineOnIcc f.extend t := by rfl

/-- Every continuous piecewise affine `ContinuousMeasurePreserving` map has piecewise $C^1$
extension. -/
theorem ContinuousMeasurePreserving.IsContinuousPiecewiseAffine.isPiecewiseC1
    {f : ContinuousMeasurePreserving} (hf : f.IsContinuousPiecewiseAffine) :
    IsPiecewiseC1 f.extend :=
  isPiecewiseC1_iff.mpr <| let ⟨m, t, hft⟩ := hf; ⟨m, t, hft.isPiecewiseC1OnIcc⟩

/-- Every continuous piecewise affine `ContinuousMeasurePreserving` map has `unitUniformMeasure`-
essentially bounded derivative. -/
theorem ContinuousMeasurePreserving.IsContinuousPiecewiseAffine.exists_abs_deriv_le
    {f : ContinuousMeasurePreserving} (hf : f.IsContinuousPiecewiseAffine) :
    ∃ M : ℝ, ∀ᵐ x ∂unitUniformMeasure, |deriv f.extend x| ≤ M := by
  obtain ⟨m, t, hft⟩ := hf
  obtain ⟨M, hM⟩ := hft.exists_abs_deriv_le
  refine ⟨M, (ae_iff.mpr hft.isPiecewiseC1OnIcc.measure_compl_iUnion_Ioo).mono fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact hM i x hi

/-- The identity map in `ContinuousMeasurePreserving` is continuous piecewise affine. -/
theorem ContinuousMeasurePreserving.isContinuousPiecewiseAffine_id :
    ContinuousMeasurePreserving.id.IsContinuousPiecewiseAffine := by
  refine ⟨1, ![0, 1], rfl, rfl, ?_, id.continuous_extend.continuousOn, id.mapsTo_extend, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i
    refine ⟨1, one_ne_zero, fun x hx ↦ ?_⟩
    change x ∈ Set.Icc (0 : ℝ) 1 at hx
    have h0 : id.extend 0 = 0 := id.extend_coe ⟨0, le_rfl, zero_le_one⟩
    have hx' : id.extend x = x := id.extend_coe ⟨x, hx⟩
    change id.extend x = id.extend 0 + 1 * (x - 0); rw [hx', h0]; ring

/-- The symmetric tent map in `ContinuousMeasurePreserving` is continuous piecewise affine. -/
theorem ContinuousMeasurePreserving.isContinuousPiecewiseAffine_tent :
    ContinuousMeasurePreserving.tent.IsContinuousPiecewiseAffine := by
  refine ⟨2, tentMapGrid, ?_, ?_, ?_, tent.continuous_extend.continuousOn,
    tent.mapsTo_extend, ?_⟩
  · rw [tentMapGrid_def]; rfl
  · rw [tentMapGrid_def]; rfl
  · intro j₁ j₂ h12; rw [tentMapGrid_def]
    fin_cases j₁ <;> fin_cases j₂ <;> simp at h12 ⊢ ; norm_num
  · intro i; fin_cases i
    · rw [tentMapGrid_def]; change IsAffineOnIcc tent.extend 0 (1 / 2)
      refine ⟨2, two_ne_zero, fun x hx ↦ ?_⟩
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
      rw [tent_extend_of_mem hx01, tent_extend_of_mem ⟨le_rfl, zero_le_one⟩,
        tentMap_zero, tentMap_apply, abs_of_nonpos (by linarith [hx.2])]; ring
    · rw [tentMapGrid_def]; change IsAffineOnIcc tent.extend (1 / 2) 1
      refine ⟨-2, by norm_num, fun x hx ↦ ?_⟩
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hx.1, hx.2⟩
      rw [tent_extend_of_mem hx01, tent_extend_of_mem ⟨by norm_num, by norm_num⟩,
        tentMap_half, tentMap_apply, abs_of_nonneg (by linarith [hx.1])]; ring

/-! ### 3. Three-Sweep Combinatorics & Piecewise Linear Interpolation Helpers -/

private lemma finRange_take_succ {m n : ℕ} (hn : n < m) :
    (List.finRange m).take (n + 1) = (List.finRange m).take n ++ [⟨n, hn⟩] := by
  refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
  simp only [List.getElem_take, List.getElem_finRange]
  by_cases hlt : idx < n
  · rw [List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_take, List.getElem_finRange]
  · have hidx : idx = n := by simp at h1; omega
    subst hidx
    rw [List.getElem_append_right (by simp)]; simp

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

private lemma fin_sum_sub {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∑ r : Fin n, (t r.succ - t r.castSucc) = t (Fin.last n) - t 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ]
    rw [ih (fun j ↦ t j.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]; ring

private lemma measure_inter_eq_of_compl_null {A B : Set ℝ} (hB : MeasurableSet B)
    (hnull : unitUniformMeasure Bᶜ = 0) :
    unitUniformMeasure (A ∩ B) = unitUniformMeasure A := by
  have hadd := measure_inter_add_sdiff (μ := unitUniformMeasure) A hB
  rwa [measure_mono_null (show A \ B ⊆ Bᶜ from fun _ hx ↦ hx.2) hnull, add_zero] at hadd

private lemma list_take_finRange_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M)
    {k : ℕ} (hk : k ≤ n) :
    (((List.finRange n).take k).map f).sum =
      ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < k, f i := by
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [finRange_take_succ hk, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ihk (Nat.le_of_succ_le hk)]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma list_map_finRange_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h := list_take_finRange_sum f le_rfl
  rw [List.take_of_length_le (by simp)] at h
  exact h.trans (by congr 1; ext i; simp)

private lemma countP_range_eq_ite {n s : ℕ} {f : ℕ → ℕ}
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j) :
    (List.range n).countP (fun j ↦ f j == s) = if ∃ j < n, f j = s then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append,
      ih fun i hi j hj ↦ hinj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)]
    simp only [List.countP_cons, List.countP_nil, zero_add]
    by_cases hfn : f n = s
    · have hno : ¬∃ j < n, f j = s := fun ⟨j, hj, hfj⟩ ↦
        (Nat.ne_of_lt hj) (hinj j (Nat.lt_succ_of_lt hj) n (Nat.lt_succ_self n)
          (hfj.trans hfn.symm))
      have hex : ∃ j < n + 1, f j = s := ⟨n, Nat.lt_succ_self n, hfn⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hno,
        ite_eq_left_iff.mpr fun h ↦ absurd hex h,
        ite_eq_left_iff.mpr fun h ↦ absurd (beq_iff_eq.mpr hfn) h]
    · have hiff : (∃ j < n + 1, f j = s) ↔ ∃ j < n, f j = s :=
        ⟨fun ⟨j, hj, hfj⟩ ↦ ⟨j, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hlt
          · exact absurd hfj hfn, hfj⟩, fun ⟨j, hj, hfj⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hfj⟩⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (beq_iff_eq.mp h) hfn, add_zero]
      simp only [hiff]

private def stepStart (e : ℕ × Bool) : ℕ := if e.2 then e.1 else e.1 + 1

private def stepEnd (e : ℕ × Bool) : ℕ := if e.2 then e.1 + 1 else e.1

private def IsChainedWalk (u v : ℕ) : List (ℕ × Bool) → Prop
  | [] => u = v
  | e :: rest => stepStart e = u ∧ IsChainedWalk (stepEnd e) v rest

private lemma IsChainedWalk.append {u v w : ℕ} {l₁ l₂ : List (ℕ × Bool)}
    (h₁ : IsChainedWalk u v l₁) (h₂ : IsChainedWalk v w l₂) :
    IsChainedWalk u w (l₁ ++ l₂) := by
  induction l₁ generalizing u with
  | nil => exact h₁ ▸ h₂
  | cons e rest ih => exact ⟨h₁.1, ih h₁.2⟩

private lemma IsChainedWalk.adj {u v : ℕ} {l : List (ℕ × Bool)} (h : IsChainedWalk u v l)
    {k : ℕ} (hk : k + 1 < l.length) :
    stepEnd (l[k]'(by omega)) = stepStart (l[k + 1]'hk) := by
  induction l generalizing u k with
  | nil => simp at hk
  | cons e rest ih =>
    cases k with
    | zero => cases rest with
      | nil => simp at hk
      | cons _ _ => exact h.2.1.symm
    | succ k' => exact ih h.2 (Nat.lt_of_succ_lt_succ hk)

private lemma IsChainedWalk.last_end {u v : ℕ} {l : List (ℕ × Bool)} (h : IsChainedWalk u v l)
    {k : ℕ} (hk : k < l.length) (hend : k + 1 = l.length) :
    stepEnd (l[k]'hk) = v := by
  induction l generalizing u k with
  | nil => simp at hk
  | cons e rest ih =>
    cases k with
    | zero => cases rest with
      | nil => exact h.2
      | cons _ _ => simp at hend
    | succ k' => exact ih h.2 (Nat.lt_of_succ_lt_succ hk) (by simpa using hend)

private def upWalk (a b : ℕ) : List (ℕ × Bool) :=
  (List.range (b - a)).map fun j ↦ (a + j, true)

private def downWalk (b a : ℕ) : List (ℕ × Bool) :=
  (List.range (b - a)).map fun j ↦ (b - 1 - j, false)

private lemma isChainedWalk_upWalk {a b : ℕ} (hab : a ≤ b) :
    IsChainedWalk a b (upWalk a b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d generalizing a with
  | zero => simp [upWalk, IsChainedWalk]
  | succ d ih =>
    rw [upWalk, show a + (d + 1) - a = d + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    refine ⟨by simp [stepStart], ?_⟩
    rw [show (List.range d).map ((fun j ↦ (a + j, true)) ∘ Nat.succ) =
          upWalk (a + 1) (a + 1 + d) by
        rw [upWalk, show a + 1 + d - (a + 1) = d by omega]
        exact List.map_congr_left fun j _ ↦ by
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega,
      show stepEnd (a + 0, true) = a + 1 from rfl, show a + (d + 1) = a + 1 + d by omega]
    exact ih

private lemma isChainedWalk_downWalk {a b : ℕ} (hab : a ≤ b) :
    IsChainedWalk b a (downWalk b a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => simp [downWalk, IsChainedWalk]
  | succ d ih =>
    rw [downWalk, show a + (d + 1) - a = d + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    refine ⟨by simp [stepStart]; omega, ?_⟩
    rw [show (List.range d).map ((fun j ↦ (a + (d + 1) - 1 - j, false)) ∘ Nat.succ) =
          downWalk (a + d) a by
        rw [downWalk, show a + d - a = d by omega]
        exact List.map_congr_left fun j _ ↦ by
          simp only [Function.comp_apply, Prod.mk.injEq, and_true]; omega,
      show stepEnd (a + (d + 1) - 1 - 0, false) = a + d by simp [stepEnd]]
    exact ih

private lemma countP_upWalk (a b s : ℕ) :
    (upWalk a b).countP (fun e ↦ e.1 == s) = if a ≤ s ∧ s < b then 1 else 0 := by
  rw [upWalk, List.countP_map,
    show ((fun e : ℕ × Bool ↦ e.1 == s) ∘ fun j ↦ (a + j, true)) = fun j ↦ a + j == s from rfl,
    countP_range_eq_ite (fun i _ j _ h ↦ by omega)]
  simp only [show ((∃ j < b - a, a + j = s) ↔ a ≤ s ∧ s < b) from
    ⟨fun ⟨j, hj, h⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨s - a, by omega, by omega⟩⟩]

private lemma countP_downWalk (b a s : ℕ) :
    (downWalk b a).countP (fun e ↦ e.1 == s) = if a ≤ s ∧ s < b then 1 else 0 := by
  rw [downWalk, List.countP_map,
    show ((fun e : ℕ × Bool ↦ e.1 == s) ∘ fun j ↦ (b - 1 - j, false)) =
      fun j ↦ b - 1 - j == s from rfl,
    countP_range_eq_ite (fun i hi j hj h ↦ by omega)]
  simp only [show ((∃ j < b - a, b - 1 - j = s) ↔ a ≤ s ∧ s < b) from
    ⟨fun ⟨j, hj, h⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨b - 1 - s, by omega, by omega⟩⟩]

private def threeSweep (α β p q : ℕ) : List (ℕ × Bool) :=
  downWalk p α ++ upWalk α β ++ downWalk β q

private lemma isChainedWalk_threeSweep {α β p q : ℕ}
    (hαp : α ≤ p) (hαβ : α ≤ β) (hqβ : q ≤ β) :
    IsChainedWalk p q (threeSweep α β p q) :=
  ((isChainedWalk_downWalk hαp).append (isChainedWalk_upWalk hαβ)).append
    (isChainedWalk_downWalk hqβ)

private lemma countP_threeSweep (α β p q s : ℕ) :
    (threeSweep α β p q).countP (fun e ↦ e.1 == s) =
      (if α ≤ s ∧ s < p then 1 else 0) + (if α ≤ s ∧ s < β then 1 else 0) +
        (if q ≤ s ∧ s < β then 1 else 0) := by
  simp only [threeSweep, List.countP_append, countP_downWalk, countP_upWalk]

private lemma mem_threeSweep_bounds {α β p q : ℕ} (hpβ : p ≤ β) (hαq : α ≤ q)
    {e : ℕ × Bool} (he : e ∈ threeSweep α β p q) : α ≤ e.1 ∧ e.1 < β := by
  simp only [threeSweep, List.mem_append, downWalk, upWalk, List.mem_map, List.mem_range] at he
  rcases he with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;> dsimp <;> omega

private lemma Icc_eq_iUnion_grid {K : ℕ} {x : Fin (K + 1) → ℝ} (hx0 : x 0 = 0)
    (hxl : x (Fin.last K) = 1) (hx_mono : StrictMono x) :
    Set.Icc (0 : ℝ) 1 = ⋃ k : Fin K, Set.Icc (x k.castSucc) (x k.succ) := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (Set.iUnion_subset fun k _ hx ↦
    ⟨(hx0 ▸ hx_mono.monotone (Fin.zero_le k.castSucc)).trans hx.1,
      hx.2.trans (hxl ▸ hx_mono.monotone (Fin.le_last k.succ))⟩)
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · have hK : 0 < K :=
      Nat.pos_of_ne_zero fun h ↦ by subst h; exact zero_ne_one (hx0.symm.trans hxl)
    let klast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    have hsucc : klast.succ = Fin.last K := Fin.ext (by dsimp [klast]; omega)
    exact Set.mem_iUnion.mpr ⟨klast,
      hxl ▸ hx_mono.monotone (Fin.le_last klast.castSucc), by rw [hsucc, hxl]⟩
  · classical
    let S : Finset (Fin (K + 1)) := Finset.univ.filter fun j ↦ x j ≤ u
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0.symm ▸ hu.1⟩⟩
    have hj₀_le : x (S.max' hSne) ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    obtain ⟨k, hk⟩ :=
      Fin.eq_castSucc_of_ne_last (x := S.max' hSne) (fun h ↦ by linarith [h ▸ hj₀_le, hxl])
    refine Set.mem_iUnion.mpr ⟨k, hk ▸ hj₀_le, le_of_not_gt fun hgt ↦ ?_⟩
    have hmax := Finset.le_max' S k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    exact absurd (hk ▸ hmax : k.succ ≤ k.castSucc) (not_le.mpr Fin.castSucc_lt_succ)

private def piecewiseLinear {K : ℕ} (x v : Fin (K + 1) → ℝ) (u : ℝ) : ℝ := by
  classical
  exact if K = 0 ∨ u ≤ x 0 then v 0
    else if x (Fin.last K) ≤ u then v (Fin.last K)
    else if hS : (Finset.univ.filter fun k : Fin K ↦ x k.castSucc ≤ u).Nonempty then
      let k := (Finset.univ.filter fun k : Fin K ↦ x k.castSucc ≤ u).max' hS
      v k.castSucc + ((v k.succ - v k.castSucc) / (x k.succ - x k.castSucc)) * (u - x k.castSucc)
    else v 0

private lemma piecewiseLinear_eq_on_Icc {K : ℕ} {x v : Fin (K + 1) → ℝ} (hx_mono : StrictMono x)
    (k : Fin K) {u : ℝ} (hu : u ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    piecewiseLinear x v u =
      v k.castSucc +
        ((v k.succ - v k.castSucc) / (x k.succ - x k.castSucc)) * (u - x k.castSucc) := by
  classical
  have hK : K ≠ 0 := fun h ↦ by subst h; exact k.elim0
  have hden : x k.succ - x k.castSucc ≠ 0 := (sub_pos.mpr (hx_mono Fin.castSucc_lt_succ)).ne'
  dsimp only [piecewiseLinear]
  split_ifs with h1 hu1 hS
  · have hu0 : u ≤ x 0 := h1.resolve_left hK
    have hx0_le : x 0 ≤ x k.castSucc := hx_mono.monotone (Fin.zero_le _)
    have hux : u = x k.castSucc := le_antisymm (hu0.trans hx0_le) hu.1
    have hk0 : k.castSucc = 0 := hx_mono.injective (le_antisymm (hu.1.trans hu0) hx0_le)
    rw [hux, hk0, sub_self, mul_zero, add_zero]
  · have hx_le1 : x k.succ ≤ x (Fin.last K) := hx_mono.monotone (Fin.le_last _)
    have hux : u = x k.succ := le_antisymm hu.2 (hx_le1.trans hu1)
    have hkl : k.succ = Fin.last K := hx_mono.injective (le_antisymm hx_le1 (hu1.trans hu.2))
    rw [hux, div_mul_cancel₀ _ hden, add_sub_cancel, hkl]
  · let S : Finset (Fin K) := Finset.univ.filter fun j ↦ x j.castSucc ≤ u
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩
    let j := S.max' hS
    have hj_ge : k ≤ j := Finset.le_max' S k hkS
    have hj_le : x j.castSucc ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    rcases eq_or_lt_of_le hj_ge with rfl | hkj
    · rfl
    · have hsucc_le : x k.succ ≤ x j.castSucc :=
        hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hkj)
      have hux : u = x k.succ := le_antisymm hu.2 (hsucc_le.trans hj_le)
      have hks : k.succ = j.castSucc :=
        hx_mono.injective (le_antisymm hsucc_le (hj_le.trans hu.2))
      change v j.castSucc + ((v j.succ - v j.castSucc) / (x j.succ - x j.castSucc)) *
        (u - x j.castSucc) = _
      rw [hux, ← hks, sub_self, mul_zero, add_zero, div_mul_cancel₀ _ hden, add_sub_cancel]
  · exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩⟩ hS

private lemma piecewiseLinear_apply_left {K : ℕ} {x v : Fin (K + 1) → ℝ} (hx_mono : StrictMono x)
    (k : Fin K) : piecewiseLinear x v (x k.castSucc) = v k.castSucc := by
  rw [piecewiseLinear_eq_on_Icc hx_mono k ⟨le_rfl, (hx_mono Fin.castSucc_lt_succ).le⟩]; simp

private lemma piecewiseLinear_apply_right {K : ℕ} {x v : Fin (K + 1) → ℝ} (hx_mono : StrictMono x)
    (k : Fin K) : piecewiseLinear x v (x k.succ) = v k.succ := by
  rw [piecewiseLinear_eq_on_Icc hx_mono k ⟨(hx_mono Fin.castSucc_lt_succ).le, le_rfl⟩,
    div_mul_cancel₀ _ (sub_pos.mpr (hx_mono Fin.castSucc_lt_succ)).ne', add_sub_cancel]

private lemma continuousOn_piecewiseLinear {K : ℕ} {x v : Fin (K + 1) → ℝ} (hx0 : x 0 = 0)
    (hxl : x (Fin.last K) = 1) (hx_mono : StrictMono x) :
    ContinuousOn (piecewiseLinear x v) (Set.Icc 0 1) := by
  have hcov := Icc_eq_iUnion_grid hx0 hxl hx_mono
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro C hC
  have hpre : (Set.Icc (0 : ℝ) 1).domRestrict (piecewiseLinear x v) ⁻¹' C =
      ⋃ k : Fin K,
        ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ∈ Set.Icc (x k.castSucc) (x k.succ)} ∩
          (fun u : Set.Icc (0 : ℝ) 1 ↦
            v k.castSucc + ((v k.succ - v k.castSucc) / (x k.succ - x k.castSucc)) *
              ((u : ℝ) - x k.castSucc)) ⁻¹' C) := by
    ext u; simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun huC ↦ ?_, fun ⟨k, huk, huC⟩ ↦ by rwa [piecewiseLinear_eq_on_Icc hx_mono k huk]⟩
    obtain ⟨k, huk⟩ := Set.mem_iUnion.mp (by rw [← hcov]; exact u.2)
    exact ⟨k, huk, by rwa [← piecewiseLinear_eq_on_Icc hx_mono k huk]⟩
  rw [hpre]
  exact isClosed_iUnion_of_finite fun k ↦
    (isClosed_Icc.preimage continuous_subtype_val).inter (hC.preimage
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const))))

private lemma measurable_piecewiseLinear {K : ℕ} {x v : Fin (K + 1) → ℝ} (hx0 : x 0 = 0)
    (hxl : x (Fin.last K) = 1) (hx_mono : StrictMono x) :
    Measurable (piecewiseLinear x v) := by
  have hK : K ≠ 0 := fun h ↦ by subst h; exact zero_ne_one (hx0.symm.trans hxl)
  have hle0 (u : ℝ) (hu : u ≤ 0) : piecewiseLinear x v u = v 0 := by
    simp [piecewiseLinear, hK, hx0, hu]
  have hge1 (u : ℝ) (hu : 1 ≤ u) : piecewiseLinear x v u = v (Fin.last K) := by
    have hgt : ¬u ≤ 0 := by linarith
    simp [piecewiseLinear, hK, hx0, hxl, hu, hgt]
  have hcont : Continuous (Set.IccExtend zero_le_one (fun u : I ↦ piecewiseLinear x v u)) :=
    (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_piecewiseLinear hx0 hxl hx_mono)).Icc_extend'
  have heq : piecewiseLinear x v =
      Set.IccExtend zero_le_one (fun u : I ↦ piecewiseLinear x v u) := by
    ext u; by_cases hu0 : u ≤ 0
    · rw [Set.IccExtend_of_le_left zero_le_one _ hu0, hle0 u hu0, hle0 0 le_rfl]
    · by_cases hu1 : 1 ≤ u
      · rw [Set.IccExtend_of_right_le zero_le_one _ hu1, hge1 u hu1, hge1 1 le_rfl]
      · exact (Set.IccExtend_of_mem zero_le_one (fun z : I ↦ piecewiseLinear x v z)
          ⟨(not_le.mp hu0).le, (not_le.mp hu1).le⟩).symm
  exact heq ▸ hcont.measurable

private lemma piecewiseLinear_measure_Ioo_inter_preimage {K : ℕ} {x v : Fin (K + 1) → ℝ}
    (hx0 : x 0 = 0) (hxl : x (Fin.last K) = 1) (hx_mono : StrictMono x) (k : Fin K)
    {y₀ y₁ : ℝ} (hy : y₀ < y₁)
    (hEnd : (v k.castSucc = y₀ ∧ v k.succ = y₁) ∨ (v k.castSucc = y₁ ∧ v k.succ = y₀))
    {B : Set ℝ} (hB : MeasurableSet B) :
    unitUniformMeasure (Set.Ioo (x k.castSucc) (x k.succ) ∩ piecewiseLinear x v ⁻¹' B) =
      ENNReal.ofReal ((x k.succ - x k.castSucc) / (y₁ - y₀)) * volume (Set.Ioo y₀ y₁ ∩ B) := by
  have hlen_x : 0 < x k.succ - x k.castSucc := sub_pos.mpr (hx_mono Fin.castSucc_lt_succ)
  have hlen_y : 0 < y₁ - y₀ := sub_pos.mpr hy
  let sl := (v k.succ - v k.castSucc) / (x k.succ - x k.castSucc)
  have habs_sl : |sl| = (y₁ - y₀) / (x k.succ - x k.castSucc) := by
    rcases hEnd with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [sl, h0, h1, abs_div, abs_of_pos hlen_x, abs_of_pos hlen_y]
    · simp only [sl, h0, h1, abs_div, abs_of_pos hlen_x, abs_sub_comm y₀ y₁, abs_of_pos hlen_y]
  have hpos_sl : 0 < |sl| := habs_sl ▸ div_pos hlen_y hlen_x
  have hsl_ne : sl ≠ 0 := abs_pos.mp hpos_sl
  have hUk_img : piecewiseLinear x v '' Set.Ioo (x k.castSucc) (x k.succ) = Set.Ioo y₀ y₁ := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [piecewiseLinear_eq_on_Icc hx_mono k (Set.Ioo_subset_Icc_self hu)]
      have h1 : 0 < (u - x k.castSucc) / (x k.succ - x k.castSucc) :=
        div_pos (sub_pos.mpr hu.1) hlen_x
      have h2 : (u - x k.castSucc) / (x k.succ - x k.castSucc) < 1 :=
        (div_lt_one hlen_x).mpr (sub_lt_sub_right hu.2 _)
      rcases hEnd with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · rw [h0, h1', show y₀ + (y₁ - y₀) / (x k.succ - x k.castSucc) * (u - x k.castSucc) =
          y₀ + (y₁ - y₀) * ((u - x k.castSucc) / (x k.succ - x k.castSucc)) by ring]
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [h0, h1', show y₁ + (y₀ - y₁) / (x k.succ - x k.castSucc) * (u - x k.castSucc) =
          y₁ - (y₁ - y₀) * ((u - x k.castSucc) / (x k.succ - x k.castSucc)) by ring]
        exact ⟨by nlinarith, by nlinarith⟩
    · intro hz
      have hu_mem : x k.castSucc + (z - v k.castSucc) / sl ∈
          Set.Ioo (x k.castSucc) (x k.succ) := by
        rcases hEnd with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
        · have h1 : 0 < (z - y₀) / (y₁ - y₀) := div_pos (sub_pos.mpr hz.1) hlen_y
          have h2 : (z - y₀) / (y₁ - y₀) < 1 := (div_lt_one hlen_y).mpr (sub_lt_sub_right hz.2 _)
          have hq : (z - v k.castSucc) / sl =
              (x k.succ - x k.castSucc) * ((z - y₀) / (y₁ - y₀)) := by
            simp only [sl, h0, h1']; field_simp [hlen_x.ne', hlen_y.ne']
          rw [hq]; exact ⟨by nlinarith, by nlinarith⟩
        · have h1 : 0 < (y₁ - z) / (y₁ - y₀) := div_pos (sub_pos.mpr hz.2) hlen_y
          have h2 : (y₁ - z) / (y₁ - y₀) < 1 := (div_lt_one hlen_y).mpr (sub_lt_sub_left hz.1 _)
          have hny : y₀ - y₁ ≠ 0 := by linarith
          have hq : (z - v k.castSucc) / sl =
              (x k.succ - x k.castSucc) * ((y₁ - z) / (y₁ - y₀)) := by
            simp only [sl, h0, h1']; field_simp [hlen_x.ne', hlen_y.ne', hny]; ring
          rw [hq]; exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨_, hu_mem, ?_⟩
      rw [piecewiseLinear_eq_on_Icc hx_mono k (Set.Ioo_subset_Icc_self hu_mem),
        add_sub_cancel_left, mul_div_cancel₀ _ hsl_ne, add_sub_cancel]
  have hg_img : piecewiseLinear x v ''
      (Set.Ioo (x k.castSucc) (x k.succ) ∩ piecewiseLinear x v ⁻¹' B) = Set.Ioo y₀ y₁ ∩ B := by
    ext z; constructor
    · rintro ⟨u, ⟨huU, huB⟩, rfl⟩; exact ⟨hUk_img ▸ ⟨u, huU, rfl⟩, huB⟩
    · rintro ⟨hzJ, hzB⟩
      obtain ⟨u, huU, hgu⟩ := hUk_img.symm ▸ hzJ
      exact ⟨u, ⟨huU, show piecewiseLinear x v u ∈ B from hgu.symm ▸ hzB⟩, hgu⟩
  have hinj : Set.InjOn (piecewiseLinear x v)
      (Set.Ioo (x k.castSucc) (x k.succ) ∩ piecewiseLinear x v ⁻¹' B) := fun u₁ h₁ u₂ h₂ h12 ↦ by
    rw [piecewiseLinear_eq_on_Icc hx_mono k (Set.Ioo_subset_Icc_self h₁.1),
      piecewiseLinear_eq_on_Icc hx_mono k (Set.Ioo_subset_Icc_self h₂.1)] at h12
    linarith [mul_left_cancel₀ hsl_ne (add_left_cancel h12)]
  have hderiv (u : ℝ) (hu : u ∈ Set.Ioo (x k.castSucc) (x k.succ)) :
      HasDerivWithinAt (piecewiseLinear x v) sl
        (Set.Ioo (x k.castSucc) (x k.succ) ∩ piecewiseLinear x v ⁻¹' B) u := by
    have hev : piecewiseLinear x v =ᶠ[𝓝 u] fun z ↦ v k.castSucc + sl * (z - x k.castSucc) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun z hz ↦
        piecewiseLinear_eq_on_Icc hx_mono k (Set.Ioo_subset_Icc_self hz)
    have hhd : HasDerivAt (fun z ↦ v k.castSucc + sl * (z - x k.castSucc)) sl u := by
      simpa using (((hasDerivAt_id u).sub_const (x k.castSucc)).const_mul sl).const_add
        (v k.castSucc)
    exact (hhd.congr_of_eventuallyEq hev).hasDerivWithinAt
  have hmeas_set :
      MeasurableSet (Set.Ioo (x k.castSucc) (x k.succ) ∩ piecewiseLinear x v ⁻¹' B) :=
    measurableSet_Ioo.inter ((measurable_piecewiseLinear hx0 hxl hx_mono) hB)
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    hmeas_set (fun u hu ↦ hderiv u hu.1) hinj (fun _ ↦ (1 : ℝ≥0∞))
  rw [hg_img, lintegral_const, one_mul, Measure.restrict_apply .univ, Set.univ_inter,
    setLIntegral_congr_fun hmeas_set (fun _ _ ↦ mul_one _),
    lintegral_const, Measure.restrict_apply .univ, Set.univ_inter] at hjac
  have hsub01 : Set.Ioo (x k.castSucc) (x k.succ) ∩ piecewiseLinear x v ⁻¹' B ⊆ Set.Icc 0 1 :=
    fun u hu ↦ ⟨(hx0 ▸ hx_mono.monotone (Fin.zero_le k.castSucc)).trans hu.1.1.le,
      hu.1.2.le.trans (hxl ▸ hx_mono.monotone (Fin.le_last k.succ))⟩
  rw [unitUniformMeasure_apply_of_subset hsub01]
  have hinv : ENNReal.ofReal |sl|⁻¹ * ENNReal.ofReal |sl| = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_sl.le), inv_mul_cancel₀ hpos_sl.ne',
      ENNReal.ofReal_one]
  have hmul := congrArg (ENNReal.ofReal |sl|⁻¹ * ·) hjac
  rw [← mul_assoc, hinv, one_mul] at hmul; rw [← hmul, habs_sl, inv_div]

/-! ### 4. Density of Continuous Piecewise Affine Maps in $C(\lambda)$ -/

private theorem exists_threeSweep_cpa_of_matrix {m L : ℕ} (hm_pos : 0 < m)
    {t : Fin (m + 1) → ℝ} (ht0 : t 0 = 0) (htl : t (Fin.last m) = 1)
    {y : Fin (L + 1) → ℝ} (hy0 : y 0 = 0) (hyl : y (Fin.last L) = 1) (hy_mono : StrictMono y)
    {α β p q : Fin m → Fin (L + 1)} (hα_lt_β : ∀ r, α r < β r) (hα_le_p : ∀ r, α r ≤ p r)
    (hp_le_β : ∀ r, p r ≤ β r) (hα_le_q : ∀ r, α r ≤ q r) (hq_le_β : ∀ r, q r ≤ β r)
    (hq_eq_p : ∀ (r : Fin m) (hr : r.1 + 1 < m), q r = p ⟨r.1 + 1, hr⟩)
    {a : Fin m → Fin L → ℝ}
    (ha_row : ∀ r : Fin m, ∑ s : Fin L, a r s = t r.succ - t r.castSucc)
    (ha_col : ∀ s : Fin L, ∑ r : Fin m, a r s = y s.succ - y s.castSucc)
    (ha_pos : ∀ {r : Fin m} {s : Fin L}, (α r).1 ≤ s.1 → s.1 < (β r).1 → 0 < a r s)
    (ha_zero : ∀ {r : Fin m} {s : Fin L}, ¬((α r).1 ≤ s.1 ∧ s.1 < (β r).1) → a r s = 0) :
    ∃ g : ContinuousMeasurePreserving, g.IsContinuousPiecewiseAffine ∧
      ∀ u : I, ∃ r : Fin m, (u : ℝ) ∈ Set.Icc (t r.castSucc) (t r.succ) ∧
        (g u : ℝ) ∈ Set.Icc (y (α r)) (y (β r)) := by
  classical
  let Jo : Fin L → Set ℝ := fun s ↦ Set.Ioo (y s.castSucc) (y s.succ)
  have hJo_pw : IsPiecewiseC1OnIcc _root_.id y :=
    isPiecewiseC1OnIcc_iff.mpr ⟨hy0, hyl, hy_mono, mapsTo_id _, fun _ ↦ contDiff_id.contDiffOn⟩
  let walkR : Fin m → List (ℕ × Bool) := fun r ↦ threeSweep (α r).1 (β r).1 (p r).1 (q r).1
  let cnt : Fin m → ℕ → ℕ := fun r s ↦ (walkR r).countP fun e ↦ e.1 == s
  have hcnt_pos {r : Fin m} {s : ℕ} (hs1 : (α r).1 ≤ s) (hs2 : s < (β r).1) : 0 < cnt r s := by
    dsimp only [cnt, walkR]; rw [countP_threeSweep]; split_ifs <;> omega
  let W : List (Fin m × ℕ × Bool) :=
    (List.finRange m).flatMap fun r ↦ (walkR r).map fun e ↦ (r, e)
  have hW_bounds {e : Fin m × ℕ × Bool} (he : e ∈ W) : (α e.1).1 ≤ e.2.1 ∧ e.2.1 < (β e.1).1 := by
    simp only [W, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
    obtain ⟨r, e', he', rfl⟩ := he; exact mem_threeSweep_bounds (hp_le_β r) (hα_le_q r) he'
  have hW_s_lt {e : Fin m × ℕ × Bool} (he : e ∈ W) : e.2.1 < L :=
    (hW_bounds he).2.trans_le (Nat.le_of_lt_succ (β e.1).2)
  let K : ℕ := W.length
  have hW_chain : IsChainedWalk (p ⟨0, hm_pos⟩).1 (q ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩).1
      (W.map Prod.snd) := by
    have haux : ∀ k (hk : k < m), IsChainedWalk (p ⟨0, hm_pos⟩).1 (q ⟨k, hk⟩).1
        (((List.finRange m).take (k + 1)).flatMap walkR) := by
      intro k hk; induction k with
      | zero =>
        rw [finRange_take_succ hm_pos, List.take_zero, List.nil_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact isChainedWalk_threeSweep (hα_le_p _) (hα_lt_β _).le (hq_le_β _)
      | succ k ih =>
        rw [finRange_take_succ hk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        refine (ih (Nat.lt_of_succ_lt hk)).append ?_
        rw [hq_eq_p ⟨k, Nat.lt_of_succ_lt hk⟩ hk]
        exact isChainedWalk_threeSweep (hα_le_p _) (hα_lt_β _).le (hq_le_β _)
    have hmap_eq : W.map Prod.snd = (List.finRange m).flatMap walkR := by
      simp [W, List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap_eq, ← List.take_of_length_le
      (show (List.finRange m).length ≤ m - 1 + 1 by simp; omega)]
    exact haux (m - 1) (Nat.sub_lt hm_pos zero_lt_one)
  let segW : Fin m × ℕ × Bool → ℝ := fun e ↦
    if hs : e.2.1 < L then a e.1 ⟨e.2.1, hs⟩ / (cnt e.1 e.2.1 : ℝ) else 0
  have hsegW_pos {e : Fin m × ℕ × Bool} (he : e ∈ W) : 0 < segW e := by
    have hlt := hW_s_lt he; have hb := hW_bounds he
    dsimp only [segW]; split_ifs
    exact div_pos (ha_pos hb.1 hb.2) (Nat.cast_pos.mpr (hcnt_pos hb.1 hb.2))
  have hwalkR_sum (r : Fin m) :
      ((walkR r).map fun e ↦ segW (r, e)).sum = t r.succ - t r.castSucc := by
    have hgen (l : List (ℕ × Bool)) (hl : ∀ e ∈ l, e.1 < L) :
        (l.map fun e ↦ segW (r, e)).sum =
          ∑ s : Fin L, ((l.countP fun e ↦ e.1 == s.1) : ℝ) * (a r s / (cnt r s.1 : ℝ)) := by
      induction l with
      | nil => simp
      | cons e rest ih =>
        have heL : e.1 < L := hl e List.mem_cons_self
        rw [List.map_cons, List.sum_cons, ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he'),
          show segW (r, e) = a r ⟨e.1, heL⟩ / (cnt r e.1 : ℝ) by
            dsimp only [segW]; split_ifs; rfl,
          show a r ⟨e.1, heL⟩ / (cnt r e.1 : ℝ) =
            ∑ s : Fin L, (if e.1 == s.1 then (1 : ℝ) else 0) * (a r s / (cnt r s.1 : ℝ)) by
              rw [Finset.sum_eq_single ⟨e.1, heL⟩]
              · simp
              · intro s _ hne; simp [beq_false_of_ne fun h ↦ hne (Fin.ext h.symm)]
              · intro h; exact absurd (Finset.mem_univ _) h,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [List.countP_cons]
        by_cases h : (e.1 == s.1) = true
        · simp [h]; ring
        · simp [h]
    rw [hgen (walkR r) fun e he ↦
        (mem_threeSweep_bounds (hp_le_β r) (hα_le_q r) he).2.trans_le (Nat.le_of_lt_succ (β r).2),
      ← ha_row r]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : (α r).1 ≤ s.1 ∧ s.1 < (β r).1
    · exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (hcnt_pos hs.1 hs.2)).ne'
    · rw [ha_zero hs, zero_div, mul_zero]
  have hW_total_sum : (W.map segW).sum = 1 := by
    have hflat : (W.map segW).sum =
        ((List.finRange m).map fun r ↦ ((walkR r).map fun e ↦ segW (r, e)).sum).sum := by
      dsimp only [W]; rw [List.map_flatMap, list_sum_flatMap]
      congr 1; exact List.map_congr_left fun r _ ↦ by rw [List.map_map]; rfl
    rw [hflat, List.map_congr_left fun r _ ↦ hwalkR_sum r, list_map_finRange_sum,
      fin_sum_sub t, htl, ht0, sub_zero]
  let x : Fin (K + 1) → ℝ := fun j ↦ ((W.take j.1).map segW).sum
  have hx0 : x 0 = 0 := by simp [x]
  have hxl : x (Fin.last K) = 1 := by
    dsimp only [x]; rw [Fin.val_last, List.take_length]; exact hW_total_sum
  have hx_step (k : Fin K) : x k.succ - x k.castSucc = segW (W[k.1]'k.2) := by
    dsimp only [x]
    rw [Fin.val_succ, Fin.val_castSucc, List.take_succ_eq_append_getElem k.2, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, add_sub_cancel_left]
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    linarith [hx_step k, hsegW_pos (List.getElem_mem k.2)]
  let idxOf (k : Fin K) : Fin L := ⟨(W[k.1]'k.2).2.1, hW_s_lt (List.getElem_mem k.2)⟩
  let v : Fin (K + 1) → ℝ := fun j ↦
    if hj : j.1 < K then y ⟨stepStart (W[j.1]'hj).2, by
      have hb := hW_bounds (List.getElem_mem hj); dsimp only [stepStart]; split_ifs <;> omega⟩
    else y (q ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩)
  have hv_left (k : Fin K) :
      v k.castSucc = if (W[k.1]'k.2).2.2 then y (idxOf k).castSucc else y (idxOf k).succ := by
    have hk : k.castSucc.1 < K := k.2
    simp only [v, hk, ↓reduceDIte]
    cases hd : (W[k.1]'k.2).2.2 <;> simp [stepStart, idxOf, hd]
  have hv_right (k : Fin K) :
      v k.succ = if (W[k.1]'k.2).2.2 then y (idxOf k).succ else y (idxOf k).castSucc := by
    by_cases hk1 : k.1 + 1 < K
    · simp only [v, Fin.val_succ, hk1, ↓reduceDIte]
      have hadj := hW_chain.adj (k := k.1) (by simp [K, hk1])
      simp only [List.getElem_map] at hadj
      cases hd : (W[k.1]'k.2).2.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact congrArg y (Fin.ext (by dsimp [idxOf]; rw [← hadj]; simp [stepEnd, hd]))
    · simp only [v, Fin.val_succ, hk1, ↓reduceDIte]
      have hlast_eq := hW_chain.last_end (k := k.1) (by simp [K, k.2]) (by simp [K]; omega)
      simp only [List.getElem_map] at hlast_eq
      cases hd : (W[k.1]'k.2).2.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact congrArg y (Fin.ext (by dsimp [idxOf]; rw [← hlast_eq]; simp [stepEnd, hd]))
  have hv_mem01 (j : Fin (K + 1)) : v j ∈ Set.Icc 0 1 := by
    dsimp only [v]; split_ifs <;>
      exact ⟨hy0 ▸ hy_mono.monotone (Fin.zero_le _), hyl ▸ hy_mono.monotone (Fin.le_last _)⟩
  let g_real : ℝ → ℝ := piecewiseLinear x v
  have hg_aff (k : Fin K) : IsAffineOnIcc g_real (x k.castSucc) (x k.succ) := by
    refine ⟨(v k.succ - v k.castSucc) / (x k.succ - x k.castSucc),
      div_ne_zero (sub_ne_zero.mpr ?_) (sub_pos.mpr (hx_mono Fin.castSucc_lt_succ)).ne',
      fun u hu ↦ by dsimp only [g_real]; rw [piecewiseLinear_eq_on_Icc hx_mono k hu,
        piecewiseLinear_apply_left hx_mono k]⟩
    rw [hv_left k, hv_right k]
    cases (W[k.1]'k.2).2.2
    · exact (hy_mono Fin.castSucc_lt_succ).ne
    · exact (hy_mono Fin.castSucc_lt_succ).ne'
  have hg_cont : ContinuousOn g_real (Set.Icc 0 1) := continuousOn_piecewiseLinear hx0 hxl hx_mono
  have hcov_x : Set.Icc (0 : ℝ) 1 = ⋃ k : Fin K, Set.Icc (x k.castSucc) (x k.succ) :=
    Icc_eq_iUnion_grid hx0 hxl hx_mono
  have hg_maps : MapsTo g_real (Set.Icc 0 1) (Set.Icc 0 1) := fun u hu ↦ by
    obtain ⟨k, huk⟩ := Set.mem_iUnion.mp (by rw [← hcov_x]; exact hu)
    have hmem := (hg_aff k).mem_uIcc (hx_mono Fin.castSucc_lt_succ).le huk
    rw [show g_real (x k.castSucc) = v k.castSucc from piecewiseLinear_apply_left hx_mono k,
      show g_real (x k.succ) = v k.succ from piecewiseLinear_apply_right hx_mono k] at hmem
    exact Set.uIcc_subset_Icc (hv_mem01 k.castSucc) (hv_mem01 k.succ) hmem
  have hg_cpa : IsContinuousPiecewiseAffineOnIcc g_real x :=
    ⟨hx0, hxl, hx_mono, hg_cont, hg_maps, hg_aff⟩
  have hg_meas : Measurable g_real := measurable_piecewiseLinear hx0 hxl hx_mono
  have hg_mp : MeasurePreserving g_real unitUniformMeasure unitUniformMeasure := by
    refine ⟨hg_meas, Measure.ext fun B hB ↦ ?_⟩
    rw [Measure.map_apply hg_meas hB]
    let Uk : Fin K → Set ℝ := fun k ↦ Set.Ioo (x k.castSucc) (x k.succ)
    have hpw_c1 := hg_cpa.isPiecewiseC1OnIcc
    have hpre_split : unitUniformMeasure (g_real ⁻¹' B) =
        ∑ k : Fin K, unitUniformMeasure (Uk k ∩ g_real ⁻¹' B) := by
      rw [← measure_inter_eq_of_compl_null (A := g_real ⁻¹' B)
        (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo) hpw_c1.measure_compl_iUnion_Ioo,
        show g_real ⁻¹' B ∩ (⋃ k : Fin K, Uk k) =
          ⋃ k ∈ (Finset.univ : Finset (Fin K)), Uk k ∩ g_real ⁻¹' B by
            ext z; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_univ, exists_const]
            exact ⟨fun ⟨h1, k, h2⟩ ↦ ⟨k, h2, h1⟩, fun ⟨k, h2, h1⟩ ↦ ⟨h1, k, h2⟩⟩,
        measure_biUnion_finset (fun _ _ _ _ hne ↦
          (hpw_c1.pairwise_disjoint_Ioo hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun _ _ ↦ measurableSet_Ioo.inter (hg_meas hB))]
    have hk_vol (k : Fin K) : unitUniformMeasure (Uk k ∩ g_real ⁻¹' B) =
        ENNReal.ofReal (segW (W[k.1]'k.2) / (y (idxOf k).succ - y (idxOf k).castSucc)) *
          volume (Jo (idxOf k) ∩ B) := by
      rw [← hx_step k]
      refine piecewiseLinear_measure_Ioo_inter_preimage hx0 hxl hx_mono k
        (hy_mono Fin.castSucc_lt_succ) ?_ hB
      rw [hv_left k, hv_right k]; cases (W[k.1]'k.2).2.2 <;> simp
    have hfiber_one (s : Fin L) :
        ∑ k ∈ Finset.univ.filter fun k : Fin K ↦ idxOf k = s,
          ENNReal.ofReal (segW (W[k.1]'k.2) / (y s.succ - y s.castSucc)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        div_nonneg (hsegW_pos (List.getElem_mem k.2)).le
          (sub_pos.mpr (hy_mono Fin.castSucc_lt_succ)).le, ← Finset.sum_div]
      have hsum_s : ∑ k ∈ Finset.univ.filter fun k : Fin K ↦ idxOf k = s, segW (W[k.1]'k.2) =
          y s.succ - y s.castSucc := by
        have haux (l : List (Fin m × ℕ × Bool)) :
            (∑ k : Fin l.length, if (l[k.1]'k.2).2.1 == s.1 then segW (l[k.1]'k.2) else 0) =
              ((l.filter fun e ↦ e.2.1 == s.1).map segW).sum := by
          induction l with
          | nil => simp
          | cons e rest ih =>
            change (∑ k : Fin (rest.length + 1), _) = _
            rw [Fin.sum_univ_succ, List.filter_cons]
            by_cases h : (e.2.1 == s.1) = true
            · simp only [h, ↓reduceIte, List.map_cons, List.sum_cons, Fin.val_zero, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ, ih]
            · simp only [h, ↓reduceIte, Bool.false_eq_true, zero_add, Fin.val_zero, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ, ih]
        have hlist_sum :
            ∑ k ∈ Finset.univ.filter fun k : Fin K ↦ idxOf k = s, segW (W[k.1]'k.2) =
              ((W.filter fun e ↦ e.2.1 == s.1).map segW).sum := by
          rw [← haux W, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hiff : idxOf k = s ↔ ((W[k.1]'k.2).2.1 == s.1) = true := by
            simp [idxOf, Fin.ext_iff]
          by_cases h : idxOf k = s
          · simp only [h, hiff.mp h, ↓reduceIte]
          · simp only [h, Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mpr ht), ↓reduceIte,
              Bool.false_eq_true]
        rw [hlist_sum, show ((W.filter fun e ↦ e.2.1 == s.1).map segW).sum =
            ∑ r : Fin m, (((walkR r).filter fun e ↦ e.1 == s.1).map fun e ↦ segW (r, e)).sum by
              rw [← list_map_finRange_sum]; dsimp only [W]
              rw [List.filter_flatMap, List.map_flatMap, list_sum_flatMap]
              congr 1; exact List.map_congr_left fun r _ ↦ by
                rw [List.filter_map, List.map_map]; rfl,
          ← ha_col s]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hconst : ∀ e ∈ (walkR r).filter fun e ↦ e.1 == s.1,
            segW (r, e) = a r s / (cnt r s.1 : ℝ) := fun e he ↦ by
          have heq : e.1 = s.1 := beq_iff_eq.mp (List.mem_filter.mp he).2
          dsimp only [segW]; split_ifs with hlt
          · have hfin : (⟨e.1, hlt⟩ : Fin L) = s := Fin.ext heq; rw [hfin, heq]
          · exact absurd (heq ▸ s.2) hlt
        rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, nsmul_eq_mul,
          ← List.countP_eq_length_filter]
        by_cases hs : (α r).1 ≤ s.1 ∧ s.1 < (β r).1
        · exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (hcnt_pos hs.1 hs.2)).ne'
        · rw [ha_zero hs, zero_div, mul_zero]
      rw [hsum_s, div_self (sub_pos.mpr (hy_mono Fin.castSucc_lt_succ)).ne', ENNReal.ofReal_one]
    rw [hpre_split, Finset.sum_congr rfl fun k _ ↦ hk_vol k,
      ← Finset.sum_fiberwise_of_maps_to (g := idxOf) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _),
      Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
          ← Finset.sum_mul, hfiber_one s, one_mul],
      ← measure_biUnion_finset (fun _ _ _ _ hne ↦
        (hJo_pw.pairwise_disjoint_Ioo hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun _ _ ↦ measurableSet_Ioo.inter hB),
      show (⋃ s ∈ (Finset.univ : Finset (Fin L)), Jo s ∩ B) = B ∩ (⋃ s : Fin L, Jo s) by
        ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_inter_iff]
        exact ⟨fun ⟨s, h1, h2⟩ ↦ ⟨h2, s, h1⟩, fun ⟨h2, s, h1⟩ ↦ ⟨s, h1, h2⟩⟩,
      ← unitUniformMeasure_apply_of_subset
        (Set.inter_subset_right.trans (Set.iUnion_subset fun s ↦ hJo_pw.Ioo_subset_Icc s)),
      measure_inter_eq_of_compl_null (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
        hJo_pw.measure_compl_iUnion_Ioo]
  let g : ContinuousMeasurePreserving :=
    ContinuousMeasurePreserving.ofReal g_real hg_cont hg_maps hg_mp
  refine ⟨g, ?_, fun u ↦ ?_⟩
  · refine ⟨K, x, hx0, hxl, hx_mono, g.continuous_extend.continuousOn,
      g.mapsTo_extend, fun k ↦ ?_⟩
    obtain ⟨sl, hsl, haff⟩ := isAffineOnIcc_iff.mp (hg_aff k)
    refine ⟨sl, hsl, fun u hu ↦ ?_⟩
    have hsub01 : Set.Icc (x k.castSucc) (x k.succ) ⊆ Set.Icc 0 1 := fun z hz ↦
      ⟨(hx0 ▸ hx_mono.monotone (Fin.zero_le k.castSucc)).trans hz.1,
        hz.2.trans (hxl ▸ hx_mono.monotone (Fin.le_last k.succ))⟩
    rw [ContinuousMeasurePreserving.ofReal_extend_of_mem _ _ _ _ (hsub01 hu),
      ContinuousMeasurePreserving.ofReal_extend_of_mem _ _ _ _
        (hsub01 ⟨le_rfl, (hx_mono Fin.castSucc_lt_succ).le⟩)]
    exact haff u hu
  · obtain ⟨k, huk⟩ := Set.mem_iUnion.mp (by rw [← hcov_x]; exact u.2)
    let r : Fin m := (W[k.1]'k.2).1
    refine ⟨r, ?_, ?_⟩
    · let lenR (j : Fin m) : ℕ := (walkR j).length
      let startOf (j : Fin (m + 1)) : ℕ :=
        ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ i.1 < j.1, lenR i
      have hW_split (j : Fin (m + 1)) : W =
          (((List.finRange m).take j.1).flatMap fun i ↦ (walkR i).map fun e ↦ (i, e)) ++
          (((List.finRange m).drop j.1).flatMap fun i ↦ (walkR i).map fun e ↦ (i, e)) := by
        rw [← List.flatMap_append, List.take_append_drop]
      have hW_take (j : Fin (m + 1)) :
          W.take (startOf j) = ((List.finRange m).take j.1).flatMap fun i ↦
            (walkR i).map fun e ↦ (i, e) := by
        have hlen : (((List.finRange m).take j.1).flatMap fun i ↦
            (walkR i).map fun e ↦ (i, e)).length = startOf j := by
          rw [List.length_flatMap,
            show (((List.finRange m).take j.1).map fun i ↦
              ((walkR i).map fun e ↦ (i, e)).length) = ((List.finRange m).take j.1).map lenR from
              List.map_congr_left fun i _ ↦ by simp [lenR]]
          exact list_take_finRange_sum lenR (Nat.le_of_lt_succ j.2)
        conv_lhs => rw [hW_split j, ← hlen, List.take_left]
      have hx_start (j : Fin (m + 1)) (hj : startOf j ≤ K) :
          x ⟨startOf j, Nat.lt_succ_of_le hj⟩ = t j := by
        dsimp only [x]; rw [hW_take j, List.map_flatMap, list_sum_flatMap,
          show (((List.finRange m).take j.1).map fun i ↦
            (((walkR i).map fun e ↦ (i, e)).map segW).sum) =
            ((List.finRange m).take j.1).map fun i ↦ t i.succ - t i.castSucc from
            List.map_congr_left fun i _ ↦ by rw [List.map_map]; exact hwalkR_sum i]
        have htele : ∀ n (hn : n ≤ m),
            (((List.finRange m).take n).map fun i ↦ t i.succ - t i.castSucc).sum =
              t ⟨n, Nat.lt_succ_of_le hn⟩ := by
          intro n hn; induction n with
          | zero => simpa using ht0.symm
          | succ n ihn =>
            rw [finRange_take_succ hn, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ihn (Nat.le_of_succ_le hn)]
            change t ⟨n, _⟩ + (t ⟨n + 1, _⟩ - t ⟨n, _⟩) = t ⟨n + 1, _⟩; ring
        exact htele j.1 (Nat.le_of_lt_succ j.2)
      have hstart_le (j : Fin (m + 1)) : startOf j ≤ K := by
        have h1 : startOf j ≤ ((List.finRange m).map lenR).sum := by
          rw [list_map_finRange_sum]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have hK_eq : K = ((List.finRange m).map lenR).sum := by
          simp [K, W, List.length_flatMap, lenR]
        omega
      have hk_ge : startOf r.castSucc ≤ k.1 := by
        by_contra hlt; push Not at hlt
        obtain ⟨i, hi_take, hi_map⟩ := List.mem_flatMap.mp (hW_take r.castSucc ▸
          List.mem_take_iff_getElem.mpr ⟨k.1, Nat.lt_min.mpr ⟨hlt, k.2⟩, rfl⟩)
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hi_map
        have hir : i = r := congrArg Prod.fst heq
        obtain ⟨idx, hidx, hget⟩ := List.mem_take_iff_getElem.mp hi_take
        have hi_eq : i.1 = idx := by rw [← hget]; simp
        have hidx_lt : idx < r.1 := (Nat.lt_min.mp hidx).1; omega
      have hk_lt : k.1 < startOf r.succ := by
        by_contra hge; push Not at hge
        have hdrop : W.drop (startOf r.succ) = ((List.finRange m).drop r.succ.1).flatMap fun i ↦
            (walkR i).map fun e ↦ (i, e) := by
          have h2 := (List.take_append_drop (startOf r.succ) W).symm
          rw [hW_take r.succ] at h2
          exact List.append_cancel_left (h2.symm.trans (hW_split r.succ))
        have hmem : W[k.1]'k.2 ∈ W.drop (startOf r.succ) :=
          List.mem_drop_iff_getElem.mpr
            ⟨k.1 - startOf r.succ, by omega, by simp only [Nat.add_sub_cancel' hge]⟩
        obtain ⟨i, hi_drop, hi_map⟩ := List.mem_flatMap.mp (hdrop ▸ hmem)
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hi_map
        have hir : i = r := congrArg Prod.fst heq
        obtain ⟨idx, _, hget⟩ := List.mem_drop_iff_getElem.mp hi_drop
        have hi_eq : i.1 = r.succ.1 + idx := by rw [← hget]; simp
        simp only [Fin.val_succ] at hi_eq; omega
      exact ⟨(hx_start r.castSucc (hstart_le r.castSucc) ▸ hx_mono.monotone
          (show (⟨startOf r.castSucc, Nat.lt_succ_of_le (hstart_le r.castSucc)⟩ :
            Fin (K + 1)) ≤ k.castSucc from hk_ge)).trans huk.1,
        huk.2.trans (hx_start r.succ (hstart_le r.succ) ▸ hx_mono.monotone
          (show k.succ ≤ (⟨startOf r.succ, Nat.lt_succ_of_le (hstart_le r.succ)⟩ :
            Fin (K + 1)) from hk_lt))⟩
    · rw [ContinuousMeasurePreserving.ofReal_apply]
      have hm1 := (hg_aff k).mem_uIcc (hx_mono Fin.castSucc_lt_succ).le huk
      rw [show g_real (x k.castSucc) = v k.castSucc from piecewiseLinear_apply_left hx_mono k,
        show g_real (x k.succ) = v k.succ from piecewiseLinear_apply_right hx_mono k,
        hv_left k, hv_right k, show Set.uIcc
          (if (W[k.1]'k.2).2.2 then y (idxOf k).castSucc else y (idxOf k).succ)
          (if (W[k.1]'k.2).2.2 then y (idxOf k).succ else y (idxOf k).castSucc) =
          Set.Icc (y (idxOf k).castSucc) (y (idxOf k).succ) by
            cases (W[k.1]'k.2).2.2
            · simp only [Bool.false_eq_true, ↓reduceIte, Set.uIcc_comm,
                Set.uIcc_of_le (hy_mono Fin.castSucc_lt_succ).le]
            · simp only [↓reduceIte, Set.uIcc_of_le (hy_mono Fin.castSucc_lt_succ).le]] at hm1
      have hb := hW_bounds (List.getElem_mem k.2)
      exact ⟨(hy_mono.monotone (show α r ≤ (idxOf k).castSucc from hb.1)).trans hm1.1,
        hm1.2.trans (hy_mono.monotone (show (idxOf k).succ ≤ β r from hb.2))⟩

/-- **Bobok–Troubetzkoy Approximation Theorem**: for every `f : ContinuousMeasurePreserving` and
every `δ > 0`, there exists a continuous piecewise affine `g : ContinuousMeasurePreserving` with
`dist g f < δ`. -/
theorem exists_continuousPiecewiseAffine_dist_lt (f : ContinuousMeasurePreserving) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ g : ContinuousMeasurePreserving, g.IsContinuousPiecewiseAffine ∧ dist g f < δ := by
  classical
  let F : ℝ → ℝ := f.extend
  have hF_cont : Continuous F := f.continuous_extend
  have hF_maps : MapsTo F (Set.Icc 0 1) (Set.Icc 0 1) := f.mapsTo_extend
  have hF_mp : MeasurePreserving F unitUniformMeasure unitUniformMeasure :=
    f.measurePreserving_extend
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn) (δ / 2) (half_pos hδ)
  let m : ℕ := ⌊1 / η⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_inv_lt : (1 : ℝ) / (m : ℝ) < η := by
    have hm_gt : 1 / η < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / η)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]; linarith [(div_lt_iff₀ hη_pos).mp hm_gt]
  let t : Fin (m + 1) → ℝ := fun r ↦ (r.1 : ℝ) / (m : ℝ)
  have ht0 : t 0 = 0 := by simp [t]
  have htl : t (Fin.last m) = 1 := by simp [t]
  have ht_mono : StrictMono t := fun _ _ h12 ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr h12) (Nat.cast_pos.mpr hm_pos)
  let Ir : Fin m → Set ℝ := fun r ↦ Set.Icc (t r.castSucc) (t r.succ)
  have hIr_sub01 (r : Fin m) : Ir r ⊆ Set.Icc 0 1 := fun _ hx ↦
    ⟨(ht0 ▸ ht_mono.monotone (Fin.zero_le r.castSucc)).trans hx.1,
      hx.2.trans (htl ▸ ht_mono.monotone (Fin.le_last r.succ))⟩
  have hIr_len (r : Fin m) : t r.succ - t r.castSucc = 1 / (m : ℝ) := by
    dsimp only [t]; rw [← sub_div, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  have hIr_ne (r : Fin m) : (Ir r).Nonempty :=
    Set.nonempty_Icc.mpr (ht_mono Fin.castSucc_lt_succ).le
  choose xmin hxmin_mem hxmin using fun r : Fin m ↦
    isCompact_Icc.exists_isMinOn (hIr_ne r) (hF_cont.continuousOn.mono (hIr_sub01 r))
  choose xmax hxmax_mem hxmax using fun r : Fin m ↦
    isCompact_Icc.exists_isMaxOn (hIr_ne r) (hF_cont.continuousOn.mono (hIr_sub01 r))
  let mr : Fin m → ℝ := fun r ↦ F (xmin r)
  let Mr : Fin m → ℝ := fun r ↦ F (xmax r)
  have hmr_lt_Mr (r : Fin m) : mr r < Mr r := by
    refine lt_of_le_of_ne (hxmin r (hxmax_mem r)) fun heq ↦ ?_
    have hsub : Ir r ⊆ F ⁻¹' {mr r} := fun x hx ↦
      le_antisymm ((hxmax r hx).trans_eq heq.symm) (hxmin r hx)
    have h0 : unitUniformMeasure (Ir r) = 0 := measure_mono_null hsub (by
      rw [hF_mp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      exact measure_singleton _)
    rw [unitUniformMeasure_apply_of_subset (hIr_sub01 r), Real.volume_Icc, hIr_len] at h0
    exact absurd (ENNReal.ofReal_eq_zero.mp h0) (not_le.mpr (by positivity : (0 : ℝ) < 1 / m))
  have hosc_r (r : Fin m) : Mr r - mr r < δ / 2 := by
    have hdist : dist (xmax r) (xmin r) < η := by
      rw [Real.dist_eq]
      exact (abs_sub_le_iff.mpr ⟨by linarith [(hxmax_mem r).2, (hxmin_mem r).1, hIr_len r],
        by linarith [(hxmin_mem r).2, (hxmax_mem r).1, hIr_len r]⟩).trans_lt hm_inv_lt
    have h := hη_uc (xmax r) (hIr_sub01 r (hxmax_mem r))
      (xmin r) (hIr_sub01 r (hxmin_mem r)) hdist
    rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr (hmr_lt_Mr r))] at h
  have himg_Ir (r : Fin m) : F '' Ir r = Set.Icc (mr r) (Mr r) :=
    Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hxmin r hx, hxmax r hx⟩)
      (isPreconnected_Icc.intermediate_value (hxmin_mem r) (hxmax_mem r) hF_cont.continuousOn)
  let Y : Finset ℝ :=
    {0, 1} ∪ (Finset.univ.image fun r : Fin (m + 1) ↦ F (t r)) ∪
      (Finset.univ.image mr) ∪ (Finset.univ.image Mr)
  have h0Y : (0 : ℝ) ∈ Y := by simp [Y]
  have h1Y : (1 : ℝ) ∈ Y := by simp [Y]
  have hY_sub : (Y : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro z hz
    simp only [Y, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range] at hz
    rcases hz with (((rfl | rfl) | ⟨r, rfl⟩) | ⟨r, rfl⟩) | ⟨r, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hF_maps ⟨ht0 ▸ ht_mono.monotone (Fin.zero_le r),
        htl ▸ ht_mono.monotone (Fin.le_last r)⟩
    · exact hF_maps (hIr_sub01 r (hxmin_mem r))
    · exact hF_maps (hIr_sub01 r (hxmax_mem r))
  have hY_card2 : 2 ≤ Y.card := (by norm_num : ({0, 1} : Finset ℝ).card = 2) ▸
    Finset.card_le_card fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | h1
      · exact h0Y
      · rw [Finset.mem_singleton.mp h1]; exact h1Y
  let L : ℕ := Y.card - 1
  have hYcard : Y.card = L + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ Y.card)).symm
  let y : Fin (L + 1) → ℝ := Y.orderEmbOfFin hYcard
  have hy_mono : StrictMono y := (Y.orderEmbOfFin hYcard).strictMono
  have hy_range : Set.range y = (Y : Set ℝ) := Finset.range_orderEmbOfFin Y hYcard
  have hy0 : y 0 = 0 := le_antisymm
    ((Finset.orderEmbOfFin_zero hYcard (by omega)).trans_le (Finset.min'_le Y 0 h0Y))
    (hY_sub (hy_range ▸ Set.mem_range_self 0)).1
  have hyl : y (Fin.last L) = 1 := le_antisymm
    (hY_sub (hy_range ▸ Set.mem_range_self (Fin.last L))).2
    (le_trans (Finset.le_max' Y 1 h1Y) (le_of_eq (show Y.max' _ = y (Fin.last L) from
      (Finset.orderEmbOfFin_last hYcard (by omega)).symm)))
  have hy_mem (z : ℝ) (hz : z ∈ Y) : ∃ j : Fin (L + 1), y j = z :=
    Set.mem_range.mp (hy_range.symm ▸ hz)
  choose α hα using fun r : Fin m ↦ hy_mem (mr r) (by simp [Y])
  choose β hβ using fun r : Fin m ↦ hy_mem (Mr r) (by simp [Y])
  choose p hp using fun r : Fin m ↦ hy_mem (F (t r.castSucc)) (by simp [Y])
  choose q hq using fun r : Fin m ↦ hy_mem (F (t r.succ)) (by simp [Y])
  let Jo : Fin L → Set ℝ := fun s ↦ Set.Ioo (y s.castSucc) (y s.succ)
  have hJo_pw : IsPiecewiseC1OnIcc _root_.id y :=
    isPiecewiseC1OnIcc_iff.mpr ⟨hy0, hyl, hy_mono, mapsTo_id _, fun _ ↦ contDiff_id.contDiffOn⟩
  let a : Fin m → Fin L → ℝ := fun r s ↦ unitUniformMeasure.real (Ir r ∩ F ⁻¹' Jo s)
  have ha_row (r : Fin m) : ∑ s : Fin L, a r s = t r.succ - t r.castSucc := by
    rw [show ∑ s : Fin L, a r s =
        unitUniformMeasure.real (⋃ s ∈ (Finset.univ : Finset (Fin L)), Ir r ∩ F ⁻¹' Jo s) from
      (measureReal_biUnion_finset (fun _ _ _ _ hne ↦
        ((hJo_pw.pairwise_disjoint_Ioo hne).preimage F).mono Set.inter_subset_right
          Set.inter_subset_right)
        (fun _ _ ↦ measurableSet_Icc.inter (hF_cont.measurable measurableSet_Ioo))).symm,
      show (⋃ s ∈ (Finset.univ : Finset (Fin L)), Ir r ∩ F ⁻¹' Jo s) =
        Ir r ∩ F ⁻¹' (⋃ s : Fin L, Jo s) by ext; simp]
    have hJoU : MeasurableSet (⋃ s : Fin L, Jo s) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
    have heq := measure_inter_eq_of_compl_null (A := Ir r) (hF_cont.measurable hJoU) (by
      rw [← Set.preimage_compl, hF_mp.measure_preimage hJoU.compl.nullMeasurableSet]
      exact hJo_pw.measure_compl_iUnion_Ioo)
    rw [Measure.real, heq, unitUniformMeasure_apply_of_subset (hIr_sub01 r), Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_pos.mpr (ht_mono Fin.castSucc_lt_succ)).le]
  have ha_col (s : Fin L) : ∑ r : Fin m, a r s = y s.succ - y s.castSucc := by
    let Io : Fin m → Set ℝ := fun r ↦ Set.Ioo (t r.castSucc) (t r.succ)
    have hIo_pw : IsPiecewiseC1OnIcc _root_.id t :=
      isPiecewiseC1OnIcc_iff.mpr ⟨ht0, htl, ht_mono, mapsTo_id _, fun _ ↦ contDiff_id.contDiffOn⟩
    have ha_eq_Io (r : Fin m) : a r s = unitUniformMeasure.real (Io r ∩ F ⁻¹' Jo s) := by
      have hsub : (Ir r ∩ F ⁻¹' Jo s) \ (Io r ∩ F ⁻¹' Jo s) ⊆ {t r.castSucc, t r.succ} :=
        fun x ⟨⟨⟨h1, h2⟩, hxF⟩, hnot⟩ ↦ by
          rcases eq_or_lt_of_le h1 with rfl | h1'
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le h2 with rfl | h2'
            · exact Or.inr rfl
            · exact False.elim (hnot ⟨⟨h1', h2'⟩, hxF⟩)
      have hmeas : MeasurableSet (Io r ∩ F ⁻¹' Jo s) :=
        measurableSet_Ioo.inter (hF_cont.measurable measurableSet_Ioo)
      have hadd := measure_inter_add_sdiff (μ := unitUniformMeasure) (Ir r ∩ F ⁻¹' Jo s) hmeas
      rw [Set.inter_eq_right.mpr (Set.inter_subset_inter_left _ Set.Ioo_subset_Icc_self),
        measure_mono_null hsub ((Set.finite_singleton _ |>.insert _).measure_zero _),
        add_zero] at hadd
      change unitUniformMeasure (Io r ∩ F ⁻¹' Jo s) =
        unitUniformMeasure (Ir r ∩ F ⁻¹' Jo s) at hadd
      simp only [a, Measure.real, hadd]
    rw [Finset.sum_congr rfl fun r _ ↦ ha_eq_Io r,
      show ∑ r : Fin m, unitUniformMeasure.real (Io r ∩ F ⁻¹' Jo s) =
          unitUniformMeasure.real (⋃ r ∈ (Finset.univ : Finset (Fin m)), Io r ∩ F ⁻¹' Jo s) from
        (measureReal_biUnion_finset (fun _ _ _ _ hne ↦
          (hIo_pw.pairwise_disjoint_Ioo hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun _ _ ↦ measurableSet_Ioo.inter (hF_cont.measurable measurableSet_Ioo))).symm,
      show (⋃ r ∈ (Finset.univ : Finset (Fin m)), Io r ∩ F ⁻¹' Jo s) =
          F ⁻¹' Jo s ∩ (⋃ r : Fin m, Io r) by
            ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_inter_iff]
            exact ⟨fun ⟨r, h1, h2⟩ ↦ ⟨h2, r, h1⟩, fun ⟨h2, r, h1⟩ ↦ ⟨r, h1, h2⟩⟩,
      Measure.real,
      measure_inter_eq_of_compl_null (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
        hIo_pw.measure_compl_iUnion_Ioo,
      hF_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      unitUniformMeasure_apply_of_subset (hJo_pw.Ioo_subset_Icc s), Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_pos.mpr (hy_mono Fin.castSucc_lt_succ)).le]
  have ha_pos {r : Fin m} {s : Fin L} (hs1 : (α r).1 ≤ s.1) (hs2 : s.1 < (β r).1) :
      0 < a r s := by
    have hmid : (y s.castSucc + y s.succ) / 2 ∈ Jo s :=
      ⟨by linarith [hy_mono (Fin.castSucc_lt_succ (i := s))],
        by linarith [hy_mono (Fin.castSucc_lt_succ (i := s))]⟩
    obtain ⟨x₀, hx₀_Ir, hFx₀⟩ : (y s.castSucc + y s.succ) / 2 ∈ F '' Ir r := by
      rw [himg_Ir, ← hα r, ← hβ r]
      exact ⟨(hy_mono.monotone (show α r ≤ s.castSucc from hs1)).trans hmid.1.le,
        hmid.2.le.trans (hy_mono.monotone (show s.succ ≤ β r from hs2))⟩
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.mem_nhds_iff.mp
      ((hF_cont.continuousAt.tendsto).eventually (isOpen_Ioo.mem_nhds (hFx₀ ▸ hmid)))
    let ε := min (ρ / 2) ((t r.succ - t r.castSucc) / 2)
    have hε_pos : 0 < ε :=
      lt_min (half_pos hρ_pos) (half_pos (sub_pos.mpr (ht_mono Fin.castSucc_lt_succ)))
    have hsub_len : ∃ u v : ℝ, u < v ∧ Set.Icc u v ⊆ Ir r ∩ F ⁻¹' Jo s := by
      by_cases hright : x₀ + ε ≤ t r.succ
      · exact ⟨x₀, x₀ + ε, by linarith, fun z hz ↦ ⟨⟨hx₀_Ir.1.trans hz.1, hz.2.trans hright⟩,
          hρ (show z ∈ Metric.ball x₀ ρ by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
            linarith [hz.2, min_le_left (ρ / 2) ((t r.succ - t r.castSucc) / 2)])⟩⟩
      · exact ⟨x₀ - ε, x₀, by linarith, fun z hz ↦ ⟨⟨by
          linarith [not_le.mp hright, hz.1, min_le_right (ρ / 2) ((t r.succ - t r.castSucc) / 2)],
          hz.2.trans hx₀_Ir.2⟩,
          hρ (show z ∈ Metric.ball x₀ ρ by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hz.2])]
            linarith [hz.1, min_le_left (ρ / 2) ((t r.succ - t r.castSucc) / 2)])⟩⟩
    obtain ⟨u, v, huv, huv_sub⟩ := hsub_len
    have hpos_uv : 0 < unitUniformMeasure.real (Set.Icc u v) := by
      rw [unitUniformMeasure_real_of_subset (huv_sub.trans
        (Set.inter_subset_left.trans (hIr_sub01 r))), Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_pos.mpr huv).le]
      exact sub_pos.mpr huv
    exact hpos_uv.trans_le (measureReal_mono huv_sub)
  have ha_zero {r : Fin m} {s : Fin L} (h : ¬((α r).1 ≤ s.1 ∧ s.1 < (β r).1)) : a r s = 0 := by
    have hemp : Ir r ∩ F ⁻¹' Jo s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxI, hxF⟩ ↦ by
      have hFx : F x ∈ Set.Icc (mr r) (Mr r) := himg_Ir r ▸ ⟨x, hxI, rfl⟩
      rw [← hα r, ← hβ r] at hFx
      rcases lt_or_ge s.1 (α r).1 with hlt | hge
      · linarith [hxF.2, hFx.1, hy_mono.monotone (show s.succ ≤ α r from hlt)]
      · linarith [hxF.1, hFx.2, hy_mono.monotone
          (show β r ≤ s.castSucc from (by omega : (β r).1 ≤ s.1))]
    simp [a, hemp]
  obtain ⟨g, hg_cpa, hg_box⟩ :=
    exists_threeSweep_cpa_of_matrix (α := α) (β := β) (p := p) (q := q)
      hm_pos ht0 htl hy0 hyl hy_mono
      (fun r ↦ hy_mono.lt_iff_lt.mp (by rw [hα, hβ]; exact hmr_lt_Mr r))
      (fun r ↦ hy_mono.le_iff_le.mp
        (by rw [hα, hp]; exact hxmin r ⟨le_rfl, (ht_mono Fin.castSucc_lt_succ).le⟩))
      (fun r ↦ hy_mono.le_iff_le.mp
        (by rw [hp, hβ]; exact hxmax r ⟨le_rfl, (ht_mono Fin.castSucc_lt_succ).le⟩))
      (fun r ↦ hy_mono.le_iff_le.mp
        (by rw [hα, hq]; exact hxmin r ⟨(ht_mono Fin.castSucc_lt_succ).le, le_rfl⟩))
      (fun r ↦ hy_mono.le_iff_le.mp
        (by rw [hq, hβ]; exact hxmax r ⟨(ht_mono Fin.castSucc_lt_succ).le, le_rfl⟩))
      (fun r hr ↦ hy_mono.injective (by rw [hq, hp]; rfl))
      ha_row ha_col ha_pos ha_zero
  refine ⟨g, hg_cpa, (ContinuousMeasurePreserving.dist_lt_iff hδ).mpr fun u ↦ ?_⟩
  obtain ⟨r, hu_Ir, hgu_mem⟩ := hg_box u
  rw [hα r, hβ r] at hgu_mem
  have hFu_mem : F u ∈ Set.Icc (mr r) (Mr r) := ⟨hxmin r hu_Ir, hxmax r hu_Ir⟩
  rw [← f.extend_coe u]
  have habs_le : |(g u : ℝ) - F u| ≤ Mr r - mr r :=
    abs_sub_le_iff.mpr ⟨by linarith [hgu_mem.2, hFu_mem.1], by linarith [hFu_mem.2, hgu_mem.1]⟩
  exact habs_le.trans_lt (by linarith [hosc_r r])

/-- **Density of Continuous Piecewise Affine Maps**: the set of continuous piecewise affine maps
is dense in `ContinuousMeasurePreserving`. -/
theorem dense_continuousPiecewiseAffine :
    Dense {f : ContinuousMeasurePreserving | f.IsContinuousPiecewiseAffine} := by
  rw [Metric.dense_iff]
  intro f δ hδ
  obtain ⟨g, hg_cpa, hdist⟩ := exists_continuousPiecewiseAffine_dist_lt f hδ
  exact ⟨g, hdist, hg_cpa⟩

end Dynamics
