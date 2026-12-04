module

public import PaperLib.Dynamics.Ergodic.TopologicalModel

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.DyadicSolenoid
import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCapstone
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The Jewett–Krieger and Hansel Topological Model Theorems

This module proves unconditionally under standard Lean axioms Hansel's strictly uniform model
theorem (1974), the support-restriction reduction
(`exists_isStrictlyErgodicModel_of_isUniformModel`) showing that every ergodic system admitting a
compact metric uniform homeomorphic model restricts on `ν.support` to a compact metric strictly
ergodic homeomorphic model, the Jewett–Krieger strictly ergodic model theorem (1970/1972) and its
uniquely ergodic, uniform, and full-measure isomorphism corollaries, and realization and
hypothesis-sharpness witnesses:

1. **Hansel's Theorem (1974)** (`PaperLib.MeasureTheory.hansel_exists_strictlyUniformModel`): every
   invertible measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel probability space
   `(X, μ)` — without assuming ergodicity — admits a compact metric Borel space `Y` and a
   homeomorphism `S : Y ≃ₜ Y` that is a strictly uniform model
   (`MeasureTheory.IsStrictlyUniformModel`), together with its consequences yielding a uniform model
   (`MeasureTheory.IsUniformModel`) and full-measure isomorphism transfer.
2. **Support-Restriction Reduction**
   (`PaperLib.MeasureTheory.exists_isStrictlyErgodicModel_of_isUniformModel`): given any ergodic
   system `(X, μ, T)` and compact metric uniform homeomorphic model `(Y, S)` with witnessing
   `S`-invariant probability measure `ν`, restricting `S` to the closed `S`-invariant support
   `Z := ↥ν.support` and combining Tietze extension (`ContinuousMap.exists_restrict_eq`) with
   uniform Birkhoff convergence and Birkhoff's pointwise ergodic theorem
   (`Ergodic.ae_tendsto_birkhoffAverage_integral`) yields a compact metric strictly ergodic
   homeomorphic model `(Z, SZ)`.
3. **Jewett–Krieger Theorem** (`PaperLib.MeasureTheory.jewettKrieger_exists_strictlyErgodicModel`):
   every ergodic invertible measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel
   probability space `(X, μ)` admits a compact metric Borel space `Y` and a homeomorphism
   `S : Y ≃ₜ Y` that is a strictly ergodic model (`MeasureTheory.IsStrictlyErgodicModel`), deduced
   directly from Hansel's theorem and support restriction, together with its uniquely ergodic,
   strictly uniform, uniform, and full-measure isomorphism corollaries.
4. **Base cases and hypothesis-sharpness witnesses**:
   - Irrational circle rotation `Homeomorph.addLeft (↑(Real.sqrt 2) : AddCircle (1 : ℝ))` on
     `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` realizes both Jewett–Krieger and its strictly
     uniform corollary directly.
   - The identity homeomorphism `Homeomorph.refl (AddCircle (1 : ℝ))` on
     `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)`, as well as the identity on `(Bool, μ)` for
     both `Measure.dirac true` and uniform measure on `Bool`, verify the finite/atomic and
     non-ergodic regimes (with `(Bool, Measure.dirac true, id)` illustrating proper-support
     reduction to `Unit`).
   - Sharpness of `Ergodic e μ` in Jewett–Krieger: no non-ergodic measure-preserving probability
     automorphism admits a uniquely ergodic or strictly ergodic model (witnessed on
     `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)`).
   - Sharpness of `MeasurePreserving e μ μ` in both Jewett–Krieger and Hansel: no non-measure-
     preserving bimeasurable bijection admits any topological model (witnessed by Boolean negation
     on `(Bool, Measure.dirac true)`).
   - Sharpness of invertibility (`e : X ≃ᵐ X`) in both Jewett–Krieger and Hansel: the ergodic
     measure-preserving circle-doubling endomorphism `t ↦ 2 • t` on
     `(UnitAddCircle, AddCircle.haarAddCircle)` admits no injective (in particular, no
     homeomorphic) topological model.

## Main declarations

* `PaperLib.MeasureTheory.exists_isStrictlyErgodicModel_of_isUniformModel`: support-restriction
  reduction from compact metric uniform models of ergodic systems to strictly ergodic models.
* `PaperLib.MeasureTheory.hansel_exists_strictlyUniformModel`,
  `PaperLib.MeasureTheory.hansel_exists_uniformModel`,
  `PaperLib.MeasureTheory.exists_strictlyUniformModel_of_isFullMeasureIsomorphic`: Hansel's theorem
  and its corollaries.
* `PaperLib.MeasureTheory.jewettKrieger_exists_strictlyErgodicModel`,
  `PaperLib.MeasureTheory.jewettKrieger_exists_uniquelyErgodicModel`,
  `PaperLib.MeasureTheory.jewettKrieger_exists_strictlyUniformModel_of_ergodic`,
  `PaperLib.MeasureTheory.jewettKrieger_exists_uniformModel_of_ergodic`,
  `PaperLib.MeasureTheory.exists_strictlyErgodicModel_of_isFullMeasureIsomorphic`: Jewett–Krieger
  theorem and its corollaries derived from Hansel's theorem.
* `PaperLib.MeasureTheory.isStrictlyErgodicModel_irrational_rotation_unit`,
  `PaperLib.MeasureTheory.isStrictlyUniformModel_irrational_rotation_unit`,
  `PaperLib.MeasureTheory.isStrictlyUniformModel_refl_addCircle_unit`,
  `PaperLib.MeasureTheory.isStrictlyErgodicModel_id_dirac_bool`,
  `PaperLib.MeasureTheory.isStrictlyUniformModel_id_uniformBool`,
  `PaperLib.MeasureTheory.not_exists_uniquelyErgodicModel_of_not_ergodic`,
  `PaperLib.MeasureTheory.exists_measurePreserving_not_exists_strictlyErgodicModel`,
  `PaperLib.MeasureTheory.not_exists_topologicalModel_of_not_measurePreserving`,
  `PaperLib.MeasureTheory.exists_not_measurePreserving_not_exists_topologicalModel`,
  `PaperLib.MeasureTheory.not_exists_homeomorph_topologicalModel_two_nsmul_unitAddCircle`: base
  cases, finite/atomic realizations, and hypothesis-sharpness counterexamples.
-/

public section

open _root_.MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace PaperLib.MeasureTheory

/-! ### Support restriction from uniform models of ergodic systems -/

section SupportRestriction

private lemma continuous_birkhoffAverage_apply {Y : Type*} [TopologicalSpace Y] {S : Y → Y}
    (hS : Continuous S) (F : C(Y, ℝ)) (n : ℕ) :
    Continuous (fun y : Y ↦ birkhoffAverage ℝ S F n y) := by
  have hit : ∀ k : ℕ, Continuous (S^[k]) := fun k ↦ by
    induction k with
    | zero => exact continuous_id
    | succ k ih => rw [Function.iterate_succ']; exact hS.comp ih
  have hsum : Continuous (fun y : Y ↦ birkhoffSum S F n y) := by
    induction n with
    | zero =>
      simp only [birkhoffSum_zero]
      exact continuous_const
    | succ n ih =>
      simp only [birkhoffSum_succ]
      exact ih.add (F.continuous.comp (hit n))
  exact (continuous_const : Continuous fun _ : Y ↦ (n : ℝ)⁻¹).smul hsum

/-- Any ergodic measurable dynamical system `(X, μ, T)` admitting a compact metric uniform
homeomorphic model `(Y, S)` admits a compact metric strictly ergodic homeomorphic model `(Z, SZ)`,
obtained by restricting `S` to the topological support `ν.support` of a witnessing `S`-invariant
probability measure `ν`. -/
theorem exists_isStrictlyErgodicModel_of_isUniformModel.{u, v} {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : X → X} {μ : Measure X} (herg : Ergodic T μ) (S : Y ≃ₜ Y)
    (hS : IsUniformModel T μ (S : Y → Y)) :
    ∃ (Z : Type v) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : MeasurableSpace Z)
      (_ : BorelSpace Z) (SZ : Z ≃ₜ Z),
      IsStrictlyErgodicModel T μ (SZ : Z → Z) := by
  obtain ⟨ν, hν_mp, hν_prob, hiso⟩ := hS.isTopologicalModel
  have : IsProbabilityMeasure ν := hν_prob
  have hS_erg : Ergodic (S : Y → Y) ν :=
    (hiso.ergodic_iff herg.toMeasurePreserving hν_mp).mp herg
  have hSsymm_mp : MeasurePreserving (S.symm : Y → Y) ν ν :=
    hν_mp.symm S.toMeasurableEquiv
  have hK_cl : IsClosed ν.support := Measure.isClosed_support
  have hK_meas : MeasurableSet ν.support := hK_cl.measurableSet
  have hK_compl : ν ν.supportᶜ = 0 := Measure.measure_compl_support
  have hK_ne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hS_maps : MapsTo (S : Y → Y) ν.support ν.support := by
    intro y hy
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hy ⊢
    intro U hSyU hUo
    rw [← hν_mp.measure_preimage hUo.measurableSet.nullMeasurableSet]
    exact hy (S ⁻¹' U) hSyU (hUo.preimage S.continuous)
  have hSsymm_maps : MapsTo (S.symm : Y → Y) ν.support ν.support := by
    intro y hy
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hy ⊢
    intro U hSyU hUo
    rw [← hSsymm_mp.measure_preimage hUo.measurableSet.nullMeasurableSet]
    exact hy (S.symm ⁻¹' U) hSyU (hUo.preimage S.symm.continuous)
  let Z := ↥ν.support
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hK_cl.isCompact
  have : Nonempty Z := hK_ne.to_subtype
  have : BorelSpace Z := Subtype.borelSpace _
  let SZ : Z ≃ₜ Z :=
    { toFun := hS_maps.restrict S ν.support ν.support
      invFun := hSsymm_maps.restrict S.symm ν.support ν.support
      left_inv := fun z ↦ Subtype.ext (S.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (S.apply_symm_apply z.1)
      continuous_toFun := (S.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (S.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let νZ : Measure Z := Measure.comap Subtype.val ν
  have hνZ_univ : νZ Set.univ = 1 := by
    rw [comap_subtype_coe_apply hK_meas, image_univ, Subtype.range_coe]
    have hsum := measure_add_measure_compl hK_meas (μ := ν)
    rw [hK_compl, add_zero, measure_univ] at hsum
    exact hsum
  have hνZ_prob : IsProbabilityMeasure νZ := ⟨hνZ_univ⟩
  have hval_mp : MeasurePreserving (Subtype.val : Z → Y) νZ ν :=
    ⟨measurable_subtype_coe, by
      rw [map_comap_subtype_coe hK_meas, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hK_compl)]⟩
  have hSZ_mp : MeasurePreserving (SZ : Z → Z) νZ νZ := by
    refine ⟨SZ.continuous.measurable, ?_⟩
    rw [← (MeasurableEmbedding.subtype_coe hK_meas).comap_map (νZ.map SZ),
      Measure.map_map measurable_subtype_coe SZ.continuous.measurable]
    have hcomp : (Subtype.val : Z → Y) ∘ (SZ : Z → Z) = S ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map S.continuous.measurable measurable_subtype_coe,
      hval_mp.map_eq, hν_mp.map_eq]
  have hνZ_pos : νZ.IsOpenPosMeasure := ⟨fun U hUo ⟨z, hzU⟩ ↦ by
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
    let y : Y := z.1
    have hy_supp : y ∈ ν.support := z.2
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hy_supp
    have hV_pos : 0 < ν V := hy_supp V hzU hVo
    have hV_eq : ν (V ∩ ν.support) = ν V := by
      have hdiff : ν (V \ ν.support) = 0 := measure_mono_null (fun _ h ↦ h.2) hK_compl
      rw [← measure_inter_add_sdiff V hK_meas, hdiff, add_zero]
    have himg : Subtype.val '' ((Subtype.val : Z → Y) ⁻¹' V) = V ∩ ν.support := by
      ext w; simp [and_comm]
    rw [comap_subtype_coe_apply hK_meas, himg, hV_eq]
    exact hV_pos.ne'⟩
  have hS_SZ_iso : IsFullMeasureIsomorphic (S : Y → Y) ν (SZ : Z → Z) νZ := by
    refine ⟨ν.support, univ, hK_meas, .univ, hK_compl, by simp, hS_maps, mapsTo_univ _ _,
      (MeasurableEquiv.Set.univ Z).symm, ?_, fun z ↦ rfl⟩
    refine ⟨(MeasurableEquiv.Set.univ Z).symm.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (MeasurableEquiv.Set.univ Z).symm.measurable hs,
      comap_subtype_coe_apply .univ]
    congr 1
    ext w
    exact ⟨fun hw ↦ ⟨⟨w, trivial⟩, hw, rfl⟩, fun ⟨_, hw, h⟩ ↦ h ▸ hw⟩
  have hSZ_ue : IsUniquelyErgodic (SZ : Z → Z) := by
    rw [isUniquelyErgodic_iff_forall_tendsto_birkhoffAverage SZ.continuous]
    intro f
    obtain ⟨F, hF_eq⟩ := ContinuousMap.exists_restrict_eq hK_cl f
    obtain ⟨g, hg_unif⟩ := hS.isUniform F
    have hg_cont : Continuous g :=
      hg_unif.continuous (Frequently.of_forall fun n ↦
        continuous_birkhoffAverage_apply S.continuous F n)
    have hF_int : Integrable F ν :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_birkhoff : ∀ᵐ y ∂ν, Tendsto (fun n ↦ birkhoffAverage ℝ (S : Y → Y) F n y) atTop
        (𝓝 (∫ w, F w ∂ν)) :=
      hS_erg.ae_tendsto_birkhoffAverage_integral hF_int
    have h_ae : ∀ᵐ y ∂ν, g y = ∫ w, F w ∂ν := by
      filter_upwards [h_birkhoff] with y hy
      exact tendsto_nhds_unique (hg_unif.tendsto_at y) hy
    have h_supp_eq : ∀ y ∈ ν.support, g y = ∫ w, F w ∂ν := by
      intro y hy
      by_contra hne
      let U : Set Y := {w : Y | g w ≠ ∫ w, F w ∂ν}
      have hUo : IsOpen U := isOpen_ne_fun hg_cont continuous_const
      have hU0 : ν U = 0 := ae_iff.mp h_ae
      rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hy
      exact (hy U hne hUo).ne' hU0
    refine ⟨∫ w, F w ∂ν, fun z ↦ ?_⟩
    have h_ba_eq : (fun n ↦ birkhoffAverage ℝ (SZ : Z → Z) f n z) =
        fun n ↦ birkhoffAverage ℝ (S : Y → Y) F n z.1 := by
      ext n
      have hit : ∀ k : ℕ, ((SZ : Z → Z)^[k] z).1 = (S : Y → Y)^[k] z.1 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change S ((SZ : Z → Z)^[k] z).1 = S ((S : Y → Y)^[k] z.1)
          rw [ih]
      have hf_eq : ∀ k : ℕ, f ((SZ : Z → Z)^[k] z) = F ((S : Y → Y)^[k] z.1) := fun k ↦ by
        calc
          f ((SZ : Z → Z)^[k] z) = (F.restrict ν.support) ((SZ : Z → Z)^[k] z) := by rw [hF_eq]
          _ = F ((S : Y → Y)^[k] z.1) := congrArg F (hit k)
      simp only [birkhoffAverage, birkhoffSum]
      exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ hf_eq k)
    rw [h_ba_eq, ← h_supp_eq z.1 z.2]
    exact hg_unif.tendsto_at z.1
  have hSZ_se : IsStrictlyErgodic (SZ : Z → Z) := by
    rw [isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure SZ.continuous]
    have heq : hSZ_ue.uniqueErgodicMeasure = νZ :=
      (hSZ_ue.eq_uniqueErgodicMeasure hSZ_mp hνZ_prob).symm
    exact ⟨hSZ_ue, heq ▸ hνZ_pos⟩
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, SZ,
    ⟨νZ, hSZ_mp, hνZ_prob, hiso.trans hS_SZ_iso⟩, hSZ_se⟩

end SupportRestriction

/-! ### Hansel's strictly uniform model theorem and Jewett–Krieger corollaries -/

section HanselAndJewettKrieger

/-- **Hansel's Theorem** (Hansel 1974, Theorem 1): every invertible measure-preserving
transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)` admits a compact metric
Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a strictly uniform topological model for
`(X, μ, e)`. -/
theorem hansel_exists_strictlyUniformModel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) :=
  PaperLib.Dynamics.Ergodic.JewettKriegerFdn.HanselCapstone.hansel_exists_strictlyUniformModel
    e μ hmp

/-- **Uniform Model Corollary of Hansel's Theorem**: every invertible measure-preserving
transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)` admits a compact metric
Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a uniform topological model for
`(X, μ, e)`. -/
theorem hansel_exists_uniformModel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ] (hmp : MeasurePreserving e μ μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsUniformModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ := hansel_exists_strictlyUniformModel e μ hmp
  exact ⟨Y, mY, cY, msY, bY, S, hS.isUniformModel⟩

/-- **Full-Measure Isomorphism Form of Hansel's Theorem**: any measurable system `(X, μ, T)` that
is full-measure isomorphic to an invertible measure-preserving transformation `e : Z ≃ᵐ Z` on a
standard Borel probability space `(Z, ν)` admits a compact metric Borel strictly uniform
homeomorphic model. -/
theorem exists_strictlyUniformModel_of_isFullMeasureIsomorphic {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
    {T : X → X} {μ : Measure X} (e : Z ≃ᵐ Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving e ν ν) (hiso : IsFullMeasureIsomorphic T μ (e : Z → Z) ν) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel T μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ := hansel_exists_strictlyUniformModel e ν hmp
  exact ⟨Y, mY, cY, msY, bY, S, (hiso.isStrictlyUniformModel_iff S).mpr hS⟩

/-- **Jewett–Krieger Theorem** (Jewett 1970; Krieger 1970/1972; deduced from Hansel's theorem):
every ergodic invertible measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel
probability space `(X, μ)` admits a compact metric Borel space `Y` and a homeomorphism
`S : Y ≃ₜ Y` that is a strictly ergodic topological model for `(X, μ, e)`. -/
theorem jewettKrieger_exists_strictlyErgodicModel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyErgodicModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ := hansel_exists_strictlyUniformModel e μ hmp
  exact exists_isStrictlyErgodicModel_of_isUniformModel herg S hS.isUniformModel

/-- **Jewett–Krieger Uniquely Ergodic Model Corollary**: every ergodic invertible
measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)`
admits a compact metric Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a uniquely ergodic
topological model for `(X, μ, e)`. -/
theorem jewettKrieger_exists_uniquelyErgodicModel {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsUniquelyErgodicModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ := jewettKrieger_exists_strictlyErgodicModel e μ hmp herg
  exact ⟨Y, mY, cY, msY, bY, S, hS.isUniquelyErgodicModel⟩

/-- **Strictly Uniform Model Corollary of Jewett–Krieger**: every ergodic invertible
measure-preserving transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)`
admits a compact metric Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a strictly uniform
topological model for `(X, μ, e)`. -/
theorem jewettKrieger_exists_strictlyUniformModel_of_ergodic {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyUniformModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ := jewettKrieger_exists_strictlyErgodicModel e μ hmp herg
  exact ⟨Y, mY, cY, msY, bY, S, hS.isStrictlyUniformModel⟩

/-- **Uniform Model Corollary of Jewett–Krieger**: every ergodic invertible measure-preserving
transformation `e : X ≃ᵐ X` on a standard Borel probability space `(X, μ)` admits a compact metric
Borel space `Y` and a homeomorphism `S : Y ≃ₜ Y` that is a uniform topological model for
`(X, μ, e)`. -/
theorem jewettKrieger_exists_uniformModel_of_ergodic {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsUniformModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ :=
    jewettKrieger_exists_strictlyUniformModel_of_ergodic e μ hmp herg
  exact ⟨Y, mY, cY, msY, bY, S, hS.isUniformModel⟩

/-- **Full-Measure Isomorphism Form of Jewett–Krieger**: any measurable system `(X, μ, T)` that is
full-measure isomorphic to an ergodic invertible measure-preserving transformation `e : Z ≃ᵐ Z` on
a standard Borel probability space `(Z, ν)` admits a compact metric Borel strictly ergodic
homeomorphic model. -/
theorem exists_strictlyErgodicModel_of_isFullMeasureIsomorphic {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace Z]
    {T : X → X} {μ : Measure X} (e : Z ≃ᵐ Z) (ν : Measure Z) [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving e ν ν) (herg : Ergodic e ν)
    (hiso : IsFullMeasureIsomorphic T μ (e : Z → Z) ν) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (S : Y ≃ₜ Y),
      IsStrictlyErgodicModel T μ (S : Y → Y) := by
  obtain ⟨Y, mY, cY, msY, bY, S, hS⟩ := jewettKrieger_exists_strictlyErgodicModel e ν hmp herg
  exact ⟨Y, mY, cY, msY, bY, S, (hiso.isStrictlyErgodicModel_iff S).mpr hS⟩

end HanselAndJewettKrieger

/-! ### Base cases and hypothesis-sharpness witnesses (under standard Lean axioms) -/

section StandardLeanAxiomsWitnesses

/-- Unmarked standard Lean axioms realization of Jewett–Krieger on an infinite standard Borel
probability space: the irrational rotation `Homeomorph.addLeft (↑(Real.sqrt 2) : AddCircle (1 : ℝ))`
on `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` is ergodic and is a strictly ergodic compact
metric model of itself. -/
theorem isStrictlyErgodicModel_irrational_rotation_unit :
    let a : AddCircle (1 : ℝ) := ↑(Real.sqrt 2)
    let S : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := Homeomorph.addLeft a
    let e : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := S.toMeasurableEquiv
    MeasurePreserving e AddCircle.haarAddCircle AddCircle.haarAddCircle ∧
      Ergodic e AddCircle.haarAddCircle ∧
      IsStrictlyErgodicModel (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        AddCircle.haarAddCircle (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) := by
  intro a S e
  have hcoe : (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) = (a + ·) := rfl
  have hS_coe : (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) = (a + ·) := rfl
  have ha_ord : addOrderOf a = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two
  have hmp : MeasurePreserving e AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    rw [hcoe]
    exact measurePreserving_add_left AddCircle.haarAddCircle a
  have herg : Ergodic e AddCircle.haarAddCircle := by
    rw [hcoe, AddCircle.ergodic_add_left_haarAddCircle]
    exact ha_ord
  have hse : IsStrictlyErgodic (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) := by
    rw [hS_coe, AddCircle.isStrictlyErgodic_add_left_iff]
    exact ha_ord
  exact ⟨hmp, herg, hse.isStrictlyErgodicModel_self hmp⟩

/-- Unmarked standard Lean axioms realization of the Jewett–Krieger strictly uniform corollary on
`AddCircle (1 : ℝ)`: the irrational rotation by `√2` is a strictly uniform compact metric model of
itself. -/
theorem isStrictlyUniformModel_irrational_rotation_unit :
    let a : AddCircle (1 : ℝ) := ↑(Real.sqrt 2)
    let S : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := Homeomorph.addLeft a
    let e : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := S.toMeasurableEquiv
    IsStrictlyUniformModel (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
      AddCircle.haarAddCircle (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) :=
  isStrictlyErgodicModel_irrational_rotation_unit.2.2.isStrictlyUniformModel

/-- Unmarked standard Lean axioms non-ergodic realization of Hansel's theorem on an infinite
standard Borel probability space: the identity homeomorphism on
`(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` is measure-preserving and non-ergodic, yet is a
strictly uniform compact metric model of itself. -/
theorem isStrictlyUniformModel_refl_addCircle_unit :
    let S : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := Homeomorph.refl (AddCircle (1 : ℝ))
    let e : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := S.toMeasurableEquiv
    MeasurePreserving e AddCircle.haarAddCircle AddCircle.haarAddCircle ∧
      ¬ Ergodic e AddCircle.haarAddCircle ∧
      IsStrictlyUniformModel (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))
        AddCircle.haarAddCircle (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) := by
  intro S e
  have hcoe : (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) = id := rfl
  have hS_coe : (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) = id := rfl
  have hmp : MeasurePreserving e AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    MeasurePreserving.id AddCircle.haarAddCircle
  have hnot_erg : ¬ Ergodic e AddCircle.haarAddCircle := by
    have hid_eq : (e : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) =
        ((0 : AddCircle (1 : ℝ)) + ·) := by
      ext x
      simp [hcoe]
    rw [hid_eq, AddCircle.ergodic_add_left_haarAddCircle]
    simp
  have hsu : IsStrictlyUniform (S : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) := by
    rw [hS_coe]
    exact isStrictlyUniform_id
  exact ⟨hmp, hnot_erg, hsu.isStrictlyUniformModel_self hmp⟩

/-- Unmarked standard Lean axioms atomic proper-support realization: on
`(Bool, Measure.dirac true)`, `Homeomorph.refl Bool` is ergodic and a strictly uniform model of
itself, fails `IsStrictlyErgodic` because `(Measure.dirac true).support = {true} ≠ Bool`, yet
admits a one-point (`Subsingleton Z`) compact metric strictly ergodic model realized on
`{(0 : ℝ)}`. -/
theorem isStrictlyErgodicModel_id_dirac_bool :
    let S : Bool ≃ₜ Bool := Homeomorph.refl Bool
    let e : Bool ≃ᵐ Bool := S.toMeasurableEquiv
    let μ : Measure Bool := Measure.dirac true
    MeasurePreserving e μ μ ∧ Ergodic e μ ∧
      IsStrictlyUniformModel (e : Bool → Bool) μ (S : Bool → Bool) ∧
      ¬ IsStrictlyErgodic (S : Bool → Bool) ∧
      ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (_ : MeasurableSpace Z)
        (_ : BorelSpace Z) (SZ : Z ≃ₜ Z),
        Subsingleton Z ∧ IsStrictlyErgodicModel (e : Bool → Bool) μ (SZ : Z → Z) := by
  intro S e μ
  have hmp : MeasurePreserving (e : Bool → Bool) μ μ := MeasurePreserving.id μ
  have herg : Ergodic (e : Bool → Bool) μ := by
    refine Ergodic.of_preimage_eq hmp fun s hs _ ↦ ?_
    rw [Filter.eventuallyEmptyOrUniv_iff]
    by_cases ht : true ∈ s
    · left
      exact (mem_ae_dirac_iff hs).mpr ht
    · right
      exact (mem_ae_dirac_iff hs.compl).mpr ht
  have hsu : IsStrictlyUniformModel (e : Bool → Bool) μ (S : Bool → Bool) :=
    isStrictlyUniform_id.isStrictlyUniformModel_self hmp
  have hnot_se : ¬ IsStrictlyErgodic (S : Bool → Bool) := by
    rw [isStrictlyErgodic_iff_forall_isClosed]
    rintro ⟨_, ⟨_, hmin⟩, _⟩
    have hsingleton : ({true} : Set Bool) = Set.univ :=
      hmin {true} (isClosed_discrete {true}) ⟨true, rfl⟩ fun _ h ↦ h
    have hfalse : false ∈ ({true} : Set Bool) := hsingleton.symm ▸ mem_univ false
    simp at hfalse
  let Z := ↥({(0 : ℝ)} : Set ℝ)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_singleton
  have : BorelSpace Z := Subtype.borelSpace _
  have hZ_sub : Subsingleton Z := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  let z₀ : Z := ⟨0, rfl⟩
  let SZ : Z ≃ₜ Z := Homeomorph.refl Z
  let νZ : Measure Z := Measure.dirac z₀
  have hSZ_mp : MeasurePreserving (SZ : Z → Z) νZ νZ := MeasurePreserving.id νZ
  have hSZ_ue : IsUniquelyErgodic (SZ : Z → Z) := by
    refine ⟨νZ, ⟨hSZ_mp, inferInstance⟩, ?_⟩
    rintro ρ ⟨_, hρ_prob⟩
    have : IsProbabilityMeasure ρ := hρ_prob
    ext s _
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have huniv : s = Set.univ := Set.eq_univ_of_forall fun b ↦ Subsingleton.elim b a ▸ ha
      rw [huniv, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty, measure_empty]
  have hSZ_se : IsStrictlyErgodic (SZ : Z → Z) := by
    rw [isStrictlyErgodic_iff_forall_isClosed]
    refine ⟨SZ.continuous, ⟨⟨z₀⟩, fun K _ ⟨z, hz⟩ _ ↦ ?_⟩, hSZ_ue⟩
    ext w
    simp [Subsingleton.elim w z, hz]
  have hiso : IsFullMeasureIsomorphic (e : Bool → Bool) μ (SZ : Z → Z) νZ := by
    let X₀ : Set Bool := {true}
    let Y₀ : Set Z := Set.univ
    have hX₀_sub : Subsingleton X₀ := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    have hY₀_sub : Subsingleton Y₀ := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have hX₀_m : MeasurableSet X₀ := measurableSet_singleton true
    have hcompl : μ X₀ᶜ = 0 := by
      rw [Measure.dirac_apply' true hX₀_m.compl]
      simp [X₀]
    let eqv : X₀ ≃ᵐ Y₀ :=
      { toFun := fun _ ↦ ⟨z₀, trivial⟩
        invFun := fun _ ↦ ⟨true, rfl⟩
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        measurable_toFun := measurable_const
        measurable_invFun := measurable_const }
    refine ⟨X₀, Y₀, hX₀_m, .univ, hcompl, by simp [Y₀], fun _ h ↦ h, mapsTo_univ _ _, eqv, ?_,
      fun _ ↦ Subsingleton.elim _ _⟩
    refine ⟨eqv.measurable, ?_⟩
    ext s _
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha⟩ := hs
      have huniv : s = Set.univ := Set.eq_univ_of_forall fun b ↦ Subsingleton.elim b a ▸ ha
      rw [huniv, Measure.map_apply eqv.measurable .univ, preimage_univ,
        comap_subtype_coe_apply hX₀_m, comap_subtype_coe_apply .univ, image_univ, image_univ,
        Subtype.range_coe, Subtype.range_coe]
      simp [μ, νZ, X₀]
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty, measure_empty]
  exact ⟨hmp, herg, hsu, hnot_se,
    Z, inferInstance, inferInstance, inferInstance, inferInstance, SZ, hZ_sub,
    ⟨νZ, hSZ_mp, inferInstance, hiso⟩, hSZ_se⟩

/-- Unmarked standard Lean axioms finite non-ergodic realization of Hansel's theorem: on `Bool`
with uniform probability measure `((2 : ℝ≥0∞)⁻¹) • (Measure.dirac true + Measure.dirac false)`,
`Homeomorph.refl Bool` is measure-preserving and non-ergodic, yet is a strictly uniform compact
metric model of itself. -/
theorem isStrictlyUniformModel_id_uniformBool :
    let S : Bool ≃ₜ Bool := Homeomorph.refl Bool
    let e : Bool ≃ᵐ Bool := S.toMeasurableEquiv
    let μ : Measure Bool := ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac true + Measure.dirac false)
    IsProbabilityMeasure μ ∧ MeasurePreserving e μ μ ∧ ¬ Ergodic e μ ∧
      IsStrictlyUniformModel (e : Bool → Bool) μ (S : Bool → Bool) := by
  intro S e μ
  have huniv : μ Set.univ = 1 := by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ := ⟨huniv⟩
  have hmp : MeasurePreserving (e : Bool → Bool) μ μ := MeasurePreserving.id μ
  have hnot_erg : ¬ Ergodic (e : Bool → Bool) μ := fun herg ↦ by
    have hm := herg.ae_empty_or_univ (MeasurableSet.singleton true).nullMeasurableSet
      (Filter.EventuallyEqSet.rfl : (e : Bool → Bool) ⁻¹' {true} =ᵐ[μ] {true})
    have htrue : μ {true} = (2 : ℝ≥0∞)⁻¹ := by
      simp [μ, smul_apply, add_apply]
    rcases hm with h0 | h1
    · have hm0 : μ {true} = 0 := by simpa using measure_congr h0
      rw [htrue] at hm0
      exact (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0) hm0
    · have hm1 : μ {true} = μ Set.univ := measure_congr h1
      rw [measure_univ, htrue] at hm1
      exact (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 1) hm1
  have hsu : IsStrictlyUniformModel (e : Bool → Bool) μ (S : Bool → Bool) :=
    isStrictlyUniform_id.isStrictlyUniformModel_self hmp
  exact ⟨hprob, hmp, hnot_erg, hsu⟩

/-- **Sharpness of `Ergodic e μ` in the Jewett–Krieger Theorem**: if a measure-preserving map
`(X, μ, T)` is not ergodic, then it admits no uniquely ergodic model on any measurable space. -/
theorem not_exists_uniquelyErgodicModel_of_not_ergodic.{u, v} {X : Type u} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ) (hnot : ¬ Ergodic T μ) :
    ¬ ∃ (Y : Type v) (_ : MeasurableSpace Y) (S : Y → Y), IsUniquelyErgodicModel T μ S := by
  rintro ⟨Y, _, S, hS⟩
  exact hnot (IsTopologicalModel.ergodic_of_isUniquelyErgodicModel hT hS)

/-- **Concrete sharpness witness for `Ergodic e μ` in Jewett–Krieger**: there exists an infinite
standard Borel probability space `(X, μ)` and a measure-preserving measurable equivalence
`e : X ≃ᵐ X` satisfying every hypothesis of `jewettKrieger_exists_strictlyErgodicModel` except
`Ergodic e μ` for which no compact metric Borel strictly ergodic model exists. -/
theorem exists_measurePreserving_not_exists_strictlyErgodicModel.{v} :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (e : X ≃ᵐ X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      Infinite X ∧ MeasurePreserving e μ μ ∧
        ¬ ∃ (Y : Type v) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
          (_ : BorelSpace Y) (S : Y ≃ₜ Y),
          IsStrictlyErgodicModel (e : X → X) μ (S : Y → Y) := by
  obtain ⟨hmp, hnot_erg, _⟩ := isStrictlyUniformModel_refl_addCircle_unit
  have hinf : Infinite (AddCircle (1 : ℝ)) := by
    refine Infinite.of_injective (fun n : ℕ ↦ (↑((1 : ℝ) / (n + 2)) : AddCircle (1 : ℝ)))
      fun m n hmn ↦ ?_
    have hm : (1 : ℝ) / (m + 2) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hn : (1 : ℝ) / (n + 2) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have heq : (1 : ℝ) / (m + 2) = (1 : ℝ) / (n + 2) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hm hn).mp hmn
    have hm0 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hn0 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hmn_real : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have := congrArg (fun z : ℝ ↦ z⁻¹) heq
      simpa using this
    exact Nat.cast_injective (R := ℝ) (by linarith)
  refine ⟨AddCircle (1 : ℝ), inferInstance, inferInstance,
    (Homeomorph.refl (AddCircle (1 : ℝ))).toMeasurableEquiv, AddCircle.haarAddCircle,
    inferInstance, hinf, hmp, ?_⟩
  rintro ⟨Y, _, _, _, _, S, hS⟩
  exact not_exists_uniquelyErgodicModel_of_not_ergodic hmp hnot_erg
    ⟨Y, inferInstance, S, hS.isUniquelyErgodicModel⟩

/-- **Sharpness of `MeasurePreserving e μ μ` in Jewett–Krieger and Hansel**: if a measurable map
`T : X → X` does not preserve `μ`, then it admits no topological model on any measurable space. -/
theorem not_exists_topologicalModel_of_not_measurePreserving.{u, v} {X : Type u}
    [MeasurableSpace X] {T : X → X} {μ : Measure X} (hT : Measurable T)
    (hnot : ¬ MeasurePreserving T μ μ) :
    ¬ ∃ (Y : Type v) (_ : MeasurableSpace Y) (S : Y → Y), IsTopologicalModel T μ S := by
  rintro ⟨Y, _, S, hS⟩
  exact hnot (hS.measurePreserving_of_measurable hT)

/-- **Concrete sharpness witness for `MeasurePreserving e μ μ` in Hansel's Theorem**: there exists
a standard Borel probability space `(X, μ)` and a bimeasurable bijection `e : X ≃ᵐ X` satisfying
every binder of `hansel_exists_strictlyUniformModel` except `MeasurePreserving e μ μ` for which no
topological model (hence no uniform or strictly uniform model) exists. -/
theorem exists_not_measurePreserving_not_exists_topologicalModel.{v} :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (e : X ≃ᵐ X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ),
      ¬ MeasurePreserving e μ μ ∧
        ¬ ∃ (Y : Type v) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
          (_ : BorelSpace Y) (S : Y ≃ₜ Y),
          IsTopologicalModel (e : X → X) μ (S : Y → Y) := by
  let e : Bool ≃ᵐ Bool :=
    { toFun := not
      invFun := not
      left_inv := Bool.not_not
      right_inv := Bool.not_not
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  let μ : Measure Bool := Measure.dirac true
  have hnot_mp : ¬ MeasurePreserving e μ μ := fun hmp ↦ by
    have hpre := hmp.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet
    have hleft : μ (e ⁻¹' {true}) = 0 := by
      have heq : (e ⁻¹' ({true} : Set Bool)) = {false} := by
        ext b
        cases b <;> simp [e]
      rw [heq, Measure.dirac_apply' true (MeasurableSet.singleton false)]
      simp
    have hright : μ {true} = 1 := by
      rw [Measure.dirac_apply' true (MeasurableSet.singleton true)]
      simp
    rw [hleft] at hpre
    exact zero_ne_one (hpre.trans hright)
  refine ⟨Bool, inferInstance, inferInstance, e, μ, inferInstance, hnot_mp, ?_⟩
  rintro ⟨Y, _, _, _, _, S, hS⟩
  exact not_exists_topologicalModel_of_not_measurePreserving e.measurable hnot_mp
    ⟨Y, inferInstance, S, hS⟩

/-- **Sharpness of invertibility (`e : X ≃ᵐ X`) in Jewett–Krieger and Hansel (injective form)**:
the continuous probability-preserving ergodic circle-doubling endomorphism `t ↦ 2 • t` on the
standard Borel probability space `(UnitAddCircle, AddCircle.haarAddCircle)` admits no injective
topological model on any measurable space. -/
theorem not_exists_injective_topologicalModel_two_nsmul_unitAddCircle.{v} :
    MeasurePreserving (fun t : UnitAddCircle ↦ 2 • t)
        AddCircle.haarAddCircle AddCircle.haarAddCircle ∧
      Ergodic (fun t : UnitAddCircle ↦ 2 • t) AddCircle.haarAddCircle ∧
      ¬ ∃ (Y : Type v) (_ : MeasurableSpace Y) (S : Y → Y),
          Function.Injective S ∧
            IsTopologicalModel (fun t : UnitAddCircle ↦ 2 • t) AddCircle.haarAddCircle S := by
  have hmp : MeasurePreserving (fun t : UnitAddCircle ↦ 2 • t)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    Dynamics.measurePreserving_two_nsmul_unitAddCircle
  have hhaar_eq : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)), ENNReal.ofReal_one, one_smul]
  have herg : Ergodic (fun t : UnitAddCircle ↦ 2 • t) AddCircle.haarAddCircle := by
    rw [hhaar_eq]
    exact AddCircle.ergodic_nsmul one_lt_two
  refine ⟨hmp, herg, ?_⟩
  rintro ⟨Y, _, S, hS_inj, _, _, _, X₀, Y₀, _, _, hX₀_null, _, hTX₀, hSY₀, e, _, hconj⟩
  let half : UnitAddCircle := ↑((1 : ℝ) / 2)
  have hhalf_ne : half ≠ 0 := by
    intro h0
    have hmem : (1 : ℝ) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact absurd ((AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h0) (by norm_num)
  have htwo_half : (2 : ℕ) • half = 0 := by
    change 2 • (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)) = 0
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have hrot_null : AddCircle.haarAddCircle ((half + ·) ⁻¹' X₀)ᶜ = 0 := by
    change AddCircle.haarAddCircle ((half + ·) ⁻¹' X₀ᶜ) = 0
    rw [(measurePreserving_add_left AddCircle.haarAddCircle half).measure_preimage
      (NullMeasurableSet.of_null hX₀_null), hX₀_null]
  have hinter_null : AddCircle.haarAddCircle (X₀ ∩ ((half + ·) ⁻¹' X₀))ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null hX₀_null hrot_null
  have hinter_ne : (X₀ ∩ ((half + ·) ⁻¹' X₀)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, compl_empty, measure_univ] at hinter_null
    exact one_ne_zero hinter_null
  rcases hinter_ne with ⟨x, hx₁, hx₂⟩
  have hx₂' : half + x ∈ X₀ := hx₂
  have hTx_eq : (2 : ℕ) • (half + x) = (2 : ℕ) • x := by
    rw [smul_add, htwo_half, zero_add]
  let a : X₀ := ⟨x, hx₁⟩
  let b : X₀ := ⟨half + x, hx₂'⟩
  have hTa : hTX₀.restrict (fun t : UnitAddCircle ↦ 2 • t) X₀ X₀ b =
      hTX₀.restrict (fun t : UnitAddCircle ↦ 2 • t) X₀ X₀ a := Subtype.ext hTx_eq
  have hSe : hSY₀.restrict S Y₀ Y₀ (e b) = hSY₀.restrict S Y₀ Y₀ (e a) := by
    rw [← hconj b, hTa, hconj a]
  have heb_ea : e b = e a := Subtype.ext (hS_inj (congrArg Subtype.val hSe))
  have hba : b = a := e.injective heb_ea
  have heq : half + x = 0 + x := (congrArg Subtype.val hba).trans (zero_add x).symm
  exact hhalf_ne (add_right_cancel heq)

/-- **Sharpness of invertibility (`e : X ≃ᵐ X`) in Jewett–Krieger and Hansel**: the continuous
probability-preserving ergodic circle-doubling endomorphism `t ↦ 2 • t` on the standard Borel
probability space `(UnitAddCircle, AddCircle.haarAddCircle)` admits no homeomorphic topological
model. -/
theorem not_exists_homeomorph_topologicalModel_two_nsmul_unitAddCircle.{v} :
    MeasurePreserving (fun t : UnitAddCircle ↦ 2 • t)
        AddCircle.haarAddCircle AddCircle.haarAddCircle ∧
      Ergodic (fun t : UnitAddCircle ↦ 2 • t) AddCircle.haarAddCircle ∧
      ¬ ∃ (Y : Type v) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
          (_ : BorelSpace Y) (S : Y ≃ₜ Y),
          IsTopologicalModel (fun t : UnitAddCircle ↦ 2 • t) AddCircle.haarAddCircle
            (S : Y → Y) := by
  obtain ⟨hmp, herg, hnot⟩ :=
    not_exists_injective_topologicalModel_two_nsmul_unitAddCircle.{v}
  refine ⟨hmp, herg, ?_⟩
  rintro ⟨Y, _, _, _, _, S, hS⟩
  exact hnot ⟨Y, inferInstance, S, S.injective, hS⟩

end StandardLeanAxiomsWitnesses

end PaperLib.MeasureTheory

end
