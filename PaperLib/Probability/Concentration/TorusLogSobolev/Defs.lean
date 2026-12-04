/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Basic
public import PaperLib.Geometry.Riemannian.FlatTorus
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Haar Measure, Smoothness, Differential Calculus, and Green Identities on the Euclidean Torus

This module establishes the canonical Haar probability measure, smoothness predicate, first- and
second-order differential operators, geodesic Lipschitz / Kantorovich–Rubinstein transport bounds,
and integration-by-parts identities on the $d$-dimensional Euclidean quotient torus
`Dynamics.EuclideanTorus d` ($\mathbb{T}^d = E_d / \Lambda_d$):

1. **Canonical Haar probability measure `euclideanTorusHaar`**: pushforward of Haar `volume` on
   `UnitAddTorus (Fin d)` along `(Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm`, with
   additive equivariance, translation and negation invariance, Dirac collapse in dimension `0`, and
   reduction to the unit-cube integral over `{x | ∀ i, x.ofLp i ∈ Set.Ioc 0 1}`.
2. **Smoothness and differential calculus**: `IsTorusContDiff`, `torusGrad`, `torusDiv`, and
   `euclideanTorusLaplacian` via periodic lifts to `EuclideanSpace ℝ (Fin d)`, together with
   algebraic and chain rules, the exact geodesic Lipschitz theorem
   `lipschitzWith_of_isTorusContDiff_norm_torusGrad_le`, Kantorovich–Rubinstein expectation bounds
   `abs_integral_sub_integral_le_mul_wassersteinEDist_one`, and the divergence theorem and Green's
   identities against `euclideanTorusHaar d`.

## Main declarations

* `PaperLib.ProbabilityTheory.euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.euclideanTorusHaar_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.measurePreserving_euclideanTorusHomeomorphUnitAddTorus`,
  `PaperLib.ProbabilityTheory.measurePreserving_symm_euclideanTorusHomeomorphUnitAddTorus`,
  `PaperLib.ProbabilityTheory.euclideanTorusHomeomorphUnitAddTorus_zero`,
  `PaperLib.ProbabilityTheory.euclideanTorusHomeomorphUnitAddTorus_add`,
  `PaperLib.ProbabilityTheory.euclideanTorusHomeomorphUnitAddTorus_neg`,
  `PaperLib.ProbabilityTheory.map_add_right_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.map_add_left_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.map_neg_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.integral_add_right_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.integral_neg_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.euclideanTorusHaar_zero`,
  `PaperLib.ProbabilityTheory.measurePreserving_euclideanTorusMk_Ioc`,
  `PaperLib.ProbabilityTheory.integral_euclideanTorusHaar_eq_setIntegral_Ioc`.
* `PaperLib.ProbabilityTheory.IsTorusContDiff`, `PaperLib.ProbabilityTheory.isTorusContDiff_def`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_iff`,
  `PaperLib.ProbabilityTheory.IsTorusContDiff.of_le`,
  `PaperLib.ProbabilityTheory.IsTorusContDiff.continuous`,
  `PaperLib.ProbabilityTheory.IsTorusContDiff.integrable_euclideanTorusHaar`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_iff_contMDiff_unitAddTorus`.
* `PaperLib.ProbabilityTheory.torusGrad`, `PaperLib.ProbabilityTheory.torusGrad_mk`,
  `PaperLib.ProbabilityTheory.isTorusContDiff_torusGrad`,
  `PaperLib.ProbabilityTheory.continuous_torusGrad`,
  `PaperLib.ProbabilityTheory.lipschitzWith_of_isTorusContDiff_norm_torusGrad_le`,
  `PaperLib.ProbabilityTheory.abs_sub_le_norm_torusGrad_mul_dist`,
  `PaperLib.ProbabilityTheory.ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one_torus`,
  `PaperLib.ProbabilityTheory.abs_integral_sub_integral_le_mul_wassersteinEDist_one`.
* `PaperLib.ProbabilityTheory.torusDiv`, `PaperLib.ProbabilityTheory.euclideanTorusLaplacian`,
  `PaperLib.ProbabilityTheory.euclideanTorusLaplacian_eq_torusDiv_torusGrad`,
  `PaperLib.ProbabilityTheory.torusDiv_smul`,
  `PaperLib.ProbabilityTheory.integral_torusDiv_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_euclideanTorusLaplacian_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_mul_torusDiv_eq_neg_integral_inner_torusGrad`,
  `PaperLib.ProbabilityTheory.integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad`,
  `PaperLib.ProbabilityTheory.integral_mul_euclideanTorusLaplacian_comm`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient Manifold NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Haar probability measure on `Dynamics.EuclideanTorus d` -/

section HaarMeasure

/-- Canonical Haar probability measure on `Dynamics.EuclideanTorus d`, obtained by pushing forward
Haar `volume` on `UnitAddTorus (Fin d)` along
`(Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm`. -/
@[expose] def euclideanTorusHaar (d : ℕ) : Measure (Dynamics.EuclideanTorus d) :=
  (volume : Measure (UnitAddTorus (Fin d))).map
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.euclideanTorusHaar`. -/
lemma euclideanTorusHaar_def (d : ℕ) :
    euclideanTorusHaar d =
      (volume : Measure (UnitAddTorus (Fin d))).map
        (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm := rfl

private instance instIsProbabilityMeasureVolumeUnitAddTorus (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
  have h1 : (volume : Measure UnitAddCircle) Set.univ = 1 := by simp
  have hpi : (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 := by
    rw [show (Set.univ : Set (UnitAddTorus (Fin d))) = Set.univ.pi fun _ ↦ Set.univ by
        ext; simp,
      MeasureTheory.volume_pi_pi]
    simp [h1]
  exact ⟨hpi⟩

/-- `PaperLib.ProbabilityTheory.euclideanTorusHaar d` is a probability measure. -/
instance isProbabilityMeasure_euclideanTorusHaar (d : ℕ) :
    IsProbabilityMeasure (euclideanTorusHaar d) :=
  ⟨by
    rw [euclideanTorusHaar_def, Measure.map_apply
      (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm.continuous.measurable .univ,
      preimage_univ, measure_univ]⟩

/-- `Dynamics.euclideanTorusHomeomorphUnitAddTorus d` preserves `0`. -/
@[simp, grind =]
lemma euclideanTorusHomeomorphUnitAddTorus_zero (d : ℕ) :
    Dynamics.euclideanTorusHomeomorphUnitAddTorus d 0 = 0 := by
  rw [show (0 : Dynamics.EuclideanTorus d) = Dynamics.euclideanTorusMk d 0 from
    (map_zero (Dynamics.euclideanTorusMk d)).symm]
  ext i
  rw [Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk]
  simp

/-- `Dynamics.euclideanTorusHomeomorphUnitAddTorus d` is additive. -/
@[simp, grind =]
lemma euclideanTorusHomeomorphUnitAddTorus_add (d : ℕ) (z w : Dynamics.EuclideanTorus d) :
    Dynamics.euclideanTorusHomeomorphUnitAddTorus d (z + w) =
      Dynamics.euclideanTorusHomeomorphUnitAddTorus d z +
        Dynamics.euclideanTorusHomeomorphUnitAddTorus d w := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk d w
  rw [← map_add]
  ext i
  simp only [Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk, Pi.add_apply, PiLp.add_apply,
    AddCircle.coe_add]

/-- `Dynamics.euclideanTorusHomeomorphUnitAddTorus d` preserves negation. -/
@[simp, grind =]
lemma euclideanTorusHomeomorphUnitAddTorus_neg (d : ℕ) (z : Dynamics.EuclideanTorus d) :
    Dynamics.euclideanTorusHomeomorphUnitAddTorus d (-z) =
      -Dynamics.euclideanTorusHomeomorphUnitAddTorus d z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [← map_neg]
  ext i
  simp only [Dynamics.euclideanTorusHomeomorphUnitAddTorus_mk, Pi.neg_apply, PiLp.neg_apply,
    AddCircle.coe_neg]

/-- `Dynamics.euclideanTorusHomeomorphUnitAddTorus d` preserves subtraction. -/
@[simp, grind =]
lemma euclideanTorusHomeomorphUnitAddTorus_sub (d : ℕ) (z w : Dynamics.EuclideanTorus d) :
    Dynamics.euclideanTorusHomeomorphUnitAddTorus d (z - w) =
      Dynamics.euclideanTorusHomeomorphUnitAddTorus d z -
        Dynamics.euclideanTorusHomeomorphUnitAddTorus d w := by
  rw [sub_eq_add_neg, euclideanTorusHomeomorphUnitAddTorus_add,
    euclideanTorusHomeomorphUnitAddTorus_neg, ← sub_eq_add_neg]

private lemma euclideanTorusHomeomorphUnitAddTorus_symm_add (d : ℕ)
    (u v : UnitAddTorus (Fin d)) :
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm (u + v) =
      (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm u +
        (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm v :=
  (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).injective (by simp)

private lemma euclideanTorusHomeomorphUnitAddTorus_symm_neg (d : ℕ) (u : UnitAddTorus (Fin d)) :
    (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm (-u) =
      -(Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm u :=
  (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).injective (by simp)

/-- The inverse of `Dynamics.euclideanTorusHomeomorphUnitAddTorus d` is measure-preserving from
Haar `volume` on `UnitAddTorus (Fin d)` to `euclideanTorusHaar d`. -/
theorem measurePreserving_symm_euclideanTorusHomeomorphUnitAddTorus (d : ℕ) :
    MeasurePreserving (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm
      (volume : Measure (UnitAddTorus (Fin d))) (euclideanTorusHaar d) :=
  ⟨(Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm.continuous.measurable,
    (euclideanTorusHaar_def d).symm⟩

/-- `Dynamics.euclideanTorusHomeomorphUnitAddTorus d` is measure-preserving from
`euclideanTorusHaar d` to Haar `volume` on `UnitAddTorus (Fin d)`. -/
theorem measurePreserving_euclideanTorusHomeomorphUnitAddTorus (d : ℕ) :
    MeasurePreserving (Dynamics.euclideanTorusHomeomorphUnitAddTorus d)
      (euclideanTorusHaar d) (volume : Measure (UnitAddTorus (Fin d))) := by
  let e := (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm.toMeasurableEquiv
  exact (measurePreserving_symm_euclideanTorusHomeomorphUnitAddTorus d).symm e

private lemma measurePreserving_add_right_unitAddTorus (d : ℕ) (v : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun u : UnitAddTorus (Fin d) ↦ u + v)
      (volume : Measure (UnitAddTorus (Fin d))) (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [volume_pi]
  exact measurePreserving_pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    fun i ↦ measurePreserving_add_right (volume : Measure UnitAddCircle) (v i)

private lemma measurePreserving_neg_unitAddTorus (d : ℕ) :
    MeasurePreserving (Neg.neg : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
      (volume : Measure (UnitAddTorus (Fin d))) (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [volume_pi]
  exact measurePreserving_pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    fun _ ↦ Measure.measurePreserving_neg (volume : Measure UnitAddCircle)

/-- Right-translation invariance of `PaperLib.ProbabilityTheory.euclideanTorusHaar d`. -/
@[simp]
theorem map_add_right_euclideanTorusHaar (d : ℕ) (w : Dynamics.EuclideanTorus d) :
    (euclideanTorusHaar d).map (fun z ↦ z + w) = euclideanTorusHaar d := by
  let e := Dynamics.euclideanTorusHomeomorphUnitAddTorus d
  have h1 : (fun z ↦ z + w) ∘ ⇑e.symm =
      ⇑e.symm ∘ (fun u : UnitAddTorus (Fin d) ↦ u + e w) := by
    ext u
    simp [euclideanTorusHomeomorphUnitAddTorus_symm_add, e]
  rw [euclideanTorusHaar_def,
    Measure.map_map (by fun_prop) e.symm.continuous.measurable,
    h1, ← Measure.map_map e.symm.continuous.measurable (by fun_prop),
    (measurePreserving_add_right_unitAddTorus d (e w)).map_eq]

/-- Left-translation invariance of `PaperLib.ProbabilityTheory.euclideanTorusHaar d`. -/
@[simp]
theorem map_add_left_euclideanTorusHaar (d : ℕ) (w : Dynamics.EuclideanTorus d) :
    (euclideanTorusHaar d).map (fun z ↦ w + z) = euclideanTorusHaar d := by
  simpa only [add_comm w] using map_add_right_euclideanTorusHaar d w

/-- Negation invariance of `PaperLib.ProbabilityTheory.euclideanTorusHaar d`. -/
@[simp]
theorem map_neg_euclideanTorusHaar (d : ℕ) :
    (euclideanTorusHaar d).map Neg.neg = euclideanTorusHaar d := by
  let e := Dynamics.euclideanTorusHomeomorphUnitAddTorus d
  have h1 : Neg.neg ∘ ⇑e.symm =
      ⇑e.symm ∘ (Neg.neg : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) := by
    ext u
    exact (euclideanTorusHomeomorphUnitAddTorus_symm_neg d u).symm
  rw [euclideanTorusHaar_def,
    Measure.map_map continuous_neg.measurable e.symm.continuous.measurable, h1,
    ← Measure.map_map e.symm.continuous.measurable continuous_neg.measurable,
    (measurePreserving_neg_unitAddTorus d).map_eq]

/-- Right-translation invariance of integrals against
`PaperLib.ProbabilityTheory.euclideanTorusHaar d`. -/
theorem integral_add_right_euclideanTorusHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℕ) (f : Dynamics.EuclideanTorus d → E)
    (w : Dynamics.EuclideanTorus d) :
    ∫ z, f (z + w) ∂euclideanTorusHaar d = ∫ z, f z ∂euclideanTorusHaar d := by
  have mp : MeasurePreserving (fun z ↦ z + w) (euclideanTorusHaar d) (euclideanTorusHaar d) :=
    ⟨(continuous_id.add continuous_const).measurable, map_add_right_euclideanTorusHaar d w⟩
  exact mp.integral_comp' (f := (Homeomorph.addRight w).toMeasurableEquiv) f

/-- Negation invariance of integrals against `PaperLib.ProbabilityTheory.euclideanTorusHaar d`. -/
theorem integral_neg_euclideanTorusHaar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℕ) (f : Dynamics.EuclideanTorus d → E) :
    ∫ z, f (-z) ∂euclideanTorusHaar d = ∫ z, f z ∂euclideanTorusHaar d := by
  have mp : MeasurePreserving (Neg.neg : Dynamics.EuclideanTorus d → Dynamics.EuclideanTorus d)
      (euclideanTorusHaar d) (euclideanTorusHaar d) :=
    ⟨continuous_neg.measurable, map_neg_euclideanTorusHaar d⟩
  exact mp.integral_comp' (f := (Homeomorph.neg (Dynamics.EuclideanTorus d)).toMeasurableEquiv) f

/-- In dimension `0`, `PaperLib.ProbabilityTheory.euclideanTorusHaar 0` collapses to
`Measure.dirac 0`. -/
@[simp]
theorem euclideanTorusHaar_zero : euclideanTorusHaar 0 = Measure.dirac 0 := by
  refine Measure.ext fun s _ ↦ ?_
  by_cases h0 : (0 : Dynamics.EuclideanTorus 0) ∈ s
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      simpa [Subsingleton.elim z 0] using h0
    simp [hs]
  · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
      h0 (by simpa [Subsingleton.elim z 0] using hz)
    simp [hs]

/-- The canonical projection `Dynamics.euclideanTorusMk d` pushes Lebesgue measure restricted to
any shifted unit cube `{x | ∀ i, x.ofLp i ∈ Set.Ioc (m i) (m i + 1)}` forward to
`PaperLib.ProbabilityTheory.euclideanTorusHaar d`. -/
theorem measurePreserving_euclideanTorusMk_Ioc (d : ℕ) (m : Fin d → ℤ) :
    MeasurePreserving (Dynamics.euclideanTorusMk d)
      (volume.restrict
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)})
      (euclideanTorusHaar d) := by
  let e := Dynamics.euclideanTorusHomeomorphUnitAddTorus d
  let Q₀ : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x.ofLp i ∈ Ioc (0 : ℝ) 1}
  have h0 : MeasurePreserving (Dynamics.euclideanTorusMk d) (volume.restrict Q₀)
      (euclideanTorusHaar d) := by
    let Q₀' : Set (Fin d → ℝ) := {y | ∀ i, y i ∈ Ioc (0 : ℝ) 1}
    let proj : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y i ↦ (y i : UnitAddCircle)
    have hQ₀' : Q₀' = Set.univ.pi fun _ : Fin d ↦ Ioc (0 : ℝ) 1 := by ext y; simp [Q₀']
    have hQ₀'_meas : MeasurableSet Q₀' := by
      rw [hQ₀']
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hmp_pi : MeasurePreserving proj (volume.restrict Q₀')
        (volume : Measure (UnitAddTorus (Fin d))) := by
      have hrest : (volume : Measure (Fin d → ℝ)).restrict Q₀' =
          Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) := by
        rw [hQ₀', ← Measure.restrict_pi_pi]; rfl
      rw [hrest, volume_pi]
      exact measurePreserving_pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ioc 0 1))
        (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
        fun _ ↦ by simpa [zero_add] using UnitAddCircle.measurePreserving_mk 0
    have hmp_lp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp)
        (volume.restrict Q₀) (volume.restrict Q₀') := by
      have hpre : Q₀ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Q₀' := by
        ext x; simp [Q₀, Q₀']
      rw [hpre]
      exact (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hQ₀'_meas
    have hcomp : Dynamics.euclideanTorusMk d =
        ⇑e.symm ∘ proj ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) := by
      ext x
      exact (Dynamics.euclideanTorusHomeomorphUnitAddTorus_symm_coe d x.ofLp).symm
    rw [hcomp]
    exact ((measurePreserving_symm_euclideanTorusHomeomorphUnitAddTorus d).comp hmp_pi).comp hmp_lp
  let Qm : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i, x.ofLp i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)}
  have hQm_meas : MeasurableSet Qm := by
    have hpre : Qm = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        Set.univ.pi fun i ↦ Ioc (m i : ℝ) ((m i : ℝ) + 1) := by
      ext x; simp [Qm]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
  have hshift : MeasurePreserving (fun x ↦ x + Dynamics.euclideanIntCastHom d m)
      (volume.restrict Q₀) (volume.restrict Qm) := by
    have hpre : (fun x ↦ x + Dynamics.euclideanIntCastHom d m) ⁻¹' Qm = Q₀ := by
      ext x
      simp only [mem_preimage, Qm, mem_ofPred_eq, PiLp.add_apply, Q₀,
        Dynamics.euclideanIntCastHom_apply, mem_Ioc]
      exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume (Dynamics.euclideanIntCastHom d m)).restrict_preimage
      hQm_meas
  refine ⟨(Dynamics.continuous_euclideanTorusMk d).measurable, ?_⟩
  have hcomp_eq : Dynamics.euclideanTorusMk d ∘
      (fun x ↦ x + Dynamics.euclideanIntCastHom d m) = Dynamics.euclideanTorusMk d := by
    ext x
    simp only [Function.comp_apply, map_add]
    have hm0 : Dynamics.euclideanTorusMk d (Dynamics.euclideanIntCastHom d m) = 0 :=
      Dynamics.euclideanTorusMk_eq_iff.mpr
        (by simp [Dynamics.euclideanIntCastHom_mem_euclideanIntLattice d m])
    rw [hm0, add_zero]
  change Measure.map (Dynamics.euclideanTorusMk d) (volume.restrict Qm) = euclideanTorusHaar d
  rw [← hshift.map_eq, Measure.map_map (Dynamics.continuous_euclideanTorusMk d).measurable
    (by fun_prop), hcomp_eq, h0.map_eq]

/-- Integration against `PaperLib.ProbabilityTheory.euclideanTorusHaar d` reduces to
Lebesgue integration
over the unit cube `{x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Ioc 0 1}`. -/
theorem integral_euclideanTorusHaar_eq_setIntegral_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℕ) (f : Dynamics.EuclideanTorus d → E) :
    ∫ z, f z ∂euclideanTorusHaar d =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Ioc 0 1},
        f (Dynamics.euclideanTorusMk d x) := by
  let e := Dynamics.euclideanTorusHomeomorphUnitAddTorus d
  rw [← (measurePreserving_symm_euclideanTorusHomeomorphUnitAddTorus d).integral_comp'
    (f := e.symm.toMeasurableEquiv) f]
  have hsym_eq : (fun x : UnitAddTorus (Fin d) ↦ f (e.symm.toMeasurableEquiv x)) =
      fun y ↦ f (e.symm y) := rfl
  have hpre : ∫ y : UnitAddTorus (Fin d), f (e.symm y) =
      ∫ y : Fin d → ℝ in {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1},
        f (e.symm fun i ↦ (y i : UnitAddCircle)) := by
    have h1 := UnitAddTorus.integral_preimage (fun y ↦ f (e.symm y)) (0 : Fin d → ℝ)
    simp only [Pi.zero_apply, zero_add] at h1
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact h1
  have hcongr_rhs :
      ∫ y : Fin d → ℝ in {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1},
        f (e.symm fun i ↦ (y i : UnitAddCircle)) =
      ∫ y : Fin d → ℝ in {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1},
        f (Dynamics.euclideanTorusMk d (WithLp.toLp 2 y)) := by
    refine setIntegral_congr_fun
      ((MeasurableSet.univ_pi fun _ : Fin d ↦ measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).congr
        (show (Set.univ.pi fun _ : Fin d ↦ Ioc (0 : ℝ) 1) =
          {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} by ext y; simp))
      fun y _ ↦ ?_
    rw [Dynamics.euclideanTorusHomeomorphUnitAddTorus_symm_coe]
  have hset : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Ioc (0 : ℝ) 1} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} := by
    ext x
    simp
  rw [hsym_eq, hpre, hcongr_rhs, hset,
    ← (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun y : Fin d → ℝ ↦ f (Dynamics.euclideanTorusMk d (WithLp.toLp 2 y)))
      {y : Fin d → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1}]
  rfl

end HaarMeasure

/-! ### 2. Smoothness, gradient, divergence, Laplacian, and Green's identities -/

section SmoothnessAndCalculus

variable {d : ℕ}

/-- A function `f : Dynamics.EuclideanTorus d → E` is `C^k` (`k : ℕ∞ω`) if its periodic lift
`f ∘ Dynamics.euclideanTorusMk d` is `ContDiff ℝ k` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsTorusContDiff (k : ℕ∞ω) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E) : Prop :=
  ContDiff ℝ k (f ∘ Dynamics.euclideanTorusMk d)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsTorusContDiff`. -/
lemma isTorusContDiff_def (k : ℕ∞ω) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E) :
    IsTorusContDiff k f = ContDiff ℝ k (f ∘ Dynamics.euclideanTorusMk d) := rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsTorusContDiff` via the Euclidean lift. -/
lemma isTorusContDiff_iff (k : ℕ∞ω) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Dynamics.EuclideanTorus d → E) :
    IsTorusContDiff k f ↔ ContDiff ℝ k (f ∘ Dynamics.euclideanTorusMk d) := Iff.rfl

section BasicIsTorusContDiff

variable {k m : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Monotonicity of `IsTorusContDiff` in the regularity order. -/
theorem IsTorusContDiff.of_le {f : Dynamics.EuclideanTorus d → E} (hf : IsTorusContDiff k f)
    (hm : m ≤ k) : IsTorusContDiff m f :=
  ContDiff.of_le hf hm

/-- Every `IsTorusContDiff k` function is continuous. -/
theorem IsTorusContDiff.continuous {f : Dynamics.EuclideanTorus d → E}
    (hf : IsTorusContDiff k f) : Continuous f := by
  refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
  have hc : Continuous (f ∘ Dynamics.euclideanTorusMk d) := ContDiff.continuous hf
  simpa only [Function.comp_def, Dynamics.euclideanTorusMk_apply] using hc

/-- Every `IsTorusContDiff k` function is integrable against `euclideanTorusHaar d`. -/
theorem IsTorusContDiff.integrable_euclideanTorusHaar {f : Dynamics.EuclideanTorus d → E}
    (hf : IsTorusContDiff k f) : Integrable f (euclideanTorusHaar d) :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Constant functions on `Dynamics.EuclideanTorus d` are `IsTorusContDiff k`. -/
@[simp]
theorem isTorusContDiff_const (k : ℕ∞ω) (c : E) :
    IsTorusContDiff k (fun _ : Dynamics.EuclideanTorus d ↦ c) :=
  contDiff_const

/-- Sum of `IsTorusContDiff k` functions is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.add {f g : Dynamics.EuclideanTorus d → E} (hf : IsTorusContDiff k f)
    (hg : IsTorusContDiff k g) : IsTorusContDiff k (fun z ↦ f z + g z) :=
  ContDiff.add hf hg

/-- Difference of `IsTorusContDiff k` functions is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.sub {f g : Dynamics.EuclideanTorus d → E} (hf : IsTorusContDiff k f)
    (hg : IsTorusContDiff k g) : IsTorusContDiff k (fun z ↦ f z - g z) :=
  ContDiff.sub hf hg

/-- Negation of an `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.neg {f : Dynamics.EuclideanTorus d → E} (hf : IsTorusContDiff k f) :
    IsTorusContDiff k (fun z ↦ -f z) :=
  ContDiff.neg hf

/-- Scalar product of `IsTorusContDiff k` functions is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.smul {c : Dynamics.EuclideanTorus d → ℝ} {f : Dynamics.EuclideanTorus d → E}
    (hc : IsTorusContDiff k c) (hf : IsTorusContDiff k f) :
    IsTorusContDiff k (fun z ↦ c z • f z) :=
  ContDiff.smul hc hf

/-- Constant scalar multiple of an `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.const_smul (c : ℝ) {f : Dynamics.EuclideanTorus d → E}
    (hf : IsTorusContDiff k f) : IsTorusContDiff k (fun z ↦ c • f z) :=
  contDiff_const.smul hf

/-- Product of real-valued `IsTorusContDiff k` functions is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.mul {f g : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f)
    (hg : IsTorusContDiff k g) : IsTorusContDiff k (fun z ↦ f z * g z) :=
  ContDiff.mul hf hg

/-- Natural-number power of a real-valued `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.pow {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f)
    (n : ℕ) : IsTorusContDiff k (fun z ↦ f z ^ n) :=
  ContDiff.pow hf n

/-- Exponential of a real-valued `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.exp {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f) :
    IsTorusContDiff k (fun z ↦ Real.exp (f z)) :=
  ContDiff.exp hf

/-- Logarithm of a strictly positive `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.log {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f)
    (hf0 : ∀ z, 0 < f z) : IsTorusContDiff k (fun z ↦ Real.log (f z)) :=
  ContDiff.log hf fun _ ↦ (hf0 _).ne'

/-- Square root of a strictly positive `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.sqrt {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f)
    (hf0 : ∀ z, 0 < f z) : IsTorusContDiff k (fun z ↦ Real.sqrt (f z)) :=
  ContDiff.sqrt hf fun _ ↦ (hf0 _).ne'

/-- Reciprocal of a nowhere-vanishing `IsTorusContDiff k` function is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.inv {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f)
    (hf0 : ∀ z, f z ≠ 0) : IsTorusContDiff k (fun z ↦ (f z)⁻¹) :=
  ContDiff.inv hf fun _ ↦ hf0 _

/-- Quotient of `IsTorusContDiff k` functions with nonzero denominator is `IsTorusContDiff k`. -/
theorem IsTorusContDiff.div {f g : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff k f)
    (hg : IsTorusContDiff k g) (hg0 : ∀ z, g z ≠ 0) :
    IsTorusContDiff k (fun z ↦ f z / g z) :=
  ContDiff.div hf hg fun _ ↦ hg0 _

/-- Right-translation invariance of `IsTorusContDiff k`. -/
theorem IsTorusContDiff.comp_add_right {f : Dynamics.EuclideanTorus d → E}
    (hf : IsTorusContDiff k f) (w : Dynamics.EuclideanTorus d) :
    IsTorusContDiff k (fun z ↦ f (z + w)) := by
  obtain ⟨a, rfl⟩ := Dynamics.surjective_euclideanTorusMk d w
  rw [isTorusContDiff_iff]
  have hfun : (fun z ↦ f (z + Dynamics.euclideanTorusMk d a)) ∘ Dynamics.euclideanTorusMk d =
      (f ∘ Dynamics.euclideanTorusMk d) ∘ (fun x ↦ x + a) := by
    ext x
    simp [map_add]
  rw [hfun]
  exact hf.comp (contDiff_id.add contDiff_const)

/-- Equivalence between `IsTorusContDiff k` on `Dynamics.EuclideanTorus d` and manifold `C^k`
regularity on `UnitAddTorus (Fin d)`. -/
theorem isTorusContDiff_iff_contMDiff_unitAddTorus {f : Dynamics.EuclideanTorus d → E} :
    IsTorusContDiff k f ↔
      ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ, E) k
        (f ∘ (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm) := by
  rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, isTorusContDiff_iff]
  have hcomp :
      (f ∘ (Dynamics.euclideanTorusHomeomorphUnitAddTorus d).symm) ∘ UnitAddTorus.ofEuclidean d =
        f ∘ Dynamics.euclideanTorusMk d := by
    ext x
    have hcoe : UnitAddTorus.ofEuclidean d x = fun i ↦ (x.ofLp i : UnitAddCircle) :=
      funext (UnitAddTorus.ofEuclidean_apply x)
    rw [Function.comp_apply, Function.comp_apply, hcoe,
      Dynamics.euclideanTorusHomeomorphUnitAddTorus_symm_coe]
    rfl
  rw [hcomp]

end BasicIsTorusContDiff

section TorusGrad

/-- The Euclidean gradient of a function `f : Dynamics.EuclideanTorus d → ℝ`, lifted at a
representative `Quotient.out z`. -/
@[expose] def torusGrad (f : Dynamics.EuclideanTorus d → ℝ) (z : Dynamics.EuclideanTorus d) :
    EuclideanSpace ℝ (Fin d) :=
  ∇ (f ∘ Dynamics.euclideanTorusMk d) (Quotient.out z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusGrad`. -/
lemma torusGrad_def (f : Dynamics.EuclideanTorus d → ℝ) (z : Dynamics.EuclideanTorus d) :
    torusGrad f z = ∇ (f ∘ Dynamics.euclideanTorusMk d) (Quotient.out z) := rfl

/-- Periodicity of `f ∘ Dynamics.euclideanTorusMk d` under lattice vectors in
`Dynamics.euclideanIntLattice d`. -/
theorem periodic_comp_euclideanTorusMk {E : Type*} (f : Dynamics.EuclideanTorus d → E)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ Dynamics.euclideanIntLattice d) :
    Function.Periodic (f ∘ Dynamics.euclideanTorusMk d) c := fun x ↦ by
  simp only [Function.comp_apply, map_add]
  have hc0 : Dynamics.euclideanTorusMk d c = 0 :=
    (Dynamics.euclideanTorusMk_eq_iff (x := c) (y := 0)).mpr (by simpa using hc)
  rw [hc0, add_zero]

private lemma quotientOut_sub_mem_euclideanIntLattice (x : EuclideanSpace ℝ (Fin d)) :
    Quotient.out (Dynamics.euclideanTorusMk d x) - x ∈ Dynamics.euclideanIntLattice d :=
  Dynamics.euclideanTorusMk_eq_iff.mp (Quotient.out_eq (Dynamics.euclideanTorusMk d x))

/-- Unconditional lift evaluation for `PaperLib.ProbabilityTheory.torusGrad`. -/
@[simp, grind =]
theorem torusGrad_mk (f : Dynamics.EuclideanTorus d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    torusGrad f (Dynamics.euclideanTorusMk d x) = ∇ (f ∘ Dynamics.euclideanTorusMk d) x := by
  let c := Quotient.out (Dynamics.euclideanTorusMk d x) - x
  have hper := (periodic_comp_euclideanTorusMk f
    (quotientOut_sub_mem_euclideanIntLattice x)).fderiv (𝕜 := ℝ)
  have hxc : x + c = Quotient.out (Dynamics.euclideanTorusMk d x) := by
    dsimp [c]; abel
  rw [torusGrad_def, ← hxc]
  change (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (f ∘ Dynamics.euclideanTorusMk d) (x + c)) =
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (f ∘ Dynamics.euclideanTorusMk d) x)
  rw [hper x]

/-- The gradient of a constant function vanishes. -/
@[simp]
theorem torusGrad_const (c : ℝ) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun _ ↦ c) z = 0 := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [torusGrad_mk]
  simp [Function.comp_def]

/-- Gradient of a sum of `C¹` torus functions. -/
theorem torusGrad_add {f g : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f)
    (hg : IsTorusContDiff 1 g) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ f w + g w) z = torusGrad f z + torusGrad g z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  exact TauCeti.gradient_add ((hf.differentiable one_ne_zero) x)
    ((hg.differentiable one_ne_zero) x)

/-- Gradient of a difference of `C¹` torus functions. -/
theorem torusGrad_sub {f g : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f)
    (hg : IsTorusContDiff 1 g) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ f w - g w) z = torusGrad f z - torusGrad g z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  exact TauCeti.gradient_sub ((hf.differentiable one_ne_zero) x)
    ((hg.differentiable one_ne_zero) x)

/-- Gradient of a negated torus function. -/
@[simp]
theorem torusGrad_neg (f : Dynamics.EuclideanTorus d → ℝ) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ -f w) z = -torusGrad f z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  exact TauCeti.gradient_neg

/-- Gradient of a scalar-multiplied torus function (`c • f`). -/
@[simp]
theorem torusGrad_smul (c : ℝ) (f : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) :
    torusGrad (c • f) z = c • torusGrad f z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  exact TauCeti.gradient_const_smul (f := f ∘ Dynamics.euclideanTorusMk d) (x := x) c

/-- Gradient of `w ↦ c * f w`. -/
theorem torusGrad_const_smul (c : ℝ) (f : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ c * f w) z = c • torusGrad f z :=
  torusGrad_smul c f z

/-- Product rule for `PaperLib.ProbabilityTheory.torusGrad`. -/
theorem torusGrad_mul {f g : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f)
    (hg : IsTorusContDiff 1 g) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ f w * g w) z = f z • torusGrad g z + g z • torusGrad f z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  have hf' := (hf.differentiable one_ne_zero x).hasGradientAt
  have hg' := (hg.differentiable one_ne_zero x).hasGradientAt
  have hmul : HasGradientAt (fun y ↦ (f ∘ Dynamics.euclideanTorusMk d) y *
      (g ∘ Dynamics.euclideanTorusMk d) y)
      ((f ∘ Dynamics.euclideanTorusMk d) x • ∇ (g ∘ Dynamics.euclideanTorusMk d) x +
        (g ∘ Dynamics.euclideanTorusMk d) x • ∇ (f ∘ Dynamics.euclideanTorusMk d) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := hf'.hasFDerivAt.mul hg'.hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext v
    simp
  exact hmul.gradient

/-- Chain rule for `torusGrad (exp ∘ f)`. -/
theorem torusGrad_exp {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f)
    (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ Real.exp (f w)) z = Real.exp (f z) • torusGrad f z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  exact ((Real.hasDerivAt_exp ((f ∘ Dynamics.euclideanTorusMk d) x)).comp_hasGradientAt
    ((hf.differentiable one_ne_zero x).hasGradientAt)).gradient

/-- Chain rule for `torusGrad (log ∘ f)` when `f` is nowhere zero. -/
theorem torusGrad_log {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f)
    (hf0 : ∀ w, f w ≠ 0) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ Real.log (f w)) z = (f z)⁻¹ • torusGrad f z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  exact ((Real.hasDerivAt_log (hf0 (Dynamics.euclideanTorusMk d x))).comp_hasGradientAt
    (g := f ∘ Dynamics.euclideanTorusMk d)
    ((hf.differentiable one_ne_zero x).hasGradientAt)).gradient

/-- Chain rule for `torusGrad (sqrt ∘ f)` when `f` is strictly positive. -/
theorem torusGrad_sqrt {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f)
    (hf0 : ∀ w, 0 < f w) (z : Dynamics.EuclideanTorus d) :
    torusGrad (fun w ↦ Real.sqrt (f w)) z = (2 * Real.sqrt (f z))⁻¹ • torusGrad f z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  simp only [torusGrad_mk]
  have h := ((Real.hasDerivAt_sqrt
    (hf0 (Dynamics.euclideanTorusMk d x)).ne').comp_hasGradientAt
    (g := f ∘ Dynamics.euclideanTorusMk d)
    ((hf.differentiable one_ne_zero x).hasGradientAt)).gradient
  simpa only [Function.comp_def, one_div] using h

/-- `torusGrad f` is `C^m` whenever `f` is `C^k` with `m + 1 ≤ k`. -/
theorem isTorusContDiff_torusGrad {m k : ℕ∞ω} {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff k f) (hmk : m + 1 ≤ k) : IsTorusContDiff m (torusGrad f) := by
  rw [isTorusContDiff_iff]
  have heq : torusGrad f ∘ Dynamics.euclideanTorusMk d = ∇ (f ∘ Dynamics.euclideanTorusMk d) :=
    funext (torusGrad_mk f)
  rw [heq]
  exact hf.gradient_right hmk

/-- `torusGrad f` is continuous whenever `f` is `IsTorusContDiff 1 f`. -/
theorem continuous_torusGrad {f : Dynamics.EuclideanTorus d → ℝ} (hf : IsTorusContDiff 1 f) :
    Continuous (torusGrad f) :=
  (isTorusContDiff_torusGrad hf (m := 0) (by simp)).continuous

/-- **Exact geodesic Lipschitz theorem on `Dynamics.EuclideanTorus d`**: if `f` is `C^1` and
`‖torusGrad f z‖ ≤ M` everywhere (`0 ≤ M`), then `f` is `M`-Lipschitz for the quotient geodesic
metric on `Dynamics.EuclideanTorus d`. -/
theorem lipschitzWith_of_isTorusContDiff_norm_torusGrad_le {f : Dynamics.EuclideanTorus d → ℝ}
    {M : ℝ} (hf : IsTorusContDiff 1 f) (hM : 0 ≤ M) (hgrad : ∀ z, ‖torusGrad f z‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ f := by
  let K : ℝ≥0 := ⟨M, hM⟩
  have hgf_lip : LipschitzWith K (f ∘ Dynamics.euclideanTorusMk d) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, ← TauCeti.norm_gradient_eq_norm_fderiv,
      ← torusGrad_mk f x]
    exact hgrad _
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  change dist (f z) (f w) ≤ M * dist z w
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε' : 0 < ε / (M + 1) := div_pos hε (by linarith)
  obtain ⟨v, hv_eq, hv_lt⟩ := QuotientAddGroup.norm_lt_iff.mp
    (by rw [← dist_eq_norm]; exact lt_add_of_pos_right (dist z w) hε')
  obtain ⟨y, rfl⟩ := Dynamics.surjective_euclideanTorusMk d w
  have hz_eq : Dynamics.euclideanTorusMk d (y + v) = z := by
    rw [map_add, Dynamics.euclideanTorusMk_apply d v, hv_eq, add_sub_cancel]
  rw [← hz_eq]
  have hstep := hgf_lip.dist_le_mul (y + v) y
  simp only [Function.comp_apply] at hstep
  rw [show (K : ℝ) = M from rfl, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hstep
  have hv_le : M * ‖v‖ ≤ M * (dist z (Dynamics.euclideanTorusMk d y) + ε / (M + 1)) :=
    mul_le_mul_of_nonneg_left hv_lt.le hM
  rw [← hz_eq] at hv_le
  have hM_eps : M * (ε / (M + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  rw [dist_eq_norm]
  linarith

/-- Pointwise Lipschitz oscillation bound from `‖torusGrad f z‖ ≤ M`. -/
theorem abs_sub_le_norm_torusGrad_mul_dist {f : Dynamics.EuclideanTorus d → ℝ} {M : ℝ}
    (hf : IsTorusContDiff 1 f) (hgrad : ∀ z, ‖torusGrad f z‖ ≤ M)
    (z w : Dynamics.EuclideanTorus d) :
    |f z - f w| ≤ M * dist z w := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgrad 0)
  have h := (lipschitzWith_of_isTorusContDiff_norm_torusGrad_le hf hM hgrad).dist_le_mul z w
  rw [Real.dist_eq] at h
  exact h

private lemma wassersteinEDist_one_ne_top_euclideanTorus
    {μ ν : Measure (Dynamics.EuclideanTorus d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ := by
  obtain ⟨D, hD⟩ := isCompact_univ.bddAbove_image
    (continuous_dist.continuousOn :
      ContinuousOn (fun p : Dynamics.EuclideanTorus d × Dynamics.EuclideanTorus d ↦
        dist p.1 p.2) Set.univ)
  have hπ : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod (μ := μ) (ν := ν)
  have hle : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (max D 0) := by
    refine (TauCeti.wassersteinEDist_le hπ 1).trans ?_
    refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal (max D 0)) (p := 1)
      (μ := μ.prod ν) measurable_edist.aestronglyMeasurable (.of_forall fun p ↦ ?_)).trans_eq ?_
    · rw [eNorm_eq_self, edist_dist]
      exact ENNReal.ofReal_le_ofReal ((hD ⟨p, mem_univ p, rfl⟩).trans (le_max_left _ _))
    · simp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Kantorovich–Rubinstein expectation-difference bound in `ℝ≥0∞` from a uniform gradient
bound `‖torusGrad f z‖ ≤ M`. -/
theorem ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one_torus
    {μ ν : Measure (Dynamics.EuclideanTorus d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Dynamics.EuclideanTorus d → ℝ} {M : ℝ} (hf : IsTorusContDiff 1 f)
    (hgrad : ∀ z, ‖torusGrad f z‖ ≤ M) :
    ENNReal.ofReal |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤
      ENNReal.ofReal M * TauCeti.wassersteinEDist 1 μ ν := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgrad 0)
  rcases hM.eq_or_lt with rfl | hMpos
  · have hconst : ∀ z, f z = f 0 := fun z ↦ by
      have h0 := abs_sub_le_norm_torusGrad_mul_dist hf hgrad z 0
      rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
      exact h0
    simp_rw [hconst]
    simp
  · have hLip1 : LipschitzWith 1 (fun z ↦ M⁻¹ * f z) := by
      refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hMpos)]
      calc M⁻¹ * |f z - f w| ≤ M⁻¹ * (M * dist z w) :=
            mul_le_mul_of_nonneg_left (abs_sub_le_norm_torusGrad_mul_dist hf hgrad z w)
              (inv_nonneg.mpr hMpos.le)
        _ = dist z w := inv_mul_cancel_left₀ hMpos.ne' _
    have hμ : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hν : Integrable f ν := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1
      (hμ.const_mul M⁻¹) (hν.const_mul M⁻¹)
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1.neg
      (hμ.const_mul M⁻¹).neg (hν.const_mul M⁻¹).neg
    simp only [integral_const_mul, Pi.neg_apply, integral_neg] at hpos hneg
    have hdiv : ENNReal.ofReal (|∫ z, f z ∂μ - ∫ z, f z ∂ν| / M) ≤
        TauCeti.wassersteinEDist 1 μ ν := by
      rcases le_total 0 (∫ z, f z ∂μ - ∫ z, f z ∂ν) with h | h
      · rw [abs_of_nonneg h, div_eq_inv_mul, mul_sub]
        exact hpos
      · rw [abs_of_nonpos h, div_eq_inv_mul, show -(∫ z, f z ∂μ - ∫ z, f z ∂ν) =
          -(∫ z, f z ∂μ) - -(∫ z, f z ∂ν) by ring, mul_sub]
        simpa [mul_neg] using hneg
    calc ENNReal.ofReal |∫ z, f z ∂μ - ∫ z, f z ∂ν|
        = ENNReal.ofReal M * ENNReal.ofReal (|∫ z, f z ∂μ - ∫ z, f z ∂ν| / M) := by
          rw [← ENNReal.ofReal_mul hMpos.le, mul_div_cancel₀ _ hMpos.ne']
      _ ≤ ENNReal.ofReal M * TauCeti.wassersteinEDist 1 μ ν := mul_le_mul_right hdiv _

/-- Kantorovich–Rubinstein expectation-difference bound in `ℝ` from a uniform gradient bound
`‖torusGrad f z‖ ≤ M`. -/
theorem abs_integral_sub_integral_le_mul_wassersteinEDist_one
    {μ ν : Measure (Dynamics.EuclideanTorus d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Dynamics.EuclideanTorus d → ℝ} {M : ℝ} (hf : IsTorusContDiff 1 f)
    (hgrad : ∀ z, ‖torusGrad f z‖ ≤ M) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ M * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgrad 0)
  have h :=
    ofReal_abs_integral_sub_integral_le_mul_wassersteinEDist_one_torus (μ := μ) (ν := ν) hf hgrad
  rw [← ENNReal.ofReal_toReal (wassersteinEDist_one_ne_top_euclideanTorus (μ := μ) (ν := ν)),
    ← ENNReal.ofReal_mul hM] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM ENNReal.toReal_nonneg)).mp h

end TorusGrad

section TorusDivAndLaplacian

/-- Divergence of a vector field `X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)`
via its periodic lift. -/
@[expose] def torusDiv (X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d))
    (z : Dynamics.EuclideanTorus d) : ℝ :=
  ∑ i : Fin d,
    (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) (Quotient.out z)
      (EuclideanSpace.single i 1)).ofLp i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.torusDiv`. -/
lemma torusDiv_def (X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d))
    (z : Dynamics.EuclideanTorus d) :
    torusDiv X z =
      ∑ i : Fin d,
        (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) (Quotient.out z)
          (EuclideanSpace.single i 1)).ofLp i := rfl

/-- Unconditional lift evaluation for `PaperLib.ProbabilityTheory.torusDiv`. -/
@[simp, grind =]
theorem torusDiv_mk (X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    torusDiv X (Dynamics.euclideanTorusMk d x) =
      ∑ i : Fin d,
        (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1)).ofLp i := by
  let c := Quotient.out (Dynamics.euclideanTorusMk d x) - x
  have hper := (periodic_comp_euclideanTorusMk X
    (quotientOut_sub_mem_euclideanIntLattice x)).fderiv (𝕜 := ℝ)
  have hxc : x + c = Quotient.out (Dynamics.euclideanTorusMk d x) := by dsimp [c]; abel
  rw [torusDiv_def, ← hxc, hper x]

/-- Laplacian of a scalar function `f : Dynamics.EuclideanTorus d → ℝ` via its periodic lift. -/
@[expose] def euclideanTorusLaplacian (f : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) : ℝ :=
  Δ (f ∘ Dynamics.euclideanTorusMk d) (Quotient.out z)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.euclideanTorusLaplacian`. -/
lemma euclideanTorusLaplacian_def (f : Dynamics.EuclideanTorus d → ℝ)
    (z : Dynamics.EuclideanTorus d) :
    euclideanTorusLaplacian f z = Δ (f ∘ Dynamics.euclideanTorusMk d) (Quotient.out z) := rfl

/-- Unconditional lift evaluation for `PaperLib.ProbabilityTheory.euclideanTorusLaplacian`. -/
@[simp, grind =]
theorem euclideanTorusLaplacian_mk (f : Dynamics.EuclideanTorus d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanTorusLaplacian f (Dynamics.euclideanTorusMk d x) =
      Δ (f ∘ Dynamics.euclideanTorusMk d) x := by
  let c := Quotient.out (Dynamics.euclideanTorusMk d x) - x
  have hper := periodic_comp_euclideanTorusMk f (quotientOut_sub_mem_euclideanIntLattice x)
  have hlap := congrFun (TauCeti.laplacian_comp_add_right (f ∘ Dynamics.euclideanTorusMk d) c) x
  have hfun : (fun y ↦ (f ∘ Dynamics.euclideanTorusMk d) (y + c)) =
      f ∘ Dynamics.euclideanTorusMk d := funext hper
  have hxc : x + c = Quotient.out (Dynamics.euclideanTorusMk d x) := by dsimp [c]; abel
  rw [hfun] at hlap
  rw [euclideanTorusLaplacian_def, ← hxc, ← hlap]

/-- On `C²` functions, `euclideanTorusLaplacian f = torusDiv (torusGrad f)`. -/
theorem euclideanTorusLaplacian_eq_torusDiv_torusGrad {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff 2 f) (z : Dynamics.EuclideanTorus d) :
    euclideanTorusLaplacian f z = torusDiv (torusGrad f) z := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [euclideanTorusLaplacian_mk, torusDiv_mk]
  have hfgrad : DifferentiableAt ℝ (fderiv ℝ (f ∘ Dynamics.euclideanTorusMk d)) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfgrad]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : EuclideanSpace.basisFun (Fin d) ℝ i = EuclideanSpace.single i 1 := by
    ext j; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hcomp : torusGrad f ∘ Dynamics.euclideanTorusMk d = ∇ (f ∘ Dynamics.euclideanTorusMk d) :=
    funext (torusGrad_mk f)
  have hproj_fun : (fun y ↦ fderiv ℝ (f ∘ Dynamics.euclideanTorusMk d) y
      (EuclideanSpace.single i 1)) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ (∇ (f ∘ Dynamics.euclideanTorusMk d)) := by
    ext y
    change fderiv ℝ (f ∘ Dynamics.euclideanTorusMk d) y (EuclideanSpace.single i 1) =
      (∇ (f ∘ Dynamics.euclideanTorusMk d) y).ofLp i
    rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hdiff_grad : DifferentiableAt ℝ (∇ (f ∘ Dynamics.euclideanTorusMk d)) x :=
    ((hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [hbi, hcomp, hproj_fun,
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff_grad.hasFDerivAt |>.fderiv]
  rfl

/-- Product rule for `torusDiv (φ • X)`. -/
theorem torusDiv_smul {φ : Dynamics.EuclideanTorus d → ℝ}
    {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hφ : IsTorusContDiff 1 φ) (hX : IsTorusContDiff 1 X) (z : Dynamics.EuclideanTorus d) :
    torusDiv (fun w ↦ φ w • X w) z =
      φ z * torusDiv X z + inner ℝ (torusGrad φ z) (X z) := by
  obtain ⟨x, rfl⟩ := Dynamics.surjective_euclideanTorusMk d z
  rw [torusDiv_mk, torusDiv_mk, torusGrad_mk]
  have hφd : DifferentiableAt ℝ (φ ∘ Dynamics.euclideanTorusMk d) x :=
    hφ.differentiable one_ne_zero x
  have hXd : DifferentiableAt ℝ (X ∘ Dynamics.euclideanTorusMk d) x :=
    hX.differentiable one_ne_zero x
  have hmul := fderiv_fun_smul hφd hXd
  have hterm : ∀ i : Fin d,
      (fderiv ℝ ((fun w ↦ φ w • X w) ∘ Dynamics.euclideanTorusMk d) x
        (EuclideanSpace.single i 1)).ofLp i =
      φ (Dynamics.euclideanTorusMk d x) *
          (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1)).ofLp i +
        (∇ (φ ∘ Dynamics.euclideanTorusMk d) x).ofLp i *
          (X (Dynamics.euclideanTorusMk d x)).ofLp i := fun i ↦ by
    change (fderiv ℝ (fun y ↦ (φ ∘ Dynamics.euclideanTorusMk d) y •
      (X ∘ Dynamics.euclideanTorusMk d) y) x (EuclideanSpace.single i 1)).ofLp i = _
    rw [hmul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Function.comp_apply]
    have hgrad_i : fderiv ℝ (φ ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1) =
        (∇ (φ ∘ Dynamics.euclideanTorusMk d) x).ofLp i := by
      rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [hgrad_i]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- `torusDiv X` is `C^m` whenever `X` is `C^k` with `m + 1 ≤ k`. -/
theorem isTorusContDiff_torusDiv {m k : ℕ∞ω}
    {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff k X) (hmk : m + 1 ≤ k) : IsTorusContDiff m (torusDiv X) := by
  rw [isTorusContDiff_iff]
  have heq : torusDiv X ∘ Dynamics.euclideanTorusMk d = fun x ↦
      ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i)
        (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1)) :=
    funext fun x ↦ by simp [torusDiv_mk]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hX.fderiv_right hmk).clm_apply contDiff_const)

/-- `euclideanTorusLaplacian f` is `C^m` whenever `f` is `C^k` with `m + 2 ≤ k`. -/
theorem isTorusContDiff_euclideanTorusLaplacian {m k : ℕ∞ω} {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff k f) (hmk : m + 2 ≤ k) :
    IsTorusContDiff m (euclideanTorusLaplacian f) := by
  rw [isTorusContDiff_iff]
  have heq : euclideanTorusLaplacian f ∘ Dynamics.euclideanTorusMk d =
      Δ (f ∘ Dynamics.euclideanTorusMk d) := funext (euclideanTorusLaplacian_mk f)
  rw [heq]
  exact hf.laplacian hmk

/-- `torusDiv X` is continuous whenever `X` is `C¹`. -/
theorem continuous_torusDiv {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff 1 X) : Continuous (torusDiv X) :=
  (isTorusContDiff_torusDiv hX (m := 0) (by simp)).continuous

/-- `euclideanTorusLaplacian f` is continuous whenever `f` is `C²`. -/
theorem continuous_euclideanTorusLaplacian {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff 2 f) : Continuous (euclideanTorusLaplacian f) :=
  (isTorusContDiff_euclideanTorusLaplacian hf (m := 0) (by simp)).continuous

private lemma integral_partial_periodic_unitCube {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g)
    (hper : ∀ m : Fin d → ℤ, Function.Periodic g (Dynamics.euclideanIntCastHom d m))
    (i : Fin d) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ j, x.ofLp j ∈ Ioc 0 1},
      fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
  let Φ : EuclideanSpace ℝ (Fin (k + 1)) ≃ᵐ ℝ × (Fin k → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans e
  have hmpΦ : MeasurePreserving Φ volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) i).comp
      (PiLp.volume_preserving_ofLp (Fin (k + 1)))
  let Q₁ : Set ℝ := Ioc 0 1
  let Q₂ : Set (Fin k → ℝ) := {y | ∀ j, y j ∈ Ioc 0 1}
  have hpre : {x : EuclideanSpace ℝ (Fin (k + 1)) | ∀ j, x.ofLp j ∈ Ioc 0 1} =
      Φ ⁻¹' (Q₁ ×ˢ Q₂) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, Q₁, Q₂, Φ, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_toLp_symm, e, MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun hx ↦ ⟨hx i, fun j ↦ hx _⟩, fun ⟨hi, hj⟩ j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; exact hi
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
      exact hj j'
  have hcongr_in : ∫ x in Φ ⁻¹' (Q₁ ×ˢ Q₂),
      fderiv ℝ g (Φ.symm (Φ x)) (EuclideanSpace.single i 1) =
      ∫ x in Φ ⁻¹' (Q₁ ×ˢ Q₂), fderiv ℝ g x (EuclideanSpace.single i 1) := by
    have hQ₂m : MeasurableSet Q₂ := by
      have hQ₂eq : Q₂ = Set.univ.pi fun _ : Fin k ↦ Ioc (0 : ℝ) 1 := by ext y; simp [Q₂]
      rw [hQ₂eq]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    refine setIntegral_congr_fun ((measurableSet_Ioc.prod hQ₂m).preimage Φ.measurable)
      fun x _ ↦ ?_
    rw [Φ.symm_apply_apply]
  rw [hpre, ← hcongr_in, hmpΦ.setIntegral_preimage_emb Φ.measurableEmbedding
    (fun p ↦ fderiv ℝ g (Φ.symm p) (EuclideanSpace.single i 1)) (Q₁ ×ˢ Q₂)]
  have hint_prod : IntegrableOn
      (fun p : (Fin k → ℝ) × ℝ ↦
        fderiv ℝ g (Φ.symm (p.2, p.1)) (EuclideanSpace.single i 1)) (Q₂ ×ˢ Q₁)
      ((volume : Measure (Fin k → ℝ)).prod (volume : Measure ℝ)) := by
    have hΦs : Continuous (fun p : (Fin k → ℝ) × ℝ ↦ Φ.symm (p.2, p.1)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
        change Continuous fun a : (Fin k → ℝ) × ℝ ↦ e.symm (a.2, a.1) j
        by_cases hij : j = i
        · subst hij
          have heq : (fun a : (Fin k → ℝ) × ℝ ↦ e.symm (a.2, a.1) j) = fun a ↦ a.2 :=
            funext fun a ↦ by simp [e]
          rw [heq]; exact continuous_snd
        · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
          have heq : (fun a : (Fin k → ℝ) × ℝ ↦ e.symm (a.2, a.1) (i.succAbove j')) =
              fun a ↦ a.1 j' := funext fun a ↦ by simp [e]
          rw [heq]; exact (continuous_apply j').comp continuous_fst)
    have hcont : Continuous fun p : (Fin k → ℝ) × ℝ ↦
        fderiv ℝ g (Φ.symm (p.2, p.1)) (EuclideanSpace.single i 1) :=
      ((hg.continuous_fderiv one_ne_zero).comp hΦs).clm_apply continuous_const
    have hcomp : IsCompact
        ((Set.univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
    refine (hcont.continuousOn.integrableOn_compact hcomp).mono_set ?_
    refine prod_mono (fun y hy j _ ↦ Ioc_subset_Icc_self (hy j)) Ioc_subset_Icc_self
  have hswap := setIntegral_prod_swap Q₂ Q₁
    (fun p : (Fin k → ℝ) × ℝ ↦ fderiv ℝ g (Φ.symm (p.2, p.1)) (EuclideanSpace.single i 1))
    (μ := (volume : Measure (Fin k → ℝ))) (ν := (volume : Measure ℝ))
  simp only [Prod.fst_swap, Prod.snd_swap, Prod.mk.eta] at hswap
  rw [hswap, setIntegral_prod _ hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  let γ : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun s ↦ Φ.symm (s, y)
  have hγ_eq : ∀ s : ℝ, γ s = WithLp.toLp 2 (Fin.insertNth i s y) := fun _ ↦ rfl
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (EuclideanSpace.single i 1) s := fun s ↦ by
    have hlin : γ = fun t ↦
        WithLp.toLp 2 (Fin.insertNth i 0 y) + t • EuclideanSpace.single i 1 := by
      ext t j
      rw [hγ_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
      by_cases hij : j = i
      · subst hij; simp
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hd : HasDerivAt
        (fun t : ℝ ↦ WithLp.toLp 2 (Fin.insertNth i 0 y) + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) s := by
      convert ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (WithLp.toLp 2 (Fin.insertNth i 0 y)) using 1 <;> simp
    rwa [hlin]
  have hcomp_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ s) (EuclideanSpace.single i 1)) s := fun s _ ↦
    (hg.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hcont_deriv : Continuous fun s ↦ fderiv ℝ g (γ s) (EuclideanSpace.single i 1) := by
    have hγc : Continuous γ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by
      change Continuous fun a : ℝ ↦ e.symm (a, y) j
      by_cases hij : j = i
      · subst hij
        have heq : (fun a : ℝ ↦ e.symm (a, y) j) = fun a ↦ a := funext fun a ↦ by simp [e]
        rw [heq]; exact continuous_id
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
        have heq : (fun a : ℝ ↦ e.symm (a, y) (i.succAbove j')) = fun _ ↦ y j' :=
          funext fun a ↦ by simp [e]
        rw [heq]; exact continuous_const)
    exact ((hg.continuous_fderiv one_ne_zero).comp hγc).clm_apply continuous_const
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change ∫ s in (0 : ℝ)..1, fderiv ℝ g (γ s) (EuclideanSpace.single i 1) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hcomp_deriv s (by rwa [Set.uIcc_of_le zero_le_one] at hs))
    (hcont_deriv.intervalIntegrable 0 1)]
  have h10 : γ 1 = γ 0 + Dynamics.euclideanIntCastHom (k + 1) (Pi.single i 1) := by
    ext j
    rw [hγ_eq, hγ_eq]
    simp only [PiLp.add_apply, Dynamics.euclideanIntCastHom_apply]
    by_cases hij : j = i
    · subst hij; simp
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
      simp [Fin.insertNth_apply_succAbove]
  rw [h10, hper (Pi.single i 1) (γ 0), sub_self]

/-- **Divergence theorem on `Dynamics.EuclideanTorus d`** against `euclideanTorusHaar d`. -/
theorem integral_torusDiv_eq_zero {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hX : IsTorusContDiff 1 X) :
    ∫ z, torusDiv X z ∂euclideanTorusHaar d = 0 := by
  rw [integral_euclideanTorusHaar_eq_setIntegral_Ioc]
  simp_rw [torusDiv_mk]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1)).ofLp i)
        {x | ∀ j, x.ofLp j ∈ Ioc 0 1} volume := fun i _ ↦ by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1)).ofLp i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((hX.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ j, x.ofLp j ∈ Icc 0 1} := by
      have him : {x : EuclideanSpace ℝ (Fin d) | ∀ j, x.ofLp j ∈ Icc (0 : ℝ) 1} =
          (EuclideanSpace.equiv (Fin d) ℝ).symm '' (Set.univ.pi fun _ ↦ Icc 0 1) := by
        ext x
        simp only [mem_ofPred_eq, mem_image, mem_univ_pi]
        exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
      rw [him]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set
      fun x hx j ↦ Ioc_subset_Icc_self (hx j)
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hgi : ContDiff ℝ 1 fun x ↦ ((X ∘ Dynamics.euclideanTorusMk d) x).ofLp i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hX
  have hper : ∀ m : Fin d → ℤ, Function.Periodic
      (fun x ↦ ((X ∘ Dynamics.euclideanTorusMk d) x).ofLp i)
      (Dynamics.euclideanIntCastHom d m) := fun m x ↦ by
    have h := periodic_comp_euclideanTorusMk X
      (Dynamics.euclideanIntCastHom_mem_euclideanIntLattice d m) x
    exact congrArg (fun v ↦ v.ofLp i) h
  have hfd : ∀ x, fderiv ℝ (fun y ↦ ((X ∘ Dynamics.euclideanTorusMk d) y).ofLp i) x
      (EuclideanSpace.single i 1) =
      (fderiv ℝ (X ∘ Dynamics.euclideanTorusMk d) x (EuclideanSpace.single i 1)).ofLp i :=
    fun x ↦ by
      have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hX.differentiable one_ne_zero x).hasFDerivAt
      exact congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hd.fderiv
  simp_rw [← hfd]
  exact integral_partial_periodic_unitCube hgi hper i

/-- **Integration by parts for `torusDiv`** against `euclideanTorusHaar d`. -/
theorem integral_mul_torusDiv_eq_neg_integral_inner_torusGrad
    {f : Dynamics.EuclideanTorus d → ℝ}
    {X : Dynamics.EuclideanTorus d → EuclideanSpace ℝ (Fin d)}
    (hf : IsTorusContDiff 1 f) (hX : IsTorusContDiff 1 X) :
    ∫ z, f z * torusDiv X z ∂euclideanTorusHaar d =
      -∫ z, inner ℝ (torusGrad f z) (X z) ∂euclideanTorusHaar d := by
  have hint1 : Integrable (fun z ↦ f z * torusDiv X z) (euclideanTorusHaar d) :=
    (hf.continuous.mul (continuous_torusDiv hX)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint2 : Integrable (fun z ↦ inner ℝ (torusGrad f z) (X z)) (euclideanTorusHaar d) :=
    ((continuous_torusGrad hf).inner hX.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h0 := integral_torusDiv_eq_zero (hf.smul hX)
  simp_rw [torusDiv_smul hf hX] at h0
  rw [integral_add hint1 hint2] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The Laplacian of a `C²` function on `Dynamics.EuclideanTorus d` has `euclideanTorusHaar d`
integral `0`. -/
theorem integral_euclideanTorusLaplacian_eq_zero {f : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff 2 f) :
    ∫ z, euclideanTorusLaplacian f z ∂euclideanTorusHaar d = 0 := by
  simp_rw [euclideanTorusLaplacian_eq_torusDiv_torusGrad hf]
  exact integral_torusDiv_eq_zero (isTorusContDiff_torusGrad hf (m := 1) (by norm_num))

/-- **Green's first identity on `Dynamics.EuclideanTorus d`** against `euclideanTorusHaar d`. -/
theorem integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad
    {f g : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff 1 f) (hg : IsTorusContDiff 2 g) :
    ∫ z, f z * euclideanTorusLaplacian g z ∂euclideanTorusHaar d =
      -∫ z, inner ℝ (torusGrad f z) (torusGrad g z) ∂euclideanTorusHaar d := by
  simp_rw [euclideanTorusLaplacian_eq_torusDiv_torusGrad hg]
  exact integral_mul_torusDiv_eq_neg_integral_inner_torusGrad hf
    (isTorusContDiff_torusGrad hg (m := 1) (by norm_num))

/-- **Green's second identity on `Dynamics.EuclideanTorus d`** against `euclideanTorusHaar d`. -/
theorem integral_mul_euclideanTorusLaplacian_comm {f g : Dynamics.EuclideanTorus d → ℝ}
    (hf : IsTorusContDiff 2 f) (hg : IsTorusContDiff 2 g) :
    ∫ z, f z * euclideanTorusLaplacian g z ∂euclideanTorusHaar d =
      ∫ z, euclideanTorusLaplacian f z * g z ∂euclideanTorusHaar d := by
  rw [integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad
    (hf.of_le (by norm_num)) hg]
  have h2 :=
    integral_mul_euclideanTorusLaplacian_eq_neg_integral_inner_torusGrad (hg.of_le (by norm_num)) hf
  simp_rw [mul_comm (euclideanTorusLaplacian f _), real_inner_comm (torusGrad g _)]
  linarith

end TorusDivAndLaplacian

end SmoothnessAndCalculus

end PaperLib.ProbabilityTheory
