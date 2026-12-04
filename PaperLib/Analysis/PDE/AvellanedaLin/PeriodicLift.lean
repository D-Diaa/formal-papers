/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.DivergenceFree
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Periodic Torus Projection, Sobolev Lifting, and Shift-Uniform Averaging

This module provides the periodic-to-Euclidean pullback, Sobolev lifting, and averaging bridge
needed for the Avellaneda–Lin uniform interior Lipschitz estimate:

1. Coordinatewise torus projection `torusProj`, periodic descent `descendPeriodic`, scaled-cube
   tiling, and the bounded linear fast pullback operator `pullbackL2 : L²(𝕋^d; F) →L[ℝ] L²(Ω; F)`
   with shift-uniform norm bounds.
2. Lifting of periodic Sobolev functions `u ∈ H¹_per(𝕋^d)` to `W^{1,2}(Ω)` via symmetric finite
   Fourier truncations (`liftPeriodicSobolev`), with almost-everywhere value and gradient formulas.
3. The shift-uniform periodic Riemann–Lebesgue lemma (`tendsto_integral_pullback_inner`) for
   `L²(𝕋^d; ℝ^d)` fields paired against `L²(Ω; ℝ^d)` test fields as `ε_k → 0⁺` with arbitrary
   shifts `z_k`.

## Main definitions

* `PaperLib.AvellanedaLin.torusProj`: quotient projection `ℝ^d → UnitAddTorus (Fin d)`.
* `PaperLib.AvellanedaLin.descendPeriodic`: descent of a `ℤ^d`-periodic map to `UnitAddTorus`.
* `PaperLib.AvellanedaLin.pullbackL2`: bounded linear fast pullback `L²(𝕋^d; F) →L[ℝ] L²(Ω; F)`.
* `PaperLib.AvellanedaLin.liftPeriodicSobolev`: Sobolev lift `H¹_per(𝕋^d) → W^{1,2}(Ω)`.

## Main results

* `PaperLib.AvellanedaLin.pullbackL2_apply_ae`,
  `PaperLib.AvellanedaLin.norm_pullbackL2_le_of_subset_ball`: pointwise formula and shift-uniform
  `L²` bound for `pullbackL2`.
* `PaperLib.AvellanedaLin.value_liftPeriodicSobolev_ae`,
  `PaperLib.AvellanedaLin.gradient_liftPeriodicSobolev_ae`: value and gradient of lifted Sobolev
  functions.
* `PaperLib.AvellanedaLin.tendsto_integral_pullback_inner`: shift-uniform periodic
  Riemann–Lebesgue lemma.

## References

* M. Avellaneda and F.-H. Lin, *Compactness methods in the theory of homogenization*, Comm. Pure
  Appl. Math. 40 (1987), 803–847 (DOI: `10.1002/cpa.3160400607`).
* A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*,
  AMS Chelsea Publishing, 2011 (DOI: `10.1090/chel/374`).
* V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer, 1994 (DOI: `10.1007/978-3-642-84659-5`).

*
  (`\label{sec:avlin-lift}`, `\label{def:avlin-lift-pullback}`, `\label{thm:avlin-lift-sobolev}`,
  `\label{thm:avlin-lift-riemann-lebesgue}`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p
  TauCeti.PDE.instNormedSpaceW1p

namespace PaperLib.AvellanedaLin

private abbrev boxMeas (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  UnitAddTorus.periodicBoxMeasure d (1 : ℝ)

private abbrev pGrad (d : ℕ) := UnitAddTorus.periodicGradL2 d (1 : ℝ)

private abbrev intVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)

private abbrev unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc (0 : ℝ) 1}

private lemma memLp_of_continuous_compact {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E} (hf : Continuous f) {K : Set α} (hK : IsCompact K)
    (hsupp : ∀ᵐ x ∂μ, x ∈ K) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (hsupp.mono fun x hx ↦ hC x hx)

private lemma memLp_integrable_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr <| by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]

/-! ### 1. Torus Projection, Periodic Descent, and Cube Tiling -/

section ProjectionAndTiling

/-- Coordinatewise quotient projection `ℝ^d → UnitAddTorus (Fin d)`. -/
def torusProj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (x i : UnitAddCircle)

/-- Descent of a `ℤ^d`-periodic function `ℝ^d → β` to `UnitAddTorus (Fin d) → β`. -/
def descendPeriodic {d : ℕ} {β : Type*} (f : EuclideanSpace ℝ (Fin d) → β)
    (y : UnitAddTorus (Fin d)) : β :=
  f (WithLp.toLp 2 fun i ↦ Quotient.out (y i))

@[simp]
theorem torusProj_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusProj x i = (x i : UnitAddCircle) := by rfl

theorem descendPeriodic_apply {d : ℕ} {β : Type*} (f : EuclideanSpace ℝ (Fin d) → β)
    (y : UnitAddTorus (Fin d)) :
    descendPeriodic f y = f (WithLp.toLp 2 fun i ↦ Quotient.out (y i)) := by rfl

@[fun_prop]
theorem torusProj_continuous {d : ℕ} : Continuous (torusProj (d := d)) := by
  refine continuous_pi fun i ↦ QuotientAddGroup.continuous_mk.comp ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem torusProj_add_intVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    torusProj (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = torusProj x := by
  funext i
  change ((x i + (k i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [QuotientAddGroup.mk_add]
  have hk : ((k i : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨k i, by simp⟩
  rw [hk, add_zero]

/-- A `ℤ^d`-periodic function agrees with the pullback of its descent along `torusProj`. -/
theorem descendPeriodic_torusProj {d : ℕ} {β : Type*}
    {f : EuclideanSpace ℝ (Fin d) → β}
    (hf : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      f (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = f x)
    (x : EuclideanSpace ℝ (Fin d)) :
    descendPeriodic f (torusProj x) = f x := by
  have hmem : ∀ i : Fin d, ∃ k : ℤ, Quotient.out (torusProj x i) - x i = (k : ℝ) := fun i ↦ by
    have hq : ((Quotient.out (torusProj x i) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle) :=
      Quotient.out_eq (torusProj x i)
    rw [QuotientAddGroup.eq] at hq
    obtain ⟨m, hm⟩ := hq
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢
    linarith
  choose k hk using hmem
  have hvec : (WithLp.toLp 2 fun i ↦ Quotient.out (torusProj x i)) =
      x + WithLp.toLp 2 fun i ↦ (k i : ℝ) := by
    ext i
    change Quotient.out (torusProj x i) = x i + (k i : ℝ)
    linarith [hk i]
  rw [descendPeriodic, hvec, hf x k]

@[fun_prop]
theorem continuous_descendPeriodic {d : ℕ} {β : Type*} [TopologicalSpace β]
    {f : EuclideanSpace ℝ (Fin d) → β}
    (hf_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ),
      f (x + WithLp.toLp 2 fun i ↦ (k i : ℝ)) = f x)
    (hf_cont : Continuous f) :
    Continuous (descendPeriodic f) := by
  let q1 : EuclideanSpace ℝ (Fin d) ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let q2 : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun y i ↦ (y i : UnitAddCircle)
  have hq : IsOpenQuotientMap (q2 ∘ q1) :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
      q1.isOpenQuotientMap
  rw [← hq.continuous_comp_iff]
  refine hf_cont.congr fun x ↦ ?_
  exact (descendPeriodic_torusProj hf_per x).symm

private def scaledCube {d : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun y ↦ ε • (y + intVec k - z)) '' unitCube d

private lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  have h : unitCube d = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Ioc 0 1 := by
    ext x; simp [unitCube]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private def affineShiftMap {d : ℕ} (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  ((Homeomorph.addRight (intVec k - z)).trans
    (Homeomorph.smul (Units.mk0 ε hε.ne'))).toMeasurableEquiv

private lemma affineShiftMap_apply {d : ℕ} (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    affineShiftMap ε hε z k y = ε • (y + intVec k - z) := by
  simp [affineShiftMap, add_sub_assoc]

private lemma affineShiftMap_symm_apply {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    (affineShiftMap ε hε z k).symm x = ε⁻¹ • x + z - intVec k := by
  change ε⁻¹ • x - (intVec k - z) = ε⁻¹ • x + z - intVec k
  abel

private lemma scaledCube_eq_preimage {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    scaledCube ε z k = (affineShiftMap ε hε z k).symm ⁻¹' unitCube d := by
  ext x
  simp only [scaledCube, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← affineShiftMap_apply ε hε z k y, MeasurableEquiv.symm_apply_apply]
    exact hy
  · intro hx
    refine ⟨(affineShiftMap ε hε z k).symm x, hx, ?_⟩
    rw [← affineShiftMap_apply ε hε z k, MeasurableEquiv.apply_symm_apply]

private lemma measurableSet_scaledCube {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    MeasurableSet (scaledCube ε z k) := by
  rw [scaledCube_eq_preimage ε hε z k]
  exact (measurableSet_unitCube d).preimage (affineShiftMap ε hε z k).symm.measurable

private lemma map_affineShiftMap_volume {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    Measure.map (affineShiftMap ε hε z k) (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (ε ^ d)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcomp : (affineShiftMap ε hε z k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (fun w ↦ ε • w) ∘ (fun y ↦ y + (intVec k - z)) := by
    ext y; simp [affineShiftMap_apply, add_sub_assoc]
  rw [hcomp, ← Measure.map_map (continuous_const_smul ε).measurable
      (measurable_add_const (intVec k - z)),
    (MeasureTheory.measurePreserving_add_right volume (intVec k - z)).map_eq,
    Measure.map_addHaar_smul volume hε.ne', finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hε d))]

private lemma boxMeas_eq_volume (d : ℕ) :
    boxMeas d = (volume : Measure (UnitAddTorus (Fin d))) := by
  rw [boxMeas, UnitAddTorus.periodicBoxMeasure_def]
  simp

private lemma integral_periodicBoxMeasure_one_eq_unitCube {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin d) → E) :
    ∫ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) =
      ∫ x in unitCube d, f (torusProj x) := by
  have h := UnitAddTorus.integral_periodicBoxMeasure_eq_setIntegral_cube (d := d) (L := 1)
    zero_lt_one f
  refine h.trans ?_
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  congr 1; funext i; simp [torusProj]

private lemma lintegral_periodicBoxMeasure_one_eq_unitCube {d : ℕ}
    (f : UnitAddTorus (Fin d) → ℝ≥0∞) :
    ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) =
      ∫⁻ x in unitCube d, f (torusProj x) := by
  rw [boxMeas_eq_volume, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  have hpre : ∫⁻ y : UnitAddTorus (Fin d), f y ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
      ∫⁻ y in {y : Fin d → ℝ | ∀ i : Fin d, y i ∈ Set.Ioc (0 : ℝ) 1},
        f (fun i ↦ (y i : UnitAddCircle)) := by
    have h := UnitAddTorus.lintegral_preimage f 0
    have hvol : (@volume (UnitAddTorus (Fin d))
        (@MeasureSpace.pi (Fin d) _ _ fun _ ↦ instMeasureSpaceUnitAddCircle)) =
        Measure.pi fun _ ↦ AddCircle.haarAddCircle := by
      exact @MeasureTheory.volume_pi (Fin d) (fun _ ↦ UnitAddCircle) _
        (fun _ ↦ instMeasureSpaceUnitAddCircle)
    rw [hvol] at h
    simpa [Set.Ioc, zero_add] using h
  rw [hpre]
  let Q : Set (Fin d → ℝ) := {y | ∀ i : Fin d, y i ∈ Set.Ioc (0 : ℝ) 1}
  have hmp := (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) Q
  exact hmp.symm

private lemma setIntegral_scaledCube_torusProj {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ)
    (f : UnitAddTorus (Fin d) → E) :
    ∫ x in scaledCube ε z k, f (torusProj (ε⁻¹ • x + z)) =
      (ε ^ d) • ∫ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) := by
  rw [scaledCube_eq_preimage ε hε z k]
  have hmap := MeasureTheory.setIntegral_map_equiv (affineShiftMap ε hε z k)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (fun x ↦ f (torusProj (ε⁻¹ • x + z))) ((affineShiftMap ε hε z k).symm ⁻¹' unitCube d)
  have hpre : affineShiftMap ε hε z k ⁻¹' ((affineShiftMap ε hε z k).symm ⁻¹' unitCube d) =
      unitCube d := by
    ext y; simp
  rw [hpre, map_affineShiftMap_volume ε hε z k, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hε.le d))] at hmap
  have hfun : ∀ y, f (torusProj (ε⁻¹ • affineShiftMap ε hε z k y + z)) = f (torusProj y) := by
    intro y
    have harg : ε⁻¹ • affineShiftMap ε hε z k y + z = y + intVec k := by
      rw [affineShiftMap_apply, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]; abel
    rw [harg, torusProj_add_intVec]
  simp_rw [hfun] at hmap
  have hεd : (ε ^ d) ≠ 0 := (pow_pos hε d).ne'
  have hinv := congrArg (fun v ↦ (ε ^ d) • v) hmap
  simp only [smul_smul, mul_inv_cancel₀ hεd, one_smul] at hinv
  exact hinv.trans (by rw [integral_periodicBoxMeasure_one_eq_unitCube])

private lemma setLIntegral_scaledCube_torusProj {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ)
    {f : UnitAddTorus (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in scaledCube ε z k, f (torusProj (ε⁻¹ • x + z)) =
      ENNReal.ofReal (ε ^ d) * ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) := by
  rw [scaledCube_eq_preimage ε hε z k]
  have hmeas_comp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ f (torusProj (ε⁻¹ • x + z)) :=
    hf.comp
      (torusProj_continuous.comp ((continuous_const_smul ε⁻¹).add continuous_const)).measurable
  have hmap := MeasureTheory.setLIntegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (s := (affineShiftMap ε hε z k).symm ⁻¹' unitCube d)
    ((measurableSet_unitCube d).preimage (affineShiftMap ε hε z k).symm.measurable)
    hmeas_comp (affineShiftMap ε hε z k).measurable
  have hpre : affineShiftMap ε hε z k ⁻¹' ((affineShiftMap ε hε z k).symm ⁻¹' unitCube d) =
      unitCube d := by
    ext y; simp
  rw [hpre, map_affineShiftMap_volume ε hε z k, Measure.restrict_smul, lintegral_smul_measure,
    smul_eq_mul] at hmap
  have hfun : ∀ y, f (torusProj (ε⁻¹ • affineShiftMap ε hε z k y + z)) = f (torusProj y) := by
    intro y
    have harg : ε⁻¹ • affineShiftMap ε hε z k y + z = y + intVec k := by
      rw [affineShiftMap_apply, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]; abel
    rw [harg, torusProj_add_intVec]
  simp_rw [hfun] at hmap
  rw [lintegral_periodicBoxMeasure_one_eq_unitCube, ← hmap, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hε.le d), mul_inv_cancel₀ (pow_pos hε d).ne',
    ENNReal.ofReal_one, one_mul]

private lemma scaledCube_pairwiseDisjoint {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) :
    Pairwise fun k₁ k₂ : Fin d → ℤ ↦ Disjoint (scaledCube ε z k₁) (scaledCube ε z k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
  apply hne; funext i
  have hEq' : y₂ + intVec k₂ = y₁ + intVec k₁ := by
    have h1 := smul_right_injective (EuclideanSpace ℝ (Fin d)) hε.ne' hEq
    exact sub_left_injective h1
  have hi : y₂ i + (k₂ i : ℝ) = y₁ i + (k₁ i : ℝ) := congrArg (fun v ↦ v i) hEq'
  have h1 := hy₁ i; have h2 := hy₂ i
  have hlt1 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hlt2 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hk1 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt1
  have hk2 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt2
  omega

private lemma mem_scaledCube_ceil {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ scaledCube ε z (fun i ↦ ⌈ε⁻¹ * x i + z i⌉ - 1) := by
  let k : Fin d → ℤ := fun i ↦ ⌈ε⁻¹ * x i + z i⌉ - 1
  refine ⟨ε⁻¹ • x + z - intVec k, fun i ↦ ?_, ?_⟩
  · change 0 < ε⁻¹ * x i + z i - (k i : ℝ) ∧ ε⁻¹ * x i + z i - (k i : ℝ) ≤ 1
    have hle : ε⁻¹ * x i + z i ≤ (⌈ε⁻¹ * x i + z i⌉ : ℝ) := Int.le_ceil _
    have hlt : (⌈ε⁻¹ * x i + z i⌉ : ℝ) < ε⁻¹ * x i + z i + 1 := Int.ceil_lt_add_one _
    simp only [k, Int.cast_sub, Int.cast_one]
    constructor <;> linarith
  · dsimp only
    have h1 : ε⁻¹ • x + z - intVec k + intVec k - z = ε⁻¹ • x := by abel
    rw [h1, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]

private def coveringIndices {d : ℕ} (R ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦
    Finset.Icc (⌊z i - ε⁻¹ * R⌋ - 1) (⌈z i + ε⁻¹ * R⌉ + 1)

private lemma subset_biUnion_scaledCube {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R ⊆
      ⋃ k ∈ coveringIndices R ε z, scaledCube ε z k := by
  intro x hx
  have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  refine Set.mem_iUnion₂.mpr ⟨fun i ↦ ⌈ε⁻¹ * x i + z i⌉ - 1, ?_, mem_scaledCube_ceil ε hε z x⟩
  rw [coveringIndices, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hxi : |x i| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
  have hxiR : |x i| ≤ R := hxi.trans hxR.le
  have hlow : z i - ε⁻¹ * R ≤ ε⁻¹ * x i + z i := by
    have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hxiR) (inv_nonneg.mpr hε.le)
    linarith
  have hhi : ε⁻¹ * x i + z i ≤ z i + ε⁻¹ * R := by
    have := mul_le_mul_of_nonneg_left (le_of_abs_le hxiR) (inv_nonneg.mpr hε.le)
    linarith
  constructor
  · have h1 : (⌊z i - ε⁻¹ * R⌋ : ℝ) ≤ z i - ε⁻¹ * R := Int.floor_le _
    have h2 : ε⁻¹ * x i + z i ≤ (⌈ε⁻¹ * x i + z i⌉ : ℝ) := Int.le_ceil _
    have h3 : (⌊z i - ε⁻¹ * R⌋ : ℝ) ≤ (⌈ε⁻¹ * x i + z i⌉ : ℝ) := h1.trans (hlow.trans h2)
    have h4 : ⌊z i - ε⁻¹ * R⌋ ≤ ⌈ε⁻¹ * x i + z i⌉ := by exact_mod_cast h3
    omega
  · have h1 : (⌈ε⁻¹ * x i + z i⌉ : ℝ) < ε⁻¹ * x i + z i + 1 := Int.ceil_lt_add_one _
    have h2 : z i + ε⁻¹ * R ≤ (⌈z i + ε⁻¹ * R⌉ : ℝ) := Int.le_ceil _
    have h3 : (⌈ε⁻¹ * x i + z i⌉ : ℝ) - 1 < (⌈z i + ε⁻¹ * R⌉ : ℝ) + 1 := by linarith
    have h4 : ⌈ε⁻¹ * x i + z i⌉ - 1 < ⌈z i + ε⁻¹ * R⌉ + 1 := by exact_mod_cast h3
    omega

private lemma card_coveringIndices_mul_pow_le {d : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) :
    ((coveringIndices R ε z).card : ℝ) * ε ^ d ≤ (2 * R + 5 * ε) ^ d := by
  have hpow : (ε : ℝ) ^ d = ∏ _i : Fin d, ε := by simp
  rw [coveringIndices, Fintype.card_piFinset, Nat.cast_prod, hpow,
    ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin d,
      ((Finset.Icc (⌊z i - ε⁻¹ * R⌋ - 1) (⌈z i + ε⁻¹ * R⌉ + 1)).card : ℝ) * ε ≤
        2 * R + 5 * ε := fun i ↦ by
    rw [Int.card_Icc]
    have hlo : z i - ε⁻¹ * R - 1 < (⌊z i - ε⁻¹ * R⌋ : ℝ) := Int.sub_one_lt_floor _
    have hhi : (⌈z i + ε⁻¹ * R⌉ : ℝ) < z i + ε⁻¹ * R + 1 := Int.ceil_lt_add_one _
    have hnonneg : 0 ≤ ⌈z i + ε⁻¹ * R⌉ + 1 + 1 - (⌊z i - ε⁻¹ * R⌋ - 1) := by
      have hmid : z i - ε⁻¹ * R ≤ z i + ε⁻¹ * R := by nlinarith [inv_nonneg.mpr hε.le]
      have : (⌊z i - ε⁻¹ * R⌋ : ℝ) ≤ (⌈z i + ε⁻¹ * R⌉ : ℝ) :=
        (Int.floor_le _).trans (hmid.trans (Int.le_ceil _))
      have : ⌊z i - ε⁻¹ * R⌋ ≤ ⌈z i + ε⁻¹ * R⌉ := by exact_mod_cast this
      omega
    have hcast : (((⌈z i + ε⁻¹ * R⌉ + 1 + 1 - (⌊z i - ε⁻¹ * R⌋ - 1)).toNat : ℕ) : ℝ) =
        (⌈z i + ε⁻¹ * R⌉ : ℝ) - (⌊z i - ε⁻¹ * R⌋ : ℝ) + 3 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]; push_cast; ring
    rw [hcast]
    have hdiff : (⌈z i + ε⁻¹ * R⌉ : ℝ) - (⌊z i - ε⁻¹ * R⌋ : ℝ) + 3 ≤ 2 * (ε⁻¹ * R) + 5 := by
      linarith
    calc ((⌈z i + ε⁻¹ * R⌉ : ℝ) - (⌊z i - ε⁻¹ * R⌋ : ℝ) + 3) * ε
        ≤ (2 * (ε⁻¹ * R) + 5) * ε := mul_le_mul_of_nonneg_right hdiff hε.le
      _ = 2 * R + 5 * ε := by field_simp [hε.ne']
  calc ∏ i : Fin d, (((Finset.Icc (⌊z i - ε⁻¹ * R⌋ - 1) (⌈z i + ε⁻¹ * R⌉ + 1)).card : ℝ) * ε)
      ≤ ∏ _i : Fin d, (2 * R + 5 * ε) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ hterm i)
    _ = (2 * R + 5 * ε) ^ d := by simp

private lemma setLIntegral_ball_torusProj_le {d : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) {f : UnitAddTorus (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f (torusProj (ε⁻¹ • x + z)) ≤
      ENNReal.ofReal ((2 * R + 5 * ε) ^ d) * ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) := by
  calc ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, f (torusProj (ε⁻¹ • x + z))
      ≤ ∫⁻ x in ⋃ k ∈ coveringIndices R ε z, scaledCube ε z k, f (torusProj (ε⁻¹ • x + z)) :=
        lintegral_mono_set (subset_biUnion_scaledCube hε z)
    _ = ∑ k ∈ coveringIndices R ε z,
          ∫⁻ x in scaledCube ε z k, f (torusProj (ε⁻¹ • x + z)) :=
        lintegral_biUnion_finset
          (fun k₁ _ k₂ _ hne ↦ scaledCube_pairwiseDisjoint ε hε z hne)
          (fun k _ ↦ measurableSet_scaledCube ε hε z k) _
    _ = ∑ _k ∈ coveringIndices R ε z,
          (ENNReal.ofReal (ε ^ d) * ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d)) :=
        Finset.sum_congr rfl fun k _ ↦ setLIntegral_scaledCube_torusProj ε hε z k hf
    _ = ((coveringIndices R ε z).card : ℝ≥0∞) *
          (ENNReal.ofReal (ε ^ d) * ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((coveringIndices R ε z).card : ℝ) * ε ^ d) *
          ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) := by
        rw [← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * R + 5 * ε) ^ d) *
          ∫⁻ y : UnitAddTorus (Fin d), f y ∂(boxMeas d) :=
        mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (card_coveringIndices_mul_pow_le hR hε z)) bot_le

/-- Almost-everywhere equality on the unit torus pulls back to almost-everywhere equality on any
bounded open set `Ω ⊆ ℝ^d` under `x ↦ torusProj (ε⁻¹ • x + z)`. -/
theorem ae_pullback_eq_of_ae_eq {d : ℕ} {F : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    {f g : UnitAddTorus (Fin d) → F} (hfg : f =ᵐ[UnitAddTorus.periodicBoxMeasure d (1 : ℝ)] g) :
    (fun x ↦ f (torusProj (ε⁻¹ • x + z))) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ g (torusProj (ε⁻¹ • x + z)) := by
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R' := max R 0
  have hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R' :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 0))
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  have hlin : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R',
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusProj (ε⁻¹ • x + z)) = 0 := by
    have hle := setLIntegral_ball_torusProj_le (R := R') (le_max_right R 0) hε z
      (f := s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (measurable_const.indicator hs_meas)
    have h0 : ∫⁻ y : UnitAddTorus (Fin d),
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂(boxMeas d) = 0 := by
      rw [lintegral_indicator hs_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
        hs_zero]
    rw [h0, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hnull : volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R') ∩
      (fun x ↦ torusProj (ε⁻¹ • x + z)) ⁻¹' s) = 0 := by
    have hmeas_pre : MeasurableSet ((fun x ↦ torusProj (ε⁻¹ • x + z)) ⁻¹' s) :=
      hs_meas.preimage (torusProj_continuous.comp
        ((continuous_const_smul ε⁻¹).add continuous_const)).measurable
    have hEq : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R',
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusProj (ε⁻¹ • x + z)) =
        volume ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R') ∩
          (fun x ↦ torusProj (ε⁻¹ • x + z)) ⁻¹' s) := by
      have hind : (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (torusProj (ε⁻¹ • x + z))) =
          ((fun x ↦ torusProj (ε⁻¹ • x + z)) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : torusProj (ε⁻¹ • x + z) ∈ s <;> simp [hx]
      rw [hind, lintegral_indicator hmeas_pre, lintegral_const, one_mul,
        Measure.restrict_apply_univ, Measure.restrict_apply hmeas_pre, Set.inter_comm]
    rwa [hEq] at hlin
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  have hsub : {x | x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      f (torusProj (ε⁻¹ • x + z)) ≠ g (torusProj (ε⁻¹ • x + z))} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' ∩
        (fun x ↦ torusProj (ε⁻¹ • x + z)) ⁻¹' s := by
    rintro x ⟨hxΩ, hne⟩
    exact ⟨hΩR hxΩ, hs_sub hne⟩
  rw [ae_iff]
  exact measure_mono_null (fun x hx ↦ by
    push Not at hx
    exact hsub hx) hnull

private lemma memLp_pullback_of_memLp {d : ℕ}
    {F : Type*} [NormedAddCommGroup F]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 ≤ R)
    (hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R)
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (f : Lp F 2 (boxMeas d)) :
    MemLp (fun x ↦ f (torusProj (ε⁻¹ • x + z))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    eLpNorm (fun x ↦ f (torusProj (ε⁻¹ • x + z))) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal ((2 * R + 5 * ε) ^ ((d : ℝ) / 2)) * eLpNorm f 2 (boxMeas d) := by
  have hcont_map : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ torusProj (ε⁻¹ • x + z)) :=
    torusProj_continuous.comp ((continuous_const_smul ε⁻¹).add continuous_const)
  rcases Lp.aestronglyMeasurable f with ⟨g, hg_meas, hfg⟩
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R)).subset hΩR
  have hfg_pull : (fun x ↦ f (torusProj (ε⁻¹ • x + z))) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (torusProj (ε⁻¹ • x + z)) :=
    ae_pullback_eq_of_ae_eq hΩ_bdd ε hε z hfg
  have haesm : AEStronglyMeasurable (fun x ↦ f (torusProj (ε⁻¹ • x + z)))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hg_meas.comp_measurable hcont_map.measurable).aestronglyMeasurable.congr hfg_pull.symm
  have hl2 : ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖f (torusProj (ε⁻¹ • x + z))‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * R + 5 * ε) ^ d) *
        ∫⁻ y : UnitAddTorus (Fin d), ‖f y‖ₑ ^ (2 : ℝ) ∂(boxMeas d) := by
    have h1 : ∫⁻ x in (Ω : Set _), ‖f (torusProj (ε⁻¹ • x + z))‖ₑ ^ (2 : ℝ) =
        ∫⁻ x in (Ω : Set _), ‖g (torusProj (ε⁻¹ • x + z))‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (hfg_pull.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    have h2 : ∫⁻ y : UnitAddTorus (Fin d), ‖f y‖ₑ ^ (2 : ℝ) ∂(boxMeas d) =
        ∫⁻ y : UnitAddTorus (Fin d), ‖g y‖ₑ ^ (2 : ℝ) ∂(boxMeas d) :=
      lintegral_congr_ae (hfg.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
    rw [h1, h2]
    exact (lintegral_mono_set hΩR).trans
      (setLIntegral_ball_torusProj_le hR hε z (hg_meas.eNorm.pow_const (2 : ℝ)))
  have heLp : eLpNorm (fun x ↦ f (torusProj (ε⁻¹ • x + z))) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      ENNReal.ofReal ((2 * R + 5 * ε) ^ ((d : ℝ) / 2)) * eLpNorm f 2 (boxMeas d) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) haesm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ x in (Ω : Set _), ‖f (torusProj (ε⁻¹ • x + z))‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((2 * R + 5 * ε) ^ d) *
            ∫⁻ y : UnitAddTorus (Fin d), ‖f y‖ₑ ^ (2 : ℝ) ∂(boxMeas d)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hl2 (by positivity)
      _ = ENNReal.ofReal ((2 * R + 5 * ε) ^ d) ^ (1 / 2 : ℝ) *
            (∫⁻ y : UnitAddTorus (Fin d), ‖f y‖ₑ ^ (2 : ℝ) ∂(boxMeas d)) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal ((2 * R + 5 * ε) ^ ((d : ℝ) / 2)) *
            (∫⁻ y : UnitAddTorus (Fin d), ‖f y‖ₑ ^ (2 : ℝ) ∂(boxMeas d)) ^ (1 / 2 : ℝ) := by
          congr 1
          have hpow : ((2 * R + 5 * ε) ^ d) ^ (1 / 2 : ℝ) = (2 * R + 5 * ε) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
          rw [← hpow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  exact ⟨heLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)), heLp⟩

/-- Bounded linear fast pullback operator `L²(𝕋^d; F) →L[ℝ] L²(Ω; F)` sending `f` to
`x ↦ f (torusProj (ε⁻¹ • x + z))` on a bounded open set `Ω ⊆ ℝ^d`. -/
def pullbackL2 {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d)) :
    Lp F 2 (UnitAddTorus.periodicBoxMeasure d (1 : ℝ)) →L[ℝ]
      Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let R := max (Classical.choose (hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d)))) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R :=
    (Classical.choose_spec (hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d)))).trans
      (Metric.ball_subset_ball (le_max_left _ _))
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_pullback_of_memLp hR hΩR ε hε z f).1.toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_pullback_of_memLp hR hΩR ε hε z (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_pullback_of_memLp hR hΩR ε hε z f).1.toLp _)
            ((memLp_pullback_of_memLp hR hΩR ε hε z g).1.toLp _),
          (memLp_pullback_of_memLp hR hΩR ε hε z f).1.coeFn_toLp,
          (memLp_pullback_of_memLp hR hΩR ε hε z g).1.coeFn_toLp,
          ae_pullback_eq_of_ae_eq hΩ ε hε z (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        rw [RingHom.id_apply]
        filter_upwards [(memLp_pullback_of_memLp hR hΩR ε hε z (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_pullback_of_memLp hR hΩR ε hε z f).1.toLp _),
          (memLp_pullback_of_memLp hR hΩR ε hε z f).1.coeFn_toLp,
          ae_pullback_eq_of_ae_eq hΩ ε hε z (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    ((2 * R + 5 * ε) ^ ((d : ℝ) / 2)) fun f ↦ by
      have hle := (memLp_pullback_of_memLp hR hΩR ε hε z f).2
      change ‖(memLp_pullback_of_memLp hR hΩR ε hε z f).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      calc (eLpNorm (fun x ↦ f (torusProj (ε⁻¹ • x + z))) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal
          ≤ (ENNReal.ofReal ((2 * R + 5 * ε) ^ ((d : ℝ) / 2)) * eLpNorm f 2 (boxMeas d)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
        _ = (2 * R + 5 * ε) ^ ((d : ℝ) / 2) * (eLpNorm f 2 (boxMeas d)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Almost-everywhere pointwise formula for `pullbackL2`. -/
theorem pullbackL2_apply_ae {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (f : Lp F 2 (UnitAddTorus.periodicBoxMeasure d (1 : ℝ))) :
    (pullbackL2 Ω hΩ ε hε z f : EuclideanSpace ℝ (Fin d) → F)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ f (torusProj (ε⁻¹ • x + z)) := by
  let R := max (Classical.choose (hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d)))) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R :=
    (Classical.choose_spec (hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d)))).trans
      (Metric.ball_subset_ball (le_max_left _ _))
  exact (memLp_pullback_of_memLp hR hΩR ε hε z f).1.coeFn_toLp

/-- Shift-uniform `L²` norm bound for `pullbackL2` on any bounded open set `Ω ⊆ B(0, R)`. -/
theorem norm_pullbackL2_le_of_subset_ball {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 ≤ R)
    (hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (f : Lp F 2 (UnitAddTorus.periodicBoxMeasure d (1 : ℝ))) :
    ‖pullbackL2 Ω hΩ ε hε z f‖ ≤ (2 * R + 5 * ε) ^ ((d : ℝ) / 2) * ‖f‖ := by
  have hle := (memLp_pullback_of_memLp hR hΩR ε hε z f).2
  have hae := pullbackL2_apply_ae Ω hΩ ε hε z f
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae]
  calc (eLpNorm (fun x ↦ f (torusProj (ε⁻¹ • x + z))) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal
      ≤ (ENNReal.ofReal ((2 * R + 5 * ε) ^ ((d : ℝ) / 2)) * eLpNorm f 2 (boxMeas d)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
    _ = (2 * R + 5 * ε) ^ ((d : ℝ) / 2) * (eLpNorm f 2 (boxMeas d)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end ProjectionAndTiling

/-! ### 2. Lifting Periodic Sobolev Functions to `W^{1,2}(Ω)` -/

section SobolevLift

private def trigSumFun {d : ℕ} (T : Finset (Fin d → ℤ)) (c s : (Fin d → ℤ) → ℝ)
    (y : UnitAddTorus (Fin d)) : ℝ :=
  ∑ k ∈ T, (c k * (mFourier k y).re - s k * (mFourier k y).im)

private def trigSumGradFun {d : ℕ} (T : Finset (Fin d → ℤ)) (c s : (Fin d → ℤ) → ℝ)
    (y : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ T, (-(c k * (mFourier k y).im + s k * (mFourier k y).re)) •
    (WithLp.toLp 2 fun j : Fin d ↦ 2 * Real.pi * (k j : ℝ))

private lemma mem_symmClosure_iff {d : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private lemma torusCoeff_trigSumFun {d : ℕ} (T : Finset (Fin d → ℤ))
    (hT : ∀ k, -k ∈ T ↔ k ∈ T) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k) (n : Fin d → ℤ) :
    torusCosCoeff (trigSumFun T c s) n = (if n ∈ T then c n else 0) ∧
      torusSinCoeff (trigSumFun T c s) n = (if n ∈ T then s n else 0) := by
  let g : UnitAddTorus (Fin d) → ℂ := fun z ↦ ∑ k ∈ T, ((c k : ℂ) + (s k : ℂ) * I) * mFourier k z
  have hg_im (z : UnitAddTorus (Fin d)) : (g z).im = 0 := by
    have hconj : star (g z) = g z := by
      simp only [g, Complex.star_def, map_sum, map_mul, map_add, conj_ofReal, conj_I,
        ← mFourier_neg]
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ (hT k).2 hk)
        (fun _ _ _ _ h ↦ neg_inj.1 h) (fun k hk ↦ ⟨-k, (hT k).2 hk, neg_neg k⟩)
        fun k _ ↦ by rw [hc k, hs k]; simp [mul_neg]
    have him : -(g z).im = (g z).im := by simpa using congrArg Complex.im hconj
    linarith
  have hg_eq (z : UnitAddTorus (Fin d)) : ((trigSumFun T c s z : ℝ) : ℂ) = g z := by
    apply Complex.ext
    · simp only [ofReal_re, trigSumFun, g, Complex.re_sum, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one, zero_add]
    · simp [hg_im z]
  have hcont : Continuous (trigSumFun T c s) := by
    unfold trigSumFun; fun_prop
  have hint_c : Integrable (fun z ↦ mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hcont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_g : ∫ z : UnitAddTorus (Fin d), mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ) =
      if n ∈ T then (c n : ℂ) + (s n : ℂ) * I else 0 := by
    simp_rw [hg_eq, g, Finset.mul_sum]
    rw [integral_finsetSum (f := fun k z ↦
        mFourier (-n) z * (((c k : ℂ) + (s k : ℂ) * I) * mFourier k z)) T fun k _ ↦
      ((mFourier (-n)).continuous.mul (continuous_const.mul
        (mFourier k).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)]
    have hterm (k : Fin d → ℤ) :
        ∫ z : UnitAddTorus (Fin d), mFourier (-n) z * (((c k : ℂ) + (s k : ℂ) * I) * mFourier k z) =
          ((c k : ℂ) + (s k : ℂ) * I) * (if k = n then (1 : ℂ) else 0) := by
      have hfun : (fun z : UnitAddTorus (Fin d) ↦
            mFourier (-n) z * (((c k : ℂ) + (s k : ℂ) * I) * mFourier k z)) =
          fun z ↦ ((c k : ℂ) + (s k : ℂ) * I) * (mFourier (-n) z • mFourier k z) := by
        funext z; simp only [smul_eq_mul]; ring
      rw [hfun, integral_const_mul]
      have hmf : ∫ z : UnitAddTorus (Fin d), mFourier (-n) z • mFourier k z =
          mFourierCoeff (mFourier k) n :=
        (TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume (mFourier k) n).symm
      rw [hmf, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
      congr 1
      by_cases hkn : k = n <;> simp [hkn, Ne.symm]
    simp_rw [hterm]; by_cases hn : n ∈ T <;> simp [hn]
  have hcos : torusCosCoeff (trigSumFun T c s) n =
      (∫ z : UnitAddTorus (Fin d), mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ z, mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)).re =
        Complex.reCLM (∫ z, mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_re])
  have hsin : torusSinCoeff (trigSumFun T c s) n =
      (∫ z : UnitAddTorus (Fin d), mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ z, mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)).im =
        Complex.imCLM (∫ z, mFourier (-n) z * ((trigSumFun T c s z : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint_c]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Complex.mul_im])
  rw [hcos, hsin, hint_g]; split_ifs <;> simp

private lemma freqTrunc_ae_eq_trigSum {d : ℕ} (S : Finset (Fin d → ℤ))
    (u : PeriodicSobolev d (1 : ℝ) 1) :
    let T := S ∪ S.image Neg.neg
    let c := torusCosCoeff u.val
    let s := torusSinCoeff u.val
    ((PeriodicSobolev.freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[boxMeas d]
      trigSumFun T c s ∧
    (pGrad d (PeriodicSobolev.freqTrunc S u) : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[boxMeas d] trigSumGradFun T c s := by
  intro T c s
  have hT : ∀ k, -k ∈ T ↔ k ∈ T := mem_symmClosure_iff S
  have hc : ∀ k, c (-k) = c k := fun k ↦ torusCosCoeff_neg u.val k
  have hs : ∀ k, s (-k) = -s k := fun k ↦ torusSinCoeff_neg u.val k
  have hcont_f : Continuous (trigSumFun T c s) := by unfold trigSumFun; fun_prop
  have hmem_f : MemLp (trigSumFun T c s) 2 (boxMeas d) :=
    memLp_of_continuous_compact hcont_f isCompact_univ (Eventually.of_forall fun _ ↦ trivial)
  have hf_eq : (PeriodicSobolev.freqTrunc S u).val = hmem_f.toLp (trigSumFun T c s) := by
    refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.torusCosCoeff_freqTrunc,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1 hmem_f.coeFn_toLp)]
      exact (torusCoeff_trigSumFun T hT c s hc hs k).1.symm
    · rw [PeriodicSobolev.torusSinCoeff_freqTrunc,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1 hmem_f.coeFn_toLp)]
      exact (torusCoeff_trigSumFun T hT c s hc hs k).2.symm
  have hval_ae : ((PeriodicSobolev.freqTrunc S u).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[boxMeas d]
      trigSumFun T c s := by
    rw [hf_eq]; exact hmem_f.coeFn_toLp
  have hcoord : ∀ j : Fin d,
      (periodicPartialDerivL2 d (1 : ℝ) j (PeriodicSobolev.freqTrunc S u) :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[boxMeas d] fun y ↦ (trigSumGradFun T c s y) j := by
    intro j
    let cj : (Fin d → ℤ) → ℝ := fun k ↦ -(2 * Real.pi * (k j : ℝ) * s k)
    let sj : (Fin d → ℤ) → ℝ := fun k ↦ 2 * Real.pi * (k j : ℝ) * c k
    have hcj : ∀ k, cj (-k) = cj k := fun k ↦ by
      simp [cj, hs k, Pi.neg_apply, Int.cast_neg]
    have hsj : ∀ k, sj (-k) = -sj k := fun k ↦ by
      simp [sj, hc k, Pi.neg_apply, Int.cast_neg]
    have hEq_j : (fun y ↦ (trigSumGradFun T c s y) j) = trigSumFun T cj sj := by
      funext y
      simp only [trigSumGradFun, trigSumFun, cj, sj, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change -(c k * (mFourier k y).im + s k * (mFourier k y).re) * (2 * Real.pi * (k j : ℝ)) = _
      ring
    rw [hEq_j]
    have hcont_j : Continuous (trigSumFun T cj sj) := by unfold trigSumFun; fun_prop
    have hmem_j : MemLp (trigSumFun T cj sj) 2 (boxMeas d) :=
      memLp_of_continuous_compact hcont_j isCompact_univ (Eventually.of_forall fun _ ↦ trivial)
    have hj_lp : periodicPartialDerivL2 d (1 : ℝ) j (PeriodicSobolev.freqTrunc S u) =
        hmem_j.toLp (trigSumFun T cj sj) := by
      refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_periodicPartialDerivL2, PeriodicSobolev.torusSinCoeff_freqTrunc,
          torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1 hmem_j.coeFn_toLp),
          (torusCoeff_trigSumFun T hT cj sj hcj hsj k).1]
        by_cases hk : k ∈ T <;> simp [T, cj, s, hk]
      · rw [torusSinCoeff_periodicPartialDerivL2, PeriodicSobolev.torusCosCoeff_freqTrunc,
          torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1 hmem_j.coeFn_toLp),
          (torusCoeff_trigSumFun T hT cj sj hcj hsj k).2]
        by_cases hk : k ∈ T <;> simp [T, sj, c, hk]
    rw [hj_lp]; exact hmem_j.coeFn_toLp
  have hgrad_ae : (pGrad d (PeriodicSobolev.freqTrunc S u) :
      UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[boxMeas d] trigSumGradFun T c s := by
    have hall : ∀ᵐ y ∂(boxMeas d), ∀ j : Fin d,
        periodicPartialDerivL2 d (1 : ℝ) j (PeriodicSobolev.freqTrunc S u) y =
          (trigSumGradFun T c s y) j :=
      ae_all_iff.mpr hcoord
    filter_upwards [periodicGradL2_apply_ae (PeriodicSobolev.freqTrunc S u), hall] with y h1 h2
    ext j; rw [h1 j, h2 j]
  exact ⟨hval_ae, hgrad_ae⟩

private lemma hasFDerivAt_trigSum_pullback {d : ℕ} (T : Finset (Fin d → ℤ))
    (c s : (Fin d → ℤ) → ℝ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ trigSumFun T c s (torusProj (ε⁻¹ • w + z)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (ε⁻¹ • trigSumGradFun T c s (torusProj (ε⁻¹ • x + z)))) x := by
  let Laff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ ε⁻¹ • w + z
  have hLaff : HasFDerivAt Laff (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    simpa [Laff] using ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ε⁻¹).add_const z
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ trigSumFun T c s (torusProj y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (trigSumGradFun T c s (torusProj (Laff x)))) (Laff x) := by
    have hterm : ∀ k ∈ T, HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          c k * (mFourier k (torusProj y)).re - s k * (mFourier k (torusProj y)).im)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-(c k * (mFourier k (torusProj (Laff x))).im +
              s k * (mFourier k (torusProj (Laff x))).re)) •
            WithLp.toLp 2 fun j : Fin d ↦ 2 * Real.pi * (k j : ℝ))) (Laff x) := by
      intro k _
      have hre := UnitAddTorus.hasFDerivAt_mFourier_div_re (d := d) (L := 1) k (Laff x)
      have him := UnitAddTorus.hasFDerivAt_mFourier_div_im (d := d) (L := 1) k (Laff x)
      simp only [div_one] at hre him
      have hre' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (mFourier k (torusProj y)).re)
          (-(mFourier k (torusProj (Laff x))).im •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
              (WithLp.toLp 2 fun j : Fin d ↦ 2 * Real.pi * (k j : ℝ))) (Laff x) := hre
      have him' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (mFourier k (torusProj y)).im)
          ((mFourier k (torusProj (Laff x))).re •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
              (WithLp.toLp 2 fun j : Fin d ↦ 2 * Real.pi * (k j : ℝ))) (Laff x) := him
      have hsub := (hre'.const_mul (c k)).sub (him'.const_mul (s k))
      convert hsub using 1
      ext v
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        map_smul]
      ring
    have hf : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ trigSumFun T c s (torusProj y))
        (∑ k ∈ T, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((-(c k * (mFourier k (torusProj (Laff x))).im +
              s k * (mFourier k (torusProj (Laff x))).re)) •
            WithLp.toLp 2 fun j : Fin d ↦ 2 * Real.pi * (k j : ℝ))) (Laff x) :=
      HasFDerivAt.fun_sum hterm
    convert hf using 1
    ext v
    unfold trigSumGradFun
    rw [map_sum, sum_apply]
  have hcomp : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦ trigSumFun T c s (torusProj (ε⁻¹ • w + z)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (trigSumGradFun T c s (torusProj (Laff x)))).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
    hsum.comp x hLaff
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, InnerProductSpace.toDual_apply_apply, Laff]

private lemma contDiff_trigSum_pullback {d : ℕ} (T : Finset (Fin d → ℤ))
    (c s : (Fin d → ℤ) → ℝ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ 1
      (fun w : EuclideanSpace ℝ (Fin d) ↦ trigSumFun T c s (torusProj (ε⁻¹ • w + z))) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_trigSum_pullback T c s ε z x).differentiableAt, ?_⟩
  have heq : fderiv ℝ (fun w ↦ trigSumFun T c s (torusProj (ε⁻¹ • w + z))) =
      fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        (ε⁻¹ • trigSumGradFun T c s (torusProj (ε⁻¹ • x + z))) :=
    funext fun x ↦ (hasFDerivAt_trigSum_pullback T c s ε z x).fderiv
  rw [heq]
  have hcont_g : Continuous (trigSumGradFun T c s) := by unfold trigSumGradFun; fun_prop
  have hcont_arg : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ torusProj (ε⁻¹ • x + z)) :=
    torusProj_continuous.comp ((continuous_const_smul ε⁻¹).add continuous_const)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
    ((hcont_g.comp hcont_arg).const_smul ε⁻¹)

private lemma exists_liftPeriodicSobolev {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : PeriodicSobolev d (1 : ℝ) 1) :
    ∃ U : W1p volume Ω 2,
      W1p.value U = pullbackL2 Ω hΩ ε hε z u.val ∧
      W1p.gradient U = ε⁻¹ • pullbackL2 Ω hΩ ε hε z (pGrad d u) := by
  have htrig : ∀ S : Finset (Fin d → ℤ),
      ∃ U : W1p volume Ω 2,
        W1p.value U = pullbackL2 Ω hΩ ε hε z (PeriodicSobolev.freqTrunc S u).val ∧
        W1p.gradient U =
          ε⁻¹ • pullbackL2 Ω hΩ ε hε z (pGrad d (PeriodicSobolev.freqTrunc S u)) := by
    intro S
    let T := S ∪ S.image Neg.neg
    let c := torusCosCoeff u.val
    let s := torusSinCoeff u.val
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ trigSumFun T c s (torusProj (ε⁻¹ • x + z))
    have hf_cd : ContDiffOn ℝ 1 f Ω := (contDiff_trigSum_pullback T c s ε z).contDiffOn
    have hgrad_f : ∇ f = fun x ↦ ε⁻¹ • trigSumGradFun T c s (torusProj (ε⁻¹ • x + z)) := by
      funext x
      have hfd := hasFDerivAt_trigSum_pullback T c s ε z x
      rw [gradient, hfd.fderiv, LinearIsometryEquiv.symm_apply_apply]
    obtain ⟨hval_ae, hgrad_ae⟩ := freqTrunc_ae_eq_trigSum S u
    let valLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      pullbackL2 Ω hΩ ε hε z (PeriodicSobolev.freqTrunc S u).val
    let gradLp : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ε⁻¹ • pullbackL2 Ω hΩ ε hε z (pGrad d (PeriodicSobolev.freqTrunc S u))
    have hval_pull : (valLp : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] f :=
      (pullbackL2_apply_ae Ω hΩ ε hε z _).trans (ae_pullback_eq_of_ae_eq hΩ ε hε z hval_ae)
    have hgrad_pull : (gradLp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume.restrict (Ω : Set _)] ∇ f := by
      rw [hgrad_f]
      filter_upwards [Lp.coeFn_smul ε⁻¹
          (pullbackL2 Ω hΩ ε hε z (pGrad d (PeriodicSobolev.freqTrunc S u))),
        pullbackL2_apply_ae Ω hΩ ε hε z (pGrad d (PeriodicSobolev.freqTrunc S u)),
        ae_pullback_eq_of_ae_eq hΩ ε hε z hgrad_ae] with x h1 h2 h3
      rw [h1, Pi.smul_apply, h2, h3]
    obtain ⟨U, hUv, hUg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hf_cd
      ((Lp.memLp valLp).ae_eq hval_pull) ((Lp.memLp gradLp).ae_eq hgrad_pull)
    refine ⟨U, Lp.ext (hUv.trans hval_pull.symm), Lp.ext (hUg.trans hgrad_pull.symm)⟩
  choose Us hUs_val hUs_grad using htrig
  have hlim_u := PeriodicSobolev.tendsto_freqTrunc u
  have hlim_val : Tendsto (fun S ↦ W1p.value (Us S)) atTop
      (𝓝 (pullbackL2 Ω hΩ ε hε z u.val)) := by
    simp_rw [hUs_val]
    have h := ((pullbackL2 Ω hΩ ε hε z).continuous.comp
      (PeriodicSobolev.toL2 (d := d) (L := 1) (m := 1)).continuous).tendsto u |>.comp hlim_u
    have hfun : ((⇑(pullbackL2 Ω hΩ ε hε z) ∘
        ⇑(PeriodicSobolev.toL2 (d := d) (L := 1) (m := 1))) ∘
        fun S ↦ PeriodicSobolev.freqTrunc S u) =
        fun S ↦ pullbackL2 Ω hΩ ε hε z (PeriodicSobolev.freqTrunc S u).val :=
      funext fun S ↦ by simp only [Function.comp_apply, PeriodicSobolev.toL2_apply]
    rw [hfun, Function.comp_apply, PeriodicSobolev.toL2_apply] at h
    exact h
  have hlim_grad : Tendsto (fun S ↦ W1p.gradient (Us S)) atTop
      (𝓝 (ε⁻¹ • pullbackL2 Ω hΩ ε hε z (pGrad d u))) := by
    simp_rw [hUs_grad]
    exact (((continuous_const_smul ε⁻¹).comp
      ((pullbackL2 Ω hΩ ε hε z).continuous.comp (pGrad d).continuous)).tendsto u).comp hlim_u
  have hcauchy : CauchySeq Us := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨S₁, hS₁⟩ := Metric.cauchySeq_iff.mp hlim_val.cauchySeq (δ / 2) (half_pos hδ)
    obtain ⟨S₂, hS₂⟩ := Metric.cauchySeq_iff.mp hlim_grad.cauchySeq (δ / 2) (half_pos hδ)
    refine ⟨S₁ ∪ S₂, fun S hS T hT ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖Us S - Us T‖
        ≤ ‖W1p.value (Us S - Us T)‖ + ‖W1p.gradient (Us S - Us T)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient _
      _ = dist (W1p.value (Us S)) (W1p.value (Us T)) +
            dist (W1p.gradient (Us S)) (W1p.gradient (Us T)) := by
          rw [W1p.value_sub, W1p.gradient_sub, dist_eq_norm, dist_eq_norm]
      _ < δ / 2 + δ / 2 := add_lt_add
          (hS₁ S (Finset.subset_union_left.trans hS) T (Finset.subset_union_left.trans hT))
          (hS₂ S (Finset.subset_union_right.trans hS) T (Finset.subset_union_right.trans hT))
      _ = δ := add_halves δ
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hU_iff := W1p.tendsto_iff_value_gradient.mp hU
  exact ⟨U, tendsto_nhds_unique hU_iff.1 hlim_val, tendsto_nhds_unique hU_iff.2 hlim_grad⟩

/-- Lift of a periodic Sobolev function `u : PeriodicSobolev d 1 1` to `W1p volume Ω 2` via the
rescaled pullback `x ↦ u (torusProj (ε⁻¹ • x + z))`. -/
def liftPeriodicSobolev {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : PeriodicSobolev d (1 : ℝ) 1) : W1p volume Ω 2 :=
  Classical.choose (exists_liftPeriodicSobolev Ω hΩ ε hε z u)

/-- Exact `L²` value identity for `liftPeriodicSobolev`. -/
theorem value_liftPeriodicSobolev {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : PeriodicSobolev d (1 : ℝ) 1) :
    W1p.value (liftPeriodicSobolev Ω hΩ ε hε z u) = pullbackL2 Ω hΩ ε hε z u.val :=
  (Classical.choose_spec (exists_liftPeriodicSobolev Ω hΩ ε hε z u)).1

/-- Exact `L²` gradient identity for `liftPeriodicSobolev`. -/
theorem gradient_liftPeriodicSobolev {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : PeriodicSobolev d (1 : ℝ) 1) :
    W1p.gradient (liftPeriodicSobolev Ω hΩ ε hε z u) =
      ε⁻¹ • pullbackL2 Ω hΩ ε hε z (UnitAddTorus.periodicGradL2 d (1 : ℝ) u) :=
  (Classical.choose_spec (exists_liftPeriodicSobolev Ω hΩ ε hε z u)).2

/-- Almost-everywhere value formula for `liftPeriodicSobolev`. -/
theorem value_liftPeriodicSobolev_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : PeriodicSobolev d (1 : ℝ) 1) :
    (W1p.value (liftPeriodicSobolev Ω hΩ ε hε z u) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ u.val (torusProj (ε⁻¹ • x + z)) := by
  rw [value_liftPeriodicSobolev]
  exact pullbackL2_apply_ae Ω hΩ ε hε z u.val

/-- Almost-everywhere weak-gradient formula for `liftPeriodicSobolev`. -/
theorem gradient_liftPeriodicSobolev_ae {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ε : ℝ) (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin d))
    (u : PeriodicSobolev d (1 : ℝ) 1) :
    (W1p.gradient (liftPeriodicSobolev Ω hΩ ε hε z u) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ε⁻¹ • (UnitAddTorus.periodicGradL2 d (1 : ℝ) u) (torusProj (ε⁻¹ • x + z)) := by
  rw [gradient_liftPeriodicSobolev]
  filter_upwards [Lp.coeFn_smul ε⁻¹ (pullbackL2 Ω hΩ ε hε z (pGrad d u)),
    pullbackL2_apply_ae Ω hΩ ε hε z (pGrad d u)] with x h1 h2
  rw [h1, Pi.smul_apply, h2]

end SobolevLift

/-! ### 3. Shift-Uniform Periodic Riemann–Lebesgue Lemma -/

section RiemannLebesgue

private lemma tendsto_integral_pullback_inner_continuous {d : ℕ}
    {RB : ℝ} (hRB : 0 ≤ RB)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (boxMeas d))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (z : ℕ → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) RB) :
    Tendsto
      (fun k ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) RB,
        ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ)
      atTop
      (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) RB,
        ⟪∫ y, F y ∂(boxMeas d), g x⟫_ℝ)) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 RB
  let Fbar : EuclideanSpace ℝ (Fin d) := ∫ y, F y ∂(boxMeas d)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hg_uc : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg_cont
  let M_vol : ℝ := (2 * RB + 5) ^ d
  have hM_vol_pos : 0 < M_vol := by positivity
  let L1F : ℝ := ∫ y, ‖F y‖ ∂(boxMeas d)
  have hL1F_nn : 0 ≤ L1F := integral_nonneg fun _ ↦ norm_nonneg _
  let η : ℝ := δ / (2 * (M_vol * (L1F + ‖Fbar‖) + 1))
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc η hη_pos
  have hε_small : ∀ᶠ k in atTop, ε k ≤ 1 ∧ Real.sqrt (d : ℝ) * ε k < ρ := by
    have h1 : ∀ᶠ k in atTop, ε k < 1 := hε_lim.eventually (gt_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ k in atTop, Real.sqrt (d : ℝ) * ε k < ρ := by
      have hlim' : Tendsto (fun k ↦ Real.sqrt (d : ℝ) * ε k) atTop (𝓝 0) := by
        simpa using hε_lim.const_mul (Real.sqrt (d : ℝ))
      exact hlim'.eventually (gt_mem_nhds hρ_pos)
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨hk1.le, hk2⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hε_small
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hε1, hερ⟩ := hN k hk
  let S := coveringIndices RB (ε k) (z k)
  let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ m ∈ S, scaledCube (ε k) (z k) m
  have hBU : B ⊆ U := subset_biUnion_scaledCube (hε_pos k) (z k)
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion S fun m _ ↦ measurableSet_scaledCube (ε k) (hε_pos k) (z k) m
  have hrew_int : ∀ (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∫ x in B, ⟪h x, g x⟫_ℝ) = ∫ x in U, ⟪h x, g x⟫_ℝ := fun h ↦
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := fun x ↦ ⟪h x, g x⟫_ℝ)
      hU_meas.nullMeasurableSet hBU
      (Eventually.of_forall fun x hx ↦ by
        have hnot : x ∉ tsupport g := fun h' ↦ hx.2 (hg_sub h')
        rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right])).symm
  rw [Real.dist_eq, hrew_int (fun x ↦ F (torusProj ((ε k)⁻¹ • x + z k))),
    hrew_int (fun _ ↦ Fbar)]
  have hcube_sub_ball : ∀ m ∈ S, ∃ R_m : ℝ, 0 ≤ R_m ∧
      scaledCube (ε k) (z k) m ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R_m := fun m _ ↦ by
    have hεk_nn : 0 ≤ ε k := (hε_pos k).le
    let Rm := ε k * (Real.sqrt (d : ℝ) + 1 + ‖intVec m - z k‖) + 1
    refine ⟨Rm, by positivity, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hεk_nn]
    have hy_norm : ‖y‖ ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      refine Real.sqrt_le_sqrt ?_
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖y i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (hy i).1]
            nlinarith [(hy i).1, (hy i).2]
        _ = (d : ℝ) := by simp
    have htri : ‖y + intVec m - z k‖ ≤ ‖y‖ + ‖intVec m - z k‖ := by
      rw [add_sub_assoc]; exact norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hy_norm le_rfl)) hεk_nn
    dsimp only [Rm]
    nlinarith [hε_pos k]
  have hint_F : ∀ m ∈ S,
      IntegrableOn (fun x ↦ ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ)
        (scaledCube (ε k) (z k) m) := fun m hm ↦ by
    obtain ⟨Rm, hRm, hsub⟩ := hcube_sub_ball m hm
    let Um : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 Rm, Metric.isOpen_ball⟩
    let : IsFiniteMeasure (volume.restrict (scaledCube (ε k) (z k) m)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
    have hF_m : MemLp (fun x ↦ F (torusProj ((ε k)⁻¹ • x + z k))) 2
        (volume.restrict (scaledCube (ε k) (z k) m)) :=
      (memLp_pullback_of_memLp (Ω := Um) hRm subset_rfl (ε k) (hε_pos k) (z k) F).1.mono_measure
        (Measure.restrict_mono hsub le_rfl)
    have hg_m : MemLp g 2 (volume.restrict (scaledCube (ε k) (z k) m)) :=
      memLp_of_continuous_compact hg_cont
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rm)
        ((ae_restrict_mem (measurableSet_scaledCube (ε k) (hε_pos k) (z k) m)).mono
          fun _ hx ↦ Metric.ball_subset_closedBall (hsub hx))
    exact memLp_integrable_inner hF_m hg_m
  have hint_Fbar : ∀ m ∈ S,
      IntegrableOn (fun x ↦ ⟪Fbar, g x⟫_ℝ) (scaledCube (ε k) (z k) m) := fun m hm ↦ by
    obtain ⟨Rm, _, hsub⟩ := hcube_sub_ball m hm
    let : IsFiniteMeasure (volume.restrict (scaledCube (ε k) (z k) m)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
    have hg_m : MemLp g 2 (volume.restrict (scaledCube (ε k) (z k) m)) :=
      memLp_of_continuous_compact hg_cont
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rm)
        ((ae_restrict_mem (measurableSet_scaledCube (ε k) (hε_pos k) (z k) m)).mono
          fun _ hx ↦ Metric.ball_subset_closedBall (hsub hx))
    exact memLp_integrable_inner (memLp_const Fbar) hg_m
  rw [integral_biUnion_finset S
      (fun m _ ↦ measurableSet_scaledCube (ε k) (hε_pos k) (z k) m)
      (fun m₁ _ m₂ _ hne ↦ scaledCube_pairwiseDisjoint (ε k) (hε_pos k) (z k) hne) hint_F,
    integral_biUnion_finset S
      (fun m _ ↦ measurableSet_scaledCube (ε k) (hε_pos k) (z k) m)
      (fun m₁ _ m₂ _ hne ↦ scaledCube_pairwiseDisjoint (ε k) (hε_pos k) (z k) hne) hint_Fbar,
    ← Finset.sum_sub_distrib]
  have hcube_bound : ∀ m ∈ S,
      |(∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ) -
        (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x⟫_ℝ)| ≤
        (ε k) ^ d * (L1F + ‖Fbar‖) * η := fun m hm ↦ by
    let c_m : EuclideanSpace ℝ (Fin d) := ε k • (intVec m - z k)
    have hdist_m : ∀ x ∈ scaledCube (ε k) (z k) m, dist (g x) (g c_m) < η := by
      rintro x ⟨y, hy, rfl⟩
      refine hρ_uc ?_
      rw [dist_eq_norm]
      have hdiff : ε k • (y + intVec m - z k) - c_m = ε k • y := by
        dsimp only [c_m]; rw [← smul_sub]; congr 1; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (hε_pos k).le]
      have hy_norm : ‖y‖ ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (norm_nonneg y)]
        refine Real.sqrt_le_sqrt ?_
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖y i‖ ^ 2
            ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (hy i).1]
              nlinarith [(hy i).1, (hy i).2]
          _ = (d : ℝ) := by simp
      calc ε k * ‖y‖ ≤ ε k * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_left hy_norm (hε_pos k).le
        _ = Real.sqrt (d : ℝ) * ε k := mul_comm _ _
        _ < ρ := hερ
    have hconst_eq : ∫ x in scaledCube (ε k) (z k) m,
          ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g c_m⟫_ℝ =
        ∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g c_m⟫_ℝ := by
      have h1 := setIntegral_scaledCube_torusProj (ε k) (hε_pos k) (z k) m
        (fun y ↦ ⟪F y, g c_m⟫_ℝ)
      have h2 := setIntegral_scaledCube_torusProj (ε k) (hε_pos k) (z k) m
        (fun _ ↦ ⟪Fbar, g c_m⟫_ℝ)
      rw [h1, h2]
      congr 1
      rw [integral_const, periodicBoxMeasure_real_univ d zero_le_one, one_pow, one_smul]
      have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ (g c_m))
        ((Lp.memLp F).integrable one_le_two)
      have hcomm' : (∫ y, ⟪g c_m, F y⟫_ℝ ∂(boxMeas d)) = ⟪g c_m, Fbar⟫_ℝ := by
        simpa only [innerSL_apply_apply] using hcomm
      simpa only [real_inner_comm] using hcomm'
    obtain ⟨Rm, hRm, hsub⟩ := hcube_sub_ball m hm
    let Um : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 Rm, Metric.isOpen_ball⟩
    have hF_m : MemLp (fun x ↦ F (torusProj ((ε k)⁻¹ • x + z k))) 2
        (volume.restrict (scaledCube (ε k) (z k) m)) :=
      (memLp_pullback_of_memLp (Ω := Um) hRm subset_rfl (ε k) (hε_pos k) (z k) F).1.mono_measure
        (Measure.restrict_mono hsub le_rfl)
    let : IsFiniteMeasure (volume.restrict (scaledCube (ε k) (z k) m)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
    have hint_Fc : IntegrableOn (fun x ↦ ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g c_m⟫_ℝ)
        (scaledCube (ε k) (z k) m) :=
      memLp_integrable_inner hF_m (memLp_const (g c_m))
    have hint_Fbarc : IntegrableOn (fun _ ↦ ⟪Fbar, g c_m⟫_ℝ) (scaledCube (ε k) (z k) m) :=
      integrableOn_const (hs := ((measure_mono hsub).trans_lt measure_ball_lt_top).ne)
    have hdiff_eq :
        (∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ) -
          (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x⟫_ℝ) =
        (∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ) -
          (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x - g c_m⟫_ℝ) := by
      have h1 : (∫ x in scaledCube (ε k) (z k) m,
            ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ) =
          (∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ) -
            (∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g c_m⟫_ℝ) := by
        rw [← integral_sub (hint_F m hm) hint_Fc]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_right _ _ _)
      have h2 : (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x - g c_m⟫_ℝ) =
          (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x⟫_ℝ) -
            (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g c_m⟫_ℝ) := by
        rw [← integral_sub (hint_Fbar m hm) hint_Fbarc]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_sub_right _ _ _)
      rw [h1, h2, hconst_eq]; ring
    rw [hdiff_eq]
    have hterm1 : |∫ x in scaledCube (ε k) (z k) m,
          ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ| ≤ (ε k) ^ d * L1F * η := by
      have hint1 : IntegrableOn (fun x ↦ ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ)
          (scaledCube (ε k) (z k) m) :=
        ((hint_F m hm).sub hint_Fc).congr_fun (fun x _ ↦ (inner_sub_right _ _ _).symm)
          (measurableSet_scaledCube (ε k) (hε_pos k) (z k) m)
      have hdom1 : IntegrableOn (fun x ↦ ‖F (torusProj ((ε k)⁻¹ • x + z k))‖ * η)
          (scaledCube (ε k) (z k) m) :=
        (hF_m.norm.integrable one_le_two).mul_const η
      calc |∫ x in scaledCube (ε k) (z k) m,
              ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ|
          ≤ ∫ x in scaledCube (ε k) (z k) m,
              |⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in scaledCube (ε k) (z k) m,
              ‖F (torusProj ((ε k)⁻¹ • x + z k))‖ * η := by
            refine setIntegral_mono_on hint1.abs hdom1
              (measurableSet_scaledCube (ε k) (hε_pos k) (z k) m) fun x hx ↦ ?_
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left
                (by rw [← dist_eq_norm]; exact (hdist_m x hx).le) (norm_nonneg _))
        _ = (ε k) ^ d * L1F * η := by
            rw [integral_mul_const, setIntegral_scaledCube_torusProj (ε k) (hε_pos k) (z k) m
              (fun y ↦ ‖F y‖), smul_eq_mul]
    have hterm2 : |∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x - g c_m⟫_ℝ| ≤
        (ε k) ^ d * ‖Fbar‖ * η := by
      have hint2 : IntegrableOn (fun x ↦ ⟪Fbar, g x - g c_m⟫_ℝ) (scaledCube (ε k) (z k) m) :=
        ((hint_Fbar m hm).sub hint_Fbarc).congr_fun (fun x _ ↦ (inner_sub_right _ _ _).symm)
          (measurableSet_scaledCube (ε k) (hε_pos k) (z k) m)
      have hdom2 : IntegrableOn (fun _ ↦ ‖Fbar‖ * η) (scaledCube (ε k) (z k) m) :=
        integrableOn_const (hs := ((measure_mono hsub).trans_lt measure_ball_lt_top).ne)
      calc |∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x - g c_m⟫_ℝ|
          ≤ ∫ x in scaledCube (ε k) (z k) m, |⟪Fbar, g x - g c_m⟫_ℝ| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x in scaledCube (ε k) (z k) m, ‖Fbar‖ * η := by
            refine setIntegral_mono_on hint2.abs hdom2
              (measurableSet_scaledCube (ε k) (hε_pos k) (z k) m) fun x hx ↦ ?_
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left
                (by rw [← dist_eq_norm]; exact (hdist_m x hx).le) (norm_nonneg _))
        _ = (ε k) ^ d * ‖Fbar‖ * η := by
            have hvol := setIntegral_scaledCube_torusProj (ε k) (hε_pos k) (z k) m
              (fun _ : UnitAddTorus (Fin d) ↦ ‖Fbar‖ * η)
            rw [hvol, integral_const, periodicBoxMeasure_real_univ d zero_le_one, one_pow,
              one_smul, smul_eq_mul]
            ring
    calc |(∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ) -
            (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x - g c_m⟫_ℝ)|
        ≤ |∫ x in scaledCube (ε k) (z k) m, ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x - g c_m⟫_ℝ| +
          |∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x - g c_m⟫_ℝ| := abs_sub _ _
      _ ≤ (ε k) ^ d * L1F * η + (ε k) ^ d * ‖Fbar‖ * η := add_le_add hterm1 hterm2
      _ = (ε k) ^ d * (L1F + ‖Fbar‖) * η := by ring
  have hεk_nn : 0 ≤ ε k := (hε_pos k).le
  calc |∑ m ∈ S, ((∫ x in scaledCube (ε k) (z k) m,
          ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ) -
          (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x⟫_ℝ))|
      ≤ ∑ m ∈ S, |(∫ x in scaledCube (ε k) (z k) m,
          ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ) -
          (∫ x in scaledCube (ε k) (z k) m, ⟪Fbar, g x⟫_ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ S, ((ε k) ^ d * (L1F + ‖Fbar‖) * η) := Finset.sum_le_sum hcube_bound
    _ = ((S.card : ℝ) * (ε k) ^ d) * (L1F + ‖Fbar‖) * η := by simp [Finset.sum_const]; ring
    _ ≤ (2 * RB + 5 * ε k) ^ d * (L1F + ‖Fbar‖) * η := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (card_coveringIndices_mul_pow_le hRB (hε_pos k) (z k))
            (by positivity)) hη_pos.le
    _ ≤ M_vol * (L1F + ‖Fbar‖) * η := by
        have hpow : (2 * RB + 5 * ε k) ^ d ≤ (2 * RB + 5) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity)) hη_pos.le
    _ < δ := by
        dsimp only [η]
        have hdenom : 0 < 2 * (M_vol * (L1F + ‖Fbar‖) + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hdenom]
        nlinarith [hδ]

private lemma abs_integral_inner_sub_le {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {F_lp : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict s)}
    {f h₁ h₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : (F_lp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict s] f)
    (h₁m : MemLp h₁ 2 (volume.restrict s)) (h₂m : MemLp h₂ 2 (volume.restrict s)) :
    |(∫ x in s, ⟪f x, h₁ x⟫_ℝ) - (∫ x in s, ⟪f x, h₂ x⟫_ℝ)| ≤
      ‖F_lp‖ * ‖h₁m.toLp h₁ - h₂m.toLp h₂‖ := by
  have hinner : ⟪F_lp, h₁m.toLp h₁ - h₂m.toLp h₂⟫_ℝ =
      (∫ x in s, ⟪f x, h₁ x⟫_ℝ) - (∫ x in s, ⟪f x, h₂ x⟫_ℝ) := by
    rw [inner_sub_right, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hf, h₁m.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_comm]
    · refine integral_congr_ae ?_
      filter_upwards [hf, h₂m.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_comm]
  rw [← hinner]
  exact abs_real_inner_le_norm _ _

private lemma exists_continuous_approx_indicator {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R)
    (ψ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hψ_ext_B : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2))))
    {η : ℝ} (hη_pos : 0 < η) :
    ∃ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hg_memB : MemLp g 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2)))),
      Continuous g ∧ HasCompactSupport g ∧
      tsupport g ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2) ∧
      ‖hψ_ext_B.toLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ) - hg_memB.toLp g‖ ≤ η := by
  have hB_bdd : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2)) :=
    Metric.isBounded_ball
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2))) :=
    isFiniteMeasure_restrict.mpr hB_bdd.measure_lt_top.ne
  let χ_cut : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max 0 (min 1 (R + 1 - ‖x‖))
  have hχ_cont : Continuous χ_cut := by unfold χ_cut; fun_prop
  have hχ_01 : ∀ x, 0 ≤ χ_cut x ∧ χ_cut x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), χ_cut x = 1 := fun x hx ↦ by
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hΩR hx
    simp only [χ_cut, min_eq_left (by linarith : (1 : ℝ) ≤ R + 1 - ‖x‖), max_eq_right zero_le_one]
  have hχ_supp : tsupport χ_cut ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2) := by
    refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith : R + 1 < R + 2))
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    apply hx
    simp only [χ_cut, min_eq_right (by linarith : R + 1 - ‖x‖ ≤ 1),
      max_eq_left (by linarith : R + 1 - ‖x‖ ≤ 0)]
  have hψ_ext_mem : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ) 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp ψ)
  obtain ⟨g₀, hg₀_cpt, hη_le, hg₀_cont, -⟩ :=
    hψ_ext_mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ χ_cut x • g₀ x
  have hg_cont : Continuous g := hχ_cont.smul hg₀_cont
  have hsupp_sub : Function.support g ⊆ Function.support χ_cut := fun x hx h0 ↦
    hx (by simp only [g, h0, zero_smul])
  have hg_sub : tsupport g ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2) :=
    (closure_mono hsupp_sub).trans hχ_supp
  have hg_cpt : HasCompactSupport g :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2)).of_isClosed_subset
      isClosed_closure (hg_sub.trans Metric.ball_subset_closedBall)
  have hg_memB : MemLp g 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2))) :=
    memLp_of_continuous_compact hg_cont hB_bdd.isCompact_closure
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx ↦ subset_closure hx)
  refine ⟨g, hg_memB, hg_cont, hg_cpt, hg_sub, ?_⟩
  have hdiff_eq : (⇑(hψ_ext_B.toLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ) -
      hg_memB.toLp g) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball 0 (R + 2))]
      (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ - g := by
    filter_upwards [Lp.coeFn_sub (hψ_ext_B.toLp _) (hg_memB.toLp g),
      hψ_ext_B.coeFn_toLp, hg_memB.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
  rw [Lp.norm_def, eLpNorm_congr_ae hdiff_eq]
  have hle : eLpNorm ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ - g) 2
      (volume.restrict (Metric.ball 0 (R + 2))) ≤ ENNReal.ofReal η := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_mono
      (hψ_ext_mem.aestronglyMeasurable.sub hg_cont.aestronglyMeasurable) fun x ↦ ?_).trans hη_le
    simp only [Pi.sub_apply, g]
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · rw [hχ_one x hx, one_smul]
    · rw [Set.indicator_of_notMem hx, zero_sub, zero_sub, norm_neg, norm_neg, norm_smul,
        Real.norm_of_nonneg (hχ_01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_01 x).2
  calc (eLpNorm ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ - g) 2
        (volume.restrict (Metric.ball 0 (R + 2)))).toReal
      ≤ (ENNReal.ofReal η).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = η := ENNReal.toReal_ofReal hη_pos.le

/-- **Shift-Uniform Periodic Riemann–Lebesgue Lemma**: for any bounded open `Ω ⊆ ℝ^d`,
`F ∈ L²(𝕋^d; ℝ^d)`, `ψ ∈ L²(Ω; ℝ^d)`, sequence `ε_k → 0⁺`, and arbitrary shifts `z_k ∈ ℝ^d`,
`∫_Ω ⟪F(π(ε_k⁻¹ x + z_k)), ψ(x)⟫ dx → ∫_Ω ⟪∫_{𝕋^d} F, ψ(x)⟫ dx`. -/
theorem tendsto_integral_pullback_inner {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (UnitAddTorus.periodicBoxMeasure d (1 : ℝ)))
    (ψ : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0))
    (z : ℕ → EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪F (torusProj ((ε k)⁻¹ • x + z k)), ψ x⟫_ℝ)
      atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∫ y, F y ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ)), ψ x⟫_ℝ)) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hΩR : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 0))
  have hRB : 0 ≤ R + 2 := by linarith
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 (R + 2), Metric.isOpen_ball⟩
  have hB_bdd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
  have hΩB : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 (R + 2) :=
    hΩR.trans (Metric.ball_subset_ball (by linarith))
  have hψ_ext_B : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2))) :=
    ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp ψ)).restrict _
  have hrew_ΩB : ∀ (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪h x, ψ x⟫_ℝ) =
        ∫ x in Metric.ball 0 (R + 2),
          ⟪h x, (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ := fun h ↦ by
    have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪h x, ψ x⟫_ℝ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪h x, (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        simp only [Set.indicator_of_mem hx]
    rw [h1]
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (f := fun x ↦ ⟪h x, (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet hΩB
      (Eventually.of_forall fun x hx ↦ by
        simp only [Set.indicator_of_notMem hx.2, inner_zero_right])).symm
  simp_rw [hrew_ΩB]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2))) :=
    isFiniteMeasure_restrict.mpr hB_bdd.measure_lt_top.ne
  set Fbar : EuclideanSpace ℝ (Fin d) := ∫ y, F y ∂(UnitAddTorus.periodicBoxMeasure d (1 : ℝ))
  have hFbar_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ Fbar) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 2))) := memLp_const Fbar
  set A_const : ℝ := (2 * (R + 2) + 5) ^ ((d : ℝ) / 2) * ‖F‖
  set B_const : ℝ := ‖hFbar_mem.toLp (fun _ ↦ Fbar)‖
  have hA_nn : 0 ≤ A_const := by positivity
  have hB_nn : 0 ≤ B_const := norm_nonneg _
  set C_unif : ℝ := A_const + B_const + 1
  have hC_unif_pos : 0 < C_unif := by linarith
  set η : ℝ := δ / (3 * C_unif)
  have hη_pos : 0 < η := div_pos hδ (by linarith)
  obtain ⟨g, hg_memB, hg_cont, hg_cpt, hg_sub, hdiff_norm⟩ :=
    exists_continuous_approx_indicator Ω hΩR ψ hψ_ext_B hη_pos
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_pullback_inner_continuous hRB F hε_pos hε_lim z g hg_cont hg_cpt hg_sub)
    (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hε_lim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hε1 : ε k ≤ 1 := (hN₂ k ((le_max_right N₁ N₂).trans hk)).le
  have hmid : |(∫ x in Metric.ball 0 (R + 2), ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ) -
      (∫ x in Metric.ball 0 (R + 2), ⟪Fbar, g x⟫_ℝ)| < δ / 3 := by
    have h := hN₁ k ((le_max_left N₁ N₂).trans hk)
    rwa [Real.dist_eq] at h
  have hFk_norm : ‖pullbackL2 B hB_bdd (ε k) (hε_pos k) (z k) F‖ ≤ A_const :=
    (norm_pullbackL2_le_of_subset_ball hRB subset_rfl hB_bdd (ε k) (hε_pos k) (z k) F).trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by have := hε_pos k; linarith) (by linarith) (by positivity))
        (norm_nonneg F))
  have htail1 : |(∫ x in Metric.ball 0 (R + 2),
        ⟪F (torusProj ((ε k)⁻¹ • x + z k)),
          (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ) -
      (∫ x in Metric.ball 0 (R + 2), ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ)| ≤
      A_const * η :=
    (abs_integral_inner_sub_le (pullbackL2_apply_ae B hB_bdd (ε k) (hε_pos k) (z k) F)
      hψ_ext_B hg_memB).trans (mul_le_mul hFk_norm hdiff_norm (norm_nonneg _) hA_nn)
  have htail2 : |(∫ x in Metric.ball 0 (R + 2),
        ⟪Fbar, (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ) -
      (∫ x in Metric.ball 0 (R + 2), ⟪Fbar, g x⟫_ℝ)| ≤ B_const * η :=
    (abs_integral_inner_sub_le hFbar_mem.coeFn_toLp hψ_ext_B hg_memB).trans
      (mul_le_mul_of_nonneg_left hdiff_norm hB_nn)
  have hCη : (A_const + B_const) * η < δ / 3 := by
    have hdenom : 0 < 3 * C_unif := by linarith
    have hlt : A_const + B_const < C_unif := by linarith
    calc (A_const + B_const) * η
        = (A_const + B_const) * δ / (3 * C_unif) := by rw [mul_div_assoc']
      _ < C_unif * δ / (3 * C_unif) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hδ) hdenom
      _ = δ / 3 := by field_simp [hC_unif_pos.ne']
  rw [Real.dist_eq]
  have htri1 := abs_sub_le
    (∫ x in Metric.ball 0 (R + 2), ⟪F (torusProj ((ε k)⁻¹ • x + z k)),
      (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ)
    (∫ x in Metric.ball 0 (R + 2), ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ)
    (∫ x in Metric.ball 0 (R + 2), ⟪Fbar, (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ)
  have htri2 := abs_sub_le
    (∫ x in Metric.ball 0 (R + 2), ⟪F (torusProj ((ε k)⁻¹ • x + z k)), g x⟫_ℝ)
    (∫ x in Metric.ball 0 (R + 2), ⟪Fbar, g x⟫_ℝ)
    (∫ x in Metric.ball 0 (R + 2), ⟪Fbar, (Ω : Set (EuclideanSpace ℝ (Fin d))).indicator ψ x⟫_ℝ)
  rw [abs_sub_comm (∫ x in Metric.ball 0 (R + 2), ⟪Fbar, g x⟫_ℝ)] at htri2
  linarith

end RiemannLebesgue

end PaperLib.AvellanedaLin

