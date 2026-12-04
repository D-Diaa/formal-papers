/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Thom.Bijective

/-!
# First Chern Class and Gysin Periodicity on Classifying Spaces of Finite Cyclic Groups

Establishes the topological Gysin periodicity of the first Chern class `c₁(χ)` of any faithful
one-dimensional unitary character `χ : C ↪ Circle` of a finite cyclic group `C`, over `ℤ` and over
every commutative ring `R`:

1. **Deleted Line-Bundle Acyclicity**:
   identifies the unit sphere bundle of the tautological line bundle over `ClassifyingStage C M`
   classified by `unitaryOneDim χ` with the compact quotient `(MilnorStage C M × Circle) / C`,
   covers it by two open arcs along `[x, z] ↦ z^|C|`, and applies Mayer–Vietoris together with
   `isZero_singularCohomology_milnorStage` to prove
   `isZero_singularCohomology_zeroSectionCompl_cyclicLine` (`H^k(E^\times; A) = 0` for `2 ≤ k`,
   `k + 2 ≤ M`).
2. **Gysin Periodicity on `BC`**:
   combines `IsThomClass.bijective_thomMap`, `ThomIsomorphism` Gysin exactness, and
   `bijective_singularCohomologyMap_classifyingStageIncl` to prove that cupping with
   `cyclicLineChern χ` (resp. `cyclicLineChernMod χ R`) is surjective `H⁰ → H²` and bijective
   `Hʲ → Hʲ⁺²` for every `j ≥ 1`.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Matrix Module MonoidalCategory Set Topology
open TauCeti TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexChernClass
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
open scoped BigOperators InnerProductSpace Matrix Simplicial Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Deleted Line-Bundle Acyclicity on `ClassifyingStage C M` -/

section CyclicSphereBundleVanishing

/-- One-dimensional unitary representation `C →* U(1)` attached to a character `χ : C →* Circle`
(`\label{def:sct-ccg-unitary-one}`). -/
def unitaryOneDim {C : Type*} [Group C] (χ : C →* Circle) :
    C →* Matrix.unitaryGroup (Fin 1) ℂ where
  toFun c := ⟨Matrix.diagonal fun _ ↦ (χ c : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq]
    change star (χ c : ℂ) * (χ c : ℂ) = 1
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe,
      one_pow, Complex.ofReal_one]⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i; fin_cases j; simp
  map_mul' a b := Subtype.ext <| by
    ext i j; fin_cases i; fin_cases j
    simp [Circle.coe_mul]

/-- Integral first Chern class `c₁(χ) ∈ H²(BC; ℤ)` of a character `χ : C →* Circle`
(`\label{def:sct-ccg-c1}`). -/
def cyclicLineChern {C : Type} [Group C] (χ : C →* Circle) :
    (TopCat.of (classifyingSpace C)).singularCohomology mZ ℤ mZ 2 :=
  TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
    (TopCat.ofHom (classifyingMapOfUnitary (unitaryOneDim χ))) 2 (buChernClass 1)

/-- Ring-coefficient first Chern class `c₁(χ)_R ∈ H²(BC; R)` of a character `χ : C →* Circle`
(`\label{def:sct-ccg-c1}`). -/
def cyclicLineChernMod {C : Type} [Group C] (χ : C →* Circle) (R : Type) [CommRing R] :
    (TopCat.of (classifyingSpace C)).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) 2 :=
  singularCohomologyIntToRing (TopCat.of (classifyingSpace C)) R 2 (cyclicLineChern χ)

@[simp] theorem cyclicLineChernMod_eq {C : Type} [Group C] (χ : C →* Circle)
    (R : Type) [CommRing R] :
    cyclicLineChernMod χ R =
      singularCohomologyIntToRing (TopCat.of (classifyingSpace C)) R 2 (cyclicLineChern χ) := by
  unfold cyclicLineChernMod; rfl

/-- Restricting `cyclicLineChern χ` along `classifyingStageIncl C M` recovers `firstChernLine`
of `unitaryStageGrassmann (unitaryOneDim χ) hM` (`\label{lem:sct-ccg-stage-c1}`). -/
theorem classifyingStageIncl_cyclicLineChern {C : Type} [Group C] (χ : C →* Circle)
    {M : ℕ} (hM : 1 ≤ M) :
    TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
        (TopCat.ofHom (classifyingStageIncl C M)) 2 (cyclicLineChern χ) =
      firstChernLine (unitaryStageGrassmann (unitaryOneDim χ) hM) := by
  unfold cyclicLineChern
  rw [← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp]
  have hEq : TopCat.ofHom (classifyingStageIncl C M) ≫
      TopCat.ofHom (classifyingMapOfUnitary (unitaryOneDim χ)) =
      TopCat.ofHom ((grassmannToComplexBU (Nat.le_mul_of_pos_left 1 hM)).comp
        (unitaryStageGrassmann (unitaryOneDim χ) hM)) := by
    apply TopCat.ext; intro b
    exact (congrFun (congrArg DFunLike.coe
      (grassmannToComplexBU_comp_unitaryStageGrassmann (unitaryOneDim χ) hM)) b).symm
  rw [hEq]
  exact (singularCohomologyMap_comp_grassmannToComplexBU_buChernClass
      (Nat.le_mul_of_pos_left 1 hM) (unitaryStageGrassmann (unitaryOneDim χ) hM) 1).trans
    (chernClass_one_eq_firstChernLine _)

/-- Diagonal `C`-orbit equivalence relation on `MilnorStage C M × Circle`:
`(x₁, z₁) ~ (x₂, z₂)` iff `∃ c : C, x₂ = c • x₁ ∧ z₂ = (χ c)⁻¹ * z₁`. -/
private def cyclicSphereSetoid {C : Type} [Group C] (χ : C →* Circle) (M : ℕ) :
    Setoid (MilnorStage C M × Circle) where
  r p q := ∃ c : C, q.1 = c • p.1 ∧ q.2 = (χ c)⁻¹ * p.2
  iseqv :=
    { refl := fun p ↦ ⟨1, by simp, by simp⟩
      symm := fun ⟨c, hx, hz⟩ ↦ ⟨c⁻¹, by rw [hx, inv_smul_smul], by
        rw [hz, map_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩
      trans := fun ⟨c₁, hx₁, hz₁⟩ ⟨c₂, hx₂, hz₂⟩ ↦
        ⟨c₂ * c₁, by rw [hx₂, hx₁, mul_smul], by
          rw [hz₂, hz₁, map_mul, _root_.mul_inv_rev, mul_comm (χ c₁)⁻¹ (χ c₂)⁻¹, mul_assoc]⟩ }

/-- Quotient unit sphere bundle `(MilnorStage C M × Circle) / C`
(`\label{def:sct-ccg-sphere}`). -/
private def CyclicSphereStage {C : Type} [Group C] (χ : C →* Circle) (M : ℕ) : Type :=
  Quotient (cyclicSphereSetoid χ M)

private instance instTopologicalSpaceCyclicSphereStage {C : Type} [Group C] (χ : C →* Circle)
    (M : ℕ) : TopologicalSpace (CyclicSphereStage χ M) :=
  inferInstanceAs (TopologicalSpace (Quotient (cyclicSphereSetoid χ M)))

private instance instCompactSpaceCyclicSphereStage {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (M : ℕ) : CompactSpace (CyclicSphereStage χ M) :=
  Quotient.compactSpace

/-- The tautological line bundle over `ClassifyingStage C M` classified by `unitaryOneDim χ`. -/
private abbrev cyclicStageBundle {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M) :
    ClassifyingStage C M → Type :=
  (⇑(unitaryStageGrassmann (unitaryOneDim χ) hM)) *ᵖ (Tautological ℂ 1 (M * 1))

/-- Unit vector `e(x) ∈ ℂ^{M * 1}` spanning the tautological line at `[x]`. -/
private def stageLineVec {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (x : MilnorStage C M) : EuclideanSpace ℂ (Fin (M * 1)) :=
  WithLp.toLp 2 ((unitaryStageFrame (unitaryOneDim χ) hM x).1 0)

private lemma norm_stageLineVec {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (x : MilnorStage C M) : ‖stageLineVec χ hM x‖ = 1 :=
  (unitaryStageFrame (unitaryOneDim χ) hM x).2.1 0

private lemma stageLineVec_smul {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (c : C) (x : MilnorStage C M) :
    stageLineVec χ hM (c • x) = (χ c : ℂ) • stageLineVec χ hM x := by
  apply WithLp.ofLp_injective 2; funext p
  have hsm := congrFun (congrFun (congrArg Subtype.val
    (unitaryStageFrame_smul (unitaryOneDim χ) hM c x)) 0) p
  simp only [stageLineVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul]
  rw [hsm]
  simp [unitaryOneDim]

private lemma stageLineVec_mem {C : Type} [Group C] (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M)
    (x : MilnorStage C M) :
    stageLineVec χ hM x ∈
      (unitaryStageGrassmann (unitaryOneDim χ) hM (classifyingStageProj C M x)).toEuclidean := by
  rw [unitaryStageGrassmann_proj, finiteGrassmannian.mem_toEuclidean]
  simp only [stageLineVec, WithLp.ofLp_toLp, coe_frameSpan, coe_toFullRankFrame]
  exact Submodule.subset_span ⟨0, rfl⟩

private lemma eq_inner_smul_stageLineVec {C : Type} [Group C] (χ : C →* Circle) {M : ℕ}
    (hM : 1 ≤ M) (x : MilnorStage C M) (v : EuclideanSpace ℂ (Fin (M * 1)))
    (hv : v ∈ (unitaryStageGrassmann (unitaryOneDim χ) hM
      (classifyingStageProj C M x)).toEuclidean) :
    v = inner ℂ (stageLineVec χ hM x) v • stageLineVec χ hM x := by
  have heNe : stageLineVec χ hM x ≠ 0 := fun h ↦ by
    have := norm_stageLineVec χ hM x; rw [h, norm_zero] at this; norm_num at this
  have hSpan : (unitaryStageGrassmann (unitaryOneDim χ) hM
      (classifyingStageProj C M x)).toEuclidean = ℂ ∙ stageLineVec χ hM x := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (stageLineVec_mem χ hM x))) ?_).symm
    rw [finrank_span_singleton heNe, finiteGrassmannian.finrank_toEuclidean]
  rw [hSpan, Submodule.mem_span_singleton] at hv
  obtain ⟨α, rfl⟩ := hv
  simp [inner_self_eq_norm_sq_to_K, norm_stageLineVec]

/-- Homotopy equivalence `zeroSectionCompl (Fin 1 → ℂ) (cyclicStageBundle χ hM) ≃ₕ
CyclicSphereStage χ M` (`\label{lem:sct-ccg-sphere-hequiv}`). -/
private def zeroSectionComplEquivCyclicSphere {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M) :
    ContinuousMap.HomotopyEquiv
      ↥(zeroSectionCompl (Fin 1 → ℂ) (cyclicStageBundle χ hM)) (CyclicSphereStage χ M) := by
  let fM := unitaryStageGrassmann (unitaryOneDim χ) hM
  let E := cyclicStageBundle χ hM
  let pGr : finiteGrassmannian ℂ 1 (M * 1) →
      EuclideanSpace ℂ (Fin (M * 1)) →L[ℂ] EuclideanSpace ℂ (Fin (M * 1)) :=
    fun V ↦ V.toEuclidean.starProjection
  let emb : TotalSpace (Fin 1 → ℂ) E →
      ClassifyingStage C M × (finiteGrassmannian ℂ 1 (M * 1) × EuclideanSpace ℂ (Fin (M * 1))) :=
    fun v ↦ (v.proj, (fM v.proj, v.2.1))
  have hEmb : Topology.IsEmbedding emb := by
    have h1 := inducing_pullbackTotalSpaceEmbedding (B := finiteGrassmannian ℂ 1 (M * 1))
      (F := Fin 1 → ℂ) (E := Tautological ℂ 1 (M * 1)) (⇑fM)
    have h2 := isEmbedding_totalSpace_range (𝕜 := ℂ) (Fin 1 → ℂ) pGr
    refine ⟨(Topology.IsInducing.prodMap Topology.IsInducing.id h2.isInducing).comp h1,
      fun u v h ↦ ?_⟩
    cases u; cases v; simp only [emb, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, h2⟩; congr 1; exact Subtype.ext h2
  have : T2Space (TotalSpace (Fin 1 → ℂ) E) := hEmb.t2Space
  let S : Set (TotalSpace (Fin 1 → ℂ) E) := {v | ‖v.2.1‖ = 1}
  have hSubS : S ⊆ zeroSectionCompl (Fin 1 → ℂ) E := fun v hv ↦ by
    rw [mem_zeroSectionCompl]
    intro h0
    have : (v.2.1 : EuclideanSpace ℂ (Fin (M * 1))) = 0 := congrArg Subtype.val h0
    rw [Set.mem_ofPred_eq, this, norm_zero] at hv
    norm_num at hv
  have hNormCont : Continuous fun v : TotalSpace (Fin 1 → ℂ) E ↦ ‖v.2.1‖ :=
    continuous_norm.comp (continuous_snd.comp (continuous_snd.comp hEmb.continuous))
  have hPos (v : zeroSectionCompl (Fin 1 → ℂ) E) : 0 < ‖v.1.2.1‖ := by
    rw [norm_pos_iff]
    intro h0
    exact (mem_zeroSectionCompl.mp v.2) (Subtype.ext h0)
  -- Step 1: Radial deformation retraction `zeroSectionCompl ≃ₕ S`.
  let toSFun : ↥(zeroSectionCompl (Fin 1 → ℂ) E) → TotalSpace (Fin 1 → ℂ) E := fun v ↦
    TotalSpace.mk' (Fin 1 → ℂ) v.1.proj
      ⟨((‖v.1.2.1‖⁻¹ : ℝ) : ℂ) • v.1.2.1, Submodule.smul_mem _ _ v.1.2.2⟩
  have hToSCont : Continuous toSFun :=
    hEmb.continuous_iff.mpr <|
      (FiberBundle.continuous_proj _ _ |>.comp continuous_subtype_val).prodMk <|
      (fM.continuous.comp (FiberBundle.continuous_proj _ _ |>.comp continuous_subtype_val)).prodMk
      ((Complex.continuous_ofReal.comp ((hNormCont.comp continuous_subtype_val).inv₀
          fun v ↦ (hPos v).ne')).smul
        (continuous_snd.comp (continuous_snd.comp
          (hEmb.continuous.comp continuous_subtype_val))))
  have hToSMem (v : ↥(zeroSectionCompl (Fin 1 → ℂ) E)) : toSFun v ∈ S := by
    change ‖((‖v.1.2.1‖⁻¹ : ℝ) : ℂ) • v.1.2.1‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hPos v)),
      inv_mul_cancel₀ (hPos v).ne']
  let toS : C(↥(zeroSectionCompl (Fin 1 → ℂ) E), ↥S) :=
    ⟨fun v ↦ ⟨toSFun v, hToSMem v⟩, hToSCont.subtype_mk hToSMem⟩
  let ofS : C(↥S, ↥(zeroSectionCompl (Fin 1 → ℂ) E)) := ContinuousMap.inclusion hSubS
  have hRightS : toS.comp ofS = ContinuousMap.id ↥S := by
    apply ContinuousMap.ext; intro v; apply Subtype.ext; apply hEmb.injective
    cases v with | mk v hv =>
    cases v with | mk b w =>
    have hw1 : ‖w.1‖ = 1 := hv
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change ((‖w.1‖⁻¹ : ℝ) : ℂ) • w.1 = w.1
    rw [hw1, inv_one, Complex.ofReal_one, one_smul]
  have hHPos (p : unitInterval × ↥(zeroSectionCompl (Fin 1 → ℂ) E)) :
      0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖p.2.1.2.1‖⁻¹ := by
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hi : 0 < ‖p.2.1.2.1‖⁻¹ := inv_pos.mpr (hPos p.2)
    by_cases h0 : (p.1 : ℝ) = 0
    · rw [h0]; linarith
    · have : 0 < (p.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      nlinarith
  let hRadFun : unitInterval × ↥(zeroSectionCompl (Fin 1 → ℂ) E) → TotalSpace (Fin 1 → ℂ) E :=
    fun p ↦ TotalSpace.mk' (Fin 1 → ℂ) p.2.1.proj
      ⟨((((p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖p.2.1.2.1‖⁻¹ : ℝ) : ℂ)) • p.2.1.2.1,
        Submodule.smul_mem _ _ p.2.1.2.2⟩
  have hRadCont : Continuous hRadFun :=
    hEmb.continuous_iff.mpr <|
      (FiberBundle.continuous_proj _ _ |>.comp
        (continuous_subtype_val.comp continuous_snd)).prodMk
      ((fM.continuous.comp (FiberBundle.continuous_proj _ _ |>.comp
          (continuous_subtype_val.comp continuous_snd))).prodMk
        ((Complex.continuous_ofReal.comp
            ((continuous_subtype_val.comp continuous_fst).add
              ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                ((hNormCont.comp (continuous_subtype_val.comp continuous_snd)).inv₀
                  fun p ↦ (hPos p.2).ne')))).smul
          (continuous_snd.comp (continuous_snd.comp
            (hEmb.continuous.comp (continuous_subtype_val.comp continuous_snd))))))
  have hRadMem (p : unitInterval × ↥(zeroSectionCompl (Fin 1 → ℂ) E)) :
      hRadFun p ∈ zeroSectionCompl (Fin 1 → ℂ) E := by
    rw [mem_zeroSectionCompl]; intro h0
    have h1 : (((p.1 : ℝ) + (1 - (p.1 : ℝ)) * ‖p.2.1.2.1‖⁻¹ : ℝ) : ℂ) • p.2.1.2.1 = 0 :=
      congrArg Subtype.val h0
    rcases smul_eq_zero.mp h1 with hc | hv0
    · exact (hHPos p).ne' (Complex.ofReal_eq_zero.mp hc)
    · exact (hPos p.2).ne' (by rw [hv0, norm_zero])
  let eRad : ContinuousMap.HomotopyEquiv ↥(zeroSectionCompl (Fin 1 → ℂ) E) ↥S :=
    { toFun := toS
      invFun := ofS
      left_inv := ⟨{
        toFun := fun p ↦ ⟨hRadFun p, hRadMem p⟩
        continuous_toFun := hRadCont.subtype_mk hRadMem
        map_zero_left := fun v ↦ Subtype.ext <| hEmb.injective <|
          Prod.ext rfl <| Prod.ext rfl <| by
          change ((((0 : ℝ) + (1 - (0 : ℝ)) * ‖v.1.2.1‖⁻¹ : ℝ) : ℂ)) • v.1.2.1 =
            ((‖v.1.2.1‖⁻¹ : ℝ) : ℂ) • v.1.2.1
          simp
        map_one_left := fun v ↦ Subtype.ext <| hEmb.injective <|
          Prod.ext rfl <| Prod.ext rfl <| by
          change ((((1 : ℝ) + (1 - (1 : ℝ)) * ‖v.1.2.1‖⁻¹ : ℝ) : ℂ)) • v.1.2.1 = v.1.2.1
          simp }⟩
      right_inv := hRightS ▸ ContinuousMap.Homotopic.refl _ }
  -- Step 2: Compact-to-T2 homeomorphism `CyclicSphereStage χ M ≃ₜ S`.
  let φRaw : MilnorStage C M × Circle → ↥S := fun p ↦
    ⟨TotalSpace.mk' (Fin 1 → ℂ) (classifyingStageProj C M p.1)
      ⟨(p.2 : ℂ) • stageLineVec χ hM p.1, by
        rw [Submodule.range_starProjection]
        exact Submodule.smul_mem _ _ (stageLineVec_mem χ hM p.1)⟩, by
      change ‖(p.2 : ℂ) • stageLineVec χ hM p.1‖ = 1
      rw [norm_smul, Circle.norm_coe, norm_stageLineVec, one_mul]⟩
  have hφRaw_cont : Continuous φRaw := by
    refine Continuous.subtype_mk (hEmb.continuous_iff.mpr ?_) _
    have hVecCont : Continuous (stageLineVec χ hM) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        (continuous_apply j).comp ((continuous_apply (0 : Fin 1)).comp
          (continuous_subtype_val.comp (unitaryStageFrame (unitaryOneDim χ) hM).continuous)))
    exact ((continuous_classifyingStageProj C M).comp continuous_fst).prodMk <|
      (fM.continuous.comp ((continuous_classifyingStageProj C M).comp continuous_fst)).prodMk <|
      (continuous_subtype_val.comp continuous_snd).smul (hVecCont.comp continuous_fst)
  have hφRaw_rel : ∀ p q : MilnorStage C M × Circle,
      (cyclicSphereSetoid χ M).r p q → φRaw p = φRaw q := by
    rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨c, rfl, rfl⟩
    apply Subtype.ext; apply hEmb.injective
    have hb : classifyingStageProj C M (c • x₁) = classifyingStageProj C M x₁ :=
      classifyingStageProj_smul M c x₁
    have hVec : ((z₁ : ℂ) • stageLineVec χ hM x₁ : EuclideanSpace ℂ (Fin (M * 1))) =
        ((((χ c)⁻¹ * z₁ : Circle) : ℂ)) • stageLineVec χ hM (c • x₁) := by
      rw [stageLineVec_smul, smul_smul]
      have hsc : ((((χ c)⁻¹ * z₁ : Circle) : ℂ)) * (χ c : ℂ) = (z₁ : ℂ) := by
        rw [← Circle.coe_mul, mul_comm (χ c)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [hsc]
    exact Prod.ext hb.symm (Prod.ext (congrArg fM hb.symm) hVec)
  let φ : CyclicSphereStage χ M → ↥S := Quotient.lift φRaw hφRaw_rel
  have hφ_cont : Continuous φ := continuous_quot_lift _ hφRaw_cont
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro a b hab
      obtain ⟨⟨x₁, z₁⟩, rfl⟩ := Quotient.exists_rep a
      obtain ⟨⟨x₂, z₂⟩, rfl⟩ := Quotient.exists_rep b
      have hb : classifyingStageProj C M x₁ = classifyingStageProj C M x₂ :=
        congrArg (fun v : ↥S ↦ v.1.proj) hab
      obtain ⟨c, rfl⟩ := MulAction.mem_orbit_iff.mp
        (((isQuotientCoveringMap_classifyingStageProj C M).apply_eq_iff_mem_orbit).mp hb.symm)
      have hvec : (z₁ : ℂ) • stageLineVec χ hM x₁ = (z₂ : ℂ) • stageLineVec χ hM (c • x₁) :=
        congrArg (fun v : ↥S ↦ v.1.2.1) hab
      rw [stageLineVec_smul, smul_smul] at hvec
      have heNe : stageLineVec χ hM x₁ ≠ 0 := fun h ↦ by
        have := norm_stageLineVec χ hM x₁; rw [h, norm_zero] at this; norm_num at this
      have hzC : (z₁ : ℂ) = (z₂ : ℂ) * (χ c : ℂ) := smul_left_injective ℂ heNe hvec
      have hz : z₂ = (χ c)⁻¹ * z₁ := by
        apply Subtype.ext
        rw [Circle.coe_mul, hzC, mul_comm (z₂ : ℂ), ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel,
          Circle.coe_one, one_mul]
      exact Quotient.sound ⟨c, rfl, hz⟩
    · intro ⟨⟨b, w⟩, hw⟩
      obtain ⟨x, rfl⟩ := classifyingStageProj_surjective C M b
      have hwMem : w.1 ∈ (fM (classifyingStageProj C M x)).toEuclidean :=
        (SetLike.ext_iff.mp (Submodule.range_starProjection _) w.1).mp w.2
      have hEq := eq_inner_smul_stageLineVec χ hM x w.1 hwMem
      set α : ℂ := inner ℂ (stageLineVec χ hM x) w.1
      have hαNorm : ‖α‖ = 1 := by
        have h1 : ‖w.1‖ = ‖α‖ := by rw [hEq, norm_smul, norm_stageLineVec, mul_one]
        exact h1.symm.trans hw
      let z : Circle := ⟨α, mem_sphere_zero_iff_norm.mpr hαNorm⟩
      refine ⟨⟦(x, z)⟧, Subtype.ext <| hEmb.injective <| Prod.ext rfl <| Prod.ext rfl hEq.symm⟩
  let eHomeo : CyclicSphereStage χ M ≃ₜ ↥S :=
    hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij)
  exact eRad.trans eHomeo.symm.toHomotopyEquiv

/-- Injective `χ : C ↪ Circle` on a finite group `C` of order `n` surjects onto the `n`-th roots
of unity in `Circle`. -/
private lemma existsUnique_char_eq_of_pow_eq_one {C : Type} [Group C] [Fintype C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (ζ : Circle) (hζ : ζ ^ Fintype.card C = 1) :
    ∃! c : C, χ c = ζ := by
  classical
  let n := Fintype.card C
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨1⟩
  let P : Polynomial ℂ := Polynomial.X ^ n - 1
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      hn.ne', ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hSub : (Finset.univ.image fun c : C ↦ (χ c : ℂ)) ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← Circle.coe_pow, ← map_pow, pow_card_eq_one, map_one, Circle.coe_one, sub_self]
  have hCardLe : P.roots.toFinset.card ≤ n := by
    calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ n := by
        have hdeg : (Polynomial.X ^ n - (1 : Polynomial ℂ)).natDegree ≤ max n 0 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        simpa using hdeg
  have hCardImg : (Finset.univ.image fun c : C ↦ (χ c : ℂ)).card = n := by
    have hInj : Function.Injective fun c : C ↦ (χ c : ℂ) := fun a b h ↦ hχ (Subtype.ext h)
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ]
  have hEqSet : Finset.univ.image (fun c : C ↦ (χ c : ℂ)) = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSub (by omega)
  have hζMem : (ζ : ℂ) ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← Circle.coe_pow, hζ, Circle.coe_one, sub_self]
  rw [← hEqSet, Finset.mem_image] at hζMem
  obtain ⟨c, _, hc⟩ := hζMem
  exact ⟨c, Subtype.ext hc, fun c' hc' ↦ hχ (hc'.trans (Subtype.ext hc).symm)⟩

/-- Any open subset `A ⊆ Circle` equipped with a continuous `|C|`-th root `r : A → Circle`
trivializes `q⁻¹(A) ⊆ CyclicSphereStage χ M` as `MilnorStage C M × A`
(`\label{lem:sct-ccg-arc-triv}`). -/
private def cyclicSpherePreimageHomeomorph {C : Type} [Group C] [Fintype C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (M : ℕ)
    (A : Set Circle) (hA : IsOpen A) (r : C(↥A, Circle))
    (hr : ∀ w : ↥A, (r w) ^ Fintype.card C = w.1) :
    let q : CyclicSphereStage χ M → Circle :=
      Quotient.lift (fun p ↦ p.2 ^ Fintype.card C) (by
        rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨c, _, rfl⟩
        rw [mul_pow, inv_pow, ← map_pow, pow_card_eq_one, map_one, inv_one, one_mul])
    ↥(q ⁻¹' A) ≃ₜ MilnorStage C M × ↥A := by
  intro q
  let n := Fintype.card C
  let proj : MilnorStage C M × Circle → CyclicSphereStage χ M :=
    Quotient.mk (cyclicSphereSetoid χ M)
  have hProjOpen : IsOpenMap proj := by
    intro W hW
    change IsOpen (proj ⁻¹' (proj '' W))
    have hPre : proj ⁻¹' (proj '' W) =
        ⋃ c : C, (fun p : MilnorStage C M × Circle ↦ (c • p.1, (χ c)⁻¹ * p.2)) '' W := by
      ext ⟨x, z⟩; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨x', z'⟩, hW', hrel⟩
        obtain ⟨c, hx, hz⟩ := Quotient.exact hrel
        exact ⟨c, ⟨x', z'⟩, hW', Prod.ext hx.symm hz.symm⟩
      · rintro ⟨c, ⟨x', z'⟩, hW', hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨x', z'⟩, hW', Quotient.sound ⟨c, rfl, rfl⟩⟩
    rw [hPre]
    refine isOpen_iUnion fun c ↦ ?_
    let hHomeo : MilnorStage C M × Circle ≃ₜ MilnorStage C M × Circle :=
      { toFun := fun p ↦ (c • p.1, (χ c)⁻¹ * p.2)
        invFun := fun p ↦ (c⁻¹ • p.1, χ c * p.2)
        left_inv := fun p ↦ Prod.ext (inv_smul_smul c p.1) (mul_inv_cancel_left (χ c) p.2)
        right_inv := fun p ↦ Prod.ext (smul_inv_smul c p.1) (inv_mul_cancel_left (χ c) p.2)
        continuous_toFun := (continuous_const_smul c |>.comp continuous_fst).prodMk
          (continuous_const.mul continuous_snd)
        continuous_invFun := (continuous_const_smul c⁻¹ |>.comp continuous_fst).prodMk
          (continuous_const.mul continuous_snd) }
    exact hHomeo.isOpenMap W hW
  let W0 : Set (MilnorStage C M × Circle) := {p | p.2 ^ n ∈ A}
  have hW0 : IsOpen W0 := hA.preimage ((continuous_pow n).comp continuous_snd)
  have hPow (z : Circle) (hz : z ^ n ∈ A) : (z * (r ⟨z ^ n, hz⟩)⁻¹) ^ n = 1 := by
    rw [mul_pow, inv_pow, hr, mul_inv_cancel]
  let cOf (z : Circle) (hz : z ^ n ∈ A) : C :=
    (existsUnique_char_eq_of_pow_eq_one χ hχ _ (hPow z hz)).choose
  have hcOf_spec (z : Circle) (hz : z ^ n ∈ A) : χ (cOf z hz) = z * (r ⟨z ^ n, hz⟩)⁻¹ :=
    (existsUnique_char_eq_of_pow_eq_one χ hχ _ (hPow z hz)).choose_spec.1
  have hcOf_eq (z : Circle) (hz : z ^ n ∈ A) (c : C) (hc : χ c = z * (r ⟨z ^ n, hz⟩)⁻¹) :
      cOf z hz = c :=
    ((existsUnique_char_eq_of_pow_eq_one χ hχ _ (hPow z hz)).choose_spec.2 c hc).symm
  let toRaw : ↥W0 → MilnorStage C M × ↥A := fun p ↦
    (cOf p.1.2 p.2 • p.1.1, ⟨p.1.2 ^ n, p.2⟩)
  have hToRaw_cont : Continuous toRaw := by
    classical
    have hFibOpen (c₀ : C) : IsOpen ((fun p : ↥W0 ↦ cOf p.1.2 p.2) ⁻¹' {c₀}) := by
      have hEq : (fun p : ↥W0 ↦ cOf p.1.2 p.2) ⁻¹' {c₀} =
          ⋂ c ∈ (Finset.univ.erase c₀ : Finset C),
            Set.ofPred fun p : ↥W0 ↦ p.1.2 * (r ⟨p.1.2 ^ n, p.2⟩)⁻¹ ≠ χ c := by
        ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
          Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_ofPred_eq]
        constructor
        · rintro rfl c hne hEq
          exact hne (hχ (((hcOf_spec p.1.2 p.2).trans hEq).symm))
        · intro h
          by_contra hne
          exact h (cOf p.1.2 p.2) hne (hcOf_spec p.1.2 p.2).symm
      rw [hEq]
      refine isOpen_biInter_finset fun c _ ↦ ?_
      have hMapCont : Continuous fun p : ↥W0 ↦ p.1.2 * (r ⟨p.1.2 ^ n, p.2⟩)⁻¹ :=
        (continuous_snd.comp continuous_subtype_val).mul
          (continuous_inv.comp (r.continuous.comp (Continuous.subtype_mk
            ((continuous_pow n).comp (continuous_snd.comp continuous_subtype_val)) fun p ↦ p.2)))
      exact isOpen_ne.preimage hMapCont
    have hActCont : Continuous fun p : ↥W0 ↦ cOf p.1.2 p.2 • p.1.1 := by
      rw [continuous_iff_continuousAt]
      intro p₀
      set c₀ := cOf p₀.1.2 p₀.2
      have hOn : ContinuousOn (fun p : ↥W0 ↦ cOf p.1.2 p.2 • p.1.1)
          ((fun p : ↥W0 ↦ cOf p.1.2 p.2) ⁻¹' {c₀}) := by
        refine ((continuous_const_smul c₀).comp
          (continuous_fst.comp continuous_subtype_val)).continuousOn.congr fun p hp ↦ ?_
        have hpc : cOf p.1.2 p.2 = c₀ := hp
        rw [hpc]; rfl
      exact hOn.continuousAt ((hFibOpen c₀).mem_nhds rfl)
    exact hActCont.prodMk (Continuous.subtype_mk
      ((continuous_pow n).comp (continuous_snd.comp continuous_subtype_val)) fun p ↦ p.2)
  let πA : ↥W0 → ↥(q ⁻¹' A) := fun p ↦ ⟨proj p.1, p.2⟩
  have hπA_quot : Topology.IsQuotientMap πA := by
    have hCont : Continuous πA := Continuous.subtype_mk
      (continuous_quot_mk.comp continuous_subtype_val) fun p ↦ p.2
    have hSurj : Function.Surjective πA := fun ⟨y, hy⟩ ↦ by
      obtain ⟨p, rfl⟩ := Quotient.exists_rep y; exact ⟨⟨p, hy⟩, rfl⟩
    have hOpen : IsOpenMap πA := fun U hU ↦ by
      have hqA : IsOpen (q ⁻¹' A) :=
        hA.preimage (continuous_quot_lift _ ((continuous_pow n).comp continuous_snd))
      refine hqA.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr ?_
      have hU' : IsOpen (Subtype.val '' U : Set (MilnorStage C M × Circle)) :=
        hW0.isOpenEmbedding_subtypeVal.isOpenMap U hU
      have hImg : Subtype.val '' (πA '' U) = proj '' (Subtype.val '' U) := by
        ext y; simp only [Set.mem_image, Subtype.exists, πA]
        constructor
        · rintro ⟨_, _, ⟨p, hp, hU, hEq⟩, rfl⟩
          exact ⟨p, ⟨p, hp, hU, rfl⟩, congrArg Subtype.val hEq⟩
        · rintro ⟨p, ⟨p', hp, hU, rfl⟩, rfl⟩
          exact ⟨proj p', hp, ⟨p', hp, hU, rfl⟩, rfl⟩
      rw [hImg]
      exact hProjOpen _ hU'
    exact hOpen.isQuotientMap hCont hSurj
  have hDesc : ∀ p₁ p₂ : ↥W0, πA p₁ = πA p₂ → toRaw p₁ = toRaw p₂ := by
    rintro ⟨⟨x₁, z₁⟩, hz₁⟩ ⟨⟨x₂, z₂⟩, hz₂⟩ hEq
    have hRel : (cyclicSphereSetoid χ M).r (x₁, z₁) (x₂, z₂) :=
      Quotient.exact (congrArg Subtype.val hEq)
    obtain ⟨d, rfl, rfl⟩ := hRel
    have hPowEq : ((χ d)⁻¹ * z₁) ^ n = z₁ ^ n := by
      rw [mul_pow, inv_pow, ← map_pow, pow_card_eq_one, map_one, inv_one, one_mul]
    have hc2 : cOf ((χ d)⁻¹ * z₁) hz₂ = cOf z₁ hz₁ * d⁻¹ := by
      refine hcOf_eq _ hz₂ (cOf z₁ hz₁ * d⁻¹) ?_
      rw [map_mul, map_inv, hcOf_spec z₁ hz₁, show (⟨((χ d)⁻¹ * z₁) ^ n, hz₂⟩ : ↥A) =
        ⟨z₁ ^ n, hz₁⟩ from Subtype.ext hPowEq, mul_comm _ (χ d)⁻¹, ← mul_assoc]
    exact Prod.ext (by simp only [toRaw, hc2, mul_smul, inv_smul_smul]) (Subtype.ext hPowEq.symm)
  let toF : ↥(q ⁻¹' A) → MilnorStage C M × ↥A := fun y ↦ toRaw (hπA_quot.surjective y).choose
  have htoF_πA (p : ↥W0) : toF (πA p) = toRaw p :=
    hDesc _ _ (hπA_quot.surjective (πA p)).choose_spec
  have htoF_cont : Continuous toF := hπA_quot.continuous_iff.mpr (hToRaw_cont.congr fun p ↦
    (htoF_πA p).symm)
  let invF : MilnorStage C M × ↥A → ↥(q ⁻¹' A) := fun p ↦
    ⟨proj (p.1, r p.2), by change (r p.2) ^ n ∈ A; rw [hr]; exact p.2.2⟩
  have hinvF_cont : Continuous invF := Continuous.subtype_mk
    (continuous_quot_mk.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))) _
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun y ↦ by
        obtain ⟨⟨⟨x, z⟩, hz⟩, rfl⟩ := hπA_quot.surjective y
        rw [htoF_πA]
        apply Subtype.ext
        change proj (cOf z hz • x, r ⟨z ^ n, hz⟩) = proj (x, z)
        refine Quotient.sound ⟨(cOf z hz)⁻¹, ?_, ?_⟩
        · simp [inv_smul_smul]
        · rw [map_inv, inv_inv, hcOf_spec z hz, mul_assoc, inv_mul_cancel, mul_one]
      right_inv := fun ⟨x, w⟩ ↦ by
        have hw : (r w) ^ n ∈ A := by rw [hr]; exact w.2
        have hEq : invF (x, w) = πA ⟨(x, r w), hw⟩ := rfl
        rw [hEq, htoF_πA]
        have hc1 : cOf (r w) hw = 1 := by
          refine hcOf_eq _ hw 1 ?_
          rw [map_one, show (⟨(r w) ^ n, hw⟩ : ↥A) = w from Subtype.ext (hr w), mul_inv_cancel]
        exact Prod.ext (by simp [toRaw, hc1]) (Subtype.ext (hr w))
      continuous_toFun := htoF_cont
      continuous_invFun := hinvF_cont }

/-- `Circle \ {-1}` is homeomorphic to `Set.Ioo (-π) π` (hence contractible). -/
private def circleMinusNegOneHomeomorph :
    ↥(Set.ofPred fun w : Circle ↦ w ≠ -1) ≃ₜ Set.Ioo (-Real.pi) Real.pi := by
  have hSlit (w : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1)) : (w.1 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : (w.1 : ℂ).im = 0
    · left
      have hre2 : (w.1 : ℂ).re ^ 2 = 1 := by
        have hnorm := Circle.norm_coe w.1
        have hsq : Complex.normSq (w.1 : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
        rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hsq
        exact hsq
      rcases sq_eq_one_iff.mp hre2 with h1 | hm1
      · linarith
      · exfalso; apply w.2; apply Subtype.ext; apply Complex.ext
        · simpa using hm1
        · simpa using him
    · right; exact him
  have hArgLt (w : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1)) :
      Complex.arg (w.1 : ℂ) < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ w.2 ?_
    rw [← Circle.exp_arg w.1, hpi]
    apply Subtype.ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  exact
    { toFun := fun w ↦ ⟨Complex.arg (w.1 : ℂ), Complex.neg_pi_lt_arg _, hArgLt w⟩
      invFun := fun θ ↦ ⟨Circle.exp θ.1, fun h ↦ by
        have h1 : Complex.arg (Circle.exp θ.1 : ℂ) = θ.1 :=
          Circle.arg_exp θ.2.1 θ.2.2.le
        rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at h1
        linarith [θ.2.2]⟩
      left_inv := fun w ↦ Subtype.ext (Circle.exp_arg w.1)
      right_inv := fun θ ↦ Subtype.ext (Circle.arg_exp θ.2.1 θ.2.2.le)
      continuous_toFun := Continuous.subtype_mk
        (Complex.continuousOn_arg.comp_continuous
          ((continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)).comp
            (continuous_subtype_val : Continuous fun w : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1) ↦
              w.1)) hSlit) _
      continuous_invFun := Continuous.subtype_mk
        (Circle.exp.continuous.comp continuous_subtype_val) _ }

private lemma contractibleSpace_circleMinusNegOne :
    ContractibleSpace ↥(Set.ofPred fun w : Circle ↦ w ≠ -1) :=
  have : Nonempty (Set.Ioo (-Real.pi) Real.pi) :=
    ⟨⟨0, by linarith [Real.pi_pos], Real.pi_pos⟩⟩
  have : ContractibleSpace (Set.Ioo (-Real.pi) Real.pi) :=
    (convex_Ioo (-Real.pi) Real.pi).contractibleSpace
      ⟨0, by linarith [Real.pi_pos], Real.pi_pos⟩
  circleMinusNegOneHomeomorph.contractibleSpace_iff.mpr inferInstance

private lemma contractibleSpace_circleMinusOne :
    ContractibleSpace ↥(Set.ofPred fun w : Circle ↦ w ≠ 1) := by
  let e : ↥(Set.ofPred fun w : Circle ↦ w ≠ 1) ≃ₜ ↥(Set.ofPred fun w : Circle ↦ w ≠ -1) :=
    { toFun := fun w ↦ ⟨-w.1, fun h ↦ w.2 (neg_inj.mp (by simpa using h))⟩
      invFun := fun w ↦ ⟨-w.1, fun h ↦ w.2 (neg_inj.mp (by simpa using h))⟩
      left_inv := fun w ↦ Subtype.ext (neg_neg w.1)
      right_inv := fun w ↦ Subtype.ext (neg_neg w.1)
      continuous_toFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _ }
  have := contractibleSpace_circleMinusNegOne
  exact e.contractibleSpace_iff.mpr inferInstance

private def circleMinusOneNegOneHomeomorph :
    ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) ≃ₜ (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) := by
  let f : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) →
      Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi := fun w ↦
    let θ := (circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).1
    if h : 0 < θ then ⟨true, ⟨θ, h, (circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).2.2⟩⟩
    else ⟨false, ⟨-θ, by
      have hne0 : θ ≠ 0 := fun h0 ↦ w.2.2 (Circle.arg_eq_zero.mp h0)
      have hlt : θ < 0 := lt_of_le_of_ne (not_lt.mp h) hne0
      linarith, by linarith [(circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).2.1]⟩⟩
  let g : (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) →
      ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) := fun p ↦
    match p with
    | ⟨true, θ⟩ => ⟨Circle.exp θ.1,
        (circleMinusNegOneHomeomorph.symm ⟨θ.1, by linarith [Real.pi_pos, θ.2.1], θ.2.2⟩).2,
        fun h ↦ by
          have := Circle.arg_exp (x := θ.1) (by linarith [Real.pi_pos, θ.2.1]) θ.2.2.le
          rw [h, Circle.arg_eq_zero.mpr rfl] at this; linarith [θ.2.1]⟩
    | ⟨false, θ⟩ => ⟨Circle.exp (-θ.1),
        (circleMinusNegOneHomeomorph.symm ⟨-θ.1, by linarith [θ.2.2],
          by linarith [Real.pi_pos, θ.2.1]⟩).2,
        fun h ↦ by
          have := Circle.arg_exp (x := -θ.1) (by linarith [θ.2.2])
            (by linarith [Real.pi_pos, θ.2.1])
          rw [h, Circle.arg_eq_zero.mpr rfl] at this; linarith [θ.2.1]⟩
  have hf_cont : Continuous f := by
    have hθ : Continuous fun w : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) ↦
        (circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).1 :=
      continuous_subtype_val.comp (circleMinusNegOneHomeomorph.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val fun w ↦ w.2.1))
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hpos : 0 < (circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).1
    · have hOpen : IsOpen (Set.ofPred fun u : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) ↦
          0 < (circleMinusNegOneHomeomorph ⟨u.1, u.2.1⟩).1) :=
        isOpen_lt continuous_const hθ
      refine ContinuousOn.continuousAt ?_ (hOpen.mem_nhds hpos)
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Set.domRestrict (Set.ofPred fun u : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) ↦
            0 < (circleMinusNegOneHomeomorph ⟨u.1, u.2.1⟩).1) f =
          fun u ↦ ⟨true, ⟨(circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1,
            u.2, (circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).2.2⟩⟩ := by
        funext u
        change (if h : 0 < (circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1 then _ else _) = _
        have hu : 0 < (circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1 := u.2
        simp only [hu, ↓reduceDIte]
      rw [hEq]
      exact continuous_sigmaMk.comp (Continuous.subtype_mk (hθ.comp continuous_subtype_val) _)
    · have hneg : (circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).1 < 0 := by
        have hne0 : (circleMinusNegOneHomeomorph ⟨w.1, w.2.1⟩).1 ≠ 0 :=
          fun h0 ↦ w.2.2 (Circle.arg_eq_zero.mp h0)
        exact lt_of_le_of_ne (not_lt.mp hpos) hne0
      have hOpen : IsOpen (Set.ofPred fun u : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) ↦
          (circleMinusNegOneHomeomorph ⟨u.1, u.2.1⟩).1 < 0) :=
        isOpen_lt hθ continuous_const
      refine ContinuousOn.continuousAt ?_ (hOpen.mem_nhds hneg)
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Set.domRestrict (Set.ofPred fun u : ↥(Set.ofPred fun w : Circle ↦ w ≠ -1 ∧ w ≠ 1) ↦
            (circleMinusNegOneHomeomorph ⟨u.1, u.2.1⟩).1 < 0) f =
          fun u ↦ ⟨false, ⟨-(circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1,
            neg_pos.mpr u.2,
            by linarith [(circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).2.1]⟩⟩ := by
        funext u
        have hu : (circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1 < 0 := u.2
        have hnot : ¬ 0 < (circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1 := not_lt.mpr hu.le
        change (if h : 0 < (circleMinusNegOneHomeomorph ⟨u.1.1, u.1.2.1⟩).1 then _ else _) = _
        simp only [hnot, ↓reduceDIte]
      rw [hEq]
      exact continuous_sigmaMk.comp (Continuous.subtype_mk
        ((hθ.comp continuous_subtype_val).neg) _)
  refine
    { toFun := f
      invFun := g
      left_inv := fun w ↦ by
        simp only [f]
        split_ifs with h
        · exact Subtype.ext (Circle.exp_arg w.1)
        · simp only [g, neg_neg]; exact Subtype.ext (Circle.exp_arg w.1)
      right_inv := fun ⟨b, θ⟩ ↦ by
        cases b
        · have harg : (circleMinusNegOneHomeomorph ⟨(g ⟨false, θ⟩).1, (g ⟨false, θ⟩).2.1⟩).1 =
              -θ.1 := Circle.arg_exp (by linarith [θ.2.2]) (by linarith [Real.pi_pos, θ.2.1])
          have hnot : ¬ 0 < (circleMinusNegOneHomeomorph
              ⟨(g ⟨false, θ⟩).1, (g ⟨false, θ⟩).2.1⟩).1 := by linarith [θ.2.1, harg]
          simp only [f, hnot, ↓reduceDIte]
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          simp [harg]
        · have harg : (circleMinusNegOneHomeomorph ⟨(g ⟨true, θ⟩).1, (g ⟨true, θ⟩).2.1⟩).1 =
              θ.1 := Circle.arg_exp (by linarith [Real.pi_pos, θ.2.1]) θ.2.2.le
          have hpos : 0 < (circleMinusNegOneHomeomorph
              ⟨(g ⟨true, θ⟩).1, (g ⟨true, θ⟩).2.1⟩).1 := by linarith [θ.2.1, harg]
          simp only [f, hpos, ↓reduceDIte]
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          simp [harg]
      continuous_toFun := hf_cont
      continuous_invFun := continuous_sigma fun b ↦ by
        cases b
        · exact Continuous.subtype_mk
            (Circle.exp.continuous.comp continuous_subtype_val.neg) _
        · exact Continuous.subtype_mk (Circle.exp.continuous.comp continuous_subtype_val) _ }

/-- For every `2 ≤ q` with `q + 2 ≤ M`, the cohomology of the deleted total space
`zeroSectionCompl (Fin 1 → ℂ) (cyclicStageBundle χ hM)` vanishes for any coefficient module `A`
(`\label{thm:sct-ccg-slit-vanish}`). -/
private lemma isZero_singularCohomology_zeroSectionCompl_cyclicLine {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (k : Type) [CommRing k] (A : ModuleCat.{0} k)
    {M q : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q) (hqM : q + 2 ≤ M) :
    IsZero ((TopCat.of ↥(zeroSectionCompl (Fin 1 → ℂ)
      (cyclicStageBundle χ hM))).singularCohomology (ModuleCat.of k k) k A q) := by
  have : Fintype C := Fintype.ofFinite C
  have : Nonempty C := ⟨1⟩
  have hn : 0 < Fintype.card C := Fintype.card_pos
  have hnR : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine IsZero.of_iso ?_
    ((zeroSectionComplEquivCyclicSphere χ hM).singularCohomologyIso
      (ModuleCat.of k k) k A q).symm
  let n := Fintype.card C
  let qMap : CyclicSphereStage χ M → Circle :=
    Quotient.lift (fun p ↦ p.2 ^ n) (by
      rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨c, _, rfl⟩
      rw [mul_pow, inv_pow, ← map_pow, pow_card_eq_one, map_one, inv_one, one_mul])
  have hqCont : Continuous qMap :=
    continuous_quot_lift _ ((continuous_pow n).comp continuous_snd)
  let Apos : Set Circle := {w | w ≠ -1}
  let Aneg : Set Circle := {w | w ≠ 1}
  have hApos : IsOpen Apos := isOpen_ne
  have hAneg : IsOpen Aneg := isOpen_ne
  let U : Set (TopCat.of (CyclicSphereStage χ M)) := qMap ⁻¹' Apos
  let V : Set (TopCat.of (CyclicSphereStage χ M)) := qMap ⁻¹' Aneg
  have hU : IsOpen U := hApos.preimage hqCont
  have hV : IsOpen V := hAneg.preimage hqCont
  have hUV : U ∪ V = univ := by
    ext y; simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, U, V, Apos, Aneg,
      Set.mem_ofPred_eq]
    by_cases h : qMap y = -1
    · right; rw [h]; intro h1
      have := congrArg (fun z : Circle ↦ (z : ℂ)) h1; norm_num at this
    · left; exact h
  -- Continuous `n`-th root sections on `Apos` and `Aneg`.
  let rPos : C(↥Apos, Circle) :=
    ⟨fun w ↦ Circle.exp ((circleMinusNegOneHomeomorph w).1 / (n : ℝ)),
      Circle.exp.continuous.comp ((continuous_subtype_val.comp
        circleMinusNegOneHomeomorph.continuous).div_const _)⟩
  have hrPos (w : ↥Apos) : (rPos w) ^ n = w.1 := by
    change (Circle.exp (Complex.arg (w.1 : ℂ) / (n : ℝ))) ^ n = w.1
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hnR, Circle.exp_arg]
  let negArc : C(↥Aneg, ↥Apos) :=
    ⟨fun w ↦ ⟨-w.1, fun h ↦ w.2 (neg_inj.mp (by simpa using h))⟩,
      Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _⟩
  let rNeg : C(↥Aneg, Circle) :=
    ⟨fun w ↦ Circle.exp (((circleMinusNegOneHomeomorph (negArc w)).1 + Real.pi) / (n : ℝ)),
      Circle.exp.continuous.comp ((((continuous_subtype_val.comp
        (circleMinusNegOneHomeomorph.continuous.comp negArc.continuous)).add
        continuous_const)).div_const _)⟩
  have hrNeg (w : ↥Aneg) : (rNeg w) ^ n = w.1 := by
    change (Circle.exp ((Complex.arg ((-w.1 : Circle) : ℂ) + Real.pi) / (n : ℝ))) ^ n = w.1
    rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hnR, Circle.exp_add, Circle.exp_arg]
    apply Subtype.ext
    simp [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
  -- Homeomorphisms of `U`, `V`, and `U ∩ V`.
  let eU : ↥U ≃ₜ MilnorStage C M × ↥Apos :=
    cyclicSpherePreimageHomeomorph χ hχ M Apos hApos rPos hrPos
  let eV : ↥V ≃ₜ MilnorStage C M × ↥Aneg :=
    cyclicSpherePreimageHomeomorph χ hχ M Aneg hAneg rNeg hrNeg
  let rPosUV : C(↥(Apos ∩ Aneg), Circle) :=
    rPos.comp (ContinuousMap.inclusion Set.inter_subset_left)
  let eUV : ↥(U ∩ V) ≃ₜ MilnorStage C M × ↥(Apos ∩ Aneg) :=
    cyclicSpherePreimageHomeomorph χ hχ M (Apos ∩ Aneg) (hApos.inter hAneg) rPosUV
      (fun w ↦ hrPos ⟨w.1, w.2.1⟩)
  -- Contractibility of `Apos`, `Aneg`, and `Ioo (0 : ℝ) π` gives vanishing of `U`, `V`, `U ∩ V`.
  have hCpos : ContractibleSpace ↥Apos := contractibleSpace_circleMinusNegOne
  have hCneg : ContractibleSpace ↥Aneg := contractibleSpace_circleMinusOne
  have hCIoo : ContractibleSpace (Set.Ioo (0 : ℝ) Real.pi) :=
    (convex_Ioo (0 : ℝ) Real.pi).contractibleSpace
      ⟨Real.pi / 2, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hUZero : IsZero ((TopCat.of ↥U).singularCohomology (ModuleCat.of k k) k A q) := by
    let hEquiv : ContinuousMap.HomotopyEquiv ↥U (MilnorStage C M) :=
      eU.toHomotopyEquiv.trans
        (ContinuousMap.HomotopyEquiv.prodCongr (ContinuousMap.HomotopyEquiv.refl _)
          (ContractibleSpace.hequiv_unit (X := ↥Apos)).some |>.trans
          (Homeomorph.prodPUnit (MilnorStage C M)).toHomotopyEquiv)
    refine IsZero.of_iso ?_ (hEquiv.singularCohomologyIso (ModuleCat.of k k) k A q).symm
    exact isZero_singularCohomology_milnorStage C k A (by omega) hqM
  have hVZero : IsZero ((TopCat.of ↥V).singularCohomology (ModuleCat.of k k) k A q) := by
    let hEquiv : ContinuousMap.HomotopyEquiv ↥V (MilnorStage C M) :=
      eV.toHomotopyEquiv.trans
        (ContinuousMap.HomotopyEquiv.prodCongr (ContinuousMap.HomotopyEquiv.refl _)
          (ContractibleSpace.hequiv_unit (X := ↥Aneg)).some |>.trans
          (Homeomorph.prodPUnit (MilnorStage C M)).toHomotopyEquiv)
    refine IsZero.of_iso ?_ (hEquiv.singularCohomologyIso (ModuleCat.of k k) k A q).symm
    exact isZero_singularCohomology_milnorStage C k A (by omega) hqM
  have hUVZero : IsZero ((TopCat.of ↥(U ∩ V)).singularCohomology (ModuleCat.of k k) k A
      (q - 1)) := by
    let eSwap : MilnorStage C M × (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ≃ₜ
        Σ _ : Bool, MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi :=
      { toFun := fun p ↦ ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p ↦ (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        continuous_toFun := by
          rw [continuous_iff_continuousAt]
          rintro ⟨x₀, ⟨b₀, θ₀⟩⟩
          have hFst : Continuous fun s : (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ↦ s.1 :=
            continuous_sigma fun _ ↦ continuous_const
          have hOpen : IsOpen (Set.ofPred fun p :
              MilnorStage C M × (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ↦ p.2.1 = b₀) :=
            (isOpen_discrete {b₀}).preimage (hFst.comp continuous_snd)
          have hOn : ContinuousOn (fun p : MilnorStage C M × (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ↦
                (⟨p.2.1, (p.1, p.2.2)⟩ : Σ _ : Bool, MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi))
              (Set.ofPred fun p ↦ p.2.1 = b₀) := by
            have hSnd : Continuous fun p :
                ↥(Set.ofPred fun p : MilnorStage C M × (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ↦
                  p.2.1 = b₀) ↦ p.1.2.2 := by
              have hPr : Continuous fun s : (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ↦ s.2 :=
                continuous_sigma fun _ ↦ continuous_id
              exact hPr.comp (continuous_snd.comp continuous_subtype_val)
            rw [continuousOn_iff_continuous_domRestrict]
            have hEq : Set.domRestrict (Set.ofPred fun p :
                  MilnorStage C M × (Σ _ : Bool, Set.Ioo (0 : ℝ) Real.pi) ↦ p.2.1 = b₀)
                (fun p ↦ (⟨p.2.1, (p.1, p.2.2)⟩ :
                  Σ _ : Bool, MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi)) =
                fun p ↦ ⟨b₀, (p.1.1, p.1.2.2)⟩ := by
              funext p
              change (⟨p.1.2.1, (p.1.1, p.1.2.2)⟩ :
                Σ _ : Bool, MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi) = _
              rw [p.2]
            rw [hEq]
            exact continuous_sigmaMk.comp ((continuous_fst.comp continuous_subtype_val).prodMk hSnd)
          exact hOn.continuousAt (hOpen.mem_nhds rfl)
        continuous_invFun := continuous_sigma fun b ↦
          continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd) }
    let eBool : ↥(U ∩ V) ≃ₜ Σ _ : Bool, MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi :=
      eUV.trans ((Homeomorph.prodCongr (Homeomorph.refl _) circleMinusOneNegOneHomeomorph).trans
        eSwap)
    refine IsZero.of_iso ?_ (eBool.toHomotopyEquiv.singularCohomologyIso
      (ModuleCat.of k k) k A (q - 1)).symm
    have hLim := isLimitFanSingularCohomology
      (fun _ : Bool ↦ TopCat.of (MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi))
      (ModuleCat.{0} k) (ModuleCat.of k k) k A (q - 1)
    rw [Limits.IsZero.iff_id_eq_zero]
    refine hLim.hom_ext fun ⟨b⟩ ↦ ?_
    rw [Category.id_comp, Limits.zero_comp]
    let hFib : ContinuousMap.HomotopyEquiv (MilnorStage C M × Set.Ioo (0 : ℝ) Real.pi)
        (MilnorStage C M) :=
      (ContinuousMap.HomotopyEquiv.prodCongr (ContinuousMap.HomotopyEquiv.refl _)
        (ContractibleSpace.hequiv_unit (X := Set.Ioo (0 : ℝ) Real.pi)).some).trans
        (Homeomorph.prodPUnit (MilnorStage C M)).toHomotopyEquiv
    have hFibZero : IsZero ((TopCat.of (MilnorStage C M ×
        Set.Ioo (0 : ℝ) Real.pi)).singularCohomology (ModuleCat.of k k) k A (q - 1)) :=
      IsZero.of_iso (isZero_singularCohomology_milnorStage C k A (by omega) (by omega))
        (hFib.singularCohomologyIso (ModuleCat.of k k) k A (q - 1)).symm
    exact hFibZero.eq_of_tgt _ _
  -- Mayer–Vietoris exactness at `H^q(CyclicSphereStage χ M; A)`.
  have hBiprodZero : IsZero ((TopCat.of ↥U).singularCohomology (ModuleCat.of k k) k A q ⊞
      (TopCat.of ↥V).singularCohomology (ModuleCat.of k k) k A q) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    apply biprod.hom_ext'
    · exact hUZero.eq_of_src _ _
    · exact hVZero.eq_of_src _ _
  let δ := TopCat.singularCohomologyMayerVietorisδ
    (ModuleCat.of k k) k A hU hV hUV (q - 1) q (by omega)
  have hEpiδ : Epi δ :=
    (TopCat.singularCohomologyMayerVietoris_exact₁
      (ModuleCat.of k k) k A hU hV hUV (q - 1) q (by omega)).epi_f (hBiprodZero.eq_of_tgt _ _)
  rw [Limits.IsZero.iff_id_eq_zero]
  exact (cancel_epi δ).mp (hUVZero.eq_of_src _ _)

end CyclicSphereBundleVanishing

/-! ### 2. Gysin Periodicity of `cyclicLineChern` on `BC` -/

section CyclicGysinPeriodicity

/-- Internal Thom class in `H^2(thomPair (Fin 1 → ℂ) (cyclicStageBundle χ hM); ℤ)` whose Euler
class equals `firstChernLine (unitaryStageGrassmann (unitaryOneDim χ) hM)`. -/
private lemma exists_thomClass_cyclicStageBundle {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) {M : ℕ} (hM : 1 ≤ M) :
    let : VectorBundle ℝ (Fin 1 → ℂ) (cyclicStageBundle χ hM) :=
      VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) (cyclicStageBundle χ hM)
    ∃ u : (thomPair (Fin 1 → ℂ) (cyclicStageBundle χ hM)).singularCohomology mZ ℤ mZ 2,
      (∀ A : ModuleCat.{0} ℤ, IsThomIsoClass (Fin 1 → ℂ) (cyclicStageBundle χ hM) A u) ∧
      TauCeti.eulerClass mZ ℤ mZ (Fin 1 → ℂ) (cyclicStageBundle χ hM) 2 u =
        firstChernLine (unitaryStageGrassmann (unitaryOneDim χ) hM) := by
  let : VectorBundle ℝ (Fin 1 → ℂ) (cyclicStageBundle χ hM) :=
    VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) (cyclicStageBundle χ hM)
  let E := cyclicStageBundle χ hM
  have hF2 : finrank ℝ (Fin 1 → ℂ) = 2 := by
    rw [finrank_real_eq_two_mul_finrank_complex, finrank_fin_fun]
  let o := VectorBundleOrientation.reindex (finCongr (by rw [finrank_fin_fun]))
    (VectorBundleOrientation.complex (Fin 1 → ℂ) E)
  let uRaw : preIntPairCohom (thomPair (Fin 1 → ℂ) E) (finrank ℝ (Fin 1 → ℂ)) :=
    hF2 ▸ o.thomClass hF2
  have huRaw : preIntIsThomClass (Fin 1 → ℂ) E uRaw := o.isThomClass_thomClass hF2
  let uF : (thomPair (Fin 1 → ℂ) E).singularCohomology mZ ℤ mZ (finrank ℝ (Fin 1 → ℂ)) :=
    (uliftIntPairCohomIso (thomPair (Fin 1 → ℂ) E) (finrank ℝ (Fin 1 → ℂ))).hom uRaw
  have huF : IsThomClass (Fin 1 → ℂ) E uF := by
    rw [isThomClass_iff]
    refine ⟨inferInstance, fun b ↦ ?_⟩
    have hnat := ConcreteCategory.congr_hom
      (uliftIntPairCohomIso_naturality (fiberThomPairMap (Fin 1 → ℂ) E b) (finrank ℝ (Fin 1 → ℂ)))
      uRaw
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [← hnat]
    let e := (uliftIntPairCohomIso (TopPair.ofSubset (X := TopCat.of (E b))
      ({0}ᶜ : Set (E b))) (finrank ℝ (Fin 1 → ℂ))).toLinearEquiv
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    have hy : e.symm y ∈ Submodule.span ℤ
        {preIntPairCohomMap (fiberThomPairMap (Fin 1 → ℂ) E b) (finrank ℝ (Fin 1 → ℂ)) uRaw} := by
      rw [preIntIsThomClass_fiber (Fin 1 → ℂ) E huRaw b]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      have h1 := congrArg e hc; rw [e.apply_symm_apply, e.map_smul] at h1; exact h1⟩
  let u : (thomPair (Fin 1 → ℂ) E).singularCohomology mZ ℤ mZ 2 := hF2 ▸ uF
  refine ⟨u, fun A p m hpm ↦ ?_, ?_⟩
  · have hAux : ∀ {d : ℕ} (hd : d = 2)
        (v : (thomPair (Fin 1 → ℂ) E).singularCohomology mZ ℤ mZ d),
        (∀ p' m' (h' : p' + d = m'), Function.Bijective (thomMap (Fin 1 → ℂ) E A d p' m' h' v)) →
        Function.Bijective (thomMap (Fin 1 → ℂ) E A 2 p m hpm (hd ▸ v)) := by
      rintro d rfl v hv; exact hv p m hpm
    exact hAux hF2 uF fun p' m' h' ↦ huF.bijective_thomMap A (by omega) h'
  · have hCast : ∀ {d : ℕ} (hd : d = 2) (x : preIntPairCohom (thomPair (Fin 1 → ℂ) E) d),
        (uliftIntCohomIso (TopCat.of (ClassifyingStage C M)) 2).hom
            (preIntCohomMap (zeroSectionHom (Fin 1 → ℂ) E) 2
              (preIntPairCohomπ (thomPair (Fin 1 → ℂ) E) 2 (hd ▸ x))) =
          TauCeti.eulerClass mZ ℤ mZ (Fin 1 → ℂ) E 2
            (hd ▸ (uliftIntPairCohomIso (thomPair (Fin 1 → ℂ) E) d).hom x) := by
      rintro d rfl x
      simp only [TauCeti.eulerClass_def, ConcreteCategory.comp_apply]
      have hnat1 := ConcreteCategory.congr_hom
        (uliftIntCohomIso_naturality (zeroSectionHom (Fin 1 → ℂ) E) 2)
        (preIntPairCohomπ (thomPair (Fin 1 → ℂ) E) 2 x)
      have hnat2 := ConcreteCategory.congr_hom
        (uliftIntPairCohomIso_comp_pi (thomPair (Fin 1 → ℂ) E) 2) x
      simp only [ConcreteCategory.comp_apply] at hnat1 hnat2; rw [hnat1, hnat2]
    have hRaw : o.thomClass hF2 = (hF2 ▸ uRaw : preIntPairCohom (thomPair (Fin 1 → ℂ) E) 2) := by
      have haux : ∀ {d : ℕ} (hd : d = 2) (x : preIntPairCohom (thomPair (Fin 1 → ℂ) E) 2),
          x = (hd ▸ (hd.symm ▸ x : preIntPairCohom (thomPair (Fin 1 → ℂ) E) d)) := by
        rintro d rfl x; rfl
      exact haux hF2 (o.thomClass hF2)
    rw [firstChernLine_eq_complexLineEuler, complexLineEuler_eq_ulift]
    change TauCeti.eulerClass mZ ℤ mZ (Fin 1 → ℂ) E 2 u =
      (uliftIntCohomIso (TopCat.of (ClassifyingStage C M)) 2).hom
        (TauCeti.complexEulerClass (Fin 1 → ℂ) E (r := 0) (finrank_fin_fun ℂ))
    rw [TauCeti.complexEulerClass_def, VectorBundleOrientation.eulerClass_def,
      ← hCast hF2 uRaw, ← hRaw]
    simp only [TauCeti.eulerClass_def, ConcreteCategory.comp_apply]
    rfl

/-- **Integral Gysin Surjectivity in Degree 0 on `BC`**: for any finite group `C` with faithful
character `χ : C ↪ Circle` and any `ℤ`-module `A`, cupping on the right with `cyclicLineChern χ`
maps `H⁰(BC; A)` surjectively onto `H²(BC; A)` (`\label{thm:sct-ccg-gysin}`). -/
theorem surjective_cup_cyclicLineChern_zero {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (A : Type) [AddCommGroup A] :
    Function.Surjective (fun a : (TopCat.of (classifyingSpace C)).singularCohomology
        mZ ℤ (ModuleCat.of ℤ A) 0 ↦
      (TopCat.of (classifyingSpace C)).singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ A)).hom
        0 2 2 rfl a (cyclicLineChern χ)) := by
  let M : ℕ := 4
  have hM : 1 ≤ M := by omega
  let : VectorBundle ℝ (Fin 1 → ℂ) (cyclicStageBundle χ hM) :=
    VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) (cyclicStageBundle χ hM)
  obtain ⟨u, hu, heu⟩ := exists_thomClass_cyclicStageBundle χ hM
  have hSlit2 : IsZero ((thomPair (Fin 1 → ℂ) (cyclicStageBundle χ hM)).snd.singularCohomology
      mZ ℤ (ModuleCat.of ℤ A) 2) :=
    isZero_singularCohomology_zeroSectionCompl_cyclicLine χ hχ ℤ (ModuleCat.of ℤ A) hM
      (by omega) (by omega)
  have hSurjM : Function.Surjective (gysinCupEuler (Fin 1 → ℂ) (cyclicStageBundle χ hM)
      (ModuleCat.of ℤ A) 0 2 rfl u) := by
    intro y
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (gysin_exact_base (Fin 1 → ℂ) (cyclicStageBundle χ hM) (ModuleCat.of ℤ A) rfl (hu _))
      y ((ModuleCat.subsingleton_of_isZero hSlit2).elim _ 0)
  have hBij0 := bijective_singularCohomologyMap_classifyingStageIncl C ℤ A (M := M) (q := 0)
    (by omega)
  have hBij2 := bijective_singularCohomologyMap_classifyingStageIncl C ℤ A (M := M) (q := 2)
    (by omega)
  intro y
  obtain ⟨aM, haM⟩ := hSurjM (TopCat.singularCohomologyMap
    (TopCat.ofHom (classifyingStageIncl C M)) 2 y)
  obtain ⟨a, ha⟩ := hBij0.2 aM
  refine ⟨a, hBij2.1 ?_⟩
  have ha' : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := ModuleCat.of ℤ A)
      (TopCat.ofHom (classifyingStageIncl C M)) 0 a = aM := ha
  dsimp only
  rw [← TopCat.singularCup_naturality, ha', classifyingStageIncl_cyclicLineChern χ hM, ← heu]
  exact haM

/-- **Integral Gysin Periodicity on `BC`**: for any finite group `C` with faithful character
`χ : C ↪ Circle`, any `ℤ`-module `A`, and every degree `j ≥ 1`, cupping on the right with
`cyclicLineChern χ` is a bijection `Hʲ(BC; A) → Hʲ⁺²(BC; A)` (`\label{thm:sct-ccg-gysin}`). -/
theorem bijective_cup_cyclicLineChern {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (A : Type) [AddCommGroup A]
    {j : ℕ} (hj : 1 ≤ j) :
    Function.Bijective (fun a : (TopCat.of (classifyingSpace C)).singularCohomology
        mZ ℤ (ModuleCat.of ℤ A) j ↦
      (TopCat.of (classifyingSpace C)).singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ A)).hom
        j 2 (j + 2) rfl a (cyclicLineChern χ)) := by
  let M : ℕ := j + 4
  have hM : 1 ≤ M := by omega
  let : VectorBundle ℝ (Fin 1 → ℂ) (cyclicStageBundle χ hM) :=
    VectorBundle.restrictScalars ℝ ℂ (Fin 1 → ℂ) (cyclicStageBundle χ hM)
  obtain ⟨u, hu, heu⟩ := exists_thomClass_cyclicStageBundle χ hM
  have hSlit1 : IsZero ((thomPair (Fin 1 → ℂ) (cyclicStageBundle χ hM)).snd.singularCohomology
      mZ ℤ (ModuleCat.of ℤ A) (j + 1)) :=
    isZero_singularCohomology_zeroSectionCompl_cyclicLine χ hχ ℤ (ModuleCat.of ℤ A) hM
      (by omega) (by omega)
  have hSlit2 : IsZero ((thomPair (Fin 1 → ℂ) (cyclicStageBundle χ hM)).snd.singularCohomology
      mZ ℤ (ModuleCat.of ℤ A) (j + 2)) :=
    isZero_singularCohomology_zeroSectionCompl_cyclicLine χ hχ ℤ (ModuleCat.of ℤ A) hM
      (by omega) (by omega)
  have hInjM : Function.Injective (gysinCupEuler (Fin 1 → ℂ) (cyclicStageBundle χ hM)
      (ModuleCat.of ℤ A) j (j + 2) rfl u) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (gysin_exact_connecting (Fin 1 → ℂ) (cyclicStageBundle χ hM) (ModuleCat.of ℤ A)
        (by omega : (j + 1) + 1 = j + 2) rfl (hu _)) a ha
    have hx0 : x = 0 := (ModuleCat.subsingleton_of_isZero hSlit1).elim x 0
    rw [← hx, hx0, map_zero]
  have hSurjM : Function.Surjective (gysinCupEuler (Fin 1 → ℂ) (cyclicStageBundle χ hM)
      (ModuleCat.of ℤ A) j (j + 2) rfl u) := by
    intro y
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (gysin_exact_base (Fin 1 → ℂ) (cyclicStageBundle χ hM) (ModuleCat.of ℤ A) rfl (hu _))
      y ((ModuleCat.subsingleton_of_isZero hSlit2).elim _ 0)
  have hBijJ := bijective_singularCohomologyMap_classifyingStageIncl C ℤ A (M := M) (q := j)
    (by omega)
  have hBijJ2 := bijective_singularCohomologyMap_classifyingStageIncl C ℤ A (M := M) (q := j + 2)
    (by omega)
  constructor
  · intro a b hab
    apply hBijJ.1; apply hInjM
    have h1 := congrArg (TopCat.singularCohomologyMap (R := mZ) (k := ℤ)
      (M := ModuleCat.of ℤ A) (TopCat.ofHom (classifyingStageIncl C M)) (j + 2)) hab
    dsimp only at h1
    change (TopCat.of (ClassifyingStage C M)).singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ A)).hom
        j 2 (j + 2) rfl _
        (TauCeti.eulerClass mZ ℤ mZ (Fin 1 → ℂ) (cyclicStageBundle χ hM) 2 u) =
      (TopCat.of (ClassifyingStage C M)).singularCup ℤ (λ_ mZ).inv (ρ_ (ModuleCat.of ℤ A)).hom
        j 2 (j + 2) rfl _
        (TauCeti.eulerClass mZ ℤ mZ (Fin 1 → ℂ) (cyclicStageBundle χ hM) 2 u)
    rw [heu, ← classifyingStageIncl_cyclicLineChern χ hM, TopCat.singularCup_naturality,
      TopCat.singularCup_naturality]
    exact h1
  · intro y
    obtain ⟨aM, haM⟩ := hSurjM (TopCat.singularCohomologyMap
      (TopCat.ofHom (classifyingStageIncl C M)) (j + 2) y)
    obtain ⟨a, ha⟩ := hBijJ.2 aM
    refine ⟨a, hBijJ2.1 ?_⟩
    have ha' : TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := ModuleCat.of ℤ A)
        (TopCat.ofHom (classifyingStageIncl C M)) j a = aM := ha
    dsimp only
    rw [← TopCat.singularCup_naturality, ha', classifyingStageIncl_cyclicLineChern χ hM, ← heu]
    exact haM

/-- **Ring-Coefficient Gysin Surjectivity in Degree 0 on `BC`**: for any finite group `C` with
faithful character `χ : C ↪ Circle` and any commutative ring `R : Type`, cupping on the right with
`cyclicLineChernMod χ R` maps `H⁰(BC; R)` surjectively onto `H²(BC; R)`
(`\label{thm:sct-ccg-gysin-ring}`). -/
theorem surjective_cup_cyclicLineChernMod_zero {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (R : Type) [CommRing R] :
    Function.Surjective (fun a : (TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) 0 ↦
      (TopCat.of (classifyingSpace C)).singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} R))).hom 0 2 2 rfl a (cyclicLineChernMod χ R)) := by
  let e0 := singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace C)) R 0
  let e2 := singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace C)) R 2
  intro y
  obtain ⟨aZ, haZ⟩ := surjective_cup_cyclicLineChern_zero χ hχ R (e2 y)
  refine ⟨e0.symm aZ, e2.injective ?_⟩
  dsimp only [e0, e2, cyclicLineChernMod]
  rw [singularCohomologyRingVsIntEquiv_cup_intToRing, LinearEquiv.apply_symm_apply]
  exact haZ

/-- **Ring-Coefficient Gysin Periodicity on `BC`**: for any finite group `C` with faithful
character `χ : C ↪ Circle`, any commutative ring `R : Type`, and every degree `j ≥ 1`, cupping on
the right with `cyclicLineChernMod χ R` is a bijection `Hʲ(BC; R) → Hʲ⁺²(BC; R)`
(`\label{thm:sct-ccg-gysin-ring}`). -/
theorem bijective_cup_cyclicLineChernMod {C : Type} [Group C] [Finite C]
    (χ : C →* Circle) (hχ : Function.Injective χ) (R : Type) [CommRing R]
    {j : ℕ} (hj : 1 ≤ j) :
    Function.Bijective (fun a : (TopCat.of (classifyingSpace C)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) j ↦
      (TopCat.of (classifyingSpace C)).singularCup R (λ_ (𝟙_ (ModuleCat.{0} R))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} R))).hom j 2 (j + 2) rfl a (cyclicLineChernMod χ R)) := by
  let eJ := singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace C)) R j
  let eJ2 := singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace C)) R (j + 2)
  have hZ := bijective_cup_cyclicLineChern χ hχ R hj
  constructor
  · intro a b hab
    apply eJ.injective; apply hZ.1
    dsimp only [eJ, eJ2, cyclicLineChernMod] at hab ⊢
    rw [← singularCohomologyRingVsIntEquiv_cup_intToRing,
      ← singularCohomologyRingVsIntEquiv_cup_intToRing, hab]
  · intro y
    obtain ⟨aZ, haZ⟩ := hZ.2 (eJ2 y)
    refine ⟨eJ.symm aZ, eJ2.injective ?_⟩
    dsimp only [eJ, eJ2, cyclicLineChernMod]
    rw [singularCohomologyRingVsIntEquiv_cup_intToRing, LinearEquiv.apply_symm_apply]
    exact haZ

end CyclicGysinPeriodicity

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Faithful sign character `ℤˣ ↪ Circle`. -/
def unitsSignChar : ℤˣ →* Circle where
  toFun u := if u = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> simp

theorem injective_unitsSignChar : Function.Injective unitsSignChar := by
  intro a b h
  rcases Int.units_eq_one_or a with rfl | rfl <;>
  rcases Int.units_eq_one_or b with rfl | rfl <;> try rfl
  all_goals
    exfalso
    have h2 := congrArg (fun z : Circle ↦ (z : ℂ)) h
    simp [unitsSignChar] at h2
    norm_num at h2

/-- Ground witnesses and sharpness for `CyclicChernGysin`: Gysin periodicity on `B(ℤˣ) = ℝP^∞`
over `ℤ` and `ZMod 2` (`\label{prop:sct-ccg-ground}`). -/
theorem ground_and_sharpness_cyclicChernGysin :
    Function.Bijective (fun a : (TopCat.of (classifyingSpace ℤˣ)).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1 ↦
      (TopCat.of (classifyingSpace ℤˣ)).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (ρ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 2 3 rfl
        a (cyclicLineChernMod unitsSignChar (ZMod 2))) ∧
    Function.Bijective (fun a : (TopCat.of (classifyingSpace ℤˣ)).singularCohomology
        mZ ℤ mZ 2 ↦
      (TopCat.of (classifyingSpace ℤˣ)).singularCup ℤ (λ_ mZ).inv (ρ_ mZ).hom 2 2 4 rfl
        a (cyclicLineChern unitsSignChar)) :=
  ⟨bijective_cup_cyclicLineChernMod unitsSignChar injective_unitsSignChar (ZMod 2) le_rfl,
    bijective_cup_cyclicLineChern unitsSignChar injective_unitsSignChar ℤ (by omega)⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicChernGysin
