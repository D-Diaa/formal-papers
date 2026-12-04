/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarDomination
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicIwasawa
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicLinearScaling
public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.CuspidalModulus
public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.MellinContinuation

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Adelic General Linear Haar Measure, Unimodularity, and Radial Splitting

Let $F$ be a global number field with adele ring $\mathbb{A}_F = F_\infty \times \mathbb{A}_{F, f}$.
This section constructs the factored global Haar measure on $\mathrm{GL}_n(\mathbb{A}_F)$, proves
its contragredient invariance and unimodularity, and establishes the topological radial splitting
$(0, \infty) \times \mathrm{GL}_n(\mathbb{A}_F)^1 \simeq \mathrm{GL}_n(\mathbb{A}_F)$.

## Main declarations

- `infGLHaar`
- `adelicGLProdHomeomorph`
- `adelicGLHaar`
- `adelicNormOneGL`
- `rationalNormOneGL`
- `adelicRadialSection`
- `contragredientNormOneGL`
- `contragredientNormOneQuot`
- `adelicRadialProdHomeomorph`
- `isHaarMeasure_infGLHaar`
- `isHaarMeasure_adelicGLHaar`
- `map_contragredientGL_adelicGLHaar`
- `isMulRightInvariant_adelicGLHaar`
- `isClosed_adelicNormOneGL`
- `adelicRadialSection_one`
- `adelicRadialSection_mul`
- `adelicRadialSection_posInv`
- `contragredientGL_adelicRadialSection`
- `adelicRadialSection_comm`
- `adelicRadialSection_mem_scalarRange`
- `glAdelicNorm_adelicRadialSection`
- `map_mulPos_mulHaarPos`
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain Matrix NumberField Set Topology
open MeasureTheory hiding RightCosetQuotient
open PaperLib.GodementJacquet.MellinContinuation PaperLib.GodementJacquet.StandardL
open NumberField.AdelicTheta.Global TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped Pointwise

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-! ### 1. Factored Global Haar Measure, Contragredient Invariance, and Unimodularity -/

section GlobalHaarAndUnimodularity

private def infPositiveCompact (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    TopologicalSpace.PositiveCompacts (GL (Fin n) (InfiniteAdeleRing F)) := by
  have _ : LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    locallyCompactSpace_infiniteAdeleGL F n
  let hK := exists_compact_mem_nhds (1 : GL (Fin n) (InfiniteAdeleRing F))
  exact ⟨⟨Classical.choose hK, (Classical.choose_spec hK).1⟩,
    ⟨1, mem_interior_iff_mem_nhds.mpr (Classical.choose_spec hK).2⟩⟩

/-- Canonical left Haar measure on the archimedean factor $\mathrm{GL}_n(F_\infty)$. -/
def infGLHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @Measure (GL (Fin n) (InfiniteAdeleRing F))
      (borel (GL (Fin n) (InfiniteAdeleRing F))) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    locallyCompactSpace_infiniteAdeleGL F n
  exact Measure.haarMeasure (infPositiveCompact F n)

/-- `infGLHaar F n` is a left Haar measure on $\mathrm{GL}_n(F_\infty)$. -/
theorem isHaarMeasure_infGLHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
      borel (GL (Fin n) (InfiniteAdeleRing F))
    Measure.IsHaarMeasure (infGLHaar F n) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    locallyCompactSpace_infiniteAdeleGL F n
  exact Measure.isHaarMeasure_haarMeasure (infPositiveCompact F n)

/-- Topological group isomorphism $\mathrm{GL}_n(F_\infty) \times \mathrm{GL}_n(\mathbb{A}_{F, f})
\simeq_{\mathrm{t}*} \mathrm{GL}_n(\mathbb{A}_F)$. -/
@[expose] def adelicGLProdHomeomorph (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    GL (Fin n) (InfiniteAdeleRing F) × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ≃ₜ*
      GL (Fin n) (AdeleRing (𝓞 F) F) where
  toMulEquiv := adelicGLInfFinEquiv F n
  continuous_toFun :=
    ((continuous_glOfInfiniteAdele F n).comp continuous_fst).mul
      ((continuous_glOfFiniteAdele F n).comp continuous_snd)
  continuous_invFun := (continuous_glInfProj F n).prodMk (continuous_glFinProj F n)

/-- Factored global Haar measure on $\mathrm{GL}_n(\mathbb{A}_F)$, defined as the pushforward of
`infGLHaar F n × finGLHaarMeasure F n` along `adelicGLProdHomeomorph F n`. -/
def adelicGLHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    @Measure (GL (Fin n) (AdeleRing (𝓞 F) F))
      (borel (GL (Fin n) (AdeleRing (𝓞 F) F))) := by
  let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    borel (GL (Fin n) (InfiniteAdeleRing F))
  let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
  have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : SecondCountableTopology (GL (Fin n) (InfiniteAdeleRing F)) :=
    secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
    locallyCompactSpace_infiniteAdeleGL F n
  have _ : LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    locallyCompactSpace_finiteAdeleGL F n
  have _ : Measure.IsHaarMeasure (infGLHaar F n) := isHaarMeasure_infGLHaar F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  exact Measure.map (adelicGLProdHomeomorph F n) ((infGLHaar F n).prod (finGLHaarMeasure F n))

theorem adelicGLHaar_def (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
      borel (GL (Fin n) (InfiniteAdeleRing F))
    let _ : MeasurableSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    have _ : BorelSpace (GL (Fin n) (InfiniteAdeleRing F)) := ⟨rfl⟩
    have _ : BorelSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) := ⟨rfl⟩
    have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
    have _ : SecondCountableTopology (GL (Fin n) (InfiniteAdeleRing F)) :=
      secondCountableTopology_infiniteAdeleGL F n
    have _ : SecondCountableTopology (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      secondCountableTopology_finiteAdeleGL F n
    have _ : LocallyCompactSpace (GL (Fin n) (InfiniteAdeleRing F)) :=
      locallyCompactSpace_infiniteAdeleGL F n
    have _ : LocallyCompactSpace (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
      locallyCompactSpace_finiteAdeleGL F n
    have _ : Measure.IsHaarMeasure (infGLHaar F n) := isHaarMeasure_infGLHaar F n
    have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
    adelicGLHaar F n =
      Measure.map (adelicGLProdHomeomorph F n) ((infGLHaar F n).prod (finGLHaarMeasure F n)) := by
  rfl

private lemma isHaarMeasure_map_continuousMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
    [T2Space G₂] [MeasurableSpace G₁] [MeasurableSpace G₂] [BorelSpace G₁] [BorelSpace G₂]
    (e : G₁ ≃ₜ* G₂) (μ : Measure G₁) [Measure.IsHaarMeasure μ] :
    Measure.IsHaarMeasure (Measure.map (e : G₁ → G₂) μ) := by
  have he_cont : Continuous (e : G₁ → G₂) := e.toHomeomorph.continuous
  have _ : Measure.IsMulLeftInvariant (Measure.map (e : G₁ → G₂) μ) := by
    refine ⟨fun g₂ ↦ ?_⟩
    have hm_l2 : Measurable (g₂ * ·) := (continuous_const.mul continuous_id).measurable
    have hm_l1 : Measurable (e.symm g₂ * ·) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hm_l2 he_cont.measurable]
    have hcomp : (g₂ * ·) ∘ (e : G₁ → G₂) = (e : G₁ → G₂) ∘ (e.symm g₂ * ·) := by
      funext x
      change g₂ * e x = e (e.symm g₂ * x)
      rw [map_mul, e.apply_symm_apply]
    rw [hcomp, ← Measure.map_map he_cont.measurable hm_l1, map_mul_left_eq_self]
  have _ : IsFiniteMeasureOnCompacts (Measure.map (e : G₁ → G₂) μ) := by
    refine ⟨fun K hK ↦ ?_⟩
    have hpre_K : (e : G₁ → G₂) ⁻¹' K = (e.symm : G₂ → G₁) '' K := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (e.apply_symm_apply y).symm ▸ hy⟩
    rw [Measure.map_apply he_cont.measurable hK.isClosed.measurableSet, hpre_K]
    exact (hK.image e.symm.toHomeomorph.continuous).measure_lt_top
  have _ : Measure.IsOpenPosMeasure (Measure.map (e : G₁ → G₂) μ) := by
    refine ⟨fun O hO hOne ↦ ?_⟩
    rw [Measure.map_apply he_cont.measurable hO.measurableSet]
    exact ((hO.preimage he_cont).measure_pos μ (hOne.preimage e.surjective)).ne'
  exact ⟨⟩

/-- `adelicGLHaar F n` is a left Haar measure on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem isHaarMeasure_adelicGLHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    Measure.IsHaarMeasure (adelicGLHaar F n) := by
  let G_inf := GL (Fin n) (InfiniteAdeleRing F)
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_inf := borel G_inf
  let _ : MeasurableSpace G_fin := borel G_fin
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G_inf := ⟨rfl⟩
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : SecondCountableTopology G_inf := secondCountableTopology_infiniteAdeleGL F n
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : LocallyCompactSpace G_inf := locallyCompactSpace_infiniteAdeleGL F n
  have _ : LocallyCompactSpace G_fin := locallyCompactSpace_finiteAdeleGL F n
  have _ : Measure.IsHaarMeasure (infGLHaar F n) := isHaarMeasure_infGLHaar F n
  have _ : Measure.IsHaarMeasure (finGLHaarMeasure F n) := isHaarMeasure_finGLHaarMeasure F n
  exact isHaarMeasure_map_continuousMulEquiv (adelicGLProdHomeomorph F n)
    ((infGLHaar F n).prod (finGLHaarMeasure F n))

private lemma continuous_contragredientGL {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} :
    Continuous (contragredientGL : GL (Fin n) R → GL (Fin n) R) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hval : Continuous (fun g : GL (Fin n) R ↦ (contragredientGL g).val) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp ((continuous_apply j).comp
        (Units.continuous_coe_inv : Continuous fun g : GL (Fin n) R ↦ (g⁻¹).val))
  have hinv : Continuous (fun g : GL (Fin n) R ↦ MulOpposite.op ((contragredientGL g)⁻¹).val) := by
    have hfun : (fun g : GL (Fin n) R ↦ ((contragredientGL g)⁻¹).val) =
        fun g ↦ (contragredientGL g⁻¹).val := funext fun g ↦ by rw [← map_inv]
    rw [show (fun g : GL (Fin n) R ↦ MulOpposite.op ((contragredientGL g)⁻¹).val) =
      MulOpposite.op ∘ fun g ↦ ((contragredientGL g)⁻¹).val from rfl, hfun]
    exact MulOpposite.continuous_op.comp (hval.comp continuous_inv)
  exact hval.prodMk hinv

private def contragredientContinuousMulEquiv {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (n : ℕ) : GL (Fin n) R ≃ₜ* GL (Fin n) R where
  toFun := contragredientGL
  invFun := contragredientGL
  left_inv := contragredientGL_apply_contragredientGL
  right_inv := contragredientGL_apply_contragredientGL
  map_mul' := map_mul contragredientGL
  continuous_toFun := continuous_contragredientGL
  continuous_invFun := continuous_contragredientGL

private lemma exists_compact_pos_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ] :
    ∃ K : Set G, IsCompact K ∧ MeasurableSet K ∧ μ K ≠ 0 ∧ μ K ≠ ⊤ := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨U, hUK, hU_open, h1U⟩ := mem_nhds_iff.mp hK_nhds
  have hpos : 0 < μ U := hU_open.measure_pos μ ⟨1, h1U⟩
  exact ⟨K, hK_comp, hK_comp.isClosed.measurableSet,
    (hpos.trans_le (measure_mono hUK)).ne', hK_comp.measure_lt_top.ne⟩

private lemma exists_compact_pos_lt_top_adelicGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    ∃ K : Set (GL (Fin n) (AdeleRing (𝓞 F) F)), IsCompact K ∧ MeasurableSet K ∧
      adelicGLHaar F n K ≠ 0 ∧ adelicGLHaar F n K ≠ ⊤ := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have _ : LocallyCompactSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : Measure.IsHaarMeasure (adelicGLHaar F n) := isHaarMeasure_adelicGLHaar F n
  exact exists_compact_pos_lt_top (adelicGLHaar F n)

/-- The contragredient involution $g \mapsto (g^{-1})^{\mathsf{T}}$ preserves `adelicGLHaar F n`. -/
theorem map_contragredientGL_adelicGLHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    Measure.map (contragredientGL : GL (Fin n) (AdeleRing (𝓞 F) F) → _) (adelicGLHaar F n) =
      adelicGLHaar F n := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : LocallyCompactSpace G :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  let μ := adelicGLHaar F n
  have _ : Measure.IsHaarMeasure μ := isHaarMeasure_adelicGLHaar F n
  let e : G ≃ₜ* G := contragredientContinuousMulEquiv n
  have he_m : Measurable (e : G → G) := e.toHomeomorph.continuous.measurable
  have _ : Measure.IsHaarMeasure (Measure.map (e : G → G) μ) :=
    isHaarMeasure_map_continuousMulEquiv e μ
  let c : ℝ≥0 := Measure.haarScalarFactor (Measure.map (e : G → G) μ) μ
  have hc_smul : Measure.map (e : G → G) μ = (c : ℝ≥0∞) • μ :=
    Measure.isMulLeftInvariant_eq_smul (Measure.map (e : G → G) μ) μ
  have hmap2 := congrArg (Measure.map (e : G → G)) hc_smul
  rw [Measure.map_map he_m he_m,
    Measure.map_smul (c : ℝ≥0∞) he_m.aemeasurable, hc_smul, smul_smul] at hmap2
  have hid : ((e : G → G) ∘ (e : G → G)) = id := funext contragredientGL_apply_contragredientGL
  rw [hid, Measure.map_id] at hmap2
  obtain ⟨K, _, _, hK_pos, hK_top⟩ := exists_compact_pos_lt_top_adelicGL F n
  have hev := congrArg (fun ν : Measure G ↦ ν K) hmap2
  rw [smul_apply, smul_eq_mul] at hev
  have hev1 : 1 * μ K = ((c : ℝ≥0∞) * (c : ℝ≥0∞)) * μ K := by
    rw [one_mul]
    exact hev
  have hsq : c * c = 1 := by
    have h1 := ((ENNReal.mul_left_inj hK_pos hK_top).mp hev1).symm
    rw [← ENNReal.coe_mul, ← ENNReal.coe_one] at h1
    exact ENNReal.coe_inj.mp h1
  have hc1 : c = 1 := by
    have hr : (c : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hsq
    have hnn : (0 : ℝ) ≤ (c : ℝ) := c.2
    ext
    change (c : ℝ) = 1
    nlinarith
  rw [hc1, ENNReal.coe_one, one_smul] at hc_smul
  exact hc_smul

private lemma isHaarMeasure_map_mulRight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (g : G) :
    Measure.IsHaarMeasure (Measure.map (· * g) μ) := by
  let rMul : G ≃ₜ G := Homeomorph.mulRight g
  have hr_m : Measurable (· * g : G → G) := (continuous_id.mul continuous_const).measurable
  have _ : Measure.IsMulLeftInvariant (Measure.map (· * g) μ) := by
    refine ⟨fun x ↦ ?_⟩
    have hm_x : Measurable (x * ·) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_map hm_x hr_m]
    have hcomm : (x * ·) ∘ (· * g) = (· * g) ∘ (x * ·) := funext fun y ↦ (mul_assoc x y g).symm
    rw [hcomm, ← Measure.map_map hr_m hm_x, map_mul_left_eq_self]
  have _ : IsFiniteMeasureOnCompacts (Measure.map (· * g) μ) := by
    refine ⟨fun K hK ↦ ?_⟩
    have hpre_K : (· * g : G → G) ⁻¹' K = (· * g⁻¹ : G → G) '' K := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx ↦ ⟨x * g, hx, mul_inv_cancel_right x g⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (inv_mul_cancel_right y g).symm ▸ hy⟩
    rw [Measure.map_apply hr_m hK.isClosed.measurableSet, hpre_K]
    exact (hK.image (continuous_id.mul continuous_const)).measure_lt_top
  have _ : Measure.IsOpenPosMeasure (Measure.map (· * g) μ) := by
    refine ⟨fun O hO hOne ↦ ?_⟩
    rw [Measure.map_apply hr_m hO.measurableSet]
    exact ((hO.preimage rMul.continuous).measure_pos μ (hOne.preimage rMul.surjective)).ne'
  exact ⟨⟩

private def rightModularFactor (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) : ℝ≥0 := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : LocallyCompactSpace G :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : Measure.IsHaarMeasure (adelicGLHaar F n) := isHaarMeasure_adelicGLHaar F n
  have _ : Measure.IsHaarMeasure (Measure.map (· * g) (adelicGLHaar F n)) :=
    isHaarMeasure_map_mulRight (adelicGLHaar F n) g
  exact Measure.haarScalarFactor (Measure.map (· * g) (adelicGLHaar F n)) (adelicGLHaar F n)

private lemma map_mulRight_eq_smul_modular (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    Measure.map (· * g) (adelicGLHaar F n) =
      (rightModularFactor F n g : ℝ≥0∞) • adelicGLHaar F n := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : LocallyCompactSpace G :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  have _ : SecondCountableTopology G :=
    AdelicRankinSelberg.QuotientHaar.secondCountableTopology_adelicGL F n
  have _ : Measure.IsHaarMeasure (adelicGLHaar F n) := isHaarMeasure_adelicGLHaar F n
  have _ : Measure.IsHaarMeasure (Measure.map (· * g) (adelicGLHaar F n)) :=
    isHaarMeasure_map_mulRight (adelicGLHaar F n) g
  exact Measure.isMulLeftInvariant_eq_smul _ _

private lemma smul_adelicGLHaar_inj (F : Type*) [Field F] [NumberField F] {n : ℕ} {a b : ℝ≥0}
    (h : (let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
            borel (GL (Fin n) (AdeleRing (𝓞 F) F))
          (a : ℝ≥0∞) • adelicGLHaar F n = (b : ℝ≥0∞) • adelicGLHaar F n)) :
    a = b := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  obtain ⟨K, _, _, hK_pos, hK_top⟩ := exists_compact_pos_lt_top_adelicGL F n
  have hev := congrArg (fun ν : Measure (GL (Fin n) (AdeleRing (𝓞 F) F)) ↦ ν K) h
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hev
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hK_pos hK_top).mp hev)

private lemma rightModularFactor_mul (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (g h : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    rightModularFactor F n (g * h) = rightModularFactor F n g * rightModularFactor F n h := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have hm_g : Measurable (· * g) := (continuous_id.mul continuous_const).measurable
  have hm_h : Measurable (· * h) := (continuous_id.mul continuous_const).measurable
  have hcomp : (· * (g * h)) = (· * h) ∘ (· * g) := funext fun x ↦ (mul_assoc x g h).symm
  have h1 : Measure.map (· * (g * h)) (adelicGLHaar F n) =
      (rightModularFactor F n (g * h) : ℝ≥0∞) • adelicGLHaar F n :=
    map_mulRight_eq_smul_modular F (g * h)
  rw [hcomp, ← Measure.map_map hm_h hm_g, map_mulRight_eq_smul_modular F g,
    Measure.map_smul _ hm_h.aemeasurable, map_mulRight_eq_smul_modular F h, smul_smul,
    ← ENNReal.coe_mul] at h1
  exact (smul_adelicGLHaar_inj F h1).symm

private lemma rightModularFactor_one (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    rightModularFactor F n 1 = 1 := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have h1 : Measure.map (· * (1 : GL (Fin n) (AdeleRing (𝓞 F) F))) (adelicGLHaar F n) =
      (rightModularFactor F n 1 : ℝ≥0∞) • adelicGLHaar F n :=
    map_mulRight_eq_smul_modular F (1 : GL (Fin n) (AdeleRing (𝓞 F) F))
  have hid : (· * (1 : GL (Fin n) (AdeleRing (𝓞 F) F))) = id := funext mul_one
  rw [hid, Measure.map_id] at h1
  have h2 : ((1 : ℝ≥0) : ℝ≥0∞) • adelicGLHaar F n =
      (rightModularFactor F n 1 : ℝ≥0∞) • adelicGLHaar F n := by
    rw [ENNReal.coe_one, one_smul]
    exact h1
  exact (smul_adelicGLHaar_inj F (n := n) h2).symm

private lemma rightModularFactor_eq_one_of_sq_eq_one {c : ℝ≥0} (h : c * c = 1) : c = 1 := by
  have hr : (c : ℝ) * (c : ℝ) = 1 := by exact_mod_cast h
  have hnn : (0 : ℝ) ≤ (c : ℝ) := c.2
  ext
  change (c : ℝ) = 1
  nlinarith

private lemma rightModularFactor_contragredientGL (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    rightModularFactor F n (contragredientGL g) = rightModularFactor F n g := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  have _ : BorelSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := ⟨rfl⟩
  have hm_c : Measurable (contragredientGL : GL (Fin n) (AdeleRing (𝓞 F) F) → _) :=
    continuous_contragredientGL.measurable
  have hm_g : Measurable (· * g) := (continuous_id.mul continuous_const).measurable
  have hm_cg : Measurable (· * contragredientGL g) :=
    (continuous_id.mul continuous_const).measurable
  have hcomm : (contragredientGL : GL (Fin n) (AdeleRing (𝓞 F) F) → _) ∘ (· * g) =
      (· * contragredientGL g) ∘ contragredientGL := funext fun x ↦ map_mul contragredientGL x g
  have hmap := congrArg (Measure.map (contragredientGL : GL (Fin n) (AdeleRing (𝓞 F) F) → _))
    (map_mulRight_eq_smul_modular F g)
  rw [Measure.map_map hm_c hm_g, hcomm, ← Measure.map_map hm_cg hm_c,
    map_contragredientGL_adelicGLHaar F n, map_mulRight_eq_smul_modular F (contragredientGL g),
    Measure.map_smul _ hm_c.aemeasurable, map_contragredientGL_adelicGLHaar F n] at hmap
  exact smul_adelicGLHaar_inj F hmap

private lemma rightModularFactor_diagonalGL (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (d : Fin n → IdeleGroup (𝓞 F) F) :
    rightModularFactor F n (diagonalGL d) = 1 := by
  let D : GL (Fin n) (AdeleRing (𝓞 F) F) := diagonalGL d
  have hc : contragredientGL D = D⁻¹ := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    change (D⁻¹).val j i = (D⁻¹).val i j
    have hinv_diag : D⁻¹ = diagonalGL (fun k : Fin n ↦ (d k)⁻¹) := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      dsimp only [D]
      rw [Units.val_mul, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · rw [Matrix.diagonal_apply_ne _ hab, Units.val_one, Matrix.one_apply_ne hab]
    rw [hinv_diag, coe_diagonalGL]
    by_cases hij : i = j
    · subst hij
      rfl
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]
  have h1 := rightModularFactor_contragredientGL F D
  rw [hc] at h1
  have hprod := rightModularFactor_mul F D D⁻¹
  rw [mul_inv_cancel, rightModularFactor_one F n, h1] at hprod
  exact rightModularFactor_eq_one_of_sq_eq_one hprod.symm

private def elemTransvectionGL {R : Type*} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : R) : GL (Fin n) R where
  val := 1 + Matrix.single i j c
  inv := 1 + Matrix.single i j (-c)
  val_inv := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    have h0 : Matrix.single i j c * Matrix.single i j (-c) = 0 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.single_apply, Matrix.single_apply]
      split_ifs with h1 h2
      · exact absurd (h2.1.trans h1.2.symm) hij
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [h0, add_zero, add_assoc]
    have hcancel : Matrix.single i j c + Matrix.single i j (-c) = 0 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.add_apply, Matrix.zero_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs
      · exact add_neg_cancel c
      · exact add_zero 0
    rw [hcancel, add_zero]
  inv_val := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    have h0 : Matrix.single i j (-c) * Matrix.single i j c = 0 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.single_apply, Matrix.single_apply]
      split_ifs with h1 h2
      · exact absurd (h2.1.trans h1.2.symm) hij
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [h0, add_zero, add_assoc]
    have hcancel : Matrix.single i j (-c) + Matrix.single i j c = 0 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.add_apply, Matrix.zero_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs
      · exact neg_add_cancel c
      · exact add_zero 0
    rw [hcancel, add_zero]

private lemma rightModularFactor_transvection (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (c : AdeleRing (𝓞 F) F) :
    rightModularFactor F n (elemTransvectionGL i j hij c) = 1 := by
  let s : Fin n → IdeleGroup (𝓞 F) F := fun k ↦ if k = i then -1 else 1
  let Ds : GL (Fin n) (AdeleRing (𝓞 F) F) := diagonalGL s
  have hconj : Ds * elemTransvectionGL i j hij c * Ds⁻¹ =
      (elemTransvectionGL i j hij c)⁻¹ := by
    apply Units.ext
    have hs_inv : Ds⁻¹ = Ds := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      dsimp only [Ds]
      rw [Units.val_mul, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        dsimp only [s]
        by_cases hai : a = i
        · simp [hai]
        · simp [hai]
      · rw [Matrix.diagonal_apply_ne _ hab, Units.val_one, Matrix.one_apply_ne hab]
    rw [hs_inv, Units.val_mul, Units.val_mul, coe_diagonalGL]
    change Matrix.diagonal (fun k ↦ (s k : AdeleRing (𝓞 F) F)) * (1 + Matrix.single i j c) *
      Matrix.diagonal (fun k ↦ (s k : AdeleRing (𝓞 F) F)) = 1 + Matrix.single i j (-c)
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.add_apply]
    by_cases hab_ij : a = i ∧ b = j
    · rcases hab_ij with ⟨rfl, rfl⟩
      rw [Matrix.one_apply_ne hij, zero_add, zero_add, Matrix.single_apply_same,
        Matrix.single_apply_same]
      have hsa : (s a : AdeleRing (𝓞 F) F) = -1 := by simp [s]
      have hsb : (s b : AdeleRing (𝓞 F) F) = 1 := by simp [s, hij.symm]
      rw [hsa, hsb]
      ring
    · have hsing0 : Matrix.single i j c a b = 0 := by
        rw [Matrix.single_apply]
        exact ite_eq_right fun h ↦ hab_ij ⟨h.1.symm, h.2.symm⟩
      have hsing0' : Matrix.single i j (-c) a b = 0 := by
        rw [Matrix.single_apply]
        exact ite_eq_right fun h ↦ hab_ij ⟨h.1.symm, h.2.symm⟩
      rw [hsing0, hsing0', add_zero]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.one_apply_eq, mul_one]
        dsimp only [s]
        by_cases hai : a = i
        · simp [hai]
        · simp [hai]
      · rw [Matrix.one_apply_ne hab, mul_zero, zero_mul]
  let E := elemTransvectionGL i j hij c
  have hmod_s : rightModularFactor F n Ds = 1 := rightModularFactor_diagonalGL F s
  have hmod_sinv : rightModularFactor F n Ds⁻¹ = 1 := by
    have hp := rightModularFactor_mul F Ds Ds⁻¹
    rw [mul_inv_cancel, rightModularFactor_one F n, hmod_s, one_mul] at hp
    exact hp.symm
  have h1 := congrArg (rightModularFactor F n) hconj
  rw [rightModularFactor_mul, rightModularFactor_mul, hmod_s, hmod_sinv, one_mul, mul_one] at h1
  have hp := rightModularFactor_mul F E E⁻¹
  rw [mul_inv_cancel, rightModularFactor_one F n, ← h1] at hp
  exact rightModularFactor_eq_one_of_sq_eq_one hp.symm

private lemma transvection_mul_upperUnipotent {R : Type*} [CommRing R] {n : ℕ}
    {u : GL (Fin n) R} (hu : IsUpperUnipotent u) {i₀ j₀ : Fin n} (hij : i₀ < j₀) :
    let E := elemTransvectionGL i₀ j₀ hij.ne (-u.val i₀ j₀)
    IsUpperUnipotent (E * u) ∧
      (E * u).val i₀ j₀ = 0 ∧
      (∀ a b : Fin n, b < j₀ → (E * u).val a b = u.val a b) ∧
      (∀ a : Fin n, a ≠ i₀ → (E * u).val a j₀ = u.val a j₀) := by
  intro E
  obtain ⟨hud, hul⟩ := (isUpperUnipotent_iff u).mp hu
  have hval : ∀ a b : Fin n, (E * u).val a b =
      u.val a b + (if a = i₀ then -u.val i₀ j₀ * u.val j₀ b else 0) := by
    intro a b
    change ((1 + Matrix.single i₀ j₀ (-u.val i₀ j₀)) * u.val) a b = _
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    congr 1
    rw [Matrix.mul_apply]
    by_cases ha : a = i₀
    · subst ha
      rw [ite_eq_left rfl, Finset.sum_eq_single j₀]
      · rw [Matrix.single_apply_same]
      · intro k _ hkj
        rw [Matrix.single_apply, ite_eq_right (fun h ↦ hkj h.2.symm), zero_mul]
      · intro habs
        exact absurd (Finset.mem_univ j₀) habs
    · rw [ite_eq_right ha]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.single_apply, ite_eq_right (fun h ↦ ha h.1.symm), zero_mul]
  refine ⟨(isUpperUnipotent_iff _).mpr ⟨fun a ↦ ?_, fun a b hba ↦ ?_⟩, ?_, fun a b hbj ↦ ?_,
    fun a hai ↦ ?_⟩
  · rw [hval]
    by_cases ha : a = i₀
    · subst ha
      rw [ite_eq_left rfl, hul j₀ a hij, mul_zero, add_zero, hud a]
    · rw [ite_eq_right ha, add_zero, hud a]
  · rw [hval]
    by_cases ha : a = i₀
    · subst ha
      rw [ite_eq_left rfl, hul a b hba, hul j₀ b (lt_trans hba hij), mul_zero, add_zero]
    · rw [ite_eq_right ha, add_zero, hul a b hba]
  · rw [hval, ite_eq_left rfl, hud j₀, mul_one, add_neg_cancel]
  · rw [hval]
    by_cases ha : a = i₀
    · rw [ite_eq_left ha, hul j₀ b hbj, mul_zero, add_zero]
    · rw [ite_eq_right ha, add_zero]
  · rw [hval, ite_eq_right hai, add_zero]

private lemma rightModularFactor_upperUnipotent (F : Type*) [Field F] [NumberField F] {n : ℕ}
    {u : GL (Fin n) (AdeleRing (𝓞 F) F)} (hu : IsUpperUnipotent u) :
    rightModularFactor F n u = 1 := by
  have hcol_step : ∀ (k : ℕ), k ≤ n → ∀ (d r : ℕ), r ≤ k → k - r = d →
      ∀ (v : GL (Fin n) (AdeleRing (𝓞 F) F)),
      IsUpperUnipotent v →
      (∀ a b : Fin n, a < b → b.1 < k → v.val a b = 0) →
      (∀ (hk_lt : k < n) (a : Fin n), a.1 < r → v.val a ⟨k, hk_lt⟩ = 0) →
      ∃ v' : GL (Fin n) (AdeleRing (𝓞 F) F),
        rightModularFactor F n v' = rightModularFactor F n v ∧
        IsUpperUnipotent v' ∧
        (∀ a b : Fin n, a < b → b.1 < k → v'.val a b = 0) ∧
        (∀ (hk_lt : k < n) (a : Fin n), a.1 < k → v'.val a ⟨k, hk_lt⟩ = 0) := by
    intro k hk d
    induction d with
    | zero =>
      intro r hr hd v hv hprev hcur
      have hrk : r = k := by omega
      subst hrk
      exact ⟨v, rfl, hv, hprev, hcur⟩
    | succ d' ih =>
      intro r hr hd v hv hprev hcur
      by_cases hkn : k < n
      · have hr_lt_k : r < k := by omega
        let i₀ : Fin n := ⟨r, lt_trans hr_lt_k hkn⟩
        let j₀ : Fin n := ⟨k, hkn⟩
        have hij : i₀ < j₀ := hr_lt_k
        let E := elemTransvectionGL i₀ j₀ hij.ne (-v.val i₀ j₀)
        obtain ⟨hvE, h0_ij, hsame_lt, hsame_ne⟩ := transvection_mul_upperUnipotent hv hij
        have hmodE : rightModularFactor F n (E * v) = rightModularFactor F n v := by
          rw [rightModularFactor_mul, rightModularFactor_transvection, one_mul]
        obtain ⟨v', hmod', hv', hprev', hcur'⟩ := ih (r + 1) (by omega) (by omega) (E * v) hvE
          (fun a b hab hbk ↦ (hsame_lt a b hbk).trans (hprev a b hab hbk))
          (fun hk_lt a har ↦ by
            have hj_eq : (⟨k, hk_lt⟩ : Fin n) = j₀ := rfl
            rw [hj_eq]
            by_cases hlt : a.1 < r
            · have hne : a ≠ i₀ := fun h ↦ (ne_of_lt hlt) (congrArg Fin.val h)
              exact (hsame_ne a hne).trans (hcur hk_lt a hlt)
            · have heq : a.1 = r := by omega
              have ha_eq : a = i₀ := Fin.ext heq
              rw [ha_eq]
              exact h0_ij)
        exact ⟨v', hmod'.trans hmodE, hv', hprev', hcur'⟩
      · exact ⟨v, rfl, hv, hprev, fun hk_lt ↦ absurd hk_lt hkn⟩
  have hall_cols : ∀ (m k : ℕ), k ≤ n → n - k = m →
      ∀ (v : GL (Fin n) (AdeleRing (𝓞 F) F)),
      IsUpperUnipotent v →
      (∀ a b : Fin n, a < b → b.1 < k → v.val a b = 0) →
      ∃ v' : GL (Fin n) (AdeleRing (𝓞 F) F),
        rightModularFactor F n v' = rightModularFactor F n v ∧
        IsUpperUnipotent v' ∧
        (∀ a b : Fin n, a < b → v'.val a b = 0) := by
    intro m
    induction m with
    | zero =>
      intro k hk hm v hv hprev
      have hkn : k = n := by omega
      subst hkn
      exact ⟨v, rfl, hv, fun a b hab ↦ hprev a b hab b.isLt⟩
    | succ m' ih =>
      intro k hk hm v hv hprev
      have hkn : k < n := by omega
      obtain ⟨v₁, hmod₁, hv₁, hprev₁, hcur₁⟩ :=
        hcol_step k hk k 0 (Nat.zero_le k) (Nat.sub_zero k) v hv hprev
          (fun _ _ ha ↦ absurd ha (Nat.not_lt_zero _))
      obtain ⟨v', hmod', hv', hall'⟩ := ih (k + 1) (by omega) (by omega) v₁ hv₁
        (fun a b hab hbk1 ↦ by
          by_cases hlt : b.1 < k
          · exact hprev₁ a b hab hlt
          · have heq : b.1 = k := by omega
            have hb_eq : b = ⟨k, hkn⟩ := Fin.ext heq
            subst hb_eq
            exact hcur₁ hkn a hab)
      exact ⟨v', hmod'.trans hmod₁, hv', hall'⟩
  obtain ⟨v', hmod', hv', hsup0⟩ :=
    hall_cols n 0 (Nat.zero_le n) (Nat.sub_zero n) u hu
      (fun _ _ _ hb ↦ absurd hb (Nat.not_lt_zero _))
  have hv'_one : v' = 1 := by
    obtain ⟨hvd, hvl⟩ := (isUpperUnipotent_iff v').mp hv'
    apply Units.ext
    refine Matrix.ext fun a b ↦ ?_
    change v'.val a b = (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [hsup0 a b hab, Matrix.one_apply_ne hab.ne]
    · rw [hvd a, Matrix.one_apply_eq]
    · rw [hvl a b hba, Matrix.one_apply_ne hba.ne']
  rw [hv'_one, rightModularFactor_one] at hmod'
  exact hmod'.symm

private lemma rightModularFactor_maxCompact (F : Type*) [Field F] [NumberField F] {n : ℕ}
    {k : GL (Fin n) (AdeleRing (𝓞 F) F)} (hk : IsMaxCompactAdelicGL k) :
    rightModularFactor F n k = 1 := by
  let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
    borel (GL (Fin n) (AdeleRing (𝓞 F) F))
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : LocallyCompactSpace G :=
    AdelicRankinSelberg.QuotientHaar.locallyCompactSpace_adelicGL F n
  let μ := adelicGLHaar F n
  have _ : Measure.IsHaarMeasure μ := isHaarMeasure_adelicGLHaar F n
  obtain ⟨C₀, hC₀_comp, hC₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨U₀, hU₀_sub, hU₀_open, h1U₀⟩ := mem_nhds_iff.mp hC₀_nhds
  let Kmax : Set G := {g | IsMaxCompactAdelicGL g}
  have hKmax_comp : IsCompact Kmax := isCompact_maxCompactAdelicGL F n
  have hmul_comp : ∀ {A B : Set G}, IsCompact A → IsCompact B → IsCompact (A * B) :=
    fun {A B} hA hB ↦ by
      rw [show A * B = (fun p : G × G ↦ p.1 * p.2) '' (A ×ˢ B) from (Set.image_prod _).symm]
      exact (hA.prod hB).image continuous_mul
  let S₀ : Set G := C₀ * Kmax
  let S₁ : Set G := C₀ * Kmax⁻¹
  have hS₀_comp : IsCompact S₀ := hmul_comp hC₀_comp hKmax_comp
  have hS₁_comp : IsCompact S₁ := hmul_comp hC₀_comp (by
    rw [← Set.image_inv_eq_inv]
    exact hKmax_comp.image continuous_inv)
  have hU₀_S₀ : U₀ ⊆ S₀ := fun x hx ↦
    ⟨x, hU₀_sub hx, 1, isMaxCompactAdelicGL_one n, mul_one x⟩
  have hU₀_S₁ : U₀ ⊆ S₁ := fun x hx ↦
    ⟨x, hU₀_sub hx, 1, by
      change (1 : G)⁻¹ ∈ Kmax
      rw [inv_one]
      exact isMaxCompactAdelicGL_one n, mul_one x⟩
  have hU₀_pos : 0 < μ U₀ := hU₀_open.measure_pos μ ⟨1, h1U₀⟩
  have hS₀_pos : μ S₀ ≠ 0 := (hU₀_pos.trans_le (measure_mono hU₀_S₀)).ne'
  have hS₁_pos : μ S₁ ≠ 0 := (hU₀_pos.trans_le (measure_mono hU₀_S₁)).ne'
  have hS₀_top : μ S₀ ≠ ⊤ := hS₀_comp.measure_lt_top.ne
  have hS₁_top : μ S₁ ≠ ⊤ := hS₁_comp.measure_lt_top.ne
  have hle₁ : rightModularFactor F n k ≤ 1 := by
    have hm_rk : Measurable (· * k : G → G) := (continuous_id.mul continuous_const).measurable
    have hmod_k : Measure.map (· * k : G → G) μ = (rightModularFactor F n k : ℝ≥0∞) • μ :=
      map_mulRight_eq_smul_modular F k
    have hev := congrArg (fun ν : Measure G ↦ ν S₁) hmod_k
    rw [Measure.map_apply hm_rk hS₁_comp.isClosed.measurableSet, smul_apply, smul_eq_mul] at hev
    have hpre_sub : (· * k : G → G) ⁻¹' S₁ ⊆ S₁ := by
      rintro x ⟨c, hc, m, hm, hcm⟩
      have hmk : m * k⁻¹ ∈ Kmax⁻¹ := by
        rw [Set.mem_inv] at hm ⊢
        have heq : (m * k⁻¹)⁻¹ = k * m⁻¹ := by group
        rw [heq]
        exact isMaxCompactAdelicGL_mul hk hm
      change c * m = x * k at hcm
      refine ⟨c, hc, m * k⁻¹, hmk, ?_⟩
      calc c * (m * k⁻¹) = (c * m) * k⁻¹ := by group
        _ = (x * k) * k⁻¹ := by rw [hcm]
        _ = x := mul_inv_cancel_right x k
    have h1 : (rightModularFactor F n k : ℝ≥0∞) * μ S₁ ≤ μ S₁ := by
      rw [← hev]
      exact measure_mono hpre_sub
    have htr := ENNReal.toReal_mono hS₁_top h1
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
    have hpos_S₁ : 0 < (μ S₁).toReal := ENNReal.toReal_pos hS₁_pos hS₁_top
    have hle_r : (rightModularFactor F n k : ℝ) ≤ 1 := by nlinarith
    exact_mod_cast hle_r
  have hge₁ : 1 ≤ rightModularFactor F n k := by
    have hm_rki : Measurable (· * k⁻¹ : G → G) := (continuous_id.mul continuous_const).measurable
    have hmod_ki : Measure.map (· * k⁻¹ : G → G) μ = (rightModularFactor F n k⁻¹ : ℝ≥0∞) • μ :=
      map_mulRight_eq_smul_modular F k⁻¹
    have hev := congrArg (fun ν : Measure G ↦ ν S₀) hmod_ki
    rw [Measure.map_apply hm_rki hS₀_comp.isClosed.measurableSet, smul_apply, smul_eq_mul] at hev
    have hpre_sub : (· * k⁻¹ : G → G) ⁻¹' S₀ ⊆ S₀ := by
      rintro x ⟨c, hc, m, hm, hcm⟩
      change c * m = x * k⁻¹ at hcm
      refine ⟨c, hc, m * k, isMaxCompactAdelicGL_mul hm hk, ?_⟩
      calc c * (m * k) = (c * m) * k := by group
        _ = (x * k⁻¹) * k := by rw [hcm]
        _ = x := inv_mul_cancel_right x k
    have h1 : (rightModularFactor F n k⁻¹ : ℝ≥0∞) * μ S₀ ≤ μ S₀ := by
      rw [← hev]
      exact measure_mono hpre_sub
    have htr := ENNReal.toReal_mono hS₀_top h1
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
    have hpos_S₀ : 0 < (μ S₀).toReal := ENNReal.toReal_pos hS₀_pos hS₀_top
    have : (rightModularFactor F n k⁻¹ : ℝ) ≤ 1 := by nlinarith
    have hprod := rightModularFactor_mul F k k⁻¹
    rw [mul_inv_cancel, rightModularFactor_one F n] at hprod
    have hr : (rightModularFactor F n k : ℝ) * (rightModularFactor F n k⁻¹ : ℝ) = 1 := by
      exact_mod_cast hprod.symm
    have hnn_k : (0 : ℝ) ≤ (rightModularFactor F n k : ℝ) := (rightModularFactor F n k).2
    have hge_r : (1 : ℝ) ≤ (rightModularFactor F n k : ℝ) := by nlinarith
    exact_mod_cast hge_r
  exact le_antisymm hle₁ hge₁

/-- **Unimodularity of $\mathrm{GL}_n(\mathbb{A}_F)$**: `adelicGLHaar F n` is right-invariant
under multiplication by every $g \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem isMulRightInvariant_adelicGLHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    let _ : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
      borel (GL (Fin n) (AdeleRing (𝓞 F) F))
    Measure.IsMulRightInvariant (adelicGLHaar F n) := by
  let G := GL (Fin n) (AdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G := borel G
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨u, a, k, hu, hk, rfl⟩ := exists_global_iwasawa g
  have hmod1 : rightModularFactor F n (u * diagonalGL a * k) = 1 := by
    rw [rightModularFactor_mul, rightModularFactor_mul, rightModularFactor_upperUnipotent F hu,
      rightModularFactor_diagonalGL F a, rightModularFactor_maxCompact F hk, one_mul, one_mul]
  have hm : Measure.map (· * (u * diagonalGL a * k)) (adelicGLHaar F n) =
      (rightModularFactor F n (u * diagonalGL a * k) : ℝ≥0∞) • adelicGLHaar F n :=
    map_mulRight_eq_smul_modular F (u * diagonalGL a * k)
  rw [hmod1, ENNReal.coe_one, one_smul] at hm
  exact hm

end GlobalHaarAndUnimodularity

/-! ### 2. Norm-One Subgroup and Radial Splitting -/

section NormOneAndRadialSplitting

/-- The closed subgroup $\mathrm{GL}_n(\mathbb{A}_F)^1 := \ker(\|\det(\cdot)\|_{\mathbb{A}})$ of
adelic matrices of determinant norm $1$. -/
def adelicNormOneGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
  (glAdelicNorm F n).ker

@[simp, grind =]
theorem mem_adelicNormOneGL_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {g : GL (Fin n) (AdeleRing (𝓞 F) F)} :
    g ∈ adelicNormOneGL F n ↔ glAdelicNorm F n g = 1 := by
  rfl

private lemma continuous_det_gl {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ} :
    Continuous (Matrix.GeneralLinearGroup.det : GL (Fin n) R → Rˣ) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hc1 : Continuous (fun g : GL (Fin n) R ↦ g.val.det) :=
    Continuous.matrix_det Units.continuous_val
  have hc2 : Continuous (fun g : GL (Fin n) R ↦
      MulOpposite.op (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) := by
    have hfun : (fun g : GL (Fin n) R ↦ (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) =
        fun g ↦ (g⁻¹).val.det := funext fun g ↦ by
      rw [← map_inv]
      rfl
    rw [show (fun g : GL (Fin n) R ↦
        MulOpposite.op (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) =
      MulOpposite.op ∘ fun g ↦ (g⁻¹).val.det from
      funext fun g ↦ congrArg MulOpposite.op (congrFun hfun g)]
    exact MulOpposite.continuous_op.comp (Continuous.matrix_det Units.continuous_coe_inv)
  exact hc1.prodMk hc2

lemma continuous_glAdelicNorm (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (glAdelicNorm F n) := by
  have heq : (glAdelicNorm F n : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ≥0ˣ) =
      ideleNorm ∘ Matrix.GeneralLinearGroup.det := funext fun g ↦ glAdelicNorm_apply F g
  rw [heq]
  exact continuous_ideleNorm.comp continuous_det_gl

/-- `adelicNormOneGL F n` is closed in $\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem isClosed_adelicNormOneGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    IsClosed (adelicNormOneGL F n : Set (GL (Fin n) (AdeleRing (𝓞 F) F))) :=
  isClosed_singleton.preimage (continuous_glAdelicNorm F n)

/-- Principal rational lattice $\mathrm{GL}_n(F) \le \mathrm{GL}_n(\mathbb{A}_F)^1$. -/
def rationalNormOneGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Subgroup (adelicNormOneGL F n) :=
  (rationalGLSubgroup (𝓞 F) F n).comap (adelicNormOneGL F n).subtype

theorem mem_rationalNormOneGL_iff {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {g₁ : adelicNormOneGL F n} :
    g₁ ∈ rationalNormOneGL F n ↔ ∃ γ : GL (Fin n) F, g₁.1 = rationalGLHom (𝓞 F) F n γ := by
  dsimp only [rationalNormOneGL]
  change (∃ γ : GL (Fin n) F, rationalGLHom (𝓞 F) F n γ = g₁.1) ↔ _
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ.symm⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ, hγ.symm⟩⟩

/-- Embeds a positive real number into the group of positive units `ℝ≥0ˣ`. -/
@[expose] def posRealToUnits (x : Set.Ioi (0 : ℝ)) : ℝ≥0ˣ :=
  Units.mk0 ⟨x.1, x.2.le⟩ fun h ↦ x.2.ne' (congrArg Subtype.val h)

/-- Principal `n`-th root on the group of positive units `ℝ≥0ˣ`. -/
@[expose] def posUnitsRpow (n : ℕ) (u : ℝ≥0ˣ) : ℝ≥0ˣ :=
  Units.mk0 ⟨((u : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹), Real.rpow_nonneg (u : ℝ≥0).2 _⟩ (by
    apply Subtype.ext_iff.not.mpr
    exact (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr u.ne_zero.bot_lt) _).ne')

private lemma continuous_posRealToUnits : Continuous posRealToUnits := by
  rw [Units.continuous_iff]
  have hc1 : Continuous (fun x : Set.Ioi (0 : ℝ) ↦ (⟨x.1, x.2.le⟩ : ℝ≥0)) :=
    continuous_subtype_val.subtype_mk _
  have hc2 : Continuous (fun x : Set.Ioi (0 : ℝ) ↦ (⟨x.1⁻¹, inv_nonneg.mpr x.2.le⟩ : ℝ≥0)) :=
    continuous_subtype_val.inv₀ (fun x ↦ x.2.ne') |>.subtype_mk _
  refine ⟨hc1, ?_⟩
  have hfun : (fun x : Set.Ioi (0 : ℝ) ↦ (((posRealToUnits x)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
      fun x ↦ ⟨x.1⁻¹, inv_nonneg.mpr x.2.le⟩ := funext fun x ↦ by
    ext
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
    rfl
  rwa [hfun]

private lemma continuous_posUnitsRpow (n : ℕ) : Continuous (posUnitsRpow n) := by
  rw [Units.continuous_iff]
  have hc_base : Continuous (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp Units.continuous_val
  have hpos_u : ∀ u : ℝ≥0ˣ, ((u : ℝ≥0) : ℝ) ≠ 0 :=
    fun u ↦ (NNReal.coe_pos.mpr u.ne_zero.bot_lt).ne'
  have hc1 : Continuous (fun u : ℝ≥0ˣ ↦
      (⟨((u : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹), Real.rpow_nonneg (u : ℝ≥0).2 _⟩ : ℝ≥0)) :=
    (hc_base.rpow_const fun u ↦ Or.inl (hpos_u u)).subtype_mk _
  have hc2 : Continuous (fun u : ℝ≥0ˣ ↦
      (⟨(((u : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹))⁻¹,
        inv_nonneg.mpr (Real.rpow_nonneg (u : ℝ≥0).2 _)⟩ : ℝ≥0)) :=
    ((hc_base.rpow_const fun u ↦ Or.inl (hpos_u u)).inv₀ fun u ↦
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr u.ne_zero.bot_lt) _).ne').subtype_mk _
  refine ⟨hc1, ?_⟩
  have hfun : (fun u : ℝ≥0ˣ ↦ (((posUnitsRpow n u)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
      fun u ↦ ⟨(((u : ℝ≥0) : ℝ) ^ ((n : ℝ)⁻¹))⁻¹,
        inv_nonneg.mpr (Real.rpow_nonneg (u : ℝ≥0).2 _)⟩ := funext fun u ↦ by
    ext
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
    rfl
  rwa [hfun]

/-- Canonical central radial section $\rho_n : (0, \infty) \to \mathrm{GL}_n(\mathbb{A}_F)$ sending
$t > 0$ to $\mathrm{diag}(\mathrm{radialIdele}_F(t^{1/n}), \dots, \mathrm{radialIdele}_F(t^{1/n}))$
(normalized to $1$ when $n = 0$). -/
def adelicRadialSection (F : Type*) [Field F] [NumberField F] (n : ℕ) (x : Set.Ioi (0 : ℝ)) :
    GL (Fin n) (AdeleRing (𝓞 F) F) :=
  if 1 ≤ n then
    Matrix.GeneralLinearGroup.scalar (Fin n) (radialIdele F (posUnitsRpow n (posRealToUnits x)))
  else 1

theorem adelicRadialSection_of_one_le (F : Type*) [Field F] [NumberField F] {n : ℕ} (hn : 1 ≤ n)
    (x : Set.Ioi (0 : ℝ)) :
    adelicRadialSection F n x =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (radialIdele F (posUnitsRpow n (posRealToUnits x))) := by
  simp only [adelicRadialSection, hn, ↓reduceIte]

@[simp, grind =]
theorem adelicRadialSection_one (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    adelicRadialSection F n ⟨1, zero_lt_one⟩ = 1 := by
  dsimp only [adelicRadialSection]
  split_ifs with hn
  · have h1 : posUnitsRpow n (posRealToUnits ⟨1, zero_lt_one⟩) = 1 := by
      apply Units.ext
      ext
      change (1 : ℝ) ^ ((n : ℝ)⁻¹) = 1
      exact Real.one_rpow _
    rw [h1, map_one, map_one]
  · rfl

theorem adelicRadialSection_mul (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (x y : Set.Ioi (0 : ℝ)) :
    adelicRadialSection F n ⟨x.1 * y.1, mul_pos x.2 y.2⟩ =
      adelicRadialSection F n x * adelicRadialSection F n y := by
  dsimp only [adelicRadialSection]
  split_ifs with hn
  · rw [← map_mul, ← map_mul]
    congr 2
    apply Units.ext
    ext
    change (x.1 * y.1) ^ ((n : ℝ)⁻¹) = x.1 ^ ((n : ℝ)⁻¹) * y.1 ^ ((n : ℝ)⁻¹)
    exact Real.mul_rpow x.2.le y.2.le
  · exact (mul_one 1).symm

theorem adelicRadialSection_posInv (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (x : Set.Ioi (0 : ℝ)) :
    adelicRadialSection F n (posInv x) = (adelicRadialSection F n x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← adelicRadialSection_mul]
  have h1 : (⟨(posInv x).1 * x.1, mul_pos (posInv x).2 x.2⟩ : Set.Ioi (0 : ℝ)) =
      ⟨1, zero_lt_one⟩ := Subtype.ext (inv_mul_cancel₀ x.2.ne')
  rw [h1, adelicRadialSection_one]

theorem contragredientGL_adelicRadialSection (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (x : Set.Ioi (0 : ℝ)) :
    contragredientGL (adelicRadialSection F n x) = adelicRadialSection F n (posInv x) := by
  rw [adelicRadialSection_posInv]
  dsimp only [adelicRadialSection]
  split_ifs with hn
  · apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    change ((Matrix.GeneralLinearGroup.scalar (Fin n) _)⁻¹).val j i =
      ((Matrix.GeneralLinearGroup.scalar (Fin n) _)⁻¹).val i j
    rw [← map_inv]
    by_cases hij : i = j
    · subst hij
      rfl
    · change Matrix.diagonal _ j i = Matrix.diagonal _ i j
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hij), Matrix.diagonal_apply_ne _ hij]
  · simp

theorem adelicRadialSection_comm (F : Type*) [Field F] [NumberField F] (n : ℕ)
    (x : Set.Ioi (0 : ℝ)) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicRadialSection F n x * g = g * adelicRadialSection F n x := by
  dsimp only [adelicRadialSection]
  split_ifs with hn
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    change Matrix.diagonal _ * g.val = g.val * Matrix.diagonal _
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact mul_comm _ _
  · rw [one_mul, mul_one]

theorem adelicRadialSection_mem_scalarRange (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (x : Set.Ioi (0 : ℝ)) :
    adelicRadialSection F n x ∈ (Matrix.GeneralLinearGroup.scalar (Fin n)).range := by
  dsimp only [adelicRadialSection]
  rw [ite_eq_left hn]
  exact ⟨_, rfl⟩

theorem glAdelicNorm_adelicRadialSection (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (x : Set.Ioi (0 : ℝ)) :
    ((glAdelicNorm F n (adelicRadialSection F n x) : ℝ≥0) : ℝ) = posNorm x := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  dsimp only [adelicRadialSection]
  rw [ite_eq_left hn, glAdelicNorm_apply F]
  let z := radialIdele F (posUnitsRpow n (posRealToUnits x))
  have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) z) =
      z ^ n := by
    apply Units.ext
    change (Matrix.diagonal fun _ : Fin n ↦ (z : AdeleRing (𝓞 F) F)).det = _
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Units.val_pow_eq_pow_val]
  rw [hdet, map_pow, ideleNorm_radialIdele, Units.val_pow_eq_pow_val, NNReal.coe_pow]
  change (x.1 ^ ((n : ℝ)⁻¹)) ^ n = x.1
  rw [← Real.rpow_natCast, ← Real.rpow_mul x.2.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0),
    Real.rpow_one]

/-- Scalar idele embedding $\mathbb{A}_F^\times \to \mathrm{GL}_n(\mathbb{A}_F)$ is continuous. -/
theorem continuous_scalar_adelicGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin n) :
      IdeleGroup (𝓞 F) F → GL (Fin n) (AdeleRing (𝓞 F) F)) := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  have hmat : Continuous (fun a : AdeleRing (𝓞 F) F ↦ Matrix.diagonal fun _ : Fin n ↦ a) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.diagonal_apply_eq] using continuous_id'
    · simpa only [Matrix.diagonal_apply_ne _ hij] using continuous_const
  have hc1 : Continuous (fun z : IdeleGroup (𝓞 F) F ↦
      (Matrix.GeneralLinearGroup.scalar (Fin n) z).val) :=
    hmat.comp Units.continuous_val
  have hc2 : Continuous (fun z : IdeleGroup (𝓞 F) F ↦
      MulOpposite.op ((Matrix.GeneralLinearGroup.scalar (Fin n) z)⁻¹).val) := by
    have hfun : (fun z : IdeleGroup (𝓞 F) F ↦
        ((Matrix.GeneralLinearGroup.scalar (Fin n) z)⁻¹).val) =
        fun z ↦ Matrix.diagonal fun _ : Fin n ↦ ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) :=
      funext fun z ↦ by
        rw [← map_inv]
        rfl
    rw [show (fun z : IdeleGroup (𝓞 F) F ↦
        MulOpposite.op ((Matrix.GeneralLinearGroup.scalar (Fin n) z)⁻¹).val) =
      MulOpposite.op ∘ fun z ↦ Matrix.diagonal fun _ : Fin n ↦
        ((z⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) from
      funext fun z ↦ congrArg MulOpposite.op (congrFun hfun z)]
    exact MulOpposite.continuous_op.comp (hmat.comp Units.continuous_coe_inv)
  exact hc1.prodMk hc2

/-- Continuity of `adelicRadialSection F n`. -/
theorem continuous_adelicRadialSection (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Continuous (adelicRadialSection F n) := by
  unfold adelicRadialSection
  split_ifs with hn
  · exact (continuous_scalar_adelicGL F n).comp
      ((radialIdele F).continuous.comp ((continuous_posUnitsRpow n).comp continuous_posRealToUnits))
  · exact continuous_const

/-- Contragredient automorphism restricted to $\mathrm{GL}_n(\mathbb{A}_F)^1$. -/
def contragredientNormOneGL (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    adelicNormOneGL F n ≃ₜ* adelicNormOneGL F n where
  toFun g₁ := ⟨contragredientGL g₁.1, by
    rw [mem_adelicNormOneGL_iff, glAdelicNorm_apply F, det_contragredientGL, map_inv]
    have h1 : ideleNorm (Matrix.GeneralLinearGroup.det g₁.1) = 1 :=
      (glAdelicNorm_apply F g₁.1).symm.trans (mem_adelicNormOneGL_iff.mp g₁.2)
    rw [h1, inv_one]⟩
  invFun g₁ := ⟨contragredientGL g₁.1, by
    rw [mem_adelicNormOneGL_iff, glAdelicNorm_apply F, det_contragredientGL, map_inv]
    have h1 : ideleNorm (Matrix.GeneralLinearGroup.det g₁.1) = 1 :=
      (glAdelicNorm_apply F g₁.1).symm.trans (mem_adelicNormOneGL_iff.mp g₁.2)
    rw [h1, inv_one]⟩
  left_inv g₁ := Subtype.ext (contragredientGL_apply_contragredientGL g₁.1)
  right_inv g₁ := Subtype.ext (contragredientGL_apply_contragredientGL g₁.1)
  map_mul' g₁ h₁ := Subtype.ext (map_mul contragredientGL g₁.1 h₁.1)
  continuous_toFun := (continuous_contragredientGL.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_contragredientGL.comp continuous_subtype_val).subtype_mk _

/-- Subgroup coercion of `contragredientNormOneGL` agrees with `contragredientGL`. -/
@[simp, grind =]
theorem coe_contragredientNormOneGL (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (g₁ : adelicNormOneGL F n) :
    (contragredientNormOneGL F n g₁ : GL (Fin n) (AdeleRing (𝓞 F) F)) = contragredientGL g₁.1 := by
  rfl

/-- Induced contragredient homeomorphism $[g_1] \mapsto [(g_1^{-1})^{\mathsf{T}}]$ on the norm-one
automorphic quotient $\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)^1$. -/
def contragredientNormOneQuot (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    RightCosetQuotient (rationalNormOneGL F n) ≃ₜ RightCosetQuotient (rationalNormOneGL F n) := by
  let ι₁ := contragredientNormOneGL F n
  have hrel : ∀ x y : adelicNormOneGL F n,
      QuotientGroup.rightRel (rationalNormOneGL F n) x y →
      QuotientGroup.rightRel (rationalNormOneGL F n) (ι₁ x) (ι₁ y) := by
    intro x y hxy
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    obtain ⟨γ, hγ⟩ := mem_rationalNormOneGL_iff.mp hxy
    refine mem_rationalNormOneGL_iff.mpr ⟨contragredientGL γ, ?_⟩
    change contragredientGL y.1 * (contragredientGL x.1)⁻¹ =
      rationalGLHom (𝓞 F) F n (contragredientGL γ)
    rw [← map_inv, ← map_mul]
    have hyx : y.1 * x.1⁻¹ = rationalGLHom (𝓞 F) F n γ := hγ
    rw [hyx]
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    change ((rationalGLHom (𝓞 F) F n γ)⁻¹).val j i =
      (rationalGLHom (𝓞 F) F n (contragredientGL γ)).val i j
    rw [← map_inv, rationalGLHom_val_apply, rationalGLHom_val_apply]
    rfl
  let f : RightCosetQuotient (rationalNormOneGL F n) →
      RightCosetQuotient (rationalNormOneGL F n) :=
    Quotient.map' ι₁ hrel
  have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    change Quotient.mk _ (ι₁ (ι₁ x)) = Quotient.mk _ x
    have hxx : ι₁ (ι₁ x) = x := Subtype.ext (contragredientGL_apply_contragredientGL x.1)
    rw [hxx]
  have hf_cont : Continuous f := by
    refine continuous_def.mpr fun W hW ↦ isOpen_coinduced.mpr ?_
    exact hW.preimage (continuous_quot_mk.comp ι₁.toHomeomorph.continuous)
  exact
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      continuous_toFun := hf_cont
      continuous_invFun := hf_cont }

@[simp, grind =]
theorem contragredientNormOneQuot_mk {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g₁ : adelicNormOneGL F n) :
    contragredientNormOneQuot F n (Quotient.mk _ g₁) =
      Quotient.mk _ (contragredientNormOneGL F n g₁) := by
  rfl

/-- Radial product homeomorphism $(0, \infty) \times \mathrm{GL}_n(\mathbb{A}_F)^1
\simeq_{\mathrm{t}} \mathrm{GL}_n(\mathbb{A}_F)$ for $n \ge 1$. -/
def adelicRadialProdHomeomorph (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) :
    Set.Ioi (0 : ℝ) × adelicNormOneGL F n ≃ₜ GL (Fin n) (AdeleRing (𝓞 F) F) where
  toFun p := adelicRadialSection F n p.1 * p.2.1
  invFun g :=
    let x : Set.Ioi (0 : ℝ) :=
      ⟨((glAdelicNorm F n g : ℝ≥0) : ℝ), NNReal.coe_pos.mpr (glAdelicNorm F n g).ne_zero.bot_lt⟩
    (x, ⟨(adelicRadialSection F n x)⁻¹ * g, by
      rw [mem_adelicNormOneGL_iff, map_mul, map_inv]
      have hx : glAdelicNorm F n (adelicRadialSection F n x) = glAdelicNorm F n g := by
        apply Units.ext
        ext
        exact glAdelicNorm_adelicRadialSection F hn x
      rw [hx, inv_mul_cancel]⟩)
  left_inv p := by
    have hnorm : glAdelicNorm F n (adelicRadialSection F n p.1 * p.2.1) = posRealToUnits p.1 := by
      rw [map_mul, mem_adelicNormOneGL_iff.mp p.2.2, mul_one]
      apply Units.ext
      ext
      exact glAdelicNorm_adelicRadialSection F hn p.1
    have hx_eq : (⟨((glAdelicNorm F n (adelicRadialSection F n p.1 * p.2.1) : ℝ≥0) : ℝ),
        NNReal.coe_pos.mpr (glAdelicNorm F n _).ne_zero.bot_lt⟩ : Set.Ioi (0 : ℝ)) = p.1 := by
      apply Subtype.ext
      change ((glAdelicNorm F n (adelicRadialSection F n p.1 * p.2.1) : ℝ≥0) : ℝ) = p.1.1
      rw [hnorm]
      rfl
    refine Prod.ext hx_eq (Subtype.ext ?_)
    dsimp only
    rw [hx_eq, inv_mul_cancel_left]
  right_inv g := by
    dsimp only
    exact mul_inv_cancel_left _ g
  continuous_toFun :=
    ((continuous_adelicRadialSection F n).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have hx_cont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
        (⟨((glAdelicNorm F n g : ℝ≥0) : ℝ),
          NNReal.coe_pos.mpr (glAdelicNorm F n g).ne_zero.bot_lt⟩ : Set.Ioi (0 : ℝ))) :=
      (NNReal.continuous_coe.comp (Units.continuous_val.comp
        (continuous_glAdelicNorm F n))).subtype_mk _
    exact hx_cont.prodMk
      (((((continuous_adelicRadialSection F n).comp hx_cont).inv).mul continuous_id).subtype_mk _)

@[simp, grind =]
theorem adelicRadialProdHomeomorph_apply (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (p : Set.Ioi (0 : ℝ) × adelicNormOneGL F n) :
    adelicRadialProdHomeomorph F hn p = adelicRadialSection F n p.1 * p.2.1 := by
  rfl

/-- Multiplicative translation on $(0, \infty)$ preserves `mulHaarPos`. -/
theorem map_mulPos_mulHaarPos (a : Set.Ioi (0 : ℝ)) :
    Measure.map (fun x : Set.Ioi (0 : ℝ) ↦ (⟨a.1 * x.1, mul_pos a.2 x.2⟩ : Set.Ioi (0 : ℝ)))
      mulHaarPos = mulHaarPos := by
  let f : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun x ↦ ⟨a.1 * x.1, mul_pos a.2 x.2⟩
  have hf_meas : Measurable f :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _ |>.measurable
  change Measure.map f (Measure.map expMeasEquiv MeasureTheory.volume) =
    Measure.map expMeasEquiv MeasureTheory.volume
  rw [Measure.map_map hf_meas expMeasEquiv.measurable]
  have hcomp : f ∘ expMeasEquiv = expMeasEquiv ∘ (Real.log a.1 + ·) := by
    funext u
    apply Subtype.ext
    change a.1 * Real.exp u = Real.exp (Real.log a.1 + u)
    rw [Real.exp_add, Real.exp_log a.2]
  rw [hcomp, ← Measure.map_map expMeasEquiv.measurable (measurable_const_add _),
    map_add_left_eq_self]

end NormOneAndRadialSplitting

end AutomorphicForm.RankinSelberg.CuspidalStandardL
end PaperLib
