/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanZetaIntegral
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.CapelliMellinContinuation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Archimedean Placewise Splitting and Simple-Root Iwasawa Coordinates

Establishes the placewise topological-group splitting of $\mathrm{GL}_m(F_\infty)$, the maximal
compact subgroup `ArchMaxCompact F m` with normalized probability Haar measure, the left $N A K$
homeomorphism $U_m(F_\infty) \backslash \mathrm{GL}_m(F_\infty) \simeq_t
\mathbb{R}_{>0}^{|\Sigma_\infty| m} \times K_m$ in simple-root coordinates, and explicit formulas
for `archMixedDetNorm` and placewise bottom-row Euclidean norms.

## Main declarations

- `mixedGLSplitMulEquiv`, `mixedGLSplitHomeo`, `ArchMaxCompact`, `embedArchMaxCompact`,
  `archMaxCompactHaar`, `isHaarAndProb_archMaxCompactHaar`.
- `archOrthantDim`, `archOrthantSplitEquiv`, `archOrthantIdx`, `archDiagCoord`, `archDiagLog`,
  `archDiagPos`, `archIwasawaQuotHomeo`, `borelSpace_archMixedUnipQuotient`.
- `archDetWeight`, `archModExp`, `archMixedDetNorm_eq_norm_det`, `archMixedDetNorm_iwasawa`,
  `placeVecNorm`, `placeVecNorm_archBottomRow_iwasawa`.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
namespace PaperLib
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CapelliMellin
open AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries
open Complex Filter Function IsDedekindDomain Matrix _root_.NumberField
open MeasureTheory hiding RightCosetQuotient
open _root_.NumberField.InfinitePlace _root_.NumberField.mixedEmbedding Set TopologicalSpace
open Topology TauCeti
open TauCeti.GlobalNumberFields
open scoped BigOperators ComplexConjugate ENNReal MatrixGroups NNReal _root_.NumberField Pointwise

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

private noncomputable local instance instFintypeIsRealAIS {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

private noncomputable local instance instFintypeIsComplexAIS {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

noncomputable local instance instSecondCountableComplexAIS : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

/-! ### 1. Placewise Splitting and Topology of $\mathrm{GL}_m(F_\infty)$ -/

section PlacewiseGLTopology

lemma isFiniteMeasureOnCompacts_map_homeo {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (h : X ≃ₜ Y) :
    IsFiniteMeasureOnCompacts (μ.map h) :=
  ⟨fun K hK ↦ by
    rw [Measure.map_apply h.continuous.measurable hK.isClosed.measurableSet]
    have hpre : h ⁻¹' K = h.symm '' K := by
      ext x
      exact ⟨fun hx ↦ ⟨h x, hx, h.symm_apply_apply x⟩,
        fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, Set.mem_preimage, h.apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact (hK.image h.symm.continuous).measure_lt_top⟩

private lemma isOpenEmbedding_unitsVal_rclike (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    Topology.IsOpenEmbedding (Units.val : GL (Fin m) 𝕜 → Matrix (Fin m) (Fin m) 𝕜) := by
  let U : Set (Matrix (Fin m) (Fin m) 𝕜) := {M | IsUnit M.det}
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin m) (Fin m) 𝕜 → 𝕜) :=
    Continuous.matrix_det continuous_id
  have hU_open : IsOpen U := by
    have heq : U = Matrix.det ⁻¹' ({0}ᶜ : Set 𝕜) := by
      ext M
      simp [U, isUnit_iff_ne_zero]
    rw [heq]
    exact isOpen_compl_singleton.preimage hdet_cont
  have hinv_contOn : ContinuousOn (fun M : Matrix (Fin m) (Fin m) 𝕜 ↦ M⁻¹) U := by
    have heq : Set.EqOn (fun M : Matrix (Fin m) (Fin m) 𝕜 ↦ M⁻¹)
        (fun M ↦ (M.det)⁻¹ • M.adjugate) U := fun M hM ↦ by
      dsimp only
      rw [Matrix.inv_def, Ring.inverse_of_isUnit hM, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
    refine ContinuousOn.congr ?_ heq
    refine ContinuousOn.smul (f := fun M : Matrix (Fin m) (Fin m) 𝕜 ↦ M.det⁻¹)
      (g := Matrix.adjugate) ?_ ?_
    · exact ContinuousOn.inv₀ hdet_cont.continuousOn fun _ hM ↦ IsUnit.ne_zero hM
    · exact continuous_id.matrix_adjugate.continuousOn
  have hind : Topology.IsInducing (Units.val : GL (Fin m) 𝕜 → Matrix (Fin m) (Fin m) 𝕜) := by
    rw [Topology.isInducing_iff]
    refine le_antisymm Units.continuous_val.le_induced ?_
    have emb := Units.isEmbedding_embedProduct (M := Matrix (Fin m) (Fin m) 𝕜)
    rw [emb.eq_induced]
    let f : Matrix (Fin m) (Fin m) 𝕜 →
        Matrix (Fin m) (Fin m) 𝕜 × (Matrix (Fin m) (Fin m) 𝕜)ᵐᵒᵖ :=
      fun M ↦ (M, MulOpposite.op M⁻¹)
    have hf_contOn : ContinuousOn f U :=
      continuousOn_id.prodMk (MulOpposite.continuous_op.comp_continuousOn hinv_contOn)
    have hcomp : Units.embedProduct (Matrix (Fin m) (Fin m) 𝕜) = f ∘ Units.val := by
      ext g : 1
      refine Prod.ext rfl (congrArg MulOpposite.op ?_)
      exact Matrix.coe_units_inv g
    intro s hs
    rw [isOpen_induced_iff] at hs ⊢
    obtain ⟨V, hV, rfl⟩ := hs
    obtain ⟨W, hW_open, hUW⟩ := continuousOn_iff'.mp hf_contOn V hV
    refine ⟨W ∩ U, hW_open.inter hU_open, ?_⟩
    ext g
    have hgU : g.val ∈ U := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
    change g.val ∈ W ∧ g.val ∈ U ↔ Units.embedProduct (Matrix (Fin m) (Fin m) 𝕜) g ∈ V
    rw [hcomp, Function.comp_apply]
    have hmem : g.val ∈ f ⁻¹' V ∩ U ↔ g.val ∈ W ∩ U := Set.ext_iff.mp hUW g.val
    exact ⟨fun ⟨hgW, _⟩ ↦ (hmem.mpr ⟨hgW, hgU⟩).1, fun hfv ↦ ⟨(hmem.mp ⟨hfv, hgU⟩).1, hgU⟩⟩
  refine Topology.IsOpenEmbedding.mk ⟨hind, fun _ _ ↦ Units.ext⟩ ?_
  have hrng : Set.range (Units.val : GL (Fin m) 𝕜 → Matrix (Fin m) (Fin m) 𝕜) = U := by
    ext M
    simp only [Set.mem_range, U, ← Matrix.isUnit_iff_isUnit_det]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isUnit, fun hM ↦ ⟨hM.unit, rfl⟩⟩
  rwa [hrng]

lemma locallyCompactSpace_gl_rclike (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    LocallyCompactSpace (GL (Fin m) 𝕜) := by
  have _ : ProperSpace 𝕜 := @FiniteDimensional.proper_rclike 𝕜 𝕜 _ _ _ inferInstance
  have _ : LocallyCompactSpace (Matrix (Fin m) (Fin m) 𝕜) :=
    inferInstanceAs (LocallyCompactSpace (Fin m → Fin m → 𝕜))
  exact (isOpenEmbedding_unitsVal_rclike 𝕜 m).locallyCompactSpace

lemma secondCountable_gl_rclike (𝕜 : Type*) [RCLike 𝕜]
    [SecondCountableTopology 𝕜] (m : ℕ) :
    SecondCountableTopology (GL (Fin m) 𝕜) := by
  have _ : SecondCountableTopology (Matrix (Fin m) (Fin m) 𝕜) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → 𝕜))
  exact (isOpenEmbedding_unitsVal_rclike 𝕜 m).isInducing.secondCountableTopology

lemma borelSpace_gl_rclike (𝕜 : Type*) [RCLike 𝕜]
    [SecondCountableTopology 𝕜] [BorelSpace 𝕜] (m : ℕ) :
    BorelSpace (GL (Fin m) 𝕜) := by
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val _ = _
  rw [BorelSpace.measurable_eq (α := Matrix (Fin m) (Fin m) 𝕜), ← borel_comap,
    ← (isOpenEmbedding_unitsVal_rclike 𝕜 m).isInducing.eq_induced]

/-- Ring isomorphism splitting $M_m(F_\infty)$ into real and complex place matrix families. -/
def mixedMatSplitRingEquiv (F : Type*) [Field F] (m : ℕ) :
    Matrix (Fin m) (Fin m) (mixedSpace F) ≃+*
      (({w : InfinitePlace F // w.IsReal} → Matrix (Fin m) (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → Matrix (Fin m) (Fin m) ℂ)) where
  toFun M := (fun w ↦ Matrix.of fun i j ↦ (M i j).1 w,
              fun w ↦ Matrix.of fun i j ↦ (M i j).2 w)
  invFun P := Matrix.of fun i j ↦ (fun w ↦ P.1 w i j, fun w ↦ P.2 w i j)
  left_inv _ := Matrix.ext fun _ _ ↦ Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
  right_inv _ := Prod.ext (funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl)
    (funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl)
  map_mul' M N := Prod.ext
    (funext fun w ↦ Matrix.ext fun i j ↦ by
      simp only [Prod.mk_mul_mk, Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply,
        Prod.fst_sum, Finset.sum_apply]
      rfl)
    (funext fun w ↦ Matrix.ext fun i j ↦ by
      simp only [Prod.mk_mul_mk, Pi.mul_apply, Matrix.mul_apply, Matrix.of_apply,
        Prod.snd_sum, Finset.sum_apply]
      rfl)
  map_add' _ _ := Prod.ext
    (funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl)
    (funext fun _ ↦ Matrix.ext fun _ _ ↦ rfl)

/-- Multiplicative isomorphism splitting $\mathrm{GL}_m(F_\infty)$ across real and complex
infinite places of $F$. -/
def mixedGLSplitMulEquiv (F : Type*) [Field F] (m : ℕ) :
    GL (Fin m) (mixedSpace F) ≃*
      (({w : InfinitePlace F // w.IsReal} → GL (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → GL (Fin m) ℂ)) :=
  (Units.mapEquiv (mixedMatSplitRingEquiv F m).toMulEquiv).trans
    (MulEquiv.prodUnits.trans (MulEquiv.piUnits.prodCongr MulEquiv.piUnits))

/-- Real-place entry evaluation of `mixedGLSplitMulEquiv`. -/
theorem mixedGLSplitMulEquiv_fst_val_apply {F : Type*} [Field F] {m : ℕ}
    (g : GL (Fin m) (mixedSpace F)) (v : {w : InfinitePlace F // w.IsReal}) (i j : Fin m) :
    ((mixedGLSplitMulEquiv F m g).1 v).val i j = (g.val i j).1 v := by rfl

/-- Complex-place entry evaluation of `mixedGLSplitMulEquiv`. -/
theorem mixedGLSplitMulEquiv_snd_val_apply {F : Type*} [Field F] {m : ℕ}
    (g : GL (Fin m) (mixedSpace F)) (v : {w : InfinitePlace F // w.IsComplex}) (i j : Fin m) :
    ((mixedGLSplitMulEquiv F m g).2 v).val i j = (g.val i j).2 v := by rfl

/-- Topological group homeomorphism splitting $\mathrm{GL}_m(F_\infty)$ across real and complex
infinite places of $F$. -/
def mixedGLSplitHomeo (F : Type*) [Field F] (m : ℕ) :
    GL (Fin m) (mixedSpace F) ≃ₜ
      (({w : InfinitePlace F // w.IsReal} → GL (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → GL (Fin m) ℂ)) where
  toEquiv := (mixedGLSplitMulEquiv F m).toEquiv
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun w ↦ ?_) (continuous_pi fun w ↦ ?_)
    · refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j ↦ ?_,
        continuous_matrix fun i j ↦ ?_⟩
      · exact (continuous_apply w).comp (continuous_fst.comp (Units.continuous_val.matrix_elem i j))
      · exact (continuous_apply w).comp
          (continuous_fst.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j))
    · refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j ↦ ?_,
        continuous_matrix fun i j ↦ ?_⟩
      · exact (continuous_apply w).comp (continuous_snd.comp (Units.continuous_val.matrix_elem i j))
      · exact (continuous_apply w).comp
          (continuous_snd.comp ((Units.continuous_val.comp continuous_inv).matrix_elem i j))
  continuous_invFun := by
    refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j ↦ ?_,
      continuous_matrix fun i j ↦ ?_⟩
    · exact (continuous_pi fun w : {w : InfinitePlace F // w.IsReal} ↦
          ((Units.continuous_val (M := Matrix (Fin m) (Fin m) ℝ)).matrix_elem i j).comp
            ((continuous_apply w).comp continuous_fst)).prodMk
        (continuous_pi fun w : {w : InfinitePlace F // w.IsComplex} ↦
          ((Units.continuous_val (M := Matrix (Fin m) (Fin m) ℂ)).matrix_elem i j).comp
            ((continuous_apply w).comp continuous_snd))
    · exact (continuous_pi fun w : {w : InfinitePlace F // w.IsReal} ↦
          (((Units.continuous_val (M := Matrix (Fin m) (Fin m) ℝ)).comp continuous_inv
            ).matrix_elem i j).comp ((continuous_apply w).comp continuous_fst)).prodMk
        (continuous_pi fun w : {w : InfinitePlace F // w.IsComplex} ↦
          (((Units.continuous_val (M := Matrix (Fin m) (Fin m) ℂ)).comp continuous_inv
            ).matrix_elem i j).comp ((continuous_apply w).comp continuous_snd))

/-- `GL (Fin m) (mixedSpace F)` is locally compact. -/
theorem locallyCompactSpace_mixedGL (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    LocallyCompactSpace (GL (Fin m) (mixedSpace F)) := by
  have _ := locallyCompactSpace_gl_rclike ℝ m
  have _ := locallyCompactSpace_gl_rclike ℂ m
  exact (mixedGLSplitHomeo F m).isOpenEmbedding.locallyCompactSpace

/-- `GL (Fin m) (mixedSpace F)` is second-countable. -/
theorem secondCountableTopology_mixedGL (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    SecondCountableTopology (GL (Fin m) (mixedSpace F)) := by
  have _ := secondCountable_gl_rclike ℝ m
  have _ := secondCountable_gl_rclike ℂ m
  have _ : Countable {w : InfinitePlace F // w.IsReal} := Finite.to_countable
  have _ : Countable {w : InfinitePlace F // w.IsComplex} := Finite.to_countable
  exact (mixedGLSplitHomeo F m).isInducing.secondCountableTopology

/-- `GL (Fin m) (mixedSpace F)` is a Borel space under `Units.instMeasurableSpace`. -/
theorem borelSpace_mixedGL (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    BorelSpace (GL (Fin m) (mixedSpace F)) := by
  have _ : Countable {w : InfinitePlace F // w.IsReal} := Finite.to_countable
  have _ : Countable {w : InfinitePlace F // w.IsComplex} := Finite.to_countable
  have _ : SecondCountableTopology (mixedSpace F) := inferInstance
  have _ : BorelSpace (mixedSpace F) := inferInstance
  have _ : SecondCountableTopology (Matrix (Fin m) (Fin m) (mixedSpace F)) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → mixedSpace F))
  have _ : BorelSpace (Matrix (Fin m) (Fin m) (mixedSpace F)) :=
    inferInstanceAs (BorelSpace (Fin m → Fin m → mixedSpace F))
  have hind : Topology.IsInducing
      (Units.val : GL (Fin m) (mixedSpace F) → Matrix (Fin m) (Fin m) (mixedSpace F)) := by
    let S := mixedGLSplitHomeo F m
    let SM : Matrix (Fin m) (Fin m) (mixedSpace F) ≃ₜ
        (({w : InfinitePlace F // w.IsReal} → Matrix (Fin m) (Fin m) ℝ) ×
          ({w : InfinitePlace F // w.IsComplex} → Matrix (Fin m) (Fin m) ℂ)) :=
      { toEquiv := (mixedMatSplitRingEquiv F m).toEquiv
        continuous_toFun :=
          (continuous_pi fun w ↦ continuous_matrix fun i j ↦
            (continuous_apply w).comp (continuous_fst.comp (continuous_id.matrix_elem i j))).prodMk
          (continuous_pi fun w ↦ continuous_matrix fun i j ↦
            (continuous_apply w).comp (continuous_snd.comp (continuous_id.matrix_elem i j)))
        continuous_invFun := continuous_matrix fun i j ↦
          (continuous_pi fun w ↦ (continuous_id.matrix_elem i j).comp
            ((continuous_apply w).comp continuous_fst)).prodMk
          (continuous_pi fun w ↦ (continuous_id.matrix_elem i j).comp
            ((continuous_apply w).comp continuous_snd)) }
    have hcomp : SM ∘ (Units.val : GL (Fin m) (mixedSpace F) → _) =
        (Prod.map (fun f w ↦ (f w).val) (fun f w ↦ (f w).val)) ∘ S := rfl
    have hind_R : Topology.IsInducing
        (fun (f : {w : InfinitePlace F // w.IsReal} → GL (Fin m) ℝ) w ↦ (f w).val) :=
      ⟨by
        simp_rw [Pi.topologicalSpace, induced_iInf, induced_compose,
          (isOpenEmbedding_unitsVal_rclike ℝ m).isInducing.eq_induced, induced_compose]
        rfl⟩
    have hind_C : Topology.IsInducing
        (fun (f : {w : InfinitePlace F // w.IsComplex} → GL (Fin m) ℂ) w ↦ (f w).val) :=
      ⟨by
        simp_rw [Pi.topologicalSpace, induced_iInf, induced_compose,
          (isOpenEmbedding_unitsVal_rclike ℂ m).isInducing.eq_induced, induced_compose]
        rfl⟩
    have hprod_ind : Topology.IsInducing
        (Prod.map (fun (f : {w : InfinitePlace F // w.IsReal} → GL (Fin m) ℝ) w ↦ (f w).val)
          (fun (f : {w : InfinitePlace F // w.IsComplex} → GL (Fin m) ℂ) w ↦ (f w).val)) :=
      hind_R.prodMap hind_C
    exact SM.isInducing.of_comp_iff.mp (hcomp ▸ hprod_ind.comp S.isInducing)
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val _ = _
  rw [BorelSpace.measurable_eq (α := Matrix (Fin m) (Fin m) (mixedSpace F)), ← borel_comap,
    ← hind.eq_induced]

end PlacewiseGLTopology

/-! ### 2. Maximal Compact Subgroup, Simple-Root Orthant, and Left $N A K$ Homeomorphism -/

section LeftIwasawaHomeomorph

/-- Maximal compact subgroup $\prod_{w \mid \infty} K_w$ of $\mathrm{GL}_m(F_\infty)$, equal to
$\mathrm{O}(m)$ at real places and $\mathrm{U}(m)$ at complex places. -/
abbrev ArchMaxCompact (F : Type*) [Field F] (m : ℕ) : Type _ :=
  ({w : InfinitePlace F // w.IsReal} → unitarySubgroup (GL (Fin m) ℝ)) ×
    ({w : InfinitePlace F // w.IsComplex} → unitarySubgroup (GL (Fin m) ℂ))

lemma compactSpace_archMaxCompact (F : Type*) [Field F] (m : ℕ) :
    CompactSpace (ArchMaxCompact F m) := by
  have _ : CompactSpace (unitarySubgroup (GL (Fin m) ℝ)) :=
    isCompact_iff_compactSpace.mp Matrix.GeneralLinearGroup.isCompact_unitarySubgroup
  have _ : CompactSpace (unitarySubgroup (GL (Fin m) ℂ)) :=
    isCompact_iff_compactSpace.mp Matrix.GeneralLinearGroup.isCompact_unitarySubgroup
  infer_instance

lemma secondCountable_archMaxCompact (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    SecondCountableTopology (ArchMaxCompact F m) := by
  have _ := secondCountable_gl_rclike ℝ m
  have _ := secondCountable_gl_rclike ℂ m
  have _ : SecondCountableTopology (unitarySubgroup (GL (Fin m) ℝ)) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (unitarySubgroup (GL (Fin m) ℂ)) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : Countable {w : InfinitePlace F // w.IsReal} := Finite.to_countable
  have _ : Countable {w : InfinitePlace F // w.IsComplex} := Finite.to_countable
  infer_instance

lemma borelSpace_archMaxCompact (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    BorelSpace (ArchMaxCompact F m) := by
  have _ := secondCountable_gl_rclike ℝ m
  have _ := secondCountable_gl_rclike ℂ m
  have _ := borelSpace_gl_rclike ℝ m
  have _ := borelSpace_gl_rclike ℂ m
  have _ : SecondCountableTopology (unitarySubgroup (GL (Fin m) ℝ)) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (unitarySubgroup (GL (Fin m) ℂ)) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (unitarySubgroup (GL (Fin m) ℝ)) := Subtype.borelSpace _
  have _ : BorelSpace (unitarySubgroup (GL (Fin m) ℂ)) := Subtype.borelSpace _
  have _ : Countable {w : InfinitePlace F // w.IsReal} := Finite.to_countable
  have _ : Countable {w : InfinitePlace F // w.IsComplex} := Finite.to_countable
  infer_instance

/-- Canonical monoid embedding of `ArchMaxCompact F m` into `GL (Fin m) (mixedSpace F)`. -/
def embedArchMaxCompact (F : Type*) [Field F] (m : ℕ) :
    ArchMaxCompact F m →* GL (Fin m) (mixedSpace F) :=
  (mixedGLSplitMulEquiv F m).symm.toMonoidHom.comp
    ((MonoidHom.pi fun w ↦ (unitarySubgroup (GL (Fin m) ℝ)).subtype.comp (Pi.evalMonoidHom _ w)
      ).prodMap
     (MonoidHom.pi fun w ↦ (unitarySubgroup (GL (Fin m) ℂ)).subtype.comp (Pi.evalMonoidHom _ w)))

/-- Real-place entry evaluation of `embedArchMaxCompact`. -/
theorem embedArchMaxCompact_fst_val_apply {F : Type*} [Field F] {m : ℕ}
    (kc : ArchMaxCompact F m) (w : {v : InfinitePlace F // v.IsReal}) (i j : Fin m) :
    ((embedArchMaxCompact F m kc).val i j).1 w = (kc.1 w : GL (Fin m) ℝ).val i j := by rfl

/-- Complex-place entry evaluation of `embedArchMaxCompact`. -/
theorem embedArchMaxCompact_snd_val_apply {F : Type*} [Field F] {m : ℕ}
    (kc : ArchMaxCompact F m) (w : {v : InfinitePlace F // v.IsComplex}) (i j : Fin m) :
    ((embedArchMaxCompact F m kc).val i j).2 w = (kc.2 w : GL (Fin m) ℂ).val i j := by rfl

/-- Continuity of `embedArchMaxCompact F m`. -/
theorem continuous_embedArchMaxCompact (F : Type*) [Field F] (m : ℕ) :
    Continuous (embedArchMaxCompact F m) :=
  (mixedGLSplitHomeo F m).symm.continuous.comp
    ((continuous_pi fun w ↦ continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)
      ).prodMk
     (continuous_pi fun w ↦ continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd)))

/-- Normalized probability Haar measure on `ArchMaxCompact F m`. -/
def archMaxCompactHaar (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    Measure (ArchMaxCompact F m) :=
  have _ := compactSpace_archMaxCompact F m
  have _ := secondCountable_archMaxCompact F m
  have _ := borelSpace_archMaxCompact F m
  let μ0 : Measure (ArchMaxCompact F m) := Measure.haar
  (μ0 Set.univ)⁻¹ • μ0

/-- `archMaxCompactHaar F m` is a probability Haar measure on `ArchMaxCompact F m` and is also
right-invariant. -/
theorem isHaarAndProb_archMaxCompactHaar (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    (archMaxCompactHaar F m).IsHaarMeasure ∧
    IsProbabilityMeasure (archMaxCompactHaar F m) ∧
    (archMaxCompactHaar F m).IsMulRightInvariant := by
  have _ := compactSpace_archMaxCompact F m
  have _ := secondCountable_archMaxCompact F m
  have _ := borelSpace_archMaxCompact F m
  dsimp only [archMaxCompactHaar]
  let μ0 : Measure (ArchMaxCompact F m) := Measure.haar
  have hpos : μ0 Set.univ ≠ 0 := (isOpen_univ.measure_pos μ0 ⟨1, trivial⟩).ne'
  have hlt : μ0 Set.univ ≠ ⊤ := measure_ne_top μ0 Set.univ
  have hinv_pos : (μ0 Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hlt
  have hinv_lt : (μ0 Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hpos
  let μK := (μ0 Set.univ)⁻¹ • μ0
  have _ : IsFiniteMeasureOnCompacts μK :=
    ⟨fun K hK ↦ ENNReal.mul_lt_top hinv_lt.lt_top hK.measure_lt_top⟩
  have _ : μK.IsOpenPosMeasure :=
    ⟨fun U hU hne ↦ mul_ne_zero hinv_pos (hU.measure_pos μ0 hne).ne'⟩
  have hhaar : μK.IsHaarMeasure := ⟨⟩
  have hprob : IsProbabilityMeasure μK :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos hlt]⟩
  refine ⟨hhaar, hprob, ⟨fun k ↦ ?_⟩⟩
  let rk : ArchMaxCompact F m ≃ₜ ArchMaxCompact F m := Homeomorph.mulRight k
  have hleft : (μK.map rk).IsMulLeftInvariant := ⟨fun h ↦ by
    rw [Measure.map_map (continuous_const_mul h).measurable rk.continuous.measurable,
      show ((h * ·) ∘ rk) = (rk ∘ (h * ·)) from funext fun x ↦ (mul_assoc h x k).symm,
      ← Measure.map_map rk.continuous.measurable (continuous_const_mul h).measurable,
      map_mul_left_eq_self]⟩
  have hfin : IsFiniteMeasureOnCompacts (μK.map rk) :=
    isFiniteMeasureOnCompacts_map_homeo μK rk
  have heq := Measure.isMulLeftInvariant_eq_smul (μK.map rk) μK
  have hev := congrArg (fun ν : Measure (ArchMaxCompact F m) ↦ ν Set.univ) heq
  have huniv_μK : μK Set.univ = 1 := hprob.measure_univ
  have hev' : μK Set.univ = (Measure.haarScalarFactor (μK.map rk) μK : ℝ≥0∞) * μK Set.univ := by
    simpa [Measure.map_apply rk.continuous.measurable MeasurableSet.univ,
      _root_.smul_apply, smul_eq_mul] using hev
  rw [huniv_μK, mul_one] at hev'
  have hc1 : Measure.haarScalarFactor (μK.map rk) μK = 1 :=
    ENNReal.coe_eq_one.mp hev'.symm
  change μK.map rk = μK
  rw [heq, hc1, one_smul]

/-- Dimension $|\Sigma_\infty| \cdot m$ of the archimedean simple-root positive orthant. -/
@[expose] def archOrthantDim (F : Type*) [Field F] [NumberField F] (m : ℕ) : ℕ :=
  Fintype.card (InfinitePlace F) * m

/-- Canonical equivalence `(InfinitePlace F) × Fin m ≃ Fin (archOrthantDim F m)`. -/
def archOrthantSplitEquiv (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    InfinitePlace F × Fin m ≃ Fin (archOrthantDim F m) :=
  ((Fintype.equivFin (InfinitePlace F)).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv

/-- Simple-root orthant coordinate index attached to `(w, j) ∈ InfinitePlace F × Fin m`. -/
@[expose] def archOrthantIdx (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (w : InfinitePlace F) (j : Fin m) : Fin (archOrthantDim F m) :=
  archOrthantSplitEquiv F m (w, j)

/-- Unfolding formula for `archOrthantIdx`. -/
@[grind =]
theorem archOrthantIdx_def (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (w : InfinitePlace F) (j : Fin m) :
    archOrthantIdx F m w j = archOrthantSplitEquiv F m (w, j) :=
  rfl

/-- Diagonal entry $t_{w, i}(y) = \prod_{j \ge i} y_{w, j}$ in simple-root coordinates. -/
@[expose] def archDiagCoord (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (y : Fin (archOrthantDim F m) → ℝ) (w : InfinitePlace F) (i : Fin m) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), y (archOrthantIdx F m w j)

/-- Definitional product formula for `archDiagCoord`. -/
theorem archDiagCoord_apply (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (y : Fin (archOrthantDim F m) → ℝ) (w : InfinitePlace F) (i : Fin m) :
    archDiagCoord F m y w i =
      ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), y (archOrthantIdx F m w j) := rfl

/-- Logarithmic simple-root diagonal homomorphism `(Fin (archOrthantDim F m) → ℝ) →
GL (Fin m) (mixedSpace F)` sending `u` to $\mathrm{diag}_w(\exp(\sum_{j \ge i} u_{w, j}))$. -/
@[expose] def archDiagLog (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (u : Fin (archOrthantDim F m) → ℝ) : GL (Fin m) (mixedSpace F) :=
  let sumAt (w : InfinitePlace F) (i : Fin m) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), u (archOrthantIdx F m w j)
  (mixedGLSplitMulEquiv F m).symm
    (fun w ↦ diagonalGL fun i ↦ Units.mk0 (Real.exp (sumAt w.1 i)) (Real.exp_ne_zero _),
     fun w ↦ diagonalGL fun i ↦ Units.mk0 ((Real.exp (sumAt w.1 i) : ℝ) : ℂ)
       (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))

/-- Placewise splitting formula for `archDiagLog F m u`. -/
theorem archDiagLog_split (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (u : Fin (archOrthantDim F m) → ℝ) :
    mixedGLSplitMulEquiv F m (archDiagLog F m u) =
      (fun w ↦ diagonalGL fun i ↦ Units.mk0
        (Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j),
          u (archOrthantIdx F m w.1 j))) (Real.exp_ne_zero _),
       fun w ↦ diagonalGL fun i ↦ Units.mk0
        ((Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j),
          u (archOrthantIdx F m w.1 j)) : ℝ) : ℂ)
        (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))) :=
  (mixedGLSplitMulEquiv F m).apply_symm_apply _

/-- `archDiagLog F m 0 = 1`. -/
@[simp, grind =]
theorem archDiagLog_zero (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    archDiagLog F m 0 = 1 := by
  apply (mixedGLSplitMulEquiv F m).injective
  rw [archDiagLog_split, map_one]
  refine Prod.ext (funext fun w ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)
    (funext fun w ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)
  · rw [coe_diagonalGL]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  · rw [coe_diagonalGL]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]

/-- `archDiagLog F m (u₁ + u₂) = archDiagLog F m u₁ * archDiagLog F m u₂`. -/
theorem archDiagLog_add (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (u₁ u₂ : Fin (archOrthantDim F m) → ℝ) :
    archDiagLog F m (u₁ + u₂) = archDiagLog F m u₁ * archDiagLog F m u₂ := by
  apply (mixedGLSplitMulEquiv F m).injective
  rw [map_mul, archDiagLog_split, archDiagLog_split, archDiagLog_split]
  refine Prod.ext (funext fun w ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)
    (funext fun w ↦ Units.ext <| Matrix.ext fun i j ↦ ?_)
  · dsimp only [Prod.mk_mul_mk, Pi.mul_apply, Units.val_mul]
    rw [coe_diagonalGL, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp [Finset.sum_add_distrib, Real.exp_add]
    · simp [hij]
  · dsimp only [Prod.mk_mul_mk, Pi.mul_apply, Units.val_mul]
    rw [coe_diagonalGL, coe_diagonalGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp [Finset.sum_add_distrib, Real.exp_add]
    · simp [hij]

/-- Simple-root positive diagonal element `archDiagPos F m y ∈ GL (Fin m) (mixedSpace F)`, agreeing
with $\mathrm{diag}_w(\prod_{j \ge i} y_{w, j})$ for $y \in \mathrm{posOrthant}$. -/
@[expose] def archDiagPos (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (y : Fin (archOrthantDim F m) → ℝ) : GL (Fin m) (mixedSpace F) :=
  archDiagLog F m (fun idx ↦ Real.log (y idx))

/-- Definitional formula for `archDiagPos` in terms of `archDiagLog`. -/
theorem archDiagPos_def (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (y : Fin (archOrthantDim F m) → ℝ) :
    archDiagPos F m y = archDiagLog F m (fun idx ↦ Real.log (y idx)) := rfl

/-- On `posOrthant (archOrthantDim F m)`, `archDiagPos F m y` has placewise diagonal entries
`archDiagCoord F m y w i`. -/
theorem archDiagPos_split_of_mem_posOrthant {F : Type*} [Field F] [NumberField F] {m : ℕ}
    {y : Fin (archOrthantDim F m) → ℝ} (hy : y ∈ posOrthant (archOrthantDim F m)) :
    (∀ (w : {w : InfinitePlace F // w.IsReal}) (i j : Fin m),
      ((mixedGLSplitMulEquiv F m (archDiagPos F m y)).1 w).val i j =
        if i = j then archDiagCoord F m y w.1 i else 0) ∧
    (∀ (w : {w : InfinitePlace F // w.IsComplex}) (i j : Fin m),
      ((mixedGLSplitMulEquiv F m (archDiagPos F m y)).2 w).val i j =
        if i = j then (archDiagCoord F m y w.1 i : ℂ) else 0) := by
  have hexp_eq : ∀ (w : InfinitePlace F) (i : Fin m),
      Real.exp (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ l),
        Real.log (y (archOrthantIdx F m w l))) = archDiagCoord F m y w i := fun w i ↦ by
    rw [Real.exp_sum, archDiagCoord]
    exact Finset.prod_congr rfl fun l _ ↦ Real.exp_log (hy (archOrthantIdx F m w l))
  dsimp only [archDiagPos]
  rw [archDiagLog_split]
  refine ⟨fun w i j ↦ ?_, fun w i j ↦ ?_⟩
  · dsimp only
    rw [coe_diagonalGL]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      simp only [↓reduceIte, Units.val_mk0]
      exact hexp_eq w.1 i
    · simp [hij]
  · dsimp only
    rw [coe_diagonalGL]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      simp only [↓reduceIte, Units.val_mk0]
      exact congrArg Complex.ofReal (hexp_eq w.1 i)
    · simp [hij]

private def leftIwasawaHomeoRCLike (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    upperUnitriangularGroup (Fin m) 𝕜 × posDiagonalSubgroup (Fin m) ℝ ×
        unitarySubgroup (GL (Fin m) 𝕜) ≃ₜ GL (Fin m) 𝕜 where
  toFun p := (p.1 : GL (Fin m) 𝕜) *
    Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜) (p.2.1 : GL (Fin m) ℝ) * (p.2.2 : GL (Fin m) 𝕜)
  invFun g :=
    let q := (TauCeti.iwasawaHomeomorph 𝕜 m).symm g⁻¹
    (q.2.2⁻¹, q.2.1⁻¹, q.1⁻¹)
  left_inv := by
    rintro ⟨u, a, k⟩
    have hmul : (((u : GL (Fin m) 𝕜) *
        Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜) (a : GL (Fin m) ℝ) *
        (k : GL (Fin m) 𝕜))⁻¹) =
        TauCeti.iwasawaHomeomorph 𝕜 m (k⁻¹, a⁻¹, u⁻¹) := by
      simp only [TauCeti.iwasawaHomeomorph_apply, Subgroup.coe_inv, map_inv]
      group
    dsimp only
    rw [hmul, (TauCeti.iwasawaHomeomorph 𝕜 m).symm_apply_apply]
    simp
  right_inv g := by
    dsimp only
    let q := (TauCeti.iwasawaHomeomorph 𝕜 m).symm g⁻¹
    have hq0 := (TauCeti.iwasawaHomeomorph 𝕜 m).apply_symm_apply g⁻¹
    rw [TauCeti.iwasawaHomeomorph_apply] at hq0
    have hq : (q.1 : GL (Fin m) 𝕜) *
        Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜) (q.2.1 : GL (Fin m) ℝ) *
        (q.2.2 : GL (Fin m) 𝕜) = g⁻¹ := hq0
    have hinv := congrArg Inv.inv hq
    rw [inv_inv] at hinv
    calc ((q.2.2⁻¹ : upperUnitriangularGroup (Fin m) 𝕜) : GL (Fin m) 𝕜) *
          Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜)
            ((q.2.1⁻¹ : posDiagonalSubgroup (Fin m) ℝ) : GL (Fin m) ℝ) *
          ((q.1⁻¹ : unitarySubgroup (GL (Fin m) 𝕜)) : GL (Fin m) 𝕜)
        = ((q.1 : GL (Fin m) 𝕜) *
            Matrix.GeneralLinearGroup.map (algebraMap ℝ 𝕜) (q.2.1 : GL (Fin m) ℝ) *
            (q.2.2 : GL (Fin m) 𝕜))⁻¹ := by
          simp only [Subgroup.coe_inv, map_inv]
          group
      _ = g := hinv
  continuous_toFun := by
    have _ := (RCLike.continuous_ofReal (K := 𝕜)).generalLinearGroup_map (n := Fin m)
    fun_prop
  continuous_invFun := by
    have hc := (TauCeti.iwasawaHomeomorph 𝕜 m).symm.continuous.comp continuous_inv
    exact (continuous_inv.comp (continuous_snd.comp (continuous_snd.comp hc))).prodMk
      ((continuous_inv.comp (continuous_fst.comp (continuous_snd.comp hc))).prodMk
        (continuous_inv.comp (continuous_fst.comp hc)))

private def logToPosDiagPlaceHomeo (m : ℕ) : (Fin m → ℝ) ≃ₜ posDiagonalSubgroup (Fin m) ℝ where
  toFun u := ⟨diagonalGL fun i ↦
      Units.mk0 (Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), u j))
        (Real.exp_ne_zero _),
    TauCeti.mem_posDiagonalSubgroup_iff.mpr ⟨fun i ↦ Real.exp
      (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), u j),
      fun _ ↦ Real.exp_pos _, by rw [coe_diagonalGL]; rfl⟩⟩
  invFun a := fun j ↦
    if hj : j.1 + 1 < m then
      Real.log ((a : GL (Fin m) ℝ).val j j) -
        Real.log ((a : GL (Fin m) ℝ).val ⟨j.1 + 1, hj⟩ ⟨j.1 + 1, hj⟩)
    else Real.log ((a : GL (Fin m) ℝ).val j j)
  left_inv u := funext fun j ↦ by
    have hdiag : ∀ i : Fin m,
        Real.log ((diagonalGL fun k : Fin m ↦
          Units.mk0 (Real.exp (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k ≤ l), u l))
            (Real.exp_ne_zero _)).val i i) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ l), u l := fun i ↦ by
      rw [coe_diagonalGL, Matrix.diagonal_apply_eq]
      exact Real.log_exp _
    dsimp only
    split_ifs with hj
    · rw [hdiag j, hdiag ⟨j.1 + 1, hj⟩]
      have hsplit : Finset.univ.filter (fun l : Fin m ↦ j ≤ l) =
          insert j (Finset.univ.filter (fun l : Fin m ↦ (⟨j.1 + 1, hj⟩ : Fin m) ≤ l)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.ext_iff]
        omega
      have hnot : j ∉ Finset.univ.filter (fun l : Fin m ↦ (⟨j.1 + 1, hj⟩ : Fin m) ≤ l) := by
        simp [Fin.le_def]
      rw [hsplit, Finset.sum_insert hnot, add_sub_cancel_right]
    · rw [hdiag j]
      have hsing : Finset.univ.filter (fun l : Fin m ↦ j ≤ l) = {j} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        have hl := l.isLt
        omega
      rw [hsing, Finset.sum_singleton]
  right_inv a := by
    obtain ⟨d, hd_pos, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp a.2
    have hval : ∀ i : Fin m, (a : GL (Fin m) ℝ).val i i = d i := fun i ↦ by
      rw [had, Matrix.diagonal_apply_eq]
    apply Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ ?_
    rw [coe_diagonalGL, had]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Units.val_mk0, hval]
      have hsum : ∀ k : ℕ, k ≤ m → k = m - i.1 →
          (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ l),
            if hl : l.1 + 1 < m then Real.log (d l) - Real.log (d ⟨l.1 + 1, hl⟩)
            else Real.log (d l)) = Real.log (d i) := by
        intro k
        induction k generalizing i with
        | zero =>
            intro _ hk_eq
            have hi_lt := i.isLt
            omega
        | succ k ih =>
            intro hk_le hk_eq
            by_cases hi1 : i.1 + 1 < m
            · have hsplit : Finset.univ.filter (fun l : Fin m ↦ i ≤ l) =
                  insert i (Finset.univ.filter (fun l : Fin m ↦ (⟨i.1 + 1, hi1⟩ : Fin m) ≤ l)) := by
                ext l
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.le_def, Fin.ext_iff]
                omega
              have hnot :
                  i ∉ Finset.univ.filter (fun l : Fin m ↦ (⟨i.1 + 1, hi1⟩ : Fin m) ≤ l) := by
                simp [Fin.le_def]
              rw [hsplit, Finset.sum_insert hnot]
              simp only [hi1, ↓reduceDIte]
              rw [ih (i := ⟨i.1 + 1, hi1⟩) (Nat.le_of_succ_le hk_le)
                (by change k = m - (i.1 + 1); omega)]
              ring
            · have hsing : Finset.univ.filter (fun l : Fin m ↦ i ≤ l) = {i} := by
                ext l
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.le_def, Fin.ext_iff]
                have hl := l.isLt
                omega
              rw [hsing, Finset.sum_singleton]
              simp [hi1]
      rw [hsum (m - i.1) (Nat.sub_le m i.1) rfl, Real.exp_log (hd_pos i)]
    · simp [Matrix.diagonal_apply_ne _ hij]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i : Fin m, Continuous (fun u : Fin m → ℝ ↦
        Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), u j)) := fun i ↦
      by fun_prop
    exact (SiegelDecay.continuous_diagonalGL m).comp <| continuous_pi fun i ↦
      Units.continuous_iff.mpr ⟨hc i, (hc i).inv₀ fun _ ↦ Real.exp_ne_zero _⟩
  continuous_invFun := continuous_pi fun j ↦ by
    have hpos_diag : ∀ k : Fin m, ∀ a : posDiagonalSubgroup (Fin m) ℝ,
        0 < (a : GL (Fin m) ℝ).val k k := fun k a ↦ by
      obtain ⟨d, hd, had⟩ := TauCeti.mem_posDiagonalSubgroup_iff.mp a.2
      rw [had, Matrix.diagonal_apply_eq]
      exact hd k
    have hc_log : ∀ k : Fin m, Continuous (fun a : posDiagonalSubgroup (Fin m) ℝ ↦
        Real.log ((a : GL (Fin m) ℝ).val k k)) := fun k ↦
      Continuous.log ((Units.continuous_val.comp continuous_subtype_val).matrix_elem k k)
        fun a ↦ (hpos_diag k a).ne'
    split_ifs with hj
    · exact (hc_log j).sub (hc_log ⟨j.1 + 1, hj⟩)
    · exact hc_log j

/-- Coordinatewise exponential homeomorphism `(Fin r → ℝ) ≃ₜ posOrthant r`. -/
@[expose] def orthantLogHomeo (r : ℕ) : (Fin r → ℝ) ≃ₜ posOrthant r where
  toFun u := ⟨fun idx ↦ Real.exp (u idx), fun idx ↦ Real.exp_pos (u idx)⟩
  invFun y := fun idx ↦ Real.log (y.1 idx)
  left_inv u := funext fun idx ↦ Real.log_exp (u idx)
  right_inv y := Subtype.ext <| funext fun idx ↦ Real.exp_log (y.2 idx)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun idx ↦ Real.continuous_exp.comp (continuous_apply idx)) _
  continuous_invFun := continuous_pi fun idx ↦
    Continuous.log ((continuous_apply idx).comp continuous_subtype_val) fun y ↦ (y.2 idx).ne'

/-- Coordinate evaluation of `orthantLogHomeo`. -/
theorem orthantLogHomeo_apply (r : ℕ) (u : Fin r → ℝ) :
    (orthantLogHomeo r u).1 = fun idx ↦ Real.exp (u idx) := rfl

/-- Homeomorphism splitting the mixed-space maximal unipotent subgroup into real/complex places. -/
def uSplitHomeoMixed (F : Type*) [Field F] (m : ℕ) :
    AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ≃ₜ
      (({w : InfinitePlace F // w.IsReal} → upperUnitriangularGroup (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → upperUnitriangularGroup (Fin m) ℂ)) := by
  have hu_eq : ∀ g : GL (Fin m) (mixedSpace F),
      g ∈ AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ↔
        (∀ w, (mixedGLSplitMulEquiv F m g).1 w ∈ upperUnitriangularGroup (Fin m) ℝ) ∧
        (∀ w, (mixedGLSplitMulEquiv F m g).2 w ∈ upperUnitriangularGroup (Fin m) ℂ) := fun g ↦ by
    rw [← SiegelDecay.upperUnitriangularGroup_eq_maxUnipotentSubgroup,
      TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    simp only [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun w ↦ ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩,
        fun w ↦ ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩⟩,
      fun ⟨hr, hc⟩ ↦ ⟨fun i j hji ↦ Prod.ext (funext fun w ↦ (hr w).1 hji)
        (funext fun w ↦ (hc w).1 hji),
        fun i ↦ Prod.ext (funext fun w ↦ (hr w).2 i) (funext fun w ↦ (hc w).2 i)⟩⟩
    · exact congrArg (fun p : mixedSpace F ↦ p.1 w) (h1 hji)
    · exact congrArg (fun p : mixedSpace F ↦ p.1 w) (h2 i)
    · exact congrArg (fun p : mixedSpace F ↦ p.2 w) (h1 hji)
    · exact congrArg (fun p : mixedSpace F ↦ p.2 w) (h2 i)
  exact
    { toFun u := (fun w ↦ ⟨(mixedGLSplitMulEquiv F m u.1).1 w, ((hu_eq u.1).mp u.2).1 w⟩,
                  fun w ↦ ⟨(mixedGLSplitMulEquiv F m u.1).2 w, ((hu_eq u.1).mp u.2).2 w⟩)
      invFun p := ⟨(mixedGLSplitMulEquiv F m).symm (fun w ↦ (p.1 w).1, fun w ↦ (p.2 w).1),
        (hu_eq _).mpr <| by
          rw [MulEquiv.apply_symm_apply]
          exact ⟨fun w ↦ (p.1 w).2, fun w ↦ (p.2 w).2⟩⟩
      left_inv u := Subtype.ext <| (mixedGLSplitMulEquiv F m).symm_apply_apply u.1
      right_inv p := Prod.ext
        (funext fun w ↦ Subtype.ext <|
          congrArg (fun q ↦ q.1 w) ((mixedGLSplitMulEquiv F m).apply_symm_apply _))
        (funext fun w ↦ Subtype.ext <|
          congrArg (fun q ↦ q.2 w) ((mixedGLSplitMulEquiv F m).apply_symm_apply _))
      continuous_toFun :=
        (continuous_pi fun w ↦ Continuous.subtype_mk
          ((continuous_apply w).comp (continuous_fst.comp
            ((mixedGLSplitHomeo F m).continuous.comp continuous_subtype_val))) _).prodMk
        (continuous_pi fun w ↦ Continuous.subtype_mk
          ((continuous_apply w).comp (continuous_snd.comp
            ((mixedGLSplitHomeo F m).continuous.comp continuous_subtype_val))) _)
      continuous_invFun := Continuous.subtype_mk
        ((mixedGLSplitHomeo F m).symm.continuous.comp
          ((continuous_pi fun w ↦ continuous_subtype_val.comp
              ((continuous_apply w).comp continuous_fst)).prodMk
           (continuous_pi fun w ↦ continuous_subtype_val.comp
              ((continuous_apply w).comp continuous_snd)))) _ }

/-- Underlying matrix of `(uSplitHomeoMixed F m).symm p`. -/
theorem uSplitHomeoMixed_symm_val (F : Type*) [Field F] (m : ℕ)
    (p : ({w : InfinitePlace F // w.IsReal} → upperUnitriangularGroup (Fin m) ℝ) ×
      ({w : InfinitePlace F // w.IsComplex} → upperUnitriangularGroup (Fin m) ℂ)) :
    ((uSplitHomeoMixed F m).symm p : GL (Fin m) (mixedSpace F)) =
      (mixedGLSplitMulEquiv F m).symm (fun w ↦ (p.1 w).1, fun w ↦ (p.2 w).1) := by rfl

/-- Real-place coordinate of `uSplitHomeoMixed`. -/
theorem uSplitHomeoMixed_apply_fst_val (F : Type*) [Field F] (m : ℕ)
    (u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
    (w : {w : InfinitePlace F // w.IsReal}) :
    ((uSplitHomeoMixed F m u).1 w : GL (Fin m) ℝ) = (mixedGLSplitMulEquiv F m u.1).1 w := by rfl

/-- Complex-place coordinate of `uSplitHomeoMixed`. -/
theorem uSplitHomeoMixed_apply_snd_val (F : Type*) [Field F] (m : ℕ)
    (u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
    (w : {w : InfinitePlace F // w.IsComplex}) :
    ((uSplitHomeoMixed F m u).2 w : GL (Fin m) ℂ) = (mixedGLSplitMulEquiv F m u.1).2 w := by rfl

/-- Forward map of `mixedGLSplitHomeo` equals `mixedGLSplitMulEquiv`. -/
theorem mixedGLSplitHomeo_apply (F : Type*) [Field F] (m : ℕ) (g : GL (Fin m) (mixedSpace F)) :
    mixedGLSplitHomeo F m g = mixedGLSplitMulEquiv F m g := by rfl

/-- Inverse map of `mixedGLSplitHomeo` equals `(mixedGLSplitMulEquiv F m).symm`. -/
theorem mixedGLSplitHomeo_symm_apply (F : Type*) [Field F] (m : ℕ)
    (p : ({w : InfinitePlace F // w.IsReal} → GL (Fin m) ℝ) ×
      ({w : InfinitePlace F // w.IsComplex} → GL (Fin m) ℂ)) :
    (mixedGLSplitHomeo F m).symm p = (mixedGLSplitMulEquiv F m).symm p := by rfl

/-- Logarithmic Iwasawa homeomorphism `U × ℝ^d × K ≃ₜ GL_m(F_∞)` for the mixed space. -/
def fullLogIwasawaHomeo (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ×
      (Fin (archOrthantDim F m) → ℝ) × ArchMaxCompact F m ≃ₜ
      GL (Fin m) (mixedSpace F) := by
  let placeSplit : InfinitePlace F ≃
      {w : InfinitePlace F // w.IsReal} ⊕ {w : InfinitePlace F // w.IsComplex} :=
    { toFun w :=
        have := Classical.propDecidable w.IsReal
        if hw : w.IsReal then Sum.inl ⟨w, hw⟩
        else Sum.inr ⟨w, NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw⟩
      invFun s := Sum.elim Subtype.val Subtype.val s
      left_inv w := by dsimp only; split_ifs <;> rfl
      right_inv s := by
        rcases s with ⟨w, hw⟩ | ⟨w, hw⟩
        · dsimp only; simp [hw]
        · dsimp only
          have hnr : ¬ w.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw
          simp [hnr] }
  let logSplitEquiv : (Fin (archOrthantDim F m) → ℝ) ≃
      (({w : InfinitePlace F // w.IsReal} → Fin m → ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → Fin m → ℝ)) :=
    { toFun u := (fun w j ↦ u (archOrthantIdx F m w.1 j),
                  fun w j ↦ u (archOrthantIdx F m w.1 j))
      invFun p idx :=
        let q := (archOrthantSplitEquiv F m).symm idx
        match placeSplit q.1 with
        | Sum.inl w => p.1 w q.2
        | Sum.inr w => p.2 w q.2
      left_inv u := funext fun idx ↦ by
        dsimp only
        cases hp : placeSplit ((archOrthantSplitEquiv F m).symm idx).1 with
        | inl w =>
            dsimp only
            have hw : w.1 = ((archOrthantSplitEquiv F m).symm idx).1 :=
              (congrArg placeSplit.invFun hp).symm.trans (placeSplit.left_inv _)
            rw [archOrthantIdx_def, hw, Prod.mk.eta, Equiv.apply_symm_apply]
        | inr w =>
            dsimp only
            have hw : w.1 = ((archOrthantSplitEquiv F m).symm idx).1 :=
              (congrArg placeSplit.invFun hp).symm.trans (placeSplit.left_inv _)
            rw [archOrthantIdx_def, hw, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv p := Prod.ext
        (funext fun w ↦ funext fun j ↦ by
          dsimp only
          rw [archOrthantIdx_def, Equiv.symm_apply_apply]
          have hps : placeSplit w.1 = Sum.inl w := placeSplit.right_inv (Sum.inl w)
          rw [hps])
        (funext fun w ↦ funext fun j ↦ by
          dsimp only
          rw [archOrthantIdx_def, Equiv.symm_apply_apply]
          have hps : placeSplit w.1 = Sum.inr w := placeSplit.right_inv (Sum.inr w)
          rw [hps]) }
  let logSplitRawHomeo : (Fin (archOrthantDim F m) → ℝ) ≃ₜ
      (({w : InfinitePlace F // w.IsReal} → Fin m → ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → Fin m → ℝ)) :=
    { toEquiv := logSplitEquiv
      continuous_toFun :=
        (continuous_pi fun w ↦ continuous_pi fun j ↦ continuous_apply _).prodMk
        (continuous_pi fun w ↦ continuous_pi fun j ↦ continuous_apply _)
      continuous_invFun := continuous_pi fun idx ↦ by
        dsimp only [logSplitEquiv, Equiv.coe_fn_symm_mk]
        cases placeSplit ((archOrthantSplitEquiv F m).symm idx).1 with
        | inl w => exact (continuous_apply _).comp ((continuous_apply w).comp continuous_fst)
        | inr w => exact (continuous_apply _).comp ((continuous_apply w).comp continuous_snd) }
  let logSplitHomeo : (Fin (archOrthantDim F m) → ℝ) ≃ₜ
      (({w : InfinitePlace F // w.IsReal} → posDiagonalSubgroup (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → posDiagonalSubgroup (Fin m) ℝ)) :=
    logSplitRawHomeo.trans
      ((Homeomorph.piCongrRight fun _ ↦ logToPosDiagPlaceHomeo m).prodCongr
        (Homeomorph.piCongrRight fun _ ↦ logToPosDiagPlaceHomeo m))
  let midRearr :
      (({w : InfinitePlace F // w.IsReal} → upperUnitriangularGroup (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → upperUnitriangularGroup (Fin m) ℂ)) ×
      (({w : InfinitePlace F // w.IsReal} → posDiagonalSubgroup (Fin m) ℝ) ×
        ({w : InfinitePlace F // w.IsComplex} → posDiagonalSubgroup (Fin m) ℝ)) ×
      ArchMaxCompact F m ≃ₜ
      (({w : InfinitePlace F // w.IsReal} →
          upperUnitriangularGroup (Fin m) ℝ × posDiagonalSubgroup (Fin m) ℝ ×
            unitarySubgroup (GL (Fin m) ℝ)) ×
       ({w : InfinitePlace F // w.IsComplex} →
          upperUnitriangularGroup (Fin m) ℂ × posDiagonalSubgroup (Fin m) ℝ ×
            unitarySubgroup (GL (Fin m) ℂ))) :=
    { toFun q :=
        (fun w ↦ (q.1.1 w, q.2.1.1 w, q.2.2.1 w),
         fun w ↦ (q.1.2 w, q.2.1.2 w, q.2.2.2 w))
      invFun p :=
        ((fun w ↦ (p.1 w).1, fun w ↦ (p.2 w).1),
         (fun w ↦ (p.1 w).2.1, fun w ↦ (p.2 w).2.1),
         (fun w ↦ (p.1 w).2.2, fun w ↦ (p.2 w).2.2))
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        (continuous_pi fun w ↦
          ((continuous_apply w).comp (continuous_fst.comp continuous_fst)).prodMk
            (((continuous_apply w).comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
              ).prodMk
              ((continuous_apply w).comp
                (continuous_fst.comp (continuous_snd.comp continuous_snd))))).prodMk
        (continuous_pi fun w ↦
          ((continuous_apply w).comp (continuous_snd.comp continuous_fst)).prodMk
            (((continuous_apply w).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
              ).prodMk
              ((continuous_apply w).comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      continuous_invFun :=
        ((continuous_pi fun w ↦ continuous_fst.comp
            ((continuous_apply w).comp continuous_fst)).prodMk
          (continuous_pi fun w ↦ continuous_fst.comp
            ((continuous_apply w).comp continuous_snd))).prodMk
          ((((continuous_pi fun w ↦ (continuous_fst.comp continuous_snd).comp
              ((continuous_apply w).comp continuous_fst)).prodMk
            (continuous_pi fun w ↦ (continuous_fst.comp continuous_snd).comp
              ((continuous_apply w).comp continuous_snd)))).prodMk
          ((continuous_pi fun w ↦ (continuous_snd.comp continuous_snd).comp
              ((continuous_apply w).comp continuous_fst)).prodMk
            (continuous_pi fun w ↦ (continuous_snd.comp continuous_snd).comp
              ((continuous_apply w).comp continuous_snd)))) }
  exact (((uSplitHomeoMixed F m).prodCongr (logSplitHomeo.prodCongr (Homeomorph.refl _))).trans
    midRearr).trans
    (((Homeomorph.piCongrRight fun _ ↦ leftIwasawaHomeoRCLike ℝ m).prodCongr
      (Homeomorph.piCongrRight fun _ ↦ leftIwasawaHomeoRCLike ℂ m)).trans
      (mixedGLSplitHomeo F m).symm)

lemma fullLogIwasawaHomeo_apply (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
    (x : Fin (archOrthantDim F m) → ℝ) (k : ArchMaxCompact F m) :
    fullLogIwasawaHomeo F m (u, x, k) =
      (u : GL (Fin m) (mixedSpace F)) * archDiagLog F m x * embedArchMaxCompact F m k := by
  apply (mixedGLSplitMulEquiv F m).injective
  rw [map_mul, map_mul, archDiagLog_split]
  change (mixedGLSplitMulEquiv F m) ((mixedGLSplitMulEquiv F m).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  dsimp only [embedArchMaxCompact, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply]
  rw [MulEquiv.apply_symm_apply]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · change (mixedGLSplitMulEquiv F m u.1).1 w *
        Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ)
          (diagonalGL fun i ↦ Units.mk0
            (Real.exp (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ l),
              x (archOrthantIdx F m w.1 l))) (Real.exp_ne_zero _)) *
        (k.1 w : GL (Fin m) ℝ) = _
    have hmap_id : ∀ g : GL (Fin m) ℝ,
        Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) g = g := fun _ ↦
      Units.ext <| Matrix.ext fun _ _ ↦ rfl
    rw [hmap_id]
    rfl
  · change (mixedGLSplitMulEquiv F m u.1).2 w *
        Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
          (diagonalGL fun i ↦ Units.mk0
            (Real.exp (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ i ≤ l),
              x (archOrthantIdx F m w.1 l))) (Real.exp_ne_zero _)) *
        (k.2 w : GL (Fin m) ℂ) = _
    have hdiag_c : ∀ d : Fin m → ℝ, ∀ (hpos : ∀ l, d l ≠ 0),
        Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
          (diagonalGL fun l ↦ Units.mk0 (d l) (hpos l)) =
        diagonalGL fun l ↦ Units.mk0 ((d l : ℝ) : ℂ)
          (Complex.ofReal_ne_zero.mpr (hpos l)) := fun d hpos ↦
      Units.ext <| Matrix.ext fun a b ↦ by
        rw [Matrix.GeneralLinearGroup.val_map_apply, coe_diagonalGL, coe_diagonalGL,
          Matrix.map_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab]
    rw [hdiag_c]
    rfl

/-- Archimedean Iwasawa quotient homeomorphism
$\mathrm{posOrthant}(|\Sigma_\infty| m) \times K_m \simeq_t U_m(F_\infty) \backslash
\mathrm{GL}_m(F_\infty)$. -/
def archIwasawaQuotHomeo (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    posOrthant (archOrthantDim F m) × ArchMaxCompact F m ≃ₜ ArchMixedUnipQuotient F m := by
  let H_U := AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m
  let Φ := fullLogIwasawaHomeo F m
  have hrel_iff : ∀ (u₁ u₂ : H_U) (x₁ x₂ : (Fin (archOrthantDim F m) → ℝ) × ArchMaxCompact F m),
      Quotient.mk (QuotientGroup.rightRel H_U) (Φ (u₁, x₁)) =
        Quotient.mk (QuotientGroup.rightRel H_U) (Φ (u₂, x₂)) ↔ x₁ = x₂ := by
    intro u₁ u₂ x₁ x₂
    constructor
    · intro hq
      have hmem : Φ (u₂, x₂) * (Φ (u₁, x₁))⁻¹ ∈ H_U :=
        QuotientGroup.rightRel_apply.mp (Quotient.exact hq)
      let u' : H_U := ⟨Φ (u₂, x₂) * (Φ (u₁, x₁))⁻¹ * (u₁ : GL (Fin m) (mixedSpace F)),
        H_U.mul_mem hmem u₁.2⟩
      have heq : Φ (u₂, x₂) = Φ (u', x₁) := by
        rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply]
        dsimp only [u', Φ]
        rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply]
        group
      exact congrArg Prod.snd (Φ.injective heq).symm
    · rintro rfl
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply]
      have h1 : (u₂ : GL (Fin m) (mixedSpace F)) * archDiagLog F m x₁.1 *
          embedArchMaxCompact F m x₁.2 *
          ((u₁ : GL (Fin m) (mixedSpace F)) * archDiagLog F m x₁.1 *
            embedArchMaxCompact F m x₁.2)⁻¹ =
          (u₂ : GL (Fin m) (mixedSpace F)) * (u₁⁻¹ : H_U) := by
        simp only [Subgroup.coe_inv]
        group
      rw [h1]
      exact H_U.mul_mem u₂.2 (H_U.inv_mem u₁.2)
  let logQuotHomeo : ((Fin (archOrthantDim F m) → ℝ) × ArchMaxCompact F m) ≃ₜ
      ArchMixedUnipQuotient F m :=
    { toFun x := Quotient.mk (QuotientGroup.rightRel H_U) (Φ (1, x))
      invFun z := Quotient.liftOn z (fun g ↦ (Φ.symm g).2) fun a b hab ↦ by
        have ha := Φ.apply_symm_apply a
        have hb := Φ.apply_symm_apply b
        have hmk : Quotient.mk (QuotientGroup.rightRel H_U) (Φ (Φ.symm a)) =
            Quotient.mk (QuotientGroup.rightRel H_U) (Φ (Φ.symm b)) := by
          rw [ha, hb]
          exact Quotient.sound hab
        exact (hrel_iff (Φ.symm a).1 (Φ.symm b).1 (Φ.symm a).2 (Φ.symm b).2).mp hmk
      left_inv x := by
        dsimp only [Quotient.liftOn_mk]
        rw [Φ.symm_apply_apply]
      right_inv z := Quotient.inductionOn z fun g ↦ by
        dsimp only [Quotient.liftOn_mk]
        have hmk := (hrel_iff 1 (Φ.symm g).1 (Φ.symm g).2 (Φ.symm g).2).mpr rfl
        exact hmk.trans (congrArg (Quotient.mk _) (Φ.apply_symm_apply g))
      continuous_toFun := continuous_quotient_mk'.comp (Φ.continuous.comp
        (continuous_const.prodMk continuous_id))
      continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
        (continuous_snd.comp Φ.symm.continuous) }
  exact ((orthantLogHomeo (archOrthantDim F m)).symm.prodCongr (Homeomorph.refl _)).trans
    logQuotHomeo

/-- Explicit formula for `archIwasawaQuotHomeo F m`. -/
@[simp, grind =]
theorem archIwasawaQuotHomeo_apply (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (p : posOrthant (archOrthantDim F m) × ArchMaxCompact F m) :
    archIwasawaQuotHomeo F m p =
      Quotient.mk _ (archDiagPos F m p.1.1 * embedArchMaxCompact F m p.2) := by
  change Quotient.mk _ (fullLogIwasawaHomeo F m (1, fun idx ↦ Real.log (p.1.1 idx), p.2)) = _
  rw [fullLogIwasawaHomeo_apply, Subgroup.coe_one, one_mul]
  rfl

/-- `ArchMixedUnipQuotient F m` is a Borel space under `Quotient.instMeasurableSpace`. -/
theorem borelSpace_archMixedUnipQuotient (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    BorelSpace (ArchMixedUnipQuotient F m) := by
  have _ := borelSpace_mixedGL F m
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s hs
    rw [measurableSet_quotient] at hs
    let sec : ArchMixedUnipQuotient F m → GL (Fin m) (mixedSpace F) := fun z ↦
      let p := (archIwasawaQuotHomeo F m).symm z
      archDiagPos F m p.1.1 * embedArchMaxCompact F m p.2
    have hsec_cont : Continuous sec := by
      have heq : sec = fun z ↦ fullLogIwasawaHomeo F m
          (1, (orthantLogHomeo (archOrthantDim F m)).symm ((archIwasawaQuotHomeo F m).symm z).1,
            ((archIwasawaQuotHomeo F m).symm z).2) := funext fun z ↦ by
        dsimp only [sec]
        rw [fullLogIwasawaHomeo_apply, Subgroup.coe_one, one_mul]
        rfl
      rw [heq]
      exact (fullLogIwasawaHomeo F m).continuous.comp
        (continuous_const.prodMk
          (((orthantLogHomeo _).symm.continuous.comp
              (continuous_fst.comp (archIwasawaQuotHomeo F m).symm.continuous)).prodMk
            (continuous_snd.comp (archIwasawaQuotHomeo F m).symm.continuous)))
    have hmk_sec : ∀ z, Quotient.mk _ (sec z) = z := fun z ↦ by
      dsimp only [sec]
      rw [← archIwasawaQuotHomeo_apply F m ((archIwasawaQuotHomeo F m).symm z),
        Homeomorph.apply_symm_apply]
    have hpre : sec ⁻¹' (Quotient.mk _ ⁻¹' s) = s := by
      ext z
      simp [hmk_sec z]
    rw [← hpre]
    rw [BorelSpace.measurable_eq (α := GL (Fin m) (mixedSpace F))] at hs
    have hsec_meas : ∀ t, MeasurableSet[borel (GL (Fin m) (mixedSpace F))] t →
        MeasurableSet[borel (ArchMixedUnipQuotient F m)] (sec ⁻¹' t) := by
      intro t ht
      induction t, ht using MeasurableSpace.generateFrom_induction with
      | hC U hU => exact MeasurableSpace.measurableSet_generateFrom (hU.preimage hsec_cont)
      | empty => simp
      | compl _ _ ih => exact ih.compl
      | iUnion _ _ ih => rw [Set.preimage_iUnion]; exact MeasurableSet.iUnion ih
    exact hsec_meas _ hs
  · refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    rw [measurableSet_quotient]
    exact (hU.preimage continuous_quotient_mk').measurableSet

end LeftIwasawaHomeomorph

/-! ### 3. Determinant Norm and Bottom-Row Norm in Simple-Root Coordinates -/

section DetAndBottomRowNorms

/-- Positive `s`-exponent weight $w.\mathrm{mult} \cdot (j + 1)$ of simple-root coordinate
`idx = (w, j)`. -/
@[expose] def archDetWeight (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (idx : Fin (archOrthantDim F m)) : ℕ :=
  let p := (archOrthantSplitEquiv F m).symm idx
  p.1.mult * (p.2.1 + 1)

/-- Strict positivity `0 < archDetWeight F m idx`. -/
theorem archDetWeight_pos (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (idx : Fin (archOrthantDim F m)) :
    0 < archDetWeight F m idx := by
  dsimp only [archDetWeight]
  have hm : 0 < ((archOrthantSplitEquiv F m).symm idx).1.mult := by
    unfold InfinitePlace.mult
    split_ifs <;> omega
  exact Nat.mul_pos hm (Nat.succ_pos _)

/-- Borel modular character exponent $w.\mathrm{mult} \cdot (j + 1) \cdot (m - 1 - j)$ of
simple-root coordinate `idx = (w, j)`. -/
@[expose] def archModExp (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (idx : Fin (archOrthantDim F m)) : ℕ :=
  let p := (archOrthantSplitEquiv F m).symm idx
  p.1.mult * (p.2.1 + 1) * (m - 1 - p.2.1)

/-- Unfolding formula for `archModExp`. -/
@[grind =]
theorem archModExp_def (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (idx : Fin (archOrthantDim F m)) :
    archModExp F m idx =
      ((archOrthantSplitEquiv F m).symm idx).1.mult *
        (((archOrthantSplitEquiv F m).symm idx).2.1 + 1) *
        (m - 1 - ((archOrthantSplitEquiv F m).symm idx).2.1) :=
  rfl

/-- `archMixedDetNorm F m g` equals `mixedEmbedding.norm g.val.det`. -/
theorem archMixedDetNorm_eq_norm_det (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (g : GL (Fin m) (mixedSpace F)) :
    archMixedDetNorm F m g = NumberField.mixedEmbedding.norm g.val.det := by
  let z : IdeleGroup (𝓞 F) F := Matrix.GeneralLinearGroup.det (SiegelDecay.embedMixedGL F m g)
  have hfin : IdeleGroup.toFiniteIdele (𝓞 F) F z ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
    have hz2 : (z : AdeleRing (𝓞 F) F).2 = 1 := by
      have hf : (((SiegelDecay.embedMixedGL F m g).val).det).2 =
          ((SiegelDecay.adelicGLProdEquiv F m (SiegelDecay.embedMixedGL F m g)).2).val.det :=
        RingHom.map_det (RingHom.snd _ _) (SiegelDecay.embedMixedGL F m g).val
      simpa [z] using hf
    have hto : IdeleGroup.toFiniteIdele (𝓞 F) F z = 1 :=
      Units.ext (by rw [IdeleGroup.coe_toFiniteIdele, Units.val_one]; exact hz2)
    rw [hto]
    exact Subgroup.one_mem _
  have hinf : InfiniteAdeleRing.ringEquiv_mixedSpace F (z : AdeleRing (𝓞 F) F).1 = g.val.det := by
    have hm : InfiniteAdeleRing.ringEquiv_mixedSpace F
        (((SiegelDecay.embedMixedGL F m g).val).det.1) =
        ((SiegelDecay.adelicGLProdEquiv F m (SiegelDecay.embedMixedGL F m g)).1).val.det :=
      RingHom.map_det ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
        (RingHom.fst _ _)) (SiegelDecay.embedMixedGL F m g).val
    simpa [z] using hm
  have hnorm := TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm (K := F) hfin
  rw [hinf] at hnorm
  exact hnorm.symm

private lemma norm_det_unitary_eq_one {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (k : unitarySubgroup (GL (Fin m) 𝕜)) :
    ‖(k : GL (Fin m) 𝕜).val.det‖ = 1 := by
  have hk := Matrix.mem_unitaryGroup_iff.mp
    (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp k.2)
  rw [Matrix.star_eq_conjTranspose] at hk
  have hdet := congrArg (fun M : Matrix (Fin m) (Fin m) 𝕜 ↦ ‖M.det‖) hk
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_star, norm_one,
    ← sq] at hdet
  nlinarith [norm_nonneg (k : GL (Fin m) 𝕜).val.det]

/-- `archMixedDetNorm` of `embedArchMaxCompact F m k` equals `1`. -/
@[simp, grind =]
theorem archMixedDetNorm_embedArchMaxCompact (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (k : ArchMaxCompact F m) :
    archMixedDetNorm F m (embedArchMaxCompact F m k) = 1 := by
  rw [archMixedDetNorm_eq_norm_det]
  change (∏ w : InfinitePlace F,
    (normAtPlace w (embedArchMaxCompact F m k).val.det) ^ w.mult) = 1
  refine Finset.prod_eq_one fun w _ ↦ ?_
  by_cases hwr : w.IsReal
  · rw [normAtPlace_apply_of_isReal hwr]
    have hdet : ((embedArchMaxCompact F m k).val.det).1 ⟨w, hwr⟩ =
        (k.1 ⟨w, hwr⟩ : GL (Fin m) ℝ).val.det :=
      RingHom.map_det ((Pi.evalRingHom _ ⟨w, hwr⟩).comp (RingHom.fst _ _))
        (embedArchMaxCompact F m k).val
    rw [hdet, norm_det_unitary_eq_one, one_pow]
  · have hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
    rw [normAtPlace_apply_of_isComplex hwc]
    have hdet : ((embedArchMaxCompact F m k).val.det).2 ⟨w, hwc⟩ =
        (k.2 ⟨w, hwc⟩ : GL (Fin m) ℂ).val.det :=
      RingHom.map_det ((Pi.evalRingHom _ ⟨w, hwc⟩).comp (RingHom.snd _ _))
        (embedArchMaxCompact F m k).val
    rw [hdet, norm_det_unitary_eq_one, one_pow]

/-- Explicit simple-root product formula for `archMixedDetNorm` in Iwasawa coordinates:
$|\det(u \cdot d(y) \cdot k)|_\infty = \prod_{w, j} y_{w, j}^{w.\mathrm{mult}(j + 1)}$. -/
theorem archMixedDetNorm_iwasawa {F : Type*} [Field F] [NumberField F] {m : ℕ}
    {u : GL (Fin m) (mixedSpace F)}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
    {y : Fin (archOrthantDim F m) → ℝ} (hy : y ∈ posOrthant (archOrthantDim F m))
    (k : ArchMaxCompact F m) :
    archMixedDetNorm F m (u * archDiagPos F m y * embedArchMaxCompact F m k) =
      ∏ idx : Fin (archOrthantDim F m), (y idx) ^ (archDetWeight F m idx) := by
  rw [archMixedDetNorm_mul, archMixedDetNorm_mul, archMixedDetNorm_unipotent hu,
    archMixedDetNorm_embedArchMaxCompact, one_mul, mul_one, archMixedDetNorm_eq_norm_det]
  obtain ⟨hr, hc⟩ := archDiagPos_split_of_mem_posOrthant hy
  have hcoord_pos : ∀ w i, 0 < archDiagCoord F m y w i := fun w i ↦
    Finset.prod_pos fun j _ ↦ hy (archOrthantIdx F m w j)
  have hplace_norm : ∀ w : InfinitePlace F,
      normAtPlace w (archDiagPos F m y).val.det = ∏ i : Fin m, archDiagCoord F m y w i :=
    fun w ↦ by
      by_cases hwr : w.IsReal
      · rw [normAtPlace_apply_of_isReal hwr]
        have hdet : ((archDiagPos F m y).val.det).1 ⟨w, hwr⟩ =
            (((mixedGLSplitMulEquiv F m (archDiagPos F m y)).1 ⟨w, hwr⟩).val).det :=
          RingHom.map_det ((Pi.evalRingHom _ ⟨w, hwr⟩).comp (RingHom.fst _ _))
            (archDiagPos F m y).val
        have hmat : ((mixedGLSplitMulEquiv F m (archDiagPos F m y)).1 ⟨w, hwr⟩).val =
            Matrix.diagonal (archDiagCoord F m y w) :=
          Matrix.ext fun i j ↦ (hr ⟨w, hwr⟩ i j).trans (by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij])
        rw [hdet, hmat, Matrix.det_diagonal, Real.norm_of_nonneg
          (Finset.prod_nonneg fun i _ ↦ (hcoord_pos w i).le)]
      · have hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
        rw [normAtPlace_apply_of_isComplex hwc]
        have hdet : ((archDiagPos F m y).val.det).2 ⟨w, hwc⟩ =
            (((mixedGLSplitMulEquiv F m (archDiagPos F m y)).2 ⟨w, hwc⟩).val).det :=
          RingHom.map_det ((Pi.evalRingHom _ ⟨w, hwc⟩).comp (RingHom.snd _ _))
            (archDiagPos F m y).val
        have hmat : ((mixedGLSplitMulEquiv F m (archDiagPos F m y)).2 ⟨w, hwc⟩).val =
            Matrix.diagonal (fun i ↦ (archDiagCoord F m y w i : ℂ)) :=
          Matrix.ext fun i j ↦ (hc ⟨w, hwc⟩ i j).trans (by
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij])
        rw [hdet, hmat, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.norm_real,
          Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hcoord_pos w i).le)]
  have hprod_diag : ∀ w : InfinitePlace F,
      (∏ i : Fin m, archDiagCoord F m y w i) =
        ∏ j : Fin m, (y (archOrthantIdx F m w j)) ^ (j.1 + 1) := fun w ↦ by
    dsimp only [archDiagCoord]
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    let e_le : {i : Fin m // i ∈ Finset.univ.filter (fun i : Fin m ↦ i ≤ j)} ≃ Fin (j.1 + 1) :=
      { toFun i := ⟨i.1.1, Nat.lt_succ_of_le (Finset.mem_filter.mp i.2).2⟩
        invFun k := ⟨⟨k.1, Nat.lt_of_lt_of_le k.isLt j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩⟩
        left_inv _ := by ext; rfl
        right_inv _ := by ext; rfl }
    have hc := Fintype.card_congr e_le
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    exact hc
  change (∏ w : InfinitePlace F, (normAtPlace w (archDiagPos F m y).val.det) ^ w.mult) = _
  simp_rw [hplace_norm, hprod_diag, ← Finset.prod_pow, ← pow_mul]
  rw [← (archOrthantSplitEquiv F m).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [archDetWeight, archOrthantIdx]
  rw [Equiv.symm_apply_apply, mul_comm]

/-- Placewise $\ell^2$-norm $\sqrt{\sum_{j=0}^{n-1} |v_{j, w}|^2}$ of $v \in F_\infty^n$ at an
infinite place $w$. -/
@[expose] def placeVecNorm {F : Type*} [Field F] {n : ℕ} (w : InfinitePlace F)
    (v : Fin n → mixedSpace F) : ℝ :=
  Real.sqrt (∑ j : Fin n, (normAtPlace w (v j)) ^ 2)

/-- Definitional Euclidean formula for `placeVecNorm`. -/
theorem placeVecNorm_apply {F : Type*} [Field F] {n : ℕ} (w : InfinitePlace F)
    (v : Fin n → mixedSpace F) :
    placeVecNorm w v = Real.sqrt (∑ j : Fin n, (normAtPlace w (v j)) ^ 2) := rfl

/-- Continuity of `placeVecNorm w`. -/
theorem continuous_placeVecNorm {F : Type*} [Field F] {n : ℕ} (w : InfinitePlace F) :
    Continuous (placeVecNorm (F := F) (n := n) w) := by
  change Continuous
    (fun v : Fin n → mixedSpace F ↦ Real.sqrt (∑ j : Fin n, (normAtPlace w (v j)) ^ 2))
  have _ := continuous_normAtPlace w
  fun_prop

lemma norm_sq_row_unitary_eq_one {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (U : unitarySubgroup (GL (Fin n) 𝕜)) (i : Fin n) :
    (∑ j : Fin n, ‖(U : GL (Fin n) 𝕜).val i j‖ ^ 2) = 1 := by
  have hU := Matrix.mem_unitaryGroup_iff.mp
    (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp U.2)
  rw [Matrix.star_eq_conjTranspose] at hU
  have hdiag := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ RCLike.re (M i i)) hU
  rw [Matrix.mul_apply, Matrix.one_apply_eq, RCLike.one_re, map_sum] at hdiag
  rw [← hdiag]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, mul_comm, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- In Iwasawa coordinates, `placeVecNorm w (archBottomRow hn (u * archDiagPos F n y *
embedArchMaxCompact F n k))` equals the bottom simple-root coordinate $y_{w, n-1}$. -/
theorem placeVecNorm_archBottomRow_iwasawa {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) {u : GL (Fin n) (mixedSpace F)}
    (hu : u ∈ AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) n)
    {y : Fin (archOrthantDim F n) → ℝ} (hy : y ∈ posOrthant (archOrthantDim F n))
    (k : ArchMaxCompact F n) (w : InfinitePlace F) :
    placeVecNorm w (archBottomRow hn
      (u * archDiagPos F n y * embedArchMaxCompact F n k)) =
      y (archOrthantIdx F n w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [mul_assoc, archBottomRow_unipotent_mul hn hu]
  obtain ⟨hr, hc⟩ := archDiagPos_split_of_mem_posOrthant hy
  have hcoord_last : archDiagCoord F n y w last = y (archOrthantIdx F n w last) := by
    dsimp only [archDiagCoord]
    have hsing : Finset.univ.filter (fun j : Fin n ↦ last ≤ j) = {last} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff, last]
      have hj := j.isLt
      omega
    rw [hsing, Finset.prod_singleton]
  have hy_pos : 0 < y (archOrthantIdx F n w last) := hy _
  dsimp only [placeVecNorm]
  by_cases hwr : w.IsReal
  · have hentry : ∀ j : Fin n,
        normAtPlace w (archBottomRow hn (archDiagPos F n y * embedArchMaxCompact F n k) j) =
          y (archOrthantIdx F n w last) *
            ‖(k.1 ⟨w, hwr⟩ : GL (Fin n) ℝ).val last j‖ := fun j ↦ by
      rw [normAtPlace_apply_of_isReal hwr, archBottomRow_apply]
      have hmul : ((archDiagPos F n y * embedArchMaxCompact F n k).val last j).1 ⟨w, hwr⟩ =
          (((mixedGLSplitMulEquiv F n (archDiagPos F n y)).1 ⟨w, hwr⟩).val *
            (k.1 ⟨w, hwr⟩ : GL (Fin n) ℝ).val) last j := by
        change (((mixedGLSplitMulEquiv F n
          (archDiagPos F n y * embedArchMaxCompact F n k)).1 ⟨w, hwr⟩).val) last j = _
        rw [map_mul]
        rfl
      rw [hmul, Matrix.mul_apply, Finset.sum_eq_single last]
      · rw [hr ⟨w, hwr⟩ last last]
        simp only [↓reduceIte, hcoord_last, norm_mul, Real.norm_of_nonneg hy_pos.le]
      · intro l _ hll
        rw [hr ⟨w, hwr⟩ last l]
        simp [hll.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ last))
    simp_rw [hentry, mul_pow, ← Finset.mul_sum, norm_sq_row_unitary_eq_one (k.1 ⟨w, hwr⟩) last,
      mul_one]
    exact Real.sqrt_sq hy_pos.le
  · have hwc := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hwr
    have hentry : ∀ j : Fin n,
        normAtPlace w (archBottomRow hn (archDiagPos F n y * embedArchMaxCompact F n k) j) =
          y (archOrthantIdx F n w last) *
            ‖(k.2 ⟨w, hwc⟩ : GL (Fin n) ℂ).val last j‖ := fun j ↦ by
      rw [normAtPlace_apply_of_isComplex hwc, archBottomRow_apply]
      have hmul : ((archDiagPos F n y * embedArchMaxCompact F n k).val last j).2 ⟨w, hwc⟩ =
          (((mixedGLSplitMulEquiv F n (archDiagPos F n y)).2 ⟨w, hwc⟩).val *
            (k.2 ⟨w, hwc⟩ : GL (Fin n) ℂ).val) last j := by
        change (((mixedGLSplitMulEquiv F n
          (archDiagPos F n y * embedArchMaxCompact F n k)).2 ⟨w, hwc⟩).val) last j = _
        rw [map_mul]
        rfl
      rw [hmul, Matrix.mul_apply, Finset.sum_eq_single last]
      · rw [hc ⟨w, hwc⟩ last last]
        simp only [↓reduceIte, hcoord_last, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hy_pos.le]
      · intro l _ hll
        rw [hc ⟨w, hwc⟩ last l]
        simp [hll.symm]
      · exact fun h ↦ False.elim (h (Finset.mem_univ last))
    simp_rw [hentry, mul_pow, ← Finset.mul_sum, norm_sq_row_unitary_eq_one (k.2 ⟨w, hwc⟩) last,
      mul_one]
    exact Real.sqrt_sq hy_pos.le

end DetAndBottomRowNorms

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
