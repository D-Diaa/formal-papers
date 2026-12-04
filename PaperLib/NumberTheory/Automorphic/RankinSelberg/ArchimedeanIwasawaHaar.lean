/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanUnipotentHaar

import PaperLib.NumberTheory.Automorphic.RankinSelberg.ArchimedeanIwasawaSplit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Archimedean Unipotent Coset Haar Uniqueness and Orthant Disintegration

Constructs the standard right-invariant coset Haar measure `archIwasawaCosetMeasure F m` on
$U_m(F_\infty) \backslash \mathrm{GL}_m(F_\infty)$, proves uniqueness up to positive scalar of
$\sigma$-finite open-positive right-$\mathrm{GL}_m(F_\infty)$-invariant Borel coset measures, and
establishes the weighted simple-root orthant disintegration theorem
`exists_archCosetMeasure_orthant_integral_eq`.

## Main declarations

- `archIwasawaCosetMeasure`, `archIwasawaCosetMeasure_def`,
  `isRightInvariant_archIwasawaCosetMeasure`, `eq_smul_archIwasawaCosetMeasure`,
  `exists_archCosetMeasure_orthant_integral_eq`.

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
open scoped BigOperators ComplexConjugate ENNReal MatrixGroups NNReal _root_.NumberField Pointwise

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

private noncomputable local instance instFintypeIsRealAIH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

private noncomputable local instance instFintypeIsComplexAIH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

noncomputable local instance instSecondCountableComplexAIH : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

section CosetHaarUniqueness

lemma sigmaFinite_ofReal_smul {X : Type*} [MeasurableSpace X]
    (r : ℝ) (ν : Measure X) [SigmaFinite ν] :
    SigmaFinite (ENNReal.ofReal r • ν) := by
  refine ⟨⟨⟨spanningSets ν, fun _ ↦ trivial, fun n ↦ ?_, iUnion_spanningSets ν⟩⟩⟩
  rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top ν n)

lemma locallyCompactSpace_mixedUnipotent (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    LocallyCompactSpace (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) := by
  have _ : ProperSpace ℂ := @FiniteDimensional.proper_rclike ℂ ℂ _ _ _ inferInstance
  have _ : LocallyCompactSpace (upperUnitriangularGroup (Fin m) ℝ) :=
    (upperCoordHomeo ℝ m).isOpenEmbedding.locallyCompactSpace
  have _ : LocallyCompactSpace (upperUnitriangularGroup (Fin m) ℂ) :=
    (upperCoordHomeo ℂ m).isOpenEmbedding.locallyCompactSpace
  exact (uSplitHomeoMixed F m).isOpenEmbedding.locallyCompactSpace

/-- Standard Iwasawa unipotent coset Haar measure on `ArchMixedUnipQuotient F m`. -/
@[expose] def archIwasawaCosetMeasure (F : Type*) [Field F] [NumberField F] (m : ℕ)
    [MeasurableSpace (ArchMixedUnipQuotient F m)] :
    Measure (ArchMixedUnipQuotient F m) :=
  ((archOrthantModMeasure F m).prod (archMaxCompactHaar F m)).map (archIwasawaQuotHomeo F m)

/-- Unfolding formula for `archIwasawaCosetMeasure`. -/
@[grind =]
theorem archIwasawaCosetMeasure_def (F : Type*) [Field F] [NumberField F] (m : ℕ)
    [MeasurableSpace (ArchMixedUnipQuotient F m)] :
    archIwasawaCosetMeasure F m =
      ((archOrthantModMeasure F m).prod (archMaxCompactHaar F m)).map
        (archIwasawaQuotHomeo F m) :=
  rfl

private lemma isHaarMeasure_inv_of_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [ν.IsMulRightInvariant] :
    ν.inv.IsHaarMeasure := by
  have _ : ν.inv.IsMulLeftInvariant := inferInstance
  have _ : IsFiniteMeasureOnCompacts ν.inv := inferInstance
  have _ : ν.inv.IsOpenPosMeasure := inferInstance
  exact ⟨⟩

private lemma exists_nnreal_smul_of_left_haar {H : Type*} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (lam ρ : Measure H)
    [lam.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts lam] [ρ.IsHaarMeasure] :
    ∃ c₀ : ℝ≥0, lam = c₀ • ρ :=
  ⟨Measure.haarScalarFactor lam ρ, Measure.isMulLeftInvariant_eq_smul lam ρ⟩

private lemma pi_map_const {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] (g : ι → α → α) (hg : ∀ i, Measurable (g i))
    (hsf : ∀ i, SigmaFinite (ν.map (g i))) :
    (Measure.pi fun _ : ι ↦ ν).map (fun a i ↦ g i (a i)) =
      Measure.pi fun i : ι ↦ ν.map (g i) := by
  have _ := hsf
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_G : Measurable (fun (a : ι → α) i ↦ g i (a i)) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas_G (MeasurableSet.univ_pi hs),
    show (fun (a : ι → α) i ↦ g i (a i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ g i ⁻¹' s i) from by ext a; simp,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply (hg i) (hs i)).symm

private lemma pi_ofReal_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α] (ν : Measure α)
    [SigmaFinite ν] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (Measure.pi fun i : ι ↦ ENNReal.ofReal (c i) • ν) =
      ENNReal.ofReal (∏ i : ι, c i) • Measure.pi (fun _ : ι ↦ ν) := by
  have _ : ∀ i : ι, SigmaFinite (ENNReal.ofReal (c i) • ν) :=
    fun i ↦ sigmaFinite_ofReal_smul (c i) ν
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [_root_.smul_apply, Measure.pi_pi, smul_eq_mul,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hc i, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [_root_.smul_apply, smul_eq_mul]

lemma prod_ofReal_smul_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] (c : ℝ) :
    μ.prod (ENNReal.ofReal c • ν) = ENNReal.ofReal c • (μ.prod ν) := by
  have _ : SigmaFinite (ENNReal.ofReal c • ν) := sigmaFinite_ofReal_smul c ν
  ext s hs
  rw [Measure.prod_apply_symm hs, _root_.smul_apply, Measure.prod_apply_symm hs,
    lintegral_smul_measure, smul_eq_mul]

private lemma isFiniteMeasureOnCompacts_prod_aux {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (μ.prod ν) := ⟨fun K hK ↦ by
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun p hp ↦
    ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
    (hK.image continuous_snd).measure_lt_top⟩

private lemma isOpenPosMeasure_withDensity_exp (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    ((volume : Measure (Fin (archOrthantDim F m) → ℝ)).withDensity fun u ↦
      ENNReal.ofReal (Real.exp (- ∑ idx : Fin (archOrthantDim F m),
        (archModExp F m idx : ℝ) * u idx))).IsOpenPosMeasure := by
  let μd : Measure (Fin (archOrthantDim F m) → ℝ) :=
    (volume : Measure (Fin (archOrthantDim F m) → ℝ)).withDensity fun u ↦
      ENNReal.ofReal (Real.exp (- ∑ idx, (archModExp F m idx : ℝ) * u idx))
  refine ⟨fun U hU ⟨u₀, hu₀⟩ ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  have hcont_d : Continuous (fun u : Fin (archOrthantDim F m) → ℝ ↦
      Real.exp (- ∑ idx, (archModExp F m idx : ℝ) * u idx)) := by fun_prop
  obtain ⟨u_min, _, hmin⟩ := (isCompact_closedBall u₀ (δ / 2)).exists_isMinOn
    ⟨u₀, Metric.mem_closedBall_self (half_pos hδ_pos).le⟩ hcont_d.continuousOn
  let m₀ := Real.exp (- ∑ idx, (archModExp F m idx : ℝ) * u_min idx)
  have hball_pos : 0 < volume (Metric.ball u₀ (δ / 2)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (half_pos hδ_pos))
  have hge : ENNReal.ofReal m₀ * volume (Metric.ball u₀ (δ / 2)) ≤ μd U := by
    calc ENNReal.ofReal m₀ * volume (Metric.ball u₀ (δ / 2))
        = ∫⁻ _ in Metric.ball u₀ (δ / 2), ENNReal.ofReal m₀ ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ u in Metric.ball u₀ (δ / 2),
            ENNReal.ofReal (Real.exp (- ∑ idx, (archModExp F m idx : ℝ) * u idx)) ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu ↦
            ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hu))
      _ = μd (Metric.ball u₀ (δ / 2)) :=
          (withDensity_apply _ Metric.isOpen_ball.measurableSet).symm
      _ ≤ μd U := measure_mono ((Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (half_lt_self hδ_pos))).trans hball)
  exact (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    hball_pos.ne') hge).ne'

private lemma exists_haar_mixedUnipotent_scale (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    ∃ (μU : Measure (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m))
      (conjMixed : (Fin (archOrthantDim F m) → ℝ) →
        AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m →
        AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m),
      μU.IsHaarMeasure ∧ μU.IsMulRightInvariant ∧
      (∀ x₀ u, (conjMixed x₀ u : GL (Fin m) (mixedSpace F)) =
        archDiagLog F m x₀ * (u : GL (Fin m) (mixedSpace F)) * (archDiagLog F m x₀)⁻¹) ∧
      (∀ x₀, Continuous (conjMixed x₀)) ∧
      (∀ x₀ : Fin (archOrthantDim F m) → ℝ,
        μU.map (conjMixed x₀) =
          ENNReal.ofReal (Real.exp (- ∑ idx, (archModExp F m idx : ℝ) * x₀ idx)) • μU) := by
  have _ := locallyCompactSpace_mixedGL F m
  have _ := secondCountableTopology_mixedGL F m
  have _ := borelSpace_mixedGL F m
  have _ := secondCountable_gl_rclike ℝ m
  have _ := secondCountable_gl_rclike ℂ m
  have _ := borelSpace_gl_rclike ℝ m
  have _ := borelSpace_gl_rclike ℂ m
  have _ := locallyCompactSpace_gl_rclike ℝ m
  have _ := locallyCompactSpace_gl_rclike ℂ m
  have _ : Countable {w : InfinitePlace F // w.IsReal} := Finite.to_countable
  have _ : Countable {w : InfinitePlace F // w.IsComplex} := Finite.to_countable
  have _ : ProperSpace ℂ := @FiniteDimensional.proper_rclike ℂ ℂ _ _ _ inferInstance
  have _ : LocallyCompactSpace (upperUnitriangularGroup (Fin m) ℝ) :=
    (upperCoordHomeo ℝ m).isOpenEmbedding.locallyCompactSpace
  have _ : LocallyCompactSpace (upperUnitriangularGroup (Fin m) ℂ) :=
    (upperCoordHomeo ℂ m).isOpenEmbedding.locallyCompactSpace
  have _ : SecondCountableTopology (upperUnitriangularGroup (Fin m) ℝ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopology (upperUnitriangularGroup (Fin m) ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (upperUnitriangularGroup (Fin m) ℝ) := Subtype.borelSpace _
  have _ : BorelSpace (upperUnitriangularGroup (Fin m) ℂ) := Subtype.borelSpace _
  have _ : SecondCountableTopology (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Subtype.borelSpace _
  obtain ⟨μUR, hhaarR, hrightR, hscaleR⟩ := haar_upper_unimodular_and_scale ℝ m
  obtain ⟨μUC, hhaarC, hrightC, hscaleC⟩ := haar_upper_unimodular_and_scale ℂ m
  have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦ μUR).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦ μUC).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  let μU_prod := (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦ μUR).prod
    (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦ μUC)
  have _ : μU_prod.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  let uSH := uSplitHomeoMixed F m
  let μU : Measure (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) := μU_prod.map uSH.symm
  have huSH_mul : ∀ a b, uSH.symm (a * b) = uSH.symm a * uSH.symm b := fun a b ↦
    Subtype.ext <| by
      rw [Subgroup.coe_mul, uSplitHomeoMixed_symm_val, uSplitHomeoMixed_symm_val,
        uSplitHomeoMixed_symm_val, ← map_mul]
      rfl
  have hright_prod : μU_prod.IsMulRightInvariant := by
    have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦ μUR).IsMulRightInvariant :=
      ⟨fun g ↦ by
        have _ : ∀ i : {w : InfinitePlace F // w.IsReal},
            SigmaFinite (μUR.map (fun x ↦ x * g i)) := fun i ↦ by
          rw [map_mul_right_eq_self]
          infer_instance
        have h1 : (fun x : {w : InfinitePlace F // w.IsReal} → _ ↦ x * g) =
            fun x w ↦ x w * g w := rfl
        rw [h1, Measure.pi_map_pi fun _ ↦ (continuous_mul_const _).aemeasurable]
        simp_rw [map_mul_right_eq_self]⟩
    have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦ μUC).IsMulRightInvariant :=
      ⟨fun g ↦ by
        have _ : ∀ i : {w : InfinitePlace F // w.IsComplex},
            SigmaFinite (μUC.map (fun x ↦ x * g i)) := fun i ↦ by
          rw [map_mul_right_eq_self]
          infer_instance
        have h1 : (fun x : {w : InfinitePlace F // w.IsComplex} → _ ↦ x * g) =
            fun x w ↦ x w * g w := rfl
        rw [h1, Measure.pi_map_pi fun _ ↦ (continuous_mul_const _).aemeasurable]
        simp_rw [map_mul_right_eq_self]⟩
    exact Measure.prod.instIsMulRightInvariant
  have hleft_μU : μU.IsMulLeftInvariant := ⟨fun u₀ ↦ by
    dsimp only [μU]
    rw [Measure.map_map (continuous_const_mul u₀).measurable uSH.symm.continuous.measurable,
      show ((u₀ * ·) ∘ uSH.symm) = (uSH.symm ∘ (uSH u₀ * ·)) from funext fun p ↦ by
        rw [Function.comp_apply, Function.comp_apply, huSH_mul, uSH.symm_apply_apply],
      ← Measure.map_map uSH.symm.continuous.measurable (continuous_const_mul _).measurable,
      map_mul_left_eq_self]⟩
  have hright_μU : μU.IsMulRightInvariant := ⟨fun u₀ ↦ by
    dsimp only [μU]
    rw [Measure.map_map (continuous_mul_const u₀).measurable uSH.symm.continuous.measurable,
      show ((· * u₀) ∘ uSH.symm) = (uSH.symm ∘ (· * uSH u₀)) from funext fun p ↦ by
        rw [Function.comp_apply, Function.comp_apply, huSH_mul, uSH.symm_apply_apply],
      ← Measure.map_map uSH.symm.continuous.measurable (continuous_mul_const _).measurable,
      map_mul_right_eq_self]⟩
  have hfin_μU : IsFiniteMeasureOnCompacts μU :=
    isFiniteMeasureOnCompacts_map_homeo μU_prod uSH.symm
  have hpos_μU : μU.IsOpenPosMeasure := isOpenPosMeasure_map_homeo μU_prod uSH.symm
  have hhaar_μU : μU.IsHaarMeasure := ⟨⟩
  let r := archOrthantDim F m
  let conjMixed (x₀ : Fin r → ℝ)
      (u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :
      AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m :=
    let dAt (w : InfinitePlace F) (i : Fin m) : ℝ :=
      Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), x₀ (archOrthantIdx F m w j))
    uSH.symm (fun w ↦ conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _) ((uSH u).1 w),
              fun w ↦ conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _) ((uSH u).2 w))
  have hconjMixed_val : ∀ x₀ u,
      (conjMixed x₀ u : GL (Fin m) (mixedSpace F)) =
        archDiagLog F m x₀ * (u : GL (Fin m) (mixedSpace F)) * (archDiagLog F m x₀)⁻¹ :=
    fun x₀ u ↦ by
      apply (mixedGLSplitMulEquiv F m).injective
      rw [map_mul, map_mul, map_inv]
      dsimp only [conjMixed, uSH]
      rw [uSplitHomeoMixed_symm_val, MulEquiv.apply_symm_apply, archDiagLog_split]
      refine Prod.ext (funext fun w ↦ Units.ext <| Matrix.ext fun _ _ ↦ ?_)
        (funext fun w ↦ Units.ext <| Matrix.ext fun _ _ ↦ ?_)
      · dsimp only
        rw [conjUpperByDiag_coe, uSplitHomeoMixed_apply_fst_val]
        have hmap_id : ∀ g : GL (Fin m) ℝ,
            Matrix.GeneralLinearGroup.map (algebraMap ℝ ℝ) g = g := fun _ ↦
          Units.ext <| Matrix.ext fun _ _ ↦ rfl
        rw [hmap_id]
        rfl
      · dsimp only
        rw [conjUpperByDiag_coe, uSplitHomeoMixed_apply_snd_val]
        have hdiag_c : ∀ d : Fin m → ℝ, ∀ (hpos : ∀ l, d l ≠ 0),
            Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
              (AutomorphicForm.diagonalGL fun l ↦ Units.mk0 (d l) (hpos l)) =
            AutomorphicForm.diagonalGL fun l ↦ Units.mk0 ((d l : ℝ) : ℂ)
              (Complex.ofReal_ne_zero.mpr (hpos l)) := fun d hpos ↦
          Units.ext <| Matrix.ext fun a b ↦ by
            rw [Matrix.GeneralLinearGroup.val_map_apply, coe_diagonalGL, coe_diagonalGL,
              Matrix.map_apply]
            by_cases hab : a = b
            · subst hab; simp
            · simp [hab]
        rw [hdiag_c]
        rfl
  have hconjMixed_cont : ∀ x₀, Continuous (conjMixed x₀) := fun x₀ ↦ by
    have heq : (fun u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ↦
          (conjMixed x₀ u : GL (Fin m) (mixedSpace F))) =
        fun u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ↦
          archDiagLog F m x₀ * (u : GL (Fin m) (mixedSpace F)) * (archDiagLog F m x₀)⁻¹ :=
      funext (hconjMixed_val x₀)
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ↦
        archDiagLog F m x₀ * (u : GL (Fin m) (mixedSpace F)) * (archDiagLog F m x₀)⁻¹) :=
      (continuous_const.mul continuous_subtype_val).mul continuous_const
    exact heq.symm ▸ h1
  have hconj_scale_μU : ∀ x₀ : Fin r → ℝ,
      μU.map (conjMixed x₀) =
        ENNReal.ofReal (Real.exp (- ∑ idx : Fin r, (archModExp F m idx : ℝ) * x₀ idx)) • μU :=
    fun x₀ ↦ by
      let dAt (w : InfinitePlace F) (i : Fin m) : ℝ :=
        Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i ≤ j), x₀ (archOrthantIdx F m w j))
      have hd_div : ∀ (w : InfinitePlace F) (p : {p : Fin m × Fin m // p.1 < p.2}),
          dAt w p.1.1 / dAt w p.1.2 =
            Real.exp (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
              x₀ (archOrthantIdx F m w j)) := fun w p ↦ by
        dsimp only [dAt]
        rw [← Real.exp_sub]
        congr 1
        have hsub_set : Finset.univ.filter (fun j : Fin m ↦ p.1.2 ≤ j) ⊆
            Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j) := fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans p.2.le (Finset.mem_filter.mp hj).2⟩
        have hsdiff : Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j) \
            Finset.univ.filter (fun j : Fin m ↦ p.1.2 ≤ j) =
            Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        rw [← Finset.sum_sdiff_eq_sub hsub_set, hsdiff]
      dsimp only [μU]
      rw [Measure.map_map (hconjMixed_cont x₀).measurable uSH.symm.continuous.measurable]
      let fR : ({w : InfinitePlace F // w.IsReal} → upperUnitriangularGroup (Fin m) ℝ) →
          ({w : InfinitePlace F // w.IsReal} → upperUnitriangularGroup (Fin m) ℝ) :=
        fun a w ↦ conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _) (a w)
      let fC : ({w : InfinitePlace F // w.IsComplex} → upperUnitriangularGroup (Fin m) ℂ) →
          ({w : InfinitePlace F // w.IsComplex} → upperUnitriangularGroup (Fin m) ℂ) :=
        fun a w ↦ conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _) (a w)
      have hcomp_p : (conjMixed x₀ ∘ uSH.symm) = uSH.symm ∘ Prod.map fR fC := funext fun p ↦ by
        dsimp only [Function.comp_apply, conjMixed]
        rw [uSH.apply_symm_apply]
        rfl
      have hfR_meas : ∀ w, Measurable (conjUpperByDiag (𝕜 := ℝ) (dAt w)
          (fun _ ↦ Real.exp_pos _)) := fun _ ↦
        (Continuous.subtype_mk
          ((continuous_const.mul continuous_subtype_val).mul continuous_const) _).measurable
      have hfC_meas : ∀ w, Measurable (conjUpperByDiag (𝕜 := ℂ) (dAt w)
          (fun _ ↦ Real.exp_pos _)) := fun _ ↦
        (Continuous.subtype_mk
          ((continuous_const.mul continuous_subtype_val).mul continuous_const) _).measurable
      have hsf_R : ∀ w : {w : InfinitePlace F // w.IsReal},
          SigmaFinite (μUR.map (conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _))) := fun w ↦ by
        rw [hscaleR]
        exact sigmaFinite_ofReal_smul _ μUR
      have hsf_C : ∀ w : {w : InfinitePlace F // w.IsComplex},
          SigmaFinite (μUC.map (conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _))) := fun w ↦ by
        rw [hscaleC]
        exact sigmaFinite_ofReal_smul _ μUC
      have hmap_fR : (Measure.pi fun _ ↦ μUR).map fR =
          ENNReal.ofReal (Real.exp (- ∑ w : {w : InfinitePlace F // w.IsReal},
            ∑ p : {p : Fin m × Fin m // p.1 < p.2},
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
                x₀ (archOrthantIdx F m w.1 j))) • (Measure.pi fun _ ↦ μUR) := by
        dsimp only [fR]
        rw [pi_map_const (ι := {w : InfinitePlace F // w.IsReal}) μUR
          (fun w ↦ conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _))
          (fun w ↦ hfR_meas w.1) hsf_R]
        simp_rw [hscaleR, Module.finrank_self, pow_one, hd_div, ← Real.exp_sum, ← Real.exp_neg]
        rw [pi_ofReal_smul_const (ι := {w : InfinitePlace F // w.IsReal}) μUR _
          fun _ ↦ (Real.exp_pos _).le, ← Real.exp_sum, ← Finset.sum_neg_distrib]
      have hfin_C : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      have hmap_fC : (Measure.pi fun _ ↦ μUC).map fC =
          ENNReal.ofReal (Real.exp (- ∑ w : {w : InfinitePlace F // w.IsComplex},
            2 * ∑ p : {p : Fin m × Fin m // p.1 < p.2},
              ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ p.1.1 ≤ j ∧ j < p.1.2),
                x₀ (archOrthantIdx F m w.1 j))) • (Measure.pi fun _ ↦ μUC) := by
        dsimp only [fC]
        rw [pi_map_const (ι := {w : InfinitePlace F // w.IsComplex}) μUC
          (fun w ↦ conjUpperByDiag (dAt w.1) (fun _ ↦ Real.exp_pos _))
          (fun w ↦ hfC_meas w.1) hsf_C]
        simp_rw [hscaleC, hfin_C, hd_div, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_sum,
          ← Finset.mul_sum, ← Real.exp_neg]
        rw [pi_ofReal_smul_const (ι := {w : InfinitePlace F // w.IsComplex}) μUC _
          fun _ ↦ (Real.exp_pos _).le, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hfR_tot : Measurable fR :=
        measurable_pi_iff.mpr fun w ↦ (hfR_meas w.1).comp (measurable_pi_apply w)
      have hfC_tot : Measurable fC :=
        measurable_pi_iff.mpr fun w ↦ (hfC_meas w.1).comp (measurable_pi_apply w)
      have _ : SigmaFinite ((Measure.pi fun _ ↦ μUR).map fR) := by
        rw [hmap_fR]
        exact sigmaFinite_ofReal_smul _ _
      have _ : SigmaFinite ((Measure.pi fun _ ↦ μUC).map fC) := by
        rw [hmap_fC]
        exact sigmaFinite_ofReal_smul _ _
      rw [hcomp_p, ← Measure.map_map uSH.symm.continuous.measurable (hfR_tot.prodMap hfC_tot)]
      dsimp only [μU_prod]
      rw [← Measure.map_prod_map _ _ hfR_tot hfC_tot,
        hmap_fR, hmap_fC, Measure.prod_smul_left,
        prod_ofReal_smul_right (Measure.pi fun _ ↦ μUR) (Measure.pi fun _ ↦ μUC), smul_smul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← neg_add,
        modExp_double_sum_eq,
        Measure.map_smul _ uSH.symm.continuous.measurable.aemeasurable]
  exact ⟨μU, conjMixed, hhaar_μU, hright_μU, hconjMixed_val, hconjMixed_cont, hconj_scale_μU⟩

private lemma exists_haar_mixedGL (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    ∃ μG : Measure (GL (Fin m) (mixedSpace F)),
      μG.IsHaarMeasure ∧ μG.IsMulRightInvariant := by
  have _ := locallyCompactSpace_mixedGL F m
  have _ := secondCountableTopology_mixedGL F m
  have _ := borelSpace_mixedGL F m
  have _ := secondCountable_gl_rclike ℝ m
  have _ := secondCountable_gl_rclike ℂ m
  have _ := borelSpace_gl_rclike ℝ m
  have _ := borelSpace_gl_rclike ℂ m
  have _ := locallyCompactSpace_gl_rclike ℝ m
  have _ := locallyCompactSpace_gl_rclike ℂ m
  have _ : Countable {w : InfinitePlace F // w.IsReal} := Finite.to_countable
  have _ : Countable {w : InfinitePlace F // w.IsComplex} := Finite.to_countable
  let μG_split := (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦
      (Measure.haar : Measure (GL (Fin m) ℝ))).prod
    (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦
      (Measure.haar : Measure (GL (Fin m) ℂ)))
  let μG : Measure (GL (Fin m) (mixedSpace F)) := μG_split.map (mixedGLSplitHomeo F m).symm
  have _ : (Measure.haar : Measure (GL (Fin m) ℝ)).IsMulRightInvariant :=
    isMulRightInvariant_haar_gl_rclike ℝ m Measure.haar
  have _ : (Measure.haar : Measure (GL (Fin m) ℂ)).IsMulRightInvariant :=
    isMulRightInvariant_haar_gl_rclike ℂ m Measure.haar
  have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦
      (Measure.haar : Measure (GL (Fin m) ℝ))).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦
      (Measure.haar : Measure (GL (Fin m) ℂ))).IsHaarMeasure := Measure.pi.isHaarMeasure _
  have _ : μG_split.IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have hright_Gsplit : μG_split.IsMulRightInvariant := by
    have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} ↦
        (Measure.haar : Measure (GL (Fin m) ℝ))).IsMulRightInvariant :=
      ⟨fun g ↦ by
        have _ : ∀ i : {w : InfinitePlace F // w.IsReal},
            SigmaFinite ((Measure.haar : Measure (GL (Fin m) ℝ)).map (fun x ↦ x * g i)) :=
          fun i ↦ by rw [map_mul_right_eq_self]; infer_instance
        have h1 : (fun x : {w : InfinitePlace F // w.IsReal} → _ ↦ x * g) =
            fun x w ↦ x w * g w := rfl
        rw [h1, Measure.pi_map_pi fun _ ↦ (continuous_mul_const _).aemeasurable]
        simp_rw [map_mul_right_eq_self]⟩
    have _ : (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} ↦
        (Measure.haar : Measure (GL (Fin m) ℂ))).IsMulRightInvariant :=
      ⟨fun g ↦ by
        have _ : ∀ i : {w : InfinitePlace F // w.IsComplex},
            SigmaFinite ((Measure.haar : Measure (GL (Fin m) ℂ)).map (fun x ↦ x * g i)) :=
          fun i ↦ by rw [map_mul_right_eq_self]; infer_instance
        have h1 : (fun x : {w : InfinitePlace F // w.IsComplex} → _ ↦ x * g) =
            fun x w ↦ x w * g w := rfl
        rw [h1, Measure.pi_map_pi fun _ ↦ (continuous_mul_const _).aemeasurable]
        simp_rw [map_mul_right_eq_self]⟩
    exact Measure.prod.instIsMulRightInvariant
  have hleft_μG : μG.IsMulLeftInvariant := ⟨fun g₀ ↦ by
    dsimp only [μG]
    let S := mixedGLSplitHomeo F m
    rw [Measure.map_map (continuous_const_mul g₀).measurable S.symm.continuous.measurable,
      show ((g₀ * ·) ∘ S.symm) = (S.symm ∘ (S g₀ * ·)) from funext fun p ↦ by
        dsimp only [Function.comp_apply, S]
        rw [mixedGLSplitHomeo_apply, mixedGLSplitHomeo_symm_apply, mixedGLSplitHomeo_symm_apply,
          map_mul, MulEquiv.symm_apply_apply],
      ← Measure.map_map S.symm.continuous.measurable (continuous_const_mul _).measurable,
      map_mul_left_eq_self]⟩
  have hright_μG : μG.IsMulRightInvariant := ⟨fun g₀ ↦ by
    dsimp only [μG]
    let S := mixedGLSplitHomeo F m
    rw [Measure.map_map (continuous_mul_const g₀).measurable S.symm.continuous.measurable,
      show ((· * g₀) ∘ S.symm) = (S.symm ∘ (· * S g₀)) from funext fun p ↦ by
        dsimp only [Function.comp_apply, S]
        rw [mixedGLSplitHomeo_apply, mixedGLSplitHomeo_symm_apply, mixedGLSplitHomeo_symm_apply,
          map_mul, MulEquiv.symm_apply_apply],
      ← Measure.map_map S.symm.continuous.measurable (continuous_mul_const _).measurable,
      map_mul_right_eq_self]⟩
  have hfin_μG : IsFiniteMeasureOnCompacts μG :=
    isFiniteMeasureOnCompacts_map_homeo μG_split (mixedGLSplitHomeo F m).symm
  have hpos_μG : μG.IsOpenPosMeasure :=
    isOpenPosMeasure_map_homeo μG_split (mixedGLSplitHomeo F m).symm
  exact ⟨μG, ⟨⟩, hright_μG⟩

private lemma with_mixedGL_and_maxCompact_instances (F : Type*) [Field F] [NumberField F]
    (m : ℕ) {P : Prop}
    (h : [LocallyCompactSpace (GL (Fin m) (mixedSpace F))] →
      [SecondCountableTopology (GL (Fin m) (mixedSpace F))] →
      [BorelSpace (GL (Fin m) (mixedSpace F))] →
      [CompactSpace (ArchMaxCompact F m)] →
      [SecondCountableTopology (ArchMaxCompact F m)] →
      [BorelSpace (ArchMaxCompact F m)] → P) : P := by
  have _ := locallyCompactSpace_mixedGL F m
  have _ := secondCountableTopology_mixedGL F m
  have _ := borelSpace_mixedGL F m
  have _ := compactSpace_archMaxCompact F m
  have _ := secondCountable_archMaxCompact F m
  have _ := borelSpace_archMaxCompact F m
  exact h

private lemma isMulRightInvariant_of_b_k_invariance (F : Type*) [Field F] [NumberField F] (m : ℕ)
    (conjMixed : (Fin (archOrthantDim F m) → ℝ) →
      AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m →
      AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
    (hconjMixed_val : ∀ x₀ u, (conjMixed x₀ u : GL (Fin m) (mixedSpace F)) =
      archDiagLog F m x₀ * (u : GL (Fin m) (mixedSpace F)) * (archDiagLog F m x₀)⁻¹)
    (ν_std : Measure (GL (Fin m) (mixedSpace F))) [IsFiniteMeasureOnCompacts ν_std]
    (hν_left_U : ∀ u₀ : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m,
      ν_std.map ((u₀ : GL (Fin m) (mixedSpace F)) * ·) = ν_std)
    (hν_left_A : ∀ x₀ : Fin (archOrthantDim F m) → ℝ,
      ν_std.map (archDiagLog F m x₀ * ·) = ν_std)
    (hν_right_K : ∀ k₀ : ArchMaxCompact F m,
      ν_std.map (· * embedArchMaxCompact F m k₀) = ν_std) :
    ν_std.IsMulRightInvariant := by
  refine with_mixedGL_and_maxCompact_instances F m ?_
  intro _ _ _ _ _ _
  have _ := locallyCompactSpace_mixedUnipotent F m
  obtain ⟨μG, hhaar_μG, hright_μG⟩ := exists_haar_mixedGL F m
  have _ := hhaar_μG
  have _ := hright_μG
  let r := archOrthantDim F m
  let B_sub : Subgroup (GL (Fin m) (mixedSpace F)) :=
    { carrier := {g | ∃ (u : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
        (x : Fin r → ℝ), g = (u : GL (Fin m) (mixedSpace F)) * archDiagLog F m x}
      one_mem' := ⟨1, 0, by rw [Subgroup.coe_one, archDiagLog_zero (F := F), one_mul]⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, x₁, rfl⟩ ⟨u₂, x₂, rfl⟩
        refine ⟨u₁ * conjMixed x₁ u₂, x₁ + x₂, ?_⟩
        rw [Subgroup.coe_mul, hconjMixed_val, archDiagLog_add (F := F)]
        group
      inv_mem' := by
        rintro _ ⟨u, x, rfl⟩
        refine ⟨conjMixed (-x) u⁻¹, -x, ?_⟩
        have hneg : archDiagLog F m (-x) = (archDiagLog F m x)⁻¹ :=
          (inv_eq_of_mul_eq_one_left
            (show archDiagLog F m (-x) * archDiagLog F m x = 1 by
              rw [← archDiagLog_add F m (-x) x, neg_add_cancel, archDiagLog_zero F m])).symm
        rw [hconjMixed_val, Subgroup.coe_inv, hneg]
        group }
  let B_homeo : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m × (Fin r → ℝ) ≃ₜ B_sub :=
    { toFun p := ⟨(p.1 : GL (Fin m) (mixedSpace F)) * archDiagLog F m p.2, ⟨p.1, p.2, rfl⟩⟩
      invFun b :=
        (((fullLogIwasawaHomeo F m).symm b.1).1, (((fullLogIwasawaHomeo F m).symm b.1).2).1)
      left_inv p := by
        have h1 : fullLogIwasawaHomeo F m (p.1, p.2, 1) =
            (p.1 : GL (Fin m) (mixedSpace F)) * archDiagLog F m p.2 := by
          rw [fullLogIwasawaHomeo_apply, map_one, mul_one]
        dsimp only
        rw [← h1, (fullLogIwasawaHomeo F m).symm_apply_apply]
      right_inv b := by
        obtain ⟨u, x, hb⟩ := b.2
        have h1 : b.1 = fullLogIwasawaHomeo F m (u, x, 1) := by
          rw [fullLogIwasawaHomeo_apply, map_one, mul_one, hb]
        apply Subtype.ext
        dsimp only
        rw [h1, (fullLogIwasawaHomeo F m).symm_apply_apply, fullLogIwasawaHomeo_apply,
          map_one, mul_one]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have heq : (fun p : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ×
            (Fin r → ℝ) ↦ (p.1 : GL (Fin m) (mixedSpace F)) * archDiagLog F m p.2) =
            fun p ↦ fullLogIwasawaHomeo F m (p.1, p.2, 1) :=
          funext fun p ↦ by rw [fullLogIwasawaHomeo_apply, map_one, mul_one]
        rw [heq]
        exact (fullLogIwasawaHomeo F m).continuous.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      continuous_invFun := by
        have hc : Continuous (fun b : B_sub ↦ (fullLogIwasawaHomeo F m).symm b.1) :=
          (fullLogIwasawaHomeo F m).symm.continuous.comp continuous_subtype_val
        exact (continuous_fst.comp hc).prodMk (continuous_fst.comp (continuous_snd.comp hc)) }
  have _ : SecondCountableTopology B_sub := Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace B_sub := Subtype.borelSpace _
  have _ : LocallyCompactSpace B_sub := B_homeo.symm.isOpenEmbedding.locallyCompactSpace
  have _ : ContinuousMul B_sub :=
    ⟨Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _⟩
  have _ : ContinuousInv B_sub :=
    ⟨Continuous.subtype_mk (continuous_inv.comp continuous_subtype_val) _⟩
  have _ : IsTopologicalGroup B_sub := ⟨⟩
  have _ : IsTopologicalGroup (ArchMaxCompact F m)ᵐᵒᵖ := inferInstance
  have _ : SecondCountableTopology (ArchMaxCompact F m)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have _ : BorelSpace (ArchMaxCompact F m)ᵐᵒᵖ :=
    ⟨by
      have hmap_eq : (@MulOpposite.instMeasurableSpace (ArchMaxCompact F m) _) =
          MeasurableSpace.comap MulOpposite.unop inferInstance :=
        MeasurableSpace.ext fun s ↦
          ⟨fun hs ↦ ⟨MulOpposite.op ⁻¹' s, hs, rfl⟩, fun ⟨_, ht, hts⟩ ↦ hts ▸ ht⟩
      rw [hmap_eq, BorelSpace.measurable_eq (α := ArchMaxCompact F m), ← borel_comap]⟩
  let H_BK := B_sub × (ArchMaxCompact F m)ᵐᵒᵖ
  have hmul_HBK : ∀ h₀ : H_BK, Continuous (h₀ * ·) := fun h₀ ↦
    ((continuous_const_mul h₀.1).comp continuous_fst).prodMk
      ((continuous_const_mul h₀.2).comp continuous_snd)
  let Ψ_BK : H_BK ≃ₜ GL (Fin m) (mixedSpace F) :=
    ((B_homeo.symm.prodCongr MulOpposite.opHomeomorph.symm).trans
      (Homeomorph.prodAssoc _ _ _)).trans (fullLogIwasawaHomeo F m)
  have hΨ_BK_eq : ∀ b : B_sub, ∀ k : ArchMaxCompact F m,
      Ψ_BK (b, MulOpposite.op k) = b.1 * embedArchMaxCompact F m k := fun b k ↦ by
    change fullLogIwasawaHomeo F m ((B_homeo.symm b).1, (B_homeo.symm b).2, k) = _
    rw [fullLogIwasawaHomeo_apply]
    have hb := congrArg Subtype.val (B_homeo.apply_symm_apply b)
    exact congrArg (· * embedArchMaxCompact F m k) hb
  have hΨ_BK_act : ∀ h₀ h : H_BK,
      Ψ_BK (h₀ * h) =
        h₀.1.1 * Ψ_BK h * embedArchMaxCompact F m (MulOpposite.unop h₀.2) := by
    rintro ⟨b₀, k₀⟩ ⟨b, k⟩
    obtain ⟨k₀', rfl⟩ := MulOpposite.op_surjective k₀
    obtain ⟨k', rfl⟩ := MulOpposite.op_surjective k
    change Ψ_BK (b₀ * b, MulOpposite.op (k' * k₀')) = _
    rw [hΨ_BK_eq, hΨ_BK_eq, Subgroup.coe_mul, map_mul, MulOpposite.unop_op]
    group
  let lam_BK : Measure H_BK := ν_std.map Ψ_BK.symm
  let ρ_BK : Measure H_BK := μG.map Ψ_BK.symm
  have hlam_left : lam_BK.IsMulLeftInvariant := ⟨fun h₀ ↦ by
    dsimp only [lam_BK]
    rw [Measure.map_map (hmul_HBK h₀).measurable Ψ_BK.symm.continuous.measurable]
    let gL : GL (Fin m) (mixedSpace F) → GL (Fin m) (mixedSpace F) :=
      fun g ↦ h₀.1.1 * g * embedArchMaxCompact F m (MulOpposite.unop h₀.2)
    have hgL_meas : Measurable gL :=
      ((continuous_mul_const _).comp (continuous_const_mul _)).measurable
    have hcomp : ((h₀ * ·) ∘ Ψ_BK.symm) = Ψ_BK.symm ∘ gL := funext fun g ↦ by
      apply Ψ_BK.injective
      rw [Function.comp_apply, Function.comp_apply, Ψ_BK.apply_symm_apply, hΨ_BK_act,
        Ψ_BK.apply_symm_apply]
    obtain ⟨u₀, x₀, hb₀⟩ := h₀.1.2
    have hmap_ν : ν_std.map gL = ν_std := by
      have hgL_eq : gL = (· * embedArchMaxCompact F m (MulOpposite.unop h₀.2)) ∘
          ((u₀ : GL (Fin m) (mixedSpace F)) * ·) ∘ (archDiagLog F m x₀ * ·) :=
        funext fun g ↦ by dsimp [gL]; rw [hb₀]; group
      rw [hgL_eq, ← Measure.map_map (continuous_mul_const _).measurable
        (((continuous_const_mul _).comp (continuous_const_mul _)).measurable),
        ← Measure.map_map (continuous_const_mul _).measurable (continuous_const_mul _).measurable,
        hν_left_A, hν_left_U, hν_right_K]
    rw [hcomp, ← Measure.map_map Ψ_BK.symm.continuous.measurable hgL_meas, hmap_ν]⟩
  have hρ_left : ρ_BK.IsMulLeftInvariant := ⟨fun h₀ ↦ by
    dsimp only [ρ_BK]
    rw [Measure.map_map (hmul_HBK h₀).measurable Ψ_BK.symm.continuous.measurable]
    let gL : GL (Fin m) (mixedSpace F) → GL (Fin m) (mixedSpace F) :=
      fun g ↦ h₀.1.1 * g * embedArchMaxCompact F m (MulOpposite.unop h₀.2)
    have hgL_meas : Measurable gL :=
      ((continuous_mul_const _).comp (continuous_const_mul _)).measurable
    have hcomp : ((h₀ * ·) ∘ Ψ_BK.symm) = Ψ_BK.symm ∘ gL := funext fun g ↦ by
      apply Ψ_BK.injective
      rw [Function.comp_apply, Function.comp_apply, Ψ_BK.apply_symm_apply, hΨ_BK_act,
        Ψ_BK.apply_symm_apply]
    have hmap_μG : μG.map gL = μG := by
      have hgL_eq : gL = (· * embedArchMaxCompact F m (MulOpposite.unop h₀.2)) ∘
          (h₀.1.1 * ·) := funext fun _ ↦ rfl
      rw [hgL_eq, ← Measure.map_map (continuous_mul_const _).measurable
        (continuous_const_mul _).measurable, map_mul_left_eq_self, map_mul_right_eq_self]
    rw [hcomp, ← Measure.map_map Ψ_BK.symm.continuous.measurable hgL_meas, hmap_μG]⟩
  have hfin_lam : IsFiniteMeasureOnCompacts lam_BK :=
    isFiniteMeasureOnCompacts_map_homeo ν_std Ψ_BK.symm
  have hfin_ρ : IsFiniteMeasureOnCompacts ρ_BK :=
    isFiniteMeasureOnCompacts_map_homeo μG Ψ_BK.symm
  have hpos_ρ : ρ_BK.IsOpenPosMeasure := isOpenPosMeasure_map_homeo μG Ψ_BK.symm
  have hhaar_ρ : ρ_BK.IsHaarMeasure := ⟨⟩
  obtain ⟨c₀, hc₀_eq⟩ := exists_nnreal_smul_of_left_haar lam_BK ρ_BK
  have hν_eq_smul_μG : ν_std = c₀ • μG := by
    have hm := congrArg (fun η : Measure H_BK ↦ η.map Ψ_BK) hc₀_eq
    dsimp only [lam_BK, ρ_BK] at hm
    rw [Measure.map_map Ψ_BK.continuous.measurable Ψ_BK.symm.continuous.measurable,
      Measure.map_smul _ Ψ_BK.continuous.measurable.aemeasurable,
      Measure.map_map Ψ_BK.continuous.measurable Ψ_BK.symm.continuous.measurable] at hm
    have hid : (Ψ_BK ∘ Ψ_BK.symm) = id := funext Ψ_BK.apply_symm_apply
    rwa [hid, Measure.map_id, Measure.map_id] at hm
  exact ⟨fun g₀ ↦ by
    rw [hν_eq_smul_μG, Measure.map_smul _ (continuous_mul_const g₀).measurable.aemeasurable,
      map_mul_right_eq_self]⟩

lemma exists_haar_mixedUnipotent_and_coset_lift (F : Type*) [Field F] [NumberField F]
    (m : ℕ) [MeasurableSpace (ArchMixedUnipQuotient F m)]
    [BorelSpace (ArchMixedUnipQuotient F m)] :
    ∃ (μU : Measure (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m))
      (liftH : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ×
        ArchMixedUnipQuotient F m ≃ₜ GL (Fin m) (mixedSpace F)),
      μU.IsHaarMeasure ∧ μU.IsMulRightInvariant ∧
      (∀ u z, Quotient.mk _ (liftH (u, z)) = z) ∧
      (∀ u₁ u₂ z, liftH (u₁ * u₂, z) = (u₁ : GL (Fin m) (mixedSpace F)) * liftH (u₂, z)) ∧
      ((μU.prod (archIwasawaCosetMeasure F m)).map liftH).IsMulRightInvariant ∧
      ((μU.prod (archIwasawaCosetMeasure F m)).map liftH).inv.IsHaarMeasure := by
  refine with_mixedGL_and_maxCompact_instances F m ?_
  intro _ _ _ _ _ _
  have _ := locallyCompactSpace_mixedUnipotent F m
  have _ : SecondCountableTopology (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Subtype.borelSpace _
  obtain ⟨μU, conjMixed, hhaar_μU, hright_μU, hconjMixed_val, hconjMixed_cont, hconj_scale_μU⟩ :=
    exists_haar_mixedUnipotent_scale F m
  have _ := hhaar_μU
  have _ := hright_μU
  let r := archOrthantDim F m
  let qH := archIwasawaQuotHomeo F m
  let lH := orthantLogHomeo r
  let liftH : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ×
      ArchMixedUnipQuotient F m ≃ₜ GL (Fin m) (mixedSpace F) :=
    ((Homeomorph.refl _).prodCongr
      (qH.symm.trans (lH.symm.prodCongr (Homeomorph.refl _)))).trans (fullLogIwasawaHomeo F m)
  have hlift_mk : ∀ u z, Quotient.mk _ (liftH (u, z)) = z := fun u z ↦ by
    change Quotient.mk _ (fullLogIwasawaHomeo F m (u, lH.symm (qH.symm z).1, (qH.symm z).2)) = z
    rw [fullLogIwasawaHomeo_apply]
    have h1 : Quotient.mk (QuotientGroup.rightRel
        (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m))
        ((u : GL (Fin m) (mixedSpace F)) * archDiagLog F m (lH.symm (qH.symm z).1) *
          embedArchMaxCompact F m (qH.symm z).2) =
        Quotient.mk _ (archDiagLog F m (lH.symm (qH.symm z).1) *
          embedArchMaxCompact F m (qH.symm z).2) := by
      rw [mul_assoc]
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      have hsub : archDiagLog F m (lH.symm (qH.symm z).1) *
          embedArchMaxCompact F m (qH.symm z).2 *
          ((u : GL (Fin m) (mixedSpace F)) * (archDiagLog F m (lH.symm (qH.symm z).1) *
            embedArchMaxCompact F m (qH.symm z).2))⁻¹ = (u⁻¹ : _) := by
        simp only [Subgroup.coe_inv]
        group
      rw [hsub]
      exact Subgroup.inv_mem _ u.2
    rw [h1]
    change Quotient.mk _ (archDiagPos F m (qH.symm z).1.1 *
      embedArchMaxCompact F m (qH.symm z).2) = z
    rw [← archIwasawaQuotHomeo_apply F m (qH.symm z), qH.apply_symm_apply]
  have hlift_mul : ∀ u₁ u₂ z,
      liftH (u₁ * u₂, z) = (u₁ : GL (Fin m) (mixedSpace F)) * liftH (u₂, z) := fun u₁ u₂ z ↦ by
    change fullLogIwasawaHomeo F m (u₁ * u₂, _, _) = _ * fullLogIwasawaHomeo F m (u₂, _, _)
    rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply, Subgroup.coe_mul]
    simp only [mul_assoc]
  let densU : (Fin r → ℝ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (Real.exp (- ∑ idx : Fin r, (archModExp F m idx : ℝ) * u idx))
  have hdensU_meas : Measurable densU :=
    ENNReal.measurable_ofReal.comp <| Real.continuous_exp.measurable.comp <|
      (Finset.measurable_sum _ fun idx _ ↦ measurable_const.mul (measurable_pi_apply idx)).neg
  let μLog : Measure (Fin r → ℝ) := (volume : Measure (Fin r → ℝ)).withDensity densU
  have hfin_μLog : IsFiniteMeasureOnCompacts μLog := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    have hcont_d : Continuous (fun u : Fin r → ℝ ↦
        Real.exp (- ∑ idx : Fin r, (archModExp F m idx : ℝ) * u idx)) := by fun_prop
    obtain ⟨C, hC⟩ := hK.bddAbove_image hcont_d.continuousOn
    have hle : ∀ u ∈ K, densU u ≤ ENNReal.ofReal (max C 0) := fun u hu ↦
      ENNReal.ofReal_le_ofReal ((hC ⟨u, hu, rfl⟩).trans (le_max_left _ _))
    refine lt_of_le_of_lt (setLIntegral_mono' hK.isClosed.measurableSet hle) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have hpos_μLog : μLog.IsOpenPosMeasure := isOpenPosMeasure_withDensity_exp F m
  let μK := archMaxCompactHaar F m
  obtain ⟨hhaarK, hprobK, hrightK⟩ := isHaarAndProb_archMaxCompactHaar F m
  let ν_std : Measure (GL (Fin m) (mixedSpace F)) :=
    (μU.prod (archIwasawaCosetMeasure F m)).map liftH
  have hν_std_eq : ν_std = (μU.prod (μLog.prod μK)).map (fullLogIwasawaHomeo F m) := by
    have hcoset : archIwasawaCosetMeasure F m =
        (μLog.prod μK).map ((lH.prodCongr (Homeomorph.refl _)).trans qH) := by
      dsimp only [archIwasawaCosetMeasure]
      rw [← orthantLog_map_weighted_volume F m]
      change ((μLog.map lH).prod μK).map qH = _
      conv_lhs => rw [← Measure.map_id (μ := μK)]
      rw [Measure.map_prod_map _ _ lH.continuous.measurable measurable_id,
        Measure.map_map qH.continuous.measurable
          (lH.continuous.measurable.prodMap measurable_id)]
      rfl
    dsimp only [ν_std]
    rw [hcoset]
    conv_lhs => rw [← Measure.map_id (μ := μU)]
    rw [Measure.map_prod_map _ _ measurable_id
      (((lH.prodCongr (Homeomorph.refl _)).trans qH).continuous.measurable),
      Measure.map_map liftH.continuous.measurable
        (measurable_id.prodMap
          (((lH.prodCongr (Homeomorph.refl _)).trans qH).continuous.measurable))]
    congr 1
    refine funext fun ⟨u, x, k⟩ ↦ ?_
    change fullLogIwasawaHomeo F m (u, lH.symm (qH.symm (qH (lH x, k))).1,
      (qH.symm (qH (lH x, k))).2) = fullLogIwasawaHomeo F m (u, x, k)
    rw [qH.symm_apply_apply, lH.symm_apply_apply]
  have hν_left_U : ∀ u₀ : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m,
      ν_std.map ((u₀ : GL (Fin m) (mixedSpace F)) * ·) = ν_std := fun u₀ ↦ by
    rw [hν_std_eq, Measure.map_map (continuous_const_mul _).measurable
      (fullLogIwasawaHomeo F m).continuous.measurable]
    have hcomp : (((u₀ : GL (Fin m) (mixedSpace F)) * ·) ∘ fullLogIwasawaHomeo F m) =
        fullLogIwasawaHomeo F m ∘ Prod.map (u₀ * ·) id := funext fun ⟨u, x, k⟩ ↦ by
      dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
      rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply, Subgroup.coe_mul]
      group
    rw [hcomp, ← Measure.map_map (fullLogIwasawaHomeo F m).continuous.measurable
      ((continuous_const_mul u₀).measurable.prodMap measurable_id)]
    congr 1
    conv_rhs => rw [← map_mul_left_eq_self μU u₀, ← Measure.map_id (μ := μLog.prod μK)]
    exact (Measure.map_prod_map _ _ (continuous_const_mul u₀).measurable measurable_id).symm
  have hν_left_A : ∀ x₀ : Fin r → ℝ,
      ν_std.map (archDiagLog F m x₀ * ·) = ν_std := fun x₀ ↦ by
    rw [hν_std_eq, Measure.map_map (continuous_const_mul _).measurable
      (fullLogIwasawaHomeo F m).continuous.measurable]
    let actB : AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ×
        ((Fin r → ℝ) × ArchMaxCompact F m) →
        AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m ×
          ((Fin r → ℝ) × ArchMaxCompact F m) :=
      fun ⟨u, x, k⟩ ↦ (conjMixed x₀ u, (x₀ + x, k))
    have hcomp : ((archDiagLog F m x₀ * ·) ∘ fullLogIwasawaHomeo F m) =
        fullLogIwasawaHomeo F m ∘ actB := funext fun ⟨u, x, k⟩ ↦ by
      dsimp only [Function.comp_apply, actB]
      rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply, hconjMixed_val,
        archDiagLog_add]
      group
    have hact_meas : Measurable actB :=
      ((hconjMixed_cont x₀).measurable.comp measurable_fst).prodMk
        (((continuous_const_add x₀).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    have hmap_log : μLog.map (x₀ + ·) =
        ENNReal.ofReal (Real.exp (∑ idx : Fin r, (archModExp F m idx : ℝ) * x₀ idx)) • μLog := by
      ext s hs
      rw [Measure.map_apply (continuous_const_add x₀).measurable hs, _root_.smul_apply,
        withDensity_apply _ (hs.preimage (continuous_const_add x₀).measurable),
        withDensity_apply _ hs, smul_eq_mul]
      have htrans := MeasureTheory.lintegral_map (μ := (volume : Measure (Fin r → ℝ)))
        (f := fun y : Fin r → ℝ ↦ s.indicator densU y)
        (g := (x₀ + ·)) (hdensU_meas.indicator hs) (continuous_const_add x₀).measurable
      rw [map_add_left_eq_self] at htrans
      rw [← lintegral_indicator (hs.preimage (continuous_const_add x₀).measurable),
        ← lintegral_indicator hs, htrans,
        ← lintegral_const_mul _ (show Measurable (fun a ↦ s.indicator densU (x₀ + a)) from
          (hdensU_meas.indicator hs).comp (continuous_const_add x₀).measurable)]
      refine lintegral_congr fun x ↦ ?_
      change ((x₀ + ·) ⁻¹' s).indicator densU x = _ * s.indicator densU (x₀ + x)
      by_cases hx : x₀ + x ∈ s
      · have hmem : x ∈ (x₀ + ·) ⁻¹' s := hx
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, mul_comm]
        dsimp only [densU]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 1
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring_nf
      · have hnmem : x ∉ (x₀ + ·) ⁻¹' s := hx
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hx, mul_zero]
    rw [hcomp, ← Measure.map_map (fullLogIwasawaHomeo F m).continuous.measurable hact_meas]
    have hprod_act : (μU.prod (μLog.prod μK)).map actB = μU.prod (μLog.prod μK) := by
      have heq_act : actB = Prod.map (conjMixed x₀) (Prod.map (x₀ + ·) id) :=
        funext fun ⟨_, _, _⟩ ↦ rfl
      have _ : SigmaFinite (μU.map (conjMixed x₀)) := by
        rw [hconj_scale_μU x₀]
        exact sigmaFinite_ofReal_smul _ μU
      have _ : SigmaFinite (μLog.map (x₀ + ·)) := by
        rw [hmap_log]
        exact sigmaFinite_ofReal_smul _ μLog
      have _ : SigmaFinite (μK.map id) := by
        rw [Measure.map_id]
        infer_instance
      have _ : SigmaFinite ((μLog.prod μK).map (Prod.map (x₀ + ·) id)) := by
        rw [← Measure.map_prod_map _ _ (continuous_const_add x₀).measurable measurable_id]
        infer_instance
      have _ : SigmaFinite (μLog.prod μK) := inferInstance
      rw [heq_act, ← Measure.map_prod_map _ _ (hconjMixed_cont x₀).measurable
        ((continuous_const_add x₀).measurable.prodMap measurable_id),
        ← Measure.map_prod_map _ _ (continuous_const_add x₀).measurable measurable_id,
        Measure.map_id, hconj_scale_μU x₀, hmap_log, Measure.prod_smul_left,
        Measure.prod_smul_left, prod_ofReal_smul_right μU (μLog.prod μK), smul_smul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_smul]
    rw [hprod_act]
  have hν_right_K : ∀ k₀ : ArchMaxCompact F m,
      ν_std.map (· * embedArchMaxCompact F m k₀) = ν_std := fun k₀ ↦ by
    rw [hν_std_eq, Measure.map_map (continuous_mul_const _).measurable
      (fullLogIwasawaHomeo F m).continuous.measurable]
    have hcomp : ((· * embedArchMaxCompact F m k₀) ∘ fullLogIwasawaHomeo F m) =
        fullLogIwasawaHomeo F m ∘ Prod.map id (Prod.map id (· * k₀)) :=
      funext fun ⟨u, x, k⟩ ↦ by
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
        rw [fullLogIwasawaHomeo_apply, fullLogIwasawaHomeo_apply, map_mul]
        group
    rw [hcomp, ← Measure.map_map (fullLogIwasawaHomeo F m).continuous.measurable
      (measurable_id.prodMap (measurable_id.prodMap (continuous_mul_const k₀).measurable))]
    congr 1
    conv_rhs =>
      rw [← Measure.map_id (μ := μU), ← Measure.map_id (μ := μLog),
        ← map_mul_right_eq_self μK k₀]
    rw [Measure.map_prod_map _ _ measurable_id (continuous_mul_const k₀).measurable,
      Measure.map_prod_map _ _ measurable_id
        (measurable_id.prodMap (continuous_mul_const k₀).measurable)]
  have _ : μK.IsHaarMeasure := hhaarK
  have _ : IsProbabilityMeasure μK := hprobK
  have _ : IsFiniteMeasureOnCompacts (μLog.prod μK) :=
    isFiniteMeasureOnCompacts_prod_aux μLog μK
  have _ : IsFiniteMeasureOnCompacts (μU.prod (μLog.prod μK)) :=
    isFiniteMeasureOnCompacts_prod_aux μU (μLog.prod μK)
  have _ : (μLog.prod μK).IsOpenPosMeasure := inferInstance
  have _ : (μU.prod (μLog.prod μK)).IsOpenPosMeasure := inferInstance
  have hfin_ν : IsFiniteMeasureOnCompacts ν_std := by
    rw [hν_std_eq]
    exact isFiniteMeasureOnCompacts_map_homeo (μU.prod (μLog.prod μK)) (fullLogIwasawaHomeo F m)
  have hpos_ν : ν_std.IsOpenPosMeasure := by
    rw [hν_std_eq]
    exact isOpenPosMeasure_map_homeo (μU.prod (μLog.prod μK)) (fullLogIwasawaHomeo F m)
  have hν_right : ν_std.IsMulRightInvariant :=
    isMulRightInvariant_of_b_k_invariance F m conjMixed hconjMixed_val ν_std
      hν_left_U hν_left_A hν_right_K
  exact ⟨μU, liftH, hhaar_μU, hright_μU, hlift_mk, hlift_mul, hν_right,
    isHaarMeasure_inv_of_right ν_std⟩

/-- `archIwasawaCosetMeasure F m` is $\sigma$-finite, open-positive, and right-
$\mathrm{GL}_m(F_\infty)$-invariant. -/
theorem isRightInvariant_archIwasawaCosetMeasure (F : Type*) [Field F] [NumberField F] (m : ℕ)
    [MeasurableSpace (ArchMixedUnipQuotient F m)]
    [BorelSpace (ArchMixedUnipQuotient F m)] :
    SigmaFinite (archIwasawaCosetMeasure F m) ∧
    (archIwasawaCosetMeasure F m).IsOpenPosMeasure ∧
    IsRightInvariantCosetMeasure
      (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m)
      (archIwasawaCosetMeasure F m) := by
  refine with_mixedGL_and_maxCompact_instances F m ?_
  intro _ _ _ _ _ _
  have _ : SecondCountableTopology (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Subtype.borelSpace _
  have _ : SecondCountableTopology (ArchMixedUnipQuotient F m) :=
    (archIwasawaQuotHomeo F m).symm.isInducing.secondCountableTopology
  obtain ⟨μU, liftH, hhaarU, hrightU, hlift_mk, hlift_mul, hν_right, _⟩ :=
    exists_haar_mixedUnipotent_and_coset_lift F m
  have hsf_orth : SigmaFinite (archOrthantModMeasure F m) := by
    rw [← orthantLog_map_weighted_volume F m]
    exact sigmaFinite_map_homeo _ (orthantLogHomeo (archOrthantDim F m))
  have hpos_orth : (archOrthantModMeasure F m).IsOpenPosMeasure := by
    rw [← orthantLog_map_weighted_volume F m]
    have _ := isOpenPosMeasure_withDensity_exp F m
    exact isOpenPosMeasure_map_homeo _ (orthantLogHomeo (archOrthantDim F m))
  obtain ⟨hhaarK, _, _⟩ := isHaarAndProb_archMaxCompactHaar F m
  have hsf_coset : SigmaFinite (archIwasawaCosetMeasure F m) := by
    rw [archIwasawaCosetMeasure_def]
    exact sigmaFinite_map_homeo _ (archIwasawaQuotHomeo F m)
  have hpos_coset : (archIwasawaCosetMeasure F m).IsOpenPosMeasure := by
    rw [archIwasawaCosetMeasure_def]
    exact isOpenPosMeasure_map_homeo _ (archIwasawaQuotHomeo F m)
  refine ⟨hsf_coset, hpos_coset, fun g₀ ↦ ?_⟩
  let H_U := AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m
  let μC := archIwasawaCosetMeasure F m
  have _ : LocallyCompactSpace H_U := locallyCompactSpace_mixedUnipotent F m
  let K_U : PositiveCompacts H_U := Classical.arbitrary _
  have hKU_pos : μU K_U ≠ 0 :=
    ((isOpen_interior.measure_pos μU K_U.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne'
  have hKU_lt : μU K_U ≠ ⊤ := K_U.isCompact.measure_lt_top.ne
  have hKU_meas : MeasurableSet (K_U : Set H_U) := K_U.isCompact.isClosed.measurableSet
  ext S hS
  have hrm_meas : Measurable (rightMulCoset H_U g₀) := by
    have hq_cont : Continuous (Quotient.mk (QuotientGroup.rightRel H_U)) :=
      continuous_quotient_mk'
    have hcont : Continuous (rightMulCoset H_U g₀) :=
      isQuotientMap_quotient_mk'.continuous_iff.mpr (hq_cont.comp (continuous_mul_const g₀))
    exact hcont.measurable
  rw [Measure.map_apply hrm_meas hS]
  let α (z : ArchMixedUnipQuotient F m) : H_U := (liftH.symm (liftH (1, z) * g₀)).1
  let T_skew : H_U × ArchMixedUnipQuotient F m ≃ₜ H_U × ArchMixedUnipQuotient F m :=
    (liftH.trans (Homeomorph.mulRight g₀)).trans liftH.symm
  have hT_apply : ∀ u z, T_skew (u, z) = (u * α z, rightMulCoset H_U g₀ z) := fun u z ↦ by
    have hlhs : liftH (T_skew (u, z)) = liftH (u, z) * g₀ := liftH.apply_symm_apply _
    have h1 : liftH (u, z) = (u : GL (Fin m) (mixedSpace F)) * liftH (1, z) := by
      simpa using hlift_mul u 1 z
    have h2 : liftH (1, z) * g₀ = liftH (α z, rightMulCoset H_U g₀ z) := by
      have hq : (liftH.symm (liftH (1, z) * g₀)).2 = rightMulCoset H_U g₀ z := by
        have hmk := hlift_mk (liftH.symm (liftH (1, z) * g₀)).1
          (liftH.symm (liftH (1, z) * g₀)).2
        rw [Prod.mk.eta, liftH.apply_symm_apply] at hmk
        rw [← hmk]
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        change Quotient.mk _ _ = Quotient.mk _ (x * g₀)
        have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact (hlift_mk 1 (Quotient.mk _ x)))
        refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
        have hcalc : (x * g₀) * (liftH (1, Quotient.mk _ x) * g₀)⁻¹ =
            x * (liftH (1, Quotient.mk _ x))⁻¹ := by group
        rwa [hcalc]
      conv_lhs => rw [← liftH.apply_symm_apply (liftH (1, z) * g₀)]
      exact congrArg liftH (Prod.ext rfl hq)
    apply liftH.injective
    rw [hlhs, h1, mul_assoc, h2, ← hlift_mul]
  have hprod_inv : (μU.prod μC).map T_skew = μU.prod μC := by
    have h := map_mul_right_eq_self ((μU.prod μC).map liftH) g₀
    have hm := congrArg (fun η ↦ η.map liftH.symm) h
    rw [Measure.map_map liftH.symm.continuous.measurable (continuous_mul_const g₀).measurable,
      Measure.map_map
        (liftH.symm.continuous.measurable.comp (continuous_mul_const g₀).measurable)
        liftH.continuous.measurable,
      Measure.map_map liftH.symm.continuous.measurable liftH.continuous.measurable] at hm
    have hid : (liftH.symm ∘ liftH) = id := funext liftH.symm_apply_apply
    rw [hid, Measure.map_id] at hm
    exact hm
  have hev := congrArg (fun η ↦ η ((K_U : Set H_U) ×ˢ S)) hprod_inv
  rw [Measure.map_apply T_skew.continuous.measurable (hKU_meas.prod hS),
    Measure.prod_apply_symm (hKU_meas.prod hS),
    Measure.prod_apply_symm ((hKU_meas.prod hS).preimage T_skew.continuous.measurable)] at hev
  have hslice_lhs : ∀ z, μU ((Prod.mk · z) ⁻¹' (T_skew ⁻¹' ((K_U : Set H_U) ×ˢ S))) =
      (rightMulCoset H_U g₀ ⁻¹' S).indicator (fun _ ↦ μU K_U) z := fun z ↦ by
    classical
    have hset : ((Prod.mk · z) ⁻¹' (T_skew ⁻¹' ((K_U : Set H_U) ×ˢ S))) =
        if rightMulCoset H_U g₀ z ∈ S then (· * α z) ⁻¹' (K_U : Set H_U) else ∅ := by
      ext u
      simp only [Set.mem_preimage, hT_apply, Set.mem_prod]
      by_cases hz : rightMulCoset H_U g₀ z ∈ S <;> simp [hz]
    rw [hset]
    split_ifs with hz
    · have hz' : z ∈ rightMulCoset H_U g₀ ⁻¹' S := hz
      rw [Set.indicator_of_mem hz', ← Measure.map_apply (continuous_mul_const (α z)).measurable
        hKU_meas, map_mul_right_eq_self]
    · have hz' : z ∉ rightMulCoset H_U g₀ ⁻¹' S := hz
      rw [Set.indicator_of_notMem hz', measure_empty]
  have hslice_rhs : ∀ z, μU ((Prod.mk · z) ⁻¹' ((K_U : Set H_U) ×ˢ S)) =
      S.indicator (fun _ ↦ μU K_U) z := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have hset : ((Prod.mk · z) ⁻¹' ((K_U : Set H_U) ×ˢ S)) = (K_U : Set H_U) := by
        ext u; simp [hz]
      rw [hset]
    · rw [Set.indicator_of_notMem hz]
      have hset : ((Prod.mk · z) ⁻¹' ((K_U : Set H_U) ×ˢ S)) = ∅ := by ext u; simp [hz]
      rw [hset, measure_empty]
  rw [lintegral_congr hslice_lhs, lintegral_congr hslice_rhs,
    lintegral_indicator_const (hS.preimage hrm_meas), lintegral_indicator_const hS,
    mul_comm (μU K_U), mul_comm (μU K_U)] at hev
  exact (ENNReal.mul_left_inj hKU_pos hKU_lt).mp hev

/-- **Coset Haar Uniqueness on $U_m(F_\infty) \backslash \mathrm{GL}_m(F_\infty)$**: every
$\sigma$-finite open-positive right-$\mathrm{GL}_m(F_\infty)$-invariant Borel measure on
`ArchMixedUnipQuotient F m` equals a positive real scalar multiple of
`archIwasawaCosetMeasure F m`. -/
theorem eq_smul_archIwasawaCosetMeasure {F : Type*} [Field F] [NumberField F] {m : ℕ}
    [MeasurableSpace (ArchMixedUnipQuotient F m)]
    [BorelSpace (ArchMixedUnipQuotient F m)]
    (μ_arch : Measure (ArchMixedUnipQuotient F m))
    [SigmaFinite μ_arch] [Measure.IsOpenPosMeasure μ_arch]
    (hμ : IsRightInvariantCosetMeasure
      (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) μ_arch) :
    ∃ c : ℝ, 0 < c ∧ μ_arch = ENNReal.ofReal c • archIwasawaCosetMeasure F m := by
  have _ := locallyCompactSpace_mixedGL F m
  have _ := secondCountableTopology_mixedGL F m
  have _ := borelSpace_mixedGL F m
  have _ := secondCountable_archMaxCompact F m
  have _ := locallyCompactSpace_mixedUnipotent F m
  have _ : SecondCountableTopology (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have _ : BorelSpace (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) :=
    Subtype.borelSpace _
  have _ : SecondCountableTopology (ArchMixedUnipQuotient F m) :=
    (archIwasawaQuotHomeo F m).symm.isInducing.secondCountableTopology
  obtain ⟨μU, liftH, hhaarU, hrightU, hlift_mk, hlift_mul, _, hν_std_inv_haar⟩ :=
    exists_haar_mixedUnipotent_and_coset_lift F m
  obtain ⟨hsf_std, _, _⟩ := isRightInvariant_archIwasawaCosetMeasure F m
  let H_U := AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m
  let ν : Measure (GL (Fin m) (mixedSpace F)) := (μU.prod μ_arch).map liftH
  let ν_std : Measure (GL (Fin m) (mixedSpace F)) :=
    (μU.prod (archIwasawaCosetMeasure F m)).map liftH
  have hν_sf : SigmaFinite ν := sigmaFinite_map_homeo _ liftH
  have hν_pos : ν.IsOpenPosMeasure := isOpenPosMeasure_map_homeo _ liftH
  have hν_right : ν.IsMulRightInvariant := ⟨fun g₀ ↦ by
    have hrm_meas : Measurable (rightMulCoset H_U g₀) := by
      have hq_cont : Continuous (Quotient.mk (QuotientGroup.rightRel H_U)) :=
        continuous_quotient_mk'
      exact (isQuotientMap_quotient_mk'.continuous_iff.mpr
        (hq_cont.comp (continuous_mul_const g₀))).measurable
    let α (z : ArchMixedUnipQuotient F m) : H_U := (liftH.symm (liftH (1, z) * g₀)).1
    let T_skew : H_U × ArchMixedUnipQuotient F m ≃ₜ H_U × ArchMixedUnipQuotient F m :=
      (liftH.trans (Homeomorph.mulRight g₀)).trans liftH.symm
    have hT_apply : ∀ u z, T_skew (u, z) = (u * α z, rightMulCoset H_U g₀ z) := fun u z ↦ by
      have hlhs : liftH (T_skew (u, z)) = liftH (u, z) * g₀ := liftH.apply_symm_apply _
      have h1 : liftH (u, z) = (u : GL (Fin m) (mixedSpace F)) * liftH (1, z) := by
        simpa using hlift_mul u 1 z
      have h2 : liftH (1, z) * g₀ = liftH (α z, rightMulCoset H_U g₀ z) := by
        have hq : (liftH.symm (liftH (1, z) * g₀)).2 = rightMulCoset H_U g₀ z := by
          have hmk := hlift_mk (liftH.symm (liftH (1, z) * g₀)).1
            (liftH.symm (liftH (1, z) * g₀)).2
          rw [Prod.mk.eta, liftH.apply_symm_apply] at hmk
          rw [← hmk]
          obtain ⟨x, rfl⟩ := Quotient.exists_rep z
          change Quotient.mk _ _ = Quotient.mk _ (x * g₀)
          have hrel := QuotientGroup.rightRel_apply.mp
            (Quotient.exact (hlift_mk 1 (Quotient.mk _ x)))
          refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
          have hcalc : (x * g₀) * (liftH (1, Quotient.mk _ x) * g₀)⁻¹ =
              x * (liftH (1, Quotient.mk _ x))⁻¹ := by group
          rwa [hcalc]
        conv_lhs => rw [← liftH.apply_symm_apply (liftH (1, z) * g₀)]
        exact congrArg liftH (Prod.ext rfl hq)
      apply liftH.injective
      rw [hlhs, h1, mul_assoc, h2, ← hlift_mul]
    have hprod_eq : (μU.prod μ_arch).map T_skew = μU.prod μ_arch := by
      ext W hW
      rw [Measure.map_apply T_skew.continuous.measurable hW,
        Measure.prod_apply_symm (hW.preimage T_skew.continuous.measurable),
        Measure.prod_apply_symm hW]
      have hslice : ∀ z, μU ((Prod.mk · z) ⁻¹' (T_skew ⁻¹' W)) =
          μU ((Prod.mk · (rightMulCoset H_U g₀ z)) ⁻¹' W) := fun z ↦ by
        have hset : ((Prod.mk · z) ⁻¹' (T_skew ⁻¹' W)) =
            (· * α z) ⁻¹' ((Prod.mk · (rightMulCoset H_U g₀ z)) ⁻¹' W) := by
          ext u; simp [Set.mem_preimage, hT_apply]
        rw [hset, ← Measure.map_apply (continuous_mul_const (α z)).measurable
          (hW.preimage measurable_prodMk_right), map_mul_right_eq_self]
      rw [lintegral_congr hslice]
      have hm_sl : Measurable (fun z' ↦ μU ((Prod.mk · z') ⁻¹' W)) :=
        measurable_measure_prodMk_right hW
      have hl := lintegral_map hm_sl hrm_meas (μ := μ_arch)
      rw [hμ g₀] at hl
      exact hl.symm
    dsimp only [ν]
    rw [Measure.map_map (continuous_mul_const g₀).measurable liftH.continuous.measurable]
    have hcomp : ((· * g₀) ∘ liftH) = liftH ∘ T_skew := funext fun p ↦
      (liftH.apply_symm_apply (liftH p * g₀)).symm
    rw [hcomp, ← Measure.map_map liftH.continuous.measurable T_skew.continuous.measurable,
      hprod_eq]⟩
  have _ : ν.inv.IsMulLeftInvariant := inferInstance
  have _ : SigmaFinite ν.inv := inferInstance
  have _ : ν.inv.IsOpenPosMeasure := inferInstance
  let K₀ : PositiveCompacts (GL (Fin m) (mixedSpace F)) := Classical.arbitrary _
  have huniq := Measure.haarMeasure_unique ν.inv K₀
  have hhaar_eq := Measure.isMulLeftInvariant_eq_smul (Measure.haarMeasure K₀) ν_std.inv
  have hnn_smul : ∀ (c : ℝ≥0) (η : Measure (GL (Fin m) (mixedSpace F))),
      c • η = (c : ℝ≥0∞) • η := fun c η ↦ by
    ext s _
    rw [_root_.smul_apply, _root_.smul_apply, ENNReal.smul_def]
  rw [hhaar_eq, hnn_smul, smul_smul] at huniq
  let c_enn : ℝ≥0∞ := ν.inv K₀ *
    (Measure.haarScalarFactor (Measure.haarMeasure K₀) ν_std.inv : ℝ≥0∞)
  have hc_pos : c_enn ≠ 0 := by
    refine mul_ne_zero (isOpen_interior.measure_pos ν.inv K₀.interior_nonempty |> fun hp ↦
      (hp.trans_le (measure_mono interior_subset)).ne') ?_
    intro h0
    have h0' := ENNReal.coe_eq_zero.mp h0
    rw [h0', zero_smul] at hhaar_eq
    have hpos0 : 0 < Measure.haarMeasure K₀ K₀ :=
      (isOpen_interior.measure_pos (Measure.haarMeasure K₀) K₀.interior_nonempty).trans_le
        (measure_mono interior_subset)
    rw [hhaar_eq] at hpos0
    exact hpos0.ne' (by simp only [FunLike.coe_zero, Pi.zero_apply])
  have hc_lt : c_enn ≠ ⊤ := by
    intro htop
    have huniv : ν.inv = (⊤ : ℝ≥0∞) • ν_std.inv := by
      rw [huniq]
      change c_enn • ν_std.inv = _
      rw [htop]
    let B_n : ℕ → Set (GL (Fin m) (mixedSpace F)) := spanningSets ν.inv
    have hBn_lt : ∀ n, ν.inv (B_n n) < ⊤ := measure_spanningSets_lt_top ν.inv
    have hcov : ⋃ n : ℕ, B_n n = Set.univ := iUnion_spanningSets ν.inv
    have hex_pos : ∃ n : ℕ, 0 < ν_std.inv (B_n n) := by
      by_contra hall
      have h0 : ν_std.inv Set.univ = 0 := by
        rw [← hcov, measure_iUnion_null_iff]
        exact fun n ↦ le_antisymm (not_lt.mp ((not_exists.mp hall) n)) _root_.zero_le
      exact (isOpen_univ.measure_pos ν_std.inv ⟨1, trivial⟩).ne' h0
    obtain ⟨n₀, hn₀⟩ := hex_pos
    have hev := congrArg (fun η ↦ η (B_n n₀)) huniv
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.top_mul hn₀.ne'] at hev
    exact (hBn_lt n₀).ne hev
  have hν_eq : ν = c_enn • ν_std := by
    rw [← Measure.inv_inv ν, huniq]
    ext s _
    rw [Measure.inv_apply, _root_.smul_apply, _root_.smul_apply, ← Measure.inv_apply,
      Measure.inv_inv]
  have hprod_smul : μU.prod μ_arch = c_enn • (μU.prod (archIwasawaCosetMeasure F m)) := by
    have hm := congrArg (fun η ↦ η.map liftH.symm) hν_eq
    dsimp only [ν, ν_std] at hm
    rw [Measure.map_map liftH.symm.continuous.measurable liftH.continuous.measurable,
      Measure.map_smul _ liftH.symm.continuous.measurable.aemeasurable,
      Measure.map_map liftH.symm.continuous.measurable liftH.continuous.measurable] at hm
    have hid : (liftH.symm ∘ liftH) = id := funext liftH.symm_apply_apply
    rwa [hid, Measure.map_id, Measure.map_id] at hm
  have _ : LocallyCompactSpace H_U := locallyCompactSpace_mixedUnipotent F m
  let K_U : PositiveCompacts H_U := Classical.arbitrary _
  have hKU_pos : μU K_U ≠ 0 :=
    ((isOpen_interior.measure_pos μU K_U.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne'
  have hKU_lt : μU K_U ≠ ⊤ := K_U.isCompact.measure_lt_top.ne
  refine ⟨c_enn.toReal, ENNReal.toReal_pos hc_pos hc_lt, ?_⟩
  rw [ENNReal.ofReal_toReal hc_lt]
  ext S _
  have hev := congrArg (fun η ↦ η ((K_U : Set H_U) ×ˢ S)) hprod_smul
  have hev' : μ_arch S * μU K_U = (c_enn * archIwasawaCosetMeasure F m S) * μU K_U := by
    rw [Measure.prod_prod, _root_.smul_apply, Measure.prod_prod, smul_eq_mul] at hev
    calc μ_arch S * μU K_U = μU K_U * μ_arch S := mul_comm _ _
      _ = c_enn * (μU K_U * archIwasawaCosetMeasure F m S) := hev
      _ = (c_enn * archIwasawaCosetMeasure F m S) * μU K_U := by
          rw [← mul_assoc, mul_comm c_enn (μU K_U), mul_assoc,
            mul_comm (μU K_U) (c_enn * archIwasawaCosetMeasure F m S)]
  rw [_root_.smul_apply, smul_eq_mul]
  exact (ENNReal.mul_left_inj hKU_pos hKU_lt).mp hev'

/-- **Orthant–Compact Disintegration of Right-Invariant Coset Integrals**: for any $\sigma$-finite
open-positive right-$\mathrm{GL}_m(F_\infty)$-invariant Borel measure `μ_arch` on
`ArchMixedUnipQuotient F m`, there exists a constant $c_\mu > 0$ (depending only on `μ_arch`) such
that every left-$U_m(F_\infty)$-invariant continuous integrand `F_int` whose weighted orthant-
compact norm integral converges is `μ_arch`-integrable with integral equal to $c_\mu$ times the
weighted simple-root orthant integral. -/
theorem exists_archCosetMeasure_orthant_integral_eq {F : Type*} [Field F] [NumberField F] {m : ℕ}
    [MeasurableSpace (ArchMixedUnipQuotient F m)]
    [BorelSpace (ArchMixedUnipQuotient F m)]
    (μ_arch : Measure (ArchMixedUnipQuotient F m))
    [SigmaFinite μ_arch] [Measure.IsOpenPosMeasure μ_arch]
    (hμ : IsRightInvariantCosetMeasure
      (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) μ_arch) :
    ∃ c_μ : ℝ, 0 < c_μ ∧
      ∀ (F_int : GL (Fin m) (mixedSpace F) → ℂ),
        Continuous F_int →
        (∀ {u : GL (Fin m) (mixedSpace F)},
          u ∈ AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m →
          ∀ g, F_int (u * g) = F_int g) →
        IntegrableOn (fun y : Fin (archOrthantDim F m) → ℝ ↦
          (∏ idx : Fin (archOrthantDim F m), (y idx) ^ (-(archModExp F m idx : ℝ) - 1)) *
            ∫ k : ArchMaxCompact F m,
              ‖F_int (archDiagPos F m y * embedArchMaxCompact F m k)‖
              ∂archMaxCompactHaar F m)
          (posOrthant (archOrthantDim F m)) →
        Integrable
          (leftCosetEval (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) F_int) μ_arch ∧
        (∫ z, leftCosetEval (AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m) F_int z
          ∂μ_arch) =
          (c_μ : ℂ) * ∫ y in posOrthant (archOrthantDim F m),
            (∏ idx : Fin (archOrthantDim F m),
              ((y idx : ℂ) ^ (-(archModExp F m idx : ℂ) - 1))) *
            (∫ k : ArchMaxCompact F m,
              F_int (archDiagPos F m y * embedArchMaxCompact F m k)
              ∂archMaxCompactHaar F m) ∂volume := by
  have _ := compactSpace_archMaxCompact F m
  have _ := secondCountable_archMaxCompact F m
  have _ := borelSpace_archMaxCompact F m
  obtain ⟨hhaarK, _, _⟩ := isHaarAndProb_archMaxCompactHaar F m
  obtain ⟨_, _, _⟩ := isRightInvariant_archIwasawaCosetMeasure F m
  obtain ⟨c_μ, hc_pos, hμ_eq⟩ := eq_smul_archIwasawaCosetMeasure μ_arch hμ
  refine ⟨c_μ, hc_pos, fun F_int hF_cont hF_inv hdom ↦ ?_⟩
  let r := archOrthantDim F m
  let H_U := AutomorphicForm.maxUnipotentSubgroup (mixedSpace F) m
  let qH := archIwasawaQuotHomeo F m
  have hsf_orth : SigmaFinite (archOrthantModMeasure F m) := by
    rw [← orthantLog_map_weighted_volume F m]
    exact sigmaFinite_map_homeo _ (orthantLogHomeo r)
  have hopen_orth : MeasurableSet (posOrthant r) := by
    rw [show posOrthant r = Set.univ.pi fun _ : Fin r ↦ Set.Ioi (0 : ℝ) from
    Set.ext fun _ ↦ by simp [posOrthant_def]]
    exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).measurableSet
  have hme_sub : MeasurableEmbedding (Subtype.val : posOrthant r → (Fin r → ℝ)) :=
    MeasurableEmbedding.subtype_coe hopen_orth
  have hpair_cont : Continuous (fun p : posOrthant r × ArchMaxCompact F m ↦
      F_int (archDiagPos F m p.1.1 * embedArchMaxCompact F m p.2)) := by
    have hdiag_cont : Continuous (fun y : posOrthant r ↦ archDiagPos F m y.1) := by
      have heq : (fun y : posOrthant r ↦ archDiagPos F m y.1) =
          fun y ↦ fullLogIwasawaHomeo F m (1, (orthantLogHomeo r).symm y, 1) :=
        funext fun y ↦ by
          rw [fullLogIwasawaHomeo_apply, Subgroup.coe_one, map_one, one_mul, mul_one]
          rfl
      rw [heq]
      exact (fullLogIwasawaHomeo F m).continuous.comp
        (continuous_const.prodMk ((orthantLogHomeo r).symm.continuous.prodMk continuous_const))
    exact hF_cont.comp ((hdiag_cont.comp continuous_fst).mul
      ((continuous_embedArchMaxCompact F m).comp continuous_snd))
  have hlce_comp : ∀ p : posOrthant r × ArchMaxCompact F m,
      leftCosetEval H_U F_int (qH p) =
        F_int (archDiagPos F m p.1.1 * embedArchMaxCompact F m p.2) := fun p ↦ by
    rw [archIwasawaQuotHomeo_apply]
    exact leftCosetEval_mk (fun u hu g ↦ hF_inv hu g) _
  have hlce_cont : Continuous (leftCosetEval H_U F_int) := by
    have heq : leftCosetEval H_U F_int =
        (fun p : posOrthant r × ArchMaxCompact F m ↦
          F_int (archDiagPos F m p.1.1 * embedArchMaxCompact F m p.2)) ∘ qH.symm :=
      funext fun z ↦ by
        conv_lhs => rw [← qH.apply_symm_apply z]
        exact hlce_comp (qH.symm z)
    rw [heq]
    exact hpair_cont.comp qH.symm.continuous
  let w_dens : (Fin r → ℝ) → ℝ := fun y ↦
    ∏ idx : Fin r, (y idx) ^ (-(archModExp F m idx : ℝ) - 1)
  have hw_nn : ∀ y ∈ posOrthant r, 0 ≤ w_dens y := fun y hy ↦
    Finset.prod_nonneg fun idx _ ↦ Real.rpow_nonneg (hy idx).le _
  have hw_meas : Measurable (fun y : Fin r → ℝ ↦ ENNReal.ofReal (w_dens y)) :=
    ENNReal.measurable_ofReal.comp <| Finset.measurable_prod _ fun idx _ ↦
      (measurable_pi_apply idx).pow_const _
  have hcomap_map : (archOrthantModMeasure F m).map Subtype.val =
      (volume.restrict (posOrthant r)).withDensity (fun y ↦ ENNReal.ofReal (w_dens y)) :=
    archOrthantModMeasure_map_val F m
  have hint_prod : Integrable (fun p : posOrthant r × ArchMaxCompact F m ↦
      F_int (archDiagPos F m p.1.1 * embedArchMaxCompact F m p.2))
      ((archOrthantModMeasure F m).prod (archMaxCompactHaar F m)) := by
    rw [integrable_prod_iff hpair_cont.aestronglyMeasurable]
    have hk_int : ∀ y : posOrthant r, Integrable (fun k : ArchMaxCompact F m ↦
        F_int (archDiagPos F m y.1 * embedArchMaxCompact F m k)) (archMaxCompactHaar F m) :=
      fun y ↦ (hpair_cont.comp (continuous_const.prodMk continuous_id)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine ⟨Filter.Eventually.of_forall hk_int, ?_⟩
    let normInt : (Fin r → ℝ) → ℝ := fun z ↦
      ∫ k : ArchMaxCompact F m,
        ‖F_int (archDiagPos F m z * embedArchMaxCompact F m k)‖ ∂archMaxCompactHaar F m
    change Integrable (normInt ∘ Subtype.val) (archOrthantModMeasure F m)
    rw [← hme_sub.integrable_map_iff, hcomap_map]
    have hlt_top : ∀ᵐ y ∂(volume.restrict (posOrthant r)), ENNReal.ofReal (w_dens y) < ⊤ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff hw_meas hlt_top]
    refine hdom.congr_fun ?_ hopen_orth
    intro y hy
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nn y hy), mul_comm]
  have hint_std : Integrable (leftCosetEval H_U F_int) (archIwasawaCosetMeasure F m) := by
    dsimp only [archIwasawaCosetMeasure]
    change Integrable (leftCosetEval H_U F_int) (Measure.map qH.toMeasurableEquiv _)
    rw [qH.toMeasurableEquiv.measurableEmbedding.integrable_map_iff]
    exact hint_prod.congr (Filter.Eventually.of_forall fun p ↦ (hlce_comp p).symm)
  have hint_μ : Integrable (leftCosetEval H_U F_int) μ_arch := by
    rw [hμ_eq]
    exact hint_std.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint_μ, ?_⟩
  rw [hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, Complex.real_smul]
  congr 1
  dsimp only [archIwasawaCosetMeasure]
  rw [integral_map qH.continuous.aemeasurable hlce_cont.aestronglyMeasurable]
  simp_rw [hlce_comp]
  rw [MeasureTheory.integral_prod _ hint_prod]
  let innerExt : (Fin r → ℝ) → ℂ := fun z ↦
    ∫ k : ArchMaxCompact F m,
      F_int (archDiagPos F m z * embedArchMaxCompact F m k) ∂archMaxCompactHaar F m
  have hlt_top : ∀ᵐ y ∂(volume.restrict (posOrthant r)), ENNReal.ofReal (w_dens y) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hpush : (∫ y : posOrthant r,
        (∫ k : ArchMaxCompact F m,
          F_int (archDiagPos F m y.1 * embedArchMaxCompact F m k) ∂archMaxCompactHaar F m)
        ∂archOrthantModMeasure F m) =
      ∫ y : Fin r → ℝ, innerExt y ∂(archOrthantModMeasure F m).map Subtype.val :=
    (hme_sub.integral_map innerExt).symm
  rw [hpush, hcomap_map, integral_withDensity_eq_integral_toReal_smul hw_meas hlt_top]
  refine setIntegral_congr_fun hopen_orth fun y hy ↦ ?_
  dsimp only [innerExt, w_dens]
  rw [ENNReal.toReal_ofReal (hw_nn y hy), Complex.real_smul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rw [Complex.ofReal_cpow (hy idx).le]
  push_cast
  rfl

end CosetHaarUniqueness
end AutomorphicForm.RankinSelberg.AdelicRankinSelberg
end PaperLib
