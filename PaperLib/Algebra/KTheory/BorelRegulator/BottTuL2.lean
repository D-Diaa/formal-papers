/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.AvgBottTu
public import PaperLib.Algebra.KTheory.BorelRegulator.AvgFormBound
public import PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth

import all PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
import all PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
import all PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox

/-!
# Zero-Jacobian `U_G` Fubini Bound and `L²`-Continuity of `btConstAvg`

Proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`AvgBottTu` and `AvgFormBound`, the compact modular-character upper bound, the zero-Jacobian
`U_G` Fubini estimate `lintegral_projSL_le_fundDom`, and the `L²`-continuity theorem
`btConstAvg_abs_le_l2`.
-/

public noncomputable section

open AffineMap Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.AvgBottTu
open PaperLib.Algebra.KTheory.BorelRegulator.AvgFormBound
open PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff
open PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift
open PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.BottTuL2

/-! ### 1. Zero-Jacobian `U_G` Fubini Estimate and `L²`-Continuity of `btConstAvg` -/

section L2Continuity

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Uniform upper bound on the modular character `Measure.modularCharacterFun` on any compact
subset of a locally compact group (`\label{lem:br-abt-modchar}`). -/
private theorem modularCharacterFun_le_on_compact {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (K : Set G) (hK : IsCompact K) :
    ∃ M : ℝ≥0, ∀ g ∈ K, Measure.modularCharacterFun g ≤ M := by
  obtain ⟨⟨f, hf_cont⟩, hf_cs, hf_nn, hf_1⟩ :
      ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 :=
    exists_continuous_nonneg_pos (1 : G)
  have hint_pos : 0 < ∫ x, f x ∂μ :=
    hf_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf_cs hf_nn hf_1
  obtain ⟨Mf, hMf⟩ := hf_cs.exists_bound_of_continuous hf_cont
  let M₀ : ℝ := max Mf 0
  let K_sup : Set G := tsupport f * K⁻¹
  have hKsup_c : IsCompact K_sup := hf_cs.mul hK.inv
  let B : ℝ := (M₀ * μ.real K_sup) / (∫ x, f x ∂μ)
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg) hint_pos.le
  refine ⟨⟨B, hB_nn⟩, fun g hg ↦ ?_⟩
  change (Measure.modularCharacterFun g : ℝ) ≤ B
  have heq : (Measure.modularCharacterFun g : ℝ) = (∫ x, f (x * g) ∂μ) / (∫ x, f x ∂μ) := by
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g,
      Measure.haarScalarFactor_eq_integral_div _ _ hf_cont hf_cs hint_pos.ne',
      integral_map (measurable_mul_const g).aemeasurable hf_cont.aestronglyMeasurable]
  rw [heq]
  refine div_le_div_of_nonneg_right ?_ hint_pos.le
  have hfg_int : Integrable (fun x ↦ f (x * g)) μ :=
    (hf_cont.comp (continuous_mul_const g)).integrable_of_hasCompactSupport
      (hf_cs.comp_homeomorph (Homeomorph.mulRight g))
  have hbound_int : Integrable (K_sup.indicator fun _ ↦ M₀) μ :=
    (integrableOn_const (hs := hKsup_c.measure_lt_top.ne)).integrable_indicator
      hKsup_c.isClosed.measurableSet
  calc ∫ x, f (x * g) ∂μ
      ≤ ∫ x, K_sup.indicator (fun _ ↦ M₀) x ∂μ := by
        refine integral_mono hfg_int hbound_int fun x ↦ ?_
        by_cases hx : x ∈ K_sup
        · rw [Set.indicator_of_mem hx]
          have h1 : |f (x * g)| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf (x * g)
          exact (le_abs_self _).trans (h1.trans (le_max_left _ _))
        · rw [Set.indicator_of_notMem hx]
          have hnot : x * g ∉ tsupport f := fun hm ↦ hx (by
            have he : x = (x * g) * g⁻¹ := (mul_inv_cancel_right x g).symm
            rw [he]; exact Set.mul_mem_mul hm (Set.inv_mem_inv.mpr hg))
          rw [image_eq_zero_of_notMem_tsupport hnot]
    _ = M₀ * μ.real K_sup := by
        rw [integral_indicator hKsup_c.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
          mul_comm]

private theorem measurable_indicator_ofReal_of_continuousOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ} (hf : ContinuousOn f s) :
    Measurable (s.indicator fun x ↦ ENNReal.ofReal (f x)) := by
  classical
  intro t ht
  have hcont_sub : Continuous (fun x : s ↦ ENNReal.ofReal (f x.1)) :=
    ENNReal.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hf)
  have hpre : MeasurableSet (s ∩ (fun x ↦ ENNReal.ofReal (f x)) ⁻¹' t) := by
    have heq : s ∩ (fun x ↦ ENNReal.ofReal (f x)) ⁻¹' t =
        Subtype.val '' ((fun x : s ↦ ENNReal.ofReal (f x.1)) ⁻¹' t) := by
      ext x; constructor
      · rintro ⟨hx, hxt⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
      · rintro ⟨⟨x, hx⟩, hxt, rfl⟩; exact ⟨hx, hxt⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hcont_sub.measurable ht)
  have hpre_eq : (s.indicator fun x ↦ ENNReal.ofReal (f x)) ⁻¹' t =
      (s ∩ (fun x ↦ ENNReal.ofReal (f x)) ⁻¹' t) ∪
        (sᶜ ∩ if (0 : ℝ≥0∞) ∈ t then Set.univ else ∅) := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre_eq]
  by_cases h0 : (0 : ℝ≥0∞) ∈ t
  · rw [ite_eq_left h0]; exact hpre.union (hs.compl.inter MeasurableSet.univ)
  · rw [ite_eq_right h0]; exact hpre.union (hs.compl.inter MeasurableSet.empty)

omit [NumberField F₀] in
private theorem isUnitaryArch_inv {k : ArchProd F₀ N} (hk : IsUnitaryArch k) :
    IsUnitaryArch k⁻¹ := by
  have hmat : ∀ {𝕜 : Type} [RCLike 𝕜] (u : Matrix.SpecialLinearGroup (Fin N) 𝕜),
      u.1ᴴ * u.1 = 1 → (u⁻¹).1ᴴ * (u⁻¹).1 = 1 := fun u hu ↦ by
    have hmul : u.1 * (u⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel u)
    have heq : (u⁻¹).1 = u.1ᴴ := by
      calc (u⁻¹).1 = 1 * (u⁻¹).1 := (Matrix.one_mul _).symm
        _ = (u.1ᴴ * u.1) * (u⁻¹).1 := by rw [hu]
        _ = u.1ᴴ * (u.1 * (u⁻¹).1) := Matrix.mul_assoc _ _ _
        _ = u.1ᴴ := by rw [hmul, Matrix.mul_one]
    rw [heq, Matrix.conjTranspose_conjTranspose, ← heq, hmul]
  exact ⟨fun v ↦ hmat (k.1 v) (hk.1 v), fun v ↦ hmat (k.2 v) (hk.2 v)⟩

private theorem continuous_archHermAct_inv_joint :
    Continuous (fun p : ArchProd F₀ N × ArchHermSpace F₀ N ↦ archHermAct p.1⁻¹ p.2) := by
  have hinv : Continuous (fun p : ArchProd F₀ N × ArchHermSpace F₀ N ↦ p.1⁻¹) :=
    continuous_fst.inv
  refine Continuous.prodMk (continuous_pi fun w ↦ Continuous.subtype_mk ?_ _)
    (continuous_pi fun w ↦ Continuous.subtype_mk ?_ _)
  · exact (((continuous_subtype_val.comp ((continuous_apply w).comp
      (continuous_fst.comp hinv))).mul (continuous_subtype_val.comp
        ((continuous_apply w).comp (continuous_fst.comp continuous_snd)))).mul
      (continuous_star.comp (continuous_subtype_val.comp ((continuous_apply w).comp
        (continuous_fst.comp hinv)))))
  · exact (((continuous_subtype_val.comp ((continuous_apply w).comp
      (continuous_snd.comp hinv))).mul (continuous_subtype_val.comp
        ((continuous_apply w).comp (continuous_snd.comp continuous_snd)))).mul
      (continuous_star.comp (continuous_subtype_val.comp ((continuous_apply w).comp
        (continuous_snd.comp hinv)))))

private theorem continuousOn_projSLAmb (hN : 1 ≤ N) :
    ContinuousOn (fun P : ArchHermSpace F₀ N ↦ projSLAmb hN P) (archPosConeOpens F₀ N) := by
  have hc : Continuous (fun P : ArchPosCone F₀ N ↦ projSL hN P) := by
    refine Continuous.prodMk
      (continuous_pi fun w ↦
        Continuous.subtype_mk (p := fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.det = 1) ?_ _)
      (continuous_pi fun w ↦
        Continuous.subtype_mk (p := fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.det = 1) ?_ _)
    · exact ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℝ) (1 / 2 : ℝ)
        (k := ∞)).restrict_scalars ℝ).continuousOn.comp_continuous
        ((contDiffOn_matPiNorm (N := N) (𝕜 := ℝ)).continuousOn.comp_continuous
          (((CartanCoframe.selfAdjointValL ℝ N).comp
            (CartanCoframe.realPlaceProj w)).continuous.comp continuous_subtype_val)
          fun P ↦ cone_posDef_real P w)
        fun P ↦ matPiNorm_posDef (cone_posDef_real P w)
    · exact ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℂ) (1 / 2 : ℝ)
        (k := ∞)).restrict_scalars ℝ).continuousOn.comp_continuous
        ((contDiffOn_matPiNorm (N := N) (𝕜 := ℂ)).continuousOn.comp_continuous
          (((CartanCoframe.selfAdjointValL ℂ N).comp
            (CartanCoframe.cpxPlaceProj w)).continuous.comp continuous_subtype_val)
          fun P ↦ cone_posDef_cpx P w)
        fun P ↦ matPiNorm_posDef (cone_posDef_cpx P w)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (hc.congr fun P ↦ (projSLAmb_eq hN P).symm)

private def archHermActEucl (h : ArchProd F₀ N) :
    EuclideanSpace ℝ (Fin (archHermDim F₀ N)) ≃L[ℝ] EuclideanSpace ℝ (Fin (archHermDim F₀ N)) :=
  let e := archHermEquivEucl F₀ N
  (e.symm.trans ((LinearEquiv.ofLinearMap (archHermAct h).toLinearMap
    (archHermAct h⁻¹).toLinearMap
    (LinearMap.ext fun H ↦ by
      change archHermAct h (archHermAct h⁻¹ H) = H
      rw [← archHermAct_mul, mul_inv_cancel, archHermAct_one])
    (LinearMap.ext fun H ↦ by
      change archHermAct h⁻¹ (archHermAct h H) = H
      rw [← archHermAct_mul, inv_mul_cancel, archHermAct_one])).toContinuousLinearEquiv)).trans e

private theorem archHermActEucl_apply (h : ArchProd F₀ N)
    (u : EuclideanSpace ℝ (Fin (archHermDim F₀ N))) :
    archHermActEucl h u =
      archHermEquivEucl F₀ N (archHermAct h ((archHermEquivEucl F₀ N).symm u)) :=
  rfl

private theorem continuous_det_archHermActEucl :
    Continuous (fun h : ArchProd F₀ N ↦
      LinearMap.det (archHermActEucl (F₀ := F₀) (N := N) h :
        EuclideanSpace ℝ (Fin (archHermDim F₀ N)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (archHermDim F₀ N)))) := by
  let e := archHermEquivEucl F₀ N
  let D := archHermDim F₀ N
  let b := (EuclideanSpace.basisFun (Fin D) ℝ).toBasis
  have hmat_c : Continuous (fun h : ArchProd F₀ N ↦
      LinearMap.toMatrix b b
        (archHermActEucl (F₀ := F₀) (N := N) h :
          EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hent : (fun h : ArchProd F₀ N ↦
        LinearMap.toMatrix b b
          (archHermActEucl (F₀ := F₀) (N := N) h :
            EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) i j) =
        fun h ↦ (e (archHermAct h (e.symm (b j)))).ofLp i := funext fun h ↦ by
      rw [LinearMap.toMatrix_apply]
      change (b.repr (archHermActEucl h (b j))) i = _
      rw [archHermActEucl_apply]
      simp [b, e]
    rw [hent]
    exact (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i).comp
      (e.continuous.comp (continuous_archHermAct_apply (e.symm (b j))))
  exact (continuous_iff_continuousAt.mpr fun _ ↦
    (contDiff_det_real (N := D)).continuous.continuousAt).comp hmat_c |>.congr fun h ↦
      LinearMap.det_toMatrix b _

private theorem lintegral_projSL_lower_bound (hN : 1 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure]
    {U_G : Set (ArchProd F₀ N)} (hU_c : IsCompact U_G)
    {K : Set (ArchHermSpace F₀ N)} (hK : IsCompact K)
    (hK_sub : K ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    {M_det : ℝ}
    (hdet_le : ∀ h ∈ U_G, |LinearMap.det (archHermActEucl (F₀ := F₀) (N := N) h :
      EuclideanSpace ℝ (Fin (archHermDim F₀ N)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (archHermDim F₀ N)))| ≤ M_det)
    {F : ArchProd F₀ N → ℝ} (hF_c : Continuous F) :
    let e := archHermEquivEucl F₀ N
    let K_plus : Set (ArchHermSpace F₀ N) :=
      (fun p : ArchProd F₀ N × ArchHermSpace F₀ N ↦ archHermAct p.1⁻¹ p.2) '' (U_G ×ˢ K)
    ENNReal.ofReal (μ.real U_G * M_det⁻¹) *
      ∫⁻ w in e '' K, ENNReal.ofReal (F (projSLAmb hN (e.symm w))) ∂volume ≤
      ∫⁻ h in U_G, ∫⁻ u in e '' K_plus,
        ENNReal.ofReal (F (projSLAmb hN (e.symm (archHermActEucl h u)))) ∂volume ∂μ := by
  intro e K_plus
  let D := archHermDim F₀ N
  let E := e '' K
  let E_plus := e '' K_plus
  have hU_m : MeasurableSet U_G := hU_c.isClosed.measurableSet
  have hKp_c : IsCompact K_plus :=
    (hU_c.prod hK).image continuous_archHermAct_inv_joint
  have hE_m : MeasurableSet E := (hK.image e.continuous).isClosed.measurableSet
  have hEp_m : MeasurableSet E_plus := (hKp_c.image e.continuous).isClosed.measurableSet
  let g : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ :=
    fun w ↦ E.indicator (fun w ↦ ENNReal.ofReal (F (projSLAmb hN (e.symm w)))) w
  have hg_m : Measurable g :=
    measurable_indicator_ofReal_of_continuousOn hE_m
      (hF_c.comp_continuousOn ((continuousOn_projSLAmb hN).comp e.symm.continuous.continuousOn
        fun w hw ↦ by
          obtain ⟨x, hx, hxw⟩ := hw
          rw [← hxw, ContinuousLinearEquiv.symm_apply_apply]; exact hK_sub hx))
  have hlower_h : ∀ h ∈ U_G,
      ENNReal.ofReal M_det⁻¹ *
        ∫⁻ w in E, ENNReal.ofReal (F (projSLAmb hN (e.symm w))) ∂volume ≤
        ∫⁻ u in E_plus,
          ENNReal.ofReal (F (projSLAmb hN (e.symm (archHermActEucl h u)))) ∂volume := by
    intro h hh
    let Lh := archHermActEucl (F₀ := F₀) (N := N) h
    have hdet_ne : LinearMap.det (Lh : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _) ≠ 0 :=
      (LinearEquiv.isUnit_det' Lh.toLinearEquiv).ne_zero
    have hdet_pos : 0 < |LinearMap.det (Lh : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _)| :=
      abs_pos.mpr hdet_ne
    have hinv_ge : M_det⁻¹ ≤ |(LinearMap.det (Lh : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| := by
      rw [abs_inv]; exact inv_anti₀ hdet_pos (hdet_le h hh)
    have hsub : E ⊆ Lh '' E_plus := by
      rintro w ⟨x, hxK, rfl⟩
      refine ⟨e (archHermAct h⁻¹ x), ⟨archHermAct h⁻¹ x, ⟨(h, x), ⟨hh, hxK⟩, rfl⟩, rfl⟩, ?_⟩
      rw [show Lh (e (archHermAct h⁻¹ x)) = e (archHermAct h (e.symm (e (archHermAct h⁻¹ x)))) from
        archHermActEucl_apply h _, ContinuousLinearEquiv.symm_apply_apply,
        ← archHermAct_mul, mul_inv_cancel, archHermAct_one]
    have hmap : Measure.map (⇑Lh) (volume : Measure (EuclideanSpace ℝ (Fin D))) =
        ENNReal.ofReal |(LinearMap.det (Lh : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ (Fin D))) hdet_ne
    have hch : ∫⁻ u in E_plus, g (Lh u) ∂volume =
        ENNReal.ofReal |(LinearMap.det (Lh : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| *
          ∫⁻ w in E, ENNReal.ofReal (F (projSLAmb hN (e.symm w))) ∂volume := by
      have h1 : ∀ u, E_plus.indicator (fun u ↦ g (Lh u)) u = g (Lh u) := fun u ↦ by
        by_cases hu : u ∈ E_plus
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu]; symm
          refine Set.indicator_of_notMem (fun hmem ↦ hu ?_) _
          obtain ⟨u', hu', heq⟩ := hsub hmem
          rwa [Lh.injective heq] at hu'
      rw [← lintegral_indicator hEp_m, lintegral_congr h1,
        ← lintegral_map hg_m Lh.continuous.measurable, hmap, lintegral_smul_measure,
        lintegral_indicator hE_m]; rfl
    calc ENNReal.ofReal M_det⁻¹ *
            ∫⁻ w in E, ENNReal.ofReal (F (projSLAmb hN (e.symm w))) ∂volume
        ≤ ENNReal.ofReal |(LinearMap.det (Lh : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _))⁻¹| *
            ∫⁻ w in E, ENNReal.ofReal (F (projSLAmb hN (e.symm w))) ∂volume :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hinv_ge) zero_le
      _ = ∫⁻ u in E_plus, g (Lh u) ∂volume := hch.symm
      _ ≤ ∫⁻ u in E_plus, ENNReal.ofReal (F (projSLAmb hN (e.symm (Lh u)))) ∂volume :=
          setLIntegral_mono' hEp_m fun u _ ↦ by by_cases hm : Lh u ∈ E <;> simp [g, hm]
  have h1 := setLIntegral_mono' (μ := μ) hU_m hlower_h
  rw [setLIntegral_const, show μ U_G = ENNReal.ofReal (μ.real U_G) from
    (ENNReal.ofReal_toReal hU_c.measure_lt_top.ne).symm, mul_comm _ (ENNReal.ofReal (μ.real U_G)),
    ← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ μ.real U_G from ENNReal.toReal_nonneg)] at h1
  exact h1

private theorem lintegral_projSL_upper_bound (hN : 1 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] [μ.InnerRegular] (C : CongCover F₀ N)
    {U_G : Set (ArchProd F₀ N)} (hU_c : IsCompact U_G)
    {K_plus : Set (ArchHermSpace F₀ N)} (hKp_c : IsCompact K_plus)
    (hKp_sub : K_plus ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    {M_Δ : ℝ≥0} {M_card : ℕ}
    (hM_Δ : ∀ g ∈ projSLAmb hN '' K_plus, Measure.modularCharacterFun g ≤ M_Δ)
    (hM_card : ∀ (g : ArchProd F₀ N → ℝ≥0∞), Measurable g →
      (∀ (γ : congElem F₀ N) (x : ArchProd F₀ N), g (congEmbed F₀ N γ * x) = g x) →
      ∫⁻ x in U_G * (projSLAmb hN '' K_plus), g x ∂μ ≤
        (M_card : ℝ≥0∞) * ∫⁻ q in C.fundDom, g q ∂μ)
    {F : ArchProd F₀ N → ℝ} (hF_c : Continuous F)
    (hF_cong : ∀ (γ : congElem F₀ N) (g : ArchProd F₀ N), F (congEmbed F₀ N γ * g) = F g) :
    let e := archHermEquivEucl F₀ N
    let E_plus := e '' K_plus
    ∫⁻ h in U_G, ∫⁻ u in E_plus,
        ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂volume ∂μ ≤
      ENNReal.ofReal (volume.real E_plus * (M_Δ : ℝ) * (M_card : ℝ)) *
        ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ := by
  intro e E_plus
  let D := archHermDim F₀ N
  have hU_m : MeasurableSet U_G := hU_c.isClosed.measurableSet
  have hEp_c : IsCompact E_plus := hKp_c.image e.continuous
  have hEp_m : MeasurableSet E_plus := hEp_c.isClosed.measurableSet
  have hproj_cont : ContinuousOn (projSLAmb (F₀ := F₀) hN) K_plus :=
    (continuousOn_projSLAmb hN).mono hKp_sub
  let K_SL : Set (ArchProd F₀ N) := projSLAmb hN '' K_plus
  have hKSL_c : IsCompact K_SL := hKp_c.image_of_continuousOn hproj_cont
  have hUGKSL_c : IsCompact (U_G * K_SL) := hU_c.mul hKSL_c
  have hm_prod : Measurable (fun p : ArchProd F₀ N × EuclideanSpace ℝ (Fin D) ↦
      E_plus.indicator (fun u ↦ ENNReal.ofReal (F (p.1 * projSLAmb hN (e.symm u)))) p.2) := by
    have hcont_p : ContinuousOn (fun p : ArchProd F₀ N × EuclideanSpace ℝ (Fin D) ↦
        F (p.1 * projSLAmb hN (e.symm p.2))) (Set.univ ×ˢ E_plus) :=
      hF_c.comp_continuousOn (continuous_fst.continuousOn.mul
        (hproj_cont.comp (e.symm.continuous.comp continuous_snd).continuousOn fun p hp ↦ by
          obtain ⟨x, hx, hxp⟩ := hp.2
          rw [← hxp, ContinuousLinearEquiv.symm_apply_apply]; exact hx))
    have hmeas_p : Measurable ((Set.univ ×ˢ E_plus).indicator fun p :
        ArchProd F₀ N × EuclideanSpace ℝ (Fin D) ↦
          ENNReal.ofReal (F (p.1 * projSLAmb hN (e.symm p.2)))) :=
      measurable_indicator_ofReal_of_continuousOn (MeasurableSet.univ.prod hEp_m) hcont_p
    have heq : (fun p : ArchProd F₀ N × EuclideanSpace ℝ (Fin D) ↦
          E_plus.indicator (fun u ↦ ENNReal.ofReal (F (p.1 * projSLAmb hN (e.symm u)))) p.2) =
        (Set.univ ×ˢ E_plus).indicator
          (fun p ↦ ENNReal.ofReal (F (p.1 * projSLAmb hN (e.symm p.2)))) :=
      funext fun p ↦ by by_cases hp : p.2 ∈ E_plus <;> simp [hp]
    rw [heq]; exact hmeas_p
  have hswap : ∫⁻ h in U_G, ∫⁻ u in E_plus,
        ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂volume ∂μ =
      ∫⁻ u in E_plus, ∫⁻ h in U_G,
        ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂μ ∂volume := by
    have h1 : ∀ h, ∫⁻ u in E_plus, ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂volume =
        ∫⁻ u, E_plus.indicator (fun u ↦ ENNReal.ofReal (F (h * projSLAmb hN (e.symm u)))) u
          ∂volume := fun _ ↦ (lintegral_indicator hEp_m _).symm
    simp_rw [h1]
    rw [lintegral_lintegral_swap hm_prod.aemeasurable, ← lintegral_indicator hEp_m]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ E_plus <;> simp [hu]
  rw [hswap]
  have hinner : ∀ u ∈ E_plus,
      ∫⁻ h in U_G, ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂μ ≤
        ((M_Δ : ℝ≥0∞) * (M_card : ℝ≥0∞)) * ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ := by
    intro u ⟨x, hxKp, hxu⟩
    let g₀ := projSLAmb hN (e.symm u)
    have hg₀_mem : g₀ ∈ K_SL := by
      refine ⟨x, hxKp, ?_⟩; dsimp only [g₀]; rw [← hxu, ContinuousLinearEquiv.symm_apply_apply]
    let ψ : ArchProd F₀ N → ℝ≥0∞ := (U_G * K_SL).indicator fun y ↦ ENNReal.ofReal (F y)
    have hψ_m : Measurable ψ :=
      hF_c.measurable.ennreal_ofReal.indicator hUGKSL_c.isClosed.measurableSet
    calc ∫⁻ h in U_G, ENNReal.ofReal (F (h * g₀)) ∂μ
        = ∫⁻ h, U_G.indicator (fun h ↦ ENNReal.ofReal (F (h * g₀))) h ∂μ :=
          (lintegral_indicator hU_m _).symm
      _ ≤ ∫⁻ h, ψ (h * g₀) ∂μ := lintegral_mono fun h ↦ by
          by_cases hh : h ∈ U_G
          · simp [hh, ψ, Set.mul_mem_mul hh hg₀_mem]
          · simp [hh]
      _ = ∫⁻ y, ψ y ∂(Measure.map (· * g₀) μ) :=
          (lintegral_map hψ_m (measurable_mul_const g₀)).symm
      _ = (Measure.modularCharacterFun g₀ : ℝ≥0∞) * ∫⁻ y, ψ y ∂μ := by
          rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ g₀, lintegral_smul_measure]; rfl
      _ ≤ (M_Δ : ℝ≥0∞) * ∫⁻ y in U_G * K_SL, ENNReal.ofReal (F y) ∂μ := by
          rw [lintegral_indicator hUGKSL_c.isClosed.measurableSet]
          exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (hM_Δ g₀ hg₀_mem)) zero_le
      _ ≤ (M_Δ : ℝ≥0∞) * ((M_card : ℝ≥0∞) * ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ) :=
          mul_le_mul_of_nonneg_left (hM_card (fun y ↦ ENNReal.ofReal (F y))
            hF_c.measurable.ennreal_ofReal
            fun γ y ↦ congrArg ENNReal.ofReal (hF_cong γ y)) zero_le
      _ = ((M_Δ : ℝ≥0∞) * (M_card : ℝ≥0∞)) * ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ := by
          rw [mul_assoc]
  calc ∫⁻ u in E_plus, ∫⁻ h in U_G, ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂μ ∂volume
      ≤ ∫⁻ _u in E_plus, ((M_Δ : ℝ≥0∞) * (M_card : ℝ≥0∞)) *
          ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ ∂volume := setLIntegral_mono' hEp_m hinner
    _ = ENNReal.ofReal (volume.real E_plus * (M_Δ : ℝ) * (M_card : ℝ)) *
          ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ := by
        rw [setLIntegral_const, show volume E_plus = ENNReal.ofReal (volume.real E_plus) from
          (ENNReal.ofReal_toReal hEp_c.measure_lt_top.ne).symm, mul_comm _ (ENNReal.ofReal _),
          ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul M_Δ.coe_nonneg,
          ← ENNReal.ofReal_mul (show 0 ≤ volume.real E_plus from ENNReal.toReal_nonneg),
          mul_assoc]

/-- **Zero-Jacobian `U_G` Fubini Bound**: for every compact `K ⊂ archPosConeOpens F₀ N`, the
Euclidean `L¹` integral of `F ∘ projSLAmb` on `e '' K` is controlled by the Haar `L¹` integral of
`F` on `C.fundDom` for every continuous left-`congElem`-invariant right-`K_∞`-invariant `F ≥ 0`
(`\label{thm:br-abt-fubini}`). -/
theorem lintegral_projSL_le_fundDom (hN : 1 ≤ N)
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    (K : Set (ArchHermSpace F₀ N)) (hK : IsCompact K)
    (hK_sub : K ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    ∃ C_K > 0, ∀ (F : ArchProd F₀ N → ℝ), Continuous F → (∀ g, 0 ≤ F g) →
      (∀ (γ : congElem F₀ N) (g : ArchProd F₀ N), F (congEmbed F₀ N γ * g) = F g) →
      (∀ (g k : ArchProd F₀ N), IsUnitaryArch k → F (g * k) = F g) →
      ∫⁻ w in (archHermEquivEucl F₀ N) '' K,
        ENNReal.ofReal (F (projSLAmb hN ((archHermEquivEucl F₀ N).symm w))) ∂volume ≤
        ENNReal.ofReal C_K * ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℝ) := locCompact_sl ℝ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℝ) := secCount_sl ℝ N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) ℂ) := locCompact_sl ℂ N
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) ℂ) := secCount_sl ℂ N
  have _ : μ.InnerRegular := inferInstance
  let e := archHermEquivEucl F₀ N
  let D := archHermDim F₀ N
  obtain ⟨U_G, hU_c, hU_nhds⟩ := exists_compact_mem_nhds (1 : ArchProd F₀ N)
  have hU_m : MeasurableSet U_G := hU_c.isClosed.measurableSet
  have hU_pos : 0 < μ.real U_G := by
    obtain ⟨V, hVU, hV_open, h1V⟩ := _root_.mem_nhds_iff.mp hU_nhds
    have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨1, h1V⟩
    exact ENNReal.toReal_pos (lt_of_lt_of_le hV_pos (measure_mono hVU)).ne' hU_c.measure_lt_top.ne
  let K_plus : Set (ArchHermSpace F₀ N) :=
    (fun p : ArchProd F₀ N × ArchHermSpace F₀ N ↦ archHermAct p.1⁻¹ p.2) '' (U_G ×ˢ K)
  have hKp_c : IsCompact K_plus :=
    (hU_c.prod hK).image continuous_archHermAct_inv_joint
  have hKp_sub : K_plus ⊆ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
    rintro _ ⟨⟨h, x⟩, ⟨_, hxK⟩, rfl⟩; exact (archConeAct h⁻¹ ⟨x, hK_sub hxK⟩).2
  let E_plus : Set (EuclideanSpace ℝ (Fin D)) := e '' K_plus
  have hEp_m : MeasurableSet E_plus := (hKp_c.image e.continuous).isClosed.measurableSet
  obtain ⟨Md, hMd⟩ := hU_c.exists_bound_of_continuousOn continuous_det_archHermActEucl.continuousOn
  let M_det : ℝ := max Md 0 + 1
  have hMdet_pos : 0 < M_det := by have : 0 ≤ max Md 0 := le_max_right _ _; linarith
  have hdet_le : ∀ h ∈ U_G,
      |LinearMap.det (archHermActEucl (F₀ := F₀) (N := N) h :
        EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))| ≤ M_det := fun h hh ↦ by
    have h1 : |LinearMap.det (archHermActEucl (F₀ := F₀) (N := N) h :
        EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))| ≤ Md := by
      simpa [Real.norm_eq_abs] using hMd h hh
    exact (h1.trans (le_max_left _ _)).trans (by dsimp only [M_det]; linarith)
  have hproj_cont : ContinuousOn (projSLAmb (F₀ := F₀) hN) K_plus :=
    (continuousOn_projSLAmb hN).mono hKp_sub
  let K_SL : Set (ArchProd F₀ N) := projSLAmb hN '' K_plus
  have hKSL_c : IsCompact K_SL := hKp_c.image_of_continuousOn hproj_cont
  have hUGKSL_c : IsCompact (U_G * K_SL) := hU_c.mul hKSL_c
  obtain ⟨M_Δ, hM_Δ⟩ := modularCharacterFun_le_on_compact μ K_SL hKSL_c
  obtain ⟨M_card, hM_card⟩ := lintegral_compact_le_card_fundDom μ C (U_G * K_SL) hUGKSL_c
  let C_K : ℝ := M_det * (μ.real U_G)⁻¹ * volume.real E_plus * (M_Δ : ℝ) * (M_card : ℝ) + 1
  have hCK_pos : 0 < C_K := by
    have : 0 ≤ volume.real E_plus := ENNReal.toReal_nonneg
    have : 0 ≤ (M_Δ : ℝ) := M_Δ.coe_nonneg
    positivity
  refine ⟨C_K, hCK_pos, fun F hF_c _ hF_cong hF_K ↦ ?_⟩
  let I_dbl : ℝ≥0∞ := ∫⁻ h in U_G, ∫⁻ u in E_plus,
    ENNReal.ofReal (F (projSLAmb hN (e.symm (archHermActEucl h u)))) ∂volume ∂μ
  have hlower : ENNReal.ofReal (μ.real U_G * M_det⁻¹) *
        ∫⁻ w in e '' K, ENNReal.ofReal (F (projSLAmb hN (e.symm w))) ∂volume ≤ I_dbl :=
    lintegral_projSL_lower_bound hN μ hU_c hK hK_sub hdet_le hF_c
  have hproj_eq : ∀ h ∈ U_G, ∀ u ∈ E_plus,
      F (projSLAmb hN (e.symm (archHermActEucl h u))) = F (h * projSLAmb hN (e.symm u)) := by
    intro h _ u ⟨x, hxKp, hxu⟩
    have hx_open : x ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := hKp_sub hxKp
    let P : ArchPosCone F₀ N := ⟨x, hx_open⟩
    have heu : e.symm u = P.1 := by rw [← hxu, ContinuousLinearEquiv.symm_apply_apply]
    have hLu : e.symm (archHermActEucl h u) = (archConeAct h P).1 := by
      rw [archHermActEucl_apply, ContinuousLinearEquiv.symm_apply_apply, heu]; rfl
    rw [hLu, heu, projSLAmb_eq hN (archConeAct h P), projSLAmb_eq hN P, projSL_archConeAct hN h P]
    exact hF_K _ _ (isUnitaryArch_inv (polarFactor_isUnitary hN h P))
  have hupper : I_dbl ≤
      ENNReal.ofReal (volume.real E_plus * (M_Δ : ℝ) * (M_card : ℝ)) *
        ∫⁻ q in C.fundDom, ENNReal.ofReal (F q) ∂μ := by
    have hI_eq : I_dbl = ∫⁻ h in U_G, ∫⁻ u in E_plus,
        ENNReal.ofReal (F (h * projSLAmb hN (e.symm u))) ∂volume ∂μ :=
      setLIntegral_congr_fun hU_m fun h hh ↦ setLIntegral_congr_fun hEp_m fun u hu ↦
        congrArg ENNReal.ofReal (hproj_eq h hh u hu)
    rw [hI_eq]
    exact lintegral_projSL_upper_bound hN μ C hU_c hKp_c hKp_sub hM_Δ hM_card hF_c hF_cong
  have hcomb := hlower.trans hupper
  have hmul_inv := mul_le_mul_of_nonneg_left hcomb (zero_le : 0 ≤ ENNReal.ofReal (M_det *
    (μ.real U_G)⁻¹))
  have hcancel : ENNReal.ofReal (M_det * (μ.real U_G)⁻¹) * ENNReal.ofReal (μ.real U_G * M_det⁻¹) =
      1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h1 : M_det * (μ.real U_G)⁻¹ * (μ.real U_G * M_det⁻¹) = 1 := by
      field_simp [hMdet_pos.ne', hU_pos.ne']
    rw [h1, ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ M_det * (μ.real U_G)⁻¹)] at hmul_inv
  refine hmul_inv.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have : M_det * (μ.real U_G)⁻¹ * (volume.real E_plus * (M_Δ : ℝ) * (M_card : ℝ)) =
      M_det * (μ.real U_G)⁻¹ * volume.real E_plus * (M_Δ : ℝ) * (M_card : ℝ) := by ring
  dsimp only [C_K]; linarith

/-- **`L²`-Continuity of the Averaged Bott–Tu Čech Cochain Functional**:
for every `T : Fin (m + 2) → VoronoiFace F₀ N`, there is a constant `C_T > 0` such that
`|btConstAvg (piNormFormAmb β) T| ≤ C_T * ‖frameEvalProd μ C β hmem‖` for every closed `C¹`
`congElem`-invariant ambient `(m + 1)`-form `β` with `L²` frame components
(`\label{thm:br-abt-l2}`). -/
theorem btConstAvg_abs_le_l2 (hN : 12 ≤ N) {m : ℕ}
    [MeasurableSpace (ArchProd F₀ N)] [BorelSpace (ArchProd F₀ N)]
    (μ : Measure (ArchProd F₀ N)) [μ.IsHaarMeasure] (C : CongCover F₀ N)
    (T : Fin (m + 2) → VoronoiFace F₀ N) :
    ∃ C_T > 0, ∀ (β : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ),
      ContDiffOn ℝ 1 β (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
      (∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv β y = 0) →
      (∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
        (β (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
          (archHermAct (archEmbed F₀ N γ.1.1)) = β P.1) →
      ∀ (hmem : ∀ I : Fin (m + 1) → ProdSymIdx F₀ N,
        MemLp (frameEvalProdFun β I) 2 (μ.restrict C.fundDom)),
      |btConstAvg (piNormFormAmb β) T| ≤ C_T * ‖frameEvalProd μ C β hmem‖ := by
  have hN1 : 1 ≤ N := by omega
  let ν := μ.restrict C.fundDom
  have hfin_fund : μ C.fundDom < ⊤ := haar_cong_fund hN μ C
  have _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fund⟩
  obtain ⟨K_T, C₁, hKT_c, hKT_sub, hC₁_pos, hbd₁⟩ := btConstAvg_abs_le_lintegral hN1 T
  obtain ⟨C₂, hC₂_pos, hbd₂⟩ :=
    norm_piNormFormAmb_le_frameVecNorm hN1 (d := m + 1) K_T hKT_c hKT_sub
  obtain ⟨C₃, hC₃_pos, hbd₃⟩ := lintegral_projSL_le_fundDom hN1 μ C K_T hKT_c hKT_sub
  let C_tot : ℝ := C₁ * C₂ * C₃ * Real.sqrt (μ.real C.fundDom) + 1
  have hCtot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot_pos, fun β hβ_cd hβ_cl hβ_inv hmem ↦ ?_⟩
  let ω₀ := piNormFormAmb β
  have hω_cd : ContDiffOn ℝ 1 ω₀ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
    have hβ_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (fun P : ArchPosCone F₀ N ↦ β P.1) :=
      (isSmoothForm_opens_iff (ω₀ := β) (fun _ ↦ rfl)).mpr hβ_cd
    have hsm := isSmoothForm_piNormForm hN1 hβ_sm
    exact (isSmoothForm_opens_iff (ω₀ := ω₀) (fun P ↦ piNormForm_eq_amb hN1 (fun _ ↦ rfl) P)).mp hsm
  have hω_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀ y = 0 :=
    fun y hy ↦ by
      have hβ_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (fun P : ArchPosCone F₀ N ↦ β P.1) :=
        (isSmoothForm_opens_iff (ω₀ := β) (fun _ ↦ rfl)).mpr hβ_cd
      have hβ_mcl : mextDeriv (I := 𝓘(ℝ, ArchHermSpace F₀ N))
          (fun P : ArchPosCone F₀ N ↦ β P.1) = 0 := by
        funext P; rw [mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) P, hβ_cl P.1 P.2]; rfl
      have hpi_mcl : mextDeriv (piNormForm hN1 (fun P : ArchPosCone F₀ N ↦ β P.1)) = 0 :=
        hβ_sm.mextDeriv_mpullback_eq_zero hβ_mcl
          ((CartanCoframe.contMDiff_piNorm hN1).of_le (by simp))
      have h1 := mextDeriv_opens_eq_extDeriv (ω₀ := ω₀)
        (show ∀ P : ArchPosCone F₀ N,
          piNormForm hN1 (fun Q : ArchPosCone F₀ N ↦ β Q.1) P = ω₀ P.1 from
            fun P ↦ piNormForm_eq_amb hN1 (fun _ ↦ rfl) P) ⟨y, hy⟩
      let P0 : ArchPosCone F₀ N := ⟨y, hy⟩
      have hcl_pt : mextDeriv (piNormForm hN1 (fun P : ArchPosCone F₀ N ↦ β P.1)) P0 = 0 :=
        congrFun hpi_mcl P0
      ext v
      have hv := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (m + 1 + 1)]→L[ℝ] ℝ ↦ α v) h1
      let vT : Fin (m + 1 + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P0 := v
      have hv0 := congrArg (fun α : TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P0
        [⋀^Fin (m + 1 + 1)]→L[ℝ] Bundle.Trivial (ArchPosCone F₀ N) ℝ P0 ↦ (α vT : ℝ)) hcl_pt
      exact hv.symm.trans hv0
  have hω_inv : ∀ (g : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (ω₀ (congProdHermAct g y)).compContinuousLinearMap (congProdHermAct g) = ω₀ y :=
    fun g y hy ↦ piNormFormAmb_congProd_inv hN1 hβ_inv g ⟨y, hy⟩
  have hF_cont : Continuous (frameVecNorm β) := by
    change Continuous (fun q : ArchProd F₀ N ↦
      Real.sqrt (∑ I : Fin (m + 1) → ProdSymIdx F₀ N, (frameEvalProdFun β I q) ^ 2))
    refine Real.continuous_sqrt.comp ?_
    have hterm : ∀ I : Fin (m + 1) → ProdSymIdx F₀ N,
        Continuous (fun q : ArchProd F₀ N ↦ (frameEvalProdFun β I q) ^ 2) := fun I ↦
      (continuous_frameEvalProdFun hβ_cd.continuousOn I).pow 2
    classical
    induction (Finset.univ : Finset (Fin (m + 1) → ProdSymIdx F₀ N)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  have hstep1 := hbd₁ ω₀ hω_cd hω_cl hω_inv
  let e := archHermEquivEucl F₀ N
  have hE_m : MeasurableSet (e '' K_T) := (hKT_c.image e.continuous).isClosed.measurableSet
  have hstep2 : ∫⁻ w in e '' K_T, ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume ≤
      ENNReal.ofReal C₂ * ∫⁻ w in e '' K_T,
        ENNReal.ofReal (frameVecNorm β (projSLAmb hN1 (e.symm w))) ∂volume := by
    have hmeas_F : Measurable ((e '' K_T).indicator fun w ↦
        ENNReal.ofReal (frameVecNorm β (projSLAmb hN1 (e.symm w)))) :=
      measurable_indicator_ofReal_of_continuousOn hE_m
        (hF_cont.comp_continuousOn (((continuousOn_projSLAmb hN1).mono hKT_sub).comp
          e.symm.continuous.continuousOn fun w hw ↦ by
            obtain ⟨x, hx, hxw⟩ := hw
            rw [← hxw, ContinuousLinearEquiv.symm_apply_apply]; exact hx))
    have hmul_c : ENNReal.ofReal C₂ * ∫⁻ w in e '' K_T,
          ENNReal.ofReal (frameVecNorm β (projSLAmb hN1 (e.symm w))) ∂volume =
        ∫⁻ w in e '' K_T, ENNReal.ofReal C₂ *
          ENNReal.ofReal (frameVecNorm β (projSLAmb hN1 (e.symm w))) ∂volume := by
      rw [← lintegral_indicator hE_m, ← lintegral_const_mul _ hmeas_F, ← lintegral_indicator hE_m]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w ∈ e '' K_T <;> simp [hw]
    rw [hmul_c]
    refine setLIntegral_mono' hE_m fun w hw ↦ ?_
    obtain ⟨x, hxKT, hxw⟩ := hw
    have hew : e.symm w = x := by rw [← hxw, ContinuousLinearEquiv.symm_apply_apply]
    rw [hew, ← ENNReal.ofReal_mul hC₂_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx_open := hKT_sub hxKT
    rw [projSLAmb_eq hN1 ⟨x, hx_open⟩]
    exact hbd₂ β ⟨x, hx_open⟩ hxKT
  have hstep3 := hbd₃ (frameVecNorm β) hF_cont (frameVecNorm_nonneg β)
    (frameVecNorm_cong_inv hβ_inv) (frameVecNorm_right_unitary β)
  -- Cauchy–Schwarz on `C.fundDom`: `∫ F dν ≤ √(μ.real C.fundDom) * ‖frameEvalProd β‖`
  have hF_sq_int : Integrable (fun q ↦ (frameVecNorm β q) ^ 2) ν := by
    have hsq : (fun q ↦ (frameVecNorm β q) ^ 2) =
        fun q ↦ ∑ I : Fin (m + 1) → ProdSymIdx F₀ N, (frameEvalProdFun β I q) ^ 2 := funext fun q ↦
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hsq]
    classical
    induction (Finset.univ : Finset (Fin (m + 1) → ProdSymIdx F₀ N)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (hmem a).integrable_sq.add ih
  have hF_int : Integrable (frameVecNorm β) ν := by
    have hmem2 : MemLp (frameVecNorm β) 2 ν := by
      refine (memLp_two_iff_integrable_sq hF_cont.aestronglyMeasurable).mpr hF_sq_int
    exact hmem2.integrable one_le_two
  have hcs_l2 : ∫⁻ q in C.fundDom, ENNReal.ofReal (frameVecNorm β q) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (μ.real C.fundDom) * ‖frameEvalProd μ C β hmem‖) := by
    change ∫⁻ q, ENNReal.ofReal (frameVecNorm β q) ∂ν ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (.of_forall (frameVecNorm_nonneg β))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq_le : (∫ q, frameVecNorm β q ∂ν) ^ 2 ≤
        μ.real C.fundDom * ∫ q, (frameVecNorm β q) ^ 2 ∂ν := by
      have hmem_of2 : MemLp (frameVecNorm β) (ENNReal.ofReal 2) ν := by
        simpa using (memLp_two_iff_integrable_sq hF_cont.aestronglyMeasurable).mpr hF_sq_int
      have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (Real.HolderConjugate.two_two) (f := fun _ : ArchProd F₀ N ↦ (1 : ℝ)) (g := frameVecNorm β)
        (μ := ν) (.of_forall fun _ ↦ zero_le_one) (.of_forall (frameVecNorm_nonneg β))
        (memLp_const 1) hmem_of2
      simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one,
        show (1 : ℝ) / 2 = 2⁻¹ by norm_num] at h1
      have h1_sq := pow_le_pow_left₀ (integral_nonneg (frameVecNorm_nonneg β)) h1 2
      have hL_eq : ((ν.real Set.univ) ^ (2 : ℝ)⁻¹ *
          (∫ q, (frameVecNorm β q) ^ (2 : ℝ) ∂ν) ^ (2 : ℝ)⁻¹) ^ 2 =
          μ.real C.fundDom * ∫ q, (frameVecNorm β q) ^ 2 ∂ν := by
        rw [mul_pow, ← Real.rpow_natCast ((ν.real Set.univ) ^ _),
          ← Real.rpow_mul (show 0 ≤ ν.real Set.univ from ENNReal.toReal_nonneg),
          ← Real.rpow_natCast ((∫ q, _ ∂ν) ^ _), ← Real.rpow_mul
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (frameVecNorm_nonneg _ _) _)]
        have h22 : (2 : ℝ)⁻¹ * (2 : ℕ) = 1 := by norm_num
        rw [h22, Real.rpow_one, Real.rpow_one]
        have hvol : ν.real Set.univ = μ.real C.fundDom := by simp [ν, Measure.real]
        rw [hvol]
        congr 1; refine integral_congr_ae (.of_forall fun q ↦ ?_); exact Real.rpow_two _
      linarith
    have hnorm_sq : ∫ q, (frameVecNorm β q) ^ 2 ∂ν = ‖frameEvalProd μ C β hmem‖ ^ 2 := by
      have hsq : (fun q ↦ (frameVecNorm β q) ^ 2) =
          fun q ↦ ∑ I : Fin (m + 1) → ProdSymIdx F₀ N, (frameEvalProdFun β I q) ^ 2 :=
        funext fun q ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hint_sub : ∀ t : Finset (Fin (m + 1) → ProdSymIdx F₀ N),
          Integrable (fun q ↦ ∑ I ∈ t, (frameEvalProdFun β I q) ^ 2) ν := fun t ↦ by
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert b u hb iht =>
            simp_rw [Finset.sum_insert hb]; exact (hmem b).integrable_sq.add iht
      have hint_sum : ∀ s : Finset (Fin (m + 1) → ProdSymIdx F₀ N),
          ∫ q, ∑ I ∈ s, (frameEvalProdFun β I q) ^ 2 ∂ν =
            ∑ I ∈ s, ∫ q, (frameEvalProdFun β I q) ^ 2 ∂ν := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            rw [integral_add (hmem a).integrable_sq (hint_sub s), ih]
      rw [hsq, hint_sum]
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      change ∫ q, (frameEvalProdFun β I q) ^ 2 ∂ν =
        ‖(hmem I).toLp (frameEvalProdFun β I)‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      change ∫ q, (frameEvalProdFun β I q) ^ 2 ∂ν =
        ∫ q, inner ℝ ((hmem I).toLp (frameEvalProdFun β I) q)
          ((hmem I).toLp (frameEvalProdFun β I) q) ∂ν
      refine integral_congr_ae ?_
      filter_upwards [(hmem I).coeFn_toLp] with q hq
      rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq] at hsq_le
    rw [← Real.sqrt_sq (integral_nonneg (frameVecNorm_nonneg β)),
      ← Real.sqrt_sq (norm_nonneg (frameEvalProd μ C β hmem)),
      ← Real.sqrt_mul (show 0 ≤ μ.real C.fundDom from ENNReal.toReal_nonneg)]
    exact Real.sqrt_le_sqrt hsq_le
  have htot : ENNReal.ofReal |btConstAvg ω₀ T| ≤
      ENNReal.ofReal (C_tot * ‖frameEvalProd μ C β hmem‖) := by
    calc ENNReal.ofReal |btConstAvg ω₀ T|
        ≤ ENNReal.ofReal C₁ * ∫⁻ w in e '' K_T, ENNReal.ofReal ‖ω₀ (e.symm w)‖ ∂volume := hstep1
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * ∫⁻ w in e '' K_T,
            ENNReal.ofReal (frameVecNorm β (projSLAmb hN1 (e.symm w))) ∂volume) :=
          mul_le_mul_of_nonneg_left hstep2 zero_le
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * (ENNReal.ofReal C₃ *
            ∫⁻ q in C.fundDom, ENNReal.ofReal (frameVecNorm β q) ∂μ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 zero_le) zero_le
      _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * (ENNReal.ofReal C₃ *
            ENNReal.ofReal (Real.sqrt (μ.real C.fundDom) * ‖frameEvalProd μ C β hmem‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_l2 zero_le) zero_le) zero_le
      _ = ENNReal.ofReal (C₁ * C₂ * C₃ * Real.sqrt (μ.real C.fundDom) *
            ‖frameEvalProd μ C β hmem‖) := by
          rw [← ENNReal.ofReal_mul hC₃_pos.le, ← ENNReal.ofReal_mul hC₂_pos.le,
            ← ENNReal.ofReal_mul hC₁_pos.le]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C_tot * ‖frameEvalProd μ C β hmem‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C_tot]; nlinarith [norm_nonneg (frameEvalProd μ C β hmem)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

end L2Continuity

/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `btPrimitiveAvg`, `mextDeriv_btPrimitiveAvg`,
and `btConstAvg_congProd_inv` (`\label{prop:br-btl-ground}`). -/
theorem ground_bott_tu_l2 (φ : InvCartanForm ℚ 12 2) :
    let hN : (1 : ℕ) ≤ 12 := by omega
    IsSmoothForm 𝓘(ℝ, ArchHermSpace ℚ 12) 1
        (btPrimitiveAvg hN (piNormFormAmb (invSmoothFormAmb φ))) ∧
      cechDiff (btConstAvg (piNormFormAmb (invSmoothFormAmb φ))) = 0 := by
  intro hN
  have hω_cd : ContDiffOn ℝ 1 (piNormFormAmb (invSmoothFormAmb φ))
      (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)) := by
    have hsm := isSmoothForm_piNormForm hN ((invSmoothForm φ).isSmoothForm.of_le (by simp))
    exact (isSmoothForm_opens_iff (ω₀ := piNormFormAmb (invSmoothFormAmb φ))
      (fun P ↦ piNormForm_eq_amb hN (invSmoothFormAmb_eq φ) P)).mp hsm
  have hω_cl : ∀ y ∈ (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)),
      extDeriv (piNormFormAmb (invSmoothFormAmb φ)) y = 0 := fun y hy ↦ by
    have h1 := mextDeriv_opens_eq_extDeriv (ω₀ := piNormFormAmb (invSmoothFormAmb φ))
      (show ∀ P : ArchPosCone ℚ 12,
        piNormForm hN (invSmoothForm φ).1 P = piNormFormAmb (invSmoothFormAmb φ) P.1 from
          fun P ↦ piNormForm_eq_amb hN (invSmoothFormAmb_eq φ) P) ⟨y, hy⟩
    have hcl : mextDeriv (piNormForm hN (invSmoothForm φ).1) = 0 :=
      ((invSmoothForm φ).isSmoothForm.of_le (by simp)).mextDeriv_mpullback_eq_zero
        ((TauCeti.mextDerivₗ_apply 𝓘(ℝ, ArchHermSpace ℚ 12) 2 (invSmoothForm φ)).symm.trans
          (congrArg Subtype.val (mextDerivₗ_invSmoothForm_eq_zero φ)))
        ((CartanCoframe.contMDiff_piNorm hN).of_le (by simp))
    let P0 : ArchPosCone ℚ 12 := ⟨y, hy⟩
    have hcl_pt : mextDeriv (piNormForm hN (invSmoothForm φ).1) P0 = 0 := congrFun hcl P0
    ext v
    have hv := congrArg (fun α : ArchHermSpace ℚ 12 [⋀^Fin (2 + 1)]→L[ℝ] ℝ ↦ α v) h1
    let vT : Fin (2 + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace ℚ 12) P0 := v
    have hv0 := congrArg (fun α : TangentSpace 𝓘(ℝ, ArchHermSpace ℚ 12) P0
      [⋀^Fin (2 + 1)]→L[ℝ] Bundle.Trivial (ArchPosCone ℚ 12) ℝ P0 ↦ (α vT : ℝ)) hcl_pt
    exact hv.symm.trans hv0
  have hω_inv : ∀ (p : CongProdGroup ℚ 12) (y : ArchHermSpace ℚ 12),
      y ∈ (archPosConeOpens ℚ 12 : Set (ArchHermSpace ℚ 12)) →
        (piNormFormAmb (invSmoothFormAmb φ) (congProdHermAct p y)).compContinuousLinearMap
          (congProdHermAct p) = piNormFormAmb (invSmoothFormAmb φ) y := fun p y hy ↦
    piNormFormAmb_congProd_inv hN (fun γ P ↦ by
      ext v
      let vT : Fin 2 → TangentSpace 𝓘(ℝ, ArchHermSpace ℚ 12) P := v
      have hmp := congrArg
        (fun η : SmoothForm 𝓘(ℝ, ArchHermSpace ℚ 12) (ArchPosCone ℚ 12) ℝ 2 ↦ η.1 P vT)
        (mpullback_archConeAct_invSmoothForm (archEmbed ℚ 12 γ.1.1) φ)
      have hmf : ∀ i, mfderiv 𝓘(ℝ, ArchHermSpace ℚ 12) 𝓘(ℝ, ArchHermSpace ℚ 12)
          (archConeAct (archEmbed ℚ 12 γ.1.1)) P (v i) = archHermAct (archEmbed ℚ 12 γ.1.1) (v i) :=
        fun i ↦ mfderiv_openSubmanifold_apply (f := archConeAct (archEmbed ℚ 12 γ.1.1))
          (fun _ ↦ rfl) (archHermAct (archEmbed ℚ 12 γ.1.1)).hasFDerivAt (v i)
      rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply] at hmp
      simp only [vT, hmf, invSmoothFormAmb_eq] at hmp
      exact hmp) p ⟨y, hy⟩
  exact ⟨isSmoothForm_btPrimitiveAvg hN hω_cd hω_cl hω_inv, cechDiff_btConstAvg _⟩


end PaperLib.Algebra.KTheory.BorelRegulator.BottTuL2

end
