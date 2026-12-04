/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemQuotient
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.SchwartzBruhatSpace
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.WeilQuotient

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Quotient Fiber-Averaging Operator on General Schwartz–Bruhat Spaces

This module lifts elementary fiber averaging (`elemMulQuotientAverageCLM`) across the directed
system of structural pairs to construct the global continuous `ℂ`-linear quotient averaging
operator
`quotientAverageCLM : LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace (G ⧸ k)`
for any closed subgroup `k ≤ G` of a Hausdorff locally compact abelian group `G` and any Haar
measure `μk` on `k`.

## Main declarations

- `SchwartzBruhat.quotientAverageCLM`, `SchwartzBruhat.quotientAverageCLM_apply`,
  `SchwartzBruhat.quotientAverageCLM_pairIncl`
- `SchwartzBruhat.quotientAverage_integrable_fiber`
- `SchwartzBruhat.quotientAverageCLM_surjective`
- `SchwartzBruhat.quotientAverageCLM_isOpenMap`, `SchwartzBruhat.quotientAverageCLM_isQuotientMap`
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace SchwartzBruhat

section QuotientOperator

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma exists_isCompact_subset_image_of_isOpenQuotientMap {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenQuotientMap f) {K : Set Y} (hK : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ K ⊆ f '' C := by
  have hcov (y : Y) : ∃ C : Set X, IsCompact C ∧ y ∈ interior (f '' C) := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    obtain ⟨C, hC, hnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hnhds
    exact ⟨C, hC, mem_interior.mpr ⟨f '' U, Set.image_mono hUC, hf.isOpenMap U hUo, ⟨x, hxU, rfl⟩⟩⟩
  choose C hCc hCi using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ interior (f '' C y))
    (fun _ ↦ isOpen_interior) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hCi y⟩)
  refine ⟨⋃ y ∈ s, C y, s.isCompact_biUnion fun y _ ↦ hCc y, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hzs, hyz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨x, hxC, rfl⟩ := interior_subset hyz
  exact ⟨x, Set.mem_biUnion hzs hxC, rfl⟩

private def qMul {k : Subgroup G} (hk : IsClosed (k : Set G)) (P : LieStructuralPair G) :
    Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) →ₜ*
      Multiplicative (ElemLieModel (P.mapQuotient k hk).modelN
        (P.mapQuotient k hk).modelM (P.mapQuotient k hk).modelR (P.mapQuotient k hk).ModelF) :=
  let Q := P.mapQuotient k hk
  let hq : ContinuousMonoidHom
      (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup)
      (Q.openSubgroup ⧸ Q.compactSubgroup.subgroupOf Q.openSubgroup) :=
    { toMonoidHom := LieStructuralPair.quotientMapQuotientHom k P
      continuous_toFun := LieStructuralPair.continuous_quotientMapQuotientHom k P }
  let qEquiv : ContinuousMonoidHom
      (Q.openSubgroup ⧸ Q.compactSubgroup.subgroupOf Q.openSubgroup)
      (Multiplicative (ElemLieModel Q.modelN Q.modelM Q.modelR Q.ModelF)) :=
    { toMonoidHom := Q.modelEquiv.toMulEquiv.toMonoidHom
      continuous_toFun := Q.modelEquiv.continuous }
  let pEquiv : ContinuousMonoidHom
      (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF))
      (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    { toMonoidHom := P.modelEquiv.symm.toMulEquiv.toMonoidHom
      continuous_toFun := P.modelEquiv.symm.continuous }
  qEquiv.comp (hq.comp pEquiv)

private lemma qMul_apply_modelEquiv {k : Subgroup G} (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) (x : P.openSubgroup) :
    qMul hk P (P.modelEquiv (QuotientGroup.mk x)) =
      (P.mapQuotient k hk).modelEquiv
        (QuotientGroup.mk (⟨QuotientGroup.mk x.1, ⟨x.1, x.2, rfl⟩⟩ :
          (P.mapQuotient k hk).openSubgroup)) := by
  change (P.mapQuotient k hk).modelEquiv (LieStructuralPair.quotientMapQuotientHom k P
    (P.modelEquiv.symm (P.modelEquiv (QuotientGroup.mk x)))) = _
  rw [P.modelEquiv.symm_apply_apply]
  rfl

private lemma isOpenMap_qMul {k : Subgroup G} (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) :
    IsOpenMap (qMul hk P) :=
  (P.mapQuotient k hk).modelEquiv.toHomeomorph.isOpenMap.comp
    ((LieStructuralPair.isOpenMap_quotientMapQuotientHom k P).comp
      P.modelEquiv.symm.toHomeomorph.isOpenMap)

private lemma surjective_qMul {k : Subgroup G} (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) :
    Function.Surjective (qMul hk P) :=
  (P.mapQuotient k hk).modelEquiv.surjective.comp
    ((LieStructuralPair.surjective_quotientMapQuotientHom k P).comp P.modelEquiv.symm.surjective)

private def kpOpen (k : Subgroup G) (P : LieStructuralPair G) : OpenSubgroup k :=
  ⟨P.openSubgroup.subgroupOf k, P.isOpen_openSubgroup.preimage continuous_subtype_val⟩

private def projToKer {k : Subgroup G} (hk : IsClosed (k : Set G)) (P : LieStructuralPair G) :
    kpOpen k P →* (qMul hk P).toMonoidHom.ker where
  toFun h := ⟨P.modelEquiv (QuotientGroup.mk ⟨h.1.1, h.2⟩), by
    rw [MonoidHom.mem_ker]; change qMul hk P _ = 1
    rw [qMul_apply_modelEquiv hk P ⟨h.1.1, h.2⟩]
    have hq1 : QuotientGroup.mk (s := k) h.1.1 = 1 := (QuotientGroup.eq_one_iff h.1.1).mpr h.1.2
    have hsub1 : (⟨QuotientGroup.mk h.1.1, ⟨h.1.1, h.2, rfl⟩⟩ :
        (P.mapQuotient k hk).openSubgroup) = 1 := Subtype.ext hq1
    rw [hsub1, QuotientGroup.mk_one, map_one]⟩
  map_one' := by
    apply Subtype.ext; change P.modelEquiv (QuotientGroup.mk 1) = 1
    rw [QuotientGroup.mk_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    change P.modelEquiv (QuotientGroup.mk ⟨a.1.1 * b.1.1, _⟩) =
      P.modelEquiv (QuotientGroup.mk ⟨a.1.1, a.2⟩) *
        P.modelEquiv (QuotientGroup.mk ⟨b.1.1, b.2⟩)
    rw [← map_mul, ← QuotientGroup.mk_mul]; rfl

private lemma continuous_projToKer {k : Subgroup G} (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) : Continuous (projToKer hk P) :=
  (P.modelEquiv.continuous.comp
    (QuotientGroup.continuous_mk.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _

private lemma surjective_projToKer {k : Subgroup G} (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) : Function.Surjective (projToKer hk P) := by
  rintro ⟨y, hy⟩
  obtain ⟨q, hq⟩ := P.modelEquiv.surjective y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hy' : (qMul hk P) (P.modelEquiv (QuotientGroup.mk x)) = 1 := by
    rw [hq]; exact MonoidHom.mem_ker.mp hy
  rw [qMul_apply_modelEquiv] at hy'
  have hker : QuotientGroup.mk (s := P.compactSubgroup.subgroupOf P.openSubgroup) x ∈
      (LieStructuralPair.quotientMapQuotientHom k P).ker := by
    rw [MonoidHom.mem_ker]
    exact (P.mapQuotient k hk).modelEquiv.injective (hy'.trans (map_one _).symm)
  rw [LieStructuralPair.ker_quotientMapQuotientHom] at hker
  obtain ⟨z, hz_sup, hz_eq⟩ := hker
  rw [SetLike.mem_coe, Subgroup.mem_subgroupOf, Subgroup.mem_sup] at hz_sup
  obtain ⟨a, ha_k, c, hc_k', hzac⟩ := hz_sup
  have hc_P : c ∈ P.openSubgroup := P.le hc_k'
  have ha_P : a ∈ P.openSubgroup := by
    have hac : a * c ∈ P.openSubgroup := hzac ▸ z.2
    simpa [mul_assoc] using P.openSubgroup.mul_mem hac (P.openSubgroup.inv_mem hc_P)
  have ha_kp : (⟨a, ha_k⟩ : k) ∈ kpOpen k P := ha_P
  refine ⟨⟨⟨a, ha_k⟩, ha_kp⟩, Subtype.ext ?_⟩
  change P.modelEquiv (QuotientGroup.mk ⟨a, ha_P⟩) = y
  rw [← hq]
  congr 1; rw [← hz_eq]; apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  change a⁻¹ * z.1 ∈ P.compactSubgroup
  rw [← hzac]
  simpa [← mul_assoc] using hc_k'

section CompactFiber

variable [LocallyCompactSpace G]

private lemma isCompact_preimage_projToKer {k : Subgroup G} (hk : IsClosed (k : Set G))
    (P : LieStructuralPair G) {K : Set (qMul hk P).toMonoidHom.ker} (hK : IsCompact K) :
    IsCompact (projToKer hk P ⁻¹' K) := by
  let _ : T2Space (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    T2Space.of_injective_continuous Multiplicative.toAdd.injective continuous_toAdd
  have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
  let k' := P.compactSubgroup.subgroupOf P.openSubgroup
  have hk'_comp : IsCompact (k' : Set P.openSubgroup) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : (Subtype.val : P.openSubgroup → G) '' (k' : Set P.openSubgroup) =
        (P.compactSubgroup : Set G) :=
      Set.ext fun g ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hg ↦ ⟨⟨g, P.le hg⟩, hg, rfl⟩⟩
    exact himg ▸ P.isCompact_compactSubgroup
  have hK₀_comp : IsCompact (P.modelEquiv.symm '' (Subtype.val '' K)) :=
    (hK.image continuous_subtype_val).image P.modelEquiv.symm.continuous
  obtain ⟨D, hD_comp, hD_cov⟩ := exists_isCompact_subset_image_of_isOpenQuotientMap
    (QuotientGroup.isOpenQuotientMap_mk (N := k')) hK₀_comp
  let M_G : Set G := (Subtype.val : P.openSubgroup → G) '' (D * (k' : Set P.openSubgroup))
  have hM_G_comp : IsCompact M_G := (hD_comp.mul hk'_comp).image continuous_subtype_val
  have hkp_closed : IsClosed ((kpOpen k P : Set k)) :=
    (kpOpen k P).isClosed_of_isOpen (kpOpen k P).isOpen
  let incl : kpOpen k P → G := (Subtype.val : k → G) ∘ (Subtype.val : kpOpen k P → k)
  have hincl_closed : Topology.IsClosedEmbedding incl :=
    hk.isClosedEmbedding_subtypeVal.comp hkp_closed.isClosedEmbedding_subtypeVal
  have hsub : projToKer hk P ⁻¹' K ⊆ incl ⁻¹' M_G := fun h hh ↦ by
    have hmem : QuotientGroup.mk (s := k') ⟨h.1.1, (h.2 : h.1.1 ∈ P.openSubgroup)⟩ ∈
        P.modelEquiv.symm '' (Subtype.val '' K) := by
      refine ⟨(projToKer hk P h).1, ⟨projToKer hk P h, hh, rfl⟩, ?_⟩
      exact P.modelEquiv.symm_apply_apply _
    obtain ⟨d, hdD, hdq⟩ := hD_cov hmem
    have hk'm : d⁻¹ * ⟨h.1.1, (h.2 : h.1.1 ∈ P.openSubgroup)⟩ ∈ k' := QuotientGroup.eq.mp hdq
    refine ⟨d * (d⁻¹ * ⟨h.1.1, (h.2 : h.1.1 ∈ P.openSubgroup)⟩),
      ⟨d, hdD, d⁻¹ * ⟨h.1.1, (h.2 : h.1.1 ∈ P.openSubgroup)⟩, hk'm, rfl⟩, ?_⟩
    simp [incl]
  have hK_closed : IsClosed K := hK.isClosed
  exact (hincl_closed.isCompact_preimage hM_G_comp).of_isClosed_subset
    (hK_closed.preimage (continuous_projToKer hk P)) hsub

end CompactFiber

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private def kerMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) (P : LieStructuralPair G) [MeasurableSpace P.ModelF] :
    Measure (qMul hk P).toMonoidHom.ker :=
  Measure.map (projToKer hk P) (μk.comap Subtype.val)

omit [T2Space G] in
private lemma isHaarMeasure_kerMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (P : LieStructuralPair G)
    [MeasurableSpace P.ModelF] [BorelSpace P.ModelF] :
    (kerMeasure hk μk P).IsHaarMeasure := by
  let _ : BorelSpace (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) :=
    borelSpace_elemAbelianModel P.modelN P.modelM P.modelR P.ModelF
  let _ : T2Space (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    T2Space.of_injective_continuous Multiplicative.toAdd.injective continuous_toAdd
  let _ : BorelSpace (qMul hk P).toMonoidHom.ker := Subtype.borelSpace _
  let _ : LocallyCompactSpace k := hk.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : BorelSpace k := Subtype.borelSpace _
  let _ : MeasurableMul k := ContinuousMul.measurableMul
  let μKP : Measure (kpOpen k P) := μk.comap Subtype.val
  have _ : μKP.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μk (kpOpen k P)
  have hπ_cont : Continuous (projToKer hk P) := continuous_projToKer hk P
  have hπ_meas : Measurable (projToKer hk P) := hπ_cont.measurable
  have hπ_surj : Function.Surjective (projToKer hk P) := surjective_projToKer hk P
  have _ : (kerMeasure hk μk P).IsMulLeftInvariant := ⟨fun y ↦ by
    obtain ⟨h₀, rfl⟩ := hπ_surj y
    change Measure.map (projToKer hk P h₀ * ·) (Measure.map (projToKer hk P) μKP) =
      Measure.map (projToKer hk P) μKP
    have hcomm : (fun x ↦ projToKer hk P h₀ * x) ∘ (projToKer hk P) =
        (projToKer hk P) ∘ (h₀ * ·) :=
      funext fun x ↦ (map_mul (projToKer hk P) h₀ x).symm
    rw [Measure.map_map (continuous_const_mul (projToKer hk P h₀)).measurable hπ_meas, hcomm,
      ← Measure.map_map hπ_meas (continuous_const_mul h₀).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have _ : IsFiniteMeasureOnCompacts (kerMeasure hk μk P) := ⟨fun K hK ↦ by
    change (Measure.map (projToKer hk P) μKP) K < ∞
    rw [Measure.map_apply hπ_meas hK.isClosed.measurableSet]
    exact (isCompact_preimage_projToKer hk P hK).measure_lt_top⟩
  have _ : (kerMeasure hk μk P).IsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ ↦ by
    obtain ⟨h, rfl⟩ := hπ_surj y
    change (Measure.map (projToKer hk P) μKP) U ≠ 0
    rw [Measure.map_apply hπ_meas hU.measurableSet]
    exact (hU.preimage hπ_cont).measure_ne_zero μKP ⟨h, hy⟩⟩
  exact {}

private def elemQuotientOp {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (P : LieStructuralPair G) :
    ElemSchwartzPair P →L[ℂ] ElemSchwartzPair (P.mapQuotient k hk) :=
  let _ : MeasurableSpace P.ModelF := borel P.ModelF
  let _ : BorelSpace P.ModelF := ⟨rfl⟩
  let _ : (kerMeasure hk μk P).IsHaarMeasure := isHaarMeasure_kerMeasure hk μk P
  elemMulQuotientAverageCLM (qMul hk P) (isOpenMap_qMul hk P) (surjective_qMul hk P)
    (kerMeasure hk μk P)

omit [T2Space G] in
private lemma elemQuotientOp_surjective {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (P : LieStructuralPair G) :
    Function.Surjective (elemQuotientOp hk μk P) := by
  let _ : MeasurableSpace P.ModelF := borel P.ModelF
  let _ : BorelSpace P.ModelF := ⟨rfl⟩
  let _ : (kerMeasure hk μk P).IsHaarMeasure := isHaarMeasure_kerMeasure hk μk P
  exact elemMulQuotientAverageCLM_surjective (qMul hk P) (isOpenMap_qMul hk P)
    (surjective_qMul hk P) (kerMeasure hk μk P)

omit [T2Space G] in
private lemma pairEmbed_elemQuotientOp {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (P : LieStructuralPair G) (f : ElemSchwartzPair P) :
    pairEmbed (P.mapQuotient k hk) (elemQuotientOp hk μk P f) =
      quotientAverage μk (pairEmbed P f) := by
  let _ : MeasurableSpace P.ModelF := borel P.ModelF
  let _ : BorelSpace P.ModelF := ⟨rfl⟩
  let _ : BorelSpace (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) :=
    borelSpace_elemAbelianModel P.modelN P.modelM P.modelR P.ModelF
  let _ : BorelSpace (qMul hk P).toMonoidHom.ker := Subtype.borelSpace _
  let _ : LocallyCompactSpace k := hk.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : BorelSpace k := Subtype.borelSpace _
  let _ : MeasurableMul k := ContinuousMul.measurableMul
  let _ : (kerMeasure hk μk P).IsHaarMeasure := isHaarMeasure_kerMeasure hk μk P
  let μKP : Measure (kpOpen k P) := μk.comap Subtype.val
  have _ : μKP.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μk (kpOpen k P)
  ext y; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  by_cases hy : (x : G ⧸ k) ∈ (P.mapQuotient k hk).openSubgroup
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := hy
    have hq_eq : (x₀ : G ⧸ k) = (x : G ⧸ k) := hx₀_eq
    have hx₀_Q : (x₀ : G ⧸ k) ∈ (P.mapQuotient k hk).openSubgroup := ⟨x₀, hx₀, rfl⟩
    rw [← hq_eq, quotientAverage_mk, pairEmbed_apply_of_mem (P.mapQuotient k hk) _ hx₀_Q]
    have hQeq : (P.mapQuotient k hk).modelEquiv
          (QuotientGroup.mk ⟨(x₀ : G ⧸ k), hx₀_Q⟩) =
        qMul hk P (P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩)) := by
      rw [qMul_apply_modelEquiv hk P ⟨x₀, hx₀⟩]
    rw [hQeq]
    dsimp only [elemQuotientOp]
    rw [elemMulQuotientAverageCLM_apply]
    have hint_map :
        ∫ z : (qMul hk P).toMonoidHom.ker,
            f (z.1 * P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩)).toAdd
            ∂(Measure.map (projToKer hk P) μKP) =
          ∫ h : kpOpen k P,
            f ((projToKer hk P h).1 * P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩)).toAdd ∂μKP := by
      refine integral_map (continuous_projToKer hk P).measurable.aemeasurable ?_
      exact (f.continuous.comp (continuous_toAdd.comp
        (continuous_subtype_val.mul continuous_const))).aestronglyMeasurable
    rw [show kerMeasure hk μk P = Measure.map (projToKer hk P) μKP from rfl, hint_map]
    have hfun : (fun h : kpOpen k P ↦
        f ((projToKer hk P h).1 * P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩)).toAdd) =
        fun h : kpOpen k P ↦ pairEmbed P f (h.1.1 * x₀) := funext fun h ↦ by
      have hhP : h.1.1 * x₀ ∈ P.openSubgroup := P.openSubgroup.mul_mem h.2 hx₀
      have hm : (projToKer hk P h).1 * P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩) =
          P.modelEquiv (QuotientGroup.mk ⟨h.1.1 * x₀, hhP⟩) := by
        change P.modelEquiv (QuotientGroup.mk ⟨h.1.1, h.2⟩) *
          P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩) = _
        rw [← map_mul, ← QuotientGroup.mk_mul]; rfl
      rw [hm]
      exact (pairEmbed_apply_of_mem P f hhP).symm
    rw [hfun]
    have hcos := setIntegral_leftCoset_eq_comap (μ := μk)
      (H := kpOpen k P) (kpOpen k P).isOpen.measurableSet (1 : k)
      (fun h : k ↦ pairEmbed P f (h.1 * x₀))
    simp only [one_smul, one_mul] at hcos
    rw [← hcos, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro h hh_not
    refine pairEmbed_apply_of_not_mem P f fun hmem ↦ hh_not ?_
    change h.1 ∈ P.openSubgroup
    simpa [mul_assoc] using P.openSubgroup.mul_mem hmem (P.openSubgroup.inv_mem hx₀)
  · rw [pairEmbed_apply_of_not_mem (P.mapQuotient k hk) _ hy, quotientAverage_mk]
    have hzero : (fun h : k ↦ pairEmbed P f (h.1 * x)) = fun _ ↦ (0 : ℂ) := funext fun h ↦
      pairEmbed_apply_of_not_mem P f fun hmem ↦ hy ⟨h.1 * x, hmem, by
        change QuotientGroup.mk (s := k) (h.1 * x) = QuotientGroup.mk x
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul]⟩
    rw [hzero, integral_zero]

private lemma quotientAverage_mem_schwartzBruhatSubmodule {k : Subgroup G}
    (hk : IsClosed (k : Set G)) (μk : Measure k) [μk.IsHaarMeasure] (ϕ : LCASchwartzBruhatSpace G) :
    quotientAverage μk ϕ ∈ lcaSchwartzBruhatSubmodule (G ⧸ k) := by
  obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl
  refine mem_schwartzBruhatSubmodule_iff.mpr ⟨P.mapQuotient k hk, elemQuotientOp hk μk P f, ?_⟩
  exact pairEmbed_elemQuotientOp hk μk P f

private def quotientAverageLM {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] :
    LCASchwartzBruhatSpace G →ₗ[ℂ] LCASchwartzBruhatSpace (G ⧸ k) where
  toFun ϕ := ⟨quotientAverage μk ϕ, quotientAverage_mem_schwartzBruhatSubmodule hk μk ϕ⟩
  map_add' ϕ₁ ϕ₂ := by
    obtain ⟨P₁, f₁, rfl⟩ := ϕ₁.exists_pairIncl
    obtain ⟨P₂, f₂, rfl⟩ := ϕ₂.exists_pairIncl
    obtain ⟨P₃, h₁, h₂⟩ := LieStructuralPair.exists_upper_bound P₁ P₂
    let g₁ := pairTransitionCLM h₁ f₁
    let g₂ := pairTransitionCLM h₂ f₂
    have hadd_arg : pairIncl P₁ f₁ + pairIncl P₂ f₂ = pairIncl P₃ (g₁ + g₂) := by
      rw [map_add, pairIncl_transition h₁ f₁, pairIncl_transition h₂ f₂]
    have hadd_fn : (⇑(pairIncl P₁ f₁) + ⇑(pairIncl P₂ f₂) : G → ℂ) =
        ⇑(pairIncl P₃ (g₁ + g₂)) := congrArg DFunLike.coe hadd_arg
    apply LCASchwartzBruhatSpace.ext; intro y
    change quotientAverage μk (⇑(pairIncl P₁ f₁) + ⇑(pairIncl P₂ f₂)) y =
      quotientAverage μk (pairIncl P₁ f₁) y + quotientAverage μk (pairIncl P₂ f₂) y
    rw [hadd_fn]
    have hq12 := congrFun (pairEmbed_elemQuotientOp hk μk P₃ (g₁ + g₂)) y
    have hg1 : pairEmbed P₃ g₁ = pairEmbed P₁ f₁ := pairTransitionCLM_apply_pairEmbed h₁ f₁
    have hg2 : pairEmbed P₃ g₂ = pairEmbed P₂ f₂ := pairTransitionCLM_apply_pairEmbed h₂ f₂
    have hq1' := congrFun (pairEmbed_elemQuotientOp hk μk P₃ g₁) y
    have hq2' := congrFun (pairEmbed_elemQuotientOp hk μk P₃ g₂) y
    change pairEmbed (P₃.mapQuotient k hk) (elemQuotientOp hk μk P₃ (g₁ + g₂)) y =
        quotientAverage μk (pairEmbed P₃ (g₁ + g₂)) y at hq12
    rw [map_add, map_add, Pi.add_apply] at hq12
    change quotientAverage μk (pairEmbed P₃ (g₁ + g₂)) y =
      quotientAverage μk (pairEmbed P₁ f₁) y + quotientAverage μk (pairEmbed P₂ f₂) y
    rw [← hq12, hq1', hq2']
    rw [hg1, hg2]
  map_smul' c ϕ := by
    apply LCASchwartzBruhatSpace.ext; intro y
    exact quotientAverage_smul μk c ϕ y

/-- **Quotient fiber-averaging operator**
$\Phi_k : \mathcal{S}(G) \to \mathcal{S}(G / k)$ for a closed subgroup `k ≤ G` and a Haar
measure `μk` on `k`. It is continuous, `ℂ`-linear, surjective, and agrees pointwise with
`WeilQuotient.quotientAverage`. -/
def quotientAverageCLM {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] :
    LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace (G ⧸ k) :=
  LCASchwartzBruhatSpace.liftCLM (quotientAverageLM hk μk) fun P ↦ by
    have hcomp : (quotientAverageLM hk μk ∘ pairIncl P) =
        fun f ↦ pairInclCLM (P.mapQuotient k hk) (elemQuotientOp hk μk P f) := by
      funext f; apply LCASchwartzBruhatSpace.ext; intro y
      change quotientAverage μk (pairEmbed P f) y =
        pairEmbed (P.mapQuotient k hk) (elemQuotientOp hk μk P f) y
      exact (congrFun (pairEmbed_elemQuotientOp hk μk P f) y).symm
    rw [hcomp]
    exact (pairInclCLM (P.mapQuotient k hk)).continuous.comp (elemQuotientOp hk μk P).continuous

/-- Pointwise evaluation formula for `quotientAverageCLM`, matching
`WeilQuotient.quotientAverage`. -/
@[simp, grind =]
theorem quotientAverageCLM_apply {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (ϕ : LCASchwartzBruhatSpace G) (q : G ⧸ k) :
    quotientAverageCLM hk μk ϕ q = quotientAverage μk ϕ q := by
  dsimp only [quotientAverageCLM]; rw [LCASchwartzBruhatSpace.liftCLM_apply]; rfl

/-- Compatibility of `quotientAverageCLM` with `pairIncl` on structural pairs. -/
theorem quotientAverageCLM_pairIncl {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (P : LieStructuralPair G) (f : ElemSchwartzPair P) :
    ∃ g : ElemSchwartzPair (P.mapQuotient k hk),
      quotientAverageCLM hk μk (pairIncl P f) = pairIncl (P.mapQuotient k hk) g := by
  refine ⟨elemQuotientOp hk μk P f, LCASchwartzBruhatSpace.ext fun y ↦ ?_⟩
  rw [quotientAverageCLM_apply]
  exact (congrFun (pairEmbed_elemQuotientOp hk μk P f) y).symm

/-- **Everywhere fiber integrability**: for every `ϕ : LCASchwartzBruhatSpace G` and `x : G`, the
translated slice `h ↦ ϕ (h.1 * x)` is integrable on `k` against `μk`. -/
theorem quotientAverage_integrable_fiber {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] (ϕ : LCASchwartzBruhatSpace G) (x : G) :
    Integrable (fun h : k ↦ ϕ (h.1 * x)) μk := by
  have hB : BorelSpace G := inferInstance
  obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl
  let _ : LocallyCompactSpace k := hk.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : BorelSpace k := Subtype.borelSpace _
  let _ : MeasurableMul k := ContinuousMul.measurableMul
  let μKP : Measure (kpOpen k P) := μk.comap Subtype.val
  have _ : μKP.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μk (kpOpen k P)
  by_cases hx_coset : (x : G ⧸ k) ∈ (P.mapQuotient k hk).openSubgroup
  · obtain ⟨x₀, hx₀, hx₀_eq⟩ := hx_coset
    let h₀ : k := ⟨x₀⁻¹ * x, QuotientGroup.eq.mp hx₀_eq⟩
    have heq : (fun h : k ↦ pairIncl P f (h.1 * x)) =
        fun h : k ↦ pairIncl P f ((h * h₀).1 * x₀) := funext fun h ↦ by
      congr 1; change h.1 * x = (h.1 * (x₀⁻¹ * x)) * x₀
      rw [mul_comm x₀⁻¹ x, mul_assoc h.1 (x * x₀⁻¹) x₀, inv_mul_cancel_right]
    have hint0 : Integrable (fun h : k ↦ pairIncl P f (h.1 * x₀)) μk := by
      let _ : MeasurableSpace P.ModelF := borel P.ModelF
      let _ : BorelSpace P.ModelF := ⟨rfl⟩
      let _ : BorelSpace (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) :=
        borelSpace_elemAbelianModel P.modelN P.modelM P.modelR P.ModelF
      let _ : T2Space (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
        T2Space.of_injective_continuous Multiplicative.toAdd.injective continuous_toAdd
      let _ : BorelSpace (qMul hk P).toMonoidHom.ker := Subtype.borelSpace _
      let _ : (kerMeasure hk μk P).IsHaarMeasure := isHaarMeasure_kerMeasure hk μk P
      let qA := mulToAddContinuousHom (qMul hk P)
      have hmem₁ : ∀ z : (qMul hk P).toMonoidHom.ker,
          z.1.toAdd ∈ qA.toAddMonoidHom.ker := fun z ↦ by
        rw [AddMonoidHom.mem_ker]
        change (qMul hk P (Multiplicative.ofAdd z.1.toAdd)).toAdd = 0
        rw [ofAdd_toAdd, show qMul hk P z.1 = 1 from MonoidHom.mem_ker.1 z.2, toAdd_one]
      have hmem₂ : ∀ w : qA.toAddMonoidHom.ker,
          Multiplicative.ofAdd w.1 ∈ (qMul hk P).toMonoidHom.ker := fun w ↦ by
        rw [MonoidHom.mem_ker]; apply Multiplicative.toAdd.injective
        exact (AddMonoidHom.mem_ker.1 w.2).trans toAdd_one.symm
      let eH : (qMul hk P).toMonoidHom.ker ≃ₜ qA.toAddMonoidHom.ker :=
        { toFun := fun z ↦ ⟨z.1.toAdd, hmem₁ z⟩
          invFun := fun w ↦ ⟨Multiplicative.ofAdd w.1, hmem₂ w⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          continuous_toFun := (continuous_toAdd.comp continuous_subtype_val).subtype_mk hmem₁
          continuous_invFun := (continuous_ofAdd.comp continuous_subtype_val).subtype_mk hmem₂ }
      let _ : BorelSpace qA.toAddMonoidHom.ker := Subtype.borelSpace _
      let eM : (qMul hk P).toMonoidHom.ker ≃ᵐ qA.toAddMonoidHom.ker := eH.toMeasurableEquiv
      let μA : Measure qA.toAddMonoidHom.ker := Measure.map eM (kerMeasure hk μk P)
      have _ : μA.IsAddLeftInvariant := ⟨fun a ↦ by
        let _ : MeasurableAdd qA.toAddMonoidHom.ker := ContinuousAdd.measurableAdd
        let _ : MeasurableMul (qMul hk P).toMonoidHom.ker := ContinuousMul.measurableMul
        have hcomm : (a + ·) ∘ eM = eM ∘ (eM.symm a * ·) := funext fun h ↦ by
          apply Subtype.ext; change a.1 + h.1.toAdd = (Multiplicative.ofAdd a.1 * h.1).toAdd
          rw [toAdd_mul, toAdd_ofAdd]
        rw [Measure.map_map (MeasurableAdd.measurable_const_add a) eM.measurable, hcomm,
          ← Measure.map_map eM.measurable (MeasurableMul.measurable_const_mul (eM.symm a)),
          Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
      have _ : IsFiniteMeasureOnCompacts μA := ⟨fun K' hK' ↦ by
        rw [Measure.map_apply eM.measurable hK'.isClosed.measurableSet]
        exact (eH.isCompact_preimage.mpr hK').measure_lt_top⟩
      obtain ⟨_, _, hBK⟩ := uniform_kernel_weight_integrable (ker_isClosed qA) μA
      let y₀ := (P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩)).toAdd
      let M : ℕ := P.modelN + P.modelR + 2
      have hA_int : Integrable (fun w : qA.toAddMonoidHom.ker ↦ f (w.1 + y₀)) μA := by
        have hcont : Continuous (fun w : qA.toAddMonoidHom.ker ↦ f (w.1 + y₀)) :=
          f.continuous.comp (continuous_subtype_val.add continuous_const)
        refine ((hBK y₀).1.const_mul (f.cSeminorm M 0)).mono' hcont.aestronglyMeasurable
          (.of_forall fun w ↦ ?_)
        have hw_pos : 0 < elemWeight (w.1 + y₀).1 (w.1 + y₀).2.2.1 := elemWeight_pos _ _
        have hle := f.norm_apply_le_seminorm M (w.1 + y₀)
        rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hw_pos M), mul_comm]
        exact hle
      have hker_int : Integrable (fun z : (qMul hk P).toMonoidHom.ker ↦
          f (z.1 * Multiplicative.ofAdd y₀).toAdd) (kerMeasure hk μk P) := by
        have hmap_int : Integrable (fun w : qA.toAddMonoidHom.ker ↦ f (w.1 + y₀))
            (Measure.map eM (kerMeasure hk μk P)) := hA_int
        have hcomp : (fun z : (qMul hk P).toMonoidHom.ker ↦
              f (z.1 * Multiplicative.ofAdd y₀).toAdd) =
            (fun w : qA.toAddMonoidHom.ker ↦ f (w.1 + y₀)) ∘ eM := funext fun z ↦ by
          change f (z.1 * Multiplicative.ofAdd y₀).toAdd = f (z.1.toAdd + y₀)
          rw [toAdd_mul, toAdd_ofAdd]
        rw [hcomp]
        exact (integrable_map_measure hA_int.aestronglyMeasurable eM.measurable.aemeasurable).mp
          hmap_int
      have hsub_int : Integrable (fun h : kpOpen k P ↦ pairIncl P f (h.1.1 * x₀)) μKP := by
        have hfun : (fun h : kpOpen k P ↦ pairIncl P f (h.1.1 * x₀)) =
            (fun z : (qMul hk P).toMonoidHom.ker ↦ f (z.1 * Multiplicative.ofAdd y₀).toAdd) ∘
              (projToKer hk P) := funext fun h ↦ by
          have hhP : h.1.1 * x₀ ∈ P.openSubgroup := P.openSubgroup.mul_mem h.2 hx₀
          have hm : (projToKer hk P h).1 * Multiplicative.ofAdd y₀ =
              P.modelEquiv (QuotientGroup.mk ⟨h.1.1 * x₀, hhP⟩) := by
            change P.modelEquiv (QuotientGroup.mk ⟨h.1.1, h.2⟩) *
              P.modelEquiv (QuotientGroup.mk ⟨x₀, hx₀⟩) = _
            rw [← map_mul, ← QuotientGroup.mk_mul]; rfl
          rw [Function.comp_apply, hm, pairIncl_apply]
          exact pairEmbed_apply_of_mem P f hhP
        rw [hfun]
        have hcont : Continuous (fun z : (qMul hk P).toMonoidHom.ker ↦
            f (z.1 * Multiplicative.ofAdd y₀).toAdd) :=
          f.continuous.comp (continuous_toAdd.comp (continuous_subtype_val.mul continuous_const))
        exact (integrable_map_measure hcont.aestronglyMeasurable
          (continuous_projToKer hk P).measurable.aemeasurable).mp hker_int
      have hon : IntegrableOn (fun h : k ↦ pairIncl P f (h.1 * x₀)) (kpOpen k P : Set k) μk := by
        have hiff := integrableOn_leftCoset_iff_comap (μ := μk)
          (H := kpOpen k P) (kpOpen k P).isOpen.measurableSet (1 : k)
          (f := fun h : k ↦ pairIncl P f (h.1 * x₀))
        simp only [one_smul, one_mul] at hiff
        exact hiff.mpr hsub_int
      have hcompl : IntegrableOn (fun h : k ↦ pairIncl P f (h.1 * x₀))
          (kpOpen k P : Set k)ᶜ μk := by
        refine (integrableOn_zero :
          IntegrableOn (fun _ : k ↦ (0 : ℂ)) (kpOpen k P : Set k)ᶜ μk).congr_fun ?_
          (kpOpen k P).isOpen.measurableSet.compl
        intro h hh; symm
        refine pairEmbed_apply_of_not_mem P f fun hmem ↦ hh ?_
        change h.1 ∈ P.openSubgroup
        simpa [mul_assoc] using P.openSubgroup.mul_mem hmem (P.openSubgroup.inv_mem hx₀)
      rw [← integrableOn_univ]
      simpa [union_compl_self] using hon.union hcompl
    rw [heq]
    have hmp := measurePreserving_mul_right μk h₀
    exact (hmp.integrable_comp_emb (MeasurableEquiv.mulRight h₀).measurableEmbedding).mpr hint0
  · have hzero : (fun h : k ↦ pairIncl P f (h.1 * x)) = fun _ ↦ (0 : ℂ) := funext fun h ↦
      pairEmbed_apply_of_not_mem P f fun hmem ↦ hx_coset ⟨h.1 * x, hmem, by
        change QuotientGroup.mk (s := k) (h.1 * x) = QuotientGroup.mk x
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff h.1).mpr h.2, one_mul]⟩
    rw [hzero]; exact integrable_zero _ _ _

/-- **Surjectivity of `quotientAverageCLM`** onto `LCASchwartzBruhatSpace (G ⧸ k)` for any closed
subgroup `k ≤ G` of a Hausdorff LCA group (without second countability). -/
theorem quotientAverageCLM_surjective {k : Subgroup G} (hk : IsClosed (k : Set G))
    (μk : Measure k) [μk.IsHaarMeasure] :
    Function.Surjective (quotientAverageCLM hk μk) := by
  intro ψ
  obtain ⟨Q, g, rfl⟩ := ψ.exists_pairIncl
  obtain ⟨P, hQP⟩ := LieStructuralPair.exists_le_mapQuotient k hk Q
  let g' : ElemSchwartzPair (P.mapQuotient k hk) := pairTransitionCLM hQP g
  obtain ⟨f, hf⟩ := elemQuotientOp_surjective hk μk P g'
  refine ⟨pairIncl P f, LCASchwartzBruhatSpace.ext fun y ↦ ?_⟩
  rw [quotientAverageCLM_apply]
  have h1 := congrFun (pairEmbed_elemQuotientOp hk μk P f) y
  rw [hf] at h1
  change pairEmbed (P.mapQuotient k hk) (pairTransitionCLM hQP g) y = quotientAverage μk _ y at h1
  rw [pairTransitionCLM_apply_pairEmbed hQP g] at h1
  exact h1.symm

/-- **Open mapping property**: when `G` is second-countable, `quotientAverageCLM` is an open
map onto `LCASchwartzBruhatSpace (G ⧸ k)`. -/
theorem quotientAverageCLM_isOpenMap [SecondCountableTopology G] {k : Subgroup G}
    (hk : IsClosed (k : Set G)) (μk : Measure k) [μk.IsHaarMeasure] :
    IsOpenMap (quotientAverageCLM hk μk) :=
  LCASchwartzBruhatSpace.isOpenMap_of_surjective_secondCountable
    (quotientAverageCLM hk μk) (quotientAverageCLM_surjective hk μk)

/-- **Topological quotient map property**: when `G` is second-countable, `quotientAverageCLM` is
a topological quotient map onto `LCASchwartzBruhatSpace (G ⧸ k)`. -/
theorem quotientAverageCLM_isQuotientMap [SecondCountableTopology G] {k : Subgroup G}
    (hk : IsClosed (k : Set G)) (μk : Measure k) [μk.IsHaarMeasure] :
    Topology.IsQuotientMap (quotientAverageCLM hk μk) :=
  LCASchwartzBruhatSpace.isQuotientMap_of_surjective_secondCountable
    (quotientAverageCLM hk μk) (quotientAverageCLM_surjective hk μk)

end QuotientOperator

end SchwartzBruhat
