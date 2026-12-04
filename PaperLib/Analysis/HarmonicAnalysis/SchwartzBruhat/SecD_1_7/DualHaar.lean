/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.DualAnnihilator
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.SchwartzBruhatSpace
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.WeilQuotient
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemFourierInversion
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.SigmaCompact

/-!
# Dual Structural Pairs, Fourier Transform on Schwartz–Bruhat Spaces, and Dual Haar Measure

This module constructs Pontryagin duality for structural pairs, the continuous `ℂ`-linear Fourier
transform on `LCASchwartzBruhatSpace G`, the canonical dual Haar measure `dualHaarMeasure μG`,
pointwise Fourier inversion on arbitrary Hausdorff locally compact abelian groups, and the induced
dual Haar measure on dual annihilators of closed subgroups:
- `LieStructuralPair.dual`: the dual structural pair `(Γ'⊥, k'⊥)` on `PontryaginDual G`.
- `invCLM`, `fourierTransformCLM`, `fourierTransformPosCLM`: continuous `ℂ`-linear inversion and
  Fourier transforms on `LCASchwartzBruhatSpace G`, plus integrability
  `integrable_pontryaginFourier` and `integrable_pontryaginFourierPos`.
- `existsUnique_dualHaarMeasure`, `dualHaarMeasure`, `pontryaginFourier_inversion`,
  `pontryaginFourierPos_inversion`: existence and uniqueness of the dual regular Haar measure and
  global pointwise Fourier inversion in both character conventions.
- `annihilatorDualHaarMeasure`, `integral_annihilatorDualHaarMeasure`: transport of
  `dualHaarMeasure` on `PontryaginDual (G ⧸ k)` to `PontryaginDual.dualAnnihilator k`.

## Source correspondence

- `\label{sec:sb-dual-haar}`: module overview.
- `\label{def:sb-dh-dual-pair}`, `\label{prop:sb-dh-dual-pair-admissible}`:
  `SchwartzBruhat.LieStructuralPair.dual`, `SchwartzBruhat.LieStructuralPair.dual_compactSubgroup`,
  `SchwartzBruhat.LieStructuralPair.dual_openSubgroup`.
- `\label{thm:sb-dh-fourier-clm}`: `SchwartzBruhat.invCLM`, `SchwartzBruhat.invCLM_apply`,
  `SchwartzBruhat.fourierTransformCLM`, `SchwartzBruhat.fourierTransformCLM_apply`,
  `SchwartzBruhat.fourierTransformCLM_pairIncl`, `SchwartzBruhat.fourierTransformPosCLM`,
  `SchwartzBruhat.fourierTransformPosCLM_apply`, `SchwartzBruhat.integrable_pontryaginFourier`,
  `SchwartzBruhat.integrable_pontryaginFourierPos`.
- `\label{thm:sb-dh-dual-haar-inversion}`: `SchwartzBruhat.existsUnique_dualHaarMeasure`,
  `SchwartzBruhat.dualHaarMeasure`, `SchwartzBruhat.isHaarMeasure_dualHaarMeasure`,
  `SchwartzBruhat.regular_dualHaarMeasure`, `SchwartzBruhat.eq_dualHaarMeasure_of_inversion`,
  `SchwartzBruhat.pontryaginFourier_inversion`, `SchwartzBruhat.pontryaginFourierPos_inversion`.
- `\label{def:sb-dh-annihilator-haar}`, `\label{prop:sb-dh-annihilator-haar}`:
  `SchwartzBruhat.annihilatorDualHaarMeasure`, `SchwartzBruhat.annihilatorDualHaarMeasure_def`,
  `SchwartzBruhat.isHaarMeasure_annihilatorDualHaarMeasure`,
  `SchwartzBruhat.regular_annihilatorDualHaarMeasure`,
  `SchwartzBruhat.integral_annihilatorDualHaarMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace SchwartzBruhat

/-! ### 1. Dual structural pairs -/

section DualStructuralPair

private lemma isCompactlyGenerated_elemAbelianModel (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] :
    TopologicalGroup.IsCompactlyGenerated (Multiplicative (ElemLieModel n m r F)) := by
  let K_E : Set (ElemLieModel n m r F) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
      (Set.univ : Set (UnitAddTorus (Fin m))) ×ˢ
      (Set.range (fun i : Fin r ↦ Pi.single i (1 : ℤ)) ∪ {0}) ×ˢ (Set.univ : Set F)
  have hK_E_comp : IsCompact K_E := (isCompact_closedBall _ _).prod (isCompact_univ.prod
    (((Set.finite_range _).union (Set.finite_singleton _)).isCompact.prod
      Set.finite_univ.isCompact))
  refine ⟨Multiplicative.ofAdd '' K_E, hK_E_comp.image continuous_ofAdd, ?_⟩
  rw [eq_top_iff]; rintro g -
  let A : AddSubgroup (ElemLieModel n m r F) := AddSubgroup.closure K_E
  have hgen : ∀ y : ElemLieModel n m r F, y ∈ A := fun ⟨x, t, z, a⟩ ↦ by
    have hx : (x, (0 : UnitAddTorus (Fin m)), (0 : Fin r → ℤ), (0 : F)) ∈ A := by
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      cases k with
      | zero =>
        rw [norm_eq_zero.mp (le_antisymm (by simpa using hk) (norm_nonneg x))]
        exact AddSubgroup.subset_closure
          ⟨by simp [Metric.mem_closedBall], trivial, Or.inr rfl, trivial⟩
      | succ k' =>
        have hk_pos : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
        have hu_mem : (((((k' + 1 : ℕ) : ℝ)⁻¹ • x), (0 : UnitAddTorus (Fin m)),
            (0 : Fin r → ℤ), (0 : F))) ∈ K_E := ⟨by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), ← div_eq_inv_mul, div_le_one hk_pos]
          exact_mod_cast hk, trivial, Or.inr rfl, trivial⟩
        have hnsmul : (k' + 1 : ℕ) • (((((k' + 1 : ℕ) : ℝ)⁻¹ • x),
            (0 : UnitAddTorus (Fin m)), (0 : Fin r → ℤ), (0 : F))) =
            (x, (0 : UnitAddTorus (Fin m)), (0 : Fin r → ℤ), (0 : F)) := by
          ext i <;> [change ((k' + 1 : ℕ) • (((k' + 1 : ℕ) : ℝ)⁻¹ • x)) i = x i;
            simp; simp; simp]
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk_pos.ne', one_smul]
        exact hnsmul ▸ A.nsmul_mem (AddSubgroup.subset_closure hu_mem) (k' + 1)
    have hz : ((0 : EuclideanSpace ℝ (Fin n)), (0 : UnitAddTorus (Fin m)), z, (0 : F)) ∈ A := by
      have hz_sum : ((0 : EuclideanSpace ℝ (Fin n)), (0 : UnitAddTorus (Fin m)), z, (0 : F)) =
          ∑ i : Fin r, z i • ((0 : EuclideanSpace ℝ (Fin n)), (0 : UnitAddTorus (Fin m)),
            Pi.single i (1 : ℤ), (0 : F)) := by
        ext i <;> [simp [Prod.fst_sum]; simp [Prod.fst_sum, Prod.snd_sum];
          simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply];
          simp [Prod.snd_sum]]
      rw [hz_sum]; refine A.sum_mem fun i _ ↦ A.zsmul_mem (AddSubgroup.subset_closure ?_) (z i)
      exact ⟨by simp [Metric.mem_closedBall], trivial, Or.inl ⟨i, rfl⟩, trivial⟩
    have hta : ((0 : EuclideanSpace ℝ (Fin n)), t, (0 : Fin r → ℤ), a) ∈ A :=
      AddSubgroup.subset_closure ⟨by simp [Metric.mem_closedBall], trivial, Or.inr rfl, trivial⟩
    rw [show (x, t, z, a) = (x, 0, 0, 0) + (0, 0, z, 0) + (0, t, 0, a) by ext <;> simp]
    exact A.add_mem (A.add_mem hx hz) hta
  let S : AddSubgroup (ElemLieModel n m r F) :=
    (Subgroup.closure (Multiplicative.ofAdd '' K_E)).toAddSubgroup
  have hS_le : A ≤ S := (AddSubgroup.closure_le S).mpr fun y hy ↦
    Subgroup.subset_closure (G := Multiplicative (ElemLieModel n m r F)) ⟨y, hy, rfl⟩
  exact hS_le (hgen g.toAdd)

private lemma isFiniteDimRealLieGroup_pi_circle :
    ∀ m : ℕ, TopologicalGroup.IsFiniteDimRealLieGroup (Fin m → Circle)
  | 0 => TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology _
  | m + 1 => by
    let e : (Fin (m + 1) → Circle) ≃ₜ* Circle × (Fin m → Circle) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
        map_mul' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi (Fin.cases continuous_fst
          fun i ↦ (continuous_apply i).comp continuous_snd) }
    exact (TopologicalGroup.isFiniteDimRealLieGroup_circle.prod
      (isFiniteDimRealLieGroup_pi_circle m)).of_continuousMulEquiv e

private lemma isFiniteDimRealLieGroup_elemAbelianModel (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F] :
    TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative (ElemLieModel n m r F)) := by
  let _ := Fintype.ofFinite F
  exact ((TopologicalGroup.isFiniteDimRealLieGroup_multiplicative_euclideanSpace n).prod
    ((isFiniteDimRealLieGroup_pi_circle m).prod
      (TopologicalGroup.isFiniteDimRealLieGroup_of_discreteTopology
        (Multiplicative (Fin r → ℤ) × Multiplicative F)))).of_continuousMulEquiv
    elemAbelianModelMulEquiv

private lemma exists_isCompact_subset_image_of_isOpenQuotientMap {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenQuotientMap f) {K : Set Y} (hK : IsCompact K) :
    ∃ C : Set X, IsCompact C ∧ K ⊆ f '' C := by
  have hcov (y : Y) : ∃ C : Set X, IsCompact C ∧ y ∈ interior (f '' C) := by
    obtain ⟨x, rfl⟩ := hf.surjective y
    obtain ⟨C, hC, hnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨U, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hnhds
    exact ⟨C, hC, mem_interior.mpr
      ⟨f '' U, Set.image_mono hUC, hf.isOpenMap U hUo, ⟨x, hxU, rfl⟩⟩⟩
  choose C hCc hCi using hcov
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ interior (f '' C y))
    (fun _ ↦ isOpen_interior) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hCi y⟩)
  refine ⟨⋃ y ∈ s, C y, s.isCompact_biUnion fun y _ ↦ hCc y, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hs hy)
  obtain ⟨hzs, hyz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨x, hxC, rfl⟩ := interior_subset hyz
  exact ⟨x, Set.mem_biUnion hzs hxC, rfl⟩

private lemma isCompactlyGenerated_of_compact_normal {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] (K : Subgroup H) [K.Normal]
    (hK_comp : IsCompact (K : Set H))
    (hQ_cg : TopologicalGroup.IsCompactlyGenerated (H ⧸ K)) :
    TopologicalGroup.IsCompactlyGenerated H := by
  obtain ⟨CQ, hCQ_comp, hCQ_gen⟩ := hQ_cg
  obtain ⟨D, hD_comp, hD_cov⟩ :=
    exists_isCompact_subset_image_of_isOpenQuotientMap QuotientGroup.isOpenQuotientMap_mk hCQ_comp
  refine ⟨D ∪ (K : Set H), hD_comp.union hK_comp, ?_⟩
  rw [eq_top_iff]; rintro h -
  let S : Subgroup H := Subgroup.closure (D ∪ (K : Set H))
  have hCQ_sub : CQ ⊆ ((S.map (QuotientGroup.mk' K) : Subgroup (H ⧸ K)) : Set (H ⧸ K)) := by
    intro q hq
    obtain ⟨d, hdD, rfl⟩ := hD_cov hq
    exact ⟨d, Subgroup.subset_closure (Or.inl hdD), rfl⟩
  have hQ_le : ⊤ ≤ S.map (QuotientGroup.mk' K) := by
    rw [← hCQ_gen, Subgroup.closure_le]
    exact hCQ_sub
  obtain ⟨d, hdS, hdq⟩ := hQ_le (Subgroup.mem_top (QuotientGroup.mk (s := K) h))
  have hdh : d⁻¹ * h ∈ K := QuotientGroup.eq.mp hdq
  have hdhS : d⁻¹ * h ∈ S := Subgroup.subset_closure (Or.inr hdh)
  have heq : h = d * (d⁻¹ * h) := by group
  exact heq ▸ S.mul_mem hdS hdhS

private def pontryaginDualCongr {A B : Type*} [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ* B) : PontryaginDual A ≃ₜ* PontryaginDual B :=
  let eSymm : B →ₜ* A := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  let eFwd : A →ₜ* B := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  { toFun := PontryaginDual.map eSymm
    invFun := PontryaginDual.map eFwd
    left_inv := fun χ ↦ PontryaginDual.ext fun a ↦ by
      change χ (e.symm (e a)) = χ a
      rw [e.symm_apply_apply]
    right_inv := fun ψ ↦ PontryaginDual.ext fun b ↦ by
      change ψ (e (e.symm b)) = ψ b
      rw [e.apply_symm_apply]
    map_mul' := fun χ₁ χ₂ ↦ map_mul (PontryaginDual.map eSymm) χ₁ χ₂
    continuous_toFun := ContinuousMapClass.map_continuous (PontryaginDual.map eSymm)
    continuous_invFun := ContinuousMapClass.map_continuous (PontryaginDual.map eFwd) }

@[simp]
private lemma pontryaginDualCongr_apply {A B : Type*} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) (χ : PontryaginDual A) (b : B) :
    pontryaginDualCongr e χ b = χ (e.symm b) :=
  rfl

@[simp]
private lemma pontryaginDualCongr_symm_apply {A B : Type*} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) (ψ : PontryaginDual B) (a : A) :
    (pontryaginDualCongr e).symm ψ a = ψ (e a) :=
  rfl

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

private lemma discreteTopology_elemDualFinite (F : Type*) [AddCommGroup F] [Finite F]
    [TopologicalSpace F] : DiscreteTopology (ElemDualFinite F) := by
  have _ : CompactSpace (Multiplicative F) := Finite.compactSpace
  have _ : DiscreteTopology (PontryaginDual (Multiplicative F)) := inferInstance
  exact discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ isOpen_discrete _

private lemma finite_elemDualFinite (F : Type*) [AddCommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] : Finite (ElemDualFinite F) := by
  have _ : CompactSpace (Multiplicative F) := Finite.compactSpace
  have _ : DiscreteTopology (Multiplicative F) :=
    discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
      rw [show ({a} : Set (Multiplicative F)) = Multiplicative.toAdd ⁻¹' {a.toAdd} by ext; simp]
      exact (isOpen_discrete {a.toAdd}).preimage continuous_toAdd
  have _ : CompactSpace (PontryaginDual (Multiplicative F)) := inferInstance
  have _ : DiscreteTopology (PontryaginDual (Multiplicative F)) := inferInstance
  exact (Equiv.finite_iff Additive.toMul).2 finite_of_compact_of_discrete

private def dualModelTargetEquiv (P : LieStructuralPair G) :
    (PontryaginDual.dualAnnihilator P.compactSubgroup ⧸
      (PontryaginDual.dualAnnihilator P.openSubgroup).subgroupOf
        (PontryaginDual.dualAnnihilator P.compactSubgroup)) ≃ₜ*
      Multiplicative (ElemLieModel P.modelN P.modelR P.modelM (ElemDualFinite P.ModelF)) :=
  (structuralPairDualQuotientEquiv P).trans
    ((pontryaginDualCongr P.modelEquiv).trans elemPontryaginDualEquiv)

/-- **Dual structural pair**: for any structural pair `P = (k', Γ')` of a Hausdorff locally
compact abelian group `G`, the pair `(Γ'⊥, k'⊥)` is a structural pair of `PontryaginDual G`. -/
@[expose] def LieStructuralPair.dual (P : LieStructuralPair G) :
    LieStructuralPair (PontryaginDual G) where
  compactSubgroup := PontryaginDual.dualAnnihilator P.openSubgroup
  openSubgroup := PontryaginDual.dualAnnihilator P.compactSubgroup
  isCompact_compactSubgroup :=
    isCompact_dualAnnihilator_of_isOpen P.openSubgroup P.isOpen_openSubgroup
  isOpen_openSubgroup :=
    isOpen_dualAnnihilator_of_isCompact P.compactSubgroup P.isCompact_compactSubgroup
  le := dualAnnihilator_openSubgroup_le_compactSubgroup P
  isFiniteDimRealLieGroup_quotient := by
    have _ : Finite (ElemDualFinite P.ModelF) := finite_elemDualFinite P.ModelF
    have _ : DiscreteTopology (ElemDualFinite P.ModelF) :=
      discreteTopology_elemDualFinite P.ModelF
    exact (isFiniteDimRealLieGroup_elemAbelianModel P.modelN P.modelR P.modelM
      (ElemDualFinite P.ModelF)).of_continuousMulEquiv (dualModelTargetEquiv P)
  isCompactlyGenerated_openSubgroup := by
    have _ : Finite (ElemDualFinite P.ModelF) := finite_elemDualFinite P.ModelF
    have hopen :=
      isOpen_dualAnnihilator_of_isCompact P.compactSubgroup P.isCompact_compactSubgroup
    have _ : LocallyCompactSpace (PontryaginDual.dualAnnihilator P.compactSubgroup) :=
      hopen.locallyCompactSpace
    let K := (PontryaginDual.dualAnnihilator P.openSubgroup).subgroupOf
      (PontryaginDual.dualAnnihilator P.compactSubgroup)
    have hK_comp : IsCompact (K : Set (PontryaginDual.dualAnnihilator P.compactSubgroup)) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : (Subtype.val : PontryaginDual.dualAnnihilator P.compactSubgroup →
          PontryaginDual G) '' (K : Set _) =
          (PontryaginDual.dualAnnihilator P.openSubgroup : Set (PontryaginDual G)) := by
        ext χ
        exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
          fun hχ ↦ ⟨⟨χ, dualAnnihilator_openSubgroup_le_compactSubgroup P hχ⟩, hχ, rfl⟩⟩
      exact himg ▸ isCompact_dualAnnihilator_of_isOpen P.openSubgroup P.isOpen_openSubgroup
    have hQ_cg : TopologicalGroup.IsCompactlyGenerated
        (PontryaginDual.dualAnnihilator P.compactSubgroup ⧸ K) :=
      (isCompactlyGenerated_elemAbelianModel P.modelN P.modelR P.modelM
        (ElemDualFinite P.ModelF)).of_surjective
        (f := (dualModelTargetEquiv P).symm.toMulEquiv.toMonoidHom)
        (dualModelTargetEquiv P).symm.continuous (dualModelTargetEquiv P).symm.surjective
    exact isCompactlyGenerated_of_compact_normal K hK_comp hQ_cg

@[simp, grind =]
theorem LieStructuralPair.dual_compactSubgroup (P : LieStructuralPair G) :
    P.dual.compactSubgroup = PontryaginDual.dualAnnihilator P.openSubgroup :=
  rfl

@[simp, grind =]
theorem LieStructuralPair.dual_openSubgroup (P : LieStructuralPair G) :
    P.dual.openSubgroup = PontryaginDual.dualAnnihilator P.compactSubgroup :=
  rfl

end DualStructuralPair

/-! ### 2. Group inversion and continuous Fourier transform on `LCASchwartzBruhatSpace G` -/

section FourierOperator

private def negElemEquiv (n m r : ℕ) (F : Type*) [AddCommGroup F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] : ElemLieModel n m r F ≃ₜ+ ElemLieModel n m r F where
  toFun := fun x ↦ -x
  invFun := fun x ↦ -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

section InvOperator

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma pairEmbed_negElemEquiv (P : LieStructuralPair G) (f : ElemSchwartzPair P) (g : G) :
    pairEmbed P (elemSchwartzCompCLM (negElemEquiv P.modelN P.modelM P.modelR P.ModelF) f) g =
      pairEmbed P f g⁻¹ := by
  by_cases hg : g ∈ P.openSubgroup
  · have hg_inv : g⁻¹ ∈ P.openSubgroup := P.openSubgroup.inv_mem hg
    rw [pairEmbed_apply_of_mem P _ hg, pairEmbed_apply_of_mem P _ hg_inv,
      elemSchwartzCompCLM_apply]
    congr 1
    change -(P.modelEquiv (QuotientGroup.mk ⟨g, hg⟩)).toAdd =
      (P.modelEquiv (QuotientGroup.mk ⟨g⁻¹, hg_inv⟩)).toAdd
    rw [← toAdd_inv, ← map_inv, ← QuotientGroup.mk_inv]
    rfl
  · have hg_inv : g⁻¹ ∉ P.openSubgroup := fun hmem ↦
      hg (by simpa using P.openSubgroup.inv_mem hmem)
    rw [pairEmbed_apply_of_not_mem P _ hg, pairEmbed_apply_of_not_mem P _ hg_inv]

private def invLM : LCASchwartzBruhatSpace G →ₗ[ℂ] LCASchwartzBruhatSpace G where
  toFun ϕ := ⟨fun g ↦ ϕ g⁻¹, by
    obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl
    refine mem_schwartzBruhatSubmodule_iff.mpr
      ⟨P, elemSchwartzCompCLM (negElemEquiv P.modelN P.modelM P.modelR P.ModelF) f, ?_⟩
    ext g
    exact pairEmbed_negElemEquiv P f g⟩
  map_add' ϕ₁ ϕ₂ := LCASchwartzBruhatSpace.ext fun g ↦ rfl
  map_smul' c ϕ := LCASchwartzBruhatSpace.ext fun g ↦ rfl

/-- Continuous `ℂ`-linear group-inversion operator `ϕ ↦ (g ↦ ϕ g⁻¹)` on
`LCASchwartzBruhatSpace G`. -/
def invCLM : LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace G :=
  LCASchwartzBruhatSpace.liftCLM invLM fun P ↦ by
    have hcomp : (invLM ∘ pairIncl P) =
        fun f ↦ pairInclCLM P
          (elemSchwartzCompCLM (negElemEquiv P.modelN P.modelM P.modelR P.ModelF) f) := by
      funext f
      apply LCASchwartzBruhatSpace.ext
      intro g
      exact (pairEmbed_negElemEquiv P f g).symm
    rw [hcomp]
    exact (pairInclCLM P).continuous.comp (elemSchwartzCompCLM _).continuous

@[simp, grind =]
theorem invCLM_apply (ϕ : LCASchwartzBruhatSpace G) (g : G) :
    invCLM ϕ g = ϕ g⁻¹ := by
  dsimp only [invCLM]
  rw [LCASchwartzBruhatSpace.liftCLM_apply]
  rfl

end InvOperator

section FourierTransform

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private lemma pontryaginFourier_pairEmbed_eq_zero_of_not_mem (μG : Measure G) [μG.IsHaarMeasure]
    (P : LieStructuralPair G) (f : ElemSchwartzPair P) {χ : PontryaginDual G}
    (hχ : χ ∉ P.dual.openSubgroup) :
    pontryaginFourier μG (pairEmbed P f) χ = 0 := by
  rw [P.dual_openSubgroup, PontryaginDual.mem_dualAnnihilator_iff] at hχ
  push Not at hχ
  obtain ⟨u, hu, hu_ne⟩ := hχ
  have htrans :
      pontryaginFourier μG (pairEmbed P f) χ =
        ∫ g : G, pairEmbed P f (u * g) * star (χ (u * g) : ℂ) ∂μG := by
    rw [pontryaginFourier_apply]
    exact (integral_mul_left_eq_self (μ := μG)
      (fun g ↦ pairEmbed P f g * star (χ g : ℂ)) u).symm
  have hmul_eq :
      (fun g : G ↦ pairEmbed P f (u * g) * star (χ (u * g) : ℂ)) =
        fun g : G ↦ star (χ u : ℂ) * (pairEmbed P f g * star (χ g : ℂ)) := funext fun g ↦ by
    rw [pairEmbed_mul_compact P f hu g, map_mul, Circle.coe_mul, star_mul']
    ring
  have heq : pontryaginFourier μG (pairEmbed P f) χ =
      star (χ u : ℂ) * pontryaginFourier μG (pairEmbed P f) χ := by
    calc pontryaginFourier μG (pairEmbed P f) χ
        = ∫ g : G, pairEmbed P f (u * g) * star (χ (u * g) : ℂ) ∂μG := htrans
      _ = ∫ g : G, star (χ u : ℂ) * (pairEmbed P f g * star (χ g : ℂ)) ∂μG := by rw [hmul_eq]
      _ = star (χ u : ℂ) * pontryaginFourier μG (pairEmbed P f) χ := by
            rw [integral_const_mul, ← pontryaginFourier_apply]
  have h1 : (1 - star (χ u : ℂ)) * pontryaginFourier μG (pairEmbed P f) χ = 0 := by
    linear_combination heq
  have hne : (1 - star (χ u : ℂ)) ≠ 0 := by
    intro h0
    have hstar : star (χ u : ℂ) = 1 := sub_eq_zero.mp h0 |>.symm
    have hcoe : (χ u : ℂ) = 1 := by simpa using congrArg star hstar
    exact hu_ne (Circle.coe_injective hcoe)
  exact (mul_eq_zero.mp h1).resolve_left hne

private lemma integrable_pairEmbed_mul_char (μG : Measure G) [μG.IsHaarMeasure]
    (P : LieStructuralPair G) (f : ElemSchwartzPair P) (χ : PontryaginDual G) :
    Integrable (fun g : G ↦ pairEmbed P f g * star (χ g : ℂ)) μG := by
  have hcont : Continuous (fun g : G ↦ star (χ g : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp (ContinuousMapClass.map_continuous χ))
  have hmul := (pairEmbed_integrable μG P f).bdd_mul (c := 1) hcont.aestronglyMeasurable
    (.of_forall fun g ↦ by simp [Circle.norm_coe])
  simpa only [mul_comm] using hmul

private lemma sigmaCompact_of_isCompactlyGenerated {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H]
    (hcg : TopologicalGroup.IsCompactlyGenerated H) :
    ∃ S : ℕ → Set H, (∀ n, IsCompact (S n)) ∧ ⋃ n, S n = Set.univ := by
  obtain ⟨K, hK_comp, hK_gen⟩ := hcg
  have hσ : IsSigmaCompact (Subgroup.closure K : Set H) := hK_comp.isSigmaCompact.subgroupClosure
  rw [hK_gen, Subgroup.coe_top] at hσ
  exact hσ

private lemma isCompact_compactSubgroup_subgroupOf {H : Type*} [CommGroup H] [TopologicalSpace H]
    (P : LieStructuralPair H) :
    IsCompact ((P.compactSubgroup.subgroupOf P.openSubgroup : Subgroup P.openSubgroup) :
      Set P.openSubgroup) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : (Subtype.val : P.openSubgroup → H) ''
      ((P.compactSubgroup.subgroupOf P.openSubgroup : Subgroup P.openSubgroup) :
        Set P.openSubgroup) = (P.compactSubgroup : Set H) :=
    Set.ext fun g ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hg ↦ ⟨⟨g, P.le hg⟩, hg, rfl⟩⟩
  exact himg ▸ P.isCompact_compactSubgroup

private lemma pontryaginFourier_pairEmbed_eq_integral_weil (μG : Measure G) [μG.IsHaarMeasure]
    (P : LieStructuralPair G) (f : ElemSchwartzPair P) {χ : PontryaginDual G}
    (hχ : χ ∈ P.dual.openSubgroup) :
    let _ : MeasurableSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
      borel _
    let _ : BorelSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) := ⟨rfl⟩
    let _ : MeasurableSpace P.ModelF := borel P.ModelF
    let _ : BorelSpace P.ModelF := ⟨rfl⟩
    let _ : MeasurableSpace
        (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) := borel _
    let _ : BorelSpace (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
      ⟨rfl⟩
    let _ : BorelSpace P.openSubgroup := Subtype.borelSpace _
    let Γ : OpenSubgroup G := ⟨P.openSubgroup, P.isOpen_openSubgroup⟩
    let k' := P.compactSubgroup.subgroupOf P.openSubgroup
    have hk'_comp : IsCompact (k' : Set P.openSubgroup) :=
      isCompact_compactSubgroup_subgroupOf P
    have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
    have _ : CompactSpace k' := isCompact_iff_compactSpace.mp hk'_comp
    let μΓ : Measure P.openSubgroup := μG.comap (Subtype.val : P.openSubgroup → G)
    have _ : μΓ.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μG Γ
    let K_k' : TopologicalSpace.PositiveCompacts k' :=
      ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by simp⟩⟩
    let μk' : Measure k' := Measure.haarMeasure K_k'
    let μW := weilQuotientMeasure hk'_comp.isClosed μΓ μk'
    let μW_mul := Measure.map P.modelEquiv μW
    let ψ_m := (pontryaginDualCongr P.modelEquiv) (structuralPairAnnihilatorResHom P ⟨χ, hχ⟩)
    pontryaginFourier μG (pairEmbed P f) χ =
      ∫ z : Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF),
        f z.toAdd * star (ψ_m z : ℂ) ∂μW_mul := by
  intro _ _ _ _ _ _ _ Γ k' hk'_comp _ _ μΓ _ K_k' μk' μW μW_mul ψ_m
  let _ : MeasurableSpace (P.openSubgroup ⧸ k') := borel _
  have _ : BorelSpace (P.openSubgroup ⧸ k') := ⟨rfl⟩
  have hk'_closed : IsClosed (k' : Set P.openSubgroup) := hk'_comp.isClosed
  have hW := weilQuotientMeasure_spec hk'_closed μΓ μk'
  have _ : MeasurableMul G := ContinuousMul.measurableMul
  have hcos := setIntegral_leftCoset_eq_comap (μ := μG)
    (H := P.openSubgroup) P.isOpen_openSubgroup.measurableSet (1 : G)
    (fun g : G ↦ pairEmbed P f g * star (χ g : ℂ))
  simp only [one_smul, one_mul] at hcos
  have hG_eq : pontryaginFourier μG (pairEmbed P f) χ =
      ∫ x : P.openSubgroup, pairEmbed P f x.1 * star (χ x.1 : ℂ) ∂μΓ := by
    rw [pontryaginFourier_apply, ← hcos, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro g hg
    rw [pairEmbed_apply_of_not_mem P f hg, zero_mul]
  have hΓ_int :
      Integrable (fun x : P.openSubgroup ↦ pairEmbed P f x.1 * star (χ x.1 : ℂ)) μΓ := by
    have hiff := (integrableOn_leftCoset_iff_comap (μ := μG)
      (H := P.openSubgroup) P.isOpen_openSubgroup.measurableSet (1 : G)
      (f := fun g : G ↦ pairEmbed P f g * star (χ g : ℂ))).mp
      (integrable_pairEmbed_mul_char μG P f χ).integrableOn
    simpa only [one_smul, one_mul] using hiff
  have hΓ_cont : Continuous (fun x : P.openSubgroup ↦ pairEmbed P f x.1 * star (χ x.1 : ℂ)) :=
    ((pairEmbed_continuous P f).mul (continuous_star.comp (continuous_subtype_val.comp
      (ContinuousMapClass.map_continuous χ)))).comp continuous_subtype_val
  obtain ⟨S', hS'_comp, hS'_univ⟩ :=
    sigmaCompact_of_isCompactlyGenerated P.isCompactlyGenerated_openSubgroup
  have hweil := (hW.integral_quotientAverage_of_sigmaCompact hk'_closed hΓ_cont hΓ_int
    ⟨S', hS'_comp, fun x _ ↦ hS'_univ.symm ▸ trivial⟩).2.2
  have havg_eq :
      (fun q : P.openSubgroup ⧸ k' ↦
        quotientAverage μk' (fun x : P.openSubgroup ↦ pairEmbed P f x.1 * star (χ x.1 : ℂ)) q) =
        fun q ↦ f (P.modelEquiv q).toAdd * star (ψ_m (P.modelEquiv q) : ℂ) := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientAverage_mk]
    have hconst : (fun h : k' ↦ pairEmbed P f (h.1 * x).1 * star (χ (h.1 * x).1 : ℂ)) =
        fun _ : k' ↦ f (P.modelEquiv (QuotientGroup.mk x)).toAdd *
          star (ψ_m (P.modelEquiv (QuotientGroup.mk x)) : ℂ) := funext fun h ↦ by
      have hkm : pairEmbed P f (h.1 * x).1 = pairEmbed P f x.1 :=
        pairEmbed_mul_compact P f h.2 x.1
      have hχm : χ (h.1 * x).1 = χ x.1 := by
        change χ (h.1.1 * x.1) = χ x.1
        have hmem : h.1.1 ∈ P.compactSubgroup := h.2
        have h1 : χ h.1.1 = 1 :=
          (PontryaginDual.mem_dualAnnihilator_iff.mp hχ) h.1.1 hmem
        rw [map_mul, h1, one_mul]
      have hψ_val : ψ_m (P.modelEquiv (QuotientGroup.mk x)) = χ x.1 := by
        change structuralPairAnnihilatorResHom P ⟨χ, hχ⟩ (P.modelEquiv.symm
          (P.modelEquiv (QuotientGroup.mk x))) = χ x.1
        rw [P.modelEquiv.symm_apply_apply, structuralPairAnnihilatorResHom_apply_mk]
      rw [hkm, hχm, pairEmbed_apply_of_mem P f x.2, hψ_val]
    have hμk'_univ : μk' Set.univ = 1 := Measure.haarMeasure_self (K₀ := K_k')
    rw [hconst, integral_const, show μk'.real Set.univ = 1 by
      rw [Measure.real_def, hμk'_univ]; simp, one_smul]
  rw [hG_eq, ← hweil, havg_eq]
  have him := integral_map_equiv P.modelEquiv.toHomeomorph.toMeasurableEquiv
    (fun z : Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) ↦
      f z.toAdd * star (ψ_m z : ℂ)) (μ := μW)
  exact him.symm

private def pairScalar (μG : Measure G) [μG.IsHaarMeasure] (P : LieStructuralPair G) : ℝ≥0 :=
  let _ : MeasurableSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    borel _
  let _ : BorelSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) := ⟨rfl⟩
  let _ : MeasurableSpace P.ModelF := borel P.ModelF
  let _ : BorelSpace P.ModelF := ⟨rfl⟩
  let _ : BorelSpace (UnitAddTorus (Fin P.modelM) × (Fin P.modelR → ℤ) × P.ModelF) :=
    Prod.borelSpace
  let _ : BorelSpace (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) := Prod.borelSpace
  let _ : BorelSpace P.openSubgroup := Subtype.borelSpace _
  have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
  let Γ : OpenSubgroup G := ⟨P.openSubgroup, P.isOpen_openSubgroup⟩
  let k' := P.compactSubgroup.subgroupOf P.openSubgroup
  let μΓ : Measure P.openSubgroup := μG.comap (Subtype.val : P.openSubgroup → G)
  have _ : μΓ.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μG Γ
  have hk'_comp : IsCompact (k' : Set P.openSubgroup) :=
    isCompact_compactSubgroup_subgroupOf P
  have _ : CompactSpace k' := isCompact_iff_compactSpace.mp hk'_comp
  let μk' : Measure k' := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μW := weilQuotientMeasure hk'_comp.isClosed μΓ μk'
  have _ : μW.IsHaarMeasure := (weilQuotientMeasure_spec hk'_comp.isClosed μΓ μk').1
  let eHomeo : (P.openSubgroup ⧸ k') ≃ₜ ElemLieModel P.modelN P.modelM P.modelR P.ModelF :=
    P.modelEquiv.toHomeomorph.trans
      ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_toAdd, continuous_ofAdd⟩
  let μW_add := Measure.map eHomeo μW
  have _ : IsFiniteMeasureOnCompacts μW_add := ⟨fun K hK ↦ by
    rw [Measure.map_apply eHomeo.continuous.measurable hK.isClosed.measurableSet]
    exact (eHomeo.isCompact_preimage.mpr hK).measure_lt_top⟩
  have _ : μW_add.IsAddLeftInvariant := ⟨fun y ↦ by
    have hcomm : (y + ·) ∘ eHomeo = eHomeo ∘ (eHomeo.symm y * ·) := funext fun q ↦ by
      have hq₀ : P.modelEquiv (eHomeo.symm y) = Multiplicative.ofAdd y := by simp [eHomeo]
      change y + (P.modelEquiv q).toAdd = (P.modelEquiv (eHomeo.symm y * q)).toAdd
      rw [map_mul, hq₀, toAdd_mul, toAdd_ofAdd]
    rw [Measure.map_map (continuous_const_add y).measurable eHomeo.continuous.measurable,
      hcomm, ← Measure.map_map eHomeo.continuous.measurable
        (continuous_const_mul (eHomeo.symm y)).measurable, map_mul_left_eq_self]⟩
  Measure.addHaarScalarFactor μW_add (elemHaarMeasure P.modelN P.modelM P.modelR P.ModelF)

private def dualModelChangeEquiv (P : LieStructuralPair G) :
    ElemLieModel P.dual.modelN P.dual.modelM P.dual.modelR P.dual.ModelF ≃ₜ+
      ElemLieModel P.modelN P.modelR P.modelM (ElemDualFinite P.ModelF) :=
  let eMul : Multiplicative (ElemLieModel P.dual.modelN P.dual.modelM P.dual.modelR
      P.dual.ModelF) ≃ₜ*
      Multiplicative (ElemLieModel P.modelN P.modelR P.modelM (ElemDualFinite P.ModelF)) :=
    P.dual.modelEquiv.symm.trans (dualModelTargetEquiv P)
  { toFun := fun x ↦ (eMul (Multiplicative.ofAdd x)).toAdd
    invFun := fun y ↦ (eMul.symm (Multiplicative.ofAdd y)).toAdd
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    map_add' := fun x₁ x₂ ↦ by simp [ofAdd_add, map_mul, toAdd_mul]
    continuous_toFun := continuous_toAdd.comp (eMul.continuous.comp continuous_ofAdd)
    continuous_invFun := continuous_toAdd.comp (eMul.symm.continuous.comp continuous_ofAdd) }

private def pairFourierCLM (μG : Measure G) [μG.IsHaarMeasure] (P : LieStructuralPair G) :
    ElemSchwartzPair P →L[ℂ] ElemSchwartzPair P.dual :=
  let _ : MeasurableSpace P.ModelF := borel P.ModelF
  let _ : BorelSpace P.ModelF := ⟨rfl⟩
  let _ : Finite (ElemDualFinite P.ModelF) := finite_elemDualFinite P.ModelF
  let _ : DiscreteTopology (ElemDualFinite P.ModelF) := discreteTopology_elemDualFinite P.ModelF
  ((pairScalar μG P : ℂ) • (elemSchwartzCompCLM (dualModelChangeEquiv P))).comp
    elemFourierTransformCLM

private lemma pairEmbed_pairFourierCLM (μG : Measure G) [μG.IsHaarMeasure]
    (P : LieStructuralPair G) (f : ElemSchwartzPair P) :
    pairEmbed P.dual (pairFourierCLM μG P f) = pontryaginFourier μG (pairEmbed P f) := by
  ext χ
  by_cases hχ : χ ∈ P.dual.openSubgroup
  · let _ : MeasurableSpace P.ModelF := borel P.ModelF
    have _ : BorelSpace P.ModelF := ⟨rfl⟩
    let _ : BorelSpace (UnitAddTorus (Fin P.modelM) × (Fin P.modelR → ℤ) × P.ModelF) :=
      Prod.borelSpace
    let _ : BorelSpace (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) := Prod.borelSpace
    let _ : MeasurableSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
      borel _
    have _ : BorelSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) := ⟨rfl⟩
    let _ : MeasurableSpace
        (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) := borel _
    have _ : BorelSpace (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
      ⟨rfl⟩
    let _ : Finite (ElemDualFinite P.ModelF) := finite_elemDualFinite P.ModelF
    let _ : DiscreteTopology (ElemDualFinite P.ModelF) := discreteTopology_elemDualFinite P.ModelF
    let _ : BorelSpace P.openSubgroup := Subtype.borelSpace _
    have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
    let Γ : OpenSubgroup G := ⟨P.openSubgroup, P.isOpen_openSubgroup⟩
    let k' := P.compactSubgroup.subgroupOf P.openSubgroup
    have hk'_comp : IsCompact (k' : Set P.openSubgroup) :=
      isCompact_compactSubgroup_subgroupOf P
    have _ : CompactSpace k' := isCompact_iff_compactSpace.mp hk'_comp
    let μΓ : Measure P.openSubgroup := μG.comap (Subtype.val : P.openSubgroup → G)
    have _ : μΓ.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μG Γ
    let μk' : Measure k' := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    let μW := weilQuotientMeasure hk'_comp.isClosed μΓ μk'
    let μW_mul := Measure.map P.modelEquiv μW
    let eHomeo : (P.openSubgroup ⧸ k') ≃ₜ ElemLieModel P.modelN P.modelM P.modelR P.ModelF :=
      P.modelEquiv.toHomeomorph.trans
        ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          continuous_toAdd, continuous_ofAdd⟩
    let μW_add := Measure.map eHomeo μW
    have hμW_add : μW_add = (pairScalar μG P : ℝ≥0∞) •
        elemHaarMeasure P.modelN P.modelM P.modelR P.ModelF := by
      have _ : μW.IsHaarMeasure := (weilQuotientMeasure_spec hk'_comp.isClosed μΓ μk').1
      have _ : IsFiniteMeasureOnCompacts μW_add := ⟨fun K hK ↦ by
        rw [Measure.map_apply eHomeo.continuous.measurable hK.isClosed.measurableSet]
        exact (eHomeo.isCompact_preimage.mpr hK).measure_lt_top⟩
      have _ : μW_add.IsAddLeftInvariant := ⟨fun y ↦ by
        have hcomm : (y + ·) ∘ eHomeo = eHomeo ∘ (eHomeo.symm y * ·) := funext fun q ↦ by
          have hq₀ : P.modelEquiv (eHomeo.symm y) = Multiplicative.ofAdd y := by simp [eHomeo]
          change y + (P.modelEquiv q).toAdd = (P.modelEquiv (eHomeo.symm y * q)).toAdd
          rw [map_mul, hq₀, toAdd_mul, toAdd_ofAdd]
        rw [Measure.map_map (continuous_const_add y).measurable eHomeo.continuous.measurable,
          hcomm, ← Measure.map_map eHomeo.continuous.measurable
            (continuous_const_mul (eHomeo.symm y)).measurable, map_mul_left_eq_self]⟩
      exact Measure.isAddLeftInvariant_eq_smul μW_add
        (elemHaarMeasure P.modelN P.modelM P.modelR P.ModelF)
    let toAddHomeo : Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) ≃ₜ
        ElemLieModel P.modelN P.modelM P.modelR P.ModelF :=
      ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_toAdd, continuous_ofAdd⟩
    have hmap_add : Measure.map toAddHomeo μW_mul = μW_add :=
      Measure.map_map continuous_toAdd.measurable P.modelEquiv.continuous.measurable
    let ψ_m := (pontryaginDualCongr P.modelEquiv) (structuralPairAnnihilatorResHom P ⟨χ, hχ⟩)
    let w := (elemPontryaginDualEquiv ψ_m).toAdd
    have hψ_w : elemDualChar w = ψ_m := by
      change (elemPontryaginDualEquiv.symm (Multiplicative.ofAdd w)) = ψ_m
      rw [ofAdd_toAdd, elemPontryaginDualEquiv.symm_apply_apply]
    have hfour := pontryaginFourier_pairEmbed_eq_integral_weil μG P f hχ
    have hint_eq :
        ∫ z : Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF),
            f z.toAdd * star (ψ_m z : ℂ) ∂μW_mul =
          ∫ y : ElemLieModel P.modelN P.modelM P.modelR P.ModelF,
            f y * star (elemDualChar w (Multiplicative.ofAdd y) : ℂ) ∂μW_add := by
      have him : ∫ y : ElemLieModel P.modelN P.modelM P.modelR P.ModelF,
          f y * star (elemDualChar w (Multiplicative.ofAdd y) : ℂ) ∂μW_add =
          ∫ z : Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF),
            f (toAddHomeo z) *
              star (elemDualChar w (Multiplicative.ofAdd (toAddHomeo z)) : ℂ) ∂μW_mul := by
        rw [← hmap_add]
        exact integral_map_equiv toAddHomeo.toMeasurableEquiv
          (fun y ↦ f y * star (elemDualChar w (Multiplicative.ofAdd y) : ℂ)) (μ := μW_mul)
      rw [him]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [toAddHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, hψ_w]
      congr 2
    rw [hfour, hint_eq, hμW_add, integral_smul_measure]
    have hw_coord :
        dualModelChangeEquiv P (P.dual.modelEquiv (QuotientGroup.mk ⟨χ, hχ⟩)).toAdd = w := by
      have h1 : dualModelChangeEquiv P (P.dual.modelEquiv (QuotientGroup.mk ⟨χ, hχ⟩)).toAdd =
          (dualModelTargetEquiv P (QuotientGroup.mk (s := P.dual.compactSubgroup.subgroupOf
            P.dual.openSubgroup) ⟨χ, hχ⟩)).toAdd := by
        change (((P.dual.modelEquiv.symm.trans (dualModelTargetEquiv P))
          (Multiplicative.ofAdd (P.dual.modelEquiv (QuotientGroup.mk ⟨χ, hχ⟩)).toAdd)).toAdd) = _
        rw [ofAdd_toAdd]
        exact congrArg (fun q ↦ (dualModelTargetEquiv P q).toAdd)
          (P.dual.modelEquiv.symm_apply_apply _)
      rw [h1]
      change (elemPontryaginDualEquiv ((pontryaginDualCongr P.modelEquiv)
        (structuralPairDualQuotientEquiv P (QuotientGroup.mk ⟨χ, hχ⟩)))).toAdd = w
      rw [structuralPairDualQuotientEquiv_apply_mk]
    rw [pairEmbed_apply_of_mem P.dual _ hχ]
    change (pairFourierCLM μG P f) (P.dual.modelEquiv (QuotientGroup.mk ⟨χ, hχ⟩)).toAdd = _
    dsimp only [pairFourierCLM, ContinuousLinearMap.comp_apply]
    rw [smul_apply, ElemLieSchwartz.smul_apply, elemSchwartzCompCLM_apply, hw_coord,
      elemFourierTransformCLM_apply, elemFourierTransform_def]
    simp only [ENNReal.coe_toReal, Complex.real_smul]
  · rw [pairEmbed_apply_of_not_mem P.dual _ hχ,
      pontryaginFourier_pairEmbed_eq_zero_of_not_mem μG P f hχ]

private lemma fourier_mem_schwartzBruhatSubmodule (μG : Measure G) [μG.IsHaarMeasure]
    (ϕ : LCASchwartzBruhatSpace G) :
    pontryaginFourier μG ϕ ∈ lcaSchwartzBruhatSubmodule (PontryaginDual G) := by
  obtain ⟨P, f, rfl⟩ := ϕ.exists_pairIncl
  refine mem_schwartzBruhatSubmodule_iff.mpr ⟨P.dual, pairFourierCLM μG P f, ?_⟩
  exact pairEmbed_pairFourierCLM μG P f

private def fourierTransformLM (μG : Measure G) [μG.IsHaarMeasure] :
    LCASchwartzBruhatSpace G →ₗ[ℂ] LCASchwartzBruhatSpace (PontryaginDual G) where
  toFun ϕ := ⟨pontryaginFourier μG ϕ, fourier_mem_schwartzBruhatSubmodule μG ϕ⟩
  map_add' ϕ₁ ϕ₂ := by
    apply LCASchwartzBruhatSpace.ext; intro χ
    obtain ⟨P₁, f₁, rfl⟩ := ϕ₁.exists_pairIncl
    obtain ⟨P₂, f₂, rfl⟩ := ϕ₂.exists_pairIncl
    have h1 := integrable_pairEmbed_mul_char μG P₁ f₁ χ
    have h2 := integrable_pairEmbed_mul_char μG P₂ f₂ χ
    change pontryaginFourier μG (fun g ↦ pairEmbed P₁ f₁ g + pairEmbed P₂ f₂ g) χ =
      pontryaginFourier μG (pairEmbed P₁ f₁) χ + pontryaginFourier μG (pairEmbed P₂ f₂) χ
    simp only [pontryaginFourier_apply, add_mul]
    exact integral_add h1 h2
  map_smul' c ϕ := by
    apply LCASchwartzBruhatSpace.ext; intro χ
    change pontryaginFourier μG (fun g ↦ c * ϕ g) χ = c * pontryaginFourier μG ϕ χ
    simp only [pontryaginFourier_apply, mul_assoc]
    exact integral_const_mul c _

/-- **Continuous Fourier transform on `LCASchwartzBruhatSpace G`** (conjugate character convention):
`ϕ ↦ (χ ↦ ∫ g, ϕ g * star (χ g : ℂ) ∂μG)`. -/
def fourierTransformCLM (μG : Measure G) [μG.IsHaarMeasure] :
    LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace (PontryaginDual G) :=
  LCASchwartzBruhatSpace.liftCLM (fourierTransformLM μG) fun P ↦ by
    have hcomp : (fourierTransformLM μG ∘ pairIncl P) =
        fun f ↦ pairInclCLM P.dual (pairFourierCLM μG P f) := by
      funext f
      apply LCASchwartzBruhatSpace.ext; intro χ
      change pontryaginFourier μG (pairEmbed P f) χ = pairEmbed P.dual (pairFourierCLM μG P f) χ
      exact (congrFun (pairEmbed_pairFourierCLM μG P f) χ).symm
    rw [hcomp]
    exact (pairInclCLM P.dual).continuous.comp (pairFourierCLM μG P).continuous

@[simp, grind =]
theorem fourierTransformCLM_apply (μG : Measure G) [μG.IsHaarMeasure]
    (ϕ : LCASchwartzBruhatSpace G) (χ : PontryaginDual G) :
    fourierTransformCLM μG ϕ χ = pontryaginFourier μG ϕ χ := by
  dsimp only [fourierTransformCLM]
  rw [LCASchwartzBruhatSpace.liftCLM_apply]
  rfl

/-- Compatibility of `fourierTransformCLM μG` with `pairIncl` on structural pairs. -/
theorem fourierTransformCLM_pairIncl (μG : Measure G) [μG.IsHaarMeasure]
    (P : LieStructuralPair G) (f : ElemSchwartzPair P) :
    ∃ g : ElemSchwartzPair P.dual, fourierTransformCLM μG (pairIncl P f) = pairIncl P.dual g := by
  refine ⟨pairFourierCLM μG P f, LCASchwartzBruhatSpace.ext fun χ ↦ ?_⟩
  rw [fourierTransformCLM_apply]
  exact (congrFun (pairEmbed_pairFourierCLM μG P f) χ).symm

/-- **Continuous Fourier transform on `LCASchwartzBruhatSpace G`** (positive character convention):
`ϕ ↦ (χ ↦ ∫ g, ϕ g * (χ g : ℂ) ∂μG)`. -/
def fourierTransformPosCLM (μG : Measure G) [μG.IsHaarMeasure] :
    LCASchwartzBruhatSpace G →L[ℂ] LCASchwartzBruhatSpace (PontryaginDual G) :=
  invCLM.comp (fourierTransformCLM μG)

@[simp, grind =]
theorem fourierTransformPosCLM_apply (μG : Measure G) [μG.IsHaarMeasure]
    (ϕ : LCASchwartzBruhatSpace G) (χ : PontryaginDual G) :
    fourierTransformPosCLM μG ϕ χ = pontryaginFourierPos μG ϕ χ := by
  dsimp only [fourierTransformPosCLM, ContinuousLinearMap.comp_apply]
  rw [invCLM_apply, fourierTransformCLM_apply, pontryaginFourier_eq_pos_inv, inv_inv]

/-- The Pontryagin Fourier transform `pontryaginFourier μG ϕ` of any Schwartz–Bruhat function is
integrable against every Haar measure on `PontryaginDual G`. -/
theorem integrable_pontryaginFourier (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) [μDual.IsHaarMeasure]
    (ϕ : LCASchwartzBruhatSpace G) :
    Integrable (pontryaginFourier μG ϕ) μDual := by
  have hint := (fourierTransformCLM μG ϕ).integrable μDual
  have heq : (⇑(fourierTransformCLM μG ϕ) : PontryaginDual G → ℂ) = pontryaginFourier μG ϕ :=
    funext fun χ ↦ fourierTransformCLM_apply μG ϕ χ
  rwa [heq] at hint

/-- The positive Pontryagin Fourier transform `pontryaginFourierPos μG ϕ` of any Schwartz–Bruhat
function is integrable against every Haar measure on `PontryaginDual G`. -/
theorem integrable_pontryaginFourierPos (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) [μDual.IsHaarMeasure]
    (ϕ : LCASchwartzBruhatSpace G) :
    Integrable (pontryaginFourierPos μG ϕ) μDual := by
  have hint := (fourierTransformPosCLM μG ϕ).integrable μDual
  have heq : (⇑(fourierTransformPosCLM μG ϕ) : PontryaginDual G → ℂ) =
      pontryaginFourierPos μG ϕ :=
    funext fun χ ↦ fourierTransformPosCLM_apply μG ϕ χ
  rwa [heq] at hint

end FourierTransform

end FourierOperator

/-! ### 3. Dual Haar measure, global pointwise Fourier inversion, and annihilator transport -/

section DualHaarMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

private lemma integrable_pontryaginFourier_mul_char [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μDual : Measure (PontryaginDual G)) [μDual.IsHaarMeasure]
    (ϕ : LCASchwartzBruhatSpace G) (g : G) :
    Integrable (fun χ : PontryaginDual G ↦ pontryaginFourier μG ϕ χ * (χ g : ℂ)) μDual := by
  have hcont : Continuous (fun χ : PontryaginDual G ↦ (χ g : ℂ)) :=
    continuous_subtype_val.comp
      ((ContinuousMonoidHom.instContinuousEvalConst G Circle).continuous_eval_const g)
  have hmul := (integrable_pontryaginFourier μG μDual ϕ).bdd_mul (c := 1)
    hcont.aestronglyMeasurable (.of_forall fun χ ↦ by simp [Circle.norm_coe])
  simpa only [mul_comm] using hmul

private lemma pontryaginFourier_pairIncl_mul_annihilator_open [MeasurableSpace G]
    (μG : Measure G) (P : LieStructuralPair G) (f : ElemSchwartzPair P) {η : PontryaginDual G}
    (hη : η ∈ PontryaginDual.dualAnnihilator P.openSubgroup) (χ : PontryaginDual G) :
    pontryaginFourier μG (pairIncl P f) (η * χ) = pontryaginFourier μG (pairIncl P f) χ := by
  rw [pontryaginFourier_apply, pontryaginFourier_apply]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change pairIncl P f y * star (((η * χ) y : Circle) : ℂ) =
    pairIncl P f y * star ((χ y : Circle) : ℂ)
  by_cases hy : y ∈ P.openSubgroup
  · have hηy : η y = 1 := (PontryaginDual.mem_dualAnnihilator_iff.mp hη) y hy
    rw [PontryaginDual.mul_apply, hηy, one_mul]
  · rw [pairIncl_apply, pairEmbed_apply_of_not_mem P f hy, zero_mul, zero_mul]

private lemma existsUnique_dualHaarMeasure_of_pair [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μG : Measure G) [μG.IsHaarMeasure] (P : LieStructuralPair G) :
    ∃! μDual : Measure (PontryaginDual G), μDual.IsHaarMeasure ∧ μDual.Regular ∧
      ∀ (f : ElemSchwartzPair P) (g : G),
        ∫ χ : PontryaginDual G, pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ) ∂μDual =
          pairIncl P f g := by
  let _ : Finite (ElemDualFinite P.ModelF) := finite_elemDualFinite P.ModelF
  let _ : DiscreteTopology (ElemDualFinite P.ModelF) := discreteTopology_elemDualFinite P.ModelF
  let _ : MeasurableSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) :=
    borel _
  have _ : BorelSpace (P.openSubgroup ⧸ P.compactSubgroup.subgroupOf P.openSubgroup) := ⟨rfl⟩
  let _ : MeasurableSpace
      (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) := borel _
  have _ : BorelSpace (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative
      (ElemLieModel P.modelN P.modelM P.modelR P.ModelF))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative
      (ElemLieModel P.modelN P.modelM P.modelR P.ModelF))) := ⟨rfl⟩
  let _ : BorelSpace P.openSubgroup := Subtype.borelSpace _
  have _ : LocallyCompactSpace P.openSubgroup := P.isOpen_openSubgroup.locallyCompactSpace
  let Γ : OpenSubgroup G := ⟨P.openSubgroup, P.isOpen_openSubgroup⟩
  let k' := P.compactSubgroup.subgroupOf P.openSubgroup
  have hk'_comp : IsCompact (k' : Set P.openSubgroup) :=
    isCompact_compactSubgroup_subgroupOf P
  have _ : CompactSpace k' := isCompact_iff_compactSpace.mp hk'_comp
  let μΓ : Measure P.openSubgroup := μG.comap (Subtype.val : P.openSubgroup → G)
  have _ : μΓ.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap μG Γ
  let μk' : Measure k' := Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μW := weilQuotientMeasure hk'_comp.isClosed μΓ μk'
  have hW := weilQuotientMeasure_spec hk'_comp.isClosed μΓ μk'
  have _ : μW.IsHaarMeasure := hW.1
  have _ : μW.Regular := hW.2.1
  let μW_mul : Measure (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    Measure.map P.modelEquiv μW
  let ofAddH : ElemLieModel P.modelN P.modelM P.modelR P.ModelF ≃ₜ
      Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) :=
    ⟨⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_ofAdd, continuous_toAdd⟩
  have _ : LocallyCompactSpace (Multiplicative
      (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    ofAddH.locallyCompactSpace_iff.1 inferInstance
  have _ : T2Space (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    T2Space.of_injective_continuous Multiplicative.toAdd.injective continuous_toAdd
  have _ : LocallyCompactSpace (PontryaginDual (Multiplicative
      (ElemLieModel P.modelN P.modelM P.modelR P.ModelF))) := inferInstance
  have _ : μW_mul.IsHaarMeasure := P.modelEquiv.isHaarMeasure_map μW
  have _ : μW_mul.Regular := Measure.Regular.map (μ := μW) P.modelEquiv.toHomeomorph
  obtain ⟨μDual_model, ⟨hDM_haar, hDM_reg, hDM_inv⟩, _⟩ :=
    elemPontryagin_fourier_inversion_of_haar
      (n := P.modelN) (m := P.modelM) (r := P.modelR) (F := P.ModelF) μW_mul
  have _ : μDual_model.IsHaarMeasure := hDM_haar
  have _ : μDual_model.Regular := hDM_reg
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : PontryaginDual G)
  let K₀Pos : TopologicalSpace.PositiveCompacts (PontryaginDual G) :=
    ⟨⟨K₀, hK₀_comp⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩⟩
  let ν₀ : Measure (PontryaginDual G) := Measure.haarMeasure K₀Pos
  let H_dual : OpenSubgroup (PontryaginDual G) :=
    ⟨P.dual.openSubgroup, P.dual.isOpen_openSubgroup⟩
  let _ : BorelSpace H_dual := Subtype.borelSpace _
  have _ : LocallyCompactSpace H_dual := P.dual.isOpen_openSubgroup.locallyCompactSpace
  let K_dual := P.dual.compactSubgroup.subgroupOf P.dual.openSubgroup
  have hK_dual_comp : IsCompact (K_dual : Set H_dual) :=
    isCompact_compactSubgroup_subgroupOf P.dual
  have _ : CompactSpace K_dual := isCompact_iff_compactSpace.mp hK_dual_comp
  let ν₀_H : Measure H_dual := ν₀.comap (Subtype.val : H_dual → PontryaginDual G)
  have _ : ν₀_H.IsHaarMeasure := OpenSubgroup.instIsHaarMeasureComap ν₀ H_dual
  have _ : ν₀_H.Regular := OpenSubgroup.instRegularComap ν₀ H_dual
  let K_Kdual : TopologicalSpace.PositiveCompacts K_dual :=
    ⟨⟨Set.univ, isCompact_univ⟩, ⟨1, by rw [interior_univ]; exact Set.mem_univ 1⟩⟩
  let μK_dual : Measure K_dual := Measure.haarMeasure K_Kdual
  let _ : MeasurableSpace (H_dual ⧸ K_dual) := borel _
  have _ : BorelSpace (H_dual ⧸ K_dual) := ⟨rfl⟩
  let ν₀_Q := weilQuotientMeasure hK_dual_comp.isClosed ν₀_H μK_dual
  have hW_dual := weilQuotientMeasure_spec hK_dual_comp.isClosed ν₀_H μK_dual
  have _ : ν₀_Q.IsHaarMeasure := hW_dual.1
  have _ : ν₀_Q.Regular := hW_dual.2.1
  let eDual : (H_dual ⧸ K_dual) ≃ₜ*
      PontryaginDual (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) :=
    (structuralPairDualQuotientEquiv P).trans (pontryaginDualCongr P.modelEquiv)
  let ν₀_model : Measure (PontryaginDual (Multiplicative
      (ElemLieModel P.modelN P.modelM P.modelR P.ModelF))) :=
    Measure.map eDual ν₀_Q
  have _ : ν₀_model.IsHaarMeasure := eDual.isHaarMeasure_map ν₀_Q
  have _ : ν₀_model.Regular := Measure.Regular.map (μ := ν₀_Q) eDual.toHomeomorph
  let c : ℝ≥0 := Measure.haarScalarFactor μDual_model ν₀_model
  have hc_ne : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μDual_model ν₀_model).ne'
  have hμDual_model : μDual_model = (c : ℝ≥0∞) • ν₀_model :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μDual_model ν₀_model
  let μDual : Measure (PontryaginDual G) := (c : ℝ≥0∞) • ν₀
  have hμDual_haar : μDual.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul ν₀ hc_ne
  have hμDual_reg : μDual.Regular := Measure.Regular.smul ENNReal.coe_ne_top
  have hinv_P : ∀ (f : ElemSchwartzPair P) (g : G),
      ∫ χ : PontryaginDual G, pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ) ∂μDual =
        pairIncl P f g := by
    intro f g
    by_cases hg : g ∈ P.openSubgroup
    · have _ : MeasurableMul (PontryaginDual G) := ContinuousMul.measurableMul
      let F_G : PontryaginDual G → ℂ := fun χ ↦
        pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ)
      have hsmul : ∫ χ : PontryaginDual G, F_G χ ∂μDual =
          (c : ℂ) * ∫ χ : PontryaginDual G, F_G χ ∂ν₀ := by
        change ∫ χ : PontryaginDual G, F_G χ ∂((c : ℝ≥0∞) • ν₀) = _
        rw [integral_smul_measure]
        simp [ENNReal.coe_toReal, Complex.real_smul]
      have hcos := setIntegral_leftCoset_eq_comap (μ := ν₀)
        (H := H_dual) H_dual.isOpen.measurableSet (1 : PontryaginDual G) F_G
      simp only [one_smul, one_mul] at hcos
      have hν₀_eq : ∫ χ : PontryaginDual G, F_G χ ∂ν₀ = ∫ χ : H_dual, F_G χ.1 ∂ν₀_H := by
        rw [← hcos, setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro χ hχ
        dsimp only [F_G]
        change pontryaginFourier μG (pairEmbed P f) χ * (χ g : ℂ) = 0
        rw [pontryaginFourier_pairEmbed_eq_zero_of_not_mem μG P f hχ, zero_mul]
      have hH_cont : Continuous (fun χ : H_dual ↦ F_G χ.1) := by
        have hF_cont : Continuous (fun χ : PontryaginDual G ↦
            fourierTransformCLM μG (pairIncl P f) χ * (χ g : ℂ)) :=
          (fourierTransformCLM μG (pairIncl P f)).continuous.mul
            (continuous_subtype_val.comp
              ((ContinuousMonoidHom.instContinuousEvalConst G Circle).continuous_eval_const g))
        have heq : (fun χ : H_dual ↦ F_G χ.1) =
            (fun χ : PontryaginDual G ↦
              fourierTransformCLM μG (pairIncl P f) χ * (χ g : ℂ)) ∘ Subtype.val := by
          ext χ
          simp only [F_G, Function.comp_apply, fourierTransformCLM_apply]
        rw [heq]
        exact hF_cont.comp continuous_subtype_val
      have hH_int : Integrable (fun χ : H_dual ↦ F_G χ.1) ν₀_H := by
        have hiff := (integrableOn_leftCoset_iff_comap (μ := ν₀)
          (H := H_dual) H_dual.isOpen.measurableSet (1 : PontryaginDual G) (f := F_G)).mp
          (integrable_pontryaginFourier_mul_char μG ν₀ (pairIncl P f) g).integrableOn
        simpa only [one_smul, one_mul] using hiff
      obtain ⟨SD, hSD_comp, hSD_univ⟩ :=
        sigmaCompact_of_isCompactlyGenerated P.dual.isCompactlyGenerated_openSubgroup
      have hweil_dual := (hW_dual.integral_quotientAverage_of_sigmaCompact hK_dual_comp.isClosed
        hH_cont hH_int ⟨SD, hSD_comp, fun x _ ↦ hSD_univ.symm ▸ trivial⟩).2.2
      let y₀ : Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF) :=
        P.modelEquiv (QuotientGroup.mk ⟨g, hg⟩)
      have havg_dual :
          (fun q : H_dual ⧸ K_dual ↦ quotientAverage μK_dual (fun χ : H_dual ↦ F_G χ.1) q) =
            fun q ↦ (∫ z, f z.toAdd * star ((eDual q) z : ℂ) ∂μW_mul) * ((eDual q) y₀ : ℂ) := by
        ext q
        obtain ⟨χ, rfl⟩ := QuotientGroup.mk_surjective q
        rw [quotientAverage_mk]
        have heDual_eq : eDual (QuotientGroup.mk χ) =
            (pontryaginDualCongr P.modelEquiv)
              (structuralPairAnnihilatorResHom P ⟨χ.1, χ.2⟩) := by
          change (pontryaginDualCongr P.modelEquiv)
            (structuralPairDualQuotientEquiv P (QuotientGroup.mk ⟨χ.1, χ.2⟩)) = _
          rw [structuralPairDualQuotientEquiv_apply_mk]
        have hconst : (fun η : K_dual ↦ F_G (η.1 * χ).1) =
            fun _ : K_dual ↦
              (∫ z, f z.toAdd * star ((eDual (QuotientGroup.mk χ)) z : ℂ) ∂μW_mul) *
                ((eDual (QuotientGroup.mk χ)) y₀ : ℂ) := funext fun η ↦ by
          dsimp only [F_G]
          have hη_open : η.1.1 ∈ PontryaginDual.dualAnnihilator P.openSubgroup := η.2
          have hηg : η.1.1 g = 1 :=
            (PontryaginDual.mem_dualAnnihilator_iff.mp hη_open) g hg
          have hmul_val : ((η.1 * χ).1 g : ℂ) = (χ.1 g : ℂ) := by
            change ((η.1.1 * χ.1) g : ℂ) = (χ.1 g : ℂ)
            rw [PontryaginDual.mul_apply, hηg, one_mul]
          have hfour_val : pontryaginFourier μG (pairIncl P f) (η.1 * χ).1 =
              ∫ z, f z.toAdd * star ((eDual (QuotientGroup.mk χ)) z : ℂ) ∂μW_mul := by
            change pontryaginFourier μG (pairIncl P f) (η.1.1 * χ.1) = _
            rw [pontryaginFourier_pairIncl_mul_annihilator_open μG P f hη_open χ.1, heDual_eq]
            exact pontryaginFourier_pairEmbed_eq_integral_weil μG P f χ.2
          have heDual_y₀ : (eDual (QuotientGroup.mk χ)) y₀ = χ.1 g := by
            rw [heDual_eq, pontryaginDualCongr_apply, P.modelEquiv.symm_apply_apply,
              structuralPairAnnihilatorResHom_apply_mk]
          rw [hmul_val, hfour_val, heDual_y₀]
        have hμK_univ : μK_dual Set.univ = 1 := Measure.haarMeasure_self (K₀ := K_Kdual)
        rw [hconst, integral_const, show μK_dual.real Set.univ = 1 by
          rw [Measure.real_def, hμK_univ]; simp, one_smul]
      have hmap_dual :
          ∫ ψ_m : PontryaginDual
              (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)),
            (∫ z, f z.toAdd * star (ψ_m z : ℂ) ∂μW_mul) * (ψ_m y₀ : ℂ) ∂ν₀_model =
          ∫ q : H_dual ⧸ K_dual,
            (∫ z, f z.toAdd * star ((eDual q) z : ℂ) ∂μW_mul) * ((eDual q) y₀ : ℂ) ∂ν₀_Q :=
        integral_map_equiv eDual.toHomeomorph.toMeasurableEquiv
          (fun ψ_m : PontryaginDual
              (Multiplicative (ElemLieModel P.modelN P.modelM P.modelR P.ModelF)) ↦
            (∫ z, f z.toAdd * star (ψ_m z : ℂ) ∂μW_mul) * (ψ_m y₀ : ℂ))
      rw [hsmul, hν₀_eq, ← hweil_dual, havg_dual]
      change (c : ℂ) * ∫ q : H_dual ⧸ K_dual,
          (∫ z, f z.toAdd * star ((eDual q) z : ℂ) ∂μW_mul) * ((eDual q) y₀ : ℂ) ∂ν₀_Q = _
      rw [← hmap_dual]
      have hsmul2 : (c : ℂ) * ∫ ψ_m,
            (∫ z, f z.toAdd * star (ψ_m z : ℂ) ∂μW_mul) * (ψ_m y₀ : ℂ) ∂ν₀_model =
          ∫ ψ_m, (∫ z, f z.toAdd * star (ψ_m z : ℂ) ∂μW_mul) * (ψ_m y₀ : ℂ)
            ∂((c : ℝ≥0∞) • ν₀_model) := by
        rw [integral_smul_measure]
        simp [ENNReal.coe_toReal, Complex.real_smul]
      rw [hsmul2, ← hμDual_model, hDM_inv f y₀, pairIncl_apply, pairEmbed_apply_of_mem P f hg]
    · rw [pairIncl_apply, pairEmbed_apply_of_not_mem P f hg]
      obtain ⟨η, hη_ne⟩ := exists_dualAnnihilator_ne_one_of_not_mem P.openSubgroup
        P.isOpen_openSubgroup hg
      have _ : μDual.IsHaarMeasure := hμDual_haar
      let J := ∫ χ : PontryaginDual G, pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ) ∂μDual
      have htrans : J = ∫ χ : PontryaginDual G,
          pontryaginFourier μG (pairIncl P f) (η.1 * χ) * ((η.1 * χ) g : ℂ) ∂μDual :=
        (integral_mul_left_eq_self (μ := μDual)
          (fun χ ↦ pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ)) η.1).symm
      have hmul_eq :
          (fun χ : PontryaginDual G ↦
            pontryaginFourier μG (pairIncl P f) (η.1 * χ) * ((η.1 * χ) g : ℂ)) =
            fun χ ↦ (η.1 g : ℂ) * (pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ)) :=
        funext fun χ ↦ by
          rw [pontryaginFourier_pairIncl_mul_annihilator_open μG P f η.2 χ,
            PontryaginDual.mul_apply, Circle.coe_mul]
          ring
      have heq : J = (η.1 g : ℂ) * J := by
        change J = (η.1 g : ℂ) * ∫ χ : PontryaginDual G,
          pontryaginFourier μG (pairIncl P f) χ * (χ g : ℂ) ∂μDual
        rw [htrans, hmul_eq, integral_const_mul]
      have h1 : (1 - (η.1 g : ℂ)) * J = 0 := by linear_combination heq
      have hne : (1 - (η.1 g : ℂ)) ≠ 0 := by
        intro h0
        exact hη_ne (Circle.coe_injective (sub_eq_zero.mp h0).symm)
      exact (mul_eq_zero.mp h1).resolve_left hne
  refine ⟨μDual, ⟨hμDual_haar, hμDual_reg, hinv_P⟩, ?_⟩
  rintro ν ⟨hν_haar, hν_reg, hν_inv⟩
  have _ : ν.IsHaarMeasure := hν_haar
  have _ : ν.Regular := hν_reg
  have _ : μDual.IsHaarMeasure := hμDual_haar
  have _ : μDual.Regular := hμDual_reg
  let d : ℝ≥0 := Measure.haarScalarFactor ν μDual
  have hν_eq : ν = (d : ℝ≥0∞) • μDual := Measure.isMulLeftInvariant_eq_smul_of_regular ν μDual
  let f₀ : ElemSchwartzPair P := elemGaussianSchwartz
  have h1 := hν_inv f₀ (1 : G)
  have h2 := hinv_P f₀ (1 : G)
  have hf₀_val : pairIncl P f₀ (1 : G) = 1 := by
    rw [pairIncl_apply, pairEmbed_apply_of_mem P f₀ P.openSubgroup.one_mem]
    have hq1 : QuotientGroup.mk (s := P.compactSubgroup.subgroupOf P.openSubgroup)
        (1 : P.openSubgroup) = 1 :=
      QuotientGroup.mk_one (P.compactSubgroup.subgroupOf P.openSubgroup)
    rw [show (⟨1, P.openSubgroup.one_mem⟩ : P.openSubgroup) = 1 from rfl, hq1, map_one, toAdd_one]
    exact elemGaussianSchwartz_apply_zero
  rw [hf₀_val] at h1 h2
  rw [hν_eq, integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, h2, mul_one] at h1
  have hd1 : d = 1 := by exact_mod_cast h1
  rw [hν_eq, hd1, ENNReal.coe_one, one_smul]

/-- **Existence and uniqueness of the dual Haar measure**: for any Haar measure `μG` on a
Hausdorff locally compact abelian group `G`, there exists a unique regular Haar measure `μDual`
on `PontryaginDual G` satisfying global pointwise Fourier inversion for every
`ϕ : LCASchwartzBruhatSpace G` and `g : G`. -/
theorem existsUnique_dualHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] :
    ∃! μDual : Measure (PontryaginDual G), μDual.IsHaarMeasure ∧ μDual.Regular ∧
      ∀ (ϕ : LCASchwartzBruhatSpace G) (g : G),
        ∫ χ : PontryaginDual G, pontryaginFourier μG ϕ χ * (χ g : ℂ) ∂μDual = ϕ g := by
  obtain ⟨P₀, -, -⟩ :=
    exists_structuralPair_containing (∅ : Set G) isCompact_empty Set.univ Filter.univ_mem
  obtain ⟨μDual, ⟨hHaar, hReg, hinv₀⟩, huniq₀⟩ := existsUnique_dualHaarMeasure_of_pair μG P₀
  refine ⟨μDual, ⟨hHaar, hReg, fun ϕ g ↦ ?_⟩, fun ν ⟨hνH, hνR, hνI⟩ ↦
    huniq₀ ν ⟨hνH, hνR, fun f g ↦ hνI (pairIncl P₀ f) g⟩⟩
  obtain ⟨P₁, f₁, rfl⟩ := ϕ.exists_pairIncl
  obtain ⟨P₃, h₀, h₁⟩ := LieStructuralPair.exists_upper_bound P₀ P₁
  obtain ⟨μDual₃, ⟨hHaar₃, hReg₃, hinv₃⟩, _⟩ := existsUnique_dualHaarMeasure_of_pair μG P₃
  have hμ_eq : μDual₃ = μDual := huniq₀ μDual₃ ⟨hHaar₃, hReg₃, fun f₀ g₀ ↦ by
    rw [← pairIncl_transition h₀ f₀]
    exact hinv₃ (pairTransitionCLM h₀ f₀) g₀⟩
  rw [← hμ_eq, ← pairIncl_transition h₁ f₁]
  exact hinv₃ (pairTransitionCLM h₁ f₁) g

/-- **Canonical dual Haar measure** `μDual` on `PontryaginDual G` associated to a Haar measure
`μG` on `G`, uniquely determined among regular Haar measures by pointwise Fourier inversion. -/
def dualHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] :
    Measure (PontryaginDual G) :=
  (existsUnique_dualHaarMeasure μG).exists.choose

instance isHaarMeasure_dualHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] :
    (dualHaarMeasure μG).IsHaarMeasure :=
  (existsUnique_dualHaarMeasure μG).exists.choose_spec.1

instance regular_dualHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] :
    (dualHaarMeasure μG).Regular :=
  (existsUnique_dualHaarMeasure μG).exists.choose_spec.2.1

/-- Uniqueness of `dualHaarMeasure μG`: any regular Haar measure on `PontryaginDual G` satisfying
pointwise Fourier inversion on `LCASchwartzBruhatSpace G` equals `dualHaarMeasure μG`. -/
theorem eq_dualHaarMeasure_of_inversion [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (hinv : ∀ (ϕ : LCASchwartzBruhatSpace G) (g : G),
      ∫ χ : PontryaginDual G, pontryaginFourier μG ϕ χ * (χ g : ℂ) ∂ν = ϕ g) :
    ν = dualHaarMeasure μG :=
  (existsUnique_dualHaarMeasure μG).unique ⟨inferInstance, inferInstance, hinv⟩
    (existsUnique_dualHaarMeasure μG).exists.choose_spec

/-- **Global pointwise Fourier inversion** on `LCASchwartzBruhatSpace G` in the conjugate character
convention: `∫ χ, pontryaginFourier μG ϕ χ * (χ g : ℂ) ∂dualHaarMeasure μG = ϕ g`. -/
theorem pontryaginFourier_inversion [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (ϕ : LCASchwartzBruhatSpace G) (g : G) :
    ∫ χ : PontryaginDual G, pontryaginFourier μG ϕ χ * (χ g : ℂ) ∂dualHaarMeasure μG = ϕ g :=
  (existsUnique_dualHaarMeasure μG).exists.choose_spec.2.2 ϕ g

/-- **Global pointwise Fourier inversion** on `LCASchwartzBruhatSpace G` in the positive character
convention: `∫ χ, pontryaginFourierPos μG ϕ χ * star (χ g : ℂ) ∂dualHaarMeasure μG = ϕ g`. -/
theorem pontryaginFourierPos_inversion [MeasurableSpace G] [BorelSpace G]
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (ϕ : LCASchwartzBruhatSpace G) (g : G) :
    ∫ χ : PontryaginDual G, pontryaginFourierPos μG ϕ χ * star (χ g : ℂ)
      ∂dualHaarMeasure μG = ϕ g := by
  have _ : (dualHaarMeasure μG).IsInvInvariant := inferInstance
  rw [← integral_inv_eq_self _ (dualHaarMeasure μG)]
  have heq : (fun χ : PontryaginDual G ↦
        pontryaginFourierPos μG ϕ χ⁻¹ * star (χ⁻¹ g : ℂ)) =
      fun χ ↦ pontryaginFourier μG ϕ χ * (χ g : ℂ) := funext fun χ ↦ by
    have hstar : (χ⁻¹ g : ℂ) = star (χ g : ℂ) := Circle.coe_inv_eq_conj (χ g)
    rw [← pontryaginFourier_eq_pos_inv, hstar, star_star]
  rw [heq]
  exact pontryaginFourier_inversion μG ϕ g

/-- Dual Haar measure on the dual annihilator `PontryaginDual.dualAnnihilator k` induced from the
dual Haar measure of a Haar measure `μQ` on `G ⧸ k` via `quotientDualContinuousMulEquiv k`. -/
@[expose] def annihilatorDualHaarMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    (μQ : Measure (G ⧸ k)) [μQ.IsHaarMeasure] :
    Measure (PontryaginDual.dualAnnihilator k) :=
  Measure.map (quotientDualContinuousMulEquiv k) (dualHaarMeasure μQ)

omit [T2Space G] in
/-- Definitional formula for `annihilatorDualHaarMeasure`. -/
theorem annihilatorDualHaarMeasure_def {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    (μQ : Measure (G ⧸ k)) [μQ.IsHaarMeasure] :
    annihilatorDualHaarMeasure hk μQ =
      Measure.map (quotientDualContinuousMulEquiv k) (dualHaarMeasure μQ) :=
  rfl

instance isHaarMeasure_annihilatorDualHaarMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    (μQ : Measure (G ⧸ k)) [μQ.IsHaarMeasure] :
    (annihilatorDualHaarMeasure hk μQ).IsHaarMeasure := by
  have _ : T2Space (G ⧸ k) := inferInstance
  exact (quotientDualContinuousMulEquiv k).isHaarMeasure_map (dualHaarMeasure μQ)

instance regular_annihilatorDualHaarMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    (μQ : Measure (G ⧸ k)) [μQ.IsHaarMeasure] :
    (annihilatorDualHaarMeasure hk μQ).Regular := by
  have _ : T2Space (G ⧸ k) := inferInstance
  exact Measure.Regular.map (μ := dualHaarMeasure μQ)
    (quotientDualContinuousMulEquiv k).toHomeomorph

omit [T2Space G] in
/-- Change-of-variables formula relating integration against `annihilatorDualHaarMeasure hk μQ`
over `PontryaginDual.dualAnnihilator k` to integration against `dualHaarMeasure μQ` over
`PontryaginDual (G ⧸ k)`. -/
theorem integral_annihilatorDualHaarMeasure {k : Subgroup G} (hk : IsClosed (k : Set G))
    [MeasurableSpace (G ⧸ k)] [BorelSpace (G ⧸ k)]
    [MeasurableSpace (PontryaginDual (G ⧸ k))] [BorelSpace (PontryaginDual (G ⧸ k))]
    [MeasurableSpace (PontryaginDual.dualAnnihilator k)]
    [BorelSpace (PontryaginDual.dualAnnihilator k)]
    (μQ : Measure (G ⧸ k)) [μQ.IsHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PontryaginDual.dualAnnihilator k → E) :
    ∫ χ : PontryaginDual.dualAnnihilator k, f χ ∂annihilatorDualHaarMeasure hk μQ =
      ∫ ψ : PontryaginDual (G ⧸ k), f (quotientDualContinuousMulEquiv k ψ)
        ∂dualHaarMeasure μQ := by
  rw [annihilatorDualHaarMeasure_def]
  exact integral_map_equiv (quotientDualContinuousMulEquiv k).toHomeomorph.toMeasurableEquiv f

end DualHaarMeasure

end SchwartzBruhat
