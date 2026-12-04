/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods.EisensteinAlgebraicity
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Petersson.Adjoint

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import TauCeti.NumberTheory.ModularForms.Integral.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import TauCeti.NumberTheory.ModularForms.Petersson.Hecke
import TauCeti.NumberTheory.ModularForms.Petersson.Unitary
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-!
# Cusp–Modular Petersson Adjointness and Hecke Annihilator Rationality

Under standard Lean axioms, this submodule develops the coset-summed Petersson pairing
`peterssonCuspMod` between cusp forms and general holomorphic modular forms, proves its Hecke
adjointness on nebentypus character spaces, eliminates Eisenstein and non-isotypic cuspidal
components via minimal-polynomial Hecke operators over $K_f$, and establishes Atkin–Lehner–Li
prime level-raising rationality (`\label{sec:esk-petersson-rationality}`).
-/

public noncomputable section

open Complex CongruenceSubgroup HeckeRing.GL2 MeasureTheory
open Matrix Matrix.SpecialLinearGroup ModularForm
open UpperHalfPlane hiding I
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise Real Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods

/-- Coset-summed Petersson pairing between a cusp form $f \in S_k(\Gamma)$ and a holomorphic modular
form $g \in M_k(\Gamma)$ over $\mathrm{SL}_2(\mathbb{Z}) / \Gamma^{\pm}$. -/
@[expose] def peterssonCuspMod {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
    UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] (q.out)⁻¹) (⇑g ∣[k] (q.out)⁻¹)

/-- Definitional unfolding of `peterssonCuspMod` as a finite coset sum over `ModularGroup.fd`. -/
theorem peterssonCuspMod_def {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod f g =
      ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
        UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] (q.out)⁻¹) (⇑g ∣[k] (q.out)⁻¹) :=
  rfl

/-- When the right argument is coerced from a cusp form, `peterssonCuspMod` agrees with
`CuspForm.peterssonInnerCosets`. -/
@[simp]
theorem peterssonCuspMod_coe {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod f (g : ModularForm (Γ.map (mapGL ℝ)) k) =
      CuspForm.peterssonInnerCosets f g := by
  simp [peterssonCuspMod, CuspForm.peterssonInnerCosets_def]

private theorem peterssonCuspMod_add_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g₁ g₂ : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod f (g₁ + g₂) = peterssonCuspMod f g₁ + peterssonCuspMod f g₂ := by
  simp only [peterssonCuspMod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_add, SlashAction.add_slash]
  exact UpperHalfPlane.peterssonInner_add_right k ModularGroup.fd _ _ _
    (UpperHalfPlane.integrableOn_petersson_slash_left k _ f g₁ (q.out)⁻¹)
    (UpperHalfPlane.integrableOn_petersson_slash_left k _ f g₂ (q.out)⁻¹)

/-- Complex linearity of `peterssonCuspMod` in the modular-form right argument. -/
@[simp]
theorem peterssonCuspMod_smul_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (c : ℂ) (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod f (c • g) = c * peterssonCuspMod f g := by
  simp only [peterssonCuspMod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_smul, ModularForm.SL_smul_slash]
  exact UpperHalfPlane.peterssonInner_smul_right k _ c _ _

private theorem peterssonCuspMod_smul_left {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (c : ℂ) (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod (c • f) g = conj c * peterssonCuspMod f g := by
  simp only [peterssonCuspMod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [FunLike.coe_smul, ModularForm.SL_smul_slash]
  exact UpperHalfPlane.peterssonInner_smul_left k _ c _ _

private theorem peterssonCuspMod_slash_inv_out {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) (δ : SL(2, ℤ)) :
    UpperHalfPlane.peterssonInner k ModularGroup.fd
        (⇑f ∣[k] ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹)
        (⇑g ∣[k] ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹) =
      UpperHalfPlane.peterssonInner k ModularGroup.fd (⇑f ∣[k] δ⁻¹) (⇑g ∣[k] δ⁻¹) := by
  set γ : SL(2, ℤ) := ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ * δ
  have hγ : γ ∈ Γ.withCenter := QuotientGroup.eq.mp (Quotient.out_eq _)
  obtain ⟨c, hc, hslash⟩ : ∃ c : ℂ, conj c * c = 1 ∧ ⇑f ∣[k] γ = c • ⇑f ∧ ⇑g ∣[k] γ = c • ⇑g := by
    obtain ⟨γ', hγ', hcase⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hγ
    rcases hcase with rfl | hneg
    · refine ⟨1, by simp, ?_, ?_⟩
      · rw [SlashInvariantFormClass.SL_slash_eq f _ hγ', one_smul]
      · rw [SlashInvariantFormClass.SL_slash_eq g _ hγ', one_smul]
    · have hcoe : ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = -1 := mapGL_neg_one
      refine ⟨(-1 : ℂ) ^ k, ?_, ?_, ?_⟩
      · have hreal : conj ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by simp
        rw [hreal, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul]
        norm_num
      · rw [hneg, ← mul_neg_one γ', SlashAction.slash_mul,
          ModularForm.SL_slash (γ := (-1 : SL(2, ℤ))), hcoe, ModularForm.slash_neg_one,
          SlashInvariantFormClass.SL_slash_eq f _ hγ']
        rfl
      · rw [hneg, ← mul_neg_one γ', SlashAction.slash_mul,
          ModularForm.SL_slash (γ := (-1 : SL(2, ℤ))), hcoe, ModularForm.slash_neg_one,
          SlashInvariantFormClass.SL_slash_eq g _ hγ']
        rfl
  have hcancel : γ * δ⁻¹ = ((QuotientGroup.mk δ : SL(2, ℤ) ⧸ Γ.withCenter).out)⁻¹ := by
    dsimp [γ]
    group
  rw [← hcancel, SlashAction.slash_mul _ γ δ⁻¹, SlashAction.slash_mul _ γ δ⁻¹, hslash.1, hslash.2,
    ModularForm.SL_smul_slash, ModularForm.SL_smul_slash, UpperHalfPlane.peterssonInner_smul_left,
    UpperHalfPlane.peterssonInner_smul_right, ← mul_assoc, hc, one_mul]

private theorem peterssonCuspMod_eq_peterssonInner {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod f g =
      UpperHalfPlane.peterssonInner k
        (⋃ q : SL(2, ℤ) ⧸ Γ.withCenter, ((q.out)⁻¹ • ModularGroup.fdo)) ⇑f ⇑g := by
  rw [UpperHalfPlane.peterssonInner_def, integral_iUnion_fintype
    (fun q ↦ (ModularGroup.isOpen_smul_fdo _).measurableSet)
    (ModularGroup.pairwise_disjoint_smul_fdo_out_withCenter Γ)
    (fun q ↦ (UpperHalfPlane.integrableOn_petersson_sl_smul_fd_left
      k (Γ.map (mapGL ℝ)) f g _).mono_set (Set.smul_set_mono ModularGroup.fdo_subset_fd)),
    peterssonCuspMod]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [UpperHalfPlane.peterssonInner_slash_slash_SL]
  have hae : ((((q.out)⁻¹ : SL(2, ℤ)) • ModularGroup.fd : Set ℍ)) =ᵐ[volume]
      (((q.out)⁻¹ : SL(2, ℤ)) • ModularGroup.fdo) := by
    rw [ModularGroup.sl_smul_set, ModularGroup.sl_smul_set]
    exact (MeasureTheory.smul_set_ae_eq _).mpr ModularGroup.fd_ae_eq_fdo
  rw [UpperHalfPlane.peterssonInner_congr_set hae, UpperHalfPlane.peterssonInner_def]

private theorem peterssonCuspMod_slash_of_inv_conjAct_eq {Γ Γ' : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Γ'.FiniteIndex] {k : ℤ} {α : GL (Fin 2) ℝ}
    (hdet : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det)
    (hα : ConjAct.toConjAct α⁻¹ • Γ'.map (mapGL ℝ) = Γ.map (mapGL ℝ))
    {f : CuspForm (Γ'.map (mapGL ℝ)) k} {g : ModularForm (Γ'.map (mapGL ℝ)) k}
    {F : CuspForm (Γ.map (mapGL ℝ)) k} {G : ModularForm (Γ.map (mapGL ℝ)) k}
    (hF : ⇑F = ⇑f ∣[k] α) (hG : ⇑G = ⇑g ∣[k] α) :
    peterssonCuspMod F G =
      ((α : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) * peterssonCuspMod f g := by
  rw [peterssonCuspMod_eq_peterssonInner, peterssonCuspMod_eq_peterssonInner, hF, hG,
    UpperHalfPlane.peterssonInner_slash_slash_of_det_pos k hdet,
    UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain k f g
      (ModularGroup.isFundamentalDomain_smul_of_inv_conjAct_eq hα
        (ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ))
      (ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ')]

/-- Coset-product bijection decomposing $\mathrm{SL}_2(\mathbb{Z}) / (\Gamma')^{\pm}$ across an
intermediate finite-index subgroup $\Gamma' \le \Gamma \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem exists_trace_coset_bij {Γ Γ' : Subgroup SL(2, ℤ)}
    (hle : Γ' ≤ Γ) (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    {ι : Type*} (γ : ι → Γ)
    (hγ : Function.Bijective fun i ↦ (QuotientGroup.mk (γ i) : Γ ⧸ Γ'.subgroupOf Γ)) :
    Function.Bijective (fun x : (SL(2, ℤ) ⧸ Γ.withCenter) × ι ↦
      (QuotientGroup.mk (x.1.out * (γ x.2 : SL(2, ℤ))) : SL(2, ℤ) ⧸ Γ'.withCenter)) := by
  have hwc : Γ'.withCenter ≤ Γ.withCenter :=
    Subgroup.withCenter_le_iff.mpr ⟨hle.trans Γ.le_withCenter, Γ.center_le_withCenter⟩
  let j : ι → Γ.withCenter ⧸ Γ'.withCenter.subgroupOf Γ.withCenter :=
    fun i ↦ QuotientGroup.mk ⟨γ i, Γ.le_withCenter (γ i).2⟩
  have hj : Function.Bijective j := by
    refine ⟨fun i i' hii' ↦ hγ.1 (QuotientGroup.eq.mpr ?_), fun q ↦ ?_⟩
    · have hx : (γ i : SL(2, ℤ))⁻¹ * γ i' ∈ Γ ⊓ Γ'.withCenter :=
        ⟨Γ.mul_mem (Γ.inv_mem (γ i).2) (γ i').2,
          Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq (s := Γ'.withCenter.subgroupOf _)).mp hii')⟩
      rwa [Subgroup.inf_withCenter_eq_of_le hle hneg] at hx
    · obtain ⟨x, hx, hsign⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp q.out.2
      obtain ⟨i, hi⟩ := hγ.2 (QuotientGroup.mk ⟨x, hx⟩)
      have hix : (γ i : SL(2, ℤ))⁻¹ * x ∈ Γ' := by
        have := (QuotientGroup.eq (s := Γ'.subgroupOf Γ)).mp hi
        rwa [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at this
      refine ⟨i, ?_⟩
      rw [← QuotientGroup.out_eq' q]
      refine QuotientGroup.eq.mpr (Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mpr
        ⟨_, hix, ?_⟩)
      rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      rcases hsign with hsign | hsign
      · rw [hsign]
        exact Or.inl rfl
      · rw [hsign]
        exact Or.inr (mul_neg _ _)
  exact (Subgroup.quotientEquivProdOfLE' hwc Quotient.out Quotient.out_eq').symm.bijective.comp
    (Function.bijective_id.prodMap hj)

private theorem peterssonCuspMod_trace_left {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ'.FiniteIndex]
    [𝒢.IsFiniteRelIndex (Γ.map (mapGL ℝ))] {k : ℤ}
    (hΓ' : Γ'.map (mapGL ℝ) = 𝒢 ⊓ Γ.map (mapGL ℝ))
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    (h : CuspForm 𝒢 k) (g : ModularForm (Γ.map (mapGL ℝ)) k) :
    peterssonCuspMod (CuspForm.trace (Γ.map (mapGL ℝ)) h) g =
      peterssonCuspMod (CuspForm.restrict (hΓ'.trans_le inf_le_left) h)
        (ModularForm.restrict (hΓ'.trans_le inf_le_right) g) := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  have hle : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective hinj).mp (hΓ'.trans_le inf_le_right)
  set e := Subgroup.equivMapOfInjective Γ (mapGL ℝ) hinj
  have key : ∀ y : Γ.map (mapGL ℝ), ((e.symm y : Γ) : SL(2, ℤ)) ∈ Γ' ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
    intro y
    have hy : mapGL ℝ ((e.symm y : Γ) : SL(2, ℤ)) = y := by
      rw [← Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
    rw [← Subgroup.mem_map_iff_mem hinj, hΓ', Subgroup.mem_inf, hy]
    exact and_iff_left y.2
  let : Fintype (Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) := Fintype.ofFinite _
  let E : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ≃ Γ ⧸ Γ'.subgroupOf Γ :=
    Quotient.congr e.symm.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv,
        ← map_mul, key]
  have hE : (fun q ↦ (QuotientGroup.mk (e.symm q.out) : Γ ⧸ Γ'.subgroupOf Γ)) = E := by
    funext q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  let γ := fun q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ↦ e.symm q.out
  have hΦ := exists_trace_coset_bij hle hneg γ (hE ▸ E.bijective)
  rw [peterssonCuspMod, peterssonCuspMod, ← (Equiv.ofBijective _ hΦ).sum_comp,
    Fintype.sum_prod_type]
  have htrace : ⇑(CuspForm.trace (Γ.map (mapGL ℝ)) h) =
      ∑ i, ⇑(CuspForm.restrict (hΓ'.trans_le inf_le_left) h) ∣[k] ((γ i : SL(2, ℤ)))⁻¹ := by
    rw [CuspForm.coe_trace]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : (((γ q : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = (q.out : GL (Fin 2) ℝ) :=
      (Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj _).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply _))
    conv_lhs => rw [← Quotient.out_eq q]
    rw [SlashInvariantForm.quotientFunc_mk, CuspForm.coe_restrict, ModularForm.SL_slash,
      map_inv, map_inv, hq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsummand : ∀ i, (⇑g ∣[k] (p.out)⁻¹) = (⇑g ∣[k] ((γ i : SL(2, ℤ))⁻¹ * (p.out)⁻¹)) :=
    fun i ↦ by
      rw [SlashAction.slash_mul, SlashInvariantFormClass.SL_slash_eq g _ (Γ.inv_mem (γ i).2)]
  rw [htrace, SlashAction.sum_slash, UpperHalfPlane.peterssonInner_sum_left k ModularGroup.fd
    Finset.univ _ _ fun i _ ↦ by
      rw [hsummand i, ← SlashAction.slash_mul]
      simpa only [ModularForm.coe_restrict] using
        UpperHalfPlane.integrableOn_petersson_slash_left k _
          (CuspForm.restrict (hΓ'.trans_le inf_le_left) h)
          (ModularForm.restrict (hΓ'.trans_le inf_le_right) g) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [Equiv.ofBijective]
  rw [peterssonCuspMod_slash_inv_out, _root_.mul_inv_rev, hsummand i,
    ModularForm.coe_restrict, SlashAction.slash_mul, SlashAction.slash_mul]

private theorem peterssonCuspMod_trace_right {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    {Γ Γ' : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [Γ'.FiniteIndex]
    [𝒢.IsFiniteRelIndex (Γ.map (mapGL ℝ))] {k : ℤ}
    (hΓ' : Γ'.map (mapGL ℝ) = 𝒢 ⊓ Γ.map (mapGL ℝ))
    (hneg : (-1 : SL(2, ℤ)) ∈ Γ → (-1 : SL(2, ℤ)) ∈ Γ')
    (f : CuspForm (Γ.map (mapGL ℝ)) k) (h : ModularForm 𝒢 k) :
    peterssonCuspMod f (ModularForm.trace (Γ.map (mapGL ℝ)) h) =
      peterssonCuspMod (CuspForm.restrict (hΓ'.trans_le inf_le_right) f)
        (ModularForm.restrict (hΓ'.trans_le inf_le_left) h) := by
  have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := mapGL_injective
  have hle : Γ' ≤ Γ := (Subgroup.map_le_map_iff_of_injective hinj).mp (hΓ'.trans_le inf_le_right)
  set e := Subgroup.equivMapOfInjective Γ (mapGL ℝ) hinj
  have key : ∀ y : Γ.map (mapGL ℝ), ((e.symm y : Γ) : SL(2, ℤ)) ∈ Γ' ↔ (y : GL (Fin 2) ℝ) ∈ 𝒢 := by
    intro y
    have hy : mapGL ℝ ((e.symm y : Γ) : SL(2, ℤ)) = y := by
      rw [← Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj, MulEquiv.apply_symm_apply]
    rw [← Subgroup.mem_map_iff_mem hinj, hΓ', Subgroup.mem_inf, hy]
    exact and_iff_left y.2
  let : Fintype (Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ))) := Fintype.ofFinite _
  let E : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ≃ Γ ⧸ Γ'.subgroupOf Γ :=
    Quotient.congr e.symm.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_inv,
        ← map_mul, key]
  have hE : (fun q ↦ (QuotientGroup.mk (e.symm q.out) : Γ ⧸ Γ'.subgroupOf Γ)) = E := by
    funext q
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  let γ := fun q : Γ.map (mapGL ℝ) ⧸ 𝒢.subgroupOf (Γ.map (mapGL ℝ)) ↦ e.symm q.out
  have hΦ := exists_trace_coset_bij hle hneg γ (hE ▸ E.bijective)
  rw [peterssonCuspMod, peterssonCuspMod, ← (Equiv.ofBijective _ hΦ).sum_comp,
    Fintype.sum_prod_type]
  have htrace : ⇑(ModularForm.trace (Γ.map (mapGL ℝ)) h) =
      ∑ i, ⇑(ModularForm.restrict (hΓ'.trans_le inf_le_left) h) ∣[k] ((γ i : SL(2, ℤ)))⁻¹ := by
    rw [ModularForm.coe_trace]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : (((γ q : Γ) : SL(2, ℤ)) : GL (Fin 2) ℝ) = (q.out : GL (Fin 2) ℝ) :=
      (Subgroup.coe_equivMapOfInjective_apply Γ (mapGL ℝ) hinj _).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply _))
    conv_lhs => rw [← Quotient.out_eq q]
    rw [SlashInvariantForm.quotientFunc_mk, ModularForm.coe_restrict, ModularForm.SL_slash,
      map_inv, map_inv, hq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsummand : ∀ i, (⇑f ∣[k] (p.out)⁻¹) = (⇑f ∣[k] ((γ i : SL(2, ℤ))⁻¹ * (p.out)⁻¹)) :=
    fun i ↦ by
      rw [SlashAction.slash_mul, SlashInvariantFormClass.SL_slash_eq f _ (Γ.inv_mem (γ i).2)]
  rw [htrace, SlashAction.sum_slash, UpperHalfPlane.peterssonInner_sum_right k ModularGroup.fd
    Finset.univ _ _ fun i _ ↦ by
      rw [hsummand i, ← SlashAction.slash_mul]
      simpa only [CuspForm.coe_restrict] using
        UpperHalfPlane.integrableOn_petersson_slash_left k _
          (CuspForm.restrict (hΓ'.trans_le inf_le_right) f)
          (ModularForm.restrict (hΓ'.trans_le inf_le_left) h) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [Equiv.ofBijective]
  rw [peterssonCuspMod_slash_inv_out, _root_.mul_inv_rev, hsummand i,
    CuspForm.coe_restrict, SlashAction.slash_mul, SlashAction.slash_mul]

private theorem peterssonCuspMod_heckeTNat_of_mem_modFormCharSpace {M n : ℕ}
    [NeZero M] [NeZero n] (k : ℤ) {χ : (ZMod M)ˣ →* ℂˣ} (hn : n.Coprime M)
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) k)
    {g : ModularForm ((Gamma1 M).map (mapGL ℝ)) k} (hg : g ∈ TauCeti.modFormCharSpace k χ) :
    peterssonCuspMod (heckeTCuspNat k n f) g =
      (χ (ZMod.unitOfCoprime n hn) : ℂ)⁻¹ * peterssonCuspMod f (heckeTNat k n g) := by
  let φ := Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)
  set α : GL (Fin 2) ℝ := φ (HeckeRing.GLn.natDiagGL 2 ![1, n])
  have _ := isFiniteRelIndex_adjugate_natDiagGL hn
  have hdet : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det := by
    have h : α ∈ Matrix.GLPos (Fin 2) ℝ :=
      (Matrix.GeneralLinearGroup.map_mem_glpos_iff
        (f := algebraMap ℚ ℝ) Rat.cast_strictMono.monotone).mpr
        (HeckeRing.GLn.posDetInt_le_glpos 2 (HeckeRing.GLn.natDiagGL_mem_posDetInt 2 ![1, n]))
    rwa [Matrix.mem_glpos] at h
  set 𝒢₁ := ConjAct.toConjAct α⁻¹ • (Gamma1 M).map (mapGL ℝ)
  set 𝒢₂ := ConjAct.toConjAct α.adjugate⁻¹ • (Gamma1 M).map (mapGL ℝ)
  have h₃ : (Gamma1 M ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₁ ⊓ (Gamma1 M).map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have h₃' : (Gamma1 M ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) = 𝒢₂ ⊓ (Gamma1 M).map (mapGL ℝ) := by
    rw [Subgroup.map_inf_comap, inf_comm]
  have _ := Subgroup.finiteIndex_inf_comap (Gamma1 M) 𝒢₁ (mapGL ℝ)
  have _ := Subgroup.finiteIndex_inf_comap (Gamma1 M) 𝒢₂ (mapGL ℝ)
  have hc_neg : (-1 : GL (Fin 2) ℝ) ∈ Subgroup.center (GL (Fin 2) ℝ) :=
    Subgroup.mem_center_iff.mpr fun x ↦ by rw [mul_neg_one, neg_one_mul]
  have hneg₁ : (-1 : SL(2, ℤ)) ∈ Gamma1 M → (-1 : SL(2, ℤ)) ∈ Gamma1 M ⊓ 𝒢₁.comap (mapGL ℝ) :=
    fun h ↦ Subgroup.mem_inf.mpr ⟨h, Subgroup.mem_comap.mpr <| by
      rw [mapGL_neg_one]
      exact Subgroup.mem_conjAct_smul_of_mem_center hc_neg _ ⟨-1, h, mapGL_neg_one⟩⟩
  have hneg₂ : (-1 : SL(2, ℤ)) ∈ Gamma1 M → (-1 : SL(2, ℤ)) ∈ Gamma1 M ⊓ 𝒢₂.comap (mapGL ℝ) :=
    fun h ↦ Subgroup.mem_inf.mpr ⟨h, Subgroup.mem_comap.mpr <| by
      rw [mapGL_neg_one]
      exact Subgroup.mem_conjAct_smul_of_mem_center hc_neg _ ⟨-1, h, mapGL_neg_one⟩⟩
  have hconj : ConjAct.toConjAct α⁻¹ • (Gamma1 M ⊓ 𝒢₂.comap (mapGL ℝ)).map (mapGL ℝ) =
      (Gamma1 M ⊓ 𝒢₁.comap (mapGL ℝ)).map (mapGL ℝ) := by
    have hmul : α⁻¹ * α.adjugate⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α)⁻¹ := by
      rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, _root_.mul_inv_rev, inv_inv,
        inv_mul_cancel_left, map_inv]
    have hc : Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α)⁻¹ ∈
        Subgroup.center (GL (Fin 2) ℝ) :=
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr ⟨_, rfl⟩
    rw [Subgroup.map_inf_comap, Subgroup.map_inf_comap, Subgroup.smul_inf, ← mul_smul, ← map_mul,
      hmul, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.center_le_normalizer _ hc),
      inf_comm ((Gamma1 M).map (mapGL ℝ)), inf_comm]
  have hscal : α.adjugate * α =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Matrix.GeneralLinearGroup.det α) := by
    rw [Matrix.GeneralLinearGroup.adjugate_eq_scalar_mul_inv, inv_mul_cancel_right]
  set d : ℂ := ((α : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2)
  have hd : d ≠ 0 := zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hdet.ne')
  have hC := peterssonCuspMod_slash_of_inv_conjAct_eq hdet hconj
    (f := CuspForm.restrict (h₃'.trans_le inf_le_right) f)
    (g := ModularForm.restrict (h₃'.trans_le inf_le_left) (ModularForm.translate g α.adjugate))
    (F := CuspForm.restrict (h₃.trans_le inf_le_left) (CuspForm.translate f α))
    (G := d • ModularForm.restrict (h₃.trans_le inf_le_right) g)
    (by rw [CuspForm.coe_restrict, CuspForm.coe_translate, CuspForm.coe_restrict])
    (by rw [ModularForm.coe_restrict, ModularForm.coe_translate, ← SlashAction.slash_mul, hscal,
      ModularForm.slash_scalar, FunLike.coe_smul, ModularForm.coe_restrict,
      Matrix.GeneralLinearGroup.val_det_apply])
  rw [peterssonCuspMod_smul_right] at hC
  have hadj_tr : peterssonCuspMod (CuspForm.trace ((Gamma1 M).map (mapGL ℝ))
      (CuspForm.translate f α)) g =
      peterssonCuspMod f
        (ModularForm.trace ((Gamma1 M).map (mapGL ℝ)) (ModularForm.translate g α.adjugate)) := by
    rw [peterssonCuspMod_trace_left h₃ hneg₁, mul_left_cancel₀ hd hC,
      ← peterssonCuspMod_trace_right h₃' hneg₂]
  have hcomm := DFunLike.congr_fun
    (commute_heckeTNat_diamondOp k n (ZMod.unitOfCoprime n hn)⁻¹).eq g
  simp only [mul_apply_eq_comp] at hcomm
  rw [TauCeti.heckeTCuspNat_eq_trace_translate, hadj_tr,
    trace_translate_adjugate_natDiagGL_eq_diamondOp_heckeTNat k hn g, ← hcomm,
    TauCeti.diamondOp_apply_of_mem_modFormCharSpace k χ _ hg, map_smul, map_inv,
    Units.val_inv_eq_inv_val, peterssonCuspMod_smul_right]

private def polyEnd {V : Type*} [AddCommGroup V] [Module ℂ V] {K : IntermediateField ℚ ℂ}
    (T : Module.End ℂ V) (Q : Polynomial K) : Module.End ℂ V :=
  Q.sum fun d c ↦ (c : ℂ) • (T ^ d)

private theorem polyEnd_apply_eig {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K : IntermediateField ℚ ℂ} (T : Module.End ℂ V) (Q : Polynomial K) {v : V} {μ : ℂ}
    (hv : T v = μ • v) :
    polyEnd T Q v = Polynomial.aeval μ Q • v := by
  have hpow : ∀ d : ℕ, (T ^ d) v = (μ ^ d) • v := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  rw [polyEnd, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hpow, Finset.sum_smul, smul_smul,
    Polynomial.sum_def]
  rfl

private theorem polyEnd_intertwine {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {K : IntermediateField ℚ ℂ}
    (ι : W →ₗ[ℂ] V) (TW : Module.End ℂ W) (TV : Module.End ℂ V)
    (hι : ∀ w, ι (TW w) = TV (ι w)) (Q : Polynomial K) (w : W) :
    ι (polyEnd TW Q w) = polyEnd TV Q (ι w) := by
  have hpow : ∀ d : ℕ, ι ((TW ^ d) w) = (TV ^ d) (ι w) := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hι, ih]
  simp only [polyEnd, Polynomial.sum_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, hpow]

private theorem heckeTNat_mem_modFormCharSpace {M p : ℕ} [NeZero M] [NeZero p] (k : ℤ)
    (χ : (ZMod M)ˣ →* ℂˣ) {g : ModularForm ((Gamma1 M).map (mapGL ℝ)) k}
    (hg : g ∈ TauCeti.modFormCharSpace k χ) :
    heckeTNat k p g ∈ TauCeti.modFormCharSpace k χ := by
  rw [TauCeti.mem_modFormCharSpace_iff]
  intro d
  rw [TauCeti.diamondOpHom_apply, ← mul_apply_eq_comp, ← (commute_heckeTNat_diamondOp k p d).eq,
    mul_apply_eq_comp, TauCeti.diamondOp_apply_of_mem_modFormCharSpace k χ d hg, map_smul]

private theorem polyEnd_heckeTNat_preserves {M p : ℕ} [NeZero M] (hp : p.Prime)
    (hpM : p.Coprime M) {k : ℕ} {K : IntermediateField ℚ ℂ}
    {χ : (ZMod M)ˣ →* ℂˣ} (hχK : (χ (ZMod.unitOfCoprime p hpM) : ℂ) ∈ K)
    (Q : Polynomial K) {g : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)}
    (hg : g ∈ TauCeti.modFormCharSpace (k : ℤ) χ)
    (hc : ∀ m, (qExpansion 1 g).coeff m ∈ K) :
    have : NeZero p := ⟨hp.ne_zero⟩
    polyEnd (heckeTNat (k : ℤ) p) Q g ∈ TauCeti.modFormCharSpace (k : ℤ) χ ∧
      ∀ m, (qExpansion 1 (polyEnd (heckeTNat (k : ℤ) p) Q g)).coeff m ∈ K := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hstep : ∀ {h : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)},
      h ∈ TauCeti.modFormCharSpace (k : ℤ) χ → (∀ m, (qExpansion 1 h).coeff m ∈ K) →
      heckeTNat (k : ℤ) p h ∈ TauCeti.modFormCharSpace (k : ℤ) χ ∧
        ∀ m, (qExpansion 1 (heckeTNat (k : ℤ) p h)).coeff m ∈ K := by
    intro h hh hch
    refine ⟨heckeTNat_mem_modFormCharSpace (k : ℤ) χ hh, fun m ↦ ?_⟩
    rw [heckeTNat_def,
      qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
        (k : ℤ) hp hpM χ hh m]
    refine K.add_mem (hch (p * m)) ?_
    split_ifs
    · exact K.mul_mem (K.mul_mem hχK (zpow_mem (K.natCast_mem p) _)) (hch (m / p))
    · exact K.zero_mem
  have hpow : ∀ d : ℕ,
      ((heckeTNat (k : ℤ) p ^ d) g) ∈ TauCeti.modFormCharSpace (k : ℤ) χ ∧
        ∀ m, (qExpansion 1 ((heckeTNat (k : ℤ) p ^ d) g)).coeff m ∈ K := fun d ↦ by
    induction d with
    | zero => exact ⟨hg, hc⟩
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hstep ih.1 ih.2
  have hΓ := TauCeti.one_mem_strictPeriods_Gamma1_map M
  refine ⟨?_, fun m ↦ ?_⟩
  · dsimp only [polyEnd]
    rw [Polynomial.sum_def, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hpow d).1
  · dsimp only [polyEnd]
    rw [Polynomial.sum_def, LinearMap.sum_apply, qExpansion_finset_sum_coeff]
    refine K.sum_mem fun d _ ↦ ?_
    rw [LinearMap.smul_apply, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ,
      PowerSeries.coeff_smul, smul_eq_mul]
    exact K.mul_mem (Q.coeff d).2 ((hpow d).2 m)

private theorem isIntegral_dirichletChar_apply {L : ℕ} [NeZero L]
    (χ : DirichletCharacter ℂ L) (n : ℕ) :
    IsIntegral ℤ (χ n) := by
  by_cases hn : IsUnit (n : ZMod L)
  · obtain ⟨u, hu⟩ := hn
    refine ⟨Polynomial.X ^ Fintype.card (ZMod L)ˣ - 1,
      Polynomial.monic_X_pow_sub_C (1 : ℤ) Fintype.card_ne_zero, ?_⟩
    have hpow : (χ (u : ZMod L)) ^ Fintype.card (ZMod L)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    rw [← hu, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hpow, sub_self]
  · rw [MulChar.map_nonunit _ hn]
    exact isIntegral_zero

private theorem twistedDivisorSum_prime_mul {u v : ℕ} (e : ℕ)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) {p : ℕ} (hp : p.Prime)
    {r : ℕ} (hr0 : r ≠ 0) :
    DirichletCharacter.twistedDivisorSum e ψ φ (p * r) +
        (if p ∣ r then
          (ψ p * φ p * (p : ℂ) ^ e) * DirichletCharacter.twistedDivisorSum e ψ φ (r / p)
        else 0) =
      (ψ p + φ p * (p : ℂ) ^ e) * DirichletCharacter.twistedDivisorSum e ψ φ r := by
  set a := r.factorization p
  set m := r / p ^ a
  have hpa_dvd : p ^ a ∣ r := Nat.ordProj_dvd r p
  have hr_eq : p ^ a * m = r := Nat.mul_div_cancel' hpa_dvd
  have hpm : p.Coprime m := Nat.coprime_ordCompl hp hr0
  have hmult := DirichletCharacter.isMultiplicative_twistedDivisorSum e ψ φ
  have hpr_eq : p * r = p ^ (a + 1) * m := by
    rw [← hr_eq, pow_succ', mul_assoc]
  rw [hpr_eq, hmult.map_mul_of_coprime (hpm.pow_left (a + 1))]
  conv_rhs => rw [← hr_eq, hmult.map_mul_of_coprime (hpm.pow_left a)]
  rcases eq_or_ne a 0 with ha0 | ha_ne
  · have hp_not_r : ¬ p ∣ r := fun hd ↦
      (Nat.Prime.factorization_pos_of_dvd hp hr0 hd).ne' ha0
    rw [ite_eq_right hp_not_r, add_zero, ha0, zero_add, pow_one, pow_zero,
      DirichletCharacter.twistedDivisorSum_one, one_mul,
      DirichletCharacter.twistedDivisorSum_apply_prime e ψ φ hp]
  · obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
    have hp_dvd_r : p ∣ r := by
      rw [← hr_eq, hw, pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right p _) m
    have hr_div_p : r / p = p ^ w * m := by
      rw [← hr_eq, hw, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [ite_eq_left hp_dvd_r, hr_div_p, hmult.map_mul_of_coprime (hpm.pow_left w), hw]
    suffices hpp : DirichletCharacter.twistedDivisorSum e ψ φ (p ^ (w + 2)) +
        ψ p * φ p * (p : ℂ) ^ e * DirichletCharacter.twistedDivisorSum e ψ φ (p ^ w) =
        (ψ p + φ p * (p : ℂ) ^ e) *
          DirichletCharacter.twistedDivisorSum e ψ φ (p ^ (w + 1)) by
      linear_combination hpp * DirichletCharacter.twistedDivisorSum e ψ φ m
    have hstep : ∀ n : ℕ, DirichletCharacter.twistedDivisorSum e ψ φ (p ^ (n + 1)) =
        ψ p ^ (n + 1) + φ p * (p : ℂ) ^ e *
          DirichletCharacter.twistedDivisorSum e ψ φ (p ^ n) := fun n ↦ by
      rw [DirichletCharacter.twistedDivisorSum_apply_prime_pow e ψ φ (n + 1) hp,
        DirichletCharacter.twistedDivisorSum_apply_prime_pow e ψ φ n hp,
        Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [Nat.sub_zero, zero_mul, pow_zero, mul_one, Nat.succ_sub_succ]
      refine congrArg (ψ p ^ (n + 1) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [pow_succ, add_one_mul, pow_add]
      ring
    rw [show w + 2 = (w + 1) + 1 from rfl, hstep (w + 1), hstep w]
    ring

private theorem heckeTNat_charIndex_form {M k p : ℕ} [NeZero M] (hk : 3 ≤ (k : ℤ))
    (a : TauCeti.EisensteinSeries.CharIndex M k) (hp : p.Prime) (hpM : p.Coprime M) :
    have : NeZero p := ⟨hp.ne_zero⟩
    heckeTNat (k : ℤ) p (a.form hk) =
      (a.psi p + a.phi p * (p : ℂ) ^ (k - 1)) • a.form hk := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hΓ := TauCeti.one_mem_strictPeriods_Gamma1_map M
  have htp : p.Coprime a.t := hpM.coprime_dvd_right a.t_dvd
  have hmem := a.form_mem_modFormCharSpace hk
  have hneb : (a.nebentypus (ZMod.unitOfCoprime p hpM) : ℂ) = a.psi p * a.phi p := by
    rw [a.nebentypus_def, MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime, MulChar.mul_apply,
      DirichletCharacter.changeLevel_natCast_of_coprime a.u_dvd a.psi hpM,
      DirichletCharacter.changeLevel_natCast_of_coprime a.v_dvd a.phi hpM]
  apply TauCeti.ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos hΓ (by omega)
  intro m hm
  rw [heckeTNat_def,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
      (k : ℤ) hp hpM a.nebentypus hmem m,
    FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul, smul_eq_mul,
    hneb]
  have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hk_sub, zpow_natCast]
  by_cases htm : a.t ∣ m
  · obtain ⟨r, rfl⟩ := htm
    have hr0 : r ≠ 0 := fun h0 ↦ hm.ne' (by rw [h0, mul_zero])
    have ht_pos : 0 < a.t := Nat.pos_of_ne_zero fun h0 ↦ hm.ne' (by rw [h0, zero_mul])
    have hpm_ne : p * (a.t * r) ≠ 0 := mul_ne_zero hp.ne_zero hm.ne'
    have ht_pm : a.t ∣ p * (a.t * r) := ⟨p * r, by ring⟩
    have hdiv_pm : p * (a.t * r) / a.t = p * r := by
      rw [show p * (a.t * r) = a.t * (p * r) by ring, Nat.mul_div_cancel_left _ ht_pos]
    rw [a.qExpansion_form_coeff hk hpm_ne, ite_eq_left ht_pm, hdiv_pm,
      a.qExpansion_form_coeff hk hm.ne', ite_eq_left (dvd_mul_right a.t r),
      Nat.mul_div_cancel_left _ ht_pos]
    have hrec := twistedDivisorSum_prime_mul (k - 1) a.psi a.phi hp hr0
    by_cases hpr : p ∣ r
    · obtain ⟨s, rfl⟩ := hpr
      have hs0 : s ≠ 0 := fun h0 ↦ hr0 (by rw [h0, mul_zero])
      have hpm_div : p ∣ a.t * (p * s) := ⟨a.t * s, by ring⟩
      have hquot : a.t * (p * s) / p = a.t * s := by
        rw [show a.t * (p * s) = p * (a.t * s) by ring, Nat.mul_div_cancel_left _ hp.pos]
      have hts_ne : a.t * s ≠ 0 := mul_ne_zero ht_pos.ne' hs0
      rw [ite_eq_left hpm_div, hquot, a.qExpansion_form_coeff hk hts_ne,
        ite_eq_left (dvd_mul_right a.t s), Nat.mul_div_cancel_left _ ht_pos]
      rw [ite_eq_left (dvd_mul_right p s), Nat.mul_div_cancel_left _ hp.pos] at hrec
      linear_combination hrec
    · have hp_not_m : ¬ p ∣ a.t * r := fun hd ↦ hpr (htp.dvd_of_dvd_mul_left hd)
      rw [ite_eq_right hp_not_m]
      rw [ite_eq_right hpr] at hrec
      linear_combination hrec
  · have hpm_ne : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm.ne'
    have ht_not_pm : ¬ a.t ∣ p * m := fun hd ↦ htm (htp.symm.dvd_of_dvd_mul_left hd)
    rw [a.qExpansion_form_coeff hk hpm_ne, ite_eq_right ht_not_pm,
      a.qExpansion_form_coeff hk hm.ne', ite_eq_right htm, mul_zero, zero_add]
    split_ifs with hpm
    · obtain ⟨s, rfl⟩ := hpm
      have hs0 : s ≠ 0 := fun h0 ↦ hm.ne' (by rw [h0, mul_zero])
      have hts : ¬ a.t ∣ s := fun hd ↦ htm (hd.trans (dvd_mul_left s p))
      rw [Nat.mul_div_cancel_left _ hp.pos, a.qExpansion_form_coeff hk hs0, ite_eq_right hts,
        mul_zero]
    · rfl

private theorem exists_good_prime_eisenstein_sep {N M k : ℕ} [NeZero N] [NeZero M]
    (f : HeckeRing.GL2.Newform N (k : ℤ)) (hk4 : 4 ≤ k) :
    ∃ (p : ℕ), p.Prime ∧ p.Coprime M ∧
      ∀ a : TauCeti.EisensteinSeries.CharIndex M k,
        a.psi p + a.phi p * (p : ℂ) ^ (k - 1) ≠
          conj ((qExpansion 1 f.toCuspForm).coeff p) := by
  obtain ⟨C, hC_event⟩ := (CuspFormClass.qExpansion_isBigO f.toCuspForm).bound
  rw [Filter.eventually_atTop] at hC_event
  obtain ⟨B, hB⟩ := hC_event
  let C0 : ℝ := max C 0
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max M (max B (Nat.ceil C0 + 3)) + 1)
  have hpM_gt : M < p := lt_of_le_of_lt (le_max_left _ _) hp_ge
  have hpB : B ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_of_lt hp_ge)
  have hpC : Nat.ceil C0 + 3 < p :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hp_ge
  have hpM : p.Coprime M := hp.coprime_iff_not_dvd.mpr fun hd ↦
    not_le_of_gt hpM_gt (Nat.le_of_dvd (NeZero.pos M) hd)
  refine ⟨p, hp, hpM, fun a heq ↦ ?_⟩
  have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hbd := hB p hpB
  rw [strictWidthInfty_Gamma1] at hbd
  have hnorm_f : ‖conj ((qExpansion 1 f.toCuspForm).coeff p)‖ ≤ C0 * (p : ℝ) ^ (k - 2) := by
    rw [RCLike.norm_conj]
    have h1 : ‖(p : ℝ) ^ ((k : ℤ) / (2 : ℝ))‖ = (p : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
      rfl
    rw [h1] at hbd
    refine hbd.trans (le_trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)) ?_)
    rw [← Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1p ?_) (le_max_right C 0)
    have hk4' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    rw [Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    linarith
  let _ : NeZero a.v := NeZero.of_dvd a.v_dvd
  let _ : NeZero a.u := NeZero.of_dvd a.u_dvd
  have hpv : p.Coprime a.v := hpM.coprime_dvd_right a.v_dvd
  have hpu : p.Coprime a.u := hpM.coprime_dvd_right a.u_dvd
  have hnorm_phi : ‖a.phi p‖ = 1 := by
    have hu : (p : ZMod a.v) = (ZMod.unitOfCoprime p hpv : ZMod a.v) :=
      (ZMod.coe_unitOfCoprime p hpv).symm
    rw [hu]
    exact DirichletCharacter.unit_norm_eq_one a.phi _
  have hnorm_psi : ‖a.psi p‖ = 1 := by
    have hu : (p : ZMod a.u) = (ZMod.unitOfCoprime p hpu : ZMod a.u) :=
      (ZMod.coe_unitOfCoprime p hpu).symm
    rw [hu]
    exact DirichletCharacter.unit_norm_eq_one a.psi _
  have hlow : (p : ℝ) ^ (k - 1) - 1 ≤ ‖a.psi p + a.phi p * (p : ℂ) ^ (k - 1)‖ := by
    have htri := norm_sub_norm_le (a.phi p * (p : ℂ) ^ (k - 1)) (-a.psi p)
    rw [sub_neg_eq_add, add_comm (a.phi p * _), norm_mul, hnorm_phi, one_mul, norm_neg,
      hnorm_psi, norm_pow, Complex.norm_natCast] at htri
    exact htri
  have hgt : C0 * (p : ℝ) ^ (k - 2) < (p : ℝ) ^ (k - 1) - 1 := by
    have hceil : C0 + 3 ≤ (Nat.ceil C0 : ℝ) + 3 := by linarith [Nat.le_ceil C0]
    have hpC_r : (Nat.ceil C0 : ℝ) + 3 < (p : ℝ) := by exact_mod_cast hpC
    have hpk2 : (1 : ℝ) ≤ (p : ℝ) ^ (k - 2) := one_le_pow₀ h1p
    have hsplit : (p : ℝ) ^ (k - 1) = (p : ℝ) * (p : ℝ) ^ (k - 2) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, pow_succ']
    rw [hsplit]
    nlinarith
  rw [heq] at hlow
  linarith

private theorem conj_coeff_prime_mem_coefficientField {N p : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) (hp : p.Prime) (hpN : p.Coprime N) :
    conj ((qExpansion 1 f.toCuspForm).coeff p) ∈ TauCeti.CoefficientField f := by
  have hsat := f.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN
  have hχ_ne : f.dirichletLift p ≠ 0 := by
    rw [f.dirichletLift_apply_of_coprime hpN]
    exact Units.ne_zero _
  have heq : conj ((qExpansion 1 f.toCuspForm).coeff p) =
      (f.dirichletLift p)⁻¹ * (qExpansion 1 f.toCuspForm).coeff p := by
    apply mul_left_cancel₀ hχ_ne
    rw [← mul_assoc, mul_inv_cancel₀ hχ_ne, one_mul, ← hsat]
  rw [heq]
  exact (TauCeti.CoefficientField f).mul_mem
    ((TauCeti.CoefficientField f).inv_mem (newform_dirichletLift_mem_coefficientField f p))
    (TauCeti.coeff_mem_CoefficientField f ⟨p, hp.pos⟩)

private theorem peterssonCuspMod_restrict_conj_heckeTNat {N M p : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hp : p.Prime) (hpM : p.Coprime M) {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    {g : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)}
    (hg : g ∈ TauCeti.modFormCharSpace (k : ℤ) (f.conj.χ.comp (ZMod.unitsMap hNM))) :
    have : NeZero p := ⟨hp.ne_zero⟩
    peterssonCuspMod
        (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm)
        (heckeTNat (k : ℤ) p g) =
      conj ((qExpansion 1 f.toCuspForm).coeff p) *
        peterssonCuspMod
          (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm) g := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpN : p.Coprime N := hpM.coprime_dvd_right hNM
  set F := CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm
  have h1N : 1 * N ∣ M := by rwa [one_mul]
  have hTF : heckeTCuspNat (k : ℤ) p F = conj ((qExpansion 1 f.toCuspForm).coeff p) • F := by
    have hr := f.conj.toEigenformAwayFromLevel.heckeTCuspNat_levelRaise_eq_eigenvalue_smul
      h1N hp hpM
    rw [CuspForm.levelRaise_one, HeckeRing.GL2.Newform.eigenvalue_conj f ⟨p, hp.pos⟩ hpN,
      ← f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨p, hp.pos⟩ hpN,
      PNat.mk_coe] at hr
    exact hr
  have hadj := peterssonCuspMod_heckeTNat_of_mem_modFormCharSpace (k : ℤ) hpM F hg
  rw [hTF, peterssonCuspMod_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply] at hadj
  have hunits : ZMod.unitsMap hNM (ZMod.unitOfCoprime p hpM) = ZMod.unitOfCoprime p hpN := by
    ext
    simp [ZMod.unitsMap_def, ZMod.coe_unitOfCoprime]
  have hchar : ((f.conj.χ.comp (ZMod.unitsMap hNM) (ZMod.unitOfCoprime p hpM) : ℂ))⁻¹ =
      f.dirichletLift p := by
    rw [MonoidHom.comp_apply, hunits, HeckeRing.GL2.Newform.χ_conj, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, inv_inv, f.dirichletLift_apply_of_coprime hpN]
  rw [hchar, f.qExpansion_coeff_eq_dirichletLift_mul_conj hp hpN, mul_assoc] at hadj
  have hχ_ne : f.dirichletLift p ≠ 0 := by
    rw [f.dirichletLift_apply_of_coprime hpN]
    exact Units.ne_zero _
  exact (mul_left_cancel₀ hχ_ne hadj).symm

private theorem peterssonCuspMod_restrict_conj_polyEnd {N M p : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hp : p.Prime) (hpM : p.Coprime M) {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    (Q : Polynomial (TauCeti.CoefficientField f))
    {g : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)}
    (hg : g ∈ TauCeti.modFormCharSpace (k : ℤ) (f.conj.χ.comp (ZMod.unitsMap hNM))) :
    have : NeZero p := ⟨hp.ne_zero⟩
    peterssonCuspMod
        (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm)
        (polyEnd (heckeTNat (k : ℤ) p) Q g) =
      Polynomial.aeval (conj ((qExpansion 1 f.toCuspForm).coeff p)) Q *
        peterssonCuspMod
          (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm) g := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  set F := CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM) f.conj.toCuspForm
  set ξ := f.conj.χ.comp (ZMod.unitsMap hNM)
  set α := conj ((qExpansion 1 f.toCuspForm).coeff p)
  have hpow : ∀ d : ℕ, ((heckeTNat (k : ℤ) p ^ d) g) ∈ TauCeti.modFormCharSpace (k : ℤ) ξ ∧
      peterssonCuspMod F ((heckeTNat (k : ℤ) p ^ d) g) = α ^ d * peterssonCuspMod F g := fun d ↦ by
    induction d with
    | zero => simp [hg]
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp]
      refine ⟨heckeTNat_mem_modFormCharSpace (k : ℤ) ξ ih.1, ?_⟩
      rw [peterssonCuspMod_restrict_conj_heckeTNat hNM hp hpM f ih.1, ih.2, pow_succ', mul_assoc]
  have hsum_pm : ∀ (s : Finset ℕ) (h : ℕ → ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)),
      peterssonCuspMod F (∑ d ∈ s, h d) = ∑ d ∈ s, peterssonCuspMod F (h d) := by
    intro s h
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      simpa using peterssonCuspMod_smul_right 0 F 0
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, peterssonCuspMod_add_right, ih]
  dsimp only [polyEnd]
  rw [Polynomial.sum_def, LinearMap.sum_apply, hsum_pm,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [LinearMap.smul_apply, peterssonCuspMod_smul_right, (hpow d).2, mul_assoc]
  rfl

private theorem peterssonInnerCosets_restrict_levelRaise_prime {N q : ℕ} [NeZero N]
    [NeZero q] [NeZero (q * N)] (hq : q.Prime) (hqN : q.Coprime N) {k : ℕ}
    (f : HeckeRing.GL2.Newform N (k : ℤ)) :
    CuspForm.peterssonInnerCosets
        (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N q))
          f.conj.toCuspForm)
        (TauCeti.CuspForm.levelRaise q
          (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_refl (q * N)))
          f.conj.toCuspForm) /
      CuspForm.peterssonInnerCosets f.conj.toCuspForm f.conj.toCuspForm ∈
        TauCeti.CoefficientField f := by
  let M := q * N
  set Γ₂ : Subgroup SL(2, ℤ) := Gamma1 N ⊓ Gamma0 q
  have hM_Γ₂ : Gamma1 M ≤ Γ₂ :=
    le_inf (Gamma1_le_Gamma1_of_dvd (dvd_mul_left N q))
      ((Gamma1_le_Gamma1_of_dvd (dvd_mul_right q N)).trans (Gamma1_in_Gamma0 q))
  let _ : Γ₂.FiniteIndex := Subgroup.finiteIndex_of_le hM_Γ₂
  have hneg : (-1 : SL(2, ℤ)) ∈ Gamma1 N ↔ (-1 : SL(2, ℤ)) ∈ Γ₂ :=
    ⟨fun h ↦ Subgroup.mem_inf.mpr ⟨h, by simp [Gamma0_mem]⟩, fun h ↦ (Subgroup.mem_inf.mp h).1⟩
  let φ := Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)
  set α : GL (Fin 2) ℝ := TauCeti.scaleGL q
  have hdet : 0 < (α : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact TauCeti.val_det_scaleGL_pos
  have hpos_1q : ∀ i : Fin 2, 0 < (![1, q] i) := fun i ↦ by
    fin_cases i
    · exact one_pos
    · exact hq.pos
  have hβ : (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1, (q : ℝ)] := by
    ext i j
    simp only [φ, Matrix.GeneralLinearGroup.map, Units.coe_map,
      HeckeRing.GLn.natDiagGL_coe 2 ![1, q] hpos_1q]
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  have hadj_eq : α.adjugate = φ (HeckeRing.GLn.natDiagGL 2 ![1, q]) := by
    refine Units.ext ?_
    ext i j
    rw [hβ, Matrix.GeneralLinearGroup.coe_adjugate, TauCeti.coe_scaleGL, Matrix.adjugate_fin_two]
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  have hΓ₂_scale : Γ₂.map (mapGL ℝ) ≤ ConjAct.toConjAct α⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [TauCeti.mem_conjAct_inv_scaleGL_iff]
    obtain ⟨hγN, hγq⟩ := Subgroup.mem_inf.mp hγ
    obtain ⟨h10N, h11N⟩ := mem_Gamma1_iff_dvd_lowerRow.mp hγN
    have h10q : (q : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγq)
    obtain ⟨c, hc⟩ := h10q
    have hcN : (N : ℤ) ∣ c := by
      have hcopZ : IsCoprime (N : ℤ) (q : ℤ) := Nat.Coprime.isCoprime hqN.symm
      exact hcopZ.dvd_of_dvd_mul_left (hc ▸ h10N)
    have hδN : TauCeti.conjScale q γ c hc ∈ Gamma1 N := by
      refine mem_Gamma1_of_dvd_lowerRow ?_ ?_
      · rw [TauCeti.coe_conjScale]
        simpa using hcN
      · rw [TauCeti.coe_conjScale]
        simpa using h11N
    exact ⟨TauCeti.conjScale q γ c hc, hδN, (TauCeti.mapGL_conjScale γ c hc).symm⟩
  have hsub_top : (ConjAct.toConjAct α⁻¹ • (Gamma1 N).map (mapGL ℝ)).subgroupOf
      (Γ₂.map (mapGL ℝ)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Subgroup.mem_subgroupOf.mpr (hΓ₂_scale x.2)
  let _ : Subsingleton (Γ₂.map (mapGL ℝ) ⧸
      (ConjAct.toConjAct α⁻¹ • (Gamma1 N).map (mapGL ℝ)).subgroupOf (Γ₂.map (mapGL ℝ))) :=
    QuotientGroup.subsingleton_iff.mpr hsub_top
  have _ : (ConjAct.toConjAct α⁻¹ • (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex
      (Γ₂.map (mapGL ℝ)) := by
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
    exact Subgroup.finiteIndex_of_finite_quotient
  have hsub_adj : (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)) ⊓
      (Gamma1 N).map (mapGL ℝ) =
      (ConjAct.toConjAct (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹ •
        (Gamma1 N).map (mapGL ℝ)) ⊓ (Gamma1 N).map (mapGL ℝ) := by
    rw [hadj_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, h2⟩
      exact ⟨⟨_, ⟨γ, (Subgroup.mem_inf.mp hγ).1, rfl⟩, rfl⟩, h2⟩
    · rintro _ ⟨⟨_, ⟨γ, hγN, rfl⟩, hγ_eq⟩, δ, hδ, hδ_eq⟩
      refine ⟨⟨_, ⟨γ, Subgroup.mem_inf.mpr ⟨hγN, ?_⟩, rfl⟩, hγ_eq⟩, ⟨δ, hδ, hδ_eq⟩⟩
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hmul_eq : mapGL ℝ γ * φ (HeckeRing.GLn.natDiagGL 2 ![1, q]) =
          φ (HeckeRing.GLn.natDiagGL 2 ![1, q]) * mapGL ℝ δ := by
        have heq := hγ_eq.trans hδ_eq.symm
        change (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹ * mapGL ℝ γ *
          ((φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹)⁻¹ = mapGL ℝ δ at heq
        rw [← heq]
        group
      have h10 := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hmul_eq
      simp only [Fin.isValue, Units.val_mul, hβ, mapGL_coe_matrix, algebraMap_int_eq,
        Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom,
        Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.map_apply, mul_one] at h10
      have h10Z : γ 1 0 = q * δ 1 0 := by exact_mod_cast h10
      exact ⟨δ 1 0, h10Z⟩
  have hsub_of : (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).subgroupOf
      ((Gamma1 N).map (mapGL ℝ)) =
      (ConjAct.toConjAct (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹ •
        (Gamma1 N).map (mapGL ℝ)).subgroupOf ((Gamma1 N).map (mapGL ℝ)) := by
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun hx ↦ (Subgroup.mem_inf.mp (hsub_adj.le (Subgroup.mem_inf.mpr ⟨hx, x.2⟩))).1,
      fun hx ↦ (Subgroup.mem_inf.mp (hsub_adj.ge (Subgroup.mem_inf.mpr ⟨hx, x.2⟩))).1⟩
  have _ : (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).IsFiniteRelIndex
      ((Gamma1 N).map (mapGL ℝ)) := by
    have hfi : ((ConjAct.toConjAct (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹ •
        (Gamma1 N).map (mapGL ℝ)).subgroupOf ((Gamma1 N).map (mapGL ℝ))).FiniteIndex :=
      (Subgroup.isFiniteRelIndex_iff_finiteIndex).mp inferInstance
    rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, hsub_of]
    exact hfi
  set g := f.conj.toCuspForm
  have hΓ₂_N : Γ₂ ≤ Gamma1 N := inf_le_left
  have htr_left : CuspForm.trace (Γ₂.map (mapGL ℝ)) (CuspForm.translate g α) =
      (q : ℂ) ^ ((k : ℤ) - 1) • TauCeti.CuspForm.levelRaise q hΓ₂_scale g := by
    refine DFunLike.coe_injective ?_
    let _ := Fintype.ofFinite (Γ₂.map (mapGL ℝ) ⧸
      (ConjAct.toConjAct α⁻¹ • (Gamma1 N).map (mapGL ℝ)).subgroupOf (Γ₂.map (mapGL ℝ)))
    rw [CuspForm.coe_trace, Fintype.sum_subsingleton _ (QuotientGroup.mk 1 : Γ₂.map (mapGL ℝ) ⧸ _),
      SlashInvariantForm.quotientFunc_mk, CuspForm.coe_translate, Subgroup.coe_one, inv_one,
      SlashAction.slash_one, FunLike.coe_smul, TauCeti.CuspForm.coe_levelRaise, smul_smul,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hq.ne_zero)]
    simp [α]
  have htr_right : CuspForm.trace ((Gamma1 N).map (mapGL ℝ))
      (CuspForm.translate (CuspForm.restrict (Subgroup.map_mono hΓ₂_N) g) α.adjugate) =
      heckeTCuspNat (k : ℤ) q g := by
    rw [TauCeti.heckeTCuspNat_eq_trace_translate]
    refine DFunLike.coe_injective ?_
    let e : ((Gamma1 N).map (mapGL ℝ) ⧸
        (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).subgroupOf _) ≃
        ((Gamma1 N).map (mapGL ℝ) ⧸
        (ConjAct.toConjAct (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹ •
          (Gamma1 N).map (mapGL ℝ)).subgroupOf _) :=
      Subgroup.quotientEquivOfEq hsub_of
    let _ := Fintype.ofFinite ((Gamma1 N).map (mapGL ℝ) ⧸
      (ConjAct.toConjAct α.adjugate⁻¹ • Γ₂.map (mapGL ℝ)).subgroupOf _)
    let _ := Fintype.ofFinite ((Gamma1 N).map (mapGL ℝ) ⧸
      (ConjAct.toConjAct (φ (HeckeRing.GLn.natDiagGL 2 ![1, q]))⁻¹ •
        (Gamma1 N).map (mapGL ℝ)).subgroupOf _)
    rw [CuspForm.coe_trace, CuspForm.coe_trace]
    refine Fintype.sum_equiv e _ _ fun u ↦ ?_
    induction u using Quotient.inductionOn with
    | h r =>
      have he : e ⟦r⟧ = ⟦r⟧ := Subgroup.quotientEquivOfEq_mk hsub_of r
      rw [he, SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk,
        CuspForm.coe_translate, CuspForm.coe_translate, CuspForm.coe_restrict, hadj_eq]
  have hadj := CuspForm.peterssonInnerCosets_trace_translate hdet hneg g
    (CuspForm.restrict (Subgroup.map_mono hΓ₂_N) g)
  rw [htr_left, htr_right, CuspForm.peterssonInnerCosets_smul_left,
    f.conj.toEigenformAwayFromLevel.heckeTCuspNat_eq_eigenvalue_smul hq hqN,
    HeckeRing.GL2.Newform.eigenvalue_conj f ⟨q, hq.pos⟩ hqN,
    ← f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨q, hq.pos⟩ hqN,
    PNat.mk_coe, CuspForm.peterssonInnerCosets_smul_right] at hadj
  have hadj' := congrArg (starRingEnd ℂ) hadj
  rw [map_mul, CuspForm.peterssonInnerCosets_conj_symm, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, CuspForm.peterssonInnerCosets_conj_symm, RingHomCompTriple.comp_apply,
    RingHom.id_apply] at hadj'
  have hres := CuspForm.peterssonInnerCosets_restrict_restrict (Subgroup.map_mono hM_Γ₂)
    (CuspForm.restrict (Subgroup.map_mono hΓ₂_N) g)
    (TauCeti.CuspForm.levelRaise q hΓ₂_scale g)
  have h1eq : CuspForm.restrict (Subgroup.map_mono hM_Γ₂)
      (CuspForm.restrict (Subgroup.map_mono hΓ₂_N) g) =
      CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N q)) g := by
    ext τ
    rfl
  have h2eq : CuspForm.restrict (Subgroup.map_mono hM_Γ₂)
      (TauCeti.CuspForm.levelRaise q hΓ₂_scale g) =
      TauCeti.CuspForm.levelRaise q
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_refl (q * N))) g := by
    ext τ
    simp
  rw [h1eq, h2eq] at hres
  have hq_ne : (q : ℂ) ^ ((k : ℤ) - 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hg_ne : CuspForm.peterssonInnerCosets g g ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero g).mp f.conj.ne_zero
  have hcalc : CuspForm.peterssonInnerCosets
      (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N q)) g)
      (TauCeti.CuspForm.levelRaise q
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_refl (q * N))) g) /
      CuspForm.peterssonInnerCosets g g =
      (((Gamma1 M).withCenter.relIndex Γ₂.withCenter : ℕ) : ℂ) *
        ((q : ℂ) ^ ((k : ℤ) - 1))⁻¹ * (qExpansion 1 f.toCuspForm).coeff q := by
    rw [hres, div_eq_iff hg_ne]
    calc (((Gamma1 M).withCenter.relIndex Γ₂.withCenter : ℕ) : ℂ) *
          CuspForm.peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono hΓ₂_N) g)
            (TauCeti.CuspForm.levelRaise q hΓ₂_scale g)
      _ = (((Gamma1 M).withCenter.relIndex Γ₂.withCenter : ℕ) : ℂ) *
            (((q : ℂ) ^ ((k : ℤ) - 1))⁻¹ *
              ((q : ℂ) ^ ((k : ℤ) - 1) *
                CuspForm.peterssonInnerCosets (CuspForm.restrict (Subgroup.map_mono hΓ₂_N) g)
                  (TauCeti.CuspForm.levelRaise q hΓ₂_scale g))) := by
          rw [inv_mul_cancel_left₀ hq_ne]
      _ = (((Gamma1 M).withCenter.relIndex Γ₂.withCenter : ℕ) : ℂ) *
            ((q : ℂ) ^ ((k : ℤ) - 1))⁻¹ * (qExpansion 1 f.toCuspForm).coeff q *
            CuspForm.peterssonInnerCosets g g := by
          rw [hadj']
          ring
  rw [hcalc]
  let K := TauCeti.CoefficientField f
  exact K.mul_mem
    (K.mul_mem (K.natCast_mem _) (K.inv_mem (zpow_mem (K.natCast_mem q) _)))
    (TauCeti.coeff_mem_CoefficientField f ⟨q, hq.pos⟩)

/-- **Shimura Petersson Rationality Theorem at Prime-Raised Level**: for any newform
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ of weight $k \ge 4$, any prime $q \nmid N$, and any modular
form $G \in M_k(\Gamma_1(q N), \overline{\chi_f})$ whose $q$-expansion coefficients lie in
`TauCeti.CoefficientField f`, the Petersson ratio
$\langle f^\rho|_{\Gamma_1(qN)}, G \rangle / \langle f^\rho, f^\rho \rangle$ lies in
`TauCeti.CoefficientField f`. -/
theorem peterssonCuspMod_div_self_mem_coefficientField {N q k : ℕ} [NeZero N]
    [NeZero (q * N)] (hq : q.Prime) (hqN : q.Coprime N) (hk4 : 4 ≤ k)
    (f : HeckeRing.GL2.Newform N (k : ℤ))
    {G : ModularForm ((Gamma1 (q * N)).map (mapGL ℝ)) (k : ℤ)}
    (hG_char : G ∈ TauCeti.modFormCharSpace (k : ℤ)
      (f.conj.χ.comp (ZMod.unitsMap (dvd_mul_left N q))))
    (hG_coeff : ∀ m, (qExpansion 1 G).coeff m ∈ TauCeti.CoefficientField f) :
    peterssonCuspMod
        (CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N q))
          f.conj.toCuspForm) G /
      CuspForm.peterssonInnerCosets f.conj.toCuspForm f.conj.toCuspForm ∈
        TauCeti.CoefficientField f := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let M := q * N
  let K := TauCeti.CoefficientField f
  set ξ := f.conj.χ.comp (ZMod.unitsMap (dvd_mul_left N q))
  set F := CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N q))
    f.conj.toCuspForm
  have hk3 : 3 ≤ (k : ℤ) := by omega
  have hξK : ∀ u : (ZMod M)ˣ, (ξ u : ℂ) ∈ K := fun u ↦ by
    rw [MonoidHom.comp_apply, HeckeRing.GL2.Newform.χ_conj, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val]
    exact K.inv_mem (TauCeti.char_mem_CoefficientField f _)
  obtain ⟨e₀, he₀, c₀, hc₀, hec⟩ := Submodule.mem_sup.mp <|
    (TauCeti.isCompl_eisensteinSubspace_range_cuspToModFormCharSpace ξ hk3).sup_eq_top ▸
      (Submodule.mem_top : (⟨G, hG_char⟩ : TauCeti.modFormCharSpace (k : ℤ) ξ) ∈ ⊤)
  obtain ⟨⟨S₀, hS₀⟩, rfl⟩ := hc₀
  obtain ⟨cE, hcE⟩ := (TauCeti.mem_eisensteinSubspace_iff ξ hk3 e₀).mp he₀
  have hG_decomp : G = ∑ a ∈ cE.support, cE a • a.1.form hk3 +
      (S₀ : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) := by
    have hval := congrArg Subtype.val hec.symm
    rw [Submodule.coe_add, TauCeti.coe_cuspToModFormCharSpace, ← hcE, Finsupp.sum,
      Submodule.coe_sum] at hval
    simpa only [Submodule.coe_smul, TauCeti.EisensteinSeries.CharIndex.coe_inCharSpace] using hval
  obtain ⟨p₀, hp₀, hp₀M, hp₀_sep⟩ := exists_good_prime_eisenstein_sep (M := M) f hk4
  let _ : NeZero p₀ := ⟨hp₀.ne_zero⟩
  have hp₀N : p₀.Coprime N := hp₀M.coprime_dvd_right (dvd_mul_left N q)
  have hα₀K : conj ((qExpansion 1 f.toCuspForm).coeff p₀) ∈ K :=
    conj_coeff_prime_mem_coefficientField f hp₀ hp₀N
  have hkill_eis : ∀ (sE : Finset {a : TauCeti.EisensteinSeries.CharIndex M k // a.nebentypus = ξ})
      (z : {a : TauCeti.EisensteinSeries.CharIndex M k // a.nebentypus = ξ} → ℂ)
      (S : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))
      (G' : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)),
      S ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ →
      G' ∈ TauCeti.modFormCharSpace (k : ℤ) ξ →
      (∀ m, (qExpansion 1 G').coeff m ∈ K) →
      G' = ∑ a ∈ sE, z a • a.1.form hk3 + (S : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) →
      ∃ (S₁ : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) (c₁ : ℂ),
        S₁ ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ ∧
        (∀ m, (qExpansion 1 S₁).coeff m ∈ K) ∧
        c₁ ∈ K ∧ c₁ ≠ 0 ∧
        CuspForm.peterssonInnerCosets F S₁ = c₁ * peterssonCuspMod F G' := by
    classical
    intro sE
    induction sE using Finset.induction_on with
    | empty =>
      intro z S G' hS _ hG'c hG'eq
      rw [Finset.sum_empty, zero_add] at hG'eq
      have hSc : ∀ m, (qExpansion 1 S).coeff m ∈ K := fun m ↦ by
        have hm := hG'c m
        rwa [hG'eq] at hm
      exact ⟨S, 1, hS, hSc, K.one_mem, one_ne_zero, by rw [hG'eq, one_mul, peterssonCuspMod_coe]⟩
    | @insert a₀ sE ha₀ ih =>
      intro z S G' hS hG' hG'c hG'eq
      set μ₀ := a₀.1.psi p₀ + a₀.1.phi p₀ * (p₀ : ℂ) ^ (k - 1)
      have hμ₀_int : IsIntegral ℤ μ₀ := by
        let _ : NeZero a₀.1.u := NeZero.of_dvd a₀.1.u_dvd
        let _ : NeZero a₀.1.v := NeZero.of_dvd a₀.1.v_dvd
        exact (isIntegral_dirichletChar_apply a₀.1.psi p₀).add
          ((isIntegral_dirichletChar_apply a₀.1.phi p₀).mul
            ((isIntegral_natCast p₀).pow (k - 1)))
      obtain ⟨Q₀, hQ₀_ann, hQ₀_ne, hQ₀_K⟩ :=
        exists_minpoly_annihilator K hμ₀_int hα₀K (hp₀_sep a₀.1)
      set G'' := polyEnd (heckeTNat (k : ℤ) p₀) Q₀ G'
      set S'' := polyEnd (heckeTCuspNat (k : ℤ) p₀) Q₀ S
      have hpres := polyEnd_heckeTNat_preserves hp₀ hp₀M (hξK _) Q₀ hG' hG'c
      have hcoe_S'' : (S'' : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) =
          polyEnd (heckeTNat (k : ℤ) p₀) Q₀ (S : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) :=
        polyEnd_intertwine CuspForm.toModularFormₗ (heckeTCuspNat (k : ℤ) p₀)
          (heckeTNat (k : ℤ) p₀) (fun w ↦ (heckeTNat_coe_cuspForm (k : ℤ) p₀ w).symm) Q₀ S
      have hS''_mem : S'' ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ := by
        rw [← TauCeti.coe_mem_modFormCharSpace_iff, hcoe_S'']
        have hpow_mem : ∀ n : ℕ,
            ((heckeTNat (k : ℤ) p₀ ^ n) (S : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ))) ∈
              TauCeti.modFormCharSpace (k : ℤ) ξ := fun n ↦ by
          induction n with
          | zero => exact (TauCeti.coe_mem_modFormCharSpace_iff (k : ℤ) ξ S).mpr hS
          | succ n ihn =>
            rw [pow_succ', mul_apply_eq_comp]
            exact heckeTNat_mem_modFormCharSpace (k : ℤ) ξ ihn
        dsimp only [polyEnd]
        rw [Polynomial.sum_def, LinearMap.sum_apply]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hpow_mem d)
      have hG''_eq : G'' = ∑ a ∈ sE,
          (z a * Polynomial.aeval (a.1.psi p₀ + a.1.phi p₀ * (p₀ : ℂ) ^ (k - 1)) Q₀) •
            a.1.form hk3 +
          (S'' : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) := by
        dsimp [G'']
        rw [hG'eq, map_add, map_sum, Finset.sum_insert ha₀, map_smul,
          polyEnd_apply_eig _ Q₀ (heckeTNat_charIndex_form hk3 a₀.1 hp₀ hp₀M),
          hQ₀_ann, zero_smul, smul_zero, zero_add, ← hcoe_S'']
        refine congrArg (· + (S'' : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)))
          (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [map_smul, polyEnd_apply_eig _ Q₀ (heckeTNat_charIndex_form hk3 a.1 hp₀ hp₀M),
          smul_smul]
      obtain ⟨S₁, c₁, hS₁, hS₁c, hc₁K, hc₁_ne, hS₁_pm⟩ :=
        ih _ S'' G'' hS''_mem hpres.1 hpres.2 hG''_eq
      refine ⟨S₁, c₁ * Polynomial.aeval (conj ((qExpansion 1 f.toCuspForm).coeff p₀)) Q₀,
        hS₁, hS₁c, K.mul_mem hc₁K hQ₀_K, mul_ne_zero hc₁_ne hQ₀_ne, ?_⟩
      rw [hS₁_pm, peterssonCuspMod_restrict_conj_polyEnd (dvd_mul_left N q) hp₀ hp₀M f Q₀ hG',
        mul_assoc]
  obtain ⟨S₁, c₁, hS₁, hS₁c, hc₁K, hc₁_ne, hS₁_pm⟩ :=
    hkill_eis cE.support (fun a ↦ cE a) S₀ G hS₀ hG_char hG_coeff hG_decomp
  obtain ⟨I, b, hIfin, _, _, hb⟩ :=
    exists_peterssonOrthonormalBasis_eigenformAwayFromLevel (k : ℤ) ξ
  let _ : Fintype I := Fintype.ofFinite I
  let bCusp : I → CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) := fun i ↦ (b i).1
  set IsGood : I → Prop := fun i ↦
    ∀ (p : ℕ) (hp : p.Prime) (hpM : p.Coprime M),
      (hb i).choose.eigenvalue ⟨p, hp.pos⟩ hpM = conj ((qExpansion 1 f.toCuspForm).coeff p)
  let W_good : Submodule ℂ (CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) :=
    Submodule.span ℂ (bCusp '' {i | IsGood i})
  have hW_good_char : W_good ≤ TauCeti.cuspFormCharSpace (k : ℤ) ξ :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, -, rfl⟩
      exact (b i).2)
  have hbi_eig : ∀ (i : I) (p : ℕ) (hp : p.Prime) (hpM : p.Coprime M),
      heckeTCuspNat (k : ℤ) p (_hn := ⟨hp.ne_zero⟩) (bCusp i) =
        (hb i).choose.eigenvalue ⟨p, hp.pos⟩ hpM • bCusp i := by
    intro i p hp hpM
    have he := (hb i).choose.heckeTCuspNat_eq_eigenvalue_smul hp hpM
    rwa [(hb i).choose_spec.2] at he
  have hW_good_eig : ∀ {w : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)}, w ∈ W_good →
      ∀ (p : ℕ) (hp : p.Prime) (_ : p.Coprime M),
        heckeTCuspNat (k : ℤ) p (_hn := ⟨hp.ne_zero⟩) w =
          conj ((qExpansion 1 f.toCuspForm).coeff p) • w := by
    intro w hw p hp hpM
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [hbi_eig i p hp hpM, hi p hp hpM]
    | zero => simp
    | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, smul_add]
    | smul c x _ ihx => rw [map_smul, ihx, smul_comm]
  have hkill_cusp : ∀ (sB : Finset I) (z : I → ℂ)
      (w S' : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)),
      (∀ i ∈ sB, ¬ IsGood i) →
      w ∈ W_good →
      S' ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ →
      (∀ m, (qExpansion 1 S').coeff m ∈ K) →
      S' = ∑ i ∈ sB, z i • bCusp i + w →
      ∃ (S₂ : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) (c₂ : ℂ),
        S₂ ∈ W_good ∧
        (∀ m, (qExpansion 1 S₂).coeff m ∈ K) ∧
        c₂ ∈ K ∧ c₂ ≠ 0 ∧
        CuspForm.peterssonInnerCosets F S₂ = c₂ * CuspForm.peterssonInnerCosets F S' := by
    classical
    intro sB
    induction sB using Finset.induction_on with
    | empty =>
      intro z w S' _ hw _ hS'c hS'eq
      rw [Finset.sum_empty, zero_add] at hS'eq
      have hwc : ∀ m, (qExpansion 1 w).coeff m ∈ K := fun m ↦ by
        have hm := hS'c m
        rwa [hS'eq] at hm
      exact ⟨w, 1, hw, hwc, K.one_mem, one_ne_zero, by rw [hS'eq, one_mul]⟩
    | @insert i₀ sB hi₀ ih =>
      intro z w S' hsB hw hS' hS'c hS'eq
      have hbad : ¬ IsGood i₀ := hsB i₀ (Finset.mem_insert_self i₀ sB)
      dsimp only [IsGood] at hbad
      push Not at hbad
      obtain ⟨pi, hpi, hpiM, hne_i⟩ := hbad
      let _ : NeZero pi := ⟨hpi.ne_zero⟩
      have hpiN : pi.Coprime N := hpiM.coprime_dvd_right (dvd_mul_left N q)
      have hαiK : conj ((qExpansion 1 f.toCuspForm).coeff pi) ∈ K :=
        conj_coeff_prime_mem_coefficientField f hpi hpiN
      set μi := (hb i₀).choose.eigenvalue ⟨pi, hpi.pos⟩ hpiM
      have hμi_int : IsIntegral ℤ μi := by
        obtain ⟨Mi, _, hMi, gi, hgi⟩ := (hb i₀).choose.exists_newform_eigenvalue_eq
        dsimp only [μi]
        rw [← hgi pi hpi hpiM,
          ← gi.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue gi.isNorm
            ⟨pi, hpi.pos⟩ (hpiM.coprime_dvd_right hMi),
          PNat.mk_coe]
        exact gi.isIntegral_qExpansion_coeff (by omega) pi
      obtain ⟨Qi, hQi_ann, hQi_ne, hQi_K⟩ :=
        exists_minpoly_annihilator K hμi_int hαiK hne_i
      set S'' := polyEnd (heckeTCuspNat (k : ℤ) pi) Qi S'
      have hcoe_S'' : (S'' : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) =
          polyEnd (heckeTNat (k : ℤ) pi) Qi (S' : ModularForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)) :=
        polyEnd_intertwine CuspForm.toModularFormₗ (heckeTCuspNat (k : ℤ) pi)
          (heckeTNat (k : ℤ) pi) (fun u ↦ (heckeTNat_coe_cuspForm (k : ℤ) pi u).symm) Qi S'
      have hpres := polyEnd_heckeTNat_preserves hpi hpiM (hξK _) Qi
        ((TauCeti.coe_mem_modFormCharSpace_iff (k : ℤ) ξ S').mpr hS') hS'c
      have hS''_char : S'' ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ :=
        (TauCeti.coe_mem_modFormCharSpace_iff (k : ℤ) ξ S'').mp (hcoe_S'' ▸ hpres.1)
      have hS''_c : ∀ m, (qExpansion 1 S'').coeff m ∈ K := fun m ↦ by
        have hm := hpres.2 m
        rwa [← hcoe_S''] at hm
      set w' := Polynomial.aeval (conj ((qExpansion 1 f.toCuspForm).coeff pi)) Qi • w
      have hw'_mem : w' ∈ W_good := Submodule.smul_mem _ _ hw
      have hS''_eq : S'' = ∑ i ∈ sB,
          (z i * Polynomial.aeval ((hb i).choose.eigenvalue ⟨pi, hpi.pos⟩ hpiM) Qi) •
            bCusp i + w' := by
        dsimp [S'', w']
        rw [hS'eq, map_add, map_sum, Finset.sum_insert hi₀, map_smul,
          polyEnd_apply_eig _ Qi (hbi_eig i₀ pi hpi hpiM), hQi_ann, zero_smul, smul_zero,
          zero_add, polyEnd_apply_eig _ Qi (hW_good_eig hw pi hpi hpiM)]
        refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [map_smul, polyEnd_apply_eig _ Qi (hbi_eig i pi hpi hpiM), smul_smul]
      obtain ⟨S₂, c₂, hS₂_good, hS₂c, hc₂K, hc₂_ne, hS₂_pm⟩ :=
        ih _ w' S'' (fun i hi ↦ hsB i (Finset.mem_insert_of_mem hi))
          hw'_mem hS''_char hS''_c hS''_eq
      refine ⟨S₂, c₂ * Polynomial.aeval (conj ((qExpansion 1 f.toCuspForm).coeff pi)) Qi,
        hS₂_good, hS₂c, K.mul_mem hc₂K hQi_K, mul_ne_zero hc₂_ne hQi_ne, ?_⟩
      rw [hS₂_pm, ← peterssonCuspMod_coe, ← peterssonCuspMod_coe F S', hcoe_S'',
        peterssonCuspMod_restrict_conj_polyEnd (dvd_mul_left N q) hpi hpiM f Qi
          ((TauCeti.coe_mem_modFormCharSpace_iff (k : ℤ) ξ S').mpr hS'), mul_assoc]
  have hS₁_split : ∃ (sB : Finset I) (w : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ)),
      (∀ i ∈ sB, ¬ IsGood i) ∧ w ∈ W_good ∧
        S₁ = ∑ i ∈ sB, b.repr ⟨S₁, hS₁⟩ i • bCusp i + w := by
    classical
    let sB := Finset.univ.filter (fun i : I ↦ ¬ IsGood i)
    let sG := Finset.univ.filter (fun i : I ↦ IsGood i)
    refine ⟨sB, ∑ i ∈ sG, b.repr ⟨S₁, hS₁⟩ i • bCusp i,
      fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩), ?_⟩
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨S₁, hS₁⟩).symm
    rw [Submodule.coe_sum] at hrepr
    simp only [Submodule.coe_smul] at hrepr
    conv_lhs => rw [hrepr]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I ↦ IsGood i), add_comm]
  obtain ⟨sB, w₀, hsB, hw₀, hS₁_eq⟩ := hS₁_split
  obtain ⟨S₂, c₂, hS₂_good, hS₂c, hc₂K, hc₂_ne, hS₂_pm⟩ :=
    hkill_cusp sB (fun i ↦ b.repr ⟨S₁, hS₁⟩ i) w₀ S₁ hsB hw₀ hS₁ hS₁c hS₁_eq
  have hS₂_char : S₂ ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ := hW_good_char hS₂_good
  set VqF := TauCeti.CuspForm.levelRaise q
    (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (dvd_refl (q * N))) f.conj.toCuspForm
  have hS₂_eig : ∀ (p : ℕ) (hp : p.Prime) (hpM : p.Coprime M),
      heckeTCuspNat (k : ℤ) p (_hn := ⟨hp.ne_zero⟩) S₂ =
        f.conj.eigenvalue ⟨p, hp.pos⟩ (hpM.coprime_dvd_right (dvd_mul_left N q)) • S₂ := by
    intro p hp hpM
    have hpN : p.Coprime N := hpM.coprime_dvd_right (dvd_mul_left N q)
    have heig : f.conj.eigenvalue ⟨p, hp.pos⟩ hpN = conj ((qExpansion 1 f.toCuspForm).coeff p) := by
      rw [HeckeRing.GL2.Newform.eigenvalue_conj f ⟨p, hp.pos⟩ hpN,
        ← f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨p, hp.pos⟩ hpN,
        PNat.mk_coe]
    rw [heig]
    exact hW_good_eig hS₂_good p hp hpM
  have hS₂_span : S₂ ∈ Submodule.span ℂ {F, VqF} ⊔
      ⨆ (ψ : (ZMod M)ˣ →* ℂˣ) (_ : ψ ≠ ξ), TauCeti.cuspFormCharSpace (k : ℤ) ψ := by
    refine Submodule.span_le.mpr ?_
      (HeckeRing.GL2.Newform.mem_span_levelRaise_of_forall_heckeTCuspNat_eq_smul hS₂_eig)
    rintro _ ⟨M₀, d, _, _, hdM₀, g₀, hg₀, rfl⟩
    have hM₀M : M₀ ∣ M := dvd_of_mul_left_dvd hdM₀
    by_cases hg₀χ : g₀.χ.comp (ZMod.unitsMap hM₀M) = ξ
    · refine Submodule.mem_sup_left ?_
      obtain ⟨hM₀_eq, hcoe_eq⟩ := HeckeRing.GL2.Newform.level_eq_and_coe_eq_of_comp_unitsMap_eq
        g₀ f.conj hM₀M (dvd_mul_left N q) hg₀χ rfl (S := ∅) (fun p hp hpM _ ↦ hg₀ p hp hpM)
      subst M₀
      have hdq : d ∣ q := Nat.dvd_of_mul_dvd_mul_right (NeZero.pos N) hdM₀
      rcases hq.eq_one_or_self_of_dvd d hdq with hd1 | hdq_eq
      · subst d
        have heq1 : TauCeti.CuspForm.levelRaise 1
            (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hdM₀) g₀.toCuspForm = F := by
          ext τ
          simp [F, hcoe_eq]
        rw [heq1]
        exact Submodule.subset_span (Set.mem_insert F {VqF})
      · subst d
        have heqq : TauCeti.CuspForm.levelRaise q
            (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hdM₀) g₀.toCuspForm = VqF := by
          ext τ
          simp [VqF, hcoe_eq]
        rw [heqq]
        exact Submodule.subset_span (Set.mem_insert_of_mem F (Set.mem_singleton VqF))
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hg₀χ
        (TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd hdM₀ g₀.χ g₀.mem_charSpace)))
  obtain ⟨u, hu, t, ht, hut⟩ := Submodule.mem_sup.mp hS₂_span
  obtain ⟨r₁, rq, rfl⟩ := Submodule.mem_span_pair.mp hu
  have hu_char : r₁ • F + rq • VqF ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ := by
    have hF_char : F ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ :=
      TauCeti.CuspForm.restrict_mem_cuspFormCharSpace f.conj.χ (dvd_mul_left N q)
        f.conj.mem_charSpace
    have hVq_char : VqF ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ :=
      TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd (dvd_refl (q * N)) f.conj.χ
        f.conj.mem_charSpace
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hF_char) (Submodule.smul_mem _ _ hVq_char)
  have ht_char : t ∈ TauCeti.cuspFormCharSpace (k : ℤ) ξ := by
    have hsub := Submodule.sub_mem _ hS₂_char hu_char
    rwa [← hut, add_sub_cancel_left] at hsub
  have ht0 : t = 0 :=
    (Submodule.disjoint_def.mp
      (iSupIndep_def.mp (iSupIndep_cuspFormCharSpace (k : ℤ)) ξ)) t ht_char ht
  rw [ht0, add_zero] at hut
  have hΓM := TauCeti.one_mem_strictPeriods_Gamma1_map M
  have hΓN := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hF_qexp : ∀ m, (qExpansion 1 F).coeff m = (qExpansion 1 f.conj.toCuspForm).coeff m := by
    intro m
    have h1 : F = TauCeti.CuspForm.levelRaise 1
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd (by
          rw [one_mul]
          exact dvd_mul_left N q))
        f.conj.toCuspForm := (CuspForm.levelRaise_one _ _).symm
    rw [h1, TauCeti.CuspForm.qExpansion_levelRaise_coeff hΓN, ite_eq_left (one_dvd m),
      Nat.div_one]
  have hr₁_eq : r₁ = (qExpansion 1 S₂).coeff 1 := by
    have hc1 := congrArg (fun g : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) ↦
      (qExpansion 1 g).coeff 1) hut.symm
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓM, map_add,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓM, PowerSeries.coeff_smul,
      smul_eq_mul, hF_qexp 1, f.conj.isNorm, mul_one,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓM, PowerSeries.coeff_smul,
      smul_eq_mul, TauCeti.CuspForm.qExpansion_levelRaise_coeff hΓN,
      ite_eq_right (Nat.Prime.not_dvd_one hq), mul_zero, add_zero] at hc1
    exact hc1.symm
  have hr₁K : r₁ ∈ K := hr₁_eq ▸ hS₂c 1
  have hrq_eq : rq = (qExpansion 1 S₂).coeff q -
      r₁ * conj ((qExpansion 1 f.toCuspForm).coeff q) := by
    have hcq := congrArg (fun g : CuspForm ((Gamma1 M).map (mapGL ℝ)) (k : ℤ) ↦
      (qExpansion 1 g).coeff q) hut.symm
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓM, map_add,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓM, PowerSeries.coeff_smul,
      smul_eq_mul, hF_qexp q, HeckeRing.GL2.Newform.qExpansion_conj, PowerSeries.coeff_map,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓM, PowerSeries.coeff_smul,
      smul_eq_mul, TauCeti.CuspForm.qExpansion_levelRaise_coeff hΓN,
      ite_eq_left (dvd_refl q), Nat.div_self hq.pos, f.conj.isNorm, mul_one] at hcq
    linear_combination -hcq
  have hrqK : rq ∈ K := by
    rw [hrq_eq]
    exact K.sub_mem (hS₂c q) (K.mul_mem hr₁K (conj_coeff_prime_mem_coefficientField f hq hqN))
  set Pf := CuspForm.peterssonInnerCosets f.conj.toCuspForm f.conj.toCuspForm
  have hPf_ne : Pf ≠ 0 :=
    mt (CuspForm.peterssonInnerCosets_self_eq_zero f.conj.toCuspForm).mp f.conj.ne_zero
  have hFF_mem : CuspForm.peterssonInnerCosets F F / Pf ∈ K := by
    rw [CuspForm.peterssonInnerCosets_restrict_restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (dvd_mul_left N q)),
      mul_div_cancel_right₀ _ hPf_ne]
    exact K.natCast_mem _
  have hFVq_mem : CuspForm.peterssonInnerCosets F VqF / Pf ∈ K :=
    peterssonInnerCosets_restrict_levelRaise_prime hq hqN f
  have hFS₂_mem : CuspForm.peterssonInnerCosets F S₂ / Pf ∈ K := by
    rw [← hut, CuspForm.peterssonInnerCosets_add_right,
      CuspForm.peterssonInnerCosets_smul_right, CuspForm.peterssonInnerCosets_smul_right,
      add_div, mul_div_assoc, mul_div_assoc]
    exact K.add_mem (K.mul_mem hr₁K hFF_mem) (K.mul_mem hrqK hFVq_mem)
  have htot : CuspForm.peterssonInnerCosets F S₂ = (c₂ * c₁) * peterssonCuspMod F G := by
    rw [hS₂_pm, hS₁_pm, mul_assoc]
  have hc_ne : c₂ * c₁ ≠ 0 := mul_ne_zero hc₂_ne hc₁_ne
  have hquot : peterssonCuspMod F G / Pf =
      (c₂ * c₁)⁻¹ * (CuspForm.peterssonInnerCosets F S₂ / Pf) := by
    rw [htot]
    field_simp [hc_ne, hPf_ne]
  rw [hquot]
  exact K.mul_mem (K.inv_mem (K.mul_mem hc₂K hc₁K)) hFS₂_mem


end PaperLib.NumberTheory.EulerSystems.Kato.ShimuraPeriods
