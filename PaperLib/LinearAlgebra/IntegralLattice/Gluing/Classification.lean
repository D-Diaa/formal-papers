module

public import PaperLib.LinearAlgebra.IntegralLattice.Gluing.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Bilinear
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Quadratic

/-!
# Nikulin's Partial Discriminant Gluing: Discriminant Modules and Classification

Building on `PaperLib.LinearAlgebra.IntegralLattice.Gluing.Basic`, this file identifies the
discriminant bilinear and quadratic modules of `partialGlue L₁ L₂ γ hγ` with the orthogonal
subquotients `Γ_γ⊥ / Γ_γ`, proves uniqueness (`partialGlue_eq_partialGlue_iff`) and the bijective
classification converses (`exists_eq_partialGlue`, `exists_isQuadraticAntiIsometry_eq_partialGlue`)
for integral and even primitive-factor overlattices of `L₁ ⊥ L₂`, and constructs a concrete
non-unimodular even partial gluing witness of `⟨4⟩` and `⟨-4⟩` along their order-`2` discriminant
subgroups.

## Main declarations

* `partialGlueDiscriminantBilinearIsometry`, `partialGlueDiscriminantQuadraticIsometry`:
  identification of the discriminant bilinear and quadratic modules of `partialGlue` with
  `Γ_γ⊥ / Γ_γ`.
* `partialGlue_eq_partialGlue_iff`, `exists_eq_partialGlue`,
  `exists_isQuadraticAntiIsometry_eq_partialGlue`:
  uniqueness and bijective classification converses for integral and even primitive-factor gluings.
* `instNeZeroNegFourInt`, `isEven_rankOne_four`, `isEven_rankOne_neg_four`,
  `rankOneFourOrderTwoEquiv`, `isQuadraticAntiIsometry_rankOneFourOrderTwoEquiv`,
  `not_isBilinearAntiIsometry_refl_top_rankOne_four`,
  `not_isQuadraticAntiIsometry_refl_top_rankOne_four`,
  `rankOneFourOrderTwoPartialGlue`, `isEven_rankOneFourOrderTwoPartialGlue`,
  `discriminant_rankOneFourOrderTwoPartialGlue`,
  `not_isUnimodular_rankOneFourOrderTwoPartialGlue`:
  positive and negative anti-isometry witnesses and non-unimodular even partial gluing of `⟨4⟩` and
  `⟨-4⟩`.
-/

public section

namespace TauCeti.IntegralLattice

universe u v

/-! ## Discriminant modules and bijective classification of partial gluings -/

section PartialGluingClassification

variable {V₁ : Type u} {V₂ : Type v}
variable [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
variable (L₁ : IntegralLattice V₁) (L₂ : IntegralLattice V₂)
variable [L₁.IsNondegenerate] [L₂.IsNondegenerate]

/-- **Discriminant bilinear module of a partial gluing**: `A_{L₁ ⊥_γ L₂} ≃ Γ_γ⊥ / Γ_γ`. -/
noncomputable def partialGlueDiscriminantBilinearIsometry
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ) :
    FiniteBilinearModule.Isometry (partialGlue L₁ L₂ γ hγ).discriminantBilinearModule
      ((L₁.orthogonalSum L₂).discriminantBilinearModule.orthogonalQuotient
        (partialGlueSubgroup L₁ L₂ γ)) :=
  ((Isometry.ofEq (partialGlue_def L₁ L₂ γ hγ)).discriminantBilinearIsometry).trans
    ((L₁.orthogonalSum L₂).discriminantBilinearOrthogonalQuotientIsometryOfSubgroup
      ((isIsotropic_partialGlueSubgroup_iff L₁ L₂ γ).mpr hγ))

/-- **Discriminant quadratic module of an even partial gluing**:
`(A_{L₁ ⊥_γ L₂}, q) ≃ (Γ_γ⊥ / Γ_γ, q)` for a quadratic anti-isometry `γ`. -/
noncomputable def partialGlueDiscriminantQuadraticIsometry
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven)
    {H₁ : AddSubgroup L₁.DiscriminantGroup} {H₂ : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ) :
    FiniteQuadraticModule.Isometry
      ((partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry).discriminantQuadraticModule
        (isEven_partialGlue L₁ L₂ hL₁ hL₂ γ hγ))
      (((L₁.orthogonalSum L₂).discriminantQuadraticModule
          ((L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩)).orthogonalQuotient
        (partialGlueSubgroup L₁ L₂ γ)
        ((isQuadraticIsotropic_partialGlueSubgroup_iff L₁ L₂ hL₁ hL₂ γ).mpr hγ)) :=
  ((Isometry.ofEq
      (partialGlue_def L₁ L₂ γ hγ.isBilinearAntiIsometry)).discriminantQuadraticIsometry
      (isEven_partialGlue L₁ L₂ hL₁ hL₂ γ hγ)).trans
    ((L₁.orthogonalSum L₂).discriminantOrthogonalQuotientIsometryOfSubgroup
      ((L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩)
      ((isQuadraticIsotropic_partialGlueSubgroup_iff L₁ L₂ hL₁ hL₂ γ).mpr hγ))

/-- **Uniqueness of partial gluing data**: two partial gluings produce the same integral lattice if
and only if they have the same subgroups `H₁`, `H₂` and the same isomorphism `γ` on elements. -/
theorem partialGlue_eq_partialGlue_iff
    {H₁ H₁' : AddSubgroup L₁.DiscriminantGroup} {H₂ H₂' : AddSubgroup L₂.DiscriminantGroup}
    (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ)
    (γ' : H₁' ≃+ H₂') (hγ' : IsBilinearAntiIsometry L₁ L₂ γ') :
    partialGlue L₁ L₂ γ hγ = partialGlue L₁ L₂ γ' hγ' ↔
      H₁ = H₁' ∧ H₂ = H₂' ∧ ∀ (x : H₁) (x' : H₁'), (x : L₁.DiscriminantGroup) = x' →
        (γ x : L₂.DiscriminantGroup) = γ' x' := by
  rw [← partialGlueSubgroup_eq_partialGlueSubgroup_iff L₁ L₂ γ γ']
  refine ⟨fun h ↦ ?_, fun h ↦ IntegralLattice.ext ?_ (by rw [partialGlue_form, partialGlue_form])⟩
  · have hc : (L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup
        (partialGlueSubgroup L₁ L₂ γ) =
      (L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup
        (partialGlueSubgroup L₁ L₂ γ') :=
      Subtype.ext ((partialGlue_carrier L₁ L₂ γ hγ).symm.trans
        ((congrArg IntegralLattice.carrier h).trans (partialGlue_carrier L₁ L₂ γ' hγ')))
    exact ((L₁.orthogonalSum L₂).discriminantSubgroup_intermediateCarrierOfDiscriminantSubgroup
        _).symm.trans
      ((congrArg (L₁.orthogonalSum L₂).discriminantSubgroup hc).trans
        ((L₁.orthogonalSum L₂).discriminantSubgroup_intermediateCarrierOfDiscriminantSubgroup _))
  · rw [partialGlue_carrier, partialGlue_carrier, h]

/-- **Bijective classification converse for integral partial gluings**: every integral lattice `M`
in `V₁ × V₂` carrying the orthogonal-sum form, containing `L₁ ⊥ L₂`, and intersecting both
coordinate factors inside `L₁` and `L₂` arises from a bilinear anti-isometry `(H₁, H₂, γ)`
(unique by `partialGlue_eq_partialGlue_iff`). -/
theorem exists_eq_partialGlue
    (M : IntegralLattice (V₁ × V₂)) (hform : M.form = (L₁.orthogonalSum L₂).form)
    (hle : (L₁.orthogonalSum L₂).carrier ≤ M.carrier)
    (hleft : ∀ x : V₁, (x, 0) ∈ M.carrier → x ∈ L₁.carrier)
    (hright : ∀ y : V₂, (0, y) ∈ M.carrier → y ∈ L₂.carrier) :
    ∃ (H₁ : AddSubgroup L₁.DiscriminantGroup) (H₂ : AddSubgroup L₂.DiscriminantGroup)
      (γ : H₁ ≃+ H₂) (hγ : IsBilinearAntiIsometry L₁ L₂ γ),
      M = partialGlue L₁ L₂ γ hγ := by
  let S := L₁.orthogonalSum L₂
  let P := M.toIntermediateCarrier hform hle
  have hPc : P.1 = M.carrier := M.coe_toIntermediateCarrier hform hle
  have hPi : IntermediateCarrier.IsIntegral P := M.isIntegral_toIntermediateCarrier hform hle
  have hPM : hPi.toIntegralLattice = M := M.toIntegralLattice_toIntermediateCarrier hform hle hPi
  let G : AddSubgroup (L₁.DiscriminantGroup × L₂.DiscriminantGroup) :=
    (S.discriminantSubgroup P).map (L₁.discriminantGroupOrthogonalSumEquiv L₂).toAddMonoidHom
  have hG_mk (x : L₁.dualCarrier) (y : L₂.dualCarrier) :
      (Submodule.Quotient.mk x, Submodule.Quotient.mk y) ∈ G ↔
        ((x : V₁), (y : V₂)) ∈ M.carrier := by
    let z := (L₁.orthogonalSumDualCarrierEquiv L₂).symm (x, y)
    have hz : (L₁.discriminantGroupOrthogonalSumEquiv L₂).toAddMonoidHom
        (Submodule.Quotient.mk z) = (Submodule.Quotient.mk x, Submodule.Quotient.mk y) := by
      simp [z]
    rw [← hz, AddSubgroup.mem_map_iff_mem (L₁.discriminantGroupOrthogonalSumEquiv L₂).injective,
      S.mk_mem_discriminantSubgroup_iff, hPc, coe_orthogonalSumDualCarrierEquiv_symm_apply]
  let π₁ : G →+ G.map (AddMonoidHom.fst _ _) :=
    ((AddMonoidHom.fst _ _).comp G.subtype).codRestrict _ fun g ↦ AddSubgroup.mem_map_of_mem _ g.2
  let π₂ : G →+ G.map (AddMonoidHom.snd _ _) :=
    ((AddMonoidHom.snd _ _).comp G.subtype).codRestrict _ fun g ↦ AddSubgroup.mem_map_of_mem _ g.2
  have hπ₁_inj : Function.Injective π₁ :=
    (injective_iff_map_eq_zero π₁).mpr fun ⟨⟨a, b⟩, hab⟩ h0 ↦ by
      obtain rfl : a = 0 := congrArg Subtype.val h0
      have hb : b = 0 := by
        induction b using Submodule.Quotient.induction_on with
        | _ y => exact (L₂.discriminantGroup_mk_eq_zero_iff y).mpr (hright y ((hG_mk 0 y).mp hab))
      subst hb; rfl
  have hπ₂_inj : Function.Injective π₂ :=
    (injective_iff_map_eq_zero π₂).mpr fun ⟨⟨a, b⟩, hab⟩ h0 ↦ by
      obtain rfl : b = 0 := congrArg Subtype.val h0
      have ha : a = 0 := by
        induction a using Submodule.Quotient.induction_on with
        | _ x => exact (L₁.discriminantGroup_mk_eq_zero_iff x).mpr (hleft x ((hG_mk x 0).mp hab))
      subst ha; rfl
  let e₁ := AddEquiv.ofBijective π₁ ⟨hπ₁_inj, fun ⟨_, ha⟩ ↦ by
    obtain ⟨g, hg, rfl⟩ := AddSubgroup.mem_map.mp ha; exact ⟨⟨g, hg⟩, rfl⟩⟩
  let e₂ := AddEquiv.ofBijective π₂ ⟨hπ₂_inj, fun ⟨_, hb⟩ ↦ by
    obtain ⟨g, hg, rfl⟩ := AddSubgroup.mem_map.mp hb; exact ⟨⟨g, hg⟩, rfl⟩⟩
  let γ := e₁.symm.trans e₂
  have hsub : partialGlueSubgroup L₁ L₂ γ = S.discriminantSubgroup P := by
    ext z; rw [mem_partialGlueSubgroup_iff]
    let p := L₁.discriminantGroupOrthogonalSumEquiv L₂ z
    have hpG : p ∈ G ↔ z ∈ S.discriminantSubgroup P :=
      AddSubgroup.mem_map_iff_mem (L₁.discriminantGroupOrthogonalSumEquiv L₂).injective
    rw [← hpG]; refine ⟨fun ⟨hx, hγ⟩ ↦ ?_, fun hp ↦ ?_⟩
    · let g := e₁.symm ⟨p.1, hx⟩
      have hgp : (g : L₁.DiscriminantGroup × L₂.DiscriminantGroup) = p :=
        Prod.ext (congrArg Subtype.val (e₁.apply_symm_apply ⟨p.1, hx⟩)) hγ
      exact hgp ▸ g.2
    · refine ⟨AddSubgroup.mem_map_of_mem _ hp, ?_⟩
      have hsymm : e₁.symm ⟨p.1, AddSubgroup.mem_map_of_mem _ hp⟩ = ⟨p, hp⟩ :=
        e₁.symm_apply_eq.mpr rfl
      change (e₂ (e₁.symm ⟨p.1, _⟩) : L₂.DiscriminantGroup) = p.2
      rw [hsymm]; rfl
  have hiso : S.discriminantBilinearModule.IsIsotropic (partialGlueSubgroup L₁ L₂ γ) := by
    rw [hsub]; exact (IntermediateCarrier.isIntegral_iff_isIsotropic_discriminantSubgroup P).mp hPi
  refine ⟨_, _, γ, (isIsotropic_partialGlueSubgroup_iff L₁ L₂ γ).mp hiso, ?_⟩
  rw [← hPM]
  refine IntegralLattice.ext ?_ (by rw [hPi.toIntegralLattice_form, partialGlue_form])
  rw [partialGlue_carrier, IntermediateCarrier.IsIntegral.toIntegralLattice_carrier, hsub,
    S.intermediateCarrierOfDiscriminantSubgroup_discriminantSubgroup]

/-- **Bijective classification converse for even partial gluings**: when `L₁` and `L₂` are even,
every even lattice `M` in `V₁ × V₂` carrying the orthogonal-sum form, containing `L₁ ⊥ L₂`, and
intersecting both coordinate factors inside `L₁` and `L₂` arises from a quadratic anti-isometry
`(H₁, H₂, γ)` (unique by `partialGlue_eq_partialGlue_iff`). -/
theorem exists_isQuadraticAntiIsometry_eq_partialGlue
    (hL₁ : L₁.IsEven) (hL₂ : L₂.IsEven) (M : IntegralLattice (V₁ × V₂))
    (hform : M.form = (L₁.orthogonalSum L₂).form)
    (hle : (L₁.orthogonalSum L₂).carrier ≤ M.carrier) (hMe : M.IsEven)
    (hleft : ∀ x : V₁, (x, 0) ∈ M.carrier → x ∈ L₁.carrier)
    (hright : ∀ y : V₂, (0, y) ∈ M.carrier → y ∈ L₂.carrier) :
    ∃ (H₁ : AddSubgroup L₁.DiscriminantGroup) (H₂ : AddSubgroup L₂.DiscriminantGroup)
      (γ : H₁ ≃+ H₂) (hγ : IsQuadraticAntiIsometry L₁ L₂ hL₁ hL₂ γ),
      M = partialGlue L₁ L₂ γ hγ.isBilinearAntiIsometry := by
  obtain ⟨H₁, H₂, γ, hγb, rfl⟩ := exists_eq_partialGlue L₁ L₂ M hform hle hleft hright
  have hS : (L₁.orthogonalSum L₂).IsEven := (L₁.isEven_orthogonalSum_iff L₂).mpr ⟨hL₁, hL₂⟩
  let P := (partialGlue L₁ L₂ γ hγb).toIntermediateCarrier
    (partialGlue_form L₁ L₂ γ hγb) (orthogonalSum_carrier_le_partialGlue L₁ L₂ γ hγb)
  have hPe : IntermediateCarrier.IsEven P :=
    (partialGlue L₁ L₂ γ hγb).isEven_toIntermediateCarrier _ _ hMe
  have hPeq : P = (L₁.orthogonalSum L₂).intermediateCarrierOfDiscriminantSubgroup
      (partialGlueSubgroup L₁ L₂ γ) :=
    Subtype.ext <| (coe_toIntermediateCarrier _ _ _).trans (partialGlue_carrier L₁ L₂ γ hγb)
  rw [hPeq, (L₁.orthogonalSum L₂).isEven_intermediateCarrierOfDiscriminantSubgroup_iff hS,
    isQuadraticIsotropic_partialGlueSubgroup_iff L₁ L₂ hL₁ hL₂ γ] at hPe
  exact ⟨H₁, H₂, γ, hPe, rfl⟩

end PartialGluingClassification

/-! ## Nontrivial witnesses for non-unimodular partial gluing -/

section Witnesses

/-- Scoped `NeZero` instance for `-4 : ℤ`, enabling rank-one discriminant APIs on
`rankOne (-4)`. -/
scoped instance instNeZeroNegFourInt : NeZero (-4 : ℤ) := ⟨by norm_num⟩

private theorem even_four_int : Even (4 : ℤ) := ⟨2, by norm_num⟩

private theorem even_neg_four_int : Even (-4 : ℤ) := ⟨-2, by norm_num⟩

/-- Evenness of the positive rank-one lattice `⟨4⟩`. -/
theorem isEven_rankOne_four : (rankOne 4).IsEven := (isEven_rankOne_iff 4).mpr even_four_int

/-- Evenness of the negative rank-one lattice `⟨-4⟩`. -/
theorem isEven_rankOne_neg_four : (rankOne (-4)).IsEven :=
  (isEven_rankOne_iff (-4)).mpr even_neg_four_int

private theorem two_nsmul_two_rankOneClass_four : 2 • ((2 : ℤ) • rankOneClass 4) = 0 :=
  (rankOneDiscriminantEquiv 4).injective <| by
    rw [map_nsmul, rankOneDiscriminantEquiv_zsmul_rankOneClass, map_zero]; decide

private theorem two_rankOneClass_four_ne_zero : (2 : ℤ) • rankOneClass 4 ≠ 0 := fun h0 ↦ by
  have h := congrArg (rankOneDiscriminantEquiv 4) h0
  rw [rankOneDiscriminantEquiv_zsmul_rankOneClass, map_zero] at h
  exact absurd h (by decide)

/-- The unique isomorphism between the order-`2` subgroups `⟨2g₁⟩ ≤ A_{⟨4⟩}` and
`⟨2g₂⟩ ≤ A_{⟨-4⟩}`. -/
noncomputable def rankOneFourOrderTwoEquiv :
    AddSubgroup.zmultiples ((2 : ℤ) • rankOneClass 4) ≃+
      AddSubgroup.zmultiples ((2 : ℤ) • rankOneClass (-4)) :=
  (((rankOneDiscriminantEquiv 4).trans (rankOneDiscriminantEquiv (-4)).symm).addSubgroupMap
    _).trans <| AddEquiv.addSubgroupCongr <| by
    rw [AddMonoidHom.map_zmultiples]
    congr 1
    apply (rankOneDiscriminantEquiv (-4)).injective
    rw [AddMonoidHom.coe_ofClass, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
      rankOneDiscriminantEquiv_zsmul_rankOneClass, rankOneDiscriminantEquiv_zsmul_rankOneClass]

/-- `rankOneFourOrderTwoEquiv` reverses the discriminant quadratic forms of `⟨4⟩` and `⟨-4⟩`. -/
theorem isQuadraticAntiIsometry_rankOneFourOrderTwoEquiv :
    IsQuadraticAntiIsometry (rankOne 4) (rankOne (-4))
      isEven_rankOne_four isEven_rankOne_neg_four rankOneFourOrderTwoEquiv := by
  rw [isQuadraticAntiIsometry_iff]
  rintro ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hgen :
      (rankOneFourOrderTwoEquiv ⟨k • ((2 : ℤ) • rankOneClass 4), hx⟩ :
        (rankOne (-4)).DiscriminantGroup) = (k * 2) • rankOneClass (-4) := by
    apply (rankOneDiscriminantEquiv (-4)).injective
    rw [rankOneFourOrderTwoEquiv, AddEquiv.trans_apply, AddEquiv.addSubgroupCongr_apply,
      AddEquiv.coe_addSubgroupMap_apply, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    dsimp only
    rw [smul_smul, rankOneDiscriminantEquiv_zsmul_rankOneClass,
      rankOneDiscriminantEquiv_zsmul_rankOneClass]
  dsimp only
  rw [hgen, smul_smul, discriminantQuadraticMap_zsmul_rankOneClass (-4) even_neg_four_int (k * 2),
    discriminantQuadraticMap_zsmul_rankOneClass 4 even_four_int (k * 2), ← AddCircle.coe_neg]
  congr 1; push_cast; ring

/-- Negative witness for `IsBilinearAntiIsometry`: on `⟨4⟩` and `⟨4⟩`, the identity equivalence on
`⊤ ≤ A_{⟨4⟩}` does not reverse the discriminant pairing. -/
theorem not_isBilinearAntiIsometry_refl_top_rankOne_four :
    ¬ IsBilinearAntiIsometry (rankOne 4) (rankOne 4)
        (AddEquiv.refl (⊤ : AddSubgroup (rankOne 4).DiscriminantGroup)) := by
  intro h
  have h1 := (isBilinearAntiIsometry_iff _ _ _).mp h
    ⟨rankOneClass 4, trivial⟩ ⟨rankOneClass 4, trivial⟩
  change (rankOne 4).discriminantPairing (rankOneClass 4) (rankOneClass 4) =
    -(rankOne 4).discriminantPairing (rankOneClass 4) (rankOneClass 4) at h1
  rw [discriminantPairing_rankOneClass_self 4, ← sub_eq_zero, sub_neg_eq_add,
    ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff_mem_one] at h1
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp h1
  rw [eq_intCast] at hz
  have h2z : 2 * z = 1 := by exact_mod_cast (by norm_num at hz; linarith : (2 : ℚ) * z = 1)
  omega

/-- Negative witness for `IsQuadraticAntiIsometry`: the identity equivalence on `⊤ ≤ A_{⟨4⟩}` does
not reverse the discriminant quadratic form on `⟨4⟩`. -/
theorem not_isQuadraticAntiIsometry_refl_top_rankOne_four :
    ¬ IsQuadraticAntiIsometry (rankOne 4) (rankOne 4) isEven_rankOne_four isEven_rankOne_four
        (AddEquiv.refl (⊤ : AddSubgroup (rankOne 4).DiscriminantGroup)) := fun h ↦
  not_isBilinearAntiIsometry_refl_top_rankOne_four h.isBilinearAntiIsometry

/-- **Non-unimodular even partial gluing witness**: gluing `⟨4⟩` and `⟨-4⟩` along their order-`2`
discriminant subgroups produces an even nondegenerate lattice of discriminant `4`, strictly
separating general partial gluing from unimodular graph gluing `glueAlongDiscriminant`. -/
noncomputable def rankOneFourOrderTwoPartialGlue : IntegralLattice (ℚ × ℚ) :=
  partialGlue (rankOne 4) (rankOne (-4)) rankOneFourOrderTwoEquiv
    isQuadraticAntiIsometry_rankOneFourOrderTwoEquiv.isBilinearAntiIsometry

/-- `rankOneFourOrderTwoPartialGlue` is an even lattice. -/
theorem isEven_rankOneFourOrderTwoPartialGlue : rankOneFourOrderTwoPartialGlue.IsEven :=
  isEven_partialGlue (rankOne 4) (rankOne (-4))
    isEven_rankOne_four isEven_rankOne_neg_four rankOneFourOrderTwoEquiv
    isQuadraticAntiIsometry_rankOneFourOrderTwoEquiv

/-- `rankOneFourOrderTwoPartialGlue` has discriminant `4`. -/
@[simp]
theorem discriminant_rankOneFourOrderTwoPartialGlue :
    rankOneFourOrderTwoPartialGlue.discriminant = 4 := by
  have hcard : Nat.card (AddSubgroup.zmultiples ((2 : ℤ) • rankOneClass 4)) = 2 :=
    (Nat.card_zmultiples _).trans
      (addOrderOf_eq_prime two_nsmul_two_rankOneClass_four two_rankOneClass_four_ne_zero)
  have hmul := discriminant_partialGlue_mul_natCard_sq (rankOne 4) (rankOne (-4))
    rankOneFourOrderTwoEquiv
    isQuadraticAntiIsometry_rankOneFourOrderTwoEquiv.isBilinearAntiIsometry
  change rankOneFourOrderTwoPartialGlue.discriminant * _ = _ at hmul
  rw [hcard, rankOne_discriminant, rankOne_discriminant] at hmul
  norm_num at hmul; omega

/-- `rankOneFourOrderTwoPartialGlue` is not unimodular (its discriminant is `4 ≠ 1`). -/
theorem not_isUnimodular_rankOneFourOrderTwoPartialGlue :
    ¬ rankOneFourOrderTwoPartialGlue.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, discriminant_rankOneFourOrderTwoPartialGlue]; decide

end Witnesses

end TauCeti.IntegralLattice
