module

public import Mathlib.FieldTheory.Galois.Abelian
public import PaperLib.NumberTheory.LocalField.ArtinCharacter
public import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
public import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import TauCeti.NumberTheory.LocalField.Discriminant.Conductor
import TauCeti.NumberTheory.LocalField.Discriminant.Tower
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic
import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Ramification
import TauCeti.RepresentationTheory.Induction.Monomial
import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Artin–Brauer Integrality, Representation Conductors, and the Conductor–Discriminant Formula

Building on the Artin and Swan character functions and rational ramification-defect sums in
`PaperLib.NumberTheory.LocalField.ArtinCharacter`, this module proves agreement with Serre's
upper-numbering Artin conductor exponent on one-dimensional characters, the tower induction formula
for induced representations, and Artin–Brauer integrality via Brauer's induction theorem combined
with monomiality of nilpotent groups. It then defines the canonical `ℕ`-valued `artinConductor` and
`swanConductor`, establishes their inner-product, exactness, inflation, tame, and unramified APIs,
proves the non-abelian conductor–discriminant formula on the left regular representation and its
decomposition over irreducible representations, and exhibits concrete tamely and wildly ramified
witnesses on `ℚ₃(√3)/ℚ₃` and `ℚ₂(i)/ℚ₂`. All results are proved under standard Lean axioms.

## Main declarations

- `LocalFieldsRamification.exists_natCast_eq_artinConductorRat`,
  `LocalFieldsRamification.exists_natCast_eq_swanConductorRat`: Artin–Brauer integrality of the
  rational Artin and Swan conductors.
- `LocalFieldsRamification.artinConductor`, `LocalFieldsRamification.swanConductor`: canonical
  `ℕ`-valued Artin and Swan conductors of `V : FDRep k Gal(L/K)`.
- `LocalFieldsRamification.artinConductor_ofLinearCharacter`: agreement with
  `TauCeti.LocalFieldsRamification.artinConductorExponent` on linear characters.
- `LocalFieldsRamification.artinConductor_actionRes_restrictNormalHom`,
  `LocalFieldsRamification.swanConductor_actionRes_restrictNormalHom`: inflation invariance along
  Galois intermediate fields.
- `LocalFieldsRamification.artinConductor_indFDRep_intermediateField`,
  `LocalFieldsRamification.artinConductor_indFDRep_tower`: tower induction formulas for
  representations induced from `Gal(L/E)`.
- `LocalFieldsRamification.artinConductor_leftRegular`,
  `LocalFieldsRamification.sum_characterDegree_mul_artinConductor_eq_discriminantExponent`:
  non-abelian conductor–discriminant formula on the regular representation and over irreducibles.
- `LocalFieldsRamification.triadicSqrtThree_leftRegular_artin_and_swan`,
  `LocalFieldsRamification.dyadicSqrtNegOne_leftRegular_artin_and_swan`: concrete `[Nontrivial]`
  tame and wild witnesses.
-/

public section
noncomputable section

open ValuativeRel CategoryTheory IntermediateField TauCeti TauCeti.LocalFieldsRamification

namespace LocalFieldsRamification

/-! ### One-dimensional agreement for rational conductors -/

section OneDimAgreement

private lemma finrank_invariants_ofLinearCharacter {k G : Type*} [Field k] [Group G]
    (χ : G →* kˣ) (H : Subgroup G) [Decidable (H ≤ χ.ker)] :
    Module.finrank k (Representation.invariants
      (Subgroup.resFDRep H (FDRep.ofLinearCharacter χ)).ρ) = if H ≤ χ.ker then 1 else 0 := by
  rw [show Module.finrank k (Representation.invariants
      (Subgroup.resFDRep H (FDRep.ofLinearCharacter χ)).ρ) =
      Module.finrank k (Representation.invariants
        ((Representation.ofLinearCharacter χ).comp H.subtype)) by
      rw [FDRep.ofLinearCharacter_def]; rfl]
  split_ifs with hker
  · rw [show Representation.invariants ((Representation.ofLinearCharacter χ).comp H.subtype) = ⊤ by
      ext x; simp only [Representation.mem_invariants, Submodule.mem_top, iff_true]
      exact fun ⟨g, hg⟩ ↦ by simp [show χ g = 1 from hker hg], finrank_top, Module.finrank_self]
  · rw [show Representation.invariants ((Representation.ofLinearCharacter χ).comp H.subtype) = ⊥ by
      rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0; apply hker; intro g hg
      have hxg := hx ⟨g, hg⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
        Representation.ofLinearCharacter_apply] at hxg
      exact MonoidHom.mem_ker.mpr (Units.ext (mul_right_cancel₀ hx0 (hxg.trans (one_mul x).symm))),
      finrank_bot]

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

private lemma artinConductorRat_ofLinearCharacter_of_isAbelianGalois [IsAbelianGalois K L]
    {k : Type*} [Field k] (χ : (L ≃ₐ[K] L) →* kˣ) :
    artinConductorRat K L (FDRep.ofLinearCharacter χ) = (artinConductorExponent K L χ : ℚ) := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hserre := artinConductorExponent_mul_card_eq_sum_range K L χ ((hN N le_rfl).le.trans bot_le)
  have h0 : (Nat.card (lowerRamificationGroup K L 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [artinConductorRat_eq_sum_range K L _ (hN N le_rfl), eq_comm, ← mul_left_inj' h0,
    Finset.sum_mul, Finset.sum_congr rfl (fun (i : ℕ) _ ↦ show
      (Nat.card (lowerRamificationGroup K L i) : ℚ) /
        (Nat.card (lowerRamificationGroup K L 0) : ℚ) *
        ((Module.finrank k (FDRep.ofLinearCharacter χ) : ℚ) -
          (Module.finrank k (Representation.invariants
            (Subgroup.resFDRep (lowerRamificationGroup K L i)
              (FDRep.ofLinearCharacter χ)).ρ) : ℚ)) *
        (Nat.card (lowerRamificationGroup K L 0) : ℚ) =
      if lowerRamificationGroup K L i ≤ χ.ker then 0
        else (Nat.card (lowerRamificationGroup K L i) : ℚ) by
      rw [FDRep.finrank_ofLinearCharacter, finrank_invariants_ofLinearCharacter χ]
      split_ifs <;> field_simp [h0] <;> ring)]
  simpa [Nat.cast_mul] using show
    ((artinConductorExponent K L χ * Nat.card (lowerRamificationGroup K L 0) : ℕ) : ℚ) =
      ∑ i ∈ Finset.range N, if lowerRamificationGroup K L i ≤ χ.ker then (0 : ℚ)
        else (Nat.card (lowerRamificationGroup K L i) : ℚ) by
    rw [hserre, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- **One-dimensional agreement (rational form)**: on any linear character `χ : Gal(L/K) →* kˣ`
over a characteristic-zero field `k`, `artinConductorRat K L (FDRep.ofLinearCharacter χ)` equals
Serre's upper-numbering `artinConductorExponent K L χ`. -/
@[simp, grind =] theorem artinConductorRat_ofLinearCharacter [IsGalois K L]
    {k : Type*} [Field k] [CharZero k] (χ : (L ≃ₐ[K] L) →* kˣ) :
    artinConductorRat K L (FDRep.ofLinearCharacter χ) = (artinConductorExponent K L χ : ℚ) := by
  let E := fixedField χ.ker
  let _ := finiteIntermediateFieldValuativeRel K L E
  let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have := finiteIntermediateField_valuativeExtension K L E
  let π : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  let χE : (E ≃ₐ[K] E) →* kˣ :=
    (QuotientGroup.kerLift χ).comp (IsGalois.normalAutEquivQuotient χ.ker).symm.toMonoidHom
  have hχE_comp : χE.comp π = χ := by
    ext σ
    have heq : π σ = IsGalois.normalAutEquivQuotient χ.ker (QuotientGroup.mk' χ.ker σ) :=
      (IsGalois.normalAutEquivQuotient_apply χ.ker σ).symm
    change Units.val (QuotientGroup.kerLift χ
      ((IsGalois.normalAutEquivQuotient χ.ker).symm (π σ))) = Units.val (χ σ)
    rw [heq, MulEquiv.symm_apply_apply, QuotientGroup.mk'_apply, QuotientGroup.kerLift_mk]
  have hχE_inj : Function.Injective χE :=
    (QuotientGroup.kerLift_injective χ).comp (IsGalois.normalAutEquivQuotient χ.ker).symm.injective
  have : IsAbelianGalois K E :=
    { is_comm.comm := fun a b ↦ hχE_inj (by rw [map_mul, map_mul, mul_comm]) }
  have hexp_eq : artinConductorExponent K L χ = artinConductorExponent K E χE := by
    apply le_antisymm <;> rw [artinConductorExponent_le_iff]
    · have h1 := upperRamificationGroup_artinConductorExponent_le_ker K E χE
      rw [← map_restrictNormalHom_upperRamificationGroup K E L, Subgroup.map_le_iff_le_comap] at h1
      exact h1.trans fun σ hσ ↦ by simpa [← hχE_comp] using hσ
    · have h1 := upperRamificationGroup_artinConductorExponent_le_ker K L χ
      rw [← map_restrictNormalHom_upperRamificationGroup K E L, Subgroup.map_le_iff_le_comap]
      exact h1.trans fun σ hσ ↦ by simpa [← hχE_comp] using hσ
  rw [show FDRep.ofLinearCharacter χ =
      (Action.res (FGModuleCat k) π).obj (FDRep.ofLinearCharacter χE)
      by rw [FDRep.actionRes_obj_ofLinearCharacter, hχE_comp],
    artinConductorRat_actionRes_restrictNormalHom K E L,
    artinConductorRat_ofLinearCharacter_of_isAbelianGalois K E χE, hexp_eq]

end OneDimAgreement

/-! ### Tower induction formula, Artin–Brauer integrality, and `ℕ`-valued conductors -/

section ShrinkNilpotent
universe u v

private lemma exists_character_eq_indClassFun_of_isNilpotent_univ {k : Type u} {G : Type v}
    [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G] [Group.IsNilpotent G]
    (W : FDRep k G) [Simple W] :
    ∃ (H : Subgroup G) (χ : H →* kˣ), W.character = Subgroup.indClassFun H fun h ↦ (χ h : k) := by
  classical
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Finite (Shrink.{u} G) := Finite.of_equiv G e.symm.toEquiv
  have : Group.IsNilpotent (Shrink.{u} G) := (Group.isNilpotent_congr e).mpr ‹_›
  let W' : FDRep k (Shrink.{u} G) := (Action.res (FGModuleCat k) e.toMonoidHom).obj W
  have : Simple W' := (FDRep.simple_iff_isIrreducible W').mpr <|
    (MonoidHom.isIrreducible_comp_surjective_iff (ρ := W.ρ) e.toMonoidHom e.surjective).mpr
      (FDRep.isIrreducible_of_simple W)
  obtain ⟨H₀, χ₀, hχ₀⟩ := FDRep.exists_character_eq_indClassFun_of_isNilpotent W'
  let H : Subgroup G := H₀.map e.toMonoidHom
  let ψ : H →* H₀ := (e.subgroupMap H₀).symm.toMonoidHom
  refine ⟨H, χ₀.comp ψ, funext fun g ↦ ?_⟩
  have hg := congrFun hχ₀ (e.symm g)
  rw [FDRep.character_actionRes, show e.toMonoidHom (e.symm g) = g from e.apply_symm_apply g] at hg
  let _ : Fintype (Shrink.{u} G) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite G
  rw [hg, Subgroup.indClassFun_eq_natCard_inv_mul_sum H₀
      (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H₀)).ne').isUnit
      (ClassFunction.mem_iff.mpr fun s t ↦ by simp [mul_comm]),
    Subgroup.indClassFun_eq_natCard_inv_mul_sum H
      (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne').isUnit
      (ClassFunction.mem_iff.mpr fun s t ↦ by simp [mul_comm]),
    Nat.card_congr (e.subgroupMap H₀).toEquiv]
  congr 1; refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  change (if h : x⁻¹ * e.symm g * x ∈ H₀ then (χ₀ ⟨x⁻¹ * e.symm g * x, h⟩ : k) else 0) =
    if h : (e x)⁻¹ * g * e x ∈ H then ((χ₀.comp ψ) ⟨(e x)⁻¹ * g * e x, h⟩ : k) else 0
  by_cases hx : x⁻¹ * e.symm g * x ∈ H₀
  · have hex : (e x)⁻¹ * g * e x ∈ H :=
      ⟨x⁻¹ * e.symm g * x, hx, by simp [map_mul, map_inv, e.apply_symm_apply]⟩
    rw [dite_eq_left hx, dite_eq_left hex]
    refine congrArg Units.val (congrArg χ₀ ((e.subgroupMap H₀).injective ?_))
    have hr : e.subgroupMap H₀ (ψ ⟨(e x)⁻¹ * g * e x, hex⟩) = ⟨(e x)⁻¹ * g * e x, hex⟩ :=
      (e.subgroupMap H₀).apply_symm_apply _
    rw [hr]; ext; simp [map_mul, map_inv, e.apply_symm_apply]
  · have hex : (e x)⁻¹ * g * e x ∉ H := fun ⟨y, hy, hy_eq⟩ ↦ hx <| by
      have heq : e y = e (x⁻¹ * e.symm g * x) := by
        simpa [map_mul, map_inv, e.apply_symm_apply] using hy_eq
      rwa [← e.injective heq]
    rw [dite_eq_right hx, dite_eq_right hex]

end ShrinkNilpotent

section RestrictScalarsEquiv
variable (K E L : Type*) [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]

/-- Isomorphism between `(AlgEquiv.restrictScalarsHom K).range ≤ Gal(L/K)` and `Gal(L/E)`. -/
def restrictScalarsRangeEquiv :
    (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range ≃* (L ≃ₐ[E] L) :=
  (MulEquiv.ofBijective (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).rangeRestrict
    ⟨fun _ _ h ↦ AlgEquiv.restrictScalars_injective K (congrArg Subtype.val h),
      MonoidHom.rangeRestrict_surjective _⟩).symm

/-- `restrictScalarsRangeEquiv` sends a subgroup element to an `E`-automorphism whose scalar
restriction to `K` recovers the element. -/
@[simp, grind =] theorem restrictScalars_restrictScalarsRangeEquiv
    (h : (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range) :
    (restrictScalarsRangeEquiv K E L h).restrictScalars K = (h : L ≃ₐ[K] L) := by
  obtain ⟨τ, hτ⟩ := h.2
  have heq : h = (restrictScalarsRangeEquiv K E L).symm τ := Subtype.ext hτ.symm
  calc (restrictScalarsRangeEquiv K E L h).restrictScalars K
      = (restrictScalarsRangeEquiv K E L
          ((restrictScalarsRangeEquiv K E L).symm τ)).restrictScalars K := by rw [← heq]
    _ = τ.restrictScalars K := by rw [MulEquiv.apply_symm_apply]
    _ = (h : L ≃ₐ[K] L) := hτ

end RestrictScalarsEquiv

section TowerInduction
variable (K E L : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K E] [ValuativeExtension K E] [Algebra E L] [ValuativeExtension E L] [Module.Finite E L]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L] [IsScalarTower K E L]

private lemma fullArtinCharFun_restrictScalars [DecidableEq (L ≃ₐ[E] L)] (τ : L ≃ₐ[E] L) :
    have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
    fullArtinCharFun K L (τ.restrictScalars K) = (inertiaDegree K E : ℤ) * fullArtinCharFun E L τ +
      if τ = 1 then
        (Nat.card (L ≃ₐ[E] L) : ℤ) * (inertiaDegree K E : ℤ) * (differentExponent K E : ℤ)
      else 0 := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable K E L
  by_cases hτ : τ = 1
  · subst hτ
    rw [show (1 : L ≃ₐ[E] L).restrictScalars K = 1 from
        map_one (AlgEquiv.restrictScalarsHom (S := E) (A := L) K),
      fullArtinCharFun_one, fullArtinCharFun_one, ite_eq_left rfl]
    have htow := discriminantExponent_tower K E L
    have hVE : @discriminantExponent K L _ _ _ _ _ _ _ _ _ (ValuativeExtension.trans K E L) _ =
        discriminantExponent K L := by congr
    rw [hVE] at htow
    rw [htow, IsGalois.card_aut_eq_finrank E L,
      discriminantExponent_eq_inertiaDegree_mul_differentExponent K E]
    push_cast; ring
  · have hne : τ.restrictScalars K ≠ 1 := fun h1 ↦ hτ <|
      AlgEquiv.restrictScalars_injective K
        (h1.trans (map_one (AlgEquiv.restrictScalarsHom (S := E) (A := L) K)).symm)
    rw [ite_eq_right hτ, add_zero, fullArtinCharFun_of_ne_one hne, fullArtinCharFun_of_ne_one hτ,
      lowerIndex_restrictScalars, inertiaDegree_tower (K := K) (L := E) L]
    push_cast; ring

/-- **Tower induction formula (rational form)** in a scalar tower `L/E/K`. -/
theorem artinConductorRat_indFDRep_tower {k : Type*} [Field k] [CharZero k]
    (U : FDRep k (L ≃ₐ[E] L)) : artinConductorRat K L
      (indFDRep ((Action.res (FGModuleCat k)
        (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U)) =
      (inertiaDegree K E : ℚ) *
        ((differentExponent K E : ℚ) * (Module.finrank k U : ℚ) + artinConductorRat E L U) := by
  classical
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  set H := (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range
  set eH := restrictScalarsRangeEquiv K E L
  set UH : FDRep k H := (Action.res (FGModuleCat k) eH.toMonoidHom).obj U
  have hG_unit : IsUnit (Nat.card (L ≃ₐ[K] L) : k) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hEL_ne : (Nat.card (L ≃ₐ[E] L) : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply Rat.cast_injective (α := k)
  rw [cast_artinConductorRat_eq_inv_card_gal_mul_sum K L (indFDRep UH)]
  let fullCF : ClassFunction k (L ≃ₐ[K] L) :=
    ⟨fun σ ↦ (fullArtinCharFun K L σ : k), fullArtinCharFun_mem_classFunction K L k⟩
  have hfrob := frobenius_reciprocity_classFunction (k := k) (G := L ≃ₐ[K] L) (S := H) hG_unit
    (ClassFunction.ofFDRep UH) fullCF
  have hlhs : (Nat.card (L ≃ₐ[K] L) : k)⁻¹ *
      ∑ σ : L ≃ₐ[K] L, (fullArtinCharFun K L σ : k) * (indFDRep UH).character σ⁻¹ =
      (Nat.card (L ≃ₐ[E] L) : k)⁻¹ *
        ∑ τ : L ≃ₐ[E] L, U.character τ⁻¹ * (fullArtinCharFun K L (τ.restrictScalars K) : k) := by
    have h1 : (∑ σ : L ≃ₐ[K] L, (fullArtinCharFun K L σ : k) * (indFDRep UH).character σ⁻¹) =
        ∑ σ : L ≃ₐ[K] L, Subgroup.indClassFun H (ClassFunction.ofFDRep UH).1 σ *
          fullCF.1 σ⁻¹ := by
      refine (Fintype.sum_equiv (Equiv.inv (L ≃ₐ[K] L)) _ _ fun σ ↦ ?_).symm
      have hcoe : (ClassFunction.ofFDRep UH).1 = UH.character :=
        funext fun s ↦ ClassFunction.ofFDRep_apply UH s
      rw [Equiv.inv_apply, inv_inv, hcoe, Subgroup.indClassFun_ofFDRep_character, mul_comm]
    rw [h1, hfrob, Nat.card_congr eH.toEquiv]; congr 1
    rw [← Fintype.sum_equiv eH.toEquiv
      (fun s : H ↦ UH.character s⁻¹ * (fullArtinCharFun K L (s : L ≃ₐ[K] L) : k))
      (fun τ : L ≃ₐ[E] L ↦ U.character τ⁻¹ * (fullArtinCharFun K L (τ.restrictScalars K) : k))
      (fun s ↦ by
        have hchar : UH.character s⁻¹ = U.character (eH s)⁻¹ := by
          rw [FDRep.character_actionRes, map_inv]; rfl
        rw [hchar, (restrictScalars_restrictScalarsRangeEquiv K E L s).symm]; rfl)]
    convert Fintype.sum_equiv (Equiv.inv H)
      (fun s : H ↦ (ClassFunction.ofFDRep UH).1 s * fullCF.1 (s : L ≃ₐ[K] L)⁻¹)
      (fun s : H ↦ UH.character s⁻¹ * (fullArtinCharFun K L (s : L ≃ₐ[K] L) : k))
      fun s ↦ by
        simp only [Equiv.inv_apply, Subgroup.coe_inv, inv_inv, ClassFunction.ofFDRep_apply, fullCF]
  rw [hlhs]
  simp_rw [show ∀ τ : L ≃ₐ[E] L,
      U.character τ⁻¹ * (fullArtinCharFun K L (τ.restrictScalars K) : k) =
        (inertiaDegree K E : k) * ((fullArtinCharFun E L τ : k) * U.character τ⁻¹) +
          if τ = 1 then (Nat.card (L ≃ₐ[E] L) : k) * (inertiaDegree K E : k) *
            (differentExponent K E : k) * U.character 1 else 0 from fun τ ↦ by
    rw [fullArtinCharFun_restrictScalars K E L τ]
    by_cases hτ : τ = 1
    · subst hτ; simp only [ite_true, inv_one, Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
    · simp only [ite_eq_right hτ, add_zero, Int.cast_mul, Int.cast_natCast]; ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ 1,
    ite_eq_left (Finset.mem_univ (1 : L ≃ₐ[E] L)), FDRep.char_one]
  push_cast; rw [cast_artinConductorRat_eq_inv_card_gal_mul_sum E L U]; field_simp [hEL_ne]; ring

end TowerInduction

section IntegralityAndDefs
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L] [IsGalois K L]

private lemma artinConductorRat_indFDRep_intermediateField {k : Type*} [Field k] [CharZero k]
    (E : IntermediateField K L) (U : FDRep k E.fixingSubgroup) :
    let _ := finiteIntermediateFieldValuativeRel K L E
    let _ := finiteIntermediateFieldTopology K L E
    have := finiteIntermediateField_isNonarchimedeanLocalField K L E
    have := finiteIntermediateField_valuativeExtension K L E
    artinConductorRat K L (indFDRep U) = (inertiaDegree K E : ℚ) *
      ((differentExponent K E : ℚ) * (Module.finrank k U : ℚ) + artinConductorRat E L
        ((Action.res (FGModuleCat k) E.fixingSubgroupEquiv.symm.toMonoidHom).obj U)) := by
  classical
  let _ := finiteIntermediateFieldValuativeRel K L E
  let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have := finiteIntermediateField_valuativeExtension K L E
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  set UE : FDRep k (L ≃ₐ[E] L) :=
    (Action.res (FGModuleCat k) E.fixingSubgroupEquiv.symm.toMonoidHom).obj U
  set H := (AlgEquiv.restrictScalarsHom (S := E) (A := L) K).range
  have hrange : H = E.fixingSubgroup := by
    ext σ; exact ⟨fun ⟨τ, hτ⟩ ⟨x, hx⟩ ↦ hτ ▸ τ.commutes ⟨x, hx⟩,
      fun hσ ↦ ⟨E.fixingSubgroupEquiv ⟨σ, hσ⟩, rfl⟩⟩
  have hchar_eq : (indFDRep U).character =
      (indFDRep ((Action.res (FGModuleCat k)
        (restrictScalarsRangeEquiv K E L).toMonoidHom).obj UE)).character := by
    funext g
    rw [character_ind (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit U g,
      character_ind (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit _ g,
      show Nat.card E.fixingSubgroup = Nat.card H by rw [hrange]]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x⁻¹ * g * x ∈ E.fixingSubgroup
    · have hxH : x⁻¹ * g * x ∈ H := by rwa [hrange]
      rw [dite_eq_left hx, dite_eq_left hxH]
      exact congrArg U.character (E.fixingSubgroup.subtype_injective
        (restrictScalars_restrictScalarsRangeEquiv K E L _)).symm
    · have hxH : x⁻¹ * g * x ∉ H := by rwa [hrange]
      rw [dite_eq_right hx, dite_eq_right hxH]
  have hcond_eq : artinConductorRat K L (indFDRep U) =
      artinConductorRat K L (indFDRep ((Action.res (FGModuleCat k)
        (restrictScalarsRangeEquiv K E L).toMonoidHom).obj UE)) := by
    apply Rat.cast_injective (α := k)
    rw [cast_artinConductorRat_eq_inv_card_mul_sum, cast_artinConductorRat_eq_inv_card_mul_sum,
      hchar_eq]
  have hdim_UE : Module.finrank k UE = Module.finrank k U := rfl
  rw [hcond_eq, artinConductorRat_indFDRep_tower K E L UE, hdim_UE]

/-- **Artin–Brauer integrality (for `artinConductorRat`)**: `artinConductorRat K L V` is a natural
number for every `V : FDRep k Gal(L/K)` over a characteristic-zero field `k`. -/
theorem exists_natCast_eq_artinConductorRat {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) : ∃ n : ℕ, (n : ℚ) = artinConductorRat K L V := by
  classical
  let K' := AlgebraicClosure k
  set VK' : FDRep K' (L ≃ₐ[K] L) := FDRep.ofShrink (Representation.baseChange K' V.ρ)
  rw [← artinConductorRat_baseChange K L (k' := K') V]
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  let Φ : ((L ≃ₐ[K] L) → K') →+ K' :=
    { toFun := fun f ↦ (Nat.card (lowerRamificationGroup K L 0) : K')⁻¹ *
        ∑ σ : lowerRamificationGroup K L 0, (artinCharFun K L σ : K') * f (σ : L ≃ₐ[K] L)⁻¹
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib] }
  have hmonomial : ∀ (H : Subgroup (L ≃ₐ[K] L)) (ψ : H →* K'ˣ),
      Φ (Subgroup.indClassFun H fun h ↦ (ψ h : K')) ∈ Set.range (Int.cast : ℤ → K') := by
    intro H ψ; let E := fixedField H
    let _ := finiteIntermediateFieldValuativeRel K L E
    let _ := finiteIntermediateFieldTopology K L E
    have := finiteIntermediateField_isNonarchimedeanLocalField K L E
    have := finiteIntermediateField_valuativeExtension K L E
    have hfix : E.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
    let ψE : E.fixingSubgroup →* K'ˣ := ψ.comp (MulEquiv.subgroupCongr hfix).toMonoidHom
    let U : FDRep K' E.fixingSubgroup := FDRep.ofLinearCharacter ψE
    have hchar_eq : Subgroup.indClassFun H (fun h ↦ (ψ h : K')) = (indFDRep U).character := by
      funext g
      rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum H
          (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
          (ClassFunction.mem_iff.mpr fun s t ↦ by simp [mul_comm]) g,
        character_ind (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit U g,
        show Nat.card H = Nat.card E.fixingSubgroup by rw [hfix]]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x⁻¹ * g * x ∈ H
      · have hxE : x⁻¹ * g * x ∈ E.fixingSubgroup := by rwa [hfix]
        rw [dite_eq_left hx, dite_eq_left hxE, FDRep.char_ofLinearCharacter]; rfl
      · have hxE : x⁻¹ * g * x ∉ E.fixingSubgroup := by rwa [hfix]
        rw [dite_eq_right hx, dite_eq_right hxE]
    rw [hchar_eq, show Φ (indFDRep U).character = (artinConductorRat K L (indFDRep U) : K') from
        (cast_artinConductorRat_eq_inv_card_mul_sum K L (indFDRep U)).symm,
      artinConductorRat_indFDRep_intermediateField K L E U, FDRep.finrank_ofLinearCharacter,
      FDRep.actionRes_obj_ofLinearCharacter, artinConductorRat_ofLinearCharacter E L]
    refine ⟨((inertiaDegree K E * (differentExponent K E * 1 +
      artinConductorExponent E L (ψE.comp E.fixingSubgroupEquiv.symm.toMonoidHom)) : ℕ) : ℤ), ?_⟩
    push_cast; rfl
  have hspan : ClassFunction.indCharacterSpanInt K' (L ≃ₐ[K] L) (fun C ↦ IsElementary C) ≤
      (Int.castRingHom K').range.toAddSubgroup.comap Φ := by
    rw [ClassFunction.indCharacterSpanInt_le_iff]; intro C hC _ ρ hρ
    have : Group.IsNilpotent C := hC.isNilpotent
    let W : FDRep K' C := FDRep.of ρ
    have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr hρ
    obtain ⟨M₀, χ₀, hWchar⟩ := exists_character_eq_indClassFun_of_isNilpotent_univ W
    obtain ⟨M, hMC, rfl⟩ : ∃ M ≤ C, M.subgroupOf C = M₀ :=
      ⟨M₀.map C.subtype, Subgroup.map_subtype_le M₀,
        Subgroup.comap_map_eq_self_of_injective C.subtype_injective M₀⟩
    set χM : M →* K'ˣ := χ₀.comp (Subgroup.subgroupOfEquivOfLe hMC).symm.toMonoidHom
    have hconjM : ∀ y s : M, (χM (s * y * s⁻¹) : K') = (χM y : K') := fun y s ↦ by
      rw [map_mul, map_mul, map_inv, mul_comm (χM s) (χM y), mul_assoc, mul_inv_cancel, mul_one]
    have hcoeρ : ((ClassFunction.ofCharacter ρ : ClassFunction K' C) : C → K') = W.character :=
      funext fun s ↦ ClassFunction.ofCharacter_apply ρ s
    have h1 : ((C.indClassFunction (ClassFunction.ofCharacter ρ) :
          ClassFunction K' (L ≃ₐ[K] L)) : (L ≃ₐ[K] L) → K') = Subgroup.indClassFun C W.character :=
      funext fun g ↦ (Subgroup.indClassFunction_apply C (ClassFunction.ofCharacter ρ) g).trans
        (congrFun (congrArg (Subgroup.indClassFun C) hcoeρ) g)
    have hsub_ind : Subgroup.indClassFun M (fun m ↦ (χM m : K')) =
        Subgroup.indClassFun C (Subgroup.indClassFun (M.subgroupOf C) fun h ↦ (χ₀ h : K')) :=
      (Subgroup.indClassFun_indClassFun_subgroupOf (f := fun m : M ↦ (χM m : K')) M hMC
        hconjM).symm
    rw [AddSubgroup.mem_comap, h1, hWchar, ← hsub_ind]; exact hmonomial M χM
  obtain ⟨z, hz⟩ := hspan (ClassFunction.character_mem_indCharacterSpanInt_isElementary VK')
  have hΦ_VK' : Φ VK'.character = (artinConductorRat K L VK' : K') :=
    (cast_artinConductorRat_eq_inv_card_mul_sum K L VK').symm
  rw [hΦ_VK'] at hz
  have hz_rat : (z : ℚ) = artinConductorRat K L VK' :=
    Rat.cast_injective (α := K') (by simpa using hz)
  have hz_nn : 0 ≤ z := by exact_mod_cast (hz_rat.symm ▸ artinConductorRat_nonneg K L VK')
  exact ⟨z.toNat, by rw [← hz_rat, ← Int.cast_natCast, Int.toNat_of_nonneg hz_nn]⟩

/-- **Artin–Brauer integrality (for `swanConductorRat`)**: `swanConductorRat K L V` is a natural
number for every `V : FDRep k Gal(L/K)` over a characteristic-zero field `k`. -/
theorem exists_natCast_eq_swanConductorRat {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) : ∃ n : ℕ, (n : ℚ) = swanConductorRat K L V := by
  obtain ⟨f, hf⟩ := exists_natCast_eq_artinConductorRat K L V
  have hrel := artinConductorRat_eq_swanConductorRat_add K L V
  set z : ℤ := (f : ℤ) - ((Module.finrank k V : ℤ) -
    (Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) : ℤ))
  have hz : (z : ℚ) = swanConductorRat K L V := by
    simp only [z, Int.cast_sub, Int.cast_natCast, hf]; linarith
  have hz_nn : 0 ≤ z := by exact_mod_cast (hz.symm ▸ swanConductorRat_nonneg K L V)
  exact ⟨z.toNat, by rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz_nn]⟩

/-- The canonical `ℕ`-valued **Artin conductor** `f_{\mathrm{Art}}(V) ∈ ℕ` of
`V : FDRep k Gal(L/K)`. -/
def artinConductor {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) : ℕ :=
  (exists_natCast_eq_artinConductorRat K L V).choose

/-- Defining specification of `artinConductor`: its rational cast equals `artinConductorRat`. -/
theorem natCast_artinConductor_rat {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) : (artinConductor K L V : ℚ) = artinConductorRat K L V :=
  (exists_natCast_eq_artinConductorRat K L V).choose_spec

/-- Defining formula for `LocalFieldsRamification.artinConductor`. -/
theorem artinConductor_def {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductor K L V = (exists_natCast_eq_artinConductorRat K L V).choose := (rfl)

/-- The canonical `ℕ`-valued **Swan conductor** `\mathrm{sw}(V) ∈ ℕ` of `V : FDRep k Gal(L/K)`. -/
def swanConductor {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) : ℕ :=
  (exists_natCast_eq_swanConductorRat K L V).choose

/-- Defining specification of `swanConductor`: its rational cast equals `swanConductorRat`. -/
theorem natCast_swanConductor_rat {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) : (swanConductor K L V : ℚ) = swanConductorRat K L V :=
  (exists_natCast_eq_swanConductorRat K L V).choose_spec

/-- Defining formula for `LocalFieldsRamification.swanConductor`. -/
theorem swanConductor_def {k : Type*} [Field k] [CharZero k] (V : FDRep k (L ≃ₐ[K] L)) :
    swanConductor K L V = (exists_natCast_eq_swanConductorRat K L V).choose := (rfl)

/-! ### Exactness, tame/wild criteria, and conductor–discriminant formula -/

/-- Cast of `artinConductor` to any division ring `R`. -/
@[simp, grind =] theorem natCast_artinConductor {k R : Type*} [Field k] [CharZero k]
    [DivisionRing R] (V : FDRep k (L ≃ₐ[K] L)) :
    (artinConductor K L V : R) = (artinConductorRat K L V : R) := by
  rw [← natCast_artinConductor_rat, Rat.cast_natCast]

/-- Cast of `swanConductor` to any division ring `R`. -/
@[simp, grind =] theorem natCast_swanConductor {k R : Type*} [Field k] [CharZero k]
    [DivisionRing R] (V : FDRep k (L ≃ₐ[K] L)) :
    (swanConductor K L V : R) = (swanConductorRat K L V : R) := by
  rw [← natCast_swanConductor_rat, Rat.cast_natCast]

/-- Decomposition `f_{\mathrm{Art}}(V) = \mathrm{sw}(V) + (\dim V - \dim V^{G_0})` in `ℕ`. -/
theorem artinConductor_eq_swanConductor_add {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductor K L V = swanConductor K L V + (Module.finrank k V -
      Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ)) := by
  have hle : Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) ≤ Module.finrank k V :=
    Submodule.finrank_le _
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, Nat.cast_sub hle, natCast_artinConductor_rat, natCast_swanConductor_rat,
    artinConductorRat_eq_swanConductorRat_add]

/-- **Character inner-product formula for `artinConductor`** over `G_0(L/K)`. -/
theorem cast_artinConductor_eq_inv_card_mul_sum {k : Type*} [Field k] [CharZero k]
    [Fintype (lowerRamificationGroup K L 0)] (V : FDRep k (L ≃ₐ[K] L)) :
    (artinConductor K L V : k) = (Nat.card (lowerRamificationGroup K L 0) : k)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (artinCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ := by
  rw [natCast_artinConductor, cast_artinConductorRat_eq_inv_card_mul_sum]

/-- Complex-conjugate inner-product formula for `artinConductor` over `ℂ`. -/
theorem cast_artinConductor_complex_eq_inv_card_mul_sum
    [Fintype (lowerRamificationGroup K L 0)] (V : FDRep ℂ (L ≃ₐ[K] L)) :
    (artinConductor K L V : ℂ) = (Nat.card (lowerRamificationGroup K L 0) : ℂ)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (artinCharFun K L σ : ℂ) * (starRingEnd ℂ) (V.character σ) := by
  rw [cast_artinConductor_eq_inv_card_mul_sum]; simp only [FDRep.conj_char]

/-- **Character inner-product formula for `swanConductor`** over `G_0(L/K)`. -/
theorem cast_swanConductor_eq_inv_card_mul_sum {k : Type*} [Field k] [CharZero k]
    [Fintype (lowerRamificationGroup K L 0)] (V : FDRep k (L ≃ₐ[K] L)) :
    (swanConductor K L V : k) = (Nat.card (lowerRamificationGroup K L 0) : k)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (swanCharFun K L σ : k) * V.character (σ : L ≃ₐ[K] L)⁻¹ := by
  rw [natCast_swanConductor, cast_swanConductorRat_eq_inv_card_mul_sum]

/-- Complex-conjugate inner-product formula for `swanConductor` over `ℂ`. -/
theorem cast_swanConductor_complex_eq_inv_card_mul_sum
    [Fintype (lowerRamificationGroup K L 0)] (V : FDRep ℂ (L ≃ₐ[K] L)) :
    (swanConductor K L V : ℂ) = (Nat.card (lowerRamificationGroup K L 0) : ℂ)⁻¹ *
      ∑ σ : lowerRamificationGroup K L 0,
        (swanCharFun K L σ : ℂ) * (starRingEnd ℂ) (V.character σ) := by
  rw [cast_swanConductor_eq_inv_card_mul_sum]; simp only [FDRep.conj_char]

/-- Base change preserves `artinConductor`. -/
@[simp, grind =] theorem artinConductor_baseChange {k k' : Type*} [Field k] [CharZero k]
    [Field k'] [CharZero k'] [Algebra k k'] (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductor K L (FDRep.ofShrink (Representation.baseChange k' V.ρ)) =
      artinConductor K L V := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_artinConductor_rat, natCast_artinConductor_rat, artinConductorRat_baseChange]

/-- Base change preserves `swanConductor`. -/
@[simp, grind =] theorem swanConductor_baseChange {k k' : Type*} [Field k] [CharZero k]
    [Field k'] [CharZero k'] [Algebra k k'] (V : FDRep k (L ≃ₐ[K] L)) :
    swanConductor K L (FDRep.ofShrink (Representation.baseChange k' V.ρ)) =
      swanConductor K L V := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_swanConductor_rat, natCast_swanConductor_rat, swanConductorRat_baseChange]

/-- Isomorphic representations have equal Artin conductors. -/
theorem artinConductor_congr {k : Type*} [Field k] [CharZero k]
    {V W : FDRep k (L ≃ₐ[K] L)} (e : V ≅ W) : artinConductor K L V = artinConductor K L W := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_artinConductor_rat, natCast_artinConductor_rat, artinConductorRat_congr K L e]

/-- Isomorphic representations have equal Swan conductors. -/
theorem swanConductor_congr {k : Type*} [Field k] [CharZero k]
    {V W : FDRep k (L ≃ₐ[K] L)} (e : V ≅ W) : swanConductor K L V = swanConductor K L W := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_swanConductor_rat, natCast_swanConductor_rat, swanConductorRat_congr K L e]

/-- Additivity of `artinConductor` on biproducts (`V ⊞ W`). -/
@[simp, grind =] theorem artinConductor_biprod {k : Type*} [Field k] [CharZero k]
    (V W : FDRep k (L ≃ₐ[K] L)) :
    artinConductor K L (Limits.biprod V W) = artinConductor K L V + artinConductor K L W := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, natCast_artinConductor_rat, natCast_artinConductor_rat,
    natCast_artinConductor_rat, artinConductorRat_biprod]

/-- Additivity of `swanConductor` on biproducts (`V ⊞ W`). -/
@[simp, grind =] theorem swanConductor_biprod {k : Type*} [Field k] [CharZero k]
    (V W : FDRep k (L ≃ₐ[K] L)) :
    swanConductor K L (Limits.biprod V W) = swanConductor K L V + swanConductor K L W := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, natCast_swanConductor_rat, natCast_swanConductor_rat,
    natCast_swanConductor_rat, swanConductorRat_biprod]

/-- Additivity of `artinConductor` on short exact sequences in `FDRep k Gal(L/K)`. -/
theorem artinConductor_add_of_shortExact {k : Type*} [Field k] [CharZero k]
    {S : ShortComplex (FDRep k (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    artinConductor K L S.X₂ = artinConductor K L S.X₁ + artinConductor K L S.X₃ := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, natCast_artinConductor_rat, natCast_artinConductor_rat,
    natCast_artinConductor_rat, artinConductorRat_add_of_shortExact K L hS]

/-- Additivity of `swanConductor` on short exact sequences in `FDRep k Gal(L/K)`. -/
theorem swanConductor_add_of_shortExact {k : Type*} [Field k] [CharZero k]
    {S : ShortComplex (FDRep k (L ≃ₐ[K] L))} (hS : S.ShortExact) :
    swanConductor K L S.X₂ = swanConductor K L S.X₁ + swanConductor K L S.X₃ := by
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_add, natCast_swanConductor_rat, natCast_swanConductor_rat,
    natCast_swanConductor_rat, swanConductorRat_add_of_shortExact K L hS]

/-- **Unramified criterion**: `artinConductor K L V = 0` iff `G_0(L/K)` acts trivially on `V`. -/
theorem artinConductor_eq_zero_iff {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    artinConductor K L V = 0 ↔ ∀ σ ∈ lowerRamificationGroup K L 0, V.ρ σ = 1 := by
  rw [← Nat.cast_eq_zero (R := ℚ), natCast_artinConductor_rat, artinConductorRat_eq_zero_iff]

/-- **Tamely ramified criterion**: `swanConductor K L V = 0` iff `G_1(L/K)` acts trivially
on `V`. -/
theorem swanConductor_eq_zero_iff {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (L ≃ₐ[K] L)) :
    swanConductor K L V = 0 ↔ ∀ σ ∈ lowerRamificationGroup K L 1, V.ρ σ = 1 := by
  rw [← Nat.cast_eq_zero (R := ℚ), natCast_swanConductor_rat, swanConductorRat_eq_zero_iff]

/-- When `V` is tamely ramified (`swanConductor K L V = 0`), `artinConductor` equals
`dim V - dim V^{G_0}`. -/
theorem artinConductor_eq_sub_of_swanConductor_eq_zero {k : Type*} [Field k] [CharZero k]
    {V : FDRep k (L ≃ₐ[K] L)} (hsw : swanConductor K L V = 0) :
    artinConductor K L V = Module.finrank k V -
      Module.finrank k (Representation.invariants
        (Subgroup.resFDRep (lowerRamificationGroup K L 0) V).ρ) := by
  rw [artinConductor_eq_swanConductor_add, hsw, zero_add]

/-- **One-dimensional agreement**: on any linear character `χ : Gal(L/K) →* kˣ`,
`artinConductor K L (FDRep.ofLinearCharacter χ)` equals `artinConductorExponent K L χ`. -/
@[simp, grind =] theorem artinConductor_ofLinearCharacter {k : Type*} [Field k] [CharZero k]
    (χ : (L ≃ₐ[K] L) →* kˣ) :
    artinConductor K L (FDRep.ofLinearCharacter χ) = artinConductorExponent K L χ := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_artinConductor_rat, artinConductorRat_ofLinearCharacter]

/-- **Abelian conductor–discriminant recovery**: when `L/K` is an abelian Galois extension and `k`
has enough roots of unity of order `exp(Gal(L/K))`, summing `artinConductor` over one-dimensional
characters recovers `discriminantExponent K L`. -/
theorem finsum_artinConductor_ofLinearCharacter_eq_discriminantExponent (K' L' : Type*)
    [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
    [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
    [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L'] [IsAbelianGalois K' L']
    (k : Type*) [Field k] [CharZero k]
    [HasEnoughRootsOfUnity k (Monoid.exponent (L' ≃ₐ[K'] L'))] :
    ∑ᶠ χ : (L' ≃ₐ[K'] L') →* kˣ, artinConductor K' L' (FDRep.ofLinearCharacter χ) =
      discriminantExponent K' L' := by
  simp_rw [artinConductor_ofLinearCharacter]
  exact finsum_artinConductorExponent_eq_discriminantExponent K' L' k

/-- **Tower induction formula for `artinConductor`** along any intermediate field `E` of `L/K`. -/
theorem artinConductor_indFDRep_intermediateField {k : Type*} [Field k] [CharZero k]
    (E : IntermediateField K L) (U : FDRep k E.fixingSubgroup) :
    let _ := finiteIntermediateFieldValuativeRel K L E
    let _ := finiteIntermediateFieldTopology K L E
    have := finiteIntermediateField_isNonarchimedeanLocalField K L E
    have := finiteIntermediateField_valuativeExtension K L E
    artinConductor K L (indFDRep U) = inertiaDegree K E *
      (differentExponent K E * Module.finrank k U + artinConductor E L
        ((Action.res (FGModuleCat k) E.fixingSubgroupEquiv.symm.toMonoidHom).obj U)) := by
  let _ := finiteIntermediateFieldValuativeRel K L E
  let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have := finiteIntermediateField_valuativeExtension K L E
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_artinConductor_rat, artinConductorRat_indFDRep_intermediateField K L E U]
  push_cast; rw [natCast_artinConductor_rat]

private lemma character_ofShrink_leftRegular {k G : Type*} [Field k] [Group G] [Finite G]
    [DecidableEq G] (g : G) : (FDRep.ofShrink (Representation.leftRegular k G)).character g =
      if g = 1 then (Nat.card G : k) else 0 := by
  rw [FDRep.character_ofShrink,
    show Representation.leftRegular k G = Representation.ofMulAction k G G from rfl,
    TauCeti.char_ofMulAction]
  by_cases hg : g = 1
  · subst hg
    have heq : {x : G // (1 : G) • x = x} ≃ G := Equiv.subtypeUnivEquiv fun x : G ↦ one_smul G x
    rw [ite_eq_left rfl, Nat.card_congr heq]
  · rw [ite_eq_right hg]
    have : IsEmpty {x : G // g • x = x} :=
      ⟨fun ⟨x, hx⟩ ↦ hg (mul_right_cancel (hx.trans (one_mul x).symm))⟩
    have hc : Nat.card {x : G // g • x = x} = 0 := Nat.card_eq_zero.mpr (Or.inl inferInstance)
    rw [hc, Nat.cast_zero]

/-- **Non-abelian conductor–discriminant formula on the left regular representation**:
`f_{\mathrm{Art}}(k[Gal(L/K)]) = δ(L/K)`. -/
@[simp, grind =] theorem artinConductor_leftRegular (k : Type*) [Field k] [CharZero k] :
    artinConductor K L (FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))) =
      discriminantExponent K L := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  set reg := FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))
  apply Nat.cast_injective (R := k)
  rw [natCast_artinConductor, cast_artinConductorRat_eq_inv_card_gal_mul_sum K L reg,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), inv_one,
    character_ofShrink_leftRegular 1, ite_eq_left rfl,
    Finset.sum_eq_zero (fun σ hσ ↦ by
      rw [character_ofShrink_leftRegular σ⁻¹,
        ite_eq_right (inv_ne_one.mpr (Finset.ne_of_mem_erase hσ)), mul_zero]),
    add_zero, fullArtinCharFun_one, Int.cast_natCast,
    mul_comm (discriminantExponent K L : k),
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

/-- **Irreducible-representation decomposition of the local discriminant exponent**: over an
algebraically closed field `k` of characteristic zero, summing `deg(ρ_i) · f_{\mathrm{Art}}(ρ_i)`
over the irreducible representations of `Gal(L/K)` recovers `discriminantExponent K L`. -/
theorem sum_characterDegree_mul_artinConductor_eq_discriminantExponent
    (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    let _ : Invertible (Nat.card (L ≃ₐ[K] L) : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    ∑ i : Fin (Nat.card (ConjClasses (L ≃ₐ[K] L))),
      characterDegree k i * artinConductor K L (FDRep.of (irreducibleRepresentation k i)) =
      discriminantExponent K L := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let _ : Fintype (lowerRamificationGroup K L 0) := Fintype.ofFinite _
  let _ : Invertible (Nat.card (L ≃ₐ[K] L) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set reg := FDRep.ofShrink (Representation.leftRegular k (L ≃ₐ[K] L))
  have hexp := character_eq_sum_nsmul_irreducibleCharacter reg
  have hmult : ∀ i : Fin (Nat.card (ConjClasses (L ≃ₐ[K] L))),
      Module.finrank k (Representation.IntertwiningMap reg.ρ (irreducibleRepresentation k i)) =
        characterDegree k i := fun i ↦ by
    apply Nat.cast_injective (R := k)
    rw [← ClassFunction.characterPairing_ofCharacter_eq_finrank (irreducibleRepresentation k i)
      reg.ρ, ClassFunction.characterPairing_ofCharacter]
    simp_rw [show ∀ g : L ≃ₐ[K] L, Representation.character reg.ρ g = reg.character g from
        fun _ ↦ rfl, character_irreducibleRepresentation]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), inv_one,
      character_ofShrink_leftRegular 1, ite_eq_left rfl, irreducibleCharacter_one,
      Finset.sum_eq_zero (fun g hg ↦ by
        rw [character_ofShrink_leftRegular g⁻¹,
          ite_eq_right (inv_ne_one.mpr (Finset.ne_of_mem_erase hg)), mul_zero]),
      add_zero, mul_comm (characterDegree k i : k), inv_mul_cancel_left₀ (Invertible.ne_zero _)]
  simp_rw [hmult] at hexp
  apply Nat.cast_injective (R := k)
  rw [← artinConductor_leftRegular K L k, cast_artinConductor_eq_inv_card_mul_sum K L reg,
    Nat.cast_sum]
  simp_rw [Nat.cast_mul, cast_artinConductor_eq_inv_card_mul_sum, show
    ∀ σ : lowerRamificationGroup K L 0,
      (artinCharFun K L σ : k) * reg.character (σ : L ≃ₐ[K] L)⁻¹ =
        ∑ i : Fin (Nat.card (ConjClasses (L ≃ₐ[K] L))),
          (characterDegree k i : k) * ((artinCharFun K L σ : k) *
            (FDRep.of (irreducibleRepresentation k i)).character (σ : L ≃ₐ[K] L)⁻¹) from fun σ ↦ by
      have hval := congrFun hexp (σ : L ≃ₐ[K] L)⁻¹
      rw [Finset.sum_apply] at hval; rw [hval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, nsmul_eq_mul, FDRep.character_of, character_irreducibleRepresentation]
      ring]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring

end IntegralityAndDefs

section InflationAndTowerIntegral
variable (K E L : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K E] [ValuativeExtension K E] [Algebra E L] [ValuativeExtension E L] [Module.Finite E L]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L] [IsScalarTower K E L]

/-- **Tower induction formula for `artinConductor`** in a scalar tower `L/E/K`. -/
theorem artinConductor_indFDRep_tower {k : Type*} [Field k] [CharZero k]
    (U : FDRep k (L ≃ₐ[E] L)) :
    have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
    artinConductor K L
        (indFDRep ((Action.res (FGModuleCat k)
          (restrictScalarsRangeEquiv K E L).toMonoidHom).obj U)) =
      inertiaDegree K E * (differentExponent K E * Module.finrank k U + artinConductor E L U) := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_artinConductor_rat, artinConductorRat_indFDRep_tower K E L U]
  push_cast; rw [natCast_artinConductor_rat]

/-- **Inflation invariance of `artinConductor`** along a Galois intermediate field `E` of `L/K`. -/
@[simp, grind =] theorem artinConductor_actionRes_restrictNormalHom [Module.Finite K E]
    [IsGalois K E] {k : Type*} [Field k] [CharZero k] (W : FDRep k (E ≃ₐ[K] E)) :
    artinConductor K L ((Action.res (FGModuleCat k) (AlgEquiv.restrictNormalHom E)).obj W) =
      artinConductor K E W := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_artinConductor_rat, natCast_artinConductor_rat,
    artinConductorRat_actionRes_restrictNormalHom]

/-- **Inflation invariance of `swanConductor`** along a Galois intermediate field `E` of `L/K`. -/
@[simp, grind =] theorem swanConductor_actionRes_restrictNormalHom [Module.Finite K E]
    [IsGalois K E] {k : Type*} [Field k] [CharZero k] (W : FDRep k (E ≃ₐ[K] E)) :
    swanConductor K L ((Action.res (FGModuleCat k) (AlgEquiv.restrictNormalHom E)).obj W) =
      swanConductor K E W := by
  apply Nat.cast_injective (R := ℚ)
  rw [natCast_swanConductor_rat, natCast_swanConductor_rat,
    swanConductorRat_actionRes_restrictNormalHom]

end InflationAndTowerIntegral

/-! ### Concrete `[Nontrivial]` tame and wild witnesses -/

section ConcreteWitnesses
local instance instFactPrimeTwoWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeWitness : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `ℚ₂(i)/ℚ₂` (`DyadicSqrtNegOne`) is a finite Galois extension of `ℚ₂`. -/
local instance instIsGaloisDyadicSqrtNegOne : IsGalois ℚ_[2] DyadicSqrtNegOne :=
  have : Algebra.IsQuadraticExtension ℚ_[2] DyadicSqrtNegOne :=
    ⟨QuadraticAlgebra.finrank_eq_two (-1 : ℚ_[2]) 0⟩
  Algebra.IsQuadraticExtension.isGalois ℚ_[2] DyadicSqrtNegOne

/-- `ℚ₃(√3)/ℚ₃` (`TriadicSqrtThree`) is a finite Galois extension of `ℚ₃`. -/
local instance instIsGaloisTriadicSqrtThree : IsGalois ℚ_[3] TriadicSqrtThree :=
  Algebra.IsQuadraticExtension.isGalois ℚ_[3] TriadicSqrtThree

/-- On `ℚ₃(√3)/ℚ₃`, the regular representation has Artin conductor `1` and Swan conductor `0`,
witnessing a nontrivial tamely ramified Galois representation (`swanConductor = 0` and
`artinConductor > 0`). -/
theorem triadicSqrtThree_leftRegular_artin_and_swan (k : Type*) [Field k] [CharZero k] :
    Nontrivial (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree) ∧
      artinConductor ℚ_[3] TriadicSqrtThree
        (FDRep.ofShrink (Representation.leftRegular k
          (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree))) = 1 ∧
      swanConductor ℚ_[3] TriadicSqrtThree
        (FDRep.ofShrink (Representation.leftRegular k
          (TriadicSqrtThree ≃ₐ[ℚ_[3]] TriadicSqrtThree))) = 0 := by
  refine ⟨Finite.one_lt_card_iff_nontrivial.mp
      (by rw [IsGalois.card_aut_eq_finrank, TriadicSqrtThree.finrank_eq_two]; omega), ?_, ?_⟩
  · rw [artinConductor_leftRegular, TriadicSqrtThree.discriminantExponent_eq_one]
  · rw [swanConductor_eq_zero_iff]; intro σ hσ
    have hbot : lowerRamificationGroup ℚ_[3] TriadicSqrtThree 1 = ⊥ := by
      simp [TriadicSqrtThree.lowerRamificationGroup_eq]
    rw [hbot, Subgroup.mem_bot] at hσ; subst hσ; exact map_one _

/-- On `ℚ₂(i)/ℚ₂`, the regular representation has Artin conductor `2` and Swan conductor `1`,
witnessing a nontrivial wildly ramified Galois representation (`swanConductor > 0`). -/
theorem dyadicSqrtNegOne_leftRegular_artin_and_swan (k : Type*) [Field k] [CharZero k] :
    Nontrivial (DyadicSqrtNegOne ≃ₐ[ℚ_[2]] DyadicSqrtNegOne) ∧
      artinConductor ℚ_[2] DyadicSqrtNegOne
        (FDRep.ofShrink (Representation.leftRegular k
          (DyadicSqrtNegOne ≃ₐ[ℚ_[2]] DyadicSqrtNegOne))) = 2 ∧
      swanConductor ℚ_[2] DyadicSqrtNegOne
        (FDRep.ofShrink (Representation.leftRegular k
          (DyadicSqrtNegOne ≃ₐ[ℚ_[2]] DyadicSqrtNegOne))) = 1 := by
  classical
  set G := DyadicSqrtNegOne ≃ₐ[ℚ_[2]] DyadicSqrtNegOne
  set reg := FDRep.ofShrink (Representation.leftRegular k G)
  have hcardG : Nat.card G = 2 :=
    (IsGalois.card_aut_eq_finrank ℚ_[2] DyadicSqrtNegOne).trans
      (QuadraticAlgebra.finrank_eq_two (-1 : ℚ_[2]) 0)
  have hartin : artinConductor ℚ_[2] DyadicSqrtNegOne reg = 2 := by
    rw [artinConductor_leftRegular, DyadicSqrtNegOne.discriminantExponent_eq_two]
  refine ⟨Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardG]; omega), hartin, ?_⟩
  have hreg_dim : Module.finrank k reg = 2 := by
    rw [FDRep.finrank_ofShrink, Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis G k), hcardG]
  have hinv_dim : Module.finrank k (Representation.invariants
      (Subgroup.resFDRep (lowerRamificationGroup ℚ_[2] DyadicSqrtNegOne 0) reg).ρ) = 1 := by
    set G0 := lowerRamificationGroup ℚ_[2] DyadicSqrtNegOne 0
    let _ : Fintype G0 := Fintype.ofFinite G0
    let _ : Invertible (Nat.card G0 : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    apply Nat.cast_injective (R := k)
    rw [← FDRep.average_char_eq_finrank_invariants (Subgroup.resFDRep G0 reg),
      natCard_lowerRamificationGroup_zero, DyadicSqrtNegOne.ramificationIndex_eq_two,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G0)),
      show (Subgroup.resFDRep G0 reg).character 1 = 2 by
        change reg.character 1 = 2; rw [FDRep.char_one, hreg_dim]; norm_num,
      Finset.sum_eq_zero (fun g hg ↦ by
        have hne : (g : G) ≠ 1 := Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hg)
        change reg.character (g : G) = 0
        rw [character_ofShrink_leftRegular (g : G), ite_eq_right hne]),
      add_zero]
    norm_num
  have hrel := artinConductor_eq_swanConductor_add ℚ_[2] DyadicSqrtNegOne reg
  rw [hartin, hreg_dim, hinv_dim] at hrel; omega

end ConcreteWitnesses

end LocalFieldsRamification

end
