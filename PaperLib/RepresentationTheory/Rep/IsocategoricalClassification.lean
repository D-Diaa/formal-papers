module

public import PaperLib.RepresentationTheory.Rep.GroupExtensionCohomology
public import PaperLib.RepresentationTheory.Rep.IsocategoricalTwist

import PaperLib.RepresentationTheory.Rep.IsocategoricalPivotal
import PaperLib.RepresentationTheory.Rep.SymmetricBraiding
import PaperLib.RepresentationTheory.Rep.SymmetricReconstruction
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Classification of Isocategorical Finite Groups and Categorical Rigidity

This module combines positive-trace symmetric braiding classification, Deligne–Tannaka symmetric
reconstruction, automatic pivotality, Etingof–Gelaki twists, and group-extension cohomology to
establish the classification of complex isocategorical finite groups and the universal order-64
categorical rigidity threshold under standard Lean axioms.

## Main declarations

* `FDRep.exists_isocategoricalTwist_mulEquiv_of_areIsocategorical`: **Etingof–Gelaki
  classification**: if two finite groups `G` and `H` are isocategorical over `ℂ`, then there exist
  a normal abelian 2-subgroup `A ◁ G` of square order `Nat.card A = 2 ^ (2 * m)` and an
  Etingof–Gelaki twist `twist : IsocategoricalTwist ℂ G A` with nondegenerate alternating
  `G`-invariant commutator bicharacter such that `H ≃* TwistedGroup twist`; moreover, if
  `IsEmpty (G ≃* H)`, then `1 ≤ m` and `twist.b` is not a 2-coboundary.
* `FDRep.areIsocategorical_iff_exists_twistedGroup`: biconditional characterization of
  `AreIsocategorical ℂ G H` via Etingof–Gelaki twisted groups `TwistedGroup twist`.
* `FDRep.IsCategoricallyRigid`: a finite group `G` is categorically rigid over `k` if every finite
  group `H` isocategorical to `G` over `k` is isomorphic to `G`, with `isCategoricallyRigid_def`,
  `isCategoricallyRigid_iff`, universe independence `nonempty_mulEquiv_of_isCategoricallyRigid`,
  and isomorphism invariance `isCategoricallyRigid_congr`.
* `FDRep.exists_normal_abelian_twoGroup_skewSymmIso_of_not_isCategoricallyRigid`: if `G` is not
  categorically rigid over `ℂ`, then `G` contains a nontrivial normal abelian 2-subgroup `A` of
  square order `2 ^ (2 * m)` (`1 ≤ m`) admitting a nondegenerate alternating `G`-invariant
  bicharacter `b_R` on `A →* ℂˣ` and an explicit skew-symmetric `G`-equivariant isomorphism
  `R : (A →* ℂˣ) ≃* A` satisfying `ψ (R φ) = b_R φ ψ`.
* `FDRep.sixty_four_dvd_card_of_not_isCategoricallyRigid`: every non-rigid finite group over `ℂ`
  has order divisible by `64`.
* `FDRep.isCategoricallyRigid_of_card_lt_sixtyFour`, `FDRep.isCategoricallyRigid_of_odd_card`,
  `FDRep.isCategoricallyRigid_of_card_eq_two_mul_odd`,
  `FDRep.isCategoricallyRigid_of_isSimpleGroup`, `FDRep.isCategoricallyRigid_of_comm`: categorical
  rigidity for all finite groups of order `< 64`, odd order, twice an odd number, all finite simple
  groups, and all finite abelian groups.
* `FDRep.isCategoricallyRigid_multiplicativeZModTwo`,
  `FDRep.isCategoricallyRigid_permFinThree`: nontrivial non-vacuity witnesses.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped TensorProduct BigOperators

universe u v v₁ v₂

namespace FDRep

/-! ### Braided transport and positive-trace condition -/

section BraidedTransport

/-- A fully faithful strong monoidal functor into a symmetric category is braided with respect to
the pulled-back symmetric structure `SymmetricCategory.ofFullyFaithful F`. -/
@[instance_reducible]
private noncomputable def braided_ofFullyFaithful {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D)
    [F.Monoidal] [F.Full] [F.Faithful] :
    @Functor.Braided C _ _ (SymmetricCategory.ofFullyFaithful F).toBraidedCategory D _ _ _ F :=
  let _ : BraidedCategory C := (SymmetricCategory.ofFullyFaithful F).toBraidedCategory
  { toMonoidal := inferInstance
    braided := fun X Y ↦ by
      change μ F X Y ≫ F.map (F.preimageIso
          ((μIso F X Y).symm ≪≫ β_ (F.obj X) (F.obj Y) ≪≫ μIso F Y X)).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X
      simp }

/-- Composition of braided functors with explicit braided-category instances (avoiding instance
clashes when a category carries multiple symmetric braidings). -/
@[instance_reducible]
private noncomputable def braided_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (BC : BraidedCategory C) (BD : BraidedCategory D) (BE : BraidedCategory E)
    (F : C ⥤ D) (G : D ⥤ E)
    (hF : @Functor.Braided C _ _ BC D _ _ BD F)
    (hG : @Functor.Braided D _ _ BD E _ _ BE G) :
    @Functor.Braided C _ _ BC E _ _ BE (F ⋙ G) :=
  let _ := BC; let _ := BD; let _ := BE; let _ := hF; let _ := hG
  inferInstance

/-- Construct a `Functor.Braided` instance with explicit source and target `BraidedCategory`
instances. -/
@[instance_reducible]
private noncomputable def braided_mk {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (BC : BraidedCategory C) (BD : BraidedCategory D)
    (F : C ⥤ D) [F.Monoidal]
    (h : ∀ X Y : C, μ F X Y ≫ F.map (BC.braiding X Y).hom =
      (BD.braiding (F.obj X) (F.obj Y)).hom ≫ μ F Y X) :
    @Functor.Braided C _ _ BC D _ _ BD F :=
  let _ := BC; let _ := BD
  { toMonoidal := inferInstance, braided := h }

/-- A `ℂ`-linear fully faithful strong monoidal functor `F : C ⥤ D` into a symmetric rigid
category pulls back `leftDim (F.obj X) = c • 𝟙 _` to the braided trace identity
`η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ ε_ X Xᘁ = c • 𝟙 _` for `S = ofFullyFaithful F`. -/
private theorem braidedTrace_eq_of_fullyFaithful
    {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    [Preadditive C] [Linear ℂ C]
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D] [RigidCategory D]
    [Preadditive D] [Linear ℂ D]
    (F : C ⥤ D) [F.Linear ℂ] [F.Monoidal] [F.Full] [F.Faithful]
    (X : C) (c : ℂ) (hdim : TauCeti.leftDim (F.obj X) = c • 𝟙 (𝟙_ D)) :
    let S : SymmetricCategory C := SymmetricCategory.ofFullyFaithful F
    η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ ε_ X Xᘁ = c • 𝟙 (𝟙_ C) := by
  intro S
  let _ : SymmetricCategory C := S
  let _ : F.Braided := braided_ofFullyFaithful F
  have _ : F.IsPivotal := Functor.isPivotal_of_braided F
  have htrace :
      η_ X Xᘁ ≫ (S.braiding X Xᘁ).hom ≫ ε_ X Xᘁ = TauCeti.leftDim X := by
    have hlt := TauCeti.leftTrace_eq_braiding (𝟙 X)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, TauCeti.leftTrace_id] at hlt
    exact hlt.symm
  rw [htrace]
  apply F.map_injective
  have hmap : F.map (TauCeti.leftDim X) = η F ≫ TauCeti.leftDim (F.obj X) ≫ ε F := by
    rw [Functor.leftDim_map F X]
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.η_ε, Category.comp_id]
  rw [hmap, hdim, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε,
    F.map_smul, F.map_id]

/-- Transporting the standard symmetric braiding on `FDRep ℂ H` along a `ℂ`-linear strong monoidal
equivalence `E : FDRep ℂ G ≌ FDRep ℂ H` yields a symmetric braiding whose braided trace on
`FDRep.leftRegular ℂ G` equals `(Nat.card G : ℂ) • 𝟙 _`. -/
private theorem braidedTrace_leftRegular_of_monoidalEquivalence
    {G : Type v₁} {H : Type v₂} [Group G] [Finite G] [Group H] [Finite H]
    (E : FDRep ℂ G ≌ FDRep ℂ H) [E.functor.Linear ℂ] [E.functor.Monoidal] :
    let S : SymmetricCategory (FDRep ℂ G) := SymmetricCategory.ofFullyFaithful E.functor
    η_ (leftRegular ℂ G) (leftRegular ℂ G)ᘁ ≫
        (S.braiding (leftRegular ℂ G) (leftRegular ℂ G)ᘁ).hom ≫
        ε_ (leftRegular ℂ G) (leftRegular ℂ G)ᘁ =
      (Nat.card G : ℂ) • 𝟙 (𝟙_ (FDRep ℂ G)) :=
  braidedTrace_eq_of_fullyFaithful E.functor (leftRegular ℂ G) (Nat.card G : ℂ) (by
    rw [leftDim_eq_finrank_smul, finrank_map_of_monoidalEquivalence E (leftRegular ℂ G),
      finrank_leftRegular])

end BraidedTransport

/-! ### Quotient conjugation action and inverse Etingof–Gelaki twists -/

section InverseTwist

@[instance_reducible]
private def commGroupOfIsMulCommutative {A : Type*} [Group A] [IsMulCommutative A] :
    CommGroup A :=
  { (inferInstance : Group A) with mul_comm := mul_comm' }

/-- The conjugation action `quotConjAction A` packaged as a homomorphism `G ⧸ A →* MulAut A`. -/
private def quotConjActionHom {G : Type v} [Group G] (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] : (G ⧸ A) →* MulAut A where
  toFun q :=
    { toFun := quotConjAction A q
      invFun := quotConjAction A q⁻¹
      left_inv := quotConjAction_inv_apply A q
      right_inv := quotConjAction_apply_inv A q
      map_mul' := map_mul (quotConjAction A q) }
  map_one' := MulEquiv.ext (quotConjAction_one A)
  map_mul' p q := MulEquiv.ext (quotConjAction_mul A p q)

private theorem dualAct_quotConjActionHom_eq {G : Type v} [Group G] (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (q : G ⧸ A) (φ : A →* ℂˣ) :
    let _ : CommGroup A := commGroupOfIsMulCommutative
    GroupCohomology.dualAct (k := ℂ) (quotConjActionHom A) q φ = quotCharAction A q φ := by
  let _ : CommGroup A := commGroupOfIsMulCommutative
  exact MonoidHom.ext fun a ↦ by
    rw [GroupCohomology.dualAct_apply, quotCharAction_apply]; rfl

/-- Given a normal abelian subgroup `A ◁ G` and an alternating `G`-invariant bicharacter `R_dual`
on `A →* ℂˣ`, lift `R' φ ψ := R_dual ψ φ` to an `IsocategoricalTwist ℂ G A` whose inverted
cocycle `b_EG p q := (twist.b p q)⁻¹` is an `IsEtingofGelakiObstructionFor` witness for `R'`. -/
private theorem exists_twist_of_invariant_alternating
    {G : Type v} [Group G] [Finite G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    (R_dual : (A →* ℂˣ) → (A →* ℂˣ) → ℂˣ)
    (hR_mul2 : ∀ φ ψ₁ ψ₂, R_dual φ (ψ₁ * ψ₂) = R_dual φ ψ₁ * R_dual φ ψ₂)
    (hR_mul1 : ∀ φ₁ φ₂ ψ, R_dual (φ₁ * φ₂) ψ = R_dual φ₁ ψ * R_dual φ₂ ψ)
    (hR_alt : ∀ φ, R_dual φ φ = 1)
    (hR_conj : ∀ (g : G) (φ ψ : A →* ℂˣ),
      R_dual (φ.comp (MulAut.conjNormal g).toMonoidHom)
        (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R_dual φ ψ) :
    let _ : CommGroup A := commGroupOfIsMulCommutative
    ∃ twist : IsocategoricalTwist ℂ G A,
      (∀ φ ψ, twist.α φ ψ * (twist.α ψ φ)⁻¹ = R_dual ψ φ) ∧
      GroupCohomology.IsEtingofGelakiObstructionFor (quotConjActionHom A)
        (fun φ ψ ↦ R_dual ψ φ) (fun p q ↦ (twist.b p q)⁻¹) := by
  let _ : CommGroup A := commGroupOfIsMulCommutative
  let R' : (A →* ℂˣ) → (A →* ℂˣ) → ℂˣ := fun φ ψ ↦ R_dual ψ φ
  have hR'_alt : CommGroup.IsAlternatingBicharacter R' :=
    CommGroup.isAlternatingBicharacter_iff.mpr
      ⟨fun φ₁ φ₂ ψ ↦ hR_mul2 ψ φ₁ φ₂, fun φ ψ₁ ψ₂ ↦ hR_mul1 ψ₁ ψ₂ φ, hR_alt⟩
  have hR'_inv : GroupCohomology.IsInvariantBicharacter
      (GroupCohomology.dualAct (k := ℂ) (quotConjActionHom A)) R' := by
    rw [GroupCohomology.isInvariantBicharacter_iff]
    intro q φ ψ
    induction q using QuotientGroup.induction_on with | H g =>
    have hact : ∀ χ : A →* ℂˣ,
        GroupCohomology.dualAct (k := ℂ) (quotConjActionHom A) (g : G ⧸ A) χ =
          χ.comp (MulAut.conjNormal g⁻¹).toMonoidHom := fun χ ↦
      MonoidHom.ext fun a ↦ congrArg χ (Subtype.ext (by
        change (quotConjAction A ((g : G ⧸ A)⁻¹) a : G) = g⁻¹ * a.1 * (g⁻¹)⁻¹
        rw [← QuotientGroup.mk_inv, quotConjAction_mk, inv_inv]))
    rw [hact φ, hact ψ]
    exact hR_conj g⁻¹ ψ φ
  obtain ⟨α, hα_coc, _, _, hα_lift⟩ :=
    CommGroup.exists_twoCocycle_of_isAlternatingBicharacter hR'_alt
  obtain ⟨z, hz1, hz_one, hz_eq, bEG, ⟨hbEG_coc, hbEG_obs, hbEG_char⟩, _⟩ :=
    GroupCohomology.exists_coboundaryWitness_of_invariant_alternating hR'_inv hα_coc hα_lift
  let twist : IsocategoricalTwist ℂ G A :=
    { α := α, z := z, b := fun p q ↦ (bEG p q)⁻¹
      α_cocycle := fun φ ψ θ ↦ by
        simpa [MonoidHom.one_apply, MulAut.one_apply] using (hα_coc.cocycle φ ψ θ).symm
      α_one_left := hα_coc.map_one_left, α_one_right := hα_coc.map_one_right
      z_one_left := fun φ ↦ congrFun hz1 φ, z_one_right := hz_one
      z_coboundary := fun q φ ψ ↦ by
        simpa only [dualAct_quotConjActionHom_eq] using hz_eq q φ ψ
      char_b := fun p q φ ↦ by
        rw [map_inv, hbEG_char p q φ, dualAct_quotConjActionHom_eq, mul_inv_rev, inv_inv, mul_comm]
      b_one_left := fun q ↦ by simp [hbEG_coc.map_one_left]
      b_one_right := fun p ↦ by simp [hbEG_coc.map_one_right]
      b_cocycle := fun p q r ↦ by
        have hinv := congrArg Inv.inv (hbEG_coc.cocycle p q r)
        simp only [mul_inv_rev] at hinv
        have hmap : ((quotConjActionHom A p) (bEG q r))⁻¹ = quotConjAction A p (bEG q r)⁻¹ :=
          (map_inv (quotConjAction A p) (bEG q r)).symm
        rw [hmap] at hinv; exact hinv.symm }
  exact ⟨twist, hα_lift, by simpa only [twist, inv_inv] using hbEG_obs⟩

/-- Given `twist : IsocategoricalTwist ℂ G A`, construct the inverse twist on
`K := TwistedGroup twist` along `A_K = (ofSubgroup twist).range`, together with `eA : A ≃* A_K`
and `eG : TwistedGroup twist_K ≃* G`. -/
private theorem exists_inverseTwist {G : Type v} [Group G] {A : Subgroup G}
    [A.Normal] [IsMulCommutative A] (twist : IsocategoricalTwist ℂ G A) :
    let K := TwistedGroup twist
    let AK : Subgroup K := (TwistedGroup.ofSubgroup twist).range
    ∃ (_ : AK.Normal) (_ : IsMulCommutative AK)
      (eA : A ≃* AK) (twistK : IsocategoricalTwist ℂ K AK) (eG : TwistedGroup twistK ≃* G),
      (∀ a : A, (eA a : K) = TwistedGroup.ofSubgroup twist a) ∧
      (∀ x : TwistedGroup twistK, eG x = x.val.val) ∧
      (∀ φ ψ : AK →* ℂˣ,
        twistK.α φ ψ = (twist.α (φ.comp eA.toMonoidHom) (ψ.comp eA.toMonoidHom))⁻¹) := by
  intro K AK
  have hmem_AK : ∀ x : K, x ∈ AK ↔ x.val ∈ A := fun x ↦
    ⟨fun ⟨a, ha⟩ ↦ by rw [← ha, TwistedGroup.ofSubgroup_val]; exact a.2,
     fun hx ↦ ⟨⟨x.val, hx⟩, TwistedGroup.ext (TwistedGroup.ofSubgroup_val twist ⟨x.val, hx⟩)⟩⟩
  have hmk_sub : ∀ (a : A) (g : G), ((a.1 * g : G) : G ⧸ A) = (g : G ⧸ A) := fun a g ↦ by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr a.2, one_mul]
  have hmk_mul_K : ∀ x y : K, ((x * y).val : G ⧸ A) = (x.val : G ⧸ A) * (y.val : G ⧸ A) :=
    fun x y ↦ by rw [TwistedGroup.mul_val, mul_assoc, hmk_sub, QuotientGroup.mk_mul]
  have hconj_K : ∀ (g : G) (a : A),
      (((⟨g⟩ : K) * TwistedGroup.ofSubgroup twist a * (⟨g⟩ : K)⁻¹).val : G) = g * a.1 * g⁻¹ := by
    intro g a
    have ha1 : (a.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
    have hmul_a : ((⟨g⟩ : K) * TwistedGroup.ofSubgroup twist a).val = g * a.1 := by
      simp [TwistedGroup.mul_val, ha1, twist.b_one_right]
    have hq_ga : ((g * a.1 : G) : G ⧸ A) = (g : G ⧸ A) := by
      rw [QuotientGroup.mk_mul, ha1, mul_one]
    have hq_inv : (((⟨g⟩ : K)⁻¹).val : G ⧸ A) = (g : G ⧸ A)⁻¹ := by
      rw [TwistedGroup.inv_val]; dsimp only
      rw [← Subgroup.coe_inv, hmk_sub (twist.b (g⁻¹ : G ⧸ A) (g : G ⧸ A))⁻¹ g⁻¹,
        QuotientGroup.mk_inv]
    have hcoc := twist.b_cocycle (g : G ⧸ A) (g : G ⧸ A)⁻¹ (g : G ⧸ A)
    rw [mul_inv_cancel, inv_mul_cancel, twist.b_one_left, twist.b_one_right, one_mul, one_mul]
      at hcoc
    have hcoc_val : (twist.b (g : G ⧸ A) (g : G ⧸ A)⁻¹ : G) =
        g * (twist.b (g : G ⧸ A)⁻¹ (g : G ⧸ A) : G) * g⁻¹ :=
      (congrArg Subtype.val hcoc).trans (quotConjAction_mk A g _)
    rw [TwistedGroup.mul_val, hmul_a, hq_ga, hq_inv, TwistedGroup.inv_val]; dsimp only
    rw [hcoc_val]
    set b₀ : A := twist.b (g : G ⧸ A)⁻¹ (g : G ⧸ A)
    have hcomm_A := congrArg Subtype.val
      (mul_comm' (quotConjAction A (g : G ⧸ A) a) (quotConjAction A (g : G ⧸ A) b₀⁻¹))
    simp only [Subgroup.coe_mul, quotConjAction_mk, Subgroup.coe_inv] at hcomm_A
    calc g * b₀.1 * g⁻¹ * (g * a.1) * (b₀.1⁻¹ * g⁻¹)
        = (g * b₀.1 * g⁻¹) * ((g * a.1 * g⁻¹) * (g * b₀.1⁻¹ * g⁻¹)) := by group
      _ = (g * b₀.1 * g⁻¹) * ((g * b₀.1⁻¹ * g⁻¹) * (g * a.1 * g⁻¹)) := by rw [hcomm_A]
      _ = g * a.1 * g⁻¹ := by group
  have hAK_norm : AK.Normal := ⟨fun x hx k ↦ by
    rw [hmem_AK] at hx ⊢
    have hx' : x = TwistedGroup.ofSubgroup twist ⟨x.val, hx⟩ :=
      TwistedGroup.ext (TwistedGroup.ofSubgroup_val twist ⟨x.val, hx⟩).symm
    rw [hx', hconj_K k.val ⟨x.val, hx⟩]
    exact ‹A.Normal›.conj_mem x.val hx k.val⟩
  let eA : A ≃* AK :=
    { toFun := fun a ↦ ⟨TwistedGroup.ofSubgroup twist a, ⟨a, rfl⟩⟩
      invFun := fun x ↦ ⟨x.1.val, (hmem_AK x.1).mp x.2⟩
      left_inv := fun a ↦ Subtype.ext (TwistedGroup.ofSubgroup_val twist a)
      right_inv := fun x ↦ Subtype.ext (TwistedGroup.ext (TwistedGroup.ofSubgroup_val twist _))
      map_mul' := fun a b ↦ Subtype.ext (map_mul (TwistedGroup.ofSubgroup twist) a b) }
  have hAK_comm : IsMulCommutative AK :=
    ⟨⟨fun x y ↦ eA.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  let qHom : K →* G ⧸ A :=
    { toFun := fun x ↦ (x.val : G ⧸ A)
      map_one' := by simp [TwistedGroup.one_val]
      map_mul' := hmk_mul_K }
  have hqHom_ker : qHom.ker = AK := by
    ext x; rw [MonoidHom.mem_ker, hmem_AK]; exact QuotientGroup.eq_one_iff x.val
  let eQ : (K ⧸ AK) ≃* (G ⧸ A) :=
    (QuotientGroup.quotientMulEquivOfEq hqHom_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective qHom fun q ↦ by
        induction q using QuotientGroup.induction_on with | H g => exact ⟨⟨g⟩, rfl⟩)
  have heQ_mk : ∀ g : G, eQ ((⟨g⟩ : K) : K ⧸ AK) = (g : G ⧸ A) := fun _ ↦ rfl
  have heA_conj : ∀ (p : K ⧸ AK) (a : A),
      eA.symm (quotConjAction AK p (eA a)) = quotConjAction A (eQ p) a := by
    intro p a
    induction p using QuotientGroup.induction_on with | H k =>
    ext
    change (quotConjAction AK (k : K ⧸ AK) (eA a) : K).val =
      (quotConjAction A (eQ (k : K ⧸ AK)) a : G)
    rw [quotConjAction_mk, heQ_mk k.val, quotConjAction_mk]
    exact hconj_K k.val a
  let pull (φ : AK →* ℂˣ) : A →* ℂˣ := φ.comp eA.toMonoidHom
  have hpull_char : ∀ (p : K ⧸ AK) (φ : AK →* ℂˣ),
      pull (quotCharAction AK p φ) = quotCharAction A (eQ p) (pull φ) := fun p φ ↦
    MonoidHom.ext fun a ↦ by
      simp only [pull, MonoidHom.comp_apply, quotCharAction_apply, MulEquiv.coe_toMonoidHom]
      rw [← map_inv eQ, ← heA_conj p⁻¹ a, eA.apply_symm_apply]
  have hpull_one : pull (1 : AK →* ℂˣ) = 1 := MonoidHom.ext fun _ ↦ rfl
  have hpull_mul : ∀ φ ψ : AK →* ℂˣ, pull (φ * ψ) = pull φ * pull ψ :=
    fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl
  let twistK : IsocategoricalTwist ℂ K AK :=
    { α := fun φ ψ ↦ (twist.α (pull φ) (pull ψ))⁻¹
      z := fun q φ ↦ (twist.z (eQ q) (pull φ))⁻¹
      b := fun p q ↦ eA (twist.b (eQ p) (eQ q))⁻¹
      α_cocycle := fun φ ψ θ ↦ by
        have h := congrArg Inv.inv (twist.α_cocycle (pull φ) (pull ψ) (pull θ))
        simp only [mul_inv_rev] at h
        rw [hpull_mul, hpull_mul, mul_comm, mul_comm (twist.α (pull ψ) (pull θ))⁻¹]; exact h
      α_one_left := fun φ ↦ by rw [hpull_one, twist.α_one_left, inv_one]
      α_one_right := fun φ ↦ by rw [hpull_one, twist.α_one_right, inv_one]
      z_one_left := fun φ ↦ by rw [map_one, twist.z_one_left, inv_one]
      z_one_right := fun q ↦ by rw [hpull_one, twist.z_one_right, inv_one]
      z_coboundary := fun q φ ψ ↦ by
        have h := congrArg Inv.inv (twist.z_coboundary (eQ q) (pull φ) (pull ψ))
        rw [hpull_mul, hpull_char q⁻¹, hpull_char q⁻¹, map_inv eQ]
        simp only [mul_inv_rev, inv_inv] at h ⊢
        rw [mul_comm (twist.z (eQ q) (pull φ))⁻¹, mul_comm _ (twist.z (eQ q) (pull φ * pull ψ)),
          h, mul_comm]
      char_b := fun p q φ ↦ by
        have h := congrArg Inv.inv (twist.char_b (eQ p) (eQ q) (pull φ))
        rw [map_mul, map_inv eA, map_inv φ, hpull_char p⁻¹, map_inv eQ]
        change (pull φ (twist.b (eQ p) (eQ q)))⁻¹ = _
        rw [h]; simp only [mul_inv_rev, inv_inv]
        rw [mul_comm, mul_comm (twist.z (eQ p) (pull φ))]
      b_one_left := fun q ↦ by simp [twist.b_one_left]
      b_one_right := fun p ↦ by simp [twist.b_one_right]
      b_cocycle := fun p q r ↦ by
        apply eA.symm.injective
        simp only [map_mul, eA.symm_apply_apply, heA_conj]
        have hc := congrArg Inv.inv (twist.b_cocycle (eQ p) (eQ q) (eQ r))
        have hinvA : ∀ x y : A, (x * y)⁻¹ = x⁻¹ * y⁻¹ := fun x y ↦ by rw [mul_inv_rev, mul_comm']
        rw [hinvA, hinvA] at hc
        rw [map_inv]; exact hc }
  let eG : TwistedGroup twistK ≃* G :=
    { toFun := fun x ↦ x.val.val, invFun := fun g ↦ ⟨⟨g⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ by
        change ((twistK.b (x.val : K ⧸ AK) (y.val : K ⧸ AK) : K) * x.val * y.val).val =
          x.val.val * y.val.val
        have hbK : (twistK.b (x.val : K ⧸ AK) (y.val : K ⧸ AK) : K) =
            TwistedGroup.ofSubgroup twist (twist.b (x.val.val : G ⧸ A) (y.val.val : G ⧸ A))⁻¹ :=
          rfl
        rw [hbK]
        set u : A := (twist.b (x.val.val : G ⧸ A) (y.val.val : G ⧸ A))⁻¹
        have hu1 : (u.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr u.2
        have h1 : (TwistedGroup.ofSubgroup twist u * x.val : K).val = u.1 * x.val.val := by
          rw [TwistedGroup.mul_val, TwistedGroup.ofSubgroup_val, hu1, twist.b_one_left]
          simp
        rw [TwistedGroup.mul_val, h1, hmk_sub]
        simp only [u, Subgroup.coe_inv]; group }
  exact ⟨hAK_norm, hAK_comm, eA, twistK, eG, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Weight decomposition of any vector in `V : FDRep ℂ K` under a finite abelian subgroup `AK`. -/
private theorem sum_weightProj_subgroup {K : Type v} [Group K]
    (AK : Subgroup K) [Fintype AK] [IsMulCommutative AK] (V : FDRep ℂ K) (v : V) :
    let _ : Fintype (AK →* ℂˣ) := Fintype.ofFinite (AK →* ℂˣ)
    ∑ φ : AK →* ℂˣ, Representation.charWeightProjector (V.ρ.comp AK.subtype) φ v = v := by
  let _ : Fintype (AK →* ℂˣ) := Fintype.ofFinite (AK →* ℂˣ)
  let _ : CommGroup AK := commGroupOfIsMulCommutative
  have _ : NeZero ((Monoid.exponent AK : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent AK) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent AK)
  have hsum := Representation.sum_charWeightProjector_of_hasEnoughRootsOfUnity
    (V.ρ.comp AK.subtype)
  simpa only [LinearMap.sum_apply, one_apply_eq_self, LinearMap.id_apply] using
    congrArg (fun l : Module.End ℂ V ↦ l v) hsum

private theorem weightProj_subgroup_apply_weight {K : Type v} [Group K]
    (AK : Subgroup K) [Fintype AK] (V : FDRep ℂ K) (φ : AK →* ℂˣ) (v : V) (a : AK) :
    V.ρ a.1 (Representation.charWeightProjector (V.ρ.comp AK.subtype) φ v) =
      (φ a : ℂ) • Representation.charWeightProjector (V.ρ.comp AK.subtype) φ v := by
  let ρA : Representation ℂ AK V := V.ρ.comp AK.subtype
  rw [Representation.charWeightProjector_def ρA φ]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm]; congr 1; rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b ↦ ?_
  change (((φ b)⁻¹ : ℂˣ) : ℂ) • V.ρ a.1 (ρA b v) =
    (φ a : ℂ) • ((((φ (a * b))⁻¹ : ℂˣ) : ℂ) • ρA (a * b) v)
  have hact : V.ρ a.1 (ρA b v) = ρA (a * b) v := by
    change V.ρ a.1 (V.ρ b.1 v) = V.ρ (a.1 * b.1) v
    rw [← mul_apply_eq_comp, ← map_mul]
  rw [hact, smul_smul, ← Units.val_mul, map_mul φ, mul_inv, mul_inv_cancel_left]

/-- Given `AreIsocategorical ℂ G H`, construct a normal abelian subgroup `A ◁ G`, an
`IsocategoricalTwist ℂ G A` with nondegenerate alternating `G`-invariant commutator bicharacter
`R`, an Etingof–Gelaki obstruction witness for `(twist.b)⁻¹`, and `H ≃* TwistedGroup twist`. -/
private theorem exists_unreduced_twist_of_areIsocategorical
    {G : Type v₁} {H : Type v₂} [Group G] [Finite G] [Group H] [Finite H]
    (hGH : AreIsocategorical ℂ G H) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A)
      (twist : IsocategoricalTwist ℂ G A),
      CommGroup.IsAlternatingBicharacter
        (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹) ∧
      CommGroup.IsNondegenerateBicharacter
        (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹) ∧
      (∀ (g : G) (φ ψ : A →* ℂˣ),
        let R := fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹
        R (φ.comp (MulAut.conjNormal g).toMonoidHom)
          (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R φ ψ) ∧
      (let _ : CommGroup A := commGroupOfIsMulCommutative;
        GroupCohomology.IsEtingofGelakiObstructionFor (quotConjActionHom A)
          (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹)
          (fun p q ↦ (twist.b p q)⁻¹)) ∧
      Nonempty (H ≃* TwistedGroup twist) := by
  rcases (areIsocategorical_iff ℂ G H).mp hGH with ⟨E, _, ⟨_⟩⟩
  let S_G : SymmetricCategory (FDRep ℂ G) := SymmetricCategory.ofFullyFaithful E.functor
  have htrace := braidedTrace_leftRegular_of_monoidalEquivalence E
  obtain ⟨A, hA_norm, hA_comm, R_dual, hR_mul2, hR_mul1, hR_alt, hR_nd, hR_conj, hR_act⟩ :=
    exists_normal_abelian_bicharacter_of_symmetricBraiding S_G htrace
  obtain ⟨twist, hα_lift, hEG_obs⟩ :=
    exists_twist_of_invariant_alternating A R_dual hR_mul2 hR_mul1 hR_alt hR_conj
  let K := TwistedGroup twist
  let AK : Subgroup K := (TwistedGroup.ofSubgroup twist).range
  obtain ⟨hAK_norm, hAK_comm, eA, twistK, eG, heA_val, heG_val, hαK⟩ :=
    exists_inverseTwist twist
  let _ : Fintype AK := Fintype.ofFinite AK
  have _ : NeZero (Nat.card AK : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let Rres := (FDRep.resEquiv ℂ eG.symm).functor
  let S_TK : SymmetricCategory (FDRep ℂ (TwistedGroup twistK)) :=
    @SymmetricCategory.ofFullyFaithful _ _ _ _ _ _ Rres _ _ _ S_G
  let hBraided_E := braided_ofFullyFaithful E.functor
  let hBraided_res := @braided_ofFullyFaithful _ _ _ _ _ _ S_G Rres _ _ _
  let F_K := twistFunctor twistK
  let hBraided_FK : @Functor.Braided _ _ _ _ _ _ _ S_TK.toBraidedCategory F_K :=
    braided_mk inferInstance S_TK.toBraidedCategory F_K fun V W ↦ by
      change (Functor.Monoidal.μIso F_K V W).hom ≫ F_K.map (β_ V W).hom =
        (S_TK.braiding (F_K.obj V) (F_K.obj W)).hom ≫ (Functor.Monoidal.μIso F_K W V).hom
      rw [← Iso.comp_inv_eq (Functor.Monoidal.μIso F_K W V), Category.assoc]
      apply Action.hom_ext; apply FGModuleCat.hom_ext; apply TensorProduct.ext'
      intro v w
      have hS_TK_hom :
          ((S_TK.braiding (F_K.obj V) (F_K.obj W)).hom).hom =
            ((S_G.braiding (Rres.obj (F_K.obj V)) (Rres.obj (F_K.obj W))).hom).hom := by
        have hb := congrArg Action.Hom.hom
          (@Functor.LaxBraided.braided _ _ _ S_TK.toBraidedCategory _ _ _ S_G.toBraidedCategory
            Rres (@Functor.Braided.toLaxBraided _ _ _ S_TK.toBraidedCategory _ _ _
              S_G.toBraidedCategory Rres hBraided_res) (F_K.obj V) (F_K.obj W))
        have hμ : ∀ X Y, (Functor.LaxMonoidal.μ Rres X Y).hom = 𝟙 _ := fun _ _ ↦ rfl
        have hmap : ∀ {X Y : FDRep ℂ (TwistedGroup twistK)} (f : X ⟶ Y),
            (Rres.map f).hom = f.hom := fun _ ↦ rfl
        rw [Action.comp_hom, Action.comp_hom, hμ, hμ, hmap] at hb
        change 𝟙 _ ≫ ((S_TK.braiding (F_K.obj V) (F_K.obj W)).hom).hom =
          ((S_G.braiding (Rres.obj (F_K.obj V)) (Rres.obj (F_K.obj W))).hom).hom ≫ 𝟙 _ at hb
        rw [Category.id_comp, Category.comp_id] at hb
        exact hb
      rw [hS_TK_hom]
      let _ : Fintype (AK →* ℂˣ) := Fintype.ofFinite (AK →* ℂˣ)
      let v' : V := v; let w' : W := w
      let vF : (AK →* ℂˣ) → (F_K.obj V).V.obj :=
        fun φ ↦ Representation.charWeightProjector (V.ρ.comp AK.subtype) φ v'
      let wF : (AK →* ℂˣ) → (F_K.obj W).V.obj :=
        fun ψ ↦ Representation.charWeightProjector (W.ρ.comp AK.subtype) ψ w'
      have hv_sum : ∑ φ : AK →* ℂˣ, vF φ = v := sum_weightProj_subgroup AK V v'
      have hw_sum : ∑ ψ : AK →* ℂˣ, wF ψ = w := sum_weightProj_subgroup AK W w'
      let lhsMap : ((F_K.obj V).V.obj ⊗[ℂ] (F_K.obj W).V.obj) →ₗ[ℂ]
          ((F_K.obj W).V.obj ⊗[ℂ] (F_K.obj V).V.obj) :=
        ((Functor.Monoidal.μIso F_K V W).hom ≫ F_K.map (β_ V W).hom ≫
          (Functor.Monoidal.μIso F_K W V).inv).hom.hom.hom
      let rhsMap : ((F_K.obj V).V.obj ⊗[ℂ] (F_K.obj W).V.obj) →ₗ[ℂ]
          ((F_K.obj W).V.obj ⊗[ℂ] (F_K.obj V).V.obj) :=
        (S_G.braiding (Rres.obj (F_K.obj V)) (Rres.obj (F_K.obj W))).hom.hom.hom.hom
      change lhsMap (v ⊗ₜ[ℂ] w) = rhsMap (v ⊗ₜ[ℂ] w)
      rw [← hv_sum, ← hw_sum]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
      have hv_wt := weightProj_subgroup_apply_weight AK V φ v'
      have hw_wt := weightProj_subgroup_apply_weight AK W ψ w'
      have hlhs : lhsMap (vF φ ⊗ₜ[ℂ] wF ψ) =
          ((twistK.α ψ φ * (twistK.α φ ψ)⁻¹ : ℂˣ) : ℂ) • (wF ψ ⊗ₜ[ℂ] vF φ) :=
        twist_transportedBraiding_apply_tmul twistK V W hv_wt hw_wt
      have hres_wt : ∀ (U : FDRep ℂ K) (χ : AK →* ℂˣ) (u : U),
          (∀ a : AK, U.ρ a.1 u = (χ a : ℂ) • u) →
          ∀ a : A, (Rres.obj (F_K.obj U)).ρ a.1 u = ((χ.comp eA.toMonoidHom) a : ℂ) • u := by
        intro U χ u hu a
        have heG_a : eG.symm a.1 = TwistedGroup.ofSubgroup twistK (eA a) := by
          apply eG.injective
          rw [eG.apply_symm_apply, heG_val, TwistedGroup.ofSubgroup_val, heA_val,
            TwistedGroup.ofSubgroup_val]
        change twistRep twistK U (eG.symm a.1) u = _
        rw [heG_a, twistRep_ofSubgroup twistK U (eA a)]
        exact hu (eA a)
      have hrhs : rhsMap (vF φ ⊗ₜ[ℂ] wF ψ) =
          (R_dual (ψ.comp eA.toMonoidHom) (φ.comp eA.toMonoidHom) : ℂ) • (wF ψ ⊗ₜ[ℂ] vF φ) :=
        hR_act (Rres.obj (F_K.obj V)) (Rres.obj (F_K.obj W))
          (φ.comp eA.toMonoidHom) (ψ.comp eA.toMonoidHom) _ _
          (hres_wt V φ _ hv_wt) (hres_wt W ψ _ hw_wt)
      rw [hlhs, hrhs]
      congr 1
      rw [hαK ψ φ, hαK φ ψ, inv_inv, mul_comm, hα_lift]
  let E_KH : FDRep ℂ K ≌ FDRep ℂ H :=
    ((twistEquivalence twistK).trans (FDRep.resEquiv ℂ eG.symm)).trans E
  have hE_fun : E_KH.functor = (F_K ⋙ Rres) ⋙ E.functor := by
    change ((twistEquivalence twistK).functor ⋙ Rres) ⋙ E.functor = _
    rw [twistEquivalence_functor]
  have _ : E_KH.functor.Linear ℂ := hE_fun ▸
    inferInstanceAs (((F_K ⋙ Rres) ⋙ E.functor).Linear ℂ)
  let hB1 := braided_comp inferInstance S_TK.toBraidedCategory S_G.toBraidedCategory
    F_K Rres hBraided_FK hBraided_res
  let hB_comp : ((F_K ⋙ Rres) ⋙ E.functor).Braided :=
    braided_comp inferInstance S_G.toBraidedCategory inferInstance
      (F_K ⋙ Rres) E.functor hB1 hBraided_E
  let _ : E_KH.functor.Braided := hE_fun ▸ hB_comp
  obtain ⟨eKH⟩ := nonempty_mulEquiv_of_symmetricEquivalence E_KH
  have hR_fun_eq : (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹) =
      fun φ ψ ↦ R_dual ψ φ := funext fun φ ↦ funext fun ψ ↦ hα_lift φ ψ
  refine ⟨A, hA_norm, hA_comm, twist, ?_, ?_,
    fun g φ ψ ↦ by simp only [hα_lift]; exact hR_conj g ψ φ, ?_, ⟨eKH.symm⟩⟩
  · exact CommGroup.isAlternatingBicharacter_iff.mpr
      ⟨fun φ₁ φ₂ ψ ↦ by simp only [hα_lift, hR_mul2],
       fun φ ψ₁ ψ₂ ↦ by simp only [hα_lift, hR_mul1],
       fun φ ↦ by simp only [hα_lift, hR_alt]⟩
  · rw [CommGroup.isNondegenerateBicharacter_iff]
    intro ψ hψ
    refine hR_nd ψ fun φ ↦ ?_
    have h1 := hψ φ
    rw [hα_lift] at h1
    have hskew : R_dual φ ψ = (R_dual ψ φ)⁻¹ :=
      CommGroup.IsAlternatingBicharacter.skew
        (CommGroup.isAlternatingBicharacter_iff.mpr ⟨hR_mul1, hR_mul2, hR_alt⟩) ψ φ
    rw [hskew] at h1; exact inv_eq_one.mp h1
  · let _ : CommGroup A := commGroupOfIsMulCommutative
    rw [hR_fun_eq]; exact hEG_obs

end InverseTwist

/-! ### Sylow 2-subgroup reduction -/

section SylowTwoReduction

/-- The `m`-torsion subgroup `{ g ∈ A | g ^ m = 1 }` of a normal abelian subgroup `A ◁ G`. -/
private def powKerSubgroup {G : Type v} [Group G] (A : Subgroup G) [IsMulCommutative A]
    (m : ℕ) : Subgroup G where
  carrier := { g | g ∈ A ∧ g ^ m = 1 }
  mul_mem' {x y} hx hy :=
    ⟨A.mul_mem hx.1 hy.1, by
      have hm : (x * y) ^ m = x ^ m * y ^ m :=
        congrArg Subtype.val (let _ : CommGroup A := commGroupOfIsMulCommutative
          mul_pow (⟨x, hx.1⟩ : A) (⟨y, hy.1⟩ : A) m)
      rw [hm, hx.2, hy.2, mul_one]⟩
  one_mem' := ⟨A.one_mem, one_pow m⟩
  inv_mem' {x} hx := ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

private theorem powKerSubgroup_normal {G : Type v} [Group G] (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (m : ℕ) : (powKerSubgroup A m).Normal :=
  ⟨fun x hx g ↦ ⟨‹A.Normal›.conj_mem x hx.1 g, by rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩

private theorem powKerSubgroup_comm {G : Type v} [Group G] (A : Subgroup G)
    [IsMulCommutative A] (m : ℕ) : IsMulCommutative (powKerSubgroup A m) :=
  ⟨⟨fun x y ↦ Subtype.ext (show x.1 * y.1 = y.1 * x.1 from
    congrArg Subtype.val (mul_comm' (⟨x.1, x.2.1⟩ : A) ⟨y.1, y.2.1⟩))⟩⟩

/-- Restriction of the `G ⧸ A`-conjugation action to the characteristic subgroup
`powKerSubgroup A m ≤ A`. -/
private def restrictQuotConjAction {G : Type v} [Group G] (A : Subgroup G)
    [A.Normal] [IsMulCommutative A] (m : ℕ) :
    (G ⧸ A) →* MulAut (powKerSubgroup A m) where
  toFun q :=
    let act := quotConjActionHom A
    let incl : powKerSubgroup A m →* A := Subgroup.inclusion fun _ hx ↦ hx.1
    { toFun := fun a ↦ ⟨(act q (incl a)).1, (act q (incl a)).2, by
        induction q using QuotientGroup.induction_on with | H g =>
        change (quotConjAction A (g : G ⧸ A) (incl a) : G) ^ m = 1
        rw [quotConjAction_mk, conj_pow]
        change g * a.1 ^ m * g⁻¹ = 1
        rw [a.2.2, mul_one, mul_inv_cancel]⟩
      invFun := fun a ↦ ⟨(act q⁻¹ (incl a)).1, (act q⁻¹ (incl a)).2, by
        induction q using QuotientGroup.induction_on with | H g =>
        change (quotConjAction A ((g : G ⧸ A)⁻¹) (incl a) : G) ^ m = 1
        rw [← QuotientGroup.mk_inv, quotConjAction_mk, conj_pow]
        change g⁻¹ * a.1 ^ m * (g⁻¹)⁻¹ = 1
        rw [a.2.2, mul_one, mul_inv_cancel]⟩
      left_inv := fun a ↦
        Subtype.ext (congrArg (Subtype.val : A → G) (quotConjAction_inv_apply A q (incl a)))
      right_inv := fun a ↦
        Subtype.ext (congrArg (Subtype.val : A → G) (quotConjAction_apply_inv A q (incl a)))
      map_mul' := fun a b ↦ Subtype.ext
        (show (quotConjAction A q (incl (a * b)) : G) =
            (quotConjAction A q (incl a) : G) * (quotConjAction A q (incl b) : G) by
          rw [map_mul, map_mul]; rfl) }
  map_one' := MulEquiv.ext fun a ↦ Subtype.ext (show (quotConjAction A 1 ⟨a.1, a.2.1⟩ : G) = a.1 by
    rw [quotConjAction_one])
  map_mul' p q := MulEquiv.ext fun a ↦ Subtype.ext
    (show (quotConjAction A (p * q) ⟨a.1, a.2.1⟩ : G) =
        (quotConjAction A p (quotConjAction A q ⟨a.1, a.2.1⟩) : G) by
      rw [quotConjAction_mul])

private lemma restrictQuotConjAction_val {G : Type v} [Group G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (m : ℕ) (q : G ⧸ A) (a : powKerSubgroup A m) :
    ((restrictQuotConjAction A m q a : powKerSubgroup A m) : G) =
      (quotConjAction A q ⟨a.1, a.2.1⟩ : G) := rfl

/-- Given an Etingof–Gelaki twist `twist : IsocategoricalTwist ℂ G A` with nondegenerate
alternating `G`-invariant commutator bicharacter `R` and obstruction cocycle `(twist.b)⁻¹`,
reduce `A` to its 2-primary component `A₂ ◁ G` of square order `2 ^ (2 * m)`, producing a twist
`twist₂ : IsocategoricalTwist ℂ G A₂` with `TwistedGroup twist ≃* TwistedGroup twist₂` and
nondegenerate alternating `G`-invariant commutator bicharacter `R₂` whose obstruction cocycle is
`(twist₂.b)⁻¹`. -/
private theorem reduce_twist_to_twoGroup
    {G : Type v} [Group G] [Finite G] {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    (twist : IsocategoricalTwist ℂ G A)
    (hR_alt : CommGroup.IsAlternatingBicharacter
      (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹))
    (hR_nd : CommGroup.IsNondegenerateBicharacter
      (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹))
    (hR_conj : ∀ (g : G) (φ ψ : A →* ℂˣ),
      let R := fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹
      R (φ.comp (MulAut.conjNormal g).toMonoidHom)
        (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R φ ψ)
    (hEG_obs :
      let _ : CommGroup A := commGroupOfIsMulCommutative;
      GroupCohomology.IsEtingofGelakiObstructionFor (quotConjActionHom A)
        (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹)
        (fun p q ↦ (twist.b p q)⁻¹)) :
    ∃ (A₂ : Subgroup G) (_ : A₂.Normal) (_ : IsMulCommutative A₂) (m : ℕ)
      (twist₂ : IsocategoricalTwist ℂ G A₂),
      Nat.card A₂ = 2 ^ (2 * m) ∧
      CommGroup.IsAlternatingBicharacter
        (fun φ ψ : A₂ →* ℂˣ ↦ twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹) ∧
      CommGroup.IsNondegenerateBicharacter
        (fun φ ψ : A₂ →* ℂˣ ↦ twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹) ∧
      (∀ (g : G) (φ ψ : A₂ →* ℂˣ),
        let R₂ := fun φ ψ : A₂ →* ℂˣ ↦ twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹
        R₂ (φ.comp (MulAut.conjNormal g).toMonoidHom)
          (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R₂ φ ψ) ∧
      (let _ : CommGroup A₂ := commGroupOfIsMulCommutative;
        GroupCohomology.IsEtingofGelakiObstructionFor (quotConjActionHom A₂)
          (fun φ ψ : A₂ →* ℂˣ ↦ twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹)
          (fun p q ↦ (twist₂.b p q)⁻¹)) ∧
      Nonempty (TwistedGroup twist ≃* TwistedGroup twist₂) := by
  let _ : CommGroup A := commGroupOfIsMulCommutative
  let n : ℕ := Nat.card A; let k : ℕ := n.factorization 2
  let p2 : ℕ := 2 ^ k; let d : ℕ := ordCompl[2] n
  have hn_pos : 0 < n := Nat.card_pos
  have hp2_mul_d : p2 * d = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2nd : ¬ (2 ∣ d) := Nat.not_dvd_ordCompl Nat.prime_two hn_pos.ne'
  have hcop : Nat.Coprime p2 d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).pow_left k
  have hbez : (p2 : ℤ) * Nat.gcdA p2 d + (d : ℤ) * Nat.gcdB p2 d = 1 := by
    have h := Nat.gcd_eq_gcd_ab p2 d; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  let u : ℤ := Nat.gcdA p2 d; let v : ℤ := Nat.gcdB p2 d
  let A₂ : Subgroup G := powKerSubgroup A p2; let Aodd : Subgroup G := powKerSubgroup A d
  have hA₂_le : A₂ ≤ A := fun _ hx ↦ hx.1; have hAodd_le : Aodd ≤ A := fun _ hx ↦ hx.1
  have hA₂_norm : A₂.Normal := powKerSubgroup_normal A p2
  have hAodd_norm : Aodd.Normal := powKerSubgroup_normal A d
  have hA₂_comm : IsMulCommutative A₂ := powKerSubgroup_comm A p2
  have hAodd_comm : IsMulCommutative Aodd := powKerSubgroup_comm A d
  let _ : CommGroup A₂ := commGroupOfIsMulCommutative
  let _ : CommGroup Aodd := commGroupOfIsMulCommutative
  have hpow_card_A : ∀ a : A, a ^ n = 1 := fun a ↦ by
    let _ : Fintype A := Fintype.ofFinite A
    rw [show n = Fintype.card A from Nat.card_eq_fintype_card]; exact pow_card_eq_one
  let π₂ : A →* A₂ :=
    { toFun := fun a ↦ ⟨(a ^ (d * v) : A).1, (a ^ (d * v) : A).2, congrArg Subtype.val (show
        ((a ^ (d * v) : A) ^ p2 : A) = 1 by
          rw [← zpow_natCast, ← zpow_mul,
            show (d : ℤ) * v * (p2 : ℤ) = (n : ℤ) * v by rw [← hp2_mul_d, Nat.cast_mul]; ring,
            zpow_mul, zpow_natCast, hpow_card_A a, one_zpow])⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_zpow]) }
  let πodd : A →* Aodd :=
    { toFun := fun a ↦ ⟨(a ^ (p2 * u) : A).1, (a ^ (p2 * u) : A).2, congrArg Subtype.val (show
        ((a ^ (p2 * u) : A) ^ d : A) = 1 by
          rw [← zpow_natCast, ← zpow_mul,
            show (p2 : ℤ) * u * (d : ℤ) = (n : ℤ) * u by rw [← hp2_mul_d, Nat.cast_mul]; ring,
            zpow_mul, zpow_natCast, hpow_card_A a, one_zpow])⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_zpow]) }
  let incl₂ : A₂ →* A := Subgroup.inclusion hA₂_le
  let inclOdd : Aodd →* A := Subgroup.inclusion hAodd_le
  have hsplit : ∀ a : A, incl₂ (π₂ a) * inclOdd (πodd a) = a := fun a ↦ by
    change a ^ ((d : ℤ) * v) * a ^ ((p2 : ℤ) * u) = a
    rw [← zpow_add, add_comm, hbez, zpow_one]
  have hπ₂_inclOdd : ∀ a : Aodd, π₂ (inclOdd a) = 1 := fun a ↦ Subtype.ext (congrArg
    (Subtype.val : A → G) (show (inclOdd a) ^ ((d : ℤ) * v) = 1 by
      rw [zpow_mul, zpow_natCast, show (inclOdd a) ^ d = 1 from Subtype.ext a.2.2, one_zpow]))
  have hπodd_incl₂ : ∀ a : A₂, πodd (incl₂ a) = 1 := fun a ↦ Subtype.ext (congrArg
    (Subtype.val : A → G) (show (incl₂ a) ^ ((p2 : ℤ) * u) = 1 by
      rw [zpow_mul, zpow_natCast, show (incl₂ a) ^ p2 = 1 from Subtype.ext a.2.2, one_zpow]))
  have hπ₂_incl₂ : ∀ a : A₂, π₂ (incl₂ a) = a := fun a ↦ by
    have h := hsplit (incl₂ a); rw [hπodd_incl₂, map_one, mul_one] at h
    exact Subgroup.inclusion_injective hA₂_le h
  have hπodd_inclOdd : ∀ a : Aodd, πodd (inclOdd a) = a := fun a ↦ by
    have h := hsplit (inclOdd a); rw [hπ₂_inclOdd, map_one, one_mul] at h
    exact Subgroup.inclusion_injective hAodd_le h
  let eProd : A ≃* A₂ × Aodd :=
    { toFun := fun a ↦ (π₂ a, πodd a), invFun := fun p ↦ incl₂ p.1 * inclOdd p.2
      left_inv := hsplit
      right_inv := fun ⟨a₂, ao⟩ ↦ Prod.ext
        (by dsimp only; rw [map_mul, hπ₂_incl₂, hπ₂_inclOdd, mul_one])
        (by dsimp only; rw [map_mul, hπodd_incl₂, hπodd_inclOdd, one_mul])
      map_mul' := fun a b ↦ Prod.ext (map_mul π₂ a b) (map_mul πodd a b) }
  have hcard_prod : Nat.card A₂ * Nat.card Aodd = p2 * d := by
    rw [← Nat.card_prod, ← Nat.card_congr eProd.toEquiv, hp2_mul_d]
  have hA₂_isPGroup : IsPGroup 2 A₂ := fun a ↦ ⟨k, Subtype.ext a.2.2⟩
  obtain ⟨r, hr_card⟩ := hA₂_isPGroup.exists_card_eq
  have hAodd_odd : Odd (Nat.card Aodd) := by
    rw [Nat.odd_iff]; by_contra h
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype Aodd := Fintype.ofFinite Aodd
    have h2dvd : 2 ∣ Fintype.card Aodd := by rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 h2dvd
    have hx_pow : x ^ d = 1 := Subtype.ext x.2.2
    have hx_dvd : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hx_pow
    rw [hx] at hx_dvd; exact h2nd hx_dvd
  have hcard_A₂ : Nat.card A₂ = p2 := by
    have h2r_le : 2 ^ r ∣ 2 ^ k :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).pow_left r).dvd_of_dvd_mul_right
        (hr_card ▸ hcard_prod ▸ dvd_mul_right _ _)
    have hnot2 : ¬ (2 ∣ Nat.card Aodd) := by rcases hAodd_odd with ⟨t, ht⟩; omega
    have h2k_le : 2 ^ k ∣ 2 ^ r :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left k).dvd_of_dvd_mul_right
        (hr_card ▸ hcard_prod.symm ▸ dvd_mul_right _ _)
    rw [hr_card]; exact Nat.dvd_antisymm h2r_le h2k_le
  -- Quotient actions and dual embeddings.
  let qMap : (G ⧸ A₂) →* (G ⧸ A) := QuotientGroup.map A₂ A (.id G) hA₂_le
  let act := quotConjActionHom A
  let act₂ := restrictQuotConjAction A p2
  let actOdd := restrictQuotConjAction A d
  have hact₂_comp : act₂.comp qMap = quotConjActionHom A₂ :=
    MonoidHom.ext fun p ↦ MulEquiv.ext fun a ↦ by
      induction p using QuotientGroup.induction_on with | H g =>
      apply Subtype.ext
      rw [MonoidHom.comp_apply, restrictQuotConjAction_val]
      change (quotConjAction A (g : G ⧸ A) ⟨a.1, a.2.1⟩ : G) =
        (quotConjAction A₂ (g : G ⧸ A₂) a : G)
      rw [quotConjAction_mk, quotConjAction_mk]
  have hπ₂_act : ∀ (q : G ⧸ A) (a : A), π₂ (act q a) = act₂ q (π₂ a) := fun q a ↦
    Subtype.ext (by
      rw [restrictQuotConjAction_val]
      exact congrArg Subtype.val (map_zpow (act q) a ((d : ℤ) * v)).symm)
  have hπodd_act : ∀ (q : G ⧸ A) (a : A), πodd (act q a) = actOdd q (πodd a) := fun q a ↦
    Subtype.ext (by
      rw [restrictQuotConjAction_val]
      exact congrArg Subtype.val (map_zpow (act q) a ((p2 : ℤ) * u)).symm)
  let ι₂ : (A₂ →* ℂˣ) →* (A →* ℂˣ) :=
    { toFun := fun φ ↦ φ.comp π₂, map_one' := MonoidHom.ext fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl }
  let ιOdd : (Aodd →* ℂˣ) →* (A →* ℂˣ) :=
    { toFun := fun φ ↦ φ.comp πodd, map_one' := MonoidHom.ext fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl }
  have hι₂_dual : ∀ (q : G ⧸ A) (φ : A₂ →* ℂˣ),
      GroupCohomology.dualAct (k := ℂ) (quotConjActionHom A) q (ι₂ φ) =
        ι₂ (GroupCohomology.dualAct (k := ℂ) act₂ q φ) := fun q φ ↦
    MonoidHom.ext fun a ↦ by
      simp only [GroupCohomology.dualAct_apply, ι₂, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.comp_apply]
      rw [← map_inv (quotConjActionHom A), ← map_inv act₂, hπ₂_act q⁻¹ a]
  have hιOdd_dual : ∀ (q : G ⧸ A) (φ : Aodd →* ℂˣ),
      GroupCohomology.dualAct (k := ℂ) (quotConjActionHom A) q (ιOdd φ) =
        ιOdd (GroupCohomology.dualAct (k := ℂ) actOdd q φ) := fun q φ ↦
    MonoidHom.ext fun a ↦ by
      simp only [GroupCohomology.dualAct_apply, ιOdd, MonoidHom.coe_mk, OneHom.coe_mk,
        MonoidHom.comp_apply]
      rw [← map_inv (quotConjActionHom A), ← map_inv actOdd, hπodd_act q⁻¹ a]
  let R : (A →* ℂˣ) → (A →* ℂˣ) → ℂˣ := fun φ ψ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹
  have hR_orth : ∀ (φ : A₂ →* ℂˣ) (ψ : Aodd →* ℂˣ), R (ι₂ φ) (ιOdd ψ) = 1 := fun φ ψ ↦ by
    have hφ_p2 : (ι₂ φ) ^ p2 = 1 := MonoidHom.ext fun a ↦ by
      rw [MonoidHom.pow_apply, MonoidHom.one_apply]
      change φ (π₂ a) ^ p2 = 1
      rw [← map_pow, show (π₂ a) ^ p2 = 1 from Subtype.ext (π₂ a).2.2, map_one]
    have hψ_d : (ιOdd ψ) ^ d = 1 := MonoidHom.ext fun a ↦ by
      rw [MonoidHom.pow_apply, MonoidHom.one_apply]
      change ψ (πodd a) ^ d = 1
      rw [← map_pow, show (πodd a) ^ d = 1 from Subtype.ext (πodd a).2.2, map_one]
    have h1 : R (ι₂ φ) (ιOdd ψ) ^ p2 = 1 := by
      rw [← hR_alt.map_pow_left, hφ_p2, hR_alt.map_one_left]
    have h2 : R (ι₂ φ) (ιOdd ψ) ^ d = 1 := by
      rw [← hR_alt.map_pow_right, hψ_d, hR_alt.map_one_right]
    calc R (ι₂ φ) (ιOdd ψ)
        = R (ι₂ φ) (ιOdd ψ) ^ ((p2 : ℤ) * u + (d : ℤ) * v) := by rw [hbez, zpow_one]
      _ = (R (ι₂ φ) (ιOdd ψ) ^ p2) ^ u * (R (ι₂ φ) (ιOdd ψ) ^ d) ^ v := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = 1 := by rw [h1, h2, one_zpow, one_zpow, mul_one]
  rcases GroupCohomology.isEtingofGelakiObstructionFor_iff.mp hEG_obs with
    ⟨α, z, hα_coc, hα_lift, hz1, hz_one, hz_eq, hzb⟩
  let bEG : (G ⧸ A) → (G ⧸ A) → A := fun p q ↦ (twist.b p q)⁻¹
  let b₂ : (G ⧸ A) → (G ⧸ A) → A₂ := fun p q ↦ π₂ (bEG p q)
  let bOdd : (G ⧸ A) → (G ⧸ A) → Aodd := fun p q ↦ πodd (bEG p q)
  let α₂ : (A₂ →* ℂˣ) → (A₂ →* ℂˣ) → ℂˣ := fun φ ψ ↦ α (ι₂ φ) (ι₂ ψ)
  let R₂ : (A₂ →* ℂˣ) → (A₂ →* ℂˣ) → ℂˣ := fun φ ψ ↦ R (ι₂ φ) (ι₂ ψ)
  have hobs₂ : GroupCohomology.IsEtingofGelakiObstructionFor act₂ R₂ b₂ :=
    GroupCohomology.isEtingofGelakiObstructionFor_iff.mpr
      ⟨α₂, fun q φ ↦ z q (ι₂ φ), hα_coc.comp ι₂, fun φ ψ ↦ hα_lift (ι₂ φ) (ι₂ ψ),
        funext fun φ ↦ congrFun hz1 (ι₂ φ), fun q ↦ by simp [hz_one],
        fun q φ ψ ↦ by
          have h := hz_eq q (ι₂ φ) (ι₂ ψ); rw [hι₂_dual, hι₂_dual] at h
          simpa only [α₂, map_mul] using h,
        fun p q φ ↦ by
          have h := hzb p q (ι₂ φ); rw [hι₂_dual] at h; exact h⟩
  have hobsOdd : GroupCohomology.IsEtingofGelakiObstructionFor actOdd
      (fun φ ψ ↦ R (ιOdd φ) (ιOdd ψ)) bOdd :=
    GroupCohomology.isEtingofGelakiObstructionFor_iff.mpr
      ⟨fun φ ψ ↦ α (ιOdd φ) (ιOdd ψ), fun q φ ↦ z q (ιOdd φ), hα_coc.comp ιOdd,
        fun φ ψ ↦ hα_lift (ιOdd φ) (ιOdd ψ), funext fun φ ↦ congrFun hz1 (ιOdd φ),
        fun q ↦ by simp [hz_one],
        fun q φ ψ ↦ by
          have h := hz_eq q (ιOdd φ) (ιOdd ψ); rw [hιOdd_dual, hιOdd_dual] at h
          simpa only [map_mul] using h,
        fun p q φ ↦ by
          have h := hzb p q (ιOdd φ); rw [hιOdd_dual] at h; exact h⟩
  obtain ⟨fOdd, _, hfOdd_eq⟩ := GroupCohomology.isTwoCoboundary_iff.mp <|
    GroupCohomology.isTwoCoboundary_of_odd_card hAodd_odd
      (GroupCohomology.isEtingofGelakiObstruction_iff.mpr ⟨_, hobsOdd⟩)
  have hobs₂_pull : GroupCohomology.IsEtingofGelakiObstructionFor (quotConjActionHom A₂) R₂
      (fun p q ↦ b₂ (qMap p) (qMap q)) := by rw [← hact₂_comp]; exact hobs₂.comp qMap
  have hb₂_coc : GroupCohomology.IsNormalizedTwoCocycle (quotConjActionHom A₂)
      (fun p q ↦ b₂ (qMap p) (qMap q)) := hobs₂_pull.isNormalizedTwoCocycle
  have hda_eq : ∀ q : G ⧸ A₂,
      GroupCohomology.dualAct (k := ℂ) act₂ (qMap q) =
        GroupCohomology.dualAct (k := ℂ) (quotConjActionHom A₂) q := fun q ↦
    MulEquiv.ext fun χ ↦ MonoidHom.ext fun a ↦ by
      simp only [GroupCohomology.dualAct_apply]
      rw [← MonoidHom.comp_apply act₂ qMap, hact₂_comp]
  let twist₂ : IsocategoricalTwist ℂ G A₂ :=
    { α := α₂, z := fun q φ ↦ z (qMap q) (ι₂ φ), b := fun p q ↦ (b₂ (qMap p) (qMap q))⁻¹
      α_cocycle := fun φ ψ θ ↦ by
        simpa only [α₂, map_mul, MonoidHom.comp_apply, MonoidHom.one_apply, MulAut.one_apply] using
          ((hα_coc.comp ι₂).cocycle φ ψ θ).symm
      α_one_left := (hα_coc.comp ι₂).map_one_left, α_one_right := (hα_coc.comp ι₂).map_one_right
      z_one_left := fun φ ↦ by rw [map_one]; exact congrFun hz1 (ι₂ φ)
      z_one_right := fun q ↦ by simp [hz_one]
      z_coboundary := fun q φ ψ ↦ by
        have h := hz_eq (qMap q) (ι₂ φ) (ι₂ ψ)
        rw [hι₂_dual, hι₂_dual, ← map_inv qMap, hda_eq q⁻¹, dualAct_quotConjActionHom_eq,
          dualAct_quotConjActionHom_eq] at h
        simpa only [α₂, map_mul] using h
      char_b := fun p q φ ↦ by
        have h := hzb (qMap p) (qMap q) (ι₂ φ)
        rw [hι₂_dual, ← map_inv qMap, hda_eq p⁻¹, dualAct_quotConjActionHom_eq] at h
        rw [map_inv, map_mul qMap]
        change (ι₂ φ (bEG (qMap p) (qMap q)))⁻¹ = _
        rw [h, mul_inv_rev, inv_inv, mul_comm]
      b_one_left := fun q ↦ by rw [hb₂_coc.map_one_left, inv_one]
      b_one_right := fun p ↦ by rw [hb₂_coc.map_one_right, inv_one]
      b_cocycle := fun p q r ↦ by
        have hc := congrArg Inv.inv (hb₂_coc.cocycle p q r)
        simp only [mul_inv_rev] at hc
        have hmap : ((quotConjActionHom A₂ p) (b₂ (qMap q) (qMap r)))⁻¹ =
            quotConjAction A₂ p (b₂ (qMap q) (qMap r))⁻¹ :=
          (map_inv (quotConjAction A₂ p) _).symm
        rw [hmap] at hc; exact hc.symm }
  have hR₂_apply : ∀ φ ψ : A₂ →* ℂˣ, twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹ = R₂ φ ψ :=
    fun φ ψ ↦ hα_lift (ι₂ φ) (ι₂ ψ)
  have hR₂_eq : (fun φ ψ : A₂ →* ℂˣ ↦ twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹) = R₂ :=
    funext fun φ ↦ funext fun ψ ↦ hR₂_apply φ ψ
  have hR₂_alt : CommGroup.IsAlternatingBicharacter R₂ :=
    CommGroup.isAlternatingBicharacter_iff.mpr
      ⟨fun φ₁ φ₂ ψ ↦ by
        change R (ι₂ (φ₁ * φ₂)) (ι₂ ψ) = R (ι₂ φ₁) (ι₂ ψ) * R (ι₂ φ₂) (ι₂ ψ)
        rw [map_mul]; exact hR_alt.map_mul_left (ι₂ φ₁) (ι₂ φ₂) (ι₂ ψ),
       fun φ ψ₁ ψ₂ ↦ by
        change R (ι₂ φ) (ι₂ (ψ₁ * ψ₂)) = R (ι₂ φ) (ι₂ ψ₁) * R (ι₂ φ) (ι₂ ψ₂)
        rw [map_mul]; exact hR_alt.map_mul_right (ι₂ φ) (ι₂ ψ₁) (ι₂ ψ₂),
       fun φ ↦ hR_alt.diag (ι₂ φ)⟩
  have hR₂_nd : CommGroup.IsNondegenerateBicharacter R₂ := by
    rw [CommGroup.isNondegenerateBicharacter_iff]
    intro φ hφ
    have hι₂_eq1 : ι₂ φ = 1 :=
      (CommGroup.isNondegenerateBicharacter_iff.mp hR_nd) (ι₂ φ) fun ψ ↦ by
        have hψ_split : ψ = ι₂ (ψ.comp incl₂) * ιOdd (ψ.comp inclOdd) := MonoidHom.ext fun a ↦ by
          change ψ a = ψ (incl₂ (π₂ a)) * ψ (inclOdd (πodd a)); rw [← map_mul, hsplit]
        have hmul : R (ι₂ φ) (ι₂ (ψ.comp incl₂) * ιOdd (ψ.comp inclOdd)) =
            R₂ φ (ψ.comp incl₂) * R (ι₂ φ) (ιOdd (ψ.comp inclOdd)) :=
          hR_alt.map_mul_right (ι₂ φ) (ι₂ (ψ.comp incl₂)) (ιOdd (ψ.comp inclOdd))
        change R (ι₂ φ) ψ = 1
        rw [hψ_split, hmul, hφ (ψ.comp incl₂), hR_orth φ (ψ.comp inclOdd), mul_one]
    exact MonoidHom.ext fun a₂ ↦ by
      have h1 := congrArg (fun f : A →* ℂˣ ↦ f (incl₂ a₂)) hι₂_eq1
      simpa [ι₂, hπ₂_incl₂] using h1
  have hR₂_conj : ∀ (g : G) (φ ψ : A₂ →* ℂˣ),
      R₂ (φ.comp (MulAut.conjNormal g).toMonoidHom)
        (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R₂ φ ψ := fun g φ ψ ↦ by
    have hι_conj : ∀ χ : A₂ →* ℂˣ,
        ι₂ (χ.comp (MulAut.conjNormal g).toMonoidHom) =
          (ι₂ χ).comp (MulAut.conjNormal g).toMonoidHom := fun χ ↦
      MonoidHom.ext fun a ↦ congrArg χ (Subtype.ext (by
        have h := congrArg Subtype.val (hπ₂_act (g : G ⧸ A) a)
        have hact_eq : act (g : G ⧸ A) a = MulAut.conjNormal g a :=
          Subtype.ext (quotConjAction_mk A g a)
        have h2 : (act₂ (g : G ⧸ A) (π₂ a) : G) = (MulAut.conjNormal g (π₂ a) : G) := by
          rw [restrictQuotConjAction_val, quotConjAction_mk]; rfl
        rw [hact_eq] at h
        exact h2.symm.trans h.symm))
    simp only [R₂, hι_conj]; exact hR_conj g (ι₂ φ) (ι₂ ψ)
  have hA₂_sq : ∃ m : ℕ, Nat.card A₂ = 2 ^ (2 * m) := by
    have _ : NeZero ((Monoid.exponent A₂ : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    have hdual_card : Nat.card (A₂ →* ℂˣ) = Nat.card A₂ :=
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A₂ ℂ
    obtain ⟨s, hs⟩ := CommGroup.exists_sq_eq_card_of_nondegenerate_alternating rfl hR₂_alt hR₂_nd
    rw [hdual_card, hcard_A₂] at hs
    have hfac := congrArg (fun t : ℕ ↦ t.factorization 2) hs
    dsimp only [p2] at hfac
    simp only [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
    exact ⟨s.factorization 2, by rw [hcard_A₂]; exact congrArg (2 ^ ·) hfac⟩
  obtain ⟨m, hm_card⟩ := hA₂_sq
  have hmk_sub_A : ∀ {a : G}, a ∈ A → ∀ g : G, ((a * g : G) : G ⧸ A) = (g : G ⧸ A) :=
    fun ha g ↦ by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ha, one_mul]
  let c : (G ⧸ A) → Aodd := fun q ↦ (fOdd q)⁻¹
  let eTwist : TwistedGroup twist ≃* TwistedGroup twist₂ :=
    { toFun := fun x ↦ ⟨((c (x.val : G ⧸ A) : Aodd) : G) * x.val⟩
      invFun := fun y ↦ ⟨((fOdd (y.val : G ⧸ A) : Aodd) : G) * y.val⟩
      left_inv := fun x ↦ TwistedGroup.ext (by
        change (fOdd (((c (x.val : G ⧸ A) : Aodd).1 * x.val : G) : G ⧸ A) : G) *
            ((c (x.val : G ⧸ A) : G) * x.val) = x.val
        rw [hmk_sub_A (c (x.val : G ⧸ A)).2.1 x.val]; simp only [c, Subgroup.coe_inv]; group)
      right_inv := fun y ↦ TwistedGroup.ext (by
        change (c (((fOdd (y.val : G ⧸ A) : Aodd).1 * y.val : G) : G ⧸ A) : G) *
            ((fOdd (y.val : G ⧸ A) : G) * y.val) = y.val
        rw [hmk_sub_A (fOdd (y.val : G ⧸ A)).2.1 y.val]
        simp only [c, Subgroup.coe_inv]; group)
      map_mul' := fun x y ↦ TwistedGroup.ext (by
        set p : G ⧸ A := (x.val : G ⧸ A); set q : G ⧸ A := (y.val : G ⧸ A)
        have hxy_q : ((x * y).val : G ⧸ A) = p * q := by
          rw [TwistedGroup.mul_val, mul_assoc, hmk_sub_A (twist.b _ _).2, QuotientGroup.mk_mul]
        have hq_cx : qMap ((((c p : Aodd).1 * x.val : G) : G ⧸ A₂)) = p := hmk_sub_A (c p).2.1 x.val
        have hq_cy : qMap ((((c q : Aodd).1 * y.val : G) : G ⧸ A₂)) = q := hmk_sub_A (c q).2.1 y.val
        have hb_split : (twist.b p q : G) = ((b₂ p q)⁻¹ : A₂).1 * ((bOdd p q)⁻¹ : Aodd).1 := by
          have hs := congrArg (fun a : A ↦ (a⁻¹ : A).1) (hsplit (bEG p q))
          have hinv : ((bEG p q)⁻¹ : A).1 = (twist.b p q : G) :=
            congrArg Subtype.val (inv_inv (twist.b p q))
          have hmul_inv : ((incl₂ (π₂ (bEG p q)) * inclOdd (πodd (bEG p q)))⁻¹ : A).1 =
              ((b₂ p q)⁻¹ : A₂).1 * ((bOdd p q)⁻¹ : Aodd).1 := by rw [mul_inv_rev, mul_comm']; rfl
          exact hinv.symm.trans (hs.symm.trans hmul_inv)
        have hc_eq : (c (p * q) : G) * ((bOdd p q)⁻¹ : Aodd).1 = (c p : G) * (actOdd p (c q) : G) :=
          congrArg Subtype.val (show c (p * q) * (bOdd p q)⁻¹ = c p * actOdd p (c q) by
            rw [hfOdd_eq p q]; simp only [c, map_inv, mul_inv_rev, inv_inv]
            apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel)
        have hcomm :
            ((b₂ p q)⁻¹ : A₂).1 * (c (p * q) : G) = (c (p * q) : G) * ((b₂ p q)⁻¹ : A₂).1 :=
          congrArg Subtype.val (mul_comm' (incl₂ (b₂ p q)⁻¹) (inclOdd (c (p * q))))
        have hact_y : (actOdd p (c q) : G) = x.val * (c q : G) * x.val⁻¹ := by
          rw [restrictQuotConjAction_val, quotConjAction_mk]
        change (c ((x * y).val : G ⧸ A) : G) * (x * y).val =
          ((b₂ (qMap _) (qMap _))⁻¹ : A₂).1 * ((c p : G) * x.val) * ((c q : G) * y.val)
        rw [hxy_q, TwistedGroup.mul_val, hb_split, hq_cx, hq_cy]
        calc (c (p * q) : G) * (((b₂ p q)⁻¹ : A₂).1 * ((bOdd p q)⁻¹ : Aodd).1 * x.val * y.val)
            = ((b₂ p q)⁻¹ : A₂).1 * ((c (p * q) : G) * ((bOdd p q)⁻¹ : Aodd).1) * x.val * y.val :=
              by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hcomm]
          _ = ((b₂ p q)⁻¹ : A₂).1 * ((c p : G) * (x.val * (c q : G) * x.val⁻¹)) * x.val * y.val :=
              by rw [hc_eq, hact_y]
          _ = ((b₂ p q)⁻¹ : A₂).1 * ((c p : G) * x.val) * ((c q : G) * y.val) := by group) }
  refine ⟨A₂, hA₂_norm, hA₂_comm, m, twist₂, hm_card, hR₂_eq.symm ▸ hR₂_alt,
    hR₂_eq.symm ▸ hR₂_nd, fun g φ ψ ↦ by
      dsimp only; rw [hR₂_apply, hR₂_apply]; exact hR₂_conj g φ ψ,
    ?_, ⟨eTwist⟩⟩
  rw [hR₂_eq]; simpa only [twist₂, inv_inv] using hobs₂_pull

end SylowTwoReduction

/-! ### Etingof–Gelaki classification theorem -/

section Classification

/-- **Etingof–Gelaki classification of isocategorical finite groups**:
if finite groups `G` and `H` are isocategorical over `ℂ`, then there exist a normal abelian
2-subgroup `A ◁ G` of square order `Nat.card A = 2 ^ (2 * m)` and an Etingof–Gelaki twist
`twist : IsocategoricalTwist ℂ G A` such that:
1. the commutator pairing `R φ ψ = twist.α φ ψ * (twist.α ψ φ)⁻¹` on `A →* ℂˣ` is a
   nondegenerate alternating `G`-invariant bicharacter;
2. `H` is isomorphic to the twisted group `TwistedGroup twist`; and
3. whenever `G` and `H` are not isomorphic (`IsEmpty (G ≃* H)`), we have `1 ≤ m` and `twist.b`
   is not a 2-coboundary. -/
theorem exists_isocategoricalTwist_mulEquiv_of_areIsocategorical
    {G : Type v₁} {H : Type v₂} [Group G] [Finite G] [Group H] [Finite H]
    (hGH : AreIsocategorical ℂ G H) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A) (m : ℕ)
      (twist : IsocategoricalTwist ℂ G A),
      Nat.card A = 2 ^ (2 * m) ∧
      CommGroup.IsAlternatingBicharacter
        (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹) ∧
      CommGroup.IsNondegenerateBicharacter
        (fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹) ∧
      (∀ (g : G) (φ ψ : A →* ℂˣ),
        let R := fun φ ψ : A →* ℂˣ ↦ twist.α φ ψ * (twist.α ψ φ)⁻¹
        R (φ.comp (MulAut.conjNormal g).toMonoidHom)
          (ψ.comp (MulAut.conjNormal g).toMonoidHom) = R φ ψ) ∧
      Nonempty (H ≃* TwistedGroup twist) ∧
      (IsEmpty (G ≃* H) →
        1 ≤ m ∧
        ¬ ∃ c : G ⧸ A → A, ∀ p q : G ⧸ A,
          twist.b p q = (c (p * q))⁻¹ * c p * quotConjAction A p (c q)) := by
  obtain ⟨A, _, _, twist, hR_alt, hR_nd, hR_conj, hEG_obs, ⟨eHT⟩⟩ :=
    exists_unreduced_twist_of_areIsocategorical hGH
  obtain ⟨A₂, hA₂_norm, hA₂_comm, m, twist₂, hm_card, hR₂_alt, hR₂_nd, hR₂_conj, _, ⟨eTT₂⟩⟩ :=
    reduce_twist_to_twoGroup twist hR_alt hR_nd hR_conj hEG_obs
  have eHT₂ : H ≃* TwistedGroup twist₂ := eHT.trans eTT₂
  refine ⟨A₂, hA₂_norm, hA₂_comm, m, twist₂, hm_card, hR₂_alt, hR₂_nd, hR₂_conj, ⟨eHT₂⟩, ?_⟩
  intro hne
  have hncob : ¬ ∃ c : G ⧸ A₂ → A₂, ∀ p q : G ⧸ A₂,
      twist₂.b p q = (c (p * q))⁻¹ * c p * quotConjAction A₂ p (c q) := by
    rintro ⟨c, hc⟩
    exact hne.false ((twistedGroupMulEquivOfCoboundary twist₂ c hc).symm.trans eHT₂.symm)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0, mul_zero, pow_zero] at hm_card
    have _ : Subsingleton A₂ := (Nat.card_eq_one_iff_unique.mp hm_card).1
    exact hncob ⟨fun _ ↦ 1, fun _ _ ↦ Subsingleton.elim _ _⟩
  exact ⟨hm_pos, hncob⟩

/-- Two finite groups `G` and `H` are isocategorical over `ℂ` if and only if `H` is isomorphic to
the Etingof–Gelaki twisted group `TwistedGroup twist` for some normal abelian subgroup `A ◁ G`
and `twist : IsocategoricalTwist ℂ G A`. -/
theorem areIsocategorical_iff_exists_twistedGroup
    {G : Type v₁} {H : Type v₂} [Group G] [Finite G] [Group H] [Finite H] :
    AreIsocategorical ℂ G H ↔
      ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A)
        (twist : IsocategoricalTwist ℂ G A), Nonempty (H ≃* TwistedGroup twist) := by
  constructor
  · intro hGH
    obtain ⟨A, hA_norm, hA_comm, _, twist, _, _, _, _, hEq, _⟩ :=
      exists_isocategoricalTwist_mulEquiv_of_areIsocategorical hGH
    exact ⟨A, hA_norm, hA_comm, twist, hEq⟩
  · rintro ⟨A, _, _, twist, ⟨e⟩⟩
    have _ : NeZero (Nat.card A : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    exact (areIsocategorical_twistedGroup twist).trans (AreIsocategorical.of_mulEquiv ℂ e.symm)

end Classification

/-! ### Categorical rigidity and order-64 threshold -/

section CategoricalRigidity

/-- A group `G` is *categorically rigid* over a field `k` if every finite group `H`
isocategorical to `G` over `k` is isomorphic to `G`. -/
def IsCategoricallyRigid (k : Type u) [Field k] (G : Type v) [Group G] : Prop :=
  ∀ (H : Type v) [Group H] [Finite H], AreIsocategorical k G H → Nonempty (G ≃* H)

/-- Defining equation for `FDRep.IsCategoricallyRigid`. -/
theorem isCategoricallyRigid_def (k : Type u) [Field k] (G : Type v) [Group G] :
    IsCategoricallyRigid k G =
      ∀ (H : Type v) [Group H] [Finite H], AreIsocategorical k G H → Nonempty (G ≃* H) :=
  (rfl)

/-- Unfolding equivalence for `FDRep.IsCategoricallyRigid`. -/
@[simp, grind =]
theorem isCategoricallyRigid_iff (k : Type u) [Field k] (G : Type v) [Group G] :
    IsCategoricallyRigid k G ↔
      ∀ (H : Type v) [Group H] [Finite H], AreIsocategorical k G H → Nonempty (G ≃* H) :=
  Iff.rfl

/-- Universe-independent form of categorical rigidity: if `G : Type v₁` is categorically rigid
over `k` and `H : Type v₂` is any finite group in any universe isocategorical to `G` over `k`,
then `G` and `H` are isomorphic. -/
theorem nonempty_mulEquiv_of_isCategoricallyRigid
    {k : Type u} [Field k] {G : Type v₁} {H : Type v₂}
    [Group G] [Group H] [Finite H]
    (hG : IsCategoricallyRigid k G) (hGH : AreIsocategorical k G H) :
    Nonempty (G ≃* H) := by
  have _ : Small.{v₁} H := Small.mk' ((Finite.equivFin H).trans Equiv.ulift.symm)
  have _ : Finite (Shrink.{v₁} H) := Finite.of_equiv H (equivShrink H)
  let e : H ≃* Shrink.{v₁} H := (Shrink.mulEquiv (α := H)).symm
  obtain ⟨φ⟩ := hG (Shrink.{v₁} H) (hGH.trans (AreIsocategorical.of_mulEquiv k e))
  exact ⟨φ.trans e.symm⟩

/-- Categorical rigidity is invariant under group isomorphisms (across arbitrary universes). -/
theorem isCategoricallyRigid_congr {k : Type u} [Field k]
    {G₁ : Type v₁} {G₂ : Type v₂} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) :
    IsCategoricallyRigid k G₁ ↔ IsCategoricallyRigid k G₂ :=
  ⟨fun h₁ H _ _ h₂H ↦ by
    obtain ⟨φ⟩ := nonempty_mulEquiv_of_isCategoricallyRigid h₁
      ((AreIsocategorical.of_mulEquiv k e).trans h₂H)
    exact ⟨e.symm.trans φ⟩,
   fun h₂ H _ _ h₁H ↦ by
    obtain ⟨φ⟩ := nonempty_mulEquiv_of_isCategoricallyRigid h₂
      ((AreIsocategorical.of_mulEquiv k e.symm).trans h₁H)
    exact ⟨e.trans φ⟩⟩

/-- Every finite abelian group is categorically rigid over any algebraically closed field of
characteristic zero. -/
theorem isCategoricallyRigid_of_comm {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type v} [CommGroup G] [Finite G] : IsCategoricallyRigid k G :=
  fun _ _ _ hGH ↦ (areIsocategorical_iff_nonempty_mulEquiv_of_comm (k := k)).mp hGH

/-- Structural obstruction for non-rigid finite groups over `ℂ`: if `G` is not categorically rigid
over `ℂ`, then `G` admits a normal abelian 2-subgroup `A` with `16 ∣ Nat.card A`,
`4 ∣ Nat.card (G ⧸ A)`, `64 ∣ Nat.card G`, `Nat.card A = 2 ^ (2 * m)` (`1 ≤ m`), and a
nondegenerate alternating `G`-invariant bicharacter on `A →* ℂˣ`. -/
private theorem exists_obstruction_data_of_not_isCategoricallyRigid
    {G : Type v} [Group G] [Finite G] (hG : ¬ IsCategoricallyRigid ℂ G) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : IsMulCommutative A) (m : ℕ)
      (b_R : (A →* ℂˣ) → (A →* ℂˣ) → ℂˣ),
      1 ≤ m ∧ Nat.card A = 2 ^ (2 * m) ∧
      16 ∣ Nat.card A ∧ 4 ∣ Nat.card (G ⧸ A) ∧ 64 ∣ Nat.card G ∧
      CommGroup.IsAlternatingBicharacter b_R ∧
      CommGroup.IsNondegenerateBicharacter b_R ∧
      ∀ (g : G) (φ ψ : A →* ℂˣ),
        b_R (φ.comp (MulAut.conjNormal g).toMonoidHom)
          (ψ.comp (MulAut.conjNormal g).toMonoidHom) = b_R φ ψ := by
  rw [isCategoricallyRigid_iff] at hG
  push Not at hG
  obtain ⟨H, _, _, hGH, hne⟩ := hG
  obtain ⟨A, _, _, twist, hR_alt, hR_nd, hR_conj, hEG_obs, ⟨eHT⟩⟩ :=
    exists_unreduced_twist_of_areIsocategorical hGH
  obtain ⟨A₂, hA₂_norm, hA₂_comm, m, twist₂, hm_card, hR₂_alt, hR₂_nd, hR₂_conj, hobs₂, ⟨eTT₂⟩⟩ :=
    reduce_twist_to_twoGroup twist hR_alt hR_nd hR_conj hEG_obs
  let _ : CommGroup A₂ := commGroupOfIsMulCommutative
  have hnt : ¬ GroupCohomology.IsTwoCoboundary (quotConjActionHom A₂)
      (fun p q ↦ (twist₂.b p q)⁻¹) := by
    intro hcob
    obtain ⟨f, _, hf⟩ := GroupCohomology.isTwoCoboundary_iff.mp hcob.inv
    have hc : ∀ p q : G ⧸ A₂,
        twist₂.b p q = (f (p * q))⁻¹ * f p * quotConjAction A₂ p (f q) := fun p q ↦ by
      have h1 := hf p q; simp only [inv_inv] at h1; rw [h1]
      change f p * quotConjAction A₂ p (f q) * (f (p * q))⁻¹ =
        (f (p * q))⁻¹ * f p * quotConjAction A₂ p (f q)
      ac_rfl
    exact hne.false
      ((twistedGroupMulEquivOfCoboundary twist₂ f hc).symm.trans (eHT.trans eTT₂).symm)
  obtain ⟨h16, h4, h64_prod⟩ :=
    GroupCohomology.sixty_four_dvd_of_nontrivial_obstruction ⟨2 * m, hm_card⟩ hR₂_nd hobs₂ hnt
  have hlag : Nat.card A₂ * Nat.card (G ⧸ A₂) = Nat.card G := by
    rw [mul_comm, ← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0, mul_zero, pow_zero] at hm_card; rw [hm_card] at h16; omega
  exact ⟨A₂, hA₂_norm, hA₂_comm, m, fun φ ψ ↦ twist₂.α φ ψ * (twist₂.α ψ φ)⁻¹,
    hm_pos, hm_card, h16, h4, hlag ▸ h64_prod, hR₂_alt, hR₂_nd, hR₂_conj⟩

/-- **Etingof–Gelaki structural criterion for non-rigidity**: if a finite group `G` is not
categorically rigid over `ℂ`, then `G` contains a nontrivial normal abelian 2-subgroup `A` of
square order `Nat.card A = 2 ^ (2 * m)` (`1 ≤ m`) equipped with a nondegenerate alternating
`G`-invariant bicharacter `b_R` on `A →* ℂˣ` and an explicit skew-symmetric `G`-equivariant
isomorphism `R : (A →* ℂˣ) ≃* A` corresponding to `b_R` via Pontryagin biduality
(`ψ (R φ) = b_R φ ψ`). -/
theorem exists_normal_abelian_twoGroup_skewSymmIso_of_not_isCategoricallyRigid
    {G : Type v} [Group G] [Finite G] (hG : ¬ IsCategoricallyRigid ℂ G) :
    ∃ (A : Subgroup G) (_ : A.Normal) (_ : ∀ a b : A, a * b = b * a) (m : ℕ),
      1 ≤ m ∧ Nat.card A = 2 ^ (2 * m) ∧
      ∃ (b_R : (A →* ℂˣ) → (A →* ℂˣ) → ℂˣ) (R : (A →* ℂˣ) ≃* A),
        CommGroup.IsAlternatingBicharacter b_R ∧
        CommGroup.IsNondegenerateBicharacter b_R ∧
        (∀ (g : G) (φ ψ : A →* ℂˣ),
          b_R (φ.comp (MulAut.conjNormal g).toMonoidHom)
            (ψ.comp (MulAut.conjNormal g).toMonoidHom) = b_R φ ψ) ∧
        (∀ φ ψ : A →* ℂˣ, ψ (R φ) = b_R φ ψ) ∧
        (∀ φ : A →* ℂˣ, φ (R φ) = 1) ∧
        (∀ φ ψ : A →* ℂˣ, ψ (R φ) = (φ (R ψ))⁻¹) ∧
        (∀ (g : G) (φ : A →* ℂˣ),
          R (φ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) = MulAut.conjNormal g (R φ)) := by
  obtain ⟨A, hA_norm, hA_comm, m, b_R, hm_pos, hm_card, _, _, _, hR_alt, hR_nd, hR_conj⟩ :=
    exists_obstruction_data_of_not_isCategoricallyRigid hG
  let _ : CommGroup A := commGroupOfIsMulCommutative
  have _ : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let η (φ : A →* ℂˣ) : (A →* ℂˣ) →* ℂˣ :=
    { toFun := fun ψ ↦ b_R φ ψ
      map_one' := hR_alt.map_one_right φ
      map_mul' := hR_alt.map_mul_right φ }
  let Rhom : (A →* ℂˣ) →* A :=
    { toFun := fun φ ↦ CommGroup.monoidHomMonoidHomEquiv A ℂ (η φ)
      map_one' := (CommGroup.forall_apply_eq_apply_iff A (M := ℂ)).mp fun ψ ↦ by
        rw [CommGroup.apply_monoidHomMonoidHomEquiv, map_one]; exact hR_alt.map_one_left ψ
      map_mul' := fun φ₁ φ₂ ↦ (CommGroup.forall_apply_eq_apply_iff A (M := ℂ)).mp fun ψ ↦ by
        simp only [map_mul, CommGroup.apply_monoidHomMonoidHomEquiv]
        exact hR_alt.map_mul_left φ₁ φ₂ ψ }
  have hRhom_eval : ∀ φ ψ : A →* ℂˣ, ψ (Rhom φ) = b_R φ ψ := fun φ ψ ↦
    CommGroup.apply_monoidHomMonoidHomEquiv ℂ ψ (η φ)
  have hRhom_inj : Function.Injective Rhom := by
    rw [injective_iff_map_eq_one]
    intro φ hφ
    exact (CommGroup.isNondegenerateBicharacter_iff.mp hR_nd) φ fun ψ ↦ by
      rw [← hRhom_eval, hφ, map_one]
  have hRhom_bij : Function.Bijective Rhom := by
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype (A →* ℂˣ) := Fintype.ofFinite (A →* ℂˣ)
    refine (Fintype.bijective_iff_injective_and_card Rhom).mpr ⟨hRhom_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ
  let R : (A →* ℂˣ) ≃* A := MulEquiv.ofBijective Rhom hRhom_bij
  have hR_eval : ∀ φ ψ : A →* ℂˣ, ψ (R φ) = b_R φ ψ := hRhom_eval
  refine ⟨A, hA_norm, fun a b ↦ mul_comm' a b, m, hm_pos, hm_card, b_R, R,
    hR_alt, hR_nd, hR_conj, hR_eval,
    fun φ ↦ (hR_eval φ φ).trans (hR_alt.diag φ),
    fun φ ψ ↦ by rw [hR_eval, hR_eval, hR_alt.skew],
    fun g φ ↦ (CommGroup.forall_apply_eq_apply_iff A (M := ℂ)).mp fun ψ ↦ ?_⟩
  rw [hR_eval]
  have hcomp : ψ (MulAut.conjNormal g (R φ)) =
      (ψ.comp (MulAut.conjNormal g).toMonoidHom) (R φ) := rfl
  rw [hcomp, hR_eval]
  have hinv_id :
      (ψ.comp (MulAut.conjNormal g).toMonoidHom).comp (MulAut.conjNormal g⁻¹).toMonoidHom = ψ :=
    MonoidHom.ext fun a ↦ congrArg ψ (Subtype.ext (by
      change g * (g⁻¹ * a.1 * (g⁻¹)⁻¹) * g⁻¹ = a.1; group))
  calc b_R (φ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) ψ
      = b_R (φ.comp (MulAut.conjNormal g⁻¹).toMonoidHom)
          ((ψ.comp (MulAut.conjNormal g).toMonoidHom).comp (MulAut.conjNormal g⁻¹).toMonoidHom) :=
        by rw [hinv_id]
    _ = b_R φ (ψ.comp (MulAut.conjNormal g).toMonoidHom) :=
        hR_conj g⁻¹ φ (ψ.comp (MulAut.conjNormal g).toMonoidHom)

/-- **Order-64 divisibility theorem**: if a finite group `G` is not categorically rigid over `ℂ`,
then `64 ∣ Nat.card G`. -/
theorem sixty_four_dvd_card_of_not_isCategoricallyRigid
    {G : Type v} [Group G] [Finite G] (hG : ¬ IsCategoricallyRigid ℂ G) :
    64 ∣ Nat.card G :=
  let ⟨_, _, _, _, _, _, _, _, _, h64, _, _, _⟩ :=
    exists_obstruction_data_of_not_isCategoricallyRigid hG
  h64

/-- Every finite group of order strictly less than `64` is categorically rigid over `ℂ`. -/
theorem isCategoricallyRigid_of_card_lt_sixtyFour
    {G : Type v} [Group G] [Finite G] (hcard : Nat.card G < 64) :
    IsCategoricallyRigid ℂ G := by
  by_contra h
  exact absurd (Nat.le_of_dvd Nat.card_pos (sixty_four_dvd_card_of_not_isCategoricallyRigid h))
    (not_le.mpr hcard)

/-- Every finite group of odd order is categorically rigid over `ℂ`. -/
theorem isCategoricallyRigid_of_odd_card
    {G : Type v} [Group G] [Finite G] (hodd : Odd (Nat.card G)) :
    IsCategoricallyRigid ℂ G := by
  by_contra h
  have h64 := sixty_four_dvd_card_of_not_isCategoricallyRigid h
  rcases hodd with ⟨k, hk⟩
  omega

/-- Every finite group of order `2 * (2 * k + 1)` is categorically rigid over `ℂ`. -/
theorem isCategoricallyRigid_of_card_eq_two_mul_odd
    {G : Type v} [Group G] [Finite G] {k : ℕ} (hcard : Nat.card G = 2 * (2 * k + 1)) :
    IsCategoricallyRigid ℂ G := by
  by_contra h
  have h64 := sixty_four_dvd_card_of_not_isCategoricallyRigid h
  omega

/-- Every finite simple group is categorically rigid over `ℂ`. -/
theorem isCategoricallyRigid_of_isSimpleGroup
    {G : Type v} [Group G] [Finite G] [IsSimpleGroup G] :
    IsCategoricallyRigid ℂ G := by
  by_contra h
  obtain ⟨A, _, _, _, _, _, _, h16, h4, _, _, _, _⟩ :=
    exists_obstruction_data_of_not_isCategoricallyRigid h
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal A with rfl | rfl
  · rw [Subgroup.card_bot] at h16; omega
  · have htop : Nat.card (G ⧸ (⊤ : Subgroup G)) = 1 := by
      rw [← Subgroup.index_eq_card, Subgroup.index_top]
    rw [htop] at h4; omega

/-! ### Nontrivial non-vacuity witnesses -/

/-- Non-vacuity witness: `Multiplicative (ZMod 2)` is a nontrivial categorically rigid group
over `ℂ`. -/
theorem isCategoricallyRigid_multiplicativeZModTwo :
    Nontrivial (Multiplicative (ZMod 2)) ∧ IsCategoricallyRigid ℂ (Multiplicative (ZMod 2)) :=
  ⟨inferInstance, isCategoricallyRigid_of_card_lt_sixtyFour (by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 2]; omega)⟩

/-- Non-vacuity witness: the non-abelian symmetric group `Equiv.Perm (Fin 3)` is a nontrivial
categorically rigid group over `ℂ`. -/
theorem isCategoricallyRigid_permFinThree :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ IsCategoricallyRigid ℂ (Equiv.Perm (Fin 3)) :=
  ⟨inferInstance, isCategoricallyRigid_of_card_lt_sixtyFour (by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide)⟩

end CategoricalRigidity

end FDRep
