module

public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Descent

/-!
# Functoriality, Quotient Towers, and Galois Descent for Affine Invariant Quotients

Building on `TauCeti.AlgebraicGeometry.Quotient.Affine` and
`TauCeti.AlgebraicGeometry.Quotient.FiniteGroup`, this module develops equivariant functoriality,
submonoid and normal-subgroup quotient towers, arbitrary invariant-submonoid localization
pullbacks, geometric Galois descent of affine schemes and morphisms, and concrete `[Nontrivial]`
positive/negative witnesses over `ℚ`.

## Main declarations

* `PaperLib.AffineInvariantQuotient.fixedSubringMap`, `PaperLib.AffineInvariantQuotient.map`,
  `PaperLib.AffineInvariantQuotient.congr`: equivariant functoriality of affine quotients.
* `PaperLib.AffineInvariantQuotient.submonoidTransition`,
  `PaperLib.AffineInvariantQuotient.submonoidMap`,
  `PaperLib.AffineInvariantQuotient.subgroupTransition`,
  `PaperLib.AffineInvariantQuotient.subgroupMap`: submonoid and subgroup quotient towers.
* `PaperLib.AffineInvariantQuotient.affineHomEquiv`,
  `PaperLib.AffineInvariantQuotient.homEquivOfFinite`,
  `PaperLib.AffineInvariantQuotient.isPullback_localization`,
  `PaperLib.AffineInvariantQuotient.quotientGroupMulSemiringAction`,
  `PaperLib.AffineInvariantQuotient.iteratedFixedSubringEquiv`,
  `PaperLib.AffineInvariantQuotient.normalQuotientIso`: universal Hom equivalences, localization
  pullbacks, and two-step normal subgroup quotients.
* `PaperLib.MulSemiringAction.specFixedPointsPullbackIso`,
  `PaperLib.MulSemiringAction.equivariantAlgHomEquiv`,
  `PaperLib.MulSemiringAction.existsUnique_specMap_fixedPoints`,
  `PaperLib.MulSemiringAction.equivariantSpecHomEquiv`,
  `PaperLib.MulSemiringAction.equivariantSpecIsoEquiv`: affine Galois descent.
* `PaperLib.AffineInvariantQuotient.swapRatProdMulSemiringAction`,
  `PaperLib.AffineInvariantQuotient.isIso_actionMap_ratProd`,
  `PaperLib.AffineInvariantQuotient.isPullback_spec_polynomial_ratProd`,
  `PaperLib.AffineInvariantQuotient.span_range_smul_sub_polynomialRat_eq`,
  `PaperLib.AffineInvariantQuotient.span_range_smul_sub_polynomialRat_ne_top`,
  `PaperLib.AffineInvariantQuotient.not_isIso_actionMap_polynomialRat`: `[Nontrivial]` witnesses
  (reusing `PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction` and
  `PaperLib.AlgebraicGeometry.nontrivial_Spec_polynomial_rat`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace PaperLib.Polynomial
/-- Coefficientwise action of `G` on `Polynomial B` distributes over `B`-scalar multiplication. -/
scoped instance instSMulDistribClass (G B : Type*) [Monoid G] [Semiring B]
    [MulSemiringAction G B] : SMulDistribClass G B (_root_.Polynomial B) where
  smul_distrib_smul g b p := by ext n; simp [smul_mul']
end PaperLib.Polynomial

open scoped PaperLib.Polynomial

namespace PaperLib.AffineInvariantQuotient
open TauCeti.AffineInvariantQuotient
universe u v

private noncomputable def specIsoOfRingEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Spec (.of S) ≅ Spec (.of R) where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id (.of S)]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; exact e.apply_symm_apply
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id (.of R)]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; exact e.symm_apply_apply

/-! ### 1. Equivariant functoriality and submonoid/subgroup quotient towers -/

section Functoriality
variable {A : Type u} {G : Type v} [CommRing A] [Monoid G] [MulSemiringAction G A]

section Pair
variable {B : Type u} [CommRing B] [MulSemiringAction G B]

/-- Ring homomorphism `A^G →+* B^G` induced by a `G`-equivariant ring homomorphism `φ : A →+* B`. -/
def fixedSubringMap (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    FixedPoints.subring A G →+* FixedPoints.subring B G :=
  (φ.comp (FixedPoints.subring A G).subtype).codRestrict (FixedPoints.subring B G) fun x g ↦
    (hφ g x.1).symm.trans (congrArg φ (x.2 g))

/-- Unfolding lemma for `fixedSubringMap`. -/
theorem fixedSubringMap_def (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    fixedSubringMap φ hφ = (φ.comp (FixedPoints.subring A G).subtype).codRestrict
      (FixedPoints.subring B G) (fun x g ↦ (hφ g x.1).symm.trans (congrArg φ (x.2 g))) := (rfl)

/-- Underlying value of `fixedSubringMap φ hφ x` in `B` is `φ x`. -/
@[simp, grind =] theorem coe_fixedSubringMap_apply (φ : A →+* B)
    (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) (x : FixedPoints.subring A G) :
    (fixedSubringMap φ hφ x : B) = φ x := (rfl)

/-- Compatibility of `fixedSubringMap` with the fixed-subring inclusions. -/
@[simp] theorem subtype_comp_fixedSubringMap (φ : A →+* B)
    (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    (FixedPoints.subring B G).subtype.comp (fixedSubringMap φ hφ) =
      φ.comp (FixedPoints.subring A G).subtype := by ext x; rfl

/-- Composition of `G`-equivariant ring homomorphisms induces composition on fixed subrings. -/
theorem fixedSubringMap_comp {C : Type u} [CommRing C] [MulSemiringAction G C]
    (ψ : B →+* C) (hψ : ∀ (g : G) (b : B), ψ (g • b) = g • ψ b)
    (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a)
    (hψφ : ∀ (g : G) (a : A), (ψ.comp φ) (g • a) = g • (ψ.comp φ) a :=
      fun g a ↦ by rw [RingHom.comp_apply, hφ, hψ, RingHom.comp_apply]) :
    fixedSubringMap (ψ.comp φ) hψφ = (fixedSubringMap ψ hψ).comp (fixedSubringMap φ hφ) := by
  ext x; rfl

/-- The inverse of a `G`-equivariant ring equivalence `e : A ≃+* B` is `G`-equivariant. -/
theorem symm_apply_smul_of_equivariant (e : A ≃+* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) (g : G) (b : B) : e.symm (g • b) = g • e.symm b :=
  e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])

/-- Contravariant functoriality of `quotient` along a `G`-equivariant ring map `φ : A →+* B`. -/
noncomputable def map (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    quotient B G ⟶ quotient A G := Spec.map (CommRingCat.ofHom (fixedSubringMap φ hφ))

/-- Unfolding lemma for `map`. -/
theorem map_def (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    map φ hφ = Spec.map (CommRingCat.ofHom (fixedSubringMap φ hφ)) := (rfl)

/-- `Spec.preimage` of `map φ hφ` is `CommRingCat.ofHom (fixedSubringMap φ hφ)`. -/
@[simp] theorem preimage_map (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    Spec.preimage (map φ hφ) = CommRingCat.ofHom (fixedSubringMap φ hφ) := by
  rw [map_def, Spec.preimage_map]

/-- `map φ hφ` intertwines the quotient projections with `Spec.map (CommRingCat.ofHom φ)`. -/
@[reassoc (attr := simp)] theorem projection_map (φ : A →+* B)
    (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a) :
    projection B G ≫ map φ hφ = Spec.map (CommRingCat.ofHom φ) ≫ projection A G := by
  rw [projection_def, projection_def, map_def]
  change Spec.map (CommRingCat.ofHom (FixedPoints.subring B G).subtype) ≫ _ =
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (FixedPoints.subring A G).subtype)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    subtype_comp_fixedSubringMap]

/-- Contravariant composition law for `map` along `G`-equivariant ring homomorphisms. -/
theorem map_comp {C : Type u} [CommRing C] [MulSemiringAction G C]
    (ψ : B →+* C) (hψ : ∀ (g : G) (b : B), ψ (g • b) = g • ψ b)
    (φ : A →+* B) (hφ : ∀ (g : G) (a : A), φ (g • a) = g • φ a)
    (hψφ : ∀ (g : G) (a : A), (ψ.comp φ) (g • a) = g • (ψ.comp φ) a :=
      fun g a ↦ by rw [RingHom.comp_apply, hφ, hψ, RingHom.comp_apply]) :
    map (ψ.comp φ) hψφ = map ψ hψ ≫ map φ hφ := by
  rw [map_def, map_def, map_def, fixedSubringMap_comp ψ hψ φ hφ hψφ, CommRingCat.ofHom_comp,
    Spec.map_comp]
end Pair

/-- `fixedSubringMap` of the identity ring homomorphism is the identity on `A^G`. -/
@[simp] theorem fixedSubringMap_id :
    fixedSubringMap (G := G) (RingHom.id A) (fun g a ↦ by rw [RingHom.id_apply, RingHom.id_apply]) =
      RingHom.id (FixedPoints.subring A G) := by ext x; rfl

/-- `map` of the identity ring homomorphism is the identity on `quotient A G`. -/
@[simp] theorem map_id :
    map (G := G) (RingHom.id A) (fun g a ↦ by rw [RingHom.id_apply, RingHom.id_apply]) =
      𝟙 (quotient A G) := by
  rw [map_def, fixedSubringMap_id]; exact Spec.map_id (.of (FixedPoints.subring A G))

section Equiv
variable {B : Type u} [CommRing B] [MulSemiringAction G B]

/-- Isomorphism `quotient B G ≅ quotient A G` induced by a `G`-equivariant `e : A ≃+* B`. -/
noncomputable def congr (e : A ≃+* B) (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    quotient B G ≅ quotient A G where
  hom := map e.toRingHom he
  inv := map e.symm.toRingHom (symm_apply_smul_of_equivariant e he)
  hom_inv_id := by
    rw [← map_comp e.toRingHom he e.symm.toRingHom (symm_apply_smul_of_equivariant e he)]
    convert map_id (A := B) (G := G); ext b; exact e.apply_symm_apply b
  inv_hom_id := by
    rw [← map_comp e.symm.toRingHom (symm_apply_smul_of_equivariant e he) e.toRingHom he]
    convert map_id (A := A) (G := G); ext a; exact e.symm_apply_apply a

/-- Forward morphism of `congr e he` is `map e.toRingHom he`. -/
theorem congr_hom (e : A ≃+* B) (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    (congr e he).hom = map e.toRingHom he := (rfl)

/-- Inverse morphism of `congr e he` is `map` of `e.symm`. -/
theorem congr_inv (e : A ≃+* B) (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    (congr e he).inv = map e.symm.toRingHom (symm_apply_smul_of_equivariant e he) := (rfl)

/-- Naturality of `projection` with respect to `(congr e he).hom`. -/
@[reassoc (attr := simp)] theorem projection_congr_hom (e : A ≃+* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    projection B G ≫ (congr e he).hom = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ projection A G :=
  projection_map e.toRingHom he

/-- Naturality of `projection` with respect to `(congr e he).inv`. -/
@[reassoc (attr := simp)] theorem projection_congr_inv (e : A ≃+* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    projection A G ≫ (congr e he).inv =
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ projection B G :=
  projection_map e.symm.toRingHom (symm_apply_smul_of_equivariant e he)

/-- Inverting `congr e he` equals `congr` of `e.symm`. -/
@[simp] theorem congr_symm (e : A ≃+* B) (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    (congr e he).symm = congr e.symm (symm_apply_smul_of_equivariant e he) := by ext1; rfl

/-- Contravariant transitivity of `congr` along `G`-equivariant ring equivalences. -/
theorem congr_trans {C : Type u} [CommRing C] [MulSemiringAction G C]
    (e₁ : A ≃+* B) (he₁ : ∀ (g : G) (a : A), e₁ (g • a) = g • e₁ a)
    (e₂ : B ≃+* C) (he₂ : ∀ (g : G) (b : B), e₂ (g • b) = g • e₂ b)
    (he₁₂ : ∀ (g : G) (a : A), (e₁.trans e₂) (g • a) = g • (e₁.trans e₂) a :=
      fun g a ↦ by simp [he₁, he₂]) :
    congr (e₁.trans e₂) he₁₂ = congr e₂ he₂ ≪≫ congr e₁ he₁ := by
  ext1; exact map_comp e₂.toRingHom he₂ e₁.toRingHom he₁ he₁₂
end Equiv

/-- `congr` of the reflexive ring equivalence is `Iso.refl (quotient A G)`. -/
@[simp] theorem congr_refl :
    congr (RingEquiv.refl A) (fun (_ : G) (_ : A) ↦ rfl) = Iso.refl (quotient A G) := by
  ext1; exact map_id
end Functoriality

section Tower
variable (A : Type u) {G : Type v} [CommRing A] [Monoid G] [MulSemiringAction G A]

/-- Larger submonoids have smaller fixed subrings: if `S ≤ T`, then `A^T ≤ A^S`. -/
theorem fixedSubring_antitone {S T : Submonoid G} (hST : S ≤ T) :
    FixedPoints.subring A T ≤ FixedPoints.subring A S := fun _ hx s ↦ hx ⟨s.1, hST s.2⟩

/-- Every `G`-invariant element of `A` is invariant under every submonoid `S` of `G`. -/
theorem fixedSubring_le_submonoid (S : Submonoid G) :
    FixedPoints.subring A G ≤ FixedPoints.subring A S := fun _ hx s ↦ hx s.1

/-- Transition morphism `quotient A S ⟶ quotient A T` induced by `S ≤ T`. -/
noncomputable def submonoidTransition {S T : Submonoid G} (hST : S ≤ T) :
    quotient A S ⟶ quotient A T :=
  Spec.map (CommRingCat.ofHom (Subring.inclusion (fixedSubring_antitone A hST)))

/-- Unfolding lemma for `submonoidTransition`. -/
theorem submonoidTransition_def {S T : Submonoid G} (hST : S ≤ T) : submonoidTransition A hST =
    Spec.map (CommRingCat.ofHom (Subring.inclusion (fixedSubring_antitone A hST))) := (rfl)

/-- Compatibility of `submonoidTransition` with quotient projections. -/
@[reassoc (attr := simp)] theorem projection_submonoidTransition {S T : Submonoid G} (hST : S ≤ T) :
    projection A S ≫ submonoidTransition A hST = projection A T := by
  rw [projection_def, projection_def, submonoidTransition_def]
  change Spec.map (CommRingCat.ofHom (FixedPoints.subring A S).subtype) ≫ _ =
    Spec.map (CommRingCat.ofHom (FixedPoints.subring A T).subtype)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

/-- Reflexivity of submonoid quotient transition morphisms. -/
@[simp] theorem submonoidTransition_refl (S : Submonoid G) :
    submonoidTransition A (le_refl S) = 𝟙 (quotient A S) := by
  rw [submonoidTransition_def]; convert Spec.map_id (.of (FixedPoints.subring A S)); ext x; rfl

/-- Transitivity of submonoid quotient transition morphisms. -/
@[reassoc (attr := simp)] theorem submonoidTransition_trans {S T U : Submonoid G}
    (hST : S ≤ T) (hTU : T ≤ U) : submonoidTransition A hST ≫ submonoidTransition A hTU =
      submonoidTransition A (hST.trans hTU) := by
  rw [submonoidTransition_def, submonoidTransition_def, submonoidTransition_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]; rfl

/-- Canonical tower morphism `quotient A S ⟶ quotient A G` for a submonoid `S` of `G`. -/
noncomputable def submonoidMap (S : Submonoid G) : quotient A S ⟶ quotient A G :=
  Spec.map (CommRingCat.ofHom (Subring.inclusion (fixedSubring_le_submonoid A S)))

/-- Unfolding lemma for `submonoidMap`. -/
theorem submonoidMap_def (S : Submonoid G) : submonoidMap A S =
    Spec.map (CommRingCat.ofHom (Subring.inclusion (fixedSubring_le_submonoid A S))) := (rfl)

/-- Compatibility of `submonoidMap` with quotient projections. -/
@[reassoc (attr := simp)] theorem projection_submonoidMap (S : Submonoid G) :
    projection A S ≫ submonoidMap A S = projection A G := by
  rw [projection_def, projection_def, submonoidMap_def]
  change Spec.map (CommRingCat.ofHom (FixedPoints.subring A S).subtype) ≫ _ =
    Spec.map (CommRingCat.ofHom (FixedPoints.subring A G).subtype)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

/-- Compatibility of `submonoidTransition` with `submonoidMap`. -/
@[reassoc (attr := simp)] theorem submonoidTransition_submonoidMap {S T : Submonoid G}
    (hST : S ≤ T) : submonoidTransition A hST ≫ submonoidMap A T = submonoidMap A S := by
  rw [submonoidTransition_def, submonoidMap_def, submonoidMap_def, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]; rfl
end Tower

section SubgroupTower
variable (A : Type u) {G : Type v} [CommRing A] [Group G] [MulSemiringAction G A]
/-- Transition morphism `quotient A H ⟶ quotient A K` induced by a subgroup inclusion `H ≤ K`. -/
noncomputable def subgroupTransition {H K : Subgroup G} (hHK : H ≤ K) :
    quotient A H ⟶ quotient A K := submonoidTransition A (Subgroup.toSubmonoid_le.mpr hHK)

/-- Unfolding lemma for `subgroupTransition`. -/
theorem subgroupTransition_def {H K : Subgroup G} (hHK : H ≤ K) :
    subgroupTransition A hHK = submonoidTransition A (Subgroup.toSubmonoid_le.mpr hHK) := (rfl)

/-- Compatibility of `subgroupTransition` with quotient projections. -/
@[reassoc (attr := simp)] theorem projection_subgroupTransition {H K : Subgroup G} (hHK : H ≤ K) :
    projection A H ≫ subgroupTransition A hHK = projection A K :=
  projection_submonoidTransition A (Subgroup.toSubmonoid_le.mpr hHK)

/-- Reflexivity of subgroup quotient transition morphisms. -/
@[simp] theorem subgroupTransition_refl (H : Subgroup G) :
    subgroupTransition A (le_refl H) = 𝟙 (quotient A H) := submonoidTransition_refl A H.toSubmonoid

/-- Transitivity of subgroup quotient transition morphisms. -/
@[reassoc (attr := simp)] theorem subgroupTransition_trans {H K L : Subgroup G}
    (hHK : H ≤ K) (hKL : K ≤ L) :
    subgroupTransition A hHK ≫ subgroupTransition A hKL = subgroupTransition A (hHK.trans hKL) :=
  submonoidTransition_trans A (Subgroup.toSubmonoid_le.mpr hHK) (Subgroup.toSubmonoid_le.mpr hKL)

/-- Canonical tower morphism `quotient A H ⟶ quotient A G` for a subgroup `H` of `G`. -/
noncomputable def subgroupMap (H : Subgroup G) : quotient A H ⟶ quotient A G :=
  submonoidMap A H.toSubmonoid

/-- Unfolding lemma for `subgroupMap`. -/
theorem subgroupMap_def (H : Subgroup G) : subgroupMap A H = submonoidMap A H.toSubmonoid := (rfl)

/-- Compatibility of `subgroupMap` with quotient projections. -/
@[reassoc (attr := simp)] theorem projection_subgroupMap (H : Subgroup G) :
    projection A H ≫ subgroupMap A H = projection A G := projection_submonoidMap A H.toSubmonoid

/-- Compatibility of `subgroupTransition` with `subgroupMap`. -/
@[reassoc (attr := simp)] theorem subgroupTransition_subgroupMap {H K : Subgroup G} (hHK : H ≤ K) :
    subgroupTransition A hHK ≫ subgroupMap A K = subgroupMap A H :=
  submonoidTransition_submonoidMap A (Subgroup.toSubmonoid_le.mpr hHK)
end SubgroupTower

/-! ### 2. Universal Hom equivalences, localization pullbacks, and normal subgroup factorizations -/

section HomEquiv
/-- Morphisms `quotient A G ⟶ Y` into affine `Y` correspond to `G`-invariant `Spec A ⟶ Y`. -/
noncomputable def affineHomEquiv (A : Type u) (G : Type v) [CommRing A] [Monoid G]
    [MulSemiringAction G A] (Y : Scheme.{u}) [IsAffine Y] :
    (quotient A G ⟶ Y) ≃ {f : Spec (.of A) ⟶ Y // ∀ g : G, specComap A G g ≫ f = f} :=
  ⟨fun h ↦ ⟨projection A G ≫ h, fun g ↦ by simp⟩, fun f ↦ desc f.1 f.2, desc_projection,
    fun f ↦ Subtype.ext (projection_desc f.1 f.2)⟩

/-- Unfolding lemma for `affineHomEquiv`. -/
theorem affineHomEquiv_def (A : Type u) (G : Type v) [CommRing A] [Monoid G]
    [MulSemiringAction G A] (Y : Scheme.{u}) [IsAffine Y] : affineHomEquiv A G Y =
      { toFun := fun h ↦ ⟨projection A G ≫ h, fun g ↦ by simp⟩, invFun := fun f ↦ desc f.1 f.2,
        left_inv := desc_projection, right_inv := fun f ↦ Subtype.ext (projection_desc f.1 f.2) } :=
  (rfl)

/-- Underlying morphism of `affineHomEquiv A G Y h` is `projection A G ≫ h`. -/
@[simp, grind =] theorem affineHomEquiv_apply_coe {A : Type u} {G : Type v} [CommRing A] [Monoid G]
    [MulSemiringAction G A] {Y : Scheme.{u}} [IsAffine Y] (h : quotient A G ⟶ Y) :
    ((affineHomEquiv A G Y h) : Spec (.of A) ⟶ Y) = projection A G ≫ h := (rfl)

/-- Inverse of `affineHomEquiv` is given by `desc`. -/
@[simp, grind =] theorem affineHomEquiv_symm_apply {A : Type u} {G : Type v} [CommRing A] [Monoid G]
    [MulSemiringAction G A] {Y : Scheme.{u}} [IsAffine Y]
    (f : {f : Spec (.of A) ⟶ Y // ∀ g : G, specComap A G g ≫ f = f}) :
    (affineHomEquiv A G Y).symm f = desc f.1 f.2 := (rfl)

/-- For finite `G`, morphisms `quotient A G ⟶ X` correspond to `G`-invariant `Spec A ⟶ X`. -/
noncomputable def homEquivOfFinite (A : Type u) (G : Type v) [CommRing A] [Group G]
    [MulSemiringAction G A] [Finite G] (X : Scheme.{u}) :
    (quotient A G ⟶ X) ≃ {f : Spec (.of A) ⟶ X // ∀ g : G, specComap A G g ≫ f = f} :=
  ⟨fun h ↦ ⟨projection A G ≫ h, fun g ↦ by simp⟩, fun f ↦ descOfFinite f.1 f.2,
    descOfFinite_projection, fun f ↦ Subtype.ext (projection_descOfFinite f.1 f.2)⟩

/-- Unfolding lemma for `homEquivOfFinite`. -/
theorem homEquivOfFinite_def (A : Type u) (G : Type v) [CommRing A] [Group G]
    [MulSemiringAction G A] [Finite G] (X : Scheme.{u}) : homEquivOfFinite A G X =
      { toFun := fun h ↦ ⟨projection A G ≫ h, fun g ↦ by simp⟩,
        invFun := fun f ↦ descOfFinite f.1 f.2, left_inv := descOfFinite_projection,
        right_inv := fun f ↦ Subtype.ext (projection_descOfFinite f.1 f.2) } := (rfl)

/-- Underlying morphism of `homEquivOfFinite A G X h` is `projection A G ≫ h`. -/
@[simp, grind =] theorem homEquivOfFinite_apply_coe {A : Type u} {G : Type v} [CommRing A] [Group G]
    [MulSemiringAction G A] [Finite G] {X : Scheme.{u}} (h : quotient A G ⟶ X) :
    ((homEquivOfFinite A G X h) : Spec (.of A) ⟶ X) = projection A G ≫ h := (rfl)

/-- Inverse of `homEquivOfFinite` is given by `descOfFinite`. -/
@[simp, grind =] theorem homEquivOfFinite_symm_apply {A : Type u} {G : Type v} [CommRing A]
    [Group G] [MulSemiringAction G A] [Finite G] {X : Scheme.{u}}
    (f : {f : Spec (.of A) ⟶ X // ∀ g : G, specComap A G g ≫ f = f}) :
    (homEquivOfFinite A G X).symm f = descOfFinite f.1 f.2 := (rfl)
end HomEquiv
section LocalizationPullback
variable {A : Type u} {G : Type v} [CommRing A] [Group G] [MulSemiringAction G A]
/-- For any group `G` and submonoid `M ≤ A^G`, `Spec (M⁻¹A) ⟶ Spec A` is `G`-equivariant. -/
@[reassoc] theorem specComap_comp_specAlgebraMap_localization
    (M : Submonoid (FixedPoints.subring A G)) (g : G) :
    specComap (Localization (Algebra.algebraMapSubmonoid A M)) G g ≫
        Spec.algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) =
      Spec.algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) ≫ specComap A G g := by
  rw [specComap_def, specComap_def, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; ext a; exact TauCeti.FixedPoints.smul_algebraMap_localization M g a

variable (G) [Finite G] in
/-- **Localization base-change of the affine invariant quotient.** For finite `G` and `M ≤ A^G`,
forming the quotient commutes with localization at `M`. -/
theorem isPullback_localization (M : Submonoid (FixedPoints.subring A G)) :
    IsPullback (Spec.algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)))
      (projection (Localization (Algebra.algebraMapSubmonoid A M)) G) (projection A G)
      (Spec.algebraMap (FixedPoints.subring A G)
        (FixedPoints.subring (Localization (Algebra.algebraMapSubmonoid A M)) G)) := by
  have : IsLocalization (M.map (algebraMap (FixedPoints.subring A G) A))
      (Localization (Algebra.algebraMapSubmonoid A M)) := Localization.isLocalization
  rw [projection_def, projection_def]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ <| CommRingCat.isPushout_of_isLocalization
    (algebraMap (FixedPoints.subring A G) A)
    (algebraMap (FixedPoints.subring (Localization (Algebra.algebraMapSubmonoid A M)) G)
      (Localization (Algebra.algebraMapSubmonoid A M))) rfl M
end LocalizationPullback
section NormalSubgroupTower
variable (A : Type u) {G : Type v} [CommRing A] [Group G] [MulSemiringAction G A]
  (N : Subgroup G) [hN : N.Normal]
/-- Quotient `MulSemiringAction` of `G ⧸ N` on `A^N` constructed via `QuotientGroup.lift`. -/
@[instance_reducible]
def quotientGroupMulSemiringAction : MulSemiringAction (G ⧸ N) (FixedPoints.subring A N) :=
  MulSemiringAction.compHom (FixedPoints.subring A N) <| QuotientGroup.lift N
    { toFun := fun g ↦ ((MulSemiringAction.toRingHom G A g).comp
          (FixedPoints.subring A N).subtype).codRestrict (FixedPoints.subring A N) fun x n ↦ by
        change n.1 • (g • x.1) = g • x.1
        calc n.1 • (g • x.1) = (g * (g⁻¹ * n.1 * g)) • x.1 := by rw [← mul_smul]; group
          _ = g • ((⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩ : N) • x.1) := mul_smul _ _ _
          _ = g • x.1 := congrArg (g • ·) (x.2 _)
      map_one' := by ext x; exact one_smul G x.1
      map_mul' := fun g₁ g₂ ↦ by ext x; exact mul_smul g₁ g₂ x.1 }
    fun n hn ↦ by ext x; exact x.2 ⟨n, hn⟩

variable {A N} in
/-- Underlying action of a coset `(g : G ⧸ N)` on `FixedPoints.subring A N`. -/
@[simp, grind =] theorem coe_quotientGroupSMul_mk (g : G) (x : FixedPoints.subring A N) :
    (let _ := quotientGroupMulSemiringAction A N;
      (((g : G ⧸ N) • x : FixedPoints.subring A N) : A)) = g • (x : A) := (rfl)

/-- For `N` normal in `G`, `(A^N)^{G/N}` is canonically isomorphic to `A^G`. -/
def iteratedFixedSubringEquiv :
    (let _ := quotientGroupMulSemiringAction A N;
      FixedPoints.subring (FixedPoints.subring A N) (G ⧸ N)) ≃+* FixedPoints.subring A G := by
  let _ := quotientGroupMulSemiringAction A N
  exact
    { toFun := fun x ↦ ⟨x.1.1, fun g ↦
        (coe_quotientGroupSMul_mk g x.1).symm.trans (congrArg Subtype.val (x.2 (g : G ⧸ N)))⟩
      invFun := fun y ↦ ⟨⟨y.1, fun n ↦ y.2 n.1⟩, fun q ↦ QuotientGroup.induction_on q fun g ↦
        Subtype.ext ((coe_quotientGroupSMul_mk g ⟨y.1, fun n ↦ y.2 n.1⟩).trans (y.2 g))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Underlying element of `iteratedFixedSubringEquiv A N x` in `A`. -/
@[simp, grind =] theorem coe_iteratedFixedSubringEquiv_apply
    (x : let _ := quotientGroupMulSemiringAction A N;
      FixedPoints.subring (FixedPoints.subring A N) (G ⧸ N)) :
    (iteratedFixedSubringEquiv A N x : A) = (x.1 : A) := (rfl)

/-- Underlying element of `(iteratedFixedSubringEquiv A N).symm y` in `A`. -/
@[simp, grind =] theorem coe_iteratedFixedSubringEquiv_symm_apply (y : FixedPoints.subring A G) :
    (((iteratedFixedSubringEquiv A N).symm y).1 : A) = (y : A) := (rfl)

/-- **Two-step affine invariant quotient isomorphism** for a normal subgroup `N` of `G`. -/
noncomputable def normalQuotientIso :
    (let _ := quotientGroupMulSemiringAction A N;
      quotient (FixedPoints.subring A N) (G ⧸ N)) ≅ quotient A G :=
  specIsoOfRingEquiv (iteratedFixedSubringEquiv A N).symm

/-- Forward morphism of `normalQuotientIso A N`. -/
theorem normalQuotientIso_hom : (normalQuotientIso A N).hom =
    Spec.map (CommRingCat.ofHom (iteratedFixedSubringEquiv A N).symm.toRingHom) := (rfl)

/-- Compatibility of `normalQuotientIso A N` with the `G ⧸ N`-quotient projection. -/
@[reassoc] theorem projection_normalQuotientIso_hom :
    (let _ := quotientGroupMulSemiringAction A N;
      projection (FixedPoints.subring A N) (G ⧸ N)) ≫ (normalQuotientIso A N).hom =
      subgroupMap A N := by
  dsimp only; rw [projection_def, normalQuotientIso_hom, subgroupMap_def, submonoidMap_def]
  change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

/-- Two-step quotient factorization through `normalQuotientIso A N` recovers `projection A G`. -/
@[reassoc (attr := simp)] theorem projection_projection_normalQuotientIso_hom :
    projection A N ≫
      (let _ := quotientGroupMulSemiringAction A N;
        projection (FixedPoints.subring A N) (G ⧸ N)) ≫ (normalQuotientIso A N).hom =
      projection A G := by rw [projection_normalQuotientIso_hom, projection_subgroupMap]
end NormalSubgroupTower
end PaperLib.AffineInvariantQuotient

/-! ### 3. Geometric Galois descent of affine schemes, morphisms, and isomorphisms -/

namespace PaperLib.MulSemiringAction
open TauCeti.MulSemiringAction TauCeti.AffineInvariantQuotient
universe u v
section GaloisDescent
private noncomputable def algHomOfSpecOver {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (u : Spec (.of T) ⟶ Spec (.of S))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T))) : S →ₐ[R] T :=
  { (Spec.preimage u).hom with
    commutes' r := by
      have h := congrArg Spec.preimage hu
      rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at h
      exact congrArg (fun k : CommRingCat.of R ⟶ .of T ↦ k.hom r) h }

private theorem algHomOfSpecOver_smul_of_specComap {B C C' : Type u} {G : Type v}
    [CommRing B] [CommRing C] [CommRing C'] [Algebra B C] [Algebra B C']
    [Monoid G] [MulSemiringAction G C] [MulSemiringAction G C']
    (v : Spec (.of C') ⟶ Spec (.of C))
    (hvB : v ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
      Spec.map (CommRingCat.ofHom (algebraMap B C')))
    (hvG : ∀ g : G, specComap C' G g ≫ v =
      v ≫ specComap C G g) (g : G) (c : C) :
    algHomOfSpecOver v hvB (g • c) = g • algHomOfSpecOver v hvB c := by
  have h := congrArg Spec.preimage (hvG g).symm
  rw [Spec.preimage_comp, Spec.preimage_comp, preimage_specComap,
    preimage_specComap] at h
  exact congrArg (fun k : CommRingCat.of C ⟶ .of C' ↦ k.hom c) h

private lemma inv_specMap_base_of_hom {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (e : Spec (.of T) ≅ Spec (.of S))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    e.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) := by rw [← he, Iso.inv_hom_id_assoc]

private lemma specComap_inv_of_hom {C C' : Type u} {G : Type v} [CommRing C] [CommRing C']
    [Monoid G] [MulSemiringAction G C] [MulSemiringAction G C'] (e : Spec (.of C') ≅ Spec (.of C))
    (heG : ∀ g : G, specComap C' G g ≫ e.hom =
      e.hom ≫ specComap C G g) (g : G) :
    specComap C G g ≫ e.inv =
      e.inv ≫ specComap C' G g := by
  calc specComap C G g ≫ e.inv
      = e.inv ≫ (e.hom ≫ specComap C G g) ≫ e.inv := by simp
    _ = e.inv ≫ specComap C' G g := by rw [← heG g]; simp

variable {A B C C' : Type u} {G : Type v} [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
  [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [MulSemiringAction G C] [SMulDistribClass G B C] [SMulCommClass G A C]
  [CommRing C'] [Algebra A C'] [Algebra B C'] [IsScalarTower A B C']

/-- **Galois descent pullback isomorphism** identifying `Spec C` with `Spec B ×_{Spec A} Spec C^G`
when a finite group `G` acts freely on `B` with invariant ring `A`. -/
noncomputable def specFixedPointsPullbackIso
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    Spec (.of C) ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G)))) :=
  (isPullback_SpecMap_fixedPoints hG).isoPullback

/-- Unfolding lemma for `specFixedPointsPullbackIso`. -/
theorem specFixedPointsPullbackIso_def
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    specFixedPointsPullbackIso (A := A) (C := C) hG =
      (isPullback_SpecMap_fixedPoints hG).isoPullback := (rfl)

/-- First projection of `(specFixedPointsPullbackIso hG).hom` is `Spec.map` of `B → C`. -/
@[reassoc (attr := simp)] theorem specFixedPointsPullbackIso_hom_fst
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    (specFixedPointsPullbackIso (A := A) (C := C) hG).hom ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G)))) =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) := IsPullback.isoPullback_hom_fst _

/-- Second projection of `(specFixedPointsPullbackIso hG).hom` is `Spec.map` of `C^G ↪ C`. -/
@[reassoc (attr := simp)] theorem specFixedPointsPullbackIso_hom_snd
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    (specFixedPointsPullbackIso (A := A) (C := C) hG).hom ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
          (Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G)))) =
      Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C)) :=
  IsPullback.isoPullback_hom_snd _

/-- Composing `(specFixedPointsPullbackIso hG).inv` with `Spec.map` of `B → C` yields `fst`. -/
@[reassoc (attr := simp)] theorem specFixedPointsPullbackIso_inv_fst
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    (specFixedPointsPullbackIso (A := A) (C := C) hG).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap B C)) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G)))) :=
  IsPullback.isoPullback_inv_fst _

/-- Composing `(specFixedPointsPullbackIso hG).inv` with `Spec.map` of `C^G ↪ C` yields `snd`. -/
@[reassoc (attr := simp)] theorem specFixedPointsPullbackIso_inv_snd
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    (specFixedPointsPullbackIso (A := A) (C := C) hG).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C)) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G)))) :=
  IsPullback.isoPullback_inv_snd _

/-- Two `Spec B`-morphisms `Spec C' ⟶ Spec C` agreeing on `Spec (C^G)` are equal. -/
theorem specHom_ext_fixedPoints
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    {v₁ v₂ : Spec (.of C') ⟶ Spec (.of C)}
    (hv₁ : v₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
      Spec.map (CommRingCat.ofHom (algebraMap B C')))
    (hv₂ : v₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
      Spec.map (CommRingCat.ofHom (algebraMap B C')))
    (hfix : v₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C)) =
      v₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C))) :
    v₁ = v₂ := by
  have hf : algHomOfSpecOver v₁ hv₁ = algHomOfSpecOver v₂ hv₂ :=
    algHom_ext_fixedPoints (A := A) hG fun x ↦ by
      have h := congrArg Spec.preimage hfix
      rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map] at h
      exact congrArg (fun k : CommRingCat.of (FixedPoints.subalgebra A C G) ⟶ .of C' ↦ k.hom x) h
  apply Spec.preimage_injective; ext c; exact congrArg (fun f : C →ₐ[B] C' ↦ f c) hf

variable [MulSemiringAction G C'] [SMulDistribClass G B C'] [SMulCommClass G A C']

/-- **Galois descent equivalence for algebra homomorphisms.** `A`-algebra maps `C^G →ₐ[A] C'^G`
correspond bijectively to `G`-equivariant `B`-algebra maps `C →ₐ[B] C'`. -/
noncomputable def equivariantAlgHomEquiv
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    (FixedPoints.subalgebra A C G →ₐ[A] FixedPoints.subalgebra A C' G) ≃
      {f : C →ₐ[B] C' // ∀ (g : G) (c : C), f (g • c) = g • f c} where
  toFun φ := ⟨(existsUnique_algHom_extend_fixedPoints (B := B) hG φ).choose,
    (existsUnique_algHom_extend_fixedPoints (B := B) hG φ).choose_spec.1.2⟩
  invFun f := f.1.fixedPointsAlgHom A G f.2
  left_inv φ := by
    ext x; simpa using (existsUnique_algHom_extend_fixedPoints (B := B) hG φ).choose_spec.1.1 x
  right_inv f := Subtype.ext <| algHom_ext_fixedPoints (A := A) hG fun x ↦ by
    simpa using (existsUnique_algHom_extend_fixedPoints (B := B) hG
      (f.1.fixedPointsAlgHom A G f.2)).choose_spec.1.1 x

/-- Evaluation of `equivariantAlgHomEquiv hG φ` on a `G`-fixed element `x`. -/
@[simp, grind =] theorem equivariantAlgHomEquiv_apply_coe
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (φ : FixedPoints.subalgebra A C G →ₐ[A] FixedPoints.subalgebra A C' G)
    (x : FixedPoints.subalgebra A C G) :
    ((equivariantAlgHomEquiv (A := A) hG φ) : C →ₐ[B] C') x = φ x :=
  (existsUnique_algHom_extend_fixedPoints (B := B) hG φ).choose_spec.1.1 x

/-- Evaluation of `(equivariantAlgHomEquiv hG).symm f` on `x : C^G`. -/
@[simp, grind =] theorem equivariantAlgHomEquiv_symm_apply
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (f : {f : C →ₐ[B] C' // ∀ (g : G) (c : C), f (g • c) = g • f c}) :
    (equivariantAlgHomEquiv (A := A) hG).symm f = f.1.fixedPointsAlgHom A G f.2 := (rfl)

/-- **Bundled Galois descent equivalence for affine scheme morphisms.** Morphisms
`Spec (C'^G) ⟶ Spec (C^G)` over `Spec A` correspond bijectively to `G`-equivariant morphisms
`Spec C' ⟶ Spec C` over `Spec B`. -/
noncomputable def equivariantSpecHomEquiv
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    {u : Spec (.of (FixedPoints.subalgebra A C' G)) ⟶ Spec (.of (FixedPoints.subalgebra A C G)) //
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C' G)))} ≃
    {v : Spec (.of C') ⟶ Spec (.of C) //
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
        Spec.map (CommRingCat.ofHom (algebraMap B C')) ∧
      ∀ g : G, specComap C' G g ≫ v =
        v ≫ specComap C G g} where
  toFun u :=
    let f := equivariantAlgHomEquiv (A := A) (B := B) hG (algHomOfSpecOver u.1 u.2)
    ⟨Spec.map (CommRingCat.ofHom f.1.toRingHom),
      by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1; ext b; exact f.1.commutes b,
      fun g ↦ by
        rw [specComap_def, specComap_def,
          ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 1; ext c; exact (f.2 g c).symm⟩
  invFun v :=
    let φ := (equivariantAlgHomEquiv (A := A) (B := B) hG).symm
      ⟨algHomOfSpecOver v.1 v.2.1, algHomOfSpecOver_smul_of_specComap v.1 v.2.1 v.2.2⟩
    ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a; exact φ.commutes a⟩
  left_inv u := by
    apply Subtype.ext; apply Spec.preimage_injective; apply CommRingCat.hom_ext
    apply RingHom.ext; intro x; apply Subtype.ext; simp [algHomOfSpecOver]
  right_inv v := by
    let φ := (equivariantAlgHomEquiv (A := A) (B := B) hG).symm
      ⟨algHomOfSpecOver v.1 v.2.1, algHomOfSpecOver_smul_of_specComap v.1 v.2.1 v.2.2⟩
    have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C' G))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 1
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a; exact φ.commutes a
    have hext : algHomOfSpecOver (Spec.map (CommRingCat.ofHom φ.toRingHom)) hφ = φ := by
      ext x; simp [algHomOfSpecOver]
    have hf : (equivariantAlgHomEquiv (A := A) (B := B) hG
        (algHomOfSpecOver (Spec.map (CommRingCat.ofHom φ.toRingHom)) hφ)).1 =
      algHomOfSpecOver v.1 v.2.1 := by
      rw [hext]; exact congrArg Subtype.val
        ((equivariantAlgHomEquiv (A := A) (B := B) hG).apply_symm_apply _)
    apply Subtype.ext; apply Spec.preimage_injective
    dsimp only; rw [Spec.preimage_map]
    ext c; exact congrArg (fun k : C →ₐ[B] C' ↦ k c) hf

/-- Compatibility of `equivariantSpecHomEquiv hG u` with `Spec.map` of `C^G ↪ C`. -/
@[reassoc (attr := simp)] theorem equivariantSpecHomEquiv_apply_specMap_fixedPoints
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (u : {u : Spec (.of (FixedPoints.subalgebra A C' G)) ⟶
        Spec (.of (FixedPoints.subalgebra A C G)) //
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C' G)))}) :
    (equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG u).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C)) =
      Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C' G) C')) ≫ u.1 := by
  apply Spec.preimage_injective
  rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  ext x; simp [equivariantSpecHomEquiv, algHomOfSpecOver]

/-- Compatibility of `(equivariantSpecHomEquiv hG).symm v` with `Spec.map` of `C^G ↪ C`. -/
@[reassoc (attr := simp)] theorem specMap_fixedPoints_equivariantSpecHomEquiv_symm_apply
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (v : {v : Spec (.of C') ⟶ Spec (.of C) //
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
        Spec.map (CommRingCat.ofHom (algebraMap B C')) ∧
      ∀ g : G, specComap C' G g ≫ v =
        v ≫ specComap C G g}) :
    Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C' G) C')) ≫
        ((equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG).symm v).1 =
      v.1 ≫ Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C)) := by
  apply Spec.preimage_injective
  rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  ext x; simp [equivariantSpecHomEquiv, algHomOfSpecOver]

/-- **Geometric Galois descent of morphisms.** Every `Spec A`-morphism
`u : Spec (C'^G) ⟶ Spec (C^G)` lifts to a unique `Spec B`-morphism `v : Spec C' ⟶ Spec C`
compatible with the fixed-point projections, and `v` is automatically `G`-equivariant. -/
theorem existsUnique_specMap_fixedPoints
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (u : Spec (.of (FixedPoints.subalgebra A C' G)) ⟶ Spec (.of (FixedPoints.subalgebra A C G)))
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C' G)))) :
    ∃! v : Spec (.of C') ⟶ Spec (.of C),
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
        Spec.map (CommRingCat.ofHom (algebraMap B C')) ∧
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C G) C)) =
        Spec.map (CommRingCat.ofHom (algebraMap (FixedPoints.subalgebra A C' G) C')) ≫ u ∧
      ∀ g : G, specComap C' G g ≫ v =
        v ≫ specComap C G g :=
  let v₀ := equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG ⟨u, hu⟩
  ⟨v₀.1, ⟨v₀.2.1, equivariantSpecHomEquiv_apply_specMap_fixedPoints hG ⟨u, hu⟩, v₀.2.2⟩,
    fun _ ⟨hvB, hvu, _⟩ ↦ specHom_ext_fixedPoints (A := A) hG hvB v₀.2.1
      (hvu.trans (equivariantSpecHomEquiv_apply_specMap_fixedPoints hG ⟨u, hu⟩).symm)⟩

/-- **Bundled Galois descent equivalence for affine scheme isomorphisms.** Isomorphisms
`Spec (C'^G) ≅ Spec (C^G)` over `Spec A` correspond bijectively to `G`-equivariant isomorphisms
`Spec C' ≅ Spec C` over `Spec B`. -/
noncomputable def equivariantSpecIsoEquiv
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤) :
    {e : Spec (.of (FixedPoints.subalgebra A C' G)) ≅ Spec (.of (FixedPoints.subalgebra A C G)) //
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C' G)))} ≃
    {e : Spec (.of C') ≅ Spec (.of C) //
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
        Spec.map (CommRingCat.ofHom (algebraMap B C')) ∧
      ∀ g : G, specComap C' G g ≫ e.hom =
        e.hom ≫ specComap C G g} where
  toFun e :=
    let v₁ := equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG ⟨e.1.hom, e.2⟩
    let v₂ := equivariantSpecHomEquiv (A := A) (C := C') (C' := C) hG
      ⟨e.1.inv, inv_specMap_base_of_hom e.1 e.2⟩
    ⟨{  hom := v₁.1, inv := v₂.1
        hom_inv_id := specHom_ext_fixedPoints (A := A) hG
          (by rw [Category.assoc, v₂.2.1, v₁.2.1]) (Category.id_comp _) (by simp [v₁, v₂])
        inv_hom_id := specHom_ext_fixedPoints (A := A) hG
          (by rw [Category.assoc, v₁.2.1, v₂.2.1]) (Category.id_comp _) (by simp [v₁, v₂]) },
      v₁.2⟩
  invFun e :=
    let u₁ := (equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG).symm ⟨e.1.hom, e.2⟩
    let u₂ := (equivariantSpecHomEquiv (A := A) (C := C') (C' := C) hG).symm
      ⟨e.1.inv, inv_specMap_base_of_hom e.1 e.2.1, specComap_inv_of_hom e.1 e.2.2⟩
    ⟨{  hom := u₁.1, inv := u₂.1
        hom_inv_id := by
          apply Spec.preimage_injective; apply CommRingCat.hom_ext; ext x
          have h := congrArg Spec.preimage e.1.hom_inv_id
          rw [Spec.preimage_comp, Spec.preimage_id] at h
          simpa [u₁, u₂, equivariantSpecHomEquiv, equivariantAlgHomEquiv, algHomOfSpecOver] using
            congrArg (fun k : CommRingCat.of C' ⟶ .of C' ↦ k.hom x) h
        inv_hom_id := by
          apply Spec.preimage_injective; apply CommRingCat.hom_ext; ext x
          have h := congrArg Spec.preimage e.1.inv_hom_id
          rw [Spec.preimage_comp, Spec.preimage_id] at h
          simpa [u₁, u₂, equivariantSpecHomEquiv, equivariantAlgHomEquiv, algHomOfSpecOver] using
            congrArg (fun k : CommRingCat.of C ⟶ .of C ↦ k.hom x) h },
      u₁.2⟩
  left_inv e := Subtype.ext <| Iso.ext <| congrArg Subtype.val <|
    (equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG).left_inv ⟨e.1.hom, e.2⟩
  right_inv e := Subtype.ext <| Iso.ext <| congrArg Subtype.val <|
    (equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG).right_inv ⟨e.1.hom, e.2⟩

/-- Underlying forward morphism of `equivariantSpecIsoEquiv hG e`. -/
@[simp] theorem equivariantSpecIsoEquiv_apply_hom
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (e : {e : Spec (.of (FixedPoints.subalgebra A C' G)) ≅
        Spec (.of (FixedPoints.subalgebra A C G)) //
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C G))) =
        Spec.map (CommRingCat.ofHom (algebraMap A (FixedPoints.subalgebra A C' G)))}) :
    (equivariantSpecIsoEquiv (A := A) (C := C) (C' := C') hG e).1.hom =
      (equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG ⟨e.1.hom, e.2⟩).1 := (rfl)

/-- Underlying forward morphism of `(equivariantSpecIsoEquiv hG).symm e`. -/
@[simp] theorem equivariantSpecIsoEquiv_symm_apply_hom
    (hG : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤)
    (e : {e : Spec (.of C') ≅ Spec (.of C) //
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B C)) =
        Spec.map (CommRingCat.ofHom (algebraMap B C')) ∧
      ∀ g : G, specComap C' G g ≫ e.hom =
        e.hom ≫ specComap C G g}) :
    ((equivariantSpecIsoEquiv (A := A) (C := C) (C' := C') hG).symm e).1.hom =
      ((equivariantSpecHomEquiv (A := A) (C := C) (C' := C') hG).symm ⟨e.1.hom, e.2⟩).1 := (rfl)
end GaloisDescent
end PaperLib.MulSemiringAction

/-! ### 4. Domain-authentic `[Nontrivial]` witnesses over `ℚ` -/

namespace PaperLib.AffineInvariantQuotient
open TauCeti.AffineInvariantQuotient
section Witnesses
private def zmodTwoSwapHom : Multiplicative (ZMod 2) →* (ℚ × ℚ →+* ℚ × ℚ) where
  toFun g := if g.toAdd = 0 then RingHom.id _ else RingEquiv.prodComm.toRingHom
  map_one' := rfl
  map_mul' g h := by
    fin_cases g <;> fin_cases h <;> apply RingHom.ext <;> rintro ⟨x, y⟩ <;> rfl

/-- Coordinate-swap `MulSemiringAction` of `Multiplicative (ZMod 2)` on `ℚ × ℚ`. -/
@[instance_reducible]
def swapRatProdMulSemiringAction : MulSemiringAction (Multiplicative (ZMod 2)) (ℚ × ℚ) :=
  MulSemiringAction.compHom (ℚ × ℚ) zmodTwoSwapHom

/-- Unfolding lemma for the coordinate-swap `Multiplicative (ZMod 2)`-action on `ℚ × ℚ`. -/
theorem swapRatProd_smul_def (g : Multiplicative (ZMod 2)) (p : ℚ × ℚ) :
    let _ := swapRatProdMulSemiringAction
    g • p = (if g.toAdd = 0 then RingHom.id _ else RingEquiv.prodComm.toRingHom) p := (rfl)

/-- The generator `ofAdd 1` acts on `ℚ × ℚ` by swapping coordinates. -/
@[simp] theorem swapRatProd_ofAdd_one_smul (p : ℚ × ℚ) :
    let _ := swapRatProdMulSemiringAction
    Multiplicative.ofAdd (1 : ZMod 2) • p = p.swap := by
  dsimp only; let _ := swapRatProdMulSemiringAction; have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [swapRatProd_smul_def]; simp [h10]

/-- The coordinate-swap action on `ℚ × ℚ` commutes with diagonal `ℚ` scalars. -/
theorem swapRatProd_smulCommClass :
    let _ := swapRatProdMulSemiringAction
    SMulCommClass (Multiplicative (ZMod 2)) ℚ (ℚ × ℚ) := by
  dsimp only; let _ := swapRatProdMulSemiringAction; refine ⟨fun g q p ↦ ?_⟩
  rw [swapRatProd_smul_def, swapRatProd_smul_def]; split_ifs <;> ext <;> rfl

/-- Fixed subring of `ℚ × ℚ` under coordinate swap is isomorphic to `ℚ` via `q ↦ (q, q)`. -/
def swapRatProdFixedSubringEquiv :
    (let _ := swapRatProdMulSemiringAction;
      FixedPoints.subring (ℚ × ℚ) (Multiplicative (ZMod 2))) ≃+* ℚ := by
  let _ := swapRatProdMulSemiringAction
  exact
    { toFun := fun x ↦ x.1.1
      invFun := fun q ↦ ⟨(q, q), fun g ↦ by rw [swapRatProd_smul_def]; split_ifs <;> rfl⟩
      left_inv := fun x ↦ Subtype.ext <| Prod.ext rfl <| by
        have hswap := x.2 (Multiplicative.ofAdd (1 : ZMod 2))
        rw [swapRatProd_ofAdd_one_smul] at hswap; exact (congrArg Prod.fst hswap).symm
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Forward map of `swapRatProdFixedSubringEquiv` projects onto the first coordinate. -/
@[simp, grind =] theorem swapRatProdFixedSubringEquiv_apply
    (x : let _ := swapRatProdMulSemiringAction;
      FixedPoints.subring (ℚ × ℚ) (Multiplicative (ZMod 2))) :
    swapRatProdFixedSubringEquiv x = x.1.1 := (rfl)

/-- Inverse map of `swapRatProdFixedSubringEquiv` embeds `ℚ` diagonally into `ℚ × ℚ`. -/
@[simp, grind =] theorem coe_swapRatProdFixedSubringEquiv_symm_apply (q : ℚ) :
    (swapRatProdFixedSubringEquiv.symm q : ℚ × ℚ) = (q, q) := (rfl)

/-- Affine invariant quotient of `ℚ × ℚ` by `Multiplicative (ZMod 2)` is isomorphic to `Spec ℚ`. -/
noncomputable def quotientRatProdIso :
    (let _ := swapRatProdMulSemiringAction;
      quotient (ℚ × ℚ) (Multiplicative (ZMod 2))) ≅ Spec (.of ℚ) :=
  specIsoOfRingEquiv swapRatProdFixedSubringEquiv.symm

/-- Diagonal `ℚ` is the invariant ring of `ℚ × ℚ` under coordinate swap. -/
theorem swapRatProd_isInvariant :
    let _ := swapRatProdMulSemiringAction
    Algebra.IsInvariant ℚ (ℚ × ℚ) (Multiplicative (ZMod 2)) := by
  dsimp only; let _ := swapRatProdMulSemiringAction; refine ⟨fun p hp ↦ ⟨p.1, Prod.ext rfl ?_⟩⟩
  have hswap := hp (Multiplicative.ofAdd (1 : ZMod 2))
  rw [swapRatProd_ofAdd_one_smul] at hswap; exact (congrArg Prod.fst hswap).symm

/-- Coordinate swap of `Multiplicative (ZMod 2)` on `ℚ × ℚ` is scheme-theoretically free. -/
theorem span_range_smul_sub_ratProd_eq_top :
    let _ := swapRatProdMulSemiringAction
    ∀ g : Multiplicative (ZMod 2), g ≠ 1 →
      Ideal.span (Set.range fun b : ℚ × ℚ ↦ g • b - b) = ⊤ := by
  dsimp only; let _ := swapRatProdMulSemiringAction; intro g hg
  obtain rfl | rfl : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
    fin_cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (hg rfl)
  · rw [Ideal.eq_top_iff_one]
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) • ((1 : ℚ), (0 : ℚ)) - ((1 : ℚ), (0 : ℚ)) ∈
        Ideal.span (Set.range fun b : ℚ × ℚ ↦ Multiplicative.ofAdd (1 : ZMod 2) • b - b) :=
      Ideal.subset_span ⟨(1, 0), rfl⟩
    convert Ideal.mul_mem_left _ ((-1 : ℚ), (1 : ℚ)) hmem using 1
    rw [swapRatProd_ofAdd_one_smul]; ext <;> norm_num

/-- Positive torsor witness: `actionMap` for coordinate swap on `Spec (ℚ × ℚ)` is an isomorphism. -/
theorem isIso_actionMap_ratProd :
    let _ := swapRatProdMulSemiringAction
    IsIso (actionMap (ℚ × ℚ) (Multiplicative (ZMod 2))) := by
  dsimp only; let _ := swapRatProdMulSemiringAction
  exact (isIso_actionMap_iff _ _).mpr span_range_smul_sub_ratProd_eq_top

/-- `Spec (Polynomial (ℚ × ℚ))` is nontrivial. -/
theorem nontrivial_spec_polynomial_ratProd : Nontrivial (Spec (.of (Polynomial (ℚ × ℚ)))) := by
  let φ₀ := (Polynomial.evalRingHom (0 : ℚ)).comp (Polynomial.mapRingHom (RingHom.fst ℚ ℚ))
  let φ₁ := (Polynomial.evalRingHom (1 : ℚ)).comp (Polynomial.mapRingHom (RingHom.fst ℚ ℚ))
  refine ⟨(⟨RingHom.ker φ₀, RingHom.ker_isPrime _⟩ : PrimeSpectrum (Polynomial (ℚ × ℚ))),
    (⟨RingHom.ker φ₁, RingHom.ker_isPrime _⟩ : PrimeSpectrum (Polynomial (ℚ × ℚ))), fun h ↦ ?_⟩
  have hX : (Polynomial.X : Polynomial (ℚ × ℚ)) ∈ RingHom.ker φ₀ := by simp [φ₀, RingHom.mem_ker]
  have heq : RingHom.ker φ₀ = RingHom.ker φ₁ := congrArg PrimeSpectrum.asIdeal h
  rw [heq] at hX; simp [φ₁, RingHom.mem_ker] at hX

/-- Coefficientwise swap on `Polynomial (ℚ × ℚ)` acts via `Polynomial.mapRingHom`. -/
theorem swapRatProdPoly_smul_eq_mapRingHom (g : Multiplicative (ZMod 2)) (p : Polynomial (ℚ × ℚ)) :
    (let _ := swapRatProdMulSemiringAction; g • p) = (let _ := swapRatProdMulSemiringAction;
      Polynomial.mapRingHom (MulSemiringAction.toRingHom (Multiplicative (ZMod 2)) (ℚ × ℚ) g) p) :=
  by dsimp only; let _ := swapRatProdMulSemiringAction; simp [Polynomial.smul_eq_map]

/-- Fixed `ℚ`-subalgebra of `Polynomial (ℚ × ℚ)` under coefficientwise swap is `Polynomial ℚ`. -/
noncomputable def swapRatProdPolyFixedSubalgebraEquiv :
    (let _ := swapRatProdMulSemiringAction
      have : SMulCommClass (Multiplicative (ZMod 2)) ℚ (ℚ × ℚ) := swapRatProd_smulCommClass
      FixedPoints.subalgebra ℚ (Polynomial (ℚ × ℚ)) (Multiplicative (ZMod 2))) ≃ₐ[ℚ]
      Polynomial ℚ := by
  dsimp only; let _ := swapRatProdMulSemiringAction
  have : SMulCommClass (Multiplicative (ZMod 2)) ℚ (ℚ × ℚ) := swapRatProd_smulCommClass
  exact
    { toFun := fun f ↦ f.1.map (RingHom.fst ℚ ℚ)
      invFun := fun p ↦ ⟨p.map (algebraMap ℚ (ℚ × ℚ)), fun g ↦ by
        apply AddMonoidAlgebra.ext; refine Finsupp.ext fun n ↦ ?_
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, swapRatProd_smul_def]
        split_ifs <;> rfl⟩
      left_inv := fun f ↦ by
        apply Subtype.ext; apply AddMonoidAlgebra.ext; refine Finsupp.ext fun n ↦ ?_; ext
        · simp
        · have hswap := congrArg (fun q : Polynomial (ℚ × ℚ) ↦ (q.coeff n).1)
            (f.2 (Multiplicative.ofAdd (1 : ZMod 2)))
          rw [AddMonoidAlgebra.coeff_smul_apply, swapRatProd_ofAdd_one_smul] at hswap
          simpa using hswap.symm
      right_inv := fun p ↦ by apply AddMonoidAlgebra.ext; refine Finsupp.ext fun n ↦ by simp
      map_mul' := fun _ _ ↦ Polynomial.map_mul _, map_add' := fun _ _ ↦ Polynomial.map_add _
      commutes' := fun q ↦ by
        apply AddMonoidAlgebra.ext; refine Finsupp.ext fun n ↦ ?_
        change (Polynomial.map (RingHom.fst ℚ ℚ) (algebraMap ℚ (Polynomial (ℚ × ℚ)) q)).coeff n =
          (algebraMap ℚ (Polynomial ℚ) q).coeff n
        rw [IsScalarTower.algebraMap_apply ℚ (ℚ × ℚ) (Polynomial (ℚ × ℚ)),
          Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.map_C]; rfl }

/-- Forward map of `swapRatProdPolyFixedSubalgebraEquiv` takes first-coordinate coefficients. -/
@[simp, grind =] theorem swapRatProdPolyFixedSubalgebraEquiv_apply
    (f : let _ := swapRatProdMulSemiringAction
      have : SMulCommClass (Multiplicative (ZMod 2)) ℚ (ℚ × ℚ) := swapRatProd_smulCommClass
      FixedPoints.subalgebra ℚ (Polynomial (ℚ × ℚ)) (Multiplicative (ZMod 2))) :
    swapRatProdPolyFixedSubalgebraEquiv f = f.1.map (RingHom.fst ℚ ℚ) := (rfl)

/-- Inverse map of `swapRatProdPolyFixedSubalgebraEquiv` maps `ℚ[X]` diagonally. -/
@[simp, grind =] theorem coe_swapRatProdPolyFixedSubalgebraEquiv_symm_apply (p : Polynomial ℚ) :
    (swapRatProdPolyFixedSubalgebraEquiv.symm p : Polynomial (ℚ × ℚ)) =
      p.map (algebraMap ℚ (ℚ × ℚ)) := (rfl)

/-- **Concrete Galois descent witness.** `Spec (Polynomial (ℚ × ℚ))` over `Spec (ℚ × ℚ)` with
coefficientwise coordinate swap descends along `Spec (ℚ × ℚ) ⟶ Spec ℚ` to `Spec (Polynomial ℚ)`. -/
theorem isPullback_spec_polynomial_ratProd :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap (ℚ × ℚ) (Polynomial (ℚ × ℚ)))))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℚ (ℚ × ℚ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))) := by
  let _ := swapRatProdMulSemiringAction
  have : SMulCommClass (Multiplicative (ZMod 2)) ℚ (ℚ × ℚ) := swapRatProd_smulCommClass
  have : Algebra.IsInvariant ℚ (ℚ × ℚ) (Multiplicative (ZMod 2)) := swapRatProd_isInvariant
  have hpb := TauCeti.MulSemiringAction.isPullback_SpecMap_fixedPoints
    (A := ℚ) (B := ℚ × ℚ) (C := Polynomial (ℚ × ℚ)) span_range_smul_sub_ratProd_eq_top
  let e := specIsoOfRingEquiv
    (S := FixedPoints.subalgebra ℚ (Polynomial (ℚ × ℚ)) (Multiplicative (ZMod 2)))
    swapRatProdPolyFixedSubalgebraEquiv.symm.toRingEquiv
  refine hpb.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) ?_ (by simp) ?_
  · simp only [Iso.refl_hom, Category.id_comp, e, specIsoOfRingEquiv]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  · simp only [Iso.refl_hom, Category.comp_id, e, specIsoOfRingEquiv]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro q
    exact (swapRatProdPolyFixedSubalgebraEquiv.symm.commutes q).symm

section ReflectionWitness
attribute [local instance] PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction

/-- Under the reflection action `X ↦ -X` of `Multiplicative (ZMod 2)` on `Polynomial ℚ` (on the
nontrivial affine line `PaperLib.AlgebraicGeometry.nontrivial_Spec_polynomial_rat`), the
difference ideal at the nonidentity element `Multiplicative.ofAdd (1 : ZMod 2)` equals
`Ideal.span {Polynomial.X}`. -/
theorem span_range_smul_sub_polynomialRat_eq :
    Ideal.span (Set.range fun p : Polynomial ℚ ↦
      Multiplicative.ofAdd (1 : ZMod 2) • p - p) = Ideal.span {Polynomial.X} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    simpa using Polynomial.dvd_iff_isRoot.mpr (show Polynomial.IsRoot
      (Multiplicative.ofAdd (1 : ZMod 2) • p - p) 0 by
        rw [Polynomial.IsRoot, PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction_smul_def]
        simp)
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.subset_span ⟨(-1 / 2 : ℚ) • Polynomial.X, ?_⟩
    dsimp only
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [PaperLib.AlgebraicGeometry.reflectionRatMulSemiringAction_smul_def]
    ext n
    simp [h10, Polynomial.smul_eq_C_mul]
    ring

/-- Under `X ↦ -X` on `Polynomial ℚ`, the difference ideal `(X)` at `ofAdd 1` is proper. -/
theorem span_range_smul_sub_polynomialRat_ne_top :
    Ideal.span (Set.range fun p : Polynomial ℚ ↦
      Multiplicative.ofAdd (1 : ZMod 2) • p - p) ≠ ⊤ := by
  rw [span_range_smul_sub_polynomialRat_eq, Ne, Ideal.span_singleton_eq_top]
  exact Polynomial.not_isUnit_X

/-- Negative torsor witness: on the nontrivial scheme `Spec (Polynomial ℚ)`
(`PaperLib.AlgebraicGeometry.nontrivial_Spec_polynomial_rat`), `actionMap` for `X ↦ -X` is not
invertible. -/
theorem not_isIso_actionMap_polynomialRat :
    ¬ IsIso (actionMap (Polynomial ℚ) (Multiplicative (ZMod 2))) := by
  intro hiso
  exact span_range_smul_sub_polynomialRat_ne_top (((isIso_actionMap_iff _ _).mp hiso)
    (Multiplicative.ofAdd (1 : ZMod 2))
    (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)))

end ReflectionWitness
end Witnesses
end PaperLib.AffineInvariantQuotient
