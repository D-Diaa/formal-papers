module

public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import Mathlib.AlgebraicTopology.Reedy.SimplexCategory

/-!
# Degree Rigidity, Cancellation, and Orthogonal Factorization of Reedy Structures

This module develops the morphism-degree characterizations, strict isomorphism and endomorphism
rigidity, one-sided cancellation laws, unique diagonal lifting property, and orthogonal
factorization system associated with a Reedy structure `HomotopicalAlgebra.ReedyStructure W₁ W₂ α`
on an arbitrary category `C`.

## Main declarations
- `HomotopicalAlgebra.ReedyStructure.degHom_of_prop₂`,
  `HomotopicalAlgebra.ReedyStructure.degHom_of_prop₁`,
  `HomotopicalAlgebra.ReedyStructure.degHom_eq_deg_left_iff`,
  `HomotopicalAlgebra.ReedyStructure.degHom_eq_deg_right_iff`,
  `HomotopicalAlgebra.ReedyStructure.degHom_lt_deg_left_iff`,
  `HomotopicalAlgebra.ReedyStructure.degHom_lt_deg_right_iff`,
  `HomotopicalAlgebra.ReedyStructure.degHom_op`:
  characterizations of membership in `W₂` and `W₁` via equality or strict drop of the factorization
  degree `degHom`, together with invariance of `degHom` under passing to the opposite Reedy
  structure.
- `HomotopicalAlgebra.ReedyStructure.identities_iff_prop₁_and_prop₂`,
  `HomotopicalAlgebra.ReedyStructure.inf_eq_identities`,
  `HomotopicalAlgebra.ReedyStructure.identities_of_isIso`,
  `HomotopicalAlgebra.ReedyStructure.isomorphisms_eq_identities`,
  `HomotopicalAlgebra.ReedyStructure.eq_id_of_isIso`,
  `HomotopicalAlgebra.ReedyStructure.subsingleton_iso`,
  `HomotopicalAlgebra.ReedyStructure.uniqueIsoRefl`,
  `HomotopicalAlgebra.ReedyStructure.eq_id_of_prop₁_end`,
  `HomotopicalAlgebra.ReedyStructure.eq_id_of_prop₂_end`,
  `HomotopicalAlgebra.ReedyStructure.degHom_end_eq_deg_iff`,
  `HomotopicalAlgebra.ReedyStructure.degHom_end_lt_iff`:
  collapse of `W₁ ⊓ W₂` and `isomorphisms C` to `identities C`, triviality of automorphisms, and
  endomorphism degree rigidity.
- `HomotopicalAlgebra.ReedyStructure.prop₁_of_comp_left`,
  `HomotopicalAlgebra.ReedyStructure.prop₂_of_comp_right`,
  `HomotopicalAlgebra.ReedyStructure.prop₁_comp_left_iff`,
  `HomotopicalAlgebra.ReedyStructure.prop₂_comp_right_iff`,
  `HomotopicalAlgebra.ReedyStructure.hasOfPrecompProperty_left`,
  `HomotopicalAlgebra.ReedyStructure.hasOfPostcompProperty_right`:
  right cancellation of inverse morphisms in `W₁` and left cancellation of direct morphisms in
  `W₂`.
- `HomotopicalAlgebra.ReedyStructure.hasUniqueLiftingProperty`,
  `HomotopicalAlgebra.ReedyStructure.hasLiftingProperty`,
  `HomotopicalAlgebra.ReedyStructure.isOrthogonalFactorization`,
  `HomotopicalAlgebra.ReedyStructure.isWeakFactorizationSystem`,
  `HomotopicalAlgebra.ReedyStructure.ullp_eq`,
  `HomotopicalAlgebra.ReedyStructure.urlp_eq`,
  `HomotopicalAlgebra.ReedyStructure.llp_eq`,
  `HomotopicalAlgebra.ReedyStructure.rlp_eq`,
  `HomotopicalAlgebra.ReedyStructure.prop₁_eq_iff_prop₂_eq`,
  `HomotopicalAlgebra.ReedyStructure.prop₁_eq_identities_iff_prop₂_eq_top`,
  `HomotopicalAlgebra.ReedyStructure.prop₂_eq_identities_iff_prop₁_eq_top`:
  unique diagonal lifting of `W₁` against `W₂`, orthogonal and weak factorization system structure,
  retract and (co)base-change/(co)product stability, mutual determination of `W₁` and `W₂`, and
  characterizations of one-sided Reedy structures.
- `HomotopicalAlgebra.ReedyStructure.exists_simplexCategory_end_degHom_lt`,
  `HomotopicalAlgebra.ReedyStructure.exists_simplexCategory_nontrivial_reedy`:
  domain-authentic witnesses on `SimplexCategory` separating `W₁`, `W₂`, `identities`, and `⊤`, and
  exhibiting a non-identity endomorphism of `⦋1⦌` strictly lowering `degHom` from `1` to `0`.
-/

@[expose] public section

open CategoryTheory

namespace HomotopicalAlgebra.ReedyStructure

section General

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-! ### Factorization degree and morphism characterizations -/

/-- A direct morphism `f ∈ W₂` has factorization degree equal to the degree of its domain. -/
theorem degHom_of_prop₂ (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} (hf : W₂ f) :
    r.degHom f = r.deg X :=
  r.degHom_eq ⟨X, 𝟙 X, f, Category.id_comp f, W₁.id_mem X, hf⟩

/-- An inverse morphism `f ∈ W₁` has factorization degree equal to the degree of its codomain. -/
theorem degHom_of_prop₁ (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} (hf : W₁ f) :
    r.degHom f = r.deg Y :=
  r.degHom_eq ⟨Y, f, 𝟙 Y, Category.comp_id f, hf, W₂.id_mem Y⟩

/-- A morphism `f : X ⟶ Y` has factorization degree equal to `r.deg X` if and only if `f ∈ W₂`. -/
@[simp, grind =]
theorem degHom_eq_deg_left_iff (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} :
    r.degHom f = r.deg X ↔ W₂ f :=
  ⟨r.prop₂_of_degHom_eq_deg_left, r.degHom_of_prop₂⟩

/-- A morphism `f : X ⟶ Y` has factorization degree equal to `r.deg Y` if and only if `f ∈ W₁`. -/
@[simp, grind =]
theorem degHom_eq_deg_right_iff (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} :
    r.degHom f = r.deg Y ↔ W₁ f :=
  ⟨r.prop₁_of_degHom_eq_deg_right, r.degHom_of_prop₁⟩

/-- A morphism `f : X ⟶ Y` has factorization degree strictly below `r.deg X` if and only if
`f ∉ W₂`. -/
theorem degHom_lt_deg_left_iff (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} :
    r.degHom f < r.deg X ↔ ¬ W₂ f := by
  rw [(r.degHom_le_deg_left f).lt_iff_ne, Ne, r.degHom_eq_deg_left_iff]

/-- A morphism `f : X ⟶ Y` has factorization degree strictly below `r.deg Y` if and only if
`f ∉ W₁`. -/
theorem degHom_lt_deg_right_iff (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} :
    r.degHom f < r.deg Y ↔ ¬ W₁ f := by
  rw [(r.degHom_le_deg_right f).lt_iff_ne, Ne, r.degHom_eq_deg_right_iff]

/-- Passing to the opposite Reedy structure `r.op` preserves the factorization degree of every
morphism. -/
@[simp, grind =]
theorem degHom_op (r : ReedyStructure W₁ W₂ α) {X Y : C} (f : X ⟶ Y) :
    r.op.degHom f.op = r.degHom f := by
  obtain ⟨Z, a, b, ha, hb, hfac, hdeg⟩ := r.exists_fac f
  let fac : W₁.MapFactorizationData W₂ f := ⟨Z, a, b, hfac, ha, hb⟩
  rw [r.op.degHom_eq fac.op, hdeg]
  rfl

/-! ### Strict isomorphism, automorphism, and endomorphism rigidity -/

private lemma identities_end_iff {X : C} {f : X ⟶ X} :
    MorphismProperty.identities C f ↔ f = 𝟙 X := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨Z, hZ⟩ := (MorphismProperty.ofHoms_iff _ f).mp hf
    obtain ⟨rfl, _, hhom⟩ := (Arrow.mk_eq_mk_iff f (𝟙 Z)).mp hZ
    simpa using hhom
  · rintro rfl
    exact ⟨X⟩

/-- In a category equipped with a Reedy structure, a morphism is an identity morphism if and only if
it belongs simultaneously to `W₁` and `W₂`. -/
theorem identities_iff_prop₁_and_prop₂ (r : ReedyStructure W₁ W₂ α) {X Y : C} {f : X ⟶ Y} :
    MorphismProperty.identities C f ↔ W₁ f ∧ W₂ f := by
  refine ⟨?_, fun ⟨hf₁, hf₂⟩ ↦
    r.identities_of_prop₁_of_eq hf₁ (le_antisymm (r.le₂ f hf₂) (r.le₁ f hf₁))⟩
  rintro ⟨_⟩
  exact ⟨W₁.id_mem _, W₂.id_mem _⟩

/-- The intersection `W₁ ⊓ W₂` of the inverse and direct classes of a Reedy structure consists
precisely of the identity morphisms. -/
theorem inf_eq_identities (r : ReedyStructure W₁ W₂ α) :
    W₁ ⊓ W₂ = MorphismProperty.identities C := by
  ext X Y f
  exact r.identities_iff_prop₁_and_prop₂.symm

/-- Every isomorphism in a category equipped with a Reedy structure is strictly an identity
morphism. -/
theorem identities_of_isIso (r : ReedyStructure W₁ W₂ α) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    MorphismProperty.identities C f :=
  r.identities_iff_prop₁_and_prop₂.mpr ⟨r.prop₁_of_iso (asIso f), r.prop₂_of_iso (asIso f)⟩

/-- In a category equipped with a Reedy structure, the class of isomorphisms coincides with the
class of identity morphisms. -/
theorem isomorphisms_eq_identities (r : ReedyStructure W₁ W₂ α) :
    MorphismProperty.isomorphisms C = MorphismProperty.identities C := by
  ext X Y f
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have : IsIso f := hf
    exact r.identities_of_isIso f
  · rintro ⟨_⟩
    exact MorphismProperty.isomorphisms.infer_property _

/-- Every automorphism of an object `X` in a category equipped with a Reedy structure is equal to
`𝟙 X`. -/
theorem eq_id_of_isIso (r : ReedyStructure W₁ W₂ α) {X : C} (f : X ⟶ X) [IsIso f] :
    f = 𝟙 X :=
  identities_end_iff.mp (r.identities_of_isIso f)

/-- Between any two objects `X` and `Y` in a category equipped with a Reedy structure, there is at
most one isomorphism `X ≅ Y`. -/
theorem subsingleton_iso (r : ReedyStructure W₁ W₂ α) (X Y : C) :
    Subsingleton (X ≅ Y) := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  obtain rfl : X = Y := r.skeletal ⟨e₁⟩
  exact Iso.ext ((r.eq_id_of_isIso e₁.hom).trans (r.eq_id_of_isIso e₂.hom).symm)

/-- `Iso.refl X` is the unique self-isomorphism of any object `X` in a category equipped with a
Reedy structure. -/
@[instance_reducible]
def uniqueIsoRefl (r : ReedyStructure W₁ W₂ α) (X : C) : Unique (X ≅ X) where
  default := Iso.refl X
  uniq e := @Subsingleton.elim _ (r.subsingleton_iso X X) e (Iso.refl X)

/-- Definitional specification of `uniqueIsoRefl`. -/
lemma uniqueIsoRefl_def (r : ReedyStructure W₁ W₂ α) (X : C) :
    r.uniqueIsoRefl X =
      { default := Iso.refl X
        uniq := fun e ↦ @Subsingleton.elim _ (r.subsingleton_iso X X) e (Iso.refl X) } := rfl

/-- The default element of `r.uniqueIsoRefl X` is `Iso.refl X`. -/
@[simp]
theorem uniqueIsoRefl_default (r : ReedyStructure W₁ W₂ α) (X : C) :
    (r.uniqueIsoRefl X).default = Iso.refl X := rfl

/-- Every self-isomorphism `e : X ≅ X` in a category equipped with a Reedy structure is
`Iso.refl X`. -/
theorem iso_eq_refl (r : ReedyStructure W₁ W₂ α) {X : C} (e : X ≅ X) :
    e = Iso.refl X :=
  (r.uniqueIsoRefl X).uniq e

/-- Every endomorphism belonging to the inverse class `W₁` of a Reedy structure is the identity. -/
theorem eq_id_of_prop₁_end (r : ReedyStructure W₁ W₂ α) {X : C} {f : X ⟶ X} (hf : W₁ f) :
    f = 𝟙 X :=
  identities_end_iff.mp (r.identities_of_prop₁_of_eq hf rfl)

/-- Every endomorphism belonging to the direct class `W₂` of a Reedy structure is the identity. -/
theorem eq_id_of_prop₂_end (r : ReedyStructure W₁ W₂ α) {X : C} {f : X ⟶ X} (hf : W₂ f) :
    f = 𝟙 X :=
  identities_end_iff.mp (r.identities_of_prop₂_of_eq hf rfl)

/-- An endomorphism `f : X ⟶ X` in a Reedy category has factorization degree `r.deg X` if and only
if `f = 𝟙 X`. -/
theorem degHom_end_eq_deg_iff (r : ReedyStructure W₁ W₂ α) {X : C} {f : X ⟶ X} :
    r.degHom f = r.deg X ↔ f = 𝟙 X := by
  rw [r.degHom_eq_deg_left_iff]
  exact ⟨r.eq_id_of_prop₂_end, fun h ↦ h ▸ W₂.id_mem X⟩

/-- An endomorphism `f : X ⟶ X` in a Reedy category strictly lowers factorization degree below
`r.deg X` if and only if `f ≠ 𝟙 X`. -/
theorem degHom_end_lt_iff (r : ReedyStructure W₁ W₂ α) {X : C} {f : X ⟶ X} :
    r.degHom f < r.deg X ↔ f ≠ 𝟙 X := by
  rw [(r.degHom_le_deg_left f).lt_iff_ne, Ne, r.degHom_end_eq_deg_iff]

/-! ### One-sided cancellation -/

/-- Left cancellation of direct morphisms in `W₂`: if `m ∈ W₂` and `f ≫ m ∈ W₂`, then `f ∈ W₂`. -/
theorem prop₂_of_comp_right (r : ReedyStructure W₁ W₂ α) {X Y Z : C} {f : X ⟶ Y} {m : Y ⟶ Z}
    (hm : W₂ m) (h : W₂ (f ≫ m)) : W₂ f := by
  obtain ⟨W, ef, mf, hef, hmf, hfac, hdeg⟩ := r.exists_fac f
  have hdeg_comp : r.degHom (f ≫ m) = r.deg W :=
    r.degHom_eq ⟨W, ef, mf ≫ m, by rw [← Category.assoc, hfac], hef, W₂.comp_mem mf m hmf hm⟩
  exact r.prop₂_of_degHom_eq_deg_left ((hdeg.trans hdeg_comp.symm).trans (r.degHom_of_prop₂ h))

/-- Right cancellation of inverse morphisms in `W₁`: if `e ∈ W₁` and `e ≫ g ∈ W₁`, then `g ∈ W₁`. -/
theorem prop₁_of_comp_left (r : ReedyStructure W₁ W₂ α) {X Y Z : C} {e : X ⟶ Y} {g : Y ⟶ Z}
    (he : W₁ e) (h : W₁ (e ≫ g)) : W₁ g :=
  r.op.prop₂_of_comp_right (f := g.op) (m := e.op) he h

/-- For `e ∈ W₁`, the composite `e ≫ g` belongs to `W₁` if and only if `g` belongs to `W₁`. -/
theorem prop₁_comp_left_iff (r : ReedyStructure W₁ W₂ α) {X Y Z : C} {e : X ⟶ Y} (g : Y ⟶ Z)
    (he : W₁ e) : W₁ (e ≫ g) ↔ W₁ g :=
  ⟨r.prop₁_of_comp_left he, fun hg ↦ W₁.comp_mem e g he hg⟩

/-- For `m ∈ W₂`, the composite `f ≫ m` belongs to `W₂` if and only if `f` belongs to `W₂`. -/
theorem prop₂_comp_right_iff (r : ReedyStructure W₁ W₂ α) {X Y Z : C} (f : X ⟶ Y) {m : Y ⟶ Z}
    (hm : W₂ m) : W₂ (f ≫ m) ↔ W₂ f :=
  ⟨r.prop₂_of_comp_right hm, fun hf ↦ W₂.comp_mem f m hf hm⟩

/-- The inverse class `W₁` of a Reedy structure satisfies `MorphismProperty.HasOfPrecompProperty`
with respect to itself. -/
theorem hasOfPrecompProperty_left (r : ReedyStructure W₁ W₂ α) :
    W₁.HasOfPrecompProperty W₁ where
  of_precomp _ _ he h := r.prop₁_of_comp_left he h

/-- The direct class `W₂` of a Reedy structure satisfies `MorphismProperty.HasOfPostcompProperty`
with respect to itself. -/
theorem hasOfPostcompProperty_right (r : ReedyStructure W₁ W₂ α) :
    W₂.HasOfPostcompProperty W₂ where
  of_postcomp _ _ hm h := r.prop₂_of_comp_right hm h

/-! ### Unique diagonal lifting and orthogonal factorization system -/

/-- Every Reedy structure witnesses `MorphismProperty.HasFactorization W₁ W₂`. -/
theorem hasFactorization (r : ReedyStructure W₁ W₂ α) : W₁.HasFactorization W₂ where
  nonempty_mapFactorizationData f := ⟨(r.nonempty_unique f).some.default⟩

/-- Every morphism `e ∈ W₁` has the unique left lifting property against every morphism `m ∈ W₂`. -/
theorem hasUniqueLiftingProperty (r : ReedyStructure W₁ W₂ α) {A B X Y : C}
    (e : A ⟶ B) (m : X ⟶ Y) (he : W₁ e) (hm : W₂ m) :
    HasUniqueLiftingProperty e m := by
  rw [hasUniqueLiftingProperty_iff]
  intro f g hsq
  obtain ⟨Zf, ef, mf, hef, hmf, hfac_f, _⟩ := r.exists_fac f
  obtain ⟨Zg, eg, mg, heg, hmg, hfac_g, _⟩ := r.exists_fac g
  obtain ⟨hZ, hef_eq, hmf_eq⟩ := r.unique
    (⟨Zf, ef, mf ≫ m, by rw [← Category.assoc, hfac_f], hef, W₂.comp_mem mf m hmf hm⟩ :
      W₁.MapFactorizationData W₂ (f ≫ m))
    ⟨Zg, e ≫ eg, mg, by rw [Category.assoc, hfac_g, ← hsq], W₁.comp_mem e eg he heg, hmg⟩
  dsimp only at hZ hef_eq hmf_eq
  subst hZ
  have hef' : ef = e ≫ eg := by simpa using hef_eq
  have hmf' : mf ≫ m = mg := by simpa using hmf_eq
  refine ⟨eg ≫ mf, ⟨?_, ?_⟩, fun l' ⟨hl₁, hl₂⟩ ↦ ?_⟩
  · rw [← Category.assoc, ← hef', hfac_f]
  · rw [Category.assoc, hmf', hfac_g]
  · obtain ⟨Zl, el, ml, hel, hml, hfac_l, _⟩ := r.exists_fac l'
    obtain ⟨hZl, _, hml_eq⟩ := r.unique
      (⟨Zl, e ≫ el, ml, by rw [Category.assoc, hfac_l, hl₁], W₁.comp_mem e el he hel, hml⟩ :
        W₁.MapFactorizationData W₂ f)
      ⟨Zf, ef, mf, hfac_f, hef, hmf⟩
    dsimp only at hZl hml_eq
    subst hZl
    have hml' : ml = mf := by simpa using hml_eq
    obtain ⟨_, hel_eq, _⟩ := r.unique
      (⟨Zl, el, ml ≫ m, by rw [← Category.assoc, hfac_l, hl₂], hel, W₂.comp_mem ml m hml hm⟩ :
        W₁.MapFactorizationData W₂ g)
      ⟨Zl, eg, mg, hfac_g, heg, hmg⟩
    have hel' : el = eg := by simpa using hel_eq
    rw [← hfac_l, hel', hml']

/-- Every morphism `e ∈ W₁` has the left lifting property against every morphism `m ∈ W₂`. -/
theorem hasLiftingProperty (r : ReedyStructure W₁ W₂ α) {A B X Y : C}
    (e : A ⟶ B) (m : X ⟶ Y) (he : W₁ e) (hm : W₂ m) :
    HasLiftingProperty e m :=
  (r.hasUniqueLiftingProperty e m he hm).toHasLiftingProperty

/-- The inverse and direct morphism classes `(W₁, W₂)` of a Reedy structure form an orthogonal
factorization system on `C`. -/
theorem isOrthogonalFactorization (r : ReedyStructure W₁ W₂ α) :
    W₁.IsOrthogonalFactorization W₂ := by
  have := r.hasFactorization
  exact MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le W₁ W₂
    (fun _ _ f (_ : IsIso f) ↦ r.prop₁_of_iso (asIso f))
    (fun _ _ f (_ : IsIso f) ↦ r.prop₂_of_iso (asIso f))
    fun i p hi hp ↦ r.hasUniqueLiftingProperty i p hi hp

/-- The inverse and direct morphism classes `(W₁, W₂)` of a Reedy structure form a weak
factorization system on `C`. -/
theorem isWeakFactorizationSystem (r : ReedyStructure W₁ W₂ α) :
    W₁.IsWeakFactorizationSystem W₂ :=
  r.isOrthogonalFactorization.toIsWeakFactorizationSystem

/-- In a Reedy category, the unique left lifting class `W₂.ullp` equals `W₁`. -/
theorem ullp_eq (r : ReedyStructure W₁ W₂ α) : W₂.ullp = W₁ := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.ullp_eq_of_isOrthogonalFactorization W₁ W₂

/-- In a Reedy category, the unique right lifting class `W₁.urlp` equals `W₂`. -/
theorem urlp_eq (r : ReedyStructure W₁ W₂ α) : W₁.urlp = W₂ := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.urlp_eq_of_isOrthogonalFactorization W₁ W₂

/-- In a Reedy category, the ordinary left lifting class `W₂.llp` equals `W₁`. -/
theorem llp_eq (r : ReedyStructure W₁ W₂ α) : W₂.llp = W₁ := by
  have := r.isWeakFactorizationSystem
  exact MorphismProperty.llp_eq_of_wfs W₁ W₂

/-- In a Reedy category, the ordinary right lifting class `W₁.rlp` equals `W₂`. -/
theorem rlp_eq (r : ReedyStructure W₁ W₂ α) : W₁.rlp = W₂ := by
  have := r.isWeakFactorizationSystem
  exact MorphismProperty.rlp_eq_of_wfs W₁ W₂

/-- The inverse class `W₁` of a Reedy structure is closed under arrow retracts. -/
theorem isStableUnderRetracts_left (r : ReedyStructure W₁ W₂ α) :
    W₁.IsStableUnderRetracts := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderRetracts_left W₁ W₂

/-- The direct class `W₂` of a Reedy structure is closed under arrow retracts. -/
theorem isStableUnderRetracts_right (r : ReedyStructure W₁ W₂ α) :
    W₂.IsStableUnderRetracts := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderRetracts_right W₁ W₂

/-- The inverse class `W₁` of a Reedy structure is invariant under arrow isomorphisms. -/
theorem respectsIso_left (r : ReedyStructure W₁ W₂ α) : W₁.RespectsIso := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.respectsIso_left W₁ W₂

/-- The direct class `W₂` of a Reedy structure is invariant under arrow isomorphisms. -/
theorem respectsIso_right (r : ReedyStructure W₁ W₂ α) : W₂.RespectsIso := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.respectsIso_right W₁ W₂

/-- The inverse class `W₁` of a Reedy structure is stable under cobase change along pushouts. -/
theorem isStableUnderCobaseChange_left (r : ReedyStructure W₁ W₂ α) :
    W₁.IsStableUnderCobaseChange := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderCobaseChange_left W₁ W₂

/-- The direct class `W₂` of a Reedy structure is stable under base change along pullbacks. -/
theorem isStableUnderBaseChange_right (r : ReedyStructure W₁ W₂ α) :
    W₂.IsStableUnderBaseChange := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderBaseChange_right W₁ W₂

/-- The inverse class `W₁` of a Reedy structure is stable under coproducts indexed by `J`. -/
theorem isStableUnderCoproductsOfShape_left (r : ReedyStructure W₁ W₂ α) (J : Type*) :
    W₁.IsStableUnderCoproductsOfShape J := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderCoproductsOfShape_left W₁ W₂ J

/-- The inverse class `W₁` of a Reedy structure is stable under arbitrary coproducts in universe
`w`. -/
theorem isStableUnderCoproducts_left.{w} (r : ReedyStructure W₁ W₂ α) :
    MorphismProperty.IsStableUnderCoproducts.{w} W₁ := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderCoproducts_left W₁ W₂

/-- The direct class `W₂` of a Reedy structure is stable under products indexed by `J`. -/
theorem isStableUnderProductsOfShape_right (r : ReedyStructure W₁ W₂ α) (J : Type*) :
    W₂.IsStableUnderProductsOfShape J := by
  have := r.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.isStableUnderProductsOfShape_right W₁ W₂ J

/-- Antitone comparison of morphism classes across any two Reedy structures on `C`: `W₁ ≤ W₁'`
holds if and only if `W₂' ≤ W₂`. -/
theorem prop₁_le_iff_prop₂_le (r : ReedyStructure W₁ W₂ α)
    {W₁' W₂' : MorphismProperty C} [W₁'.IsMultiplicative] [W₂'.IsMultiplicative]
    {β : Type*} [LinearOrder β] [OrderBot β] [SuccOrder β] [WellFoundedLT β]
    (r' : ReedyStructure W₁' W₂' β) :
    W₁ ≤ W₁' ↔ W₂' ≤ W₂ := by
  have := r.isOrthogonalFactorization
  have := r'.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.left_le_iff_right_le

/-- Mutual determination of the inverse and direct morphism classes across any two Reedy structures
on `C` (possibly valued in distinct well-ordered degree scales `α` and `β`): `W₁ = W₁'` holds if
and only if `W₂ = W₂'`. -/
theorem prop₁_eq_iff_prop₂_eq (r : ReedyStructure W₁ W₂ α)
    {W₁' W₂' : MorphismProperty C} [W₁'.IsMultiplicative] [W₂'.IsMultiplicative]
    {β : Type*} [LinearOrder β] [OrderBot β] [SuccOrder β] [WellFoundedLT β]
    (r' : ReedyStructure W₁' W₂' β) :
    W₁ = W₁' ↔ W₂ = W₂' := by
  have := r.isOrthogonalFactorization
  have := r'.isOrthogonalFactorization
  exact MorphismProperty.IsOrthogonalFactorization.left_eq_iff_right_eq

/-- In a Reedy category, the inverse class `W₁` consists solely of identity morphisms if and only if
every morphism belongs to the direct class `W₂`. -/
theorem prop₁_eq_identities_iff_prop₂_eq_top (r : ReedyStructure W₁ W₂ α) :
    W₁ = MorphismProperty.identities C ↔ W₂ = ⊤ := by
  have := r.isOrthogonalFactorization
  rw [← r.isomorphisms_eq_identities]
  exact MorphismProperty.IsOrthogonalFactorization.left_eq_iff_right_eq
    (W₁ := W₁) (W₂ := W₂) (W₁' := MorphismProperty.isomorphisms C) (W₂' := ⊤)

/-- In a Reedy category, the direct class `W₂` consists solely of identity morphisms if and only if
every morphism belongs to the inverse class `W₁`. -/
theorem prop₂_eq_identities_iff_prop₁_eq_top (r : ReedyStructure W₁ W₂ α) :
    W₂ = MorphismProperty.identities C ↔ W₁ = ⊤ := by
  have := r.isOrthogonalFactorization
  rw [← r.isomorphisms_eq_identities]
  exact (MorphismProperty.IsOrthogonalFactorization.left_eq_iff_right_eq
    (W₁ := W₁) (W₂ := W₂) (W₁' := ⊤) (W₂' := MorphismProperty.isomorphisms C)).symm

end General

/-! ### Domain-authentic `[Nontrivial]` witnesses on `SimplexCategory` -/

section SimplexCategoryWitnesses

open scoped Simplicial

/-- `SimplexCategory` has distinct objects `⦋0⦌` and `⦋1⦌`. -/
theorem simplexCategory_nontrivial : Nontrivial SimplexCategory :=
  ⟨⦋0⦌, ⦋1⦌, fun h ↦ Nat.zero_ne_one (congrArg SimplexCategory.len h)⟩

/-- The codegeneracy `σ 0 : ⦋1⦌ ⟶ ⦋0⦌` in `SimplexCategory` is an epimorphism that is not a
monomorphism. -/
theorem simplexCategory_not_mono_σ_zero :
    ¬ MorphismProperty.monomorphisms SimplexCategory (SimplexCategory.σ (n := 0) 0) := by
  intro hm
  have : Mono (SimplexCategory.σ (n := 0) 0) := hm
  exact Nat.not_succ_le_zero 0 (SimplexCategory.le_of_mono (SimplexCategory.σ (n := 0) 0))

/-- The coface `δ 0 : ⦋0⦌ ⟶ ⦋1⦌` in `SimplexCategory` is a monomorphism that is not an
epimorphism. -/
theorem simplexCategory_not_epi_δ_zero :
    ¬ MorphismProperty.epimorphisms SimplexCategory (SimplexCategory.δ (n := 0) 0) := by
  intro he
  have : Epi (SimplexCategory.δ (n := 0) 0) := he
  exact Nat.not_succ_le_zero 0 (SimplexCategory.le_of_epi (SimplexCategory.δ (n := 0) 0))

/-- The codegeneracy `σ 0 : ⦋1⦌ ⟶ ⦋0⦌` has Reedy factorization degree `0`. -/
theorem simplexCategory_degHom_σ_zero :
    SimplexCategory.reedyStructure.degHom (SimplexCategory.σ (n := 0) 0) = 0 :=
  SimplexCategory.reedyStructure.degHom_of_prop₁
    (MorphismProperty.epimorphisms.infer_property _)

/-- The coface `δ 0 : ⦋0⦌ ⟶ ⦋1⦌` has Reedy factorization degree `0`. -/
theorem simplexCategory_degHom_δ_zero :
    SimplexCategory.reedyStructure.degHom (SimplexCategory.δ (n := 0) 0) = 0 :=
  SimplexCategory.reedyStructure.degHom_of_prop₂
    (MorphismProperty.monomorphisms.infer_property _)

/-- Active unique diagonal lifting witness on `SimplexCategory`: the codegeneracy
`σ 0 : ⦋1⦌ ⟶ ⦋0⦌` has `HasUniqueLiftingProperty` against the coface `δ 0 : ⦋0⦌ ⟶ ⦋1⦌`. -/
theorem simplexCategory_hasUniqueLiftingProperty_σ_δ :
    HasUniqueLiftingProperty (SimplexCategory.σ (n := 0) 0) (SimplexCategory.δ (n := 0) 0) :=
  SimplexCategory.reedyStructure.hasUniqueLiftingProperty
    (SimplexCategory.σ (n := 0) 0) (SimplexCategory.δ (n := 0) 0)
    (MorphismProperty.epimorphisms.infer_property _)
    (MorphismProperty.monomorphisms.infer_property _)

/-- The composite endomorphism `σ 0 ≫ δ 0 : ⦋1⦌ ⟶ ⦋1⦌` factors through `⦋0⦌` and therefore has
Reedy factorization degree `0`. -/
theorem simplexCategory_degHom_σ_comp_δ_zero :
    SimplexCategory.reedyStructure.degHom
      (SimplexCategory.σ (n := 0) 0 ≫ SimplexCategory.δ (n := 0) 0) = 0 :=
  SimplexCategory.reedyStructure.degHom_eq
    ⟨⦋0⦌, SimplexCategory.σ (n := 0) 0, SimplexCategory.δ (n := 0) 0, rfl,
      MorphismProperty.epimorphisms.infer_property _,
      MorphismProperty.monomorphisms.infer_property _⟩

/-- The endomorphism `σ 0 ≫ δ 0 : ⦋1⦌ ⟶ ⦋1⦌` is distinct from `𝟙 ⦋1⦌`. -/
theorem simplexCategory_σ_comp_δ_zero_ne_id :
    SimplexCategory.σ (n := 0) 0 ≫ SimplexCategory.δ (n := 0) 0 ≠ 𝟙 ⦋1⦌ := by
  rw [← SimplexCategory.reedyStructure.degHom_end_lt_iff, simplexCategory_degHom_σ_comp_δ_zero]
  exact Nat.zero_lt_one

/-- Concrete witness of a non-identity endomorphism of `⦋1⦌` in `SimplexCategory` strictly lowering
`degHom` to `0 < 1` and belonging to neither the inverse class nor the direct class. -/
theorem exists_simplexCategory_end_degHom_lt :
    ∃ f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌,
      f ≠ 𝟙 ⦋1⦌ ∧
        SimplexCategory.reedyStructure.degHom f = 0 ∧
        SimplexCategory.reedyStructure.degHom f < SimplexCategory.reedyStructure.deg ⦋1⦌ ∧
        ¬ MorphismProperty.epimorphisms SimplexCategory f ∧
        ¬ MorphismProperty.monomorphisms SimplexCategory f := by
  refine ⟨SimplexCategory.σ (n := 0) 0 ≫ SimplexCategory.δ (n := 0) 0,
    simplexCategory_σ_comp_δ_zero_ne_id, simplexCategory_degHom_σ_comp_δ_zero, ?_, ?_, ?_⟩
  · rw [simplexCategory_degHom_σ_comp_δ_zero]
    exact Nat.zero_lt_one
  · rw [← SimplexCategory.reedyStructure.degHom_lt_deg_right_iff,
      simplexCategory_degHom_σ_comp_δ_zero]
    exact Nat.zero_lt_one
  · rw [← SimplexCategory.reedyStructure.degHom_lt_deg_left_iff,
      simplexCategory_degHom_σ_comp_δ_zero]
    exact Nat.zero_lt_one

/-- Non-vacuity and separation witness for the Reedy orthogonal factorization system on
`SimplexCategory`: `SimplexCategory` is nontrivial, `(epimorphisms, monomorphisms)` is an
orthogonal factorization system with unique self-isomorphism `Iso.refl ⦋1⦌`, and both classes are
strictly intermediate between `identities SimplexCategory` and `⊤`. -/
theorem exists_simplexCategory_nontrivial_reedy :
    Nontrivial SimplexCategory ∧
      (MorphismProperty.epimorphisms SimplexCategory).IsOrthogonalFactorization
        (MorphismProperty.monomorphisms SimplexCategory) ∧
      (SimplexCategory.reedyStructure.uniqueIsoRefl ⦋1⦌).default = Iso.refl ⦋1⦌ ∧
      MorphismProperty.epimorphisms SimplexCategory ≠
        MorphismProperty.identities SimplexCategory ∧
      MorphismProperty.monomorphisms SimplexCategory ≠
        MorphismProperty.identities SimplexCategory ∧
      MorphismProperty.epimorphisms SimplexCategory ≠ ⊤ ∧
      MorphismProperty.monomorphisms SimplexCategory ≠ ⊤ := by
  have hepi_ne_top : MorphismProperty.epimorphisms SimplexCategory ≠ ⊤ := fun h ↦
    simplexCategory_not_epi_δ_zero (h ▸ trivial)
  have hmono_ne_top : MorphismProperty.monomorphisms SimplexCategory ≠ ⊤ := fun h ↦
    simplexCategory_not_mono_σ_zero (h ▸ trivial)
  refine ⟨simplexCategory_nontrivial, SimplexCategory.reedyStructure.isOrthogonalFactorization,
    SimplexCategory.reedyStructure.uniqueIsoRefl_default ⦋1⦌, ?_, ?_, hepi_ne_top, hmono_ne_top⟩
  · exact fun h ↦ hmono_ne_top
      (SimplexCategory.reedyStructure.prop₁_eq_identities_iff_prop₂_eq_top.mp h)
  · exact fun h ↦ hepi_ne_top
      (SimplexCategory.reedyStructure.prop₂_eq_identities_iff_prop₁_eq_top.mp h)

end SimplexCategoryWitnesses

end HomotopicalAlgebra.ReedyStructure
