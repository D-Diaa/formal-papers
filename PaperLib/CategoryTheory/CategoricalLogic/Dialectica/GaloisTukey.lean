module

public import PaperLib.CategoryTheory.CategoricalLogic.Dialectica.Simple
public import Mathlib.CategoryTheory.Subobject.Types
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Concrete Dialectica Categories and Galois–Tukey Problem Categories

This module develops the concrete relational Dialectica categories over `Type u` together with the
Vojtáš–Blass–Kolmogorov–Veloso Galois–Tukey problem-reduction categories, bridging them directly to
`PaperLib.CategoryTheory.SimpleDial (Type u)` and Mathlib's `CategoryTheory.Dial (Type u)`.

1. **Concrete Dialectica categories (`RelDial`, `TightRelDial`)**: uncoupled
   ($\mathrm{Dial}_2(\mathbf{Set})$) and coupled ($\mathrm{Dial}(\mathbf{Set})$) relational
   Dialectica categories, equivalences `PaperLib.CategoryTheory.RelDial.equivSimpleDialType` and
   `PaperLib.CategoryTheory.TightRelDial.equivDialType`, wide inclusion
   `PaperLib.CategoryTheory.RelDial.toTightRelDial` and natural isomorphism
   `PaperLib.CategoryTheory.RelDial.toTightRelDialCompEquivIso`, inhabited-source faithfulness,
   empty-source non-faithfulness, and finite non-empty non-fullness
   (`PaperLib.CategoryTheory.RelDial.not_full_toTightRelDial`,
   `PaperLib.CategoryTheory.SimpleDial.not_full_toDial_type`).
2. **Galois–Tukey problem categories (`GaloisTukeyCat`, `TightGaloisTukeyCat`)**: uncoupled and
   tightly coupled problem-reduction categories,
   `PaperLib.CategoryTheory.GaloisTukeyCat.toTightGaloisTukeyCat`, and faithfulness/non-fullness
   characterizations.
3. **Blass negation, transpose equivalence, and Galois–Tukey duality**: contravariant Blass
   negation equivalences, constructive covariant transpose equivalence
   `PaperLib.CategoryTheory.GaloisTukeyCat.equivRelDialTranspose`, preorder
   `PaperLib.CategoryTheory.GaloisTukeyCat.GaloisTukeyLe`, equivalence
   `PaperLib.CategoryTheory.GaloisTukeyCat.GaloisTukeyEquiv`, dual problem
   `PaperLib.CategoryTheory.GaloisTukeyCat.dual`, and self-duality
   `PaperLib.CategoryTheory.GaloisTukeyCat.dualEquivalence`.

## Main declarations

- `PaperLib.CategoryTheory.RelDial`, `PaperLib.CategoryTheory.RelDial.Hom`,
  `PaperLib.CategoryTheory.RelDial.isoMk`,
  `PaperLib.CategoryTheory.RelDial.equivSimpleDialType`,
  `PaperLib.CategoryTheory.TightRelDial`, `PaperLib.CategoryTheory.TightRelDial.Hom`,
  `PaperLib.CategoryTheory.TightRelDial.isoMk`,
  `PaperLib.CategoryTheory.TightRelDial.equivDialType`.
- `PaperLib.CategoryTheory.RelDial.toTightRelDial`,
  `PaperLib.CategoryTheory.RelDial.toTightRelDialCompEquivIso`,
  `PaperLib.CategoryTheory.RelDial.not_full_toTightRelDial`,
  `PaperLib.CategoryTheory.SimpleDial.not_full_toDial_type`.
- `PaperLib.CategoryTheory.GaloisTukeyCat`, `PaperLib.CategoryTheory.TightGaloisTukeyCat`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.toTightGaloisTukeyCat`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.not_full_toTightGaloisTukeyCat`.
- `PaperLib.CategoryTheory.GaloisTukeyCat.equivRelDialOp`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.equivSimpleDialTypeOp`,
  `PaperLib.CategoryTheory.TightGaloisTukeyCat.equivTightRelDialOp`,
  `PaperLib.CategoryTheory.TightGaloisTukeyCat.equivDialTypeOp`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.equivRelDialTranspose`.
- `PaperLib.CategoryTheory.GaloisTukeyCat.GaloisTukeyLe`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.GaloisTukeyEquiv`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.dual`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.dualFunctor`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.dualDualIso`,
  `PaperLib.CategoryTheory.GaloisTukeyCat.dualEquivalence`.

## References

- Andreas Blass, *Questions and answers -- a category arising in linear logic, complexity theory,
  and set theory*, 1995 (arXiv `math/9309208`, DOI `10.48550/arxiv.math/9309208`).
- Peter Vojtáš, *Generalized Galois-Tukey-connections between explicit relations on classical
  objects of real analysis*, Set Theory of the Reals, Israel Math. Conf. Proc. 6, pp. 619–643,
  American Mathematical Society, 1993.
- Valeria C. V. de Paiva, *A Dialectica-like model of linear logic*, Category Theory and Computer
  Science, LNCS 389, pp. 341–356, Springer-Verlag, 1989 (DOI `10.1007/BFb0018360`).
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Cambridge
  University Press, 1994 (DOI `10.1017/cbo9780511525858`).
-/

public section

open CategoryTheory Limits Opposite ConcreteCategory

namespace PaperLib.CategoryTheory

universe u

/-! ### Subobject Pullback Helpers in `Type u` -/

section SubobjectTypesHelpers

private lemma subtypeValMono {α : Type u} (s : Set α) : Mono (↾(Subtype.val : s → α)) :=
  (mono_iff_injective _).mpr Subtype.val_injective

private lemma subobjectEquivSet_symm_eq_mk {α : Type u} (s : Set α) :
    (Types.subobjectEquivSet α).symm s =
      @Subobject.mk _ _ α s (↾(Subtype.val : s → α)) (subtypeValMono s) := rfl

private lemma isPullback_preimage_subtype {A B : Type u} (g : A ⟶ B) (s : Set B) :
    IsPullback (↾fun x : (g ⁻¹' s : Set A) ↦ (⟨g x.1, x.2⟩ : s))
      (↾(Subtype.val : (g ⁻¹' s : Set A) → A)) (↾(Subtype.val : s → B)) g := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk
    (↾fun x : (g ⁻¹' s : Set A) ↦ (⟨g x.1, x.2⟩ : s))
    (↾(Subtype.val : (g ⁻¹' s : Set A) → A)) (by ext x; rfl)) ?_
  refine (PullbackCone.isLimitEquivBijective _).symm ⟨?_, ?_⟩
  · rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
    obtain rfl : a₁ = a₂ := _root_.congr_arg (fun q ↦ q.1.2) h; rfl
  · rintro ⟨⟨⟨b, hb⟩, a⟩, hba⟩
    exact ⟨⟨a, by simpa [Set.mem_preimage, hba.symm] using hb⟩,
      Subtype.ext (Prod.ext (Subtype.ext hba.symm) rfl)⟩

private lemma pullback_subobjectEquivSet_symm {A B : Type u} (g : A ⟶ B) (s : Set B) :
    (Subobject.pullback g).obj ((Types.subobjectEquivSet B).symm s) =
      (Types.subobjectEquivSet A).symm (g ⁻¹' s) := by
  have : Mono (↾(Subtype.val : s → B)) := subtypeValMono s
  have : Mono (↾(Subtype.val : (g ⁻¹' s : Set A) → A)) := subtypeValMono (g ⁻¹' s)
  rw [subobjectEquivSet_symm_eq_mk, subobjectEquivSet_symm_eq_mk]
  exact Subobject.pullback_obj_mk (isPullback_preimage_subtype g s)

private lemma subobjectEquivSet_pullback {A B : Type u} (g : A ⟶ B) (S : Subobject B) :
    Types.subobjectEquivSet A ((Subobject.pullback g).obj S) =
      g ⁻¹' (Types.subobjectEquivSet B S) := by
  apply (Types.subobjectEquivSet A).symm.injective
  rw [OrderIso.symm_apply_apply, ← pullback_subobjectEquivSet_symm, OrderIso.symm_apply_apply]

private lemma binaryProductIso_hom_injective {A B : Type u} {x y : A ⨯ B}
    (h : (Types.binaryProductIso A B).hom x = (Types.binaryProductIso A B).hom y) : x = y := by
  simpa [congr_hom (Types.binaryProductIso A B).hom_inv_id] using
    _root_.congr_arg (fun q ↦ (Types.binaryProductIso A B).inv q) h

private lemma binaryProductIso_inv_fst_snd {A B : Type u} (p : A ⨯ B) :
    (Types.binaryProductIso A B).inv
      ((Limits.prod.fst : A ⨯ B ⟶ A) p, (Limits.prod.snd : A ⨯ B ⟶ B) p) = p := by
  have hp : ((Limits.prod.fst : A ⨯ B ⟶ A) p, (Limits.prod.snd : A ⨯ B ⟶ B) p) =
      (Types.binaryProductIso A B).hom p :=
    Prod.ext (Types.binaryProductIso_hom_comp_fst_apply A B p).symm
      (Types.binaryProductIso_hom_comp_snd_apply A B p).symm
  rw [hp]; exact congr_hom (Types.binaryProductIso A B).hom_inv_id p

private lemma unit_rel_iff {A B : Type u} (R : Set (A × B)) (a : A) (b : B) :
    (Types.binaryProductIso A B).inv (a, b) ∈
      Types.subobjectEquivSet (A ⨯ B)
        ((Types.subobjectEquivSet (A ⨯ B)).symm
          {p | ((Limits.prod.fst : A ⨯ B ⟶ A) p, (Limits.prod.snd : A ⨯ B ⟶ B) p) ∈ R}) ↔
      (a, b) ∈ R := by simp

private lemma counit_rel_eq {A B : Type u} (R : Subobject (A ⨯ B)) :
    (Types.subobjectEquivSet (A ⨯ B)).symm
      {p : A ⨯ B | (Types.binaryProductIso A B).inv
        ((Limits.prod.fst : A ⨯ B ⟶ A) p, (Limits.prod.snd : A ⨯ B ⟶ B) p) ∈
          Types.subobjectEquivSet (A ⨯ B) R} = R := by
  have hset : {p : A ⨯ B | (Types.binaryProductIso A B).inv
      ((Limits.prod.fst : A ⨯ B ⟶ A) p, (Limits.prod.snd : A ⨯ B ⟶ B) p) ∈
        Types.subobjectEquivSet (A ⨯ B) R} = Types.subobjectEquivSet (A ⨯ B) R := by
    ext p; simp [binaryProductIso_inv_fst_snd]
  rw [hset, OrderIso.symm_apply_apply]

private lemma prod_map_binaryProductIso_inv {A₁ A₂ B₁ B₂ : Type u}
    (f₁ : A₁ ⟶ A₂) (f₂ : B₁ ⟶ B₂) (a : A₁) (b : B₁) :
    Limits.prod.map f₁ f₂ ((Types.binaryProductIso A₁ B₁).inv (a, b)) =
      (Types.binaryProductIso A₂ B₂).inv (f₁ a, f₂ b) := by
  apply binaryProductIso_hom_injective
  ext
  · rw [Types.binaryProductIso_hom_comp_fst_apply]
    exact (congr_hom (Limits.prod.map_fst f₁ f₂) _).trans (by simp)
  · rw [Types.binaryProductIso_hom_comp_snd_apply]
    exact (congr_hom (Limits.prod.map_snd f₁ f₂) _).trans (by simp)

private lemma prod_lift_fst_binaryProductIso_inv {A B C : Type u}
    (g : A ⨯ B ⟶ C) (a : A) (b : B) :
    Limits.prod.lift (Limits.prod.fst : A ⨯ B ⟶ A) g ((Types.binaryProductIso A B).inv (a, b)) =
      (Types.binaryProductIso A C).inv (a, g ((Types.binaryProductIso A B).inv (a, b))) := by
  apply binaryProductIso_hom_injective
  ext
  · rw [Types.binaryProductIso_hom_comp_fst_apply]; simp
  · rw [Types.binaryProductIso_hom_comp_snd_apply]
    exact (congr_hom (Limits.prod.lift_snd (Limits.prod.fst : A ⨯ B ⟶ A) g) _).trans (by simp)

end SubobjectTypesHelpers

/-! ### Uncoupled Concrete Relational Dialectica Category (`RelDial`) -/

/-- The uncoupled concrete relational Dialectica category $\mathrm{Dial}_2(\mathbf{Set})$ over
`Type u`. An object consists of carrier types `src` and `tgt` together with a binary relation
`rel : Set (src × tgt)`. -/
structure RelDial : Type (u + 1) where
  /-- The covariant source type. -/
  src : Type u
  /-- The contravariant target type. -/
  tgt : Type u
  /-- The binary relation between `src` and `tgt`, given as a subset of `src × tgt`. -/
  rel : Set (src × tgt)

namespace RelDial

/-- A morphism `(U, X, α) ⟶ (V, Y, β)` in `RelDial` consists of `f : U → V` and an uncoupled map
`F : Y → X` such that `(u, F y) ∈ α → (f u, y) ∈ β` for all `u : U` and `y : Y`. -/
@[ext]
structure Hom (X Y : RelDial.{u}) where
  /-- The covariant map on source types. -/
  f : X.src → Y.src
  /-- The contravariant map on target types. -/
  F : Y.tgt → X.tgt
  /-- Relational adjointness implication `∀ u y, (u, F y) ∈ X.rel → (f u, y) ∈ Y.rel`. -/
  cond : ∀ u y, (u, F y) ∈ X.rel → (f u, y) ∈ Y.rel

/-- Category structure on `RelDial.{u}`. -/
@[simps]
instance instCategory : Category RelDial.{u} where
  Hom := Hom
  id X := ⟨id, id, fun _ _ h ↦ h⟩
  comp φ ψ := ⟨ψ.f ∘ φ.f, φ.F ∘ ψ.F, fun u z h ↦ ψ.cond (φ.f u) z (φ.cond u (ψ.F z) h)⟩

/-- Morphisms in `RelDial.{u}` are determined by their forward and backward functions. -/
@[ext]
theorem hom_ext {X Y : RelDial.{u}} {φ ψ : X ⟶ Y} (hf : φ.f = ψ.f) (hF : φ.F = ψ.F) :
    φ = ψ :=
  Hom.ext hf hF

/-- Construct an isomorphism in `RelDial.{u}` from equivalences on `src` and `tgt` preserving the
relation. -/
@[expose, simps]
def isoMk {X Y : RelDial.{u}} (e₁ : X.src ≃ Y.src) (e₂ : X.tgt ≃ Y.tgt)
    (hrel : ∀ u x, (u, x) ∈ X.rel ↔ (e₁ u, e₂ x) ∈ Y.rel) : X ≅ Y where
  hom := ⟨e₁, e₂.symm, fun u y h ↦ by simpa using (hrel u (e₂.symm y)).mp h⟩
  inv := ⟨e₁.symm, e₂, fun v x h ↦ (hrel (e₁.symm v) x).mpr (by simpa using h)⟩
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- Forward functor of the categorical equivalence `RelDial.{u} ≌ SimpleDial (Type u)`. -/
@[expose, simps]
noncomputable def toSimpleDialType : RelDial.{u} ⥤ SimpleDial (Type u) where
  obj X := ⟨X.src, X.tgt, (Types.subobjectEquivSet (X.src ⨯ X.tgt)).symm
    {p | ((Limits.prod.fst : X.src ⨯ X.tgt ⟶ X.src) p,
      (Limits.prod.snd : X.src ⨯ X.tgt ⟶ X.tgt) p) ∈ X.rel}⟩
  map {X Y} φ := ⟨↾φ.f, ↾φ.F, by
    rw [← (Types.subobjectEquivSet (X.src ⨯ Y.tgt)).le_iff_le,
      subobjectEquivSet_pullback, subobjectEquivSet_pullback,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    intro p hp
    rw [← binaryProductIso_inv_fst_snd p] at hp ⊢
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, prod_map_binaryProductIso_inv,
      Types.binaryProductIso_inv_comp_fst_apply,
      Types.binaryProductIso_inv_comp_snd_apply] at hp ⊢
    exact φ.cond _ _ hp⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Inverse functor of the categorical equivalence `RelDial.{u} ≌ SimpleDial (Type u)`. -/
@[expose, simps]
noncomputable def ofSimpleDialType : SimpleDial (Type u) ⥤ RelDial.{u} where
  obj Y := ⟨Y.src, Y.tgt, {p | (Types.binaryProductIso Y.src Y.tgt).inv p ∈
      Types.subobjectEquivSet (Y.src ⨯ Y.tgt) Y.rel}⟩
  map {Y₁ Y₂} ψ := ⟨ψ.f, ψ.F, fun u y hu ↦ by
    have hle := (Types.subobjectEquivSet (Y₁.src ⨯ Y₂.tgt)).monotone (SimpleDial.Hom.le ψ)
    rw [subobjectEquivSet_pullback, subobjectEquivSet_pullback] at hle
    have hp : (Types.binaryProductIso Y₁.src Y₂.tgt).inv (u, y) ∈
        (Limits.prod.map (𝟙 Y₁.src) ψ.F) ⁻¹'
          Types.subobjectEquivSet (Y₁.src ⨯ Y₁.tgt) Y₁.rel := by
      simp only [Set.mem_preimage]; rw [prod_map_binaryProductIso_inv]; exact hu
    have hp' := hle hp
    simp only [Set.mem_preimage] at hp'; rw [prod_map_binaryProductIso_inv] at hp'; exact hp'⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Categorical equivalence between the concrete uncoupled relational category `RelDial.{u}` and
`SimpleDial (Type u)`. -/
@[expose, simps]
noncomputable def equivSimpleDialType : RelDial.{u} ≌ SimpleDial (Type u) where
  functor := toSimpleDialType
  inverse := ofSimpleDialType
  unitIso := NatIso.ofComponents
    (fun X ↦ ⟨⟨id, id, fun u x h ↦ by exact (unit_rel_iff X.rel u x).mpr h⟩,
      ⟨id, id, fun u x h ↦ by exact (unit_rel_iff X.rel u x).mp h⟩, rfl, rfl⟩)
    (fun _ ↦ by ext <;> rfl)
  counitIso := NatIso.ofComponents
    (fun Y ↦ {
      hom := ⟨𝟙 Y.src, 𝟙 Y.tgt, by
        change (Subobject.pullback (Limits.prod.map (𝟙 Y.src) (𝟙 Y.tgt))).obj
            ((Types.subobjectEquivSet (Y.src ⨯ Y.tgt)).symm
              {p : Y.src ⨯ Y.tgt | (Types.binaryProductIso Y.src Y.tgt).inv
                ((Limits.prod.fst : Y.src ⨯ Y.tgt ⟶ Y.src) p,
                  (Limits.prod.snd : Y.src ⨯ Y.tgt ⟶ Y.tgt) p) ∈
                Types.subobjectEquivSet (Y.src ⨯ Y.tgt) Y.rel}) ≤
          (Subobject.pullback (Limits.prod.map (𝟙 Y.src) (𝟙 Y.tgt))).obj Y.rel
        rw [counit_rel_eq]⟩
      inv := ⟨𝟙 Y.src, 𝟙 Y.tgt, by
        change (Subobject.pullback (Limits.prod.map (𝟙 Y.src) (𝟙 Y.tgt))).obj Y.rel ≤
          (Subobject.pullback (Limits.prod.map (𝟙 Y.src) (𝟙 Y.tgt))).obj
            ((Types.subobjectEquivSet (Y.src ⨯ Y.tgt)).symm
              {p : Y.src ⨯ Y.tgt | (Types.binaryProductIso Y.src Y.tgt).inv
                ((Limits.prod.fst : Y.src ⨯ Y.tgt ⟶ Y.src) p,
                  (Limits.prod.snd : Y.src ⨯ Y.tgt ⟶ Y.tgt) p) ∈
                Types.subobjectEquivSet (Y.src ⨯ Y.tgt) Y.rel})
        rw [counit_rel_eq]⟩
      hom_inv_id := rfl
      inv_hom_id := rfl
    })
    (fun _ ↦ by ext <;> rfl)
  functor_unitIso_comp _ := by ext <;> rfl

end RelDial

/-! ### Coupled Concrete Relational Dialectica Category (`TightRelDial`) -/

/-- The coupled concrete relational Dialectica category $\mathrm{Dial}(\mathbf{Set})$ over
`Type u`, corresponding to de Paiva's $DC$ construction over sets. -/
structure TightRelDial : Type (u + 1) where
  /-- The covariant source type. -/
  src : Type u
  /-- The contravariant target type. -/
  tgt : Type u
  /-- The binary relation between `src` and `tgt`, given as a subset of `src × tgt`. -/
  rel : Set (src × tgt)

namespace TightRelDial

/-- A morphism `(U, X, α) ⟶ (V, Y, β)` in `TightRelDial` consists of `f : U → V` and a coupled
witness map `F : U × Y → X` such that `(u, F (u, y)) ∈ α → (f u, y) ∈ β` for all `u : U` and
`y : Y`. -/
@[ext]
structure Hom (X Y : TightRelDial.{u}) where
  /-- The covariant map on source types. -/
  f : X.src → Y.src
  /-- The coupled contravariant witness map `X.src × Y.tgt → X.tgt`. -/
  F : X.src × Y.tgt → X.tgt
  /-- Relational Dialectica condition `∀ u y, (u, F (u, y)) ∈ X.rel → (f u, y) ∈ Y.rel`. -/
  cond : ∀ u y, (u, F (u, y)) ∈ X.rel → (f u, y) ∈ Y.rel

/-- Category structure on `TightRelDial.{u}`. -/
@[simps]
instance instCategory : Category TightRelDial.{u} where
  Hom := Hom
  id X := ⟨id, _root_.Prod.snd, fun _ _ h ↦ h⟩
  comp φ ψ := {
    f := ψ.f ∘ φ.f
    F := fun p ↦ φ.F (p.1, ψ.F (φ.f p.1, p.2))
    cond := fun u z h ↦ ψ.cond (φ.f u) z (φ.cond u (ψ.F (φ.f u, z)) h)
  }

/-- Morphisms in `TightRelDial.{u}` are determined by their forward and coupled backward maps. -/
@[ext]
theorem hom_ext {X Y : TightRelDial.{u}} {φ ψ : X ⟶ Y} (hf : φ.f = ψ.f) (hF : φ.F = ψ.F) :
    φ = ψ :=
  Hom.ext hf hF

/-- Construct an isomorphism in `TightRelDial.{u}` from equivalences on `src` and `tgt` preserving
the relation. -/
@[expose, simps]
def isoMk {X Y : TightRelDial.{u}} (e₁ : X.src ≃ Y.src) (e₂ : X.tgt ≃ Y.tgt)
    (hrel : ∀ u x, (u, x) ∈ X.rel ↔ (e₁ u, e₂ x) ∈ Y.rel) : X ≅ Y where
  hom := ⟨e₁, fun p ↦ e₂.symm p.2, fun u y h ↦ by simpa using (hrel u (e₂.symm y)).mp h⟩
  inv := ⟨e₁.symm, fun p ↦ e₂ p.2, fun v x h ↦ (hrel (e₁.symm v) x).mpr (by simpa using h)⟩
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- Forward functor of the categorical equivalence `TightRelDial.{u} ≌ Dial (Type u)`. -/
@[expose, simps]
noncomputable def toDialType : TightRelDial.{u} ⥤ Dial (Type u) where
  obj X := ⟨X.src, X.tgt, (Types.subobjectEquivSet (X.src ⨯ X.tgt)).symm
    {p | ((Limits.prod.fst : X.src ⨯ X.tgt ⟶ X.src) p,
      (Limits.prod.snd : X.src ⨯ X.tgt ⟶ X.tgt) p) ∈ X.rel}⟩
  map {X Y} φ := ⟨↾φ.f, (Types.binaryProductIso X.src Y.tgt).hom ≫ ↾φ.F, by
    rw [← (Types.subobjectEquivSet (X.src ⨯ Y.tgt)).le_iff_le,
      subobjectEquivSet_pullback, subobjectEquivSet_pullback,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    intro p hp
    rw [← binaryProductIso_inv_fst_snd p] at hp ⊢
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, prod_lift_fst_binaryProductIso_inv,
      prod_map_binaryProductIso_inv, Types.binaryProductIso_inv_comp_fst_apply,
      Types.binaryProductIso_inv_comp_snd_apply] at hp ⊢
    simp only [types_comp_apply, Iso.inv_hom_id_apply, types_id_apply] at hp ⊢
    exact φ.cond _ _ hp⟩
  map_id X := by
    refine Dial.hom_ext rfl ?_
    change (Types.binaryProductIso X.src X.tgt).hom ≫ ↾_root_.Prod.snd = Limits.prod.snd
    exact Types.binaryProductIso_hom_comp_snd X.src X.tgt
  map_comp {X Y Z} φ ψ := by
    refine Dial.hom_ext rfl ?_
    rw [← cancel_epi (Types.binaryProductIso X.src Z.tgt).inv]
    ext ⟨u, z⟩
    simp only [Iso.inv_hom_id_assoc, Dial.comp_F]
    change φ.F (u, ψ.F (φ.f u, z)) =
      φ.F ((Types.binaryProductIso X.src Y.tgt).hom
        (Limits.prod.lift (Limits.prod.fst : X.src ⨯ Z.tgt ⟶ X.src)
          (Limits.prod.map (↾φ.f) (𝟙 Z.tgt) ≫
            ((Types.binaryProductIso Y.src Z.tgt).hom ≫ ↾ψ.F))
          ((Types.binaryProductIso X.src Z.tgt).inv (u, z))))
    congr 1; ext
    · simp
    · rw [Types.binaryProductIso_hom_comp_snd_apply, prod_lift_fst_binaryProductIso_inv]
      simp [prod_map_binaryProductIso_inv]

/-- Inverse functor of the categorical equivalence `TightRelDial.{u} ≌ Dial (Type u)`. -/
@[expose, simps]
noncomputable def ofDialType : Dial (Type u) ⥤ TightRelDial.{u} where
  obj Y := ⟨Y.src, Y.tgt, {p | (Types.binaryProductIso Y.src Y.tgt).inv p ∈
      Types.subobjectEquivSet (Y.src ⨯ Y.tgt) Y.rel}⟩
  map {Y₁ Y₂} ψ := ⟨ψ.f, fun p ↦ ψ.F ((Types.binaryProductIso Y₁.src Y₂.tgt).inv p), fun u y hu ↦ by
    have hle := (Types.subobjectEquivSet (Y₁.src ⨯ Y₂.tgt)).monotone (Dial.Hom.le ψ)
    rw [subobjectEquivSet_pullback, subobjectEquivSet_pullback] at hle
    have hp : (Types.binaryProductIso Y₁.src Y₂.tgt).inv (u, y) ∈
        (Limits.prod.lift (Limits.prod.fst : Y₁.src ⨯ Y₂.tgt ⟶ Y₁.src) ψ.F) ⁻¹'
          Types.subobjectEquivSet (Y₁.src ⨯ Y₁.tgt) Y₁.rel := by
      simp only [Set.mem_preimage]; rw [prod_lift_fst_binaryProductIso_inv]; exact hu
    have hp' := hle hp
    simp only [Set.mem_preimage] at hp'; rw [prod_map_binaryProductIso_inv] at hp'; exact hp'⟩
  map_id _ := by refine Hom.ext rfl ?_; funext ⟨_, _⟩; simp
  map_comp _ _ := by
    refine Hom.ext rfl ?_; funext ⟨_, _⟩
    simp [prod_lift_fst_binaryProductIso_inv, prod_map_binaryProductIso_inv]

/-- Categorical equivalence between the coupled concrete relational category `TightRelDial.{u}` and
Mathlib's `Dial (Type u)`. -/
@[expose, simps]
noncomputable def equivDialType : TightRelDial.{u} ≌ Dial (Type u) where
  functor := toDialType
  inverse := ofDialType
  unitIso := NatIso.ofComponents
    (fun X ↦ ⟨⟨id, _root_.Prod.snd, fun u x h ↦ by exact (unit_rel_iff X.rel u x).mpr h⟩,
      ⟨id, _root_.Prod.snd, fun u x h ↦ by exact (unit_rel_iff X.rel u x).mp h⟩, rfl, rfl⟩)
    (fun _ ↦ by refine Hom.ext rfl ?_; funext ⟨_, _⟩; simp [toDialType, ofDialType])
  counitIso := NatIso.ofComponents
    (fun Y ↦ {
      hom := ⟨𝟙 Y.src, Limits.prod.snd, by
        change (Subobject.pullback (Limits.prod.lift Limits.prod.fst Limits.prod.snd)).obj
            ((Types.subobjectEquivSet (Y.src ⨯ Y.tgt)).symm
              {p : Y.src ⨯ Y.tgt | (Types.binaryProductIso Y.src Y.tgt).inv
                ((Limits.prod.fst : Y.src ⨯ Y.tgt ⟶ Y.src) p,
                  (Limits.prod.snd : Y.src ⨯ Y.tgt ⟶ Y.tgt) p) ∈
                Types.subobjectEquivSet (Y.src ⨯ Y.tgt) Y.rel}) ≤
          (Subobject.pullback (Limits.prod.map (𝟙 Y.src) (𝟙 Y.tgt))).obj Y.rel
        rw [counit_rel_eq]; simp⟩
      inv := ⟨𝟙 Y.src, prod.snd, by
        change (Subobject.pullback (prod.lift prod.fst prod.snd)).obj Y.rel ≤
          (Subobject.pullback (prod.map (𝟙 Y.src) (𝟙 Y.tgt))).obj
            ((Types.subobjectEquivSet (Y.src ⨯ Y.tgt)).symm
              {p : Y.src ⨯ Y.tgt | (Types.binaryProductIso Y.src Y.tgt).inv
                ((prod.fst : Y.src ⨯ Y.tgt ⟶ Y.src) p, (prod.snd : Y.src ⨯ Y.tgt ⟶ Y.tgt) p) ∈
                Types.subobjectEquivSet (Y.src ⨯ Y.tgt) Y.rel})
        rw [counit_rel_eq]; simp⟩
      hom_inv_id := Dial.hom_ext rfl (by
        change prod.lift prod.fst (prod.map (𝟙 Y.src) (𝟙 Y.tgt) ≫ prod.snd) ≫ prod.snd = prod.snd
        simp)
      inv_hom_id := Dial.hom_ext rfl (by
        change prod.lift prod.fst (prod.map (𝟙 Y.src) (𝟙 Y.tgt) ≫ prod.snd) ≫ prod.snd = prod.snd
        simp)
    })
    (fun {Y₁ Y₂} _ ↦ Dial.hom_ext rfl (by
      dsimp [ofDialType, toDialType]
      rw [← cancel_epi (Types.binaryProductIso Y₁.src Y₂.tgt).inv]; ext ⟨_, _⟩; simp))
  functor_unitIso_comp X := Dial.hom_ext rfl (by
    change prod.lift prod.fst (prod.map (𝟙 X.src) (𝟙 X.tgt) ≫ prod.snd) ≫
      ((Types.binaryProductIso X.src X.tgt).hom ≫ ↾_root_.Prod.snd) = prod.snd
    simp)

end TightRelDial

/-! ### Wide Inclusion `RelDial ⥤ TightRelDial` and Sharpness Theorems -/

namespace RelDial

/-- Wide functor from the uncoupled relational Dialectica category `RelDial.{u}` to the coupled
category `TightRelDial.{u}`, sending `(f, F)` to `(f, fun p ↦ F p.2)`. -/
@[expose, simps]
def toTightRelDial : RelDial.{u} ⥤ TightRelDial.{u} where
  obj X := ⟨X.src, X.tgt, X.rel⟩
  map φ := ⟨φ.f, fun p ↦ φ.F p.2, fun u y h ↦ φ.cond u y h⟩
  map_id _ := by ext <;> rfl
  map_comp _ := by intros; ext <;> rfl

/-- Equivalence of object types induced by `RelDial.toTightRelDial`. -/
@[expose, simps]
def objEquivTightRelDial : RelDial.{u} ≃ TightRelDial.{u} :=
  ⟨fun X ↦ ⟨X.src, X.tgt, X.rel⟩, fun X ↦ ⟨X.src, X.tgt, X.rel⟩,
    fun X ↦ by cases X; rfl, fun X ↦ by cases X; rfl⟩

/-- The wide functor `RelDial.toTightRelDial` is bijective on objects. -/
theorem toTightRelDial_obj_bijective : Function.Bijective toTightRelDial.{u}.obj :=
  objEquivTightRelDial.bijective

/-- The wide functor `RelDial.toTightRelDial` is essentially surjective. -/
instance instEssSurjToTightRelDial : toTightRelDial.{u}.EssSurj where
  mem_essImage Y := ⟨⟨Y.src, Y.tgt, Y.rel⟩, ⟨by cases Y; exact Iso.refl _⟩⟩

/-- Canonical natural isomorphism identifying the concrete wide inclusion
`RelDial.toTightRelDial.{u}` with `SimpleDial.toDial (Type u)` across the equivalences
`RelDial.equivSimpleDialType` and `TightRelDial.equivDialType`. -/
noncomputable def toTightRelDialCompEquivIso :
    toTightRelDial.{u} ⋙ TightRelDial.equivDialType.{u}.functor ≅
      equivSimpleDialType.{u}.functor ⋙ SimpleDial.toDial (Type u) :=
  NatIso.ofComponents
    (fun X ↦ Iso.refl ((toTightRelDial.{u} ⋙ TightRelDial.equivDialType.{u}.functor).obj X))
    (fun {X Y} φ ↦ Dial.hom_ext rfl (by
      change prod.lift prod.fst (prod.map (↾φ.f) (𝟙 Y.tgt) ≫ prod.snd) ≫
          ((Types.binaryProductIso X.src Y.tgt).hom ≫ ↾(fun p : X.src × Y.tgt ↦ φ.F p.2)) =
        prod.lift prod.fst (prod.map (𝟙 X.src) (𝟙 Y.tgt) ≫ (prod.snd ≫ ↾φ.F)) ≫ prod.snd
      rw [← cancel_epi (Types.binaryProductIso X.src Y.tgt).inv]
      ext ⟨_, _⟩; simp))

/-- Whenever `X.src` is inhabited, `RelDial.toTightRelDial` is injective on `X ⟶ Y`. -/
theorem toTightRelDial_map_injective (X Y : RelDial.{u}) [Nonempty X.src] :
    Function.Injective (toTightRelDial.map (X := X) (Y := Y)) := by
  intro φ₁ φ₂ h
  obtain ⟨u₀⟩ := ‹Nonempty X.src›
  exact hom_ext (_root_.congr_arg TightRelDial.Hom.f h)
    (funext fun y ↦ congr_fun (_root_.congr_arg TightRelDial.Hom.F h) (u₀, y))

/-- Object property on `RelDial.{u}` selecting objects with nonempty `src`. -/
@[expose]
def hasNonemptySrc : ObjectProperty RelDial.{u} := fun X ↦ Nonempty X.src

lemma hasNonemptySrc_def (X : RelDial.{u}) : hasNonemptySrc X = Nonempty X.src := rfl

@[simp, grind =]
theorem hasNonemptySrc_iff (X : RelDial.{u}) : hasNonemptySrc X ↔ Nonempty X.src := Iff.rfl

/-- Restricted to objects with nonempty source, `RelDial.toTightRelDial` is faithful. -/
instance instFaithfulHasNonemptySrcToTightRelDial :
    (hasNonemptySrc.{u}.ι ⋙ toTightRelDial.{u}).Faithful where
  map_injective {X Y} _ _ h := by
    have instNonempty : Nonempty X.obj.src := X.property
    exact hasNonemptySrc.hom_ext (toTightRelDial_map_injective X.obj Y.obj h)

/-- Global faithfulness fails for `RelDial.toTightRelDial` because an empty source type `PEmpty`
collapses distinct backward maps `PUnit → ULift Bool` upon pairing with `PEmpty`. -/
theorem not_faithful_toTightRelDial : ¬ Nonempty (toTightRelDial.{u}.Faithful) := by
  rintro ⟨hfaith⟩
  let X : RelDial.{u} := ⟨PEmpty.{u + 1}, ULift.{u} Bool, ∅⟩
  let Y : RelDial.{u} := ⟨PEmpty.{u + 1}, PUnit.{u + 1}, ∅⟩
  let φ₁ : X ⟶ Y := ⟨id, fun _ ↦ ULift.up true, fun u ↦ u.elim⟩
  let φ₂ : X ⟶ Y := ⟨id, fun _ ↦ ULift.up false, fun u ↦ u.elim⟩
  have hmap : toTightRelDial.map φ₁ = toTightRelDial.map φ₂ :=
    TightRelDial.Hom.ext (funext fun u ↦ u.elim) (funext fun u ↦ u.1.elim)
  have hval : ULift.up.{u} true = ULift.up.{u} false :=
    congr_fun (_root_.congr_arg Hom.F (hfaith.map_injective hmap)) PUnit.unit
  exact Bool.noConfusion (ULift.up.inj hval)

/-- The wide functor `RelDial.toTightRelDial` is not full, even between objects whose carrier types
are finite and nonempty: `(ULift Bool, ULift Bool, Eq)` admits a coupled morphism to
`(ULift Bool, PUnit, ∅)` via `F(u, _) = !u`, whereas no uncoupled morphism exists. -/
theorem not_full_toTightRelDial : ¬ Nonempty (toTightRelDial.{u}.Full) := by
  rintro ⟨hfull⟩
  let X : RelDial.{u} := ⟨ULift.{u} Bool, ULift.{u} Bool, {p | p.1 = p.2}⟩
  let Y : RelDial.{u} := ⟨ULift.{u} Bool, PUnit.{u + 1}, ∅⟩
  let ψ : toTightRelDial.obj X ⟶ toTightRelDial.obj Y :=
    ⟨id, fun p ↦ ULift.up (!p.1.down), fun u _ hu ↦ by
      cases hb : u.down <;>
        · have hdown := _root_.congr_arg ULift.down hu; simp [hb] at hdown⟩
  let φ : X ⟶ Y := toTightRelDial.preimage ψ
  exact φ.cond (φ.F PUnit.unit) PUnit.unit rfl

end RelDial

namespace SimpleDial

/-- Global faithfulness fails for `SimpleDial.toDial (Type u)` on unconstrained objects because
`PEmpty ⨯ PUnit` is empty in `Type u`. -/
theorem not_faithful_toDial_type : ¬ Nonempty ((SimpleDial.toDial (Type u)).Faithful) := by
  rintro ⟨hfaith⟩
  have hcomp : (RelDial.equivSimpleDialType.{u}.functor ⋙ SimpleDial.toDial (Type u)).Faithful :=
    Functor.Faithful.comp _ _
  have hiso : (RelDial.toTightRelDial.{u} ⋙ TightRelDial.equivDialType.{u}.functor).Faithful :=
    Functor.Faithful.of_iso RelDial.toTightRelDialCompEquivIso.{u}.symm
  exact RelDial.not_faithful_toTightRelDial.{u}
    ⟨Functor.Faithful.of_comp _ TightRelDial.equivDialType.{u}.functor⟩

/-- The wide functor `SimpleDial.toDial (Type u)` is not full. -/
theorem not_full_toDial_type : ¬ Nonempty ((SimpleDial.toDial (Type u)).Full) := by
  rintro ⟨hfull⟩
  have hcomp : (RelDial.equivSimpleDialType.{u}.functor ⋙ SimpleDial.toDial (Type u)).Full :=
    Functor.Full.comp _ _
  have hiso : (RelDial.toTightRelDial.{u} ⋙ TightRelDial.equivDialType.{u}.functor).Full :=
    Functor.Full.of_iso RelDial.toTightRelDialCompEquivIso.{u}.symm
  exact RelDial.not_full_toTightRelDial.{u}
    ⟨Functor.Full.of_comp_faithful _ TightRelDial.equivDialType.{u}.functor⟩

end SimpleDial

/-! ### Galois–Tukey Problem-Reduction Categories (`GaloisTukeyCat`, `TightGaloisTukeyCat`) -/

/-- The category of Kolmogorov–Blass–Vojtáš problems and uncoupled Galois–Tukey reductions over
`Type u`. An object `P` consists of a type `inst` of problem instances, a type `sol` of candidate
solutions, and a binary solution relation `rel : Set (inst × sol)`. -/
structure GaloisTukeyCat : Type (u + 1) where
  /-- The type of problem instances. -/
  inst : Type u
  /-- The type of candidate solutions. -/
  sol : Type u
  /-- The binary relation `(z, s) ∈ rel` asserting that `s` solves instance `z`. -/
  rel : Set (inst × sol)

namespace GaloisTukeyCat

/-- A morphism `Q ⟶ P` in `GaloisTukeyCat` is an uncoupled Galois–Tukey reduction of problem `P`
to problem `Q`, consisting of an instance translation `f : P.inst → Q.inst` and a solution recovery
map `F : Q.sol → P.sol` such that every `Q`-solution `t` of `f z` yields a `P`-solution `F t` of
`z`. -/
@[ext]
structure Hom (Q P : GaloisTukeyCat.{u}) where
  /-- Instance translation map sending an instance of `P` to an instance of `Q`. -/
  f : P.inst → Q.inst
  /-- Solution recovery map sending a solution of `Q` to a solution of `P`. -/
  F : Q.sol → P.sol
  /-- Soundness of the reduction: `∀ z t, (f z, t) ∈ Q.rel → (z, F t) ∈ P.rel`. -/
  cond : ∀ z t, (f z, t) ∈ Q.rel → (z, F t) ∈ P.rel

/-- Category structure on `GaloisTukeyCat.{u}`. -/
@[simps]
instance instCategory : Category GaloisTukeyCat.{u} where
  Hom := Hom
  id P := ⟨id, id, fun _ _ h ↦ h⟩
  comp g h := ⟨g.f ∘ h.f, h.F ∘ g.F, fun z w hq ↦ h.cond z (g.F w) (g.cond (h.f z) w hq)⟩

/-- Morphisms in `GaloisTukeyCat.{u}` are determined by their translation and recovery maps. -/
@[ext]
theorem hom_ext {Q P : GaloisTukeyCat.{u}} {φ ψ : Q ⟶ P} (hf : φ.f = ψ.f) (hF : φ.F = ψ.F) :
    φ = ψ :=
  Hom.ext hf hF

/-- Construct an isomorphism in `GaloisTukeyCat.{u}` from equivalences on instances and solutions
that preserve the solution relation. -/
@[expose, simps]
def isoMk {Q P : GaloisTukeyCat.{u}} (e₁ : Q.inst ≃ P.inst) (e₂ : Q.sol ≃ P.sol)
    (hrel : ∀ y t, (y, t) ∈ Q.rel ↔ (e₁ y, e₂ t) ∈ P.rel) : Q ≅ P where
  hom := ⟨e₁.symm, e₂, fun z t h ↦ by simpa using (hrel (e₁.symm z) t).mp h⟩
  inv := ⟨e₁, e₂.symm, fun y s h ↦ (hrel y (e₂.symm s)).mpr (by simpa using h)⟩
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

end GaloisTukeyCat

/-- The category of problems and tightly coupled reductions (Veloso tightly coupled links) over
`Type u`, in which the solution recovery map `F : P.inst × Q.sol → P.sol` may also inspect the
original problem instance in `P.inst`. -/
structure TightGaloisTukeyCat : Type (u + 1) where
  /-- The type of problem instances. -/
  inst : Type u
  /-- The type of candidate solutions. -/
  sol : Type u
  /-- The binary relation `(z, s) ∈ rel` asserting that `s` solves instance `z`. -/
  rel : Set (inst × sol)

namespace TightGaloisTukeyCat

/-- A morphism `Q ⟶ P` in `TightGaloisTukeyCat` reduces problem `P` to problem `Q` via an instance
translation `f : P.inst → Q.inst` and a coupled recovery map `F : P.inst × Q.sol → P.sol`
satisfying `∀ z t, (f z, t) ∈ Q.rel → (z, F (z, t)) ∈ P.rel`. -/
@[ext]
structure Hom (Q P : TightGaloisTukeyCat.{u}) where
  /-- Instance translation map sending an instance of `P` to an instance of `Q`. -/
  f : P.inst → Q.inst
  /-- Coupled solution recovery map `P.inst × Q.sol → P.sol`. -/
  F : P.inst × Q.sol → P.sol
  /-- Soundness of the tightly coupled reduction:
  `∀ z t, (f z, t) ∈ Q.rel → (z, F (z, t)) ∈ P.rel`. -/
  cond : ∀ z t, (f z, t) ∈ Q.rel → (z, F (z, t)) ∈ P.rel

/-- Category structure on `TightGaloisTukeyCat.{u}`. -/
@[simps]
instance instCategory : Category TightGaloisTukeyCat.{u} where
  Hom := Hom
  id P := ⟨id, _root_.Prod.snd, fun _ _ h ↦ h⟩
  comp g h := {
    f := g.f ∘ h.f
    F := fun p ↦ h.F (p.1, g.F (h.f p.1, p.2))
    cond := fun z w hr ↦ h.cond z (g.F (h.f z, w)) (g.cond (h.f z) w hr)
  }

/-- Morphisms in `TightGaloisTukeyCat.{u}` are determined by their translation and coupled recovery
maps. -/
@[ext]
theorem hom_ext {Q P : TightGaloisTukeyCat.{u}} {φ ψ : Q ⟶ P} (hf : φ.f = ψ.f) (hF : φ.F = ψ.F) :
    φ = ψ :=
  Hom.ext hf hF

/-- Construct an isomorphism in `TightGaloisTukeyCat.{u}` from equivalences on instances and
solutions preserving the solution relation. -/
@[expose, simps]
def isoMk {Q P : TightGaloisTukeyCat.{u}} (e₁ : Q.inst ≃ P.inst) (e₂ : Q.sol ≃ P.sol)
    (hrel : ∀ y t, (y, t) ∈ Q.rel ↔ (e₁ y, e₂ t) ∈ P.rel) : Q ≅ P where
  hom := ⟨e₁.symm, fun p ↦ e₂ p.2, fun z t h ↦ by simpa using (hrel (e₁.symm z) t).mp h⟩
  inv := ⟨e₁, fun p ↦ e₂.symm p.2, fun y s h ↦ (hrel y (e₂.symm s)).mpr (by simpa using h)⟩
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

end TightGaloisTukeyCat

namespace GaloisTukeyCat

/-- Wide functor embedding uncoupled Galois–Tukey problem reductions into tightly coupled problem
reductions by ignoring the original instance during recovery. -/
@[expose, simps]
def toTightGaloisTukeyCat : GaloisTukeyCat.{u} ⥤ TightGaloisTukeyCat.{u} where
  obj P := ⟨P.inst, P.sol, P.rel⟩
  map φ := ⟨φ.f, fun p ↦ φ.F p.2, fun z t h ↦ φ.cond z t h⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Equivalence of object types induced by `GaloisTukeyCat.toTightGaloisTukeyCat`. -/
@[expose, simps]
def objEquivTightGaloisTukeyCat : GaloisTukeyCat.{u} ≃ TightGaloisTukeyCat.{u} :=
  ⟨fun P ↦ ⟨P.inst, P.sol, P.rel⟩, fun P ↦ ⟨P.inst, P.sol, P.rel⟩,
    fun P ↦ by cases P; rfl, fun P ↦ by cases P; rfl⟩

/-- The wide functor `GaloisTukeyCat.toTightGaloisTukeyCat` is bijective on objects. -/
theorem toTightGaloisTukeyCat_obj_bijective :
    Function.Bijective toTightGaloisTukeyCat.{u}.obj :=
  objEquivTightGaloisTukeyCat.bijective

/-- The wide functor `GaloisTukeyCat.toTightGaloisTukeyCat` is essentially surjective. -/
instance instEssSurjToTightGaloisTukeyCat : toTightGaloisTukeyCat.{u}.EssSurj where
  mem_essImage P := ⟨⟨P.inst, P.sol, P.rel⟩, ⟨by cases P; exact Iso.refl _⟩⟩

/-- Whenever `P.inst` is inhabited, `GaloisTukeyCat.toTightGaloisTukeyCat` is injective on
`Q ⟶ P`. -/
theorem toTightGaloisTukeyCat_map_injective (Q P : GaloisTukeyCat.{u}) [Nonempty P.inst] :
    Function.Injective (toTightGaloisTukeyCat.map (X := Q) (Y := P)) := by
  intro φ₁ φ₂ h
  obtain ⟨z₀⟩ := ‹Nonempty P.inst›
  exact hom_ext (_root_.congr_arg TightGaloisTukeyCat.Hom.f h)
    (funext fun t ↦ congr_fun (_root_.congr_arg TightGaloisTukeyCat.Hom.F h) (z₀, t))

/-- Object property on `GaloisTukeyCat.{u}` selecting problems with nonempty `inst`. -/
@[expose]
def hasNonemptyInst : ObjectProperty GaloisTukeyCat.{u} := fun P ↦ Nonempty P.inst

lemma hasNonemptyInst_def (P : GaloisTukeyCat.{u}) : hasNonemptyInst P = Nonempty P.inst := rfl

@[simp, grind =]
theorem hasNonemptyInst_iff (P : GaloisTukeyCat.{u}) : hasNonemptyInst P ↔ Nonempty P.inst :=
  Iff.rfl

/-- Restricted to problems with nonempty instance types, `GaloisTukeyCat.toTightGaloisTukeyCat` is
faithful. -/
instance instFaithfulHasNonemptyInstToTightGaloisTukeyCat :
    (hasNonemptyInst.{u}.ι ⋙ toTightGaloisTukeyCat.{u}).Faithful where
  map_injective {Q P} _ _ h := by
    have instNonempty : Nonempty P.obj.inst := P.property
    exact hasNonemptyInst.hom_ext (toTightGaloisTukeyCat_map_injective Q.obj P.obj h)

/-- Global faithfulness fails for `GaloisTukeyCat.toTightGaloisTukeyCat` when `P.inst` is empty. -/
theorem not_faithful_toTightGaloisTukeyCat :
    ¬ Nonempty (toTightGaloisTukeyCat.{u}.Faithful) := by
  rintro ⟨hfaith⟩
  let Q : GaloisTukeyCat.{u} := ⟨PEmpty.{u + 1}, PUnit.{u + 1}, Set.univ⟩
  let P : GaloisTukeyCat.{u} := ⟨PEmpty.{u + 1}, ULift.{u} Bool, Set.univ⟩
  let φ₁ : Q ⟶ P := ⟨id, fun _ ↦ ULift.up true, fun z ↦ z.elim⟩
  let φ₂ : Q ⟶ P := ⟨id, fun _ ↦ ULift.up false, fun z ↦ z.elim⟩
  have hmap : toTightGaloisTukeyCat.map φ₁ = toTightGaloisTukeyCat.map φ₂ :=
    TightGaloisTukeyCat.Hom.ext (funext fun z ↦ z.elim) (funext fun z ↦ z.1.elim)
  have hval : ULift.up.{u} true = ULift.up.{u} false :=
    congr_fun (_root_.congr_arg Hom.F (hfaith.map_injective hmap)) PUnit.unit
  exact Bool.noConfusion (ULift.up.inj hval)

/-- The wide functor `GaloisTukeyCat.toTightGaloisTukeyCat` is not full: in `TightGaloisTukeyCat`,
the identity problem `(ULift Bool, ULift Bool, Eq)` reduces to the trivial unit problem
`(PUnit, PUnit, Set.univ)` via `F(z, _) = z`, whereas no uncoupled reduction exists. -/
theorem not_full_toTightGaloisTukeyCat : ¬ Nonempty (toTightGaloisTukeyCat.{u}.Full) := by
  rintro ⟨hfull⟩
  let Q : GaloisTukeyCat.{u} := ⟨PUnit.{u + 1}, PUnit.{u + 1}, Set.univ⟩
  let P : GaloisTukeyCat.{u} := ⟨ULift.{u} Bool, ULift.{u} Bool, {p | p.1 = p.2}⟩
  let ψ : toTightGaloisTukeyCat.obj Q ⟶ toTightGaloisTukeyCat.obj P :=
    ⟨fun _ ↦ PUnit.unit, _root_.Prod.fst, fun _ _ _ ↦ rfl⟩
  let φ : Q ⟶ P := toTightGaloisTukeyCat.preimage ψ
  have htrue : ULift.up.{u} true = φ.F PUnit.unit := φ.cond (ULift.up true) PUnit.unit trivial
  have hfalse : ULift.up.{u} false = φ.F PUnit.unit := φ.cond (ULift.up false) PUnit.unit trivial
  exact Bool.noConfusion (ULift.up.inj (htrue.trans hfalse.symm))

/-! ### Blass Negation Equivalences and Constructive Transpose Equivalence -/

/-- Forward functor of Blass's negation equivalence `GaloisTukeyCat.{u} ≌ (RelDial.{u})ᵒᵖ`,
sending a problem `(I, S, σ)` to `op (I, S, σᶜ)` and taking contrapositives on morphisms. -/
@[expose, simps]
def toRelDialOp : GaloisTukeyCat.{u} ⥤ (RelDial.{u})ᵒᵖ where
  obj P := op ⟨P.inst, P.sol, P.relᶜ⟩
  map φ := Quiver.Hom.op ⟨φ.f, φ.F, fun z t hnp hq ↦ hnp (φ.cond z t hq)⟩

/-- Inverse functor of Blass's negation equivalence `GaloisTukeyCat.{u} ≌ (RelDial.{u})ᵒᵖ`. -/
@[expose, simps]
def ofRelDialOp : (RelDial.{u})ᵒᵖ ⥤ GaloisTukeyCat.{u} where
  obj X := ⟨X.unop.src, X.unop.tgt, X.unop.relᶜ⟩
  map φ := ⟨φ.unop.f, φ.unop.F, fun z t hnx hy ↦ hnx (φ.unop.cond z t hy)⟩

/-- Blass's categorical equivalence `GaloisTukeyCat.{u} ≌ (RelDial.{u})ᵒᵖ` via relation
complementation. -/
@[expose, simps]
def equivRelDialOp : GaloisTukeyCat.{u} ≌ (RelDial.{u})ᵒᵖ where
  functor := toRelDialOp
  inverse := ofRelDialOp
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, id, fun _ _ h hn ↦ hn h⟩, ⟨id, id, fun _ _ h ↦ by classical exact not_not.mp h⟩,
      rfl, rfl⟩)
    (fun _ ↦ by ext <;> rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦ Iso.op ⟨⟨id, id, fun _ _ h hn ↦ hn h⟩,
      ⟨id, id, fun _ _ h ↦ by classical exact not_not.mp h⟩, rfl, rfl⟩)
    (fun _ ↦ Quiver.Hom.unop_inj (by ext <;> rfl))
  functor_unitIso_comp _ := Quiver.Hom.unop_inj (by ext <;> rfl)

/-- Categorical equivalence `GaloisTukeyCat.{u} ≌ (SimpleDial (Type u))ᵒᵖ` combining Blass negation
with the subobject realization equivalence `RelDial.equivSimpleDialType`. -/
noncomputable def equivSimpleDialTypeOp : GaloisTukeyCat.{u} ≌ (SimpleDial (Type u))ᵒᵖ :=
  equivRelDialOp.{u}.trans RelDial.equivSimpleDialType.{u}.op

/-- Constructive covariant transpose functor `GaloisTukeyCat.{u} ⥤ RelDial.{u}` sending a problem
`(I, S, σ)` to `(S, I, {p | (p.2, p.1) ∈ σ})` and swapping forward/backward maps
`(f, F) ↦ (F, f)`. -/
@[expose, simps]
def toRelDialTranspose : GaloisTukeyCat.{u} ⥤ RelDial.{u} where
  obj P := ⟨P.sol, P.inst, {p | (p.2, p.1) ∈ P.rel}⟩
  map φ := ⟨φ.F, φ.f, fun t z hq ↦ φ.cond z t hq⟩

/-- Inverse functor of the constructive transpose equivalence `GaloisTukeyCat.{u} ≌ RelDial.{u}`. -/
@[expose, simps]
def ofRelDialTranspose : RelDial.{u} ⥤ GaloisTukeyCat.{u} where
  obj X := ⟨X.tgt, X.src, {p | (p.2, p.1) ∈ X.rel}⟩
  map ψ := ⟨ψ.F, ψ.f, fun z t hx ↦ ψ.cond t z hx⟩

/-- Constructive covariant equivalence `GaloisTukeyCat.{u} ≌ RelDial.{u}` given by transposing
the carrier types and relation without classical negation. -/
@[expose, simps]
def equivRelDialTranspose : GaloisTukeyCat.{u} ≌ RelDial.{u} where
  functor := toRelDialTranspose
  inverse := ofRelDialTranspose
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, id, fun _ _ h ↦ h⟩, ⟨id, id, fun _ _ h ↦ h⟩, rfl, rfl⟩)
    (fun _ ↦ by ext <;> rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, id, fun _ _ h ↦ h⟩, ⟨id, id, fun _ _ h ↦ h⟩, rfl, rfl⟩)
    (fun _ ↦ by ext <;> rfl)
  functor_unitIso_comp _ := by ext <;> rfl

end GaloisTukeyCat

namespace TightGaloisTukeyCat

/-- Forward functor of the coupled Blass negation equivalence
`TightGaloisTukeyCat.{u} ≌ (TightRelDial.{u})ᵒᵖ`. -/
@[expose, simps]
def toTightRelDialOp : TightGaloisTukeyCat.{u} ⥤ (TightRelDial.{u})ᵒᵖ where
  obj P := op ⟨P.inst, P.sol, P.relᶜ⟩
  map φ := Quiver.Hom.op ⟨φ.f, φ.F, fun z t hnp hq ↦ hnp (φ.cond z t hq)⟩

/-- Inverse functor of the coupled Blass negation equivalence
`TightGaloisTukeyCat.{u} ≌ (TightRelDial.{u})ᵒᵖ`. -/
@[expose, simps]
def ofTightRelDialOp : (TightRelDial.{u})ᵒᵖ ⥤ TightGaloisTukeyCat.{u} where
  obj X := ⟨X.unop.src, X.unop.tgt, X.unop.relᶜ⟩
  map φ := ⟨φ.unop.f, φ.unop.F, fun z t hnx hy ↦ hnx (φ.unop.cond z t hy)⟩

/-- Coupled Blass negation equivalence `TightGaloisTukeyCat.{u} ≌ (TightRelDial.{u})ᵒᵖ`. -/
@[expose, simps]
def equivTightRelDialOp : TightGaloisTukeyCat.{u} ≌ (TightRelDial.{u})ᵒᵖ where
  functor := toTightRelDialOp
  inverse := ofTightRelDialOp
  unitIso := NatIso.ofComponents
    (fun _ ↦ ⟨⟨id, _root_.Prod.snd, fun _ _ h hn ↦ hn h⟩,
      ⟨id, _root_.Prod.snd, fun _ _ h ↦ by classical exact not_not.mp h⟩, rfl, rfl⟩)
    (fun _ ↦ by ext <;> rfl)
  counitIso := NatIso.ofComponents
    (fun _ ↦ Iso.op ⟨⟨id, _root_.Prod.snd, fun _ _ h hn ↦ hn h⟩,
      ⟨id, _root_.Prod.snd, fun _ _ h ↦ by classical exact not_not.mp h⟩, rfl, rfl⟩)
    (fun _ ↦ Quiver.Hom.unop_inj (by ext <;> rfl))
  functor_unitIso_comp _ := Quiver.Hom.unop_inj (by ext <;> rfl)

/-- Categorical equivalence `TightGaloisTukeyCat.{u} ≌ (Dial (Type u))ᵒᵖ` connecting tightly
coupled problem reductions directly to the opposite of Mathlib's `Dial (Type u)`. -/
noncomputable def equivDialTypeOp : TightGaloisTukeyCat.{u} ≌ (Dial (Type u))ᵒᵖ :=
  equivTightRelDialOp.{u}.trans TightRelDial.equivDialType.{u}.op

end TightGaloisTukeyCat

/-! ### Galois–Tukey Preorder, Equivalence, and Involution Duality -/

namespace GaloisTukeyCat

/-- The Galois–Tukey reducibility preorder $A \le_{\mathrm{GT}} B$, asserting that problem `A`
reduces to problem `B` (that is, there exists a morphism `B ⟶ A` in `GaloisTukeyCat`). -/
@[expose]
def GaloisTukeyLe (A B : GaloisTukeyCat.{u}) : Prop := Nonempty (B ⟶ A)

lemma galoisTukeyLe_def (A B : GaloisTukeyCat.{u}) : GaloisTukeyLe A B = Nonempty (B ⟶ A) := rfl

theorem galoisTukeyLe_iff (A B : GaloisTukeyCat.{u}) :
    GaloisTukeyLe A B ↔
      ∃ (f : A.inst → B.inst) (F : B.sol → A.sol), ∀ z t, (f z, t) ∈ B.rel → (z, F t) ∈ A.rel :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.f, φ.F, φ.cond⟩, fun ⟨f, F, h⟩ ↦ ⟨⟨f, F, h⟩⟩⟩

theorem galoisTukeyLe_iff_nonempty_hom (A B : GaloisTukeyCat.{u}) :
    GaloisTukeyLe A B ↔ Nonempty (B ⟶ A) := Iff.rfl

namespace GaloisTukeyLe

/-- Reflexivity of the Galois–Tukey preorder. -/
theorem refl (A : GaloisTukeyCat.{u}) : GaloisTukeyLe A A := ⟨𝟙 A⟩

/-- Transitivity of the Galois–Tukey preorder. -/
theorem trans {A B C : GaloisTukeyCat.{u}} (hab : GaloisTukeyLe A B) (hbc : GaloisTukeyLe B C) :
    GaloisTukeyLe A C := by
  obtain ⟨φ⟩ := hab; obtain ⟨ψ⟩ := hbc; exact ⟨ψ ≫ φ⟩

/-- Isomorphic objects in `GaloisTukeyCat` are comparable in the Galois–Tukey preorder. -/
theorem of_iso {A B : GaloisTukeyCat.{u}} (e : A ≅ B) : GaloisTukeyLe A B := ⟨e.inv⟩

end GaloisTukeyLe

/-- Galois–Tukey mutual reducibility equivalence $A \equiv_{\mathrm{GT}} B$. -/
@[expose]
def GaloisTukeyEquiv (A B : GaloisTukeyCat.{u}) : Prop := GaloisTukeyLe A B ∧ GaloisTukeyLe B A

lemma galoisTukeyEquiv_def (A B : GaloisTukeyCat.{u}) :
    GaloisTukeyEquiv A B = (GaloisTukeyLe A B ∧ GaloisTukeyLe B A) := rfl

@[grind =]
theorem galoisTukeyEquiv_iff (A B : GaloisTukeyCat.{u}) :
    GaloisTukeyEquiv A B ↔ GaloisTukeyLe A B ∧ GaloisTukeyLe B A := Iff.rfl

namespace GaloisTukeyEquiv

/-- Reflexivity of Galois–Tukey equivalence. -/
theorem refl (A : GaloisTukeyCat.{u}) : GaloisTukeyEquiv A A :=
  ⟨GaloisTukeyLe.refl A, GaloisTukeyLe.refl A⟩

/-- Symmetry of Galois–Tukey equivalence. -/
theorem symm {A B : GaloisTukeyCat.{u}} (h : GaloisTukeyEquiv A B) : GaloisTukeyEquiv B A :=
  ⟨h.2, h.1⟩

/-- Transitivity of Galois–Tukey equivalence. -/
theorem trans {A B C : GaloisTukeyCat.{u}} (hab : GaloisTukeyEquiv A B)
    (hbc : GaloisTukeyEquiv B C) : GaloisTukeyEquiv A C :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Isomorphic objects in `GaloisTukeyCat` are Galois–Tukey equivalent. -/
theorem of_iso {A B : GaloisTukeyCat.{u}} (e : A ≅ B) : GaloisTukeyEquiv A B :=
  ⟨GaloisTukeyLe.of_iso e, GaloisTukeyLe.of_iso e.symm⟩

end GaloisTukeyEquiv

/-- The Vojtáš–Blass dual problem $A^* = (S, I, \neg \sigma^\top)$ of `A = (I, S, σ)`, exchanging
instances and solutions while negating and transposing the relation. -/
@[expose, simps]
def dual (A : GaloisTukeyCat.{u}) : GaloisTukeyCat.{u} :=
  ⟨A.sol, A.inst, {p | (p.2, p.1) ∉ A.rel}⟩

lemma dual_def (A : GaloisTukeyCat.{u}) :
    A.dual = ⟨A.sol, A.inst, {p | (p.2, p.1) ∉ A.rel}⟩ := rfl

/-- Contravariant duality functor `GaloisTukeyCat.{u} ⥤ (GaloisTukeyCat.{u})ᵒᵖ` sending
`A ↦ op A.dual` and transposing-contraposing reductions `(f, F) ↦ op (F, f)`. -/
@[expose, simps]
def dualFunctor : GaloisTukeyCat.{u} ⥤ (GaloisTukeyCat.{u})ᵒᵖ where
  obj A := op A.dual
  map φ := Quiver.Hom.op ⟨φ.F, φ.f, fun t z hnp hq ↦ hnp (φ.cond z t hq)⟩

/-- Galois–Tukey reducibility reverses under duality: `A ≤_{GT} B → B^* ≤_{GT} A^*`. -/
theorem GaloisTukeyLe.dual {A B : GaloisTukeyCat.{u}} (h : GaloisTukeyLe A B) :
    GaloisTukeyLe B.dual A.dual := by
  obtain ⟨φ⟩ := h; exact ⟨(dualFunctor.map φ).unop⟩

/-- Galois–Tukey equivalence is preserved by duality: `A ≡_{GT} B → A^* ≡_{GT} B^*`. -/
theorem GaloisTukeyEquiv.dual {A B : GaloisTukeyCat.{u}} (h : GaloisTukeyEquiv A B) :
    GaloisTukeyEquiv A.dual B.dual :=
  ⟨h.2.dual, h.1.dual⟩

/-- Canonical double-dual isomorphism `A.dual.dual ≅ A` in `GaloisTukeyCat.{u}`. -/
@[expose, simps]
def dualDualIso (A : GaloisTukeyCat.{u}) : A.dual.dual ≅ A where
  hom := ⟨id, id, fun _ _ h ↦ by classical exact not_not.mp h⟩
  inv := ⟨id, id, fun _ _ h hn ↦ hn h⟩

/-- Self-duality equivalence `GaloisTukeyCat.{u} ≌ (GaloisTukeyCat.{u})ᵒᵖ` induced by `dual`. -/
@[expose, simps]
def dualEquivalence : GaloisTukeyCat.{u} ≌ (GaloisTukeyCat.{u})ᵒᵖ where
  functor := dualFunctor
  inverse := dualFunctor.leftOp
  unitIso := NatIso.ofComponents (fun A ↦ (dualDualIso A).symm) (fun _ ↦ by ext <;> rfl)
  counitIso := NatIso.ofComponents
    (fun A ↦ Iso.op (dualDualIso A.unop).symm)
    (fun _ ↦ Quiver.Hom.unop_inj (by ext <;> rfl))
  functor_unitIso_comp _ := Quiver.Hom.unop_inj (by ext <;> rfl)

end GaloisTukeyCat

end PaperLib.CategoryTheory
