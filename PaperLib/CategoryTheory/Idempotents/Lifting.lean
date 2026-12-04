module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.CategoryTheory.Functor.RingEquivEnd
public import TauCeti.CategoryTheory.Idempotents.Karoubi
public import TauCeti.CategoryTheory.Preadditive.Endomorphism

/-!
# Conservative Reflection, Equivalence Lifting, and Karoubi Universal Splittings

This module formalizes conservative isomorphism reflection, lifting and invariance of
isomorphisms and retracts across equivalences of categories (together with concrete positive and
negative retract witnesses on `ModuleCat ℚ`), restriction of ring isomorphisms to Peirce corner
semirings, and the universal splitting, endomorphism corner ring isomorphism, and finite complete
orthogonal biproduct decomposition in the Karoubi envelope `Karoubi C`.

## Main declarations

- `CategoryTheory.isoOfConservativeFunctor`: lifts an isomorphism $F(X) \cong F(Y)$ along a
  conservative functor $F$ and morphism $f : X \to Y$ with $F(f) = e$.
- `CategoryTheory.liftIsoViaEquivalence`: lifts an isomorphism $E(X) \cong M$ across an
  equivalence $E : \mathcal{C} \simeq \mathcal{D}$ to $X \cong E^{-1}(M)$.
- `CategoryTheory.Equivalence.retractOfFunctorObj`,
  `CategoryTheory.Equivalence.retractOfInverseObj`,
  `CategoryTheory.Equivalence.nonempty_retract_inverse_iff`,
  `CategoryTheory.Equivalence.nonempty_retract_functor_iff`: transport and invariance of retracts
  across categorical equivalences, accompanied by `CategoryTheory.nonempty_retract_moduleRat_biprod`
  and `CategoryTheory.not_nonempty_retract_moduleRat_zero`.
- `IsIdempotentElem.cornerRingEquiv`: restricts a ring isomorphism $R \simeq+* S$ to Peirce corners
  $e R e \simeq+* \varphi(e) S \varphi(e)$.
- `CategoryTheory.Idempotents.Karoubi.ofEnd`, `CategoryTheory.Idempotents.Karoubi.ofEndIncl`,
  `CategoryTheory.Idempotents.Karoubi.ofEndProj`, `CategoryTheory.Idempotents.Karoubi.ofEndRetract`:
  formal direct factor $(X, e) \in \mathrm{Kar}(\mathcal{C})$ of an idempotent endomorphism
  $e \in \mathrm{End}_{\mathcal{C}}(X)$ and its canonical retract splitting in
  $\iota_{\mathcal{C}}(X)$.
- `CategoryTheory.Idempotents.toKaroubiEndRingEquiv`,
  `CategoryTheory.Idempotents.Karoubi.endRingEquivCorner`: ring isomorphisms
  $\mathrm{End}_{\mathcal{C}}(X) \simeq+*
    \mathrm{End}_{\mathrm{Kar}(\mathcal{C})}(\iota_{\mathcal{C}}(X))$
  and $\mathrm{End}_{\mathrm{Kar}(\mathcal{C})}(P) \simeq+* p\,\mathrm{End}_{\mathcal{C}}(X)\,p$.
- `CategoryTheory.Idempotents.Karoubi.completeOrthogonalBicone`,
  `CategoryTheory.Idempotents.Karoubi.completeOrthogonalIsBilimit`,
  `CategoryTheory.Idempotents.Karoubi.hasBiproduct_ofEnd`,
  `CategoryTheory.Idempotents.Karoubi.toKaroubiObjBiproductIso`: bilimit bicone and canonical
  biproduct decomposition $\iota_{\mathcal{C}}(X) \cong \bigoplus_{i \in J} (X, e_i)$ in
  `Karoubi C` for a complete orthogonal idempotent family.

## Source correspondence

- `\label{sec:karoubi-and-functorial-lifting}`: module overview and scope.
- `\label{prop:conservative-and-equivalence-lifting}`:
  `CategoryTheory.isoOfConservativeFunctor`, `CategoryTheory.isoOfConservativeFunctor_def`,
  `CategoryTheory.isoOfConservativeFunctor_hom`, `CategoryTheory.map_isoOfConservativeFunctor_inv`,
  `CategoryTheory.liftIsoViaEquivalence`, `CategoryTheory.liftIsoViaEquivalence_def`,
  `CategoryTheory.liftIsoViaEquivalence_hom`, `CategoryTheory.liftIsoViaEquivalence_inv`,
  `CategoryTheory.Equivalence.retractOfFunctorObj`,
  `CategoryTheory.Equivalence.retractOfFunctorObj_def`,
  `CategoryTheory.Equivalence.retractOfInverseObj`,
  `CategoryTheory.Equivalence.retractOfInverseObj_def`,
  `CategoryTheory.Equivalence.nonempty_retract_inverse_iff`,
  `CategoryTheory.Equivalence.nonempty_retract_functor_iff`,
  `CategoryTheory.nonempty_retract_moduleRat_biprod`,
  `CategoryTheory.not_nonempty_retract_moduleRat_zero`.
- `\label{thm:karoubi-universal-splitting-and-end-ring}`:
  `IsIdempotentElem.cornerRingEquiv`, `IsIdempotentElem.cornerRingEquiv_def`,
  `IsIdempotentElem.cornerRingEquiv_apply_val`, `IsIdempotentElem.cornerRingEquiv_symm_apply_val`,
  `CategoryTheory.Idempotents.Karoubi.ofEnd`, `CategoryTheory.Idempotents.Karoubi.ofEnd_def`,
  `CategoryTheory.Idempotents.Karoubi.ofEnd_X`, `CategoryTheory.Idempotents.Karoubi.ofEnd_p`,
  `CategoryTheory.Idempotents.Karoubi.ofEndIncl`,
  `CategoryTheory.Idempotents.Karoubi.ofEndIncl_def`,
  `CategoryTheory.Idempotents.Karoubi.ofEndIncl_f`,
  `CategoryTheory.Idempotents.Karoubi.ofEndProj`,
  `CategoryTheory.Idempotents.Karoubi.ofEndProj_def`,
  `CategoryTheory.Idempotents.Karoubi.ofEndProj_f`,
  `CategoryTheory.Idempotents.Karoubi.ofEndIncl_ofEndProj`,
  `CategoryTheory.Idempotents.Karoubi.ofEndProj_ofEndIncl`,
  `CategoryTheory.Idempotents.Karoubi.ofEndRetract`,
  `CategoryTheory.Idempotents.Karoubi.ofEndRetract_def`,
  `CategoryTheory.Idempotents.toKaroubiEndRingEquiv`,
  `CategoryTheory.Idempotents.toKaroubiEndRingEquiv_def`,
  `CategoryTheory.Idempotents.toKaroubiEndRingEquiv_apply_asHom`,
  `CategoryTheory.Idempotents.toKaroubiEndRingEquiv_symm_apply_asHom`,
  `CategoryTheory.Idempotents.Karoubi.isIdempotentElem_p`,
  `CategoryTheory.Idempotents.Karoubi.endRingEquivCorner`,
  `CategoryTheory.Idempotents.Karoubi.endRingEquivCorner_def`,
  `CategoryTheory.Idempotents.Karoubi.endRingEquivCorner_apply_val_asHom`,
  `CategoryTheory.Idempotents.Karoubi.endRingEquivCorner_symm_apply_asHom`,
  `CategoryTheory.Idempotents.Karoubi.completeOrthogonalBicone`,
  `CategoryTheory.Idempotents.Karoubi.completeOrthogonalBicone_def`,
  `CategoryTheory.Idempotents.Karoubi.completeOrthogonalBicone_total`,
  `CategoryTheory.Idempotents.Karoubi.completeOrthogonalIsBilimit`,
  `CategoryTheory.Idempotents.Karoubi.completeOrthogonalIsBilimit_def`,
  `CategoryTheory.Idempotents.Karoubi.hasBiproduct_ofEnd`,
  `CategoryTheory.Idempotents.Karoubi.toKaroubiObjBiproductIso`,
  `CategoryTheory.Idempotents.Karoubi.toKaroubiObjBiproductIso_def`,
  `CategoryTheory.Idempotents.Karoubi.toKaroubiObjBiproductIso_hom_π`,
  `CategoryTheory.Idempotents.Karoubi.toKaroubiObjBiproductIso_inv_π`,
  `CategoryTheory.Idempotents.Karoubi.ι_toKaroubiObjBiproductIso_hom`,
  `CategoryTheory.Idempotents.Karoubi.ι_toKaroubiObjBiproductIso_inv`.
-/

@[expose] public section

section FunctorialLifting

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- If a functor $F : \mathcal{C} \to \mathcal{D}$ reflects isomorphisms, then any morphism
$f : X \to Y$ in $\mathcal{C}$ whose image $F(f)$ equals an isomorphism $e : F(X) \cong F(Y)$ in
$\mathcal{D}$ induces an explicit isomorphism $X \cong Y$ in $\mathcal{C}$ with forward morphism
$f$. -/
noncomputable def isoOfConservativeFunctor (F : C ⥤ D) [F.ReflectsIsomorphisms]
    {X Y : C} (f : X ⟶ Y) (e : F.obj X ≅ F.obj Y) (hf : F.map f = e.hom) :
    X ≅ Y :=
  have : IsIso (F.map f) := by rw [hf]; infer_instance
  have : IsIso f := isIso_of_reflects_iso f F
  asIso f

/-- Explicit definition of `isoOfConservativeFunctor` via isomorphism reflection. -/
lemma isoOfConservativeFunctor_def (F : C ⥤ D) [F.ReflectsIsomorphisms]
    {X Y : C} (f : X ⟶ Y) (e : F.obj X ≅ F.obj Y) (hf : F.map f = e.hom) :
    isoOfConservativeFunctor F f e hf =
      (have : IsIso (F.map f) := by rw [hf]; infer_instance
       have : IsIso f := isIso_of_reflects_iso f F
       asIso f) :=
  rfl

/-- The forward morphism of `isoOfConservativeFunctor F f e hf` is $f$. -/
@[simp, grind =]
lemma isoOfConservativeFunctor_hom (F : C ⥤ D) [F.ReflectsIsomorphisms]
    {X Y : C} (f : X ⟶ Y) (e : F.obj X ≅ F.obj Y) (hf : F.map f = e.hom) :
    (isoOfConservativeFunctor F f e hf).hom = f :=
  rfl

/-- Applying $F$ to the inverse of `isoOfConservativeFunctor` recovers $e^{-1}$. -/
@[simp, grind =]
lemma map_isoOfConservativeFunctor_inv (F : C ⥤ D) [F.ReflectsIsomorphisms]
    {X Y : C} (f : X ⟶ Y) (e : F.obj X ≅ F.obj Y) (hf : F.map f = e.hom) :
    F.map (isoOfConservativeFunctor F f e hf).inv = e.inv := by
  rw [← cancel_mono e.hom, Iso.inv_hom_id]
  calc
    F.map (isoOfConservativeFunctor F f e hf).inv ≫ e.hom
      = F.map (isoOfConservativeFunctor F f e hf).inv ≫
          F.map (isoOfConservativeFunctor F f e hf).hom := by
        rw [isoOfConservativeFunctor_hom, hf]
    _ = 𝟙 (F.obj Y) := by
        rw [← F.map_comp, Iso.inv_hom_id, F.map_id]

/-- Given an equivalence of categories $E : \mathcal{C} \simeq \mathcal{D}$, any isomorphism
$d : E(X) \cong M$ in $\mathcal{D}$ lifts via the unit isomorphism
$\eta_X : X \cong E^{-1}(E(X))$ to an isomorphism $X \cong E^{-1}(M)$ in $\mathcal{C}$. -/
def liftIsoViaEquivalence (E : C ≌ D) {X : C} {M : D} (d : E.functor.obj X ≅ M) :
    X ≅ E.inverse.obj M :=
  E.unitIso.app X ≪≫ E.inverse.mapIso d

/-- Explicit definition of `liftIsoViaEquivalence` as the composition of the unit isomorphism with
the inverse image of $d$. -/
lemma liftIsoViaEquivalence_def (E : C ≌ D) {X : C} {M : D} (d : E.functor.obj X ≅ M) :
    liftIsoViaEquivalence E d = E.unitIso.app X ≪≫ E.inverse.mapIso d :=
  rfl

/-- The forward morphism of `liftIsoViaEquivalence E d` is $\eta_X \gg E^{-1}(d)$. -/
@[simp, grind =]
lemma liftIsoViaEquivalence_hom (E : C ≌ D) {X : C} {M : D} (d : E.functor.obj X ≅ M) :
    (liftIsoViaEquivalence E d).hom = E.unit.app X ≫ E.inverse.map d.hom :=
  rfl

/-- The inverse morphism of `liftIsoViaEquivalence E d` is $E^{-1}(d^{-1}) \gg \eta_X^{-1}$. -/
@[simp, grind =]
lemma liftIsoViaEquivalence_inv (E : C ≌ D) {X : C} {M : D} (d : E.functor.obj X ≅ M) :
    (liftIsoViaEquivalence E d).inv = E.inverse.map d.inv ≫ E.unitInv.app X :=
  rfl

namespace Equivalence

/-- Given an equivalence of categories $E : \mathcal{C} \simeq \mathcal{D}$ and a retract
exhibiting $M \in \mathcal{D}$ as a retract of $E(X)$, conjugation by the unit isomorphism
$\eta_X : X \cong E^{-1}(E(X))$ exhibits $E^{-1}(M)$ as a retract of $X$ in $\mathcal{C}$. -/
@[simps]
def retractOfFunctorObj (E : C ≌ D) {X : C} {M : D}
    (r : Retract M (E.functor.obj X)) :
    Retract (E.inverse.obj M) X where
  i := (r.map E.inverse).i ≫ E.unitInv.app X
  r := E.unit.app X ≫ (r.map E.inverse).r
  retract := by simp [← E.inverse.map_comp]

/-- Explicit structure definition of `Equivalence.retractOfFunctorObj`. -/
lemma retractOfFunctorObj_def (E : C ≌ D) {X : C} {M : D}
    (r : Retract M (E.functor.obj X)) :
    E.retractOfFunctorObj r =
      { i := (r.map E.inverse).i ≫ E.unitInv.app X
        r := E.unit.app X ≫ (r.map E.inverse).r
        retract := (E.retractOfFunctorObj r).retract } :=
  rfl

/-- Given an equivalence of categories $E : \mathcal{C} \simeq \mathcal{D}$ and a retract
exhibiting $N \in \mathcal{C}$ as a retract of $E^{-1}(M)$, conjugation by the counit isomorphism
$\varepsilon_M : E(E^{-1}(M)) \cong M$ exhibits $E(N)$ as a retract of $M$ in $\mathcal{D}$. -/
@[simps]
def retractOfInverseObj (E : C ≌ D) {N : C} {M : D}
    (r : Retract N (E.inverse.obj M)) :
    Retract (E.functor.obj N) M where
  i := (r.map E.functor).i ≫ E.counit.app M
  r := E.counitInv.app M ≫ (r.map E.functor).r
  retract := by simp [← E.functor.map_comp]

/-- Explicit structure definition of `Equivalence.retractOfInverseObj`. -/
lemma retractOfInverseObj_def (E : C ≌ D) {N : C} {M : D}
    (r : Retract N (E.inverse.obj M)) :
    E.retractOfInverseObj r =
      { i := (r.map E.functor).i ≫ E.counit.app M
        r := E.counitInv.app M ≫ (r.map E.functor).r
        retract := (E.retractOfInverseObj r).retract } :=
  rfl

/-- Under an equivalence of categories $E : \mathcal{C} \simeq \mathcal{D}$, $E^{-1}(M)$ is a
retract of $E^{-1}(N)$ in $\mathcal{C}$ if and only if $M$ is a retract of $N$ in
$\mathcal{D}$. -/
theorem nonempty_retract_inverse_iff (E : C ≌ D) (M N : D) :
    Nonempty (Retract (E.inverse.obj M) (E.inverse.obj N)) ↔ Nonempty (Retract M N) where
  mp := fun ⟨r⟩ ↦ ⟨(Iso.retract (E.counitIso.app M).symm).trans (E.retractOfInverseObj r)⟩
  mpr := fun ⟨r⟩ ↦ ⟨r.map E.inverse⟩

/-- Under an equivalence of categories $E : \mathcal{C} \simeq \mathcal{D}$, $E(X)$ is a retract
of $E(Y)$ in $\mathcal{D}$ if and only if $X$ is a retract of $Y$ in $\mathcal{C}$. -/
theorem nonempty_retract_functor_iff (E : C ≌ D) (X Y : C) :
    Nonempty (Retract (E.functor.obj X) (E.functor.obj Y)) ↔ Nonempty (Retract X Y) :=
  E.symm.nonempty_retract_inverse_iff X Y

end Equivalence

end CategoryTheory

end FunctorialLifting

section ModuleRatRetractWitnesses

namespace CategoryTheory

open Limits

/-- Positive non-vacuity witness for categorical retracts in `ModuleCat ℚ`: the one-dimensional
$\mathbb{Q}$-vector space $\mathbb{Q}$ is a retract of the binary biproduct
$\mathbb{Q} \oplus \mathbb{Q}$. -/
theorem nonempty_retract_moduleRat_biprod :
    Nonempty (Retract (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ ⊞ ModuleCat.of ℚ ℚ)) :=
  ⟨{ i := biprod.inl, r := biprod.fst, retract := biprod.inl_fst }⟩

/-- Negative non-tautology witness for categorical retracts in `ModuleCat ℚ`: the one-dimensional
$\mathbb{Q}$-vector space $\mathbb{Q}$ is not a retract of the zero module. -/
theorem not_nonempty_retract_moduleRat_zero :
    ¬ Nonempty (Retract (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit)) := by
  rintro ⟨r⟩
  have hi : r.i = 0 :=
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)).eq_of_tgt r.i 0
  have hid : (0 : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) = 𝟙 (ModuleCat.of ℚ ℚ) := by
    rw [← r.retract, hi, zero_comp]
  exact zero_ne_one
    (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ ↦ f.hom (1 : ℚ)) hid)

end CategoryTheory

end ModuleRatRetractWitnesses

section CornerRingEquiv

namespace IsIdempotentElem

/-- Any ring isomorphism $\varphi : R \simeq+* S$ between non-unital semirings restricts for any
idempotent element $e \in R$ to a ring isomorphism between the Peirce corner semirings $e R e$ and
$\varphi(e) S \varphi(e)$. -/
def cornerRingEquiv {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (φ : R ≃+* S) {e : R} (he : IsIdempotentElem e) :
    he.Corner ≃+* (he.map φ).Corner where
  toFun c := ⟨φ c.1, by
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp c.2
    exact (Subsemigroup.mem_corner_iff (he.map φ)).mpr
      ⟨by rw [← map_mul, hl], by rw [← map_mul, hr]⟩⟩
  invFun d := ⟨φ.symm d.1, by
    obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff (he.map φ)).mp d.2
    refine (Subsemigroup.mem_corner_iff he).mpr ⟨?_, ?_⟩
    · apply φ.injective
      rw [map_mul, φ.apply_symm_apply, hl]
    · apply φ.injective
      rw [map_mul, φ.apply_symm_apply, hr]⟩
  left_inv c := Subtype.ext (φ.symm_apply_apply c.1)
  right_inv d := Subtype.ext (φ.apply_symm_apply d.1)
  map_mul' c₁ c₂ := Subtype.ext (map_mul φ c₁.1 c₂.1)
  map_add' c₁ c₂ := Subtype.ext (map_add φ c₁.1 c₂.1)

/-- Explicit structure definition of `IsIdempotentElem.cornerRingEquiv`. -/
lemma cornerRingEquiv_def {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (φ : R ≃+* S) {e : R} (he : IsIdempotentElem e) :
    he.cornerRingEquiv φ =
      { toFun := fun c ↦ ⟨φ c.1, (he.cornerRingEquiv φ c).2⟩
        invFun := fun d ↦ ⟨φ.symm d.1, ((he.cornerRingEquiv φ).symm d).2⟩
        left_inv := (he.cornerRingEquiv φ).left_inv
        right_inv := (he.cornerRingEquiv φ).right_inv
        map_mul' := (he.cornerRingEquiv φ).map_mul'
        map_add' := (he.cornerRingEquiv φ).map_add' } :=
  rfl

/-- Applying `IsIdempotentElem.cornerRingEquiv` evaluates $\varphi$ on the underlying element of
the Peirce corner. -/
@[simp, grind =]
lemma cornerRingEquiv_apply_val {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (φ : R ≃+* S) {e : R} (he : IsIdempotentElem e) (c : he.Corner) :
    (he.cornerRingEquiv φ c).1 = φ c.1 :=
  rfl

/-- Applying the inverse of `IsIdempotentElem.cornerRingEquiv` evaluates $\varphi^{-1}$ on the
underlying element of the target Peirce corner. -/
@[simp, grind =]
lemma cornerRingEquiv_symm_apply_val {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (φ : R ≃+* S) {e : R} (he : IsIdempotentElem e) (d : (he.map φ).Corner) :
    ((he.cornerRingEquiv φ).symm d).1 = φ.symm d.1 :=
  rfl

end IsIdempotentElem

end CornerRingEquiv

section KaroubiUniversalSplitting

universe v u

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C]

/-- The formal direct factor $(X, e) \in \mathrm{Kar}(\mathcal{C})$ associated to an idempotent
element $e \in \mathrm{End}_{\mathcal{C}}(X)$. -/
@[implicit_reducible]
def ofEnd {X : C} {e : End X} (he : IsIdempotentElem e) : Karoubi C where
  X := X
  p := e.asHom
  idem := by
    rw [← End.mul_asHom]
    exact congrArg End.asHom he.eq

/-- Explicit structure definition of `Karoubi.ofEnd`. -/
lemma ofEnd_def {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEnd he =
      { X := X
        p := e.asHom
        idem := (ofEnd he).idem } :=
  rfl

/-- The underlying object in $\mathcal{C}$ of `Karoubi.ofEnd he` is $X$. -/
@[simp, grind =]
lemma ofEnd_X {X : C} {e : End X} (he : IsIdempotentElem e) :
    (ofEnd he).X = X :=
  rfl

/-- The underlying idempotent morphism of `Karoubi.ofEnd he` is `e.asHom`. -/
@[simp, grind =]
lemma ofEnd_p {X : C} {e : End X} (he : IsIdempotentElem e) :
    (ofEnd he).p = e.asHom :=
  rfl

/-- The canonical split monomorphism $\iota_e : (X, e) \to \iota_{\mathcal{C}}(X)$ in the Karoubi
envelope $\mathrm{Kar}(\mathcal{C})$. -/
def ofEndIncl {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEnd he ⟶ (toKaroubi C).obj X where
  f := e.asHom
  comm := by
    change e.asHom ≫ e.asHom ≫ 𝟙 X = e.asHom
    rw [Category.comp_id]
    exact (ofEnd he).idem

/-- Explicit structure definition of `Karoubi.ofEndIncl`. -/
lemma ofEndIncl_def {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEndIncl he =
      { f := e.asHom
        comm := (ofEndIncl he).comm } :=
  rfl

/-- The underlying morphism in $\mathcal{C}$ of `Karoubi.ofEndIncl he` is `e.asHom`. -/
@[simp, grind =]
lemma ofEndIncl_f {X : C} {e : End X} (he : IsIdempotentElem e) :
    (ofEndIncl he).f = e.asHom :=
  rfl

/-- The canonical split epimorphism $\pi_e : \iota_{\mathcal{C}}(X) \to (X, e)$ in the Karoubi
envelope $\mathrm{Kar}(\mathcal{C})$. -/
def ofEndProj {X : C} {e : End X} (he : IsIdempotentElem e) :
    (toKaroubi C).obj X ⟶ ofEnd he where
  f := e.asHom
  comm := by
    change 𝟙 X ≫ e.asHom ≫ e.asHom = e.asHom
    rw [Category.id_comp]
    exact (ofEnd he).idem

/-- Explicit structure definition of `Karoubi.ofEndProj`. -/
lemma ofEndProj_def {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEndProj he =
      { f := e.asHom
        comm := (ofEndProj he).comm } :=
  rfl

/-- The underlying morphism in $\mathcal{C}$ of `Karoubi.ofEndProj he` is `e.asHom`. -/
@[simp, grind =]
lemma ofEndProj_f {X : C} {e : End X} (he : IsIdempotentElem e) :
    (ofEndProj he).f = e.asHom :=
  rfl

/-- The canonical inclusion $\iota_e$ and projection $\pi_e$ compose to the identity on $(X, e)$
in $\mathrm{Kar}(\mathcal{C})$. -/
@[reassoc (attr := simp), grind =]
lemma ofEndIncl_ofEndProj {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEndIncl he ≫ ofEndProj he = 𝟙 (ofEnd he) := by
  apply hom_ext
  exact (ofEnd he).idem

/-- Composing $\pi_e$ with $\iota_e$ recovers the embedded idempotent $\iota_{\mathcal{C}}(e)$ on
$\iota_{\mathcal{C}}(X)$ in $\mathrm{Kar}(\mathcal{C})$. -/
@[reassoc (attr := simp), grind =]
lemma ofEndProj_ofEndIncl {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEndProj he ≫ ofEndIncl he = (toKaroubi C).map e.asHom := by
  apply hom_ext
  exact (ofEnd he).idem

/-- Every formal direct factor $(X, e)$ in $\mathrm{Kar}(\mathcal{C})$ is canonically a retract of
$\iota_{\mathcal{C}}(X)$ via $\iota_e$ and $\pi_e$. -/
@[simps]
def ofEndRetract {X : C} {e : End X} (he : IsIdempotentElem e) :
    Retract (ofEnd he) ((toKaroubi C).obj X) where
  i := ofEndIncl he
  r := ofEndProj he
  retract := ofEndIncl_ofEndProj he

/-- Explicit structure definition of `Karoubi.ofEndRetract`. -/
lemma ofEndRetract_def {X : C} {e : End X} (he : IsIdempotentElem e) :
    ofEndRetract he =
      { i := ofEndIncl he
        r := ofEndProj he
        retract := ofEndIncl_ofEndProj he } :=
  rfl

/-- For any object $P = (X, p)$ in $\mathrm{Kar}(\mathcal{C})$, its underlying projector
$p \in \mathrm{End}_{\mathcal{C}}(X)$ is an idempotent element. -/
lemma isIdempotentElem_p (P : Karoubi C) : IsIdempotentElem (End.of P.p) := by
  rw [isIdempotentElem_iff]
  exact End.ext P.idem

end CategoryTheory.Idempotents.Karoubi

end KaroubiUniversalSplitting

section KaroubiPreadditive

open scoped BigOperators

universe v u

namespace CategoryTheory.Idempotents

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- For any preadditive category $\mathcal{C}$ and object $X \in \mathcal{C}$, the canonical fully
faithful additive embedding $\iota_{\mathcal{C}} : \mathcal{C} \to \mathrm{Kar}(\mathcal{C})$
induces a ring isomorphism
$\mathrm{End}_{\mathcal{C}}(X) \simeq+*
  \mathrm{End}_{\mathrm{Kar}(\mathcal{C})}(\iota_{\mathcal{C}}(X))$. -/
noncomputable def toKaroubiEndRingEquiv (X : C) :
    End X ≃+* End ((toKaroubi C).obj X) :=
  (fullyFaithfulToKaroubi C).ringEquivEnd X

/-- Explicit definition of `toKaroubiEndRingEquiv` via `FullyFaithful.ringEquivEnd`. -/
lemma toKaroubiEndRingEquiv_def (X : C) :
    toKaroubiEndRingEquiv X = (fullyFaithfulToKaroubi C).ringEquivEnd X :=
  rfl

/-- Applying `toKaroubiEndRingEquiv` maps an endomorphism $f \in \mathrm{End}_{\mathcal{C}}(X)$ to
$\iota_{\mathcal{C}}(f)$. -/
@[simp, grind =]
lemma toKaroubiEndRingEquiv_apply_asHom (X : C) (f : End X) :
    (toKaroubiEndRingEquiv X f).asHom = (toKaroubi C).map f.asHom :=
  (fullyFaithfulToKaroubi C).ringEquivEnd_apply_asHom X f

/-- Applying the inverse of `toKaroubiEndRingEquiv` extracts the underlying morphism in
$\mathcal{C}$ of an endomorphism of $\iota_{\mathcal{C}}(X)$ in $\mathrm{Kar}(\mathcal{C})$. -/
@[simp, grind =]
lemma toKaroubiEndRingEquiv_symm_apply_asHom (X : C) (g : End ((toKaroubi C).obj X)) :
    ((toKaroubiEndRingEquiv X).symm g).asHom = g.asHom.f :=
  (fullyFaithfulToKaroubi C).ringEquivEnd_symm_apply_asHom X g

namespace Karoubi

open Limits

/-- For every object $P = (X, p)$ in the Karoubi envelope $\mathrm{Kar}(\mathcal{C})$ of a
preadditive category $\mathcal{C}$, conjugation by the canonical splitting of $P$ in
$\iota_{\mathcal{C}}(X)$ identifies $\mathrm{End}_{\mathrm{Kar}(\mathcal{C})}(P)$ as a ring with
the Peirce corner ring $p\,\mathrm{End}_{\mathcal{C}}(X)\,p$. -/
noncomputable def endRingEquivCorner (P : Karoubi C) :
    End P ≃+* (isIdempotentElem_p P).Corner :=
  (IsIdempotentElem.endRingEquivCorner
    ((isIdempotentElem_p P).map (toKaroubiEndRingEquiv P.X))
    (decompId_i P) (decompId_p P) (decompId P).symm
    ((decomp_p P).symm.trans (toKaroubiEndRingEquiv_apply_asHom P.X (End.of P.p)).symm)).trans
    ((isIdempotentElem_p P).cornerRingEquiv (toKaroubiEndRingEquiv P.X)).symm

/-- Explicit definition of `Karoubi.endRingEquivCorner` via canonical splitting conjugation and
Peirce corner transport. -/
lemma endRingEquivCorner_def (P : Karoubi C) :
    endRingEquivCorner P =
      (IsIdempotentElem.endRingEquivCorner
        ((isIdempotentElem_p P).map (toKaroubiEndRingEquiv P.X))
        (decompId_i P) (decompId_p P) (decompId P).symm
        ((decomp_p P).symm.trans
          (toKaroubiEndRingEquiv_apply_asHom P.X (End.of P.p)).symm)).trans
        ((isIdempotentElem_p P).cornerRingEquiv (toKaroubiEndRingEquiv P.X)).symm :=
  rfl

/-- Applying `Karoubi.endRingEquivCorner` sends an endomorphism
$g \in \mathrm{End}_{\mathrm{Kar}(\mathcal{C})}(P)$ to its underlying morphism in the Peirce
corner $p\,\mathrm{End}_{\mathcal{C}}(X)\,p$. -/
@[simp, grind =]
lemma endRingEquivCorner_apply_val_asHom (P : Karoubi C) (g : End P) :
    (endRingEquivCorner P g).1.asHom = g.asHom.f := by
  rw [endRingEquivCorner_def, RingEquiv.trans_apply,
    IsIdempotentElem.cornerRingEquiv_symm_apply_val,
    toKaroubiEndRingEquiv_symm_apply_asHom,
    IsIdempotentElem.endRingEquivCorner_apply_val_asHom]
  simp

/-- Applying the inverse of `Karoubi.endRingEquivCorner` sends a Peirce corner element
$c \in p\,\mathrm{End}_{\mathcal{C}}(X)\,p$ to
$d_i(P) \gg \iota_{\mathcal{C}}(c) \gg d_p(P)$. -/
@[simp, grind =]
lemma endRingEquivCorner_symm_apply_asHom (P : Karoubi C)
    (c : (isIdempotentElem_p P).Corner) :
    ((endRingEquivCorner P).symm c).asHom =
      decompId_i P ≫ (toKaroubi C).map c.1.asHom ≫ decompId_p P := by
  rw [endRingEquivCorner_def, RingEquiv.symm_trans_apply, RingEquiv.symm_symm,
    IsIdempotentElem.endRingEquivCorner_symm_apply_asHom,
    IsIdempotentElem.cornerRingEquiv_apply_val,
    toKaroubiEndRingEquiv_apply_asHom]

/-- The bicone in $\mathrm{Kar}(\mathcal{C})$ with vertex $\iota_{\mathcal{C}}(X)$, projections
$\pi_{e_i}$, and inclusions $\iota_{e_i}$ associated to a complete orthogonal idempotent family
$e : J \to \mathrm{End}_{\mathcal{C}}(X)$ indexed by a finite type $J$. -/
@[simps, implicit_reducible]
noncomputable def completeOrthogonalBicone {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e) :
    Bicone (fun i : J ↦ ofEnd (he.idem i)) where
  pt := (toKaroubi C).obj X
  π i := ofEndProj (he.idem i)
  ι i := ofEndIncl (he.idem i)
  ι_π i j := by
    classical
    split_ifs with hij
    · subst hij
      rw [eqToHom_refl]
      exact ofEndIncl_ofEndProj (he.idem i)
    · rw [hom_eq_zero_iff]
      change (e i).asHom ≫ (e j).asHom = 0
      rw [← End.mul_asHom, he.ortho (Ne.symm hij)]
      rfl

/-- Explicit structure definition of `Karoubi.completeOrthogonalBicone`. -/
lemma completeOrthogonalBicone_def {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e) :
    completeOrthogonalBicone he =
      { pt := (toKaroubi C).obj X
        π := fun i ↦ ofEndProj (he.idem i)
        ι := fun i ↦ ofEndIncl (he.idem i)
        ι_π := (completeOrthogonalBicone he).ι_π } :=
  rfl

/-- For a complete orthogonal idempotent family $e : J \to \mathrm{End}_{\mathcal{C}}(X)$ indexed
by a finite type $J$, the canonical bicone in $\mathrm{Kar}(\mathcal{C})$ satisfies the total
biproduct identity
$\sum_{i \in J} \pi_{e_i} \gg \iota_{e_i} = \mathrm{id}_{\iota_{\mathcal{C}}(X)}$. -/
lemma completeOrthogonalBicone_total {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e) :
    ∑ i : J, (completeOrthogonalBicone he).π i ≫ (completeOrthogonalBicone he).ι i =
      𝟙 (completeOrthogonalBicone he).pt := by
  apply hom_ext
  rw [sum_hom]
  change ∑ i : J, ((completeOrthogonalBicone he).π i ≫ (completeOrthogonalBicone he).ι i).f = 𝟙 X
  have hsum : (∑ i : J, e i).asHom = 𝟙 X := by
    rw [he.complete, End.one_asHom]
  rw [← hsum, End.sum_asHom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [completeOrthogonalBicone_π, completeOrthogonalBicone_ι, ofEndProj_ofEndIncl, toKaroubi_map_f]

/-- For a complete orthogonal idempotent family $e : J \to \mathrm{End}_{\mathcal{C}}(X)$ indexed
by a finite type $J$, the canonical bicone in $\mathrm{Kar}(\mathcal{C})$ is a bilimit bicone. -/
noncomputable def completeOrthogonalIsBilimit {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e) :
    (completeOrthogonalBicone he).IsBilimit :=
  isBilimitOfTotal (completeOrthogonalBicone he) (completeOrthogonalBicone_total he)

/-- Explicit definition of `Karoubi.completeOrthogonalIsBilimit` via `isBilimitOfTotal`. -/
lemma completeOrthogonalIsBilimit_def {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e) :
    completeOrthogonalIsBilimit he =
      isBilimitOfTotal (completeOrthogonalBicone he) (completeOrthogonalBicone_total he) :=
  rfl

/-- For any complete orthogonal idempotent family $e : J \to \mathrm{End}_{\mathcal{C}}(X)$ indexed
by a finite type $J$ in a preadditive category $\mathcal{C}$, the family of formal direct factors
$i \mapsto (X, e_i)$ admits a biproduct in $\mathrm{Kar}(\mathcal{C})$. -/
theorem hasBiproduct_ofEnd {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e) :
    HasBiproduct (fun i : J ↦ ofEnd (he.idem i)) :=
  hasBiproduct_of_total (completeOrthogonalBicone he) (completeOrthogonalBicone_total he)

/-- Whenever a biproduct $\bigoplus_{i \in J} (X, e_i)$ is chosen in $\mathrm{Kar}(\mathcal{C})$
for a complete orthogonal idempotent family $e : J \to \mathrm{End}_{\mathcal{C}}(X)$ indexed by a
finite type $J$ (which holds automatically via `TauCeti.CategoryTheory.Idempotents.Karoubi` when
$\mathcal{C}$ has a zero object and binary biproducts and $J : \mathrm{Type}$), comparison of limit
cones yields a canonical isomorphism $\iota_{\mathcal{C}}(X) \cong \bigoplus_{i \in J} (X, e_i)$. -/
noncomputable def toKaroubiObjBiproductIso {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e)
    [HasBiproduct (fun i : J ↦ ofEnd (he.idem i))] :
    (toKaroubi C).obj X ≅ ⨁ (fun i : J ↦ ofEnd (he.idem i)) :=
  IsLimit.conePointUniqueUpToIso (completeOrthogonalIsBilimit he).isLimit
    (biproduct.isLimit (fun i : J ↦ ofEnd (he.idem i)))

/-- Explicit definition of `Karoubi.toKaroubiObjBiproductIso` by uniqueness of limit cones. -/
lemma toKaroubiObjBiproductIso_def {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e)
    [HasBiproduct (fun i : J ↦ ofEnd (he.idem i))] :
    toKaroubiObjBiproductIso he =
      IsLimit.conePointUniqueUpToIso (completeOrthogonalIsBilimit he).isLimit
        (biproduct.isLimit (fun i : J ↦ ofEnd (he.idem i))) :=
  rfl

/-- Postcomposing the forward morphism of `Karoubi.toKaroubiObjBiproductIso` with the $i$-th
biproduct projection recovers $\pi_{e_i}$. -/
@[reassoc (attr := simp), grind =]
lemma toKaroubiObjBiproductIso_hom_π {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e)
    [HasBiproduct (fun i : J ↦ ofEnd (he.idem i))] (i : J) :
    (toKaroubiObjBiproductIso he).hom ≫
      biproduct.π (fun j : J ↦ ofEnd (he.idem j)) i = ofEndProj (he.idem i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (completeOrthogonalIsBilimit he).isLimit
    (biproduct.isLimit (fun j : J ↦ ofEnd (he.idem j))) ⟨i⟩

/-- Postcomposing the inverse morphism of `Karoubi.toKaroubiObjBiproductIso` with $\pi_{e_i}$
recovers the $i$-th biproduct projection. -/
@[reassoc]
lemma toKaroubiObjBiproductIso_inv_π {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e)
    [HasBiproduct (fun i : J ↦ ofEnd (he.idem i))] (i : J) :
    (toKaroubiObjBiproductIso he).inv ≫ ofEndProj (he.idem i) =
      biproduct.π (fun j : J ↦ ofEnd (he.idem j)) i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (completeOrthogonalIsBilimit he).isLimit
    (biproduct.isLimit (fun j : J ↦ ofEnd (he.idem j))) ⟨i⟩

/-- Precomposing the forward morphism of `Karoubi.toKaroubiObjBiproductIso` with $\iota_{e_i}$
recovers the $i$-th biproduct inclusion. -/
@[reassoc]
lemma ι_toKaroubiObjBiproductIso_hom {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e)
    [HasBiproduct (fun i : J ↦ ofEnd (he.idem i))] (i : J) :
    ofEndIncl (he.idem i) ≫ (toKaroubiObjBiproductIso he).hom =
      biproduct.ι (fun j : J ↦ ofEnd (he.idem j)) i := by
  apply biproduct.hom_ext
  intro j
  rw [Category.assoc, toKaroubiObjBiproductIso_hom_π he j]
  change (completeOrthogonalBicone he).ι i ≫ (completeOrthogonalBicone he).π j = _
  classical
  by_cases hij : i = j
  · subst hij
    rw [bicone_ι_π_self, biproduct.ι_π_self]
  · rw [bicone_ι_π_ne _ hij, biproduct.ι_π_ne _ hij]

/-- Precomposing the inverse morphism of `Karoubi.toKaroubiObjBiproductIso` with the $i$-th
biproduct inclusion recovers $\iota_{e_i}$. -/
@[reassoc (attr := simp), grind =]
lemma ι_toKaroubiObjBiproductIso_inv {J : Type*} [Fintype J] {X : C} {e : J → End X}
    (he : CompleteOrthogonalIdempotents e)
    [HasBiproduct (fun i : J ↦ ofEnd (he.idem i))] (i : J) :
    biproduct.ι (fun j : J ↦ ofEnd (he.idem j)) i ≫
      (toKaroubiObjBiproductIso he).inv = ofEndIncl (he.idem i) := by
  rw [← ι_toKaroubiObjBiproductIso_hom he i, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Karoubi

end CategoryTheory.Idempotents

end KaroubiPreadditive
