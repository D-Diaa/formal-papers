module

public import PaperLib.CategoryTheory.Limits.SurjectionQuotient

/-!
# Twisted Arrow Categories and the Relative Twisted Arrow Poset

This module defines the twisted arrow category `CategoryTheory.TwistedArrow` of a category,
constructs pushout and pullback operations (`CategoryTheory.SurjectionQuotient.pushoutMap`,
`CategoryTheory.SurjectionQuotient.comap`) and their Galois connection on
`CategoryTheory.SurjectionQuotient`, and introduces the relative twisted arrow poset
$\mathrm{Tw}(I)$ (`CategoryTheory.RelTwistedArrow`) of surjection chains
$(I \twoheadrightarrow J \twoheadrightarrow K)$ together with its canonical twisted-arrow
equivalences.

## Main declarations

- `CategoryTheory.TwistedArrow`, `CategoryTheory.TwistedArrow.Hom`,
  `CategoryTheory.TwistedArrow.homMk`, `CategoryTheory.TwistedArrow.isoMk`: twisted arrow category
  $\mathrm{Tw}_{\mathrm{cat}}(\mathcal{C})$ contravariant in domains and covariant in codomains.
- `CategoryTheory.SurjectionQuotient.pushoutMap`, `CategoryTheory.SurjectionQuotient.comap`,
  `CategoryTheory.SurjectionQuotient.comap_le_iff_le_pushoutMap`,
  `CategoryTheory.SurjectionQuotient.pushoutMap_comap`,
  `CategoryTheory.SurjectionQuotient.comap_pushoutMap_eq_inf`: pushout/pullback Galois connection
  and surjection identities on $Q(I)$.
- `CategoryTheory.RelTwistedArrow`, `CategoryTheory.RelTwistedArrow.topTop`,
  `CategoryTheory.RelTwistedArrow.botBot`,
  `CategoryTheory.RelTwistedArrow.equivalenceTwistedArrowOp`,
  `CategoryTheory.RelTwistedArrow.equivalenceTwistedArrowUnder`: poset $\mathrm{Tw}(I)$ of chains
  $(q_J, q_K)$ with $q_K \le q_J$ and equivalences with opposite twisted arrow categories.
-/

@[expose] public section

namespace CategoryTheory

section TwistedArrowCategory

universe v u

/-- The twisted arrow category $\mathrm{Tw}_{\mathrm{cat}}(\mathcal{C})$ of a category `C`, whose
objects are morphisms `left ⟶ right` in `C` and whose morphisms from `g` to `f` are pairs
`(u : f.left ⟶ g.left, v : g.right ⟶ f.right)` satisfying `u ≫ g.hom ≫ v = f.hom`. -/
@[ext]
structure TwistedArrow (C : Type u) [Category.{v} C] where
  /-- Domain object of the arrow in `C`. -/
  left : C
  /-- Codomain object of the arrow in `C`. -/
  right : C
  /-- Underlying morphism `left ⟶ right` in `C`. -/
  hom : left ⟶ right

namespace TwistedArrow

variable {C : Type u} [Category.{v} C]

/-- A morphism `g ⟶ f` in `CategoryTheory.TwistedArrow C`, contravariant in `left` and covariant
in `right`, witnessing the factorization `left ≫ g.hom ≫ right = f.hom`. -/
@[ext]
structure Hom (g f : TwistedArrow C) where
  /-- Contravariant source component `f.left ⟶ g.left`. -/
  left : f.left ⟶ g.left
  /-- Covariant target component `g.right ⟶ f.right`. -/
  right : g.right ⟶ f.right
  /-- Commutativity condition `left ≫ g.hom ≫ right = f.hom`. -/
  w : left ≫ g.hom ≫ right = f.hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.w

/-- Category structure on `CategoryTheory.TwistedArrow C`, contravariant on domains and covariant
on codomains. -/
instance instCategory : Category (TwistedArrow C) where
  Hom := Hom
  id f := { left := 𝟙 f.left, right := 𝟙 f.right }
  comp {h g f} φ ψ :=
    { left := ψ.left ≫ φ.left
      right := φ.right ≫ ψ.right
      w := by
        calc (ψ.left ≫ φ.left) ≫ h.hom ≫ (φ.right ≫ ψ.right)
          _ = ψ.left ≫ (φ.left ≫ h.hom ≫ φ.right) ≫ ψ.right := by simp only [Category.assoc]
          _ = ψ.left ≫ g.hom ≫ ψ.right := by rw [φ.w]
          _ = f.hom := ψ.w }
  id_comp _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _)

/-- Two morphisms in `CategoryTheory.TwistedArrow C` are equal if their `left` and `right`
components agree. -/
@[ext]
lemma hom_ext {g f : TwistedArrow C} {φ ψ : g ⟶ f}
    (h₁ : φ.left = ψ.left) (h₂ : φ.right = ψ.right) : φ = ψ := Hom.ext h₁ h₂

/-- The contravariant `left` component of the identity morphism on `f` in `TwistedArrow C` is
`𝟙 f.left`. -/
@[simp, grind =]
lemma id_left (f : TwistedArrow C) : (𝟙 f : f ⟶ f).left = 𝟙 f.left := rfl

/-- The covariant `right` component of the identity morphism on `f` in `TwistedArrow C` is
`𝟙 f.right`. -/
@[simp, grind =]
lemma id_right (f : TwistedArrow C) : (𝟙 f : f ⟶ f).right = 𝟙 f.right := rfl

/-- The contravariant `left` component of a composition `φ ≫ ψ` in `TwistedArrow C` is
`ψ.left ≫ φ.left`. -/
@[simp, grind =]
lemma comp_left {h g f : TwistedArrow C} (φ : h ⟶ g) (ψ : g ⟶ f) :
    (φ ≫ ψ).left = ψ.left ≫ φ.left := rfl

/-- The covariant `right` component of a composition `φ ≫ ψ` in `TwistedArrow C` is
`φ.right ≫ ψ.right`. -/
@[simp, grind =]
lemma comp_right {h g f : TwistedArrow C} (φ : h ⟶ g) (ψ : g ⟶ f) :
    (φ ≫ ψ).right = φ.right ≫ ψ.right := rfl

/-- Constructs a morphism `g ⟶ f` in `CategoryTheory.TwistedArrow C` from source and target
morphisms satisfying `u ≫ g.hom ≫ v = f.hom`. -/
@[simps]
def homMk {g f : TwistedArrow C} (u : f.left ⟶ g.left) (v : g.right ⟶ f.right)
    (hw : u ≫ g.hom ≫ v = f.hom := by cat_disch) : g ⟶ f := Hom.mk u v hw

/-- Definitional unfolding of `TwistedArrow.homMk` as `TwistedArrow.Hom.mk`. -/
lemma homMk_def {g f : TwistedArrow C} (u : f.left ⟶ g.left) (v : g.right ⟶ f.right)
    (hw : u ≫ g.hom ≫ v = f.hom) : homMk u v hw = Hom.mk u v hw := rfl

/-- Constructs an isomorphism `g ≅ f` in `CategoryTheory.TwistedArrow C` from isomorphisms
`e₁ : g.left ≅ f.left` and `e₂ : g.right ≅ f.right` satisfying
`e₁.inv ≫ g.hom ≫ e₂.hom = f.hom`. -/
@[simps]
def isoMk {g f : TwistedArrow C} (e₁ : g.left ≅ f.left) (e₂ : g.right ≅ f.right)
    (hw : e₁.inv ≫ g.hom ≫ e₂.hom = f.hom := by cat_disch) : g ≅ f where
  hom := homMk e₁.inv e₂.hom hw
  inv := homMk e₁.hom e₂.inv (by
    rw [← hw]; simp only [Category.assoc, e₁.hom_inv_id_assoc, e₂.hom_inv_id, Category.comp_id])
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- Definitional unfolding of `TwistedArrow.isoMk`. -/
lemma isoMk_def {g f : TwistedArrow C} (e₁ : g.left ≅ f.left) (e₂ : g.right ≅ f.right)
    (hw : e₁.inv ≫ g.hom ≫ e₂.hom = f.hom) :
    isoMk e₁ e₂ hw = ⟨homMk e₁.inv e₂.hom hw, homMk e₁.hom e₂.inv (by
      rw [← hw]; simp only [Category.assoc, e₁.hom_inv_id_assoc, e₂.hom_inv_id, Category.comp_id]),
      by ext <;> simp, by ext <;> simp⟩ := rfl

end TwistedArrow

end TwistedArrowCategory

section SurjectionQuotientPushoutComap

universe u u'

namespace SurjectionQuotient

/-- Pushout of $q \in Q(I)$ along $f : I \to I'$ via `Setoid.map` on `toSetoid`. -/
def pushoutMap {I : Type u} {I' : Type u'} (f : I → I') (q : SurjectionQuotient I) :
    SurjectionQuotient I' := ofSetoid (q.toSetoid.map f)

/-- Definitional unfolding of `SurjectionQuotient.pushoutMap` via `Setoid.map`. -/
lemma pushoutMap_def {I : Type u} {I' : Type u'} (f : I → I') (q : SurjectionQuotient I) :
    pushoutMap f q = ofSetoid (q.toSetoid.map f) := rfl

/-- Pullback of $q' \in Q(I')$ along $f : I \to I'$ via `Setoid.comap` on `toSetoid`. -/
def comap {I : Type u} {I' : Type u'} (f : I → I') (q' : SurjectionQuotient I') :
    SurjectionQuotient I := ofSetoid (q'.toSetoid.comap f)

/-- Definitional unfolding of `SurjectionQuotient.comap` via `Setoid.comap`. -/
lemma comap_def {I : Type u} {I' : Type u'} (f : I → I') (q' : SurjectionQuotient I') :
    comap f q' = ofSetoid (q'.toSetoid.comap f) := rfl

/-- The underlying setoid of `SurjectionQuotient.pushoutMap f q` is `q.toSetoid.map f`. -/
@[simp, grind =]
lemma toSetoid_pushoutMap {I : Type u} {I' : Type u'} (f : I → I') (q : SurjectionQuotient I) :
    (pushoutMap f q).toSetoid = q.toSetoid.map f := toSetoid_ofSetoid _

/-- The underlying setoid of `SurjectionQuotient.comap f q'` is `q'.toSetoid.comap f`. -/
@[simp, grind =]
lemma toSetoid_comap {I : Type u} {I' : Type u'} (f : I → I') (q' : SurjectionQuotient I') :
    (comap f q').toSetoid = q'.toSetoid.comap f := toSetoid_ofSetoid _

/-- Pulling back a surjection quotient along `id` leaves it unchanged. -/
@[simp, grind =]
lemma comap_id {I : Type u} (q : SurjectionQuotient I) : comap (id : I → I) q = q := by
  apply SurjectionQuotient.ext; rw [toSetoid_comap]; rfl

/-- Pulling back a surjection quotient along `g ∘ f` factors as pulling back along `g` and then
`f`. -/
@[simp, grind =]
lemma comap_comp {I : Type u} {I' : Type u'} {I'' : Type*}
    (f : I → I') (g : I' → I'') (q'' : SurjectionQuotient I'') :
    comap (g ∘ f) q'' = comap f (comap g q'') := by
  apply SurjectionQuotient.ext; rw [toSetoid_comap, toSetoid_comap, toSetoid_comap]; rfl

/-- Galois connection `comap f ⊣ pushoutMap f` between `SurjectionQuotient` posets. -/
theorem comap_le_iff_le_pushoutMap {I : Type u} {I' : Type u'} (f : I → I')
    (q' : SurjectionQuotient I') (q : SurjectionQuotient I) :
    comap f q' ≤ q ↔ q' ≤ pushoutMap f q := by
  rw [le_iff_toSetoid_le, le_iff_toSetoid_le, toSetoid_comap, toSetoid_pushoutMap]
  refine ⟨fun h x y hmap ↦ ?_, fun h i₁ i₂ hq ↦ h (Relation.EqvGen.rel _ _ ⟨i₁, i₂, hq, rfl, rfl⟩)⟩
  change Relation.EqvGen (Relation.Map q.toSetoid f f) x y at hmap
  induction hmap with
  | rel _ _ hab => obtain ⟨i₁, i₂, hq, rfl, rfl⟩ := hab; exact h hq
  | refl _ => exact q'.toSetoid.refl' _
  | symm _ _ _ ih => exact q'.toSetoid.symm' ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact q'.toSetoid.trans' ih₁ ih₂

/-- `SurjectionQuotient.comap f` and `SurjectionQuotient.pushoutMap f` form a
`GaloisConnection`. -/
lemma gc_comap_pushoutMap {I : Type u} {I' : Type u'} (f : I → I') :
    GaloisConnection (comap f) (pushoutMap f) := comap_le_iff_le_pushoutMap f

/-- Pushing out a surjection quotient along `id` leaves it unchanged. -/
@[simp, grind =]
lemma pushoutMap_id {I : Type u} (q : SurjectionQuotient I) : pushoutMap (id : I → I) q = q := by
  refine le_antisymm ?_ ((comap_le_iff_le_pushoutMap (id : I → I) q q).mp (comap_id q).le)
  have h := (comap_le_iff_le_pushoutMap (id : I → I) (pushoutMap id q) q).mpr le_rfl
  rwa [comap_id] at h

/-- Pushing out a surjection quotient along `g ∘ f` factors as pushing out along `f` and then
`g`. -/
@[simp, grind =]
lemma pushoutMap_comp {I : Type u} {I' : Type u'} {I'' : Type*}
    (f : I → I') (g : I' → I'') (q : SurjectionQuotient I) :
    pushoutMap (g ∘ f) q = pushoutMap g (pushoutMap f q) := by
  apply le_antisymm
  · rw [← comap_le_iff_le_pushoutMap, ← comap_le_iff_le_pushoutMap, ← comap_comp]
    exact (comap_le_iff_le_pushoutMap (g ∘ f) _ q).mpr le_rfl
  · rw [← comap_le_iff_le_pushoutMap, comap_comp, comap_le_iff_le_pushoutMap,
      comap_le_iff_le_pushoutMap]

/-- `SurjectionQuotient.comap f` is monotone for every map $f : I \to I'$. -/
lemma comap_mono {I : Type u} {I' : Type u'} (f : I → I') : Monotone (comap f) :=
  (gc_comap_pushoutMap f).monotone_l

/-- `SurjectionQuotient.pushoutMap f` is monotone for every map $f : I \to I'$. -/
lemma pushoutMap_mono {I : Type u} {I' : Type u'} (f : I → I') : Monotone (pushoutMap f) :=
  (gc_comap_pushoutMap f).monotone_u

/-- Every pullback `SurjectionQuotient.comap f q'` lies below `SurjectionQuotient.ofMap f`. -/
lemma comap_le_ofMap {I : Type u} {I' : Type u'} (f : I → I') (q' : SurjectionQuotient I') :
    comap f q' ≤ ofMap f := by
  rw [le_iff_toSetoid_le, toSetoid_comap, toSetoid_ofMap]
  intro i₁ i₂ h; change q'.toSetoid (f i₁) (f i₂); have heq : f i₁ = f i₂ := h; rw [heq]

/-- When $f : I \twoheadrightarrow I'$ is surjective, `pushoutMap f (comap f q') = q'`. -/
@[simp, grind =]
theorem pushoutMap_comap {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) (q' : SurjectionQuotient I') :
    pushoutMap f (comap f q') = q' := by
  refine le_antisymm ?_ ((comap_le_iff_le_pushoutMap f q' (comap f q')).mp le_rfl)
  rw [le_iff_toSetoid_le, toSetoid_pushoutMap, toSetoid_comap]
  intro x y hxy; obtain ⟨i₁, rfl⟩ := hf x; obtain ⟨i₂, rfl⟩ := hf y
  exact Relation.EqvGen.rel _ _ ⟨i₁, i₂, hxy, rfl, rfl⟩

/-- When $f : I \twoheadrightarrow I'$ is surjective, `comap f` is order-reflecting. -/
theorem comap_le_comap_iff {I : Type u} {I' : Type u'} {f : I → I'}
    (hf : Function.Surjective f) {q₁' q₂' : SurjectionQuotient I'} :
    comap f q₁' ≤ comap f q₂' ↔ q₁' ≤ q₂' :=
  ⟨fun h ↦ by rwa [comap_le_iff_le_pushoutMap, pushoutMap_comap hf] at h,
    fun h ↦ comap_mono f h⟩

/-- Pulling back the pushout of $q$ along $f : I \to I'$ computes $q \sqcap [f]$. -/
theorem comap_pushoutMap_eq_inf {I : Type u} {I' : Type u'} (f : I → I')
    (q : SurjectionQuotient I) : comap f (pushoutMap f q) = q ⊓ ofMap f := by
  refine le_antisymm (le_inf ((comap_le_iff_le_pushoutMap f (pushoutMap f q) q).mpr le_rfl)
    (comap_le_ofMap f _)) ?_
  rw [le_iff_toSetoid_le, toSetoid_comap, toSetoid_pushoutMap, toSetoid_inf, toSetoid_ofMap]
  have hker : Setoid.ker f ≤ q.toSetoid ⊔ Setoid.ker f := le_sup_right
  have hq : q.toSetoid ≤ q.toSetoid ⊔ Setoid.ker f := le_sup_left
  have hmap : q.toSetoid.map f ≤ (q.toSetoid ⊔ Setoid.ker f).map f := by
    intro x y hxy
    change Relation.EqvGen (Relation.Map q.toSetoid f f) x y at hxy
    induction hxy with
    | rel _ _ hab =>
      obtain ⟨i₁, i₂, hrel, rfl, rfl⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨i₁, i₂, hq hrel, rfl, rfl⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  intro i₁ i₂ hrel
  have hrel' : Setoid.comap f ((q.toSetoid ⊔ Setoid.ker f).map f) i₁ i₂ :=
    hmap (x := f i₁) (y := f i₂) hrel
  rwa [Setoid.comap_map_of_ker_le f (q.toSetoid ⊔ Setoid.ker f) hker] at hrel'

/-- `SurjectionQuotient I` is nontrivial whenever $I$ is nontrivial ($\top \ne \bot$). -/
instance instNontrivial {I : Type u} [Nontrivial I] : Nontrivial (SurjectionQuotient I) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne I
  refine ⟨⊤, ⊥, fun h ↦ hxy ?_⟩
  have hrel : (⊤ : SurjectionQuotient I).toSetoid x y ↔
      (⊥ : SurjectionQuotient I).toSetoid x y := by rw [h]
  simpa using hrel

end SurjectionQuotient

end SurjectionQuotientPushoutComap

section RelTwistedArrowBasic

universe u

/-- Relative twisted arrow poset $\mathrm{Tw}(I)$ of chains $(I \twoheadrightarrow J
\twoheadrightarrow K)$, represented canonically as pairs $(q_J, q_K)$ in `SurjectionQuotient`
satisfying $q_K \le q_J$, ordered by $a \le b \iff b.\mathrm{src} \le a.\mathrm{src} \land
a.\mathrm{tgt} \le b.\mathrm{tgt}$. -/
@[ext]
structure RelTwistedArrow (I : Type u) where
  /-- Intermediate surjection class $q_J = [I \twoheadrightarrow J]$, contravariant in the lattice
  order of `SurjectionQuotient` along morphisms of $\mathrm{Tw}(I)$. -/
  src : SurjectionQuotient I
  /-- Outer surjection class $q_K = [I \twoheadrightarrow K]$, covariant in the lattice order of
  `SurjectionQuotient` along morphisms of $\mathrm{Tw}(I)$. -/
  tgt : SurjectionQuotient I
  /-- Surjection factorization $I \twoheadrightarrow J \twoheadrightarrow K$, expressed as
  $q_K \le q_J$. -/
  tgt_le_src : tgt ≤ src

namespace RelTwistedArrow

section Basic

variable {I : Type u}

/-- The `src` field of `RelTwistedArrow.mk src tgt h` is `src`. -/
@[simp]
lemma mk_src (src tgt : SurjectionQuotient I) (h : tgt ≤ src) :
    (RelTwistedArrow.mk src tgt h).src = src := rfl

/-- The `tgt` field of `RelTwistedArrow.mk src tgt h` is `tgt`. -/
@[simp]
lemma mk_tgt (src tgt : SurjectionQuotient I) (h : tgt ≤ src) :
    (RelTwistedArrow.mk src tgt h).tgt = tgt := rfl

/-- Partial order on `RelTwistedArrow`: $a \le b \iff b.\mathrm{src} \le a.\mathrm{src} \land
a.\mathrm{tgt} \le b.\mathrm{tgt}$. -/
instance instPartialOrder : PartialOrder (RelTwistedArrow I) where
  le a b := b.src ≤ a.src ∧ a.tgt ≤ b.tgt
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := RelTwistedArrow.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2)

/-- Characterization of the partial order on `RelTwistedArrow I`: `a ≤ b` if and only if
`b.src ≤ a.src ∧ a.tgt ≤ b.tgt`. -/
@[simp, grind =]
lemma le_iff {a b : RelTwistedArrow I} : a ≤ b ↔ b.src ≤ a.src ∧ a.tgt ≤ b.tgt := Iff.rfl

/-- Any full subcategory of `RelTwistedArrow I` is a thin category. -/
instance instIsThinFullSubcategory (P : ObjectProperty (RelTwistedArrow I)) :
    Quiver.IsThin P.FullSubcategory :=
  fun _ _ ↦ ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

/-- Trivial object $(I \twoheadrightarrow I \twoheadrightarrow I)$ of `RelTwistedArrow`. -/
def topTop (I : Type u) : RelTwistedArrow I := ⟨⊤, ⊤, le_rfl⟩

/-- Definitional unfolding of `RelTwistedArrow.topTop`. -/
lemma topTop_def (I : Type u) : topTop I = ⟨⊤, ⊤, le_rfl⟩ := rfl

/-- Collapsed object $(\bot, \bot)$ of `RelTwistedArrow`. -/
def botBot (I : Type u) : RelTwistedArrow I := ⟨⊥, ⊥, le_rfl⟩

/-- Definitional unfolding of `RelTwistedArrow.botBot`. -/
lemma botBot_def (I : Type u) : botBot I = ⟨⊥, ⊥, le_rfl⟩ := rfl

/-- The `src` component of `RelTwistedArrow.topTop I` is `⊤`. -/
@[simp, grind =]
lemma topTop_src (I : Type u) : (topTop I).src = ⊤ := rfl

/-- The `tgt` component of `RelTwistedArrow.topTop I` is `⊤`. -/
@[simp, grind =]
lemma topTop_tgt (I : Type u) : (topTop I).tgt = ⊤ := rfl

/-- The `src` component of `RelTwistedArrow.botBot I` is `⊥`. -/
@[simp, grind =]
lemma botBot_src (I : Type u) : (botBot I).src = ⊥ := rfl

/-- The `tgt` component of `RelTwistedArrow.botBot I` is `⊥`. -/
@[simp, grind =]
lemma botBot_tgt (I : Type u) : (botBot I).tgt = ⊥ := rfl

/-- `RelTwistedArrow` is inhabited by the identity chain `RelTwistedArrow.topTop`. -/
instance instInhabited : Inhabited (RelTwistedArrow I) := ⟨topTop I⟩

/-- `RelTwistedArrow I` is nontrivial whenever $I$ is nontrivial (`topTop I ≠ botBot I`). -/
instance instNontrivial [Nontrivial I] : Nontrivial (RelTwistedArrow I) :=
  ⟨topTop I, botBot I, fun h ↦ top_ne_bot (congrArg RelTwistedArrow.src h)⟩

/-- Comparison functor from `RelTwistedArrow I` to `(TwistedArrow (SurjectionQuotient I)ᵒᵖ)ᵒᵖ`. -/
@[simps!]
def toTwistedArrowOp (I : Type u) :
    RelTwistedArrow I ⥤ (TwistedArrow (SurjectionQuotient I)ᵒᵖ)ᵒᵖ where
  obj a := Opposite.op ⟨Opposite.op a.src, Opposite.op a.tgt, (homOfLE a.tgt_le_src).op⟩
  map h := (TwistedArrow.homMk (homOfLE (leOfHom h).1).op (homOfLE (leOfHom h).2).op
    (Subsingleton.elim _ _)).op
  map_id _ := Quiver.Hom.unop_inj (TwistedArrow.hom_ext (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))
  map_comp _ _ := Quiver.Hom.unop_inj (TwistedArrow.hom_ext (Subsingleton.elim _ _)
    (Subsingleton.elim _ _))

/-- Inverse functor from $\mathcal{Tw}(Q(I)^{\mathrm{op}})$ to `RelTwistedArrow`. -/
@[simps]
def ofTwistedArrowOp (I : Type u) :
    (TwistedArrow (SurjectionQuotient I)ᵒᵖ)ᵒᵖ ⥤ RelTwistedArrow I where
  obj x := ⟨Opposite.unop (Opposite.unop x).left, Opposite.unop (Opposite.unop x).right,
    leOfHom (Opposite.unop x).hom.unop⟩
  map h := homOfLE ⟨leOfHom h.unop.left.unop, leOfHom h.unop.right.unop⟩

/-- Equivalence between `RelTwistedArrow I` and `(TwistedArrow (SurjectionQuotient I)ᵒᵖ)ᵒᵖ`. -/
@[simps!]
def equivalenceTwistedArrowOp (I : Type u) :
    RelTwistedArrow I ≌ (TwistedArrow (SurjectionQuotient I)ᵒᵖ)ᵒᵖ where
  functor := toTwistedArrowOp I
  inverse := ofTwistedArrowOp I
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun x ↦ Iso.op (TwistedArrow.isoMk (Iso.refl (Opposite.unop x).left)
      (Iso.refl (Opposite.unop x).right) (Subsingleton.elim _ _)))
    (fun _ ↦ Quiver.Hom.unop_inj
      (TwistedArrow.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- Comparison functor from `RelTwistedArrow I` to `(TwistedArrow (Under (op ⊤)))ᵒᵖ`. -/
@[simps!]
def toTwistedArrowUnder (I : Type u) :
    RelTwistedArrow I ⥤ (TwistedArrow (Under (Opposite.op (⊤ : SurjectionQuotient I))))ᵒᵖ where
  obj a := Opposite.op ⟨Under.mk (homOfLE (le_top : a.src ≤ ⊤)).op,
    Under.mk (homOfLE (le_top : a.tgt ≤ ⊤)).op,
    Under.homMk (homOfLE a.tgt_le_src).op (Subsingleton.elim _ _)⟩
  map h := (TwistedArrow.homMk
    (Under.homMk (homOfLE (leOfHom h).1).op (Subsingleton.elim _ _))
    (Under.homMk (homOfLE (leOfHom h).2).op (Subsingleton.elim _ _))
    (Under.UnderMorphism.ext (Subsingleton.elim _ _))).op
  map_id _ := Quiver.Hom.unop_inj (TwistedArrow.hom_ext
    (Under.UnderMorphism.ext (Subsingleton.elim _ _))
    (Under.UnderMorphism.ext (Subsingleton.elim _ _)))
  map_comp _ _ := Quiver.Hom.unop_inj (TwistedArrow.hom_ext
    (Under.UnderMorphism.ext (Subsingleton.elim _ _))
    (Under.UnderMorphism.ext (Subsingleton.elim _ _)))

/-- Inverse functor from $\mathcal{Tw}((Q(I)^{\mathrm{op}})_{\top /})$ to `RelTwistedArrow`. -/
@[simps]
def ofTwistedArrowUnder (I : Type u) :
    (TwistedArrow (Under (Opposite.op (⊤ : SurjectionQuotient I))))ᵒᵖ ⥤ RelTwistedArrow I where
  obj x := ⟨Opposite.unop (Opposite.unop x).left.right,
    Opposite.unop (Opposite.unop x).right.right,
    leOfHom (Opposite.unop x).hom.right.unop⟩
  map h := homOfLE ⟨leOfHom h.unop.left.right.unop, leOfHom h.unop.right.right.unop⟩

/-- Equivalence $\mathrm{Tw}(I) \simeq \mathcal{Tw}((Q(I)^{\mathrm{op}})_{\top /})$ under $\top$. -/
@[simps!]
def equivalenceTwistedArrowUnder (I : Type u) :
    RelTwistedArrow I ≌ (TwistedArrow (Under (Opposite.op (⊤ : SurjectionQuotient I))))ᵒᵖ where
  functor := toTwistedArrowUnder I
  inverse := ofTwistedArrowUnder I
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents
    (fun x ↦ Iso.op (TwistedArrow.isoMk
      (Under.isoMk (Iso.refl (Opposite.unop x).left.right) (Subsingleton.elim _ _))
      (Under.isoMk (Iso.refl (Opposite.unop x).right.right) (Subsingleton.elim _ _))
      (Under.UnderMorphism.ext (Subsingleton.elim _ _))))
    (fun _ ↦ Quiver.Hom.unop_inj (TwistedArrow.hom_ext
      (Under.UnderMorphism.ext (Subsingleton.elim _ _))
      (Under.UnderMorphism.ext (Subsingleton.elim _ _))))

end Basic

end RelTwistedArrow

end RelTwistedArrowBasic

end CategoryTheory
