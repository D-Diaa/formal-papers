module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Indexed Copower Functors on Diagram Categories and the Free Copower Left Adjunction

This module constructs the free copower diagram $\mathbf{I}(i, -) \odot A : \mathbf{I} \to
\mathbf{Set}$ generated at an object $i \in \mathbf{I}$ on a type $A$, establishes its canonical
natural isomorphism with the Cartesian product of the covariant representable functor
$\mathrm{Hom}_{\mathbf{I}}(i, -)$ and the constant diagram at $A$, proves injectivity and
transition compatibility of its canonical inclusions, and proves that the free copower functor
$\mathbf{I}(i, -) \odot (-) : \mathbf{Set} \to (\mathbf{I} \Rightarrow \mathbf{Set})$ is left
adjoint to evaluation at $i$, together with naturality, unit, counit, fiber nontriviality/emptiness,
and non-thin morphism separation formulas.

## Main declarations

- `CategoryTheory.typeProdFunctor`, `CategoryTheory.diagramCopower`,
  `CategoryTheory.diagramCopowerIsoCoyonedaProd`: the Cartesian product bifunctor on types, the
  free copower diagram $\mathbf{I}(i, -) \odot A$, and its canonical natural isomorphism with the
  product of `CategoryTheory.coyoneda` at $i$ and `CategoryTheory.Functor.const` at $A$.
- `CategoryTheory.diagramCopowerIncl`, `CategoryTheory.diagramCopowerMap`,
  `CategoryTheory.diagramCopowerFunctor`: the canonical coordinate inclusions $\iota_v$, their
  injectivity and transition compatibility, and the free copower functor
  $\mathbf{I}(i, -) \odot (-)$.
- `CategoryTheory.diagramCopowerHomEquiv`, `CategoryTheory.diagramCopowerAdjunction`,
  `CategoryTheory.instIsLeftAdjointDiagramCopowerFunctor`: the natural universal hom-equivalence
  $\mathrm{Hom}(\mathbf{I}(i, -) \odot A, X) \simeq (A \to X(i))$, the left adjunction
  $\mathbf{I}(i, -) \odot (-) \dashv \mathrm{ev}_i$ with explicit unit and counit reductions, and
  concrete separation of non-thin morphisms on $\mathbf{Set}$ at $\mathbb{N}$.
-/

@[expose] public section

namespace CategoryTheory

/- Explicit universes `u` and `v` are required because the free copower `(i ⟶ d) × A` forms a
Cartesian product in the morphism universe `v` between morphisms `i ⟶ d` of an indexing category
`I` in universe `u` and the fiber type `A` in universe `v`. -/
universe u v

section ProductBifunctor

/-- Cartesian product bifunctor `(-) × (-) : Type v × Type v ⥤ Type v` sending a pair of types
`(X₁, X₂)` to `X₁ × X₂` and a pair of morphisms `(f₁, f₂)` to the coordinatewise product map
`(x₁, x₂) ↦ (f₁ x₁, f₂ x₂)`. -/
@[simps]
def typeProdFunctor : Type v × Type v ⥤ Type v where
  obj X := X.1 × X.2
  map f := TypeCat.ofHom (Prod.map f.1 f.2)

/-- Explicit definition of `CategoryTheory.typeProdFunctor`. -/
theorem typeProdFunctor_def :
    typeProdFunctor.{v} =
      { obj := fun X ↦ X.1 × X.2
        map := fun f ↦ TypeCat.ofHom (Prod.map f.1 f.2) } :=
  rfl

end ProductBifunctor

section DiagramCopowerAdjunction

variable {I : Type u} [Category.{v} I]

/-- Free copower diagram $\mathbf{I}(i, -) \odot A$ generated at $i \in \mathbf{I}$ on a type $A$:
it sends each object $d \in \mathbf{I}$ to $\mathrm{Hom}_{\mathbf{I}}(i, d) \times A$ and each
morphism $u : d \longrightarrow d'$ to postcomposition $(v, a) \mapsto (u \circ v, a)$ in the first
coordinate. -/
@[simps]
def diagramCopower (i : I) (A : Type v) : I ⥤ Type v where
  obj d := (i ⟶ d) × A
  map u := TypeCat.ofHom (fun p ↦ (p.1 ≫ u, p.2))

/-- Explicit definition of `CategoryTheory.diagramCopower`. -/
theorem diagramCopower_def (i : I) (A : Type v) :
    diagramCopower i A =
      { obj := fun d ↦ (i ⟶ d) × A
        map := fun u ↦ TypeCat.ofHom (fun p ↦ (p.1 ≫ u, p.2)) } :=
  rfl

/-- Canonical natural isomorphism identifying the free copower diagram
`CategoryTheory.diagramCopower` at $i \in \mathbf{I}$ and $A$ with the composite of the paired
functor $(\mathrm{Hom}_{\mathbf{I}}(i, -), \Delta_A)$ (built from `CategoryTheory.coyoneda` and
`CategoryTheory.Functor.const`) and `CategoryTheory.typeProdFunctor`. -/
def diagramCopowerIsoCoyonedaProd (i : I) (A : Type v) :
    diagramCopower i A ≅
      ((coyoneda.obj (Opposite.op i)).prod' ((Functor.const I).obj A)) ⋙ typeProdFunctor where
  hom := { app := fun _ ↦ TypeCat.ofHom id }
  inv := { app := fun _ ↦ TypeCat.ofHom id }

/-- Explicit definition of `CategoryTheory.diagramCopowerIsoCoyonedaProd`. -/
theorem diagramCopowerIsoCoyonedaProd_def (i : I) (A : Type v) :
    diagramCopowerIsoCoyonedaProd i A =
      { hom := { app := fun _ ↦ TypeCat.ofHom id }
        inv := { app := fun _ ↦ TypeCat.ofHom id } } :=
  rfl

/-- For every object $d \in \mathbf{I}$, the $d$-component of the forward natural isomorphism
`CategoryTheory.diagramCopowerIsoCoyonedaProd` is the identity map on
$\mathrm{Hom}_{\mathbf{I}}(i, d) \times A$. -/
@[simp, grind =]
theorem diagramCopowerIsoCoyonedaProd_hom_app (i : I) (A : Type v) (d : I) :
    (diagramCopowerIsoCoyonedaProd i A).hom.app d = TypeCat.ofHom id :=
  rfl

/-- Applying the $d$-component of the forward natural isomorphism
`CategoryTheory.diagramCopowerIsoCoyonedaProd` fixes every element
$p \in (\mathbf{I}(i, -) \odot A)(d)$. -/
@[grind =]
theorem diagramCopowerIsoCoyonedaProd_hom_app_apply (i : I) (A : Type v) (d : I)
    (p : (diagramCopower i A).obj d) :
    (diagramCopowerIsoCoyonedaProd i A).hom.app d p = p :=
  rfl

/-- For every object $d \in \mathbf{I}$, the $d$-component of the inverse natural isomorphism
`CategoryTheory.diagramCopowerIsoCoyonedaProd` is the identity map on
$\mathrm{Hom}_{\mathbf{I}}(i, d) \times A$. -/
@[simp, grind =]
theorem diagramCopowerIsoCoyonedaProd_inv_app (i : I) (A : Type v) (d : I) :
    (diagramCopowerIsoCoyonedaProd i A).inv.app d = TypeCat.ofHom id :=
  rfl

/-- Applying the $d$-component of the inverse natural isomorphism
`CategoryTheory.diagramCopowerIsoCoyonedaProd` fixes every element
$p \in \mathrm{Hom}_{\mathbf{I}}(i, d) \times A$. -/
@[grind =]
theorem diagramCopowerIsoCoyonedaProd_inv_app_apply (i : I) (A : Type v) (d : I)
    (p : (((coyoneda.obj (Opposite.op i)).prod' ((Functor.const I).obj A)) ⋙
      typeProdFunctor).obj d) :
    (diagramCopowerIsoCoyonedaProd i A).inv.app d p = p :=
  rfl

/-- Canonical inclusion $\iota_v : A \to (\mathbf{I}(i, -) \odot A)(d)$ of the copy of $A$ indexed
by a morphism $v : i \longrightarrow d$. -/
def diagramCopowerIncl (i : I) (A : Type v) {d : I} (v : i ⟶ d) (a : A) :
    (diagramCopower i A).obj d :=
  (v, a)

/-- Explicit definition of `CategoryTheory.diagramCopowerIncl`. -/
theorem diagramCopowerIncl_def (i : I) (A : Type v) {d : I} (v : i ⟶ d) :
    diagramCopowerIncl i A v = fun a ↦ (v, a) :=
  rfl

/-- For any morphism $v : i \longrightarrow d$ in $\mathbf{I}$ and element $a \in A$, the canonical
inclusion `CategoryTheory.diagramCopowerIncl` evaluates to the pair
$(v, a) \in \mathrm{Hom}_{\mathbf{I}}(i, d) \times A$. -/
@[simp, grind =]
theorem diagramCopowerIncl_apply (i : I) (A : Type v) {d : I} (v : i ⟶ d) (a : A) :
    diagramCopowerIncl i A v a = (v, a) :=
  rfl

/-- Two canonical inclusions $\iota_v(a)$ and $\iota_{v'}(a')$ in $(\mathbf{I}(i, -) \odot A)(d)$
are equal if and only if $v = v'$ and $a = a'$. -/
@[grind =]
theorem diagramCopowerIncl_inj (i : I) (A : Type v) {d : I} {v v' : i ⟶ d} {a a' : A} :
    diagramCopowerIncl i A v a = diagramCopowerIncl i A v' a' ↔ v = v' ∧ a = a' :=
  Prod.ext_iff

/-- For every object $d \in \mathbf{I}$, the uncurried canonical inclusion map
$\mathrm{Hom}_{\mathbf{I}}(i, d) \times A \to (\mathbf{I}(i, -) \odot A)(d)$,
$(v, a) \mapsto \iota_v(a)$, is injective. -/
theorem diagramCopowerIncl_uncurry_injective (i : I) (A : Type v) (d : I) :
    Function.Injective (Function.uncurry (diagramCopowerIncl i A (d := d))) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ h

/-- For morphisms $v : i \longrightarrow d$ and $u : d \longrightarrow d'$ in $\mathbf{I}$ and an
element $a \in A$, the transition map of the free copower diagram satisfies
$(\mathbf{I}(i, -) \odot A)(u)(\iota_v(a)) = \iota_{u \circ v}(a)$. -/
@[grind =]
theorem diagramCopower_map_incl (i : I) (A : Type v) {d d' : I} (u : d ⟶ d') (v : i ⟶ d) (a : A) :
    (diagramCopower i A).map u (diagramCopowerIncl i A v a) =
      diagramCopowerIncl i A (v ≫ u) a :=
  rfl

/-- When $\mathrm{Hom}_{\mathbf{I}}(i, d)$ is nonempty and $A$ is nontrivial, the free copower
fiber $(\mathbf{I}(i, -) \odot A)(d)$ is nontrivial. -/
theorem nontrivial_diagramCopower_obj (i d : I) (A : Type v) [Nonempty (i ⟶ d)] [Nontrivial A] :
    Nontrivial ((diagramCopower i A).obj d) :=
  let ⟨v⟩ := ‹Nonempty (i ⟶ d)›
  let ⟨a₁, a₂, ha⟩ := ‹Nontrivial A›
  ⟨(v, a₁), (v, a₂), fun h ↦ ha (Prod.mk.inj h).2⟩

/-- When $\mathrm{Hom}_{\mathbf{I}}(i, d)$ is empty, the free copower fiber
$(\mathbf{I}(i, -) \odot A)(d)$ is empty. -/
theorem isEmpty_diagramCopower_obj_of_isEmpty_hom (i d : I) (A : Type v) [IsEmpty (i ⟶ d)] :
    IsEmpty ((diagramCopower i A).obj d) :=
  ⟨fun p ↦ isEmptyElim p.1⟩

/-- Functorial action $\mathbf{I}(i, -) \odot f$ of a map $f : A \to B$ on the free copower diagram
generated at $i \in \mathbf{I}$. -/
@[simps]
def diagramCopowerMap (i : I) {A B : Type v} (f : A → B) :
    diagramCopower i A ⟶ diagramCopower i B where
  app _ := TypeCat.ofHom (fun p ↦ (p.1, f p.2))

/-- Explicit definition of `CategoryTheory.diagramCopowerMap`. -/
theorem diagramCopowerMap_def (i : I) {A B : Type v} (f : A → B) :
    diagramCopowerMap i f = { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (p.1, f p.2)) } :=
  rfl

/-- The induced natural transformation `CategoryTheory.diagramCopowerMap` carries the identity map
$\mathrm{id}_A : A \to A$ to the identity natural transformation on $\mathbf{I}(i, -) \odot A$. -/
@[simp, grind =]
theorem diagramCopowerMap_id (i : I) (A : Type v) :
    diagramCopowerMap i (@id A) = 𝟙 (diagramCopower i A) := by
  ext
  rfl

/-- For maps $f : A \to B$ and $g : B \to E$, the induced natural transformation
`CategoryTheory.diagramCopowerMap` satisfies
$\mathbf{I}(i, -) \odot (g \circ f) = (\mathbf{I}(i, -) \odot g) \circ (\mathbf{I}(i, -) \odot f)$.
-/
@[simp, grind =]
theorem diagramCopowerMap_comp (i : I) {A B E : Type v} (f : A → B) (g : B → E) :
    diagramCopowerMap i (g ∘ f) = diagramCopowerMap i f ≫ diagramCopowerMap i g := by
  ext
  rfl

/-- For any map $f : A \to B$, morphism $v : i \longrightarrow d$, and element $a \in A$, the
$d$-component of $\mathbf{I}(i, -) \odot f$ commutes with the canonical inclusions:
$(\mathbf{I}(i, -) \odot f)_d(\iota_v(a)) = \iota_v(f(a))$. -/
@[grind =]
theorem diagramCopowerMap_app_incl (i : I) {A B : Type v} (f : A → B) {d : I} (v : i ⟶ d) (a : A) :
    (diagramCopowerMap i f).app d (diagramCopowerIncl i A v a) =
      diagramCopowerIncl i B v (f a) :=
  rfl

/-- Free copower functor $\mathbf{I}(i, -) \odot (-) : \mathbf{Set} \to (\mathbf{I} \Rightarrow
\mathbf{Set})$ sending $A \mapsto \mathbf{I}(i, -) \odot A$. -/
@[simps]
def diagramCopowerFunctor (i : I) : Type v ⥤ (I ⥤ Type v) where
  obj A := diagramCopower i A
  map f := diagramCopowerMap i f

/-- Explicit definition of `CategoryTheory.diagramCopowerFunctor`. -/
theorem diagramCopowerFunctor_def (i : I) :
    diagramCopowerFunctor i =
      { obj := fun A ↦ diagramCopower i A
        map := fun f ↦ diagramCopowerMap i f } :=
  rfl

/-- Universal hom-equivalence for the free copower diagram $\mathbf{I}(i, -) \odot A$: natural
transformations $\mathbf{I}(i, -) \odot A \longrightarrow X$ correspond bijectively to maps
$A \to X(i)$ via evaluation at $(\mathrm{id}_i, a)$. -/
def diagramCopowerHomEquiv (i : I) (A : Type v) (X : I ⥤ Type v) :
    (diagramCopower i A ⟶ X) ≃ (A → X.obj i) where
  toFun α a := α.app i (diagramCopowerIncl i A (𝟙 i) a)
  invFun g :=
    { app := fun _ ↦ TypeCat.ofHom (fun p ↦ X.map p.1 (g p.2))
      naturality := fun _ _ u ↦ by
        ext ⟨v, a⟩
        dsimp [diagramCopower]
        rw [X.map_comp]
        rfl }
  left_inv α := by
    ext d p
    have hp : p = diagramCopowerIncl i A p.1 p.2 := rfl
    have hnat := ConcreteCategory.congr_hom (α.naturality p.1) (diagramCopowerIncl i A (𝟙 i) p.2)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, diagramCopower_map_incl,
      Category.id_comp, ← hp] at hnat
    exact hnat.symm
  right_inv g := by
    funext a
    dsimp [diagramCopowerIncl]
    rw [X.map_id]
    rfl

/-- Explicit forward-map formula for `CategoryTheory.diagramCopowerHomEquiv`. -/
theorem diagramCopowerHomEquiv_def (i : I) (A : Type v) (X : I ⥤ Type v)
    (α : diagramCopower i A ⟶ X) :
    diagramCopowerHomEquiv i A X α = fun a ↦ α.app i (diagramCopowerIncl i A (𝟙 i) a) :=
  rfl

/-- For a natural transformation $\alpha : \mathbf{I}(i, -) \odot A \longrightarrow X$ and an
element $a \in A$, the universal hom-equivalence `CategoryTheory.diagramCopowerHomEquiv` evaluates
$\alpha$ at the identity inclusion $\iota_{\mathrm{id}_i}(a)$. -/
@[simp, grind =]
theorem diagramCopowerHomEquiv_apply (i : I) (A : Type v) (X : I ⥤ Type v)
    (α : diagramCopower i A ⟶ X) (a : A) :
    diagramCopowerHomEquiv i A X α a = α.app i (diagramCopowerIncl i A (𝟙 i) a) :=
  rfl

/-- Evaluating `CategoryTheory.diagramCopowerHomEquiv` on the identity natural transformation of
$\mathbf{I}(i, -) \odot A$ yields the canonical identity inclusion $\iota_{\mathrm{id}_i}$. -/
@[simp, grind =]
theorem diagramCopowerHomEquiv_id (i : I) (A : Type v) :
    diagramCopowerHomEquiv i A (diagramCopower i A) (𝟙 (diagramCopower i A)) =
      diagramCopowerIncl i A (𝟙 i) :=
  rfl

/-- For a map $g : A \to X(i)$, an object $d \in \mathbf{I}$, and a pair
$p = (v, a) \in (\mathbf{I}(i, -) \odot A)(d)$, the inverse of
`CategoryTheory.diagramCopowerHomEquiv` evaluates at $d$ and $p$ to $X(v)(g(a))$. -/
@[simp, grind =]
theorem diagramCopowerHomEquiv_symm_apply_app (i : I) (A : Type v) (X : I ⥤ Type v)
    (g : A → X.obj i) (d : I) (p : (diagramCopower i A).obj d) :
    ((diagramCopowerHomEquiv i A X).symm g).app d p = X.map p.1 (g p.2) :=
  rfl

/-- For a map $g : A \to X(i)$, a morphism $v : i \longrightarrow d$ in $\mathbf{I}$, and an
element $a \in A$, the inverse of `CategoryTheory.diagramCopowerHomEquiv` sends the canonical
inclusion $\iota_v(a)$ at $d$ to $X(v)(g(a))$. -/
@[grind =]
theorem diagramCopowerHomEquiv_symm_apply_app_incl (i : I) (A : Type v) (X : I ⥤ Type v)
    (g : A → X.obj i) {d : I} (v : i ⟶ d) (a : A) :
    ((diagramCopowerHomEquiv i A X).symm g).app d (diagramCopowerIncl i A v a) =
      X.map v (g a) :=
  rfl

/-- Contravariant naturality of `CategoryTheory.diagramCopowerHomEquiv` in the fiber set:
precomposing $\alpha : \mathbf{I}(i, -) \odot A \longrightarrow X$ with
$\mathbf{I}(i, -) \odot f$ corresponds to precomposing with $f : A' \to A$. -/
@[grind =]
theorem diagramCopowerHomEquiv_comp_left (i : I) {A' A : Type v} (f : A' → A) (X : I ⥤ Type v)
    (α : diagramCopower i A ⟶ X) :
    diagramCopowerHomEquiv i A' X (diagramCopowerMap i f ≫ α) =
      diagramCopowerHomEquiv i A X α ∘ f :=
  rfl

/-- Covariant naturality of `CategoryTheory.diagramCopowerHomEquiv` in the target diagram:
postcomposing $\alpha : \mathbf{I}(i, -) \odot A \longrightarrow X$ with
$\beta : X \longrightarrow Y$ corresponds to postcomposing with $\beta_i : X(i) \to Y(i)$. -/
@[grind =]
theorem diagramCopowerHomEquiv_comp_right (i : I) (A : Type v) {X Y : I ⥤ Type v}
    (α : diagramCopower i A ⟶ X) (β : X ⟶ Y) :
    diagramCopowerHomEquiv i A Y (α ≫ β) =
      β.app i ∘ diagramCopowerHomEquiv i A X α :=
  rfl

/-- Naturality of the inverse of `CategoryTheory.diagramCopowerHomEquiv` in the fiber set:
for $f : A' \to A$ and $g : A \to X(i)$, the natural transformation associated to $g \circ f$
factors as $(\mathbf{I}(i, -) \odot f)$ followed by the natural transformation associated to $g$.
-/
@[grind =]
theorem diagramCopowerHomEquiv_symm_comp_left (i : I) {A' A : Type v} (f : A' → A) (X : I ⥤ Type v)
    (g : A → X.obj i) :
    (diagramCopowerHomEquiv i A' X).symm (g ∘ f) =
      diagramCopowerMap i f ≫ (diagramCopowerHomEquiv i A X).symm g := by
  ext d ⟨v, a⟩
  rfl

/-- Naturality of the inverse of `CategoryTheory.diagramCopowerHomEquiv` in the target diagram:
for $g : A \to X(i)$ and $\beta : X \longrightarrow Y$, the natural transformation associated to
$\beta_i \circ g$ factors as the natural transformation associated to $g$ followed by $\beta$. -/
@[grind =]
theorem diagramCopowerHomEquiv_symm_comp_right (i : I) (A : Type v) {X Y : I ⥤ Type v}
    (g : A → X.obj i) (β : X ⟶ Y) :
    (diagramCopowerHomEquiv i A Y).symm (β.app i ∘ g) =
      (diagramCopowerHomEquiv i A X).symm g ≫ β := by
  ext d ⟨v, a⟩
  dsimp [diagramCopowerHomEquiv]
  exact (ConcreteCategory.congr_hom (β.naturality v) (g a)).symm

/-- The free copower functor $\mathbf{I}(i, -) \odot (-)$ is left adjoint to evaluation at
$i \in \mathbf{I}$ on $\mathbf{I} \Rightarrow \mathbf{Set}$. -/
def diagramCopowerAdjunction (i : I) :
    diagramCopowerFunctor i ⊣ (evaluation I (Type v)).obj i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦ (diagramCopowerHomEquiv i A X).trans TypeCat.homEquiv.symm
      homEquiv_naturality_left_symm := fun f g ↦
        diagramCopowerHomEquiv_symm_comp_left i f _ g
      homEquiv_naturality_right := fun α β ↦
        congrArg TypeCat.ofHom (diagramCopowerHomEquiv_comp_right i _ α β) }

/-- Explicit definition of `CategoryTheory.diagramCopowerAdjunction`. -/
theorem diagramCopowerAdjunction_def (i : I) :
    diagramCopowerAdjunction i =
      Adjunction.mkOfHomEquiv
        { homEquiv := fun A X ↦ (diagramCopowerHomEquiv i A X).trans TypeCat.homEquiv.symm
          homEquiv_naturality_left_symm := fun f g ↦
            diagramCopowerHomEquiv_symm_comp_left i f _ g
          homEquiv_naturality_right := fun α β ↦
            congrArg TypeCat.ofHom (diagramCopowerHomEquiv_comp_right i _ α β) } :=
  rfl

/- `CategoryTheory.diagramCopowerAdjunction` witnesses `CategoryTheory.Functor.IsLeftAdjoint` on
`CategoryTheory.diagramCopowerFunctor`; because `CategoryTheory.Functor.IsLeftAdjoint` is
proposition-valued, this global instance introduces no diamonds. -/
/-- For every object $i \in \mathbf{I}$, the free copower functor
`CategoryTheory.diagramCopowerFunctor` is a left adjoint functor. -/
instance instIsLeftAdjointDiagramCopowerFunctor (i : I) :
    (diagramCopowerFunctor i).IsLeftAdjoint :=
  (diagramCopowerAdjunction i).isLeftAdjoint

/-- The unit component at $A$ of `CategoryTheory.diagramCopowerAdjunction` is the morphism sending
$a \in A$ to $(\mathrm{id}_i, a) \in \mathrm{Hom}_{\mathbf{I}}(i, i) \times A$. -/
@[simp, grind =]
theorem diagramCopowerAdjunction_unit_app (i : I) (A : Type v) :
    (diagramCopowerAdjunction i).unit.app A = TypeCat.ofHom (fun a ↦ (𝟙 i, a)) :=
  rfl

/-- Applying the unit of `CategoryTheory.diagramCopowerAdjunction` at $A$ to $a \in A$ yields the
canonical identity inclusion $\iota_{\mathrm{id}_i}(a)$. -/
@[grind =]
theorem diagramCopowerAdjunction_unit_app_apply (i : I) (A : Type v) (a : A) :
    (diagramCopowerAdjunction i).unit.app A a = diagramCopowerIncl i A (𝟙 i) a :=
  rfl

/-- The counit of `CategoryTheory.diagramCopowerAdjunction` at a diagram $X : \mathbf{I} \to
\mathbf{Set}$ acts at $d \in \mathbf{I}$ by sending $(v, x) \in \mathrm{Hom}_{\mathbf{I}}(i, d)
\times X(i)$ to $X(v)(x)$. -/
@[simp, grind =]
theorem diagramCopowerAdjunction_counit_app_app (i : I) (X : I ⥤ Type v) (d : I) :
    ((diagramCopowerAdjunction i).counit.app X).app d =
      TypeCat.ofHom (fun p ↦ X.map p.1 p.2) :=
  rfl

/-- Applying the counit of `CategoryTheory.diagramCopowerAdjunction` at $X$ and $d \in \mathbf{I}$
to a canonical inclusion $\iota_v(x)$ evaluates the transition map $X(v)$ at $x \in X(i)$. -/
@[grind =]
theorem diagramCopowerAdjunction_counit_app_app_incl (i : I) (X : I ⥤ Type v) {d : I}
    (v : i ⟶ d) (x : X.obj i) :
    ((diagramCopowerAdjunction i).counit.app X).app d (diagramCopowerIncl i (X.obj i) v x) =
      X.map v x :=
  rfl

/-- The forward hom-equivalence of `CategoryTheory.diagramCopowerAdjunction` sends a natural
transformation $\alpha : \mathbf{I}(i, -) \odot A \longrightarrow X$ to the morphism in
$\mathbf{Set}$ induced by `CategoryTheory.diagramCopowerHomEquiv`. -/
@[simp, grind =]
theorem diagramCopowerAdjunction_homEquiv (i : I) (A : Type v) (X : I ⥤ Type v)
    (α : (diagramCopowerFunctor i).obj A ⟶ X) :
    dsimp% (diagramCopowerAdjunction i).homEquiv A X α =
      TypeCat.ofHom (diagramCopowerHomEquiv i A X α) :=
  rfl

/-- Applying the forward hom-equivalence of `CategoryTheory.diagramCopowerAdjunction` to
$\alpha : \mathbf{I}(i, -) \odot A \longrightarrow X$ and $a \in A$ agrees with
`CategoryTheory.diagramCopowerHomEquiv`. -/
@[grind =]
theorem diagramCopowerAdjunction_homEquiv_apply (i : I) (A : Type v) (X : I ⥤ Type v)
    (α : (diagramCopowerFunctor i).obj A ⟶ X) (a : A) :
    (diagramCopowerAdjunction i).homEquiv A X α a = diagramCopowerHomEquiv i A X α a :=
  rfl

/-- For a morphism $g : A \longrightarrow X(i)$ in $\mathbf{Set}$ and an object $d \in \mathbf{I}$,
the inverse hom-equivalence of `CategoryTheory.diagramCopowerAdjunction` has $d$-component sending
$(v, a)$ to $X(v)(g(a))$. -/
@[simp, grind =]
theorem diagramCopowerAdjunction_homEquiv_symm_app (i : I) (A : Type v) (X : I ⥤ Type v)
    (g : A ⟶ X.obj i) (d : I) :
    dsimp% (((diagramCopowerAdjunction i).homEquiv A X).symm g).app d =
      TypeCat.ofHom (fun p ↦ X.map p.1 (g p.2)) :=
  rfl

/-- Applying the inverse hom-equivalence of `CategoryTheory.diagramCopowerAdjunction` at
$g : A \longrightarrow X(i)$ and $d \in \mathbf{I}$ to a canonical inclusion $\iota_v(a)$ yields
$X(v)(g(a))$. -/
@[grind =]
theorem diagramCopowerAdjunction_homEquiv_symm_app_incl (i : I) (A : Type v) (X : I ⥤ Type v)
    (g : A ⟶ ((evaluation I (Type v)).obj i).obj X) {d : I} (v : i ⟶ d) (a : A) :
    (((diagramCopowerAdjunction i).homEquiv A X).symm g).app d (diagramCopowerIncl i A v a) =
      X.map v (g a) :=
  rfl

end DiagramCopowerAdjunction

section SeparationWitnesses

/-- In the category of sets at the object $\mathbb{N}$, the canonical free copower inclusions
`CategoryTheory.diagramCopowerIncl` indexed by the identity morphism and the successor map
`Nat.succ` are distinct for every $a \in \mathbb{N}$. -/
theorem diagramCopowerIncl_type_nat_id_ne_succ (a : ℕ) :
    diagramCopowerIncl (I := Type 0) ℕ ℕ (𝟙 ℕ) a ≠
      diagramCopowerIncl (I := Type 0) ℕ ℕ (TypeCat.ofHom Nat.succ) a := by
  intro h
  simpa using ConcreteCategory.congr_hom ((diagramCopowerIncl_inj ℕ ℕ).mp h).1 0

/-- In the category of sets at the object $\mathbb{N}$, the counit of
`CategoryTheory.diagramCopowerAdjunction` at the identity diagram separates the canonical
inclusions indexed by the identity morphism and `Nat.succ` for every $n \in \mathbb{N}$. -/
theorem diagramCopowerAdjunction_counit_id_incl_id_ne_succ (n : ℕ) :
    ((diagramCopowerAdjunction (I := Type 0) ℕ).counit.app (𝟭 (Type 0))).app ℕ
        (diagramCopowerIncl (I := Type 0) ℕ ℕ (𝟙 ℕ) n) ≠
      ((diagramCopowerAdjunction (I := Type 0) ℕ).counit.app (𝟭 (Type 0))).app ℕ
        (diagramCopowerIncl (I := Type 0) ℕ ℕ (TypeCat.ofHom Nat.succ) n) := by
  have h1 : ((diagramCopowerAdjunction (I := Type 0) ℕ).counit.app (𝟭 (Type 0))).app ℕ
      (diagramCopowerIncl (I := Type 0) ℕ ℕ (𝟙 ℕ) n) = n := rfl
  have h2 : ((diagramCopowerAdjunction (I := Type 0) ℕ).counit.app (𝟭 (Type 0))).app ℕ
      (diagramCopowerIncl (I := Type 0) ℕ ℕ (TypeCat.ofHom Nat.succ) n) = n + 1 := rfl
  rw [h1, h2]
  exact Nat.ne_of_lt (Nat.lt_succ_self n)

/-- Nontrivial separation witness on $\mathbf{Set}$ at $\mathbb{N}$: there exist a diagram
$X : \mathbf{Set} \to \mathbf{Set}$ with nontrivial fiber $X(\mathbb{N})$, two distinct morphisms
$v_1 \neq v_2$ in the nontrivial endomorphism set $\mathrm{Hom}_{\mathbf{Set}}(\mathbb{N},
\mathbb{N})$, and an element $x \in X(\mathbb{N})$ whose canonical copower inclusions are separated
by the counit of `CategoryTheory.diagramCopowerAdjunction`. -/
theorem exists_nontrivial_diagramCopower_counit_sep :
    ∃ (X : Type 0 ⥤ Type 0) (v₁ v₂ : (ℕ : Type 0) ⟶ ℕ) (x : X.obj ℕ),
      Nontrivial ((ℕ : Type 0) ⟶ ℕ) ∧ Nontrivial (X.obj ℕ) ∧ v₁ ≠ v₂ ∧
      ((diagramCopowerAdjunction (I := Type 0) ℕ).counit.app X).app ℕ
          (diagramCopowerIncl (I := Type 0) ℕ (X.obj ℕ) v₁ x) ≠
        ((diagramCopowerAdjunction (I := Type 0) ℕ).counit.app X).app ℕ
          (diagramCopowerIncl (I := Type 0) ℕ (X.obj ℕ) v₂ x) :=
  ⟨𝟭 (Type 0), 𝟙 ℕ, TypeCat.ofHom Nat.succ, (0 : ℕ),
    ⟨𝟙 ℕ, TypeCat.ofHom Nat.succ, fun h ↦ by
      simpa using ConcreteCategory.congr_hom h 0⟩,
    ⟨(0 : ℕ), (1 : ℕ), Nat.zero_ne_one⟩,
    fun h ↦ by simpa using ConcreteCategory.congr_hom h 0,
    diagramCopowerAdjunction_counit_id_incl_id_ne_succ 0⟩

end SeparationWitnesses

end CategoryTheory
