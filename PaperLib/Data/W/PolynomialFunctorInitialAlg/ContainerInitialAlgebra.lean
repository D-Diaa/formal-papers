module

public import Mathlib.Data.PFunctor.Univariate.Basic
public import PaperLib.Data.W.Basic

/-!
# Polynomial Containers, Initial `W`-Type Algebras, Lambek's Lemma, and Subterm Well-Foundedness

This module develops the Abbott–Altenkirch–Ghani theory of unary polynomial containers, their
closure under polynomial type constructors, their initial algebras realized by Martin-Löf
well-founded trees `WType`, Lambek's Lemma for arbitrary initial container algebras, and the
equivalence between inductive accessibility and the absence of infinite descending chains applied
to subtrees of `W`-types. All results are proved under standard Lean axioms.

## Main declarations

- `Data.WContainerTreeWilf.ContainerPolynomial`, `ContainerPolynomial.equivPFunctor`,
  `ContainerPolynomial.Eval`, `ContainerPolynomial.map`, `ContainerPolynomial.map_id`,
  `ContainerPolynomial.map_comp`: polynomial containers, equivalence with `PFunctor`, polynomial
  extension, and functoriality.
- `Data.WContainerTreeWilf.ContainerMorphism`, `ContainerNatTrans`,
  `ContainerMorphism.equivNatTrans`: container morphisms and the Yoneda representation equivalence
  identifying container morphisms with polymorphic natural transformations between extensions.
- `ContainerPolynomial.const`, `ContainerPolynomial.id`, `ContainerPolynomial.sum`,
  `ContainerPolynomial.prod`, `ContainerPolynomial.comp`, `ContainerPolynomial.pi` together with
  `evalConstEquiv`, `evalIdEquiv`, `evalSumEquiv`, `evalProdEquiv`, `evalCompEquiv`, and
  `evalPiEquiv`: closure of polynomial containers under constant, identity, binary sum, binary
  product, composition, and dependent product.
- `ContainerAlgebra`, `ContainerAlgHom`, `ContainerAlgIso`, `wTypeInitialAlgebra`,
  `wTypeCatamorphism`, `wType_initialAlgebra_uniqueCatamorphism`, `wTypeCatamorphism_fusion`,
  `wTypeCatamorphism_bananaSplit`: container algebras, homomorphisms, isomorphisms, initial
  `WType` algebras, catamorphisms, and the fusion and banana-split laws.
- `IsInitialContainerAlgebra`, `lambekLemmaInitialAlgebraIso`, `wTypeAlgEquiv`: Lambek's Lemma
  showing that the structure map of any initial container algebra at universe `max u v w` is an
  algebra isomorphism, specializing to `C.Eval (WType C.Pos) ≃ WType C.Pos`.
- `DirectSubterm`, `ProperSubterm`, `wType_subterm_wellFounded_noCycle`, `IsDescendingChain`,
  `acc_iff_no_descendingChain`, `wType_no_posBranching_descendingChain`: well-foundedness and
  acyclicity of subterms on `WType C.Pos`, general accessibility versus descending chains, and the
  absence of infinite position-branching descending chains.
- `natContainer`, `binTreeContainer`, `natAlg`, `natAlgIsoWType`, `binTreeSizeAlg`,
  `binTreeHeightAlg`, `natGt_isDescendingChain`: concrete non-degenerate witnesses inhabiting
  every structure and predicate.
-/

universe u v w w' w₀ w₁ w₂ u₁ v₁ u₂ v₂ u₃ v₃

namespace Data.WContainerTreeWilf

public section

/-! ### Section 1: Polynomial containers, extensions, and container morphisms -/

/-- An Abbott–Altenkirch–Ghani unary polynomial container, consisting of a type of constructor
shapes `Shape` and a family of position (arity) types `Pos : Shape → Type v`. -/
structure ContainerPolynomial : Type (max (u + 1) (v + 1)) where
  /-- The type of shapes (constructor tags). -/
  Shape : Type u
  /-- The family of position types indexed by each shape. -/
  Pos : Shape → Type v

namespace ContainerPolynomial

/-- Canonical equivalence identifying `ContainerPolynomial.{u, v}` with Mathlib's
`PFunctor.{u, v}`. -/
@[expose] def equivPFunctor : ContainerPolynomial.{u, v} ≃ PFunctor.{u, v} where
  toFun C := ⟨C.Shape, C.Pos⟩
  invFun P := ⟨P.A, P.B⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivPFunctor_apply_A (C : ContainerPolynomial.{u, v}) :
    (equivPFunctor C).A = C.Shape :=
  rfl

@[simp, grind =]
theorem equivPFunctor_apply_B (C : ContainerPolynomial.{u, v}) :
    (equivPFunctor C).B = C.Pos :=
  rfl

@[simp, grind =]
theorem equivPFunctor_symm_Shape (P : PFunctor.{u, v}) :
    (equivPFunctor.symm P).Shape = P.A :=
  rfl

@[simp, grind =]
theorem equivPFunctor_symm_Pos (P : PFunctor.{u, v}) :
    (equivPFunctor.symm P).Pos = P.B :=
  rfl

/-- Extensionality criterion for polynomial containers via equal shape types and heterogeneous
equality of position families. -/
theorem ext {C D : ContainerPolynomial.{u, v}} (hS : C.Shape = D.Shape)
    (hP : HEq C.Pos D.Pos) : C = D := by
  cases C; cases D; cases hS; cases hP; rfl

/-- The polynomial endofunctor extension `⟦C⟧ X = Σ a : C.Shape, C.Pos a → X` of a container `C`
evaluated on a type `X`. -/
abbrev Eval (C : ContainerPolynomial.{u, v}) (X : Type w) : Type (max u v w) :=
  Σ a : C.Shape, C.Pos a → X

/-- Equivalence between `C.Eval X` and the Mathlib polynomial functor object
`(C.equivPFunctor).Obj X`. -/
@[expose] def evalEquivPFunctorObj (C : ContainerPolynomial.{u, v}) (X : Type w) :
    C.Eval X ≃ (equivPFunctor C) X where
  toFun x := PFunctor.Obj.mk x.1 x.2
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem evalEquivPFunctorObj_apply (C : ContainerPolynomial.{u, v}) (X : Type w)
    (a : C.Shape) (f : C.Pos a → X) :
    evalEquivPFunctorObj C X ⟨a, f⟩ = PFunctor.Obj.mk a f :=
  rfl

@[simp, grind =]
theorem evalEquivPFunctorObj_symm_apply (C : ContainerPolynomial.{u, v}) (X : Type w)
    (a : C.Shape) (f : C.Pos a → X) :
    (evalEquivPFunctorObj C X).symm (PFunctor.Obj.mk a f) = ⟨a, f⟩ :=
  rfl

/-- Functorial action of the container extension `C.Eval` on a function `f : X → Y`. -/
@[expose] def map {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'}
    (f : X → Y) (x : C.Eval X) : C.Eval Y :=
  ⟨x.1, f ∘ x.2⟩

/-- Definitional characterization of `ContainerPolynomial.map`. -/
theorem map_def {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'} (f : X → Y) :
    C.map f = fun x ↦ ⟨x.1, f ∘ x.2⟩ := by
  rfl

@[simp, grind =]
theorem map_mk {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'}
    (f : X → Y) (a : C.Shape) (g : C.Pos a → X) :
    C.map f ⟨a, g⟩ = ⟨a, f ∘ g⟩ := by
  rfl

@[simp, grind =]
theorem map_fst {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'}
    (f : X → Y) (x : C.Eval X) :
    (C.map f x).1 = x.1 := by
  rfl

@[simp, grind =]
theorem map_snd {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'}
    (f : X → Y) (x : C.Eval X) (p : C.Pos x.1) :
    (C.map f x).2 p = f (x.2 p) := by
  rfl

/-- Functorial identity law for `ContainerPolynomial.map`. -/
@[simp, grind =]
theorem map_id {C : ContainerPolynomial.{u, v}} {X : Type w} (x : C.Eval X) :
    C.map id x = x := by
  cases x; rfl

/-- Unapplied functorial identity law for `ContainerPolynomial.map`. -/
theorem map_id_eq (C : ContainerPolynomial.{u, v}) (X : Type w) :
    C.map (id : X → X) = id :=
  funext map_id

/-- Functorial composition law for `ContainerPolynomial.map`. -/
@[simp, grind =]
theorem map_comp {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'} {Z : Type w₁}
    (g : Y → Z) (f : X → Y) (x : C.Eval X) :
    C.map g (C.map f x) = C.map (g ∘ f) x := by
  cases x; rfl

/-- Unapplied functorial composition law for `ContainerPolynomial.map`. -/
theorem map_comp_eq {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'} {Z : Type w₁}
    (g : Y → Z) (f : X → Y) :
    C.map g ∘ C.map f = C.map (g ∘ f) :=
  funext (map_comp g f)

/-- Extensionality for values in `C.Eval X` sharing the same shape. -/
theorem eval_mk_eq {C : ContainerPolynomial.{u, v}} {X : Type w}
    {a : C.Shape} {f g : C.Pos a → X} (h : ∀ p, f p = g p) :
    (⟨a, f⟩ : C.Eval X) = ⟨a, g⟩ := by
  congr 1; exact funext h

/-- Compatibility of `ContainerPolynomial.map` with `PFunctor.map` across `evalEquivPFunctorObj`. -/
theorem evalEquivPFunctorObj_map {C : ContainerPolynomial.{u, v}} {X : Type w} {Y : Type w'}
    (f : X → Y) (x : C.Eval X) :
    C.evalEquivPFunctorObj Y (C.map f x) =
      (equivPFunctor C).map f (C.evalEquivPFunctorObj X x) := by
  cases x; rfl

end ContainerPolynomial

/-- A morphism of polynomial containers from `C` to `D`: a covariant map on shapes together with
a contravariant family of maps on positions. -/
structure ContainerMorphism (C : ContainerPolynomial.{u₁, v₁})
    (D : ContainerPolynomial.{u₂, v₂}) : Type (max u₁ v₁ u₂ v₂) where
  /-- The covariant map on shapes. -/
  toShape : C.Shape → D.Shape
  /-- The contravariant reindexing map on positions over each shape. -/
  toPos : ∀ a : C.Shape, D.Pos (toShape a) → C.Pos a

/-- A polymorphic natural transformation between the container extensions `C.Eval` and `D.Eval`
at carrier universe `w`. -/
@[ext]
structure ContainerNatTrans (C : ContainerPolynomial.{u₁, v₁})
    (D : ContainerPolynomial.{u₂, v₂}) : Type (max u₁ v₁ u₂ v₂ (w + 1)) where
  /-- Component map at each type `X : Type w`. -/
  app : ∀ (X : Type w), C.Eval X → D.Eval X
  /-- Naturality square for every function `f : X → Y` in `Type w`. -/
  naturality : ∀ {X Y : Type w} (f : X → Y) (x : C.Eval X),
    app Y (C.map f x) = D.map f (app X x)

namespace ContainerMorphism

/-- Extensionality for `ContainerMorphism` when shape maps are equal and position maps are
heterogeneously equal. -/
theorem ext {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {m₁ m₂ : ContainerMorphism C D} (hS : m₁.toShape = m₂.toShape)
    (hP : HEq m₁.toPos m₂.toPos) : m₁ = m₂ := by
  cases m₁; cases m₂; cases hS; cases hP; rfl

/-- Pointwise extensionality for `ContainerMorphism`. -/
theorem ext_pointwise {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {m₁ m₂ : ContainerMorphism C D}
    (hS : ∀ a, m₁.toShape a = m₂.toShape a)
    (hP : ∀ a p, m₁.toPos a p = m₂.toPos a (hS a ▸ p)) : m₁ = m₂ := by
  have hSf : m₁.toShape = m₂.toShape := funext hS
  refine ext hSf ?_
  cases m₁ with | mk s₁ p₁ =>
  cases m₂ with | mk s₂ p₂ =>
  dsimp at hSf hS hP
  subst hSf
  exact heq_of_eq (funext fun a ↦ funext fun p ↦ hP a p)

/-- The identity container morphism on `C`. -/
@[expose] def id (C : ContainerPolynomial.{u, v}) : ContainerMorphism C C where
  toShape a := a
  toPos _ p := p

/-- Composition of container morphisms `m₂ ∘ m₁`. -/
@[expose] def comp {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}}
    (m₂ : ContainerMorphism D E) (m₁ : ContainerMorphism C D) : ContainerMorphism C E where
  toShape a := m₂.toShape (m₁.toShape a)
  toPos a p := m₁.toPos a (m₂.toPos (m₁.toShape a) p)

@[simp, grind =]
theorem id_toShape (C : ContainerPolynomial.{u, v}) (a : C.Shape) :
    (ContainerMorphism.id C).toShape a = a := by
  rfl

@[simp, grind =]
theorem id_toPos (C : ContainerPolynomial.{u, v}) (a : C.Shape) (p : C.Pos a) :
    (ContainerMorphism.id C).toPos a p = p := by
  rfl

@[simp, grind =]
theorem comp_toShape {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}}
    (m₂ : ContainerMorphism D E) (m₁ : ContainerMorphism C D) (a : C.Shape) :
    (m₂.comp m₁).toShape a = m₂.toShape (m₁.toShape a) := by
  rfl

@[simp, grind =]
theorem comp_toPos {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}}
    (m₂ : ContainerMorphism D E) (m₁ : ContainerMorphism C D) (a : C.Shape)
    (p : E.Pos (m₂.toShape (m₁.toShape a))) :
    (m₂.comp m₁).toPos a p = m₁.toPos a (m₂.toPos (m₁.toShape a) p) := by
  rfl

@[simp]
theorem id_comp {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (m : ContainerMorphism C D) : (ContainerMorphism.id D).comp m = m := by
  rfl

@[simp]
theorem comp_id {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (m : ContainerMorphism C D) : m.comp (ContainerMorphism.id C) = m := by
  rfl

theorem comp_assoc {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}} {F : ContainerPolynomial.{u, v}}
    (m₃ : ContainerMorphism E F) (m₂ : ContainerMorphism D E) (m₁ : ContainerMorphism C D) :
    (m₃.comp m₂).comp m₁ = m₃.comp (m₂.comp m₁) := by
  rfl

/-- The natural transformation `C.Eval ⟹ D.Eval` induced by a container morphism `m`. -/
def toNatTrans {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (m : ContainerMorphism C D) : ContainerNatTrans.{w} C D where
  app _ x := ⟨m.toShape x.1, fun p ↦ x.2 (m.toPos x.1 p)⟩
  naturality _ _ := rfl

@[simp, grind =]
theorem toNatTrans_app {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (m : ContainerMorphism C D) (X : Type w) (a : C.Shape) (f : C.Pos a → X) :
    (toNatTrans.{w} m).app X ⟨a, f⟩ = ⟨m.toShape a, fun p ↦ f (m.toPos a p)⟩ := by
  rfl

/-- Extraction of a container morphism from a natural transformation `C.Eval ⟹ D.Eval` at
universe `max v₁ w`, via Yoneda evaluation at the generic element `⟨a, ULift.up⟩`. -/
@[expose] def ofNatTrans {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (α : ContainerNatTrans.{max v₁ w} C D) : ContainerMorphism C D where
  toShape a := (α.app (ULift.{w} (C.Pos a)) ⟨a, ULift.up⟩).1
  toPos a p := ((α.app (ULift.{w} (C.Pos a)) ⟨a, ULift.up⟩).2 p).down

@[simp, grind =]
theorem ofNatTrans_toShape {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (α : ContainerNatTrans.{max v₁ w} C D) (a : C.Shape) :
    (ofNatTrans α).toShape a = (α.app (ULift.{w} (C.Pos a)) ⟨a, ULift.up⟩).1 := by
  rfl

@[simp, grind =]
theorem ofNatTrans_toPos {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    (α : ContainerNatTrans.{max v₁ w} C D) (a : C.Shape)
    (p : D.Pos (α.app (ULift.{w} (C.Pos a)) ⟨a, ULift.up⟩).1) :
    (ofNatTrans α).toPos a p = ((α.app (ULift.{w} (C.Pos a)) ⟨a, ULift.up⟩).2 p).down := by
  rfl

/-- Left inverse of the container representation correspondence. -/
theorem ofNatTrans_toNatTrans {C : ContainerPolynomial.{u₁, v₁}}
    {D : ContainerPolynomial.{u₂, v₂}} (m : ContainerMorphism C D) :
    ofNatTrans.{w} (toNatTrans.{max v₁ w} m) = m := by
  rfl

/-- Right inverse of the container representation correspondence. -/
theorem toNatTrans_ofNatTrans {C : ContainerPolynomial.{u₁, v₁}}
    {D : ContainerPolynomial.{u₂, v₂}} (α : ContainerNatTrans.{max v₁ w} C D) :
    toNatTrans (ofNatTrans α) = α := by
  apply ContainerNatTrans.ext
  funext X x
  rcases x with ⟨a, f⟩
  have hx : (⟨a, f⟩ : C.Eval X) = C.map (fun u : ULift.{w} (C.Pos a) ↦ f u.down) ⟨a, ULift.up⟩ :=
    rfl
  rw [hx, α.naturality]
  rfl

/-- **Container Representation Theorem** (Abbott–Altenkirch–Ghani): container morphisms from `C`
to `D` are in canonical bijection with natural transformations `C.Eval ⟹ D.Eval` at any
universe `max v₁ w` containing the position types of `C`. -/
def equivNatTrans {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}} :
    ContainerMorphism C D ≃ ContainerNatTrans.{max v₁ w} C D where
  toFun := toNatTrans
  invFun := ofNatTrans
  left_inv := ofNatTrans_toNatTrans
  right_inv := toNatTrans_ofNatTrans

@[simp, grind =]
theorem equivNatTrans_apply {C : ContainerPolynomial.{u₁, v₁}}
    {D : ContainerPolynomial.{u₂, v₂}} (m : ContainerMorphism C D) :
    equivNatTrans.{w} m = toNatTrans.{max v₁ w} m := by
  rfl

@[simp, grind =]
theorem equivNatTrans_symm_apply {C : ContainerPolynomial.{u₁, v₁}}
    {D : ContainerPolynomial.{u₂, v₂}} (α : ContainerNatTrans.{max v₁ w} C D) :
    equivNatTrans.symm α = ofNatTrans α := by
  rfl

end ContainerMorphism

namespace ContainerNatTrans

/-- The identity natural transformation on `C.Eval`. -/
def id (C : ContainerPolynomial.{u, v}) : ContainerNatTrans.{w} C C where
  app _ x := x
  naturality _ _ := rfl

/-- Vertical composition of natural transformations between container extensions. -/
def comp {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}}
    (β : ContainerNatTrans.{w} D E) (α : ContainerNatTrans.{w} C D) :
    ContainerNatTrans.{w} C E where
  app X x := β.app X (α.app X x)
  naturality f x := by rw [α.naturality, β.naturality]

@[simp, grind =]
theorem id_app (C : ContainerPolynomial.{u, v}) (X : Type w) (x : C.Eval X) :
    (ContainerNatTrans.id C).app X x = x := by
  rfl

@[simp, grind =]
theorem comp_app {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}}
    (β : ContainerNatTrans.{w} D E) (α : ContainerNatTrans.{w} C D)
    (X : Type w) (x : C.Eval X) :
    (β.comp α).app X x = β.app X (α.app X x) := by
  rfl

theorem toNatTrans_id (C : ContainerPolynomial.{u, v}) :
    ContainerMorphism.toNatTrans.{w} (ContainerMorphism.id C) = ContainerNatTrans.id C := by
  rfl

theorem toNatTrans_comp {C : ContainerPolynomial.{u₁, v₁}} {D : ContainerPolynomial.{u₂, v₂}}
    {E : ContainerPolynomial.{u₃, v₃}}
    (m₂ : ContainerMorphism D E) (m₁ : ContainerMorphism C D) :
    ContainerMorphism.toNatTrans.{w} (m₂.comp m₁) =
      (ContainerMorphism.toNatTrans.{w} m₂).comp (ContainerMorphism.toNatTrans.{w} m₁) := by
  rfl

end ContainerNatTrans

/-! ### Section 2: Closure of polynomial containers under type constructors -/

namespace ContainerPolynomial

/-- The constant container `const A`, whose extension evaluates to `A` at every type. -/
@[expose] def const (A : Type u) : ContainerPolynomial.{u, v} where
  Shape := A
  Pos _ := PEmpty.{v + 1}

/-- Canonical equivalence `(const A).Eval X ≃ A`. -/
def evalConstEquiv (A : Type u) (X : Type w) : (const.{u, v} A).Eval X ≃ A where
  toFun x := x.1
  invFun a := ⟨a, PEmpty.elim⟩
  left_inv x := by
    rcases x with ⟨a, f⟩
    exact eval_mk_eq (fun e ↦ e.elim)
  right_inv _ := rfl

@[simp, grind =]
theorem evalConstEquiv_apply (A : Type u) (X : Type w) (x : (const.{u, v} A).Eval X) :
    evalConstEquiv A X x = x.1 := by
  rfl

@[simp, grind =]
theorem evalConstEquiv_symm_apply (A : Type u) (X : Type w) (a : A) :
    (evalConstEquiv.{u, v, w} A X).symm a = ⟨a, PEmpty.elim⟩ := by
  rfl

theorem evalConstEquiv_map (A : Type u) {X : Type w} {Y : Type w'}
    (f : X → Y) (x : (const.{u, v} A).Eval X) :
    evalConstEquiv A Y ((const.{u, v} A).map f x) = evalConstEquiv A X x := by
  rfl

/-- The identity container `id`, whose extension evaluates to `X` at every type `X`. -/
@[expose] def id : ContainerPolynomial.{u, v} where
  Shape := PUnit.{u + 1}
  Pos _ := PUnit.{v + 1}

/-- Canonical equivalence `id.Eval X ≃ X`. -/
def evalIdEquiv (X : Type w) : ContainerPolynomial.id.{u, v}.Eval X ≃ X where
  toFun x := x.2 PUnit.unit
  invFun x := ⟨PUnit.unit, fun _ ↦ x⟩
  left_inv x := by
    rcases x with ⟨⟨⟩, f⟩
    exact eval_mk_eq (C := ContainerPolynomial.id) (fun ⟨⟩ ↦ rfl)
  right_inv _ := rfl

@[simp, grind =]
theorem evalIdEquiv_apply (X : Type w) (x : ContainerPolynomial.id.{u, v}.Eval X) :
    evalIdEquiv X x = x.2 PUnit.unit := by
  rfl

@[simp, grind =]
theorem evalIdEquiv_symm_apply (X : Type w) (x : X) :
    (evalIdEquiv.{u, v, w} X).symm x = ⟨PUnit.unit, fun _ ↦ x⟩ := by
  rfl

theorem evalIdEquiv_map {X : Type w} {Y : Type w'}
    (f : X → Y) (x : ContainerPolynomial.id.{u, v}.Eval X) :
    evalIdEquiv Y (ContainerPolynomial.id.{u, v}.map f x) = f (evalIdEquiv X x) := by
  rfl

/-- Binary coproduct (sum) of two polynomial containers. -/
@[expose] def sum (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂}) :
    ContainerPolynomial.{max u₁ u₂, max v₁ v₂} where
  Shape := C.Shape ⊕ D.Shape
  Pos := Sum.elim (fun a ↦ ULift.{v₂} (C.Pos a)) (fun b ↦ ULift.{v₁} (D.Pos b))

/-- Canonical equivalence `(C.sum D).Eval X ≃ C.Eval X ⊕ D.Eval X`. -/
def evalSumEquiv (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) : (C.sum D).Eval X ≃ C.Eval X ⊕ D.Eval X where
  toFun
    | ⟨Sum.inl a, f⟩ => Sum.inl ⟨a, fun p ↦ f (ULift.up p)⟩
    | ⟨Sum.inr b, f⟩ => Sum.inr ⟨b, fun q ↦ f (ULift.up q)⟩
  invFun
    | Sum.inl ⟨a, f⟩ => ⟨Sum.inl a, fun p ↦ f p.down⟩
    | Sum.inr ⟨b, f⟩ => ⟨Sum.inr b, fun q ↦ f q.down⟩
  left_inv x := by
    rcases x with ⟨a | b, f⟩
    · exact eval_mk_eq (C := C.sum D) (fun ⟨_⟩ ↦ rfl)
    · exact eval_mk_eq (C := C.sum D) (fun ⟨_⟩ ↦ rfl)
  right_inv y := by
    rcases y with ⟨a, f⟩ | ⟨b, f⟩ <;> rfl

@[simp, grind =]
theorem evalSumEquiv_inl (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) (a : C.Shape) (f : ULift.{v₂} (C.Pos a) → X) :
    evalSumEquiv C D X ⟨Sum.inl a, f⟩ = Sum.inl ⟨a, fun p ↦ f (ULift.up p)⟩ := by
  rfl

@[simp, grind =]
theorem evalSumEquiv_inr (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) (b : D.Shape) (f : ULift.{v₁} (D.Pos b) → X) :
    evalSumEquiv C D X ⟨Sum.inr b, f⟩ = Sum.inr ⟨b, fun q ↦ f (ULift.up q)⟩ := by
  rfl

theorem evalSumEquiv_map (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    {X : Type w} {Y : Type w'} (f : X → Y) (x : (C.sum D).Eval X) :
    evalSumEquiv C D Y ((C.sum D).map f x) =
      Sum.map (C.map f) (D.map f) (evalSumEquiv C D X x) := by
  rcases x with ⟨a | b, g⟩ <;> rfl

/-- Binary product of two polynomial containers. -/
@[expose] def prod (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂}) :
    ContainerPolynomial.{max u₁ u₂, max v₁ v₂} where
  Shape := C.Shape × D.Shape
  Pos p := C.Pos p.1 ⊕ D.Pos p.2

/-- Canonical equivalence `(C.prod D).Eval X ≃ C.Eval X × D.Eval X`. -/
def evalProdEquiv (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) : (C.prod D).Eval X ≃ C.Eval X × D.Eval X where
  toFun x := (⟨x.1.1, fun p ↦ x.2 (Sum.inl p)⟩, ⟨x.1.2, fun q ↦ x.2 (Sum.inr q)⟩)
  invFun y := ⟨(y.1.1, y.2.1), Sum.elim y.1.2 y.2.2⟩
  left_inv x := by
    rcases x with ⟨⟨a, b⟩, f⟩
    refine eval_mk_eq (C := C.prod D) (fun r ↦ ?_)
    rcases r with p | q <;> rfl
  right_inv y := by
    rcases y with ⟨⟨a, f⟩, ⟨b, g⟩⟩
    rfl

@[simp, grind =]
theorem evalProdEquiv_apply (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) (a : C.Shape) (b : D.Shape) (f : C.Pos a ⊕ D.Pos b → X) :
    evalProdEquiv C D X ⟨(a, b), f⟩ =
      (⟨a, fun p ↦ f (Sum.inl p)⟩, ⟨b, fun q ↦ f (Sum.inr q)⟩) := by
  rfl

@[simp, grind =]
theorem evalProdEquiv_symm_apply (C : ContainerPolynomial.{u₁, v₁})
    (D : ContainerPolynomial.{u₂, v₂}) (X : Type w) (x : C.Eval X) (y : D.Eval X) :
    (evalProdEquiv C D X).symm (x, y) = ⟨(x.1, y.1), Sum.elim x.2 y.2⟩ := by
  rfl

theorem evalProdEquiv_map (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    {X : Type w} {Y : Type w'} (f : X → Y) (x : (C.prod D).Eval X) :
    evalProdEquiv C D Y ((C.prod D).map f x) =
      Prod.map (C.map f) (D.map f) (evalProdEquiv C D X x) := by
  rcases x with ⟨⟨a, b⟩, g⟩
  rfl

/-- Composition of two polynomial containers `C ∘ D`, with shapes `C.Eval D.Shape` and positions
`Σ p : C.Pos a, D.Pos (g p)`. -/
@[expose] def comp (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂}) :
    ContainerPolynomial.{max u₁ v₁ u₂, max v₁ v₂} where
  Shape := C.Eval D.Shape
  Pos s := Σ p : C.Pos s.1, D.Pos (s.2 p)

/-- Canonical equivalence `(C.comp D).Eval X ≃ C.Eval (D.Eval X)`. -/
def evalCompEquiv (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) : (C.comp D).Eval X ≃ C.Eval (D.Eval X) where
  toFun x := ⟨x.1.1, fun p ↦ ⟨x.1.2 p, fun q ↦ x.2 ⟨p, q⟩⟩⟩
  invFun y := ⟨⟨y.1, fun p ↦ (y.2 p).1⟩, fun pq ↦ (y.2 pq.1).2 pq.2⟩
  left_inv x := by
    rcases x with ⟨⟨a, g⟩, h⟩
    exact eval_mk_eq (C := C.comp D) (fun ⟨p, q⟩ ↦ rfl)
  right_inv y := by
    rcases y with ⟨a, k⟩
    exact eval_mk_eq (C := C) (fun p ↦ Sigma.eta (k p))

@[simp, grind =]
theorem evalCompEquiv_apply (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    (X : Type w) (a : C.Shape) (g : C.Pos a → D.Shape)
    (h : (Σ p : C.Pos a, D.Pos (g p)) → X) :
    evalCompEquiv C D X ⟨⟨a, g⟩, h⟩ = ⟨a, fun p ↦ ⟨g p, fun q ↦ h ⟨p, q⟩⟩⟩ := by
  rfl

@[simp, grind =]
theorem evalCompEquiv_symm_apply (C : ContainerPolynomial.{u₁, v₁})
    (D : ContainerPolynomial.{u₂, v₂}) (X : Type w) (a : C.Shape)
    (k : C.Pos a → D.Eval X) :
    (evalCompEquiv C D X).symm ⟨a, k⟩ =
      ⟨⟨a, fun p ↦ (k p).1⟩, fun pq ↦ (k pq.1).2 pq.2⟩ := by
  rfl

theorem evalCompEquiv_map (C : ContainerPolynomial.{u₁, v₁}) (D : ContainerPolynomial.{u₂, v₂})
    {X : Type w} {Y : Type w'} (f : X → Y) (x : (C.comp D).Eval X) :
    evalCompEquiv C D Y ((C.comp D).map f x) =
      C.map (D.map f) (evalCompEquiv C D X x) := by
  rcases x with ⟨⟨a, g⟩, h⟩
  rfl

/-- Dependent product (`Π`) of an `ι`-indexed family of polynomial containers. -/
@[expose] def pi {ι : Type w₀} (F : ι → ContainerPolynomial.{u, v}) :
    ContainerPolynomial.{max w₀ u, max w₀ v} where
  Shape := ∀ i : ι, (F i).Shape
  Pos s := Σ i : ι, (F i).Pos (s i)

/-- Canonical equivalence `(pi F).Eval X ≃ ∀ i, (F i).Eval X`. -/
def evalPiEquiv {ι : Type w₀} (F : ι → ContainerPolynomial.{u, v}) (X : Type w) :
    (pi F).Eval X ≃ ∀ i : ι, (F i).Eval X where
  toFun x i := ⟨x.1 i, fun p ↦ x.2 ⟨i, p⟩⟩
  invFun k := ⟨fun i ↦ (k i).1, fun ip ↦ (k ip.1).2 ip.2⟩
  left_inv x := by
    rcases x with ⟨s, h⟩
    exact eval_mk_eq (C := pi F) (fun ⟨i, p⟩ ↦ rfl)
  right_inv k := by
    funext i
    exact Sigma.eta (k i)

@[simp, grind =]
theorem evalPiEquiv_apply {ι : Type w₀} (F : ι → ContainerPolynomial.{u, v}) (X : Type w)
    (s : ∀ i : ι, (F i).Shape) (h : (Σ i : ι, (F i).Pos (s i)) → X) (i : ι) :
    evalPiEquiv F X ⟨s, h⟩ i = ⟨s i, fun p ↦ h ⟨i, p⟩⟩ := by
  rfl

@[simp, grind =]
theorem evalPiEquiv_symm_apply {ι : Type w₀} (F : ι → ContainerPolynomial.{u, v}) (X : Type w)
    (k : ∀ i : ι, (F i).Eval X) :
    (evalPiEquiv F X).symm k = ⟨fun i ↦ (k i).1, fun ip ↦ (k ip.1).2 ip.2⟩ := by
  rfl

theorem evalPiEquiv_map {ι : Type w₀} (F : ι → ContainerPolynomial.{u, v})
    {X : Type w} {Y : Type w'} (f : X → Y) (x : (pi F).Eval X) (i : ι) :
    evalPiEquiv F Y ((pi F).map f x) i = (F i).map f (evalPiEquiv F X x i) := by
  rcases x with ⟨s, h⟩
  rfl

end ContainerPolynomial

/-! ### Section 3: Container algebras, homomorphisms, isomorphisms, and initial `W`-type algebras -/

/-- An algebra for a polynomial container `C`: a carrier type `Carrier` equipped with a structure
map `alg : C.Eval Carrier → Carrier`. -/
structure ContainerAlgebra (C : ContainerPolynomial.{u, v}) : Type (max u v (w + 1)) where
  /-- The underlying carrier type of the algebra. -/
  Carrier : Type w
  /-- The algebra structure map `⟦C⟧ Carrier → Carrier`. -/
  alg : C.Eval Carrier → Carrier

/-- A homomorphism of `C`-algebras from `A` to `B`: a map between carriers commuting with the
container algebra structure maps. -/
@[ext]
structure ContainerAlgHom {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C) :
    Type (max u v w₁ w₂) where
  /-- The underlying map on carriers. -/
  toFun : A.Carrier → B.Carrier
  /-- Compatibility with the `C`-algebra structure maps. -/
  map_alg : ∀ x : C.Eval A.Carrier, toFun (A.alg x) = B.alg (C.map toFun x)

instance instCoeFunContainerAlgHom {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C} :
    CoeFun (ContainerAlgHom A B) (fun _ ↦ A.Carrier → B.Carrier) where
  coe := ContainerAlgHom.toFun

namespace ContainerAlgHom

@[simp]
theorem coe_mk {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (f : A.Carrier → B.Carrier) (hf : ∀ x, f (A.alg x) = B.alg (C.map f x)) (a : A.Carrier) :
    (⟨f, hf⟩ : ContainerAlgHom A B) a = f a :=
  rfl

/-- The identity homomorphism on a `C`-algebra `A`. -/
def id {C : ContainerPolynomial.{u, v}} (A : ContainerAlgebra.{u, v, w} C) :
    ContainerAlgHom A A where
  toFun := _root_.id
  map_alg x := by simp only [_root_.id, ContainerPolynomial.map_id]

/-- Composition of `C`-algebra homomorphisms. -/
def comp {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w} C}
    {B : ContainerAlgebra.{u, v, w₁} C}
    {D : ContainerAlgebra.{u, v, w₂} C}
    (g : ContainerAlgHom B D) (f : ContainerAlgHom A B) : ContainerAlgHom A D where
  toFun a := g (f a)
  map_alg x := by
    change g (f (A.alg x)) = D.alg (C.map (g.toFun ∘ f.toFun) x)
    rw [f.map_alg, g.map_alg, C.map_comp]

@[simp, grind =]
theorem id_apply {C : ContainerPolynomial.{u, v}} (A : ContainerAlgebra.{u, v, w} C)
    (a : A.Carrier) : ContainerAlgHom.id A a = a := by
  rfl

@[simp, grind =]
theorem comp_apply {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w} C}
    {B : ContainerAlgebra.{u, v, w₁} C}
    {D : ContainerAlgebra.{u, v, w₂} C}
    (g : ContainerAlgHom B D) (f : ContainerAlgHom A B) (a : A.Carrier) :
    g.comp f a = g (f a) := by
  rfl

@[simp]
theorem id_comp {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (f : ContainerAlgHom A B) : (ContainerAlgHom.id B).comp f = f := by
  ext a; rfl

@[simp]
theorem comp_id {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (f : ContainerAlgHom A B) : f.comp (ContainerAlgHom.id A) = f := by
  ext a; rfl

theorem comp_assoc {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w} C} {B : ContainerAlgebra.{u, v, w'} C}
    {D : ContainerAlgebra.{u, v, w₁} C} {E : ContainerAlgebra.{u, v, w₂} C}
    (h : ContainerAlgHom D E) (g : ContainerAlgHom B D) (f : ContainerAlgHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext a; rfl

end ContainerAlgHom

/-- An isomorphism of `C`-algebras between `A` and `B`: a pair of mutually inverse `C`-algebra
homomorphisms. -/
@[ext]
structure ContainerAlgIso {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C) :
    Type (max u v w₁ w₂) where
  /-- The forward `C`-algebra homomorphism. -/
  toHom : ContainerAlgHom A B
  /-- The inverse `C`-algebra homomorphism. -/
  invHom : ContainerAlgHom B A
  /-- Left inverse identity `invHom ∘ toHom = id`. -/
  left_inv : invHom.comp toHom = ContainerAlgHom.id A
  /-- Right inverse identity `toHom ∘ invHom = id`. -/
  right_inv : toHom.comp invHom = ContainerAlgHom.id B

namespace ContainerAlgIso

/-- The underlying equivalence of carriers induced by a `C`-algebra isomorphism. -/
def toEquiv {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (e : ContainerAlgIso A B) : A.Carrier ≃ B.Carrier where
  toFun := e.toHom
  invFun := e.invHom
  left_inv a := congrFun (congrArg ContainerAlgHom.toFun e.left_inv) a
  right_inv b := congrFun (congrArg ContainerAlgHom.toFun e.right_inv) b

@[simp, grind =]
theorem toEquiv_apply {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (e : ContainerAlgIso A B) (a : A.Carrier) : e.toEquiv a = e.toHom a := by
  rfl

@[simp, grind =]
theorem toEquiv_symm_apply {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (e : ContainerAlgIso A B) (b : B.Carrier) : e.toEquiv.symm b = e.invHom b := by
  rfl

/-- Reflexive isomorphism on any `C`-algebra. -/
def refl {C : ContainerPolynomial.{u, v}} (A : ContainerAlgebra.{u, v, w} C) :
    ContainerAlgIso A A where
  toHom := ContainerAlgHom.id A
  invHom := ContainerAlgHom.id A
  left_inv := ContainerAlgHom.id_comp _
  right_inv := ContainerAlgHom.id_comp _

/-- Inverse of a `C`-algebra isomorphism. -/
def symm {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (e : ContainerAlgIso A B) : ContainerAlgIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Composition (transitivity) of `C`-algebra isomorphisms. -/
def trans {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w} C}
    {B : ContainerAlgebra.{u, v, w₁} C}
    {D : ContainerAlgebra.{u, v, w₂} C}
    (e₁ : ContainerAlgIso A B) (e₂ : ContainerAlgIso B D) : ContainerAlgIso A D where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_inv := by
    rw [ContainerAlgHom.comp_assoc, ← ContainerAlgHom.comp_assoc e₂.invHom, e₂.left_inv,
      ContainerAlgHom.id_comp, e₁.left_inv]
  right_inv := by
    rw [ContainerAlgHom.comp_assoc, ← ContainerAlgHom.comp_assoc e₁.toHom, e₁.right_inv,
      ContainerAlgHom.id_comp, e₂.right_inv]

/-- Constructing a `C`-algebra isomorphism from a carrier equivalence that commutes with the
algebra structure maps. -/
def ofEquiv {C : ContainerPolynomial.{u, v}}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (e : A.Carrier ≃ B.Carrier)
    (he : ∀ x : C.Eval A.Carrier, e (A.alg x) = B.alg (C.map e x)) :
    ContainerAlgIso A B where
  toHom := ⟨e, he⟩
  invHom :=
    { toFun := e.symm
      map_alg := fun y ↦ by
        apply e.injective
        rw [e.apply_symm_apply, he, C.map_comp]
        have hcomp : (e ∘ e.symm : B.Carrier → B.Carrier) = id := funext e.apply_symm_apply
        rw [hcomp, C.map_id] }
  left_inv := by ext a; exact e.symm_apply_apply a
  right_inv := by ext b; exact e.apply_symm_apply b

end ContainerAlgIso

namespace ContainerAlgebra

/-- The binary product of two `C`-algebras `A` and `B`, carried by `A.Carrier × B.Carrier`. -/
abbrev prod {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C) :
    ContainerAlgebra.{u, v, max w₁ w₂} C where
  Carrier := A.Carrier × B.Carrier
  alg x := (A.alg (C.map Prod.fst x), B.alg (C.map Prod.snd x))

/-- First projection homomorphism from the product `C`-algebra `A.prod B` to `A`. -/
def fstHom {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C) :
    ContainerAlgHom (A.prod B) A where
  toFun := Prod.fst
  map_alg _ := rfl

/-- Second projection homomorphism from the product `C`-algebra `A.prod B` to `B`. -/
def sndHom {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C) :
    ContainerAlgHom (A.prod B) B where
  toFun := Prod.snd
  map_alg _ := rfl

/-- Universal pairing of `C`-algebra homomorphisms into `A.prod B`. -/
def prodLift {C : ContainerPolynomial.{u, v}}
    {Z : ContainerAlgebra.{u, v, w} C}
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (f : ContainerAlgHom Z A) (g : ContainerAlgHom Z B) :
    ContainerAlgHom Z (A.prod B) where
  toFun z := (f z, g z)
  map_alg x := by
    apply Prod.ext
    · change f (Z.alg x) = A.alg (C.map Prod.fst (C.map (fun z ↦ (f z, g z)) x))
      rw [C.map_comp]
      exact f.map_alg x
    · change g (Z.alg x) = B.alg (C.map Prod.snd (C.map (fun z ↦ (f z, g z)) x))
      rw [C.map_comp]
      exact g.map_alg x

/-- The shifted `C`-algebra on `C.Eval A.Carrier` with structure map `C.map A.alg`. -/
abbrev evalAlgebra {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w} C) : ContainerAlgebra.{u, v, max u v w} C where
  Carrier := C.Eval A.Carrier
  alg := C.map A.alg

/-- The algebra structure map `A.alg` viewed as a `C`-algebra homomorphism `A.evalAlgebra → A`. -/
def algHom {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w} C) : ContainerAlgHom A.evalAlgebra A where
  toFun := A.alg
  map_alg _ := rfl

@[simp, grind =]
theorem algHom_apply {C : ContainerPolynomial.{u, v}}
    (A : ContainerAlgebra.{u, v, w} C) (x : C.Eval A.Carrier) :
    A.algHom x = A.alg x := by
  rfl

end ContainerAlgebra

/-- The canonical initial `C`-algebra carried by Martin-Löf's well-founded tree type `WType C.Pos`,
with constructor algebra map `⟨a, f⟩ ↦ WType.mk a f`. -/
@[expose] def wTypeInitialAlgebra (C : ContainerPolynomial.{u, v}) :
    ContainerAlgebra.{u, v, max u v} C where
  Carrier := WType C.Pos
  alg x := WType.mk x.1 x.2

@[simp, grind =]
theorem wTypeInitialAlgebra_carrier (C : ContainerPolynomial.{u, v}) :
    (wTypeInitialAlgebra C).Carrier = WType C.Pos :=
  rfl

@[simp, grind =]
theorem wTypeInitialAlgebra_alg (C : ContainerPolynomial.{u, v})
    (a : C.Shape) (f : C.Pos a → WType C.Pos) :
    (wTypeInitialAlgebra C).alg ⟨a, f⟩ = WType.mk a f :=
  rfl

/-- The canonical catamorphism (fold) from the initial `W`-type algebra `wTypeInitialAlgebra C`
to any `C`-algebra `X`, defined structurally by `WType.elim`. -/
def wTypeCatamorphism (C : ContainerPolynomial.{u, v})
    (X : ContainerAlgebra.{u, v, w} C) :
    ContainerAlgHom (wTypeInitialAlgebra C) X where
  toFun := WType.elim X.Carrier X.alg
  map_alg _ := rfl

@[simp, grind =]
theorem wTypeCatamorphism_mk (C : ContainerPolynomial.{u, v})
    (X : ContainerAlgebra.{u, v, w} C) (a : C.Shape) (f : C.Pos a → WType C.Pos) :
    wTypeCatamorphism C X (WType.mk a f) =
      X.alg ⟨a, fun p ↦ wTypeCatamorphism C X (f p)⟩ := by
  rfl

/-- Uniqueness of catamorphisms out of `wTypeInitialAlgebra C`: every `C`-algebra homomorphism
from `wTypeInitialAlgebra C` to `X` coincides with `wTypeCatamorphism C X`. -/
theorem wType_initialAlgebra_uniqueCatamorphism (C : ContainerPolynomial.{u, v})
    (X : ContainerAlgebra.{u, v, w} C)
    (h : ContainerAlgHom (wTypeInitialAlgebra C) X) :
    h = wTypeCatamorphism C X := by
  ext w
  induction w with
  | mk a f ih =>
    have hmk : h (WType.mk a f) = X.alg (C.map h ⟨a, f⟩) := h.map_alg ⟨a, f⟩
    rw [hmk, wTypeCatamorphism_mk]
    congr 1
    exact ContainerPolynomial.eval_mk_eq ih

/-- **Catamorphism Fusion Law**: post-composing the catamorphism into `A` with any `C`-algebra
homomorphism `h : A → B` yields the catamorphism into `B`. -/
theorem wTypeCatamorphism_fusion (C : ContainerPolynomial.{u, v})
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (h : ContainerAlgHom A B) :
    h.comp (wTypeCatamorphism C A) = wTypeCatamorphism C B :=
  wType_initialAlgebra_uniqueCatamorphism C B (h.comp (wTypeCatamorphism C A))

/-- Pointwise form of the catamorphism fusion law. -/
theorem wTypeCatamorphism_fusion_apply (C : ContainerPolynomial.{u, v})
    {A : ContainerAlgebra.{u, v, w₁} C} {B : ContainerAlgebra.{u, v, w₂} C}
    (h : ContainerAlgHom A B) (w : WType C.Pos) :
    h (wTypeCatamorphism C A w) = wTypeCatamorphism C B w :=
  congrFun (congrArg ContainerAlgHom.toFun (wTypeCatamorphism_fusion C h)) w

/-- **Banana-Split Law**: the catamorphism into the product algebra `A.prod B` coincides with the
paired catamorphisms `(wTypeCatamorphism C A, wTypeCatamorphism C B)`. -/
theorem wTypeCatamorphism_bananaSplit (C : ContainerPolynomial.{u, v})
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C) :
    wTypeCatamorphism C (A.prod B) =
      ContainerAlgebra.prodLift (wTypeCatamorphism C A) (wTypeCatamorphism C B) :=
  (wType_initialAlgebra_uniqueCatamorphism C (A.prod B) _).symm

/-- Pointwise form of the banana-split law. -/
theorem wTypeCatamorphism_bananaSplit_apply (C : ContainerPolynomial.{u, v})
    (A : ContainerAlgebra.{u, v, w₁} C) (B : ContainerAlgebra.{u, v, w₂} C)
    (w : WType C.Pos) :
    wTypeCatamorphism C (A.prod B) w =
      (wTypeCatamorphism C A w, wTypeCatamorphism C B w) :=
  congrFun (congrArg ContainerAlgHom.toFun (wTypeCatamorphism_bananaSplit C A B)) w

/-! ### Section 4: Initial container algebras and Lambek's Lemma -/

/-- Predicate asserting that a `C`-algebra `I` at carrier universe `w` is initial among all
`C`-algebras at carrier universe `w`. -/
def IsInitialContainerAlgebra {C : ContainerPolynomial.{u, v}}
    (I : ContainerAlgebra.{u, v, w} C) : Prop :=
  ∀ X : ContainerAlgebra.{u, v, w} C,
    ∃ h : ContainerAlgHom I X, ∀ h' : ContainerAlgHom I X, h' = h

/-- Unfolding characterization of `IsInitialContainerAlgebra`. -/
theorem isInitialContainerAlgebra_iff {C : ContainerPolynomial.{u, v}}
    (I : ContainerAlgebra.{u, v, w} C) :
    IsInitialContainerAlgebra I ↔
      ∀ X : ContainerAlgebra.{u, v, w} C,
        ∃ h : ContainerAlgHom I X, ∀ h' : ContainerAlgHom I X, h' = h :=
  Iff.rfl

/-- `wTypeInitialAlgebra C` is an initial `C`-algebra at universe `max u v`. -/
theorem wTypeInitialAlgebra_isInitial (C : ContainerPolynomial.{u, v}) :
    IsInitialContainerAlgebra (wTypeInitialAlgebra C) :=
  fun X ↦ ⟨wTypeCatamorphism C X, wType_initialAlgebra_uniqueCatamorphism C X⟩

/-- Any two initial `C`-algebras at the same carrier universe `w` are isomorphic. -/
noncomputable def initialContainerAlgebraIso {C : ContainerPolynomial.{u, v}}
    {I J : ContainerAlgebra.{u, v, w} C}
    (hI : IsInitialContainerAlgebra I) (hJ : IsInitialContainerAlgebra J) :
    ContainerAlgIso I J := by
  let f : ContainerAlgHom I J := Classical.choose (hI J)
  let g : ContainerAlgHom J I := Classical.choose (hJ I)
  have hIuniq : ∀ h₁ h₂ : ContainerAlgHom I I, h₁ = h₂ := by
    intro h₁ h₂; obtain ⟨u, hu⟩ := hI I; rw [hu h₁, hu h₂]
  have hJuniq : ∀ h₁ h₂ : ContainerAlgHom J J, h₁ = h₂ := by
    intro h₁ h₂; obtain ⟨u, hu⟩ := hJ J; rw [hu h₁, hu h₂]
  exact
    { toHom := f
      invHom := g
      left_inv := hIuniq (g.comp f) (ContainerAlgHom.id I)
      right_inv := hJuniq (f.comp g) (ContainerAlgHom.id J) }

/-- **Lambek's Lemma** for any initial `C`-algebra `I` at universe `max u v w` (in particular, at
universe `max u v` when `w = 0`): the structure map `I.alg : C.Eval I.Carrier → I.Carrier` is an
isomorphism of `C`-algebras `I.evalAlgebra ≃ I`. -/
noncomputable def lambekLemmaInitialAlgebraIso {C : ContainerPolynomial.{u, v}}
    {I : ContainerAlgebra.{u, v, max u v w} C}
    (hI : IsInitialContainerAlgebra I) :
    ContainerAlgIso I.evalAlgebra I := by
  let inv : ContainerAlgHom I I.evalAlgebra := Classical.choose (hI I.evalAlgebra)
  have hright : I.algHom.comp inv = ContainerAlgHom.id I := by
    obtain ⟨u, hu⟩ := hI I
    rw [hu (I.algHom.comp inv), hu (ContainerAlgHom.id I)]
  have hleft : inv.comp I.algHom = ContainerAlgHom.id I.evalAlgebra := by
    apply ContainerAlgHom.ext
    funext x
    have hx : inv (I.alg x) = I.evalAlgebra.alg (C.map inv x) := inv.map_alg x
    change inv (I.alg x) = x
    rw [hx]
    change C.map I.alg (C.map inv x) = x
    rw [C.map_comp]
    have hcomp : (I.alg ∘ inv.toFun) = id := by
      funext a
      exact congrFun (congrArg ContainerAlgHom.toFun hright) a
    rw [hcomp, C.map_id]
  exact
    { toHom := I.algHom
      invHom := inv
      left_inv := hleft
      right_inv := hright }

@[simp, grind =]
theorem lambekLemmaInitialAlgebraIso_toHom {C : ContainerPolynomial.{u, v}}
    {I : ContainerAlgebra.{u, v, max u v w} C}
    (hI : IsInitialContainerAlgebra I) :
    (lambekLemmaInitialAlgebraIso hI).toHom = I.algHom := by
  rfl

/-- Bijectivity form of Lambek's Lemma for any initial `C`-algebra `I` at universe `max u v w`. -/
theorem lambekLemma_initialAlgebra_bijective {C : ContainerPolynomial.{u, v}}
    {I : ContainerAlgebra.{u, v, max u v w} C}
    (hI : IsInitialContainerAlgebra I) :
    Function.Bijective I.alg :=
  (lambekLemmaInitialAlgebraIso hI).toEquiv.bijective

/-- Computable Lambek isomorphism for the canonical `W`-type initial algebra. -/
def wTypeAlgIso (C : ContainerPolynomial.{u, v}) :
    ContainerAlgIso (wTypeInitialAlgebra C).evalAlgebra (wTypeInitialAlgebra C) :=
  ContainerAlgIso.ofEquiv (WType.equivSigma (β := C.Pos)).symm (fun _ ↦ rfl)

/-- Computable Lambek equivalence `C.Eval (WType C.Pos) ≃ WType C.Pos`. -/
def wTypeAlgEquiv (C : ContainerPolynomial.{u, v}) :
    C.Eval (WType C.Pos) ≃ WType C.Pos :=
  (WType.equivSigma (β := C.Pos)).symm

@[simp, grind =]
theorem wTypeAlgEquiv_apply (C : ContainerPolynomial.{u, v})
    (a : C.Shape) (f : C.Pos a → WType C.Pos) :
    wTypeAlgEquiv C ⟨a, f⟩ = WType.mk a f := by
  rfl

@[simp, grind =]
theorem wTypeAlgEquiv_symm_mk (C : ContainerPolynomial.{u, v})
    (a : C.Shape) (f : C.Pos a → WType C.Pos) :
    (wTypeAlgEquiv C).symm (WType.mk a f) = ⟨a, f⟩ := by
  rfl

/-! ### Section 5: Subterm well-foundedness, acyclicity, and descending chains -/

/-- Direct subterm relation on `WType C.Pos`, coinciding with `WType.IsChild`. -/
@[expose] def DirectSubterm (C : ContainerPolynomial.{u, v}) (x y : WType C.Pos) : Prop :=
  WType.IsChild x y

/-- Proper subterm relation on `WType C.Pos`: the transitive closure of `DirectSubterm C`. -/
@[expose] def ProperSubterm (C : ContainerPolynomial.{u, v}) :
    WType C.Pos → WType C.Pos → Prop :=
  Relation.TransGen (DirectSubterm C)

theorem directSubterm_iff_isChild (C : ContainerPolynomial.{u, v}) (x y : WType C.Pos) :
    DirectSubterm C x y ↔ WType.IsChild x y :=
  Iff.rfl

@[simp, grind =]
theorem directSubterm_mk_iff (C : ContainerPolynomial.{u, v})
    (x : WType C.Pos) (a : C.Shape) (f : C.Pos a → WType C.Pos) :
    DirectSubterm C x (WType.mk a f) ↔ ∃ p : C.Pos a, f p = x :=
  WType.isChild_mk_iff x a f

theorem properSubterm_def (C : ContainerPolynomial.{u, v}) :
    ProperSubterm C = Relation.TransGen (DirectSubterm C) :=
  rfl

theorem properSubterm_of_directSubterm {C : ContainerPolynomial.{u, v}}
    {x y : WType C.Pos} (h : DirectSubterm C x y) : ProperSubterm C x y :=
  Relation.TransGen.single h

theorem properSubterm_trans {C : ContainerPolynomial.{u, v}}
    {x y z : WType C.Pos} (h₁ : ProperSubterm C x y) (h₂ : ProperSubterm C y z) :
    ProperSubterm C x z :=
  Relation.TransGen.trans h₁ h₂

/-- Unconditional well-foundedness of the direct subterm relation on `WType C.Pos`. -/
theorem wellFounded_directSubterm (C : ContainerPolynomial.{u, v}) :
    WellFounded (DirectSubterm C) :=
  WType.wellFounded_isChild

/-- Unconditional well-foundedness of the proper subterm relation on `WType C.Pos`. -/
theorem wellFounded_properSubterm (C : ContainerPolynomial.{u, v}) :
    WellFounded (ProperSubterm C) :=
  WType.wellFounded_transGen_isChild

/-- No `W`-tree is a proper subterm of itself. -/
theorem properSubterm_irrefl (C : ContainerPolynomial.{u, v}) (w : WType C.Pos) :
    ¬ ProperSubterm C w w :=
  have := (wellFounded_properSubterm C).irrefl
  Std.Irrefl.irrefl w

/-- Asymmetry of the proper subterm relation on `WType C.Pos`. -/
theorem properSubterm_asymm (C : ContainerPolynomial.{u, v})
    {x y : WType C.Pos} (h : ProperSubterm C x y) : ¬ ProperSubterm C y x :=
  fun hyx ↦ properSubterm_irrefl C x (properSubterm_trans h hyx)

/-- Combined well-foundedness of direct and proper subterms on `WType C.Pos` together with
absence of self-cycles `w ≺⁺ w`. -/
theorem wType_subterm_wellFounded_noCycle (C : ContainerPolynomial.{u, v}) :
    WellFounded (DirectSubterm C) ∧
      WellFounded (ProperSubterm C) ∧
      ∀ w : WType C.Pos, ¬ ProperSubterm C w w :=
  ⟨wellFounded_directSubterm C, wellFounded_properSubterm C, properSubterm_irrefl C⟩

/-- Auxiliary path induction showing that a positive-length chain of direct subterms yields a
`ProperSubterm` relation between endpoints. -/
private theorem properSubterm_of_chain {C : ContainerPolynomial.{u, v}} :
    ∀ (n : ℕ) (_hn : 0 < n) (c : Fin (n + 1) → WType C.Pos),
      (∀ i : Fin n, DirectSubterm C (c i.succ) (c i.castSucc)) →
      ProperSubterm C (c (Fin.last n)) (c 0)
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, c, hstep => properSubterm_of_directSubterm (hstep ⟨0, Nat.zero_lt_one⟩)
  | n + 2, _, c, hstep => by
    have hprev : ProperSubterm C (c (Fin.last (n + 1)).castSucc) (c 0) :=
      properSubterm_of_chain (n + 1) (Nat.succ_pos n) (fun i ↦ c i.castSucc)
        (fun i ↦ hstep i.castSucc)
    have hlast : DirectSubterm C (c (Fin.last (n + 2))) (c (Fin.last (n + 1)).castSucc) :=
      hstep (Fin.last (n + 1))
    exact properSubterm_trans (properSubterm_of_directSubterm hlast) hprev

/-- No finite positive-length direct-subterm cycle exists in `WType C.Pos`. -/
theorem wType_no_finite_subterm_cycle (C : ContainerPolynomial.{u, v})
    (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → WType C.Pos)
    (hstep : ∀ i : Fin n, DirectSubterm C (c i.succ) (c i.castSucc)) :
    c (Fin.last n) ≠ c 0 := by
  intro heq
  have hsub : ProperSubterm C (c (Fin.last n)) (c 0) := properSubterm_of_chain n hn c hstep
  rw [heq] at hsub
  exact properSubterm_irrefl C (c 0) hsub

/-- An infinite `R`-descending chain starting at `x`: a sequence `f : ℕ → α` with `f 0 = x`
and `R (f (n + 1)) (f n)` for all `n : ℕ`. -/
def IsDescendingChain {α : Type u} (R : α → α → Prop) (x : α) (f : ℕ → α) : Prop :=
  f 0 = x ∧ ∀ n : ℕ, R (f (n + 1)) (f n)

/-- Unfolding characterization of `IsDescendingChain`. -/
theorem isDescendingChain_iff {α : Type u} (R : α → α → Prop) (x : α) (f : ℕ → α) :
    IsDescendingChain R x f ↔ f 0 = x ∧ ∀ n : ℕ, R (f (n + 1)) (f n) := by
  rfl

/-- Auxiliary lemma: if `x` is not `R`-accessible, there exists an `R`-predecessor `y` that is also
not `R`-accessible. -/
private theorem exists_not_acc_of_not_acc {α : Type u} {R : α → α → Prop} {x : α}
    (hx : ¬ Acc R x) : ∃ y : α, R y x ∧ ¬ Acc R y := by
  by_contra h
  apply hx
  refine Acc.intro x fun y hyx ↦ ?_
  by_contra hny
  exact h ⟨y, hyx, hny⟩

/-- **Accessibility vs. Infinite Descending Chains**: an element `x` is inductively accessible
under `R` if and only if there is no infinite `R`-descending chain starting at `x`. -/
theorem acc_iff_no_descendingChain {α : Type u} (R : α → α → Prop) (x : α) :
    Acc R x ↔ ¬ ∃ f : ℕ → α, IsDescendingChain R x f := by
  constructor
  · intro hacc ⟨f, hf⟩
    induction hacc generalizing f with
    | intro y _ ih =>
      rcases hf with ⟨h0, hstep⟩
      have h1 : R (f 1) y := by simpa [h0] using hstep 0
      exact ih (f 1) h1 (fun n ↦ f (n + 1)) ⟨rfl, fun n ↦ hstep (n + 1)⟩
  · intro hno
    by_contra hnot
    let step : { y : α // ¬ Acc R y } → { y : α // ¬ Acc R y } := fun ⟨y, hy⟩ ↦
      let h := exists_not_acc_of_not_acc hy
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
    let chain : ℕ → { y : α // ¬ Acc R y } := Nat.rec ⟨x, hnot⟩ (fun _ cur ↦ step cur)
    refine hno ⟨fun n ↦ (chain n).1, rfl, fun n ↦ ?_⟩
    exact (Classical.choose_spec (exists_not_acc_of_not_acc (chain n).2)).1

/-- A relation `R` is well-founded if and only if no infinite `R`-descending chain starts at any
point. -/
theorem wellFounded_iff_no_descendingChain {α : Type u} (R : α → α → Prop) :
    WellFounded R ↔ ∀ x : α, ¬ ∃ f : ℕ → α, IsDescendingChain R x f := by
  constructor
  · intro hwf x
    exact (acc_iff_no_descendingChain R x).mp (hwf.apply x)
  · intro hno
    exact ⟨fun x ↦ (acc_iff_no_descendingChain R x).mpr (hno x)⟩

/-- No infinite `DirectSubterm`-descending chain exists in `WType C.Pos`. -/
theorem wType_no_descendingChain_directSubterm (C : ContainerPolynomial.{u, v})
    (w : WType C.Pos) :
    ¬ ∃ f : ℕ → WType C.Pos, IsDescendingChain (DirectSubterm C) w f :=
  (acc_iff_no_descendingChain (DirectSubterm C) w).mp ((wellFounded_directSubterm C).apply w)

/-- No infinite `ProperSubterm`-descending chain exists in `WType C.Pos`. -/
theorem wType_no_descendingChain_properSubterm (C : ContainerPolynomial.{u, v})
    (w : WType C.Pos) :
    ¬ ∃ f : ℕ → WType C.Pos, IsDescendingChain (ProperSubterm C) w f :=
  (acc_iff_no_descendingChain (ProperSubterm C) w).mp ((wellFounded_properSubterm C).apply w)

/-- No infinite `Pos`-branching descending chain exists in `WType C.Pos`. -/
theorem wType_no_posBranching_descendingChain (C : ContainerPolynomial.{u, v})
    (f : ℕ → WType C.Pos) :
    ¬ ∀ n : ℕ, ∃ p : C.Pos (f n).head, (f n).child p = f (n + 1) := by
  intro hchain
  exact wType_no_descendingChain_directSubterm C (f 0)
    ⟨f, rfl, fun n ↦ (WType.isChild_def (f (n + 1)) (f n)).mpr (hchain n)⟩

/-! ### Section 6: Concrete non-degenerate witnesses -/

/-- The natural-number polynomial container representing `X ↦ 1 + X`: shape `false` has no
positions (zero) and shape `true` has one position (successor). -/
@[expose] def natContainer : ContainerPolynomial.{0, 0} where
  Shape := Bool
  Pos := Bool.rec PEmpty PUnit

/-- The standard Peano `natContainer`-algebra carried by `ℕ`. -/
abbrev natAlg : ContainerAlgebra.{0, 0, 0} natContainer where
  Carrier := ℕ
  alg
    | ⟨false, _⟩ => 0
    | ⟨true, f⟩ => f PUnit.unit + 1

/-- Recursive embedding of `ℕ` into `WType natContainer.Pos`. -/
def natToWType : ℕ → WType natContainer.Pos
  | 0 => WType.mk false PEmpty.elim
  | n + 1 => WType.mk true (fun _ ↦ natToWType n)

/-- Left inverse proving `wTypeCatamorphism natContainer natAlg ∘ natToWType = id`. -/
theorem wTypeCatamorphism_natToWType (n : ℕ) :
    wTypeCatamorphism natContainer natAlg (natToWType n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wTypeCatamorphism natContainer natAlg (natToWType n) + 1 = n + 1
    rw [ih]

/-- Right inverse proving `natToWType ∘ wTypeCatamorphism natContainer natAlg = id`. -/
theorem natToWType_wTypeCatamorphism (w : WType natContainer.Pos) :
    natToWType (wTypeCatamorphism natContainer natAlg w) = w := by
  induction w with
  | mk b f ih =>
    cases b with
    | false =>
      change WType.mk false PEmpty.elim = WType.mk false f
      congr 1; funext e; exact e.elim
    | true =>
      change WType.mk true
          (fun _ ↦ natToWType (wTypeCatamorphism natContainer natAlg (f PUnit.unit))) =
        WType.mk true f
      congr 1; funext u; cases u; exact ih PUnit.unit

/-- Concrete `natContainer`-algebra isomorphism between `wTypeInitialAlgebra natContainer` and the
Peano natural-number algebra `natAlg`. -/
def natAlgIsoWType : ContainerAlgIso (wTypeInitialAlgebra natContainer) natAlg where
  toHom := wTypeCatamorphism natContainer natAlg
  invHom :=
    { toFun := natToWType
      map_alg := fun x ↦ by
        rcases x with ⟨b, f⟩
        cases b with
        | false =>
          change WType.mk false PEmpty.elim = WType.mk false (natToWType ∘ f)
          congr 1; funext e; exact e.elim
        | true =>
          change WType.mk true (fun _ ↦ natToWType (f PUnit.unit)) =
            WType.mk true (natToWType ∘ f)
          rfl }
  left_inv := by ext w; exact natToWType_wTypeCatamorphism w
  right_inv := by ext n; exact wTypeCatamorphism_natToWType n

/-- Non-vacuity witness for `IsInitialContainerAlgebra` on a non-`WType` carrier: the Peano
algebra `natAlg` on `ℕ` is initial. -/
theorem natAlg_isInitial : IsInitialContainerAlgebra natAlg := by
  intro X
  refine ⟨(wTypeCatamorphism natContainer X).comp natAlgIsoWType.invHom, fun h' ↦ ?_⟩
  have hcomp : h'.comp natAlgIsoWType.toHom = wTypeCatamorphism natContainer X :=
    wType_initialAlgebra_uniqueCatamorphism natContainer X _
  calc
    h' = h'.comp (ContainerAlgHom.id natAlg) := (ContainerAlgHom.comp_id h').symm
    _ = h'.comp (natAlgIsoWType.toHom.comp natAlgIsoWType.invHom) := by
      rw [natAlgIsoWType.right_inv]
    _ = (h'.comp natAlgIsoWType.toHom).comp natAlgIsoWType.invHom :=
      (ContainerAlgHom.comp_assoc _ _ _).symm
    _ = (wTypeCatamorphism natContainer X).comp natAlgIsoWType.invHom := by
      rw [hcomp]

/-- The binary-tree polynomial container representing `X ↦ 1 + X × X`: shape `false` is a leaf
(no positions) and shape `true` is an internal node with two positions indexed by `Bool`. -/
@[expose] def binTreeContainer : ContainerPolynomial.{0, 0} where
  Shape := Bool
  Pos := Bool.rec PEmpty Bool

/-- A leaf in `WType binTreeContainer.Pos`. -/
def binLeaf : WType binTreeContainer.Pos :=
  WType.mk false PEmpty.elim

/-- An internal binary tree node with left subtree `l` and right subtree `r`. -/
def binNode (l r : WType binTreeContainer.Pos) : WType binTreeContainer.Pos :=
  WType.mk true (Bool.rec l r)

/-- Concrete `binTreeContainer`-algebra counting total nodes of a binary tree. -/
abbrev binTreeSizeAlg : ContainerAlgebra.{0, 0, 0} binTreeContainer where
  Carrier := ℕ
  alg
    | ⟨false, _⟩ => 1
    | ⟨true, f⟩ => 1 + f false + f true

/-- Concrete `binTreeContainer`-algebra computing the height of a binary tree. -/
abbrev binTreeHeightAlg : ContainerAlgebra.{0, 0, 0} binTreeContainer where
  Carrier := ℕ
  alg
    | ⟨false, _⟩ => 0
    | ⟨true, f⟩ => 1 + max (f false) (f true)

/-- Non-degenerate evaluation witness for `wTypeCatamorphism` on `binTreeSizeAlg`. -/
theorem binTreeSize_node_leaves :
    wTypeCatamorphism binTreeContainer binTreeSizeAlg (binNode binLeaf binLeaf) = 3 := by
  rfl

/-- Non-degenerate evaluation witness for `wTypeCatamorphism_bananaSplit` on binary trees. -/
theorem binTree_bananaSplit_witness :
    wTypeCatamorphism binTreeContainer (binTreeSizeAlg.prod binTreeHeightAlg)
      (binNode (binNode binLeaf binLeaf) binLeaf) = (5, 2) := by
  rfl

/-- Non-degenerate witness for `DirectSubterm` on `WType binTreeContainer.Pos`. -/
theorem binLeaf_directSubterm_binNode (r : WType binTreeContainer.Pos) :
    DirectSubterm binTreeContainer binLeaf (binNode binLeaf r) :=
  ⟨false, rfl⟩

/-- Non-degenerate witness for `ProperSubterm` of depth `2` on `WType binTreeContainer.Pos`. -/
theorem binLeaf_properSubterm_twoStep :
    ProperSubterm binTreeContainer binLeaf (binNode (binNode binLeaf binLeaf) binLeaf) :=
  properSubterm_trans
    (properSubterm_of_directSubterm (binLeaf_directSubterm_binNode binLeaf))
    (properSubterm_of_directSubterm ⟨false, rfl⟩)

/-- Concrete container morphism embedding `natContainer` into `binTreeContainer` by duplicating
the single successor position across both binary child positions. -/
def natToBinTreeMorphism : ContainerMorphism natContainer binTreeContainer where
  toShape b := b
  toPos
    | false, e => e
    | true, _ => PUnit.unit

/-- Non-vacuity witness showing that `natToBinTreeMorphism.toNatTrans` duplicates an element at
the `true` shape. -/
theorem natToBinTreeMorphism_app_true {X : Type w} (x : X) :
    (natToBinTreeMorphism.toNatTrans.app X ⟨true, fun _ ↦ x⟩ : binTreeContainer.Eval X) =
      ⟨true, fun _ ↦ x⟩ := by
  rfl

/-- Non-vacuity witness for `IsDescendingChain`: the strict converse order on `ℕ` admits the
infinite descending chain `n ↦ n` starting at `0`. -/
theorem natGt_isDescendingChain :
    IsDescendingChain (fun a b : ℕ ↦ b < a) 0 _root_.id :=
  ⟨rfl, fun n ↦ Nat.lt_succ_self n⟩

end

end Data.WContainerTreeWilf
