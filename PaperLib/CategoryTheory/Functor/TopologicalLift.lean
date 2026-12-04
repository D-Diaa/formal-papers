module

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.CompleteLattice.Defs

/-!
# Fibered Concrete Functors, Initial and Final Lifts, and Topological Duality

This module develops the theory of fibered concrete functors over an arbitrary base category `C`
presented via a fiber assignment `Fiber : C → Type w` and a lifted morphism continuity predicate
`IsContinuousLift : ∀ {L L' : C}, (L ⟶ L') → Fiber L → Fiber L' → Prop`:
1. **Fibered functors, induced fiber orders, and total categories**:
   `CategoryTheory.IsFiberedFunctor`,
   the categorical and fineness fiber preorders (`CategoryTheory.FiberCatLe`,
   `CategoryTheory.FiberFineLe`), antisymmetric (amnestic) fibers
   (`CategoryTheory.IsAntisymmetricFiber`), alignment with an order on fibers
   (`CategoryTheory.IsAlignedFiberOrder`), and the total category
   `CategoryTheory.FiberedTotalCat` with its faithful forgetful functor
   `CategoryTheory.fiberedForgetFunctor` to `C`.
2. **Initial and final structure lifts**: structured source and sink lifts, universal initial and
   final lifts, and single-morphism final lifts (`CategoryTheory.IsSourceFiberLift`,
   `CategoryTheory.IsInitialFiberLift`, `CategoryTheory.HasInitialFiberLifts`,
   `CategoryTheory.IsSinkFiberLift`, `CategoryTheory.IsFinalFiberLift`,
   `CategoryTheory.HasFinalFiberLifts`, `CategoryTheory.HasSingleFinalFiberLifts`).
3. **Extremality, uniqueness, and complete-lattice formulas**: universal morphism-lifting
   equivalences, comparison with arbitrary source and sink lifts, amnestic uniqueness, and the
   complete-lattice characterizations `CategoryTheory.IsFinalFiberLift.eq_sSup_sinkLift` and
   `CategoryTheory.IsInitialFiberLift.eq_sInf_sourceLift` under aligned fiber orders.
4. **Opposite fibered functors and Topological Duality**: `CategoryTheory.OpIsContinuousLift` over
   `Cᵒᵖ` and the Topological Duality Theorem
   (`CategoryTheory.hasFinalFiberLifts_of_hasInitialFiberLifts`,
   `CategoryTheory.hasInitialFiberLifts_of_hasFinalFiberLifts`,
   `CategoryTheory.hasFinalFiberLifts_iff_hasInitialFiberLifts`).

This fiber-predicate formulation over an arbitrary base category `C` complements
`PaperLib.CategoryTheory.ConcreteCategory.InitialLift` and
`PaperLib.CategoryTheory.ConcreteCategory.TopologicalOver`, which formalize Wyler's initial
source lifts and topological categories relative to an abstract forgetful functor `U : B ⥤ Type u`
over `Type u`. Concrete models on power-set and topological-space fibers over `Type u`, together
with non-degenerate counterexamples separating all fibered lift axioms, are provided in
`PaperLib.CategoryTheory.Functor.TopologicalLiftExamples`.

## Main declarations

- `CategoryTheory.IsFiberedFunctor`, `CategoryTheory.FiberCatLe`, `CategoryTheory.FiberFineLe`,
  `CategoryTheory.IsAntisymmetricFiber`, `CategoryTheory.IsAlignedFiberOrder`: fibered concrete
  functors, categorical and fineness fiber preorders, amnesticity, and aligned fiber orders.
- `CategoryTheory.FiberedTotalCat`, `CategoryTheory.FiberedTotalHom`,
  `CategoryTheory.fiberedForgetFunctor`: the total category of structured objects over `C` and its
  faithful forgetful functor to `C`.
- `CategoryTheory.IsSourceFiberLift`, `CategoryTheory.IsInitialFiberLift`,
  `CategoryTheory.HasInitialFiberLifts`, `CategoryTheory.IsSinkFiberLift`,
  `CategoryTheory.IsFinalFiberLift`, `CategoryTheory.HasFinalFiberLifts`,
  `CategoryTheory.HasSingleFinalFiberLifts`: source, initial, sink, final, and single-morphism final
  structure lifts.
- `CategoryTheory.IsFinalFiberLift.eq_sSup_sinkLift`,
  `CategoryTheory.IsInitialFiberLift.eq_sInf_sourceLift`: complete-lattice supremum and infimum
  formulas for final and initial lifts under aligned fiber orders.
- `CategoryTheory.OpIsContinuousLift`, `CategoryTheory.SinkDualSourceIdx`,
  `CategoryTheory.SourceDualSinkIdx`, `CategoryTheory.hasFinalFiberLifts_of_hasInitialFiberLifts`,
  `CategoryTheory.hasInitialFiberLifts_of_hasFinalFiberLifts`,
  `CategoryTheory.hasFinalFiberLifts_iff_hasInitialFiberLifts`: opposite fibered functors and the
  Topological Duality Theorem.
-/

@[expose] public section

section FiberedConcreteFunctors

open CategoryTheory Opposite

/- Explicit universe variables `u`, `v`, `w`, `w'` are used so that `SinkDualSourceIdx` and
`SourceDualSinkIdx` live in `Type (max u v w)` while `HasInitialFiberLifts` and
`HasFinalFiberLifts` quantify over index families in an arbitrary sort `Sort w'`. -/
universe w' w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {Fiber : C → Type w}
variable {IsContinuousLift : ∀ {L L' : C}, (L ⟶ L') → Fiber L → Fiber L' → Prop}

variable (IsContinuousLift) in
/-- A ternary continuity relation $R$ over a category $\mathcal{C}$ with fibers $F(L)$ defines a
*fibered concrete functor* if identity morphisms lift continuously and continuous lifts compose. -/
def IsFiberedFunctor : Prop :=
  (∀ (L : C) (s : Fiber L), IsContinuousLift (𝟙 L) s s) ∧
    ∀ {L₁ L₂ L₃ : C} {φ : L₁ ⟶ L₂} {ψ : L₂ ⟶ L₃} {s₁ : Fiber L₁} {s₂ : Fiber L₂} {s₃ : Fiber L₃},
      IsContinuousLift φ s₁ s₂ → IsContinuousLift ψ s₂ s₃ → IsContinuousLift (φ ≫ ψ) s₁ s₃

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsFiberedFunctor`. -/
theorem isFiberedFunctor_def :
    IsFiberedFunctor IsContinuousLift ↔
      (∀ (L : C) (s : Fiber L), IsContinuousLift (𝟙 L) s s) ∧
        ∀ {L₁ L₂ L₃ : C} {φ : L₁ ⟶ L₂} {ψ : L₂ ⟶ L₃} {s₁ : Fiber L₁} {s₂ : Fiber L₂}
          {s₃ : Fiber L₃}, IsContinuousLift φ s₁ s₂ → IsContinuousLift ψ s₂ s₃ →
            IsContinuousLift (φ ≫ ψ) s₁ s₃ :=
  Iff.rfl

variable (IsContinuousLift) in
/-- A fibered concrete functor is characterized by identity lifting and composition. -/
@[grind =]
lemma isFiberedFunctor_iff :
    IsFiberedFunctor IsContinuousLift ↔
      (∀ (L : C) (s : Fiber L), IsContinuousLift (𝟙 L) s s) ∧
        ∀ {L₁ L₂ L₃ : C} {φ : L₁ ⟶ L₂} {ψ : L₂ ⟶ L₃} {s₁ : Fiber L₁} {s₂ : Fiber L₂}
          {s₃ : Fiber L₃}, IsContinuousLift φ s₁ s₂ → IsContinuousLift ψ s₂ s₃ →
            IsContinuousLift (φ ≫ ψ) s₁ s₃ :=
  Iff.rfl

/-- Identity morphisms lift continuously under a fibered concrete functor. -/
lemma IsFiberedFunctor.id (hF : IsFiberedFunctor IsContinuousLift) (L : C) (s : Fiber L) :
    IsContinuousLift (𝟙 L) s s :=
  hF.1 L s

/-- Continuous lifts compose under a fibered concrete functor. -/
lemma IsFiberedFunctor.comp (hF : IsFiberedFunctor IsContinuousLift)
    {L₁ L₂ L₃ : C} {φ : L₁ ⟶ L₂} {ψ : L₂ ⟶ L₃} {s₁ : Fiber L₁} {s₂ : Fiber L₂} {s₃ : Fiber L₃}
    (hφ : IsContinuousLift φ s₁ s₂) (hψ : IsContinuousLift ψ s₂ s₃) :
    IsContinuousLift (φ ≫ ψ) s₁ s₃ :=
  hF.2 hφ hψ

variable (IsContinuousLift) in
/-- The *categorical fiber preorder* $s \sqsubseteq s'$ on a fiber $F(L)$, holding when the
identity morphism $\mathrm{id}_L$ lifts continuously from $(L, s)$ to $(L, s')$. -/
def FiberCatLe {L : C} (s s' : Fiber L) : Prop :=
  IsContinuousLift (𝟙 L) s s'

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.FiberCatLe`. -/
theorem fiberCatLe_def {L : C} (s s' : Fiber L) :
    FiberCatLe IsContinuousLift s s' ↔ IsContinuousLift (𝟙 L) s s' :=
  Iff.rfl

variable (IsContinuousLift) in
/-- The categorical fiber preorder holds iff the identity morphism lifts continuously. -/
@[simp, grind =]
lemma fiberCatLe_iff {L : C} (s s' : Fiber L) :
    FiberCatLe IsContinuousLift s s' ↔ IsContinuousLift (𝟙 L) s s' :=
  Iff.rfl

variable (IsContinuousLift) in
/-- The *fineness preorder* $s \le_{\mathrm{fine}} s'$ on a fiber $F(L)$, holding when the
identity morphism $\mathrm{id}_L$ lifts continuously from $(L, s')$ to $(L, s)$. -/
def FiberFineLe {L : C} (s s' : Fiber L) : Prop :=
  IsContinuousLift (𝟙 L) s' s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.FiberFineLe`. -/
theorem fiberFineLe_def {L : C} (s s' : Fiber L) :
    FiberFineLe IsContinuousLift s s' ↔ IsContinuousLift (𝟙 L) s' s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- The fineness fiber preorder holds iff the identity morphism lifts continuously backwards. -/
@[simp, grind =]
lemma fiberFineLe_iff {L : C} (s s' : Fiber L) :
    FiberFineLe IsContinuousLift s s' ↔ IsContinuousLift (𝟙 L) s' s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- The fineness fiber preorder is the order dual of the categorical fiber preorder. -/
lemma fiberFineLe_iff_fiberCatLe {L : C} (s s' : Fiber L) :
    FiberFineLe IsContinuousLift s s' ↔ FiberCatLe IsContinuousLift s' s :=
  Iff.rfl

/-- The categorical fiber preorder of a fibered concrete functor is reflexive. -/
lemma FiberCatLe.refl (hF : IsFiberedFunctor IsContinuousLift) {L : C} (s : Fiber L) :
    FiberCatLe IsContinuousLift s s :=
  hF.id L s

/-- The categorical fiber preorder of a fibered concrete functor is transitive. -/
lemma FiberCatLe.trans (hF : IsFiberedFunctor IsContinuousLift) {L : C} {s₁ s₂ s₃ : Fiber L}
    (h₁₂ : FiberCatLe IsContinuousLift s₁ s₂) (h₂₃ : FiberCatLe IsContinuousLift s₂ s₃) :
    FiberCatLe IsContinuousLift s₁ s₃ := by
  rw [fiberCatLe_iff, ← Category.id_comp (𝟙 L)]
  exact hF.comp h₁₂ h₂₃

/-- The fineness fiber preorder of a fibered concrete functor is reflexive. -/
lemma FiberFineLe.refl (hF : IsFiberedFunctor IsContinuousLift) {L : C} (s : Fiber L) :
    FiberFineLe IsContinuousLift s s :=
  hF.id L s

/-- The fineness fiber preorder of a fibered concrete functor is transitive. -/
lemma FiberFineLe.trans (hF : IsFiberedFunctor IsContinuousLift) {L : C} {s₁ s₂ s₃ : Fiber L}
    (h₁₂ : FiberFineLe IsContinuousLift s₁ s₂) (h₂₃ : FiberFineLe IsContinuousLift s₂ s₃) :
    FiberFineLe IsContinuousLift s₁ s₃ := by
  rw [fiberFineLe_iff, ← Category.id_comp (𝟙 L)]
  exact hF.comp h₂₃ h₁₂

/-- A continuous lift is preserved under precomposition with a categorical fiber inequality. -/
lemma IsFiberedFunctor.isContinuousLift_of_fiberCatLe_left (hF : IsFiberedFunctor IsContinuousLift)
    {L L' : C} {φ : L ⟶ L'} {s₁ s₂ : Fiber L} {s' : Fiber L'}
    (hle : FiberCatLe IsContinuousLift s₁ s₂) (hφ : IsContinuousLift φ s₂ s') :
    IsContinuousLift φ s₁ s' := by
  rw [← Category.id_comp φ]
  exact hF.comp hle hφ

/-- A continuous lift is preserved under postcomposition with a categorical fiber inequality. -/
lemma IsFiberedFunctor.isContinuousLift_of_fiberCatLe_right (hF : IsFiberedFunctor IsContinuousLift)
    {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s₁' s₂' : Fiber L'}
    (hφ : IsContinuousLift φ s s₁') (hle : FiberCatLe IsContinuousLift s₁' s₂') :
    IsContinuousLift φ s s₂' := by
  rw [← Category.comp_id φ]
  exact hF.comp hφ hle

variable (IsContinuousLift) in
/-- A fibered concrete functor has *antisymmetric fibers* (is amnestic) if $s \sqsubseteq s'$ and
$s' \sqsubseteq s$ imply $s = s'$ on every fiber $F(L)$. -/
def IsAntisymmetricFiber : Prop :=
  ∀ {L : C} {s s' : Fiber L},
    FiberCatLe IsContinuousLift s s' → FiberCatLe IsContinuousLift s' s → s = s'

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsAntisymmetricFiber`. -/
theorem isAntisymmetricFiber_def :
    IsAntisymmetricFiber IsContinuousLift ↔ ∀ {L : C} {s s' : Fiber L},
      FiberCatLe IsContinuousLift s s' → FiberCatLe IsContinuousLift s' s → s = s' :=
  Iff.rfl

variable (IsContinuousLift) in
/-- Antisymmetric fibers imply equality from mutual categorical fiber inequalities. -/
@[grind =]
lemma isAntisymmetricFiber_iff :
    IsAntisymmetricFiber IsContinuousLift ↔ ∀ {L : C} {s s' : Fiber L},
      FiberCatLe IsContinuousLift s s' → FiberCatLe IsContinuousLift s' s → s = s' :=
  Iff.rfl

/-- Mutual categorical fiber inequalities imply equality under `IsAntisymmetricFiber`. -/
lemma IsAntisymmetricFiber.eq_of_fiberCatLe (hAnti : IsAntisymmetricFiber IsContinuousLift)
    {L : C} {s s' : Fiber L}
    (h₁ : FiberCatLe IsContinuousLift s s') (h₂ : FiberCatLe IsContinuousLift s' s) :
    s = s' :=
  hAnti h₁ h₂

variable (IsContinuousLift) in
/-- Given a relation $\le$ on each fiber $F(L)$, `CategoryTheory.IsAlignedFiberOrder` asserts that
$s \le s'$ holds if and only if $\mathrm{id}_L$ lifts continuously from $(L, s')$ to $(L, s)$. -/
def IsAlignedFiberOrder [∀ L : C, LE (Fiber L)] : Prop :=
  ∀ {L : C} (s s' : Fiber L), s ≤ s' ↔ IsContinuousLift (𝟙 L) s' s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsAlignedFiberOrder`. -/
theorem isAlignedFiberOrder_def [∀ L : C, LE (Fiber L)] :
    IsAlignedFiberOrder IsContinuousLift ↔
      ∀ {L : C} (s s' : Fiber L), s ≤ s' ↔ IsContinuousLift (𝟙 L) s' s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- An aligned fiber order coincides with the fineness preorder on each fiber. -/
@[grind =]
lemma isAlignedFiberOrder_iff [∀ L : C, LE (Fiber L)] :
    IsAlignedFiberOrder IsContinuousLift ↔
      ∀ {L : C} (s s' : Fiber L), s ≤ s' ↔ IsContinuousLift (𝟙 L) s' s :=
  Iff.rfl

/-- Under `IsAlignedFiberOrder`, $s \le s'$ holds iff $\mathrm{id}_L$ lifts continuously from
$(L, s')$ to $(L, s)$. -/
lemma IsAlignedFiberOrder.le_iff [∀ L : C, LE (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift) {L : C} (s s' : Fiber L) :
    s ≤ s' ↔ IsContinuousLift (𝟙 L) s' s :=
  hOrd s s'

/-- Under `IsAlignedFiberOrder`, $s \le s'$ holds iff $s' \sqsubseteq s$ in `FiberCatLe`. -/
lemma IsAlignedFiberOrder.le_iff_fiberCatLe [∀ L : C, LE (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift) {L : C} (s s' : Fiber L) :
    s ≤ s' ↔ FiberCatLe IsContinuousLift s' s :=
  hOrd s s'

/-- An aligned fiber order on partial-order fibers induces antisymmetric fibers. -/
lemma IsAlignedFiberOrder.isAntisymmetricFiber [∀ L : C, PartialOrder (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift) : IsAntisymmetricFiber IsContinuousLift :=
  fun {_ s s'} h₁ h₂ ↦ le_antisymm ((hOrd.le_iff s s').mpr h₂) ((hOrd.le_iff s' s).mpr h₁)

/-- A continuous lift is preserved under precomposition with an aligned fiber inequality. -/
lemma IsAlignedFiberOrder.isContinuousLift_of_le_left [∀ L : C, LE (Fiber L)]
    (hF : IsFiberedFunctor IsContinuousLift) (hOrd : IsAlignedFiberOrder IsContinuousLift)
    {L L' : C} {φ : L ⟶ L'} {s₁ s₂ : Fiber L} {s' : Fiber L'}
    (hle : s₁ ≤ s₂) (hφ : IsContinuousLift φ s₁ s') : IsContinuousLift φ s₂ s' :=
  hF.isContinuousLift_of_fiberCatLe_left ((hOrd.le_iff_fiberCatLe s₁ s₂).mp hle) hφ

/-- A continuous lift is preserved under postcomposition with an aligned fiber inequality. -/
lemma IsAlignedFiberOrder.isContinuousLift_of_le_right [∀ L : C, LE (Fiber L)]
    (hF : IsFiberedFunctor IsContinuousLift) (hOrd : IsAlignedFiberOrder IsContinuousLift)
    {L L' : C} {φ : L ⟶ L'} {s : Fiber L} {s₁' s₂' : Fiber L'}
    (hφ : IsContinuousLift φ s s₂') (hle : s₁' ≤ s₂') : IsContinuousLift φ s s₁' :=
  hF.isContinuousLift_of_fiberCatLe_right hφ ((hOrd.le_iff_fiberCatLe s₁' s₂').mp hle)

/-- An object of the *total category* of a fibered concrete functor over $\mathcal{C}$, consisting
of an underlying object $L \in \mathcal{C}$ and a fiber structure $s \in F(L)$. -/
@[ext]
structure FiberedTotalCat
    (IsContinuousLift : ∀ {L L' : C}, (L ⟶ L') → Fiber L → Fiber L' → Prop) :
    Type (max u w) where
  /-- The underlying object in the base category $\mathcal{C}$. -/
  base : C
  /-- The structure in the fiber over the underlying base object. -/
  fiber : Fiber base

variable (IsContinuousLift) in
/-- A morphism $(L, s) \to (L', s')$ in the total category of a fibered concrete functor is a
base morphism $\varphi : L \to L'$ that lifts continuously. -/
abbrev FiberedTotalHom (X Y : FiberedTotalCat IsContinuousLift) : Type v :=
  { φ : X.base ⟶ Y.base // IsContinuousLift φ X.fiber Y.fiber }

variable (IsContinuousLift) in
/-- Definitional unfolding of `CategoryTheory.FiberedTotalHom`. -/
theorem fiberedTotalHom_def (X Y : FiberedTotalCat IsContinuousLift) :
    FiberedTotalHom IsContinuousLift X Y =
      { φ : X.base ⟶ Y.base // IsContinuousLift φ X.fiber Y.fiber } :=
  rfl

/- The category instance on `CategoryTheory.FiberedTotalCat` is keyed on the concrete structure
type `CategoryTheory.FiberedTotalCat`, so it cannot create any instance diamonds or search loops. -/
/-- The category structure on `CategoryTheory.FiberedTotalCat` induced by a fibered concrete
functor. -/
instance instCategoryFiberedTotalCat [hF : Fact (IsFiberedFunctor IsContinuousLift)] :
    Category.{v} (FiberedTotalCat IsContinuousLift) where
  Hom X Y := FiberedTotalHom IsContinuousLift X Y
  id X := ⟨𝟙 X.base, hF.out.id X.base X.fiber⟩
  comp f g := ⟨f.val ≫ g.val, hF.out.comp f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- Evaluates the underlying base morphism of the identity in `CategoryTheory.FiberedTotalCat`. -/
@[simp, grind =]
lemma FiberedTotalCat.id_val [Fact (IsFiberedFunctor IsContinuousLift)]
    (X : FiberedTotalCat IsContinuousLift) :
    (𝟙 X : X ⟶ X).val = 𝟙 X.base :=
  rfl

/-- Evaluates the underlying base morphism of a composite in `CategoryTheory.FiberedTotalCat`. -/
@[simp, grind =]
lemma FiberedTotalCat.comp_val [Fact (IsFiberedFunctor IsContinuousLift)]
    {X Y Z : FiberedTotalCat IsContinuousLift} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val :=
  rfl

/-- Every morphism in `CategoryTheory.FiberedTotalCat` lifts continuously between its fibers. -/
lemma FiberedTotalCat.hom_prop [Fact (IsFiberedFunctor IsContinuousLift)]
    {X Y : FiberedTotalCat IsContinuousLift} (f : X ⟶ Y) :
    IsContinuousLift f.val X.fiber Y.fiber :=
  f.property

/-- Equality of morphisms in `CategoryTheory.FiberedTotalCat` reduces to equality of underlying
base morphisms. -/
@[ext]
lemma FiberedTotalCat.hom_ext [Fact (IsFiberedFunctor IsContinuousLift)]
    {X Y : FiberedTotalCat IsContinuousLift} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Subtype.ext h

variable (IsContinuousLift) in
/-- The forgetful functor from `CategoryTheory.FiberedTotalCat` to $\mathcal{C}$ sending
$(L, s) \mapsto L$ and a continuous morphism to its underlying base morphism. -/
@[simps]
def fiberedForgetFunctor [Fact (IsFiberedFunctor IsContinuousLift)] :
    FiberedTotalCat IsContinuousLift ⥤ C where
  obj X := X.base
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.fiberedForgetFunctor`. -/
theorem fiberedForgetFunctor_def [Fact (IsFiberedFunctor IsContinuousLift)] :
    fiberedForgetFunctor IsContinuousLift =
      { obj := fun X ↦ X.base
        map := fun f ↦ f.val
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } :=
  rfl

/- `CategoryTheory.fiberedForgetFunctor` is a concrete functor whose `Functor.Faithful` instance
only applies to syntactic applications of `CategoryTheory.fiberedForgetFunctor`. -/
variable (IsContinuousLift) in
/-- The forgetful functor `CategoryTheory.fiberedForgetFunctor` is faithful. -/
instance instFaithfulFiberedForgetFunctor [Fact (IsFiberedFunctor IsContinuousLift)] :
    (fiberedForgetFunctor IsContinuousLift).Faithful where
  map_injective h := Subtype.ext h

variable (IsContinuousLift) in
/-- Given a structured source $(f_i : X \to (X_i, s_i))_{i \in I}$, a structure $s \in F(X)$ is a
*source lift* if every $f_i$ lifts continuously from $(X, s)$ to $(X_i, s_i)$. -/
def IsSourceFiberLift {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) : Prop :=
  ∀ i : I, IsContinuousLift (f i) s (s_i i)

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsSourceFiberLift`. -/
theorem isSourceFiberLift_def {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) :
    IsSourceFiberLift IsContinuousLift f s_i s ↔ ∀ i : I, IsContinuousLift (f i) s (s_i i) :=
  Iff.rfl

variable (IsContinuousLift) in
/-- A structure is a source lift iff every leg lifts continuously. -/
@[grind =]
lemma isSourceFiberLift_iff {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) :
    IsSourceFiberLift IsContinuousLift f s_i s ↔ ∀ i : I, IsContinuousLift (f i) s (s_i i) :=
  Iff.rfl

/-- Evaluates a source lift on the $i$-th leg of the source. -/
lemma IsSourceFiberLift.apply {I : Sort w'} {X : C} {X_i : I → C} {f : ∀ i : I, X ⟶ X_i i}
    {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsSourceFiberLift IsContinuousLift f s_i s) (i : I) :
    IsContinuousLift (f i) s (s_i i) :=
  hs i

variable (IsContinuousLift) in
/-- Given a structured source $(f_i : X \to (X_i, s_i))_{i \in I}$, a structure $s \in F(X)$ is an
*initial lift* if every $f_i : (X, s) \to (X_i, s_i)$ lifts continuously and any base morphism
$g : Y \to X$ whose composites $g \gg f_i : (Y, t) \to (X_i, s_i)$ all lift continuously itself
lifts continuously from $(Y, t)$ to $(X, s)$. -/
def IsInitialFiberLift {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) : Prop :=
  IsSourceFiberLift IsContinuousLift f s_i s ∧
    ∀ (Y : C) (t : Fiber Y) (g : Y ⟶ X),
      (∀ i : I, IsContinuousLift (g ≫ f i) t (s_i i)) → IsContinuousLift g t s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsInitialFiberLift`. -/
theorem isInitialFiberLift_def {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) :
    IsInitialFiberLift IsContinuousLift f s_i s ↔
      IsSourceFiberLift IsContinuousLift f s_i s ∧
        ∀ (Y : C) (t : Fiber Y) (g : Y ⟶ X),
          (∀ i : I, IsContinuousLift (g ≫ f i) t (s_i i)) → IsContinuousLift g t s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- A structure is an initial lift iff every source leg lifts continuously and it satisfies the
universal initiality property. -/
@[grind =]
lemma isInitialFiberLift_iff {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) :
    IsInitialFiberLift IsContinuousLift f s_i s ↔
      (∀ i : I, IsContinuousLift (f i) s (s_i i)) ∧
        ∀ (Y : C) (t : Fiber Y) (g : Y ⟶ X),
          (∀ i : I, IsContinuousLift (g ≫ f i) t (s_i i)) → IsContinuousLift g t s :=
  Iff.rfl

/-- Every initial lift of a source is a source lift. -/
lemma IsInitialFiberLift.isSourceFiberLift {I : Sort w'} {X : C} {X_i : I → C}
    {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s) :
    IsSourceFiberLift IsContinuousLift f s_i s :=
  hs.1

/-- Evaluates continuity of the $i$-th source leg for an initial lift. -/
lemma IsInitialFiberLift.isContinuousLift_leg {I : Sort w'} {X : C} {X_i : I → C}
    {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s) (i : I) :
    IsContinuousLift (f i) s (s_i i) :=
  hs.1 i

/-- Universal lifting property into an initial lift from continuity of all source composites. -/
lemma IsInitialFiberLift.isContinuousLift_of_comp {I : Sort w'} {X : C} {X_i : I → C}
    {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s) {Y : C} (t : Fiber Y) (g : Y ⟶ X)
    (hg : ∀ i : I, IsContinuousLift (g ≫ f i) t (s_i i)) :
    IsContinuousLift g t s :=
  hs.2 Y t g hg

variable (IsContinuousLift) in
/-- A continuity relation $R$ *has initial lifts* at index sort universe $w'$ if every
$\mathrm{Sort}\ w'$-indexed structured source admits an initial lift. -/
def HasInitialFiberLifts : Prop :=
  ∀ {I : Sort w'} {X : C} (X_i : I → C) (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)), ∃ s : Fiber X, IsInitialFiberLift IsContinuousLift f s_i s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.HasInitialFiberLifts`. -/
theorem hasInitialFiberLifts_def :
    HasInitialFiberLifts.{w'} IsContinuousLift ↔
      ∀ {I : Sort w'} {X : C} (X_i : I → C) (f : ∀ i : I, X ⟶ X_i i)
        (s_i : ∀ i : I, Fiber (X_i i)),
        ∃ s : Fiber X, IsInitialFiberLift IsContinuousLift f s_i s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- Existence of initial lifts is characterized by existence of an initial lift for every source. -/
@[grind =]
lemma hasInitialFiberLifts_iff :
    HasInitialFiberLifts.{w'} IsContinuousLift ↔
      ∀ {I : Sort w'} {X : C} (X_i : I → C) (f : ∀ i : I, X ⟶ X_i i)
        (s_i : ∀ i : I, Fiber (X_i i)),
        ∃ s : Fiber X, IsInitialFiberLift IsContinuousLift f s_i s :=
  Iff.rfl

/-- Extracts existence of an initial lift for a given $\mathrm{Sort}\ w'$-indexed source. -/
lemma HasInitialFiberLifts.exists_isInitialFiberLift
    (hInit : HasInitialFiberLifts.{w'} IsContinuousLift) {I : Sort w'} {X : C}
    (X_i : I → C) (f : ∀ i : I, X ⟶ X_i i) (s_i : ∀ i : I, Fiber (X_i i)) :
    ∃ s : Fiber X, IsInitialFiberLift IsContinuousLift f s_i s :=
  hInit X_i f s_i

variable (IsContinuousLift) in
/-- Given a structured sink $(\varphi_i : (L_i, s_i) \to L)_{i \in I}$, a structure $s \in F(L)$ is
a *sink lift* if every $\varphi_i$ lifts continuously from $(L_i, s_i)$ to $(L, s)$. -/
def IsSinkFiberLift {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) : Prop :=
  ∀ i : I, IsContinuousLift (φ i) (s_i i) s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsSinkFiberLift`. -/
theorem isSinkFiberLift_def {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) :
    IsSinkFiberLift IsContinuousLift φ s_i s ↔ ∀ i : I, IsContinuousLift (φ i) (s_i i) s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- A structure is a sink lift iff every leg lifts continuously. -/
@[grind =]
lemma isSinkFiberLift_iff {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) :
    IsSinkFiberLift IsContinuousLift φ s_i s ↔ ∀ i : I, IsContinuousLift (φ i) (s_i i) s :=
  Iff.rfl

/-- Evaluates a sink lift on the $i$-th leg of the sink. -/
lemma IsSinkFiberLift.apply {I : Sort w'} {L : C} {L_i : I → C} {φ : ∀ i : I, L_i i ⟶ L}
    {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsSinkFiberLift IsContinuousLift φ s_i s) (i : I) :
    IsContinuousLift (φ i) (s_i i) s :=
  hs i

variable (IsContinuousLift) in
/-- Given a structured sink $(\varphi_i : (L_i, s_i) \to L)_{i \in I}$, a structure $s \in F(L)$ is
a *final lift* if every $\varphi_i : (L_i, s_i) \to (L, s)$ lifts continuously and any base morphism
$\psi : L \to L'$ whose composites $\varphi_i \gg \psi : (L_i, s_i) \to (L', s')$ all lift
continuously itself lifts continuously from $(L, s)$ to $(L', s')$. -/
def IsFinalFiberLift {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) : Prop :=
  IsSinkFiberLift IsContinuousLift φ s_i s ∧
    ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
      (∀ i : I, IsContinuousLift (φ i ≫ ψ) (s_i i) s') → IsContinuousLift ψ s s'

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.IsFinalFiberLift`. -/
theorem isFinalFiberLift_def {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) :
    IsFinalFiberLift IsContinuousLift φ s_i s ↔
      IsSinkFiberLift IsContinuousLift φ s_i s ∧
        ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
          (∀ i : I, IsContinuousLift (φ i ≫ ψ) (s_i i) s') → IsContinuousLift ψ s s' :=
  Iff.rfl

variable (IsContinuousLift) in
/-- A structure is a final lift iff every sink leg lifts continuously and it satisfies the universal
finality property. -/
@[grind =]
lemma isFinalFiberLift_iff {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) :
    IsFinalFiberLift IsContinuousLift φ s_i s ↔
      (∀ i : I, IsContinuousLift (φ i) (s_i i) s) ∧
        ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
          (∀ i : I, IsContinuousLift (φ i ≫ ψ) (s_i i) s') → IsContinuousLift ψ s s' :=
  Iff.rfl

/-- Every final lift of a sink is a sink lift. -/
lemma IsFinalFiberLift.isSinkFiberLift {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s) :
    IsSinkFiberLift IsContinuousLift φ s_i s :=
  hs.1

/-- Evaluates continuity of the $i$-th sink leg for a final lift. -/
lemma IsFinalFiberLift.isContinuousLift_leg {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s) (i : I) :
    IsContinuousLift (φ i) (s_i i) s :=
  hs.1 i

/-- Universal lifting property out of a final lift from continuity of all sink composites. -/
lemma IsFinalFiberLift.isContinuousLift_of_comp {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s) {L' : C} (s' : Fiber L') (ψ : L ⟶ L')
    (hψ : ∀ i : I, IsContinuousLift (φ i ≫ ψ) (s_i i) s') :
    IsContinuousLift ψ s s' :=
  hs.2 L' s' ψ hψ

variable (IsContinuousLift) in
/-- A continuity relation $R$ *has final lifts* at index sort universe $w'$ if every
$\mathrm{Sort}\ w'$-indexed structured sink admits a final lift. -/
def HasFinalFiberLifts : Prop :=
  ∀ {I : Sort w'} {L : C} (L_i : I → C) (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)), ∃ s : Fiber L, IsFinalFiberLift IsContinuousLift φ s_i s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.HasFinalFiberLifts`. -/
theorem hasFinalFiberLifts_def :
    HasFinalFiberLifts.{w'} IsContinuousLift ↔
      ∀ {I : Sort w'} {L : C} (L_i : I → C) (φ : ∀ i : I, L_i i ⟶ L)
        (s_i : ∀ i : I, Fiber (L_i i)),
        ∃ s : Fiber L, IsFinalFiberLift IsContinuousLift φ s_i s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- Existence of final lifts is characterized by existence of a final lift for every sink. -/
@[grind =]
lemma hasFinalFiberLifts_iff :
    HasFinalFiberLifts.{w'} IsContinuousLift ↔
      ∀ {I : Sort w'} {L : C} (L_i : I → C) (φ : ∀ i : I, L_i i ⟶ L)
        (s_i : ∀ i : I, Fiber (L_i i)),
        ∃ s : Fiber L, IsFinalFiberLift IsContinuousLift φ s_i s :=
  Iff.rfl

/-- Extracts existence of a final lift for a given $\mathrm{Sort}\ w'$-indexed sink. -/
lemma HasFinalFiberLifts.exists_isFinalFiberLift
    (hFinal : HasFinalFiberLifts.{w'} IsContinuousLift) {I : Sort w'} {L : C}
    (L_i : I → C) (φ : ∀ i : I, L_i i ⟶ L) (s_i : ∀ i : I, Fiber (L_i i)) :
    ∃ s : Fiber L, IsFinalFiberLift IsContinuousLift φ s_i s :=
  hFinal L_i φ s_i

variable (IsContinuousLift) in
/-- A continuity relation $R$ *has single-morphism final lifts* if every single-morphism structured
sink $\varphi : (Y, b) \to L$ admits a final lift in $F(L)$. -/
def HasSingleFinalFiberLifts : Prop :=
  ∀ {Y L : C} (φ : Y ⟶ L) (b : Fiber Y),
    ∃ s : Fiber L, IsContinuousLift φ b s ∧
      ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
        IsContinuousLift (φ ≫ ψ) b s' → IsContinuousLift ψ s s'

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.HasSingleFinalFiberLifts`. -/
theorem hasSingleFinalFiberLifts_def :
    HasSingleFinalFiberLifts IsContinuousLift ↔
      ∀ {Y L : C} (φ : Y ⟶ L) (b : Fiber Y),
        ∃ s : Fiber L, IsContinuousLift φ b s ∧
          ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
            IsContinuousLift (φ ≫ ψ) b s' → IsContinuousLift ψ s s' :=
  Iff.rfl

variable (IsContinuousLift) in
/-- Existence of single-morphism final lifts is characterized by existence of a final lift for every
single-morphism sink. -/
@[grind =]
lemma hasSingleFinalFiberLifts_iff :
    HasSingleFinalFiberLifts IsContinuousLift ↔
      ∀ {Y L : C} (φ : Y ⟶ L) (b : Fiber Y),
        ∃ s : Fiber L, IsContinuousLift φ b s ∧
          ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
            IsContinuousLift (φ ≫ ψ) b s' → IsContinuousLift ψ s s' :=
  Iff.rfl

/-- Extracts a final lift for a single-morphism structured sink $\varphi : (Y, b) \to L$. -/
lemma HasSingleFinalFiberLifts.exists_lift (h : HasSingleFinalFiberLifts IsContinuousLift)
    {Y L : C} (φ : Y ⟶ L) (b : Fiber Y) :
    ∃ s : Fiber L, IsContinuousLift φ b s ∧
      ∀ (L' : C) (s' : Fiber L') (ψ : L ⟶ L'),
        IsContinuousLift (φ ≫ ψ) b s' → IsContinuousLift ψ s s' :=
  h φ b

/-- Whenever every structured sink indexed by a fixed inhabited family $I$ admits a final lift,
repeating a single morphism across $I$ yields single-morphism final lifts. -/
lemma hasSingleFinalFiberLifts_of_nonempty (I : Sort w') [Nonempty I]
    (h : ∀ {L : C} (L_i : I → C) (φ : ∀ i : I, L_i i ⟶ L) (s_i : ∀ i : I, Fiber (L_i i)),
      ∃ s : Fiber L, IsFinalFiberLift IsContinuousLift φ s_i s) :
    HasSingleFinalFiberLifts IsContinuousLift := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  intro Y L φ b
  obtain ⟨s, hs₁, hs₂⟩ := h (fun _ ↦ Y) (fun _ ↦ φ) (fun _ ↦ b)
  exact ⟨s, hs₁ i₀, fun L' s' ψ hψ ↦ hs₂ L' s' ψ (fun _ ↦ hψ)⟩

/-- Whenever a continuity relation admits final lifts for $\mathrm{Sort}\ w'$-indexed sinks,
repeating a morphism over `PUnit` shows that it admits single-morphism final lifts. -/
lemma HasFinalFiberLifts.hasSingleFinalFiberLifts
    (h : HasFinalFiberLifts.{w'} IsContinuousLift) :
    HasSingleFinalFiberLifts IsContinuousLift :=
  hasSingleFinalFiberLifts_of_nonempty PUnit.{w'} fun L_i φ s_i ↦ h L_i φ s_i

/-- For a final lift $s$ of a sink $(\varphi_i : (L_i, s_i) \to L)_{i \in I}$ under a fibered
concrete functor, $\psi : L \to L'$ lifts continuously from $(L, s)$ to $(L', s')$ if and only if
every composite $\varphi_i \gg \psi$ lifts continuously. -/
lemma IsFinalFiberLift.isContinuousLift_iff (hF : IsFiberedFunctor IsContinuousLift)
    {I : Sort w'} {L : C} {L_i : I → C} {φ : ∀ i : I, L_i i ⟶ L}
    {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s) {L' : C} (s' : Fiber L') (ψ : L ⟶ L') :
    IsContinuousLift ψ s s' ↔ ∀ i : I, IsContinuousLift (φ i ≫ ψ) (s_i i) s' :=
  ⟨fun hψ i ↦ hF.comp (hs.1 i) hψ, hs.2 L' s' ψ⟩

/-- Every final lift $s$ of $(\varphi_i, s_i)$ satisfies $s \sqsubseteq t$ with respect to any sink
lift $t$ of $(\varphi_i, s_i)$. -/
lemma IsFinalFiberLift.fiberCatLe_of_isSinkLift {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s t : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s)
    (ht : IsSinkFiberLift IsContinuousLift φ s_i t) :
    FiberCatLe IsContinuousLift s t :=
  hs.2 L t (𝟙 L) fun i ↦ by rw [Category.comp_id]; exact ht i

/-- Every sink lift $t$ of $(\varphi_i, s_i)$ is coarser in the fineness preorder than any final
lift $s$ of $(\varphi_i, s_i)$. -/
lemma IsFinalFiberLift.fiberFineLe_of_isSinkLift {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s t : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s)
    (ht : IsSinkFiberLift IsContinuousLift φ s_i t) :
    FiberFineLe IsContinuousLift t s :=
  hs.fiberCatLe_of_isSinkLift ht

/-- Under an aligned fiber order, any sink lift $t$ of $(\varphi_i, s_i)$ is bounded above by any
final lift $s$ of $(\varphi_i, s_i)$. -/
lemma IsFinalFiberLift.le_of_isSinkLift [∀ L : C, LE (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift) {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s t : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s)
    (ht : IsSinkFiberLift IsContinuousLift φ s_i t) :
    t ≤ s :=
  (hOrd.le_iff t s).mpr (hs.fiberCatLe_of_isSinkLift ht)

/-- Under antisymmetric fibers, any two final lifts of the same sink are equal. -/
lemma IsFinalFiberLift.unique (hAnti : IsAntisymmetricFiber IsContinuousLift) {I : Sort w'}
    {L : C} {L_i : I → C} {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)}
    {s₁ s₂ : Fiber L}
    (hs₁ : IsFinalFiberLift IsContinuousLift φ s_i s₁)
    (hs₂ : IsFinalFiberLift IsContinuousLift φ s_i s₂) :
    s₁ = s₂ :=
  hAnti (hs₁.fiberCatLe_of_isSinkLift hs₂.1) (hs₂.fiberCatLe_of_isSinkLift hs₁.1)

/-- In a complete-lattice fiber with aligned order, any final lift $s$ of a sink $(\varphi_i, s_i)$
equals the supremum of the (nonempty) set of all sink lifts of $(\varphi_i, s_i)$. -/
theorem IsFinalFiberLift.eq_sSup_sinkLift [∀ L : C, CompleteLattice (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift) {I : Sort w'} {L : C} {L_i : I → C}
    {φ : ∀ i : I, L_i i ⟶ L} {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsFinalFiberLift IsContinuousLift φ s_i s) :
    s = sSup { t : Fiber L | IsSinkFiberLift IsContinuousLift φ s_i t } :=
  le_antisymm (le_sSup hs.1) (sSup_le fun _ ht ↦ hs.le_of_isSinkLift hOrd ht)

/-- For an initial lift $s$ of a source $(f_i : X \to (X_i, s_i))_{i \in I}$ under a fibered
concrete functor, $g : Y \to X$ lifts continuously from $(Y, t)$ to $(X, s)$ if and only if every
composite $g \gg f_i$ lifts continuously. -/
lemma IsInitialFiberLift.isContinuousLift_iff (hF : IsFiberedFunctor IsContinuousLift)
    {I : Sort w'} {X : C} {X_i : I → C} {f : ∀ i : I, X ⟶ X_i i}
    {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s) {Y : C} (t : Fiber Y) (g : Y ⟶ X) :
    IsContinuousLift g t s ↔ ∀ i : I, IsContinuousLift (g ≫ f i) t (s_i i) :=
  ⟨fun hg i ↦ hF.comp hg (hs.1 i), hs.2 Y t g⟩

/-- Every source lift $t$ of $(f_i, s_i)$ satisfies $t \sqsubseteq s$ with respect to any initial
lift $s$ of $(f_i, s_i)$. -/
lemma IsInitialFiberLift.fiberCatLe_of_isSourceLift {I : Sort w'} {X : C} {X_i : I → C}
    {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)} {s t : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s)
    (ht : IsSourceFiberLift IsContinuousLift f s_i t) :
    FiberCatLe IsContinuousLift t s :=
  hs.2 X t (𝟙 X) fun i ↦ by rw [Category.id_comp]; exact ht i

/-- Every initial lift $s$ of $(f_i, s_i)$ is coarser in the fineness preorder than any source
lift $t$ of $(f_i, s_i)$. -/
lemma IsInitialFiberLift.fiberFineLe_of_isSourceLift {I : Sort w'} {X : C} {X_i : I → C}
    {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)} {s t : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s)
    (ht : IsSourceFiberLift IsContinuousLift f s_i t) :
    FiberFineLe IsContinuousLift s t :=
  hs.fiberCatLe_of_isSourceLift ht

/-- Under an aligned fiber order, any initial lift $s$ of $(f_i, s_i)$ is bounded above by any
source lift $t$ of $(f_i, s_i)$. -/
lemma IsInitialFiberLift.le_of_isSourceLift [∀ L : C, LE (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift) {I : Sort w'} {X : C} {X_i : I → C}
    {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)} {s t : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s)
    (ht : IsSourceFiberLift IsContinuousLift f s_i t) :
    s ≤ t :=
  (hOrd.le_iff s t).mpr (hs.fiberCatLe_of_isSourceLift ht)

/-- Under antisymmetric fibers, any two initial lifts of the same source are equal. -/
lemma IsInitialFiberLift.unique (hAnti : IsAntisymmetricFiber IsContinuousLift) {I : Sort w'}
    {X : C} {X_i : I → C} {f : ∀ i : I, X ⟶ X_i i} {s_i : ∀ i : I, Fiber (X_i i)}
    {s₁ s₂ : Fiber X}
    (hs₁ : IsInitialFiberLift IsContinuousLift f s_i s₁)
    (hs₂ : IsInitialFiberLift IsContinuousLift f s_i s₂) : s₁ = s₂ :=
  hAnti (hs₂.fiberCatLe_of_isSourceLift hs₁.1) (hs₁.fiberCatLe_of_isSourceLift hs₂.1)

/-- In a complete-lattice fiber with aligned order, any initial lift $s$ of a source $(f_i, s_i)$
equals the infimum of the (nonempty) set of all source lifts of $(f_i, s_i)$. -/
theorem IsInitialFiberLift.eq_sInf_sourceLift [∀ L : C, CompleteLattice (Fiber L)]
    (hOrd : IsAlignedFiberOrder IsContinuousLift)
    {I : Sort w'} {X : C} {X_i : I → C} {f : ∀ i : I, X ⟶ X_i i}
    {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsInitialFiberLift IsContinuousLift f s_i s) :
    s = sInf { t : Fiber X | IsSourceFiberLift IsContinuousLift f s_i t } :=
  le_antisymm (le_sInf fun _ ht ↦ hs.le_of_isSourceLift hOrd ht) (sInf_le hs.1)

variable (IsContinuousLift) in
/-- The opposite continuity relation $R^{\mathrm{op}}$ on $\mathcal{C}^{\mathrm{op}}$ with fibers
$L^{\mathrm{op}} \mapsto F(L)$, holding on $\varphi^{\mathrm{op}}$ from $s$ to $s'$ when $R$ holds
on $\varphi$ from $s'$ to $s$. -/
def OpIsContinuousLift {L L' : Cᵒᵖ} (φ : L ⟶ L') (s : Fiber L.unop) (s' : Fiber L'.unop) : Prop :=
  IsContinuousLift φ.unop s' s

variable (IsContinuousLift) in
/-- Definitional characterization of `CategoryTheory.OpIsContinuousLift`. -/
theorem opIsContinuousLift_def {L L' : Cᵒᵖ} (φ : L ⟶ L') (s : Fiber L.unop) (s' : Fiber L'.unop) :
    OpIsContinuousLift IsContinuousLift φ s s' ↔ IsContinuousLift φ.unop s' s :=
  Iff.rfl

variable (IsContinuousLift) in
/-- Evaluates the opposite continuous lift relation. -/
@[simp, grind =]
lemma opIsContinuousLift_iff {L L' : Cᵒᵖ} (φ : L ⟶ L') (s : Fiber L.unop) (s' : Fiber L'.unop) :
    OpIsContinuousLift IsContinuousLift φ s s' ↔ IsContinuousLift φ.unop s' s :=
  Iff.rfl

/-- If a continuity relation $R$ defines a fibered concrete functor over $\mathcal{C}$, then
`CategoryTheory.OpIsContinuousLift` defines a fibered concrete functor over
$\mathcal{C}^{\mathrm{op}}$. -/
lemma IsFiberedFunctor.op (hF : IsFiberedFunctor IsContinuousLift) :
    IsFiberedFunctor (Fiber := fun L : Cᵒᵖ ↦ Fiber L.unop)
      (OpIsContinuousLift IsContinuousLift) :=
  ⟨fun L s ↦ hF.id L.unop s, fun hφ hψ ↦ hF.comp hψ hφ⟩

variable (IsContinuousLift) in
/-- A structure $s$ is an initial lift of an opposite source in $\mathcal{C}^{\mathrm{op}}$ under
`CategoryTheory.OpIsContinuousLift` if and only if $s$ is a final lift of the corresponding sink in
$\mathcal{C}$. -/
lemma isInitialFiberLift_op_iff_isFinalFiberLift {I : Sort w'} {L : C} {L_i : I → C}
    (φ : ∀ i : I, L_i i ⟶ L) (s_i : ∀ i : I, Fiber (L_i i)) (s : Fiber L) :
    IsInitialFiberLift (Fiber := fun X : Cᵒᵖ ↦ Fiber X.unop)
      (OpIsContinuousLift IsContinuousLift) (X := op L) (X_i := fun i ↦ op (L_i i))
      (fun i ↦ (φ i).op) s_i s ↔
      IsFinalFiberLift IsContinuousLift φ s_i s :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun L' s' ψ hψ ↦ h2 (op L') s' ψ.op hψ⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun Y t g hg ↦ h2 Y.unop t g.unop hg⟩⟩

variable (IsContinuousLift) in
/-- A structure $s$ is a final lift of an opposite sink in $\mathcal{C}^{\mathrm{op}}$ under
`CategoryTheory.OpIsContinuousLift` if and only if $s$ is an initial lift of the corresponding
source in $\mathcal{C}$. -/
lemma isFinalFiberLift_op_iff_isInitialFiberLift {I : Sort w'} {X : C} {X_i : I → C}
    (f : ∀ i : I, X ⟶ X_i i) (s_i : ∀ i : I, Fiber (X_i i)) (s : Fiber X) :
    IsFinalFiberLift (Fiber := fun Y : Cᵒᵖ ↦ Fiber Y.unop)
      (OpIsContinuousLift IsContinuousLift) (L := op X) (L_i := fun i ↦ op (X_i i))
      (fun i ↦ (f i).op) s_i s ↔
      IsInitialFiberLift IsContinuousLift f s_i s :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun Y t g hg ↦ h2 (op Y) t g.op hg⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun L' s' ψ hψ ↦ h2 L'.unop s' ψ.unop hψ⟩⟩

variable (IsContinuousLift) in
/-- Given a sink $(\varphi_i : (L_i, s_i) \to L)_{i \in I}$, `CategoryTheory.SinkDualSourceIdx` is
the index type of all triples $(L', s', \psi : L \to L')$ such that $\varphi_i \gg \psi$ lifts
continuously for all $i \in I$. -/
def SinkDualSourceIdx {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) : Type (max u v w) :=
  { d : Σ (L' : C) (_ : Fiber L'), (L ⟶ L') //
    ∀ i : I, IsContinuousLift (φ i ≫ d.2.2) (s_i i) d.2.1 }

variable (IsContinuousLift) in
/-- Definitional unfolding of `CategoryTheory.SinkDualSourceIdx`. -/
theorem sinkDualSourceIdx_def {I : Sort w'} {L : C} {L_i : I → C} (φ : ∀ i : I, L_i i ⟶ L)
    (s_i : ∀ i : I, Fiber (L_i i)) :
    SinkDualSourceIdx IsContinuousLift φ s_i =
      { d : Σ (L' : C) (_ : Fiber L'), (L ⟶ L') //
        ∀ i : I, IsContinuousLift (φ i ≫ d.2.2) (s_i i) d.2.1 } :=
  rfl

/-- A final lift of a sink is obtained from an initial lift of the dual source of all compatible
outgoing test maps. -/
lemma isFinalFiberLift_of_initialFiberLift_sinkDualSource
    {I : Sort w'} {L : C} {L_i : I → C} {φ : ∀ i : I, L_i i ⟶ L}
    {s_i : ∀ i : I, Fiber (L_i i)} {s : Fiber L}
    (hs : IsInitialFiberLift IsContinuousLift
      (X_i := fun d : SinkDualSourceIdx IsContinuousLift φ s_i ↦ d.val.1)
      (fun d ↦ d.val.2.2) (fun d ↦ d.val.2.1) s) :
    IsFinalFiberLift IsContinuousLift φ s_i s :=
  ⟨fun i ↦ hs.2 (L_i i) (s_i i) (φ i) fun d ↦ d.property i,
    fun L' s' ψ hψ ↦ hs.1 ⟨⟨L', s', ψ⟩, hψ⟩⟩

/-- *Topological Duality (Initial to Final)*: If a fiber-small concrete functor has initial lifts
for sources indexed by $\mathrm{Type}\ (\max(u, v, w))$, then it has final lifts for sinks indexed
by any sort $\mathrm{Sort}\ w'$. -/
theorem hasFinalFiberLifts_of_hasInitialFiberLifts
    (hInit : HasInitialFiberLifts.{max u v w + 1} IsContinuousLift) :
    HasFinalFiberLifts.{w'} IsContinuousLift := by
  intro I L L_i φ s_i
  obtain ⟨s, hs⟩ := hInit
    (fun d : SinkDualSourceIdx IsContinuousLift φ s_i ↦ d.val.1)
    (fun d ↦ d.val.2.2) (fun d ↦ d.val.2.1)
  exact ⟨s, isFinalFiberLift_of_initialFiberLift_sinkDualSource hs⟩

variable (IsContinuousLift) in
/-- Given a source $(f_i : X \to (X_i, s_i))_{i \in I}$, `CategoryTheory.SourceDualSinkIdx` is the
index type of all triples $(Y, t, g : Y \to X)$ such that $g \gg f_i$ lifts continuously for all
$i \in I$. -/
def SourceDualSinkIdx {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) : Type (max u v w) :=
  { d : Σ (Y : C) (_ : Fiber Y), (Y ⟶ X) //
    ∀ i : I, IsContinuousLift (d.2.2 ≫ f i) d.2.1 (s_i i) }

variable (IsContinuousLift) in
/-- Definitional unfolding of `CategoryTheory.SourceDualSinkIdx`. -/
theorem sourceDualSinkIdx_def {I : Sort w'} {X : C} {X_i : I → C} (f : ∀ i : I, X ⟶ X_i i)
    (s_i : ∀ i : I, Fiber (X_i i)) :
    SourceDualSinkIdx IsContinuousLift f s_i =
      { d : Σ (Y : C) (_ : Fiber Y), (Y ⟶ X) //
        ∀ i : I, IsContinuousLift (d.2.2 ≫ f i) d.2.1 (s_i i) } :=
  rfl

/-- An initial lift of a source is obtained from a final lift of the dual sink of all compatible
incoming test maps. -/
lemma isInitialFiberLift_of_finalFiberLift_sourceDualSink
    {I : Sort w'} {X : C} {X_i : I → C} {f : ∀ i : I, X ⟶ X_i i}
    {s_i : ∀ i : I, Fiber (X_i i)} {s : Fiber X}
    (hs : IsFinalFiberLift IsContinuousLift
      (L_i := fun d : SourceDualSinkIdx IsContinuousLift f s_i ↦ d.val.1)
      (fun d ↦ d.val.2.2) (fun d ↦ d.val.2.1) s) :
    IsInitialFiberLift IsContinuousLift f s_i s :=
  ⟨fun i ↦ hs.2 (X_i i) (s_i i) (f i) fun d ↦ d.property i,
    fun Y t g hg ↦ hs.1 ⟨⟨Y, t, g⟩, hg⟩⟩

/-- *Topological Duality (Final to Initial)*: If a fiber-small concrete functor has final lifts for
sinks indexed by $\mathrm{Type}\ (\max(u, v, w))$, then it has initial lifts for sources indexed by
any sort $\mathrm{Sort}\ w'$. -/
theorem hasInitialFiberLifts_of_hasFinalFiberLifts
    (hFinal : HasFinalFiberLifts.{max u v w + 1} IsContinuousLift) :
    HasInitialFiberLifts.{w'} IsContinuousLift := by
  intro I X X_i f s_i
  obtain ⟨s, hs⟩ := hFinal
    (fun d : SourceDualSinkIdx IsContinuousLift f s_i ↦ d.val.1)
    (fun d ↦ d.val.2.2) (fun d ↦ d.val.2.1)
  exact ⟨s, isInitialFiberLift_of_finalFiberLift_sourceDualSink hs⟩

variable (IsContinuousLift) in
/-- *Topological Duality Equivalence*: A fiber-small concrete functor has final lifts at the fiber
index universe $\max(u, v, w) + 1$ if and only if it has initial lifts at $\max(u, v, w) + 1$. -/
theorem hasFinalFiberLifts_iff_hasInitialFiberLifts :
    HasFinalFiberLifts.{max u v w + 1} IsContinuousLift ↔
      HasInitialFiberLifts.{max u v w + 1} IsContinuousLift :=
  ⟨hasInitialFiberLifts_of_hasFinalFiberLifts, hasFinalFiberLifts_of_hasInitialFiberLifts⟩

end CategoryTheory

end FiberedConcreteFunctors
