module

public import PaperLib.CategoryTheory.Enriched.ChuContextBridge
public import PaperLib.CategoryTheory.Enriched.Chu.Generalised

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Opposites
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.FinCases

/-!
# Generalised Chu Embeddings, Self-Dual Transpose Involution, and Dedekind–MacNeille Adjoints

This module bridges Barr's Chu category `PaperLib.CategoryTheory.Chu`
(`PaperLib.CategoryTheory.Enriched.Chu.Basic`) with the generalised Chu category
`PaperLib.CategoryTheory.GenChu` (`PaperLib.CategoryTheory.Enriched.Chu.Generalised`),
complete-lattice adjoint reconstruction
(`Order.existsUnique_galoisConnection_right_of_isLUB` in
`PaperLib.Order.CompleteLattice.Adjoint`), and clarified formal contexts
(`PaperLib.CategoryTheory.Enriched.ChuContextBridge`).

## Main results

All declarations live in `PaperLib.CategoryTheory.ChuConceptAdjointInterop`:

- `chuToGenChu`, `chuToGenChuId`, `barrChu_embedsIn_genChu_functor`: faithful comparison
  functor `Chu C γ ⥤ GenChu C Γ` induced by any morphism `p : γ ⟶ Γ.obj b`, yielding a full
  categorical embedding (`Functor.IsEmbedding`, `Functor.IsInjectiveOnArrows`) whenever `Mono p`,
  a full representation (`Functor.IsRepresentation`) when `IsIso p` and `Subsingleton (b ⟶ b)`,
  and intertwining compatibility with `Chu.mapTarget`, `GenChu.mapEndo`, `Chu.mapFunctor`, and
  `GenChu.mapFunctor`.
- `genChu_comp_id_associative_simp`: `@[simp, grind =]` algebra for `GenChu.id` and
  `GenChu.comp` (left/right identity laws, associativity, and component projections).
- `chuTranspose`, `genChuTranspose`, `genChuTransposeHom`,
  `genChu_selfDualTranspose_involution_simp`: the contravariant self-dual transpose functor on
  `Chu C γ` and involution on `GenChu C Γ` (covariant/contravariant on base-isomorphic
  morphisms), compatible with `chuToGenChu` and `Concept.swapEquiv`.
- `dedekindMacNeilleChu`, `existsUnique_dedekindMacNeilleChuHom_of_isLUB`: characterization of
  Galois connections between preorders as Chu morphisms between `(P, P, ≤)` Dedekind–MacNeille
  Chu spaces, unique lifting of supremum-preserving maps via
  `Order.existsUnique_galoisConnection_right_of_isLUB`, and positive/negative clarification
  witnesses on partial orders (`Fin 3`, `ℕ`, and a non-antisymmetric `Fin 2` preorder).
-/

public section

namespace PaperLib.CategoryTheory.ChuConceptAdjointInterop

open _root_.CategoryTheory Concept Limits MonoidalCategory CartesianMonoidalCategory Order

universe v u v₁ u₁

/-! ### Faithful comparison embedding from `Chu C γ` into `GenChu C Γ` -/

section ComparisonEmbedding

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Comparison functor `Chu C γ ⥤ GenChu C Γ` indexed by a base object `b : C` and a
comparison morphism `p : γ ⟶ Γ.obj b`, sending `(a, e, x)` to `(b; a, e ≫ p, x)`. -/
@[expose] def chuToGenChu (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) :
    Chu C γ ⥤ GenChu C Γ where
  obj A := ⟨b, A.left, A.right, A.eval ≫ p⟩
  map φ :=
    { zero := 𝟙 b
      plus := φ.plus
      minus := φ.minus
      comm := by
        dsimp
        rw [Γ.map_id, Category.comp_id, ← Category.assoc, φ.comm, Category.assoc] }
  map_id _ := by apply GenChu.hom_ext <;> rfl
  map_comp _ _ := by apply GenChu.hom_ext <;> simp

@[simp, grind =]
theorem chuToGenChu_obj_base (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) (A : Chu C γ) :
    ((chuToGenChu γ b p).obj A).base = b := rfl

@[simp, grind =]
theorem chuToGenChu_obj_left (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) (A : Chu C γ) :
    ((chuToGenChu γ b p).obj A).left = A.left := rfl

@[simp, grind =]
theorem chuToGenChu_obj_right (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) (A : Chu C γ) :
    ((chuToGenChu γ b p).obj A).right = A.right := rfl

@[simp, grind =]
theorem chuToGenChu_obj_eval (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) (A : Chu C γ) :
    ((chuToGenChu γ b p).obj A).eval = A.eval ≫ p := rfl

@[simp, grind =]
theorem chuToGenChu_map_zero (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b)
    {A B : Chu C γ} (φ : A ⟶ B) :
    ((chuToGenChu γ b p).map φ).zero = 𝟙 b := rfl

@[simp, grind =]
theorem chuToGenChu_map_plus (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b)
    {A B : Chu C γ} (φ : A ⟶ B) :
    ((chuToGenChu γ b p).map φ).plus = φ.plus := rfl

@[simp, grind =]
theorem chuToGenChu_map_minus (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b)
    {A B : Chu C γ} (φ : A ⟶ B) :
    ((chuToGenChu γ b p).map φ).minus = φ.minus := rfl

/-- Canonical comparison functor `Chu C γ ⥤ GenChu C (𝟭 C)` over the identity endofunctor
sending `(a, e, x)` to `(γ; a, e, x)`. -/
@[expose] def chuToGenChuId (γ : C) : Chu C γ ⥤ GenChu C (𝟭 C) :=
  chuToGenChu γ γ (𝟙 γ)

/-- Definitional unfolding of `chuToGenChuId`. -/
theorem chuToGenChuId_def (γ : C) :
    chuToGenChuId γ = chuToGenChu γ γ (𝟙 γ) := rfl

section
omit [Category.{v} C] [CartesianMonoidalCategory C] in
private theorem genChu_eq_of_heq {E : Type u₁} [Category.{v₁} E] [CartesianMonoidalCategory E]
    {Γ : E ⥤ E} {X Y : GenChu E Γ}
    (hb : X.base = Y.base) (hl : HEq X.left Y.left) (hr : HEq X.right Y.right)
    (he : HEq X.eval Y.eval) : X = Y := by
  cases X; cases Y
  cases hb; cases hl; cases hr; cases he; rfl
end

/-- Over the constant endofunctor `(Functor.const C).obj γ`, `chuToGenChu` at `𝟙 γ` coincides
strictly with `GenChu.ofConst γ`. -/
theorem chuToGenChu_const_eq_ofConst (γ : C) :
    chuToGenChu γ (Γ := (Functor.const C).obj γ) γ (𝟙 γ) = GenChu.ofConst γ := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
  refine genChu_eq_of_heq (by simp) (by simp) (by simp) (heq_of_eq ?_)
  simp

/-- `chuToGenChu γ b p` is always faithful, even without assuming `p` is monic. -/
theorem faithful_chuToGenChu (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) :
    (chuToGenChu γ b p).Faithful :=
  { map_injective := fun {A B} {φ ψ} h ↦ by
      apply Chu.hom_ext
      · exact congrArg GenChu.Hom.plus h
      · exact congrArg GenChu.Hom.minus h }

/-- Whenever `p : γ ⟶ Γ.obj b` is a monomorphism, `chuToGenChu γ b p` is a categorical
embedding (`Functor.IsEmbedding`). -/
theorem isEmbedding_chuToGenChu (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b) [Mono p] :
    PaperLib.CategoryTheory.Functor.IsEmbedding (chuToGenChu γ b p) where
  obj_injective := by
    intro A B h
    cases A with
    | mk a₁ x₁ f₁ =>
      cases B with
      | mk a₂ x₂ f₂ =>
        simp only [chuToGenChu, GenChu.mk.injEq] at h
        obtain ⟨_, rfl, rfl, hf⟩ := h
        have hfeq : f₁ ≫ p = f₂ ≫ p := eq_of_heq hf
        have hff : f₁ = f₂ := (cancel_mono p).mp hfeq
        simp [hff]
  faithful := faithful_chuToGenChu γ b p

/-- Whenever `p : γ ⟶ Γ.obj b` is a monomorphism, `chuToGenChu γ b p` is injective on arrows. -/
theorem isInjectiveOnArrows_chuToGenChu (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b)
    [Mono p] :
    PaperLib.CategoryTheory.Functor.IsInjectiveOnArrows (chuToGenChu γ b p) :=
  (isEmbedding_chuToGenChu γ b p).isInjectiveOnArrows

/-- `chuToGenChuId γ : Chu C γ ⥤ GenChu C (𝟭 C)` is always an embedding. -/
theorem isEmbedding_chuToGenChuId (γ : C) :
    PaperLib.CategoryTheory.Functor.IsEmbedding (chuToGenChuId γ) :=
  isEmbedding_chuToGenChu γ (Γ := 𝟭 C) γ (𝟙 γ)

/-- When `p : γ ⟶ Γ.obj b` is an isomorphism and `b ⟶ b` is a subsingleton, `chuToGenChu γ b p`
is a full embedding (`Functor.IsRepresentation`). -/
theorem isRepresentation_chuToGenChu_of_subsingleton_hom (γ : C) {Γ : C ⥤ C} (b : C)
    (p : γ ⟶ Γ.obj b) [IsIso p] [Subsingleton (b ⟶ b)] :
    PaperLib.CategoryTheory.Functor.IsRepresentation (chuToGenChu γ b p) where
  toIsEmbedding := isEmbedding_chuToGenChu γ b p
  full :=
    { map_surjective := fun {A B} ψ ↦ by
        have hz : ψ.zero = 𝟙 b :=
          @Subsingleton.elim (b ⟶ b) inferInstance ψ.zero (𝟙 b)
        refine ⟨⟨ψ.plus, ψ.minus, ?_⟩, ?_⟩
        · apply (cancel_mono p).mp
          have hcomm : A.left ◁ ψ.minus ≫ A.eval ≫ p = ψ.plus ▷ B.right ≫ B.eval ≫ p := by
            simpa [hz] using ψ.comm
          simpa [Category.assoc] using hcomm
        · apply GenChu.hom_ext
          · exact hz.symm
          · rfl
          · rfl }

/-- When `b = 𝟙_ C` (the terminal object of `C`) and `p : γ ⟶ Γ.obj (𝟙_ C)` is an isomorphism,
`chuToGenChu γ (𝟙_ C) p` is a full embedding (`Functor.IsRepresentation`). -/
theorem isRepresentation_chuToGenChu_terminal (γ : C) {Γ : C ⥤ C}
    (p : γ ⟶ Γ.obj (𝟙_ C)) [IsIso p] :
    PaperLib.CategoryTheory.Functor.IsRepresentation (chuToGenChu γ (𝟙_ C) p) :=
  isRepresentation_chuToGenChu_of_subsingleton_hom γ (𝟙_ C) p

/-- **Comparison embedding theorem**: for any monomorphism `p : γ ⟶ Γ.obj b`, Barr's Chu category
`Chu C γ` embeds faithfully and injectively on arrows into the generalised Chu category
`GenChu C Γ` via a functor `F` preserving `(left, right)`, shifting evaluation by `p`, and
fixing the base at `b`. -/
theorem barrChu_embedsIn_genChu_functor (γ : C) {Γ : C ⥤ C} (b : C) (p : γ ⟶ Γ.obj b)
    [Mono p] :
    ∃ F : Chu C γ ⥤ GenChu C Γ,
      PaperLib.CategoryTheory.Functor.IsEmbedding F ∧
        PaperLib.CategoryTheory.Functor.IsInjectiveOnArrows F ∧
        (∀ A : Chu C γ, F.obj A = ⟨b, A.left, A.right, A.eval ≫ p⟩) ∧
        (∀ {A B : Chu C γ} (φ : A ⟶ B),
          HEq (F.map φ).zero (𝟙 b) ∧ HEq (F.map φ).plus φ.plus ∧ HEq (F.map φ).minus φ.minus) :=
  ⟨chuToGenChu γ b p,
    isEmbedding_chuToGenChu γ b p,
    isInjectiveOnArrows_chuToGenChu γ b p,
    fun _ ↦ rfl,
    fun _ ↦ ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩⟩

/-- Intertwining with target pushforward: `Chu.mapTarget u ⋙ chuToGenChu δ b q` coincides with
`chuToGenChu γ b (u ≫ q)`. -/
theorem mapTarget_comp_chuToGenChu {γ δ : C} (u : γ ⟶ δ) {Γ : C ⥤ C} (b : C)
    (q : δ ⟶ Γ.obj b) :
    Chu.mapTarget u ⋙ chuToGenChu δ b q = chuToGenChu γ b (u ≫ q) := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
  refine genChu_eq_of_heq (by simp) (by simp) (by simp) ?_
  simp only [Functor.comp_obj, chuToGenChu_obj_eval, Chu.mapTarget_obj_eval]
  exact heq_of_eq (Category.assoc A.eval u q)

/-- Intertwining with endofunctor pushforward: `chuToGenChu γ b p ⋙ GenChu.mapEndo η`
coincides with `chuToGenChu γ b (p ≫ η.app b)`. -/
theorem chuToGenChu_comp_mapEndo (γ : C) {Γ Δ : C ⥤ C} (η : Γ ⟶ Δ) (b : C)
    (p : γ ⟶ Γ.obj b) :
    chuToGenChu γ b p ⋙ GenChu.mapEndo η = chuToGenChu γ b (p ≫ η.app b) := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)
  refine genChu_eq_of_heq (by simp) (by simp) (by simp) ?_
  simp only [Functor.comp_obj, chuToGenChu_obj_eval, GenChu.mapEndo_obj_eval,
    chuToGenChu_obj_base]
  exact heq_of_eq (Category.assoc A.eval p (η.app b))

/-- Naturality of the comparison embedding with respect to `Chu.mapFunctor` and
`GenChu.mapFunctor` along a product-preserving functor `F : C ⥤ D`. -/
theorem chuToGenChu_comp_mapFunctor {D : Type u₁} [Category.{v₁} D] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {γ : C} {δ : D} {Γ : C ⥤ C} {Δ : D ⥤ D} (η : Γ ⋙ F ⟶ F ⋙ Δ)
    (b : C) (p : γ ⟶ Γ.obj b) (φ : F.obj γ ⟶ δ) (q : δ ⟶ Δ.obj (F.obj b))
    (hpq : F.map p ≫ η.app b = φ ≫ q) :
    chuToGenChu γ b p ⋙ GenChu.mapFunctor F η =
      Chu.mapFunctor F φ ⋙ chuToGenChu δ (F.obj b) q := by
  refine GenChu.functor_ext_heq (fun A ↦ ?_) (fun f ↦ ?_) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)
  · refine genChu_eq_of_heq (by simp) (by simp) (by simp) (heq_of_eq ?_)
    simp [hpq, Category.assoc]
  · exact heq_of_eq (by simp)

end ComparisonEmbedding

/-! ### `GenChu.id` and `GenChu.comp` algebraic `@[simp]` laws -/

section GenChuCompIdAlgebra

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {Γ : C ⥤ C}

@[simp, grind =]
theorem genChu_id_zero (A : GenChu C Γ) : (GenChu.id A).zero = 𝟙 A.base := rfl

@[simp, grind =]
theorem genChu_id_plus (A : GenChu C Γ) : (GenChu.id A).plus = 𝟙 A.left := rfl

@[simp, grind =]
theorem genChu_id_minus (A : GenChu C Γ) : (GenChu.id A).minus = 𝟙 A.right := rfl

@[simp, grind =]
theorem genChu_comp_zero {A B D : GenChu C Γ} (φ : GenChu.Hom A B) (θ : GenChu.Hom B D) :
    (GenChu.comp φ θ).zero = φ.zero ≫ θ.zero := rfl

@[simp, grind =]
theorem genChu_comp_plus {A B D : GenChu C Γ} (φ : GenChu.Hom A B) (θ : GenChu.Hom B D) :
    (GenChu.comp φ θ).plus = φ.plus ≫ θ.plus := rfl

@[simp, grind =]
theorem genChu_comp_minus {A B D : GenChu C Γ} (φ : GenChu.Hom A B) (θ : GenChu.Hom B D) :
    (GenChu.comp φ θ).minus = θ.minus ≫ φ.minus := rfl

/-- Left identity law for `GenChu.comp` and `GenChu.id`. -/
@[simp, grind =]
theorem genChu_id_comp_simp {A B : GenChu C Γ} (φ : GenChu.Hom A B) :
    GenChu.comp (GenChu.id A) φ = φ := by
  apply GenChu.Hom.ext <;> simp

/-- Right identity law for `GenChu.comp` and `GenChu.id`. -/
@[simp, grind =]
theorem genChu_comp_id_simp {A B : GenChu C Γ} (φ : GenChu.Hom A B) :
    GenChu.comp φ (GenChu.id B) = φ := by
  apply GenChu.Hom.ext <;> simp

/-- Associativity law for `GenChu.comp`. -/
@[simp, grind =]
theorem genChu_comp_id_associative_simp {A B D E : GenChu C Γ}
    (φ : GenChu.Hom A B) (θ : GenChu.Hom B D) (ψ : GenChu.Hom D E) :
    GenChu.comp (GenChu.comp φ θ) ψ = GenChu.comp φ (GenChu.comp θ ψ) := by
  apply GenChu.Hom.ext <;> simp [Category.assoc]

/-- Identification of `GenChu.id` with the categorical identity `𝟙`. -/
theorem genChu_id_eq_category_id (A : GenChu C Γ) :
    GenChu.id A = (𝟙 A : A ⟶ A) := rfl

/-- Identification of `GenChu.comp` with categorical composition `≫`. -/
theorem genChu_comp_eq_category_comp {A B D : GenChu C Γ}
    (φ : A ⟶ B) (θ : B ⟶ D) :
    GenChu.comp φ θ = (φ ≫ θ) := rfl

/-- Functorial action of `chuToGenChu` expressed directly via `GenChu.comp` and `GenChu.id`. -/
theorem chuToGenChu_map_comp_genChu (γ : C) (b : C) (p : γ ⟶ Γ.obj b)
    {A B D : Chu C γ} (φ : A ⟶ B) (θ : B ⟶ D) :
    (chuToGenChu γ b p).map (φ ≫ θ) =
      GenChu.comp ((chuToGenChu γ b p).map φ) ((chuToGenChu γ b p).map θ) := by
  apply GenChu.hom_ext <;> simp

end GenChuCompIdAlgebra

/-! ### Contravariant self-dual transpose involution on `Chu` and `GenChu` -/

section SelfDualTranspose

section BarrChuTranspose

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- Contravariant self-dual transpose functor `(Chu C γ)ᵒᵖ ⥤ Chu C γ` swapping `left` and
`right` and precomposing `eval` with the cartesian product swap `lift snd fst`. -/
@[expose] def chuTranspose (γ : C) : (Chu C γ)ᵒᵖ ⥤ Chu C γ where
  obj A :=
    ⟨A.unop.right, A.unop.left,
      CartesianMonoidalCategory.lift (snd A.unop.right A.unop.left)
          (fst A.unop.right A.unop.left) ≫
        A.unop.eval⟩
  map {A B} φ :=
    { plus := φ.unop.minus
      minus := φ.unop.plus
      comm := by
        dsimp
        have hnatL : (A.unop.right ◁ φ.unop.plus) ≫
              lift (snd A.unop.right A.unop.left) (fst A.unop.right A.unop.left) =
            lift (snd A.unop.right B.unop.left) (fst A.unop.right B.unop.left) ≫
              (φ.unop.plus ▷ A.unop.right) := by
          ext <;> simp
        have hnatR : (φ.unop.minus ▷ B.unop.left) ≫
              lift (snd B.unop.right B.unop.left) (fst B.unop.right B.unop.left) =
            lift (snd A.unop.right B.unop.left) (fst A.unop.right B.unop.left) ≫
              (B.unop.left ◁ φ.unop.minus) := by
          ext <;> simp
        rw [← Category.assoc, hnatL, Category.assoc, ← φ.unop.comm, ← Category.assoc, ← hnatR,
          Category.assoc] }
  map_id _ := by apply Chu.hom_ext <;> rfl
  map_comp _ _ := by apply Chu.hom_ext <;> rfl

@[simp, grind =]
theorem chuTranspose_obj_left (γ : C) (A : (Chu C γ)ᵒᵖ) :
    ((chuTranspose C γ).obj A).left = A.unop.right := rfl

@[simp, grind =]
theorem chuTranspose_obj_right (γ : C) (A : (Chu C γ)ᵒᵖ) :
    ((chuTranspose C γ).obj A).right = A.unop.left := rfl

@[simp, grind =]
theorem chuTranspose_obj_eval (γ : C) (A : (Chu C γ)ᵒᵖ) :
    ((chuTranspose C γ).obj A).eval =
      CartesianMonoidalCategory.lift (snd A.unop.right A.unop.left)
          (fst A.unop.right A.unop.left) ≫
        A.unop.eval := rfl

@[simp, grind =]
theorem chuTranspose_map_plus (γ : C) {A B : (Chu C γ)ᵒᵖ} (φ : A ⟶ B) :
    ((chuTranspose C γ).map φ).plus = φ.unop.minus := rfl

@[simp, grind =]
theorem chuTranspose_map_minus (γ : C) {A B : (Chu C γ)ᵒᵖ} (φ : A ⟶ B) :
    ((chuTranspose C γ).map φ).minus = φ.unop.plus := rfl

/-- Applying `chuTranspose` twice on any object `A : Chu C γ` recovers `A` identically. -/
@[simp, grind =]
theorem chuTranspose_involution_obj (γ : C) (A : Chu C γ) :
    (chuTranspose C γ).obj (Opposite.op ((chuTranspose C γ).obj (Opposite.op A))) = A := by
  cases A with
  | mk a x f =>
    simp only [chuTranspose, Chu.mk.injEq, true_and]
    refine heq_of_eq ?_
    have hswap : lift (snd a x) (fst a x) ≫ lift (snd x a) (fst x a) = 𝟙 (a ⊗ x) := by
      ext <;> simp
    rw [← Category.assoc, hswap, Category.id_comp]

/-- `chuTranspose C γ` is a strict categorical involution:
`(chuTranspose C γ).rightOp ⋙ chuTranspose C γ = 𝟭 (Chu C γ)`. -/
theorem chuTranspose_comp_self (γ : C) :
    (chuTranspose C γ).rightOp ⋙ chuTranspose C γ = 𝟭 (Chu C γ) := by
  refine Chu.functor_ext_heq (fun A ↦ chuTranspose_involution_obj C γ A)
    (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end BarrChuTranspose

section GenChuTranspose

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {Γ : C ⥤ C}

/-- Self-dual transpose of a generalised Chu space `A : GenChu C Γ`, fixing `base := A.base`,
swapping `left` and `right`, and precomposing `eval` with `lift snd fst`. -/
@[expose] def genChuTranspose (A : GenChu C Γ) : GenChu C Γ where
  base := A.base
  left := A.right
  right := A.left
  eval := CartesianMonoidalCategory.lift (snd A.right A.left) (fst A.right A.left) ≫ A.eval

@[simp, grind =]
theorem genChuTranspose_base (A : GenChu C Γ) :
    (genChuTranspose A).base = A.base := rfl

@[simp, grind =]
theorem genChuTranspose_left (A : GenChu C Γ) :
    (genChuTranspose A).left = A.right := rfl

@[simp, grind =]
theorem genChuTranspose_right (A : GenChu C Γ) :
    (genChuTranspose A).right = A.left := rfl

@[simp, grind =]
theorem genChuTranspose_eval (A : GenChu C Γ) :
    (genChuTranspose A).eval =
      CartesianMonoidalCategory.lift (snd A.right A.left) (fst A.right A.left) ≫ A.eval :=
  rfl

/-- **Self-dual transpose involution**: transposing any generalised Chu space `A : GenChu C Γ`
twice recovers `A` identically. -/
@[simp, grind =]
theorem genChu_selfDualTranspose_involution_simp (A : GenChu C Γ) :
    genChuTranspose (genChuTranspose A) = A := by
  cases A with
  | mk b a x f =>
    simp only [genChuTranspose, GenChu.mk.injEq, true_and]
    refine heq_of_eq ?_
    have hswap : lift (snd a x) (fst a x) ≫ lift (snd x a) (fst x a) = 𝟙 (a ⊗ x) := by
      ext <;> simp
    rw [← Category.assoc, hswap, Category.id_comp]

/-- Contravariant transpose of a `GenChu.Hom A B` whose base morphism `φ.zero` is invertible
(`hφ : IsIso φ.zero`), inverting `zero` and swapping `plus` and `minus`. -/
@[expose] noncomputable def genChuTransposeHom {A B : GenChu C Γ} (φ : GenChu.Hom A B)
    (hφ : IsIso φ.zero) :
    GenChu.Hom (genChuTranspose B) (genChuTranspose A) where
  zero := @inv C _ A.base B.base φ.zero hφ
  plus := φ.minus
  minus := φ.plus
  comm := by
    dsimp [genChuTranspose]
    have hnatL : (B.right ◁ φ.plus) ≫ lift (snd B.right B.left) (fst B.right B.left) =
        lift (snd B.right A.left) (fst B.right A.left) ≫ (φ.plus ▷ B.right) := by
      ext <;> simp
    have hnatR : (φ.minus ▷ A.left) ≫ lift (snd A.right A.left) (fst A.right A.left) =
        lift (snd B.right A.left) (fst B.right A.left) ≫ (A.left ◁ φ.minus) := by
      ext <;> simp
    have hinv : Γ.map φ.zero ≫ Γ.map (@inv C _ A.base B.base φ.zero hφ) = 𝟙 (Γ.obj A.base) := by
      rw [← Γ.map_comp, @IsIso.hom_inv_id _ _ _ _ φ.zero hφ, Γ.map_id]
    calc
      (B.right ◁ φ.plus) ≫
          (lift (snd B.right B.left) (fst B.right B.left) ≫ B.eval) ≫
            Γ.map (@inv C _ A.base B.base φ.zero hφ)
        = ((B.right ◁ φ.plus) ≫ lift (snd B.right B.left) (fst B.right B.left)) ≫
            B.eval ≫ Γ.map (@inv C _ A.base B.base φ.zero hφ) := by simp only [Category.assoc]
      _ = (lift (snd B.right A.left) (fst B.right A.left) ≫ (φ.plus ▷ B.right)) ≫
            B.eval ≫ Γ.map (@inv C _ A.base B.base φ.zero hφ) := by rw [hnatL]
      _ = lift (snd B.right A.left) (fst B.right A.left) ≫
            ((φ.plus ▷ B.right) ≫ B.eval) ≫ Γ.map (@inv C _ A.base B.base φ.zero hφ) := by
            simp only [Category.assoc]
      _ = lift (snd B.right A.left) (fst B.right A.left) ≫
            ((A.left ◁ φ.minus) ≫ A.eval ≫ Γ.map φ.zero) ≫
              Γ.map (@inv C _ A.base B.base φ.zero hφ) := by rw [φ.comm]
      _ = lift (snd B.right A.left) (fst B.right A.left) ≫
            (A.left ◁ φ.minus) ≫ A.eval ≫
              (Γ.map φ.zero ≫ Γ.map (@inv C _ A.base B.base φ.zero hφ)) := by
            simp only [Category.assoc]
      _ = (lift (snd B.right A.left) (fst B.right A.left) ≫ (A.left ◁ φ.minus)) ≫ A.eval := by
            rw [hinv, Category.comp_id, Category.assoc]
      _ = (φ.minus ▷ A.left) ≫
            lift (snd A.right A.left) (fst A.right A.left) ≫ A.eval := by
            rw [← hnatR, Category.assoc]

@[simp, grind =]
theorem genChuTransposeHom_zero {A B : GenChu C Γ} (φ : GenChu.Hom A B) (hφ : IsIso φ.zero) :
    (genChuTransposeHom φ hφ).zero = @inv C _ A.base B.base φ.zero hφ := rfl

@[simp, grind =]
theorem genChuTransposeHom_plus {A B : GenChu C Γ} (φ : GenChu.Hom A B) (hφ : IsIso φ.zero) :
    (genChuTransposeHom φ hφ).plus = φ.minus := rfl

@[simp, grind =]
theorem genChuTransposeHom_minus {A B : GenChu C Γ} (φ : GenChu.Hom A B) (hφ : IsIso φ.zero) :
    (genChuTransposeHom φ hφ).minus = φ.plus := rfl

/-- `IsIso` proof for `(GenChu.id A).zero`, avoiding semireducible projection mismatches. -/
theorem isIso_genChuId_zero (A : GenChu C Γ) : IsIso (GenChu.id A).zero := by
  rw [genChu_id_zero]
  infer_instance

/-- `IsIso` proof for `(GenChu.comp φ θ).zero`, avoiding semireducible projection mismatches. -/
theorem isIso_genChuComp_zero {A B D : GenChu C Γ} (φ : GenChu.Hom A B) (θ : GenChu.Hom B D)
    (hφ : IsIso φ.zero) (hθ : IsIso θ.zero) : IsIso (GenChu.comp φ θ).zero := by
  rw [genChu_comp_zero]
  exact @IsIso.comp_isIso _ _ _ _ _ φ.zero θ.zero hφ hθ

/-- `IsIso` proof for `(genChuTransposeHom φ hφ).zero`, avoiding semireducible projection
mismatches. -/
theorem isIso_genChuTransposeHom_zero {A B : GenChu C Γ} (φ : GenChu.Hom A B)
    (hφ : IsIso φ.zero) : IsIso (genChuTransposeHom φ hφ).zero := by
  rw [genChuTransposeHom_zero]
  exact @IsIso.inv_isIso _ _ _ _ φ.zero hφ

/-- `genChuTransposeHom` sends `GenChu.id A` to `GenChu.id (genChuTranspose A)`. -/
@[simp, grind =]
theorem genChuTransposeHom_id (A : GenChu C Γ) :
    genChuTransposeHom (GenChu.id A) (isIso_genChuId_zero A) = GenChu.id (genChuTranspose A) := by
  apply GenChu.Hom.ext <;> simp

/-- `genChuTransposeHom` reverses composition contravariantly for morphisms with invertible
base maps. -/
theorem genChuTransposeHom_comp {A B D : GenChu C Γ}
    (φ : GenChu.Hom A B) (θ : GenChu.Hom B D) (hφ : IsIso φ.zero) (hθ : IsIso θ.zero) :
    genChuTransposeHom (GenChu.comp φ θ) (isIso_genChuComp_zero φ θ hφ hθ) =
      GenChu.comp (genChuTransposeHom θ hθ) (genChuTransposeHom φ hφ) := by
  apply GenChu.Hom.ext <;> simp [@IsIso.inv_comp _ _ _ _ _ φ.zero θ.zero hφ hθ]

/-- The `zero` component of the double transpose of `φ` equals `φ.zero`. -/
theorem genChuTransposeHom_involution_zero {A B : GenChu C Γ} (φ : GenChu.Hom A B)
    (hφ : IsIso φ.zero) :
    (genChuTransposeHom (genChuTransposeHom φ hφ) (isIso_genChuTransposeHom_zero φ hφ)).zero =
      φ.zero :=
  @IsIso.inv_inv _ _ _ _ φ.zero hφ

/-- The `plus` component of the double transpose of `φ` equals `φ.plus`. -/
theorem genChuTransposeHom_involution_plus {A B : GenChu C Γ} (φ : GenChu.Hom A B)
    (hφ : IsIso φ.zero) :
    (genChuTransposeHom (genChuTransposeHom φ hφ) (isIso_genChuTransposeHom_zero φ hφ)).plus =
      φ.plus := rfl

/-- The `minus` component of the double transpose of `φ` equals `φ.minus`. -/
theorem genChuTransposeHom_involution_minus {A B : GenChu C Γ} (φ : GenChu.Hom A B)
    (hφ : IsIso φ.zero) :
    (genChuTransposeHom (genChuTransposeHom φ hφ) (isIso_genChuTransposeHom_zero φ hφ)).minus =
      φ.minus := rfl

/-- Double transpose of any base-invertible `GenChu.Hom` coincides with `φ` under object
transport along `genChu_selfDualTranspose_involution_simp`. -/
theorem genChuTransposeHom_involution {A B : GenChu C Γ} (φ : GenChu.Hom A B)
    (hφ : IsIso φ.zero) :
    eqToHom (genChu_selfDualTranspose_involution_simp A).symm ≫
        (genChuTransposeHom (genChuTransposeHom φ hφ) (isIso_genChuTransposeHom_zero φ hφ) :
          genChuTranspose (genChuTranspose A) ⟶ genChuTranspose (genChuTranspose B)) ≫
        eqToHom (genChu_selfDualTranspose_involution_simp B) = φ := by
  have hA0 : (eqToHom (genChu_selfDualTranspose_involution_simp A).symm :
      A ⟶ genChuTranspose (genChuTranspose A)).zero = 𝟙 A.base := by
    rw [GenChu.eqToHom_zero]
    exact eqToHom_refl A.base _
  have hB0 : (eqToHom (genChu_selfDualTranspose_involution_simp B) :
      genChuTranspose (genChuTranspose B) ⟶ B).zero = 𝟙 B.base := by
    rw [GenChu.eqToHom_zero]
    exact eqToHom_refl B.base _
  have hA1 : (eqToHom (genChu_selfDualTranspose_involution_simp A).symm :
      A ⟶ genChuTranspose (genChuTranspose A)).plus = 𝟙 A.left := by
    rw [GenChu.eqToHom_plus]
    exact eqToHom_refl A.left _
  have hB1 : (eqToHom (genChu_selfDualTranspose_involution_simp B) :
      genChuTranspose (genChuTranspose B) ⟶ B).plus = 𝟙 B.left := by
    rw [GenChu.eqToHom_plus]
    exact eqToHom_refl B.left _
  have hA2 : (eqToHom (genChu_selfDualTranspose_involution_simp A).symm :
      A ⟶ genChuTranspose (genChuTranspose A)).minus = 𝟙 A.right := by
    rw [GenChu.eqToHom_minus]
    exact eqToHom_refl A.right _
  have hB2 : (eqToHom (genChu_selfDualTranspose_involution_simp B) :
      genChuTranspose (genChuTranspose B) ⟶ B).minus = 𝟙 B.right := by
    rw [GenChu.eqToHom_minus]
    exact eqToHom_refl B.right _
  apply GenChu.hom_ext
  · rw [← genChu_comp_eq_category_comp, ← genChu_comp_eq_category_comp,
      genChu_comp_zero, genChu_comp_zero, hA0, hB0, genChuTransposeHom_involution_zero]
    dsimp only [genChuTranspose]
    simp
  · rw [← genChu_comp_eq_category_comp, ← genChu_comp_eq_category_comp,
      genChu_comp_plus, genChu_comp_plus, hA1, hB1, genChuTransposeHom_involution_plus]
    dsimp only [genChuTranspose]
    simp
  · rw [← genChu_comp_eq_category_comp, ← genChu_comp_eq_category_comp,
      genChu_comp_minus, genChu_comp_minus, hA2, hB2, genChuTransposeHom_involution_minus]
    dsimp only [genChuTranspose]
    simp

/-- `chuToGenChu` intertwines `chuTranspose` with `genChuTranspose`. -/
theorem genChuTranspose_chuToGenChu (γ : C) (b : C) (p : γ ⟶ Γ.obj b) (A : Chu C γ) :
    genChuTranspose ((chuToGenChu γ b p).obj A) =
      (chuToGenChu γ b p).obj ((chuTranspose C γ).obj (Opposite.op A)) := by
  cases A
  simp [genChuTranspose, chuToGenChu, chuTranspose, Category.assoc]

end GenChuTranspose

section PropChuTranspose

/-- On `PropChu.{u}`, transposing `A` swaps the underlying formal context relation
`chuRel A` to `Function.swap (chuRel A)`. -/
@[simp, grind =]
theorem chuRel_chuTranspose (A : PropChu.{u}) :
    chuRel ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)) =
      Function.swap (chuRel A) := by
  funext b a
  rfl

/-- The concept lattice of the transposed `Prop`-valued Chu space is order-isomorphic to the
order dual of the original concept lattice, via `Concept.swapEquiv`. -/
@[expose] def conceptChuTransposeOrderIso (A : PropChu.{u}) :
    Concept
        ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)).left
        ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)).right
        (chuRel ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A))) ≃o
      (Concept A.left A.right (chuRel A))ᵒᵈ :=
  (Concept.swapEquiv (r := chuRel A)).symm

/-- Extent projection of `conceptChuTransposeOrderIso A c` equals `c.intent`. -/
theorem conceptChuTransposeOrderIso_apply_extent (A : PropChu.{u})
    (c : Concept
        ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)).left
        ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)).right
        (chuRel ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)))) :
    (OrderDual.ofDual (conceptChuTransposeOrderIso A c)).extent = c.intent := rfl

/-- Intent projection of `conceptChuTransposeOrderIso A c` equals `c.extent`. -/
theorem conceptChuTransposeOrderIso_apply_intent (A : PropChu.{u})
    (c : Concept
        ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)).left
        ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)).right
        (chuRel ((chuTranspose (Type u) (ULift.{u} Prop)).obj (Opposite.op A)))) :
    (OrderDual.ofDual (conceptChuTransposeOrderIso A c)).intent = c.extent := rfl

end PropChuTranspose

end SelfDualTranspose

/-! ### Dedekind–MacNeille `(P, P, ≤)` Chu spaces and poset adjoint lifting -/

section DedekindMacNeilleBridge

/-- The Dedekind–MacNeille Chu space `(P, P, ≤)` associated to any preordered type `P`. -/
@[expose] def dedekindMacNeilleChu (P : Type u) [Preorder P] : PropChu.{u} :=
  chuOfContext fun x y : P ↦ x ≤ y

@[simp, grind =]
theorem dedekindMacNeilleChu_left (P : Type u) [Preorder P] :
    (dedekindMacNeilleChu P).left = P := rfl

@[simp, grind =]
theorem dedekindMacNeilleChu_right (P : Type u) [Preorder P] :
    (dedekindMacNeilleChu P).right = P := rfl

@[simp, grind =]
theorem chuRel_dedekindMacNeilleChu (P : Type u) [Preorder P] :
    chuRel (dedekindMacNeilleChu P) = (fun x y : P ↦ x ≤ y) := rfl

/-- For any partial order `P`, the Dedekind–MacNeille context `(P, P, ≤)` is clarified. -/
theorem isClarified_le_of_partialOrder (P : Type u) [PartialOrder P] :
    Concept.IsClarified (fun x y : P ↦ x ≤ y) := by
  rw [Concept.isClarified_iff, Concept.isObjectClarified_iff_forall_mem,
    Concept.isAttributeClarified_iff_forall_mem]
  refine ⟨fun g₁ g₂ h ↦ le_antisymm ((h g₂).2 le_rfl) ((h g₁).1 le_rfl),
    fun m₁ m₂ h ↦ le_antisymm ((h m₁).1 le_rfl) ((h m₂).2 le_rfl)⟩

/-- For any partial order `P`, `dedekindMacNeilleChu P` is biextensional (`IsBiextensional`). -/
theorem isBiextensional_dedekindMacNeilleChu (P : Type u) [PartialOrder P] :
    (dedekindMacNeilleChu P).IsBiextensional := by
  rw [← clarifiedContext_iff_extensionalSeparated_chu, chuRel_dedekindMacNeilleChu]
  exact isClarified_le_of_partialOrder P

/-- Canonical order embedding of a partial order `P` into its Dedekind–MacNeille completion
`Concept P P (· ≤ ·)` via `p ↦ Concept.ofObject (· ≤ ·) p`. -/
@[expose] def dedekindMacNeilleEmbedding (P : Type u) [PartialOrder P] :
    P ↪o Concept P P (· ≤ ·) where
  toFun := Concept.ofObject (fun x y : P ↦ x ≤ y)
  inj' p₁ p₂ h := by
    have h12 : Concept.ofObject (fun x y : P ↦ x ≤ y) p₁ ≤
        Concept.ofObject (fun x y : P ↦ x ≤ y) p₂ := h.le
    have h21 : Concept.ofObject (fun x y : P ↦ x ≤ y) p₂ ≤
        Concept.ofObject (fun x y : P ↦ x ≤ y) p₁ := h.symm.le
    rw [Concept.ofObjects_le_iff, Set.singleton_subset_iff, Concept.extent_ofObjects,
      mem_lowerPolar_iff] at h12 h21
    have hp12 : p₁ ≤ p₂ := h12 (by rw [mem_upperPolar_singleton])
    have hp21 : p₂ ≤ p₁ := h21 (by rw [mem_upperPolar_singleton])
    exact le_antisymm hp12 hp21
  map_rel_iff' {p₁ p₂} := by
    change Concept.ofObject (fun x y : P ↦ x ≤ y) p₁ ≤
        Concept.ofObject (fun x y : P ↦ x ≤ y) p₂ ↔ p₁ ≤ p₂
    rw [Concept.ofObjects_le_iff, Set.singleton_subset_iff, Concept.extent_ofObjects,
      mem_lowerPolar_iff]
    refine ⟨fun h ↦ h (by rw [mem_upperPolar_singleton]), fun hp y hy ↦ ?_⟩
    rw [mem_upperPolar_singleton] at hy
    exact le_trans hp hy

@[simp, grind =]
theorem dedekindMacNeilleEmbedding_apply (P : Type u) [PartialOrder P] (p : P) :
    dedekindMacNeilleEmbedding P p = Concept.ofObject (fun x y : P ↦ x ≤ y) p := rfl

/-- Any Galois connection `f ⊣ u` between preorders `P` and `Q` lifts directly to a Chu
morphism `dedekindMacNeilleChu P ⟶ dedekindMacNeilleChu Q`. -/
@[expose] def dedekindMacNeilleChuHomOfGC {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} {u : Q → P} (gc : GaloisConnection f u) :
    dedekindMacNeilleChu P ⟶ dedekindMacNeilleChu Q :=
  mkPropChuHom f u fun p q ↦ (gc p q).symm

@[grind =]
theorem dedekindMacNeilleChuHomOfGC_plus {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} {u : Q → P} (gc : GaloisConnection f u) (p : P) :
    (dedekindMacNeilleChuHomOfGC gc).plus p = f p := rfl

@[grind =]
theorem dedekindMacNeilleChuHomOfGC_minus {P Q : Type u} [Preorder P] [Preorder Q]
    {f : P → Q} {u : Q → P} (gc : GaloisConnection f u) (q : Q) :
    (dedekindMacNeilleChuHomOfGC gc).minus q = u q := rfl

/-- Conversely, every Chu morphism `φ : dedekindMacNeilleChu P ⟶ dedekindMacNeilleChu Q`
defines a Galois connection `GaloisConnection φ.plus φ.minus`. -/
theorem galoisConnection_of_dedekindMacNeilleChuHom {P Q : Type u} [Preorder P] [Preorder Q]
    (φ : dedekindMacNeilleChu P ⟶ dedekindMacNeilleChu Q) :
    GaloisConnection (show P → Q from φ.plus) (show Q → P from φ.minus) := by
  intro p q
  exact (propChu_hom_comm_iff φ p q).symm

/-- **Unique Chu lifting of supremum-preserving maps**: by
`Order.existsUnique_galoisConnection_right_of_isLUB`, any map `f : L → P` from a complete
lattice `L` into a partial order `P` preserving arbitrary suprema (`IsLUB`) lifts to a unique
Chu morphism `φ : dedekindMacNeilleChu L ⟶ dedekindMacNeilleChu P` with `φ.plus = f`. -/
theorem existsUnique_dedekindMacNeilleChuHom_of_isLUB {L P : Type u} [CompleteLattice L]
    [PartialOrder P] {f : L → P} (hf : ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) :
    ∃! φ : dedekindMacNeilleChu L ⟶ dedekindMacNeilleChu P, (φ.plus : L → P) = f := by
  obtain ⟨u, hgc, hu_uniq⟩ := Order.existsUnique_galoisConnection_right_of_isLUB hf
  refine ⟨dedekindMacNeilleChuHomOfGC hgc, rfl, fun φ hplus ↦ ?_⟩
  apply Chu.hom_ext
  · ext x
    exact congr_fun hplus x
  · have hgcφ : GaloisConnection f (φ.minus : P → L) := by
      intro x y
      rw [← hplus]
      exact galoisConnection_of_dedekindMacNeilleChuHom φ x y
    have humin : (φ.minus : P → L) = u := hu_uniq (φ.minus : P → L) hgcφ
    ext y
    exact congr_fun humin y

/-- **Dedekind–MacNeille `(P, P, ≤)` clarified Chu witness**:
1. For every partial order `(P : Type u) [PartialOrder P]`, the Dedekind–MacNeille Chu space
   `dedekindMacNeilleChu P` is biextensional and its context `(P, P, ≤)` is clarified.
2. On the incomplete poset `ℕ`, `Order.finThreeSquare : Fin 3 → ℕ` lifts uniquely via
   `Order.existsUnique_galoisConnection_right_of_isLUB` to a Chu morphism
   `φ : dedekindMacNeilleChu (Fin 3) ⟶ dedekindMacNeilleChu ℕ` whose `chuToGenChuId` image
   embeds faithfully into `GenChu Type (𝟭 Type)` and induces a concept-lattice Galois connection.
3. Negative sharpness witness: on `Fin 2` equipped with the codiscrete preorder
   (`fun _ _ ↦ True`, failing antisymmetry), the Dedekind–MacNeille Chu space fails both
   biextensionality and clarification. -/
private theorem dedekindMacNeille_chuContext_witness :
    (∀ (P : Type u) [PartialOrder P],
      (dedekindMacNeilleChu P).IsBiextensional ∧
        Concept.IsClarified (chuRel (dedekindMacNeilleChu P))) ∧
      (∃! φ : dedekindMacNeilleChu (Fin 3) ⟶ dedekindMacNeilleChu ℕ,
        (φ.plus : Fin 3 → ℕ) = Order.finThreeSquare ∧
          GaloisConnection (chuConceptLeft φ) (chuConceptRight φ)) ∧
      (let instP : Preorder (Fin 2) :=
        { le := fun _ _ ↦ True
          lt := fun _ _ ↦ False
          le_refl := fun _ ↦ trivial
          le_trans := fun _ _ _ _ _ ↦ trivial
          lt_iff_le_not_ge := fun _ _ ↦ by simp };
        ¬ (@dedekindMacNeilleChu (Fin 2) instP).IsBiextensional ∧
          ¬ Concept.IsClarified (chuRel (@dedekindMacNeilleChu (Fin 2) instP))) := by
  refine ⟨fun P _ ↦ ⟨isBiextensional_dedekindMacNeilleChu P, by
      rw [chuRel_dedekindMacNeilleChu]
      exact isClarified_le_of_partialOrder P⟩, ?_, ?_⟩
  · obtain ⟨u, hgc, _⟩ := Order.existsUnique_galoisConnection_finThreeSquare
    have hf : ∀ S : Set (Fin 3),
        IsLUB (Order.finThreeSquare '' S) (Order.finThreeSquare (sSup S)) :=
      fun S ↦ hgc.isLUB_l_image (isLUB_sSup S)
    obtain ⟨φ₀, hplus₀, huniq₀⟩ := existsUnique_dedekindMacNeilleChuHom_of_isLUB hf
    refine ⟨φ₀, ⟨hplus₀, chuMorphism_induces_conceptLattice_galoisConn φ₀⟩, fun φ ⟨hplus, _⟩ ↦
      huniq₀ φ hplus⟩
  · let instP : Preorder (Fin 2) :=
      { le := fun _ _ ↦ True
        lt := fun _ _ ↦ False
        le_refl := fun _ ↦ trivial
        le_trans := fun _ _ _ _ _ ↦ trivial
        lt_iff_le_not_ge := fun _ _ ↦ by simp }
    have hnotCl : ¬ Concept.IsClarified (chuRel (@dedekindMacNeilleChu (Fin 2) instP)) := by
      change ¬ Concept.IsClarified (fun (_ _ : Fin 2) ↦ True)
      exact Concept.not_isClarified_fin2_const
    have hnotBi : ¬ (@dedekindMacNeilleChu (Fin 2) instP).IsBiextensional := by
      rwa [← clarifiedContext_iff_extensionalSeparated_chu]
    exact ⟨hnotBi, hnotCl⟩

end DedekindMacNeilleBridge

end PaperLib.CategoryTheory.ChuConceptAdjointInterop
