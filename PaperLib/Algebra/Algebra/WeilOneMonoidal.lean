/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.WeilOne
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Symmetric Strict Monoidal Structure and Tangent Generators on `WeilOne`

This module equips `Algebra.WeilOne` with its category structure via the full embedding into
`CommSemiRingCat.{0}`, proves that `W₀` is biterminal, constructs the symmetric strict monoidal
structure via list concatenation, and defines the canonical tangent generators and identities.

## Main declarations

* `Algebra.WeilOne.toCommSemiRingCat`, `Algebra.WeilOne.instCategory`,
  `Algebra.WeilOne.embeddingFunctor`, `Algebra.WeilOne.toRingHom`, `Algebra.WeilOne.ofRingHom`,
  `Algebra.WeilOne.homRingEquiv`: category structure and equivalence with semiring homomorphisms.
* `Algebra.WeilOne.terminalFrom`, `Algebra.WeilOne.isTerminalUnit`, `Algebra.WeilOne.initialTo`,
  `Algebra.WeilOne.isInitialUnit`: biterminality of `W₀`.
* `Algebra.WeilOne.tensorObj`, `Algebra.WeilOne.tensorHom`,
  `Algebra.WeilOne.instMonoidalCategory`, `Algebra.WeilOne.inl`, `Algebra.WeilOne.inr`,
  `Algebra.WeilOne.coprodHom`, `Algebra.WeilOne.braiding`,
  `Algebra.WeilOne.instBraidedCategory`, `Algebra.WeilOne.instSymmetricCategory`: symmetric
  strict monoidal category structure.
* `Algebra.WeilOne.proj`, `Algebra.WeilOne.zero`, `Algebra.WeilOne.add`, `Algebra.WeilOne.lift`,
  `Algebra.WeilOne.symm`, `Algebra.WeilOne.mu`, `Algebra.WeilOne.projLeft`,
  `Algebra.WeilOne.projRight`, `Algebra.WeilOne.pi₀`, `Algebra.WeilOne.pi₁`,
  `Algebra.WeilOne.inlW₂`, `Algebra.WeilOne.inrW₂`: canonical tangent generators and identities.
-/

public section

namespace Algebra

namespace WeilOne

open CategoryTheory

/-- The embedding sending `X : WeilOne` to the commutative semiring `Carrier X`. -/
@[expose] noncomputable def toCommSemiRingCat (X : WeilOne) : CommSemiRingCat.{0} :=
  CommSemiRingCat.of (Carrier X)

/-- Definitional unfolding of `toCommSemiRingCat`. -/
theorem toCommSemiRingCat_def (X : WeilOne) :
    toCommSemiRingCat X = CommSemiRingCat.of (Carrier X) := by rfl

noncomputable instance instCategory : Category.{0} WeilOne :=
  inferInstanceAs <| Category (InducedCategory CommSemiRingCat.{0} toCommSemiRingCat)

/-- The fully faithful embedding functor `WeilOne ⥤ CommSemiRingCat.{0}`. -/
@[expose] noncomputable def embeddingFunctor : WeilOne ⥤ CommSemiRingCat.{0} :=
  inducedFunctor toCommSemiRingCat

/-- Definitional unfolding of `embeddingFunctor`. -/
theorem embeddingFunctor_def : embeddingFunctor = inducedFunctor toCommSemiRingCat := by rfl

/-- Underlying semiring homomorphism of a morphism in `WeilOne`. -/
noncomputable def toRingHom {X Y : WeilOne} (f : X ⟶ Y) : Carrier X →+* Carrier Y :=
  (InducedCategory.homEquiv (F := toCommSemiRingCat) f).hom

/-- Definitional unfolding of `toRingHom`. -/
theorem toRingHom_def {X Y : WeilOne} (f : X ⟶ Y) :
    toRingHom f = (InducedCategory.homEquiv (F := toCommSemiRingCat) f).hom := by rfl

/-- Morphism in `WeilOne` corresponding to a semiring homomorphism `Carrier X →+* Carrier Y`. -/
noncomputable def ofRingHom {X Y : WeilOne} (f : Carrier X →+* Carrier Y) : X ⟶ Y :=
  InducedCategory.homMk (F := toCommSemiRingCat) (CommSemiRingCat.ofHom f)

/-- Definitional unfolding of `ofRingHom`. -/
theorem ofRingHom_def {X Y : WeilOne} (f : Carrier X →+* Carrier Y) :
    ofRingHom f = InducedCategory.homMk (F := toCommSemiRingCat) (CommSemiRingCat.ofHom f) := by
  rfl

/-- Equivalence between `WeilOne` morphisms `X ⟶ Y` and semiring homomorphisms. -/
noncomputable def homRingEquiv (X Y : WeilOne) : (X ⟶ Y) ≃ (Carrier X →+* Carrier Y) :=
  ⟨toRingHom, ofRingHom, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward application of `homRingEquiv` equals `toRingHom`. -/
@[simp] theorem homRingEquiv_apply {X Y : WeilOne} (f : X ⟶ Y) :
    homRingEquiv X Y f = toRingHom f := by rfl

/-- Inverse application of `homRingEquiv` equals `ofRingHom`. -/
@[simp] theorem homRingEquiv_symm_apply {X Y : WeilOne} (f : Carrier X →+* Carrier Y) :
    (homRingEquiv X Y).symm f = ofRingHom f := by rfl

/-- `toRingHom` cancels `ofRingHom`. -/
@[simp] theorem toRingHom_ofRingHom {X Y : WeilOne} (f : Carrier X →+* Carrier Y) :
    toRingHom (ofRingHom f) = f := by rfl

/-- `ofRingHom` cancels `toRingHom`. -/
@[simp] theorem ofRingHom_toRingHom {X Y : WeilOne} (f : X ⟶ Y) :
    ofRingHom (toRingHom f) = f := by rfl

/-- Definitional unfolding of `homRingEquiv`. -/
theorem homRingEquiv_def (X Y : WeilOne) :
    homRingEquiv X Y =
      ⟨toRingHom, ofRingHom, ofRingHom_toRingHom, toRingHom_ofRingHom⟩ := by rfl

/-- `toRingHom` sends identity morphisms to identity ring homomorphisms. -/
@[simp] theorem toRingHom_id (X : WeilOne) : toRingHom (𝟙 X) = RingHom.id (Carrier X) := by rfl

/-- `toRingHom` preserves composition. -/
@[simp] theorem toRingHom_comp {X Y Z : WeilOne} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toRingHom (f ≫ g) = (toRingHom g).comp (toRingHom f) := by rfl

/-- `ofRingHom` sends identity ring homomorphisms to identity morphisms. -/
@[simp] theorem ofRingHom_id (X : WeilOne) : ofRingHom (RingHom.id (Carrier X)) = 𝟙 X := by rfl

/-- `ofRingHom` preserves composition. -/
@[simp] theorem ofRingHom_comp {X Y Z : WeilOne} (f : Carrier X →+* Carrier Y)
    (g : Carrier Y →+* Carrier Z) : ofRingHom (g.comp f) = ofRingHom f ≫ ofRingHom g := by rfl

/-- Extensionality for morphisms in `WeilOne` via `toRingHom`. -/
@[ext] theorem hom_ext {X Y : WeilOne} {f g : X ⟶ Y} (h : toRingHom f = toRingHom g) : f = g :=
  (homRingEquiv X Y).injective h

/-- Extensionality for morphisms `X ⟶ Y` on generators `var X i j`. -/
theorem hom_ext_var {X Y : WeilOne} {f g : X ⟶ Y}
    (h : ∀ i j, toRingHom f (var X i j) = toRingHom g (var X i j)) : f = g :=
  hom_ext (ringHom_ext h)

/-- Extensionality for morphisms `Wₙ k ⟶ Y` on generators `varWn j`. -/
theorem hom_ext_wn {k : ℕ} {Y : WeilOne} {f g : Wₙ k ⟶ Y}
    (h : ∀ j : Fin k, toRingHom f (varWn j) = toRingHom g (varWn j)) : f = g :=
  hom_ext (ringHom_ext_wn h)

/-- Object action of `embeddingFunctor`. -/
@[simp] theorem embeddingFunctor_obj (X : WeilOne) :
    embeddingFunctor.obj X = CommSemiRingCat.of (Carrier X) := by rfl

/-- Morphism action of `embeddingFunctor`. -/
@[simp] theorem embeddingFunctor_map {X Y : WeilOne} (f : X ⟶ Y) :
    embeddingFunctor.map f = CommSemiRingCat.ofHom (toRingHom f) := by
  rw [toRingHom_def]; cases f; rfl

/-- Every element of `Carrier W₀` is a natural number cast. -/
theorem carrier_w0_eq_nat (a : Carrier W₀) :
    a = ((coeff W₀ a (Monomial.one W₀) : ℕ) : Carrier W₀) := by
  apply carrier_ext; intro m
  obtain rfl : m = Monomial.one W₀ := DFunLike.ext _ _ fun i ↦ Fin.elim0 i; simp

/-- The canonical morphism from any `X : WeilOne` to the terminal unit object `W₀`. -/
noncomputable def terminalFrom (X : WeilOne) : X ⟶ W₀ :=
  ofRingHom (liftRingHom (fun _ _ ↦ 0) (fun _ _ _ ↦ mul_zero 0))

/-- Definitional unfolding of `terminalFrom`. -/
theorem terminalFrom_def (X : WeilOne) :
    terminalFrom X = ofRingHom (liftRingHom (fun _ _ ↦ 0) (fun _ _ _ ↦ mul_zero 0)) := by rfl

/-- `terminalFrom X` vanishes on every generator `var X i j`. -/
@[simp] theorem toRingHom_terminalFrom_var (X : WeilOne) (i : Fin X.dims.length)
    (j : Fin X.dims[i]) : toRingHom (terminalFrom X) (var X i j) = 0 := by
  rw [terminalFrom_def, toRingHom_ofRingHom, liftRingHom_var]

/-- `terminalFrom (Wₙ k)` vanishes on every generator `varWn j`. -/
@[simp] theorem toRingHom_terminalFrom_varWn {k : ℕ} (j : Fin k) :
    toRingHom (terminalFrom (Wₙ k)) (varWn j) = 0 := by
  cases k with | zero => exact Fin.elim0 j | succ k' =>
    rw [varWn_def, Monomial.wnVar_succ, ← var_def, toRingHom_terminalFrom_var]

/-- Action of `terminalFrom X` on a single monomial term. -/
@[simp] theorem toRingHom_terminalFrom_single (X : WeilOne) (m : Monomial X) (c : ℕ) :
    toRingHom (terminalFrom X) (single X m c) =
      if m = Monomial.one X then (c : Carrier W₀) else 0 := by
  rw [terminalFrom_def, toRingHom_ofRingHom, liftRingHom_single]
  by_cases hm : m = Monomial.one X
  · subst hm; simp [nsmul_eq_mul]
  · have hpos : 0 < (Finset.univ.filter fun i : Fin X.dims.length ↦ (m i).isSome).card := by
      rw [← Monomial.weight_def]; exact Monomial.weight_pos_of_ne_one hm
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
    have heval : evalMonomial (fun _ _ ↦ (0 : Carrier W₀)) m = 0 := by
      rw [evalMonomial_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hj])
    rw [heval, smul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]

/-- The object `W₀` (representing `ℕ`) is terminal in `WeilOne`. -/
noncomputable def isTerminalUnit : Limits.IsTerminal W₀ :=
  Limits.IsTerminal.ofUniqueHom terminalFrom fun X f ↦ by
    apply hom_ext_var; intro i j; rw [toRingHom_terminalFrom_var]
    have hsq : toRingHom f (var X i j) * toRingHom f (var X i j) = 0 := by
      rw [← map_mul, var_mul_var_same, map_zero]
    rw [carrier_w0_eq_nat (toRingHom f (var X i j))] at hsq ⊢
    have hcoeff := congrArg (fun u ↦ coeff W₀ u (Monomial.one W₀)) hsq
    rw [← Nat.cast_mul, coeff_natCast, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), coeff_zero]
      at hcoeff
    rw [mul_self_eq_zero.mp hcoeff, Nat.cast_zero]

/-- `terminalFrom` agrees with the unique morphism to `W₀` from `isTerminalUnit`. -/
@[simp] theorem isTerminalUnit_from (X : WeilOne) :
    isTerminalUnit.from X = terminalFrom X := by rfl

/-- The canonical morphism from the initial unit object `W₀` to any `X : WeilOne`. -/
noncomputable def initialTo (X : WeilOne) : W₀ ⟶ X :=
  ofRingHom (liftRingHom (X := W₀) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))

/-- Definitional unfolding of `initialTo`. -/
theorem initialTo_def (X : WeilOne) :
    initialTo X =
      ofRingHom (liftRingHom (X := W₀) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)) := by rfl

/-- `initialTo X` preserves natural number casts. -/
theorem toRingHom_initialTo_natCast (X : WeilOne) (n : ℕ) :
    toRingHom (initialTo X) (n : Carrier W₀) = (n : Carrier X) := by rw [map_natCast]

/-- The object `W₀` (representing `ℕ`) is initial in `WeilOne`. -/
noncomputable def isInitialUnit : Limits.IsInitial W₀ :=
  Limits.IsInitial.ofUniqueHom initialTo fun _ _ ↦ hom_ext_var fun i ↦ Fin.elim0 i

/-- `initialTo` agrees with the unique morphism from `W₀` in `isInitialUnit`. -/
@[simp] theorem isInitialUnit_to (X : WeilOne) : isInitialUnit.to X = initialTo X := by rfl

/-- Composition with `terminalFrom` collapses to `terminalFrom`. -/
@[simp] theorem terminalFrom_comp {X Y : WeilOne} (f : X ⟶ Y) :
    f ≫ terminalFrom Y = terminalFrom X := isTerminalUnit.hom_ext _ _

/-- Precomposition of `initialTo` collapses to `initialTo`. -/
@[simp] theorem comp_initialTo {X Y : WeilOne} (f : X ⟶ Y) :
    initialTo X ≫ f = initialTo Y := isInitialUnit.hom_ext _ _

open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

/-- Strict tensor product of objects in `WeilOne`, given by list concatenation. -/
abbrev tensorObj (X Y : WeilOne) : WeilOne := ⟨X.dims ++ Y.dims⟩

/-- Definitional unfolding of `tensorObj`. -/
theorem tensorObj_def (X Y : WeilOne) : tensorObj X Y = ⟨X.dims ++ Y.dims⟩ := by rfl

/-- Tensor product of morphisms in `WeilOne`. -/
noncomputable def tensorHom {X₁ Y₁ X₂ Y₂ : WeilOne} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  let inlY : Y₁ ⟶ tensorObj Y₁ Y₂ := ofRingHom <| liftRingHom
    (fun i j ↦ var (tensorObj Y₁ Y₂)
      ⟨i.1, by simp only [List.length_append]; exact Nat.lt_add_right Y₂.dims.length i.isLt⟩
      (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt).symm) j))
    (fun _ _ _ ↦ var_mul_var_same _ _ _ _)
  let inrY : Y₂ ⟶ tensorObj Y₁ Y₂ := ofRingHom <| liftRingHom
    (fun k j ↦ var (tensorObj Y₁ Y₂)
      ⟨Y₁.dims.length + k.1, by
        simp only [List.length_append]; exact Nat.add_lt_add_left k.isLt Y₁.dims.length⟩
      (Fin.cast (congrArg PNat.val (by simp [List.getElem_append_right])) j))
    (fun _ _ _ ↦ var_mul_var_same _ _ _ _)
  let g₁ := toRingHom (f ≫ inlY)
  let g₂ := toRingHom (g ≫ inrY)
  ofRingHom <| liftRingHom (X := tensorObj X₁ X₂)
    (fun k j ↦
      if h : k.1 < X₁.dims.length then
        g₁ (var X₁ ⟨k.1, h⟩
          (Fin.cast (congrArg PNat.val (List.getElem_append_left h)) j))
      else
        g₂ (var X₂ ⟨k.1 - X₁.dims.length, by
          have := k.isLt; simp only [List.length_append] at this; omega⟩
          (Fin.cast (congrArg PNat.val
            (List.getElem_append_right (Nat.le_of_not_lt h))) j)))
    (fun _ _ _ ↦ by split_ifs <;> rw [← map_mul, var_mul_var_same, map_zero])

/-- Left whiskering in `WeilOne`. -/
noncomputable def whiskerLeft (X : WeilOne) {Y₁ Y₂ : WeilOne} (g : Y₁ ⟶ Y₂) :
    tensorObj X Y₁ ⟶ tensorObj X Y₂ := tensorHom (𝟙 X) g

/-- Definitional unfolding of `whiskerLeft`. -/
theorem whiskerLeft_def (X : WeilOne) {Y₁ Y₂ : WeilOne} (g : Y₁ ⟶ Y₂) :
    whiskerLeft X g = tensorHom (𝟙 X) g := by rfl

/-- Right whiskering in `WeilOne`. -/
noncomputable def whiskerRight {X₁ X₂ : WeilOne} (f : X₁ ⟶ X₂) (Y : WeilOne) :
    tensorObj X₁ Y ⟶ tensorObj X₂ Y := tensorHom f (𝟙 Y)

/-- Definitional unfolding of `whiskerRight`. -/
theorem whiskerRight_def {X₁ X₂ : WeilOne} (f : X₁ ⟶ X₂) (Y : WeilOne) :
    whiskerRight f Y = tensorHom f (𝟙 Y) := by rfl

/-- Associator isomorphism for strict list concatenation on `WeilOne`. -/
noncomputable def associator (X Y Z : WeilOne) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  eqToIso (WeilOne.ext (List.append_assoc _ _ _))

/-- Definitional unfolding of `associator`. -/
theorem associator_def (X Y Z : WeilOne) :
    associator X Y Z = eqToIso (WeilOne.ext (List.append_assoc _ _ _)) := by rfl

/-- Left unitor isomorphism for `W₀ = ⟨[]⟩` in `WeilOne`. -/
noncomputable def leftUnitor (X : WeilOne) : tensorObj W₀ X ≅ X := Iso.refl X

/-- Definitional unfolding of `leftUnitor`. -/
theorem leftUnitor_def (X : WeilOne) : leftUnitor X = Iso.refl X := by rfl

/-- Right unitor isomorphism for `W₀ = ⟨[]⟩` in `WeilOne`. -/
noncomputable def rightUnitor (X : WeilOne) : tensorObj X W₀ ≅ X :=
  eqToIso (WeilOne.ext (List.append_nil _))

/-- Definitional unfolding of `rightUnitor`. -/
theorem rightUnitor_def (X : WeilOne) :
    rightUnitor X = eqToIso (WeilOne.ext (List.append_nil _)) := by rfl

@[reducible]
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct WeilOne where
  tensorObj := tensorObj
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  tensorHom := tensorHom
  tensorUnit := W₀
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

scoped instance instNeZeroTensorLeft (X Y : WeilOne) [NeZero X.dims.length] :
    NeZero (X ⊗ Y).dims.length := ⟨by change (X.dims ++ Y.dims).length ≠ 0; simp [NeZero.ne]⟩

scoped instance instNeZeroTensorRight (X Y : WeilOne) [NeZero Y.dims.length] :
    NeZero (X ⊗ Y).dims.length := ⟨by change (X.dims ++ Y.dims).length ≠ 0; simp [NeZero.ne]⟩

/-- Block dimensions of a tensor product concatenate component dimensions. -/
@[simp] theorem tensorObj_dims (X Y : WeilOne) : (X ⊗ Y).dims = X.dims ++ Y.dims := by rfl

private lemma tensorUnit_dims : (𝟙_ WeilOne).dims = [] := by rfl

/-- The monoidal unit of `WeilOne` is `W₀`. -/
theorem tensorUnit_eq : (𝟙_ WeilOne) = W₀ := by rfl

/-- The left unitor in `WeilOne` is strictly the identity morphism. -/
theorem leftUnitor_hom_eq (X : WeilOne) : (λ_ X).hom = 𝟙 X := by rfl

/-- Left coprojection `X ⟶ (X ⊗ Y)` in `WeilOne`. -/
noncomputable def inl (X Y : WeilOne) : X ⟶ (X ⊗ Y) :=
  ofRingHom <| liftRingHom
    (fun i j ↦ var (X ⊗ Y)
      ⟨i.1, by simp only [tensorObj_dims, List.length_append]; exact Nat.lt_add_right _ i.isLt⟩
      (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt).symm) j))
    (fun _ _ _ ↦ var_mul_var_same _ _ _ _)

/-- Definitional unfolding of `inl`. -/
theorem inl_def (X Y : WeilOne) :
    inl X Y = ofRingHom (liftRingHom
      (fun i j ↦ var (X ⊗ Y)
        ⟨i.1, by simp only [tensorObj_dims, List.length_append]; exact Nat.lt_add_right _ i.isLt⟩
        (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt).symm) j))
      (fun _ _ _ ↦ var_mul_var_same _ _ _ _)) := by rfl

/-- Right coprojection `Y ⟶ (X ⊗ Y)` in `WeilOne`. -/
noncomputable def inr (X Y : WeilOne) : Y ⟶ (X ⊗ Y) :=
  ofRingHom <| liftRingHom
    (fun k j ↦ var (X ⊗ Y)
      ⟨X.dims.length + k.1, by
        simp only [tensorObj_dims, List.length_append]; exact Nat.add_lt_add_left k.isLt _⟩
      (Fin.cast (congrArg PNat.val (by
        change Y.dims[k.1] = (X.dims ++ Y.dims)[X.dims.length + k.1]; simp)) j))
    (fun _ _ _ ↦ var_mul_var_same _ _ _ _)

/-- Definitional unfolding of `inr`. -/
theorem inr_def (X Y : WeilOne) :
    inr X Y = ofRingHom (liftRingHom
      (fun k j ↦ var (X ⊗ Y)
        ⟨X.dims.length + k.1, by
          simp only [tensorObj_dims, List.length_append]; exact Nat.add_lt_add_left k.isLt _⟩
        (Fin.cast (congrArg PNat.val (by
          change Y.dims[k.1] = (X.dims ++ Y.dims)[X.dims.length + k.1]; simp)) j))
      (fun _ _ _ ↦ var_mul_var_same _ _ _ _)) := by rfl

/-- Universal coproduct pairing of ring homomorphisms out of `Carrier (X ⊗ Y)`. -/
noncomputable def coprodHom {X Y : WeilOne} {R : Type*} [CommSemiring R]
    (g₁ : Carrier X →+* R) (g₂ : Carrier Y →+* R) : Carrier (X ⊗ Y) →+* R :=
  liftRingHom (X := X ⊗ Y)
    (fun k j ↦
      if h : k.1 < X.dims.length then
        g₁ (var X ⟨k.1, h⟩ (Fin.cast (congrArg PNat.val (by
          change (X.dims ++ Y.dims)[k.1] = X.dims[k.1]
          exact List.getElem_append_left h)) j))
      else
        have hk' : k.1 - X.dims.length < Y.dims.length := by
          have := k.isLt; simp only [tensorObj_dims, List.length_append] at this; omega
        g₂ (var Y ⟨k.1 - X.dims.length, hk'⟩ (Fin.cast (congrArg PNat.val (by
          change (X.dims ++ Y.dims)[k.1] = Y.dims[k.1 - X.dims.length]
          exact List.getElem_append_right (Nat.le_of_not_lt h))) j)))
    (fun _ _ _ ↦ by split_ifs <;> rw [← map_mul, var_mul_var_same, map_zero])

/-- Definitional unfolding of `coprodHom`. -/
theorem coprodHom_def {X Y : WeilOne} {R : Type*} [CommSemiring R]
    (g₁ : Carrier X →+* R) (g₂ : Carrier Y →+* R) :
    coprodHom g₁ g₂ = liftRingHom (X := X ⊗ Y)
      (fun k j ↦
        if h : k.1 < X.dims.length then
          g₁ (var X ⟨k.1, h⟩ (Fin.cast (congrArg PNat.val (by
            change (X.dims ++ Y.dims)[k.1] = X.dims[k.1]
            exact List.getElem_append_left h)) j))
        else
          have hk' : k.1 - X.dims.length < Y.dims.length := by
            have := k.isLt; simp only [tensorObj_dims, List.length_append] at this; omega
          g₂ (var Y ⟨k.1 - X.dims.length, hk'⟩ (Fin.cast (congrArg PNat.val (by
            change (X.dims ++ Y.dims)[k.1] = Y.dims[k.1 - X.dims.length]
            exact List.getElem_append_right (Nat.le_of_not_lt h))) j)))
      (fun _ _ _ ↦ by split_ifs <;> rw [← map_mul, var_mul_var_same, map_zero]) := by rfl

/-- Characterization of tensor product of morphisms via `coprodHom`. -/
theorem tensorHom_def {X₁ Y₁ X₂ Y₂ : WeilOne} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) = ofRingHom (coprodHom (toRingHom (f ≫ inl Y₁ Y₂)) (toRingHom (g ≫ inr Y₁ Y₂))) :=
  by rfl

/-- Image of a generator `var X i j` under `inl X Y`. -/
@[simp] theorem toRingHom_inl_var (X Y : WeilOne) (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    toRingHom (inl X Y) (var X i j) = var (X ⊗ Y)
      ⟨i.1, by rw [tensorObj_dims, List.length_append]; exact Nat.lt_add_right _ i.isLt⟩
      (Fin.cast (congrArg PNat.val (by
        change X.dims[i.1] = (X.dims ++ Y.dims)[i.1]
        exact (List.getElem_append_left i.isLt).symm)) j) := by
  rw [inl_def, toRingHom_ofRingHom, liftRingHom_var]

/-- Image of a generator `var Y k j` under `inr X Y`. -/
@[simp] theorem toRingHom_inr_var (X Y : WeilOne) (k : Fin Y.dims.length) (j : Fin Y.dims[k]) :
    toRingHom (inr X Y) (var Y k j) = var (X ⊗ Y)
      ⟨X.dims.length + k.1, by
        rw [tensorObj_dims, List.length_append]; exact Nat.add_lt_add_left k.isLt _⟩
      (Fin.cast (congrArg PNat.val (by
        change Y.dims[k.1] = (X.dims ++ Y.dims)[X.dims.length + k.1]; simp)) j) := by
  rw [inr_def, toRingHom_ofRingHom, liftRingHom_var]

/-- `coprodHom g₁ g₂` restricts along `inl X Y` to `g₁`. -/
@[simp] theorem coprodHom_comp_inl {X Y : WeilOne} {R : Type*} [CommSemiring R]
    (g₁ : Carrier X →+* R) (g₂ : Carrier Y →+* R) :
    (coprodHom g₁ g₂).comp (toRingHom (inl X Y)) = g₁ := by
  apply ringHom_ext; intro i j
  rw [RingHom.comp_apply, toRingHom_inl_var, coprodHom_def]
  change liftRingHom (X := X ⊗ Y) _ _ (var (X ⊗ Y) _ _) = g₁ (var X i j)
  rw [liftRingHom_var]; split_ifs with h
  · exact congrArg g₁ (var_congr (Fin.ext rfl) rfl)
  · exact absurd i.isLt h

/-- `coprodHom g₁ g₂` restricts along `inr X Y` to `g₂`. -/
@[simp] theorem coprodHom_comp_inr {X Y : WeilOne} {R : Type*} [CommSemiring R]
    (g₁ : Carrier X →+* R) (g₂ : Carrier Y →+* R) :
    (coprodHom g₁ g₂).comp (toRingHom (inr X Y)) = g₂ := by
  apply ringHom_ext; intro k j
  rw [RingHom.comp_apply, toRingHom_inr_var, coprodHom_def]
  change liftRingHom (X := X ⊗ Y) _ _ (var (X ⊗ Y) _ _) = g₂ (var Y k j)
  rw [liftRingHom_var]; split_ifs with h
  · exact absurd h (by dsimp; omega)
  · exact congrArg g₂ (var_congr (Fin.ext (by simp)) rfl)

/-- Extensionality for morphisms out of `X ⊗ Y` along `inl` and `inr`. -/
theorem tensor_hom_ext {X Y Z : WeilOne} {h₁ h₂ : (X ⊗ Y) ⟶ Z}
    (hl : inl X Y ≫ h₁ = inl X Y ≫ h₂) (hr : inr X Y ≫ h₁ = inr X Y ≫ h₂) : h₁ = h₂ := by
  apply hom_ext_var; intro k j
  by_cases h : k.1 < X.dims.length
  · have hvar : var (X ⊗ Y) k j = toRingHom (inl X Y) (var X ⟨k.1, h⟩ (Fin.cast
        (congrArg PNat.val (by
          change (X.dims ++ Y.dims)[k.1] = X.dims[k.1]
          exact List.getElem_append_left h)) j)) := by
      rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl
    rw [hvar]; simpa only [toRingHom_comp, RingHom.comp_apply] using
      congrArg (fun f ↦ toRingHom f (var X ⟨k.1, h⟩ _)) hl
  · have hk : k.1 - X.dims.length < Y.dims.length := by
      have hk' : k.1 < X.dims.length + Y.dims.length := by
        simpa only [tensorObj_dims, List.length_append] using k.isLt
      omega
    have hvar : var (X ⊗ Y) k j = toRingHom (inr X Y) (var Y ⟨k.1 - X.dims.length, hk⟩
        (Fin.cast (congrArg PNat.val (by
          change (X.dims ++ Y.dims)[k.1] = Y.dims[k.1 - X.dims.length]
          exact List.getElem_append_right (Nat.le_of_not_lt h))) j)) := by
      rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by dsimp; omega)) rfl
    rw [hvar]; simpa only [toRingHom_comp, RingHom.comp_apply] using
      congrArg (fun f ↦ toRingHom f (var Y ⟨k.1 - X.dims.length, hk⟩ _)) hr

/-- Naturality of `inl` under tensor product of morphisms. -/
@[reassoc (attr := simp)] theorem inl_tensorHom {X₁ Y₁ X₂ Y₂ : WeilOne}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : inl X₁ X₂ ≫ (f ⊗ₘ g) = f ≫ inl Y₁ Y₂ :=
  hom_ext (by rw [toRingHom_comp, tensorHom_def, toRingHom_ofRingHom, coprodHom_comp_inl,
    toRingHom_comp])

/-- Naturality of `inr` under tensor product of morphisms. -/
@[reassoc (attr := simp)] theorem inr_tensorHom {X₁ Y₁ X₂ Y₂ : WeilOne}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : inr X₁ X₂ ≫ (f ⊗ₘ g) = g ≫ inr Y₁ Y₂ :=
  hom_ext (by rw [toRingHom_comp, tensorHom_def, toRingHom_ofRingHom, coprodHom_comp_inr,
    toRingHom_comp])

/-- Naturality of `inl` under left whiskering. -/
@[reassoc (attr := simp)] theorem inl_whiskerLeft (X : WeilOne) {Y₁ Y₂ : WeilOne} (g : Y₁ ⟶ Y₂) :
    inl X Y₁ ≫ (X ◁ g) = inl X Y₂ := by
  change inl X Y₁ ≫ (𝟙 X ⊗ₘ g) = inl X Y₂; rw [inl_tensorHom, Category.id_comp]

/-- Naturality of `inr` under left whiskering. -/
@[reassoc (attr := simp)] theorem inr_whiskerLeft (X : WeilOne) {Y₁ Y₂ : WeilOne} (g : Y₁ ⟶ Y₂) :
    inr X Y₁ ≫ (X ◁ g) = g ≫ inr X Y₂ := by
  change inr X Y₁ ≫ (𝟙 X ⊗ₘ g) = g ≫ inr X Y₂; exact inr_tensorHom (𝟙 X) g

/-- Naturality of `inl` under right whiskering. -/
@[reassoc (attr := simp)] theorem inl_whiskerRight {X₁ X₂ : WeilOne} (f : X₁ ⟶ X₂) (Y : WeilOne) :
    inl X₁ Y ≫ (f ▷ Y) = f ≫ inl X₂ Y := by
  change inl X₁ Y ≫ (f ⊗ₘ 𝟙 Y) = f ≫ inl X₂ Y; exact inl_tensorHom f (𝟙 Y)

/-- Naturality of `inr` under right whiskering. -/
@[reassoc (attr := simp)] theorem inr_whiskerRight {X₁ X₂ : WeilOne} (f : X₁ ⟶ X₂) (Y : WeilOne) :
    inr X₁ Y ≫ (f ▷ Y) = inr X₂ Y := by
  change inr X₁ Y ≫ (f ⊗ₘ 𝟙 Y) = inr X₂ Y; rw [inr_tensorHom, Category.id_comp]

private lemma toRingHom_eqToHom_var {X Y : WeilOne} (h : X = Y)
    (i : Fin X.dims.length) (j : Fin X.dims[i]) :
    toRingHom (eqToHom h) (var X i j) =
      var Y ⟨i.1, by rw [← h]; exact i.isLt⟩ (Fin.cast (by subst h; rfl) j) := by subst h; simp

@[reassoc (attr := simp)] private lemma inl_inl_associator (X Y Z : WeilOne) :
    inl X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  have hα : (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) := by rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, hα]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext rfl) rfl

@[reassoc (attr := simp)] private lemma inr_inl_associator (X Y Z : WeilOne) :
    inr X Y ≫ inl (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inl Y Z ≫ inr X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  have hα : (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) := by rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inr_var, toRingHom_inl_var, hα]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext (by simp)) rfl

@[reassoc (attr := simp)] private lemma inr_associator (X Y Z : WeilOne) :
    inr (X ⊗ Y) Z ≫ (α_ X Y Z).hom = inr Y Z ≫ inr X (Y ⊗ Z) := by
  apply hom_ext_var; intro i j
  have hα : (α_ X Y Z).hom = eqToHom (WeilOne.ext (List.append_assoc _ _ _)) := by rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inr_var, hα]
  change toRingHom (eqToHom _) (var ((X ⊗ Y) ⊗ Z) _ _) = _
  rw [toRingHom_eqToHom_var]
  exact var_congr (Fin.ext (by simp only [tensorObj_dims, List.length_append]; omega)) rfl

@[reassoc (attr := simp)] private lemma inl_inv_associator (X Y Z : WeilOne) :
    inl X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inl X Y ≫ inl (X ⊗ Y) Z := by
  rw [← inl_inl_associator X Y Z, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

@[reassoc (attr := simp)] private lemma inl_inr_inv_associator (X Y Z : WeilOne) :
    inl Y Z ≫ inr X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inr X Y ≫ inl (X ⊗ Y) Z := by
  rw [← Category.assoc, ← inr_inl_associator X Y Z, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

@[reassoc (attr := simp)] private lemma inr_inr_inv_associator (X Y Z : WeilOne) :
    inr Y Z ≫ inr X (Y ⊗ Z) ≫ (α_ X Y Z).inv = inr (X ⊗ Y) Z := by
  rw [← Category.assoc, ← inr_associator X Y Z, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc (attr := simp)] private lemma inl_rightUnitor (X : WeilOne) :
    inl X (𝟙_ WeilOne) ≫ (ρ_ X).hom = 𝟙 X := by
  apply hom_ext_var; intro i j
  have hρ : (ρ_ X).hom = eqToHom (WeilOne.ext (List.append_nil _)) := by rfl
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, toRingHom_id,
    RingHom.id_apply, hρ]
  change toRingHom (eqToHom _) (var (X ⊗ 𝟙_ WeilOne) _ _) = _
  rw [toRingHom_eqToHom_var]; exact var_congr (Fin.ext rfl) rfl

/-- The right coprojection out of `𝟙_ WeilOne ⊗ X` is the identity on `X`. -/
@[reassoc] theorem inr_unit_left (X : WeilOne) : inr (𝟙_ WeilOne) X = 𝟙 X := by
  apply hom_ext_var; intro i j; simp only [toRingHom_inr_var, toRingHom_id, RingHom.id_apply]
  exact var_congr (Fin.ext (by simp [tensorUnit_dims])) rfl

noncomputable instance instMonoidalCategory : MonoidalCategory WeilOne where
  tensorHom_def f g := by apply tensor_hom_ext <;> simp
  id_tensorHom_id _ _ := by apply tensor_hom_ext <;> simp
  tensorHom_comp_tensorHom _ _ _ _ := by apply tensor_hom_ext <;> simp
  whiskerLeft_id _ _ := by apply tensor_hom_ext <;> simp
  id_whiskerRight _ _ := by apply tensor_hom_ext <;> simp
  associator_naturality _ _ _ := by
    apply tensor_hom_ext <;> [apply tensor_hom_ext; skip] <;> simp
  leftUnitor_naturality {X Y} f := by
    rw [leftUnitor_hom_eq, leftUnitor_hom_eq]
    apply tensor_hom_ext
    · exact isInitialUnit.hom_ext _ _
    · have hX : inr (𝟙_ WeilOne) X = 𝟙 X := inr_unit_left X
      have hY : inr (𝟙_ WeilOne) Y = 𝟙 Y := inr_unit_left Y
      rw [← Category.assoc, inr_whiskerLeft, hX, hY]
      change f ≫ 𝟙 Y = 𝟙 X ≫ f; rw [Category.comp_id, Category.id_comp]
  rightUnitor_naturality _ := by
    apply tensor_hom_ext <;> [simp; exact isInitialUnit.hom_ext _ _]
  pentagon _ _ _ _ := by
    apply tensor_hom_ext <;>
      [apply tensor_hom_ext <;> [apply tensor_hom_ext; skip]; skip] <;> simp
  triangle _ _ := by
    rw [leftUnitor_hom_eq]; apply tensor_hom_ext <;> [apply tensor_hom_ext; skip]
    · simp
    · exact isInitialUnit.hom_ext _ _
    · rw [← Category.assoc, inr_associator, Category.assoc, inr_whiskerLeft, inr_whiskerRight,
        inr_unit_left_assoc]
      change 𝟙 _ ≫ _ = _; simp

private noncomputable def braidingHom (X Y : WeilOne) : (X ⊗ Y) ⟶ (Y ⊗ X) :=
  ofRingHom (coprodHom (toRingHom (inr Y X)) (toRingHom (inl Y X)))

@[reassoc (attr := simp)] private lemma inl_braidingHom (X Y : WeilOne) :
    inl X Y ≫ braidingHom X Y = inr Y X :=
  hom_ext (by rw [toRingHom_comp, braidingHom, toRingHom_ofRingHom, coprodHom_comp_inl])

@[reassoc (attr := simp)] private lemma inr_braidingHom (X Y : WeilOne) :
    inr X Y ≫ braidingHom X Y = inl Y X :=
  hom_ext (by rw [toRingHom_comp, braidingHom, toRingHom_ofRingHom, coprodHom_comp_inr])

/-- Symmetry isomorphism `(X ⊗ Y) ≅ (Y ⊗ X)` in `WeilOne`. -/
@[expose]
noncomputable def braiding (X Y : WeilOne) : (X ⊗ Y) ≅ (Y ⊗ X) where
  hom := ofRingHom (coprodHom (toRingHom (inr Y X)) (toRingHom (inl Y X)))
  inv := ofRingHom (coprodHom (toRingHom (inr X Y)) (toRingHom (inl X Y)))
  hom_inv_id := by
    have hinl : ∀ A B : WeilOne,
        inl A B ≫ ofRingHom (coprodHom (toRingHom (inr B A)) (toRingHom (inl B A))) =
          inr B A := fun A B ↦
      hom_ext (by rw [toRingHom_comp, toRingHom_ofRingHom, coprodHom_comp_inl])
    have hinr : ∀ A B : WeilOne,
        inr A B ≫ ofRingHom (coprodHom (toRingHom (inr B A)) (toRingHom (inl B A))) =
          inl B A := fun A B ↦
      hom_ext (by rw [toRingHom_comp, toRingHom_ofRingHom, coprodHom_comp_inr])
    apply tensor_hom_ext
    · rw [Category.comp_id, ← Category.assoc, hinl X Y, hinr Y X]
    · rw [Category.comp_id, ← Category.assoc, hinr X Y, hinl Y X]
  inv_hom_id := by
    have hinl : ∀ A B : WeilOne,
        inl A B ≫ ofRingHom (coprodHom (toRingHom (inr B A)) (toRingHom (inl B A))) =
          inr B A := fun A B ↦
      hom_ext (by rw [toRingHom_comp, toRingHom_ofRingHom, coprodHom_comp_inl])
    have hinr : ∀ A B : WeilOne,
        inr A B ≫ ofRingHom (coprodHom (toRingHom (inr B A)) (toRingHom (inl B A))) =
          inl B A := fun A B ↦
      hom_ext (by rw [toRingHom_comp, toRingHom_ofRingHom, coprodHom_comp_inr])
    apply tensor_hom_ext
    · rw [Category.comp_id, ← Category.assoc, hinl Y X, hinr X Y]
    · rw [Category.comp_id, ← Category.assoc, hinr Y X, hinl X Y]

/-- Definitional unfolding of `(braiding X Y).hom`. -/
theorem braiding_hom_def (X Y : WeilOne) :
    (braiding X Y).hom = ofRingHom (coprodHom (toRingHom (inr Y X)) (toRingHom (inl Y X))) := by
  rfl

/-- Definitional unfolding of `(braiding X Y).inv`. -/
theorem braiding_inv_def (X Y : WeilOne) :
    (braiding X Y).inv = ofRingHom (coprodHom (toRingHom (inr X Y)) (toRingHom (inl X Y))) := by
  rfl

noncomputable instance instBraidedCategory : BraidedCategory WeilOne where
  braiding := braiding
  braiding_naturality_right X _ _ f := by
    change X ◁ f ≫ braidingHom X _ = braidingHom X _ ≫ f ▷ X
    apply tensor_hom_ext <;> simp
  braiding_naturality_left f Z := by
    change f ▷ Z ≫ braidingHom _ Z = braidingHom _ Z ≫ Z ◁ f
    apply tensor_hom_ext <;> simp
  hexagon_forward _ _ _ := by
    change (α_ _ _ _).hom ≫ braidingHom _ _ ≫ (α_ _ _ _).hom =
      braidingHom _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ braidingHom _ _
    apply tensor_hom_ext <;> [apply tensor_hom_ext; skip] <;> simp
  hexagon_reverse _ _ _ := by
    change (α_ _ _ _).inv ≫ braidingHom _ _ ≫ (α_ _ _ _).inv =
      _ ◁ braidingHom _ _ ≫ (α_ _ _ _).inv ≫ braidingHom _ _ ▷ _
    apply tensor_hom_ext <;> [skip; apply tensor_hom_ext] <;> simp

/-- `inl` composes with the braiding `(β_ X Y).hom` to `inr`. -/
@[reassoc (attr := simp)] theorem inl_braiding_hom (X Y : WeilOne) :
    inl X Y ≫ (β_ X Y).hom = inr Y X := inl_braidingHom X Y

/-- `inr` composes with the braiding `(β_ X Y).hom` to `inl`. -/
@[reassoc (attr := simp)] theorem inr_braiding_hom (X Y : WeilOne) :
    inr X Y ≫ (β_ X Y).hom = inl Y X := inr_braidingHom X Y

noncomputable instance instSymmetricCategory : SymmetricCategory WeilOne where
  symmetry _ _ := by apply tensor_hom_ext <;> simp

/-- Augmentation projection `W ⟶ W₀` (`a + b x ↦ a`). -/
noncomputable def proj : W ⟶ W₀ := terminalFrom W

/-- Definitional unfolding of `proj`. -/
theorem proj_def : proj = terminalFrom W := by rfl

/-- Zero section `W₀ ⟶ W` (`a ↦ a + 0 x`). -/
noncomputable def zero : W₀ ⟶ W := initialTo W

/-- Definitional unfolding of `zero`. -/
theorem zero_def : zero = initialTo W := by rfl

/-- Tangent addition morphism `W₂ ⟶ W` (`a + a₁ x₁ + a₂ x₂ ↦ a + (a₁ + a₂) x`). -/
noncomputable def add : Wₙ 2 ⟶ W :=
  ofRingHom <| liftWnHom (fun _ ↦ var W 0 0) (fun _ _ ↦ var_mul_var_same _ _ _ _)

/-- Definitional unfolding of `add`. -/
theorem add_def :
    add = ofRingHom (liftWnHom (fun _ ↦ var W 0 0) (fun _ _ ↦ var_mul_var_same _ _ _ _)) := by
  rfl

private lemma hom_ext_W {Y : WeilOne} {f g : W ⟶ Y}
    (h : toRingHom f (var W 0 0) = toRingHom g (var W 0 0)) : f = g :=
  hom_ext_var fun i j ↦ by
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); exact h

/-- Tangent lift morphism `W ⟶ W ⊗ W` (`a + b x ↦ a + b x₁ x₂`). -/
noncomputable def lift : W ⟶ (W ⊗ W) :=
  ofRingHom <| liftRingHom (fun _ _ ↦ var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0)
    (fun _ _ _ ↦ by rw [mul_mul_mul_comm, var_mul_var_same, zero_mul])

/-- Definitional unfolding of `lift`. -/
theorem lift_def :
    lift = ofRingHom (liftRingHom (fun _ _ ↦ var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0)
      (fun _ _ _ ↦ by rw [mul_mul_mul_comm, var_mul_var_same, zero_mul])) := by rfl

/-- Canonical flip `W ⊗ W ⟶ W ⊗ W` swapping the two tangent factors. -/
noncomputable def symm : (W ⊗ W) ⟶ (W ⊗ W) := (β_ W W).hom

/-- Definitional unfolding of `symm`. -/
theorem symm_def : symm = (β_ W W).hom := by rfl

/-- Universal lift comparison morphism `W₂ ⟶ W ⊗ W` (`x₁ ↦ x₁`, `x₂ ↦ x₁ x₂`). -/
noncomputable def mu : Wₙ 2 ⟶ (W ⊗ W) :=
  ofRingHom <| liftWnHom
    (fun j ↦ if j.1 = 0 then var (W ⊗ W) 0 0 else var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0)
    (fun j₁ j₂ ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;> simp only [↓reduceIte, Nat.one_ne_zero]
      · exact var_mul_var_same _ _ _ _
      · rw [← mul_assoc, var_mul_var_same, zero_mul]
      · rw [mul_right_comm, var_mul_var_same, zero_mul]
      · rw [mul_mul_mul_comm, var_mul_var_same, zero_mul])

/-- Definitional unfolding of `mu`. -/
theorem mu_def :
    mu = ofRingHom (liftWnHom
      (fun j ↦ if j.1 = 0 then var (W ⊗ W) 0 0 else var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0)
      (fun j₁ j₂ ↦ by
        fin_cases j₁ <;> fin_cases j₂ <;> simp only [↓reduceIte, Nat.one_ne_zero]
        · exact var_mul_var_same _ _ _ _
        · rw [← mul_assoc, var_mul_var_same, zero_mul]
        · rw [mul_right_comm, var_mul_var_same, zero_mul]
        · rw [mul_mul_mul_comm, var_mul_var_same, zero_mul])) := by rfl

/-- Left projection `W_{n+m} ⟶ W_n` keeping the first `n` generators. -/
noncomputable def projLeft (n m : ℕ) : Wₙ (n + m) ⟶ Wₙ n :=
  ofRingHom <| liftWnHom (fun j ↦ if h : j.1 < n then (varWn (k := n) ⟨j.1, h⟩) else 0)
    (fun _ _ ↦ by split_ifs <;> simp)

/-- Definitional unfolding of `projLeft`. -/
theorem projLeft_def (n m : ℕ) :
    projLeft n m = ofRingHom (liftWnHom
      (fun j ↦ if h : j.1 < n then (varWn (k := n) ⟨j.1, h⟩) else 0)
      (fun _ _ ↦ by split_ifs <;> simp)) := by rfl

/-- Right projection `W_{n+m} ⟶ W_m` shifting the last `m` generators. -/
noncomputable def projRight (n m : ℕ) : Wₙ (n + m) ⟶ Wₙ m :=
  ofRingHom <| liftWnHom
    (fun j ↦ if h : n ≤ j.1 then (varWn (k := m) ⟨j.1 - n, by omega⟩) else 0)
    (fun _ _ ↦ by split_ifs <;> simp)

/-- Definitional unfolding of `projRight`. -/
theorem projRight_def (n m : ℕ) :
    projRight n m = ofRingHom (liftWnHom
      (fun j ↦ if h : n ≤ j.1 then (varWn (k := m) ⟨j.1 - n, by omega⟩) else 0)
      (fun _ _ ↦ by split_ifs <;> simp)) := by rfl

/-- First projection `W₂ ⟶ W` of the pullback square `W₂ = W ×_{W₀} W`. -/
noncomputable def pi₀ : Wₙ 2 ⟶ W := projLeft 1 1

/-- Definitional unfolding of `pi₀`. -/
theorem pi₀_def : pi₀ = projLeft 1 1 := by rfl

/-- Second projection `W₂ ⟶ W` of the pullback square `W₂ = W ×_{W₀} W`. -/
noncomputable def pi₁ : Wₙ 2 ⟶ W := projRight 1 1

/-- Definitional unfolding of `pi₁`. -/
theorem pi₁_def : pi₁ = projRight 1 1 := by rfl

/-- First inclusion `W ⟶ W₂` (`x ↦ x₁`). -/
noncomputable def inlW₂ : W ⟶ Wₙ 2 :=
  ofRingHom <| liftRingHom (fun _ _ ↦ varWn (0 : Fin 2)) (fun _ _ _ ↦ varWn_mul_varWn _ _)

/-- Definitional unfolding of `inlW₂`. -/
theorem inlW₂_def :
    inlW₂ = ofRingHom (liftRingHom (fun _ _ ↦ varWn (0 : Fin 2))
      (fun _ _ _ ↦ varWn_mul_varWn _ _)) := by rfl

/-- Second inclusion `W ⟶ W₂` (`x ↦ x₂`). -/
noncomputable def inrW₂ : W ⟶ Wₙ 2 :=
  ofRingHom <| liftRingHom (fun _ _ ↦ varWn (1 : Fin 2)) (fun _ _ _ ↦ varWn_mul_varWn _ _)

/-- Definitional unfolding of `inrW₂`. -/
theorem inrW₂_def :
    inrW₂ = ofRingHom (liftRingHom (fun _ _ ↦ varWn (1 : Fin 2))
      (fun _ _ _ ↦ varWn_mul_varWn _ _)) := by rfl

/-- `proj` maps the generator of `W` to `0`. -/
@[simp] theorem toRingHom_proj_var (i : Fin W.dims.length) (j : Fin W.dims[i]) :
    toRingHom proj (var W i j) = 0 := by rw [proj_def, toRingHom_terminalFrom_var]

/-- `add` maps both generators of `W₂` to the generator of `W`. -/
@[simp] theorem toRingHom_add_varWn (j : Fin 2) : toRingHom add (varWn j) = var W 0 0 := by
  rw [add_def, toRingHom_ofRingHom, liftWnHom_varWn]

/-- `lift` maps the generator of `W` to `x₁ x₂` in `W ⊗ W`. -/
@[simp] theorem toRingHom_lift_var (i : Fin W.dims.length) (j : Fin W.dims[i]) :
    toRingHom lift (var W i j) = var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0 := by
  rw [lift_def, toRingHom_ofRingHom, liftRingHom_var]

/-- `symm` sends the first generator of `W ⊗ W` to the second. -/
@[simp] theorem toRingHom_symm_var_zero :
    toRingHom symm (var (W ⊗ W) 0 0) = var (W ⊗ W) 1 0 := by
  have h0 : var (W ⊗ W) 0 0 = toRingHom (inl W W) (var W 0 0) := by
    rw [toRingHom_inl_var]; exact var_congr (Fin.ext rfl) rfl
  rw [h0, ← RingHom.comp_apply, ← toRingHom_comp, symm_def, inl_braiding_hom, toRingHom_inr_var]
  exact var_congr (Fin.ext (by decide)) rfl

/-- `symm` sends the second generator of `W ⊗ W` to the first. -/
@[simp] theorem toRingHom_symm_var_one :
    toRingHom symm (var (W ⊗ W) 1 0) = var (W ⊗ W) 0 0 := by
  have h1 : var (W ⊗ W) 1 0 = toRingHom (inr W W) (var W 0 0) := by
    rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by decide)) rfl
  rw [h1, ← RingHom.comp_apply, ← toRingHom_comp, symm_def, inr_braiding_hom, toRingHom_inl_var]
  exact var_congr (Fin.ext rfl) rfl

/-- `mu` sends the first generator of `W₂` to `x₁` in `W ⊗ W`. -/
@[simp] theorem toRingHom_mu_varWn_zero :
    toRingHom mu (varWn (0 : Fin 2)) = var (W ⊗ W) 0 0 := by
  rw [mu_def, toRingHom_ofRingHom, liftWnHom_varWn]; simp

/-- `mu` sends the second generator of `W₂` to `x₁ x₂` in `W ⊗ W`. -/
@[simp] theorem toRingHom_mu_varWn_one :
    toRingHom mu (varWn (1 : Fin 2)) = var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0 := by
  rw [mu_def, toRingHom_ofRingHom, liftWnHom_varWn]; simp

/-- Action of `projLeft n m` on generators `varWn j`. -/
@[simp] theorem toRingHom_projLeft_varWn (n m : ℕ) (j : Fin (n + m)) :
    toRingHom (projLeft n m) (varWn j) =
      if h : j.1 < n then (varWn (k := n) ⟨j.1, h⟩) else 0 := by
  rw [projLeft_def, toRingHom_ofRingHom, liftWnHom_varWn]

/-- Action of `projRight n m` on generators `varWn j`. -/
@[simp] theorem toRingHom_projRight_varWn (n m : ℕ) (j : Fin (n + m)) :
    toRingHom (projRight n m) (varWn j) =
      if h : n ≤ j.1 then (varWn (k := m) ⟨j.1 - n, by omega⟩) else 0 := by
  rw [projRight_def, toRingHom_ofRingHom, liftWnHom_varWn]

/-- `pi₀` maps the first generator of `W₂` to the generator of `W`. -/
@[simp] theorem toRingHom_pi₀_varWn_zero :
    toRingHom pi₀ (varWn (0 : Fin 2)) = var W 0 0 := by
  rw [pi₀_def]
  change toRingHom (projLeft 1 1) (varWn (0 : Fin (1 + 1))) = var W 0 0
  rw [toRingHom_projLeft_varWn]
  simp only [Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte]
  rw [varWn_def, Monomial.wnVar_succ, ← var_def]; rfl

/-- `pi₀` maps the second generator of `W₂` to `0`. -/
@[simp] theorem toRingHom_pi₀_varWn_one : toRingHom pi₀ (varWn (1 : Fin 2)) = 0 := by
  rw [pi₀_def]
  change toRingHom (projLeft 1 1) (varWn (1 : Fin (1 + 1))) = (0 : Carrier (Wₙ 1))
  rw [toRingHom_projLeft_varWn]; simp; rfl

/-- `pi₁` maps the first generator of `W₂` to `0`. -/
@[simp] theorem toRingHom_pi₁_varWn_zero : toRingHom pi₁ (varWn (0 : Fin 2)) = 0 := by
  rw [pi₁_def]
  change toRingHom (projRight 1 1) (varWn (0 : Fin (1 + 1))) = (0 : Carrier (Wₙ 1))
  rw [toRingHom_projRight_varWn]; simp; rfl

/-- `pi₁` maps the second generator of `W₂` to the generator of `W`. -/
@[simp] theorem toRingHom_pi₁_varWn_one :
    toRingHom pi₁ (varWn (1 : Fin 2)) = var W 0 0 := by
  rw [pi₁_def]
  change toRingHom (projRight 1 1) (varWn (1 : Fin (1 + 1))) = var W 0 0
  rw [toRingHom_projRight_varWn]
  simp only [Fin.val_one, le_refl, ↓reduceDIte, Nat.sub_self]
  rw [varWn_def, Monomial.wnVar_succ, ← var_def]; rfl

/-- `inlW₂` sends the generator of `W` to the first generator of `W₂`. -/
@[simp] theorem toRingHom_inlW₂_var (i : Fin W.dims.length) (j : Fin W.dims[i]) :
    toRingHom inlW₂ (var W i j) = varWn (0 : Fin 2) := by
  rw [inlW₂_def, toRingHom_ofRingHom, liftRingHom_var]

/-- `inrW₂` sends the generator of `W` to the second generator of `W₂`. -/
@[simp] theorem toRingHom_inrW₂_var (i : Fin W.dims.length) (j : Fin W.dims[i]) :
    toRingHom inrW₂ (var W i j) = varWn (1 : Fin 2) := by
  rw [inrW₂_def, toRingHom_ofRingHom, liftRingHom_var]

/-- `zero` is a section of `proj`. -/
@[reassoc (attr := simp)] theorem zero_proj : zero ≫ proj = 𝟙 W₀ := isInitialUnit.hom_ext _ _

/-- `add ≫ proj` agrees with the terminal morphism `terminalFrom (Wₙ 2)`. -/
@[reassoc (attr := simp)] theorem add_proj : add ≫ proj = terminalFrom (Wₙ 2) :=
  isTerminalUnit.hom_ext _ _

/-- `inlW₂` is a section of `add`. -/
@[reassoc (attr := simp)] theorem inlW₂_add : inlW₂ ≫ add = 𝟙 W := by apply hom_ext_W; simp

/-- `inrW₂` is a section of `add`. -/
@[reassoc (attr := simp)] theorem inrW₂_add : inrW₂ ≫ add = 𝟙 W := by apply hom_ext_W; simp

/-- `inlW₂` projects onto `𝟙 W` under `pi₀`. -/
@[reassoc (attr := simp)] theorem inlW₂_pi₀ : inlW₂ ≫ pi₀ = 𝟙 W := by apply hom_ext_W; simp

/-- `inlW₂` projects onto `proj ≫ zero` under `pi₁`. -/
@[reassoc (attr := simp)] theorem inlW₂_pi₁ : inlW₂ ≫ pi₁ = proj ≫ zero := by
  apply hom_ext_W; simp

/-- `inrW₂` projects onto `proj ≫ zero` under `pi₀`. -/
@[reassoc (attr := simp)] theorem inrW₂_pi₀ : inrW₂ ≫ pi₀ = proj ≫ zero := by
  apply hom_ext_W; simp

/-- `inrW₂` projects onto `𝟙 W` under `pi₁`. -/
@[reassoc (attr := simp)] theorem inrW₂_pi₁ : inrW₂ ≫ pi₁ = 𝟙 W := by apply hom_ext_W; simp

/-- `symm` is an involution on `W ⊗ W`. -/
@[reassoc (attr := simp)] theorem symm_symm : symm ≫ symm = 𝟙 (W ⊗ W) := by
  rw [symm_def]; exact SymmetricCategory.symmetry W W

/-- `lift` is symmetric under `symm`. -/
@[reassoc (attr := simp)] theorem lift_symm : lift ≫ symm = lift := by
  apply hom_ext_W; simp [mul_comm]

/-- Right whiskering by `proj` annihilates the first generator of `W ⊗ W`. -/
theorem toRingHom_proj_whiskerRight_0 : toRingHom (proj ▷ W) (var (W ⊗ W) 0 0) = 0 := by
  have hc := congrArg (fun f ↦ toRingHom f (var W 0 0)) (inl_whiskerRight proj W)
  rwa [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, toRingHom_comp, RingHom.comp_apply,
    toRingHom_proj_var, map_zero] at hc

/-- Left whiskering by `proj` annihilates the second generator of `W ⊗ W`. -/
theorem toRingHom_proj_whiskerLeft_1 : toRingHom (W ◁ proj) (var (W ⊗ W) 1 0) = 0 := by
  have h1 : var (W ⊗ W) 1 0 = toRingHom (inr W W) (var W 0 0) := by
    rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by decide)) rfl
  rw [h1, ← RingHom.comp_apply, ← toRingHom_comp, inr_whiskerLeft, toRingHom_comp,
    RingHom.comp_apply, toRingHom_proj_var, map_zero]

/-- Projecting the first factor of `lift` recovers `proj ≫ zero`. -/
@[reassoc (attr := simp)]
theorem lift_whiskerRight_proj : lift ≫ (proj ▷ W) ≫ (λ_ W).hom = proj ≫ zero := by
  apply hom_ext_W; simp [toRingHom_proj_whiskerRight_0]

/-- Projecting the second factor of `lift` recovers `proj ≫ zero`. -/
@[reassoc (attr := simp)]
theorem lift_whiskerLeft_proj : lift ≫ (W ◁ proj) ≫ (ρ_ W).hom = proj ≫ zero := by
  apply hom_ext_W; simp [toRingHom_proj_whiskerLeft_1]

/-- Projecting the first factor of `mu` factors through `W₀`. -/
@[reassoc (attr := simp)]
theorem mu_whiskerRight_proj :
    mu ≫ (proj ▷ W) ≫ (λ_ W).hom = terminalFrom (Wₙ 2) ≫ zero := by
  apply hom_ext_wn; intro j; fin_cases j <;> simp [toRingHom_proj_whiskerRight_0]

/-- Projecting the second factor of `mu` recovers `pi₀`. -/
@[reassoc (attr := simp)]
theorem mu_whiskerLeft_proj : mu ≫ (W ◁ proj) ≫ (ρ_ W).hom = pi₀ := by
  apply hom_ext_wn; intro j
  have hp0 : toRingHom (W ◁ proj) (var (W ⊗ W) 0 0) = var (W ⊗ W₀) 0 0 := by
    have hc := congrArg (fun f ↦ toRingHom f (var W 0 0)) (inl_whiskerLeft W proj)
    rwa [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, toRingHom_inl_var] at hc
  have hrho : toRingHom (ρ_ W).hom (var (W ⊗ W₀) 0 0) = var W 0 0 := by
    have hc := congrArg (fun f ↦ toRingHom f (var W 0 0)) (inl_rightUnitor W)
    rwa [toRingHom_comp, RingHom.comp_apply, toRingHom_inl_var, toRingHom_id,
      RingHom.id_apply] at hc
  fin_cases j <;> simp [hp0, toRingHom_proj_whiskerLeft_1, hrho]

/-- Precomposing `mu` with `inlW₂` recovers the left coprojection `inl W W`. -/
@[reassoc (attr := simp)] theorem inlW₂_mu : inlW₂ ≫ mu = inl W W := by
  apply hom_ext_W
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_inlW₂_var, toRingHom_mu_varWn_zero,
    toRingHom_inl_var]
  exact var_congr (Fin.ext rfl) rfl

/-- Precomposing `mu` with `inrW₂` recovers `lift`. -/
@[reassoc (attr := simp)] theorem inrW₂_mu : inrW₂ ≫ mu = lift := by apply hom_ext_W; simp

end WeilOne

end Algebra
