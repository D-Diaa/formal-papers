module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Rigid
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import PaperLib.CategoryTheory.FusionCategory.ExternalTensorBox
public import PaperLib.CategoryTheory.FusionCategory.MatRibbon

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Semisimple.Equivalence

/-!
# Categorical Deligne Tensor Product

This module defines the categorical Deligne tensor product
`CategoryTheory.DeligneProd k C D := Mat_ (ExternalTensorBox k C D)` of two `k`-linear categories
`C` and `D` on top of `ExternalTensorBox` and `MatRibbon`, and establishes its abelian,
semisimple, fusion, Frobenius–Perron dimension, categorical $S$-matrix, modularity, and bilinear
tensor functor properties over an algebraically closed field `k`.

## Main declarations

* `CategoryTheory.DeligneProd`, `CategoryTheory.deligneBox`, `CategoryTheory.deligneBoxMap`:
  the Deligne tensor product and its canonical bilinear embedding `(X, Y) ↦ X ⊠ Y`, with
  `deligneBoxTensorIso`, `deligneBoxUnitIso`, `deligneBoxBiprodLeft`,
  `deligneBoxBiprodRight`, and `deligneBoxBiproductIso`.
* `CategoryTheory.deligneProdEquivGraded`, `CategoryTheory.instAbelianDeligneProd`,
  `CategoryTheory.instIsFiniteSemisimpleCategoryDeligneProd`,
  `CategoryTheory.instFiniteDimensionalHomDeligneProd`, `CategoryTheory.instSimpleDeligneBox`,
  `CategoryTheory.instSimpleTensorUnitDeligneProd`,
  `CategoryTheory.instEssentiallySmallDeligneProd`, `CategoryTheory.deligneSimpleClassesEquiv`:
  abelianness, finite semisimplicity, essential smallness, and simple-class classification.
* `CategoryTheory.fusionCoeff_deligneProd`, `CategoryTheory.frobeniusPerronDim_deligneBox`,
  `CategoryTheory.frobeniusPerronGlobalDim_deligneProd`: fusion coefficient and Frobenius–Perron
  dimension multiplicativity.
* `CategoryTheory.categoricalSMatrix_deligneProd`,
  `CategoryTheory.isModularCategory_deligneProd_iff`: Kronecker-product formula for the categorical
  $S$-matrix and permanence of modularity.
* `CategoryTheory.deligneTensorFunctor`, `CategoryTheory.deligneTensorFunctorObjBoxIso`,
  `CategoryTheory.instMonoidalDeligneTensorFunctor`,
  `CategoryTheory.deligneTensorFunctorBraided`: additive, `k`-linear, strong monoidal, and braided
  bilinear tensor lifts out of `DeligneProd k C D`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
open scoped TensorProduct Matrix

namespace CategoryTheory

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

/-! ### The Categorical Deligne Tensor Product `DeligneProd k C D` -/

/-- The **Deligne tensor product** `C ⊠_k D` of two `k`-linear categories `C` and `D`, constructed
as the additive (matrix) envelope `Mat_ (ExternalTensorBox k C D)` of the external tensor box. -/
abbrev DeligneProd (k : Type w) [CommRing k] (C : Type u₁) (D : Type u₂) :
    Type (max 1 u₁ u₂) :=
  Mat_ (ExternalTensorBox k C D)

section DeligneBasic

variable (k : Type w) [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- `DeligneProd k C D` admits binary biproducts inherited from its finite biproducts. -/
instance instHasBinaryBiproductsDeligneProd : HasBinaryBiproducts (DeligneProd k C D) :=
  hasBinaryBiproducts_of_finite_biproducts (DeligneProd k C D)

/-- The canonical external tensor object `X ⊠ Y` in `DeligneProd k C D`, given by the one-term
matrix embedding of `⟨X, Y⟩ : ExternalTensorBox k C D`. -/
def deligneBox (X : C) (Y : D) : DeligneProd k C D :=
  (Mat_.embedding (ExternalTensorBox k C D)).obj ⟨X, Y⟩

/-- Definitional unfolding of `deligneBox`. -/
theorem deligneBox_def (X : C) (Y : D) :
    deligneBox k X Y = (Mat_.embedding (ExternalTensorBox k C D)).obj ⟨X, Y⟩ := rfl

/-- The pure-tensor morphism `f ⊠ g : deligneBox k X₁ Y₁ ⟶ deligneBox k X₂ Y₂`. -/
def deligneBoxMap {X₁ X₂ : C} {Y₁ Y₂ : D} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    deligneBox k X₁ Y₁ ⟶ deligneBox k X₂ Y₂ :=
  (Mat_.embedding (ExternalTensorBox k C D)).map (ExternalTensorBox.homMk (k := k) f g)

@[simp, grind =]
theorem deligneBoxMap_id (X : C) (Y : D) :
    deligneBoxMap k (𝟙 X) (𝟙 Y) = 𝟙 (deligneBox k X Y) :=
  (Mat_.embedding (ExternalTensorBox k C D)).map_id ⟨X, Y⟩

@[simp, grind =]
theorem deligneBoxMap_comp {X₁ X₂ X₃ : C} {Y₁ Y₂ Y₃ : D}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    deligneBoxMap k f₁ g₁ ≫ deligneBoxMap k f₂ g₂ = deligneBoxMap k (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  simp only [deligneBoxMap, deligneBox]
  rw [← (Mat_.embedding (ExternalTensorBox k C D)).map_comp, ExternalTensorBox.tmul_comp_tmul]

/-- Canonical `k`-linear isomorphism `(deligneBox k X₁ Y₁ ⟶ deligneBox k X₂ Y₂) ≃ₗ[k]
(X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)`. -/
def deligneBoxHomLinearEquiv (X₁ X₂ : C) (Y₁ Y₂ : D) :
    (deligneBox k X₁ Y₁ ⟶ deligneBox k X₂ Y₂) ≃ₗ[k] ((X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)) where
  toFun m := m PUnit.unit PUnit.unit
  invFun u _ _ := u
  left_inv m := by
    ext ⟨⟩ ⟨⟩; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem deligneBoxHomLinearEquiv_deligneBoxMap {X₁ X₂ : C} {Y₁ Y₂ : D}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    deligneBoxHomLinearEquiv k X₁ X₂ Y₁ Y₂ (deligneBoxMap k f g) = f ⊗ₜ[k] g := rfl

@[simp, grind =]
theorem deligneBoxMap_zero_left {X₁ X₂ : C} {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    deligneBoxMap k (0 : X₁ ⟶ X₂) g = 0 := by
  apply (deligneBoxHomLinearEquiv k X₁ X₂ Y₁ Y₂).injective
  simp

@[simp, grind =]
theorem deligneBoxMap_zero_right {X₁ X₂ : C} {Y₁ Y₂ : D} (f : X₁ ⟶ X₂) :
    deligneBoxMap k f (0 : Y₁ ⟶ Y₂) = 0 := by
  apply (deligneBoxHomLinearEquiv k X₁ X₂ Y₁ Y₂).injective
  simp

/-- Componentwise isomorphism of `deligneBox` objects from isomorphisms in `C` and `D`. -/
def deligneBoxIso {X₁ X₂ : C} {Y₁ Y₂ : D} (e₁ : X₁ ≅ X₂) (e₂ : Y₁ ≅ Y₂) :
    deligneBox k X₁ Y₁ ≅ deligneBox k X₂ Y₂ :=
  (Mat_.embedding (ExternalTensorBox k C D)).mapIso (ExternalTensorBox.isoMk e₁ e₂)

/-- Tensor compatibility `(X₁ ⊠ Y₁) ⊗ (X₂ ⊠ Y₂) ≅ (X₁ ⊗ X₂) ⊠ (Y₁ ⊗ Y₂)`. -/
def deligneBoxTensorIso [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (X₁ X₂ : C) (Y₁ Y₂ : D) :
    deligneBox k X₁ Y₁ ⊗ deligneBox k X₂ Y₂ ≅ deligneBox k (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) :=
  Mat_.embeddingTensorIso (⟨X₁, Y₁⟩ : ExternalTensorBox k C D) ⟨X₂, Y₂⟩

/-- Unit compatibility `𝟙_ (DeligneProd k C D) ≅ 𝟙_ C ⊠ 𝟙_ D`. -/
def deligneBoxUnitIso [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] :
    𝟙_ (DeligneProd k C D) ≅ deligneBox k (𝟙_ C) (𝟙_ D) :=
  Mat_.embeddingUnitIso (C := ExternalTensorBox k C D)

/-- Left biproduct distributivity `(X₁ ⊞ X₂) ⊠ Y ≅ (X₁ ⊠ Y) ⊞ (X₂ ⊠ Y)`. -/
def deligneBoxBiprodLeft {X₁ X₂ : C} [HasBinaryBiproduct X₁ X₂] (Y : D) :
    deligneBox k (X₁ ⊞ X₂) Y ≅ deligneBox k X₁ Y ⊞ deligneBox k X₂ Y where
  hom := biprod.lift (deligneBoxMap k biprod.fst (𝟙 Y)) (deligneBoxMap k biprod.snd (𝟙 Y))
  inv := biprod.desc (deligneBoxMap k biprod.inl (𝟙 Y)) (deligneBoxMap k biprod.inr (𝟙 Y))
  hom_inv_id := by
    rw [biprod.lift_desc, deligneBoxMap_comp, deligneBoxMap_comp, Category.comp_id]
    apply (deligneBoxHomLinearEquiv k (X₁ ⊞ X₂) (X₁ ⊞ X₂) Y Y).injective
    rw [map_add, deligneBoxHomLinearEquiv_deligneBoxMap, deligneBoxHomLinearEquiv_deligneBoxMap,
      ← TensorProduct.add_tmul, biprod.total, ← deligneBoxMap_id,
      deligneBoxHomLinearEquiv_deligneBoxMap]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [deligneBoxMap_comp]

/-- Right biproduct distributivity `X ⊠ (Y₁ ⊞ Y₂) ≅ (X ⊠ Y₁) ⊞ (X ⊠ Y₂)`. -/
def deligneBoxBiprodRight (X : C) {Y₁ Y₂ : D} [HasBinaryBiproduct Y₁ Y₂] :
    deligneBox k X (Y₁ ⊞ Y₂) ≅ deligneBox k X Y₁ ⊞ deligneBox k X Y₂ where
  hom := biprod.lift (deligneBoxMap k (𝟙 X) biprod.fst) (deligneBoxMap k (𝟙 X) biprod.snd)
  inv := biprod.desc (deligneBoxMap k (𝟙 X) biprod.inl) (deligneBoxMap k (𝟙 X) biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, deligneBoxMap_comp, deligneBoxMap_comp, Category.comp_id]
    apply (deligneBoxHomLinearEquiv k X X (Y₁ ⊞ Y₂) (Y₁ ⊞ Y₂)).injective
    rw [map_add, deligneBoxHomLinearEquiv_deligneBoxMap, deligneBoxHomLinearEquiv_deligneBoxMap,
      ← TensorProduct.tmul_add, biprod.total, ← deligneBoxMap_id,
      deligneBoxHomLinearEquiv_deligneBoxMap]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [deligneBoxMap_comp]

/-- Finite biproduct distributivity `(⨁ f) ⊠ (⨁ g) ≅ ⨁ (p : ι × κ), f p.1 ⊠ g p.2`. -/
def deligneBoxBiproductIso {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : ι → C) [HasBiproduct f] (g : κ → D) [HasBiproduct g] :
    deligneBox k (⨁ f) (⨁ g) ≅ ⨁ fun p : ι × κ ↦ deligneBox k (f p.1) (g p.2) where
  hom := biproduct.lift fun p ↦ deligneBoxMap k (biproduct.π f p.1) (biproduct.π g p.2)
  inv := biproduct.desc fun p ↦ deligneBoxMap k (biproduct.ι f p.1) (biproduct.ι g p.2)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    apply (deligneBoxHomLinearEquiv k (⨁ f) (⨁ f) (⨁ g) (⨁ g)).injective
    rw [map_sum]
    simp_rw [deligneBoxMap_comp, deligneBoxHomLinearEquiv_deligneBoxMap]
    rw [Fintype.sum_prod_type]
    simp_rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, biproduct.total,
      ← deligneBoxMap_id, deligneBoxHomLinearEquiv_deligneBoxMap]
  inv_hom_id := by
    classical
    apply biproduct.hom_ext'
    rintro ⟨i, j⟩
    apply biproduct.hom_ext
    rintro ⟨a, b⟩
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, biproduct.ι_π,
      deligneBoxMap_comp]
    by_cases hia : i = a
    · by_cases hjb : j = b
      · subst hia hjb; simp
      · have hne : (i, j) ≠ (a, b) := fun h ↦ hjb (Prod.mk.inj h).2
        simp [hne, hjb]
    · have hne : (i, j) ≠ (a, b) := fun h ↦ hia (Prod.mk.inj h).1
      simp [hne, hia]

end DeligneBasic

/-! ### Semisimplicity, Abelianness, and Graded Vector Space Equivalence -/

section SemisimpleDeligne

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [TauCeti.IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]

/-- Every Hom space in `DeligneProd k C D` is finite-dimensional over `k`. -/
instance instFiniteDimensionalHomDeligneProd (M N : DeligneProd k C D) :
    FiniteDimensional k (M ⟶ N) := by
  change Module.Finite k (∀ i : M.ι, ∀ j : N.ι,
    ((M.X i).fst ⟶ (N.X j).fst) ⊗[k] ((M.X i).snd ⟶ (N.X j).snd))
  infer_instance

omit [IsAlgClosed k] [TauCeti.IsFiniteSemisimpleCategory C]
  [TauCeti.IsFiniteSemisimpleCategory D] in
/-- `DeligneProd k C D` is locally small in universe `w` (all Hom spaces are finite-dimensional
over `k : Type w`). -/
instance instLocallySmallDeligneProd : LocallySmall.{w} (DeligneProd k C D) where
  hom_small M N := small_of_injective (Module.finBasis k (M ⟶ N)).equivFun.injective

omit [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] in
/-- Every object `M : DeligneProd k C D` decomposes as a finite biproduct of simple-box objects
`deligneBox k S.repr T.repr`. -/
theorem exists_iso_biproduct_simpleBox (M : DeligneProd k C D) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → TauCeti.SimpleClasses C × TauCeti.SimpleClasses D),
      Nonempty (M ≅ ⨁ fun a ↦ deligneBox k (p a).1.repr (p a).2.repr) := by
  classical
  have hterm : ∀ i : M.ι, ∃ (κ : Type) (_ : Fintype κ)
      (q : κ → TauCeti.SimpleClasses C × TauCeti.SimpleClasses D),
      Nonempty (deligneBox k (M.X i).fst (M.X i).snd ≅
        ⨁ fun b ↦ deligneBox k (q b).1.repr (q b).2.repr) := fun i ↦ by
    obtain ⟨ι₁, hι₁, f₁, hf₁, hbf₁, ⟨e₁⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (M.X i).fst
    obtain ⟨ι₂, hι₂, f₂, hf₂, hbf₂, ⟨e₂⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (M.X i).snd
    let _ := hι₁; let _ := hι₂; let _ := hf₁; let _ := hf₂; let _ := hbf₁; let _ := hbf₂
    refine ⟨ι₁ × ι₂, inferInstance,
      fun p ↦ (TauCeti.SimpleClasses.classOf (f₁ p.1), TauCeti.SimpleClasses.classOf (f₂ p.2)),
      ⟨deligneBoxIso k e₁ e₂ ≪≫ deligneBoxBiproductIso k f₁ f₂ ≪≫
        biproduct.mapIso fun p ↦ deligneBoxIso k
          (TauCeti.SimpleClasses.classOfReprIso (f₁ p.1)).symm
          (TauCeti.SimpleClasses.classOfReprIso (f₂ p.2)).symm⟩⟩
  choose κ hκ q hq using hterm
  let _ := hκ
  refine ⟨Σ i : M.ι, κ i, inferInstance, fun s ↦ q s.1 s.2, ?_⟩
  exact ⟨Mat_.isoBiproductEmbedding M ≪≫
    biproduct.mapIso (fun i ↦ (hq i).some) ≪≫
    biproductBiproductIso κ (fun i b ↦ deligneBox k (q i b).1.repr (q i b).2.repr)⟩

omit [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.IsFiniteSemisimpleCategory D] in
/-- Orthogonality of Hom spaces between distinct simple-box objects:
`finrank k (deligneBox k S.repr T.repr ⟶ deligneBox k S'.repr T'.repr)` equals `1` if
`(S, T) = (S', T')` and `0` otherwise. -/
theorem finrank_hom_simpleBox [DecidableEq (TauCeti.SimpleClasses C)]
    [DecidableEq (TauCeti.SimpleClasses D)]
    (S S' : TauCeti.SimpleClasses C) (T T' : TauCeti.SimpleClasses D) :
    Module.finrank k (deligneBox k S.repr T.repr ⟶ deligneBox k S'.repr T'.repr) =
      if S = S' ∧ T = T' then 1 else 0 := by
  rw [(deligneBoxHomLinearEquiv k S.repr S'.repr T.repr T'.repr).finrank_eq,
    Module.finrank_tensorProduct, finrank_hom_simple_simple, finrank_hom_simple_simple]
  simp only [← TauCeti.SimpleClasses.eq_iff_nonempty_iso]
  split_ifs with h₁ h₂ h₃ <;> simp_all

omit [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.IsFiniteSemisimpleCategory D] in
/-- For distinct simple pairs `(S, T) ≠ (S', T')`, every morphism
`deligneBox k S.repr T.repr ⟶ deligneBox k S'.repr T'.repr` is zero. -/
theorem hom_simpleBox_eq_zero_of_ne {S S' : TauCeti.SimpleClasses C}
    {T T' : TauCeti.SimpleClasses D} (h : (S, T) ≠ (S', T'))
    (f : deligneBox k S.repr T.repr ⟶ deligneBox k S'.repr T'.repr) : f = 0 := by
  classical
  have hfin : Module.finrank k (deligneBox k S.repr T.repr ⟶ deligneBox k S'.repr T'.repr) = 0 := by
    rw [finrank_hom_simpleBox]
    split_ifs with h12
    · exact False.elim (h (Prod.ext h12.1 h12.2))
    · rfl
  have _ : Subsingleton (deligneBox k S.repr T.repr ⟶ deligneBox k S'.repr T'.repr) :=
    Module.finrank_zero_iff.mp hfin
  exact Subsingleton.elim f 0

omit [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.IsFiniteSemisimpleCategory D] in
private lemma id_deligneBox_ne_zero (S : TauCeti.SimpleClasses C) (T : TauCeti.SimpleClasses D) :
    (𝟙 (deligneBox k S.repr T.repr) :
      deligneBox k S.repr T.repr ⟶ deligneBox k S.repr T.repr) ≠ 0 := by
  intro h0
  have h1' := congrArg (deligneBoxHomLinearEquiv k S.repr S.repr T.repr T.repr) h0
  rw [map_zero, ← deligneBoxMap_id, deligneBoxHomLinearEquiv_deligneBoxMap] at h1'
  have hS1 : Module.finrank k (S.repr ⟶ S.repr) = 1 := by
    rw [finrank_hom_simple_simple]; simp
  have hT1 : Module.finrank k (T.repr ⟶ T.repr) = 1 := by
    rw [finrank_hom_simple_simple]; simp
  have b1 := Module.finBasisOfFinrankEq k (S.repr ⟶ S.repr) hS1
  have b2 := Module.finBasisOfFinrankEq k (T.repr ⟶ T.repr) hT1
  have h00 := congrArg (fun v ↦ (b1.tensorProduct b2).repr v (0, 0)) h1'
  rw [map_zero, Finsupp.zero_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    mul_eq_zero] at h00
  rcases h00 with h0 | h0
  · apply CategoryTheory.id_ne_zero T.repr
    apply b2.repr.injective
    rw [Finsupp.ext_iff]
    intro i; fin_cases i; simpa using h0
  · apply CategoryTheory.id_ne_zero S.repr
    apply b1.repr.injective
    rw [Finsupp.ext_iff]
    intro i; fin_cases i; simpa using h0

omit [TauCeti.IsFiniteSemisimpleCategory C] [TauCeti.IsFiniteSemisimpleCategory D] in
/-- Every endomorphism of `deligneBox k S.repr T.repr` is a scalar multiple of the identity. -/
theorem hom_simpleBox_eq_smul_id (S : TauCeti.SimpleClasses C) (T : TauCeti.SimpleClasses D)
    (f : deligneBox k S.repr T.repr ⟶ deligneBox k S.repr T.repr) :
    ∃ c : k, f = c • 𝟙 (deligneBox k S.repr T.repr) := by
  have h1 : Module.finrank k (deligneBox k S.repr T.repr ⟶ deligneBox k S.repr T.repr) = 1 := by
    classical
    rw [finrank_hom_simpleBox]; simp
  have hspan : Submodule.span k {(𝟙 (deligneBox k S.repr T.repr) :
      deligneBox k S.repr T.repr ⟶ deligneBox k S.repr T.repr)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton (id_deligneBox_ne_zero k S T), h1])
  have hmem : f ∈ Submodule.span k {(𝟙 (deligneBox k S.repr T.repr) :
      deligneBox k S.repr T.repr ⟶ deligneBox k S.repr T.repr)} := by
    rw [hspan]; trivial
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact ⟨c, hc.symm⟩

/-- Yoneda Hom functor from `DeligneProd k C D` to graded finite-dimensional `k`-vector spaces
indexed by `TauCeti.SimpleClasses C × TauCeti.SimpleClasses D`, sending `M` to
`(S, T) ↦ (deligneBox k S.repr T.repr ⟶ M)` (shrunk to universe `w`). -/
def deligneYonedaFunctor :
    DeligneProd k C D ⥤
      GradedObject (TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) (FGModuleCat.{w} k) where
  obj M p :=
    let V := (deligneBox k p.1.repr p.2.repr ⟶ M)
    let e : Shrink.{w} V ≃ₗ[k] V := Shrink.linearEquiv.{w} k V
    have : Module.Finite k (Shrink.{w} V) := Module.Finite.equiv e.symm
    FGModuleCat.of k (Shrink.{w} V)
  map {M N} f p :=
    let V := (deligneBox k p.1.repr p.2.repr ⟶ M)
    let W := (deligneBox k p.1.repr p.2.repr ⟶ N)
    let eV : Shrink.{w} V ≃ₗ[k] V := Shrink.linearEquiv.{w} k V
    let eW : Shrink.{w} W ≃ₗ[k] W := Shrink.linearEquiv.{w} k W
    have : Module.Finite k (Shrink.{w} V) := Module.Finite.equiv eV.symm
    have : Module.Finite k (Shrink.{w} W) := Module.Finite.equiv eW.symm
    FGModuleCat.ofHom (((eW.symm.toLinearMap).comp (Linear.rightComp k _ f)).comp eV.toLinearMap)
  map_id M := by
    funext p
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Shrink.linearEquiv.{w} k (deligneBox k p.1.repr p.2.repr ⟶ M)).symm
      (Linear.rightComp k _ (𝟙 M) (Shrink.linearEquiv.{w} k _ x)) = x
    simp
  map_comp {L M N} f g := by
    funext p
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Shrink.linearEquiv.{w} k _).symm
      (Linear.rightComp k (deligneBox k p.1.repr p.2.repr) (f ≫ g)
        (Shrink.linearEquiv.{w} k _ x)) =
      (Shrink.linearEquiv.{w} k _).symm
        (Linear.rightComp k _ g (Shrink.linearEquiv.{w} k _ ((Shrink.linearEquiv.{w} k _).symm
          (Linear.rightComp k _ f (Shrink.linearEquiv.{w} k _ x)))))
    simp

/-- `deligneYonedaFunctor` is additive. -/
instance instAdditiveDeligneYonedaFunctor :
    (deligneYonedaFunctor k (C := C) (D := D)).Additive where
  map_add {M N f g} := by
    funext p
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Shrink.linearEquiv.{w} k _).symm
      (Linear.rightComp k _ (f + g) (Shrink.linearEquiv.{w} k _ x)) =
      (Shrink.linearEquiv.{w} k _).symm
        (Linear.rightComp k _ f (Shrink.linearEquiv.{w} k _ x)) +
      (Shrink.linearEquiv.{w} k _).symm
        (Linear.rightComp k _ g (Shrink.linearEquiv.{w} k _ x))
    simp

/-- `deligneYonedaFunctor` is faithful. -/
instance instFaithfulDeligneYonedaFunctor :
    (deligneYonedaFunctor k (C := C) (D := D)).Faithful where
  map_injective {M N} f₁ f₂ h := by
    obtain ⟨ι, hι, p, ⟨e⟩⟩ := exists_iso_biproduct_simpleBox k M
    let _ := hι
    rw [← cancel_epi e.inv]
    apply biproduct.hom_ext'
    intro a
    let u : deligneBox k (p a).1.repr (p a).2.repr ⟶ M :=
      biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫ e.inv
    let eM := Shrink.linearEquiv.{w} k (deligneBox k (p a).1.repr (p a).2.repr ⟶ M)
    let eN := Shrink.linearEquiv.{w} k (deligneBox k (p a).1.repr (p a).2.repr ⟶ N)
    have happ := congrArg (fun α : (deligneYonedaFunctor k (C := C) (D := D)).obj M ⟶
        (deligneYonedaFunctor k (C := C) (D := D)).obj N ↦ eN ((α (p a)).hom.hom (eM.symm u))) h
    change eN (eN.symm ((eM (eM.symm u)) ≫ f₁)) =
      eN (eN.symm ((eM (eM.symm u)) ≫ f₂)) at happ
    simpa [u, eM, eN] using happ

omit [IsAlgClosed k] [TauCeti.IsFiniteSemisimpleCategory C]
  [TauCeti.IsFiniteSemisimpleCategory D] in
private lemma deligneYonedaFunctor_map_apply {M N : DeligneProd k C D} (f : M ⟶ N)
    (q : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D)
    (x : (deligneYonedaFunctor k (C := C) (D := D)).obj M q) :
    (Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ N))
      (((deligneYonedaFunctor k (C := C) (D := D)).map f q).hom.hom x) =
    (Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ M) x) ≫ f :=
  (Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ N)).apply_symm_apply _

/-- `deligneYonedaFunctor` is full. -/
instance instFullDeligneYonedaFunctor : (deligneYonedaFunctor k (C := C) (D := D)).Full where
  map_surjective {M N} α := by
    classical
    obtain ⟨ι, hι, p, ⟨e⟩⟩ := exists_iso_biproduct_simpleBox k M
    let _ := hι
    let φ (q : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) :
        (deligneBox k q.1.repr q.2.repr ⟶ M) →ₗ[k] (deligneBox k q.1.repr q.2.repr ⟶ N) :=
      (Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ N)).toLinearMap.comp
        (((α q).hom.hom : Shrink.{w} (deligneBox k q.1.repr q.2.repr ⟶ M) →ₗ[k]
            Shrink.{w} (deligneBox k q.1.repr q.2.repr ⟶ N)).comp
          (Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ M)).symm.toLinearMap)
    let f : M ⟶ N := e.hom ≫ biproduct.desc fun a ↦
      φ (p a) (biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫ e.inv)
    refine ⟨f, ?_⟩
    funext q
    apply FGModuleCat.hom_ext
    let eM := Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ M)
    let eN := Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ N)
    apply LinearMap.ext
    intro x
    apply eN.injective
    rw [deligneYonedaFunctor_map_apply]
    set g : deligneBox k q.1.repr q.2.repr ⟶ M := eM x
    have hφ : eN ((α q).hom.hom x) = φ q g := by
      dsimp only [φ, g, eM, eN]
      exact congrArg (fun y ↦
        (Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ N)) ((α q).hom.hom y))
        ((Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ M)).symm_apply_apply
          x).symm
    rw [hφ]
    have hg : g = ∑ a : ι,
        (g ≫ e.hom ≫ biproduct.π (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a) ≫
        (biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫ e.inv) := by
      calc g = g ≫ e.hom ≫ (∑ a : ι,
            biproduct.π (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫
              biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a) ≫ e.inv := by
            rw [biproduct.total, Category.id_comp, e.hom_inv_id, Category.comp_id]
        _ = _ := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    conv_lhs => rw [hg]
    conv_rhs => rw [hg]
    rw [Preadditive.sum_comp, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hqa : q = p a
    · subst hqa
      obtain ⟨c, hc⟩ := hom_simpleBox_eq_smul_id k (p a).1 (p a).2
        (g ≫ e.hom ≫ biproduct.π (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a)
      rw [hc, Linear.smul_comp, Linear.smul_comp, Category.id_comp, map_smul]
      congr 1
      dsimp only [f]
      rw [Category.assoc, e.inv_hom_id_assoc, biproduct.ι_desc]
    · have h0 := hom_simpleBox_eq_zero_of_ne k hqa
        (g ≫ e.hom ≫ biproduct.π (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a)
      rw [h0, zero_comp, zero_comp, map_zero]

/-- When `C` and `D` have finitely many simple classes, `deligneYonedaFunctor` is essentially
surjective, hence an equivalence of categories. -/
instance instEssSurjDeligneYonedaFunctor [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    (deligneYonedaFunctor k (C := C) (D := D)).EssSurj where
  mem_essImage G := by
    classical
    let _ := Fintype.ofFinite (TauCeti.SimpleClasses C)
    let _ := Fintype.ofFinite (TauCeti.SimpleClasses D)
    let N := Fintype.card (TauCeti.SimpleClasses C × TauCeti.SimpleClasses D)
    let eIdx : (TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) ≃ Fin N := Fintype.equivFin _
    let m (q : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) : ℕ := Module.finrank k (G q)
    let M : DeligneProd k C D :=
      ⟨Σ i : Fin N, Fin (m (eIdx.symm i)),
        fun s ↦ (⟨(eIdx.symm s.1).1.repr, (eIdx.symm s.1).2.repr⟩ : ExternalTensorBox k C D)⟩
    refine ⟨M, ⟨?_⟩⟩
    have hcomp : ∀ q : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D,
        (deligneYonedaFunctor k (C := C) (D := D)).obj M q ≅ G q := fun q ↦ by
      have hdim : Module.finrank k ((deligneYonedaFunctor k (C := C) (D := D)).obj M q) =
          Module.finrank k (G q) := by
        change Module.finrank k (Shrink.{w} (deligneBox k q.1.repr q.2.repr ⟶ M)) = m q
        rw [(Shrink.linearEquiv.{w} k (deligneBox k q.1.repr q.2.repr ⟶ M)).finrank_eq]
        have heq : (deligneBox k q.1.repr q.2.repr ⟶ M) ≃ₗ[k]
            (∀ s : Σ i : Fin N, Fin (m (eIdx.symm i)),
              deligneBox k q.1.repr q.2.repr ⟶
                deligneBox k (eIdx.symm s.1).1.repr (eIdx.symm s.1).2.repr) :=
          { toFun := fun f s _ _ ↦ f PUnit.unit s
            invFun := fun g _ s ↦ g s PUnit.unit PUnit.unit
            left_inv := fun f ↦ by ext ⟨⟩ s; rfl
            right_inv := fun g ↦ by funext s; ext ⟨⟩ ⟨⟩; rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        rw [heq.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
        rw [Finset.sum_eq_single (eIdx q)]
        · simp only [Equiv.symm_apply_apply, finrank_hom_simpleBox, and_self, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        · intro i _ hi
          refine Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [finrank_hom_simpleBox]
          split_ifs with h12
          · exact False.elim (hi ((Equiv.symm_apply_eq eIdx).mp (Prod.ext h12.1 h12.2).symm))
          · rfl
        · simp
      exact (LinearEquiv.ofFinrankEq _ _ hdim).toFGModuleCatIso
    exact
      { hom := fun q ↦ (hcomp q).hom
        inv := fun q ↦ (hcomp q).inv
        hom_inv_id := funext fun q ↦ (hcomp q).hom_inv_id
        inv_hom_id := funext fun q ↦ (hcomp q).inv_hom_id }

/-- When `C` and `D` have finitely many simple classes, `deligneYonedaFunctor` is an equivalence. -/
instance instIsEquivalenceDeligneYonedaFunctor [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    (deligneYonedaFunctor k (C := C) (D := D)).IsEquivalence := { }

/-- The Yoneda equivalence between `DeligneProd k C D` and graded finite-dimensional `k`-vector
spaces indexed by `TauCeti.SimpleClasses C × TauCeti.SimpleClasses D`. -/
def deligneProdEquivGraded [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    DeligneProd k C D ≌
      GradedObject (TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) (FGModuleCat.{w} k) :=
  (deligneYonedaFunctor k (C := C) (D := D)).asEquivalence

/-- `DeligneProd k C D` is an abelian category when `C` and `D` are finite semisimple split
`k`-linear abelian categories with finitely many simple classes. -/
instance instAbelianDeligneProd [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] : Abelian (DeligneProd k C D) :=
  let _ : HasFiniteProducts (DeligneProd k C D) := inferInstance
  abelianOfEquivalence (deligneProdEquivGraded k (C := C) (D := D)).functor

/-- Every external product `deligneBox k S T` of simple objects `S : C`, `T : D` is simple in
`DeligneProd k C D`. -/
instance instSimpleDeligneBox (S : C) (T : D) [Simple S] [Simple T] :
    Simple (deligneBox k S T) := by
  let eST : deligneBox k S T ≅
      deligneBox k (TauCeti.SimpleClasses.classOf S).repr (TauCeti.SimpleClasses.classOf T).repr :=
    deligneBoxIso k (TauCeti.SimpleClasses.classOfReprIso S).symm
      (TauCeti.SimpleClasses.classOfReprIso T).symm
  have _ : Simple (deligneBox k (TauCeti.SimpleClasses.classOf S).repr
      (TauCeti.SimpleClasses.classOf T).repr) := by
    let q := (TauCeti.SimpleClasses.classOf S, TauCeti.SimpleClasses.classOf T)
    refine ⟨fun {Y} f hf ↦ ⟨fun _ h0 ↦ ?_, fun hne ↦ ?_⟩⟩
    · exact id_deligneBox_ne_zero k q.1 q.2
        ((IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero))
    · obtain ⟨ι, hι, p, ⟨e⟩⟩ := exists_iso_biproduct_simpleBox k Y
      let _ := hι
      have hex : ∃ a : ι, biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫
          e.inv ≫ f ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        rw [← cancel_epi e.inv]
        apply biproduct.hom_ext'
        intro a
        simpa [Category.assoc] using hall a
      obtain ⟨a, ha⟩ := hex
      have hpa : p a = q := by
        by_contra hne'
        exact ha (hom_simpleBox_eq_zero_of_ne k hne' _)
      let u : deligneBox k q.1.repr q.2.repr ⟶ deligneBox k q.1.repr q.2.repr :=
        eqToHom (congrArg (fun r ↦ deligneBox k r.1.repr r.2.repr) hpa.symm) ≫
          biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫ e.inv ≫ f
      obtain ⟨c, hc⟩ := hom_simpleBox_eq_smul_id k q.1 q.2 u
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        apply ha
        have h' := congrArg
          (eqToHom (congrArg (fun r ↦ deligneBox k r.1.repr r.2.repr) hpa) ≫ ·) hc
        simpa only [u, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, comp_zero] using h'
      let s : deligneBox k q.1.repr q.2.repr ⟶ Y :=
        c⁻¹ • (eqToHom (congrArg (fun r ↦ deligneBox k r.1.repr r.2.repr) hpa.symm) ≫
          biproduct.ι (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≫ e.inv)
      have hsf : s ≫ f = 𝟙 (deligneBox k q.1.repr q.2.repr) := by
        simp only [s, Linear.smul_comp, Category.assoc]
        change c⁻¹ • u = 𝟙 _
        rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hfs : f ≫ s = 𝟙 Y :=
        (cancel_mono f).mp (by rw [Category.assoc, hsf, Category.comp_id, Category.id_comp])
      exact ⟨⟨s, hfs, hsf⟩⟩
  exact Simple.of_iso eST

/-- `DeligneProd k C D` is finite semisimple. -/
instance instIsFiniteSemisimpleCategoryDeligneProd [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    TauCeti.IsFiniteSemisimpleCategory (DeligneProd k C D) where
  exists_biproduct_simples M := by
    obtain ⟨ι, hι, p, ⟨e⟩⟩ := exists_iso_biproduct_simpleBox k M
    let _ := hι
    exact ⟨ι, inferInstance, fun a ↦ deligneBox k (p a).1.repr (p a).2.repr,
      fun a ↦ instSimpleDeligneBox k (p a).1.repr (p a).2.repr, inferInstance, ⟨e⟩⟩

/-- The tensor unit `𝟙_ (DeligneProd k C D)` is simple whenever `𝟙_ C` and `𝟙_ D` are simple. -/
instance instSimpleTensorUnitDeligneProd
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [Simple (𝟙_ C)] [Simple (𝟙_ D)] :
    Simple (𝟙_ (DeligneProd k C D)) :=
  Simple.of_iso (deligneBoxUnitIso k)

/-- Every simple object in `DeligneProd k C D` is isomorphic to `deligneBox k S.repr T.repr` for a
unique pair `(S, T) : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D`. -/
theorem existsUnique_nonempty_iso_deligneBox [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] (U : DeligneProd k C D) [Simple U] :
    ∃! p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D,
      Nonempty (U ≅ deligneBox k p.1.repr p.2.repr) := by
  obtain ⟨ι, hι, p, ⟨e⟩⟩ := exists_iso_biproduct_simpleBox k U
  let _ := hι
  have hex : ∃ a : ι,
      e.hom ≫ biproduct.π (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : e.hom = 0 := biproduct.hom_ext _ _ fun a ↦ by simpa using hall a
    exact CategoryTheory.id_ne_zero U (by rw [← e.hom_inv_id, h0, zero_comp])
  obtain ⟨a, ha⟩ := hex
  have _ : IsIso (e.hom ≫ biproduct.π (fun b ↦ deligneBox k (p b).1.repr (p b).2.repr) a) :=
    isIso_of_hom_simple ha
  refine ⟨p a, ⟨asIso (e.hom ≫ biproduct.π _ a)⟩, ?_⟩
  rintro q ⟨hq⟩
  by_contra hne
  let iso : deligneBox k q.1.repr q.2.repr ≅ deligneBox k (p a).1.repr (p a).2.repr :=
    hq.symm ≪≫ asIso (e.hom ≫ biproduct.π _ a)
  have h0 : iso.hom = 0 := hom_simpleBox_eq_zero_of_ne k hne iso.hom
  exact id_deligneBox_ne_zero k q.1 q.2 (by rw [← iso.hom_inv_id, h0, zero_comp])

/-- Canonical bijection `TauCeti.SimpleClasses C × TauCeti.SimpleClasses D ≃
TauCeti.SimpleClasses (DeligneProd k C D)` sending `(S, T) ↦ [S.repr ⊠ T.repr]`. -/
def deligneSimpleClassesEquiv [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    TauCeti.SimpleClasses C × TauCeti.SimpleClasses D ≃
      TauCeti.SimpleClasses (DeligneProd k C D) where
  toFun p := TauCeti.SimpleClasses.classOf (deligneBox k p.1.repr p.2.repr)
  invFun U := (existsUnique_nonempty_iso_deligneBox k U.repr).choose
  left_inv p := by
    let U := TauCeti.SimpleClasses.classOf (deligneBox k p.1.repr p.2.repr)
    have hU := (existsUnique_nonempty_iso_deligneBox k U.repr).choose_spec
    have hp : Nonempty (U.repr ≅ deligneBox k p.1.repr p.2.repr) :=
      ⟨TauCeti.SimpleClasses.classOfReprIso (deligneBox k p.1.repr p.2.repr)⟩
    exact (hU.2 p hp).symm
  right_inv U := by
    have hU := (existsUnique_nonempty_iso_deligneBox k U.repr).choose_spec.1
    conv_rhs => rw [← TauCeti.SimpleClasses.classOf_repr U]
    exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨hU.some.symm⟩

@[simp]
theorem deligneSimpleClassesEquiv_apply [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)]
    (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) :
    deligneSimpleClassesEquiv k p =
      TauCeti.SimpleClasses.classOf (deligneBox k p.1.repr p.2.repr) := rfl

/-- Representative isomorphism for `deligneSimpleClassesEquiv`. -/
def deligneSimpleClassesEquivReprIso [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)]
    (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) :
    (deligneSimpleClassesEquiv k p).repr ≅ deligneBox k p.1.repr p.2.repr :=
  TauCeti.SimpleClasses.classOfReprIso (deligneBox k p.1.repr p.2.repr)

/-- `DeligneProd k C D` has finitely many simple isomorphism classes whenever `C` and `D` do. -/
instance instFiniteSimpleClassesDeligneProd [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    Finite (TauCeti.SimpleClasses (DeligneProd k C D)) :=
  Finite.of_equiv _ (deligneSimpleClassesEquiv k (C := C) (D := D))

/-- `Fintype` instance on `TauCeti.SimpleClasses (DeligneProd k C D)` inherited from `C` and `D`. -/
instance instFintypeSimpleClassesDeligneProd [Fintype (TauCeti.SimpleClasses C)]
    [Fintype (TauCeti.SimpleClasses D)] :
    Fintype (TauCeti.SimpleClasses (DeligneProd k C D)) :=
  Fintype.ofEquiv _ (deligneSimpleClassesEquiv k (C := C) (D := D))

/-- `DeligneProd k C D` is essentially small in universe `w` when `C` and `D` have finitely many
simple isomorphism classes. -/
instance instEssentiallySmallDeligneProd [Finite (TauCeti.SimpleClasses C)]
    [Finite (TauCeti.SimpleClasses D)] :
    EssentiallySmall.{w} (DeligneProd k C D) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hinj : Function.Injective
      (fun X : Skeleton (DeligneProd k C D) ↦ TauCeti.simpleMultiplicities X.out) := by
    intro X Y hXY
    rw [← Quotient.out_eq X, ← Quotient.out_eq Y]
    exact Quot.sound ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq X.out Y.out).2 hXY)
  classical
  let _ : Fintype (TauCeti.SimpleClasses (DeligneProd k C D)) := Fintype.ofFinite _
  obtain ⟨e⟩ := Fintype.truncEquivFin (TauCeti.SimpleClasses (DeligneProd k C D))
  have _ : Small.{w} (TauCeti.SimpleClasses (DeligneProd k C D) →₀ ℕ) :=
    small_of_injective (f := fun m : TauCeti.SimpleClasses (DeligneProd k C D) →₀ ℕ ↦
      fun i : Fin (Fintype.card (TauCeti.SimpleClasses (DeligneProd k C D))) ↦ m (e.symm i))
      fun m₁ m₂ h ↦ by ext S; simpa using congrFun h (e S)
  exact small_of_injective hinj

end SemisimpleDeligne

/-! ### Fusion Coefficients and Frobenius–Perron Dimensions -/

section FusionDeligne

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Finite (TauCeti.SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [TauCeti.IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ D)] [EssentiallySmall.{w} D] [Finite (TauCeti.SimpleClasses D)]

omit [RigidCategory C] [Simple (𝟙_ C)] [EssentiallySmall.{w} C]
  [RigidCategory D] [Simple (𝟙_ D)] [EssentiallySmall.{w} D] in
/-- Fusion coefficients multiply under the Deligne tensor product:
`N_{(S₁, T₁), (S₂, T₂)}^{(S₃, T₃)} = N_{S₁, S₂}^{S₃} * N_{T₁, T₂}^{T₃}`. -/
theorem fusionCoeff_deligneProd
    (S₁ S₂ S₃ : TauCeti.SimpleClasses C) (T₁ T₂ T₃ : TauCeti.SimpleClasses D) :
    TauCeti.fusionCoeff k (deligneSimpleClassesEquiv k (S₁, T₁))
      (deligneSimpleClassesEquiv k (S₂, T₂)) (deligneSimpleClassesEquiv k (S₃, T₃)) =
      TauCeti.fusionCoeff k S₁ S₂ S₃ * TauCeti.fusionCoeff k T₁ T₂ T₃ := by
  let e₁ := deligneSimpleClassesEquivReprIso k (S₁, T₁)
  let e₂ := deligneSimpleClassesEquivReprIso k (S₂, T₂)
  let e₃ := deligneSimpleClassesEquivReprIso k (S₃, T₃)
  let hIso : ((deligneSimpleClassesEquiv k (S₁, T₁)).repr ⊗
        (deligneSimpleClassesEquiv k (S₂, T₂)).repr ⟶
        (deligneSimpleClassesEquiv k (S₃, T₃)).repr) ≃ₗ[k]
      ((S₁.repr ⊗ S₂.repr ⟶ S₃.repr) ⊗[k] (T₁.repr ⊗ T₂.repr ⟶ T₃.repr)) :=
    (Linear.homCongr k (tensorIso e₁ e₂ ≪≫ deligneBoxTensorIso k S₁.repr S₂.repr T₁.repr T₂.repr)
      e₃).trans (deligneBoxHomLinearEquiv k (S₁.repr ⊗ S₂.repr) S₃.repr (T₁.repr ⊗ T₂.repr) T₃.repr)
  rw [TauCeti.fusionCoeff_def, TauCeti.fusionCoeff_def, TauCeti.fusionCoeff_def,
    hIso.finrank_eq, Module.finrank_tensorProduct]

/-- Frobenius–Perron dimensions of simple-box objects multiply:
`FPdim (S ⊠ T) = FPdim S * FPdim T`. -/
theorem frobeniusPerronDim_deligneBox_simple (S : TauCeti.SimpleClasses C)
    (T : TauCeti.SimpleClasses D) :
    TauCeti.frobeniusPerronDim.{w} k (deligneBox k S.repr T.repr) =
      TauCeti.frobeniusPerronDim.{w} k S.repr * TauCeti.frobeniusPerronDim.{w} k T.repr := by
  classical
  let _ := Fintype.ofFinite (TauCeti.SimpleClasses C)
  let _ := Fintype.ofFinite (TauCeti.SimpleClasses D)
  let e := deligneSimpleClassesEquiv k (C := C) (D := D)
  let b := TauCeti.SplitK0.simpleBasis (DeligneProd k C D)
  let f : TauCeti.SimpleClasses (DeligneProd k C D) → ℝ := fun U ↦
    TauCeti.frobeniusPerronDim.{w} k (e.symm U).1.repr *
      TauCeti.frobeniusPerronDim.{w} k (e.symm U).2.repr
  let χAdd : TauCeti.SplitK0.{w} (DeligneProd k C D) →+ ℝ :=
    (b.constr ℤ f).toAddMonoidHom
  have hχ_basis (U : TauCeti.SimpleClasses (DeligneProd k C D)) :
      χAdd (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) U) = f U :=
    b.constr_basis ℤ f U
  have hχ_one : χAdd 1 = 1 := by
    rw [TauCeti.SplitK0.one_eq_simpleBasis]
    have hunit : TauCeti.SimpleClasses.classOf (𝟙_ (DeligneProd k C D)) =
        e (TauCeti.SimpleClasses.classOf (𝟙_ C), TauCeti.SimpleClasses.classOf (𝟙_ D)) := by
      rw [deligneSimpleClassesEquiv_apply, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
      exact ⟨deligneBoxUnitIso k ≪≫ deligneBoxIso k
        (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)).symm
        (TauCeti.SimpleClasses.classOfReprIso (𝟙_ D)).symm⟩
    rw [hunit, hχ_basis]
    simp only [f, Equiv.symm_apply_apply]
    rw [TauCeti.frobeniusPerronDim_eq_of_iso k (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)),
      TauCeti.frobeniusPerronDim_eq_of_iso k (TauCeti.SimpleClasses.classOfReprIso (𝟙_ D)),
      TauCeti.frobeniusPerronDim_tensorUnit, TauCeti.frobeniusPerronDim_tensorUnit, mul_one]
  have hχ_mul_basis (U V : TauCeti.SimpleClasses (DeligneProd k C D)) :
      χAdd (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) U *
        TauCeti.SplitK0.simpleBasis (DeligneProd k C D) V) =
      χAdd (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) U) *
        χAdd (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) V) := by
    obtain ⟨⟨S₁, T₁⟩, rfl⟩ := e.surjective U
    obtain ⟨⟨S₂, T₂⟩, rfl⟩ := e.surjective V
    rw [TauCeti.SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k, map_sum]
    simp_rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, hχ_basis]
    rw [← Fintype.sum_equiv e
      (fun p ↦ (TauCeti.fusionCoeff k (e (S₁, T₁)) (e (S₂, T₂)) (e p) : ℝ) * f (e p))
      (fun U ↦ (TauCeti.fusionCoeff k (e (S₁, T₁)) (e (S₂, T₂)) U : ℝ) * f U)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [f, Equiv.symm_apply_apply]
    simp only [e, fusionCoeff_deligneProd, Nat.cast_mul]
    have hC := congrArg (TauCeti.SplitK0.frobeniusPerronChar.{w} k C)
      (TauCeti.SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k S₁ S₂)
    have hD := congrArg (TauCeti.SplitK0.frobeniusPerronChar.{w} k D)
      (TauCeti.SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k T₁ T₂)
    simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast,
      TauCeti.SplitK0.simpleBasis_apply, TauCeti.SplitK0.frobeniusPerronChar_of] at hC hD
    calc ∑ S₃ : TauCeti.SimpleClasses C, ∑ T₃ : TauCeti.SimpleClasses D,
            (TauCeti.fusionCoeff k S₁ S₂ S₃ : ℝ) * (TauCeti.fusionCoeff k T₁ T₂ T₃ : ℝ) *
              (TauCeti.frobeniusPerronDim.{w} k S₃.repr *
                TauCeti.frobeniusPerronDim.{w} k T₃.repr)
        = (∑ S₃ : TauCeti.SimpleClasses C,
            (TauCeti.fusionCoeff k S₁ S₂ S₃ : ℝ) * TauCeti.frobeniusPerronDim.{w} k S₃.repr) *
          (∑ T₃ : TauCeti.SimpleClasses D,
            (TauCeti.fusionCoeff k T₁ T₂ T₃ : ℝ) * TauCeti.frobeniusPerronDim.{w} k T₃.repr) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S₃ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T₃ _ ↦ by ring
      _ = (TauCeti.frobeniusPerronDim.{w} k S₁.repr *
            TauCeti.frobeniusPerronDim.{w} k S₂.repr) *
          (TauCeti.frobeniusPerronDim.{w} k T₁.repr *
            TauCeti.frobeniusPerronDim.{w} k T₂.repr) := by
          rw [← hC, ← hD]
      _ = _ := by ring
  let χ : TauCeti.SplitK0.{w} (DeligneProd k C D) →+* ℝ :=
    { toFun := χAdd
      map_one' := hχ_one
      map_zero' := χAdd.map_zero
      map_add' := χAdd.map_add
      map_mul' := fun x y ↦ by
        have hx : ∀ y, χAdd (x * y) = χAdd x * χAdd y := by
          have hl : ((χAdd.comp (AddMonoidHom.mulLeft x)).toIntLinearMap) =
              ((AddMonoidHom.mulLeft (χAdd x)).comp χAdd).toIntLinearMap :=
            b.ext fun V ↦ by
              have hl' : (χAdd.comp (AddMonoidHom.mulRight (b V))).toIntLinearMap =
                  ((AddMonoidHom.mulRight (χAdd (b V))).comp χAdd).toIntLinearMap :=
                b.ext fun U ↦ hχ_mul_basis U V
              exact LinearMap.congr_fun hl' x
          intro y
          exact LinearMap.congr_fun hl y
        exact hx y }
  have hχ_eq : χ = TauCeti.SplitK0.frobeniusPerronChar.{w} k (DeligneProd k C D) :=
    TauCeti.SplitK0.eq_frobeniusPerronChar.{w} k fun U ↦ by
      change χAdd (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) U) ≥ 0
      rw [hχ_basis]
      exact mul_nonneg (TauCeti.frobeniusPerronDim_nonneg.{w} k _)
        (TauCeti.frobeniusPerronDim_nonneg.{w} k _)
  have hval := DFunLike.congr_fun hχ_eq (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) (e (S, T)))
  have hL : χ (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) (e (S, T))) =
      TauCeti.frobeniusPerronDim.{w} k S.repr * TauCeti.frobeniusPerronDim.{w} k T.repr := by
    change χAdd (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) (e (S, T))) = _
    rw [hχ_basis]
    simp [f]
  have hR : TauCeti.SplitK0.frobeniusPerronChar.{w} k (DeligneProd k C D)
      (TauCeti.SplitK0.simpleBasis (DeligneProd k C D) (e (S, T))) =
      TauCeti.frobeniusPerronDim.{w} k (deligneBox k S.repr T.repr) := by
    rw [TauCeti.SplitK0.simpleBasis_apply, TauCeti.SplitK0.frobeniusPerronChar_of]
    exact TauCeti.frobeniusPerronDim_eq_of_iso k (deligneSimpleClassesEquivReprIso k (S, T))
  rw [← hR, ← hL, hval]

private lemma frobeniusPerronDim_biproduct_local
    {E : Type u₃} [Category.{v₃} E] [Abelian E] [Linear k E]
    [MonoidalCategory E] [MonoidalPreadditive E] [RigidCategory E]
    [TauCeti.IsFiniteSemisimpleCategory E] [∀ X Y : E, FiniteDimensional k (X ⟶ Y)]
    [Simple (𝟙_ E)] [EssentiallySmall.{w} E] [Finite (TauCeti.SimpleClasses E)]
    {ι : Type} [Fintype ι] (f : ι → E) [HasBiproduct f] :
    TauCeti.frobeniusPerronDim.{w} k (⨁ f) = ∑ i : ι, TauCeti.frobeniusPerronDim.{w} k (f i) := by
  let _ : HasFiniteBiproducts E := Abelian.hasFiniteBiproducts
  rw [← TauCeti.SplitK0.frobeniusPerronChar_of, TauCeti.SplitK0.of_biproduct, map_sum]
  simp_rw [TauCeti.SplitK0.frobeniusPerronChar_of]

/-- Frobenius–Perron dimensions multiply on arbitrary external box objects `deligneBox k X Y`:
`FPdim (X ⊠ Y) = FPdim X * FPdim Y`. -/
theorem frobeniusPerronDim_deligneBox (X : C) (Y : D) :
    TauCeti.frobeniusPerronDim.{w} k (deligneBox k X Y) =
      TauCeti.frobeniusPerronDim.{w} k X * TauCeti.frobeniusPerronDim.{w} k Y := by
  obtain ⟨ι₁, hι₁, f₁, hf₁, hbf₁, ⟨e₁⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  obtain ⟨ι₂, hι₂, f₂, hf₂, hbf₂, ⟨e₂⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Y
  let _ := hι₁; let _ := hι₂; let _ := hf₁; let _ := hf₂; let _ := hbf₁; let _ := hbf₂
  rw [TauCeti.frobeniusPerronDim_eq_of_iso k (deligneBoxIso k e₁ e₂ ≪≫
      deligneBoxBiproductIso k f₁ f₂),
    TauCeti.frobeniusPerronDim_eq_of_iso k e₁, TauCeti.frobeniusPerronDim_eq_of_iso k e₂,
    frobeniusPerronDim_biproduct_local, frobeniusPerronDim_biproduct_local,
    frobeniusPerronDim_biproduct_local, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let S := TauCeti.SimpleClasses.classOf (f₁ i)
  let T := TauCeti.SimpleClasses.classOf (f₂ j)
  rw [TauCeti.frobeniusPerronDim_eq_of_iso k (deligneBoxIso k
      (TauCeti.SimpleClasses.classOfReprIso (f₁ i)).symm
      (TauCeti.SimpleClasses.classOfReprIso (f₂ j)).symm),
    frobeniusPerronDim_deligneBox_simple k S T,
    TauCeti.frobeniusPerronDim_eq_of_iso k (TauCeti.SimpleClasses.classOfReprIso (f₁ i)),
    TauCeti.frobeniusPerronDim_eq_of_iso k (TauCeti.SimpleClasses.classOfReprIso (f₂ j))]

end FusionDeligne

section FusionDeligneGlobalDim

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Fintype (TauCeti.SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [TauCeti.IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ D)] [EssentiallySmall.{w} D] [Fintype (TauCeti.SimpleClasses D)]

/-- Global Frobenius–Perron dimensions multiply under the Deligne tensor product:
`FPdim (DeligneProd k C D) = FPdim C * FPdim D`. -/
theorem frobeniusPerronGlobalDim_deligneProd :
    TauCeti.frobeniusPerronGlobalDim.{w} k (DeligneProd k C D) =
      TauCeti.frobeniusPerronGlobalDim.{w} k C * TauCeti.frobeniusPerronGlobalDim.{w} k D := by
  rw [TauCeti.frobeniusPerronGlobalDim_def, TauCeti.frobeniusPerronGlobalDim_def,
    TauCeti.frobeniusPerronGlobalDim_def,
    ← Equiv.sum_comp (deligneSimpleClassesEquiv k (C := C) (D := D)), Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [TauCeti.frobeniusPerronDim_eq_of_iso k (deligneSimpleClassesEquivReprIso k (S, T)),
    frobeniusPerronDim_deligneBox_simple, mul_pow]

end FusionDeligneGlobalDim

/-! ### Categorical $S$-Matrix and Permanence of Modularity -/

section ModularDeligne

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [Finite (TauCeti.SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D]
  [TauCeti.IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ D)] [Finite (TauCeti.SimpleClasses D)]

omit [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D] in
/-- The scalar read of a pure-tensor endomorphism of `𝟙_ (DeligneProd k C D)` is the product of
the scalar reads in `C` and `D`. -/
private lemma endAlgEquiv_unit_deligneProd_tmul (f : 𝟙_ C ⟶ 𝟙_ C) (g : 𝟙_ D ⟶ 𝟙_ D)
    (h : 𝟙_ (DeligneProd k C D) ⟶ 𝟙_ (DeligneProd k C D))
    (hh : h PUnit.unit PUnit.unit = ExternalTensorBox.homMk (k := k) f g) :
    TauCeti.endAlgEquivOfSimple k (𝟙_ (DeligneProd k C D)) (End.of h) =
      TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of f) *
        TauCeti.endAlgEquivOfSimple k (𝟙_ D) (End.of g) := by
  let a := TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of f)
  let b := TauCeti.endAlgEquivOfSimple k (𝟙_ D) (End.of g)
  have hf : f = a • 𝟙 (𝟙_ C) :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := k) (End.of f)).symm
  have hg : g = b • 𝟙 (𝟙_ D) :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := k) (End.of g)).symm
  have hsmul : h = (a * b) • 𝟙 (𝟙_ (DeligneProd k C D)) := by
    ext ⟨⟩ ⟨⟩
    rw [hh, hf, hg]
    simp only [Mat_.smul_apply, Mat_.id_apply_self]
    change (a • 𝟙 (𝟙_ C)) ⊗ₜ[k] (b • 𝟙 (𝟙_ D)) =
      (a * b) • (𝟙 (𝟙_ C) ⊗ₜ[k] 𝟙 (𝟙_ D))
    rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul]
  exact (TauCeti.endAlgEquivOfSimple_apply_eq_iff (End.of h) (a * b)).mpr hsmul

/-- The categorical $S$-matrix of `DeligneProd k C D` is the Kronecker product of the
categorical $S$-matrices of `C` and `D`. -/
theorem categoricalSMatrix_deligneProd
    (p q : TauCeti.SimpleClasses C × TauCeti.SimpleClasses D) :
    categoricalSMatrix k (DeligneProd k C D)
        (deligneSimpleClassesEquiv k p) (deligneSimpleClassesEquiv k q) =
      categoricalSMatrix k C p.1 q.1 * categoricalSMatrix k D p.2 q.2 := by
  rw [categoricalSMatrix_apply, categoricalSMatrix_apply, categoricalSMatrix_apply]
  have hiso : hopfLink (deligneSimpleClassesEquiv k p).repr (deligneSimpleClassesEquiv k q).repr =
      hopfLink (deligneBox k p.1.repr p.2.repr) (deligneBox k q.1.repr q.2.repr) :=
    hopfLink_eq_of_iso (deligneSimpleClassesEquivReprIso k p)
      (deligneSimpleClassesEquivReprIso k q)
  rw [hiso]
  refine endAlgEquiv_unit_deligneProd_tmul k (hopfLink p.1.repr q.1.repr)
    (hopfLink p.2.repr q.2.repr) _ ?_
  rw [deligneBox_def, deligneBox_def, Mat_.hopfLink_embedding_apply,
    ExternalTensorBox.hopfLink_eq_tmul]

end ModularDeligne

section ModularDeligneIff

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [Fintype (TauCeti.SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [BraidedCategory D] [RigidCategory D] [TauCeti.PivotalCategory D] [TauCeti.SphericalCategory D]
  [TauCeti.IsFiniteSemisimpleCategory D] [∀ X Y : D, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ D)] [Fintype (TauCeti.SimpleClasses D)]

/-- **Permanence of modularity under Deligne tensor products**: `DeligneProd k C D` is modular if
and only if both `C` and `D` are modular. -/
theorem isModularCategory_deligneProd_iff :
    IsModularCategory k (DeligneProd k C D) ↔
      IsModularCategory k C ∧ IsModularCategory k D := by
  classical
  let e := deligneSimpleClassesEquiv k (C := C) (D := D)
  have hM : (categoricalSMatrix k (DeligneProd k C D)).submatrix e e =
      Matrix.kroneckerMap (· * ·) (categoricalSMatrix k C) (categoricalSMatrix k D) := by
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact categoricalSMatrix_deligneProd k p q
  have hdet : (categoricalSMatrix k (DeligneProd k C D)).det =
      (categoricalSMatrix k C).det ^ Fintype.card (TauCeti.SimpleClasses D) *
        (categoricalSMatrix k D).det ^ Fintype.card (TauCeti.SimpleClasses C) := by
    rw [← Matrix.det_reindex_self e.symm (categoricalSMatrix k (DeligneProd k C D))]
    change ((categoricalSMatrix k (DeligneProd k C D)).submatrix e e).det = _
    rw [hM, Matrix.det_kronecker]
  have hposC : 0 < Fintype.card (TauCeti.SimpleClasses C) :=
    Fintype.card_pos_iff.mpr ⟨TauCeti.SimpleClasses.classOf (𝟙_ C)⟩
  have hposD : 0 < Fintype.card (TauCeti.SimpleClasses D) :=
    Fintype.card_pos_iff.mpr ⟨TauCeti.SimpleClasses.classOf (𝟙_ D)⟩
  rw [isModularCategory_iff, isModularCategory_iff, isModularCategory_iff, hdet,
    mul_ne_zero_iff, pow_ne_zero_iff hposD.ne', pow_ne_zero_iff hposC.ne']

end ModularDeligneIff

/-! ### Bilinear Tensor Functors Out of `DeligneProd k C D` -/

section DeligneTensorFunctor

variable {k : Type w} [CommRing k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [HasFiniteBiproducts E]
variable [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The additive `k`-linear functor `DeligneProd k C D ⥤ E` induced by `(X, Y) ↦ F₁ X ⊗ F₂ Y`
via `Mat_.lift (externalBoxTensorFunctor F₁ F₂)`. -/
def deligneTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] :
    DeligneProd k C D ⥤ E :=
  Mat_.lift (externalBoxTensorFunctor (k := k) F₁ F₂)

/-- `deligneTensorFunctor F₁ F₂` is additive. -/
instance instAdditiveDeligneTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] :
    (deligneTensorFunctor (k := k) F₁ F₂).Additive :=
  inferInstanceAs (Mat_.lift (externalBoxTensorFunctor (k := k) F₁ F₂)).Additive

/-- `deligneTensorFunctor F₁ F₂` is `k`-linear. -/
instance instLinearDeligneTensorFunctor (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] :
    Functor.Linear k (deligneTensorFunctor (k := k) F₁ F₂) :=
  inferInstanceAs (Functor.Linear k (Mat_.lift (externalBoxTensorFunctor (k := k) F₁ F₂)))

/-- Canonical isomorphism `(deligneTensorFunctor F₁ F₂).obj (deligneBox k X Y) ≅
F₁.obj X ⊗ F₂.obj Y`. -/
def deligneTensorFunctorObjBoxIso (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂] (X : C) (Y : D) :
    (deligneTensorFunctor (k := k) F₁ F₂).obj (deligneBox k X Y) ≅ F₁.obj X ⊗ F₂.obj Y :=
  (Mat_.embeddingLiftIso (externalBoxTensorFunctor (k := k) F₁ F₂)).app ⟨X, Y⟩

/-- Strong monoidal structure on `deligneTensorFunctor F₁ F₂` when `C, D, E` are linear monoidal,
`E` is braided, and `F₁, F₂` are strong monoidal. -/
instance instMonoidalDeligneTensorFunctor
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [BraidedCategory E]
    (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Monoidal] [F₂.Monoidal] :
    (deligneTensorFunctor (k := k) F₁ F₂).Monoidal :=
  Mat_.liftMonoidal (externalBoxTensorFunctor (k := k) F₁ F₂)

/-- Braided strong monoidal structure on `deligneTensorFunctor F₁ F₂` when `C, D, E` are braided
and `F₁, F₂` are braided functors whose images braided-centralize each other. -/
@[instance_reducible]
def deligneTensorFunctorBraided
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D]
    [BraidedCategory E]
    (F₁ : C ⥤ E) (F₂ : D ⥤ E)
    [F₁.Additive] [Functor.Linear k F₁] [F₂.Additive] [Functor.Linear k F₂]
    [F₁.Braided] [F₂.Braided]
    (hcent : ∀ (X : C) (Y : D), BraidedCentralizes (F₁.obj X) (F₂.obj Y)) :
    (deligneTensorFunctor (k := k) F₁ F₂).Braided :=
  let _ : (externalBoxTensorFunctor (k := k) F₁ F₂).Braided :=
    externalBoxTensorFunctorBraided (k := k) F₁ F₂ hcent
  Mat_.liftBraided (externalBoxTensorFunctor (k := k) F₁ F₂)

end DeligneTensorFunctor

end CategoryTheory
