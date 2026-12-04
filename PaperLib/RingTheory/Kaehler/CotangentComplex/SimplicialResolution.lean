module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Augmented
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Simplicial

/-!
# Comonadic Simplicial Resolutions, Extra Degeneracies, and Standard Polynomial Resolutions

Functorial augmented comonadic simplicial resolutions, slice simplicial objects, canonical left-end
extra degeneracies on underlying resolutions of adjunctions, dual right-end contractions and their
slice lifts on free objects, and the standard augmented simplicial polynomial resolution of
commutative `R`-algebras:

1. **Augmented slice simplicial objects** (`PaperLib.CategoryTheory.SimplicialObject.Augmented`):
   `toOver`, `toOverAugmented`, `toOverMap`, and `toOverMapOfId`.
2. **Right-end contractions**
   (`PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction`):
   `RightContraction`, functoriality `RightContraction.map`, automatic slice lifts
   `RightContraction.toOverAugmented`, chain contraction `RightContraction.homotopyEquiv`, and
   abelian homology consequences.
3. **Augmented comonadic resolutions and adjunctions** (`PaperLib.CategoryTheory.Comonad`,
   `PaperLib.CategoryTheory.Adjunction`): `overSimplicialResolution`,
   `overAugmentedSimplicialResolution`, `extraDegeneracyAugmentedSimplicialResolution`,
   `homotopyEquivAugmentedSimplicialResolution`, `rightContractionFree`, and
   `overRightContractionFree`.
4. **Standard simplicial polynomial resolutions** (`PaperLib.CommAlgCat`):
   `polynomialSliceResolution`, `polynomialOverAugmentedResolution`, `polynomialBarHomotopyEquiv`,
   `polynomialModuleHomologyZeroLinearEquiv`, and `polynomialOverRightContractionFree`.

## Main declarations

- `PaperLib.CategoryTheory.SimplicialObject.Augmented.toOver`, `toOverAugmented`, `toOverMap`,
  `toOverMapOfId`: slice simplicial objects and induced morphisms.
- `PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction`, `RightContraction.map`,
  `RightContraction.toOverAugmented`, `RightContraction.homotopyEquiv`,
  `RightContraction.homologyZeroIso`, `RightContraction.isZero_homology_succ`: right-end
  contractions, functoriality, slice lifts, and chain homotopy equivalences.
- `PaperLib.CategoryTheory.Comonad.simplicialResolution_δ_zero_comp_ε`,
  `PaperLib.CategoryTheory.Comonad.simplicialResolution_map_comp_ε`, `overSimplicialResolution`,
  `overAugmentedSimplicialResolution`, `rightContractionOfSection`: augmented comonadic simplicial
  resolutions, slice resolutions, and section contractions.
- `PaperLib.CategoryTheory.Adjunction.extraDegeneracyAugmentedSimplicialResolution`,
  `extraDegeneracyMapAugmentedSimplicialResolution`, `homotopyEquivAugmentedSimplicialResolution`,
  `homologyZeroIsoAugmentedSimplicialResolution`,
  `isZero_homology_succ_augmentedSimplicialResolution`, `rightContractionFree`,
  `overRightContractionFree`: left-end extra degeneracies and free-object slice contractions.
- `PaperLib.CommAlgCat.polynomialSliceResolution`, `polynomialOverAugmentedResolution`,
  `polynomialBarHomotopyEquiv`, `polynomialBarHomologyZeroIso`, `isZero_polynomialBarHomology_succ`,
  `polynomialModuleHomologyZeroLinearEquiv`, `polynomialRightContractionFree`,
  `polynomialOverRightContractionFree`: standard polynomial resolutions, linearized bar
  contractibility, `H_0` module exactness, and free contractions.

## References

- [D. G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics No. 43,
  Springer, doi:10.1007/bfb0097438.
- [L. Illusie, *Complexe Cotangent et Déformations I*][illusie_1971] (1971), Lecture Notes in
  Mathematics No. 239, Springer, doi:10.1007/bfb0059052.
- [C. A. Weibel, *An Introduction to Homological Algebra*][weibel_1994] (1994), Cambridge
  University Press, doi:10.1017/cbo9781139644136.
- [The Stacks Project Authors, *Stacks Project*][stacks-project], Tag 08PM.
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  Opposite AlgebraicTopology
open scoped Simplicial

/-! ### 1. Augmented slice simplicial objects -/

namespace PaperLib.CategoryTheory.SimplicialObject.Augmented

open _root_.CategoryTheory.SimplicialObject.Augmented

section Over

universe v u
variable {C : Type u} [Category.{v} C]

/-- Slice simplicial object in `Over Y.right` sending `op ⦋n⦌ ↦ Over.mk (Y.hom.app (op ⦋n⦌))`. -/
@[expose]
def toOver (Y : _root_.CategoryTheory.SimplicialObject.Augmented C) :
    _root_.CategoryTheory.SimplicialObject (Over Y.right) where
  obj n := Over.mk (Y.hom.app n)
  map f := Over.homMk (Y.left.map f) (by simp)

/-- Unfolding lemma for `toOver` in terms of `Over.mk` and `Over.homMk`. -/
lemma toOver_def (Y : _root_.CategoryTheory.SimplicialObject.Augmented C) :
    toOver Y = { obj := fun n ↦ Over.mk (Y.hom.app n),
                 map := fun f ↦ Over.homMk (Y.left.map f) (by simp) } := rfl

/-- The underlying object of `toOver Y` at simplex `n` is `Y.left.obj n`. -/
@[simp, grind =]
lemma toOver_obj_left (Y : _root_.CategoryTheory.SimplicialObject.Augmented C)
    (n : SimplexCategoryᵒᵖ) :
    ((toOver Y).obj n).left = Y.left.obj n := rfl

/-- The slice structure map of `toOver Y` at simplex `n` is `Y.hom.app n`. -/
@[simp, grind =]
lemma toOver_obj_hom (Y : _root_.CategoryTheory.SimplicialObject.Augmented C)
    (n : SimplexCategoryᵒᵖ) :
    ((toOver Y).obj n).hom = Y.hom.app n := rfl

/-- The underlying morphism of `(toOver Y).map f` is `Y.left.map f`. -/
@[simp, grind =]
lemma toOver_map_left (Y : _root_.CategoryTheory.SimplicialObject.Augmented C)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((toOver Y).map f).left = Y.left.map f := rfl

/-- The underlying morphism of the `i`-th face map of `toOver Y` is `Y.left.δ i`. -/
@[simp, grind =]
lemma toOver_δ_left (Y : _root_.CategoryTheory.SimplicialObject.Augmented C)
    {n : ℕ} (i : Fin (n + 2)) :
    ((toOver Y).δ i).left = Y.left.δ i := rfl

/-- The underlying morphism of the `i`-th degeneracy map of `toOver Y` is `Y.left.σ i`. -/
@[simp, grind =]
lemma toOver_σ_left (Y : _root_.CategoryTheory.SimplicialObject.Augmented C)
    {n : ℕ} (i : Fin (n + 1)) :
    ((toOver Y).σ i).left = Y.left.σ i := rfl

/-- The slice simplicial object `toOver Y` augmented to `Over.mk (𝟙 Y.right)` via
`Over.homMk (Y.hom.app (op ⦋0⦌))`. -/
@[expose]
def toOverAugmented (Y : _root_.CategoryTheory.SimplicialObject.Augmented C) :
    _root_.CategoryTheory.SimplicialObject.Augmented (Over Y.right) :=
  _root_.CategoryTheory.SimplicialObject.augment (toOver Y) (Over.mk (𝟙 Y.right))
    (Over.homMk (Y.hom.app (op ⦋0⦌)) (comp_id _))
    (fun _ g₁ g₂ ↦ by
      ext; dsimp
      have h₁ := Y.hom.naturality g₁.op
      have h₂ := Y.hom.naturality g₂.op
      dsimp at h₁ h₂; rw [comp_id] at h₁ h₂
      exact h₁.trans h₂.symm)

/-- The simplicial part of `toOverAugmented Y` is `toOver Y`. -/
@[simp, grind =]
lemma toOverAugmented_left (Y : _root_.CategoryTheory.SimplicialObject.Augmented C) :
    (toOverAugmented Y).left = toOver Y := rfl

/-- The augmentation target of `toOverAugmented Y` is `Over.mk (𝟙 Y.right)`. -/
@[simp, grind =]
lemma toOverAugmented_right (Y : _root_.CategoryTheory.SimplicialObject.Augmented C) :
    (toOverAugmented Y).right = Over.mk (𝟙 Y.right) := rfl

/-- The underlying morphism of the augmentation of `toOverAugmented Y` at simplex `n` is
`Y.hom.app n`. -/
@[simp, grind =]
lemma toOverAugmented_hom_app_left (Y : _root_.CategoryTheory.SimplicialObject.Augmented C)
    (n : SimplexCategoryᵒᵖ) :
    ((toOverAugmented Y).hom.app n).left = Y.hom.app n := by
  dsimp [toOverAugmented]
  have h := Y.hom.naturality (SimplexCategory.const ⦋0⦌ n.unop 0).op
  dsimp at h; rw [comp_id] at h; exact h

/-- Slice simplicial morphism induced by `f : Y ⟶ Y'` along `Over.map f.right`. -/
def toOverMap {Y Y' : _root_.CategoryTheory.SimplicialObject.Augmented C} (f : Y ⟶ Y') :
    toOver Y ⋙ Over.map f.right ⟶ toOver Y' where
  app n := Over.homMk (f.left.app n) (w_app f n)
  naturality _ _ g := by ext; exact f.left.naturality g

/-- The underlying morphism of `(toOverMap f).app n` is `f.left.app n`. -/
@[simp, grind =]
lemma toOverMap_app_left {Y Y' : _root_.CategoryTheory.SimplicialObject.Augmented C} (f : Y ⟶ Y')
    (n : SimplexCategoryᵒᵖ) : ((toOverMap f).app n).left = f.left.app n := by rfl

/-- Slice simplicial morphism in `SimplicialObject (Over X)` induced by `f : Y ⟶ Y'` when
`f.right = eqToHom _` (in particular `f.right = 𝟙 X`). -/
def toOverMapOfId {X : C} {Y Y' : _root_.CategoryTheory.SimplicialObject.Augmented C} (f : Y ⟶ Y')
    (hY : Y.right = X := by rfl) (hY' : Y'.right = X := by rfl)
    (hf : f.right = eqToHom (hY.trans hY'.symm) := by rfl) :
    toOver Y ⋙ Over.map (eqToHom hY) ⟶ toOver Y' ⋙ Over.map (eqToHom hY') where
  app n := Over.homMk (f.left.app n) (by dsimp; rw [← assoc, w_app f n, assoc, hf, eqToHom_trans])
  naturality _ _ g := by ext; exact f.left.naturality g

/-- The underlying morphism of `(toOverMapOfId f hY hY' hf).app n` is `f.left.app n`. -/
@[simp, grind =]
lemma toOverMapOfId_app_left {X : C} {Y Y' : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (f : Y ⟶ Y') (hY : Y.right = X) (hY' : Y'.right = X)
    (hf : f.right = eqToHom (hY.trans hY'.symm)) (n : SimplexCategoryᵒᵖ) :
    ((toOverMapOfId f hY hY' hf).app n).left = f.left.app n := by rfl

end Over

/-! ### 2. Right-end contractions and preadditive chain homotopy equivalences -/

section RightContraction

universe v u
variable {C : Type u} [Category.{v} C]

/-- A right-end contraction on `Y : SimplicialObject.Augmented C`, dual to `ExtraDegeneracy`:
`t' : Y.right ⟶ Y.left _⦋0⦌` splits the augmentation and `t n : Y.left _⦋n⦌ ⟶ Y.left _⦋n + 1⦌`
splits `δ (Fin.last (n + 1))` while commuting with `δ i.castSucc`. -/
@[ext]
structure RightContraction (Y : _root_.CategoryTheory.SimplicialObject.Augmented C) where
  /-- The degree-zero section of the augmentation. -/
  t' : Y.right ⟶ Y.left _⦋0⦌
  /-- The family of right-end contracting operators in each simplicial degree. -/
  t : ∀ n : ℕ, Y.left _⦋n⦌ ⟶ Y.left _⦋n + 1⦌
  /-- The morphism `t'` splits the degree-zero augmentation. -/
  t'_comp_ε : dsimp% t' ≫ Y.hom.app (op ⦋0⦌) = 𝟙 Y.right := by cat_disch
  /-- In degree `0`, `t 0` followed by `δ 0` equals the projection composed with `t'`. -/
  t₀_comp_δ₀ : dsimp% t 0 ≫ Y.left.δ 0 = Y.hom.app (op ⦋0⦌) ≫ t' := by cat_disch
  /-- In every degree `n`, `t n` splits the last face `δ (Fin.last (n + 1))`. -/
  t_comp_δ_last : ∀ n : ℕ, t n ≫ Y.left.δ (Fin.last (n + 1)) = 𝟙 _ := by cat_disch
  /-- The operators `t` commute with every non-last face `δ i.castSucc`. -/
  t_comp_δ_castSucc :
    ∀ (n : ℕ) (i : Fin (n + 2)), t (n + 1) ≫ Y.left.δ i.castSucc = Y.left.δ i ≫ t n := by
      cat_disch

namespace RightContraction

attribute [reassoc] t₀_comp_δ₀ t_comp_δ_castSucc
attribute [reassoc (attr := simp)] t'_comp_ε t_comp_δ_last

/-- Any functor `Ψ : C ⥤ E` preserves right-end contractions on augmented simplicial objects. -/
def map {E : Type*} [Category* E] {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) (Ψ : C ⥤ E) :
    RightContraction (((whiskering _ _).obj Ψ).obj Y) where
  t' := Ψ.map rc.t'
  t n := Ψ.map (rc.t n)
  t'_comp_ε := by
    dsimp [whiskering, whiskeringObj]; rw [Functor.constComp_hom_app]; dsimp
    rw [comp_id, ← Ψ.map_comp, rc.t'_comp_ε, Ψ.map_id]
  t₀_comp_δ₀ := by
    dsimp [whiskering, whiskeringObj, _root_.CategoryTheory.SimplicialObject.δ]
    rw [Functor.constComp_hom_app]; dsimp
    rw [comp_id, ← Ψ.map_comp, ← Ψ.map_comp]; exact congrArg Ψ.map rc.t₀_comp_δ₀
  t_comp_δ_last n := by
    dsimp [whiskering, whiskeringObj, _root_.CategoryTheory.SimplicialObject.δ]
    rw [← Ψ.map_comp, ← Ψ.map_id]; exact congrArg Ψ.map (rc.t_comp_δ_last n)
  t_comp_δ_castSucc n i := by
    dsimp [whiskering, whiskeringObj, _root_.CategoryTheory.SimplicialObject.δ]
    rw [← Ψ.map_comp, ← Ψ.map_comp]; exact congrArg Ψ.map (rc.t_comp_δ_castSucc n i)

/-- The degree-zero section of `rc.map Ψ` is `Ψ.map rc.t'`. -/
@[simp, grind =]
lemma map_t' {E : Type*} [Category* E] {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) (Ψ : C ⥤ E) : (rc.map Ψ).t' = Ψ.map rc.t' := by rfl

/-- The degree-`n` contracting operator of `rc.map Ψ` is `Ψ.map (rc.t n)`. -/
@[simp, grind =]
lemma map_t {E : Type*} [Category* E] {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) (Ψ : C ⥤ E) (n : ℕ) : (rc.map Ψ).t n = Ψ.map (rc.t n) := by rfl

/-- Every operator `rc.t n` commutes with the augmentation projections to `Y.right`. -/
@[reassoc (attr := simp)]
lemma t_comp_hom_app {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) :
    ∀ n : ℕ, rc.t n ≫ Y.hom.app (op ⦋n + 1⦌) = Y.hom.app (op ⦋n⦌)
  | 0 => by
    have hδ : Y.left.δ (0 : Fin 2) ≫ Y.hom.app (op ⦋0⦌) = Y.hom.app (op ⦋1⦌) := by
      simp [_root_.CategoryTheory.SimplicialObject.δ]
    rw [← hδ, ← assoc, rc.t₀_comp_δ₀, assoc, rc.t'_comp_ε, comp_id]
  | n + 1 => by
    have hδ0 : Y.left.δ (0 : Fin (n + 2)) ≫ Y.hom.app (op ⦋n⦌) = Y.hom.app (op ⦋n + 1⦌) := by
      simp [_root_.CategoryTheory.SimplicialObject.δ]
    have hδ1 : Y.left.δ (0 : Fin (n + 3)) ≫ Y.hom.app (op ⦋n + 1⦌) = Y.hom.app (op ⦋n + 2⦌) := by
      simp [_root_.CategoryTheory.SimplicialObject.δ]
    have hcast : (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc := rfl
    rw [← hδ1, ← assoc, hcast, rc.t_comp_δ_castSucc n 0, assoc, rc.t_comp_hom_app n, hδ0]

/-- Every right-end contraction on `Y` lifts automatically to a right-end contraction on
`toOverAugmented Y` in `Over Y.right`. -/
def toOverAugmented {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) :
    RightContraction (Augmented.toOverAugmented Y) where
  t' := Over.homMk rc.t' rc.t'_comp_ε
  t n := Over.homMk (rc.t n) (rc.t_comp_hom_app n)
  t'_comp_ε := by
    ext; simp only [Augmented.toOverAugmented_hom_app_left, Over.comp_left, Over.id_left]
    exact rc.t'_comp_ε
  t₀_comp_δ₀ := by
    ext
    simp only [Augmented.toOverAugmented_hom_app_left, Over.comp_left,
      Augmented.toOverAugmented_left, Augmented.toOver_δ_left]
    exact rc.t₀_comp_δ₀
  t_comp_δ_last n := by ext; exact rc.t_comp_δ_last n
  t_comp_δ_castSucc n i := by ext; exact rc.t_comp_δ_castSucc n i

/-- The underlying morphism of the degree-zero section of `rc.toOverAugmented` is `rc.t'`. -/
@[simp, grind =]
lemma toOverAugmented_t'_left {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) :
    rc.toOverAugmented.t'.left = rc.t' := by rfl

/-- The underlying morphism of the degree-`n` operator of `rc.toOverAugmented` is `rc.t n`. -/
@[simp, grind =]
lemma toOverAugmented_t_left {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) (n : ℕ) :
    (rc.toOverAugmented.t n).left = rc.t n := by rfl

/-- In a preadditive category `C` with zero object, a right-end contraction on `Y` induces an
explicit chain homotopy equivalence between `AlternatingFaceMapComplex.obj Y.left` and
`(ChainComplex.single₀ C).obj Y.right` via `h_n = (-1)^n • rc.t n`. -/
noncomputable def homotopyEquiv [Preadditive C] [HasZeroObject C]
    {Y : _root_.CategoryTheory.SimplicialObject.Augmented C} (rc : RightContraction Y) :
    HomotopyEquiv (AlternatingFaceMapComplex.obj (drop.obj Y))
      ((ChainComplex.single₀ C).obj (point.obj Y)) where
  hom := AlternatingFaceMapComplex.ε.app Y
  inv := (ChainComplex.fromSingle₀Equiv _ _).symm (by exact rc.t')
  homotopyInvHomId := Homotopy.ofEq (by
    ext; simp [dsimp% ChainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := AlternatingFaceMapComplex.obj Y.left)])
  homotopyHomInvId :=
    { hom i := Pi.single (i + 1) (((-1 : ℤ) ^ i) • rc.t i)
      zero i j hij := Pi.single_eq_of_ne (Ne.symm hij) _
      comm i := by
        cases i with
        | zero =>
          rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex]
          have h1 : rc.t 0 ≫ Y.left.δ 1 = 𝟙 (Y.left _⦋0⦌) := rc.t_comp_δ_last 0
          simp [dsimp% ChainComplex.fromSingle₀Equiv_symm_apply_f_zero
            (C := AlternatingFaceMapComplex.obj Y.left), Fin.sum_univ_two, rc.t₀_comp_δ₀, h1]
        | succ i =>
          rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex]; dsimp
          rw [Pi.single_eq_same, Pi.single_eq_same, AlternatingFaceMapComplex.obj_d_eq,
            AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_castSucc (n := i + 2),
            Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
            rc.t_comp_δ_castSucc, rc.t_comp_δ_last (i + 1), smul_smul, zero_comp]
          have hsum :
              (∑ x : Fin (i + 2), ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (x : ℕ)) • (Y.left.δ x ≫ rc.t i)) +
              (∑ x : Fin (i + 2), ((-1 : ℤ) ^ (x.castSucc : ℕ) * (-1 : ℤ) ^ (i + 1)) •
                (Y.left.δ x ≫ rc.t i)) = 0 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_eq_zero; intro x _
            rw [Fin.val_castSucc, ← add_smul]
            have hsign : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (x : ℕ) +
                (-1 : ℤ) ^ (x : ℕ) * (-1 : ℤ) ^ (i + 1) = 0 := by
              rw [pow_succ, mul_comm ((-1 : ℤ) ^ (x : ℕ))]; simp
            rw [hsign, zero_smul]
          have hlast : ((-1 : ℤ) ^ (Fin.last (i + 2) : ℕ) * (-1 : ℤ) ^ (i + 1)) •
              (𝟙 (Y.left _⦋i + 1⦌)) = -𝟙 (Y.left _⦋i + 1⦌) := by
            rw [Fin.val_last, ← pow_add]
            have hodd : Odd ((i + 2) + (i + 1)) := ⟨i + 1, by omega⟩
            rw [hodd.neg_one_pow, neg_one_zsmul]
          rw [hlast, ← add_assoc, hsum, zero_add, neg_add_cancel] }

/-- The forward chain map of `rc.homotopyEquiv` is the augmentation
`AlternatingFaceMapComplex.ε`. -/
@[simp, grind =]
lemma homotopyEquiv_hom [Preadditive C] [HasZeroObject C]
    {Y : _root_.CategoryTheory.SimplicialObject.Augmented C} (rc : RightContraction Y) :
    rc.homotopyEquiv.hom = AlternatingFaceMapComplex.ε.app Y := by rfl

/-- The inverse chain map of `rc.homotopyEquiv` is induced in degree `0` by `rc.t'`. -/
@[simp, grind =]
lemma homotopyEquiv_inv [Preadditive C] [HasZeroObject C]
    {Y : _root_.CategoryTheory.SimplicialObject.Augmented C} (rc : RightContraction Y) :
    rc.homotopyEquiv.inv = (ChainComplex.fromSingle₀Equiv _ _).symm (by exact rc.t') := by rfl

/-- In an abelian category, a right-end contraction on `Y` gives `H_0(K(Y)) ≅ Y.right`. -/
noncomputable def homologyZeroIso [Abelian C]
    {Y : _root_.CategoryTheory.SimplicialObject.Augmented C} (rc : RightContraction Y) :
    (AlternatingFaceMapComplex.obj Y.left).homology 0 ≅ Y.right :=
  rc.homotopyEquiv.toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 Y.right

/-- In an abelian category, a right-end contraction on `Y` kills `H_{n+1}(K(Y))` for all `n`. -/
lemma isZero_homology_succ [Abelian C] {Y : _root_.CategoryTheory.SimplicialObject.Augmented C}
    (rc : RightContraction Y) (n : ℕ) :
    IsZero ((AlternatingFaceMapComplex.obj Y.left).homology (n + 1)) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ 0 Y.right (n + 1)
    (Nat.succ_ne_zero n)) (rc.homotopyEquiv.toHomologyIso (n + 1))

end RightContraction

end RightContraction

section ExtraDegeneracyHomology

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A]

/-- In an abelian category, an extra degeneracy on `Y` identifies `H_0(K(Y))` with `Y.right`. -/
noncomputable def ExtraDegeneracy.homologyZeroIso
    {Y : _root_.CategoryTheory.SimplicialObject.Augmented A}
    (ed : ExtraDegeneracy Y) :
    (AlternatingFaceMapComplex.obj Y.left).homology 0 ≅ Y.right :=
  ed.homotopyEquiv.toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 Y.right

/-- In an abelian category, an extra degeneracy on `Y` kills `H_{n+1}(K(Y))` for all `n`. -/
lemma ExtraDegeneracy.isZero_homology_succ
    {Y : _root_.CategoryTheory.SimplicialObject.Augmented A}
    (ed : ExtraDegeneracy Y) (n : ℕ) :
    IsZero ((AlternatingFaceMapComplex.obj Y.left).homology (n + 1)) :=
  IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ 0 Y.right (n + 1)
    (Nat.succ_ne_zero n)) (ed.homotopyEquiv.toHomologyIso (n + 1))

end ExtraDegeneracyHomology

end PaperLib.CategoryTheory.SimplicialObject.Augmented

/-! ### 3. Augmented comonadic simplicial resolutions -/

namespace PaperLib.CategoryTheory.Comonad

open _root_.CategoryTheory.Comonad

universe v u
variable {C : Type u} [Category.{v} C]

/-- The degree-one faces of `G.simplicialResolution.obj X` are coequalized by `G.ε.app X`. -/
lemma simplicialResolution_δ_zero_comp_ε (G : _root_.CategoryTheory.Comonad C) (X : C) :
    (G.simplicialResolution.obj X).δ (0 : Fin 2) ≫ G.ε.app X =
      (G.simplicialResolution.obj X).δ (1 : Fin 2) ≫ G.ε.app X := by
  have h := (G.resolutionFace_comp_resolutionFace_app 0 0 0 (le_refl 0) X).symm
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, G.resolutionFace_zero_app 0 X] at h
  rw [simplicialResolution_δ, simplicialResolution_δ]; exact h

private lemma simplicialResolution_map_const_comp_ε (G : _root_.CategoryTheory.Comonad C)
    (X : C) (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n + 1),
      (G.simplicialResolution.obj X).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨k, hk⟩).op ≫ G.ε.app X =
      (G.simplicialResolution.obj X).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op ≫ G.ε.app X
  | 0, _ => rfl
  | k + 1, hk => by
    let μ : ⦋1⦌ ⟶ ⦋n⦌ :=
      SimplexCategory.mkOfLe ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (Nat.le_succ k)
    have h₀ : SimplexCategory.δ (0 : Fin 2) ≫ μ = SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨k + 1, hk⟩ :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have h₁ : SimplexCategory.δ (1 : Fin 2) ≫ μ =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    let SX := G.simplicialResolution.obj X
    have step₀ : SX.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨k + 1, hk⟩).op =
        SX.map μ.op ≫ SX.δ (0 : Fin 2) := by rw [← h₀, op_comp, Functor.map_comp]; rfl
    have step₁ : SX.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ ⟨k, Nat.lt_of_succ_lt hk⟩).op =
        SX.map μ.op ≫ SX.δ (1 : Fin 2) := by rw [← h₁, op_comp, Functor.map_comp]; rfl
    have hmid : (SX.map μ.op ≫ SX.δ (0 : Fin 2)) ≫ G.ε.app X =
        (SX.map μ.op ≫ SX.δ (1 : Fin 2)) ≫ G.ε.app X :=
      (assoc _ _ _).trans
        ((congrArg _ (simplicialResolution_δ_zero_comp_ε G X)).trans (assoc _ _ _).symm)
    rw [step₀]
    exact hmid.trans (by rw [← step₁]; exact simplicialResolution_map_const_comp_ε G X n k _)

/-- For any simplex `i : SimplexCategory` and any two vertex inclusions `g₁, g₂ : ⦋0⦌ ⟶ i`, the
induced maps on `G.simplicialResolution.obj X` have the same composite with `G.ε.app X`. -/
lemma simplicialResolution_map_comp_ε (G : _root_.CategoryTheory.Comonad C) (X : C)
    {i : SimplexCategory} (g₁ g₂ : ⦋0⦌ ⟶ i) :
    (G.simplicialResolution.obj X).map g₁.op ≫ G.ε.app X =
      (G.simplicialResolution.obj X).map g₂.op ≫ G.ε.app X := by
  rcases i with ⟨n⟩
  rw [SimplexCategory.eq_const_of_zero g₁, SimplexCategory.eq_const_of_zero g₂]
  exact (simplicialResolution_map_const_comp_ε G X n (g₁.toOrderHom 0).1 (g₁.toOrderHom 0).2).trans
    (simplicialResolution_map_const_comp_ε G X n (g₂.toOrderHom 0).1 (g₂.toOrderHom 0).2).symm

/-- The comonadic simplicial resolution of `X` viewed in `SimplicialObject (Over X)`. -/
@[expose]
noncomputable def overSimplicialResolution (G : _root_.CategoryTheory.Comonad C) (X : C) :
    _root_.CategoryTheory.SimplicialObject (Over X) :=
  PaperLib.CategoryTheory.SimplicialObject.Augmented.toOver
    (G.augmentedSimplicialResolution.obj X)

/-- Unfolding lemma for `overSimplicialResolution` via `Augmented.toOver`. -/
lemma overSimplicialResolution_def (G : _root_.CategoryTheory.Comonad C) (X : C) :
    overSimplicialResolution G X =
      PaperLib.CategoryTheory.SimplicialObject.Augmented.toOver
        (G.augmentedSimplicialResolution.obj X) := rfl

/-- The underlying `n`-simplex of `overSimplicialResolution G X` is
`(G.resolutionStage (n + 1)).obj X`. -/
@[simp, grind =]
lemma overSimplicialResolution_obj_left (G : _root_.CategoryTheory.Comonad C) (X : C) (n : ℕ) :
    ((overSimplicialResolution G X).obj (op ⦋n⦌)).left = (G.resolutionStage (n + 1)).obj X := rfl

/-- The underlying morphism of the `i`-th face map of `overSimplicialResolution G X` is
`(G.resolutionFace (n + 1) i).app X`. -/
@[simp, grind =]
lemma overSimplicialResolution_δ_left (G : _root_.CategoryTheory.Comonad C) (X : C)
    {n : ℕ} (i : Fin (n + 2)) :
    ((overSimplicialResolution G X).δ i).left = (G.resolutionFace (n + 1) i).app X :=
  G.simplicialResolution_δ X i

/-- The underlying morphism of the `i`-th degeneracy map of `overSimplicialResolution G X` is
`(G.resolutionDegeneracy n i).app X`. -/
@[simp, grind =]
lemma overSimplicialResolution_σ_left (G : _root_.CategoryTheory.Comonad C) (X : C)
    {n : ℕ} (i : Fin (n + 1)) :
    ((overSimplicialResolution G X).σ i).left = (G.resolutionDegeneracy n i).app X :=
  G.simplicialResolution_σ X i

/-- The comonadic simplicial resolution of `X` viewed in `SimplicialObject.Augmented (Over X)`. -/
@[expose]
noncomputable def overAugmentedSimplicialResolution (G : _root_.CategoryTheory.Comonad C) (X : C) :
    _root_.CategoryTheory.SimplicialObject.Augmented (Over X) :=
  PaperLib.CategoryTheory.SimplicialObject.Augmented.toOverAugmented
    (G.augmentedSimplicialResolution.obj X)

/-- Unfolding lemma for `overAugmentedSimplicialResolution` via `Augmented.toOverAugmented`. -/
lemma overAugmentedSimplicialResolution_def (G : _root_.CategoryTheory.Comonad C) (X : C) :
    overAugmentedSimplicialResolution G X =
      PaperLib.CategoryTheory.SimplicialObject.Augmented.toOverAugmented
        (G.augmentedSimplicialResolution.obj X) := rfl

/-- The simplicial part of `overAugmentedSimplicialResolution G X` is
`overSimplicialResolution G X`. -/
@[simp, grind =]
lemma overAugmentedSimplicialResolution_left (G : _root_.CategoryTheory.Comonad C) (X : C) :
    (overAugmentedSimplicialResolution G X).left = overSimplicialResolution G X := rfl

/-- The augmentation target of `overAugmentedSimplicialResolution G X` is `Over.mk (𝟙 X)`. -/
@[simp, grind =]
lemma overAugmentedSimplicialResolution_right (G : _root_.CategoryTheory.Comonad C) (X : C) :
    (overAugmentedSimplicialResolution G X).right = Over.mk (𝟙 X) := rfl

/-- Iterates a section `s : X ⟶ G.obj X` across comonadic resolution stages via `G.map`. -/
def resolutionSectionStage (G : _root_.CategoryTheory.Comonad C) {X : C} (s : X ⟶ G.obj X) :
    ∀ n : ℕ, (G.resolutionStage n).obj X ⟶ (G.resolutionStage (n + 1)).obj X
  | 0 => s
  | n + 1 => G.map (resolutionSectionStage G s n)

/-- At stage `0`, `resolutionSectionStage G s 0` is `s`. -/
@[simp, grind =]
lemma resolutionSectionStage_zero (G : _root_.CategoryTheory.Comonad C) {X : C} (s : X ⟶ G.obj X) :
    resolutionSectionStage G s 0 = s := by rfl

/-- At stage `n + 1`, `resolutionSectionStage G s (n + 1)` is `G.map` of stage `n`. -/
@[simp, grind =]
lemma resolutionSectionStage_succ (G : _root_.CategoryTheory.Comonad C) {X : C}
    (s : X ⟶ G.obj X) (n : ℕ) :
    resolutionSectionStage G s (n + 1) = G.map (resolutionSectionStage G s n) := by rfl

private lemma resolutionSectionStage_comp_face_last (G : _root_.CategoryTheory.Comonad C) {X : C}
    (s : X ⟶ G.obj X) (hs : s ≫ G.ε.app X = 𝟙 X) :
    ∀ n : ℕ, resolutionSectionStage G s (n + 1) ≫
      (G.resolutionFace (n + 1) (Fin.last (n + 1))).app X = 𝟙 ((G.resolutionStage (n + 1)).obj X)
  | 0 => by
    have h1 : Fin.last 1 = (0 : Fin 1).succ := rfl
    rw [h1, resolutionFace_succ_app, resolutionFace_zero_app]
    change G.map s ≫ G.map (G.ε.app X) = 𝟙 (G.obj X); rw [← G.map_comp, hs, G.map_id]
  | n + 1 => by
    have h1 : Fin.last (n + 2) = (Fin.last (n + 1)).succ := rfl
    rw [h1, resolutionFace_succ_app]
    change G.map (resolutionSectionStage G s (n + 1)) ≫
        G.map ((G.resolutionFace (n + 1) (Fin.last (n + 1))).app X) =
      𝟙 (G.obj ((G.resolutionStage (n + 1)).obj X))
    rw [← G.map_comp, resolutionSectionStage_comp_face_last G s hs n, G.map_id]

private lemma resolutionSectionStage_comp_face_castSucc (G : _root_.CategoryTheory.Comonad C)
    {X : C} (s : X ⟶ G.obj X) :
    ∀ (n : ℕ) (i : Fin (n + 2)),
      resolutionSectionStage G s (n + 2) ≫ (G.resolutionFace (n + 2) i.castSucc).app X =
        (G.resolutionFace (n + 1) i).app X ≫ resolutionSectionStage G s (n + 1)
  | 0, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.castSucc_zero, resolutionFace_zero_app, resolutionFace_zero_app]
      exact G.ε.naturality (resolutionSectionStage G s 1)
    · have hj : j = 0 := Fin.eq_zero j; subst hj
      have hc : (0 : Fin 1).succ.castSucc = (0 : Fin 2).succ := rfl
      rw [hc, resolutionFace_succ_app, resolutionFace_zero_app,
        resolutionFace_succ_app, resolutionFace_zero_app]
      change G.map (G.map s) ≫ G.map (G.ε.app (G.obj X)) = G.map (G.ε.app X) ≫ G.map s
      rw [← G.map_comp, ← G.map_comp]; exact congrArg G.map (G.ε.naturality s)
  | n + 1, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.castSucc_zero, resolutionFace_zero_app, resolutionFace_zero_app]
      exact G.ε.naturality (resolutionSectionStage G s (n + 2))
    · rw [Fin.castSucc_succ, resolutionFace_succ_app, resolutionFace_succ_app]
      change G.map (resolutionSectionStage G s (n + 2)) ≫
          G.map ((G.resolutionFace (n + 2) j.castSucc).app X) =
        G.map ((G.resolutionFace (n + 1) j).app X) ≫ G.map (resolutionSectionStage G s (n + 1))
      rw [← G.map_comp, ← G.map_comp, resolutionSectionStage_comp_face_castSucc G s n j]

/-- Any counit section `s : X ⟶ G.obj X` (`s ≫ G.ε.app X = 𝟙 X`) induces a right-end contraction on
`G.augmentedSimplicialResolution.obj X` with `t' = s` and `t n = G^(n+1)(s)`. -/
noncomputable def rightContractionOfSection (G : _root_.CategoryTheory.Comonad C) {X : C}
    (s : X ⟶ G.obj X) (hs : s ≫ G.ε.app X = 𝟙 X) :
    PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
      (G.augmentedSimplicialResolution.obj X) where
  t' := s
  t n := resolutionSectionStage G s (n + 1)
  t'_comp_ε := by
    change s ≫ (G.augmentedSimplicialResolution.obj X).hom.app (op ⦋0⦌) = 𝟙 X
    rw [G.augmentedSimplicialResolution_obj_hom X,
      G.simplicialResolutionAugmentation_app_zero X]; exact hs
  t₀_comp_δ₀ := by
    change G.map s ≫ (G.simplicialResolution.obj X).δ (0 : Fin 2) =
      (G.augmentedSimplicialResolution.obj X).hom.app (op ⦋0⦌) ≫ s
    rw [G.augmentedSimplicialResolution_obj_hom X,
      G.simplicialResolutionAugmentation_app_zero X, G.simplicialResolution_δ X,
      G.resolutionFace_zero_app 1 X]; exact G.ε.naturality s
  t_comp_δ_last n := by
    change _ ≫ (G.simplicialResolution.obj X).δ (Fin.last (n + 1)) = 𝟙 _
    rw [G.simplicialResolution_δ X]; exact resolutionSectionStage_comp_face_last G s hs n
  t_comp_δ_castSucc n i := by
    change _ ≫ (G.simplicialResolution.obj X).δ i.castSucc =
      (G.simplicialResolution.obj X).δ i ≫ _
    rw [G.simplicialResolution_δ X, G.simplicialResolution_δ X]
    exact resolutionSectionStage_comp_face_castSucc G s n i

/-- The degree-zero section of `rightContractionOfSection G s hs` is `s`. -/
@[simp, grind =]
lemma rightContractionOfSection_t' (G : _root_.CategoryTheory.Comonad C) {X : C} (s : X ⟶ G.obj X)
    (hs : s ≫ G.ε.app X = 𝟙 X) : (rightContractionOfSection G s hs).t' = s := by rfl

/-- The degree-`n` operator of `rightContractionOfSection G s hs` is
`resolutionSectionStage G s (n + 1)`. -/
@[simp, grind =]
lemma rightContractionOfSection_t (G : _root_.CategoryTheory.Comonad C) {X : C} (s : X ⟶ G.obj X)
    (hs : s ≫ G.ε.app X = 𝟙 X) (n : ℕ) :
    (rightContractionOfSection G s hs).t n = resolutionSectionStage G s (n + 1) := by rfl

end PaperLib.CategoryTheory.Comonad

/-! ### 4. Underlying extra degeneracies and free-object contractions for adjunctions -/

namespace PaperLib.CategoryTheory.Adjunction

universe v₁ v₂ v₃ u₁ u₂ u₃
variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
variable {F : D ⥤ C} {U : C ⥤ D} (adj : F ⊣ U)

/-- Given `adj : F ⊣ U` with comonad `G = adj.toComonad`, applying `U` to `G_•(X) → X` equips
`U(G_•(X)) → U(X)` with the canonical left-end extra degeneracy `s' = adj.unit.app (U.obj X)` and
`s n = adj.unit.app (U.obj ((G.resolutionStage (n + 1)).obj X))`. -/
noncomputable def extraDegeneracyAugmentedSimplicialResolution (X : C) :
    _root_.CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
      (((_root_.CategoryTheory.SimplicialObject.Augmented.whiskering C D).obj U).obj
        (adj.toComonad.augmentedSimplicialResolution.obj X)) where
  s' := adj.unit.app (U.obj X)
  s n := adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj X))
  s'_comp_ε := by
    let G := adj.toComonad
    change adj.unit.app (U.obj X) ≫
      U.map ((G.augmentedSimplicialResolution.obj X).hom.app (op ⦋0⦌)) ≫ 𝟙 _ = 𝟙 _
    rw [comp_id, _root_.CategoryTheory.Comonad.augmentedSimplicialResolution_obj_hom,
      _root_.CategoryTheory.Comonad.simplicialResolutionAugmentation_app_zero]
    exact adj.right_triangle_components X
  s₀_comp_δ₁ := by
    let G := adj.toComonad
    change adj.unit.app (U.obj ((G.resolutionStage 1).obj X)) ≫
      U.map ((G.simplicialResolution.obj X).δ (1 : Fin 2)) =
      (U.map ((G.augmentedSimplicialResolution.obj X).hom.app (op ⦋0⦌)) ≫ 𝟙 _) ≫ adj.unit.app _
    rw [comp_id, _root_.CategoryTheory.Comonad.augmentedSimplicialResolution_obj_hom,
      _root_.CategoryTheory.Comonad.simplicialResolutionAugmentation_app_zero,
      _root_.CategoryTheory.Comonad.simplicialResolution_δ, ← Fin.succ_zero_eq_one,
      _root_.CategoryTheory.Comonad.resolutionFace_succ_app,
      _root_.CategoryTheory.Comonad.resolutionFace_zero_app]
    exact (adj.unit.naturality (U.map (adj.counit.app X))).symm
  s_comp_δ₀ n := by
    let G := adj.toComonad
    change adj.unit.app _ ≫ U.map ((G.simplicialResolution.obj X).δ 0) = 𝟙 _
    rw [_root_.CategoryTheory.Comonad.simplicialResolution_δ,
      _root_.CategoryTheory.Comonad.resolutionFace_zero_app]
    exact adj.right_triangle_components ((G.resolutionStage (n + 1)).obj X)
  s_comp_δ n i := by
    let G := adj.toComonad
    change adj.unit.app _ ≫ U.map ((G.simplicialResolution.obj X).δ i.succ) =
      U.map ((G.simplicialResolution.obj X).δ i) ≫ adj.unit.app _
    rw [_root_.CategoryTheory.Comonad.simplicialResolution_δ,
      _root_.CategoryTheory.Comonad.simplicialResolution_δ,
      _root_.CategoryTheory.Comonad.resolutionFace_succ_app]
    exact (adj.unit.naturality (U.map ((G.resolutionFace (n + 1) i).app X))).symm
  s_comp_σ n i := by
    let G := adj.toComonad
    change adj.unit.app _ ≫ U.map ((G.simplicialResolution.obj X).σ i.succ) =
      U.map ((G.simplicialResolution.obj X).σ i) ≫ adj.unit.app _
    rw [_root_.CategoryTheory.Comonad.simplicialResolution_σ,
      _root_.CategoryTheory.Comonad.simplicialResolution_σ,
      _root_.CategoryTheory.Comonad.resolutionDegeneracy_succ_app]
    exact (adj.unit.naturality (U.map ((G.resolutionDegeneracy n i).app X))).symm

/-- The degree-zero section of `extraDegeneracyAugmentedSimplicialResolution adj X` is
`adj.unit.app (U.obj X)`. -/
@[simp, grind =]
lemma extraDegeneracyAugmentedSimplicialResolution_s' (X : C) :
    (extraDegeneracyAugmentedSimplicialResolution adj X).s' = adj.unit.app (U.obj X) := by rfl

/-- The degree-`n` extra degeneracy of `extraDegeneracyAugmentedSimplicialResolution adj X` is
`adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj X))`. -/
@[simp, grind =]
lemma extraDegeneracyAugmentedSimplicialResolution_s (X : C) (n : ℕ) :
    (extraDegeneracyAugmentedSimplicialResolution adj X).s n =
      adj.unit.app (U.obj ((adj.toComonad.resolutionStage (n + 1)).obj X)) := by rfl

section FunctorOut

variable {A : Type u₃} [Category.{v₃} A] (Φ : D ⥤ A)

/-- Postcomposing `U(G_•(X)) → U(X)` with `Φ : D ⥤ A` produces a left-end extra degeneracy on
`(U ⋙ Φ)(G_•(X)) → Φ(U(X))`. -/
noncomputable def extraDegeneracyMapAugmentedSimplicialResolution (X : C) :
    _root_.CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
      (((_root_.CategoryTheory.SimplicialObject.Augmented.whiskering D A).obj Φ).obj
        (((_root_.CategoryTheory.SimplicialObject.Augmented.whiskering C D).obj U).obj
          (adj.toComonad.augmentedSimplicialResolution.obj X))) :=
  (extraDegeneracyAugmentedSimplicialResolution adj X).map Φ

/-- Chain homotopy equivalence `K(Φ(U(G_•(X)))) ≃ Φ(U(X))[0]` for `Φ : D ⥤ A`. -/
noncomputable def homotopyEquivAugmentedSimplicialResolution [Preadditive A] [HasZeroObject A]
    (X : C) : HomotopyEquiv
      (AlternatingFaceMapComplex.obj
        (((_root_.CategoryTheory.SimplicialObject.whiskering D A).obj Φ).obj
          (((_root_.CategoryTheory.SimplicialObject.whiskering C D).obj U).obj
            (adj.toComonad.simplicialResolution.obj X))))
      ((ChainComplex.single₀ A).obj (Φ.obj (U.obj X))) :=
  (extraDegeneracyMapAugmentedSimplicialResolution adj Φ X).homotopyEquiv

/-- When `A` is abelian, `H_0(K(Φ(U(G_•(X))))) ≅ Φ(U(X))`. -/
noncomputable def homologyZeroIsoAugmentedSimplicialResolution [Abelian A] (X : C) :
    (AlternatingFaceMapComplex.obj
      (((_root_.CategoryTheory.SimplicialObject.whiskering D A).obj Φ).obj
        (((_root_.CategoryTheory.SimplicialObject.whiskering C D).obj U).obj
          (adj.toComonad.simplicialResolution.obj X)))).homology 0 ≅ Φ.obj (U.obj X) :=
  PaperLib.CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.homologyZeroIso
    (extraDegeneracyMapAugmentedSimplicialResolution adj Φ X)

/-- When `A` is abelian, `H_{n+1}(K(Φ(U(G_•(X)))))` vanishes for all `n : ℕ`. -/
lemma isZero_homology_succ_augmentedSimplicialResolution [Abelian A] (X : C) (n : ℕ) :
    IsZero ((AlternatingFaceMapComplex.obj
      (((_root_.CategoryTheory.SimplicialObject.whiskering D A).obj Φ).obj
        (((_root_.CategoryTheory.SimplicialObject.whiskering C D).obj U).obj
          (adj.toComonad.simplicialResolution.obj X)))).homology (n + 1)) :=
  PaperLib.CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.isZero_homology_succ
    (extraDegeneracyMapAugmentedSimplicialResolution adj Φ X) n

end FunctorOut

/-- On any free object `F.obj S` (`S : D`) of `adj : F ⊣ U`, the left triangle identity endows
`G_•(F(S)) → F(S)` with a canonical right-end contraction in `C`. -/
noncomputable def rightContractionFree (S : D) :
    PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
      (adj.toComonad.augmentedSimplicialResolution.obj (F.obj S)) :=
  PaperLib.CategoryTheory.Comonad.rightContractionOfSection adj.toComonad
    (F.map (adj.unit.app S)) (adj.left_triangle_components S)

/-- The degree-zero section of `rightContractionFree adj S` is `F.map (adj.unit.app S)`. -/
@[simp, grind =]
lemma rightContractionFree_t' (S : D) :
    (rightContractionFree adj S).t' = F.map (adj.unit.app S) := by rfl

/-- The degree-`n` contracting operator of `rightContractionFree adj S` is the `(n + 1)`-th
resolution stage iterate of `F.map (adj.unit.app S)`. -/
@[simp, grind =]
lemma rightContractionFree_t (S : D) (n : ℕ) :
    (rightContractionFree adj S).t n =
      PaperLib.CategoryTheory.Comonad.resolutionSectionStage adj.toComonad
        (F.map (adj.unit.app S)) (n + 1) := by rfl

/-- On any free object `F.obj S` (`S : D`), the canonical right-end contraction lifts to a slice
contraction on `overAugmentedSimplicialResolution adj.toComonad (F.obj S)` in `Over (F.obj S)`. -/
noncomputable def overRightContractionFree (S : D) :
    PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
      (PaperLib.CategoryTheory.Comonad.overAugmentedSimplicialResolution adj.toComonad (F.obj S)) :=
  (rightContractionFree adj S).toOverAugmented

/-- The underlying morphism of the degree-zero section of `overRightContractionFree adj S` is
`F.map (adj.unit.app S)`. -/
@[simp, grind =]
lemma overRightContractionFree_t'_left (S : D) :
    (overRightContractionFree adj S).t'.left = F.map (adj.unit.app S) := by rfl

/-- The underlying morphism of the degree-`n` operator of `overRightContractionFree adj S` is the
`(n + 1)`-th resolution stage iterate of `F.map (adj.unit.app S)`. -/
@[simp, grind =]
lemma overRightContractionFree_t_left (S : D) (n : ℕ) :
    ((overRightContractionFree adj S).t n).left =
      PaperLib.CategoryTheory.Comonad.resolutionSectionStage adj.toComonad
        (F.map (adj.unit.app S)) (n + 1) := by rfl

end PaperLib.CategoryTheory.Adjunction

/-! ### 5. Standard augmented simplicial polynomial resolution of commutative algebras -/

namespace PaperLib.CommAlgCat

open _root_.CommAlgCat

section PolynomialResolution

universe u v
variable (R : Type u) [CommRing R]

/-- The standard simplicial polynomial resolution `P_•(B/R)` in `Over B`. -/
@[expose]
noncomputable def polynomialSliceResolution (B : _root_.CommAlgCat.{max u v} R) :
    _root_.CategoryTheory.SimplicialObject (Over B) :=
  PaperLib.CategoryTheory.Comonad.overSimplicialResolution (polynomialComonad R) B

/-- Unfolding lemma for `polynomialSliceResolution` via `Comonad.overSimplicialResolution`. -/
lemma polynomialSliceResolution_def (B : _root_.CommAlgCat.{max u v} R) :
    polynomialSliceResolution R B =
      PaperLib.CategoryTheory.Comonad.overSimplicialResolution (polynomialComonad R) B := rfl

/-- The underlying `n`-simplex of `polynomialSliceResolution R B` is the polynomial algebra on
stage `n` of `polynomialComonad R`. -/
@[simp, grind =]
lemma polynomialSliceResolution_obj_left (B : _root_.CommAlgCat.{max u v} R) (n : ℕ) :
    ((polynomialSliceResolution R B).obj (op ⦋n⦌)).left =
      of R (MvPolynomial (((polynomialComonad R).resolutionStage n).obj B) R) := rfl

/-- The standard augmented simplicial polynomial resolution `P_•(B/R) → 𝟙 B` in `Over B`. -/
@[expose]
noncomputable def polynomialOverAugmentedResolution (B : _root_.CommAlgCat.{max u v} R) :
    _root_.CategoryTheory.SimplicialObject.Augmented (Over B) :=
  PaperLib.CategoryTheory.Comonad.overAugmentedSimplicialResolution (polynomialComonad R) B

/-- Unfolding lemma for `polynomialOverAugmentedResolution` via
`Comonad.overAugmentedSimplicialResolution`. -/
lemma polynomialOverAugmentedResolution_def (B : _root_.CommAlgCat.{max u v} R) :
    polynomialOverAugmentedResolution R B =
      PaperLib.CategoryTheory.Comonad.overAugmentedSimplicialResolution
        (polynomialComonad R) B := rfl

/-- The simplicial part of `polynomialOverAugmentedResolution R B` is
`polynomialSliceResolution R B`. -/
@[simp, grind =]
lemma polynomialOverAugmentedResolution_left (B : _root_.CommAlgCat.{max u v} R) :
    (polynomialOverAugmentedResolution R B).left = polynomialSliceResolution R B := rfl

/-- The augmentation target of `polynomialOverAugmentedResolution R B` is `Over.mk (𝟙 B)`. -/
@[simp, grind =]
lemma polynomialOverAugmentedResolution_right (B : _root_.CommAlgCat.{max u v} R) :
    (polynomialOverAugmentedResolution R B).right = Over.mk (𝟙 B) := rfl

/-- The forgetful functor from commutative `R`-algebras to `R`-modules. -/
@[expose]
def forgetToModule : _root_.CommAlgCat.{max u v} R ⥤ ModuleCat.{max u v} R :=
  forget₂ (_root_.CommAlgCat.{max u v} R) (AlgCat.{max u v} R) ⋙
    forget₂ (AlgCat.{max u v} R) (ModuleCat.{max u v} R)

/-- On objects, `forgetToModule R` sends `B` to `ModuleCat.of R B`. -/
@[simp, grind =]
lemma forgetToModule_obj (B : _root_.CommAlgCat.{max u v} R) :
    (forgetToModule R).obj B = ModuleCat.of R B := rfl

/-- On morphisms, `forgetToModule R` sends `f` to its underlying `R`-linear map. -/
@[simp, grind =]
lemma forgetToModule_map_hom {B B' : _root_.CommAlgCat.{max u v} R} (f : B ⟶ B') :
    ((forgetToModule R).map f).hom = f.hom.toLinearMap := rfl

/-- The underlying simplicial `R`-module of `P_•(B/R)`. -/
@[expose]
noncomputable def polynomialModuleSimplicial (B : _root_.CommAlgCat.{max u v} R) :
    _root_.CategoryTheory.SimplicialObject (ModuleCat.{max u v} R) :=
  ((_root_.CategoryTheory.SimplicialObject.whiskering _ _).obj (forgetToModule R)).obj
    ((polynomialSimplicialResolution R).obj B)

/-- The alternating face map `R`-module chain complex `K(P_•(B/R))`. -/
@[expose]
noncomputable def polynomialModuleComplex (B : _root_.CommAlgCat.{max u v} R) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  AlternatingFaceMapComplex.obj (polynomialModuleSimplicial R B)

/-- The degree-`n` module of `polynomialModuleComplex R B` is `MvPolynomial` on stage `n` of
`polynomialComonad R`. -/
@[simp, grind =]
lemma polynomialModuleComplex_X (B : _root_.CommAlgCat.{max u v} R) (n : ℕ) :
    (polynomialModuleComplex R B).X n =
      ModuleCat.of R (MvPolynomial (((polynomialComonad R).resolutionStage n).obj B) R) := rfl

/-- In degree `1 → 0`, the differential on `K(P_•(B/R))` is `δ 0 - δ 1`. -/
lemma polynomialModuleComplex_d_one_zero (B : _root_.CommAlgCat.{max u v} R) :
    (polynomialModuleComplex R B).d 1 0 =
      (forgetToModule R).map (((polynomialSimplicialResolution R).obj B).δ (0 : Fin 2)) -
        (forgetToModule R).map (((polynomialSimplicialResolution R).obj B).δ (1 : Fin 2)) := by
  change (AlternatingFaceMapComplex.obj (polynomialModuleSimplicial R B)).d (0 + 1) 0 = _
  rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul,
    Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

/-- Underlying `R`-linear formula for `d_1 : P_1(B/R) → P_0(B/R)` on `K(P_•(B/R))`. -/
lemma polynomialModuleComplex_d_one_zero_hom (B : _root_.CommAlgCat.{max u v} R) :
    ((polynomialModuleComplex R B).d 1 0).hom =
      (MvPolynomial.aeval (R := R) (id : MvPolynomial B R → MvPolynomial B R)).toLinearMap -
        (MvPolynomial.rename (R := R) (MvPolynomial.aeval (R := R) (id : B → B))).toLinearMap := by
  let δ₀ := (forgetToModule R).map (((polynomialSimplicialResolution R).obj B).δ (0 : Fin 2))
  let δ₁ := (forgetToModule R).map (((polynomialSimplicialResolution R).obj B).δ (1 : Fin 2))
  have h := congrArg (fun f : (polynomialModuleComplex R B).X 1 ⟶
      (polynomialModuleComplex R B).X 0 ↦ f.hom) (polynomialModuleComplex_d_one_zero R B)
  have h0 : δ₀.hom =
      (MvPolynomial.aeval (id : MvPolynomial B R → MvPolynomial B R)).toLinearMap := by
    rw [forgetToModule_map_hom, polynomialSimplicialResolution_δ_zero_hom]; rfl
  have h1 : δ₁.hom =
      (MvPolynomial.rename (R := R) (MvPolynomial.aeval (id : B → B))).toLinearMap := by
    rw [forgetToModule_map_hom, polynomialSimplicialResolution_δ_one_hom]; rfl
  exact h.trans ((ModuleCat.hom_sub δ₀ δ₁).trans (congrArg₂ Sub.sub h0 h1))

/-- The canonical polynomial counit `ε_B : P_0(B/R) → B` is surjective (`X_b ↦ b`). -/
lemma surjective_polynomialComonad_ε (B : _root_.CommAlgCat.{max u v} R) :
    Function.Surjective ((polynomialComonad R).ε.app B) := by
  intro b; refine ⟨MvPolynomial.X b, ?_⟩
  change (((polynomialComonad R).ε.app B).hom) (MvPolynomial.X b) = b
  rw [polynomialComonad_ε_app_hom]; exact MvPolynomial.aeval_X id b

/-- Degree-zero module exactness of `K(P_•(B/R))`: `range(∂_0 - ∂_1) = ker(ε_B)`. -/
lemma range_polynomialModuleComplex_d_one_zero (B : _root_.CommAlgCat.{max u v} R) :
    LinearMap.range ((polynomialModuleComplex R B).d 1 0).hom =
      LinearMap.ker (((polynomialComonad R).ε.app B).hom.toLinearMap) := by
  rw [polynomialModuleComplex_d_one_zero_hom, polynomialComonad_ε_app_hom]
  exact (LinearMap.exact_iff.mp (MvPolynomial.exact_aeval_sub_rename (R := R) (S := B))).symm

/-- Exactness of `P_1(B/R) → P_0(B/R) → B` as `R`-linear maps. -/
lemma exact_polynomialModuleComplex_d_one_zero_ε (B : _root_.CommAlgCat.{max u v} R) :
    Function.Exact ((polynomialModuleComplex R B).d 1 0).hom
      (((polynomialComonad R).ε.app B).hom.toLinearMap) :=
  LinearMap.exact_iff.mpr (range_polynomialModuleComplex_d_one_zero R B).symm

/-- Isomorphism `H_0(K(P_•(B/R))) ≅ B` in `ModuleCat R` induced by degree-zero exactness. -/
noncomputable def polynomialModuleHomologyZeroIso (B : _root_.CommAlgCat.{max u v} R) :
    (polynomialModuleComplex R B).homology 0 ≅ ModuleCat.of R B := by
  let K := polynomialModuleComplex R B
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
  have hnext : (ComplexShape.down ℕ).next 0 = 0 := by simp
  refine ChainComplex.isoHomologyι₀ K ≪≫
    K.opcyclesIsoSc' 1 0 0 hprev hnext ≪≫
    (K.sc' 1 0 0).moduleCatOpcyclesIso ≪≫
    LinearEquiv.toModuleIso ?_
  refine (Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotKerEquivOfSurjective (((polynomialComonad R).ε.app B).hom.toLinearMap)
      (surjective_polynomialComonad_ε R B))
  exact range_polynomialModuleComplex_d_one_zero R B

/-- Canonical `R`-linear equivalence `H_0(K(P_•(B/R))) ≃ₗ[R] B`. -/
noncomputable def polynomialModuleHomologyZeroLinearEquiv (B : _root_.CommAlgCat.{max u v} R) :
    ((polynomialModuleComplex R B).homology 0 : Type (max u v)) ≃ₗ[R] B :=
  (polynomialModuleHomologyZeroIso R B).toLinearEquiv

/-- On any free polynomial algebra `CommAlgCat.of R (MvPolynomial ι R)`, the standard augmented
polynomial resolution carries a canonical right-end contraction in `CommAlgCat R`. -/
noncomputable def polynomialRightContractionFree (ι : Type (max u v)) :
    PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
      ((polynomialAugmentedResolution R).obj (of R (MvPolynomial ι R))) :=
  PaperLib.CategoryTheory.Adjunction.rightContractionFree (adj R) ι

/-- The degree-zero section of `polynomialRightContractionFree R ι` renames each variable `X i`
to `X (X i)`. -/
@[simp, grind =]
lemma polynomialRightContractionFree_t'_hom (ι : Type (max u v)) :
    ((polynomialRightContractionFree R ι).t').hom =
      MvPolynomial.rename (MvPolynomial.X : ι → MvPolynomial ι R) := by
  change ((free R).map ((adj R).unit.app ι)).hom = _
  rw [free_map_hom, adj_unit_app]; rfl

/-- On any free polynomial algebra `P = CommAlgCat.of R (MvPolynomial ι R)`, the standard
augmented polynomial resolution `P_•(P/R) → 𝟙 P` carries a canonical right-end contraction inside
the slice category `Over P`. -/
noncomputable def polynomialOverRightContractionFree (ι : Type (max u v)) :
    PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
      (polynomialOverAugmentedResolution R (of R (MvPolynomial ι R))) :=
  PaperLib.CategoryTheory.Adjunction.overRightContractionFree (adj R) ι

/-- The underlying algebra homomorphism of the degree-zero section of
`polynomialOverRightContractionFree R ι` is `MvPolynomial.rename MvPolynomial.X`. -/
@[simp, grind =]
lemma polynomialOverRightContractionFree_t'_left_hom (ι : Type (max u v)) :
    ((polynomialOverRightContractionFree R ι).t'.left).hom =
      MvPolynomial.rename (MvPolynomial.X : ι → MvPolynomial ι R) :=
  polynomialRightContractionFree_t'_hom R ι

end PolynomialResolution

/-! ### Linearized bar complex contractibility and varying-base compatibility -/

section BarAndVaryingBase

universe u
variable (R : Type u) [CommRing R]

/-- The linearized simplicial bar object `R^{(P_•(B/R))}` obtained by applying `ModuleCat.free R`
to the underlying simplicial set of `P_•(B/R)`. -/
@[expose]
noncomputable def polynomialBarSimplicial (B : _root_.CommAlgCat.{u} R) :
    _root_.CategoryTheory.SimplicialObject (ModuleCat.{u} R) :=
  ((_root_.CategoryTheory.SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj
    (((_root_.CategoryTheory.SimplicialObject.whiskering _ _).obj
      (forget (_root_.CommAlgCat.{u} R))).obj
      ((polynomialSimplicialResolution R).obj B))

/-- Left-end extra degeneracy on `R^{(P_•(B/R))} → R^{(B)}`. -/
noncomputable def polynomialBarExtraDegeneracy (B : _root_.CommAlgCat.{u} R) :
    _root_.CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
      (((_root_.CategoryTheory.SimplicialObject.Augmented.whiskering _ _).obj
        (ModuleCat.free R)).obj
        (((_root_.CategoryTheory.SimplicialObject.Augmented.whiskering _ _).obj
          (forget (_root_.CommAlgCat.{u} R))).obj
          ((polynomialAugmentedResolution R).obj B))) :=
  PaperLib.CategoryTheory.Adjunction.extraDegeneracyMapAugmentedSimplicialResolution
    (adj.{u, u} R) (ModuleCat.free R) B

/-- Explicit `R`-linear chain homotopy equivalence `K(R^{(P_•(B/R))}) ≃ R^{(B)}[0]` contracting the
linearized simplicial bar complex onto degree `0`. -/
noncomputable def polynomialBarHomotopyEquiv (B : _root_.CommAlgCat.{u} R) :
    HomotopyEquiv (AlternatingFaceMapComplex.obj (polynomialBarSimplicial R B))
      ((ChainComplex.single₀ (ModuleCat.{u} R)).obj ((ModuleCat.free R).obj B)) :=
  PaperLib.CategoryTheory.Adjunction.homotopyEquivAugmentedSimplicialResolution
    (adj.{u, u} R) (ModuleCat.free R) B

/-- In degree `0`, `H_0(K(R^{(P_•(B/R))})) ≅ R^{(B)}`. -/
noncomputable def polynomialBarHomologyZeroIso (B : _root_.CommAlgCat.{u} R) :
    (AlternatingFaceMapComplex.obj (polynomialBarSimplicial R B)).homology 0 ≅
      (ModuleCat.free R).obj B :=
  PaperLib.CategoryTheory.Adjunction.homologyZeroIsoAugmentedSimplicialResolution
    (adj.{u, u} R) (ModuleCat.free R) B

/-- All positive-degree homology groups `H_{n+1}(K(R^{(P_•(B/R))}))` vanish. -/
lemma isZero_polynomialBarHomology_succ (B : _root_.CommAlgCat.{u} R) (n : ℕ) :
    IsZero ((AlternatingFaceMapComplex.obj (polynomialBarSimplicial R B)).homology (n + 1)) :=
  PaperLib.CategoryTheory.Adjunction.isZero_homology_succ_augmentedSimplicialResolution
    (adj.{u, u} R) (ModuleCat.free R) B n

/-- Any commutative ring square `(f : R →+* S, g : B →+* C)` commutes with the degree-zero
augmentation of `CommAlgCat.polynomialAugmentedResolution` via
`TauCeti.PolynomialResolution.map_face`. -/
lemma map_comp_polynomialAugmentedResolution_hom_zero
    {S : Type u} [CommRing S] {B : _root_.CommAlgCat.{u} R} {C : _root_.CommAlgCat.{u} S}
    (f : R →+* S) (g : B →+* C) (h : g.comp (algebraMap R B) = (algebraMap S C).comp f) :
    (TauCeti.PolynomialResolution.map f g 0).comp
        (((polynomialAugmentedResolution R).obj B).hom.app (op ⦋0⦌)).hom.toRingHom =
      (((polynomialAugmentedResolution S).obj C).hom.app (op ⦋0⦌)).hom.toRingHom.comp
        (TauCeti.PolynomialResolution.map f g 1) := by
  have hB : (((polynomialAugmentedResolution R).obj B).hom.app (op ⦋0⦌)).hom =
      (TauCeti.PolynomialResolution.face B 0 0).hom :=
    (polynomialAugmentedResolution_hom_app_zero_hom R B).trans
      (TauCeti.PolynomialResolution.face_zero_hom B 0).symm
  have hC : (((polynomialAugmentedResolution S).obj C).hom.app (op ⦋0⦌)).hom =
      (TauCeti.PolynomialResolution.face C 0 0).hom :=
    (polynomialAugmentedResolution_hom_app_zero_hom S C).trans
      (TauCeti.PolynomialResolution.face_zero_hom C 0).symm
  rw [hB, hC]
  exact TauCeti.PolynomialResolution.map_face f g h 0 0

end BarAndVaryingBase

/-! ### 6. Concrete non-vacuity witnesses -/

section Witnesses

private theorem nontrivial_polynomialModuleComplex_homology_zero_int :
    Nontrivial ((polynomialModuleComplex.{0, 0} ℤ
      (of ℤ (MvPolynomial Bool ℤ))).homology 0 : Type) :=
  (polynomialModuleHomologyZeroLinearEquiv.{0, 0} ℤ
    (of ℤ (MvPolynomial Bool ℤ))).toEquiv.nontrivial

private theorem nontrivial_polynomialBarHomology_zero_int :
    Nontrivial ((AlternatingFaceMapComplex.obj
      (polynomialBarSimplicial ℤ (of ℤ (MvPolynomial Bool ℤ)))).homology 0 : Type) := by
  let e := (polynomialBarHomologyZeroIso ℤ (of ℤ (MvPolynomial Bool ℤ))).toLinearEquiv
  have hfree : Nontrivial (((ModuleCat.free ℤ).obj (of ℤ (MvPolynomial Bool ℤ))) : Type) :=
    ⟨0, ModuleCat.freeMk (0 : MvPolynomial Bool ℤ), by
      intro h
      have h1 : (0 : MvPolynomial Bool ℤ →₀ ℤ) 0 =
          (Finsupp.single (0 : MvPolynomial Bool ℤ) (1 : ℤ)) 0 :=
        congrArg (fun f : MvPolynomial Bool ℤ →₀ ℤ ↦ f 0) h
      simp at h1⟩
  exact e.toEquiv.nontrivial

private theorem exists_nontrivial_polynomialOverRightContractionFree_int :
    ∃ rc : PaperLib.CategoryTheory.SimplicialObject.Augmented.RightContraction
        (polynomialOverAugmentedResolution.{0, 0} ℤ (of ℤ (MvPolynomial Bool ℤ))),
      rc.t'.left (MvPolynomial.X true) ≠ rc.t'.left (MvPolynomial.X false) := by
  refine ⟨polynomialOverRightContractionFree.{0, 0} ℤ Bool, ?_⟩
  have heval (b : Bool) :
      (polynomialOverRightContractionFree.{0, 0} ℤ Bool).t'.left (MvPolynomial.X b) =
        MvPolynomial.X (R := ℤ) (MvPolynomial.X (R := ℤ) b) := by
    have hhom := polynomialOverRightContractionFree_t'_left_hom.{0, 0} ℤ Bool
    exact (congrArg (fun φ : MvPolynomial Bool ℤ →ₐ[ℤ] MvPolynomial (MvPolynomial Bool ℤ) ℤ ↦
      φ (MvPolynomial.X b)) hhom).trans (MvPolynomial.rename_X _ b)
  rw [heval true, heval false]
  intro hEq
  have hinner : (MvPolynomial.X true : MvPolynomial Bool ℤ) = MvPolynomial.X false :=
    MvPolynomial.X_injective hEq
  have hbool : true = false := MvPolynomial.X_injective hinner
  exact Bool.noConfusion hbool

end Witnesses

end PaperLib.CommAlgCat
