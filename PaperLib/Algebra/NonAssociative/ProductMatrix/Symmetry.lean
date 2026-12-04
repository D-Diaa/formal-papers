module

public import PaperLib.Algebra.NonAssoc.Tortkara
public import PaperLib.Algebra.NonAssociative.ProductMatrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Isomorphism Groups and Derivation Lie Algebras via Product Structure Matrices

Characterizes non-unital algebra equivalences, automorphism subgroups inside `GL (Fin k) R`,
derivation Lie algebras inside `Matrix (Fin k) (Fin k) R`, and anticommutativity for finite-basis
algebras `PaperLib.ProductMatrix.ProductMatrixAlg P` over an arbitrary commutative ring `R` under
standard Lean axioms.

## Main definitions

* `PaperLib.ProductMatrix.ProductMatrixAlg.equivOfGL`: constructs
  `ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q` from `g : GL (Fin k) R` satisfying
  `g.val * P = Q * kroneckerReindex g.val g.val`.
* `PaperLib.ProductMatrix.ProductMatrixAlg.equivGLSubtypeEquiv`: canonical bijection between
  `ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q` and
  `{g : GL (Fin k) R // g.val * P = Q * kroneckerReindex g.val g.val}`.
* `PaperLib.ProductMatrix.ProductMatrixAlg.autSubgroup`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.equivAutSubgroup`: automorphism subgroup
  `{g : GL (Fin k) R | g.val * P = P * kroneckerReindex g.val g.val}` and canonical bijection with
  `ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg P`.
* `PaperLib.ProductMatrix.ProductMatrixAlg.derivationLieSubalgebra`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.derivationLieAlgebraEquiv`: Lie algebra isomorphism
  between `TauCeti.derivationLieAlgebra R (ProductMatrixAlg P)` and the matrix Lie subalgebra
  `{D : Matrix (Fin k) (Fin k) R | D * P = P * (kroneckerReindex D 1 + kroneckerReindex 1 D)}`.

## Main results

* `PaperLib.ProductMatrix.ProductMatrixAlg.gl_mul_eq_iff_eq_conj`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.gl_mul_eq_symm`: matrix conjugation equivalence and
  inverse intertwining law in `GL (Fin k) R`.
* `PaperLib.ProductMatrix.ProductMatrixAlg.equivOfGL_one`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.equivOfGL_trans`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.equivAutSubgroup_trans`: identity and composition
  reversal laws for `GL (Fin k) R` equivalences and automorphisms.
* `PaperLib.ProductMatrix.ProductMatrixAlg.isNonUnitalAlgEquiv_iff_exists_gl`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.isNonUnitalAlgEquiv_iff_exists_gl_conj`:
  `GL (Fin k) R` criteria for isomorphism of product-matrix algebras.
* `PaperLib.ProductMatrix.ProductMatrixAlg.isAnticommutativeMul_iff`,
  `PaperLib.ProductMatrix.ProductMatrixAlg.isAnticommutativeMul_iff_of_two_mul_cancel`:
  matrix criteria for anticommutativity (`x * x = 0`).

## References

* D. Cheng, H. Qi, and Y. Zhao, *An Introduction to Semi-Tensor Product of Matrices and Its
  Applications*, World Scientific, Hackensack, NJ (2011), doi:10.1142/8323.
* N. Jacobson, *Basic Algebra*, W. H. Freeman and Co., San Francisco, CA (1974).
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer-Verlag, New York (1972), doi:10.1007/978-1-4612-6398-2.
-/

public section

open scoped NonUnitalAlgEquiv
namespace PaperLib.ProductMatrix.ProductMatrixAlg

open _root_.Matrix NonAssocAlg
open PaperLib.Matrix (kroneckerReindex kroneckerReindex_apply_finProdFinEquiv
  kroneckerReindex_zero_left kroneckerReindex_zero_right kroneckerReindex_one_one
  kroneckerReindex_mul kroneckerReindex_add_left kroneckerReindex_add_right smul_kroneckerReindex
  kroneckerReindex_smul)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Matrix conjugation equations and `GL (Fin k) R` equivalences -/

section Isomorphisms

variable {k : ℕ} {R : Type*} [CommRing R]

/-- A matrix `g : GL (Fin k) R` satisfies `g.val * P = Q * kroneckerReindex g.val g.val` iff
`Q = g.val * P * kroneckerReindex g.inv g.inv`. -/
theorem gl_mul_eq_iff_eq_conj (P Q : Matrix (Fin k) (Fin (k * k)) R) (g : GL (Fin k) R) :
    g.val * P = Q * kroneckerReindex g.val g.val ↔
      Q = g.val * P * kroneckerReindex g.inv g.inv := by
  have hL : kroneckerReindex g.val g.val * kroneckerReindex g.inv g.inv = 1 := by
    rw [← kroneckerReindex_mul, g.val_inv, kroneckerReindex_one_one]
  have hR : kroneckerReindex g.inv g.inv * kroneckerReindex g.val g.val = 1 := by
    rw [← kroneckerReindex_mul, g.inv_val, kroneckerReindex_one_one]
  constructor
  · intro h
    rw [← Matrix.mul_one Q, ← hL, ← Matrix.mul_assoc, ← h]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one]

/-- Invertible intertwining equation in the inverse direction
`g.inv * Q = P * kroneckerReindex g.inv g.inv`. -/
theorem gl_mul_eq_symm {P Q : Matrix (Fin k) (Fin (k * k)) R} {g : GL (Fin k) R}
    (hg : g.val * P = Q * kroneckerReindex g.val g.val) :
    g.inv * Q = P * kroneckerReindex g.inv g.inv := by
  have hL : g.inv * g.val = 1 := g.inv_val
  have hg' : Q = g.val * P * kroneckerReindex g.inv g.inv :=
    (gl_mul_eq_iff_eq_conj P Q g).mp hg
  calc g.inv * Q
      = g.inv * (g.val * P * kroneckerReindex g.inv g.inv) := by rw [hg']
    _ = (g.inv * g.val) * P * kroneckerReindex g.inv g.inv := by
        simp only [Matrix.mul_assoc]
    _ = P * kroneckerReindex g.inv g.inv := by rw [hL, Matrix.one_mul]

private lemma mulVec_productMatrixAlg (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (M : Matrix (Fin k) (Fin k) R)
    (hM : M * P = Q * kroneckerReindex M M) (x y : ProductMatrixAlg P) :
    M *ᵥ (x * y).val = Q *ᵥ vecKronecker (M *ᵥ x.val) (M *ᵥ y.val) := by
  rw [LinearMap.BilinAlg.mul_val, toBilinMapOfProductMatrix_apply, Matrix.mulVec_mulVec, hM,
    ← Matrix.mulVec_mulVec, kroneckerReindex_mulVec_vecKronecker]

/-- Constructs a non-unital `R`-algebra equivalence `ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q`
from `g : GL (Fin k) R` satisfying `g.val * P = Q * kroneckerReindex g.val g.val`. -/
def equivOfGL (P Q : Matrix (Fin k) (Fin (k * k)) R) (g : GL (Fin k) R)
    (hg : g.val * P = Q * kroneckerReindex g.val g.val) :
    ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q where
  toFun x := ⟨g.val *ᵥ x.val⟩
  invFun y := ⟨g.inv *ᵥ y.val⟩
  left_inv x := by
    ext s
    have hinv : g.inv * g.val = 1 := g.inv_val
    change (g.inv *ᵥ (g.val *ᵥ x.val)) s = x.val s
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  right_inv y := by
    ext s
    have hinv : g.val * g.inv = 1 := g.val_inv
    change (g.val *ᵥ (g.inv *ᵥ y.val)) s = y.val s
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  map_mul' x y := by
    ext s
    exact congr_fun (mulVec_productMatrixAlg P Q g.val hg x y) s
  map_add' x y := by
    ext s
    change (g.val *ᵥ (x.val + y.val)) s = (g.val *ᵥ x.val + g.val *ᵥ y.val) s
    rw [Matrix.mulVec_add]
  map_smul' r x := by
    ext s
    change (g.val *ᵥ (r • x.val)) s = (r • (g.val *ᵥ x.val)) s
    rw [Matrix.mulVec_smul]

@[simp, grind =] theorem equivOfGL_apply (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (g : GL (Fin k) R) (hg : g.val * P = Q * kroneckerReindex g.val g.val)
    (x : ProductMatrixAlg P) :
    (equivOfGL P Q g hg x).val = g.val *ᵥ x.val := (rfl)

@[simp, grind =] theorem equivOfGL_symm_apply (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (g : GL (Fin k) R) (hg : g.val * P = Q * kroneckerReindex g.val g.val)
    (y : ProductMatrixAlg Q) :
    ((equivOfGL P Q g hg).symm y).val = g.inv *ᵥ y.val := (rfl)

/-- Applying `equivOfGL` at `g = 1` gives the identity equivalence. -/
theorem equivOfGL_one (P : Matrix (Fin k) (Fin (k * k)) R) :
    equivOfGL P P 1 (by simp [kroneckerReindex_one_one]) =
      NonUnitalAlgEquiv.refl R (ProductMatrixAlg P) := by
  ext x s; simp

/-- Composition of `equivOfGL` corresponds to reverse multiplication `g₂ * g₁` in `GL (Fin k) R`. -/
theorem equivOfGL_trans {P₁ P₂ P₃ : Matrix (Fin k) (Fin (k * k)) R}
    {g₁ g₂ : GL (Fin k) R}
    (hg₁ : g₁.val * P₁ = P₂ * kroneckerReindex g₁.val g₁.val)
    (hg₂ : g₂.val * P₂ = P₃ * kroneckerReindex g₂.val g₂.val) :
    (equivOfGL P₁ P₂ g₁ hg₁).trans (equivOfGL P₂ P₃ g₂ hg₂) =
      equivOfGL P₁ P₃ (g₂ * g₁) (by
        rw [Units.val_mul, Matrix.mul_assoc, hg₁, ← Matrix.mul_assoc, hg₂, Matrix.mul_assoc,
          ← kroneckerReindex_mul]) := by
  ext x s
  simp [NonUnitalAlgEquiv.trans_apply, Matrix.mulVec_mulVec]

private lemma vecKronecker_single_single (i j : Fin k) :
    vecKronecker (Pi.single i (1 : R)) (Pi.single j (1 : R)) =
      Pi.single (finProdFinEquiv (i, j)) 1 := by
  ext col
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective col
  rw [vecKronecker_finProdFinEquiv]
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]

private noncomputable def matrixOfLinearEquiv (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (e : ProductMatrixAlg P ≃ₗ[R] ProductMatrixAlg Q) : Matrix (Fin k) (Fin k) R :=
  LinearMap.toMatrix (productMatrixStdBasis P) (productMatrixStdBasis Q) e.toLinearMap

private lemma matrixOfLinearEquiv_mulVec (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (e : ProductMatrixAlg P ≃ₗ[R] ProductMatrixAlg Q) (x : ProductMatrixAlg P) :
    matrixOfLinearEquiv P Q e *ᵥ x.val = (e x).val := by
  ext s
  have hlin := congr_fun (LinearMap.toMatrix_mulVec_repr (productMatrixStdBasis P)
    (productMatrixStdBasis Q) e.toLinearMap x) s
  have hx : ⇑((productMatrixStdBasis P).repr x) = x.val :=
    funext (productMatrixStdBasis_repr_apply P x)
  rw [hx, productMatrixStdBasis_repr_apply] at hlin
  exact hlin

private noncomputable def glOfNonUnitalAlgEquiv (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (e : ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q) : GL (Fin k) R where
  val := matrixOfLinearEquiv P Q (linearEquivOfNonUnitalAlgEquiv (R := R) e)
  inv := matrixOfLinearEquiv Q P (linearEquivOfNonUnitalAlgEquiv (R := R) e.symm)
  val_inv := by
    ext s j
    set Me := matrixOfLinearEquiv P Q (linearEquivOfNonUnitalAlgEquiv (R := R) e)
    set Mes := matrixOfLinearEquiv Q P (linearEquivOfNonUnitalAlgEquiv (R := R) e.symm)
    have hes : (⟨Mes *ᵥ Pi.single j 1⟩ : ProductMatrixAlg P) =
        (linearEquivOfNonUnitalAlgEquiv (R := R) e.symm) ⟨Pi.single j 1⟩ := by
      ext t
      exact congr_fun (matrixOfLinearEquiv_mulVec Q P
        (linearEquivOfNonUnitalAlgEquiv (R := R) e.symm) ⟨Pi.single j 1⟩) t
    have h := congr_fun (matrixOfLinearEquiv_mulVec P Q
      (linearEquivOfNonUnitalAlgEquiv (R := R) e) ⟨Mes *ᵥ Pi.single j 1⟩) s
    change (Me *ᵥ (Mes *ᵥ Pi.single j 1)) s = _ at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, hes] at h
    simp only [linearEquivOfNonUnitalAlgEquiv_apply, NonUnitalAlgEquiv.apply_symm_apply] at h
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  inv_val := by
    ext s j
    set Me := matrixOfLinearEquiv P Q (linearEquivOfNonUnitalAlgEquiv (R := R) e)
    set Mes := matrixOfLinearEquiv Q P (linearEquivOfNonUnitalAlgEquiv (R := R) e.symm)
    have he : (⟨Me *ᵥ Pi.single j 1⟩ : ProductMatrixAlg Q) =
        (linearEquivOfNonUnitalAlgEquiv (R := R) e) ⟨Pi.single j 1⟩ := by
      ext t
      exact congr_fun (matrixOfLinearEquiv_mulVec P Q
        (linearEquivOfNonUnitalAlgEquiv (R := R) e) ⟨Pi.single j 1⟩) t
    have h := congr_fun (matrixOfLinearEquiv_mulVec Q P
      (linearEquivOfNonUnitalAlgEquiv (R := R) e.symm) ⟨Me *ᵥ Pi.single j 1⟩) s
    change (Mes *ᵥ (Me *ᵥ Pi.single j 1)) s = _ at h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply, he] at h
    simp only [linearEquivOfNonUnitalAlgEquiv_apply, NonUnitalAlgEquiv.symm_apply_apply] at h
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

private lemma glOfNonUnitalAlgEquiv_spec (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (e : ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q) :
    (glOfNonUnitalAlgEquiv P Q e).val * P =
      Q * kroneckerReindex (glOfNonUnitalAlgEquiv P Q e).val
        (glOfNonUnitalAlgEquiv P Q e).val := by
  let g := (glOfNonUnitalAlgEquiv P Q e).val
  rw [← stpBlockCol_ext_iff]
  intro i
  ext s j
  let ei : ProductMatrixAlg P := ⟨Pi.single i 1⟩
  let ej : ProductMatrixAlg P := ⟨Pi.single j 1⟩
  have hmul := congr_fun (congrArg LinearMap.BilinAlg.val (map_mul e ei ej)) s
  have hL : (e (ei * ej)).val s = (g * P) s (finProdFinEquiv (i, j)) := by
    have hgv := congr_fun (matrixOfLinearEquiv_mulVec P Q
      (linearEquivOfNonUnitalAlgEquiv (R := R) e) (ei * ej)) s
    rw [LinearMap.BilinAlg.mul_val, toBilinMapOfProductMatrix_apply] at hgv
    change (g *ᵥ (P *ᵥ vecKronecker (Pi.single i 1) (Pi.single j 1))) s = _ at hgv
    rw [Matrix.mulVec_mulVec, vecKronecker_single_single, Matrix.mulVec_single_one,
      Matrix.col_apply] at hgv
    exact hgv.symm
  have hR : (e ei * e ej).val s = (Q * kroneckerReindex g g) s (finProdFinEquiv (i, j)) := by
    have hi : (e ei).val = g *ᵥ Pi.single i 1 :=
      (matrixOfLinearEquiv_mulVec P Q (linearEquivOfNonUnitalAlgEquiv (R := R) e) ei).symm
    have hj : (e ej).val = g *ᵥ Pi.single j 1 :=
      (matrixOfLinearEquiv_mulVec P Q (linearEquivOfNonUnitalAlgEquiv (R := R) e) ej).symm
    rw [LinearMap.BilinAlg.mul_val, toBilinMapOfProductMatrix_apply]
    change (Q *ᵥ vecKronecker (e ei).val (e ej).val) s = _
    rw [hi, hj, ← kroneckerReindex_mulVec_vecKronecker, Matrix.mulVec_mulVec,
      vecKronecker_single_single, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [stpBlockCol_apply, stpBlockCol_apply]
  exact hL.symm.trans (hmul.trans hR)

/-- Canonical bijection between non-unital algebra equivalences
`ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q` and matrices `g : GL (Fin k) R` satisfying
`g.val * P = Q * kroneckerReindex g.val g.val`. -/
noncomputable def equivGLSubtypeEquiv (P Q : Matrix (Fin k) (Fin (k * k)) R) :
    (ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q) ≃
      {g : GL (Fin k) R // g.val * P = Q * kroneckerReindex g.val g.val} where
  toFun e := ⟨glOfNonUnitalAlgEquiv P Q e, glOfNonUnitalAlgEquiv_spec P Q e⟩
  invFun g := equivOfGL P Q g.1 g.2
  left_inv e := by
    ext x s
    exact congr_fun (matrixOfLinearEquiv_mulVec P Q
      (linearEquivOfNonUnitalAlgEquiv (R := R) e) x) s
  right_inv g := by
    ext s j
    have h := congr_fun (matrixOfLinearEquiv_mulVec P Q
      (linearEquivOfNonUnitalAlgEquiv (R := R) (equivOfGL P Q g.1 g.2)) ⟨Pi.single j 1⟩) s
    rw [linearEquivOfNonUnitalAlgEquiv_apply, equivOfGL_apply,
      Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.mulVec_single_one, Matrix.col_apply] at h
    exact h

@[simp, grind =] theorem equivGLSubtypeEquiv_apply_val (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (e : ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q) (x : ProductMatrixAlg P) :
    (equivGLSubtypeEquiv P Q e).1.val *ᵥ x.val = (e x).val :=
  matrixOfLinearEquiv_mulVec P Q (linearEquivOfNonUnitalAlgEquiv (R := R) e) x

@[simp, grind =] theorem equivGLSubtypeEquiv_symm_apply (P Q : Matrix (Fin k) (Fin (k * k)) R)
    (g : {g : GL (Fin k) R // g.val * P = Q * kroneckerReindex g.val g.val}) :
    (equivGLSubtypeEquiv P Q).symm g = equivOfGL P Q g.1 g.2 := (rfl)

/-- Two product-matrix algebras `ProductMatrixAlg P` and `ProductMatrixAlg Q` are isomorphic iff
there exists `g : GL (Fin k) R` with `g.val * P = Q * kroneckerReindex g.val g.val`. -/
theorem isNonUnitalAlgEquiv_iff_exists_gl (P Q : Matrix (Fin k) (Fin (k * k)) R) :
    Nonempty (ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q) ↔
      ∃ g : GL (Fin k) R, g.val * P = Q * kroneckerReindex g.val g.val :=
  ⟨fun ⟨e⟩ ↦ ⟨(equivGLSubtypeEquiv P Q e).1, (equivGLSubtypeEquiv P Q e).2⟩,
   fun ⟨g, hg⟩ ↦ ⟨equivOfGL P Q g hg⟩⟩

/-- Two product-matrix algebras `ProductMatrixAlg P` and `ProductMatrixAlg Q` are isomorphic iff
there exists `g : GL (Fin k) R` with `Q = g.val * P * kroneckerReindex g.inv g.inv`. -/
theorem isNonUnitalAlgEquiv_iff_exists_gl_conj (P Q : Matrix (Fin k) (Fin (k * k)) R) :
    Nonempty (ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg Q) ↔
      ∃ g : GL (Fin k) R, Q = g.val * P * kroneckerReindex g.inv g.inv := by
  rw [isNonUnitalAlgEquiv_iff_exists_gl]
  exact exists_congr fun g ↦ gl_mul_eq_iff_eq_conj P Q g

/-- The automorphism subgroup of `ProductMatrixAlg P` inside `GL (Fin k) R`. -/
def autSubgroup (P : Matrix (Fin k) (Fin (k * k)) R) : Subgroup (GL (Fin k) R) where
  carrier := {g | g.val * P = P * kroneckerReindex g.val g.val}
  one_mem' := by simp [kroneckerReindex_one_one]
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (g₁ * g₂).val * P = P * kroneckerReindex (g₁ * g₂).val (g₁ * g₂).val
    rw [Units.val_mul, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc,
      ← kroneckerReindex_mul]
  inv_mem' {g} hg := gl_mul_eq_symm hg

@[simp, grind =] theorem mem_autSubgroup (P : Matrix (Fin k) (Fin (k * k)) R)
    (g : GL (Fin k) R) :
    g ∈ autSubgroup P ↔ g.val * P = P * kroneckerReindex g.val g.val := Iff.rfl

/-- Bijection between automorphisms `ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg P` and
`autSubgroup P`. -/
noncomputable def equivAutSubgroup (P : Matrix (Fin k) (Fin (k * k)) R) :
    (ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg P) ≃ autSubgroup P :=
  equivGLSubtypeEquiv P P

@[simp, grind =] theorem equivAutSubgroup_apply_val (P : Matrix (Fin k) (Fin (k * k)) R)
    (e : ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg P) (x : ProductMatrixAlg P) :
    ((equivAutSubgroup P e).1 : Matrix (Fin k) (Fin k) R) *ᵥ x.val = (e x).val :=
  equivGLSubtypeEquiv_apply_val P P e x

@[simp, grind =] theorem equivAutSubgroup_symm_apply (P : Matrix (Fin k) (Fin (k * k)) R)
    (g : autSubgroup P) :
    (equivAutSubgroup P).symm g = equivOfGL P P g.1 ((mem_autSubgroup P g.1).mp g.2) := (rfl)

/-- `equivAutSubgroup` maps composition `e₁.trans e₂` to multiplication `g₂ * g₁`. -/
theorem equivAutSubgroup_trans (P : Matrix (Fin k) (Fin (k * k)) R)
    (e₁ e₂ : ProductMatrixAlg P ≃ₙₐ[R] ProductMatrixAlg P) :
    (equivAutSubgroup P (e₁.trans e₂) : GL (Fin k) R) =
      (equivAutSubgroup P e₂ : GL (Fin k) R) * (equivAutSubgroup P e₁ : GL (Fin k) R) := by
  ext s j
  have h1 := equivAutSubgroup_apply_val P e₁ ⟨Pi.single j 1⟩
  have h2 := equivAutSubgroup_apply_val P e₂ (e₁ ⟨Pi.single j 1⟩)
  have h12 := equivAutSubgroup_apply_val P (e₁.trans e₂) ⟨Pi.single j 1⟩
  rw [NonUnitalAlgEquiv.trans_apply] at h12
  rw [← h1, Matrix.mulVec_mulVec] at h2
  have eqv := congr_fun (h12.trans h2.symm) s
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_single_one,
    Matrix.col_apply] at eqv
  simpa [Units.val_mul] using eqv

end Isomorphisms

/-! ### 2. Derivation Lie algebra via matrix intertwining equation -/

section Derivations

variable {k : ℕ} {R : Type*} [CommRing R]

private lemma kroneckerReindex_sub_left (A₁ A₂ B : Matrix (Fin k) (Fin k) R) :
    kroneckerReindex (A₁ - A₂) B = kroneckerReindex A₁ B - kroneckerReindex A₂ B := by
  ext i j; simp [sub_mul]

private lemma kroneckerReindex_sub_right (A B₁ B₂ : Matrix (Fin k) (Fin k) R) :
    kroneckerReindex A (B₁ - B₂) = kroneckerReindex A B₁ - kroneckerReindex A B₂ := by
  ext i j; simp [mul_sub]

private lemma derivation_matrix_lie_mem (P : Matrix (Fin k) (Fin (k * k)) R)
    {D E : Matrix (Fin k) (Fin k) R}
    (hD : D * P = P * (kroneckerReindex D 1 + kroneckerReindex 1 D))
    (hE : E * P = P * (kroneckerReindex E 1 + kroneckerReindex 1 E)) :
    (D * E - E * D) * P =
      P * (kroneckerReindex (D * E - E * D) 1 + kroneckerReindex 1 (D * E - E * D)) := by
  have hDE : (D * E) * P =
      P * (kroneckerReindex (D * E) 1 + kroneckerReindex E D +
        kroneckerReindex D E + kroneckerReindex 1 (D * E)) := by
    calc (D * E) * P = D * (E * P) := Matrix.mul_assoc _ _ _
      _ = D * (P * (kroneckerReindex E 1 + kroneckerReindex 1 E)) := by rw [hE]
      _ = (D * P) * (kroneckerReindex E 1 + kroneckerReindex 1 E) := (Matrix.mul_assoc _ _ _).symm
      _ = P * ((kroneckerReindex D 1 + kroneckerReindex 1 D) *
            (kroneckerReindex E 1 + kroneckerReindex 1 E)) := by rw [hD, Matrix.mul_assoc]
      _ = P * (kroneckerReindex (D * E) 1 + kroneckerReindex E D +
            kroneckerReindex D E + kroneckerReindex 1 (D * E)) := by
          congr 1
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            ← kroneckerReindex_mul, ← kroneckerReindex_mul,
            ← kroneckerReindex_mul, ← kroneckerReindex_mul]
          simp only [Matrix.one_mul, Matrix.mul_one]
          abel
  have hED : (E * D) * P =
      P * (kroneckerReindex (E * D) 1 + kroneckerReindex D E +
        kroneckerReindex E D + kroneckerReindex 1 (E * D)) := by
    calc (E * D) * P = E * (D * P) := Matrix.mul_assoc _ _ _
      _ = E * (P * (kroneckerReindex D 1 + kroneckerReindex 1 D)) := by rw [hD]
      _ = (E * P) * (kroneckerReindex D 1 + kroneckerReindex 1 D) := (Matrix.mul_assoc _ _ _).symm
      _ = P * ((kroneckerReindex E 1 + kroneckerReindex 1 E) *
            (kroneckerReindex D 1 + kroneckerReindex 1 D)) := by rw [hE, Matrix.mul_assoc]
      _ = P * (kroneckerReindex (E * D) 1 + kroneckerReindex D E +
            kroneckerReindex E D + kroneckerReindex 1 (E * D)) := by
          congr 1
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            ← kroneckerReindex_mul, ← kroneckerReindex_mul,
            ← kroneckerReindex_mul, ← kroneckerReindex_mul]
          simp only [Matrix.one_mul, Matrix.mul_one]
          abel
  rw [Matrix.sub_mul, hDE, hED, ← Matrix.mul_sub, kroneckerReindex_sub_left,
    kroneckerReindex_sub_right]
  congr 1
  abel

/-- The Lie subalgebra of `Matrix (Fin k) (Fin k) R` consisting of derivation matrices `D`
satisfying `D * P = P * (kroneckerReindex D 1 + kroneckerReindex 1 D)`. -/
def derivationLieSubalgebra (P : Matrix (Fin k) (Fin (k * k)) R) :
    LieSubalgebra R (Matrix (Fin k) (Fin k) R) where
  carrier := {D | D * P = P * (kroneckerReindex D 1 + kroneckerReindex 1 D)}
  zero_mem' := by simp [kroneckerReindex_zero_left, kroneckerReindex_zero_right]
  add_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ + D₂) * P = P * (kroneckerReindex (D₁ + D₂) 1 + kroneckerReindex 1 (D₁ + D₂))
    rw [Matrix.add_mul, h₁, h₂, ← Matrix.mul_add, kroneckerReindex_add_left,
      kroneckerReindex_add_right]
    congr 1; abel
  smul_mem' r {D} h := by
    change (r • D) * P = P * (kroneckerReindex (r • D) 1 + kroneckerReindex 1 (r • D))
    rw [Matrix.smul_mul, h, ← Matrix.mul_smul, smul_kroneckerReindex, kroneckerReindex_smul,
      smul_add]
  lie_mem' {D E} hD hE := derivation_matrix_lie_mem P hD hE

@[simp, grind =] theorem mem_derivationLieSubalgebra (P : Matrix (Fin k) (Fin (k * k)) R)
    (D : Matrix (Fin k) (Fin k) R) :
    D ∈ derivationLieSubalgebra P ↔
      D * P = P * (kroneckerReindex D 1 + kroneckerReindex 1 D) := Iff.rfl

private noncomputable def endMatrixOfProductMatrixAlg (P : Matrix (Fin k) (Fin (k * k)) R) :
    Module.End R (ProductMatrixAlg P) ≃ₗ⁅R⁆ Matrix (Fin k) (Fin k) R :=
  (LinearMap.toMatrixAlgEquiv (productMatrixStdBasis P)).toLieEquiv

private lemma endMatrixOfProductMatrixAlg_mulVec (P : Matrix (Fin k) (Fin (k * k)) R)
    (D : Module.End R (ProductMatrixAlg P)) (x : ProductMatrixAlg P) :
    endMatrixOfProductMatrixAlg P D *ᵥ x.val = (D x).val := by
  ext s
  have h := congr_fun (LinearMap.toMatrix_mulVec_repr (productMatrixStdBasis P)
    (productMatrixStdBasis P) D x) s
  have hx : ⇑((productMatrixStdBasis P).repr x) = x.val :=
    funext (productMatrixStdBasis_repr_apply P x)
  rw [hx, productMatrixStdBasis_repr_apply] at h
  exact h

private lemma endMatrix_symm_apply_val (P : Matrix (Fin k) (Fin (k * k)) R)
    (D : Matrix (Fin k) (Fin k) R) (x : ProductMatrixAlg P) :
    ((endMatrixOfProductMatrixAlg P).symm D x).val = D *ᵥ x.val := by
  have h := endMatrixOfProductMatrixAlg_mulVec P ((endMatrixOfProductMatrixAlg P).symm D) x
  simpa using h.symm

private lemma mem_derivationLieAlgebra_iff_mem_subalgebra (P : Matrix (Fin k) (Fin (k * k)) R)
    (D : Module.End R (ProductMatrixAlg P)) :
    D ∈ TauCeti.derivationLieAlgebra R (ProductMatrixAlg P) ↔
      endMatrixOfProductMatrixAlg P D ∈ derivationLieSubalgebra P := by
  let M := endMatrixOfProductMatrixAlg P D
  rw [TauCeti.mem_derivationLieAlgebra, mem_derivationLieSubalgebra]
  constructor
  · intro hD
    rw [← stpBlockCol_ext_iff]
    intro i
    ext s j
    let ei : ProductMatrixAlg P := ⟨Pi.single i 1⟩
    let ej : ProductMatrixAlg P := ⟨Pi.single j 1⟩
    have hij := congr_fun (congrArg LinearMap.BilinAlg.val (hD ei ej)) s
    have hL : (D (ei * ej)).val s = (M * P) s (finProdFinEquiv (i, j)) := by
      rw [← (congr_fun (endMatrixOfProductMatrixAlg_mulVec P D (ei * ej)) s)]
      rw [LinearMap.BilinAlg.mul_val, toBilinMapOfProductMatrix_apply]
      change (M *ᵥ (P *ᵥ vecKronecker (Pi.single i 1) (Pi.single j 1))) s = _
      rw [Matrix.mulVec_mulVec, vecKronecker_single_single, Matrix.mulVec_single_one,
        Matrix.col_apply]
    have hR : (D ei * ej + ei * D ej).val s =
        (P * (kroneckerReindex M (1 : Matrix (Fin k) (Fin k) R) +
          kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) M)) s (finProdFinEquiv (i, j)) := by
      have h1 : (D ei).val = M *ᵥ Pi.single i 1 :=
        (endMatrixOfProductMatrixAlg_mulVec P D ei).symm
      have h2 : (D ej).val = M *ᵥ Pi.single j 1 :=
        (endMatrixOfProductMatrixAlg_mulVec P D ej).symm
      rw [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val, LinearMap.BilinAlg.mul_val,
        toBilinMapOfProductMatrix_apply, toBilinMapOfProductMatrix_apply]
      change (P *ᵥ vecKronecker (D ei).val ej.val + P *ᵥ vecKronecker ei.val (D ej).val) s = _
      rw [h1, h2]
      have hlhs : P *ᵥ vecKronecker (M *ᵥ Pi.single i 1) (Pi.single j (1 : R)) +
          P *ᵥ vecKronecker (Pi.single i (1 : R)) (M *ᵥ Pi.single j 1) =
          (P * (kroneckerReindex M (1 : Matrix (Fin k) (Fin k) R) +
            kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) M)) *ᵥ
            vecKronecker (Pi.single i 1) (Pi.single j 1) := by
        have hA : vecKronecker (M *ᵥ Pi.single i 1) (Pi.single j (1 : R)) =
            kroneckerReindex M (1 : Matrix (Fin k) (Fin k) R) *ᵥ
              vecKronecker (Pi.single i 1) (Pi.single j 1) := by
          rw [kroneckerReindex_mulVec_vecKronecker, Matrix.one_mulVec]
        have hB : vecKronecker (Pi.single i (1 : R)) (M *ᵥ Pi.single j 1) =
            kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) M *ᵥ
              vecKronecker (Pi.single i 1) (Pi.single j 1) := by
          rw [kroneckerReindex_mulVec_vecKronecker, Matrix.one_mulVec]
        rw [hA, hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
          ← Matrix.mul_add]
      rw [hlhs, vecKronecker_single_single, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [stpBlockCol_apply, stpBlockCol_apply]
    exact hL.symm.trans (hij.trans hR)
  · intro hM x y
    ext s
    have hL : (D (x * y)).val = (M * P) *ᵥ vecKronecker x.val y.val := by
      rw [← endMatrixOfProductMatrixAlg_mulVec P D (x * y)]
      rw [LinearMap.BilinAlg.mul_val, toBilinMapOfProductMatrix_apply, Matrix.mulVec_mulVec]
    have hR : (D x * y + x * D y).val =
        (P * (kroneckerReindex M (1 : Matrix (Fin k) (Fin k) R) +
          kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) M)) *ᵥ vecKronecker x.val y.val := by
      have hx : (D x).val = M *ᵥ x.val := (endMatrixOfProductMatrixAlg_mulVec P D x).symm
      have hy : (D y).val = M *ᵥ y.val := (endMatrixOfProductMatrixAlg_mulVec P D y).symm
      rw [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val, LinearMap.BilinAlg.mul_val,
        toBilinMapOfProductMatrix_apply, toBilinMapOfProductMatrix_apply, hx, hy]
      have hA : vecKronecker (M *ᵥ x.val) y.val =
          kroneckerReindex M (1 : Matrix (Fin k) (Fin k) R) *ᵥ vecKronecker x.val y.val := by
        simpa using (kroneckerReindex_mulVec_vecKronecker M (1 : Matrix (Fin k) (Fin k) R)
          x.val y.val).symm
      have hB : vecKronecker x.val (M *ᵥ y.val) =
          kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) M *ᵥ vecKronecker x.val y.val := by
        simpa using (kroneckerReindex_mulVec_vecKronecker (1 : Matrix (Fin k) (Fin k) R) M
          x.val y.val).symm
      rw [hA, hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
        ← Matrix.mul_add]
    exact congr_fun (hL.trans ((congrArg (· *ᵥ vecKronecker x.val y.val) hM).trans hR.symm)) s

/-- Canonical Lie algebra isomorphism between `TauCeti.derivationLieAlgebra R (ProductMatrixAlg P)`
and `derivationLieSubalgebra P`. -/
noncomputable def derivationLieAlgebraEquiv (P : Matrix (Fin k) (Fin (k * k)) R) :
    TauCeti.derivationLieAlgebra R (ProductMatrixAlg P) ≃ₗ⁅R⁆ derivationLieSubalgebra P :=
  LieEquiv.ofSubalgebras _ _ (endMatrixOfProductMatrixAlg P) <| by
    refine SetLike.ext fun M ↦ ?_
    obtain ⟨D, rfl⟩ := (endMatrixOfProductMatrixAlg P).surjective M
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, mem_derivationLieAlgebra_iff_mem_subalgebra]

@[simp, grind =] theorem derivationLieAlgebraEquiv_apply (P : Matrix (Fin k) (Fin (k * k)) R)
    (D : TauCeti.derivationLieAlgebra R (ProductMatrixAlg P)) (x : ProductMatrixAlg P) :
    (derivationLieAlgebraEquiv P D : Matrix (Fin k) (Fin k) R) *ᵥ x.val =
      ((D : Module.End R (ProductMatrixAlg P)) x).val :=
  endMatrixOfProductMatrixAlg_mulVec P D.1 x

@[simp, grind =] theorem derivationLieAlgebraEquiv_symm_apply
    (P : Matrix (Fin k) (Fin (k * k)) R)
    (D : derivationLieSubalgebra P) (x : ProductMatrixAlg P) :
    (((derivationLieAlgebraEquiv P).symm D : Module.End R (ProductMatrixAlg P)) x).val =
      (D : Matrix (Fin k) (Fin k) R) *ᵥ x.val :=
  endMatrix_symm_apply_val P D.1 x

end Derivations

/-! ### 3. Anticommutativity criterion for `ProductMatrixAlg P` -/

section Anticommutativity

variable {k : ℕ} {R : Type*} [CommRing R]

/-- `ProductMatrixAlg P` is anticommutative (`x * x = 0`) iff its diagonal `(i, i)` columns
vanish and `P * (1 + stpSwapMatrixSq k k R) = 0`. -/
theorem isAnticommutativeMul_iff (P : Matrix (Fin k) (Fin (k * k)) R) :
    IsAnticommutativeMul (ProductMatrixAlg P) ↔
      (∀ i s : Fin k, P s (finProdFinEquiv (i, i)) = 0) ∧
        P * (1 + stpSwapMatrixSq k k R) = 0 := by
  rw [NonAssocAlg.isAnticommutativeMul_iff]
  constructor
  · intro h
    have hdiag : ∀ i s : Fin k, P s (finProdFinEquiv (i, i)) = 0 := by
      intro i s
      have hi := congr_fun (congrArg LinearMap.BilinAlg.val
        (h (productMatrixStdBasis P i))) s
      simpa [LinearMap.BilinAlg.mul_val, productMatrixStdBasis_val, vecKronecker_single_single,
        Matrix.mulVec_single_one, Matrix.col_apply] using hi
    refine ⟨hdiag, ?_⟩
    rw [← stpBlockCol_ext_iff]
    intro i
    ext s j
    rw [stpBlockCol_apply, stpBlockCol_zero, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_apply, mul_stpSwapMatrixSq_apply_finProdFinEquiv]
    have hsum := congr_fun (congrArg LinearMap.BilinAlg.val
      (IsAnticommutativeMul.mul_add_swap h (productMatrixStdBasis P i)
        (productMatrixStdBasis P j))) s
    simpa [LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val, productMatrixStdBasis_val,
      vecKronecker_single_single, Matrix.mulVec_single_one, Matrix.col_apply] using hsum
  · rintro ⟨hdiag, hskew⟩ x
    have hentry : ∀ i j s : Fin k,
        P s (finProdFinEquiv (i, j)) + P s (finProdFinEquiv (j, i)) = 0 := by
      intro i j s
      have h0 := congr_fun (congr_fun hskew s) (finProdFinEquiv (i, j))
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
        mul_stpSwapMatrixSq_apply_finProdFinEquiv, Matrix.zero_apply] at h0
      exact h0
    ext s
    rw [LinearMap.BilinAlg.mul_val, toBilinMapOfProductMatrix_apply,
      LinearMap.BilinAlg.zero_val]
    change (P *ᵥ vecKronecker x.val x.val) s = 0
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [vecKronecker_finProdFinEquiv]
    let f : Fin k → Fin k → R := fun i j ↦ P s (finProdFinEquiv (i, j)) * (x.val i * x.val j)
    have hpair : ∀ i j : Fin k, f i j + f j i = 0 := fun i j ↦ by
      dsimp [f]
      have := hentry i j s
      calc P s (finProdFinEquiv (i, j)) * (x.val i * x.val j) +
            P s (finProdFinEquiv (j, i)) * (x.val j * x.val i)
          = (P s (finProdFinEquiv (i, j)) + P s (finProdFinEquiv (j, i))) *
              (x.val i * x.val j) := by ring
        _ = 0 := by rw [this, zero_mul]
    have hlt_gt : (∑ p : Fin k × Fin k with p.1 < p.2, f p.1 p.2) +
        (∑ p : Fin k × Fin k with p.2 < p.1, f p.1 p.2) = 0 := by
      have hbij : ∑ p : Fin k × Fin k with p.2 < p.1, f p.1 p.2 =
          ∑ p : Fin k × Fin k with p.1 < p.2, f p.2 p.1 := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by simpa using hp)
          (fun p _ q _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ ↦ hpair p.1 p.2
    have hsplit : ∑ p : Fin k × Fin k, f p.1 p.2 =
        (∑ p : Fin k × Fin k with p.1 < p.2, f p.1 p.2) +
        (∑ p : Fin k × Fin k with p.1 = p.2, f p.1 p.2) +
        (∑ p : Fin k × Fin k with p.2 < p.1, f p.1 p.2) := by
      classical
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k × Fin k))
        (fun p ↦ p.1 < p.2)]
      have hsub : (Finset.univ.filter fun p : Fin k × Fin k ↦ ¬p.1 < p.2) =
          (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 = p.2) ∪
            (Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [hsub, Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega)]
      ring
    have heq0 : ∑ p : Fin k × Fin k with p.1 = p.2, f p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [f, hp, hdiag]
    have hsum : (∑ x_1 : Fin k, ∑ x_2 : Fin k, f x_1 x_2) = ∑ p : Fin k × Fin k, f p.1 p.2 :=
      (Fintype.sum_prod_type fun p : Fin k × Fin k ↦ f p.1 p.2).symm
    change ∑ x_1 : Fin k, ∑ x_2 : Fin k, f x_1 x_2 = 0
    rw [hsum, hsplit, heq0, add_zero]
    exact hlt_gt

/-- When `2` is a non-zero-divisor in `R`, `ProductMatrixAlg P` is anticommutative iff
`P * (1 + stpSwapMatrixSq k k R) = 0`. -/
theorem isAnticommutativeMul_iff_of_two_mul_cancel (P : Matrix (Fin k) (Fin (k * k)) R)
    (h2 : ∀ r : R, 2 * r = 0 → r = 0) :
    IsAnticommutativeMul (ProductMatrixAlg P) ↔ P * (1 + stpSwapMatrixSq k k R) = 0 := by
  rw [isAnticommutativeMul_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i s ↦ h2 _ ?_, h⟩⟩
  have h0 := congr_fun (congr_fun h s) (finProdFinEquiv (i, i))
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
    mul_stpSwapMatrixSq_apply_finProdFinEquiv, Matrix.zero_apply] at h0
  simpa [two_mul] using h0

end Anticommutativity

/-! ### 4. Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

private lemma mul_kroneckerReindex_apply_finProdFinEquiv {k : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin k) (Fin (k * k)) R) (A B : Matrix (Fin k) (Fin k) R) (s i j : Fin k) :
    (P * kroneckerReindex A B) s (finProdFinEquiv (i, j)) =
      ∑ a : Fin k, ∑ b : Fin k, P s (finProdFinEquiv (a, b)) * (A a i * B b j) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kroneckerReindex_apply_finProdFinEquiv]

private lemma mul_kroneckerReindex_deriv_apply_finProdFinEquiv {k : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin k) (Fin (k * k)) R) (D : Matrix (Fin k) (Fin k) R) (s i j : Fin k) :
    (P * (kroneckerReindex D (1 : Matrix (Fin k) (Fin k) R) +
        kroneckerReindex (1 : Matrix (Fin k) (Fin k) R) D)) s (finProdFinEquiv (i, j)) =
      (∑ a : Fin k, P s (finProdFinEquiv (a, j)) * D a i) +
        (∑ b : Fin k, P s (finProdFinEquiv (i, b)) * D b j) := by
  rw [Matrix.mul_add, Matrix.add_apply, mul_kroneckerReindex_apply_finProdFinEquiv,
    mul_kroneckerReindex_apply_finProdFinEquiv]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Matrix.one_apply, eq_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Matrix.one_apply, eq_comm]

/-- Concrete `Fin 2` non-vacuity witness: the non-trivial 2-dimensional anticommutative algebra
over `ℚ` admits a nontrivial diagonal automorphism `diag(1, 2)` and a nontrivial derivation
`diag(0, 1)`. -/
private theorem finTwoNilpotent_aut_der_witness :
    let P : Matrix (Fin 2) (Fin 4) ℚ := Matrix.of fun s col ↦
      if (s : ℕ) = 1 ∧ (col : ℕ) = 1 then 1
      else if (s : ℕ) = 1 ∧ (col : ℕ) = 2 then -1 else 0
    IsAnticommutativeMul (ProductMatrixAlg P) ∧
      (∃ g : GL (Fin 2) ℚ, g ∈ autSubgroup P ∧ g ≠ 1) ∧
      (∃ D : Matrix (Fin 2) (Fin 2) ℚ, D ∈ derivationLieSubalgebra P ∧ D ≠ 0) := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · rw [isAnticommutativeMul_iff]
    refine ⟨fun i s ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases s <;> dsimp [P, finProdFinEquiv]
    · rw [← stpBlockCol_ext_iff]
      intro i
      ext s j
      rw [stpBlockCol_apply, stpBlockCol_zero, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_one,
        Matrix.add_apply, mul_stpSwapMatrixSq_apply_finProdFinEquiv]
      fin_cases i <;> fin_cases s <;> fin_cases j <;> (dsimp [P, finProdFinEquiv]; norm_num)
  · let gMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 2 else 0
    let gInv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 2 else 0
    let g : GL (Fin 2) ℚ := ⟨gMat, gInv,
      by ext i j
         simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.ext_iff]
         fin_cases i <;> fin_cases j <;> (dsimp [gMat, gInv]; norm_num),
      by ext i j
         simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.ext_iff]
         fin_cases i <;> fin_cases j <;> (dsimp [gMat, gInv]; norm_num)⟩
    refine ⟨g, ?_, fun h ↦ ?_⟩
    · rw [mem_autSubgroup, ← stpBlockCol_ext_iff]
      intro i
      ext s j
      rw [stpBlockCol_apply, stpBlockCol_apply, Matrix.mul_apply,
        mul_kroneckerReindex_apply_finProdFinEquiv]
      simp only [Fin.sum_univ_two]
      fin_cases i <;> fin_cases s <;> fin_cases j <;>
        (dsimp [g, gMat, P, finProdFinEquiv]; norm_num)
    · have h11 := congrArg (fun u : GL (Fin 2) ℚ ↦ (u : Matrix (Fin 2) (Fin 2) ℚ) 1 1) h
      dsimp [g, gMat] at h11
      norm_num [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply] at h11
  · let D : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0
    refine ⟨D, ?_, fun h ↦ ?_⟩
    · rw [mem_derivationLieSubalgebra, ← stpBlockCol_ext_iff]
      intro i
      ext s j
      rw [stpBlockCol_apply, stpBlockCol_apply, Matrix.mul_apply,
        mul_kroneckerReindex_deriv_apply_finProdFinEquiv]
      simp only [Fin.sum_univ_two]
      fin_cases i <;> fin_cases s <;> fin_cases j <;> (dsimp [D, P, finProdFinEquiv]; norm_num)
    · have h11 := congr_fun (congr_fun h 1) 1
      dsimp [D] at h11
      norm_num at h11

/-- Concrete `Fin 3` witness: the 3-dimensional Heisenberg product matrix over `ℚ` is
anticommutative and admits a nonzero outer derivation `diag(1, 0, 1)`. -/
private theorem finThreeHeisenberg_der_witness :
    let P : Matrix (Fin 3) (Fin 9) ℚ := Matrix.of fun s col ↦
      if (s : ℕ) = 0 ∧ (col : ℕ) = 5 then 1
      else if (s : ℕ) = 0 ∧ (col : ℕ) = 7 then -1 else 0
    IsAnticommutativeMul (ProductMatrixAlg P) ∧
      ∃ D : Matrix (Fin 3) (Fin 3) ℚ, D ∈ derivationLieSubalgebra P ∧ D ≠ 0 := by
  intro P
  refine ⟨?_, ?_⟩
  · rw [isAnticommutativeMul_iff]
    refine ⟨fun i s ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases s <;> dsimp [P, finProdFinEquiv]
    · rw [← stpBlockCol_ext_iff]
      intro i
      ext s j
      rw [stpBlockCol_apply, stpBlockCol_zero, Matrix.zero_apply, Matrix.mul_add, Matrix.mul_one,
        Matrix.add_apply, mul_stpSwapMatrixSq_apply_finProdFinEquiv]
      fin_cases i <;> fin_cases s <;> fin_cases j <;> (dsimp [P, finProdFinEquiv]; norm_num)
  · let D : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then 1 else 0
    refine ⟨D, ?_, fun h ↦ ?_⟩
    · rw [mem_derivationLieSubalgebra, ← stpBlockCol_ext_iff]
      intro i
      ext s j
      rw [stpBlockCol_apply, stpBlockCol_apply, Matrix.mul_apply,
        mul_kroneckerReindex_deriv_apply_finProdFinEquiv]
      simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases s <;> fin_cases j <;> (dsimp [D, P, finProdFinEquiv]; norm_num)
    · have h00 := congr_fun (congr_fun h 0) 0
      dsimp [D] at h00
      norm_num at h00

end Witnesses

end PaperLib.ProductMatrix.ProductMatrixAlg
