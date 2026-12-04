module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Symplectic Transvections, Artin Braid and Lantern Relations, and Torelli Exact Sequences

This module develops the algebraic core of the homological symplectic representation on
`TauCeti.GLSymplecticFin g R` ($\mathrm{Sp}_{2g}(R)$) over any commutative ring $R$ and over
$\mathbb{Z}$ under standard Lean axioms:

1. **Symplectic form & Picard–Lefschetz transvections**: `symplecticForm`, `symplecticBasisA`,
   `symplecticBasisB`, nondegeneracy, symplectic invariance, and `symplecticTransvection`
   $T_a(x) = x + \omega(x, a) a$ with exact uniqueness $T_a = T_b \iff a = \pm b$ over any domain.
2. **Commutation, Artin braid, and conjugation**: `symplecticTransvection_comm_iff`,
   `symplecticTransvection_braidRelation_iff_pairOne`, and `symplecticTransvection_conj`.
3. **2-chain & lantern relations**: `twoChain_relation_cube`, `twoChain_relation_fourth`,
   `twoChain_relation_sixth`, and `lantern_relation`.
4. **Lickorish & Burkhardt generation and $\mathrm{SL}_2(R) \simeq^* \mathrm{Sp}_2(R)$**:
   `IsPrimitiveLatticeVector`, `lickorishGeneratorSet`, `lickorishGeneratorFinset_card` ($3g - 1$),
   `lickorish_closure_eq_top`, `symplecticGroup_generated_by_transvections`, and
   `slTwoEquivGLSymplecticOne`.
5. **Torelli short exact sequence & witnesses**: `torelliQuotientEquiv`,
   `torelliKernel_exactSequence_genusG`, and concrete genus-$1$ and genus-$2$ witnesses.
-/

public section

open Matrix

namespace LowDimTopology.DehnWuHandle

universe u

private abbrev matOf {g : ℕ} {R : Type u} [CommRing R] (φ : TauCeti.GLSymplecticFin g R) :
    Matrix (Fin (g + g)) (Fin (g + g)) R :=
  ((φ : GL (Fin (g + g)) R) : Matrix (Fin (g + g)) (Fin (g + g)) R)

private theorem mulVec_dotProduct {n : ℕ} {R : Type u} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-! ### 1. Standard symplectic form and canonical basis -/

section SymplecticForm

variable (g : ℕ) (R : Type u) [CommRing R]

/-- The standard alternating bilinear form $\omega(x, y) = x \cdot (J_{2g} y)$ on $R^{2g}$. -/
def symplecticForm (x y : Fin (g + g) → R) : R :=
  x ⬝ᵥ (TauCeti.JFin g R *ᵥ y)

/-- Definitional unfolding of `symplecticForm`. -/
theorem symplecticForm_def (x y : Fin (g + g) → R) :
    symplecticForm g R x y = x ⬝ᵥ (TauCeti.JFin g R *ᵥ y) := by rfl

/-- The $i$-th standard $A$-cycle basis vector $e_i \in R^{2g}$. -/
def symplecticBasisA (i : Fin g) : Fin (g + g) → R :=
  Pi.single (finSumFinEquiv (Sum.inl i)) 1

/-- The $i$-th standard $B$-cycle basis vector $f_i \in R^{2g}$. -/
def symplecticBasisB (i : Fin g) : Fin (g + g) → R :=
  Pi.single (finSumFinEquiv (Sum.inr i)) 1

/-- Definitional unfolding of `symplecticBasisA`. -/
theorem symplecticBasisA_def (i : Fin g) :
    symplecticBasisA g R i = Pi.single (finSumFinEquiv (Sum.inl i)) 1 := by rfl

/-- Definitional unfolding of `symplecticBasisB`. -/
theorem symplecticBasisB_def (i : Fin g) :
    symplecticBasisB g R i = Pi.single (finSumFinEquiv (Sum.inr i)) 1 := by rfl

variable {g R}

/-- Evaluation of $e_i$ at an upper-block coordinate `Fin.castAdd g j`. -/
@[simp]
theorem symplecticBasisA_apply_castAdd (i j : Fin g) :
    symplecticBasisA g R i (Fin.castAdd g j) = if j = i then 1 else 0 := by
  simp [symplecticBasisA, Pi.single_apply]

/-- Evaluation of $e_i$ at a lower-block coordinate `j.addNat g`. -/
@[simp]
theorem symplecticBasisA_apply_addNat (i j : Fin g) :
    symplecticBasisA g R i (j.addNat g) = 0 := by
  have hne : j.addNat g ≠ Fin.castAdd g i := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [symplecticBasisA, hne]

/-- Evaluation of $f_i$ at an upper-block coordinate `Fin.castAdd g j`. -/
@[simp]
theorem symplecticBasisB_apply_castAdd (i j : Fin g) :
    symplecticBasisB g R i (Fin.castAdd g j) = 0 := by
  have hne : Fin.castAdd g j ≠ i.addNat g := fun h => by
    have := congrArg Fin.val h; simp at this; omega
  simp [symplecticBasisB, hne]

/-- Evaluation of $f_i$ at a lower-block coordinate `j.addNat g`. -/
@[simp]
theorem symplecticBasisB_apply_addNat (i j : Fin g) :
    symplecticBasisB g R i (j.addNat g) = if j = i then 1 else 0 := by
  simp [symplecticBasisB, Pi.single_apply]

/-- The standard symplectic form is alternating: $\omega(x, x) = 0$. -/
@[simp] theorem symplecticForm_self (x : Fin (g + g) → R) : symplecticForm g R x x = 0 :=
  TauCeti.dotProduct_JFin_mulVec_self x

/-- Skew-symmetry of the standard symplectic form: $\omega(y, x) = -\omega(x, y)$. -/
theorem symplecticForm_skew (x y : Fin (g + g) → R) :
    symplecticForm g R y x = -symplecticForm g R x y :=
  TauCeti.dotProduct_JFin_mulVec_eq_neg x y

/-- Zero in the left argument of `symplecticForm`. -/
@[simp] theorem symplecticForm_zero_left (y : Fin (g + g) → R) :
    symplecticForm g R 0 y = 0 := by simp [symplecticForm]

/-- Zero in the right argument of `symplecticForm`. -/
@[simp] theorem symplecticForm_zero_right (x : Fin (g + g) → R) :
    symplecticForm g R x 0 = 0 := by simp [symplecticForm]

/-- Left additivity of `symplecticForm`. -/
theorem symplecticForm_add_left (x₁ x₂ y : Fin (g + g) → R) :
    symplecticForm g R (x₁ + x₂) y = symplecticForm g R x₁ y + symplecticForm g R x₂ y := by
  simp [symplecticForm, add_dotProduct]

/-- Right additivity of `symplecticForm`. -/
theorem symplecticForm_add_right (x y₁ y₂ : Fin (g + g) → R) :
    symplecticForm g R x (y₁ + y₂) = symplecticForm g R x y₁ + symplecticForm g R x y₂ := by
  simp [symplecticForm, Matrix.mulVec_add, dotProduct_add]

/-- Left scalar linearity of `symplecticForm`. -/
theorem symplecticForm_smul_left (c : R) (x y : Fin (g + g) → R) :
    symplecticForm g R (c • x) y = c * symplecticForm g R x y := by
  simp [symplecticForm, smul_dotProduct]

/-- Right scalar linearity of `symplecticForm`. -/
theorem symplecticForm_smul_right (c : R) (x y : Fin (g + g) → R) :
    symplecticForm g R x (c • y) = c * symplecticForm g R x y := by
  simp [symplecticForm, Matrix.mulVec_smul, dotProduct_smul]

/-- Left negation of `symplecticForm`. -/
@[simp] theorem symplecticForm_neg_left (x y : Fin (g + g) → R) :
    symplecticForm g R (-x) y = -symplecticForm g R x y := by simp [symplecticForm, neg_dotProduct]

/-- Right negation of `symplecticForm`. -/
@[simp] theorem symplecticForm_neg_right (x y : Fin (g + g) → R) :
    symplecticForm g R x (-y) = -symplecticForm g R x y := by
  simp [symplecticForm, Matrix.mulVec_neg, dotProduct_neg]

/-- Left subtraction of `symplecticForm`. -/
theorem symplecticForm_sub_left (x₁ x₂ y : Fin (g + g) → R) :
    symplecticForm g R (x₁ - x₂) y = symplecticForm g R x₁ y - symplecticForm g R x₂ y := by
  simp [sub_eq_add_neg, symplecticForm_add_left]

/-- Right subtraction of `symplecticForm`. -/
theorem symplecticForm_sub_right (x y₁ y₂ : Fin (g + g) → R) :
    symplecticForm g R x (y₁ - y₂) = symplecticForm g R x y₁ - symplecticForm g R x y₂ := by
  simp [sub_eq_add_neg, symplecticForm_add_right]

/-- Pairing with $J_{2g} e_k$ extracts the $k$-th coordinate: $\omega(J_{2g} e_k, y) = y_k$. -/
theorem symplecticForm_JFin_mulVec_single (k : Fin (g + g)) (y : Fin (g + g) → R) :
    symplecticForm g R (TauCeti.JFin g R *ᵥ Pi.single k 1) y = y k := by
  rw [symplecticForm_def, mulVec_dotProduct, Matrix.mulVec_mulVec, TauCeti.JFin_transpose,
    Matrix.neg_mul, TauCeti.JFin_mul_self, neg_neg, Matrix.one_mulVec]
  simp [dotProduct, Pi.single_apply]

/-- Left nondegeneracy of the standard symplectic form over any commutative ring $R$. -/
theorem symplecticForm_nondegenerate_left {x : Fin (g + g) → R}
    (hx : ∀ y : Fin (g + g) → R, symplecticForm g R x y = 0) : x = 0 := by
  funext k
  have hk := hx (TauCeti.JFin g R *ᵥ Pi.single k 1)
  rw [symplecticForm_skew, symplecticForm_JFin_mulVec_single, neg_eq_zero] at hk
  exact hk

/-- Right nondegeneracy of the standard symplectic form over any commutative ring $R$. -/
theorem symplecticForm_nondegenerate_right {y : Fin (g + g) → R}
    (hy : ∀ x : Fin (g + g) → R, symplecticForm g R x y = 0) : y = 0 := by
  funext k
  have hk := hy (TauCeti.JFin g R *ᵥ Pi.single k 1)
  rwa [symplecticForm_JFin_mulVec_single] at hk

/-- Every element of $\mathrm{Sp}_{2g}(R)$ preserves `symplecticForm`. -/
theorem symplecticForm_mulVec_of_mem (φ : TauCeti.GLSymplecticFin g R)
    (x y : Fin (g + g) → R) :
    symplecticForm g R
        (((φ : GL (Fin (g + g)) R) : Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x)
        (((φ : GL (Fin (g + g)) R) : Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ y) =
      symplecticForm g R x y := by
  have hφ : (matOf φ)ᵀ * TauCeti.JFin g R * matOf φ = TauCeti.JFin g R :=
    TauCeti.GLSymplecticFin.mem_iff'.mp φ.2
  rw [symplecticForm_def, symplecticForm_def]
  change (matOf φ *ᵥ x) ⬝ᵥ (TauCeti.JFin g R *ᵥ (matOf φ *ᵥ y)) = x ⬝ᵥ (TauCeti.JFin g R *ᵥ y)
  rw [mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hφ]

private theorem single_dotProduct_JFin_mulVec_single (a b : Fin g ⊕ Fin g) :
    (Pi.single (finSumFinEquiv a) (1 : R)) ⬝ᵥ
      (TauCeti.JFin g R *ᵥ Pi.single (finSumFinEquiv b) (1 : R)) = Matrix.J (Fin g) R a b := by
  have hJ : TauCeti.JFin g R (finSumFinEquiv a) (finSumFinEquiv b) = Matrix.J (Fin g) R a b := by
    have h := congrFun (congrFun (TauCeti.JFin_submatrix g R) a) b
    simpa only [Matrix.submatrix_apply] using h
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, hJ]

/-- Evaluation of `symplecticForm` on two $A$-basis vectors: $\omega(e_i, e_j) = 0$. -/
@[simp]
theorem symplecticForm_basisA_basisA (i j : Fin g) :
    symplecticForm g R (symplecticBasisA g R i) (symplecticBasisA g R j) = 0 := by
  rw [symplecticForm_def, symplecticBasisA_def, symplecticBasisA_def,
    single_dotProduct_JFin_mulVec_single]
  simp [Matrix.J, Matrix.fromBlocks]

/-- Evaluation of `symplecticForm` on two $B$-basis vectors: $\omega(f_i, f_j) = 0$. -/
@[simp]
theorem symplecticForm_basisB_basisB (i j : Fin g) :
    symplecticForm g R (symplecticBasisB g R i) (symplecticBasisB g R j) = 0 := by
  rw [symplecticForm_def, symplecticBasisB_def, symplecticBasisB_def,
    single_dotProduct_JFin_mulVec_single]
  simp [Matrix.J, Matrix.fromBlocks]

/-- Evaluation of `symplecticForm` on $e_i$ and $f_j$: $\omega(e_i, f_j) = -\delta_{ij}$. -/
@[simp]
theorem symplecticForm_basisA_basisB (i j : Fin g) :
    symplecticForm g R (symplecticBasisA g R i) (symplecticBasisB g R j) =
      if i = j then -1 else 0 := by
  rw [symplecticForm_def, symplecticBasisA_def, symplecticBasisB_def,
    single_dotProduct_JFin_mulVec_single]
  by_cases h : i = j
  · subst h; simp [Matrix.J, Matrix.fromBlocks]
  · simp [Matrix.J, Matrix.fromBlocks, h]

/-- Evaluation of `symplecticForm` on $f_i$ and $e_j$: $\omega(f_i, e_j) = \delta_{ij}$. -/
@[simp]
theorem symplecticForm_basisB_basisA (i j : Fin g) :
    symplecticForm g R (symplecticBasisB g R i) (symplecticBasisA g R j) =
      if i = j then 1 else 0 := by
  rw [symplecticForm_skew, symplecticForm_basisA_basisB]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h; simp [h, h']

end SymplecticForm

/-! ### 2. Homological Picard–Lefschetz symplectic transvections -/

section Transvection

variable {g : ℕ} {R : Type u} [CommRing R]

/-- The homological Picard–Lefschetz symplectic transvection $T_a \in \mathrm{Sp}_{2g}(R)$
along $a \in R^{2g}$, defined as `TauCeti.GLSymplecticFin.symplecticTransvection a (-1)` so that
$T_a(x) = x + \omega(x, a) a$. -/
noncomputable def symplecticTransvection (a : Fin (g + g) → R) : TauCeti.GLSymplecticFin g R :=
  TauCeti.GLSymplecticFin.symplecticTransvection a (-1)

/-- Action of `symplecticTransvection a` on a vector $x$: $T_a(x) = x + \omega(x, a) a$. -/
@[simp]
theorem symplecticTransvection_mulVec (a x : Fin (g + g) → R) :
    (((symplecticTransvection a : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
        Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x =
      x + symplecticForm g R x a • a := by
  rw [symplecticTransvection, TauCeti.GLSymplecticFin.coe_symplecticTransvection_mulVec,
    neg_one_mul, ← TauCeti.dotProduct_JFin_mulVec_eq_neg, symplecticForm_def]

/-- Action of `(symplecticTransvection a)⁻¹` on $x$: $T_a^{-1}(x) = x - \omega(x, a) a$. -/
theorem symplecticTransvection_inv_mulVec (a x : Fin (g + g) → R) :
    ((((symplecticTransvection a)⁻¹ : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
        Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x =
      x - symplecticForm g R x a • a := by
  rw [symplecticTransvection, TauCeti.GLSymplecticFin.symplecticTransvection_inv, neg_neg,
    TauCeti.GLSymplecticFin.coe_symplecticTransvection_mulVec, one_mul,
    TauCeti.dotProduct_JFin_mulVec_eq_neg, ← symplecticForm_def, neg_smul, sub_eq_add_neg]

/-- Transvection along the zero vector is the identity. -/
@[simp]
theorem symplecticTransvection_zero : symplecticTransvection (0 : Fin (g + g) → R) = 1 :=
  TauCeti.GLSymplecticFin.symplecticTransvection_zero_left (-1)

/-- Transvection is invariant under reversing orientation: $T_{-a} = T_a$. -/
@[simp]
theorem symplecticTransvection_neg (a : Fin (g + g) → R) :
    symplecticTransvection (-a) = symplecticTransvection a := by
  have h : -a = (-1 : R) • a := by simp
  rw [symplecticTransvection, symplecticTransvection, h,
    TauCeti.GLSymplecticFin.symplecticTransvection_smul]
  norm_num

/-- A transvection fixes its own direction vector: $T_a(a) = a$. -/
theorem symplecticTransvection_self (a : Fin (g + g) → R) :
    (((symplecticTransvection a : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
        Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ a = a := by
  simp [symplecticTransvection_mulVec]

/-- A transvection fixes every vector $\omega$-orthogonal to $a$. -/
theorem symplecticTransvection_eq_self_of_symplecticForm_eq_zero {a x : Fin (g + g) → R}
    (h : symplecticForm g R x a = 0) :
    (((symplecticTransvection a : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
        Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x = x := by
  simp [symplecticTransvection_mulVec, h]

/-- Reindexed along `finSumFinEquiv`, every `symplecticTransvection` belongs to
`Matrix.symplecticGroup`. -/
theorem symplecticTransvection_mem_symplecticGroup (a : Fin (g + g) → R) :
    ((((symplecticTransvection a : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
        Matrix (Fin (g + g)) (Fin (g + g)) R).submatrix finSumFinEquiv finSumFinEquiv) ∈
      Matrix.symplecticGroup (Fin g) R :=
  TauCeti.submatrix_mem_symplecticGroup
    (TauCeti.GLSymplecticFin.mem_iff.mp (symplecticTransvection a).2)

private theorem ext_of_mulVec_eq {φ ψ : TauCeti.GLSymplecticFin g R}
    (h : ∀ x : Fin (g + g) → R, matOf φ *ᵥ x = matOf ψ *ᵥ x) : φ = ψ :=
  Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j => h (Pi.single j 1)))

private theorem mul_mulVec (φ ψ : TauCeti.GLSymplecticFin g R) (x : Fin (g + g) → R) :
    matOf (φ * ψ) *ᵥ x = matOf φ *ᵥ (matOf ψ *ᵥ x) := by
  change (matOf φ * matOf ψ) *ᵥ x = _; rw [Matrix.mulVec_mulVec]

/-- Over an integral domain, $T_a = T_b \iff a = b \vee a = -b$. -/
theorem symplecticTransvection_eq_iff [IsDomain R] (a b : Fin (g + g) → R) :
    symplecticTransvection a = symplecticTransvection b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hmul : ∀ k j : Fin (g + g), a k * a j = b k * b j := fun k j => by
      have hx := congrArg (fun φ : TauCeti.GLSymplecticFin g R =>
        (matOf φ *ᵥ (TauCeti.JFin g R *ᵥ Pi.single k 1)) j) h
      simp only [matOf, symplecticTransvection_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        symplecticForm_JFin_mulVec_single] at hx
      exact add_left_cancel hx
    by_cases ha : a = 0
    · left; subst ha; funext k; have hk := hmul k k
      simp only [Pi.zero_apply, zero_mul] at hk; exact (mul_self_eq_zero.mp hk.symm).symm
    · obtain ⟨k₀, hk₀⟩ : ∃ k₀, a k₀ ≠ 0 := Function.ne_iff.mp ha
      have hsq : (a k₀ - b k₀) * (a k₀ + b k₀) = 0 := by linear_combination hmul k₀ k₀
      rcases mul_eq_zero.mp hsq with hsub | hadd
      · left; have heq : a k₀ = b k₀ := sub_eq_zero.mp hsub
        funext j; have hj := hmul k₀ j; rw [heq] at hj; exact mul_left_cancel₀ (heq ▸ hk₀) hj
      · right; have hneg : a k₀ = -b k₀ := eq_neg_of_add_eq_zero_left hadd
        have hb₀ : b k₀ ≠ 0 := fun hb0 => hk₀ (by rw [hneg, hb0, neg_zero])
        funext j; have hj := hmul k₀ j; rw [hneg] at hj
        have hj' : b k₀ * (-a j) = b k₀ * b j := by linear_combination hj
        exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hb₀ hj')
  · rintro (rfl | rfl)
    · rfl
    · exact symplecticTransvection_neg b

/-- Conjugation equivariance of symplectic transvections:
$\varphi T_a \varphi^{-1} = T_{\varphi a}$. -/
theorem symplecticTransvection_conj (φ : TauCeti.GLSymplecticFin g R) (a : Fin (g + g) → R) :
    φ * symplecticTransvection a * φ⁻¹ =
      symplecticTransvection
        (((φ : GL (Fin (g + g)) R) : Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ a) :=
  TauCeti.GLSymplecticFin.mul_symplecticTransvection_mul_inv φ a (-1)

/-! ### 3. Commutation and Artin braid relations -/

private theorem transvection_mul_mulVec (a b x : Fin (g + g) → R) :
    matOf (symplecticTransvection a * symplecticTransvection b) *ᵥ x =
      x + (symplecticForm g R x a - symplecticForm g R x b * symplecticForm g R a b) • a +
        symplecticForm g R x b • b := by
  rw [mul_mulVec, symplecticTransvection_mulVec, symplecticTransvection_mulVec,
    symplecticForm_add_left, symplecticForm_smul_left, symplecticForm_skew a b]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Commutation relation: if $\omega(a, b) = 0$, then $T_a T_b = T_b T_a$. -/
theorem symplecticTransvection_comm_of_pairZero {a b : Fin (g + g) → R}
    (h : symplecticForm g R a b = 0) :
    symplecticTransvection a * symplecticTransvection b =
      symplecticTransvection b * symplecticTransvection a := by
  refine ext_of_mulVec_eq fun x => ?_
  have hba : symplecticForm g R b a = 0 := by rw [symplecticForm_skew, h, neg_zero]
  rw [transvection_mul_mulVec, transvection_mul_mulVec, h, hba]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Over an integral domain, $T_a T_b = T_b T_a \iff \omega(a, b) = 0$. -/
theorem symplecticTransvection_comm_iff [IsDomain R] (a b : Fin (g + g) → R) :
    symplecticTransvection a * symplecticTransvection b =
        symplecticTransvection b * symplecticTransvection a ↔
      symplecticForm g R a b = 0 := by
  refine ⟨fun hcomm => ?_, symplecticTransvection_comm_of_pairZero⟩
  by_contra hne
  have ha := congrArg (fun φ : TauCeti.GLSymplecticFin g R => matOf φ *ᵥ a) hcomm
  rw [transvection_mul_mulVec, mul_mulVec, symplecticTransvection_self,
    symplecticTransvection_mulVec, symplecticForm_self, zero_sub] at ha
  have ha0 : a = 0 := by
    funext i; have hi := congrFun ha i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    have h0 : symplecticForm g R a b * symplecticForm g R a b * a i = 0 := by linear_combination -hi
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hne hne)
  exact hne (by rw [ha0, symplecticForm_zero_left])

private theorem transvection_aba_mulVec (a b x : Fin (g + g) → R) :
    matOf (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) *ᵥ x =
      x + (2 * symplecticForm g R x a - symplecticForm g R x a * symplecticForm g R a b ^ 2 -
          symplecticForm g R x b * symplecticForm g R a b) • a +
        (symplecticForm g R x b + symplecticForm g R x a * symplecticForm g R a b) • b := by
  rw [mul_assoc, mul_mulVec, symplecticTransvection_mulVec, transvection_mul_mulVec]
  simp only [symplecticForm_add_left, symplecticForm_smul_left, symplecticForm_self,
    symplecticForm_skew a b]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact difference formula for the Artin braid commutator:
$(T_a T_b T_a - T_b T_a T_b)(x) = (1 - \omega(a, b)^2) \cdot (T_a(x) - T_b(x))$. -/
theorem symplecticTransvection_braid_diff_mulVec (a b x : Fin (g + g) → R) :
    ((((symplecticTransvection a * symplecticTransvection b * symplecticTransvection a :
        TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
        Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x) -
      ((((symplecticTransvection b * symplecticTransvection a * symplecticTransvection b :
          TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
          Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x) =
      (1 - symplecticForm g R a b ^ 2) •
        ((((symplecticTransvection a : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
            Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x -
          (((symplecticTransvection b : TauCeti.GLSymplecticFin g R) : GL (Fin (g + g)) R) :
              Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x) := by
  change matOf (symplecticTransvection a * symplecticTransvection b *
      symplecticTransvection a) *ᵥ x -
    matOf (symplecticTransvection b * symplecticTransvection a *
      symplecticTransvection b) *ᵥ x = _
  rw [transvection_aba_mulVec, transvection_aba_mulVec, symplecticTransvection_mulVec,
    symplecticTransvection_mulVec, symplecticForm_skew a b]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Artin braid relation: if $\omega(a, b) = \pm 1$, then $T_a T_b T_a = T_b T_a T_b$. -/
theorem symplecticTransvection_braidRelation_of_pairOne {a b : Fin (g + g) → R}
    (h : symplecticForm g R a b = 1 ∨ symplecticForm g R a b = -1) :
    symplecticTransvection a * symplecticTransvection b * symplecticTransvection a =
      symplecticTransvection b * symplecticTransvection a * symplecticTransvection b := by
  refine ext_of_mulVec_eq fun x => sub_eq_zero.mp ?_
  rw [symplecticTransvection_braid_diff_mulVec]
  have hsq : 1 - symplecticForm g R a b ^ 2 = 0 := by rcases h with h1 | h1 <;> rw [h1] <;> ring
  rw [hsq, zero_smul]

/-- Characterization of the Artin braid relation over any integral domain $R$: for distinct
transvections $T_a \ne T_b$, $T_a T_b T_a = T_b T_a T_b \iff \omega(a, b) = \pm 1$. -/
theorem symplecticTransvection_braidRelation_iff_pairOne [IsDomain R] {a b : Fin (g + g) → R}
    (hne : symplecticTransvection a ≠ symplecticTransvection b) :
    symplecticTransvection a * symplecticTransvection b * symplecticTransvection a =
        symplecticTransvection b * symplecticTransvection a * symplecticTransvection b ↔
      symplecticForm g R a b = 1 ∨ symplecticForm g R a b = -1 := by
  refine ⟨fun hbraid => ?_, symplecticTransvection_braidRelation_of_pairOne⟩
  have hex : ∃ x : Fin (g + g) → R,
      matOf (symplecticTransvection a) *ᵥ x ≠ matOf (symplecticTransvection b) *ᵥ x := by
    by_contra hall; push Not at hall; exact hne (ext_of_mulVec_eq hall)
  obtain ⟨x, hx⟩ := hex
  have hdiff : (1 - symplecticForm g R a b ^ 2) •
      (matOf (symplecticTransvection a) *ᵥ x - matOf (symplecticTransvection b) *ᵥ x) = 0 := by
    rw [← symplecticTransvection_braid_diff_mulVec, hbraid, sub_self]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hx)
  have hcoeff : 1 - symplecticForm g R a b ^ 2 = 0 := by
    have hdi := congrFun hdiff i; simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hdi
    exact (mul_eq_zero.mp hdi).resolve_right hi
  have hfac : (symplecticForm g R a b - 1) * (symplecticForm g R a b + 1) = 0 := by
    linear_combination -hcoeff
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

/-! ### 4. 2-chain relation and homological Johnson–Dehn lantern relation -/

/-- 2-chain cube identity: if $\omega(a, b) = \pm 1$, then $(T_a T_b)^3 = (T_a T_b T_a)^2$. -/
theorem twoChain_relation_cube {a b : Fin (g + g) → R}
    (h : symplecticForm g R a b = 1 ∨ symplecticForm g R a b = -1) :
    (symplecticTransvection a * symplecticTransvection b) ^ 3 =
      (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 2 := by
  have hb := symplecticTransvection_braidRelation_of_pairOne h
  calc (symplecticTransvection a * symplecticTransvection b) ^ 3
      = (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) *
          (symplecticTransvection b * symplecticTransvection a * symplecticTransvection b) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 2 := by
        rw [hb, pow_two]

private theorem twoChain_aba_sq_mulVec {a b : Fin (g + g) → R}
    (h : symplecticForm g R a b = 1 ∨ symplecticForm g R a b = -1) (x : Fin (g + g) → R) :
    matOf ((symplecticTransvection a * symplecticTransvection b *
        symplecticTransvection a) ^ 2) *ᵥ x =
      x - (2 * symplecticForm g R a b * symplecticForm g R x b) • a +
        (2 * symplecticForm g R a b * symplecticForm g R x a) • b := by
  rw [pow_two, mul_mulVec, transvection_aba_mulVec, transvection_aba_mulVec]
  simp only [symplecticForm_add_left, symplecticForm_smul_left, symplecticForm_self,
    symplecticForm_skew a b]
  rcases h with h1 | h1 <;> rw [h1] <;> ext i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- 2-chain fourth-power relation: if $\omega(a, b) = \pm 1$, then $(T_a T_b T_a)^4 = 1$. -/
theorem twoChain_relation_fourth {a b : Fin (g + g) → R}
    (h : symplecticForm g R a b = 1 ∨ symplecticForm g R a b = -1) :
    (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 4 = 1 := by
  refine ext_of_mulVec_eq fun x => ?_
  have hpow : (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 4 =
      (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 2 *
        (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 2 := by
    rw [← pow_add]
  rw [hpow, mul_mulVec, twoChain_aba_sq_mulVec h, twoChain_aba_sq_mulVec h]
  simp only [symplecticForm_add_left, symplecticForm_sub_left, symplecticForm_smul_left,
    symplecticForm_self, symplecticForm_skew a b]
  change _ = (1 : Matrix (Fin (g + g)) (Fin (g + g)) R) *ᵥ x; rw [Matrix.one_mulVec]
  rcases h with h1 | h1 <;> rw [h1] <;> ext i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- 2-chain sixth-power relation: if $\omega(a, b) = \pm 1$, then $(T_a T_b)^6 = 1$. -/
theorem twoChain_relation_sixth {a b : Fin (g + g) → R}
    (h : symplecticForm g R a b = 1 ∨ symplecticForm g R a b = -1) :
    (symplecticTransvection a * symplecticTransvection b) ^ 6 = 1 := by
  have h6 : (symplecticTransvection a * symplecticTransvection b) ^ 6 =
      ((symplecticTransvection a * symplecticTransvection b) ^ 3) ^ 2 := by rw [← pow_mul]
  rw [h6, twoChain_relation_cube h, ← pow_mul]; exact twoChain_relation_fourth h

/-- Homological Johnson–Dehn lantern relation: if $b_1 + b_2 + b_3 + b_4 = 0$ and
$b_1, b_2, b_3$ are pairwise $\omega$-orthogonal, then
$T_{b_1} T_{b_2} T_{b_3} T_{b_4} = T_{b_1 + b_2} T_{b_2 + b_3} T_{b_1 + b_3}$. -/
theorem lantern_relation {b₁ b₂ b₃ b₄ : Fin (g + g) → R} (hsum : b₁ + b₂ + b₃ + b₄ = 0)
    (h12 : symplecticForm g R b₁ b₂ = 0) (h13 : symplecticForm g R b₁ b₃ = 0)
    (h23 : symplecticForm g R b₂ b₃ = 0) :
    symplecticTransvection b₁ * symplecticTransvection b₂ *
        symplecticTransvection b₃ * symplecticTransvection b₄ =
      symplecticTransvection (b₁ + b₂) * symplecticTransvection (b₂ + b₃) *
        symplecticTransvection (b₁ + b₃) := by
  have hb4 : b₄ = -(b₁ + b₂ + b₃) := eq_neg_of_add_eq_zero_right hsum
  have h21 : symplecticForm g R b₂ b₁ = 0 := by rw [symplecticForm_skew, h12, neg_zero]
  have h31 : symplecticForm g R b₃ b₁ = 0 := by rw [symplecticForm_skew, h13, neg_zero]
  have h32 : symplecticForm g R b₃ b₂ = 0 := by rw [symplecticForm_skew, h23, neg_zero]
  subst hb4; refine ext_of_mulVec_eq fun x => ?_
  simp only [mul_mulVec, symplecticTransvection_mulVec, symplecticForm_add_left,
    symplecticForm_add_right, symplecticForm_smul_left, symplecticForm_neg_left,
    symplecticForm_neg_right, symplecticForm_self, h12, h13, h23, h21, h31, h32]
  ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

end Transvection

/-! ### 5. Primitive lattice vectors, Lickorish generators, and Burkhardt generation -/

section PrimitiveAndGeneration

/-- A vector $v \in \mathbb{Z}^n$ is **primitive** if the greatest common divisor of its
coordinates is $1$. -/
def IsPrimitiveLatticeVector {n : ℕ} (v : Fin n → ℤ) : Prop :=
  (Finset.univ.gcd fun i => (v i).natAbs) = 1

private theorem exists_sum_mul_eq_finset_gcd {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n)) :
    ∃ u : Fin n → ℤ, ∑ i ∈ s, u i * v i = ((s.gcd (fun i => (v i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih
    let d : ℕ := s.gcd fun i => (v i).natAbs
    let cA : ℤ := Int.gcdA (v a) (d : ℤ)
    let cB : ℤ := Int.gcdB (v a) (d : ℤ)
    have hbez : (Int.gcd (v a) (d : ℤ) : ℤ) = v a * cA + (d : ℤ) * cB :=
      Int.gcd_eq_gcd_ab (v a) (d : ℤ)
    refine ⟨fun i => if i = a then cA else cB * u i, ?_⟩
    rw [Finset.sum_insert ha]
    have hsum :
        ∑ i ∈ s, (if i = a then cA else cB * u i) * v i = cB * ∑ i ∈ s, u i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      simp [hia, mul_assoc]
    have hgcd :
        (((insert a s).gcd (fun i => (v i).natAbs) : ℕ) : ℤ) = (Int.gcd (v a) (d : ℤ) : ℤ) := by
      rw [Finset.gcd_insert]; simp [d, Int.gcd]; rfl
    rw [hsum, hu, hgcd, hbez]
    simp only [ite_true]
    change cA * v a + cB * (d : ℤ) = v a * cA + (d : ℤ) * cB
    ring

/-- Dot-product characterization: $v \in \mathbb{Z}^n$ is primitive iff
$\exists u \in \mathbb{Z}^n,\ u \cdot v = 1$. -/
theorem isPrimitiveLatticeVector_iff_dotProduct {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveLatticeVector v ↔ ∃ u : Fin n → ℤ, u ⬝ᵥ v = 1 := by
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := exists_sum_mul_eq_finset_gcd v Finset.univ
    refine ⟨u, ?_⟩
    rw [dotProduct, hu]
    exact_mod_cast hv
  · rintro ⟨u, hu⟩
    let d : ℕ := Finset.univ.gcd fun i => (v i).natAbs
    have hdvd : (d : ℤ) ∣ u ⬝ᵥ v := by
      rw [dotProduct]
      refine Finset.dvd_sum fun i _ => ?_
      have hi : d ∣ (v i).natAbs :=
        Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ i)
      exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hi) (u i)
    rw [hu] at hdvd
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd)

/-- Dual-functional characterization: $v \in \mathbb{Z}^n$ is primitive iff there exists a
$\mathbb{Z}$-linear functional $f$ with $f(v) = 1$. -/
theorem isPrimitiveLatticeVector_iff_linearMap {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveLatticeVector v ↔ ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, f v = 1 := by
  rw [isPrimitiveLatticeVector_iff_dotProduct]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨{ toFun := fun x => u ⬝ᵥ x
              map_add' := fun x y => dotProduct_add u x y
              map_smul' := fun c x => by
                simp only [RingHom.id_apply, smul_eq_mul, dotProduct, Pi.smul_apply,
                  Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring }, hu⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f (Pi.single i 1), ?_⟩
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℤ) := by ext j; simp [Pi.single_apply]
    have hfv : f v = ∑ i : Fin n, v i * f (Pi.single i 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [dotProduct]
    calc
      ∑ i : Fin n, f (Pi.single i 1) * v i = ∑ i : Fin n, v i * f (Pi.single i 1) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = f v := hfv.symm
      _ = 1 := hf

/-- The zero vector is never primitive. -/
theorem not_isPrimitiveLatticeVector_zero (n : ℕ) :
    ¬ IsPrimitiveLatticeVector (0 : Fin n → ℤ) := by
  rw [isPrimitiveLatticeVector_iff_dotProduct]
  rintro ⟨u, hu⟩; simp at hu

/-- Divisibility characterization of `IsPrimitiveLatticeVector`. -/
theorem isPrimitiveLatticeVector_iff_forall_dvd {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveLatticeVector v ↔ v ≠ 0 ∧ ∀ d : ℕ, (∀ i, (d : ℤ) ∣ v i) → d = 1 := by
  constructor
  · intro hv
    refine ⟨fun h0 => not_isPrimitiveLatticeVector_zero n (h0 ▸ hv), fun d hd => ?_⟩
    have hd' : d ∣ Finset.univ.gcd fun i => (v i).natAbs :=
      Finset.dvd_gcd fun i _ => Int.natCast_dvd.mp (hd i)
    rw [hv] at hd'
    exact Nat.dvd_one.mp hd'
  · rintro ⟨_, hd⟩
    exact hd (Finset.univ.gcd fun i => (v i).natAbs) fun i =>
      Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ i))

/-- Any integer vector with a coordinate equal to $1$ is primitive. -/
theorem isPrimitiveLatticeVector_of_apply_eq_one {n : ℕ} {v : Fin n → ℤ}
    (k : Fin n) (hk : v k = 1) : IsPrimitiveLatticeVector v :=
  (isPrimitiveLatticeVector_iff_dotProduct v).mpr ⟨Pi.single k 1, by simp [hk]⟩

/-- Primitivity is invariant under negation. -/
@[simp]
theorem isPrimitiveLatticeVector_neg {n : ℕ} (v : Fin n → ℤ) :
    IsPrimitiveLatticeVector (-v) ↔ IsPrimitiveLatticeVector v := by
  simp only [IsPrimitiveLatticeVector, Pi.neg_apply, Int.natAbs_neg]

/-- Every standard $A$-basis vector $e_i$ is primitive. -/
theorem isPrimitiveLatticeVector_basisA {g : ℕ} (i : Fin g) :
    IsPrimitiveLatticeVector (symplecticBasisA g ℤ i) :=
  isPrimitiveLatticeVector_of_apply_eq_one (finSumFinEquiv (Sum.inl i)) (by simp)

/-- Every standard $B$-basis vector $f_i$ is primitive. -/
theorem isPrimitiveLatticeVector_basisB {g : ℕ} (i : Fin g) :
    IsPrimitiveLatticeVector (symplecticBasisB g ℤ i) :=
  isPrimitiveLatticeVector_of_apply_eq_one (finSumFinEquiv (Sum.inr i)) (by simp)

/-- The sum $e_i + e_j$ ($i \ne j$) is primitive. -/
theorem isPrimitiveLatticeVector_basisA_add_basisA {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    IsPrimitiveLatticeVector (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j) :=
  isPrimitiveLatticeVector_of_apply_eq_one (finSumFinEquiv (Sum.inl i)) (by simp [hij])

/-- The sum $f_i + f_j$ ($i \ne j$) is primitive. -/
theorem isPrimitiveLatticeVector_basisB_add_basisB {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    IsPrimitiveLatticeVector (symplecticBasisB g ℤ i + symplecticBasisB g ℤ j) :=
  isPrimitiveLatticeVector_of_apply_eq_one (finSumFinEquiv (Sum.inr i)) (by simp [hij])

/-- The sum $e_i + f_j$ is always primitive. -/
theorem isPrimitiveLatticeVector_basisA_add_basisB {g : ℕ} (i j : Fin g) :
    IsPrimitiveLatticeVector (symplecticBasisA g ℤ i + symplecticBasisB g ℤ j) :=
  isPrimitiveLatticeVector_of_apply_eq_one (finSumFinEquiv (Sum.inl i)) (by simp)

/-- Integral symplectic transformations preserve primitive lattice vectors. -/
theorem isPrimitiveLatticeVector_mulVec_iff {g : ℕ} (φ : TauCeti.GLSymplecticFin g ℤ)
    (v : Fin (g + g) → ℤ) :
    IsPrimitiveLatticeVector
        ((((φ : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ)) *ᵥ v) ↔
      IsPrimitiveLatticeVector v := by
  have hfwd : ∀ (ψ : TauCeti.GLSymplecticFin g ℤ) (w : Fin (g + g) → ℤ),
      IsPrimitiveLatticeVector w → IsPrimitiveLatticeVector (matOf ψ *ᵥ w) := by
    intro ψ w hw
    rw [isPrimitiveLatticeVector_iff_dotProduct] at hw ⊢
    obtain ⟨u, hu⟩ := hw
    refine ⟨(matOf ψ⁻¹)ᵀ *ᵥ u, ?_⟩
    rw [mulVec_dotProduct, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    have hmul : matOf ψ⁻¹ * matOf ψ = 1 := congrArg matOf (inv_mul_cancel ψ)
    rw [hmul, Matrix.one_mulVec, hu]
  refine ⟨fun h => ?_, hfwd φ v⟩
  have h' := hfwd φ⁻¹ _ h
  rw [← mul_mulVec, inv_mul_cancel] at h'
  simpa only [matOf, Subgroup.coe_one, Units.val_one, Matrix.one_mulVec] using h'

/-- The **Lickorish generator set** of $\mathrm{Sp}_{2g}(\mathbb{Z})$: the $3g - 1$ adjacent
primitive transvections $T_{e_i}$, $T_{f_i}$, and $T_{e_i + e_{i+1}}$. -/
noncomputable def lickorishGeneratorSet (g : ℕ) : Set (TauCeti.GLSymplecticFin g ℤ) :=
  (Set.range fun i : Fin g => symplecticTransvection (symplecticBasisA g ℤ i)) ∪
    (Set.range fun i : Fin g => symplecticTransvection (symplecticBasisB g ℤ i)) ∪
    {t | ∃ i j : Fin g, i.val + 1 = j.val ∧
      t = symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j)}

/-- Definitional unfolding of `lickorishGeneratorSet`. -/
theorem lickorishGeneratorSet_def (g : ℕ) :
    lickorishGeneratorSet g =
      (Set.range fun i : Fin g => symplecticTransvection (symplecticBasisA g ℤ i)) ∪
        (Set.range fun i : Fin g => symplecticTransvection (symplecticBasisB g ℤ i)) ∪
        {t | ∃ i j : Fin g, i.val + 1 = j.val ∧
          t = symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j)} := by rfl

/-- Membership characterization for `lickorishGeneratorSet g`. -/
theorem mem_lickorishGeneratorSet_iff {g : ℕ} {t : TauCeti.GLSymplecticFin g ℤ} :
    t ∈ lickorishGeneratorSet g ↔
      (∃ i : Fin g, symplecticTransvection (symplecticBasisA g ℤ i) = t) ∨
        (∃ i : Fin g, symplecticTransvection (symplecticBasisB g ℤ i) = t) ∨
        ∃ i j : Fin g, i.val + 1 = j.val ∧
          t = symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j) := by
  simp only [lickorishGeneratorSet_def, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, or_assoc]

/-- Every Lickorish generator is a transvection along a primitive lattice vector. -/
theorem lickorishGeneratorSet_subset_primitiveTransvections (g : ℕ) :
    lickorishGeneratorSet g ⊆
      {t : TauCeti.GLSymplecticFin g ℤ |
        ∃ v : Fin (g + g) → ℤ, IsPrimitiveLatticeVector v ∧ t = symplecticTransvection v} := by
  intro t ht
  rcases mem_lickorishGeneratorSet_iff.mp ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact ⟨symplecticBasisA g ℤ i, isPrimitiveLatticeVector_basisA i, rfl⟩
  · exact ⟨symplecticBasisB g ℤ i, isPrimitiveLatticeVector_basisB i, rfl⟩
  · exact ⟨symplecticBasisA g ℤ i + symplecticBasisA g ℤ j,
      isPrimitiveLatticeVector_basisA_add_basisA (fun h => by subst h; omega), rfl⟩

/-- The finite set of $3g - 1$ Lickorish generators of $\mathrm{Sp}_{2g}(\mathbb{Z})$. -/
noncomputable def lickorishGeneratorFinset (g : ℕ) : Finset (TauCeti.GLSymplecticFin g ℤ) := by
  classical
  exact (Finset.univ.image fun i : Fin g => symplecticTransvection (symplecticBasisA g ℤ i)) ∪
    (Finset.univ.image fun i : Fin g => symplecticTransvection (symplecticBasisB g ℤ i)) ∪
    (Finset.univ.image fun k : Fin (g - 1) =>
      symplecticTransvection
        (symplecticBasisA g ℤ ⟨k.val, by omega⟩ + symplecticBasisA g ℤ ⟨k.val + 1, by omega⟩))

/-- The underlying set of `lickorishGeneratorFinset g` is `lickorishGeneratorSet g`. -/
theorem coe_lickorishGeneratorFinset (g : ℕ) :
    (lickorishGeneratorFinset g : Set (TauCeti.GLSymplecticFin g ℤ)) =
      lickorishGeneratorSet g := by
  classical
  ext t
  simp only [lickorishGeneratorFinset, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, mem_lickorishGeneratorSet_iff, Set.mem_union, Set.mem_range, or_assoc]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨k, rfl⟩; exact ⟨⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩, rfl, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩; refine ⟨⟨i.val, by omega⟩, ?_⟩
    have hj : (⟨i.val + 1, by omega⟩ : Fin g) = j := Fin.ext hij; rw [hj]

/-- `lickorishGeneratorSet g` is finite for every $g \in \mathbb{N}$. -/
theorem lickorishGeneratorSet_finite (g : ℕ) : (lickorishGeneratorSet g).Finite := by
  rw [← coe_lickorishGeneratorFinset]; exact Finset.finite_toSet _

private theorem basisA_ne_basisB_sign {g : ℕ} (i j : Fin g) :
    symplecticBasisA g ℤ i ≠ symplecticBasisB g ℤ j ∧
      symplecticBasisA g ℤ i ≠ -symplecticBasisB g ℤ j := by
  constructor <;> intro h <;> · have := congrFun h (finSumFinEquiv (Sum.inl i)); simp at this

private theorem basisA_ne_add_sign {g : ℕ} (i a b : Fin g) (hab : a ≠ b) :
    symplecticBasisA g ℤ i ≠ symplecticBasisA g ℤ a + symplecticBasisA g ℤ b ∧
      symplecticBasisA g ℤ i ≠ -(symplecticBasisA g ℤ a + symplecticBasisA g ℤ b) := by
  have hidx : ∃ m : Fin g, m ≠ i ∧ (m = a ∨ m = b) :=
    if hia : a = i then ⟨b, hia ▸ hab.symm, Or.inr rfl⟩ else ⟨a, hia, Or.inl rfl⟩
  obtain ⟨m, hmi, hm⟩ := hidx
  constructor <;> intro h <;>
  · have := congrFun h (Fin.castAdd g m)
    rcases hm with rfl | rfl <;> simp [hmi, hab, hab.symm] at this

private theorem basisB_ne_add_sign {g : ℕ} (i a b : Fin g) :
    symplecticBasisB g ℤ i ≠ symplecticBasisA g ℤ a + symplecticBasisA g ℤ b ∧
      symplecticBasisB g ℤ i ≠ -(symplecticBasisA g ℤ a + symplecticBasisA g ℤ b) := by
  constructor <;> intro h <;> · have := congrFun h (finSumFinEquiv (Sum.inr i)); simp at this

/-- Exact cardinality of the Lickorish generator set: $|\mathcal{L}_g| = 3g - 1$ for every
$g \in \mathbb{N}$. -/
theorem lickorishGeneratorFinset_card (g : ℕ) :
    (lickorishGeneratorFinset g).card = 3 * g - 1 := by
  classical
  let sA : Finset (TauCeti.GLSymplecticFin g ℤ) :=
    Finset.univ.image fun i : Fin g => symplecticTransvection (symplecticBasisA g ℤ i)
  let sB : Finset (TauCeti.GLSymplecticFin g ℤ) :=
    Finset.univ.image fun i : Fin g => symplecticTransvection (symplecticBasisB g ℤ i)
  let sC : Finset (TauCeti.GLSymplecticFin g ℤ) :=
    Finset.univ.image fun k : Fin (g - 1) => symplecticTransvection
      (symplecticBasisA g ℤ ⟨k.val, by omega⟩ + symplecticBasisA g ℤ ⟨k.val + 1, by omega⟩)
  have hcardA : sA.card = g := by
    rw [Finset.card_image_of_injective _ fun i j hij => by
      rw [symplecticTransvection_eq_iff] at hij; by_contra hne
      rcases hij with h1 | h1 <;> · have := congrFun h1 (Fin.castAdd g i); simp [hne] at this]
    simp
  have hcardB : sB.card = g := by
    rw [Finset.card_image_of_injective _ fun i j hij => by
      rw [symplecticTransvection_eq_iff] at hij; by_contra hne
      rcases hij with h1 | h1 <;> · have := congrFun h1 (i.addNat g); simp [hne] at this]
    simp
  have hcardC : sC.card = g - 1 := by
    rw [Finset.card_image_of_injective _ fun k m hkm => by
      rw [symplecticTransvection_eq_iff] at hkm; by_contra hne
      have hval : k.val ≠ m.val := fun hv => hne (Fin.ext hv)
      let k0 : Fin g := ⟨k.val, by omega⟩; let k1 : Fin g := ⟨k.val + 1, by omega⟩
      let m0 : Fin g := ⟨m.val, by omega⟩; let m1 : Fin g := ⟨m.val + 1, by omega⟩
      have hk01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
      have hchoose : ∃ r : Fin g, (r = k0 ∨ r = k1) ∧ r ≠ m0 ∧ r ≠ m1 := by
        by_cases hlt : k.val < m.val
        · exact ⟨k0, Or.inl rfl,
            fun h => by have := congrArg Fin.val h; dsimp [k0, m0] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp [k0, m1] at this; omega⟩
        · exact ⟨k1, Or.inr rfl,
            fun h => by have := congrArg Fin.val h; dsimp [k1, m0] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp [k1, m1] at this; omega⟩
      obtain ⟨r, hrk, hrm0, hrm1⟩ := hchoose
      have hLHS : (symplecticBasisA g ℤ k0 + symplecticBasisA g ℤ k1) (Fin.castAdd g r) = 1 := by
        rcases hrk with rfl | rfl <;> simp [hk01, hk01.symm]
      dsimp only [m0, m1] at hrm0 hrm1
      rcases hkm with h1 | h1 <;>
      · have := congrFun h1 (Fin.castAdd g r)
        change (symplecticBasisA g ℤ k0 + symplecticBasisA g ℤ k1) (Fin.castAdd g r) = _ at this
        rw [hLHS] at this; simp [hrm0, hrm1] at this]
    simp
  have hdisjAB : Disjoint sA sB := Finset.disjoint_left.mpr fun t htA htB => by
    rcases Finset.mem_image.mp htA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp htB with ⟨j, _, hj⟩
    rw [symplecticTransvection_eq_iff] at hj
    rcases hj with h1 | h1
    · exact (basisA_ne_basisB_sign i j).1 h1.symm
    · exact (basisA_ne_basisB_sign i j).2 (by rw [← neg_eq_iff_eq_neg]; exact h1.symm)
  have hdisjABC : Disjoint (sA ∪ sB) sC := Finset.disjoint_left.mpr fun t htAB htC => by
    rcases Finset.mem_image.mp htC with ⟨k, _, rfl⟩
    let k0 : Fin g := ⟨k.val, by omega⟩; let k1 : Fin g := ⟨k.val + 1, by omega⟩
    have hne : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    rcases Finset.mem_union.mp htAB with htA | htB
    · rcases Finset.mem_image.mp htA with ⟨i, _, hi⟩
      rw [symplecticTransvection_eq_iff] at hi
      rcases hi with h1 | h1
      · exact (basisA_ne_add_sign i k0 k1 hne).1 h1
      · exact (basisA_ne_add_sign i k0 k1 hne).2 h1
    · rcases Finset.mem_image.mp htB with ⟨i, _, hi⟩
      rw [symplecticTransvection_eq_iff] at hi
      rcases hi with h1 | h1
      · exact (basisB_ne_add_sign i k0 k1).1 h1
      · exact (basisB_ne_add_sign i k0 k1).2 h1
  change (sA ∪ sB ∪ sC).card = 3 * g - 1
  rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB,
    hcardA, hcardB, hcardC]; omega

private noncomputable def handleQuarterTurn {g : ℕ} (k : Fin g) : TauCeti.GLSymplecticFin g ℤ :=
  symplecticTransvection (symplecticBasisA g ℤ k) *
    symplecticTransvection (symplecticBasisB g ℤ k) *
    symplecticTransvection (symplecticBasisA g ℤ k)

private theorem handleQuarterTurn_inv_mulVec_basisA {g : ℕ} (k j : Fin g) :
    matOf (handleQuarterTurn k)⁻¹ *ᵥ symplecticBasisA g ℤ j =
      if j = k then symplecticBasisB g ℤ k else symplecticBasisA g ℤ j := by
  have hinv : (handleQuarterTurn k)⁻¹ =
      (symplecticTransvection (symplecticBasisA g ℤ k))⁻¹ *
        (symplecticTransvection (symplecticBasisB g ℤ k))⁻¹ *
        (symplecticTransvection (symplecticBasisA g ℤ k))⁻¹ := by
    simp only [handleQuarterTurn, _root_.mul_inv_rev, mul_assoc]
  rw [hinv, mul_mulVec, mul_mulVec, symplecticTransvection_inv_mulVec,
    symplecticTransvection_inv_mulVec, symplecticTransvection_inv_mulVec]
  by_cases h : j = k
  · subst h
    simp only [symplecticForm_sub_left, symplecticForm_smul_left, symplecticForm_self,
      symplecticForm_basisA_basisB, symplecticForm_basisB_basisA, ite_true]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp [h]

private noncomputable def handleShear {g : ℕ} (l j : Fin g) : TauCeti.GLSymplecticFin g ℤ :=
  (symplecticTransvection (symplecticBasisA g ℤ l + symplecticBasisB g ℤ j))⁻¹ *
    symplecticTransvection (symplecticBasisA g ℤ l) *
    symplecticTransvection (symplecticBasisB g ℤ j)

private theorem handleShear_mulVec {g : ℕ} {l j : Fin g} (hlj : l ≠ j) (x : Fin (g + g) → ℤ) :
    matOf (handleShear l j) *ᵥ x =
      x - symplecticForm g ℤ x (symplecticBasisB g ℤ j) • symplecticBasisA g ℤ l -
        symplecticForm g ℤ x (symplecticBasisA g ℤ l) • symplecticBasisB g ℤ j := by
  rw [handleShear, mul_mulVec, mul_mulVec, symplecticTransvection_mulVec,
    symplecticTransvection_mulVec, symplecticTransvection_inv_mulVec]
  simp only [symplecticForm_add_left, symplecticForm_add_right, symplecticForm_smul_left,
    symplecticForm_self, symplecticForm_basisA_basisB, symplecticForm_basisB_basisA,
    hlj, hlj.symm, ite_false]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem handleShear_inv_mulVec {g : ℕ} {l j : Fin g} (hlj : l ≠ j)
    (x : Fin (g + g) → ℤ) :
    matOf (handleShear l j)⁻¹ *ᵥ x =
      x + symplecticForm g ℤ x (symplecticBasisB g ℤ j) • symplecticBasisA g ℤ l +
        symplecticForm g ℤ x (symplecticBasisA g ℤ l) • symplecticBasisB g ℤ j := by
  have hinv : (handleShear l j)⁻¹ =
      (symplecticTransvection (symplecticBasisB g ℤ j))⁻¹ *
        (symplecticTransvection (symplecticBasisA g ℤ l))⁻¹ *
        symplecticTransvection (symplecticBasisA g ℤ l + symplecticBasisB g ℤ j) := by
    simp only [handleShear, _root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [hinv, mul_mulVec, mul_mulVec, symplecticTransvection_mulVec,
    symplecticTransvection_inv_mulVec, symplecticTransvection_inv_mulVec]
  simp only [symplecticForm_add_left, symplecticForm_add_right, symplecticForm_sub_left,
    symplecticForm_smul_left, symplecticForm_self, symplecticForm_basisA_basisB,
    symplecticForm_basisB_basisA, hlj, hlj.symm, ite_false]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def handleSwap {g : ℕ} (j l : Fin g) : TauCeti.GLSymplecticFin g ℤ :=
  handleShear l j * (handleShear j l)⁻¹ * handleShear l j

private theorem handleSwap_mulVec_basisA {g : ℕ} {j l m : Fin g} (hjl : j ≠ l) :
    matOf (handleSwap j l) *ᵥ symplecticBasisA g ℤ m =
      if m = j then symplecticBasisA g ℤ l
      else if m = l then -symplecticBasisA g ℤ j
      else symplecticBasisA g ℤ m := by
  rw [handleSwap, mul_mulVec, mul_mulVec, handleShear_mulVec hjl.symm,
    handleShear_inv_mulVec hjl, handleShear_mulVec hjl.symm]
  by_cases hmj : m = j
  · subst hmj
    simp only [symplecticForm_sub_left, symplecticForm_add_left, symplecticForm_smul_left,
      symplecticForm_basisA_basisA, symplecticForm_basisA_basisB, ite_true, hjl, hjl.symm,
      ite_false]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · by_cases hml : m = l
    · subst hml
      simp only [symplecticForm_sub_left, symplecticForm_add_left, symplecticForm_smul_left,
        symplecticForm_basisA_basisA, symplecticForm_basisA_basisB, ite_true, hmj, ite_false]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [symplecticForm_sub_left, symplecticForm_add_left, symplecticForm_smul_left,
        symplecticForm_basisA_basisA, symplecticForm_basisA_basisB, hmj, hml, ite_false]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Lickorish generation theorem**: the $3g - 1$ Lickorish transvections generate
$\mathrm{Sp}_{2g}(\mathbb{Z})$. -/
theorem lickorish_closure_eq_top (g : ℕ) : Subgroup.closure (lickorishGeneratorSet g) = ⊤ := by
  let H : Subgroup (TauCeti.GLSymplecticFin g ℤ) := Subgroup.closure (lickorishGeneratorSet g)
  have hA : ∀ i : Fin g, symplecticTransvection (symplecticBasisA g ℤ i) ∈ H := fun i =>
    Subgroup.subset_closure (mem_lickorishGeneratorSet_iff.mpr (Or.inl ⟨i, rfl⟩))
  have hB : ∀ i : Fin g, symplecticTransvection (symplecticBasisB g ℤ i) ∈ H := fun i =>
    Subgroup.subset_closure (mem_lickorishGeneratorSet_iff.mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
  have hAdj : ∀ i j : Fin g, i.val + 1 = j.val →
      symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j) ∈ H :=
    fun i j hij =>
      Subgroup.subset_closure (mem_lickorishGeneratorSet_iff.mpr (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
  have hW : ∀ k : Fin g, handleQuarterTurn k ∈ H := fun k =>
    H.mul_mem (H.mul_mem (hA k) (hB k)) (hA k)
  have hAF_of_AA : ∀ {i j : Fin g}, i ≠ j →
      symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j) ∈ H →
        symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisB g ℤ j) ∈ H := by
    intro i j hij hAA
    have hconj := H.mul_mem (H.mul_mem (H.inv_mem (hW j)) hAA) (H.inv_mem (H.inv_mem (hW j)))
    rw [symplecticTransvection_conj, Matrix.mulVec_add] at hconj
    change symplecticTransvection (matOf (handleQuarterTurn j)⁻¹ *ᵥ symplecticBasisA g ℤ i +
      matOf (handleQuarterTurn j)⁻¹ *ᵥ symplecticBasisA g ℤ j) ∈ H at hconj
    rw [handleQuarterTurn_inv_mulVec_basisA, handleQuarterTurn_inv_mulVec_basisA] at hconj
    simpa [hij] using hconj
  have hSwapAdj : ∀ k l : Fin g, k.val + 1 = l.val → handleSwap k l ∈ H := by
    intro k l hkl
    have hne : k ≠ l := fun h => by subst h; omega
    have hAA := hAdj k l hkl
    have hAA' : symplecticTransvection (symplecticBasisA g ℤ l + symplecticBasisA g ℤ k) ∈ H := by
      rw [add_comm (symplecticBasisA g ℤ l)]; exact hAA
    have hD1 : handleShear l k ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem (hAF_of_AA hne.symm hAA')) (hA l)) (hB k)
    have hD2 : handleShear k l ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem (hAF_of_AA hne hAA)) (hA k)) (hB l)
    exact H.mul_mem (H.mul_mem hD1 (H.inv_mem hD2)) hD1
  have hAllAA_lt : ∀ d : ℕ, ∀ i j : Fin g, i.val + d + 1 = j.val →
      symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j) ∈ H := by
    intro d
    induction d with
    | zero => intro i j hij; exact hAdj i j (by omega)
    | succ d ih =>
      intro i j hij
      let m : Fin g := ⟨i.val + d + 1, by omega⟩
      have hmj : m.val + 1 = j.val := by change i.val + d + 1 + 1 = j.val; omega
      have hne_mj : m ≠ j := fun h => by have := congrArg Fin.val h; omega
      have him : i ≠ m := fun h => by have := congrArg Fin.val h; omega
      have hij' : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      have hconj := H.mul_mem (H.mul_mem (hSwapAdj m j hmj) (ih i m rfl))
        (H.inv_mem (hSwapAdj m j hmj))
      rw [symplecticTransvection_conj, Matrix.mulVec_add] at hconj
      change symplecticTransvection (matOf (handleSwap m j) *ᵥ symplecticBasisA g ℤ i +
        matOf (handleSwap m j) *ᵥ symplecticBasisA g ℤ m) ∈ H at hconj
      rw [handleSwap_mulVec_basisA hne_mj, handleSwap_mulVec_basisA hne_mj] at hconj
      simpa [him, hij'] using hconj
  have hAllAA : ∀ i j : Fin g, i ≠ j →
      symplecticTransvection (symplecticBasisA g ℤ i + symplecticBasisA g ℤ j) ∈ H := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hAllAA_lt (j.val - i.val - 1) i j (by omega)
    · rw [add_comm (symplecticBasisA g ℤ i)]
      exact hAllAA_lt (i.val - j.val - 1) j i (by omega)
  have hElem : TauCeti.GLSymplecticFin.elementaryTransvectionSet g ⊆ (H : Set _) := by
    intro t ht; rw [TauCeti.GLSymplecticFin.mem_elementaryTransvectionSet_iff] at ht
    have hinv_eq : ∀ v : Fin (g + g) → ℤ,
        TauCeti.GLSymplecticFin.symplecticTransvection v (1 : ℤ) =
          (symplecticTransvection v)⁻¹ := fun v => by
      rw [symplecticTransvection, TauCeti.GLSymplecticFin.symplecticTransvection_inv, neg_neg]
    rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [hinv_eq]; exact H.inv_mem (hA i)
    · rw [hinv_eq]; exact H.inv_mem (hB i)
    · rw [hinv_eq]; exact H.inv_mem (hAF_of_AA hij (hAllAA i j hij))
  have hle : Subgroup.closure (TauCeti.GLSymplecticFin.elementaryTransvectionSet g) ≤ H :=
    (Subgroup.closure_le H).mpr hElem
  rw [TauCeti.GLSymplecticFin.closure_elementaryTransvectionSet_eq_top] at hle
  exact top_unique hle

/-- **Burkhardt–Lickorish transvection generation theorem**: $\mathrm{Sp}_{2g}(\mathbb{Z})$ is
generated by symplectic transvections along primitive lattice vectors. -/
theorem symplecticGroup_generated_by_transvections (g : ℕ) :
    Subgroup.closure
        {t : TauCeti.GLSymplecticFin g ℤ |
          ∃ v : Fin (g + g) → ℤ, IsPrimitiveLatticeVector v ∧ t = symplecticTransvection v} = ⊤ :=
  top_unique <| by
    rw [← lickorish_closure_eq_top g]
    exact Subgroup.closure_mono (lickorishGeneratorSet_subset_primitiveTransvections g)

/-- Generation of $\mathrm{Sp}_{2g}(\mathbb{Z})$ by all unit-parameter symplectic transvections. -/
theorem symplecticGroup_generated_by_all_transvections (g : ℕ) :
    Subgroup.closure (Set.range fun v : Fin (g + g) → ℤ => symplecticTransvection v) = ⊤ :=
  top_unique <| by
    rw [← symplecticGroup_generated_by_transvections g]
    refine Subgroup.closure_mono ?_
    rintro t ⟨v, _, rfl⟩; exact ⟨v, rfl⟩

end PrimitiveAndGeneration

/-! ### 6. Genus-1 isomorphism $\mathrm{SL}_2(R) \simeq^* \mathrm{Sp}_2(R)$ -/

section GenusOne

variable (R : Type u) [CommRing R]

private theorem JFin_one_eq : TauCeti.JFin 1 R = !![(0 : R), -1; 1, 0] := by
  have e0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; rfl
  have e1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by rw [Equiv.symm_apply_eq]; rfl
  rw [TauCeti.JFin_eq_submatrix]; ext i j
  fin_cases i <;> fin_cases j <;> simp [e0, e1, Matrix.J, Matrix.fromBlocks]

/-- For any $2 \times 2$ matrix $M$ over $R$, $M J_2 M^T = J_2 \iff \det(M) = 1$. -/
theorem slTwo_mul_JFin_mul_transpose_iff (M : Matrix (Fin 2) (Fin 2) R) :
    M * TauCeti.JFin 1 R * Mᵀ = TauCeti.JFin 1 R ↔ M.det = 1 := by
  rw [JFin_one_eq, Matrix.det_fin_two]
  constructor
  · intro h; have h10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10; linear_combination h10
  · intro hdet; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination -hdet
    · linear_combination hdet
    · ring

/-- Explicit group isomorphism $\mathrm{SL}_2(R) \simeq^* \mathrm{Sp}_2(R)$ over any commutative
ring $R$, preserving the underlying $2 \times 2$ matrix. -/
def slTwoEquivGLSymplecticOne :
    Matrix.SpecialLinearGroup (Fin 2) R ≃* TauCeti.GLSymplecticFin 1 R where
  toFun M := ⟨Matrix.SpecialLinearGroup.toGL M, by
    rw [TauCeti.GLSymplecticFin.mem_iff]; exact (slTwo_mul_JFin_mul_transpose_iff R M.1).mpr M.2⟩
  invFun φ := ⟨((φ : GL (Fin (1 + 1)) R) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R),
    TauCeti.GLSymplecticFin.det_eq_one φ⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- `slTwoEquivGLSymplecticOne` preserves the underlying $2 \times 2$ matrix. -/
@[simp] theorem slTwoEquivGLSymplecticOne_coe (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    (((slTwoEquivGLSymplecticOne R M : TauCeti.GLSymplecticFin 1 R) : GL (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = (M : Matrix (Fin 2) (Fin 2) R) := by rfl

/-- Inverse of `slTwoEquivGLSymplecticOne` preserves the underlying $2 \times 2$ matrix. -/
@[simp] theorem slTwoEquivGLSymplecticOne_symm_coe (φ : TauCeti.GLSymplecticFin 1 R) :
    ((slTwoEquivGLSymplecticOne R).symm φ : Matrix (Fin 2) (Fin 2) R) =
      ((φ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by rfl

/-- Matrix form of the genus-1 $A$-cycle transvection $T_{e_0}$. -/
theorem slTwo_transvection_basisA_matrix :
    (((symplecticTransvection (symplecticBasisA 1 R 0) : TauCeti.GLSymplecticFin 1 R) :
        GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(1 : R), 1; 0, 1] := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [symplecticTransvection_mulVec, symplecticForm_def, JFin_one_eq]
  have he : symplecticBasisA 1 R 0 = ![1, 0] := by ext i; fin_cases i <;> rfl
  rw [he]; fin_cases j <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Matrix form of the genus-1 $B$-cycle transvection $T_{f_0}$. -/
theorem slTwo_transvection_basisB_matrix :
    (((symplecticTransvection (symplecticBasisB 1 R 0) : TauCeti.GLSymplecticFin 1 R) :
        GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(1 : R), 0; -1, 1] := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [symplecticTransvection_mulVec, symplecticForm_def, JFin_one_eq]
  have hf : symplecticBasisB 1 R 0 = ![0, 1] := by ext i; fin_cases i <;> rfl
  rw [hf]; fin_cases j <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- $\mathrm{Sp}_2(\mathbb{Z})$ is generated by $T_{e_0}$ and $T_{f_0}$. -/
theorem slTwo_spTwoInt_generated_by_two_transvections :
    Subgroup.closure ({symplecticTransvection (symplecticBasisA 1 ℤ 0),
      symplecticTransvection (symplecticBasisB 1 ℤ 0)} : Set (TauCeti.GLSymplecticFin 1 ℤ)) =
        ⊤ := by
  have hset : lickorishGeneratorSet 1 = {symplecticTransvection (symplecticBasisA 1 ℤ 0),
      symplecticTransvection (symplecticBasisB 1 ℤ 0)} := by
    ext t; rw [mem_lickorishGeneratorSet_iff]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, _⟩)
      · left; rw [Fin.eq_zero i]
      · right; rw [Fin.eq_zero i]
      · omega
    · rintro (rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (Or.inl ⟨0, rfl⟩)
  rw [← hset]; exact lickorish_closure_eq_top 1

/-- $\mathrm{SL}_2(\mathbb{Z})$ is generated by the two elementary shears corresponding to
$T_{e_0}$ and $T_{f_0}$. -/
theorem slTwo_int_generated_by_two_shears :
    let e := (slTwoEquivGLSymplecticOne ℤ).symm
    Subgroup.closure ({e (symplecticTransvection (symplecticBasisA 1 ℤ 0)),
      e (symplecticTransvection (symplecticBasisB 1 ℤ 0))} :
      Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) = ⊤ := by
  dsimp only
  have hmap : Subgroup.map (slTwoEquivGLSymplecticOne ℤ).symm.toMonoidHom
      (Subgroup.closure ({symplecticTransvection (symplecticBasisA 1 ℤ 0),
        symplecticTransvection (symplecticBasisB 1 ℤ 0)} :
        Set (TauCeti.GLSymplecticFin 1 ℤ))) = ⊤ := by
    rw [slTwo_spTwoInt_generated_by_two_transvections, Subgroup.map_top_of_surjective]
    exact (slTwoEquivGLSymplecticOne ℤ).symm.surjective
  rw [MonoidHom.map_closure, Set.image_pair] at hmap; exact hmap

end GenusOne

/-! ### 7. Torelli short exact sequence -/

section Torelli

variable {G : Type*} [Group G] {g : ℕ}

/-- Surjectivity criterion for $\rho : G \to \mathrm{Sp}_{2g}(\mathbb{Z})$ via Lickorish
generators. -/
theorem torelliSurjective_of_lickorish_subset_range (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hS : lickorishGeneratorSet g ⊆ Set.range ρ) : Function.Surjective ρ := by
  have hle : Subgroup.closure (lickorishGeneratorSet g) ≤ ρ.range :=
    (Subgroup.closure_le ρ.range).mpr fun x hx => by rcases hS hx with ⟨a, rfl⟩; exact ⟨a, rfl⟩
  rw [lickorish_closure_eq_top] at hle
  have htop : ρ.range = ⊤ := top_unique hle
  intro y; have hy : y ∈ ρ.range := by rw [htop]; trivial
  exact hy

/-- Surjectivity criterion when all primitive transvections lie in the image of $\rho$. -/
theorem torelliSurjective_of_primitiveTransvections_subset_range
    (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hP : {t : TauCeti.GLSymplecticFin g ℤ |
        ∃ v : Fin (g + g) → ℤ, IsPrimitiveLatticeVector v ∧ t = symplecticTransvection v} ⊆
      Set.range ρ) : Function.Surjective ρ :=
  torelliSurjective_of_lickorish_subset_range ρ
    ((lickorishGeneratorSet_subset_primitiveTransvections g).trans hP)

/-- Explicit first-isomorphism-theorem equivalence
$G / \ker(\rho) \simeq^* \mathrm{Sp}_{2g}(\mathbb{Z})$. -/
noncomputable def torelliQuotientEquiv (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hS : lickorishGeneratorSet g ⊆ Set.range ρ) : G ⧸ ρ.ker ≃* TauCeti.GLSymplecticFin g ℤ :=
  QuotientGroup.quotientKerEquivOfSurjective ρ (torelliSurjective_of_lickorish_subset_range ρ hS)

/-- Evaluation of `torelliQuotientEquiv` on a coset `QuotientGroup.mk x`. -/
@[simp] theorem torelliQuotientEquiv_mk (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hS : lickorishGeneratorSet g ⊆ Set.range ρ) (x : G) :
    torelliQuotientEquiv ρ hS (QuotientGroup.mk x) = ρ x := by rfl

/-- **Genus-$g$ Torelli short exact sequence**: if $\rho : G \to \mathrm{Sp}_{2g}(\mathbb{Z})$
realizes the Lickorish generators in its image, then
$1 \to \ker(\rho) \hookrightarrow G \xrightarrow{\rho} \mathrm{Sp}_{2g}(\mathbb{Z}) \to 1$
is a short exact sequence with $G / \ker(\rho) \simeq^* \mathrm{Sp}_{2g}(\mathbb{Z})$. -/
theorem torelliKernel_exactSequence_genusG (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hS : lickorishGeneratorSet g ⊆ Set.range ρ) :
    Function.Injective ρ.ker.subtype ∧ ρ.ker.Normal ∧
      MonoidHom.range ρ.ker.subtype = ρ.ker ∧ Function.Surjective ρ ∧
      Nonempty (G ⧸ ρ.ker ≃* TauCeti.GLSymplecticFin g ℤ) :=
  ⟨Subtype.val_injective, ρ.normal_ker, Subgroup.range_subtype ρ.ker,
    torelliSurjective_of_lickorish_subset_range ρ hS, ⟨torelliQuotientEquiv ρ hS⟩⟩

/-- Variant of `torelliKernel_exactSequence_genusG` assuming all primitive symplectic
transvections lie in the image of $\rho$. -/
theorem torelliKernel_exactSequence_of_primitiveTransvections
    (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hP : {t : TauCeti.GLSymplecticFin g ℤ |
        ∃ v : Fin (g + g) → ℤ, IsPrimitiveLatticeVector v ∧ t = symplecticTransvection v} ⊆
      Set.range ρ) :
    Function.Injective ρ.ker.subtype ∧ ρ.ker.Normal ∧
      MonoidHom.range ρ.ker.subtype = ρ.ker ∧ Function.Surjective ρ ∧
      Nonempty (G ⧸ ρ.ker ≃* TauCeti.GLSymplecticFin g ℤ) :=
  torelliKernel_exactSequence_genusG ρ
    ((lickorishGeneratorSet_subset_primitiveTransvections g).trans hP)

end Torelli

/-! ### 8. Non-vacuity witnesses in genera 1 and 2 -/

section Witnesses

private theorem transvection_ne_one_of_prim {g : ℕ} {v : Fin (g + g) → ℤ}
    (hv : IsPrimitiveLatticeVector v) : symplecticTransvection v ≠ 1 := fun h1 => by
  rw [← symplecticTransvection_zero, symplecticTransvection_eq_iff] at h1
  rcases h1 with rfl | hneg
  · exact not_isPrimitiveLatticeVector_zero (g + g) hv
  · rw [neg_zero] at hneg; exact not_isPrimitiveLatticeVector_zero (g + g) (hneg ▸ hv)

/-- Genus-1 witness: $(e_0, f_0)$ in $\mathrm{Sp}_2(\mathbb{Z})$ gives distinct, non-commuting
transvections satisfying the Artin braid relation and exact order-$6$ two-chain relation. -/
theorem symplecticTransvection_witness_genusOne_braid :
    let a := symplecticBasisA 1 ℤ 0; let b := symplecticBasisB 1 ℤ 0
    symplecticTransvection a ≠ symplecticTransvection b ∧
      symplecticTransvection a * symplecticTransvection b ≠
        symplecticTransvection b * symplecticTransvection a ∧
      symplecticTransvection a * symplecticTransvection b * symplecticTransvection a =
        symplecticTransvection b * symplecticTransvection a * symplecticTransvection b ∧
      (symplecticTransvection a * symplecticTransvection b * symplecticTransvection a) ^ 4 = 1 ∧
      (symplecticTransvection a * symplecticTransvection b) ^ 6 = 1 ∧
      (symplecticTransvection a * symplecticTransvection b) ^ 3 ≠ 1 := by
  dsimp only
  have hab : symplecticForm 1 ℤ (symplecticBasisA 1 ℤ 0) (symplecticBasisB 1 ℤ 0) = -1 := by simp
  have hne : symplecticTransvection (symplecticBasisA 1 ℤ 0) ≠
      symplecticTransvection (symplecticBasisB 1 ℤ 0) := by
    rw [ne_eq, symplecticTransvection_eq_iff]
    rintro (h | h)
    · exact (basisA_ne_basisB_sign 0 0).1 h
    · exact (basisA_ne_basisB_sign 0 0).2 h
  have hnoncomm : symplecticTransvection (symplecticBasisA 1 ℤ 0) *
      symplecticTransvection (symplecticBasisB 1 ℤ 0) ≠
      symplecticTransvection (symplecticBasisB 1 ℤ 0) *
      symplecticTransvection (symplecticBasisA 1 ℤ 0) := by
    rw [ne_eq, symplecticTransvection_comm_iff, hab]; norm_num
  have hcube_ne : (symplecticTransvection (symplecticBasisA 1 ℤ 0) *
      symplecticTransvection (symplecticBasisB 1 ℤ 0)) ^ 3 ≠ 1 := fun h1 => by
    rw [twoChain_relation_cube (Or.inr hab)] at h1
    have hact := congrArg (fun φ : TauCeti.GLSymplecticFin 1 ℤ =>
      (matOf φ *ᵥ symplecticBasisA 1 ℤ 0) (0 : Fin 2)) h1
    rw [twoChain_aba_sq_mulVec (Or.inr hab)] at hact
    simp only [symplecticForm_basisA_basisA, symplecticForm_basisA_basisB, ite_true,
      matOf, Subgroup.coe_one, Units.val_one, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero] at hact
    rw [symplecticBasisA_def] at hact
    exact absurd hact (by decide)
  exact ⟨hne, hnoncomm, symplecticTransvection_braidRelation_of_pairOne (Or.inr hab),
    twoChain_relation_fourth (Or.inr hab), twoChain_relation_sixth (Or.inr hab), hcube_ne⟩

/-- Genus-2 commuting witness: $T_{e_0}$ and $T_{e_1}$ in $\mathrm{Sp}_4(\mathbb{Z})$ are
distinct, nontrivial, and commuting. -/
theorem symplecticTransvection_witness_genusTwo_comm :
    let a := symplecticBasisA 2 ℤ 0; let b := symplecticBasisA 2 ℤ 1
    symplecticTransvection a ≠ 1 ∧ symplecticTransvection b ≠ 1 ∧
      symplecticTransvection a ≠ symplecticTransvection b ∧
      symplecticTransvection a * symplecticTransvection b =
        symplecticTransvection b * symplecticTransvection a := by
  dsimp only
  have hne12 : symplecticTransvection (symplecticBasisA 2 ℤ 0) ≠
      symplecticTransvection (symplecticBasisA 2 ℤ 1) := by
    rw [ne_eq, symplecticTransvection_eq_iff]
    rintro (h | h) <;>
    · have := congrFun h (0 : Fin 4); simp only [symplecticBasisA_def, Pi.neg_apply] at this
      exact absurd this (by decide)
  exact ⟨transvection_ne_one_of_prim (isPrimitiveLatticeVector_basisA 0),
    transvection_ne_one_of_prim (isPrimitiveLatticeVector_basisA 1), hne12,
    symplecticTransvection_comm_of_pairZero (symplecticForm_basisA_basisA 0 1)⟩

/-- Genus-2 nontrivial lantern witness: four primitive, pairwise $\omega$-orthogonal vectors in
$\mathbb{Z}^4$ summing to $0$ whose transvections are nontrivial and satisfy the lantern
relation. -/
theorem lantern_witness_genusTwo :
    let e0 := symplecticBasisA 2 ℤ 0; let e1 := symplecticBasisA 2 ℤ 1
    let b₁ := e0; let b₂ := e1; let b₃ := e0 - (2 : ℤ) • e1; let b₄ := -(2 : ℤ) • e0 + e1
    IsPrimitiveLatticeVector b₁ ∧ IsPrimitiveLatticeVector b₂ ∧
      IsPrimitiveLatticeVector b₃ ∧ IsPrimitiveLatticeVector b₄ ∧ b₁ + b₂ + b₃ + b₄ = 0 ∧
      symplecticTransvection b₁ ≠ 1 ∧ symplecticTransvection b₂ ≠ 1 ∧
      symplecticTransvection b₃ ≠ 1 ∧ symplecticTransvection b₄ ≠ 1 ∧
      symplecticTransvection b₁ * symplecticTransvection b₂ *
          symplecticTransvection b₃ * symplecticTransvection b₄ =
        symplecticTransvection (b₁ + b₂) * symplecticTransvection (b₂ + b₃) *
          symplecticTransvection (b₁ + b₃) := by
  dsimp only
  have hp1 : IsPrimitiveLatticeVector (symplecticBasisA 2 ℤ 0) := isPrimitiveLatticeVector_basisA 0
  have hp2 : IsPrimitiveLatticeVector (symplecticBasisA 2 ℤ 1) := isPrimitiveLatticeVector_basisA 1
  have hp3 : IsPrimitiveLatticeVector
      (symplecticBasisA 2 ℤ 0 - (2 : ℤ) • symplecticBasisA 2 ℤ 1) :=
    isPrimitiveLatticeVector_of_apply_eq_one (0 : Fin 4) (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, symplecticBasisA_def]; decide)
  have hp4 : IsPrimitiveLatticeVector
      (-(2 : ℤ) • symplecticBasisA 2 ℤ 0 + symplecticBasisA 2 ℤ 1) :=
    isPrimitiveLatticeVector_of_apply_eq_one (1 : Fin 4) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, symplecticBasisA_def]; decide)
  have hsum : symplecticBasisA 2 ℤ 0 + symplecticBasisA 2 ℤ 1 +
      (symplecticBasisA 2 ℤ 0 - (2 : ℤ) • symplecticBasisA 2 ℤ 1) +
      (-(2 : ℤ) • symplecticBasisA 2 ℤ 0 + symplecticBasisA 2 ℤ 1) = 0 := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  have h12 : symplecticForm 2 ℤ (symplecticBasisA 2 ℤ 0) (symplecticBasisA 2 ℤ 1) = 0 :=
    symplecticForm_basisA_basisA 0 1
  have h13 : symplecticForm 2 ℤ (symplecticBasisA 2 ℤ 0)
      (symplecticBasisA 2 ℤ 0 - (2 : ℤ) • symplecticBasisA 2 ℤ 1) = 0 := by
    rw [symplecticForm_sub_right, symplecticForm_smul_right]; simp
  have h23 : symplecticForm 2 ℤ (symplecticBasisA 2 ℤ 1)
      (symplecticBasisA 2 ℤ 0 - (2 : ℤ) • symplecticBasisA 2 ℤ 1) = 0 := by
    rw [symplecticForm_sub_right, symplecticForm_smul_right]; simp
  exact ⟨hp1, hp2, hp3, hp4, hsum, transvection_ne_one_of_prim hp1,
    transvection_ne_one_of_prim hp2, transvection_ne_one_of_prim hp3,
    transvection_ne_one_of_prim hp4, lantern_relation hsum h12 h13 h23⟩

/-- Genus-2 Torelli exact sequence witness: both the identity representation (trivial kernel) and
the projection $\mathbb{Z} \times \mathrm{Sp}_4(\mathbb{Z}) \to \mathrm{Sp}_4(\mathbb{Z})$
(nontrivial Torelli kernel) satisfy `torelliKernel_exactSequence_genusG`. -/
theorem torelliKernel_witness_genusTwo :
    let ρId : TauCeti.GLSymplecticFin 2 ℤ →* TauCeti.GLSymplecticFin 2 ℤ :=
      MonoidHom.id (TauCeti.GLSymplecticFin 2 ℤ)
    let ρProd : Multiplicative ℤ × TauCeti.GLSymplecticFin 2 ℤ →* TauCeti.GLSymplecticFin 2 ℤ :=
      MonoidHom.snd (Multiplicative ℤ) (TauCeti.GLSymplecticFin 2 ℤ)
    (Function.Surjective ρId ∧ ρId.ker = ⊥) ∧
      (Function.Injective ρProd.ker.subtype ∧ ρProd.ker.Normal ∧
        MonoidHom.range ρProd.ker.subtype = ρProd.ker ∧ Function.Surjective ρProd ∧
        Nonempty ((Multiplicative ℤ × TauCeti.GLSymplecticFin 2 ℤ) ⧸ ρProd.ker ≃*
          TauCeti.GLSymplecticFin 2 ℤ) ∧ ρProd.ker ≠ ⊥) := by
  dsimp only
  have hId := torelliKernel_exactSequence_genusG (MonoidHom.id (TauCeti.GLSymplecticFin 2 ℤ))
    fun x _ => ⟨x, rfl⟩
  have hProd := torelliKernel_exactSequence_genusG
    (MonoidHom.snd (Multiplicative ℤ) (TauCeti.GLSymplecticFin 2 ℤ)) fun x _ => ⟨(1, x), rfl⟩
  have hIdKer : (MonoidHom.id (TauCeti.GLSymplecticFin 2 ℤ)).ker = ⊥ := by ext x; simp
  have hProdKerNe :
      (MonoidHom.snd (Multiplicative ℤ) (TauCeti.GLSymplecticFin 2 ℤ)).ker ≠ ⊥ := fun hbot => by
    have hmem : (Multiplicative.ofAdd (1 : ℤ), (1 : TauCeti.GLSymplecticFin 2 ℤ)) ∈
        (MonoidHom.snd (Multiplicative ℤ) (TauCeti.GLSymplecticFin 2 ℤ)).ker := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : Multiplicative.ofAdd (1 : ℤ) = Multiplicative.ofAdd (0 : ℤ) := congrArg Prod.fst hmem
    exact one_ne_zero (Multiplicative.ofAdd.injective h1)
  exact ⟨⟨hId.2.2.2.1, hIdKer⟩,
    ⟨hProd.1, hProd.2.1, hProd.2.2.1, hProd.2.2.2.1, hProd.2.2.2.2, hProdKerNe⟩⟩

end Witnesses

end LowDimTopology.DehnWuHandle
