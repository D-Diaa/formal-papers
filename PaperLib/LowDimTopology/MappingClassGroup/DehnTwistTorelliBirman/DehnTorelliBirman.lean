module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

import PaperLib.LowDimTopology.MappingClassGroup.DehnTwistSymplecticRep.SymplecticTransvectionLantern
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Transvection
import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
import PaperLib.GroupTheory.ArithmeticLattice.Congruence
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Module
import Mathlib.Tactic.IntervalCases

/-!
# Dehn Twists, Symplectic Generation, Torelli Congruence, and the Birman Exact Sequence

This module develops four interconnected algebraic foundations of surface mapping class groups
under standard Lean axioms:

1. **Picard--Lefschetz symplectic transvections and mapping class relations**:
   disjoint commutativity, braid relations, 2-chain and 3-chain relations, and Johnson's lantern
   relation in $\mathrm{Sp}(2g, \mathbb{Z})$.
2. **Constructive Humphries--Lickorish generation**:
   generation of $\mathrm{Sp}(2g, \mathbb{Z})$ ($g \ge 2$) by $2g + 1$ Dehn transvections via the
   lantern relation and transvection conjugation shears.
3. **Minkowski congruence torsion-freeness, Serre rigidity, and Johnson's target**:
   torsion-freeness of $\Gamma_{2g}(m)$ for $m \ge 3$ (with sharpness at $m = 2$) and the
   $\mathrm{Sp}(2g, \mathbb{Z})$-equivariant embedding $H \hookrightarrow \bigwedge^3 H$ into
   Johnson's abelian quotient target $\bigwedge^3 H / H$.
4. **Algebraic Birman point-pushing exact sequence**:
   the short exact sequence $1 \to \Pi \to \mathrm{Aut}(\Pi) \to \mathrm{Out}(\Pi) \to 1$ for
   centerless groups, triviality on abelianization $H_1(\Pi; \mathbb{Z})$, and instantiation on
   $\pi_1(\Sigma_{g,1}) \cong F_{2g}$ for $g \ge 1$.
-/

public section

namespace LowDimTopology.MazurTorelliCollar

open Matrix Finset

/-! ### Section 1: Picard--Lefschetz Symplectic Transvections and Relations -/

/-- The canonical integral symplectic pairing $\omega(x, y) = x^T J y$ on
$H_g = \mathrm{Fin}(g + g) \to \mathbb{Z}$. -/
def sympPairing (g : ℕ) (x y : Fin (g + g) → ℤ) : ℤ :=
  LowDimTopology.DehnWuHandle.symplecticForm g ℤ x y

/-- Definitional unfolding of `sympPairing`. -/
theorem sympPairing_def (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympPairing g x y = x ⬝ᵥ (TauCeti.JFin g ℤ *ᵥ y) :=
  LowDimTopology.DehnWuHandle.symplecticForm_def g ℤ x y

/-- Every vector pairs trivially with itself under `sympPairing`. -/
@[simp]
theorem sympPairing_self (g : ℕ) (x : Fin (g + g) → ℤ) : sympPairing g x x = 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_self x

/-- Skew-symmetry of `sympPairing`. -/
theorem sympPairing_skew (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympPairing g y x = -sympPairing g x y :=
  LowDimTopology.DehnWuHandle.symplecticForm_skew x y

@[simp]
theorem sympPairing_zero_left (g : ℕ) (y : Fin (g + g) → ℤ) : sympPairing g 0 y = 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_zero_left y

@[simp]
theorem sympPairing_zero_right (g : ℕ) (x : Fin (g + g) → ℤ) : sympPairing g x 0 = 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_zero_right x

theorem sympPairing_add_left (g : ℕ) (x₁ x₂ y : Fin (g + g) → ℤ) :
    sympPairing g (x₁ + x₂) y = sympPairing g x₁ y + sympPairing g x₂ y :=
  LowDimTopology.DehnWuHandle.symplecticForm_add_left x₁ x₂ y

theorem sympPairing_add_right (g : ℕ) (x y₁ y₂ : Fin (g + g) → ℤ) :
    sympPairing g x (y₁ + y₂) = sympPairing g x y₁ + sympPairing g x y₂ :=
  LowDimTopology.DehnWuHandle.symplecticForm_add_right x y₁ y₂

@[simp]
theorem sympPairing_neg_left (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympPairing g (-x) y = -sympPairing g x y :=
  LowDimTopology.DehnWuHandle.symplecticForm_neg_left x y

@[simp]
theorem sympPairing_neg_right (g : ℕ) (x y : Fin (g + g) → ℤ) :
    sympPairing g x (-y) = -sympPairing g x y :=
  LowDimTopology.DehnWuHandle.symplecticForm_neg_right x y

theorem sympPairing_sub_left (g : ℕ) (x₁ x₂ y : Fin (g + g) → ℤ) :
    sympPairing g (x₁ - x₂) y = sympPairing g x₁ y - sympPairing g x₂ y :=
  LowDimTopology.DehnWuHandle.symplecticForm_sub_left x₁ x₂ y

theorem sympPairing_sub_right (g : ℕ) (x y₁ y₂ : Fin (g + g) → ℤ) :
    sympPairing g x (y₁ - y₂) = sympPairing g x y₁ - sympPairing g x y₂ :=
  LowDimTopology.DehnWuHandle.symplecticForm_sub_right x y₁ y₂

theorem sympPairing_smul_left (g : ℕ) (c : ℤ) (x y : Fin (g + g) → ℤ) :
    sympPairing g (c • x) y = c * sympPairing g x y :=
  LowDimTopology.DehnWuHandle.symplecticForm_smul_left c x y

theorem sympPairing_smul_right (g : ℕ) (c : ℤ) (x y : Fin (g + g) → ℤ) :
    sympPairing g x (c • y) = c * sympPairing g x y :=
  LowDimTopology.DehnWuHandle.symplecticForm_smul_right c x y

private abbrev spMat {g : ℕ} (M : TauCeti.GLSymplecticFin g ℤ) :
    Matrix (Fin (g + g)) (Fin (g + g)) ℤ :=
  ((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ)

/-- Symplectic invariance of `sympPairing` under $\mathrm{Sp}(2g, \mathbb{Z})$. -/
theorem sympPairing_mulVec (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ)
    (x y : Fin (g + g) → ℤ) :
    sympPairing g
        (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x)
        (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y) =
      sympPairing g x y :=
  LowDimTopology.DehnWuHandle.symplecticForm_mulVec_of_mem M x y

/-- Adjointness of `M` and `M⁻¹` with respect to `sympPairing`. -/
theorem sympPairing_mulVec_inv_right (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ)
    (x y : Fin (g + g) → ℤ) :
    sympPairing g x
        ((((M⁻¹ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
          Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ y) =
      sympPairing g
        (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x) y := by
  have hy : spMat M *ᵥ (spMat M⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, spMat, spMat, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one, Units.val_one, one_mulVec]
  calc
    sympPairing g x (spMat M⁻¹ *ᵥ y)
        = sympPairing g (spMat M *ᵥ x) (spMat M *ᵥ (spMat M⁻¹ *ᵥ y)) :=
          (sympPairing_mulVec g M _ _).symm
    _ = sympPairing g (spMat M *ᵥ x) y := by rw [hy]

/-- The $i$-th standard symplectic $a$-basis vector $a_i \in H_g$. -/
def sympBasisA (g : ℕ) (i : Fin g) : Fin (g + g) → ℤ :=
  LowDimTopology.DehnWuHandle.symplecticBasisA g ℤ i

/-- The $i$-th standard symplectic $b$-basis vector $b_i \in H_g$. -/
def sympBasisB (g : ℕ) (i : Fin g) : Fin (g + g) → ℤ :=
  LowDimTopology.DehnWuHandle.symplecticBasisB g ℤ i

theorem sympBasisA_def (g : ℕ) (i : Fin g) :
    sympBasisA g i = Pi.single (finSumFinEquiv (Sum.inl i)) 1 :=
  LowDimTopology.DehnWuHandle.symplecticBasisA_def g ℤ i

theorem sympBasisB_def (g : ℕ) (i : Fin g) :
    sympBasisB g i = Pi.single (finSumFinEquiv (Sum.inr i)) 1 :=
  LowDimTopology.DehnWuHandle.symplecticBasisB_def g ℤ i

@[simp]
theorem sympPairing_sympBasisA_sympBasisA (g : ℕ) (i j : Fin g) :
    sympPairing g (sympBasisA g i) (sympBasisA g j) = 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_basisA_basisA i j

@[simp]
theorem sympPairing_sympBasisB_sympBasisB (g : ℕ) (i j : Fin g) :
    sympPairing g (sympBasisB g i) (sympBasisB g j) = 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_basisB_basisB i j

@[simp]
theorem sympPairing_sympBasisA_sympBasisB (g : ℕ) (i j : Fin g) :
    sympPairing g (sympBasisA g i) (sympBasisB g j) = if i = j then -1 else 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_basisA_basisB i j

@[simp]
theorem sympPairing_sympBasisB_sympBasisA (g : ℕ) (i j : Fin g) :
    sympPairing g (sympBasisB g i) (sympBasisA g j) = if i = j then 1 else 0 :=
  LowDimTopology.DehnWuHandle.symplecticForm_basisB_basisA i j

private lemma sympPairing_left_sympBasisA (g : ℕ) (x : Fin (g + g) → ℤ) (i : Fin g) :
    sympPairing g x (sympBasisA g i) = x (finSumFinEquiv (Sum.inr i)) := by
  rw [sympPairing_def, sympBasisA_def]
  have hJ : ∀ a b : Fin g ⊕ Fin g,
      TauCeti.JFin g ℤ (finSumFinEquiv a) (finSumFinEquiv b) = Matrix.J (Fin g) ℤ a b :=
    fun a b ↦ by
      simpa only [Matrix.submatrix_apply] using
        congrFun (congrFun (TauCeti.JFin_submatrix g ℤ) a) b
  rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, hJ, Fintype.sum_sum_type, Matrix.J,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.one_apply,
    mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma sympPairing_left_sympBasisB (g : ℕ) (x : Fin (g + g) → ℤ) (i : Fin g) :
    sympPairing g x (sympBasisB g i) = -x (finSumFinEquiv (Sum.inl i)) := by
  rw [sympPairing_def, sympBasisB_def]
  have hJ : ∀ a b : Fin g ⊕ Fin g,
      TauCeti.JFin g ℤ (finSumFinEquiv a) (finSumFinEquiv b) = Matrix.J (Fin g) ℤ a b :=
    fun a b ↦ by
      simpa only [Matrix.submatrix_apply] using
        congrFun (congrFun (TauCeti.JFin_submatrix g ℤ) a) b
  rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, hJ, Fintype.sum_sum_type, Matrix.J,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.one_apply, mul_neg, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
    Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Nondegeneracy of `sympPairing` on the standard symplectic basis. -/
theorem eq_zero_of_sympPairing_sympBasis_eq_zero (g : ℕ) {x : Fin (g + g) → ℤ}
    (ha : ∀ i : Fin g, sympPairing g x (sympBasisA g i) = 0)
    (hb : ∀ i : Fin g, sympPairing g x (sympBasisB g i) = 0) :
    x = 0 := by
  ext idx; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  cases s with
  | inl i => simpa [sympPairing_left_sympBasisB] using hb i
  | inr i => simpa [sympPairing_left_sympBasisA] using ha i

/-- The Picard--Lefschetz Dehn transvection $T_a(x) = x + \omega(x, a) a$ in
$\mathrm{Sp}(2g, \mathbb{Z})$. -/
noncomputable def dehnTransvection (g : ℕ) (a : Fin (g + g) → ℤ) :
    TauCeti.GLSymplecticFin g ℤ :=
  LowDimTopology.DehnWuHandle.symplecticTransvection a

@[simp]
theorem dehnTransvection_mulVec (g : ℕ) (a x : Fin (g + g) → ℤ) :
    (((dehnTransvection g a : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x) =
      x + sympPairing g x a • a :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_mulVec a x

theorem dehnTransvection_inv_mulVec (g : ℕ) (a x : Fin (g + g) → ℤ) :
    ((((dehnTransvection g a)⁻¹ : TauCeti.GLSymplecticFin g ℤ) : GL (Fin (g + g)) ℤ) :
        Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x =
      x - sympPairing g x a • a :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_inv_mulVec a x

/-- Extensionality for $\mathrm{Sp}(2g, \mathbb{Z})$ via the vector action. -/
theorem dehnTransvection_ext_mulVec {g : ℕ} {M N : TauCeti.GLSymplecticFin g ℤ}
    (h : ∀ x : Fin (g + g) → ℤ,
      (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x) =
        (((N : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x)) :
    M = N := by
  apply Subtype.ext; apply Units.ext; ext i j
  have hij := congrFun (h (Pi.single j 1)) i
  change (spMat M i) ⬝ᵥ Pi.single j 1 = (spMat N i) ⬝ᵥ Pi.single j 1 at hij
  simpa [dotProduct_single] using hij

private lemma glSymp_mul_mulVec {g : ℕ} (M N : TauCeti.GLSymplecticFin g ℤ)
    (x : Fin (g + g) → ℤ) :
    spMat (M * N) *ᵥ x = spMat M *ᵥ (spMat N *ᵥ x) := by
  rw [spMat, spMat, spMat, Subgroup.coe_mul, Units.val_mul, mulVec_mulVec]

private lemma glSymp_one_mulVec {g : ℕ} (x : Fin (g + g) → ℤ) :
    spMat (1 : TauCeti.GLSymplecticFin g ℤ) *ᵥ x = x := by
  rw [spMat, OneMemClass.coe_one, Units.val_one, one_mulVec]

@[simp]
theorem dehnTransvection_zero (g : ℕ) : dehnTransvection g 0 = 1 :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_zero

@[simp]
theorem dehnTransvection_neg (g : ℕ) (a : Fin (g + g) → ℤ) :
    dehnTransvection g (-a) = dehnTransvection g a :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_neg a

/-- Conjugation law $M T_a M^{-1} = T_{M a}$ for Dehn transvections. -/
theorem dehnTransvection_conj (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ)
    (a : Fin (g + g) → ℤ) :
    M * dehnTransvection g a * M⁻¹ =
      dehnTransvection g
        (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ a) :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_conj M a

/-- **Disjoint commutativity**: if $\omega(a, b) = 0$, then $T_a T_b = T_b T_a$. -/
theorem dehnTransvection_comm_of_sympPairing_eq_zero {g : ℕ} {a b : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 0) :
    dehnTransvection g a * dehnTransvection g b =
      dehnTransvection g b * dehnTransvection g a :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_comm_of_pairZero hab

/-- **Braid relation**: if $\omega(a, b) = \pm 1$, then $T_a T_b T_a = T_b T_a T_b$. -/
theorem dehnTransvection_braid {g : ℕ} {a b : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 1 ∨ sympPairing g a b = -1) :
    dehnTransvection g a * dehnTransvection g b * dehnTransvection g a =
      dehnTransvection g b * dehnTransvection g a * dehnTransvection g b :=
  LowDimTopology.DehnWuHandle.symplecticTransvection_braidRelation_of_pairOne hab

/-- **2-Chain relation**: if $\omega(a, b) = \pm 1$, then $(T_a T_b)^3 = (T_a T_b T_a)^2$ and
$(T_a T_b)^6 = 1$ in $\mathrm{Sp}(2g, \mathbb{Z})$. -/
theorem dehnTransvection_twoChain {g : ℕ} {a b : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 1 ∨ sympPairing g a b = -1) :
    (dehnTransvection g a * dehnTransvection g b) ^ 3 =
        (dehnTransvection g a * dehnTransvection g b * dehnTransvection g a) ^ 2 ∧
      (dehnTransvection g a * dehnTransvection g b) ^ 6 = 1 :=
  ⟨LowDimTopology.DehnWuHandle.twoChain_relation_cube hab,
   LowDimTopology.DehnWuHandle.twoChain_relation_sixth hab⟩

private lemma threeChain_step_mulVec {g : ℕ} {a b c : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 1) (hbc : sympPairing g b c = 1)
    (hac : sympPairing g a c = 0) (x : Fin (g + g) → ℤ) :
    spMat (dehnTransvection g a * dehnTransvection g b * dehnTransvection g c) *ᵥ x =
      x + (sympPairing g x a - sympPairing g x b + sympPairing g x c) • a +
        (sympPairing g x b - sympPairing g x c) • b + sympPairing g x c • c := by
  have hba : sympPairing g b a = -1 := by rw [sympPairing_skew, hab]
  have hcb : sympPairing g c b = -1 := by rw [sympPairing_skew, hbc]
  have hca : sympPairing g c a = 0 := by rw [sympPairing_skew, hac, neg_zero]
  rw [glSymp_mul_mulVec, glSymp_mul_mulVec]
  simp only [dehnTransvection_mulVec, sympPairing_add_left, sympPairing_smul_left,
    hba, hcb, hca, mul_zero, mul_one, mul_neg, add_zero]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma threeChain_sq_mulVec {g : ℕ} {a b c : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 1) (hbc : sympPairing g b c = 1)
    (hac : sympPairing g a c = 0) (x : Fin (g + g) → ℤ) :
    spMat ((dehnTransvection g a * dehnTransvection g b * dehnTransvection g c) ^ 2) *ᵥ x =
      x + (sympPairing g x a - sympPairing g x b + 2 * sympPairing g x c) • a +
        (sympPairing g x a - sympPairing g x c) • b +
        (sympPairing g x b + sympPairing g x c) • c := by
  have hba : sympPairing g b a = -1 := by rw [sympPairing_skew, hab]
  have hcb : sympPairing g c b = -1 := by rw [sympPairing_skew, hbc]
  have hca : sympPairing g c a = 0 := by rw [sympPairing_skew, hac, neg_zero]
  rw [sq, glSymp_mul_mulVec, threeChain_step_mulVec hab hbc hac,
    threeChain_step_mulVec hab hbc hac]
  simp only [sympPairing_add_left, sympPairing_smul_left, sympPairing_self,
    hab, hbc, hac, hba, hcb, hca, mul_zero, mul_one, mul_neg, add_zero]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **3-Chain relation**: if $\omega(a, b) = 1$, $\omega(b, c) = 1$, and $\omega(a, c) = 0$, then
$(T_a T_b T_c)^4 = T_{a + c}^2$ in $\mathrm{Sp}(2g, \mathbb{Z})$. -/
theorem dehnTransvection_threeChain {g : ℕ} {a b c : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 1) (hbc : sympPairing g b c = 1)
    (hac : sympPairing g a c = 0) :
    (dehnTransvection g a * dehnTransvection g b * dehnTransvection g c) ^ 4 =
      dehnTransvection g (a + c) ^ 2 := by
  have hba : sympPairing g b a = -1 := by rw [sympPairing_skew, hab]
  have hcb : sympPairing g c b = -1 := by rw [sympPairing_skew, hbc]
  have hca : sympPairing g c a = 0 := by rw [sympPairing_skew, hac, neg_zero]
  apply dehnTransvection_ext_mulVec; intro x
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, glSymp_mul_mulVec,
    threeChain_sq_mulVec hab hbc hac, threeChain_sq_mulVec hab hbc hac,
    sq, glSymp_mul_mulVec, dehnTransvection_mulVec, dehnTransvection_mulVec]
  simp only [sympPairing_add_left, sympPairing_add_right, sympPairing_smul_left,
    sympPairing_self, hab, hbc, hac, hba, hcb, hca, mul_zero, mul_one, mul_neg, add_zero]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Johnson lantern relation**: for any pairwise $\omega$-orthogonal vectors $a, b, c \in H_g$,
$T_a T_b T_c T_{a + b + c} = T_{a + b} T_{b + c} T_{a + c}$ in $\mathrm{Sp}(2g, \mathbb{Z})$. -/
theorem dehnTransvection_lantern {g : ℕ} {a b c : Fin (g + g) → ℤ}
    (hab : sympPairing g a b = 0) (hbc : sympPairing g b c = 0)
    (hac : sympPairing g a c = 0) :
    dehnTransvection g a * dehnTransvection g b * dehnTransvection g c *
        dehnTransvection g (a + b + c) =
      dehnTransvection g (a + b) * dehnTransvection g (b + c) *
        dehnTransvection g (a + c) := by
  have h := LowDimTopology.DehnWuHandle.lantern_relation
    (b₁ := a) (b₂ := b) (b₃ := c) (b₄ := -(a + b + c)) (add_neg_cancel _) hab hac hbc
  simpa only [dehnTransvection, LowDimTopology.DehnWuHandle.symplecticTransvection_neg] using h

/-- **Unified Picard--Lefschetz relations** in $\mathrm{Sp}(2g, \mathbb{Z})$: disjoint
commutativity, braid relation, 2-chain and 3-chain relations, and Johnson's lantern relation. -/
theorem dehnTwist_braidChainLantern_relations (g : ℕ) :
    (∀ a b : Fin (g + g) → ℤ, sympPairing g a b = 0 →
      dehnTransvection g a * dehnTransvection g b =
        dehnTransvection g b * dehnTransvection g a) ∧
    (∀ a b : Fin (g + g) → ℤ, sympPairing g a b = 1 ∨ sympPairing g a b = -1 →
      dehnTransvection g a * dehnTransvection g b * dehnTransvection g a =
        dehnTransvection g b * dehnTransvection g a * dehnTransvection g b) ∧
    (∀ a b : Fin (g + g) → ℤ, sympPairing g a b = 1 ∨ sympPairing g a b = -1 →
      (dehnTransvection g a * dehnTransvection g b) ^ 3 =
          (dehnTransvection g a * dehnTransvection g b * dehnTransvection g a) ^ 2 ∧
        (dehnTransvection g a * dehnTransvection g b) ^ 6 = 1) ∧
    (∀ a b c : Fin (g + g) → ℤ,
      sympPairing g a b = 1 → sympPairing g b c = 1 → sympPairing g a c = 0 →
      (dehnTransvection g a * dehnTransvection g b * dehnTransvection g c) ^ 4 =
        dehnTransvection g (a + c) ^ 2) ∧
    (∀ a b c : Fin (g + g) → ℤ,
      sympPairing g a b = 0 → sympPairing g b c = 0 → sympPairing g a c = 0 →
      dehnTransvection g a * dehnTransvection g b * dehnTransvection g c *
          dehnTransvection g (a + b + c) =
        dehnTransvection g (a + b) * dehnTransvection g (b + c) *
          dehnTransvection g (a + c)) :=
  ⟨fun _ _ h ↦ dehnTransvection_comm_of_sympPairing_eq_zero h,
   fun _ _ h ↦ dehnTransvection_braid h,
   fun _ _ h ↦ dehnTransvection_twoChain h,
   fun _ _ _ h1 h2 h3 ↦ dehnTransvection_threeChain h1 h2 h3,
   fun _ _ _ h1 h2 h3 ↦ dehnTransvection_lantern h1 h2 h3⟩

/-- Non-commutativity sharpness witness for $g \ge 1$: $T_{a_0}$ and $T_{b_0}$ are nontrivial and
do not commute. -/
theorem dehnTransvection_noncomm_witness {g : ℕ} (hg : 1 ≤ g) :
    let i0 : Fin g := ⟨0, by omega⟩
    dehnTransvection g (sympBasisA g i0) ≠ 1 ∧
      dehnTransvection g (sympBasisA g i0) * dehnTransvection g (sympBasisB g i0) ≠
        dehnTransvection g (sympBasisB g i0) * dehnTransvection g (sympBasisA g i0) := by
  intro i0
  refine ⟨fun h1 ↦ ?_, fun hcomm ↦ ?_⟩
  · have hv := congrArg (fun M ↦ (spMat M *ᵥ sympBasisB g i0) (finSumFinEquiv (Sum.inl i0))) h1
    rw [glSymp_one_mulVec, dehnTransvection_mulVec, sympPairing_sympBasisB_sympBasisA] at hv
    simp [sympBasisA_def, sympBasisB_def] at hv
  · have hv := congrArg
      (fun M ↦ (spMat M *ᵥ sympBasisA g i0) (finSumFinEquiv (Sum.inl i0))) hcomm
    rw [glSymp_mul_mulVec, glSymp_mul_mulVec] at hv
    simp only [dehnTransvection_mulVec, sympPairing_sympBasisA_sympBasisA, zero_smul, add_zero,
      sympPairing_sympBasisA_sympBasisB, ↓reduceIte, sympPairing_add_left, sympPairing_smul_left,
      sympPairing_sympBasisB_sympBasisA] at hv
    simp [sympBasisA_def, sympBasisB_def] at hv

/-! ### Section 2: Constructive Humphries--Lickorish Generation of Sp(2g, Z) -/

/-- The $2g + 1$ Humphries--Lickorish generators of $\mathrm{Sp}(2g, \mathbb{Z})$ ($g \ge 2$):
$T_{a_0}, T_{a_1}$, $T_{b_j}$ ($0 \le j < g$), and $T_{a_j - a_{j+1}}$ ($0 \le j < g - 1$). -/
noncomputable def humphriesGenerator (g : ℕ) (hg : 2 ≤ g) :
    Fin (2 * g + 1) → TauCeti.GLSymplecticFin g ℤ := fun i ↦
  if h0 : i.1 = 0 then dehnTransvection g (sympBasisA g ⟨0, by omega⟩)
  else if h1 : i.1 = 1 then dehnTransvection g (sympBasisA g ⟨1, by omega⟩)
  else if hb : i.1 < g + 2 then dehnTransvection g (sympBasisB g ⟨i.1 - 2, by omega⟩)
  else
    dehnTransvection g
      (sympBasisA g ⟨i.1 - (g + 2), by omega⟩ - sympBasisA g ⟨i.1 - (g + 2) + 1, by omega⟩)

theorem humphriesGenerator_zero (g : ℕ) (hg : 2 ≤ g) :
    humphriesGenerator g hg ⟨0, by omega⟩ = dehnTransvection g (sympBasisA g ⟨0, by omega⟩) := by
  simp [humphriesGenerator]

theorem humphriesGenerator_one (g : ℕ) (hg : 2 ≤ g) :
    humphriesGenerator g hg ⟨1, by omega⟩ = dehnTransvection g (sympBasisA g ⟨1, by omega⟩) := by
  simp [humphriesGenerator]

theorem humphriesGenerator_b (g : ℕ) (hg : 2 ≤ g) (j : Fin g) :
    humphriesGenerator g hg ⟨j.1 + 2, by omega⟩ = dehnTransvection g (sympBasisB g j) := by
  have hj1 : j.1 + 2 ≠ 1 := by omega
  have hjb : j.1 + 2 < g + 2 := by omega
  simp [humphriesGenerator, hj1, hjb]

theorem humphriesGenerator_diff (g : ℕ) (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    humphriesGenerator g hg ⟨g + 2 + j, by omega⟩ =
      dehnTransvection g (sympBasisA g ⟨j, by omega⟩ - sympBasisA g ⟨j + 1, by omega⟩) := by
  have h1 : g + 2 + j ≠ 1 := by omega
  have hb : ¬ (g + 2 + j < g + 2) := by omega
  simp [humphriesGenerator, h1, hb]

/-- The Humphries--Lickorish generating set in $\mathrm{Sp}(2g, \mathbb{Z})$. -/
noncomputable def humphriesTransvectionSet (g : ℕ) : Set (TauCeti.GLSymplecticFin g ℤ) :=
  match g with
  | 0 => ∅
  | 1 =>
      {dehnTransvection 1 (sympBasisA 1 ⟨0, by omega⟩),
        dehnTransvection 1 (sympBasisB 1 ⟨0, by omega⟩)}
  | g' + 2 => Set.range (humphriesGenerator (g' + 2) (by omega))

theorem humphriesTransvectionSet_of_two_le {g : ℕ} (hg : 2 ≤ g) :
    humphriesTransvectionSet g = Set.range (humphriesGenerator g hg) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rfl

theorem humphriesTransvectionSet_one :
    humphriesTransvectionSet 1 =
      {dehnTransvection 1 (sympBasisA 1 ⟨0, by omega⟩),
        dehnTransvection 1 (sympBasisB 1 ⟨0, by omega⟩)} := (rfl)

theorem humphriesTransvectionSet_zero : humphriesTransvectionSet 0 = ∅ := (rfl)

/-- For $g \ge 2$, the Humphries generating set has at most $2g + 1$ elements. -/
theorem humphriesTransvectionSet_ncard_le {g : ℕ} (hg : 2 ≤ g) :
    (humphriesTransvectionSet g).ncard ≤ 2 * g + 1 := by
  rw [humphriesTransvectionSet_of_two_le hg, ← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

theorem humphriesTransvectionSet_finite (g : ℕ) :
    (humphriesTransvectionSet g).Finite := by
  by_cases hg : 2 ≤ g
  · rw [humphriesTransvectionSet_of_two_le hg]; exact Set.finite_range _
  · by_cases hg1 : g = 1
    · subst hg1; rw [humphriesTransvectionSet_one]; exact (Set.finite_singleton _).insert _
    · have hg0 : g = 0 := by omega
      subst hg0; rw [humphriesTransvectionSet_zero]; exact Set.finite_empty

private noncomputable def handleSwap (g : ℕ) (i : Fin g) : TauCeti.GLSymplecticFin g ℤ :=
  dehnTransvection g (sympBasisA g i) * dehnTransvection g (sympBasisB g i) *
    dehnTransvection g (sympBasisA g i)

private lemma handleSwap_mulVec_sympBasisA (g : ℕ) (i j : Fin g) :
    spMat (handleSwap g i) *ᵥ sympBasisA g j =
      if j = i then -sympBasisB g i else sympBasisA g j := by
  rw [handleSwap, glSymp_mul_mulVec, glSymp_mul_mulVec]
  simp only [dehnTransvection_mulVec, sympPairing_add_left, sympPairing_smul_left,
    sympPairing_sympBasisA_sympBasisA, sympPairing_sympBasisB_sympBasisA,
    sympPairing_sympBasisA_sympBasisB]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private lemma handleSwap_mulVec_sympBasisB (g : ℕ) (i j : Fin g) :
    spMat (handleSwap g i) *ᵥ sympBasisB g j =
      if j = i then sympBasisA g i else sympBasisB g j := by
  rw [handleSwap, glSymp_mul_mulVec, glSymp_mul_mulVec]
  simp only [dehnTransvection_mulVec, sympPairing_add_left, sympPairing_smul_left,
    sympPairing_sympBasisA_sympBasisA, sympPairing_sympBasisB_sympBasisB,
    sympPairing_sympBasisB_sympBasisA, sympPairing_sympBasisA_sympBasisB]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private lemma handleSwap_inv_mulVec_sympBasisA (g : ℕ) (i j : Fin g) :
    spMat (handleSwap g i)⁻¹ *ᵥ sympBasisA g j =
      if j = i then sympBasisB g i else sympBasisA g j := by
  have hS : spMat (handleSwap g i) *ᵥ (if j = i then sympBasisB g i else sympBasisA g j) =
      sympBasisA g j := by
    by_cases h : j = i
    · subst h; simp [handleSwap_mulVec_sympBasisB]
    · simp [h, handleSwap_mulVec_sympBasisA]
  calc spMat (handleSwap g i)⁻¹ *ᵥ sympBasisA g j
      = spMat (handleSwap g i)⁻¹ *ᵥ
          (spMat (handleSwap g i) *ᵥ (if j = i then sympBasisB g i else sympBasisA g j)) := by
        rw [hS]
    _ = if j = i then sympBasisB g i else sympBasisA g j := by
        rw [← glSymp_mul_mulVec, inv_mul_cancel, glSymp_one_mulVec]

private lemma handleSwap_sq_mulVec_sympBasisA (g : ℕ) (i j : Fin g) :
    spMat (handleSwap g i ^ 2) *ᵥ sympBasisA g j =
      if j = i then -sympBasisA g i else sympBasisA g j := by
  rw [sq, glSymp_mul_mulVec, handleSwap_mulVec_sympBasisA]
  by_cases h : j = i
  · subst h; simp [mulVec_neg, handleSwap_mulVec_sympBasisB]
  · simp [h, handleSwap_mulVec_sympBasisA]

private lemma handleSwap_sq_mulVec_sympBasisB (g : ℕ) (i j : Fin g) :
    spMat (handleSwap g i ^ 2) *ᵥ sympBasisB g j =
      if j = i then -sympBasisB g i else sympBasisB g j := by
  rw [sq, glSymp_mul_mulVec, handleSwap_mulVec_sympBasisB]
  by_cases h : j = i
  · subst h; simp [handleSwap_mulVec_sympBasisA]
  · simp [h, handleSwap_mulVec_sympBasisB]

private lemma shear_add_three_mem {g : ℕ} {H : Subgroup (TauCeti.GLSymplecticFin g ℤ)}
    {i k m : Fin g} (hik : i ≠ k) (_him : i ≠ m) (hkm : k ≠ m)
    (hbk : dehnTransvection g (sympBasisB g k) ∈ H)
    (haibk : dehnTransvection g (sympBasisA g i + sympBasisB g k) ∈ H)
    (hakam : dehnTransvection g (sympBasisA g k + sympBasisA g m) ∈ H) :
    dehnTransvection g (sympBasisA g i + sympBasisA g k + sympBasisA g m) ∈ H := by
  let M := dehnTransvection g (sympBasisB g k) *
    (dehnTransvection g (sympBasisA g i + sympBasisB g k))⁻¹
  have hM : M ∈ H := mul_mem hbk (inv_mem haibk)
  have h1 : spMat (dehnTransvection g (sympBasisA g i + sympBasisB g k))⁻¹ *ᵥ
      (sympBasisA g k + sympBasisA g m) =
      sympBasisA g k + sympBasisA g m + sympBasisA g i + sympBasisB g k := by
    rw [dehnTransvection_inv_mulVec, sympPairing_add_left, sympPairing_add_right,
      sympPairing_add_right, sympPairing_sympBasisA_sympBasisA,
      sympPairing_sympBasisA_sympBasisA, sympPairing_sympBasisA_sympBasisB,
      sympPairing_sympBasisA_sympBasisB]
    simp [hkm.symm]; module
  have hMv : spMat M *ᵥ (sympBasisA g k + sympBasisA g m) =
      sympBasisA g i + sympBasisA g k + sympBasisA g m := by
    rw [glSymp_mul_mulVec, h1, dehnTransvection_mulVec, sympPairing_add_left,
      sympPairing_add_left, sympPairing_add_left, sympPairing_sympBasisA_sympBasisB,
      sympPairing_sympBasisA_sympBasisB, sympPairing_sympBasisA_sympBasisB,
      sympPairing_sympBasisB_sympBasisB]
    simp [hik, hkm.symm]; module
  rw [← hMv, ← dehnTransvection_conj]
  exact mul_mem (mul_mem hM hakam) (inv_mem hM)

private lemma shear_drop_middle_mem {g : ℕ} {H : Subgroup (TauCeti.GLSymplecticFin g ℤ)}
    {i k m : Fin g} (hik : i ≠ k) (him : i ≠ m) (_hkm : k ≠ m)
    (hbi : dehnTransvection g (sympBasisB g i) ∈ H)
    (hbiak : dehnTransvection g (sympBasisB g i - sympBasisA g k) ∈ H)
    (haikm : dehnTransvection g (sympBasisA g i + sympBasisA g k + sympBasisA g m) ∈ H) :
    dehnTransvection g (sympBasisA g i + sympBasisA g m) ∈ H := by
  let M := dehnTransvection g (sympBasisB g i) *
    (dehnTransvection g (sympBasisB g i - sympBasisA g k))⁻¹
  have hM : M ∈ H := mul_mem hbi (inv_mem hbiak)
  have h1 : spMat (dehnTransvection g (sympBasisB g i - sympBasisA g k))⁻¹ *ᵥ
      (sympBasisA g i + sympBasisA g k + sympBasisA g m) =
      sympBasisA g i + sympBasisA g m + sympBasisB g i := by
    rw [dehnTransvection_inv_mulVec, sympPairing_add_left, sympPairing_add_left,
      sympPairing_sub_right, sympPairing_sub_right, sympPairing_sub_right,
      sympPairing_sympBasisA_sympBasisA, sympPairing_sympBasisA_sympBasisA,
      sympPairing_sympBasisA_sympBasisA, sympPairing_sympBasisA_sympBasisB,
      sympPairing_sympBasisA_sympBasisB, sympPairing_sympBasisA_sympBasisB]
    simp [hik.symm, him.symm]; module
  have hMv : spMat M *ᵥ (sympBasisA g i + sympBasisA g k + sympBasisA g m) =
      sympBasisA g i + sympBasisA g m := by
    rw [glSymp_mul_mulVec, h1, dehnTransvection_mulVec, sympPairing_add_left,
      sympPairing_add_left, sympPairing_sympBasisA_sympBasisB,
      sympPairing_sympBasisA_sympBasisB, sympPairing_sympBasisB_sympBasisB]
    simp [him.symm]
  rw [← hMv, ← dehnTransvection_conj]
  exact mul_mem (mul_mem hM haikm) (inv_mem hM)

private lemma humphries_inductive_step {g : ℕ} (hg : 2 ≤ g) :
    ∀ k : ℕ, 1 ≤ k → k < g →
      (∀ i : ℕ, i ≤ k → (hig : i < g) →
        dehnTransvection g (sympBasisA g ⟨i, hig⟩) ∈
          Subgroup.closure (humphriesTransvectionSet g)) ∧
      (∀ i j : ℕ, i ≤ k → j ≤ k → (hig : i < g) → (hjg : j < g) → i ≠ j →
        dehnTransvection g (sympBasisA g ⟨i, hig⟩ + sympBasisA g ⟨j, hjg⟩) ∈
          Subgroup.closure (humphriesTransvectionSet g) ∧
        dehnTransvection g (sympBasisA g ⟨i, hig⟩ + sympBasisB g ⟨j, hjg⟩) ∈
          Subgroup.closure (humphriesTransvectionSet g)) := by
  let H := Subgroup.closure (humphriesTransvectionSet g)
  have hmem_gen : ∀ idx : Fin (2 * g + 1), humphriesGenerator g hg idx ∈ H := fun idx ↦
    Subgroup.subset_closure (by rw [humphriesTransvectionSet_of_two_le hg]; exact ⟨idx, rfl⟩)
  have ha0 : dehnTransvection g (sympBasisA g ⟨0, by omega⟩) ∈ H := by
    have h0 := hmem_gen ⟨0, by omega⟩; rwa [humphriesGenerator_zero g hg] at h0
  have ha1 : dehnTransvection g (sympBasisA g ⟨1, by omega⟩) ∈ H := by
    have h1 := hmem_gen ⟨1, by omega⟩; rwa [humphriesGenerator_one g hg] at h1
  have hb_all : ∀ j : Fin g, dehnTransvection g (sympBasisB g j) ∈ H := fun j ↦ by
    have hbj := hmem_gen ⟨j.1 + 2, by omega⟩; rwa [humphriesGenerator_b g hg j] at hbj
  have hdiff_all : ∀ j : ℕ, (hj : j + 1 < g) →
      dehnTransvection g (sympBasisA g ⟨j, by omega⟩ - sympBasisA g ⟨j + 1, by omega⟩) ∈ H := by
    intro j hj
    have hd := hmem_gen ⟨g + 2 + j, by omega⟩
    rwa [humphriesGenerator_diff g hg j hj] at hd
  have hswap_mem : ∀ j : Fin g,
      dehnTransvection g (sympBasisA g j) ∈ H → handleSwap g j ∈ H :=
    fun j haj ↦ mul_mem (mul_mem haj (hb_all j)) haj
  intro k hk1 hkg
  induction k, hk1 using Nat.le_induction with
  | base =>
    let a0 : Fin g := ⟨0, by omega⟩
    let a1 : Fin g := ⟨1, by omega⟩
    have hS0 : handleSwap g a0 ∈ H := hswap_mem a0 ha0
    have hS1 : handleSwap g a1 ∈ H := hswap_mem a1 ha1
    have hdiff01 : dehnTransvection g (sympBasisA g a0 - sympBasisA g a1) ∈ H :=
      hdiff_all 0 (by omega)
    have ha01_eq : a0 ≠ a1 := by simp [a0, a1]
    have ha0b1 : dehnTransvection g (sympBasisA g a0 + sympBasisB g a1) ∈ H := by
      have hv : spMat (handleSwap g a1) *ᵥ (sympBasisA g a0 - sympBasisA g a1) =
          sympBasisA g a0 + sympBasisB g a1 := by
        rw [mulVec_sub, handleSwap_mulVec_sympBasisA, handleSwap_mulVec_sympBasisA]
        simp [ha01_eq, sub_neg_eq_add]
      rw [← hv, ← dehnTransvection_conj]
      exact mul_mem (mul_mem hS1 hdiff01) (inv_mem hS1)
    have ha1b0 : dehnTransvection g (sympBasisA g a1 + sympBasisB g a0) ∈ H := by
      have hv : spMat (handleSwap g a0) *ᵥ (sympBasisA g a0 - sympBasisA g a1) =
          -(sympBasisA g a1 + sympBasisB g a0) := by
        rw [mulVec_sub, handleSwap_mulVec_sympBasisA, handleSwap_mulVec_sympBasisA]
        simp [ha01_eq.symm]; module
      rw [← dehnTransvection_neg, ← hv, ← dehnTransvection_conj]
      exact mul_mem (mul_mem hS0 hdiff01) (inv_mem hS0)
    have ha0a1 : dehnTransvection g (sympBasisA g a0 + sympBasisA g a1) ∈ H := by
      have hv : spMat (handleSwap g a1 ^ 2) *ᵥ (sympBasisA g a0 - sympBasisA g a1) =
          sympBasisA g a0 + sympBasisA g a1 := by
        rw [mulVec_sub, handleSwap_sq_mulVec_sympBasisA, handleSwap_sq_mulVec_sympBasisA]
        simp [ha01_eq, sub_neg_eq_add]
      rw [← hv, ← dehnTransvection_conj]
      exact mul_mem (mul_mem (pow_mem hS1 2) hdiff01) (inv_mem (pow_mem hS1 2))
    refine ⟨fun i hi _ ↦ ?_, fun i j hi hj _ _ hij ↦ ?_⟩
    · interval_cases i
      · exact ha0
      · exact ha1
    · interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact ⟨ha0a1, ha0b1⟩
      · refine ⟨?_, ha1b0⟩; convert ha0a1 using 2; exact add_comm _ _
      · exact absurd rfl hij
  | succ k hk1 ih =>
    obtain ⟨ihA, ihPairs⟩ := ih (by omega)
    let fk : Fin g := ⟨k, by omega⟩
    let fk1 : Fin g := ⟨k + 1, hkg⟩
    let f0 : Fin g := ⟨0, by omega⟩
    have hak : dehnTransvection g (sympBasisA g fk) ∈ H := ihA k le_rfl (by omega)
    have hSk : handleSwap g fk ∈ H := hswap_mem fk hak
    have hdiffk : dehnTransvection g (sympBasisA g fk - sympBasisA g fk1) ∈ H := hdiff_all k hkg
    have hfk_ne : fk ≠ fk1 := by simp [fk, fk1, Fin.ext_iff]
    have hakak1 : dehnTransvection g (sympBasisA g fk + sympBasisA g fk1) ∈ H := by
      have hv : spMat (handleSwap g fk ^ 2) *ᵥ (sympBasisA g fk - sympBasisA g fk1) =
          -(sympBasisA g fk + sympBasisA g fk1) := by
        rw [mulVec_sub, handleSwap_sq_mulVec_sympBasisA, handleSwap_sq_mulVec_sympBasisA]
        simp [hfk_ne.symm]; module
      rw [← dehnTransvection_neg, ← hv, ← dehnTransvection_conj]
      exact mul_mem (mul_mem (pow_mem hSk 2) hdiffk) (inv_mem (pow_mem hSk 2))
    have ha_sum_lt : ∀ i : ℕ, (hi : i < k) →
        dehnTransvection g (sympBasisA g ⟨i, by omega⟩ + sympBasisA g fk + sympBasisA g fk1) ∈
            H ∧
          dehnTransvection g (sympBasisA g ⟨i, by omega⟩ + sympBasisA g fk1) ∈ H := by
      intro i hi
      let fi : Fin g := ⟨i, by omega⟩
      have hik : fi ≠ fk := by simp [fi, fk, Fin.ext_iff]; omega
      have him : fi ≠ fk1 := by simp [fi, fk1, Fin.ext_iff]; omega
      have haibk : dehnTransvection g (sympBasisA g fi + sympBasisB g fk) ∈ H :=
        (ihPairs i k (by omega) le_rfl (by omega) (by omega) (by omega)).2
      have hakbi : dehnTransvection g (sympBasisA g fk + sympBasisB g fi) ∈ H :=
        (ihPairs k i le_rfl (by omega) (by omega) (by omega) (by omega)).2
      have hbiak : dehnTransvection g (sympBasisB g fi - sympBasisA g fk) ∈ H := by
        have hv : spMat (handleSwap g fk ^ 2) *ᵥ (sympBasisA g fk + sympBasisB g fi) =
            sympBasisB g fi - sympBasisA g fk := by
          rw [mulVec_add, handleSwap_sq_mulVec_sympBasisA, handleSwap_sq_mulVec_sympBasisB]
          simp [hik, sub_eq_add_neg, add_comm]
        rw [← hv, ← dehnTransvection_conj]
        exact mul_mem (mul_mem (pow_mem hSk 2) hakbi) (inv_mem (pow_mem hSk 2))
      have h3 := shear_add_three_mem hik him hfk_ne (hb_all fk) haibk hakak1
      exact ⟨h3, shear_drop_middle_mem hik him hfk_ne (hb_all fi) hbiak h3⟩
    have ha0_sum := ha_sum_lt 0 hk1
    have ha0ak : dehnTransvection g (sympBasisA g f0 + sympBasisA g fk) ∈ H :=
      (ihPairs 0 k (by omega) le_rfl (by omega) (by omega) (by omega)).1
    have hlantern := dehnTransvection_lantern (sympPairing_sympBasisA_sympBasisA g f0 fk)
      (sympPairing_sympBasisA_sympBasisA g fk fk1) (sympPairing_sympBasisA_sympBasisA g f0 fk1)
    have hak1 : dehnTransvection g (sympBasisA g fk1) ∈ H := by
      have heq : dehnTransvection g (sympBasisA g fk1) =
          (dehnTransvection g (sympBasisA g f0) * dehnTransvection g (sympBasisA g fk))⁻¹ *
            (dehnTransvection g (sympBasisA g f0 + sympBasisA g fk) *
              dehnTransvection g (sympBasisA g fk + sympBasisA g fk1) *
              dehnTransvection g (sympBasisA g f0 + sympBasisA g fk1)) *
            (dehnTransvection g
              (sympBasisA g f0 + sympBasisA g fk + sympBasisA g fk1))⁻¹ := by
        rw [← hlantern]; group
      rw [heq]
      exact mul_mem (mul_mem (inv_mem (mul_mem ha0 hak))
        (mul_mem (mul_mem ha0ak hakak1) ha0_sum.2)) (inv_mem ha0_sum.1)
    have hSk1 : handleSwap g fk1 ∈ H := hswap_mem fk1 hak1
    have ha_all_k1 : ∀ i : ℕ, (hi : i ≤ k) →
        dehnTransvection g (sympBasisA g ⟨i, by omega⟩ + sympBasisA g fk1) ∈ H := fun i hi ↦ by
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact (ha_sum_lt i hlt).2
      · exact hakak1
    have hab_k1 : ∀ i : ℕ, (hi : i ≤ k) →
        dehnTransvection g (sympBasisA g ⟨i, by omega⟩ + sympBasisB g fk1) ∈ H ∧
        dehnTransvection g (sympBasisA g fk1 + sympBasisB g ⟨i, by omega⟩) ∈ H := by
      intro i hi
      let fi : Fin g := ⟨i, by omega⟩
      have hik1 : fi ≠ fk1 := by simp [fi, fk1, Fin.ext_iff]; omega
      have hSi : handleSwap g fi ∈ H := hswap_mem fi (ihA i hi (by omega))
      have haik1 := ha_all_k1 i hi
      refine ⟨?_, ?_⟩
      · have hv : spMat (handleSwap g fk1)⁻¹ *ᵥ (sympBasisA g fi + sympBasisA g fk1) =
            sympBasisA g fi + sympBasisB g fk1 := by
          rw [mulVec_add, handleSwap_inv_mulVec_sympBasisA, handleSwap_inv_mulVec_sympBasisA]
          simp [hik1]
        rw [← hv, ← dehnTransvection_conj]
        exact mul_mem (mul_mem (inv_mem hSk1) haik1) hSk1
      · have hv : spMat (handleSwap g fi)⁻¹ *ᵥ (sympBasisA g fi + sympBasisA g fk1) =
            sympBasisA g fk1 + sympBasisB g fi := by
          rw [mulVec_add, handleSwap_inv_mulVec_sympBasisA, handleSwap_inv_mulVec_sympBasisA]
          simp only [↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik1.symm]
          exact add_comm _ _
        rw [← hv, ← dehnTransvection_conj]
        exact mul_mem (mul_mem (inv_mem hSi) haik1) hSi
    refine ⟨fun i hi _ ↦ ?_, fun i j hi hj _ _ hij ↦ ?_⟩
    · rcases Nat.le_succ_iff.mp hi with hle | rfl
      · exact ihA i hle (by omega)
      · exact hak1
    · rcases Nat.le_succ_iff.mp hi with hi_le | rfl <;>
        rcases Nat.le_succ_iff.mp hj with hj_le | rfl
      · exact ihPairs i j hi_le hj_le (by omega) (by omega) hij
      · exact ⟨ha_all_k1 i hi_le, (hab_k1 i hi_le).1⟩
      · refine ⟨?_, (hab_k1 j hj_le).2⟩; convert ha_all_k1 j hj_le using 2; exact add_comm _ _
      · exact absurd rfl hij

/-- Constructive generation of $\mathrm{Sp}(2g, \mathbb{Z})$ by the Humphries--Lickorish set for
all $g \ge 0$. -/
theorem closure_humphriesTransvectionSet_eq_top (g : ℕ) :
    Subgroup.closure (humphriesTransvectionSet g) = ⊤ := by
  let H := Subgroup.closure (humphriesTransvectionSet g)
  have hsub : TauCeti.GLSymplecticFin.elementaryTransvectionSet g ⊆ (H : Set _) := by
    intro x hx
    rw [TauCeti.GLSymplecticFin.mem_elementaryTransvectionSet_iff] at hx
    have hinv_symp : ∀ v : Fin (g + g) → ℤ, dehnTransvection g v ∈ H →
        TauCeti.GLSymplecticFin.symplecticTransvection v 1 ∈ H := by
      intro v hv
      have heq : TauCeti.GLSymplecticFin.symplecticTransvection v 1 =
          (dehnTransvection g v)⁻¹ := by
        apply dehnTransvection_ext_mulVec; intro y
        rw [TauCeti.GLSymplecticFin.coe_symplecticTransvection_mulVec, dehnTransvection_inv_mulVec,
          one_mul, ← sympPairing_def, sympPairing_skew, neg_smul, ← sub_eq_add_neg]
      rw [heq]; exact inv_mem hv
    by_cases hg : 2 ≤ g
    · obtain ⟨hA, hPairs⟩ := humphries_inductive_step hg (g - 1) (by omega) (by omega)
      have hb_all : ∀ j : Fin g, dehnTransvection g (sympBasisB g j) ∈ H := fun j ↦
        Subgroup.subset_closure (by
          rw [humphriesTransvectionSet_of_two_le hg]
          exact ⟨⟨j.1 + 2, by omega⟩, humphriesGenerator_b g hg j⟩)
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
      · rw [← sympBasisA_def]; exact hinv_symp _ (hA i.1 (by omega) i.2)
      · rw [← sympBasisB_def]; exact hinv_symp _ (hb_all i)
      · rw [← sympBasisA_def, ← sympBasisB_def]
        exact hinv_symp _ (hPairs i.1 j.1 (by omega) (by omega) i.2 j.2 (Fin.val_ne_of_ne hij)).2
    · by_cases hg1 : g = 1
      · subst hg1
        have ha0 : dehnTransvection 1 (sympBasisA 1 ⟨0, by omega⟩) ∈ H :=
          Subgroup.subset_closure (by rw [humphriesTransvectionSet_one]; simp)
        have hb0 : dehnTransvection 1 (sympBasisB 1 ⟨0, by omega⟩) ∈ H :=
          Subgroup.subset_closure (by rw [humphriesTransvectionSet_one]; simp)
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, _⟩
        · fin_cases i; rw [← sympBasisA_def]; exact hinv_symp _ ha0
        · fin_cases i; rw [← sympBasisB_def]; exact hinv_symp _ hb0
        · exact absurd (Subsingleton.elim i j) hij
      · have hg0 : g = 0 := by omega
        subst hg0
        rcases hx with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _, _, _⟩ <;> exact Fin.elim0 i
  have htop : Subgroup.closure (TauCeti.GLSymplecticFin.elementaryTransvectionSet g) ≤ H :=
    (Subgroup.closure_le H).mpr hsub
  rw [TauCeti.GLSymplecticFin.closure_elementaryTransvectionSet_eq_top g] at htop
  exact top_le_iff.mp htop

/-- **Humphries--Lickorish $\mathrm{Sp}(2g, \mathbb{Z})$ surjectivity theorem**: for every
$g \ge 2$ and every homomorphism $\rho : G \to \mathrm{Sp}(2g, \mathbb{Z})$ whose range contains
the $2g + 1$ Humphries generators, $\rho$ is surjective and the Humphries generators generate
$\mathrm{Sp}(2g, \mathbb{Z})$. -/
theorem transvectionSymplectic_sp2gZ_surjective {G : Type*} [Group G] {g : ℕ} (hg : 2 ≤ g)
    (ρ : G →* TauCeti.GLSymplecticFin g ℤ)
    (hgen : ∀ i : Fin (2 * g + 1), humphriesGenerator g hg i ∈ Set.range ρ) :
    Function.Surjective ρ ∧
      Subgroup.closure (Set.range (humphriesGenerator g hg)) = ⊤ := by
  have htop : Subgroup.closure (Set.range (humphriesGenerator g hg)) = ⊤ := by
    rw [← humphriesTransvectionSet_of_two_le hg]
    exact closure_humphriesTransvectionSet_eq_top g
  refine ⟨?_, htop⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← htop, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact hgen i

/-- Concrete non-vacuity witness for `transvectionSymplectic_sp2gZ_surjective` via the identity
homomorphism on $\mathrm{Sp}(2g, \mathbb{Z})$ ($g \ge 2$). -/
theorem transvectionSymplectic_sp2gZ_surjective_id_witness {g : ℕ} (hg : 2 ≤ g) :
    Function.Surjective (MonoidHom.id (TauCeti.GLSymplecticFin g ℤ)) ∧
      Subgroup.closure (Set.range (humphriesGenerator g hg)) = ⊤ :=
  transvectionSymplectic_sp2gZ_surjective hg (MonoidHom.id _) fun _ ↦ ⟨_, rfl⟩

/-! ### Section 3: Minkowski Congruence Torsion-Freeness and Johnson Target -/

/-- Principal level-$m$ congruence subgroup $\Gamma_n(m) = \ker(\mathrm{GL}_n(\mathbb{Z}) \to
\mathrm{GL}_n(\mathbb{Z}/m\mathbb{Z}))$. -/
def principalCongruenceSubgroup (n m : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin n) m

theorem principalCongruenceSubgroup_def (n m : ℕ) :
    principalCongruenceSubgroup n m =
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))).ker :=
  Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_def m

theorem mem_principalCongruenceSubgroup_iff_dvd {n m : ℕ} {A : GL (Fin n) ℤ} :
    A ∈ principalCongruenceSubgroup n m ↔
      ∀ i j : Fin n, (m : ℤ) ∣
        ((A : Matrix (Fin n) (Fin n) ℤ) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j) :=
  Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd

/-- **Minkowski's theorem (1887)**: for $m \ge 3$, the principal congruence subgroup
$\Gamma_n(m) \le \mathrm{GL}_n(\mathbb{Z})$ is torsion-free. -/
theorem minkowski_principalCongruence_torsionFree {n m : ℕ} (hm : 3 ≤ m)
    {A : GL (Fin n) ℤ} (hA : A ∈ principalCongruenceSubgroup n m)
    {k : ℕ} (hk : 0 < k) (hAk : A ^ k = 1) : A = 1 :=
  Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder
    hm hA (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hAk⟩)

/-- Principal level-$m$ symplectic congruence subgroup $\Gamma_{2g}(m) \trianglelefteq
\mathrm{Sp}(2g, \mathbb{Z})$. -/
def symplecticCongruenceSubgroup (g m : ℕ) : Subgroup (TauCeti.GLSymplecticFin g ℤ) :=
  (TauCeti.GLSymplecticFin.map g ℤ (Int.castRingHom (ZMod m))).ker

theorem symplecticCongruenceSubgroup_def (g m : ℕ) :
    symplecticCongruenceSubgroup g m =
      (TauCeti.GLSymplecticFin.map g ℤ (Int.castRingHom (ZMod m))).ker := (rfl)

theorem mem_symplecticCongruenceSubgroup_iff_dvd {g m : ℕ}
    {M : TauCeti.GLSymplecticFin g ℤ} :
    M ∈ symplecticCongruenceSubgroup g m ↔
      ∀ i j : Fin (g + g), (m : ℤ) ∣
        (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) i j -
          (1 : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) i j) := by
  rw [← mem_principalCongruenceSubgroup_iff_dvd, principalCongruenceSubgroup_def,
    symplecticCongruenceSubgroup_def, MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff,
    OneMemClass.coe_one, TauCeti.GLSymplecticFin.coe_map]

scoped instance instNormalSymplecticCongruenceSubgroup (g m : ℕ) :
    (symplecticCongruenceSubgroup g m).Normal :=
  MonoidHom.normal_ker _

/-- **Symplectic Minkowski torsion-freeness**: for $m \ge 3$, $\Gamma_{2g}(m) \le
\mathrm{Sp}(2g, \mathbb{Z})$ is torsion-free. -/
theorem symplecticCongruenceSubgroup_torsionFree {g m : ℕ} (hm : 3 ≤ m)
    {M : TauCeti.GLSymplecticFin g ℤ} (hM : M ∈ symplecticCongruenceSubgroup g m)
    {k : ℕ} (hk : 0 < k) (hMk : M ^ k = 1) : M = 1 := by
  have hA : (M : GL (Fin (g + g)) ℤ) ∈ principalCongruenceSubgroup (g + g) m := by
    rw [mem_principalCongruenceSubgroup_iff_dvd]
    exact mem_symplecticCongruenceSubgroup_iff_dvd.mp hM
  have hAk : (M : GL (Fin (g + g)) ℤ) ^ k = 1 := by
    rw [← Subgroup.coe_pow, hMk, OneMemClass.coe_one]
  exact Subtype.ext (minkowski_principalCongruence_torsionFree hm hA hk hAk)

/-- The central involution $-I_{2g} \in \mathrm{Sp}(2g, \mathbb{Z})$. -/
def sympNegOne (g : ℕ) : TauCeti.GLSymplecticFin g ℤ :=
  ⟨-1, TauCeti.GLSymplecticFin.mem_iff.mpr (by simp)⟩

theorem sympNegOne_sq (g : ℕ) : sympNegOne g ^ 2 = 1 := by
  apply Subtype.ext; change (-1 : GL (Fin (g + g)) ℤ) ^ 2 = 1; simp

theorem sympNegOne_mem_two (g : ℕ) : sympNegOne g ∈ symplecticCongruenceSubgroup g 2 := by
  rw [mem_symplecticCongruenceSubgroup_iff_dvd]
  intro i j
  change (2 : ℤ) ∣ (((-1 : GL (Fin (g + g)) ℤ) : Matrix _ _ ℤ) i j - (1 : Matrix _ _ ℤ) i j)
  by_cases hij : i = j
  · subst hij; exact ⟨-1, by simp⟩
  · simp [hij]

/-- Level-$2$ sharpness witness: for $g \ge 1$, $-I_{2g} \in \Gamma_{2g}(2)$ has exact order $2$. -/
theorem sympNegOne_order_two {g : ℕ} (hg : 1 ≤ g) :
    sympNegOne g ∈ symplecticCongruenceSubgroup g 2 ∧
      orderOf (sympNegOne g) = 2 ∧ sympNegOne g ≠ 1 := by
  have hne : sympNegOne g ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M ↦ spMat M ⟨0, by omega⟩ ⟨0, by omega⟩) h
    change ((-1 : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩) =
      ((1 : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩) at h00
    norm_num at h00
  exact ⟨sympNegOne_mem_two g, orderOf_eq_prime (sympNegOne_sq g) hne, hne⟩

private lemma fin3_01 : (0 : Fin 3) ≠ 1 := by decide

private lemma fin3_02 : (0 : Fin 3) ≠ 2 := by decide

private lemma fin3_12 : (1 : Fin 3) ≠ 2 := by decide

private def johnsonForm (g : ℕ) (v : Fin (g + g) → ℤ) :
    AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) where
  toFun x :=
    sympPairing g (x 0) (x 1) * sympPairing g v (x 2) +
      sympPairing g (x 1) (x 2) * sympPairing g v (x 0) +
      sympPairing g (x 2) (x 0) * sympPairing g v (x 1)
  map_update_add' x i a b := by
    rcases i with ⟨i, hi⟩; interval_cases i
    · simp only [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, Function.update_self,
        Function.update_of_ne fin3_01.symm, Function.update_of_ne fin3_02.symm,
        sympPairing_add_left, sympPairing_add_right]; ring
    · simp only [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, Function.update_of_ne fin3_01,
        Function.update_self, Function.update_of_ne fin3_12.symm,
        sympPairing_add_left, sympPairing_add_right]; ring
    · simp only [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, Function.update_of_ne fin3_02,
        Function.update_of_ne fin3_12, Function.update_self,
        sympPairing_add_left, sympPairing_add_right]; ring
  map_update_smul' x i c a := by
    rcases i with ⟨i, hi⟩; interval_cases i
    · simp only [show (⟨0, hi⟩ : Fin 3) = 0 from rfl, Function.update_self,
        Function.update_of_ne fin3_01.symm, Function.update_of_ne fin3_02.symm,
        RingHom.id_apply, sympPairing_smul_left, sympPairing_smul_right]; ring
    · simp only [show (⟨1, hi⟩ : Fin 3) = 1 from rfl, Function.update_of_ne fin3_01,
        Function.update_self, Function.update_of_ne fin3_12.symm,
        RingHom.id_apply, sympPairing_smul_left, sympPairing_smul_right]; ring
    · simp only [show (⟨2, hi⟩ : Fin 3) = 2 from rfl, Function.update_of_ne fin3_02,
        Function.update_of_ne fin3_12, Function.update_self,
        RingHom.id_apply, sympPairing_smul_left, sympPairing_smul_right]; ring
  map_eq_zero_of_eq' x i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · have h : x 0 = x 1 := hij
      simp only [h, sympPairing_self, zero_mul, zero_add]; rw [sympPairing_skew g (x 2) (x 1)]; ring
    · have h : x 0 = x 2 := hij
      simp only [h, sympPairing_self, zero_mul, add_zero]; rw [sympPairing_skew g (x 1) (x 2)]; ring
    · have h : x 1 = x 0 := hij
      simp only [h, sympPairing_self, zero_mul, zero_add]; rw [sympPairing_skew g (x 2) (x 0)]; ring
    · exact absurd rfl hne
    · have h : x 1 = x 2 := hij
      simp only [h, sympPairing_self, zero_mul, add_zero]; rw [sympPairing_skew g (x 0) (x 2)]; ring
    · have h : x 2 = x 0 := hij
      simp only [h, sympPairing_self, zero_mul, add_zero]; rw [sympPairing_skew g (x 1) (x 0)]; ring
    · have h : x 2 = x 1 := hij
      simp only [h, sympPairing_self, zero_mul, add_zero]; rw [sympPairing_skew g (x 0) (x 1)]; ring
    · exact absurd rfl hne

/-- Johnson's canonical $\mathbb{Z}$-linear embedding $H_g \hookrightarrow \bigwedge^3 H_g^*$
given by $\omega \wedge \omega(v, \cdot)$. -/
def johnsonSympEmbed (g : ℕ) :
    (Fin (g + g) → ℤ) →ₗ[ℤ] AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) where
  toFun v := johnsonForm g v
  map_add' u v := by
    ext x; rw [add_apply]; dsimp [johnsonForm]; simp only [sympPairing_add_left]; ring
  map_smul' c v := by
    ext x; rw [RingHom.id_apply,
      smul_apply]; dsimp [johnsonForm]; simp only [sympPairing_smul_left]; ring

@[simp]
theorem johnsonSympEmbed_apply (g : ℕ) (v : Fin (g + g) → ℤ)
    (x : Fin 3 → Fin (g + g) → ℤ) :
    johnsonSympEmbed g v x =
      sympPairing g (x 0) (x 1) * sympPairing g v (x 2) +
        sympPairing g (x 1) (x 2) * sympPairing g v (x 0) +
        sympPairing g (x 2) (x 0) * sympPairing g v (x 1) := (rfl)

/-- For $g \ge 2$, `johnsonSympEmbed g` is injective. -/
theorem johnsonSympEmbed_injective {g : ℕ} (hg : 2 ≤ g) :
    Function.Injective (johnsonSympEmbed g) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine eq_zero_of_sympPairing_sympBasis_eq_zero g (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · let j : Fin g := if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hjk : j ≠ k := by by_cases hk : k.1 = 0 <;> simp [j, hk, Fin.ext_iff]; omega
      first
      | exact (by
          have hev := congrArg (fun f : AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) ↦
            f ![sympBasisA g j, sympBasisB g j, sympBasisA g k]) hv
          simpa [hjk, hjk.symm] using hev)
      | exact (by
          have hev := congrArg (fun f : AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) ↦
            f ![sympBasisA g j, sympBasisB g j, sympBasisB g k]) hv
          simpa [hjk, hjk.symm] using hev)

/-- Johnson's abelian target $\bigwedge^3 H_g^* / H_g$. -/
abbrev JohnsonTarget (g : ℕ) : Type :=
  AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) ⧸ LinearMap.range (johnsonSympEmbed g)

/-- For $g \ge 3$, `JohnsonTarget g` is nontrivial, witnessed by $a_0^* \wedge a_1^* \wedge a_2^*$.
-/
theorem nontrivial_johnsonTarget {g : ℕ} (hg : 3 ≤ g) : Nontrivial (JohnsonTarget g) := by
  let proj : (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) :=
    { toFun := fun x s ↦ x (finSumFinEquiv (Sum.inl ⟨s.1, by omega⟩))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let η : AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) :=
    (Matrix.detRowAlternating (n := Fin 3) (R := ℤ)).compLinearMap proj
  let x₀ : Fin 3 → Fin (g + g) → ℤ :=
    ![sympBasisA g ⟨0, by omega⟩, sympBasisA g ⟨1, by omega⟩, sympBasisA g ⟨2, by omega⟩]
  have hη : η x₀ = 1 := by
    have hmat : (fun r : Fin 3 ↦ proj (x₀ r)) = (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [x₀, proj, sympBasisA_def, Fin.ext_iff]
    change Matrix.det (fun r : Fin 3 ↦ proj (x₀ r)) = 1
    rw [hmat, Matrix.det_one]
  have hzero : Submodule.Quotient.mk η ≠ (0 : JohnsonTarget g) := fun hq ↦ by
    rw [Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨v, hv⟩ := hq
    have heval := congrArg (fun f : AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3) ↦ f x₀) hv
    have hj0 : johnsonSympEmbed g v x₀ = 0 := by simp [x₀, sympPairing_sympBasisA_sympBasisA]
    rw [hj0, hη] at heval; norm_num at heval
  exact ⟨⟨Submodule.Quotient.mk η, 0, hzero⟩⟩

/-- Boundary witness: for $g = 1$, $\bigwedge^3 (\mathbb{Z}^2)^* = 0$ and `JohnsonTarget 1` is a
subsingleton. -/
theorem subsingleton_johnsonTarget_one : Subsingleton (JohnsonTarget 1) := by
  have halt : Subsingleton (AlternatingMap ℤ (Fin (1 + 1) → ℤ) ℤ (Fin 3)) := by
    refine subsingleton_iff.mpr fun f₁ f₂ ↦ ?_
    apply AlternatingMap.coe_multilinearMap_injective
    refine Module.Basis.ext_multilinear (fun _ : Fin 3 ↦ Pi.basisFun ℤ (Fin 2)) fun idx ↦ ?_
    have hni : ¬ Function.Injective (fun i ↦ Pi.basisFun ℤ (Fin 2) (idx i)) := fun hinj ↦ by
      have hcard := Fintype.card_le_of_injective idx fun a b hab ↦
        hinj (congrArg (Pi.basisFun ℤ (Fin 2)) hab)
      norm_num at hcard
    rw [AlternatingMap.coe_multilinearMap, AlternatingMap.coe_multilinearMap,
      f₁.map_eq_zero_of_not_injective _ hni, f₂.map_eq_zero_of_not_injective _ hni]
  refine subsingleton_iff.mpr fun q₁ q₂ ↦ ?_
  obtain ⟨f₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  rw [@Subsingleton.elim _ halt f₁ f₂]

/-- Linear map on $H_g$ induced by $M \in \mathrm{Sp}(2g, \mathbb{Z})$. -/
def sympMulVecLin (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ) :
    (Fin (g + g) → ℤ) →ₗ[ℤ] (Fin (g + g) → ℤ) where
  toFun x := ((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x
  map_add' x y := mulVec_add _ x y
  map_smul' c x := mulVec_smul _ c x

@[simp]
theorem sympMulVecLin_apply (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ)
    (x : Fin (g + g) → ℤ) :
    sympMulVecLin g M x =
      ((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ x := (rfl)

/-- $\mathrm{Sp}(2g, \mathbb{Z})$-equivariance of `johnsonSympEmbed`: pulling back by $M^{-1}$
commutes with the symplectic action $v \mapsto M v$. -/
theorem johnsonSympEmbed_equivariant (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ)
    (v : Fin (g + g) → ℤ) :
    (johnsonSympEmbed g v).compLinearMap (sympMulVecLin g M⁻¹) =
      johnsonSympEmbed g
        (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ v) := by
  have hinv : ∀ y : Fin (g + g) → ℤ, spMat M *ᵥ (spMat M⁻¹ *ᵥ y) = y := fun y ↦ by
    rw [mulVec_mulVec, spMat, spMat, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel,
      OneMemClass.coe_one, Units.val_one, one_mulVec]
  ext x
  simp only [AlternatingMap.compLinearMap_apply, johnsonSympEmbed_apply, sympMulVecLin_apply,
    sympPairing_mulVec_inv_right, hinv]

/-- Induced $\mathrm{Sp}(2g, \mathbb{Z})$-action on `JohnsonTarget g` via pullback along $M^{-1}$.
-/
def johnsonTargetAction (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ) :
    JohnsonTarget g →ₗ[ℤ] JohnsonTarget g :=
  Submodule.mapQ _ _
    { toFun := fun f ↦ f.compLinearMap (sympMulVecLin g M⁻¹)
      map_add' := fun f₁ f₂ ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    (by rintro _ ⟨v, rfl⟩; exact ⟨_, (johnsonSympEmbed_equivariant g M v).symm⟩)

@[simp]
theorem johnsonTargetAction_mk (g : ℕ) (M : TauCeti.GLSymplecticFin g ℤ)
    (f : AlternatingMap ℤ (Fin (g + g) → ℤ) ℤ (Fin 3)) :
    johnsonTargetAction g M (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (f.compLinearMap (sympMulVecLin g M⁻¹)) := (rfl)

@[simp]
theorem johnsonTargetAction_one (g : ℕ) :
    johnsonTargetAction g 1 = LinearMap.id := by
  ext f
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, johnsonTargetAction_mk, LinearMap.id_apply,
    inv_one]
  congr 1
  ext x
  simp

/-- **Torelli congruence torsion-freeness, Serre rigidity, and Johnson target theorem**. -/
theorem torelliGroup_torsionFree_johnsonHom {G : Type*} [Group G] {g : ℕ}
    (ρ : G →* TauCeti.GLSymplecticFin g ℤ) :
    (∀ m : ℕ, 3 ≤ m →
      (∀ M ∈ symplecticCongruenceSubgroup g m, ∀ k : ℕ, 0 < k → M ^ k = 1 → M = 1) ∧
      (∀ x : G, ρ x ∈ symplecticCongruenceSubgroup g m →
        ∀ k : ℕ, 0 < k → x ^ k = 1 → x ∈ ρ.ker) ∧
      ((∀ y ∈ ρ.ker, ∀ k : ℕ, 0 < k → y ^ k = 1 → y = 1) →
        ∀ x : G, ρ x ∈ symplecticCongruenceSubgroup g m →
          ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1)) ∧
    (2 ≤ g → Function.Injective (johnsonSympEmbed g)) ∧
    (∀ (M : TauCeti.GLSymplecticFin g ℤ) (v : Fin (g + g) → ℤ),
      (johnsonSympEmbed g v).compLinearMap (sympMulVecLin g M⁻¹) =
        johnsonSympEmbed g
          (((M : GL (Fin (g + g)) ℤ) : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) *ᵥ v)) ∧
    (3 ≤ g → Nontrivial (JohnsonTarget g)) := by
  refine ⟨fun m hm ↦ ?_, fun hg ↦ johnsonSympEmbed_injective hg,
    johnsonSympEmbed_equivariant g, fun hg ↦ nontrivial_johnsonTarget hg⟩
  refine ⟨fun M hM k hk hMk ↦ symplecticCongruenceSubgroup_torsionFree hm hM hk hMk,
    fun x hx k hk hxk ↦ ?_, fun hker x hx k hk hxk ↦ ?_⟩
  · rw [MonoidHom.mem_ker]
    exact symplecticCongruenceSubgroup_torsionFree hm hx hk (by rw [← map_pow, hxk, map_one])
  · have hxk_ker : x ∈ ρ.ker := by
      rw [MonoidHom.mem_ker]
      exact symplecticCongruenceSubgroup_torsionFree hm hx hk (by rw [← map_pow, hxk, map_one])
    exact hker x hxk_ker k hk hxk

/-! ### Section 4: Algebraic Birman Point-Pushing Exact Sequence -/

/-- The algebraic point-pushing homomorphism $\mathrm{Push} : P \to \mathrm{Aut}(P)$ given by
conjugation. -/
def pointPushHom (P : Type*) [Group P] : P →* MulAut P := MulAut.conj

theorem pointPushHom_def (P : Type*) [Group P] : pointPushHom P = MulAut.conj := (rfl)

@[simp]
theorem pointPushHom_apply {P : Type*} [Group P] (γ x : P) :
    pointPushHom P γ x = γ * x * γ⁻¹ :=
  MulAut.conj_apply γ x

/-- The kernel of `pointPushHom P` is the center `Subgroup.center P`. -/
theorem pointPushHom_ker (P : Type*) [Group P] : (pointPushHom P).ker = Subgroup.center P := by
  ext x
  rw [MonoidHom.mem_ker, MulEquiv.ext_iff, Subgroup.mem_center_iff]
  refine forall_congr' fun y ↦ ?_
  rw [pointPushHom_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]

theorem pointPushHom_injective_iff (P : Type*) [Group P] :
    Function.Injective (pointPushHom P) ↔ Subgroup.center P = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, pointPushHom_ker]

/-- The point-pushing image `(pointPushHom P).range` (inner automorphisms) is normal in
$\mathrm{Aut}(P)$. -/
scoped instance instNormalPointPushHomRange (P : Type*) [Group P] :
    (pointPushHom P).range.Normal := by
  refine ⟨fun ψ hψ φ ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := hψ
  exact ⟨φ γ, by ext x; simp [pointPushHom_apply]⟩

theorem pointPushHom_range_normal (P : Type*) [Group P] : (pointPushHom P).range.Normal :=
  inferInstance

/-- Outer automorphism group $\mathrm{Out}(P) = \mathrm{Aut}(P) / \mathrm{Inn}(P)$. -/
abbrev OuterAut (P : Type*) [Group P] : Type _ := MulAut P ⧸ (pointPushHom P).range

/-- Forgetful homomorphism $\mathrm{Aut}(P) \to \mathrm{Out}(P)$. -/
def forgetPointHom (P : Type*) [Group P] : MulAut P →* OuterAut P :=
  QuotientGroup.mk' (pointPushHom P).range

theorem forgetPointHom_surjective (P : Type*) [Group P] :
    Function.Surjective (forgetPointHom P) :=
  QuotientGroup.mk'_surjective _

theorem forgetPointHom_ker (P : Type*) [Group P] :
    (forgetPointHom P).ker = (pointPushHom P).range :=
  QuotientGroup.ker_mk' _

/-- Restriction of the point-pushing map into any subgroup $M \le \mathrm{Aut}(P)$ containing
$\mathrm{Inn}(P)$. -/
def pointPushSubgroupHom (P : Type*) [Group P] (M : Subgroup (MulAut P))
    (hM : (pointPushHom P).range ≤ M) : P →* M :=
  (pointPushHom P).codRestrict M fun γ ↦ hM ⟨γ, rfl⟩

scoped instance instNormalPointPushSubgroupRange (P : Type*) [Group P] (M : Subgroup (MulAut P))
    (hM : (pointPushHom P).range ≤ M) :
    (pointPushSubgroupHom P M hM).range.Normal := by
  refine ⟨fun ψ hψ φ ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := hψ
  exact ⟨φ.1 γ, Subtype.ext (by ext x; simp [pointPushSubgroupHom])⟩

theorem pointPushSubgroupHom_exact (P : Type*) [Group P] (M : Subgroup (MulAut P))
    (hM : (pointPushHom P).range ≤ M) :
    Function.Surjective (QuotientGroup.mk' (pointPushSubgroupHom P M hM).range) ∧
      (QuotientGroup.mk' (pointPushSubgroupHom P M hM).range).ker =
        (pointPushSubgroupHom P M hM).range ∧
      (Function.Injective (pointPushSubgroupHom P M hM) ↔ Subgroup.center P = ⊥) := by
  refine ⟨QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _, ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff]
  have hker : (pointPushSubgroupHom P M hM).ker = (pointPushHom P).ker := by
    ext x; simp [pointPushSubgroupHom]
  rw [hker, pointPushHom_ker]

/-- Every point-pushing inner automorphism acts trivially on $H_1(P; \mathbb{Z}) = P^{\mathrm{ab}}$.
-/
theorem abelianization_map_pointPushHom (P : Type*) [Group P] (γ : P) :
    Group.Abelianization.map (pointPushHom P γ).toMonoidHom =
      MonoidHom.id (Group.Abelianization P) := by
  ext x; simp [pointPushHom_apply]

/-- For $n \ge 2$, the free group $F_n$ has trivial center, matching
$\pi_1(\Sigma_{g,1}) \cong F_{2g}$ ($g \ge 1$). -/
theorem center_freeGroup_fin_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.center (FreeGroup (Fin n)) = ⊥ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact FreeGroup.center_eq_bot_of_nontrivial

/-- Boundary witness ($n \le 1$, i.e. $g = 0$): free groups on at most one generator are abelian,
so the point-pushing map has nontrivial kernel on $F_1$. -/
theorem center_freeGroup_fin_le_one {n : ℕ} (hn : n ≤ 1) :
    Subgroup.center (FreeGroup (Fin n)) = ⊤ := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  exact FreeGroup.center_eq_top_of_subsingleton

/-- **Algebraic Birman point-pushing exact sequence**: for any centerless group $P$ (and
specifically for $\pi_1(\Sigma_{g,1}) \cong F_{2g}$ when $g \ge 1$),
$1 \to P \to \mathrm{Aut}(P) \to \mathrm{Out}(P) \to 1$ is short exact and $P$ acts trivially on
$H_1(P; \mathbb{Z})$. -/
theorem birmanExactSequence_pointPushing_pi1 (P : Type*) [Group P]
    (hcenter : Subgroup.center P = ⊥) :
    (Function.Injective (pointPushHom P) ∧
      (forgetPointHom P).ker = (pointPushHom P).range ∧
      Function.Surjective (forgetPointHom P) ∧
      ∀ γ : P, Group.Abelianization.map (pointPushHom P γ).toMonoidHom =
        MonoidHom.id (Group.Abelianization P)) ∧
    (∀ g : ℕ, 1 ≤ g →
      Function.Injective (pointPushHom (FreeGroup (Fin (2 * g)))) ∧
      (forgetPointHom (FreeGroup (Fin (2 * g)))).ker =
        (pointPushHom (FreeGroup (Fin (2 * g)))).range ∧
      Function.Surjective (forgetPointHom (FreeGroup (Fin (2 * g)))) ∧
      ∀ γ : FreeGroup (Fin (2 * g)),
        Group.Abelianization.map (pointPushHom (FreeGroup (Fin (2 * g))) γ).toMonoidHom =
          MonoidHom.id (Group.Abelianization (FreeGroup (Fin (2 * g))))) := by
  refine ⟨⟨(pointPushHom_injective_iff P).mpr hcenter, forgetPointHom_ker P,
    forgetPointHom_surjective P, abelianization_map_pointPushHom P⟩, fun g hg ↦ ?_⟩
  exact ⟨(pointPushHom_injective_iff _).mpr (center_freeGroup_fin_eq_bot (by omega)),
    forgetPointHom_ker _, forgetPointHom_surjective _,
    abelianization_map_pointPushHom _⟩

end LowDimTopology.MazurTorelliCollar

end
