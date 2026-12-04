module

public import PaperLib.RepresentationTheory.ClassicalGroups.Contragredient
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SpecialLinear
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.LinearAlgebra.SymmetricPower.Lift
import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Tensor.Square
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Exterior-Square Plethysms and Contragredient Separation

Symmetric polynomial plethysm identities for $\mathrm{Sym}^2(\bigwedge^2 V)$ and
$\bigwedge^2(\bigwedge^2 V)$ over any commutative ring, $\mathrm{GL}_m(\mathbb{C})$ and
$\mathrm{SL}_m(\mathbb{C})$ plethysm decompositions for all $m \in \mathbb{N}$, the equivariant
wedge contraction $\mathrm{Sym}^2(\bigwedge^2 M) \to \bigwedge^4 M$ and its Weyl-module kernel,
and contragredient separation for $m \ge 5$ versus self-duality at $m = 4$.

## Main declarations

- **Polynomials**: `PaperLib.ExteriorPlethysm.twoTwoPartition`,
  `PaperLib.ExteriorPlethysm.twoOneOnePartition`, `PaperLib.ExteriorPlethysm.onesFourPartition`,
  `PaperLib.ExteriorPlethysm.schurPoly_twoTwoPartition`,
  `PaperLib.ExteriorPlethysm.schurPoly_twoOneOnePartition`,
  `PaperLib.ExteriorPlethysm.schurPoly_onesFourPartition`,
  `PaperLib.ExteriorPlethysm.esymm_two_sq_sub_two_mul_add`,
  `PaperLib.ExteriorPlethysm.esymm_two_sq_add_eval_sq`,
  `PaperLib.ExteriorPlethysm.esymm_two_sq_sub_eval_sq`.
- **Decompositions**: `PaperLib.ExteriorPlethysm.dualProdEquivProdDual`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_symTwo_extPowerTwo_stdRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_extTwo_extPowerTwo_stdRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_symTwo_extPowerTwo_stdRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_extTwo_extPowerTwo_stdRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_symTwo_extPowerTwo_stdSLRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_extTwo_extPowerTwo_stdSLRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_symTwo_extPowerTwo_stdSLRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_extTwo_extPowerTwo_stdSLRep`,
  `PaperLib.ExteriorPlethysm.detShiftShape_adjointDominantWeight_four`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_weylSLRepOfShape_twoOneOne_adjoint_four`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_extTwo_extPowerTwo_stdSLRep_adjoint_four`.
- **Wedge contraction**: `PaperLib.ExteriorPlethysm.wedge_two_two_comm`,
  `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFour`,
  `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFour_tprod`,
  `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFourIntertwiningMap`,
  `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFour_surjective`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_ker_symTwoWedgeTwoToWedgeFour`,
  `PaperLib.ExteriorPlethysm.isAtom_ker_symTwoWedgeTwoToWedgeFour`,
  `PaperLib.ExteriorPlethysm.isSimpleOrder_ker_symTwoWedgeTwoToWedgeFour`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_ker_symTwoWedgeTwoToWedgeFourSL`,
  `PaperLib.ExteriorPlethysm.isAtom_ker_symTwoWedgeTwoToWedgeFourSL`,
  `PaperLib.ExteriorPlethysm.isSimpleOrder_ker_symTwoWedgeTwoToWedgeFourSL`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_ker_symTwoWedgeTwoToWedgeFour`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_ker_symTwoWedgeTwoToWedgeFourSL`.
- **Separation**: `PaperLib.ExteriorPlethysm.tensorPowerRep_scalar_apply`,
  `PaperLib.ExteriorPlethysm.weylRepOfShape_scalar_apply`,
  `PaperLib.ExteriorPlethysm.weylSLRepOfShape_scalar_apply`,
  `PaperLib.ExteriorPlethysm.dual_weylSLRepOfShape_scalar_apply`,
  `PaperLib.ExteriorPlethysm.not_nonempty_equiv_dual_weylSLRepOfShape_of_not_dvd`,
  `PaperLib.ExteriorPlethysm.not_nonempty_equiv_dual_weylSLRepOfShape_twoTwo`,
  `PaperLib.ExteriorPlethysm.not_nonempty_equiv_dual_extPowerSL_four`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_extPowerSL_four_eight`,
  `PaperLib.ExteriorPlethysm.not_nonempty_equiv_dual_weylSLRepOfShape_twoOneOne`,
  `PaperLib.ExteriorPlethysm.not_nonempty_equiv_dual_symTwo_extPowerTwo_stdSLRep`,
  `PaperLib.ExteriorPlethysm.not_nonempty_equiv_dual_extTwo_extPowerTwo_stdSLRep`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_weylSLRepOfShape_twoTwo_four`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_weylSLRepOfShape_twoOneOne_four`,
  `PaperLib.ExteriorPlethysm.nonempty_equiv_dual_extPowerSL_four_four`,
  `PaperLib.ExteriorPlethysm.finrank_weylModuleOfShape_twoTwo`,
  `PaperLib.ExteriorPlethysm.finrank_weylModuleOfShape_twoOneOne`,
  `PaperLib.ExteriorPlethysm.finrank_weylModuleOfShape_twoTwo_four`,
  `PaperLib.ExteriorPlethysm.finrank_weylModuleOfShape_twoOneOne_four`,
  `PaperLib.ExteriorPlethysm.finrank_weylModuleOfShape_twoTwo_five`,
  `PaperLib.ExteriorPlethysm.finrank_weylModuleOfShape_twoOneOne_five`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics, vol. 129, Springer, 2004, `doi:10.1007/978-1-4612-0979-9`.
* W. Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry*, London
  Mathematical Society Student Texts, vol. 35, Cambridge University Press, 1997,
  `ISBN:978-0-521-56724-4`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics, vol. 203, Springer-Verlag, New York,
  2001, `doi:10.1007/978-1-4757-6804-6`.
-/

public section

open Matrix MvPolynomial TauCeti YoungDiagram
open scoped TensorProduct

namespace PaperLib.ExteriorPlethysm

/-! ### Part 1: Partitions of 4 and Symmetric Polynomial Plethysm Identities -/

section SymmetricPolynomials

/-- The partition $(2, 2)$ of $4$. -/
def twoTwoPartition : _root_.Nat.Partition 4 := _root_.Nat.Partition.ofSums 4 {2, 2} (by decide)

/-- Definitional unfolding of `PaperLib.ExteriorPlethysm.twoTwoPartition`. -/
theorem twoTwoPartition_def :
    twoTwoPartition = _root_.Nat.Partition.ofSums 4 {2, 2} (by decide) := (rfl)

/-- The parts multiset of `PaperLib.ExteriorPlethysm.twoTwoPartition` is $\{2, 2\}$. -/
@[simp, grind =] theorem twoTwoPartition_parts : twoTwoPartition.parts = {2, 2} := by
  simp [twoTwoPartition_def, Multiset.filter_eq_self]

/-- The partition $(2, 1, 1)$ of $4$. -/
def twoOneOnePartition : _root_.Nat.Partition 4 :=
  _root_.Nat.Partition.ofSums 4 {2, 1, 1} (by decide)

/-- Definitional unfolding of `PaperLib.ExteriorPlethysm.twoOneOnePartition`. -/
theorem twoOneOnePartition_def :
    twoOneOnePartition = _root_.Nat.Partition.ofSums 4 {2, 1, 1} (by decide) := (rfl)

/-- The parts multiset of `PaperLib.ExteriorPlethysm.twoOneOnePartition` is $\{2, 1, 1\}$. -/
@[simp, grind =] theorem twoOneOnePartition_parts : twoOneOnePartition.parts = {2, 1, 1} := by
  simp [twoOneOnePartition_def, Multiset.filter_eq_self]

/-- The partition $(1, 1, 1, 1)$ of $4$. -/
def onesFourPartition : _root_.Nat.Partition 4 := Nat.Partition.ones 4

/-- Definitional unfolding of `PaperLib.ExteriorPlethysm.onesFourPartition`. -/
theorem onesFourPartition_def : onesFourPartition = Nat.Partition.ones 4 := (rfl)

/-- The parts multiset of `PaperLib.ExteriorPlethysm.onesFourPartition` is $\{1, 1, 1, 1\}$. -/
@[simp, grind =] theorem onesFourPartition_parts :
    onesFourPartition.parts = Multiset.replicate 4 1 := Nat.Partition.ones_parts 4

/-- Column lengths of the Young diagram $(2, 2)$. -/
theorem colLen_ofPartition_twoTwoPartition (j : ℕ) :
    (ofPartition twoTwoPartition).colLen j = if j < 2 then 2 else 0 := by
  rw [colLen_ofPartition, twoTwoPartition_parts]; rcases lt_or_ge j 2 with hj | hj
  · rw [ite_eq_left hj]; interval_cases j <;> decide
  · rw [ite_eq_right (not_lt.mpr hj), Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro a ha; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega

/-- The Young diagram $(2, 2)$ has $2$ rows. -/
theorem colLen_zero_ofPartition_twoTwoPartition :
    (ofPartition twoTwoPartition).colLen 0 = 2 := by rw [colLen_ofPartition_twoTwoPartition]; decide

/-- Row lengths of the Young diagram $(2, 2)$. -/
theorem rowLen_ofPartition_twoTwoPartition (i : ℕ) :
    (ofPartition twoTwoPartition).rowLen i = if i < 2 then 2 else 0 := by
  have hsort : (twoTwoPartition.parts.sort (· ≥ ·)) = [2, 2] := by
    rw [twoTwoPartition_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  rw [rowLen_ofPartition, hsort]; rcases lt_or_ge i 2 with hi | hi
  · rw [ite_eq_left hi]; interval_cases i <;> rfl
  · rw [ite_eq_right (not_lt.mpr hi), List.getD_eq_default _ _ (by simpa using hi)]

/-- Column lengths of the Young diagram $(2, 1, 1)$. -/
theorem colLen_ofPartition_twoOneOnePartition (j : ℕ) :
    (ofPartition twoOneOnePartition).colLen j = if j = 0 then 3 else if j = 1 then 1 else 0 := by
  rw [colLen_ofPartition, twoOneOnePartition_parts]; rcases lt_or_ge j 2 with hj | hj
  · interval_cases j <;> decide
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Multiset.card_eq_zero,
      Multiset.filter_eq_nil]
    intro a ha; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega

/-- The Young diagram $(2, 1, 1)$ has $3$ rows. -/
theorem colLen_zero_ofPartition_twoOneOnePartition :
    (ofPartition twoOneOnePartition).colLen 0 = 3 := by
  rw [colLen_ofPartition_twoOneOnePartition]; decide

/-- Row lengths of the Young diagram $(2, 1, 1)$. -/
theorem rowLen_ofPartition_twoOneOnePartition (i : ℕ) :
    (ofPartition twoOneOnePartition).rowLen i =
      if i = 0 then 2 else if i = 1 ∨ i = 2 then 1 else 0 := by
  have hsort : (twoOneOnePartition.parts.sort (· ≥ ·)) = [2, 1, 1] := by
    rw [twoOneOnePartition_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  rw [rowLen_ofPartition, hsort]; rcases lt_or_ge i 3 with hi | hi
  · interval_cases i <;> rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      List.getD_eq_default _ _ (by simpa using hi)]

/-- The Young diagram $(1, 1, 1, 1)$ has $4$ rows. -/
theorem colLen_zero_ofPartition_onesFourPartition :
    (ofPartition onesFourPartition).colLen 0 = 4 := by
  rw [colLen_ofPartition, onesFourPartition_parts, Multiset.filter_eq_self.mpr (fun a ha ↦ by
      rw [Multiset.mem_replicate] at ha; omega), Multiset.card_replicate]

/-- Row lengths of the Young diagram $(1, 1, 1, 1)$. -/
theorem rowLen_ofPartition_onesFourPartition (i : ℕ) :
    (ofPartition onesFourPartition).rowLen i = if i < 4 then 1 else 0 := by
  have hrep : Multiset.replicate 4 1 = 1 ::ₘ 1 ::ₘ 1 ::ₘ {1} := rfl
  have hsort : (onesFourPartition.parts.sort (· ≥ ·)) = [1, 1, 1, 1] := by
    rw [onesFourPartition_parts, hrep, Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  rw [rowLen_ofPartition, hsort]; rcases lt_or_ge i 4 with hi | hi
  · rw [ite_eq_left hi]; interval_cases i <;> rfl
  · rw [ite_eq_right (not_lt.mpr hi), List.getD_eq_default _ _ (by simpa using hi)]

/-- **Dual Jacobi--Trudi formula for $(2, 2)$**: $s_{(2,2)} = e_2^2 - e_1 e_3$. -/
theorem schurPoly_twoTwoPartition (m : ℕ) (R : Type*) [CommRing R] :
    schurPoly (Fin m) R twoTwoPartition = esymm (Fin m) R 2 ^ 2 - esymm (Fin m) R 1 *
      esymm (Fin m) R 3 := by
  rw [_root_.Nat.Partition.schurPoly_eq_det_esymmInt twoTwoPartition
      (by rw [rowLen_ofPartition_twoTwoPartition]), Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, colLen_ofPartition_twoTwoPartition]
  norm_num; ring

/-- **Dual Jacobi--Trudi formula for $(2, 1, 1)$**: $s_{(2,1,1)} = e_3 e_1 - e_4$. -/
theorem schurPoly_twoOneOnePartition (m : ℕ) (R : Type*) [CommRing R] :
    schurPoly (Fin m) R twoOneOnePartition = esymm (Fin m) R 3 * esymm (Fin m) R 1 -
      esymm (Fin m) R 4 := by
  rw [_root_.Nat.Partition.schurPoly_eq_det_esymmInt twoOneOnePartition
      (by rw [rowLen_ofPartition_twoOneOnePartition]), Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, colLen_ofPartition_twoOneOnePartition]
  norm_num

/-- **Dual Jacobi--Trudi formula for $(1^4)$**: $s_{(1,1,1,1)} = e_4$. -/
theorem schurPoly_onesFourPartition (m : ℕ) (R : Type*) [CommRing R] :
    schurPoly (Fin m) R onesFourPartition = esymm (Fin m) R 4 := schurPoly_ones 4

private theorem multiset_esymm_two_sq_sub_two_mul_add {A : Type*} [CommRing A] (s : Multiset A) :
    s.esymm 2 ^ 2 - 2 * s.esymm 1 * s.esymm 3 + 2 * s.esymm 4 = (s.map (· ^ 2)).esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.esymm_of_card_lt (by simp : (0 : Multiset A).card < 1),
      Multiset.esymm_of_card_lt (by simp : (0 : Multiset A).card < 2),
      Multiset.esymm_of_card_lt (by simp : (0 : Multiset A).card < 3),
      Multiset.esymm_of_card_lt (by simp : (0 : Multiset A).card < 4)]; ring
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.esymm_cons a s 0, Multiset.esymm_cons a s 1,
      Multiset.esymm_cons a s 2, Multiset.esymm_cons a s 3,
      Multiset.esymm_cons (a ^ 2) (s.map (· ^ 2)) 1, Multiset.esymm_zero,
      Multiset.esymm_one (s.map (· ^ 2)), Multiset.sum_map_pow_two_eq_esymm, ← ih]; ring

/-- **Fundamental quadratic plethysm identity for $e_2$**:
$e_2(x)^2 - 2 e_1(x) e_3(x) + 2 e_4(x) = e_2(x_0^2, \dots, x_{m-1}^2)$. -/
theorem esymm_two_sq_sub_two_mul_add (m : ℕ) (R : Type*) [CommRing R] :
    esymm (Fin m) R 2 ^ 2 - 2 * esymm (Fin m) R 1 * esymm (Fin m) R 3 + 2 * esymm (Fin m) R 4 =
      aeval (fun i ↦ (X i : MvPolynomial (Fin m) R) ^ 2) (esymm (Fin m) R 2) := by
  have hm := multiset_esymm_two_sq_sub_two_mul_add
    (Finset.univ.val.map (X (R := R) : Fin m → MvPolynomial (Fin m) R))
  have hes (k : ℕ) : (Finset.univ.val.map (X (R := R) : Fin m → MvPolynomial (Fin m) R)).esymm k =
      esymm (Fin m) R k := (congrFun (esymm_eq_multiset_esymm (Fin m) R) k).symm
  rw [hes 1, hes 2, hes 3, hes 4, Multiset.map_map] at hm
  refine hm.trans ?_; rw [aeval_esymm_eq_multiset_esymm]; rfl

/-- **Doubled character identity for $\mathrm{Sym}^2(\bigwedge^2)$**:
$e_2(x)^2 + e_2(x^2) = 2 (s_{(2,2)}(x) + s_{(1^4)}(x))$. -/
theorem esymm_two_sq_add_eval_sq (m : ℕ) (R : Type*) [CommRing R] :
    esymm (Fin m) R 2 ^ 2 +
      aeval (fun i ↦ (X i : MvPolynomial (Fin m) R) ^ 2) (esymm (Fin m) R 2) =
      2 * (schurPoly (Fin m) R twoTwoPartition + schurPoly (Fin m) R onesFourPartition) := by
  rw [← esymm_two_sq_sub_two_mul_add, schurPoly_twoTwoPartition, schurPoly_onesFourPartition]; ring

/-- **Doubled character identity for $\bigwedge^2(\bigwedge^2)$**:
$e_2(x)^2 - e_2(x^2) = 2 s_{(2,1,1)}(x)$. -/
theorem esymm_two_sq_sub_eval_sq (m : ℕ) (R : Type*) [CommRing R] :
    esymm (Fin m) R 2 ^ 2 -
      aeval (fun i ↦ (X i : MvPolynomial (Fin m) R) ^ 2) (esymm (Fin m) R 2) =
      2 * schurPoly (Fin m) R twoOneOnePartition := by
  rw [← esymm_two_sq_sub_two_mul_add, schurPoly_twoOneOnePartition]; ring

end SymmetricPolynomials

/-! ### Part 2: `GL_m(ℂ)` and `SL_m(ℂ)` Plethysm Decompositions -/

section PlethysmDecompositions

private theorem eval_aeval_sq {σ R : Type*} [CommRing R] (f : σ → R) (p : MvPolynomial σ R) :
    eval f (aeval (fun i ↦ (X i : MvPolynomial σ R) ^ 2) p) = eval (fun i ↦ f i ^ 2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, MvPolynomial.algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_pow, eval_X, hp]

private theorem char_extPowerTwo_diagGL_sq (m : ℕ) (t : Fin m → ℂˣ) :
    (extPowerRep ℂ m 2).character (diagGL t * diagGL t) =
      eval (fun i ↦ (t i : ℂ))
        (aeval (fun i ↦ (X i : MvPolynomial (Fin m) ℂ) ^ 2) (esymm (Fin m) ℂ 2)) := by
  have hmul : diagGL t * diagGL t = diagGL (fun i ↦ t i ^ 2) := by
    rw [← map_mul]; congr 1; ext i; simp [pow_two]
  rw [hmul, char_extPowerRep_diagonal, eval_aeval_sq]; congr 1

/-- Natural equivalence $(\rho \times \sigma)^\vee \simeq \rho^\vee \times \sigma^\vee$. -/
noncomputable def dualProdEquivProdDual {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) :
    (ρ.prod σ).dual.Equiv (ρ.dual.prod σ.dual) :=
  Representation.Equiv.mk (Module.dualProdDualEquivDual R V W).symm fun g ↦
    LinearMap.ext fun φ ↦ Prod.ext
      (LinearMap.ext fun v ↦ by
        simp [Module.dualProdDualEquivDual, Representation.dual_apply, Module.Dual.transpose_apply])
      (LinearMap.ext fun w ↦ by
        simp [Module.dualProdDualEquivDual, Representation.dual_apply, Module.Dual.transpose_apply])

/-- The underlying linear equivalence of `PaperLib.ExteriorPlethysm.dualProdEquivProdDual`. -/
@[simp] theorem dualProdEquivProdDual_toLinearEquiv {R G V W : Type*} [CommRing R] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) :
    (dualProdEquivProdDual ρ σ).toLinearEquiv = (Module.dualProdDualEquivDual R V W).symm := (rfl)

private noncomputable def prodEquiv {R G V₁ V₂ W₁ W₂ : Type*} [CommRing R] [Monoid G]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    {ρ₁ : Representation R G V₁} {σ₁ : Representation R G W₁}
    {ρ₂ : Representation R G V₂} {σ₂ : Representation R G W₂}
    (e₁ : ρ₁.Equiv σ₁) (e₂ : ρ₂.Equiv σ₂) : (ρ₁.prod ρ₂).Equiv (σ₁.prod σ₂) :=
  Representation.Equiv.mk (LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv) fun g ↦
    LinearMap.ext fun ⟨v, w⟩ ↦ Prod.ext (LinearMap.congr_fun (e₁.isIntertwining' g) v)
      (LinearMap.congr_fun (e₂.isIntertwining' g) w)

private noncomputable def prodCompEquiv {R H G V W : Type*} [CommRing R] [Monoid H] [Monoid G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) (f : H →* G) :
    Representation.Equiv ((ρ.prod σ).comp f) (Representation.prod (ρ.comp f) (σ.comp f)) :=
  Representation.Equiv.mk (LinearEquiv.refl R (V × W)) fun _ ↦
    LinearMap.ext fun _ ↦ Prod.ext rfl rfl

private noncomputable def dualCompEquiv {R H G V : Type*} [CommRing R] [Group H] [Group G]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (f : H →* G) :
    Representation.Equiv (Representation.dual (ρ.comp f)) (ρ.dual.comp f) :=
  Representation.Equiv.mk (LinearEquiv.refl R (Module.Dual R V)) fun _ ↦
    LinearMap.ext fun _ ↦ by simp [Representation.dual_comp]

private noncomputable def weylRepOfShapeCompToGLEquiv (m : ℕ) (μ : YoungDiagram) :
    Representation.Equiv ((weylRepOfShape ℂ m μ).comp Matrix.SpecialLinearGroup.toGL)
      (weylSLRepOfShape ℂ m μ) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun _ ↦
    LinearMap.ext fun _ ↦ by simp [weylSLRepOfShape_apply]

private noncomputable def rationalWeylRepCompToGLEquiv (m : ℕ) (l : DominantWeight m) :
    Representation.Equiv ((rationalWeylRep ℂ m l).comp Matrix.SpecialLinearGroup.toGL)
      (rationalWeylSLRep ℂ m l) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun _ ↦ LinearMap.ext fun _ ↦ by simp

private noncomputable def weylSLRepOfShapeOnesFourEquivExtPowerSLFour (m : ℕ) :
    Representation.Equiv (weylSLRepOfShape ℂ m (ofPartition onesFourPartition))
      ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL) := by
  have hrow : (ofPartition onesFourPartition).rowLen 0 ≤ 1 := by
    rw [rowLen_ofPartition_onesFourPartition]; decide
  have h1 := (weylRepOfShapeEquivExtPowerRep ℂ m (ofPartition onesFourPartition) hrow).res
    Matrix.SpecialLinearGroup.toGL
  refine (weylRepOfShapeCompToGLEquiv m _).symm.trans (h1.trans ?_)
  rw [card_ofPartition]; exact Representation.Equiv.refl _

/-- **$\mathrm{GL}_m(\mathbb{C})$ decomposition of $\mathrm{Sym}^2(\bigwedge^2 \mathbb{C}^m)$**:
$\mathrm{Sym}^2(\bigwedge^2 \mathbb{C}^m) \cong \mathbb{S}^{(2,2)}(\mathbb{C}^m) \oplus
\bigwedge^4 \mathbb{C}^m$ for all $m \in \mathbb{N}$. -/
theorem nonempty_equiv_symTwo_extPowerTwo_stdRep (m : ℕ) :
    Nonempty (((extPowerRep ℂ m 2).symmetricPower 2).Equiv
      ((weylRepOfShape ℂ m (ofPartition twoTwoPartition)).prod (extPowerRep ℂ m 4))) := by
  let _ : AddCommGroup (Sym[ℂ]^2 (⋀[ℂ]^2 (Fin m → ℂ))) := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule :=
    inferInstance
  let _ : AddCommGroup (⋀[ℂ]^4 (Fin m → ℂ)) := inferInstance
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := Sym[ℂ]^2 (⋀[ℂ]^2 (Fin m → ℂ)))
    (W' := (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule × ⋀[ℂ]^4 (Fin m → ℂ))
    ((isPolynomialRep_extPowerRep m 2).symmetricPower 2).isRationalRep
    ((isPolynomialRep_weylRepOfShape m _).isRationalRep.prod
      (isPolynomialRep_extPowerRep m 4).isRationalRep) fun t ↦ ?_
  have h1 : Module.Finite ℂ (⋀[ℂ]^2 (Fin m → ℂ)) := (isPolynomialRep_extPowerRep m 2).finite
  have h2 : Module.Finite ℂ (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m _).finite
  have h3 : Module.Finite ℂ (⋀[ℂ]^4 (Fin m → ℂ)) := (isPolynomialRep_extPowerRep m 4).finite
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
  rw [Representation.two_mul_char_symmetricSquare, char_extPowerRep_diagonal,
    char_extPowerTwo_diagGL_sq, ← eval_pow, ← eval_add, esymm_two_sq_add_eval_sq,
    Representation.char_prod, char_weylRepOfShape_ofPartition_diagonal,
    char_extPowerRep_diagonal, ← schurPoly_onesFourPartition, eval_mul, eval_ofNat, eval_add]

/-- **$\mathrm{GL}_m(\mathbb{C})$ decomposition of $\bigwedge^2(\bigwedge^2 \mathbb{C}^m)$**:
$\bigwedge^2(\bigwedge^2 \mathbb{C}^m) \cong \mathbb{S}^{(2,1,1)}(\mathbb{C}^m)$ for all $m$. -/
theorem nonempty_equiv_extTwo_extPowerTwo_stdRep (m : ℕ) :
    Nonempty (((extPowerRep ℂ m 2).exteriorPower 2).Equiv
      (weylRepOfShape ℂ m (ofPartition twoOneOnePartition))) := by
  let _ : AddCommGroup (weylModuleOfShape ℂ m (ofPartition twoOneOnePartition)).toSubmodule :=
    inferInstance
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := ⋀[ℂ]^2 (⋀[ℂ]^2 (Fin m → ℂ)))
    (W' := (weylModuleOfShape ℂ m (ofPartition twoOneOnePartition)).toSubmodule)
    ((isPolynomialRep_extPowerRep m 2).exteriorPower 2).isRationalRep
    (isPolynomialRep_weylRepOfShape m _).isRationalRep fun t ↦ ?_
  have h1 : Module.Finite ℂ (⋀[ℂ]^2 (Fin m → ℂ)) := (isPolynomialRep_extPowerRep m 2).finite
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
  rw [Representation.two_mul_char_exteriorSquare, char_extPowerRep_diagonal,
    char_extPowerTwo_diagGL_sq, ← eval_pow, ← eval_sub, esymm_two_sq_sub_eval_sq,
    char_weylRepOfShape_ofPartition_diagonal, eval_mul, eval_ofNat]

/-- Dual $\mathrm{GL}_m(\mathbb{C})$ decomposition of
$(\mathrm{Sym}^2(\bigwedge^2 \mathbb{C}^m))^\vee$. -/
theorem nonempty_equiv_dual_symTwo_extPowerTwo_stdRep (m : ℕ) :
    Nonempty (((extPowerRep ℂ m 2).symmetricPower 2).dual.Equiv
      ((weylRepOfShape ℂ m (ofPartition twoTwoPartition)).dual.prod (extPowerRep ℂ m 4).dual)) := by
  obtain ⟨e⟩ := nonempty_equiv_symTwo_extPowerTwo_stdRep m
  exact ⟨e.dual.trans (dualProdEquivProdDual _ _)⟩

/-- Dual $\mathrm{GL}_m(\mathbb{C})$ decomposition of
$(\bigwedge^2(\bigwedge^2 \mathbb{C}^m))^\vee$. -/
theorem nonempty_equiv_dual_extTwo_extPowerTwo_stdRep (m : ℕ) :
    Nonempty (((extPowerRep ℂ m 2).exteriorPower 2).dual.Equiv
      (weylRepOfShape ℂ m (ofPartition twoOneOnePartition)).dual) := by
  obtain ⟨e⟩ := nonempty_equiv_extTwo_extPowerTwo_stdRep m; exact ⟨e.dual⟩

/-- **$\mathrm{SL}_m(\mathbb{C})$ decomposition of $\mathrm{Sym}^2(\bigwedge^2 \mathbb{C}^m)$**. -/
theorem nonempty_equiv_symTwo_extPowerTwo_stdSLRep (m : ℕ) :
    Nonempty (Representation.Equiv
      (((extPowerRep ℂ m 2).symmetricPower 2).comp Matrix.SpecialLinearGroup.toGL)
      (Representation.prod (weylSLRepOfShape ℂ m (ofPartition twoTwoPartition))
        ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL))) := by
  obtain ⟨e⟩ := nonempty_equiv_symTwo_extPowerTwo_stdRep m
  exact ⟨((e.res Matrix.SpecialLinearGroup.toGL).trans
    (prodCompEquiv _ _ Matrix.SpecialLinearGroup.toGL)).trans
      (prodEquiv (weylRepOfShapeCompToGLEquiv m _) (Representation.Equiv.refl _))⟩

/-- **$\mathrm{SL}_m(\mathbb{C})$ decomposition of $\bigwedge^2(\bigwedge^2 \mathbb{C}^m)$**. -/
theorem nonempty_equiv_extTwo_extPowerTwo_stdSLRep (m : ℕ) :
    Nonempty (Representation.Equiv
      (((extPowerRep ℂ m 2).exteriorPower 2).comp Matrix.SpecialLinearGroup.toGL)
      (weylSLRepOfShape ℂ m (ofPartition twoOneOnePartition))) := by
  obtain ⟨e⟩ := nonempty_equiv_extTwo_extPowerTwo_stdRep m
  exact ⟨(e.res Matrix.SpecialLinearGroup.toGL).trans (weylRepOfShapeCompToGLEquiv m _)⟩

/-- Dual $\mathrm{SL}_m(\mathbb{C})$ decomposition of
$(\mathrm{Sym}^2(\bigwedge^2 \mathbb{C}^m))^\vee$. -/
theorem nonempty_equiv_dual_symTwo_extPowerTwo_stdSLRep (m : ℕ) :
    Nonempty (Representation.Equiv
      (Representation.dual
        (((extPowerRep ℂ m 2).symmetricPower 2).comp Matrix.SpecialLinearGroup.toGL))
      (Representation.prod (weylSLRepOfShape ℂ m (ofPartition twoTwoPartition)).dual
        (Representation.dual ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL)))) := by
  obtain ⟨e⟩ := nonempty_equiv_symTwo_extPowerTwo_stdSLRep m
  exact ⟨e.dual.trans (dualProdEquivProdDual _ _)⟩

/-- Dual $\mathrm{SL}_m(\mathbb{C})$ decomposition of
$(\bigwedge^2(\bigwedge^2 \mathbb{C}^m))^\vee$. -/
theorem nonempty_equiv_dual_extTwo_extPowerTwo_stdSLRep (m : ℕ) :
    Nonempty (Representation.Equiv
      (Representation.dual
        (((extPowerRep ℂ m 2).exteriorPower 2).comp Matrix.SpecialLinearGroup.toGL))
      (weylSLRepOfShape ℂ m (ofPartition twoOneOnePartition)).dual) := by
  obtain ⟨e⟩ := nonempty_equiv_extTwo_extPowerTwo_stdSLRep m; exact ⟨e.dual⟩

/-- The polynomial part of the $\mathfrak{sl}_4$ adjoint weight $(1, 0, 0, -1)$ is $(2, 1, 1)$. -/
@[simp] theorem detShiftShape_adjointDominantWeight_four :
    (adjointDominantWeight 4 (by omega)).detShiftShape = ofPartition twoOneOnePartition := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_ofPartition_twoOneOnePartition]
  by_cases hi : i < 4
  · have h := DominantWeight.rowLen_detShiftShape (adjointDominantWeight 4 (by omega)) ⟨i, hi⟩
    rw [detShift_adjointDominantWeight, adjointDominantWeight_apply] at h
    rw [h]; interval_cases i <;> simp
  · rw [DominantWeight.rowLen_detShiftShape_eq_zero_of_le _ (not_lt.mp hi),
      ite_eq_right (by omega), ite_eq_right (by omega)]

/-- At $m = 4$, $\mathbb{S}^{(2,1,1)}(\mathbb{C}^4)$ over $\mathrm{SL}_4(\mathbb{C})$
coincides with the irreducible adjoint representation $V_{(1,0,0,-1)}(\mathbb{C})$. -/
theorem nonempty_equiv_weylSLRepOfShape_twoOneOne_adjoint_four :
    Nonempty ((weylSLRepOfShape ℂ 4 (ofPartition twoOneOnePartition)).Equiv
      (rationalWeylSLRep ℂ 4 (adjointDominantWeight 4 (by omega)))) := by
  rw [rationalWeylSLRep_eq_weylSLRepOfShape, detShiftShape_adjointDominantWeight_four]
  exact ⟨Representation.Equiv.refl _⟩

/-- At $m = 4$, $\bigwedge^2(\bigwedge^2 \mathbb{C}^4)$ is equivalent as an
$\mathrm{SL}_4(\mathbb{C})$-representation to $V_{(1,0,0,-1)}(\mathbb{C})$. -/
theorem nonempty_equiv_extTwo_extPowerTwo_stdSLRep_adjoint_four :
    Nonempty (Representation.Equiv
      (((extPowerRep ℂ 4 2).exteriorPower 2).comp Matrix.SpecialLinearGroup.toGL)
      (rationalWeylSLRep ℂ 4 (adjointDominantWeight 4 (by omega)))) := by
  obtain ⟨e₁⟩ := nonempty_equiv_extTwo_extPowerTwo_stdSLRep 4
  obtain ⟨e₂⟩ := nonempty_equiv_weylSLRepOfShape_twoOneOne_adjoint_four; exact ⟨e₁.trans e₂⟩

end PlethysmDecompositions

/-! ### Part 3: Equivariant Wedge Contraction and Its Kernel -/

section WedgeContraction

/-- Symmetry of the $(2, 2)$ wedge product on bivectors over any commutative ring. -/
theorem wedge_two_two_comm {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β : ⋀[R]^2 M) : exteriorPower.wedge R M 2 2 α β = exteriorPower.wedge R M 2 2 β α := by
  have h1 (u v : Fin 2 → M) : exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 u)
      (exteriorPower.ιMulti R 2 v) = exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 v)
      (exteriorPower.ιMulti R 2 u) := by
    apply Subtype.ext; rw [exteriorPower.coe_wedge, exteriorPower.coe_wedge,
      exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]; norm_num
  have hlin (v : Fin 2 → M) : (exteriorPower.wedge R M 2 2).flip (exteriorPower.ιMulti R 2 v) =
      exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 v) :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦ h1 u v)
  have hβ : (exteriorPower.wedge R M 2 2).flip α = exteriorPower.wedge R M 2 2 α :=
    exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦
      (LinearMap.congr_fun (hlin v) α).symm)
  exact (LinearMap.congr_fun hβ β).symm

/-- **Wedge contraction** $\mathrm{Sym}^2(\bigwedge^2 M) \to \bigwedge^4 M$, sending
$(u_1 \wedge u_2) \cdot (v_1 \wedge v_2) \mapsto u_1 \wedge u_2 \wedge v_1 \wedge v_2$. -/
noncomputable def symTwoWedgeTwoToWedgeFour (R : Type) (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] : Sym[R]^2 (⋀[R]^2 M) →ₗ[R] ⋀[R]^4 M :=
  SymmetricPower.lift
    { toFun := fun v ↦ exteriorPower.wedge R M 2 2 (v 0) (v 1)
      map_update_add' := fun v i x y ↦ by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
            map_add, LinearMap.add_apply]
        · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one, map_add]
      map_update_smul' := fun v i r x ↦ by
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
            map_smul, LinearMap.smul_apply, RingHom.id_apply]
        · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one, map_smul,
            RingHom.id_apply] }
    (fun e ↦ by
      apply MultilinearMap.ext; intro v
      change exteriorPower.wedge R M 2 2 (v (e 0)) (v (e 1)) =
        exteriorPower.wedge R M 2 2 (v 0) (v 1)
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      match h0 : e 0, h1 : e 1 with
      | 0, 0 => exact absurd (h0.trans h1.symm) h01 | 0, 1 => rfl
      | 1, 0 => exact wedge_two_two_comm _ _ | 1, 1 => exact absurd (h0.trans h1.symm) h01)

/-- Evaluation of `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFour` on a pure symmetric square
of bivectors. -/
@[simp] theorem symTwoWedgeTwoToWedgeFour_tprod (R : Type) (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (α β : ⋀[R]^2 M) :
    symTwoWedgeTwoToWedgeFour R M (⨂ₛ[R] i, ![α, β] i) = exteriorPower.wedge R M 2 2 α β := by
  rw [symTwoWedgeTwoToWedgeFour, SymmetricPower.lift_tprod]; rfl

/-- Evaluation of `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFour` on an arbitrary pair of
bivectors. -/
theorem symTwoWedgeTwoToWedgeFour_tprod_apply (R : Type) (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (v : Fin 2 → ⋀[R]^2 M) :
    symTwoWedgeTwoToWedgeFour R M (⨂ₛ[R] i, v i) = exteriorPower.wedge R M 2 2 (v 0) (v 1) := by
  rw [symTwoWedgeTwoToWedgeFour, SymmetricPower.lift_tprod]; rfl

/-- Equivariant wedge contraction as an `IntertwiningMap`. -/
noncomputable def symTwoWedgeTwoToWedgeFourIntertwiningMap {R : Type} {G M : Type*}
    [CommRing R] [Monoid G] [AddCommGroup M] [Module R M] (ρ : Representation R G M) :
    Representation.IntertwiningMap ((ρ.exteriorPower 2).symmetricPower 2) (ρ.exteriorPower 4) where
  toLinearMap := symTwoWedgeTwoToWedgeFour R M
  isIntertwining' g := SymmetricPower.ext fun v ↦ by
    simp only [LinearMap.comp_apply, Representation.symmetricPower_apply,
      SymmetricPower.map_tprod, Representation.exteriorPower_apply,
      symTwoWedgeTwoToWedgeFour_tprod_apply]
    exact exteriorPower.wedge_map_apply (ρ g) (v 0) (v 1)

/-- The underlying linear map of
`PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFourIntertwiningMap`. -/
@[simp] theorem symTwoWedgeTwoToWedgeFourIntertwiningMap_toLinearMap {R : Type} {G M : Type*}
    [CommRing R] [Monoid G] [AddCommGroup M] [Module R M] (ρ : Representation R G M) :
    (symTwoWedgeTwoToWedgeFourIntertwiningMap ρ).toLinearMap =
      symTwoWedgeTwoToWedgeFour R M := (rfl)

/-- Function coercion of `PaperLib.ExteriorPlethysm.symTwoWedgeTwoToWedgeFourIntertwiningMap`. -/
@[simp] theorem coe_symTwoWedgeTwoToWedgeFourIntertwiningMap {R : Type} {G M : Type*}
    [CommRing R] [Monoid G] [AddCommGroup M] [Module R M] (ρ : Representation R G M) :
    ⇑(symTwoWedgeTwoToWedgeFourIntertwiningMap ρ) = symTwoWedgeTwoToWedgeFour R M := (rfl)

/-- **Surjectivity of wedge contraction**: $\mathrm{Sym}^2(\bigwedge^2 M) \to \bigwedge^4 M$
is surjective over any commutative ring $R$ and any $R$-module $M$. -/
theorem symTwoWedgeTwoToWedgeFour_surjective (R : Type) (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] : Function.Surjective (symTwoWedgeTwoToWedgeFour R M) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← exteriorPower.ιMulti_span R 4 M, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  let u₀ : Fin 2 → M := ![v 0, v 1]; let u₁ : Fin 2 → M := ![v 2, v 3]
  have happ : Fin.append u₀ u₁ = v := by ext i; fin_cases i <;> rfl
  refine ⟨⨂ₛ[R] i, ![exteriorPower.ιMulti R 2 u₀, exteriorPower.ιMulti R 2 u₁] i, ?_⟩
  rw [symTwoWedgeTwoToWedgeFour_tprod, exteriorPower.wedge_ιMulti, happ]

private theorem isRationalRep_subrepresentation {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin m) ℂ) W} (hρ : IsRationalRep ρ)
    (K : Subrepresentation ρ) : IsRationalRep K.toRepresentation := by
  have hfin : Module.Finite ℂ W := hρ.finite
  have hfinK : Module.Finite ℂ K.toSubmodule := inferInstance
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f u ↦ ?_
  obtain ⟨F, hF⟩ := f.exists_extend
  rw [show (fun g ↦ f (K.toRepresentation g u)) = fun g ↦ F (ρ g (u : W)) from
    funext fun g ↦ (LinearMap.congr_fun hF (K.toRepresentation g u)).symm]
  exact hρ.dual_apply_mem_rationalFunctions F u

/-- **The kernel of wedge contraction over $\mathrm{GL}_m(\mathbb{C})$ is $\mathbb{S}^{(2,2)}$**. -/
theorem nonempty_equiv_ker_symTwoWedgeTwoToWedgeFour (m : ℕ) :
    Nonempty ((symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).ker.toRepresentation.Equiv
      (weylRepOfShape ℂ m (ofPartition twoTwoPartition))) := by
  let _ : AddCommGroup (Sym[ℂ]^2 (⋀[ℂ]^2 (Fin m → ℂ))) := inferInstance
  let φ := symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)
  let ρ := (extPowerRep ℂ m 2).symmetricPower 2; let τ := extPowerRep ℂ m 4
  let μ := ofPartition twoTwoPartition; let K := φ.ker
  have hρ : IsRationalRep ρ := ((isPolynomialRep_extPowerRep m 2).symmetricPower 2).isRationalRep
  have hKrat : IsRationalRep K.toRepresentation :=
    isRationalRep_subrepresentation (W := Sym[ℂ]^2 (⋀[ℂ]^2 (Fin m → ℂ))) hρ K
  have hweyl : IsRationalRep (weylRepOfShape ℂ m μ) :=
    (isPolynomialRep_weylRepOfShape m μ).isRationalRep
  obtain ⟨C, hKC⟩ := hρ.isSemisimpleRepresentation.exists_isCompl K
  have hcomp : Nonempty (C.toRepresentation.Equiv τ) := by
    let ψ : Representation.IntertwiningMap C.toRepresentation τ := φ.comp C.subtype
    have hdisj : Disjoint K.toSubmodule C.toSubmodule :=
      (Subrepresentation.isCompl_toSubmodule.mpr hKC).disjoint
    have hcodisj : K.toSubmodule ⊔ C.toSubmodule = ⊤ :=
      (Subrepresentation.isCompl_toSubmodule.mpr hKC).codisjoint.eq_top
    refine ⟨ψ.ofBijective ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ?_⟩⟩
    · have hc : ψ (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      simp only [ψ, Representation.IntertwiningMap.comp_apply, Subrepresentation.coe_subtype] at hc
      exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp hdisj _
        (LinearMap.mem_ker.mpr hc) (c₁ - c₂).2))
    · obtain ⟨x, rfl⟩ := symTwoWedgeTwoToWedgeFour_surjective ℂ (Fin m → ℂ) y
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp (hcodisj ▸ Submodule.mem_top :
        x ∈ K.toSubmodule ⊔ C.toSubmodule)
      refine ⟨⟨c, hc⟩, ?_⟩; have hk0 : φ k = 0 := hk
      rw [show ψ ⟨c, hc⟩ = φ c from by
        simp only [ψ, Representation.IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]]
      change φ c = φ (k + c); rw [map_add, hk0, zero_add]
  obtain ⟨eC⟩ := hcomp; obtain ⟨eProd⟩ := nonempty_equiv_symTwo_extPowerTwo_stdRep m
  have hfinρ : Module.Finite ℂ (Sym[ℂ]^2 (⋀[ℂ]^2 (Fin m → ℂ))) := hρ.finite
  have hfinK : Module.Finite ℂ K.toSubmodule := inferInstance
  have hfinC : Module.Finite ℂ C.toSubmodule := inferInstance
  have hfinτ : Module.Finite ℂ (⋀[ℂ]^4 (Fin m → ℂ)) := (isPolynomialRep_extPowerRep m 4).finite
  have hfinW : Module.Finite ℂ (weylModuleOfShape ℂ m μ).toSubmodule := hweyl.finite
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := K.toSubmodule) (W' := (weylModuleOfShape ℂ m μ).toSubmodule) hKrat hweyl fun t ↦ ?_
  have hchar1 : ρ.character (diagGL t) =
      K.toRepresentation.character (diagGL t) + τ.character (diagGL t) := by
    have hs := congrFun (Subrepresentation.char_add_eq_of_isCompl hKC) (diagGL t)
    rw [Pi.add_apply, Representation.char_iso eC] at hs; exact hs.symm
  have hchar2 : ρ.character (diagGL t) =
      (weylRepOfShape ℂ m μ).character (diagGL t) + τ.character (diagGL t) := by
    rw [Representation.char_iso eProd, Representation.char_prod]
  exact add_right_cancel (hchar1.symm.trans hchar2)

private theorem isSimpleOrder_of_equiv {k G V W : Type*} [Field k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (hσ : σ.IsIrreducible) : IsSimpleOrder (Subrepresentation ρ) := by
  let toT (S : Subrepresentation ρ) : Subrepresentation σ :=
    { toSubmodule := S.toSubmodule.map e.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, hv, rfl⟩
        exact ⟨ρ g v, S.apply_mem_toSubmodule g hv,
          by simpa using LinearMap.congr_fun (e.isIntertwining' g) v⟩ }
  let fromT (T : Subrepresentation σ) : Subrepresentation ρ :=
    { toSubmodule := T.toSubmodule.comap e.toLinearMap
      apply_mem_toSubmodule := fun g v hv ↦ by
        simp only [Submodule.mem_comap, Representation.Equiv.coe_toLinearMap] at hv ⊢
        have he := LinearMap.congr_fun (e.isIntertwining' g) v
        simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at he
        rw [he]; exact T.apply_mem_toSubmodule g hv }
  let iso : Subrepresentation ρ ≃o Subrepresentation σ :=
    { toFun := toT, invFun := fromT
      left_inv := fun S ↦ Subrepresentation.toSubmodule_injective
        (Submodule.comap_map_eq_of_injective e.injective _)
      right_inv := fun T ↦ Subrepresentation.toSubmodule_injective
        (Submodule.map_comap_eq_of_surjective e.surjective _)
      map_rel_iff' := fun {S₁ S₂} ↦ by
        simp [toT, ← Subrepresentation.toSubmodule_le_toSubmodule,
          Submodule.map_le_map_iff_of_injective e.injective] }
  exact iso.isSimpleOrder_iff.mpr hσ

private theorem isAtom_of_isSimpleOrder_subrepresentation {k G V : Type*} [Field k] [Monoid G]
    [AddCommMonoid V] [Module k V] {ρ : Representation k G V} (K : Subrepresentation ρ)
    (hK : IsSimpleOrder (Subrepresentation K.toRepresentation)) : IsAtom K := by
  let toAmbient (S : Subrepresentation K.toRepresentation) : Subrepresentation ρ :=
    { toSubmodule := S.toSubmodule.map K.toSubmodule.subtype
      apply_mem_toSubmodule := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨K.toRepresentation g x, S.apply_mem_toSubmodule g hx, rfl⟩ }
  let fromAmbient (T : Set.Iic K) : Subrepresentation K.toRepresentation :=
    { toSubmodule := T.1.toSubmodule.comap K.toSubmodule.subtype
      apply_mem_toSubmodule := fun g x hx ↦ by
        change ρ g (x : V) ∈ T.1.toSubmodule; exact T.1.apply_mem_toSubmodule g hx }
  let iso : Subrepresentation K.toRepresentation ≃o Set.Iic K :=
    { toFun := fun S ↦ ⟨toAmbient S, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩, invFun := fromAmbient
      left_inv := fun S ↦ Subrepresentation.toSubmodule_injective
        (Submodule.comap_map_eq_of_injective K.toSubmodule.injective_subtype _)
      right_inv := fun T ↦ Subtype.ext (Subrepresentation.toSubmodule_injective (by
        ext x; simp only [toAmbient, fromAmbient, Submodule.mem_map, Submodule.mem_comap,
          Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨T.2 hx, hx⟩⟩))
      map_rel_iff' := fun {S₁ S₂} ↦ by
        change (toAmbient S₁).toSubmodule ≤ (toAmbient S₂).toSubmodule ↔ S₁ ≤ S₂
        rw [← Subrepresentation.toSubmodule_le_toSubmodule,
          Submodule.map_le_map_iff_of_injective K.toSubmodule.injective_subtype] }
  have hs : IsSimpleOrder (Set.Iic K) := iso.isSimpleOrder_iff.mp hK
  have hne : (⊥ : Set.Iic K) ≠ ⊤ := bot_ne_top
  refine ⟨fun hbot ↦ hne (Subtype.ext hbot.symm), fun L hLK ↦ ?_⟩
  have hlt : (⟨L, hLK.le⟩ : Set.Iic K) < ⊤ := hLK
  exact congrArg Subtype.val ((eq_bot_or_eq_top (⟨L, hLK.le⟩ : Set.Iic K)).resolve_right hlt.ne)

/-- For $2 \le m$, the kernel of wedge contraction is $\mathrm{GL}_m(\mathbb{C})$-irreducible. -/
theorem isSimpleOrder_ker_symTwoWedgeTwoToWedgeFour {m : ℕ} (hm : 2 ≤ m) :
    IsSimpleOrder (Subrepresentation
      (symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).ker.toRepresentation) := by
  obtain ⟨e⟩ := nonempty_equiv_ker_symTwoWedgeTwoToWedgeFour m
  exact isSimpleOrder_of_equiv e ((isIrreducible_weylRepOfShape_iff _).mpr
    (by rw [colLen_zero_ofPartition_twoTwoPartition]; omega))

/-- For $2 \le m$, the kernel of wedge contraction is an atom in the $\mathrm{GL}_m$-lattice. -/
theorem isAtom_ker_symTwoWedgeTwoToWedgeFour {m : ℕ} (hm : 2 ≤ m) :
    IsAtom (symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).ker :=
  isAtom_of_isSimpleOrder_subrepresentation _ (isSimpleOrder_ker_symTwoWedgeTwoToWedgeFour hm)

/-- **The kernel of wedge contraction over $\mathrm{SL}_m(\mathbb{C})$ is
$\mathbb{S}^{(2,2)}$**. -/
theorem nonempty_equiv_ker_symTwoWedgeTwoToWedgeFourSL (m : ℕ) :
    Nonempty ((((symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).res
        Matrix.SpecialLinearGroup.toGL).ker).toRepresentation.Equiv
      (weylSLRepOfShape ℂ m (ofPartition twoTwoPartition))) := by
  let φ := symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)
  have hker : (φ.res Matrix.SpecialLinearGroup.toGL).ker.toSubmodule = φ.ker.toSubmodule := by
    rw [Representation.IntertwiningMap.ker_toSubmodule,
      Representation.IntertwiningMap.ker_toSubmodule,
      Representation.IntertwiningMap.toLinearMap_res]
  have heq : Representation.Equiv ((φ.res Matrix.SpecialLinearGroup.toGL).ker.toRepresentation)
      (φ.ker.toRepresentation.comp Matrix.SpecialLinearGroup.toGL) :=
    Representation.Equiv.mk (LinearEquiv.ofEq _ _ hker) fun _ ↦
      LinearMap.ext fun _ ↦ Subtype.ext rfl
  obtain ⟨e⟩ := nonempty_equiv_ker_symTwoWedgeTwoToWedgeFour m
  exact ⟨heq.trans ((e.res Matrix.SpecialLinearGroup.toGL).trans (weylRepOfShapeCompToGLEquiv m _))⟩

/-- For $2 \le m$, the kernel of wedge contraction is $\mathrm{SL}_m(\mathbb{C})$-irreducible. -/
theorem isSimpleOrder_ker_symTwoWedgeTwoToWedgeFourSL {m : ℕ} (hm : 2 ≤ m) :
    IsSimpleOrder (Subrepresentation (((symTwoWedgeTwoToWedgeFourIntertwiningMap
      (stdRep ℂ m)).res Matrix.SpecialLinearGroup.toGL).ker).toRepresentation) := by
  obtain ⟨e⟩ := nonempty_equiv_ker_symTwoWedgeTwoToWedgeFourSL m
  exact isSimpleOrder_of_equiv e ((isIrreducible_weylSLRepOfShape_iff m _).mpr
    (by rw [colLen_zero_ofPartition_twoTwoPartition]; omega))

/-- For $2 \le m$, the kernel of wedge contraction is an atom in the $\mathrm{SL}_m$-lattice. -/
theorem isAtom_ker_symTwoWedgeTwoToWedgeFourSL {m : ℕ} (hm : 2 ≤ m) :
    IsAtom ((symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).res
      Matrix.SpecialLinearGroup.toGL).ker :=
  isAtom_of_isSimpleOrder_subrepresentation _ (isSimpleOrder_ker_symTwoWedgeTwoToWedgeFourSL hm)

/-- Dual $\mathrm{GL}_m(\mathbb{C})$ equivalence for the kernel of wedge contraction. -/
theorem nonempty_equiv_dual_ker_symTwoWedgeTwoToWedgeFour (m : ℕ) :
    Nonempty (Representation.Equiv
      ((symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).ker.toRepresentation.dual)
      (weylRepOfShape ℂ m (ofPartition twoTwoPartition)).dual) := by
  obtain ⟨e⟩ := nonempty_equiv_ker_symTwoWedgeTwoToWedgeFour m; exact ⟨e.dual⟩

/-- Dual $\mathrm{SL}_m(\mathbb{C})$ equivalence for the kernel of wedge contraction. -/
theorem nonempty_equiv_dual_ker_symTwoWedgeTwoToWedgeFourSL (m : ℕ) :
    Nonempty (Representation.Equiv
      ((((symTwoWedgeTwoToWedgeFourIntertwiningMap (stdRep ℂ m)).res
        Matrix.SpecialLinearGroup.toGL).ker).toRepresentation.dual)
      (weylSLRepOfShape ℂ m (ofPartition twoTwoPartition)).dual) := by
  obtain ⟨e⟩ := nonempty_equiv_ker_symTwoWedgeTwoToWedgeFourSL m; exact ⟨e.dual⟩

end WedgeContraction

/-! ### Part 4: Central Action, Contragredient Separation, and Dimension Witnesses -/

section ContragredientSeparation

/-- A scalar matrix $z \cdot I$ acts on the $d$-th tensor power by multiplication by $z^d$. -/
theorem tensorPowerRep_scalar_apply (k : Type*) [CommRing k] (n d : ℕ) (z : kˣ)
    (x : ⨂[k]^d (Fin n → k)) :
    tensorPowerRep k n d (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = (z : k) ^ d • x := by
  have hlin : tensorPowerRep k n d (Matrix.GeneralLinearGroup.scalar (Fin n) z) =
      (z : k) ^ d • LinearMap.id := by
    refine LinearMap.ext_on (PiTensorProduct.span_tprod_eq_top (R := k)) ?_
    rintro _ ⟨f, rfl⟩
    have hstd (v : Fin n → k) :
        stdRep k n (Matrix.GeneralLinearGroup.scalar (Fin n) z) v = (z : k) • v := by
      rw [← diagGL_const]; ext i; rw [stdRep_diagGL_apply, Pi.smul_apply, smul_eq_mul]
    rw [Representation.tensorPower_apply, PiTensorProduct.map_tprod,
      show (fun i : Fin d ↦ stdRep k n (Matrix.GeneralLinearGroup.scalar (Fin n) z) (f i)) =
        fun i : Fin d ↦ (z : k) • f i from funext fun i ↦ hstd (f i),
      (PiTensorProduct.tprod k (s := fun _ : Fin d ↦ (Fin n → k))).map_smul_univ]; simp
  exact LinearMap.congr_fun hlin x

/-- A scalar matrix $z \cdot I$ acts on `weylRepOfShape k n μ` by $z^{|\mu|}$. -/
theorem weylRepOfShape_scalar_apply (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (μ : YoungDiagram) (z : kˣ) (x : (weylModuleOfShape k n μ).toSubmodule) :
    weylRepOfShape k n μ (Matrix.GeneralLinearGroup.scalar (Fin n) z) x =
      ((z : k) ^ μ.card) • x := by
  apply Subtype.ext; rw [weylRepOfShape_apply_coe, tensorPowerRep_scalar_apply]; rfl

/-- Central $s = \zeta \cdot I \in \mathrm{SL}_n(k)$ acts on `weylSLRepOfShape k n μ`
by $\zeta^{|\mu|}$. -/
theorem weylSLRepOfShape_scalar_apply (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (μ : YoungDiagram) (s : Matrix.SpecialLinearGroup (Fin n) k) (ζ : kˣ)
    (hs : Matrix.SpecialLinearGroup.toGL s = Matrix.GeneralLinearGroup.scalar (Fin n) ζ)
    (x : (weylModuleOfShape k n μ).toSubmodule) :
    weylSLRepOfShape k n μ s x = ((ζ : k) ^ μ.card) • x := by
  rw [weylSLRepOfShape_apply, hs, weylRepOfShape_scalar_apply]

/-- Central $s = \zeta \cdot I \in \mathrm{SL}_n(k)$ acts on `(weylSLRepOfShape k n μ).dual`
by $\zeta^{-|\mu|}$. -/
theorem dual_weylSLRepOfShape_scalar_apply (k : Type*) [CommRing k] [Algebra ℚ k] (n : ℕ)
    (μ : YoungDiagram) (s : Matrix.SpecialLinearGroup (Fin n) k) (ζ : kˣ)
    (hs : Matrix.SpecialLinearGroup.toGL s = Matrix.GeneralLinearGroup.scalar (Fin n) ζ)
    (φ : Module.Dual k (weylModuleOfShape k n μ).toSubmodule) :
    (weylSLRepOfShape k n μ).dual s φ = ((ζ ^ (-(μ.card : ℤ)) : kˣ) : k) • φ := by
  have hinv : Matrix.SpecialLinearGroup.toGL s⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) ζ⁻¹ := by rw [map_inv, hs, map_inv]
  ext x; simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    weylSLRepOfShape_scalar_apply k n μ s⁻¹ ζ⁻¹ hinv, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← Units.val_pow_eq_pow_val, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]

/-- **Central-character separation criterion**: if $m \nmid 2|\mu|$ and $\ell(\mu) \le m$, then
`weylSLRepOfShape ℂ m μ` is not self-dual over $\mathrm{SL}_m(\mathbb{C})$. -/
theorem not_nonempty_equiv_dual_weylSLRepOfShape_of_not_dvd {m : ℕ} {μ : YoungDiagram}
    (hm : 0 < m) (hμ : μ.colLen 0 ≤ m) (hdvd : ¬ (m : ℤ) ∣ 2 * (μ.card : ℤ)) :
    ¬ Nonempty ((weylSLRepOfShape ℂ m μ).dual.Equiv (weylSLRepOfShape ℂ m μ)) := by
  rintro ⟨e⟩
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'; let u : ℂˣ := (hζ.isUnit hm.ne').unit
  have hu : IsPrimitiveRoot u m := IsPrimitiveRoot.coe_units_iff.mp hζ
  let s : Matrix.SpecialLinearGroup (Fin m) ℂ :=
    ⟨Matrix.GeneralLinearGroup.scalar (Fin m) u, by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.det_scalar,
        Fintype.card_fin, hu.pow_eq_one, Units.val_one]⟩
  have hs : Matrix.SpecialLinearGroup.toGL s = Matrix.GeneralLinearGroup.scalar (Fin m) u :=
    Units.ext rfl
  have hnt : Nontrivial (weylModuleOfShape ℂ m μ).toSubmodule :=
    nontrivial_weylModuleOfShape ℂ m μ hμ
  obtain ⟨x, hx⟩ := exists_ne (0 : (weylModuleOfShape ℂ m μ).toSubmodule)
  let φ : Module.Dual ℂ (weylModuleOfShape ℂ m μ).toSubmodule := e.symm x
  have hφ : φ ≠ 0 := fun h0 ↦ hx (e.symm.injective (by simpa [φ] using h0))
  have hact : e.symm (weylSLRepOfShape ℂ m μ s x) = (weylSLRepOfShape ℂ m μ).dual s φ := by
    simpa [φ] using LinearMap.congr_fun (e.symm.isIntertwining' s) x
  rw [weylSLRepOfShape_scalar_apply ℂ m μ s u hs,
    dual_weylSLRepOfShape_scalar_apply ℂ m μ s u hs, map_smul] at hact
  have hu_eq : u ^ (μ.card : ℤ) = u ^ (-(μ.card : ℤ)) :=
    Units.ext (by simpa [Units.val_zpow_eq_zpow_val] using smul_left_injective ℂ hφ hact)
  have hu_pow : u ^ (2 * (μ.card : ℤ)) = 1 := by
    rw [two_mul, _root_.zpow_add]; nth_rw 1 [hu_eq]; rw [_root_.zpow_neg, inv_mul_cancel]
  exact hdvd ((hu.zpow_eq_one_iff_dvd _).mp hu_pow)

private theorem nonempty_equiv_weylSLRepOfShape_rationalWeylSLRep {m : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) :
    Nonempty ((weylSLRepOfShape ℂ m μ).Equiv (rationalWeylSLRep ℂ m (weightOfShape m μ))) := by
  let _ : AddCommGroup (weylModuleOfShape ℂ m μ).toSubmodule := inferInstance
  let _ : AddCommGroup (weylModuleOfShape ℂ m (weightOfShape m μ).detShiftShape).toSubmodule :=
    inferInstance
  obtain ⟨eW⟩ := IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape m μ).isRationalRep
    (isRationalRep_rationalWeylRep m (weightOfShape m μ)) fun t ↦
      (char_rationalWeylRep_weightOfShape_diagonal ℂ m hμ t).symm
  exact ⟨(weylRepOfShapeCompToGLEquiv m μ).symm.trans
    ((eW.res Matrix.SpecialLinearGroup.toGL).trans (rationalWeylRepCompToGLEquiv m _))⟩

private theorem nonempty_equiv_dual_weylSLRepOfShape_rationalWeylSLRep {m : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) :
    Nonempty ((weylSLRepOfShape ℂ m μ).dual.Equiv
      (rationalWeylSLRep ℂ m (weightOfShape m μ).dual)) := by
  let l := weightOfShape m μ; obtain ⟨eW⟩ := nonempty_equiv_weylSLRepOfShape_rationalWeylSLRep hμ
  obtain ⟨eD⟩ := nonempty_equiv_dual_rationalWeylRep l
  exact ⟨eW.dual.trans ((((rationalWeylRepCompToGLEquiv m l).symm.dual.trans
    (dualCompEquiv (rationalWeylRep ℂ m l) Matrix.SpecialLinearGroup.toGL)).trans
      (eD.res Matrix.SpecialLinearGroup.toGL)).trans (rationalWeylRepCompToGLEquiv m l.dual))⟩

private theorem nonempty_equiv_dual_weylSLRepOfShape_iff {m : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) :
    Nonempty ((weylSLRepOfShape ℂ m μ).dual.Equiv (weylSLRepOfShape ℂ m μ)) ↔
      ∃ t : ℤ, (weightOfShape m μ).dual = (weightOfShape m μ).shift t := by
  let l := weightOfShape m μ; obtain ⟨eW⟩ := nonempty_equiv_weylSLRepOfShape_rationalWeylSLRep hμ
  obtain ⟨eD⟩ := nonempty_equiv_dual_weylSLRepOfShape_rationalWeylSLRep hμ
  have key : Nonempty ((weylSLRepOfShape ℂ m μ).dual.Equiv (weylSLRepOfShape ℂ m μ)) ↔
      Nonempty ((rationalWeylSLRep ℂ m l.dual).Equiv (rationalWeylSLRep ℂ m l)) :=
    ⟨fun ⟨e⟩ ↦ ⟨(eD.symm.trans e).trans eW⟩, fun ⟨e⟩ ↦ ⟨(eD.trans e).trans eW.symm⟩⟩
  rw [key, nonempty_equiv_rationalWeylSLRep_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨-t, ?_⟩⟩
  · have hsh : l.dual = (l.dual.shift t).shift (-t) := by simp
    rwa [← ht] at hsh
  · change l.dual = l.shift t at ht
    rw [ht, DominantWeight.shift_shift, add_neg_cancel, DominantWeight.shift_zero]

private theorem nonempty_equiv_dual_extPowerSL_four_iff {m : ℕ} (hm : 4 ≤ m) :
    Nonempty (Representation.Equiv
      (Representation.dual ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL))
      ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL)) ↔
      ∃ t : ℤ, (weightOfShape m (ofPartition onesFourPartition)).dual =
        (weightOfShape m (ofPartition onesFourPartition)).shift t := by
  let he := weylSLRepOfShapeOnesFourEquivExtPowerSLFour m
  have key : Nonempty (Representation.Equiv
      (Representation.dual ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL))
      ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL)) ↔
      Nonempty ((weylSLRepOfShape ℂ m (ofPartition onesFourPartition)).dual.Equiv
        (weylSLRepOfShape ℂ m (ofPartition onesFourPartition))) :=
    ⟨fun ⟨e⟩ ↦ ⟨(he.dual.trans e).trans he.symm⟩, fun ⟨e⟩ ↦ ⟨(he.symm.dual.trans e).trans he⟩⟩
  rw [key, nonempty_equiv_dual_weylSLRepOfShape_iff
    (by rw [colLen_zero_ofPartition_onesFourPartition]; omega)]

/-- **Contragredient non-self-duality of $\mathbb{S}^{(2,2)}(\mathbb{C}^m)$ for $m \ge 5$**. -/
theorem not_nonempty_equiv_dual_weylSLRepOfShape_twoTwo {m : ℕ} (hm : 5 ≤ m) :
    ¬ Nonempty ((weylSLRepOfShape ℂ m (ofPartition twoTwoPartition)).dual.Equiv
      (weylSLRepOfShape ℂ m (ofPartition twoTwoPartition))) := by
  rw [nonempty_equiv_dual_weylSLRepOfShape_iff
    (by rw [colLen_zero_ofPartition_twoTwoPartition]; omega)]
  rintro ⟨t, ht⟩
  have h0 := congrArg (fun l : DominantWeight m ↦ l.1 ⟨0, by omega⟩) ht
  have h2 := congrArg (fun l : DominantWeight m ↦ l.1 ⟨2, by omega⟩) ht
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_twoTwoPartition, Fin.val_rev] at h0 h2
  rw [ite_eq_right (by omega : ¬ m - (0 + 1) < 2)] at h0
  rw [ite_eq_right (by omega : ¬ m - (2 + 1) < 2)] at h2
  simp only [Nat.ofNat_pos, ↓reduceIte, lt_self_iff_false] at h0 h2; omega

/-- **Contragredient non-self-duality of $\bigwedge^4 \mathbb{C}^m$ for $m \ge 5, m \ne 8$**. -/
theorem not_nonempty_equiv_dual_extPowerSL_four {m : ℕ} (hm : 5 ≤ m) (hm8 : m ≠ 8) :
    ¬ Nonempty (Representation.Equiv
      (Representation.dual ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL))
      ((extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL)) := by
  rw [nonempty_equiv_dual_extPowerSL_four_iff (by omega)]
  rintro ⟨t, ht⟩
  have h0 := congrArg (fun l : DominantWeight m ↦ l.1 ⟨0, by omega⟩) ht
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_onesFourPartition, Fin.val_rev] at h0
  rw [ite_eq_right (by omega : ¬ m - (0 + 1) < 4), ite_eq_left (by omega : 0 < 4)] at h0
  rcases lt_or_gt_of_ne hm8 with hlt | hgt
  · have hi := congrArg (fun l : DominantWeight m ↦ l.1 ⟨m - 4, by omega⟩) ht
    simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
      rowLen_ofPartition_onesFourPartition, Fin.val_rev] at hi
    rw [ite_eq_left (by omega : m - (m - 4 + 1) < 4), ite_eq_left (by omega : m - 4 < 4)] at hi
    omega
  · have hi := congrArg (fun l : DominantWeight m ↦ l.1 ⟨4, by omega⟩) ht
    simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
      rowLen_ofPartition_onesFourPartition, Fin.val_rev] at hi
    rw [ite_eq_right (by omega : ¬ m - (4 + 1) < 4), ite_eq_right (by omega : ¬ 4 < 4)] at hi
    omega

/-- **Sharpness witness at $m = 8$**: $\bigwedge^4 \mathbb{C}^8$ is self-dual over
$\mathrm{SL}_8(\mathbb{C})$. -/
theorem nonempty_equiv_dual_extPowerSL_four_eight :
    Nonempty (Representation.Equiv
      (Representation.dual ((extPowerRep ℂ 8 4).comp Matrix.SpecialLinearGroup.toGL))
      ((extPowerRep ℂ 8 4).comp Matrix.SpecialLinearGroup.toGL)) := by
  rw [nonempty_equiv_dual_extPowerSL_four_iff (by decide)]
  refine ⟨-1, Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_onesFourPartition, Fin.val_rev]
  have hi : (i : ℕ) < 8 := i.2; split_ifs <;> omega

/-- **Contragredient non-self-duality of $\mathbb{S}^{(2,1,1)}(\mathbb{C}^m)$ for $m \ge 5$**. -/
theorem not_nonempty_equiv_dual_weylSLRepOfShape_twoOneOne {m : ℕ} (hm : 5 ≤ m) :
    ¬ Nonempty ((weylSLRepOfShape ℂ m (ofPartition twoOneOnePartition)).dual.Equiv
      (weylSLRepOfShape ℂ m (ofPartition twoOneOnePartition))) := by
  rw [nonempty_equiv_dual_weylSLRepOfShape_iff
    (by rw [colLen_zero_ofPartition_twoOneOnePartition]; omega)]
  rintro ⟨t, ht⟩
  have h0 := congrArg (fun l : DominantWeight m ↦ l.1 ⟨0, by omega⟩) ht
  have h1 := congrArg (fun l : DominantWeight m ↦ l.1 ⟨1, by omega⟩) ht
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_twoOneOnePartition, Fin.val_rev] at h0 h1
  rw [ite_eq_right (by omega : ¬ m - (0 + 1) = 0),
    ite_eq_right (by omega : ¬ (m - (0 + 1) = 1 ∨ m - (0 + 1) = 2))] at h0
  rw [ite_eq_right (by omega : ¬ m - (1 + 1) = 0),
    ite_eq_right (by omega : ¬ (m - (1 + 1) = 1 ∨ m - (1 + 1) = 2))] at h1
  simp only [↓reduceIte, one_ne_zero, true_or] at h0 h1; omega

/-- **Contragredient non-self-duality of $\mathrm{Sym}^2(\bigwedge^2 \mathbb{C}^m)$ for all
$m \ge 5$** (including $m = 8$). -/
theorem not_nonempty_equiv_dual_symTwo_extPowerTwo_stdSLRep {m : ℕ} (hm : 5 ≤ m) :
    ¬ Nonempty (Representation.Equiv
      (Representation.dual
        (((extPowerRep ℂ m 2).symmetricPower 2).comp Matrix.SpecialLinearGroup.toGL))
      (((extPowerRep ℂ m 2).symmetricPower 2).comp Matrix.SpecialLinearGroup.toGL)) := by
  intro ⟨e⟩
  let A := weylSLRepOfShape ℂ m (ofPartition twoTwoPartition)
  let B : Representation ℂ (Matrix.SpecialLinearGroup (Fin m) ℂ) (⋀[ℂ]^4 (Fin m → ℂ)) :=
    (extPowerRep ℂ m 4).comp Matrix.SpecialLinearGroup.toGL
  let B' := weylSLRepOfShape ℂ m (ofPartition onesFourPartition)
  obtain ⟨eSym⟩ := nonempty_equiv_symTwo_extPowerTwo_stdSLRep m
  let eAll : (A.dual.prod B.dual).Equiv (A.prod B') :=
    ((dualProdEquivProdDual A B).symm.trans eSym.symm.dual).trans ((e.trans eSym).trans
      (prodEquiv (Representation.Equiv.refl A)
        (weylSLRepOfShapeOnesFourEquivExtPowerSLFour m).symm))
  let f : Representation.IntertwiningMap A.dual (A.prod B') :=
    eAll.toIntertwiningMap.comp (Representation.IntertwiningMap.inl ℂ A.dual B.dual)
  have hf0 : f ≠ 0 := by
    have hntA : Nontrivial (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule :=
      nontrivial_weylModuleOfShape ℂ m _ (by rw [colLen_zero_ofPartition_twoTwoPartition]; omega)
    have hntD : Nontrivial
        (Module.Dual ℂ (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule) :=
      Module.nontrivial_of_finrank_pos (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
    obtain ⟨φ, hφ⟩ := exists_ne
      (0 : Module.Dual ℂ (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule)
    intro h0; have hinj : Function.Injective f := fun x y hxy ↦ (Prod.mk.inj (eAll.injective hxy)).1
    have hc0 := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h0) φ
    exact hφ (hinj (by simpa using hc0))
  let f₁ := (Representation.IntertwiningMap.fst ℂ A B').comp f
  let f₂ := (Representation.IntertwiningMap.snd ℂ A B').comp f
  have h12 : f₁ ≠ 0 ∨ f₂ ≠ 0 := by
    by_contra hzero; rw [not_or, not_ne_iff, not_ne_iff] at hzero
    apply hf0; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro φ
    apply Prod.ext
    · simpa [f₁] using LinearMap.congr_fun
        (congrArg Representation.IntertwiningMap.toLinearMap hzero.1) φ
    · simpa [f₂] using LinearMap.congr_fun
        (congrArg Representation.IntertwiningMap.toLinearMap hzero.2) φ
  have h22 : (ofPartition twoTwoPartition).colLen 0 ≤ m := by
    rw [colLen_zero_ofPartition_twoTwoPartition]; omega
  have h14 : (ofPartition onesFourPartition).colLen 0 ≤ m := by
    rw [colLen_zero_ofPartition_onesFourPartition]; omega
  obtain ⟨eD₁⟩ := nonempty_equiv_dual_weylSLRepOfShape_rationalWeylSLRep h22
  obtain ⟨eW₂⟩ := nonempty_equiv_weylSLRepOfShape_rationalWeylSLRep h14
  have hAd : A.dual.IsIrreducible := Representation.isIrreducible_of_linearEquiv
    eD₁.symm.toLinearEquiv (fun g x ↦ LinearMap.congr_fun (eD₁.symm.isIntertwining' g) x)
    (isIrreducible_rationalWeylSLRep m _)
  have hA : A.IsIrreducible := (isIrreducible_weylSLRepOfShape_iff m _).mpr h22
  have hB' : B'.IsIrreducible := (isIrreducible_weylSLRepOfShape_iff m _).mpr h14
  rcases h12 with h1 | h2
  · exact not_nonempty_equiv_dual_weylSLRepOfShape_twoTwo hm ⟨f₁.ofBijective
      ⟨(Representation.IsIrreducible.injective_or_eq_zero f₁).resolve_right h1,
       (Representation.IsIrreducible.surjective_or_eq_zero f₁).resolve_right h1⟩⟩
  · have hinj := (Representation.IsIrreducible.injective_or_eq_zero f₂).resolve_right h2
    have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero f₂).resolve_right h2
    let l₁ := weightOfShape m (ofPartition twoTwoPartition)
    obtain ⟨t, ht⟩ := (nonempty_equiv_rationalWeylSLRep_iff ℂ).mp (⟨(eD₁.symm.trans
      (f₂.ofBijective ⟨hinj, hsurj⟩)).trans eW₂⟩ :
      Nonempty ((rationalWeylSLRep ℂ m l₁.dual).Equiv
        (rationalWeylSLRep ℂ m (weightOfShape m (ofPartition onesFourPartition)))))
    have hshape := congrArg DominantWeight.detShiftShape ht
    rw [DominantWeight.detShiftShape_shift, DominantWeight.detShiftShape_weightOfShape
      (by rw [colLen_zero_ofPartition_onesFourPartition]; omega)] at hshape
    have hrow0 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) hshape
    have hdet : l₁.dual.detShift = -2 := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; subst hk
      simp only [l₁, DominantWeight.detShift_succ, DominantWeight.dual_apply, weightOfShape_apply,
        rowLen_ofPartition_twoTwoPartition, Fin.val_rev, Fin.val_last]
      rw [ite_eq_left (by omega : k + 1 - (k + 1) < 2)]; norm_num
    have hl1_0 : l₁.dual.detShiftShape.rowLen 0 = 2 := by
      have hr := DominantWeight.rowLen_detShiftShape l₁.dual ⟨0, by omega⟩; rw [hdet] at hr
      simp only [l₁, DominantWeight.dual_apply, weightOfShape_apply,
        rowLen_ofPartition_twoTwoPartition, Fin.val_rev] at hr
      rw [ite_eq_right (by omega : ¬ m - (0 + 1) < 2)] at hr; norm_num at hr; exact hr
    rw [rowLen_ofPartition_onesFourPartition, ite_eq_left (by omega : 0 < 4), hl1_0] at hrow0
    omega

/-- **Contragredient non-self-duality of $\bigwedge^2(\bigwedge^2 \mathbb{C}^m)$ for
$m \ge 5$**. -/
theorem not_nonempty_equiv_dual_extTwo_extPowerTwo_stdSLRep {m : ℕ} (hm : 5 ≤ m) :
    ¬ Nonempty (Representation.Equiv
      (Representation.dual
        (((extPowerRep ℂ m 2).exteriorPower 2).comp Matrix.SpecialLinearGroup.toGL))
      (((extPowerRep ℂ m 2).exteriorPower 2).comp Matrix.SpecialLinearGroup.toGL)) := by
  intro ⟨e⟩
  obtain ⟨e₂⟩ := nonempty_equiv_extTwo_extPowerTwo_stdSLRep m
  exact not_nonempty_equiv_dual_weylSLRepOfShape_twoOneOne hm ⟨(e₂.symm.dual.trans e).trans e₂⟩

/-- **Self-duality at $m = 4$ for $\mathbb{S}^{(2,2)}(\mathbb{C}^4)$**. -/
theorem nonempty_equiv_dual_weylSLRepOfShape_twoTwo_four :
    Nonempty ((weylSLRepOfShape ℂ 4 (ofPartition twoTwoPartition)).dual.Equiv
      (weylSLRepOfShape ℂ 4 (ofPartition twoTwoPartition))) := by
  rw [nonempty_equiv_dual_weylSLRepOfShape_iff
    (by rw [colLen_zero_ofPartition_twoTwoPartition]; decide)]
  refine ⟨-2, Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_twoTwoPartition, Fin.val_rev]; fin_cases i <;> decide

/-- **Self-duality at $m = 4$ for $\mathbb{S}^{(2,1,1)}(\mathbb{C}^4) \cong \mathfrak{sl}_4$**. -/
theorem nonempty_equiv_dual_weylSLRepOfShape_twoOneOne_four :
    Nonempty ((weylSLRepOfShape ℂ 4 (ofPartition twoOneOnePartition)).dual.Equiv
      (weylSLRepOfShape ℂ 4 (ofPartition twoOneOnePartition))) := by
  rw [nonempty_equiv_dual_weylSLRepOfShape_iff
    (by rw [colLen_zero_ofPartition_twoOneOnePartition]; decide)]
  refine ⟨-2, Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_twoOneOnePartition, Fin.val_rev]; fin_cases i <;> decide

/-- **Self-duality at $m = 4$ for $\bigwedge^4 \mathbb{C}^4$**. -/
theorem nonempty_equiv_dual_extPowerSL_four_four :
    Nonempty (Representation.Equiv
      (Representation.dual ((extPowerRep ℂ 4 4).comp Matrix.SpecialLinearGroup.toGL))
      ((extPowerRep ℂ 4 4).comp Matrix.SpecialLinearGroup.toGL)) := by
  rw [nonempty_equiv_dual_extPowerSL_four_iff le_rfl]
  refine ⟨-2, Subtype.ext (funext fun i ↦ ?_)⟩
  simp only [DominantWeight.dual_apply, DominantWeight.shift_apply, weightOfShape_apply,
    rowLen_ofPartition_onesFourPartition, Fin.val_rev]; fin_cases i <;> decide

/-- Dimension of $\mathbb{S}^{(2,2)}(\mathbb{C}^m)$:
$\binom{\binom{m}{2} + 1}{2} - \binom{m}{4}$. -/
theorem finrank_weylModuleOfShape_twoTwo (m : ℕ) :
    Module.finrank ℂ (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule =
      Nat.multichoose (m.choose 2) 2 - m.choose 4 := by
  have hfr1 : Module.Free ℂ (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule :=
    Module.Free.of_divisionRing ℂ _
  have hfin1 : Module.Finite ℂ (weylModuleOfShape ℂ m (ofPartition twoTwoPartition)).toSubmodule :=
    (isPolynomialRep_weylRepOfShape m _).finite
  have hfin2 : Module.Finite ℂ (⋀[ℂ]^4 (Fin m → ℂ)) := (isPolynomialRep_extPowerRep m 4).finite
  obtain ⟨e⟩ := nonempty_equiv_symTwo_extPowerTwo_stdRep m
  have hfr := e.toLinearEquiv.finrank_eq
  rw [SymmetricPower.finrank_eq, exteriorPower.finrank_eq, Module.finrank_fin_fun,
    Module.finrank_prod, exteriorPower.finrank_eq, Module.finrank_fin_fun] at hfr; omega

/-- Dimension of $\mathbb{S}^{(2,1,1)}(\mathbb{C}^m)$: $\binom{\binom{m}{2}}{2}$. -/
theorem finrank_weylModuleOfShape_twoOneOne (m : ℕ) :
    Module.finrank ℂ (weylModuleOfShape ℂ m (ofPartition twoOneOnePartition)).toSubmodule =
      (m.choose 2).choose 2 := by
  obtain ⟨e⟩ := nonempty_equiv_extTwo_extPowerTwo_stdRep m
  have hfr := e.toLinearEquiv.finrank_eq
  rw [exteriorPower.finrank_eq, exteriorPower.finrank_eq, Module.finrank_fin_fun] at hfr
  exact hfr.symm

/-- `[Nontrivial]` dimension witness at $m = 4$: $\dim \mathbb{S}^{(2,2)}(\mathbb{C}^4) = 20$. -/
theorem finrank_weylModuleOfShape_twoTwo_four :
    Module.finrank ℂ (weylModuleOfShape ℂ 4 (ofPartition twoTwoPartition)).toSubmodule = 20 := by
  rw [finrank_weylModuleOfShape_twoTwo, Nat.multichoose_eq]; decide

/-- `[Nontrivial]` dimension witness at $m = 4$: $\dim \mathbb{S}^{(2,1,1)}(\mathbb{C}^4) = 15$. -/
theorem finrank_weylModuleOfShape_twoOneOne_four :
    Module.finrank ℂ (weylModuleOfShape ℂ 4 (ofPartition twoOneOnePartition)).toSubmodule = 15 := by
  rw [finrank_weylModuleOfShape_twoOneOne]; decide

/-- `[Nontrivial]` dimension witness at $m = 5$: $\dim \mathbb{S}^{(2,2)}(\mathbb{C}^5) = 50$. -/
theorem finrank_weylModuleOfShape_twoTwo_five :
    Module.finrank ℂ (weylModuleOfShape ℂ 5 (ofPartition twoTwoPartition)).toSubmodule = 50 := by
  rw [finrank_weylModuleOfShape_twoTwo, Nat.multichoose_eq]; decide

/-- `[Nontrivial]` dimension witness at $m = 5$: $\dim \mathbb{S}^{(2,1,1)}(\mathbb{C}^5) = 45$. -/
theorem finrank_weylModuleOfShape_twoOneOne_five :
    Module.finrank ℂ (weylModuleOfShape ℂ 5 (ofPartition twoOneOnePartition)).toSubmodule = 45 := by
  rw [finrank_weylModuleOfShape_twoOneOne]; decide

end ContragredientSeparation

end PaperLib.ExteriorPlethysm
