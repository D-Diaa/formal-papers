module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lattice Oscillator Representation on Unramified Self-Dual Congruence Quotients
Following Gerard Lion and Patrice Perrin (1980), Colette Moeglin, Marie-France Vigneras, and
Jean-Loup Waldspurger (1987, Lecture Notes in Mathematics 1291, Chapter II, Sections II.4-II.8),
and Stephen S. Kudla (1994, Israel Journal of Mathematics 87, Section 5), this module constructs
the concrete Schrodinger-lattice oscillator representation over finite congruence quotients at odd
residue modulus `3 ≤ q` and establishes its harmonic-analytic, Bruhat-Weil intertwining,
irreducibility, and self-dual fixed-vector theorems.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace RepresentationTheory.WeilRepresentation.SelfdualLatticeMod

/-! ### 1. Odd-Modulus Half-Units, Dual-Pair Gram Matrices, and Alternating Pairings -/
private theorem sum_elim_decomp {α β γ : Type*} (x : α ⊕ β → γ) :
    x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  ext s
  cases s with
  | inl _ => rfl
  | inr _ => rfl
/-- Explicit multiplicative inverse of `2` in `(ZMod q)ˣ` for any odd modulus `q`. -/
def halfModUnit (q : ℕ) (hqOdd : Odd q) : (ZMod q)ˣ :=
  (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hqOdd))⁻¹
@[scoped simp] theorem two_mul_halfModUnit (q : ℕ) (hqOdd : Odd q) :
    (2 : ZMod q) * (halfModUnit q hqOdd : ZMod q) = 1 := by
  have hmul := congrArg Units.val
    (mul_inv_cancel (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hqOdd)))
  rw [Units.val_mul, ZMod.coe_unitOfCoprime, Units.val_one] at hmul
  exact hmul
/-- Block-symplectic matrix `[[0, Q], [-Qᵀ, 0]]` on `Fin d ⊕ Fin d` for Gram coupling `Q`. -/
def symplecticBlockMat {d : ℕ} {R : Type*} [CommRing R] (Q : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
  Matrix.fromBlocks 0 Q (-Qᵀ) 0
@[scoped simp] theorem symplecticBlockMat_transpose {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) : (symplecticBlockMat Q)ᵀ = -symplecticBlockMat Q := by
  rw [symplecticBlockMat, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.fromBlocks_neg, neg_zero, neg_neg]
/-- Trace-restricted alternating bilinear form `⟨x, y⟩_Q` on `(Fin d ⊕ Fin d) → R`. -/
def symplecticPairing {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x y : (Fin d ⊕ Fin d) → R) : R :=
  dotProduct x ((symplecticBlockMat Q).mulVec y)
theorem symplecticPairing_elim {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x₁ x₂ y₁ y₂ : Fin d → R) :
    symplecticPairing Q (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) =
      dotProduct x₁ (Q.mulVec y₂) - dotProduct y₁ (Q.mulVec x₂) := by
  rw [symplecticPairing, symplecticBlockMat, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    zero_add, add_zero, Matrix.neg_mulVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have htr : dotProduct x₂ (Qᵀ.mulVec y₁) = dotProduct y₁ (Q.mulVec x₂) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  change dotProduct x₁ (Q.mulVec y₂) + -dotProduct x₂ (Qᵀ.mulVec y₁) =
    dotProduct x₁ (Q.mulVec y₂) - dotProduct y₁ (Q.mulVec x₂)
  rw [htr, sub_eq_add_neg]
@[scoped simp] theorem symplecticPairing_self_zero {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x : (Fin d ⊕ Fin d) → R) : symplecticPairing Q x x = 0 := by
  rw [sum_elim_decomp x, symplecticPairing_elim, sub_self]
theorem symplecticPairing_anticomm {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x y : (Fin d ⊕ Fin d) → R) :
    symplecticPairing Q x y = -symplecticPairing Q y x := by
  rw [sum_elim_decomp x, sum_elim_decomp y, symplecticPairing_elim, symplecticPairing_elim]
  ring
theorem symplecticPairing_biadditive {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x₁ x₂ y₁ y₂ : (Fin d ⊕ Fin d) → R) :
    symplecticPairing Q (x₁ + x₂) y₁ = symplecticPairing Q x₁ y₁ + symplecticPairing Q x₂ y₁ ∧
      symplecticPairing Q x₁ (y₁ + y₂) = symplecticPairing Q x₁ y₁ + symplecticPairing Q x₁ y₂ :=
  ⟨add_dotProduct x₁ x₂ ((symplecticBlockMat Q).mulVec y₁), by
    unfold symplecticPairing
    rw [Matrix.mulVec_add, dotProduct_add]⟩
@[scoped simp] theorem symplecticPairing_zero_left {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (y : (Fin d ⊕ Fin d) → R) : symplecticPairing Q 0 y = 0 :=
  zero_dotProduct ((symplecticBlockMat Q).mulVec y)
private theorem symplecticPairing_zero_right {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x : (Fin d ⊕ Fin d) → R) : symplecticPairing Q x 0 = 0 := by
  unfold symplecticPairing
  rw [Matrix.mulVec_zero, dotProduct_zero]
private theorem symplecticPairing_neg_left {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x y : (Fin d ⊕ Fin d) → R) :
    symplecticPairing Q (-x) y = -symplecticPairing Q x y :=
  neg_dotProduct x ((symplecticBlockMat Q).mulVec y)
private theorem symplecticPairing_neg_right {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (x y : (Fin d ⊕ Fin d) → R) :
    symplecticPairing Q x (-y) = -symplecticPairing Q x y := by
  unfold symplecticPairing
  rw [Matrix.mulVec_neg, dotProduct_neg]
theorem symplecticPairing_nondegenerate {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix.GeneralLinearGroup (Fin d) R) (x : (Fin d ⊕ Fin d) → R) :
    (∀ y : (Fin d ⊕ Fin d) → R, symplecticPairing Q.1 x y = 0) ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx y => by rw [hx, symplecticPairing_zero_left]⟩
  ext s
  cases s with
  | inl i =>
    have hy := hx (Sum.elim 0 ((Q⁻¹).1.mulVec (Pi.single i 1)))
    rw [sum_elim_decomp x, symplecticPairing_elim, Matrix.mulVec_mulVec] at hy
    have hQ : Q.1 * (Q⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel Q)
    rwa [hQ, Matrix.one_mulVec, zero_dotProduct, sub_zero, dotProduct_single, mul_one] at hy
  | inr i =>
    have hmv : Q.1.mulVec (x ∘ Sum.inr) = 0 := funext fun j => by
      have hj := hx (Sum.elim (Pi.single j 1) 0)
      rwa [sum_elim_decomp x, symplecticPairing_elim, Matrix.mulVec_zero, dotProduct_zero,
        zero_sub, neg_eq_zero, single_dotProduct, one_mul] at hj
    have hinv : (Q⁻¹).1.mulVec (Q.1.mulVec (x ∘ Sum.inr)) = 0 := by rw [hmv, Matrix.mulVec_zero]
    have hQ : (Q⁻¹).1 * Q.1 = 1 := congrArg Units.val (inv_mul_cancel Q)
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at hinv
    exact congrFun hinv i
/-- Predicate characterizing an invertible symmetric Gram coupling matrix over `R`. -/
def IsSymplecticGram {d : ℕ} {R : Type*} [CommRing R] (Q : Matrix (Fin d) (Fin d) R) : Prop :=
  IsUnit Q.det ∧ Qᵀ = Q
/-- Congruence reduction of an unramified Hermitian/skew-Hermitian self-dual lattice pair. -/
structure DualPairLattice (m n q : ℕ) where
  /-- Invertible Hermitian Gram reduction on `Fin m` over `ZMod q`. -/
  hermitianGram : Matrix.GeneralLinearGroup (Fin m) (ZMod q)
  /-- Invertible skew-Hermitian Gram reduction on `Fin n` over `ZMod q`. -/
  skewGram : Matrix.GeneralLinearGroup (Fin n) (ZMod q)
  /-- Multiplicative inverse of `2` in `(ZMod q)ˣ`. -/
  halfInv : (ZMod q)ˣ
@[scoped ext] theorem dualPairLattice_ext {m n q : ℕ} {P₁ P₂ : DualPairLattice m n q}
    (h₁ : P₁.hermitianGram = P₂.hermitianGram) (h₂ : P₁.skewGram = P₂.skewGram)
    (h₃ : P₁.halfInv = P₂.halfInv) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr
/-- Unramified odd-residue condition on `DualPairLattice`. -/
def IsUnramifiedLattice {m n q : ℕ} (P : DualPairLattice m n q) : Prop :=
  3 ≤ q ∧ (2 : ZMod q) * (P.halfInv : ZMod q) = 1 ∧
    (P.hermitianGram.1)ᵀ = P.hermitianGram.1 ∧ (P.skewGram.1)ᵀ = P.skewGram.1
/-- Kronecker tensor Gram matrix on `Fin (m * n)` induced by a `DualPairLattice`. -/
def tensorGramMat {m n q : ℕ} (P : DualPairLattice m n q) :
    Matrix (Fin (m * n)) (Fin (m * n)) (ZMod q) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kroneckerMap (fun a b => a * b) P.hermitianGram.1 P.skewGram.1)
theorem det_tensorGramMat {m n q : ℕ} (P : DualPairLattice m n q) :
    (tensorGramMat P).det = P.hermitianGram.1.det ^ n * P.skewGram.1.det ^ m := by
  rw [tensorGramMat, Matrix.det_reindex_self, Matrix.det_kronecker, Fintype.card_fin,
    Fintype.card_fin]
/-- Invertible Kronecker tensor Gram element in `GL_{m n}(ZMod q)` induced by `P`. -/
def tensorGramGL {m n q : ℕ} (P : DualPairLattice m n q) :
    Matrix.GeneralLinearGroup (Fin (m * n)) (ZMod q) :=
  Matrix.GeneralLinearGroup.mk'' (tensorGramMat P) (by
    rw [det_tensorGramMat]
    exact ((Matrix.isUnit_det_of_invertible P.hermitianGram.1).pow n).mul
      ((Matrix.isUnit_det_of_invertible P.skewGram.1).pow m))
theorem isSymplecticGram_tensorGramMat {m n q : ℕ} {P : DualPairLattice m n q}
    (hP : IsUnramifiedLattice P) : IsSymplecticGram (tensorGramMat P) := by
  rcases hP with ⟨_, _, hH, hS⟩
  refine ⟨Matrix.isUnit_det_of_invertible (tensorGramGL P).1, ?_⟩
  ext i j
  rcases finProdFinEquiv.surjective i with ⟨⟨i₁, i₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective j with ⟨⟨j₁, j₂⟩, rfl⟩
  simp only [tensorGramMat, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  have hHi : P.hermitianGram.1 j₁ i₁ = P.hermitianGram.1 i₁ j₁ := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hH i₁) j₁
  have hSi : P.skewGram.1 j₂ i₂ = P.skewGram.1 i₂ j₂ := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hS i₂) j₂
  rw [hHi, hSi]

/-! ### 2. Concrete Half-Form Heisenberg Group, Center, and Commutator Calculus -/
/-- Concrete half-form Heisenberg group attached to Gram matrix `Q` and unit `invTwo : Rˣ`. -/
structure HeisenbergGroup (d : ℕ) (R : Type*) [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (invTwo : Rˣ) where
  /-- Symplectic congruence coordinate in `(Fin d ⊕ Fin d) → R`. -/
  vec : (Fin d ⊕ Fin d) → R
  /-- Central scalar coordinate in `R`. -/
  central : R
@[scoped ext] theorem heisenbergGroup_ext {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} {g₁ g₂ : HeisenbergGroup d R Q invTwo}
    (hv : g₁.vec = g₂.vec) (hc : g₁.central = g₂.central) : g₁ = g₂ := by
  cases g₁
  cases g₂
  congr
/-- Half-form group law on `HeisenbergGroup d R Q invTwo` twisted by `invTwo * ⟨·, ·⟩_Q`. -/
scoped instance instGroupHeisenberg {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (invTwo : Rˣ) :
    Group (HeisenbergGroup d R Q invTwo) where
  one := ⟨0, 0⟩
  mul g h := ⟨g.vec + h.vec, g.central + h.central + (invTwo : R) * symplecticPairing Q g.vec h.vec⟩
  inv g := ⟨-g.vec, -g.central⟩
  mul_assoc a b c := by
    apply heisenbergGroup_ext (add_assoc a.vec b.vec c.vec)
    change (a.central + b.central + (invTwo : R) * symplecticPairing Q a.vec b.vec) + c.central +
        (invTwo : R) * symplecticPairing Q (a.vec + b.vec) c.vec =
      a.central + (b.central + c.central + (invTwo : R) * symplecticPairing Q b.vec c.vec) +
        (invTwo : R) * symplecticPairing Q a.vec (b.vec + c.vec)
    rw [(symplecticPairing_biadditive Q a.vec b.vec c.vec c.vec).1,
      (symplecticPairing_biadditive Q a.vec a.vec b.vec c.vec).2]
    ring
  one_mul a := by
    apply heisenbergGroup_ext (zero_add a.vec)
    change 0 + a.central + (invTwo : R) * symplecticPairing Q 0 a.vec = a.central
    rw [symplecticPairing_zero_left, mul_zero, add_zero, zero_add]
  mul_one a := by
    apply heisenbergGroup_ext (add_zero a.vec)
    change a.central + 0 + (invTwo : R) * symplecticPairing Q a.vec 0 = a.central
    rw [symplecticPairing_zero_right, mul_zero, add_zero, add_zero]
  inv_mul_cancel a := by
    apply heisenbergGroup_ext (neg_add_cancel a.vec)
    change -a.central + a.central + (invTwo : R) * symplecticPairing Q (-a.vec) a.vec = 0
    rw [symplecticPairing_neg_left, symplecticPairing_self_zero, neg_zero, mul_zero, add_zero,
      neg_add_cancel]
private theorem heisenberg_one_vec {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (invTwo : Rˣ) :
    (1 : HeisenbergGroup d R Q invTwo).vec = 0 := rfl
private theorem heisenberg_one_central {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin d) (Fin d) R) (invTwo : Rˣ) :
    (1 : HeisenbergGroup d R Q invTwo).central = 0 := rfl
private theorem heisenberg_inv_vec {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} (g : HeisenbergGroup d R Q invTwo) :
    (g⁻¹).vec = -g.vec := rfl
private theorem heisenberg_inv_central {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} (g : HeisenbergGroup d R Q invTwo) :
    (g⁻¹).central = -g.central := rfl
@[scoped simp] theorem heisenberg_mul_vec {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} (g h : HeisenbergGroup d R Q invTwo) :
    (g * h).vec = g.vec + h.vec := rfl
@[scoped simp] theorem heisenberg_mul_central {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} (g h : HeisenbergGroup d R Q invTwo) :
    (g * h).central = g.central + h.central + (invTwo : R) * symplecticPairing Q g.vec h.vec := rfl
private theorem heisenberg_commutator_raw {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} (g h : HeisenbergGroup d R Q invTwo) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, (2 : R) * ((invTwo : R) * symplecticPairing Q g.vec h.vec)⟩ := by
  apply heisenbergGroup_ext
  · simp only [heisenberg_mul_vec, heisenberg_inv_vec]
    abel
  · simp only [heisenberg_mul_central, heisenberg_mul_vec, heisenberg_inv_central,
      heisenberg_inv_vec]
    have hp1 : symplecticPairing Q (g.vec + h.vec) (-g.vec) = symplecticPairing Q g.vec h.vec := by
      rw [(symplecticPairing_biadditive Q g.vec h.vec (-g.vec) (-g.vec)).1,
        symplecticPairing_neg_right, symplecticPairing_neg_right, symplecticPairing_self_zero,
        neg_zero, zero_add, symplecticPairing_anticomm Q h.vec g.vec, neg_neg]
    have hp2 : symplecticPairing Q (g.vec + h.vec + -g.vec) (-h.vec) = 0 := by
      have hv : g.vec + h.vec + -g.vec = h.vec := by abel
      rw [hv, symplecticPairing_neg_right, symplecticPairing_self_zero, neg_zero]
    rw [hp1, hp2, mul_zero, add_zero]
    ring
theorem heisenberg_commutator_eq {d : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin d) (Fin d) R} {invTwo : Rˣ} (hTwo : (2 : R) * (invTwo : R) = 1)
    (g h : HeisenbergGroup d R Q invTwo) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, symplecticPairing Q g.vec h.vec⟩ := by
  rw [heisenberg_commutator_raw, ← mul_assoc, hTwo, one_mul]
theorem mem_center_heisenberg_iff {d : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix.GeneralLinearGroup (Fin d) R) {invTwo : Rˣ} (hTwo : (2 : R) * (invTwo : R) = 1)
    (z : HeisenbergGroup d R Q.1 invTwo) :
    z ∈ Subgroup.center (HeisenbergGroup d R Q.1 invTwo) ↔ z.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hz => ?_, fun hz g => ?_⟩
  · rw [← symplecticPairing_nondegenerate Q z.vec]
    intro y
    have hc := congrArg HeisenbergGroup.central (hz ⟨y, 0⟩)
    simp only [heisenberg_mul_central] at hc
    rw [symplecticPairing_anticomm Q.1 y z.vec] at hc
    have hdiff : ((2 : R) * (invTwo : R)) * symplecticPairing Q.1 z.vec y = 0 := by
      linear_combination -hc
    rwa [hTwo, one_mul] at hdiff
  · apply heisenbergGroup_ext
    · simp only [heisenberg_mul_vec, hz, add_zero, zero_add]
    · simp only [heisenberg_mul_central, hz, symplecticPairing_zero_left,
        symplecticPairing_zero_right, mul_zero, add_zero]
      exact add_comm g.central z.central

/-! ### 3. Nontrivial Additive Character `psiChar` on `ZMod q` and Lattice Orthogonality -/
/-- Nonzero congruence modulus `(q : ℝ)` packaged as an explicit unit in `ℝˣ`. -/
def modulusRealUnit (q : ℕ) (hq : 3 ≤ q) : ℝˣ :=
  Units.mk0 (q : ℝ) (Nat.cast_ne_zero.mpr (by omega))
@[scoped simp] theorem modulusRealUnit_mul_inv (q : ℕ) (hq : 3 ≤ q) :
    (modulusRealUnit q hq : ℝ) * (((modulusRealUnit q hq)⁻¹ : ℝˣ) : ℝ) = 1 :=
  congrArg Units.val (mul_inv_cancel (modulusRealUnit q hq))
/-- Real phase angle `2 π · t.val / q` of the standard additive character on `ZMod q`. -/
def psiAngle (q : ℕ) (hq : 3 ≤ q) (t : ZMod q) : ℝ :=
  2 * Real.pi * (t.val : ℝ) * (((modulusRealUnit q hq)⁻¹ : ℝˣ) : ℝ)
@[scoped simp] theorem psiAngle_zero (q : ℕ) (hq : 3 ≤ q) : psiAngle q hq 0 = 0 := by
  simp [psiAngle]
/-- Unit-valued standard additive character `t ↦ exp(2 π i · t.val / q)` from `ZMod q` to `ℂˣ`. -/
def psiUnit (q : ℕ) (hq : 3 ≤ q) (t : ZMod q) : ℂˣ :=
  Units.mk0 (Complex.exp ((psiAngle q hq t : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
/-- Standard complex additive character `t ↦ exp(2 π i · t.val / q)` on `ZMod q`. -/
def psiChar (q : ℕ) (hq : 3 ≤ q) (t : ZMod q) : ℂ := (psiUnit q hq t : ℂ)
@[scoped simp] theorem psiChar_zero (q : ℕ) (hq : 3 ≤ q) : psiChar q hq 0 = 1 := by
  simp [psiChar, psiUnit]
theorem psiChar_add (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q) :
    psiChar q hq (a + b) = psiChar q hq a * psiChar q hq b := by
  unfold psiChar psiUnit
  simp only [Units.val_mk0, ← Complex.exp_add]
  rw [← add_mul, ← Complex.ofReal_add]
  have ha : a.val < q := ZMod.val_lt a
  have hb : b.val < q := ZMod.val_lt b
  have hqinv : (q : ℝ) * (((modulusRealUnit q hq)⁻¹ : ℝˣ) : ℝ) = 1 := modulusRealUnit_mul_inv q hq
  by_cases hlt : a.val + b.val < q
  · have hval : (a + b).val = a.val + b.val := by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    have hang : psiAngle q hq (a + b) = psiAngle q hq a + psiAngle q hq b := by
      unfold psiAngle
      rw [hval]
      push_cast
      ring
    rw [hang]
  · have hge : q ≤ a.val + b.val := Nat.le_of_not_lt hlt
    have hval : (a + b).val + q = a.val + b.val := by
      rw [ZMod.val_add, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
    have hvalR : (a.val : ℝ) + (b.val : ℝ) = ((a + b).val : ℝ) + (q : ℝ) := by
      exact_mod_cast hval.symm
    have hang : psiAngle q hq a + psiAngle q hq b = psiAngle q hq (a + b) + 2 * Real.pi := by
      unfold psiAngle
      linear_combination
        2 * Real.pi * (((modulusRealUnit q hq)⁻¹ : ℝˣ) : ℝ) * hvalR + 2 * Real.pi * hqinv
    rw [hang, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
theorem psiUnit_add (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a b : ZMod q) :
    psiUnit q hq (a + b) = psiUnit q hq a * psiUnit q hq b :=
  Units.ext (psiChar_add q hq a b)
@[scoped simp] theorem psiChar_norm (q : ℕ) (hq : 3 ≤ q) (a : ZMod q) : ‖psiChar q hq a‖ = 1 := by
  simpa only [psiChar, psiUnit, Units.val_mk0] using Complex.norm_exp_ofReal_mul_I (psiAngle q hq a)
private theorem psiChar_neg (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a : ZMod q) :
    psiChar q hq (-a) * psiChar q hq a = 1 := by
  rw [← psiChar_add, neg_add_cancel, psiChar_zero]
@[scoped simp] theorem star_psiChar (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a : ZMod q) :
    starRingEnd ℂ (psiChar q hq a) = psiChar q hq (-a) := by
  have hconj : psiChar q hq a * starRingEnd ℂ (psiChar q hq a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, psiChar_norm, one_pow, Complex.ofReal_one]
  have hneg : psiChar q hq a * psiChar q hq (-a) = 1 := by
    rw [← psiChar_add, add_neg_cancel, psiChar_zero]
  exact mul_left_cancel₀ (psiUnit q hq a).ne_zero (hconj.trans hneg.symm)
theorem psiChar_ne_one_of_ne_zero (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {a : ZMod q} (ha : a ≠ 0) : psiChar q hq a ≠ 1 := by
  intro h1
  unfold psiChar psiUnit at h1
  simp only [Units.val_mk0, Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hI : (psiAngle q hq a : ℂ) * Complex.I =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hn
  have him := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
  unfold psiAngle at him
  have hqinv : (((modulusRealUnit q hq)⁻¹ : ℝˣ) : ℝ) * (q : ℝ) = 1 :=
    congrArg Units.val (inv_mul_cancel (modulusRealUnit q hq))
  have hcancel : (2 * Real.pi) * ((a.val : ℝ) * (((modulusRealUnit q hq)⁻¹ : ℝˣ) : ℝ)) =
      (2 * Real.pi) * (n : ℝ) := by linear_combination him
  have heqR := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hcancel
  have hmulR : (a.val : ℝ) = (n : ℝ) * (q : ℝ) := by
    linear_combination -(a.val : ℝ) * hqinv + (q : ℝ) * heqR
  have hcastZ : ((a.val : ℤ) : ℝ) = ((n * (q : ℤ) : ℤ) : ℝ) := by
    push_cast
    exact hmulR
  have hmulZ : (a.val : ℤ) = n * (q : ℤ) := Int.cast_injective hcastZ
  have hav_pos : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha ((ZMod.val_eq_zero a).mp hv))
  have hav_lt : a.val < q := ZMod.val_lt a
  by_cases hn0 : n ≤ 0
  · have hle : n * (q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (by omega)
    omega
  · have hge : 1 * (q : ℤ) ≤ n * (q : ℤ) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
theorem sum_psiChar_zmod (q : ℕ) [NeZero q] (hq : 3 ≤ q) (a : ZMod q) :
    (∑ t : ZMod q, psiChar q hq (a * t)) = if a = 0 then (q : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha, ZMod.card]
  · have hshift : (∑ t : ZMod q, psiChar q hq (a * t)) =
        (∑ t : ZMod q, psiChar q hq (a * t)) * psiChar q hq a := by
      rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
        (fun t => psiChar q hq (a * t))]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Equiv.coe_addRight, mul_add, mul_one, psiChar_add]
    have hzero : (∑ t : ZMod q, psiChar q hq (a * t)) * (psiChar q hq a - 1) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_right fun h =>
      psiChar_ne_one_of_ne_zero q hq ha (sub_eq_zero.mp h)
theorem sum_psiChar_dot (d q : ℕ) [NeZero q] (hq : 3 ≤ q) (u : Fin d → ZMod q) :
    (∑ x : Fin d → ZMod q, psiChar q hq (dotProduct u x)) =
      if u = 0 then (q : ℂ) ^ d else 0 := by
  split_ifs with hu
  · simp [hu, ZMod.card]
  · rcases Function.ne_iff.mp hu with ⟨i, hi⟩
    have hshift : (∑ x : Fin d → ZMod q, psiChar q hq (dotProduct u x)) =
        (∑ x : Fin d → ZMod q, psiChar q hq (dotProduct u x)) * psiChar q hq (u i) := by
      rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod q)))
        (fun x => psiChar q hq (dotProduct u x))]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Equiv.coe_addRight, dotProduct_add, dotProduct_single, mul_one, psiChar_add]
    have hzero : (∑ x : Fin d → ZMod q, psiChar q hq (dotProduct u x)) *
        (psiChar q hq (u i) - 1) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_right fun h =>
      psiChar_ne_one_of_ne_zero q hq hi (sub_eq_zero.mp h)

/-! ### 4. Lattice Inner Product and Schrodinger-Lattice Heisenberg Operators -/
/-- Dirac indicator basis vector `δ_a` at `a ∈ (Fin d → ZMod q)`. -/
def deltaVec {d q : ℕ} (a : Fin d → ZMod q) : (Fin d → ZMod q) → ℂ :=
  fun x => if x = a then 1 else 0
@[scoped simp] theorem deltaVec_self {d q : ℕ} (a : Fin d → ZMod q) : deltaVec a a = 1 := by
  simp [deltaVec]
theorem deltaVec_ne {d q : ℕ} {a x : Fin d → ZMod q} (hx : x ≠ a) : deltaVec a x = 0 := by
  simp [deltaVec, hx]
private theorem sum_deltaVec_expansion {d q : ℕ} [NeZero q]
    (f : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) :
    (∑ a : Fin d → ZMod q, f a * deltaVec a x) = f x := by simp [deltaVec]
private theorem fun_eq_sum_deltaVec {d q : ℕ} [NeZero q] (f : (Fin d → ZMod q) → ℂ) :
    f = ∑ a : Fin d → ZMod q, f a • deltaVec a := by
  ext x
  rw [Finset.sum_apply]
  simp [Pi.smul_apply, smul_eq_mul, deltaVec]
/-- Complex Hermitian inner product on `(Fin d → ZMod q) → ℂ`. -/
def latticeInner {d q : ℕ} [NeZero q] (f₁ f₂ : (Fin d → ZMod q) → ℂ) : ℂ :=
  ∑ x : Fin d → ZMod q, starRingEnd ℂ (f₁ x) * f₂ x
theorem latticeInner_sesquilinear {d q : ℕ} [NeZero q] (c : ℂ)
    (f₁ f₂ f₃ : (Fin d → ZMod q) → ℂ) :
    starRingEnd ℂ (latticeInner f₁ f₂) = latticeInner f₂ f₁ ∧
      latticeInner f₁ (f₂ + f₃) = latticeInner f₁ f₂ + latticeInner f₁ f₃ ∧
      latticeInner f₁ (c • f₂) = c * latticeInner f₁ f₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [latticeInner, latticeInner, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  · rw [latticeInner, latticeInner, latticeInner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp [Pi.add_apply, mul_add]
  · rw [latticeInner, latticeInner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
@[scoped simp] theorem latticeInner_deltaVec {d q : ℕ} [NeZero q] (a b : Fin d → ZMod q) :
    latticeInner (deltaVec a) (deltaVec b) = if a = b then 1 else 0 := by
  unfold latticeInner deltaVec
  split_ifs with hab
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa
      simp [hxa]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · refine Finset.sum_eq_zero fun x _ => ?_
    obtain rfl | hxa := eq_or_ne x a
    · simp [hab]
    · simp [hxa]
theorem latticeInner_self_eq_zero_iff {d q : ℕ} [NeZero q] (f : (Fin d → ZMod q) → ℂ) :
    latticeInner f f = 0 ↔ f = 0 := by
  refine ⟨fun h0 => ?_, fun hf => by simp [hf, latticeInner]⟩
  have hre : (latticeInner f f).re = 0 := by rw [h0, Complex.zero_re]
  rw [latticeInner, Complex.re_sum] at hre
  have hnn : ∀ x ∈ (Finset.univ : Finset (Fin d → ZMod q)),
      0 ≤ (starRingEnd ℂ (f x) * f x).re := fun x _ => by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg (f x)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
  ext x
  have hx := hall x (Finset.mem_univ x)
  rwa [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hx
/-- Lattice translation operator `(T_u f)(x) = f(x + u)` on `(Fin d → ZMod q) → ℂ`. -/
def translateOp {d q : ℕ} (u : Fin d → ZMod q) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f x := f (x + u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[scoped simp] theorem translateOp_apply {d q : ℕ} (u : Fin d → ZMod q)
    (f : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) : translateOp u f x = f (x + u) := rfl
theorem translateOp_zero_and_add {d q : ℕ} (u₁ u₂ : Fin d → ZMod q) (f : (Fin d → ZMod q) → ℂ) :
    translateOp (0 : Fin d → ZMod q) f = f ∧
      translateOp u₁ (translateOp u₂ f) = translateOp (u₁ + u₂) f :=
  ⟨funext fun x => by simp [translateOp], funext fun x => by simp [translateOp, add_assoc]⟩
theorem translateOp_deltaVec {d q : ℕ} (u a : Fin d → ZMod q) :
    translateOp u (deltaVec a) = deltaVec (a - u) := by
  ext x
  simp only [translateOp_apply, deltaVec]
  obtain rfl | h := eq_or_ne x (a - u)
  · simp [sub_add_cancel]
  · have hx : x + u ≠ a := fun hxu => h (eq_sub_iff_add_eq.mpr hxu)
    simp only [hx, h, ↓reduceIte]
/-- Dual character twist operator `(M_{Q, v} f)(x) = ψ_q(x ⬝ᵥ Q v) f(x)`. -/
def twistOp {d : ℕ} (q : ℕ) (hq : 3 ≤ q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) (v : Fin d → ZMod q) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f x := psiChar q hq (dotProduct x (Q.mulVec v)) * f x
  map_add' f g := funext fun x => mul_add _ (f x) (g x)
  map_smul' c f := funext fun x => mul_left_comm _ c (f x)
@[scoped simp] theorem twistOp_apply {d : ℕ} (q : ℕ) (hq : 3 ≤ q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) (v : Fin d → ZMod q)
    (f : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) :
    twistOp q hq Q v f x = psiChar q hq (dotProduct x (Q.mulVec v)) * f x := rfl
theorem twistOp_zero_and_add {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) (v₁ v₂ : Fin d → ZMod q) (f : (Fin d → ZMod q) → ℂ) :
    twistOp q hq Q 0 f = f ∧
      twistOp q hq Q v₁ (twistOp q hq Q v₂ f) = twistOp q hq Q (v₁ + v₂) f :=
  ⟨funext fun x => by simp [twistOp], funext fun x => by
    simp only [twistOp_apply, Matrix.mulVec_add, dotProduct_add, psiChar_add]
    ring⟩
/-- Central phase operator `(Z_t f)(x) = ψ_q(t) f(x)`. -/
def centralTwistOp {d : ℕ} (q : ℕ) (hq : 3 ≤ q) (t : ZMod q) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f x := psiChar q hq t * f x
  map_add' f g := funext fun x => mul_add _ (f x) (g x)
  map_smul' c f := funext fun x => mul_left_comm _ c (f x)
theorem weyl_commutation {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) (u v : Fin d → ZMod q) (f : (Fin d → ZMod q) → ℂ) :
    translateOp u (twistOp q hq Q v f) =
        psiChar q hq (dotProduct u (Q.mulVec v)) • twistOp q hq Q v (translateOp u f) ∧
      twistOp q hq Q v (translateOp u f) =
        psiChar q hq (symplecticPairing Q (Sum.elim 0 v) (Sum.elim u 0)) •
          translateOp u (twistOp q hq Q v f) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [translateOp_apply, twistOp_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct,
      psiChar_add]
    ring
  · rw [symplecticPairing_elim]
    simp only [twistOp_apply, translateOp_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_zero,
      dotProduct_zero, zero_sub, add_dotProduct, psiChar_add]
    linear_combination -psiChar q hq (dotProduct x (Q.mulVec v)) * f (x + u) *
      psiChar_neg q hq (dotProduct u (Q.mulVec v))
theorem latticeInner_weyl_unitary {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) (u v : Fin d → ZMod q)
    (f₁ f₂ : (Fin d → ZMod q) → ℂ) :
    latticeInner (translateOp u f₁) (translateOp u f₂) = latticeInner f₁ f₂ ∧
      latticeInner (twistOp q hq Q v f₁) (twistOp q hq Q v f₂) = latticeInner f₁ f₂ := by
  refine ⟨Equiv.sum_comp (Equiv.addRight u) (fun x => starRingEnd ℂ (f₁ x) * f₂ x),
    Finset.sum_congr rfl fun x _ => ?_⟩
  simp only [twistOp_apply, map_mul, star_psiChar]
  linear_combination (starRingEnd ℂ) (f₁ x) * f₂ x * psiChar_neg q hq (dotProduct x (Q.mulVec v))
/-- Full Lion-Perrin Schrodinger-lattice operator of `HeisenbergGroup` on `(Fin d → ZMod q) → ℂ`. -/
def schrodingerOp {d : ℕ} (q : ℕ) (hq : 3 ≤ q) (hqOdd : Odd q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q))
    (g : HeisenbergGroup d (ZMod q) Q (halfModUnit q hqOdd)) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f x :=
    psiChar q hq (g.central + dotProduct x (Q.mulVec (g.vec ∘ Sum.inr)) +
      (halfModUnit q hqOdd : ZMod q) * dotProduct (g.vec ∘ Sum.inl) (Q.mulVec (g.vec ∘ Sum.inr))) *
      f (x + (g.vec ∘ Sum.inl))
  map_add' f₁ f₂ := funext fun _ => mul_add _ (f₁ _) (f₂ _)
  map_smul' c f := funext fun _ => mul_left_comm _ c (f _)
/-- Group homomorphism `HeisenbergGroup →* Module.End ℂ ((Fin d → ZMod q) → ℂ)`. -/
def schrodingerHom {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hqOdd : Odd q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) :
    HeisenbergGroup d (ZMod q) Q (halfModUnit q hqOdd) →*
      Module.End ℂ ((Fin d → ZMod q) → ℂ) where
  toFun := schrodingerOp q hq hqOdd Q
  map_one' := LinearMap.ext fun f => funext fun x => by
    simp [schrodingerOp, heisenberg_one_vec, heisenberg_one_central]
  map_mul' g₁ g₂ := LinearMap.ext fun f => funext fun x => by
    change schrodingerOp q hq hqOdd Q (g₁ * g₂) f x =
      schrodingerOp q hq hqOdd Q g₁ (schrodingerOp q hq hqOdd Q g₂ f) x
    simp only [schrodingerOp, LinearMap.coe_mk, AddHom.coe_mk, heisenberg_mul_central,
      heisenberg_mul_vec]
    set κ : ZMod q := (halfModUnit q hqOdd : ZMod q)
    set u₁ := g₁.vec ∘ Sum.inl
    set v₁ := g₁.vec ∘ Sum.inr
    set u₂ := g₂.vec ∘ Sum.inl
    set v₂ := g₂.vec ∘ Sum.inr
    have hinl : (g₁.vec + g₂.vec) ∘ Sum.inl = u₁ + u₂ := rfl
    have hinr : (g₁.vec + g₂.vec) ∘ Sum.inr = v₁ + v₂ := rfl
    have hpair : symplecticPairing Q g₁.vec g₂.vec =
        dotProduct u₁ (Q.mulVec v₂) - dotProduct u₂ (Q.mulVec v₁) := by
      nth_rw 1 [sum_elim_decomp g₁.vec, sum_elim_decomp g₂.vec]
      exact symplecticPairing_elim Q u₁ v₁ u₂ v₂
    rw [hinl, hinr, hpair]
    have hphase : g₁.central + g₂.central + κ * (dotProduct u₁ (Q.mulVec v₂) -
          dotProduct u₂ (Q.mulVec v₁)) + dotProduct x (Q.mulVec (v₁ + v₂)) +
        κ * dotProduct (u₁ + u₂) (Q.mulVec (v₁ + v₂)) =
        (g₁.central + dotProduct x (Q.mulVec v₁) + κ * dotProduct u₁ (Q.mulVec v₁)) +
          (g₂.central + dotProduct (x + u₁) (Q.mulVec v₂) + κ * dotProduct u₂ (Q.mulVec v₂)) := by
      simp only [κ, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      linear_combination dotProduct u₁ (Q.mulVec v₂) * two_mul_halfModUnit q hqOdd
    rw [hphase, psiChar_add, add_assoc x u₁ u₂, mul_assoc]
theorem schrodingerHom_mul_apply {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hqOdd : Odd q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q))
    (g₁ g₂ : HeisenbergGroup d (ZMod q) Q (halfModUnit q hqOdd)) (f : (Fin d → ZMod q) → ℂ) :
    schrodingerHom q hq hqOdd Q (g₁ * g₂) f =
      schrodingerOp q hq hqOdd Q g₁ (schrodingerOp q hq hqOdd Q g₂ f) := by
  rw [map_mul]
  rfl
theorem schrodingerOp_generators {d : ℕ} (q : ℕ) (hq : 3 ≤ q) (hqOdd : Odd q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q)) (u v : Fin d → ZMod q) (t : ZMod q) :
    schrodingerOp q hq hqOdd Q ⟨Sum.elim u 0, 0⟩ = translateOp u ∧
      schrodingerOp q hq hqOdd Q ⟨Sum.elim 0 v, 0⟩ = twistOp q hq Q v ∧
      schrodingerOp q hq hqOdd Q ⟨0, t⟩ = centralTwistOp q hq t :=
  ⟨LinearMap.ext fun f => funext fun x => by simp [schrodingerOp],
    LinearMap.ext fun f => funext fun x => by simp [schrodingerOp, twistOp],
    LinearMap.ext fun f => funext fun x => by simp [schrodingerOp, centralTwistOp]⟩
theorem latticeInner_schrodingerOp {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hqOdd : Odd q)
    (Q : Matrix (Fin d) (Fin d) (ZMod q))
    (g : HeisenbergGroup d (ZMod q) Q (halfModUnit q hqOdd)) (f₁ f₂ : (Fin d → ZMod q) → ℂ) :
    latticeInner (schrodingerOp q hq hqOdd Q g f₁) (schrodingerOp q hq hqOdd Q g f₂) =
      latticeInner f₁ f₂ := by
  unfold latticeInner schrodingerOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, star_psiChar]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (Equiv.sum_comp (Equiv.addRight (g.vec ∘ Sum.inl)) (fun x => (starRingEnd ℂ) (f₁ x) * f₂ x))
  dsimp only [Equiv.coe_addRight]
  set θ : ZMod q := g.central + dotProduct x (Q.mulVec (g.vec ∘ Sum.inr)) +
    (halfModUnit q hqOdd : ZMod q) * dotProduct (g.vec ∘ Sum.inl) (Q.mulVec (g.vec ∘ Sum.inr))
  linear_combination
    (starRingEnd ℂ) (f₁ (x + g.vec ∘ Sum.inl)) * f₂ (x + g.vec ∘ Sum.inl) * psiChar_neg q hq θ

/-! ### 5. Normalized Lattice Fourier Transform, Weil Operators, and Schur Irreducibility -/
/-- Nonzero normalization denominator `(√q)^d` packaged in `ℂˣ`. -/
def fourierDenomUnit (d q : ℕ) (hq : 3 ≤ q) : ℂˣ :=
  Units.mk0 ((Real.sqrt (q : ℝ) : ℂ) ^ d)
    (pow_ne_zero d (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))))
theorem fourierDenomUnit_sq (d q : ℕ) (hq : 3 ≤ q) :
    (fourierDenomUnit d q hq : ℂ) * (fourierDenomUnit d q hq : ℂ) = (q : ℂ) ^ d := by
  have hmul : (Real.sqrt (q : ℝ) : ℂ) * (Real.sqrt (q : ℝ) : ℂ) = (q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg q)
  simp only [fourierDenomUnit, Units.val_mk0, ← mul_pow, hmul]
/-- Unitary Fourier normalization factor `(√q)^{-d}` in `ℂ`. -/
def fourierScale (d q : ℕ) (hq : 3 ≤ q) : ℂ := (((fourierDenomUnit d q hq)⁻¹ : ℂˣ) : ℂ)
private theorem fourierScale_mul_self_mul_pow (d q : ℕ) (hq : 3 ≤ q) :
    fourierScale d q hq * fourierScale d q hq * (q : ℂ) ^ d = 1 := by
  have hinv : fourierScale d q hq * (fourierDenomUnit d q hq : ℂ) = 1 :=
    congrArg Units.val (inv_mul_cancel (fourierDenomUnit d q hq))
  rw [← fourierDenomUnit_sq d q hq]
  linear_combination (fourierScale d q hq * (fourierDenomUnit d q hq : ℂ) + 1) * hinv
@[scoped simp] theorem star_fourierScale (d q : ℕ) (hq : 3 ≤ q) :
    starRingEnd ℂ (fourierScale d q hq) = fourierScale d q hq := by
  have hinv : fourierScale d q hq * (fourierDenomUnit d q hq : ℂ) = 1 :=
    congrArg Units.val (inv_mul_cancel (fourierDenomUnit d q hq))
  have hconj := congrArg (starRingEnd ℂ) hinv
  have hdenom : starRingEnd ℂ (fourierDenomUnit d q hq : ℂ) = (fourierDenomUnit d q hq : ℂ) := by
    simp [fourierDenomUnit, Complex.conj_ofReal]
  rw [map_mul, map_one, hdenom] at hconj
  exact mul_right_cancel₀ (fourierDenomUnit d q hq).ne_zero (hconj.trans hinv.symm)
/-- Normalized finite lattice Fourier transform on `(Fin d → ZMod q) → ℂ`. -/
def latticeFourierOp (d q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f y := fourierScale d q hq * ∑ x : Fin d → ZMod q, psiChar q hq (dotProduct x y) * f x
  map_add' f g := funext fun y => by
    simp only [Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (fourierScale d q hq * ·) (Finset.sum_congr rfl fun _ _ => by ring)
  map_smul' c f := funext fun y => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
@[scoped simp] theorem latticeFourierOp_deltaVec_zero (d q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (y : Fin d → ZMod q) : latticeFourierOp d q hq (deltaVec 0) y = fourierScale d q hq := by
  simp [latticeFourierOp, deltaVec]
theorem latticeFourierOp_deltaVec_ne (d q : ℕ) [NeZero q] (hd : 1 ≤ d) (hq : 3 ≤ q) :
    latticeFourierOp d q hq (deltaVec 0) ≠ deltaVec 0 := by
  intro heq
  let i₀ : Fin d := ⟨0, by omega⟩
  let y₀ : Fin d → ZMod q := Pi.single i₀ 1
  have hy₀ : y₀ ≠ 0 := fun hz => by
    have hval := congrArg ZMod.val (congrFun hz i₀)
    simp only [y₀, Pi.single_eq_same, Pi.zero_apply] at hval
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    omega
  have hlhs := congrFun heq y₀
  rw [latticeFourierOp_deltaVec_zero, deltaVec_ne hy₀] at hlhs
  exact ((fourierDenomUnit d q hq)⁻¹).ne_zero hlhs
/-- Normalized symplectic Fourier transform on `(Fin d ⊕ Fin d) → ZMod q`, scaled by `q^{-d}`. -/
def symplecticFourierOp (d q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    (((Fin d ⊕ Fin d) → ZMod q) → ℂ) →ₗ[ℂ] (((Fin d ⊕ Fin d) → ZMod q) → ℂ) where
  toFun F w := (fourierScale d q hq * fourierScale d q hq) *
    ∑ z : (Fin d ⊕ Fin d) → ZMod q,
      psiChar q hq (symplecticPairing (1 : Matrix (Fin d) (Fin d) (ZMod q)) z w) * F z
  map_add' F G := funext fun w => by
    simp only [Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => by ring)
  map_smul' c F := funext fun w => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
/-- Indicator `1_{L_X}` of the self-dual Lagrangian lattice `L_X = (Fin d → ZMod q) ⊕ 0`. -/
def lagrangianIndicator (d q : ℕ) : ((Fin d ⊕ Fin d) → ZMod q) → ℂ :=
  fun z => if z ∘ Sum.inr = 0 then 1 else 0
theorem symplecticFourier_lagrangian (d q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    symplecticFourierOp d q hq (lagrangianIndicator d q) = lagrangianIndicator d q := by
  ext w
  unfold symplecticFourierOp lagrangianIndicator
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let ev : ((Fin d → ZMod q) × (Fin d → ZMod q)) ≃ ((Fin d ⊕ Fin d) → ZMod q) :=
    (Equiv.sumArrowEquivProdArrow (Fin d) (Fin d) (ZMod q)).symm
  rw [← Equiv.sum_comp ev, Fintype.sum_prod_type]
  have dinner : ∀ x₁ : Fin d → ZMod q,
      (∑ x₂ : Fin d → ZMod q, psiChar q hq (symplecticPairing 1 (ev (x₁, x₂)) w) *
        (if (ev (x₁, x₂)) ∘ Sum.inr = 0 then (1 : ℂ) else 0)) =
        psiChar q hq (dotProduct (w ∘ Sum.inr) x₁) := fun x₁ => by
    rw [Finset.sum_eq_single 0]
    · have he1 : ev (x₁, 0) = Sum.elim x₁ 0 := sum_elim_decomp (ev (x₁, 0))
      rw [he1, Sum.elim_comp_inr]
      simp only [↓reduceIte, mul_one]
      nth_rw 1 [sum_elim_decomp w]
      rw [symplecticPairing_elim, Matrix.one_mulVec, Matrix.mulVec_zero, dotProduct_zero, sub_zero,
        dotProduct_comm]
    · intro x₂ _ hx₂
      have hinr : (ev (x₁, x₂)) ∘ Sum.inr = x₂ := rfl
      simp only [hinr, hx₂, ↓reduceIte, mul_zero]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  rw [Finset.sum_congr rfl fun x₁ _ => dinner x₁, sum_psiChar_dot]
  split_ifs
  · exact fourierScale_mul_self_mul_pow d q hq
  · exact mul_zero _
theorem latticeFourierOp_weyl (d q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (u v : Fin d → ZMod q) (f : (Fin d → ZMod q) → ℂ) :
    latticeFourierOp d q hq (translateOp u f) = twistOp q hq 1 (-u) (latticeFourierOp d q hq f) ∧
      latticeFourierOp d q hq (twistOp q hq 1 v f) =
        translateOp v (latticeFourierOp d q hq f) := by
  refine ⟨funext fun y => ?_, funext fun y => ?_⟩
  · unfold latticeFourierOp twistOp translateOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mulVec]
    have hsub : (∑ x : Fin d → ZMod q, psiChar q hq (dotProduct x y) * f (x + u)) =
        ∑ z : Fin d → ZMod q, psiChar q hq (dotProduct (z - u) y) * f z := by
      refine (Finset.sum_congr rfl fun x _ => ?_).trans
        (Equiv.sum_comp (Equiv.addRight u) (fun z => psiChar q hq (dotProduct (z - u) y) * f z))
      dsimp only [Equiv.coe_addRight]
      rw [add_sub_cancel_right]
    rw [hsub]
    calc
      fourierScale d q hq * ∑ z : Fin d → ZMod q, psiChar q hq (dotProduct (z - u) y) * f z
        = fourierScale d q hq * ∑ z : Fin d → ZMod q,
            psiChar q hq (dotProduct y (-u)) * (psiChar q hq (dotProduct z y) * f z) := by
            congr 1
            refine Finset.sum_congr rfl fun z _ => ?_
            have hd : dotProduct (z - u) y = dotProduct y (-u) + dotProduct z y := by
              rw [sub_eq_add_neg, add_dotProduct, dotProduct_comm (-u) y, add_comm]
            rw [hd, psiChar_add]
            ring
      _ = _ := by
            rw [← Finset.mul_sum]
            ring
  · unfold latticeFourierOp twistOp translateOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dotProduct_add, psiChar_add]
    ring
theorem latticeFourierOp_inversion (d q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (f : (Fin d → ZMod q) → ℂ) (z : Fin d → ZMod q) :
    latticeFourierOp d q hq (latticeFourierOp d q hq f) z = f (-z) := by
  unfold latticeFourierOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  set s := fourierScale d q hq
  have hexpand :
      s * ∑ y : Fin d → ZMod q, psiChar q hq (dotProduct y z) *
          (s * ∑ x : Fin d → ZMod q, psiChar q hq (dotProduct x y) * f x) =
        (s * s) * ∑ x : Fin d → ZMod q,
          f x * ∑ y : Fin d → ZMod q, psiChar q hq (dotProduct (x + z) y) := by
    calc
      _ = (s * s) * ∑ y : Fin d → ZMod q, ∑ x : Fin d → ZMod q,
            f x * psiChar q hq (dotProduct (x + z) y) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [add_dotProduct, dotProduct_comm z y, psiChar_add]
          ring
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hsum :
      (∑ x : Fin d → ZMod q, f x * ∑ y : Fin d → ZMod q, psiChar q hq (dotProduct (x + z) y)) =
        f (-z) * (q : ℂ) ^ d := by
    rw [Finset.sum_eq_single (-z)]
    · rw [neg_add_cancel, sum_psiChar_dot]
      simp only [↓reduceIte]
    · intro x _ hx
      have hxz : x + z ≠ 0 := fun h0 => hx (eq_neg_of_add_eq_zero_left h0)
      rw [sum_psiChar_dot]
      simp only [hxz, ↓reduceIte, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (-z)))
  rw [hexpand, hsum]
  dsimp only [s]
  linear_combination f (-z) * fourierScale_mul_self_mul_pow d q hq
theorem latticeFourierOp_fourth_power (d q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (f : (Fin d → ZMod q) → ℂ) :
    latticeFourierOp d q hq
      (latticeFourierOp d q hq (latticeFourierOp d q hq (latticeFourierOp d q hq f))) = f :=
  funext fun x => by rw [latticeFourierOp_inversion, latticeFourierOp_inversion, neg_neg]
theorem latticeInner_latticeFourierOp (d q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (f₁ f₂ : (Fin d → ZMod q) → ℂ) :
    latticeInner (latticeFourierOp d q hq f₁) (latticeFourierOp d q hq f₂) =
      latticeInner f₁ f₂ := by
  have hadj : ∀ g : (Fin d → ZMod q) → ℂ,
      latticeInner (latticeFourierOp d q hq f₁) g =
        ∑ x : Fin d → ZMod q, starRingEnd ℂ (f₁ x) * latticeFourierOp d q hq g (-x) := fun g => by
    unfold latticeInner latticeFourierOp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, star_fourierScale, map_sum, star_psiChar]
    set s := fourierScale d q hq
    calc
      (∑ y : Fin d → ZMod q,
          (s * ∑ x : Fin d → ZMod q, psiChar q hq (-dotProduct x y) * (starRingEnd ℂ) (f₁ x)) *
            g y)
        = ∑ y : Fin d → ZMod q, ∑ x : Fin d → ZMod q,
            (starRingEnd ℂ) (f₁ x) * (s * (psiChar q hq (dotProduct y (-x)) * g y)) :=
          Finset.sum_congr rfl fun y _ => by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [dotProduct_neg, dotProduct_comm y x]
            ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hadj]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [latticeFourierOp_inversion, neg_neg]
private def glMulVecEquiv {d : ℕ} {R : Type*} [CommRing R]
    (a : Matrix.GeneralLinearGroup (Fin d) R) : (Fin d → R) ≃ (Fin d → R) where
  toFun x := a.1.mulVec x
  invFun y := (a⁻¹).1.mulVec y
  left_inv x := by
    dsimp only
    have hm : (a⁻¹).1 * a.1 = 1 := congrArg Units.val (inv_mul_cancel a)
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    have hm : a.1 * (a⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel a)
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
/-- Contragredient `(a⁻¹)ᵀ` in `GL_d(R)` of an invertible matrix `a`. -/
def contragredientGL {d : ℕ} {R : Type*} [CommRing R]
    (a : Matrix.GeneralLinearGroup (Fin d) R) : Matrix.GeneralLinearGroup (Fin d) R where
  val := ((a⁻¹).1)ᵀ
  inv := (a.1)ᵀ
  val_inv := by
    have hm : a.1 * (a⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel a)
    rw [← Matrix.transpose_mul, hm, Matrix.transpose_one]
  inv_val := by
    have hm : (a⁻¹).1 * a.1 = 1 := congrArg Units.val (inv_mul_cancel a)
    rw [← Matrix.transpose_mul, hm, Matrix.transpose_one]
/-- Inverse multiplicative character `u ↦ χ(u⁻¹)` on `(ZMod q)ˣ`. -/
def invMulChar {q : ℕ} (χ : (ZMod q)ˣ →* ℂˣ) : (ZMod q)ˣ →* ℂˣ where
  toFun u := χ (u⁻¹)
  map_one' := by simp
  map_mul' u v := by
    rw [mul_inv_rev, map_mul]
    exact mul_comm (χ v⁻¹) (χ u⁻¹)
/-- Siegel-Levi scaling operator `(R_{a, χ} f)(x) = χ(det a) f(a⁻¹ x)` for `a ∈ GL_d(ZMod q)`. -/
def leviScaleOp {d q : ℕ} (χ : (ZMod q)ˣ →* ℂˣ)
    (a : Matrix.GeneralLinearGroup (Fin d) (ZMod q)) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f x := (χ (Matrix.GeneralLinearGroup.det a) : ℂ) * f ((a⁻¹).1.mulVec x)
  map_add' f g := funext fun _ => mul_add _ (f _) (g _)
  map_smul' c f := funext fun _ => mul_left_comm _ c (f _)
theorem leviScaleOp_mul {d q : ℕ} (χ : (ZMod q)ˣ →* ℂˣ)
    (a₁ a₂ : Matrix.GeneralLinearGroup (Fin d) (ZMod q)) (f : (Fin d → ZMod q) → ℂ) :
    leviScaleOp χ a₁ (leviScaleOp χ a₂ f) = leviScaleOp χ (a₁ * a₂) f := funext fun x => by
  simp only [leviScaleOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Units.val_mul]
  have hvec : (a₂⁻¹).1.mulVec ((a₁⁻¹).1.mulVec x) = ((a₁ * a₂)⁻¹).1.mulVec x := by
    rw [Matrix.mulVec_mulVec, mul_inv_rev]
    rfl
  rw [hvec]
  ring
private theorem mulChar_norm_eq_one {q : ℕ} [NeZero q] (χ : (ZMod q)ˣ →* ℂˣ) (u : (ZMod q)ˣ) :
    ‖(χ u : ℂ)‖ = 1 := by
  have hu : χ u ^ Fintype.card (ZMod q)ˣ = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
  have hχpow : (χ u : ℂ) ^ Fintype.card (ZMod q)ˣ = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu
  have hnormpow : ‖(χ u : ℂ)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, hχpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnormpow
theorem latticeInner_leviScaleOp {d q : ℕ} [NeZero q] (χ : (ZMod q)ˣ →* ℂˣ)
    (a : Matrix.GeneralLinearGroup (Fin d) (ZMod q)) (f₁ f₂ : (Fin d → ZMod q) → ℂ) :
    latticeInner (leviScaleOp χ a f₁) (leviScaleOp χ a f₂) = latticeInner f₁ f₂ := by
  unfold latticeInner leviScaleOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  have hnorm : starRingEnd ℂ (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
      (χ (Matrix.GeneralLinearGroup.det a) : ℂ) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, mulChar_norm_eq_one, one_pow,
      Complex.ofReal_one]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (Equiv.sum_comp (glMulVecEquiv (a⁻¹)) (fun x => (starRingEnd ℂ) (f₁ x) * f₂ x))
  dsimp only [glMulVecEquiv]
  linear_combination (starRingEnd ℂ) (f₁ ((a⁻¹).1.mulVec x)) * f₂ ((a⁻¹).1.mulVec x) * hnorm
/-- Siegel unipotent quadratic phase operator `(N_b f)(x) = ψ_q(2⁻¹ (x ⬝ᵥ b x)) f(x)`. -/
def unipotentQuadOp {d : ℕ} (q : ℕ) (hq : 3 ≤ q) (hqOdd : Odd q)
    (b : Matrix (Fin d) (Fin d) (ZMod q)) :
    ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ) where
  toFun f x := psiChar q hq ((halfModUnit q hqOdd : ZMod q) * dotProduct x (b.mulVec x)) * f x
  map_add' f g := funext fun x => mul_add _ (f x) (g x)
  map_smul' c f := funext fun x => mul_left_comm _ c (f x)
theorem unipotentQuadOp_zero_and_add {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hqOdd : Odd q)
    (b₁ b₂ : Matrix (Fin d) (Fin d) (ZMod q)) (f : (Fin d → ZMod q) → ℂ) :
    unipotentQuadOp q hq hqOdd 0 f = f ∧
      unipotentQuadOp q hq hqOdd b₁ (unipotentQuadOp q hq hqOdd b₂ f) =
        unipotentQuadOp q hq hqOdd (b₁ + b₂) f :=
  ⟨funext fun x => by simp [unipotentQuadOp], funext fun x => by
    simp only [unipotentQuadOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mulVec,
      dotProduct_add, mul_add, psiChar_add]
    ring⟩
theorem latticeInner_unipotentQuadOp {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hqOdd : Odd q)
    (b : Matrix (Fin d) (Fin d) (ZMod q)) (f₁ f₂ : (Fin d → ZMod q) → ℂ) :
    latticeInner (unipotentQuadOp q hq hqOdd b f₁) (unipotentQuadOp q hq hqOdd b f₂) =
      latticeInner f₁ f₂ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [unipotentQuadOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul, star_psiChar]
  linear_combination (starRingEnd ℂ) (f₁ x) * f₂ x *
    psiChar_neg q hq ((halfModUnit q hqOdd : ZMod q) * dotProduct x (b.mulVec x))
theorem weil_fourier_intertwine_levi (d q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (χ : (ZMod q)ˣ →* ℂˣ) (a : Matrix.GeneralLinearGroup (Fin d) (ZMod q))
    (f : (Fin d → ZMod q) → ℂ) :
    latticeFourierOp d q hq (leviScaleOp χ a f) =
      leviScaleOp (invMulChar χ) (contragredientGL a) (latticeFourierOp d q hq f) :=
  funext fun y => by
    have hdet_u : (Matrix.GeneralLinearGroup.det (contragredientGL a))⁻¹ =
        Matrix.GeneralLinearGroup.det a := by
      have hueq : Matrix.GeneralLinearGroup.det (contragredientGL a) =
          (Matrix.GeneralLinearGroup.det a)⁻¹ := by
        apply Units.ext
        change (((a⁻¹).1)ᵀ).det = (((Matrix.GeneralLinearGroup.det a)⁻¹ : (ZMod q)ˣ) : ZMod q)
        rw [Matrix.det_transpose, ← map_inv Matrix.GeneralLinearGroup.det a]
        rfl
      rw [hueq, inv_inv]
    have hcontra_inv : ((contragredientGL a)⁻¹).1 = (a.1)ᵀ := rfl
    simp only [latticeFourierOp, leviScaleOp, invMulChar, LinearMap.coe_mk, AddHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, hdet_u, hcontra_inv]
    have hsum :
        (∑ x : Fin d → ZMod q, psiChar q hq (dotProduct x y) *
            ((χ (Matrix.GeneralLinearGroup.det a) : ℂ) * f ((a⁻¹).1.mulVec x))) =
          (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
            ∑ z : Fin d → ZMod q, psiChar q hq (dotProduct z ((a.1)ᵀ.mulVec y)) * f z := by
      rw [← Equiv.sum_comp (glMulVecEquiv a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmv : (a⁻¹).1.mulVec (glMulVecEquiv a z) = z := (glMulVecEquiv a).left_inv z
      have hdp : dotProduct (glMulVecEquiv a z) y = dotProduct z ((a.1)ᵀ.mulVec y) := by
        change dotProduct (a.1.mulVec z) y = dotProduct z ((a.1)ᵀ.mulVec y)
        symm
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hmv, hdp]
      ring
    rw [hsum]
    ring
theorem weil_levi_conjugate_unipotent {d : ℕ} (q : ℕ) (hq : 3 ≤ q) (hqOdd : Odd q)
    (χ : (ZMod q)ˣ →* ℂˣ) (a : Matrix.GeneralLinearGroup (Fin d) (ZMod q))
    (b : Matrix (Fin d) (Fin d) (ZMod q)) (f : (Fin d → ZMod q) → ℂ) :
    leviScaleOp χ a (unipotentQuadOp q hq hqOdd b (leviScaleOp χ (a⁻¹) f)) =
      unipotentQuadOp q hq hqOdd (((a⁻¹).1)ᵀ * b * (a⁻¹).1) f := by
  ext x
  unfold leviScaleOp unipotentQuadOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, inv_inv]
  have hchi : (χ (Matrix.GeneralLinearGroup.det a) : ℂ) *
      (χ (Matrix.GeneralLinearGroup.det a⁻¹) : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one]
  have hm : a.1 * (a⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel a)
  have hmv : a.1.mulVec ((a⁻¹).1.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  have hquad : dotProduct ((a⁻¹).1.mulVec x) (b.mulVec ((a⁻¹).1.mulVec x)) =
      dotProduct x ((((a⁻¹).1)ᵀ * b * (a⁻¹).1).mulVec x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    symm
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hmv, hquad]
  linear_combination psiChar q hq
    ((halfModUnit q hqOdd : ZMod q) * dotProduct x ((((a⁻¹).1)ᵀ * b * (a⁻¹).1).mulVec x)) *
    f x * hchi
theorem weil_translate_unipotent {d : ℕ} (q : ℕ) [NeZero q] (hq : 3 ≤ q) (hqOdd : Odd q)
    {b : Matrix (Fin d) (Fin d) (ZMod q)} (hb : bᵀ = b)
    (u : Fin d → ZMod q) (f : (Fin d → ZMod q) → ℂ) :
    translateOp u (unipotentQuadOp q hq hqOdd b f) =
      psiChar q hq ((halfModUnit q hqOdd : ZMod q) * dotProduct u (b.mulVec u)) •
        twistOp q hq 1 (b.mulVec u) (unipotentQuadOp q hq hqOdd b (translateOp u f)) := by
  ext x
  unfold translateOp unipotentQuadOp twistOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec]
  have hsymm : dotProduct u (b.mulVec x) = dotProduct x (b.mulVec u) := by
    rw [Matrix.dotProduct_mulVec, ← hb, Matrix.vecMul_transpose, hb, dotProduct_comm]
  have hquad : (halfModUnit q hqOdd : ZMod q) * dotProduct (x + u) (b.mulVec (x + u)) =
      (halfModUnit q hqOdd : ZMod q) * dotProduct u (b.mulVec u) + dotProduct x (b.mulVec u) +
        (halfModUnit q hqOdd : ZMod q) * dotProduct x (b.mulVec x) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    linear_combination dotProduct x (b.mulVec u) * two_mul_halfModUnit q hqOdd
  rw [hquad, psiChar_add, psiChar_add]
  ring
/-- Predicate stating `L` commutes with all translations `T_u` and character twists `M_{1, v}`. -/
def CommutesWithWeyl {d q : ℕ} (hq : 3 ≤ q)
    (L : ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ)) : Prop :=
  (∀ u : Fin d → ZMod q, L.comp (translateOp u) = (translateOp u).comp L) ∧
    (∀ v : Fin d → ZMod q, L.comp (twistOp q hq 1 v) = (twistOp q hq 1 v).comp L)
theorem commutesWithWeyl_centralTwistOp {d q : ℕ} (hq : 3 ≤ q) (t : ZMod q) :
    CommutesWithWeyl hq (centralTwistOp (d := d) q hq t) :=
  ⟨fun _ => LinearMap.ext fun _ => rfl, fun _ => LinearMap.ext fun f => funext fun x => by
    simp only [LinearMap.comp_apply, centralTwistOp, twistOp, LinearMap.coe_mk, AddHom.coe_mk]
    ring⟩
/-- **Stone-von Neumann Commutant Theorem**: any `ℂ`-linear operator `L` commuting with all `T_u`
and `M_{1, v}` on `(Fin d → ZMod q) → ℂ` (`3 ≤ q`) is scalar multiplication by `(L δ_0)(0)`. -/
theorem stone_von_neumann_commutant {d q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {L : ((Fin d → ZMod q) → ℂ) →ₗ[ℂ] ((Fin d → ZMod q) → ℂ)} (hL : CommutesWithWeyl hq L) :
    ∃ c : ℂ, ∀ (f : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q), L f x = c * f x := by
  rcases hL with ⟨hT, hM⟩
  set c : ℂ := L (deltaVec 0) 0
  refine ⟨c, ?_⟩
  have hM_delta0 : ∀ v : Fin d → ZMod q, twistOp q hq 1 v (deltaVec 0) = deltaVec 0 := fun v =>
    funext fun x => by
      obtain rfl | hx := eq_or_ne x 0
      · simp
      · simp [deltaVec_ne hx]
  have hL_delta0 : L (deltaVec 0) = c • deltaVec 0 := funext fun x => by
    obtain rfl | hx := eq_or_ne x 0
    · simp [c]
    · rcases Function.ne_iff.mp hx with ⟨i, hi⟩
      have hcomm := congrFun (LinearMap.congr_fun (hM (Pi.single i 1)) (deltaVec 0)) x
      simp only [LinearMap.comp_apply, hM_delta0, twistOp_apply, Matrix.one_mulVec,
        dotProduct_single, mul_one] at hcomm
      have hzero : L (deltaVec 0) x * (psiChar q hq (x i) - 1) = 0 := by linear_combination -hcomm
      have hLx := (mul_eq_zero.mp hzero).resolve_right fun h =>
        psiChar_ne_one_of_ne_zero q hq hi (sub_eq_zero.mp h)
      simp [deltaVec_ne hx, hLx]
  have hL_delta : ∀ a : Fin d → ZMod q, L (deltaVec a) = c • deltaVec a := fun a => by
    have hta : translateOp (-a) (deltaVec 0) = deltaVec a := by
      rw [translateOp_deltaVec, zero_sub, neg_neg]
    simpa only [LinearMap.comp_apply, hta, hL_delta0, map_smul] using
      LinearMap.congr_fun (hT (-a)) (deltaVec 0)
  intro f x
  nth_rw 1 [fun_eq_sum_deltaVec f]
  rw [map_sum, Finset.sum_apply]
  have hsum : (∑ a : Fin d → ZMod q, L (f a • deltaVec a) x) =
      c * ∑ a : Fin d → ZMod q, f a * deltaVec a x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hL_delta a, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hsum, sum_deltaVec_expansion]

/-! ### 6. Self-Dual Versus Non-Self-Dual Lattice Fixed Submodules -/
/-- Orthogonal dual subgroup `H^⊥ = {v | ∀ u ∈ H, u ⬝ᵥ v = 0}` inside `Fin d → ZMod q`. -/
def dualAddSubgroup {d q : ℕ} (H : AddSubgroup (Fin d → ZMod q)) :
    AddSubgroup (Fin d → ZMod q) where
  carrier := {v : Fin d → ZMod q | ∀ u ∈ H, dotProduct u v = 0}
  zero_mem' u _ := dotProduct_zero u
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by rw [dotProduct_add, hv₁ u hu, hv₂ u hu, add_zero]
  neg_mem' {v} hv u hu := by rw [dotProduct_neg, hv u hu, neg_zero]
@[scoped simp] theorem dualAddSubgroup_bot (d q : ℕ) :
    dualAddSubgroup (⊥ : AddSubgroup (Fin d → ZMod q)) = ⊤ := by
  ext v
  simp only [AddSubgroup.mem_top, iff_true]
  intro u hu
  rw [AddSubgroup.mem_bot.mp hu, zero_dotProduct]
/-- Isotropy predicate on `(HX, HY)`: every `u ∈ HX` and `v ∈ HY` pair to `0`. -/
def IsIsotropicPair {d q : ℕ} (HX HY : AddSubgroup (Fin d → ZMod q)) : Prop :=
  ∀ u ∈ HX, ∀ v ∈ HY, dotProduct u v = 0
/-- Self-duality (maximal isotropy / Lagrangian) predicate on `(HX, HY)`. -/
def IsSelfdualPair {d q : ℕ} (HX HY : AddSubgroup (Fin d → ZMod q)) : Prop :=
  HY = dualAddSubgroup HX ∧ HX = dualAddSubgroup HY
theorem isIsotropic_of_isSelfdual {d q : ℕ}
    {HX HY : AddSubgroup (Fin d → ZMod q)} (hS : IsSelfdualPair HX HY) : IsIsotropicPair HX HY := by
  intro u hu v hv
  rw [hS.1] at hv
  exact hv u hu
theorem isSelfdualPair_bot_top (d q : ℕ) :
    IsSelfdualPair (⊥ : AddSubgroup (Fin d → ZMod q)) ⊤ := by
  refine ⟨(dualAddSubgroup_bot d q).symm, ?_⟩
  ext u
  simp only [AddSubgroup.mem_bot]
  refine ⟨fun hu v _ => by rw [hu, dotProduct_zero], fun hall => ?_⟩
  ext i
  have hi := hall (Pi.single i 1) (AddSubgroup.mem_top _)
  rwa [single_dotProduct, one_mul] at hi
theorem isSelfdualPair_top_bot (d q : ℕ) :
    IsSelfdualPair (⊤ : AddSubgroup (Fin d → ZMod q)) ⊥ :=
  ⟨(isSelfdualPair_bot_top d q).2, (isSelfdualPair_bot_top d q).1⟩
/-- Indicator vector `1_H` of an additive subgroup `H ≤ (Fin d → ZMod q)`. -/
def subgroupIndicator {d q : ℕ} (H : AddSubgroup (Fin d → ZMod q)) : (Fin d → ZMod q) → ℂ := by
  classical
  exact fun x => if x ∈ H then 1 else 0
/-- Submodule of lattice functions invariant under `T_u` (`u ∈ HX`) and `M_{1, v}` (`v ∈ HY`). -/
def latticeFixedSubmodule {d q : ℕ} (hq : 3 ≤ q)
    (HX HY : AddSubgroup (Fin d → ZMod q)) : Submodule ℂ ((Fin d → ZMod q) → ℂ) where
  carrier := {f | (∀ u ∈ HX, translateOp u f = f) ∧ (∀ v ∈ HY, twistOp q hq 1 v f = f)}
  zero_mem' := ⟨fun u _ => map_zero (translateOp u), fun v _ => map_zero (twistOp q hq 1 v)⟩
  add_mem' {f g} hf hg := ⟨fun u hu => by rw [map_add, hf.1 u hu, hg.1 u hu],
    fun v hv => by rw [map_add, hf.2 v hv, hg.2 v hv]⟩
  smul_mem' c {f} hf := ⟨fun u hu => by rw [map_smul, hf.1 u hu],
    fun v hv => by rw [map_smul, hf.2 v hv]⟩
theorem indicator_mem_fixedSubmodule {d q : ℕ} (hq : 3 ≤ q)
    {HX HY : AddSubgroup (Fin d → ZMod q)} (hIso : IsIsotropicPair HX HY) :
    subgroupIndicator HX ∈ latticeFixedSubmodule hq HX HY := by
  classical
  refine ⟨fun u hu => funext fun x => ?_, fun v hv => funext fun x => ?_⟩
  · simp only [translateOp_apply, subgroupIndicator]
    have hmem : x + u ∈ HX ↔ x ∈ HX := HX.add_mem_cancel_right hu
    by_cases hx : x ∈ HX
    · simp only [hmem.mpr hx, hx, ↓reduceIte]
    · simp only [mt hmem.mp hx, hx, ↓reduceIte]
  · simp only [twistOp_apply, Matrix.one_mulVec, subgroupIndicator]
    by_cases hx : x ∈ HX
    · simp only [hx, ↓reduceIte, hIso x hx v hv, psiChar_zero, mul_one]
    · simp only [hx, ↓reduceIte, mul_zero]
/-- **Uniqueness of Self-Dual Lattice Fixed Vectors**: for every `IsSelfdualPair HX HY`,
`latticeFixedSubmodule hq HX HY` is spanned by `subgroupIndicator HX`. -/
theorem fixedSubmodule_eq_span_selfdual {d q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {HX HY : AddSubgroup (Fin d → ZMod q)} (hS : IsSelfdualPair HX HY) :
    latticeFixedSubmodule hq HX HY = Submodule.span ℂ {subgroupIndicator HX} := by
  classical
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_span_singleton]
    refine ⟨f 0, funext fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, subgroupIndicator]
    by_cases hx : x ∈ HX
    · simp only [hx, ↓reduceIte, mul_one]
      simpa [translateOp, zero_add] using (congrFun (hf.1 x hx) 0).symm
    · simp only [hx, ↓reduceIte, mul_zero]
      have hnot : x ∉ dualAddSubgroup HY := by rwa [← hS.2]
      have hex : ∃ v ∈ HY, dotProduct v x ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hnot hall
      rcases hex with ⟨v, hv, hvx⟩
      have hmv := congrFun (hf.2 v hv) x
      simp only [twistOp_apply, Matrix.one_mulVec] at hmv
      rw [dotProduct_comm] at hvx
      have hzero : f x * (psiChar q hq (dotProduct x v) - 1) = 0 := by linear_combination hmv
      exact ((mul_eq_zero.mp hzero).resolve_right fun h =>
        psiChar_ne_one_of_ne_zero q hq hvx (sub_eq_zero.mp h)).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact indicator_mem_fixedSubmodule hq (isIsotropic_of_isSelfdual hS)
theorem linearIndependent_indicator {d q : ℕ} (H : AddSubgroup (Fin d → ZMod q)) :
    LinearIndependent ℂ ![subgroupIndicator H] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  have h0 := congrFun hg 0
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
    subgroupIndicator, H.zero_mem, ↓reduceIte, mul_one, Pi.zero_apply] at h0
  exact h0

/-! ### 7. Ground Realizations (`(q, d) = (3, 2)` and `(5, 3)`) and Sharpness Counterexamples -/
/-- Non-scalar invertible symmetric `2 × 2` Gram matrix `[[1, 1], [1, 2]]` over `ZMod 3`. -/
def gramMatQ3D2 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 1], ![1, 2]]
/-- Non-scalar invertible diagonal `3 × 3` Gram matrix `diag(1, 2, 4)` over `ZMod 5`. -/
def gramMatQ5D3 : Matrix (Fin 3) (Fin 3) (ZMod 5) := Matrix.diagonal ![1, 2, 4]
theorem isSymplecticGram_gramMatQ3D2 : IsSymplecticGram gramMatQ3D2 := by
  refine ⟨?_, by decide⟩
  have hdet : gramMatQ3D2.det = 1 := by
    rw [gramMatQ3D2, Matrix.det_fin_two]
    decide
  exact hdet ▸ isUnit_one
theorem isSymplecticGram_gramMatQ5D3 : IsSymplecticGram gramMatQ5D3 := by
  refine ⟨?_, Matrix.diagonal_transpose ![1, 2, 4]⟩
  have hdet : gramMatQ5D3.det = 3 := by
    rw [gramMatQ5D3, Matrix.det_diagonal]
    decide
  exact hdet ▸ ⟨ZMod.unitOfCoprime 3 (by decide), rfl⟩
/-- Closed non-degenerate `HeisenbergGroup` ground producer 1 over `ZMod 3` at rank `d = 2`. -/
def heisenbergElemQ3D2 : HeisenbergGroup 2 (ZMod 3) gramMatQ3D2 (halfModUnit 3 ⟨1, rfl⟩) :=
  ⟨Sum.elim ![1, 2] ![2, 1], 2⟩
/-- Closed non-degenerate `HeisenbergGroup` ground producer 2 over `ZMod 5` at rank `d = 3`. -/
def heisenbergElemQ5D3 : HeisenbergGroup 3 (ZMod 5) gramMatQ5D3 (halfModUnit 5 ⟨2, rfl⟩) :=
  ⟨Sum.elim ![1, 2, 4] ![3, 1, 2], 4⟩
theorem heisenbergElemQ3D2_eval :
    heisenbergElemQ3D2.vec (Sum.inl 0) = 1 ∧ heisenbergElemQ3D2.vec (Sum.inr 0) = 2 ∧
      heisenbergElemQ3D2.central = 2 ∧ heisenbergElemQ3D2 * heisenbergElemQ3D2⁻¹ = 1 :=
  ⟨by decide, by decide, by decide, mul_inv_cancel heisenbergElemQ3D2⟩
theorem heisenbergElemQ5D3_eval :
    heisenbergElemQ5D3.vec (Sum.inl 2) = 4 ∧ heisenbergElemQ5D3.vec (Sum.inr 0) = 3 ∧
      heisenbergElemQ5D3.central = 4 ∧ heisenbergElemQ5D3⁻¹ * heisenbergElemQ5D3 = 1 :=
  ⟨by decide, by decide, by decide, inv_mul_cancel heisenbergElemQ5D3⟩
/-- Closed `DualPairLattice` ground producer 1 at `(m, n, q) = (2, 2, 3)`. -/
def dualPairQ3D2 : DualPairLattice 2 2 3 where
  hermitianGram := Matrix.GeneralLinearGroup.mk'' gramMatQ3D2 isSymplecticGram_gramMatQ3D2.1
  skewGram := Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![2, 1]) (by
    rw [Matrix.det_diagonal]
    exact ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩)
  halfInv := halfModUnit 3 ⟨1, rfl⟩
/-- Closed `DualPairLattice` ground producer 2 at `(m, n, q) = (2, 3, 5)`. -/
def dualPairQ5D3 : DualPairLattice 2 3 5 where
  hermitianGram := Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![2, 1], ![1, 2]]) (by
    rw [Matrix.det_fin_two]
    exact ⟨ZMod.unitOfCoprime 3 (by decide), by decide⟩)
  skewGram := Matrix.GeneralLinearGroup.mk'' gramMatQ5D3 isSymplecticGram_gramMatQ5D3.1
  halfInv := halfModUnit 5 ⟨2, rfl⟩
theorem isUnramified_dualPairQ3D2 : IsUnramifiedLattice dualPairQ3D2 :=
  ⟨by decide, two_mul_halfModUnit 3 ⟨1, rfl⟩, isSymplecticGram_gramMatQ3D2.2,
    Matrix.diagonal_transpose ![2, 1]⟩
theorem isUnramified_dualPairQ5D3 : IsUnramifiedLattice dualPairQ5D3 :=
  ⟨by decide, two_mul_halfModUnit 5 ⟨2, rfl⟩, by decide, isSymplecticGram_gramMatQ5D3.2⟩
theorem dualPairQ3D2_eval :
    dualPairQ3D2.hermitianGram.1.det = 1 ∧ dualPairQ3D2.skewGram.1.det = 2 ∧
      (dualPairQ3D2.halfInv : ZMod 3) = 2 ∧ (tensorGramGL dualPairQ3D2).1.det = 1 := by
  have h1 : dualPairQ3D2.hermitianGram.1.det = 1 := by
    change gramMatQ3D2.det = 1
    rw [gramMatQ3D2, Matrix.det_fin_two]
    decide
  have h2 : dualPairQ3D2.skewGram.1.det = 2 := by
    change (Matrix.diagonal (![2, 1] : Fin 2 → ZMod 3)).det = 2
    rw [Matrix.det_diagonal]
    decide
  have h3 : (dualPairQ3D2.halfInv : ZMod 3) = 2 := by
    have hm : (2 : ZMod 3) * (dualPairQ3D2.halfInv : ZMod 3) = 1 := two_mul_halfModUnit 3 ⟨1, rfl⟩
    rw [← one_mul (dualPairQ3D2.halfInv : ZMod 3), ← (by decide : (2 : ZMod 3) * 2 = 1),
      mul_assoc, hm, mul_one]
  refine ⟨h1, h2, h3, ?_⟩
  change (tensorGramMat dualPairQ3D2).det = 1
  rw [det_tensorGramMat, h1, h2]
  decide
theorem dualPairQ5D3_eval :
    dualPairQ5D3.hermitianGram.1.det = 3 ∧ dualPairQ5D3.skewGram.1.det = 3 ∧
      (dualPairQ5D3.halfInv : ZMod 5) = 3 ∧ (tensorGramGL dualPairQ5D3).1.det = 3 := by
  have h1 : dualPairQ5D3.hermitianGram.1.det = 3 := by
    change (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) (ZMod 5)).det = 3
    rw [Matrix.det_fin_two]
    decide
  have h2 : dualPairQ5D3.skewGram.1.det = 3 := by
    change gramMatQ5D3.det = 3
    rw [gramMatQ5D3, Matrix.det_diagonal]
    decide
  have h3 : (dualPairQ5D3.halfInv : ZMod 5) = 3 := by
    have hm : (2 : ZMod 5) * (dualPairQ5D3.halfInv : ZMod 5) = 1 := two_mul_halfModUnit 5 ⟨2, rfl⟩
    rw [← one_mul (dualPairQ5D3.halfInv : ZMod 5), ← (by decide : (3 : ZMod 5) * 2 = 1),
      mul_assoc, hm, mul_one]
  refine ⟨h1, h2, h3, ?_⟩
  change (tensorGramMat dualPairQ5D3).det = 3
  rw [det_tensorGramMat, h1, h2]
  decide
/-- Sharpness at `q = 2`: `2` has no unit inverse in `ZMod 2`, and every half-form
`HeisenbergGroup` over `ZMod 2` has trivial commutators. -/
theorem heisenberg_comm_trivial_zmod2 (d : ℕ)
    (Q : Matrix (Fin d) (Fin d) (ZMod 2)) (c : (ZMod 2)ˣ) :
    (¬ ∃ u : (ZMod 2)ˣ, (2 : ZMod 2) * (u : ZMod 2) = 1) ∧
      ∀ g h : HeisenbergGroup d (ZMod 2) Q c, g * h * g⁻¹ * h⁻¹ = 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  refine ⟨fun ⟨u, hu⟩ => ?_, fun g h => ?_⟩
  · rw [h2, zero_mul] at hu
    exact zero_ne_one hu
  · rw [heisenberg_commutator_raw, h2, zero_mul]
    rfl
theorem heisenberg_comm_nontrivial_q3d2 :
    (⟨Sum.elim ![1, (0 : ZMod 3)] 0, 0⟩ :
        HeisenbergGroup 2 (ZMod 3) gramMatQ3D2 (halfModUnit 3 ⟨1, rfl⟩)) *
      ⟨Sum.elim 0 ![1, 0], 0⟩ * ⟨Sum.elim ![1, 0] 0, 0⟩⁻¹ * ⟨Sum.elim 0 ![1, 0], 0⟩⁻¹ ≠ 1 := by
  rw [heisenberg_commutator_eq (two_mul_halfModUnit 3 ⟨1, rfl⟩)]
  intro h1
  have hc := congrArg HeisenbergGroup.central h1
  have hp : symplecticPairing gramMatQ3D2 (Sum.elim ![1, (0 : ZMod 3)] 0)
      (Sum.elim 0 ![1, 0]) = 1 := by
    rw [symplecticPairing_elim]
    decide
  simp only [heisenberg_one_central] at hc
  rw [hp] at hc
  exact one_ne_zero hc
/-- Degenerate Fourier operator with trivial character `ψ ≡ 1` on `(Fin 2 → ZMod 3) → ℂ`. -/
def trivialFourierOp : ((Fin 2 → ZMod 3) → ℂ) →ₗ[ℂ] ((Fin 2 → ZMod 3) → ℂ) where
  toFun f _ := fourierScale 2 3 (by decide) * ∑ x : Fin 2 → ZMod 3, f x
  map_add' f g := funext fun _ => by
    simp only [Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
  map_smul' c f := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem trivialFourierOp_double_delta :
    trivialFourierOp (trivialFourierOp (deltaVec 0)) (Pi.single 0 1) = 1 := by
  unfold trivialFourierOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hd0 : (∑ x : Fin 2 → ZMod 3, deltaVec 0 x) = 1 := by simp [deltaVec]
  rw [hd0, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul]
  calc
    fourierScale 2 3 (by decide) * (((3 ^ 2 : ℕ) : ℂ) * fourierScale 2 3 (by decide))
      = fourierScale 2 3 (by decide) * fourierScale 2 3 (by decide) * (3 : ℂ) ^ 2 := by
          push_cast
          ring
    _ = 1 := fourierScale_mul_self_mul_pow 2 3 (by decide)
/-- Sharpness for trivial character (part a): `1` breaks Fourier inversion on `ZMod 3`. -/
theorem trivialFourierOp_inv_fails :
    trivialFourierOp (trivialFourierOp (deltaVec 0)) (Pi.single 0 1) ≠
      deltaVec (0 : Fin 2 → ZMod 3) (-(Pi.single 0 1)) := by
  have hne : (-(Pi.single 0 (1 : ZMod 3)) : Fin 2 → ZMod 3) ≠ 0 := fun hz => by
    have h0 := congrFun (neg_eq_zero.mp hz) (0 : Fin 2)
    simp at h0
  rw [trivialFourierOp_double_delta, deltaVec_ne hne]
  exact one_ne_zero
/-- Sharpness for trivial character (part b): trivial twists break irreducibility on `ZMod 3`. -/
theorem trivialTwist_nonscalar :
    (∀ u : Fin 2 → ZMod 3,
        (translateOp (Pi.single 0 (1 : ZMod 3))).comp (translateOp u) =
          (translateOp u).comp (translateOp (Pi.single 0 1))) ∧
      ¬ ∃ c : ℂ, ∀ (f : (Fin 2 → ZMod 3) → ℂ) (x : Fin 2 → ZMod 3),
          translateOp (Pi.single 0 1) f x = c * f x := by
  refine ⟨fun u => LinearMap.ext fun f => funext fun x => by
    simp [translateOp, add_left_comm, add_comm], fun ⟨c, hc⟩ => ?_⟩
  have h1 := hc (deltaVec 0) (-(Pi.single 0 1))
  have hne : (Pi.single 0 (1 : ZMod 3) : Fin 2 → ZMod 3) ≠ 0 := fun hz => by
    have hz0 := congrFun hz (0 : Fin 2)
    simp at hz0
  simp only [translateOp_apply, neg_add_cancel, deltaVec_self] at h1
  rw [deltaVec_ne (neg_ne_zero.mpr hne), mul_zero] at h1
  exact one_ne_zero h1
/-- Proper isotropic coordinate subgroup `{(t, 0) | t ∈ ZMod 3}` inside `Fin 2 → ZMod 3`. -/
def firstCoordSubgroupQ3D2 : AddSubgroup (Fin 2 → ZMod 3) where
  carrier := {v : Fin 2 → ZMod 3 | v 1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := (add_zero (0 : ZMod 3)) ▸ congrArg₂ (· + ·) ha hb
  neg_mem' ha := (neg_zero : -(0 : ZMod 3) = 0) ▸ congrArg Neg.neg ha
/-- Sharpness for proper sublattices (part a): `(⊥, firstCoordSubgroupQ3D2)` is not self-dual. -/
theorem isotropic_not_selfdual_q3d2 :
    IsIsotropicPair (⊥ : AddSubgroup (Fin 2 → ZMod 3)) firstCoordSubgroupQ3D2 ∧
      ¬ IsSelfdualPair (⊥ : AddSubgroup (Fin 2 → ZMod 3)) firstCoordSubgroupQ3D2 := by
  refine ⟨fun u hu _ _ => by rw [AddSubgroup.mem_bot.mp hu, zero_dotProduct], fun hS => ?_⟩
  have hmem : (Pi.single 1 (1 : ZMod 3) : Fin 2 → ZMod 3) ∈
      dualAddSubgroup (⊥ : AddSubgroup (Fin 2 → ZMod 3)) := fun u hu => by
    rw [AddSubgroup.mem_bot.mp hu, zero_dotProduct]
  rw [← hS.1] at hmem
  simp [firstCoordSubgroupQ3D2] at hmem
/-- Sharpness for proper sublattices (part b): `latticeFixedSubmodule` of
`(⊥, firstCoordSubgroupQ3D2)` contains linearly independent fixed vectors `δ_0` and `δ_{(0, 1)}`. -/
theorem isotropic_nonunique_fixed_q3d2 :
    LinearIndependent ℂ ![deltaVec (0 : Fin 2 → ZMod 3), deltaVec (Pi.single 1 (1 : ZMod 3))] ∧
      deltaVec (0 : Fin 2 → ZMod 3) ∈
        latticeFixedSubmodule (by decide : 3 ≤ 3) ⊥ firstCoordSubgroupQ3D2 ∧
      deltaVec (Pi.single 1 (1 : ZMod 3)) ∈
        latticeFixedSubmodule (by decide : 3 ≤ 3) ⊥ firstCoordSubgroupQ3D2 := by
  have hne : (Pi.single 1 (1 : ZMod 3) : Fin 2 → ZMod 3) ≠ 0 := fun hz => by
    have hz1 := congrFun hz (1 : Fin 2)
    simp at hz1
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    · have h0 := congrFun hg 0
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply,
        deltaVec_self, deltaVec_ne hne.symm, mul_one, mul_zero, add_zero] at h0
      exact h0
    · have h1 := congrFun hg (Pi.single 1 1)
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply,
        deltaVec_self, deltaVec_ne hne, mul_one, mul_zero, zero_add] at h1
      exact h1
  · refine ⟨fun u hu => by rw [AddSubgroup.mem_bot.mp hu, (translateOp_zero_and_add 0 0 _).1],
      fun v _ => funext fun x => ?_⟩
    obtain rfl | hx := eq_or_ne x 0
    · simp
    · simp [deltaVec_ne hx]
  · refine ⟨fun u hu => by rw [AddSubgroup.mem_bot.mp hu, (translateOp_zero_and_add 0 0 _).1],
      fun v hv => funext fun x => ?_⟩
    obtain rfl | hx := eq_or_ne x (Pi.single 1 1)
    · have hdot : dotProduct (Pi.single 1 (1 : ZMod 3)) v = 0 := by
        rw [single_dotProduct, one_mul]
        exact hv
      simp [hdot]
    · simp [deltaVec_ne hx]

end RepresentationTheory.WeilRepresentation.SelfdualLatticeMod
