module

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Alternating Hecke–Frobenius Traces, Poincaré Duality, and Vandermonde Rigidity

This module develops the cohomological trace formalism and Vandermonde power-sum multiplicity
rigidity underlying the Kottwitz–Shin trace-formula method on compact PEL-type Shimura varieties
(R. E. Kottwitz, 1992, *J. Amer. Math. Soc.* 5, 373–444, and S. W. Shin, 2011, *Ann. of Math.* (2)
173, 1645–1741) inside the namespace `NumberTheory.KottwitzShinTrace`:

1. **Graded Hecke–Frobenius cohomology representations (`GradedCohomologyRep`)**: finite-rank
   étale cohomology models in degrees `0 ≤ i ≤ 2d` equipped with commuting Hecke and geometric
   Frobenius matrices, degreewise traces `degreeHeckeFrobTrace`, alternating Grothendieck–Lefschetz
   traces `alternatingHeckeFrobTrace`, simultaneous basis-change conjugation invariance
   (`degreeHeckeFrobTrace_conj`, `alternatingHeckeFrobTrace_conj`), Hecke scalar linearity
   (`alternatingHeckeFrobTrace_scaleHecke`), Euler characteristic specialization
   (`alternatingHeckeFrobTrace_id_zero`), and middle-degree cuspidal concentration
   (`IsMiddleConcentrated`, `alternatingHeckeFrobTrace_eq_middle`,
   `alternatingHeckeFrobTrace_eq_middle_sum_pow`).
2. **Poincaré duality pairing symmetry**: the complementary degree involution
   `poincareDualIndex d i = 2d - i` (`poincareDualIndex_involutive`, `poincareDualEquiv`), sign
   parity invariance `(-1)^(2d - i) = (-1)^i` (`neg_one_pow_poincareDualIndex`), degreewise
   `q^d`-twisted contragredient trace identity from nondegenerate bilinear pairings
   (`degreeHeckeFrobTrace_poincareDual_of_pairing`), and the global Poincaré duality functional
   equation on `alternatingHeckeFrobTrace` (`alternatingHeckeFrobTrace_poincare_duality`,
   `alternatingHeckeFrobTrace_eq_contragredient`).
3. **Vandermonde and Deligne–Fujiwara power-sum rigidity**: triviality of the kernel of the
   shifted Vandermonde operator over any field (`weights_eq_zero_of_powerSum_eq_zero`),
   finite-window weight uniqueness across `r < m` (`weights_eq_of_powerSum_eq`), asymptotic
   Frobenius-power multiplicity determination across `r ≥ r₀` (`powerSum_weights_unique`), and
   middle-degree eigenvalue-weight isolation from alternating trace identities
   (`middleWeights_eq_of_alternatingTrace_eq`).
4. **Concrete geometric models and sharpness counterexamples**: explicit unconditional models for
   the projective line `ℙ¹` (`projectiveLineCohomology`, trace `1 + q^r`) and a compact cuspidal
   Shimura surface (`cuspidalMiddleSurfaceCohomology`, trace `α₁^r + α₂^r`), paired with sharpness
   counterexamples showing necessity of middle concentration
   (`exists_nonConcentrated_alternatingTrace_ne_middle`), distinct Frobenius eigenvalues
   (`exists_duplicate_bases_powerSum_collision`), and nonzero eigenvalues
   (`exists_zero_base_powerSum_collision`).

## Main declarations

* `NumberTheory.KottwitzShinTrace.GradedCohomologyRep`
* `NumberTheory.KottwitzShinTrace.degreeHeckeFrobTrace`
* `NumberTheory.KottwitzShinTrace.alternatingHeckeFrobTrace`
* `NumberTheory.KottwitzShinTrace.degreeHeckeFrobTrace_conj`
* `NumberTheory.KottwitzShinTrace.alternatingHeckeFrobTrace_conj`
* `NumberTheory.KottwitzShinTrace.alternatingHeckeFrobTrace_id_zero`
* `NumberTheory.KottwitzShinTrace.middleIndex`
* `NumberTheory.KottwitzShinTrace.GradedCohomologyRep.IsMiddleConcentrated`
* `NumberTheory.KottwitzShinTrace.alternatingHeckeFrobTrace_eq_middle`
* `NumberTheory.KottwitzShinTrace.poincareDualIndex`
* `NumberTheory.KottwitzShinTrace.poincareDualIndex_involutive`
* `NumberTheory.KottwitzShinTrace.neg_one_pow_poincareDualIndex`
* `NumberTheory.KottwitzShinTrace.degreeHeckeFrobTrace_poincareDual_of_pairing`
* `NumberTheory.KottwitzShinTrace.alternatingHeckeFrobTrace_poincare_duality`
* `NumberTheory.KottwitzShinTrace.weights_eq_zero_of_powerSum_eq_zero`
* `NumberTheory.KottwitzShinTrace.weights_eq_of_powerSum_eq`
* `NumberTheory.KottwitzShinTrace.powerSum_weights_unique`
* `NumberTheory.KottwitzShinTrace.middleWeights_eq_of_alternatingTrace_eq`
* `NumberTheory.KottwitzShinTrace.projectiveLineCohomology`
* `NumberTheory.KottwitzShinTrace.cuspidalMiddleSurfaceCohomology`
* `NumberTheory.KottwitzShinTrace.exists_nonConcentrated_alternatingTrace_ne_middle`
* `NumberTheory.KottwitzShinTrace.exists_duplicate_bases_powerSum_collision`
* `NumberTheory.KottwitzShinTrace.exists_zero_base_powerSum_collision`

## Source correspondence

* Classical references: R. E. Kottwitz (1992), *J. Amer. Math. Soc.* 5, 373–444, and
  S. W. Shin (2011), *Ann. of Math.* (2) 173, 1645–1741.
-/

@[expose] public section

namespace NumberTheory.KottwitzShinTrace

open scoped Matrix

/-! ### 1. Graded Hecke–Frobenius Cohomology Representations and Concentration -/

/-- Finite-rank graded Hecke–Frobenius representation of geometric dimension `d` over a commutative
ring `E`, modeling the commuting actions of a Hecke correspondence operator and geometric Frobenius
across étale cohomology degrees `0 ≤ i ≤ 2d`. -/
structure GradedCohomologyRep (E : Type*) [CommRing E] (d : ℕ) where
  /-- Rank `dim_E H^i` of the cohomology space in each degree `i ∈ {0, …, 2d}`. -/
  rankAt : Fin (2 * d + 1) → ℕ
  /-- Matrix of the Hecke correspondence operator `T_f` acting on degree `i`. -/
  heckeOp : ∀ i : Fin (2 * d + 1), Matrix (Fin (rankAt i)) (Fin (rankAt i)) E
  /-- Matrix of the geometric Frobenius operator `Φ` acting on degree `i`. -/
  frobOp : ∀ i : Fin (2 * d + 1), Matrix (Fin (rankAt i)) (Fin (rankAt i)) E
  /-- Commutativity of the Hecke and geometric Frobenius actions in every degree `i`. -/
  comm_hecke_frob : ∀ i : Fin (2 * d + 1), heckeOp i * frobOp i = frobOp i * heckeOp i

/-- Middle cohomological degree `d` inside `Fin (2 * d + 1)` for a `d`-dimensional variety. -/
def middleIndex (d : ℕ) : Fin (2 * d + 1) :=
  ⟨d, by omega⟩

@[scoped simp]
theorem val_middleIndex (d : ℕ) : (middleIndex d : ℕ) = d :=
  rfl

/-- Complementary Poincaré dual cohomological degree `2d - i` inside `Fin (2 * d + 1)`. -/
def poincareDualIndex (d : ℕ) (i : Fin (2 * d + 1)) : Fin (2 * d + 1) :=
  ⟨2 * d - i.val, by omega⟩

@[scoped simp]
theorem val_poincareDualIndex (d : ℕ) (i : Fin (2 * d + 1)) :
    (poincareDualIndex d i : ℕ) = 2 * d - i.val :=
  rfl

/-- The Poincaré duality index map `i ↦ 2d - i` on `Fin (2 * d + 1)` is an involution. -/
theorem poincareDualIndex_involutive (d : ℕ) : Function.Involutive (poincareDualIndex d) := by
  intro i
  ext
  simp only [val_poincareDualIndex]
  omega

@[scoped simp]
theorem poincareDualIndex_apply_poincareDualIndex (d : ℕ) (i : Fin (2 * d + 1)) :
    poincareDualIndex d (poincareDualIndex d i) = i :=
  poincareDualIndex_involutive d i

@[scoped simp]
theorem poincareDualIndex_middleIndex (d : ℕ) :
    poincareDualIndex d (middleIndex d) = middleIndex d := by
  ext
  simp only [val_poincareDualIndex, val_middleIndex]
  omega

/-- Canonical permutation `Fin (2 * d + 1) ≃ Fin (2 * d + 1)` induced by `poincareDualIndex d`
via `Equiv.ofBijective`. -/
noncomputable def poincareDualEquiv (d : ℕ) : Fin (2 * d + 1) ≃ Fin (2 * d + 1) :=
  Equiv.ofBijective (poincareDualIndex d) (poincareDualIndex_involutive d).bijective

@[scoped simp]
theorem poincareDualEquiv_apply (d : ℕ) (i : Fin (2 * d + 1)) :
    poincareDualEquiv d i = poincareDualIndex d i :=
  rfl

section CommRing

variable {E : Type*} [CommRing E] {d : ℕ}

/-- In every degree `i`, the Hecke operator commutes with every iterate `(C.frobOp i) ^ r` of
geometric Frobenius. -/
theorem comm_hecke_frob_pow (C : GradedCohomologyRep E d) (i : Fin (2 * d + 1)) (r : ℕ) :
    C.heckeOp i * C.frobOp i ^ r = C.frobOp i ^ r * C.heckeOp i :=
  Commute.pow_right (C.comm_hecke_frob i) r

/-- Degree-`i` Hecke–Frobenius trace `Tr(T_i · Φ_i^r)` at Frobenius iterate `r`. -/
def degreeHeckeFrobTrace (C : GradedCohomologyRep E d) (i : Fin (2 * d + 1)) (r : ℕ) : E :=
  (C.heckeOp i * C.frobOp i ^ r).trace

/-- Alternating Grothendieck–Lefschetz Hecke–Frobenius trace
`∑_{i=0}^{2d} (-1)^i Tr(T_i · Φ_i^r)` at Frobenius iterate `r`. -/
def alternatingHeckeFrobTrace (C : GradedCohomologyRep E d) (r : ℕ) : E :=
  ∑ i : Fin (2 * d + 1), (-1 : E) ^ (i : ℕ) * degreeHeckeFrobTrace C i r

@[scoped simp]
theorem degreeHeckeFrobTrace_zero (C : GradedCohomologyRep E d) (i : Fin (2 * d + 1)) :
    degreeHeckeFrobTrace C i 0 = (C.heckeOp i).trace := by
  simp only [degreeHeckeFrobTrace, pow_zero, mul_one]

/-- Reversing the product order `Φ_i^r * T_i` yields the same degreewise trace. -/
theorem degreeHeckeFrobTrace_comm (C : GradedCohomologyRep E d) (i : Fin (2 * d + 1)) (r : ℕ) :
    (C.frobOp i ^ r * C.heckeOp i).trace = degreeHeckeFrobTrace C i r := by
  rw [degreeHeckeFrobTrace, Matrix.trace_mul_comm]

private lemma unit_conj_pow {n : ℕ} (P : (Matrix (Fin n) (Fin n) E)ˣ)
    (M : Matrix (Fin n) (Fin n) E) (r : ℕ) :
    (P.val * M * (P⁻¹).val) ^ r = P.val * M ^ r * (P⁻¹).val := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact (Units.mul_inv P).symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      P.val * M ^ k * (P⁻¹).val * (P.val * M * (P⁻¹).val)
        = P.val * M ^ k * ((P⁻¹).val * P.val) * M * (P⁻¹).val := by
          simp only [mul_assoc]
      _ = P.val * (M ^ k * M) * (P⁻¹).val := by
          rw [Units.inv_mul, mul_one]
          simp only [mul_assoc]

private lemma unit_conj_mul {n : ℕ} (P : (Matrix (Fin n) (Fin n) E)ˣ)
    (A B : Matrix (Fin n) (Fin n) E) :
    (P.val * A * (P⁻¹).val) * (P.val * B * (P⁻¹).val) =
      P.val * (A * B) * (P⁻¹).val := by
  calc
    (P.val * A * (P⁻¹).val) * (P.val * B * (P⁻¹).val)
      = P.val * A * ((P⁻¹).val * P.val) * B * (P⁻¹).val := by
        simp only [mul_assoc]
    _ = P.val * (A * B) * (P⁻¹).val := by
        rw [Units.inv_mul, mul_one]
        simp only [mul_assoc]

private lemma trace_unit_conj {n : ℕ} (P : (Matrix (Fin n) (Fin n) E)ˣ)
    (M : Matrix (Fin n) (Fin n) E) :
    (P.val * M * (P⁻¹).val).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- Simultaneous invertible basis-change conjugation `P i ∈ GL_{n_i}(E)` of a graded
Hecke–Frobenius representation in every cohomological degree `i`. -/
def GradedCohomologyRep.conj (C : GradedCohomologyRep E d)
    (P : ∀ i : Fin (2 * d + 1), (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ) :
    GradedCohomologyRep E d where
  rankAt := C.rankAt
  heckeOp i := (P i).val * C.heckeOp i * ((P i)⁻¹).val
  frobOp i := (P i).val * C.frobOp i * ((P i)⁻¹).val
  comm_hecke_frob i := by
    rw [unit_conj_mul, unit_conj_mul, C.comm_hecke_frob i]

/-- Simultaneous basis-change conjugation `P i` preserves the degree-`i` Hecke–Frobenius trace for
every iterate `r : ℕ`. -/
theorem degreeHeckeFrobTrace_conj (C : GradedCohomologyRep E d)
    (P : ∀ i : Fin (2 * d + 1), (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ)
    (i : Fin (2 * d + 1)) (r : ℕ) :
    degreeHeckeFrobTrace (C.conj P) i r = degreeHeckeFrobTrace C i r := by
  unfold degreeHeckeFrobTrace GradedCohomologyRep.conj
  dsimp only
  rw [unit_conj_pow, unit_conj_mul, trace_unit_conj]

/-- Simultaneous basis-change conjugation `P i` in every degree preserves the alternating
Grothendieck–Lefschetz Hecke–Frobenius trace for every iterate `r : ℕ`. -/
theorem alternatingHeckeFrobTrace_conj (C : GradedCohomologyRep E d)
    (P : ∀ i : Fin (2 * d + 1), (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ) (r : ℕ) :
    alternatingHeckeFrobTrace (C.conj P) r = alternatingHeckeFrobTrace C r := by
  unfold alternatingHeckeFrobTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [degreeHeckeFrobTrace_conj]

/-- Scalar multiplication of the Hecke correspondence operator by `c : E` across all degrees. -/
def GradedCohomologyRep.scaleHecke (C : GradedCohomologyRep E d) (c : E) :
    GradedCohomologyRep E d where
  rankAt := C.rankAt
  heckeOp i := c • C.heckeOp i
  frobOp := C.frobOp
  comm_hecke_frob i := by
    rw [Matrix.smul_mul, Matrix.mul_smul, C.comm_hecke_frob i]

/-- Scaling the Hecke operator by `c : E` scales the alternating Hecke–Frobenius trace by `c`. -/
theorem alternatingHeckeFrobTrace_scaleHecke (C : GradedCohomologyRep E d) (c : E) (r : ℕ) :
    alternatingHeckeFrobTrace (C.scaleHecke c) r = c * alternatingHeckeFrobTrace C r := by
  unfold alternatingHeckeFrobTrace degreeHeckeFrobTrace GradedCohomologyRep.scaleHecke
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Specializing `alternatingHeckeFrobTrace` to identity Hecke operators `T_i = 1` and Frobenius
exponent `r = 0` recovers the topological Euler–Poincaré characteristic in `E`. -/
theorem alternatingHeckeFrobTrace_id_zero (C : GradedCohomologyRep E d)
    (hId : ∀ i : Fin (2 * d + 1), C.heckeOp i = 1) :
    alternatingHeckeFrobTrace C 0 =
      ∑ i : Fin (2 * d + 1), (-1 : E) ^ (i : ℕ) * (C.rankAt i : E) := by
  unfold alternatingHeckeFrobTrace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [degreeHeckeFrobTrace_zero, hId i, Matrix.trace_one, Fintype.card_fin]

/-- A graded Hecke–Frobenius representation is middle-concentrated when its Hecke correspondence
operator vanishes in every cohomological degree `i ≠ d` outside the middle degree. -/
def GradedCohomologyRep.IsMiddleConcentrated (C : GradedCohomologyRep E d) : Prop :=
  ∀ i : Fin (2 * d + 1), i ≠ middleIndex d → C.heckeOp i = 0

export GradedCohomologyRep (IsMiddleConcentrated)

/-- When `C` is middle-concentrated, the alternating Hecke–Frobenius trace collapses to the signed
middle-degree trace `(-1)^d * degreeHeckeFrobTrace C (middleIndex d) r` for all `r : ℕ`. -/
theorem alternatingHeckeFrobTrace_eq_middle (C : GradedCohomologyRep E d)
    (hMid : C.IsMiddleConcentrated) (r : ℕ) :
    alternatingHeckeFrobTrace C r =
      (-1 : E) ^ d * degreeHeckeFrobTrace C (middleIndex d) r := by
  unfold alternatingHeckeFrobTrace
  rw [Finset.sum_eq_single (middleIndex d)]
  · rw [val_middleIndex]
  · intro i _ hi
    rw [degreeHeckeFrobTrace, hMid i hi, zero_mul, Matrix.trace_zero, mul_zero]
  · intro hNotMem
    exact absurd (Finset.mem_univ (middleIndex d)) hNotMem

/-- Trace formula for a degree where both Hecke and Frobenius matrices are diagonal. -/
theorem degreeHeckeFrobTrace_of_diagonal (C : GradedCohomologyRep E d) (i : Fin (2 * d + 1))
    (w α : Fin (C.rankAt i) → E)
    (hHecke : C.heckeOp i = Matrix.diagonal w)
    (hFrob : C.frobOp i = Matrix.diagonal α) (r : ℕ) :
    degreeHeckeFrobTrace C i r = ∑ j : Fin (C.rankAt i), w j * (α j) ^ r := by
  rw [degreeHeckeFrobTrace, hHecke, hFrob, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Middle-degree diagonal eigenvalue expansion: for a middle-concentrated graded representation
with diagonal middle Hecke weights `w` and diagonal middle Frobenius eigenvalues `α`, the
alternating trace equals `(-1)^d * ∑ j, w j * (α j)^r`. -/
theorem alternatingHeckeFrobTrace_eq_middle_sum_pow (C : GradedCohomologyRep E d)
    (hMid : C.IsMiddleConcentrated)
    (w α : Fin (C.rankAt (middleIndex d)) → E)
    (hHecke : C.heckeOp (middleIndex d) = Matrix.diagonal w)
    (hFrob : C.frobOp (middleIndex d) = Matrix.diagonal α) (r : ℕ) :
    alternatingHeckeFrobTrace C r =
      (-1 : E) ^ d * ∑ j : Fin (C.rankAt (middleIndex d)), w j * (α j) ^ r := by
  rw [alternatingHeckeFrobTrace_eq_middle C hMid r,
    degreeHeckeFrobTrace_of_diagonal C (middleIndex d) w α hHecke hFrob r]

/-! ### 2. Poincaré Duality Pairing Symmetry on Alternating Traces -/

/-- Sign parity symmetry across complementary degrees: `(-1)^(2d - i) = (-1)^i` in any commutative
ring `E`. -/
theorem neg_one_pow_poincareDualIndex (d : ℕ) (i : Fin (2 * d + 1)) :
    (-1 : E) ^ (poincareDualIndex d i : ℕ) = (-1 : E) ^ (i : ℕ) := by
  have hEven : ∀ k : ℕ, (-1 : E) ^ (2 * k) = 1 := fun k ↦ by
    rw [pow_mul, neg_one_sq, one_pow]
  have hTwoI : (-1 : E) ^ (2 * (i : ℕ)) = (-1 : E) ^ (i : ℕ) * (-1 : E) ^ (i : ℕ) := by
    rw [two_mul, pow_add]
  have hSum : (poincareDualIndex d i : ℕ) + (i : ℕ) = 2 * d := by
    simp only [val_poincareDualIndex]
    omega
  calc
    (-1 : E) ^ (poincareDualIndex d i : ℕ)
      = (-1 : E) ^ (poincareDualIndex d i : ℕ) * (-1 : E) ^ (2 * (i : ℕ)) := by
        rw [hEven (i : ℕ), mul_one]
    _ = ((-1 : E) ^ (poincareDualIndex d i : ℕ) * (-1 : E) ^ (i : ℕ)) *
          (-1 : E) ^ (i : ℕ) := by
        rw [hTwoI, mul_assoc]
    _ = (-1 : E) ^ (i : ℕ) := by
        rw [← pow_add, hSum, hEven d, one_mul]

/-- Contragredient graded representation `(rankAt, heckeOp, frobOp⁻¹)` attached to a graded
representation whose Frobenius matrices are realized by units `frobUnit i`. -/
def GradedCohomologyRep.contragredient (C : GradedCohomologyRep E d)
    (frobUnit : ∀ i : Fin (2 * d + 1), (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ)
    (hFrob : ∀ i : Fin (2 * d + 1), (frobUnit i).val = C.frobOp i) :
    GradedCohomologyRep E d where
  rankAt := C.rankAt
  heckeOp := C.heckeOp
  frobOp i := ((frobUnit i)⁻¹).val
  comm_hecke_frob i := by
    have hComm : C.heckeOp i * (frobUnit i).val = (frobUnit i).val * C.heckeOp i := by
      rw [hFrob i]
      exact C.comm_hecke_frob i
    calc
      C.heckeOp i * ((frobUnit i)⁻¹).val
        = (((frobUnit i)⁻¹).val * (frobUnit i).val) *
            C.heckeOp i * ((frobUnit i)⁻¹).val := by
          rw [Units.inv_mul, one_mul]
      _ = ((frobUnit i)⁻¹).val *
            ((frobUnit i).val * C.heckeOp i) * ((frobUnit i)⁻¹).val := by
          simp only [mul_assoc]
      _ = ((frobUnit i)⁻¹).val *
            (C.heckeOp i * (frobUnit i).val) * ((frobUnit i)⁻¹).val := by
          rw [← hComm]
      _ = ((frobUnit i)⁻¹).val * C.heckeOp i *
            ((frobUnit i).val * ((frobUnit i)⁻¹).val) := by
          simp only [mul_assoc]
      _ = ((frobUnit i)⁻¹).val * C.heckeOp i := by
          rw [Units.mul_inv, mul_one]

private lemma reindex_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix m m E) (r : ℕ) :
    Matrix.reindex e e (M ^ r) = (Matrix.reindex e e M) ^ r := by
  induction r with
  | zero =>
    ext a b
    simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun x ↦ (M ^ k) (e.symm a) x * M x (e.symm b)).symm

/-- Degreewise Poincaré duality trace identity: if complementary degrees `i` and `2d - i` are
paired via an index bijection `e` and an invertible bilinear pairing matrix `B` intertwining
`heckeOp (2d - i)` with `(heckeOp i)ᵀ` and `frobOp (2d - i)` with `qPow^d • frobInvᵀ` (where
`frobInv` is a two-sided inverse of `frobOp i`), then
`degreeHeckeFrobTrace C (poincareDualIndex d i) r = qPow ^ (r * d) * Tr(heckeOp i * frobInv^r)`. -/
theorem degreeHeckeFrobTrace_poincareDual_of_pairing (C : GradedCohomologyRep E d)
    (i : Fin (2 * d + 1))
    (e : Fin (C.rankAt (poincareDualIndex d i)) ≃ Fin (C.rankAt i))
    (B : (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ)
    (frobInv : Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E) (qPow : E)
    (hLeftInv : frobInv * C.frobOp i = 1)
    (hRightInv : C.frobOp i * frobInv = 1)
    (hPairHecke :
      B.val * Matrix.reindex e e (C.heckeOp (poincareDualIndex d i)) * (B⁻¹).val =
        (C.heckeOp i)ᵀ)
    (hPairFrob :
      B.val * Matrix.reindex e e (C.frobOp (poincareDualIndex d i)) * (B⁻¹).val =
        (qPow ^ d) • frobInvᵀ)
    (r : ℕ) :
    degreeHeckeFrobTrace C (poincareDualIndex d i) r =
      qPow ^ (r * d) * (C.heckeOp i * frobInv ^ r).trace := by
  have hCommInv : C.heckeOp i * frobInv = frobInv * C.heckeOp i := by
    calc
      C.heckeOp i * frobInv
        = (frobInv * C.frobOp i) * C.heckeOp i * frobInv := by rw [hLeftInv, one_mul]
      _ = frobInv * (C.frobOp i * C.heckeOp i) * frobInv := by simp only [mul_assoc]
      _ = frobInv * (C.heckeOp i * C.frobOp i) * frobInv := by rw [C.comm_hecke_frob i]
      _ = frobInv * C.heckeOp i * (C.frobOp i * frobInv) := by simp only [mul_assoc]
      _ = frobInv * C.heckeOp i := by rw [hRightInv, mul_one]
  have hCommPow : C.heckeOp i * frobInv ^ r = frobInv ^ r * C.heckeOp i :=
    Commute.pow_right hCommInv r
  have hReindexTrace :
      degreeHeckeFrobTrace C (poincareDualIndex d i) r =
        (Matrix.reindex e e (C.heckeOp (poincareDualIndex d i)) *
          (Matrix.reindex e e (C.frobOp (poincareDualIndex d i))) ^ r).trace := by
    rw [degreeHeckeFrobTrace, ← reindex_pow]
    have hMul :
        Matrix.reindex e e (C.heckeOp (poincareDualIndex d i)) *
            Matrix.reindex e e (C.frobOp (poincareDualIndex d i) ^ r) =
          Matrix.reindex e e
            (C.heckeOp (poincareDualIndex d i) * C.frobOp (poincareDualIndex d i) ^ r) := by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e.symm fun x ↦
        C.heckeOp (poincareDualIndex d i) (e.symm a) x *
          (C.frobOp (poincareDualIndex d i) ^ r) x (e.symm b)
    rw [hMul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm fun x ↦
      (C.heckeOp (poincareDualIndex d i) * C.frobOp (poincareDualIndex d i) ^ r) x x).symm
  rw [hReindexTrace, ← trace_unit_conj B, ← unit_conj_mul, ← unit_conj_pow, hPairHecke, hPairFrob]
  rw [smul_pow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← pow_mul, mul_comm d r]
  congr 1
  have hPowTr : ∀ s : ℕ, (frobInvᵀ) ^ s = (frobInv ^ s)ᵀ := fun s ↦ by
    induction s with
    | zero => simp only [pow_zero, Matrix.transpose_one]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ', Matrix.transpose_mul]
  rw [hPowTr r, ← Matrix.transpose_mul, Matrix.trace_transpose, hCommPow]

/-- Global Poincaré duality functional equation for `alternatingHeckeFrobTrace`: if each
complementary degree `2d - i` satisfies `qPow^(r * d)`-twisted contragredient duality against
`frobInv i`, summing across `poincareDualEquiv d` transforms `alternatingHeckeFrobTrace C r` into
the `qPow^(r * d)`-scaled alternating inverse-Frobenius trace. -/
theorem alternatingHeckeFrobTrace_poincare_duality (C : GradedCohomologyRep E d)
    (frobInv : ∀ i : Fin (2 * d + 1), Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)
    (qPow : E) (r : ℕ)
    (hDual : ∀ i : Fin (2 * d + 1),
      degreeHeckeFrobTrace C (poincareDualIndex d i) r =
        qPow ^ (r * d) * (C.heckeOp i * (frobInv i) ^ r).trace) :
    alternatingHeckeFrobTrace C r =
      qPow ^ (r * d) *
        ∑ i : Fin (2 * d + 1), (-1 : E) ^ (i : ℕ) * (C.heckeOp i * (frobInv i) ^ r).trace := by
  unfold alternatingHeckeFrobTrace
  rw [← Equiv.sum_comp (poincareDualEquiv d)
    (fun j ↦ (-1 : E) ^ (j : ℕ) * degreeHeckeFrobTrace C j r)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poincareDualEquiv_apply, neg_one_pow_poincareDualIndex, hDual i]
  ring

/-- Global Poincaré duality expressed directly in terms of `C.contragredient`: when Frobenius acts
by units `frobUnit` satisfying `qPow^(r * d)`-twisted duality across `poincareDualIndex d`, the
alternating trace equals `qPow ^ (r * d)` times that of `C.contragredient`. -/
theorem alternatingHeckeFrobTrace_eq_contragredient (C : GradedCohomologyRep E d)
    (frobUnit : ∀ i : Fin (2 * d + 1), (Matrix (Fin (C.rankAt i)) (Fin (C.rankAt i)) E)ˣ)
    (hFrob : ∀ i : Fin (2 * d + 1), (frobUnit i).val = C.frobOp i)
    (qPow : E) (r : ℕ)
    (hDual : ∀ i : Fin (2 * d + 1),
      degreeHeckeFrobTrace C (poincareDualIndex d i) r =
        qPow ^ (r * d) * (C.heckeOp i * (((frobUnit i)⁻¹).val) ^ r).trace) :
    alternatingHeckeFrobTrace C r =
      qPow ^ (r * d) * alternatingHeckeFrobTrace (C.contragredient frobUnit hFrob) r := by
  rw [alternatingHeckeFrobTrace_poincare_duality C (fun i ↦ ((frobUnit i)⁻¹).val) qPow r hDual]
  rfl

end CommRing

/-! ### 3. Vandermonde and Deligne–Fujiwara Power-Sum Rigidity -/

section Field

variable {E : Type*} [Field E]

/-- Shifted Vandermonde kernel triviality: over any field `E`, if `α : Fin m → E` consists of
distinct nonzero elements and `∑ j, c j * (α j) ^ (r.val + 1) = 0` for every `r : Fin m`, then
every weight `c j` vanishes. -/
theorem weights_eq_zero_of_powerSum_eq_zero {m : ℕ} {α c : Fin m → E}
    (hInj : Function.Injective α) (hNe : ∀ j : Fin m, α j ≠ 0)
    (hSum : ∀ r : Fin m, ∑ j : Fin m, c j * (α j) ^ (r.val + 1) = 0) :
    ∀ j : Fin m, c j = 0 := by
  let w : Fin m → E := fun j ↦ c j * α j
  have hMulVec : (Matrix.vandermonde α)ᵀ.mulVec w = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, w]
    calc
      ∑ j : Fin m, (α j) ^ (r : ℕ) * (c j * α j)
        = ∑ j : Fin m, c j * (α j) ^ (r.val + 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ]
          ring
      _ = 0 := hSum r
  have hDet : ((Matrix.vandermonde α)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hInj
  have hwZero : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hDet hMulVec
  intro j
  have hcj : c j * α j = 0 := congrFun hwZero j
  exact (mul_eq_zero.mp hcj).resolve_right (hNe j)

/-- Finite-window Vandermonde weight uniqueness: if two weight vectors `a b : Fin m → E` have equal
weighted power sums `∑ j, a j * (α j) ^ (r + 1) = ∑ j, b j * (α j) ^ (r + 1)` for all `r < m` with
distinct nonzero bases `α`, then `a = b`. -/
theorem weights_eq_of_powerSum_eq {m : ℕ} {α a b : Fin m → E}
    (hInj : Function.Injective α) (hNe : ∀ j : Fin m, α j ≠ 0)
    (hEq : ∀ r : ℕ, r < m →
      ∑ j : Fin m, a j * (α j) ^ (r + 1) = ∑ j : Fin m, b j * (α j) ^ (r + 1)) :
    a = b := by
  have hDiff : ∀ r : Fin m, ∑ j : Fin m, (a j - b j) * (α j) ^ (r.val + 1) = 0 := by
    intro r
    have hr := hEq r.val r.isLt
    calc
      ∑ j : Fin m, (a j - b j) * (α j) ^ (r.val + 1)
        = (∑ j : Fin m, a j * (α j) ^ (r.val + 1)) -
            ∑ j : Fin m, b j * (α j) ^ (r.val + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = 0 := sub_eq_zero.mpr hr
  have hZero := weights_eq_zero_of_powerSum_eq_zero hInj hNe hDiff
  ext j
  exact sub_eq_zero.mp (hZero j)

/-- Deligne–Fujiwara asymptotic power-sum rigidity: if weighted power sums over distinct nonzero
eigenvalues `α : Fin m → E` agree for all Frobenius iterates `r ≥ r₀` beyond an arbitrary threshold
`r₀ : ℕ` (in particular for `r₀ = 1`, i.e. all `r ≥ 1`), then the weight vectors coincide. -/
theorem powerSum_weights_unique {m : ℕ} {α a b : Fin m → E}
    (hInj : Function.Injective α) (hNe : ∀ j : Fin m, α j ≠ 0) (r₀ : ℕ)
    (hAsymp : ∀ r : ℕ, r₀ ≤ r →
      ∑ j : Fin m, a j * (α j) ^ r = ∑ j : Fin m, b j * (α j) ^ r) :
    a = b := by
  have hShifted : (fun j ↦ a j * (α j) ^ r₀) = (fun j ↦ b j * (α j) ^ r₀) := by
    refine weights_eq_of_powerSum_eq hInj hNe fun k _ ↦ ?_
    have hk : r₀ ≤ r₀ + (k + 1) := Nat.le_add_right r₀ (k + 1)
    calc
      ∑ j : Fin m, (a j * (α j) ^ r₀) * (α j) ^ (k + 1)
        = ∑ j : Fin m, a j * (α j) ^ (r₀ + (k + 1)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, ← pow_add]
      _ = ∑ j : Fin m, b j * (α j) ^ (r₀ + (k + 1)) := hAsymp (r₀ + (k + 1)) hk
      _ = ∑ j : Fin m, (b j * (α j) ^ r₀) * (α j) ^ (k + 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, ← pow_add]
  ext j
  have hj : a j * (α j) ^ r₀ = b j * (α j) ^ r₀ := congrFun hShifted j
  exact mul_right_cancel₀ (pow_ne_zero r₀ (hNe j)) hj

/-- Middle-degree Hecke–Galois multiplicity isolation: if two middle-concentrated graded
representations of dimension `d` share middle rank `m`, distinct nonzero middle Frobenius
eigenvalues `α`, and equal alternating Hecke–Frobenius traces for all `r ≥ r₀`, then their diagonal
middle Hecke weight vectors `a` and `b` are identical. -/
theorem middleWeights_eq_of_alternatingTrace_eq {d m : ℕ}
    (C₁ C₂ : GradedCohomologyRep E d)
    (hMid₁ : C₁.IsMiddleConcentrated) (hMid₂ : C₂.IsMiddleConcentrated)
    (e₁ : Fin (C₁.rankAt (middleIndex d)) ≃ Fin m)
    (e₂ : Fin (C₂.rankAt (middleIndex d)) ≃ Fin m)
    {α a b : Fin m → E}
    (hInj : Function.Injective α) (hNe : ∀ j : Fin m, α j ≠ 0)
    (hHecke₁ : C₁.heckeOp (middleIndex d) = Matrix.diagonal (a ∘ e₁))
    (hFrob₁ : C₁.frobOp (middleIndex d) = Matrix.diagonal (α ∘ e₁))
    (hHecke₂ : C₂.heckeOp (middleIndex d) = Matrix.diagonal (b ∘ e₂))
    (hFrob₂ : C₂.frobOp (middleIndex d) = Matrix.diagonal (α ∘ e₂))
    (r₀ : ℕ)
    (hTraces : ∀ r : ℕ, r₀ ≤ r → alternatingHeckeFrobTrace C₁ r = alternatingHeckeFrobTrace C₂ r) :
    a = b := by
  refine powerSum_weights_unique hInj hNe r₀ fun r hr ↦ ?_
  have hTr₁ := alternatingHeckeFrobTrace_eq_middle_sum_pow C₁ hMid₁ (a ∘ e₁) (α ∘ e₁)
    hHecke₁ hFrob₁ r
  have hTr₂ := alternatingHeckeFrobTrace_eq_middle_sum_pow C₂ hMid₂ (b ∘ e₂) (α ∘ e₂)
    hHecke₂ hFrob₂ r
  have hSignSq : (-1 : E) ^ d * (-1 : E) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hSum₁ :
      ∑ j : Fin (C₁.rankAt (middleIndex d)), (a ∘ e₁) j * ((α ∘ e₁) j) ^ r =
        ∑ j : Fin m, a j * (α j) ^ r :=
    Equiv.sum_comp e₁ fun j ↦ a j * (α j) ^ r
  have hSum₂ :
      ∑ j : Fin (C₂.rankAt (middleIndex d)), (b ∘ e₂) j * ((α ∘ e₂) j) ^ r =
        ∑ j : Fin m, b j * (α j) ^ r :=
    Equiv.sum_comp e₂ fun j ↦ b j * (α j) ^ r
  have hSignedEq :
      (-1 : E) ^ d * ∑ j : Fin m, a j * (α j) ^ r =
        (-1 : E) ^ d * ∑ j : Fin m, b j * (α j) ^ r := by
    rw [← hSum₁, ← hSum₂, ← hTr₁, ← hTr₂, hTraces r hr]
  calc
    ∑ j : Fin m, a j * (α j) ^ r
      = ((-1 : E) ^ d * (-1 : E) ^ d) * ∑ j : Fin m, a j * (α j) ^ r := by
        rw [hSignSq, one_mul]
    _ = (-1 : E) ^ d * ((-1 : E) ^ d * ∑ j : Fin m, a j * (α j) ^ r) := by
        rw [mul_assoc]
    _ = (-1 : E) ^ d * ((-1 : E) ^ d * ∑ j : Fin m, b j * (α j) ^ r) := by
        rw [hSignedEq]
    _ = ∑ j : Fin m, b j * (α j) ^ r := by
        rw [← mul_assoc, hSignSq, one_mul]

end Field

/-! ### 4. Concrete Geometric Producers and Sharpness Counterexamples -/

/-- Cohomological rank profile `(1, 0, 1)` of the smooth projective line `ℙ¹` (`d = 1`). -/
def projectiveLineRank : Fin (2 * 1 + 1) → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Degreewise Frobenius matrices `(1)`, `0`, `(q)` on the étale cohomology of `ℙ¹` over `𝔽_q`. -/
def projectiveLineFrob (q : ℚ) :
    ∀ i : Fin (2 * 1 + 1), Matrix (Fin (projectiveLineRank i)) (Fin (projectiveLineRank i)) ℚ
  | ⟨0, _⟩ => Matrix.diagonal (fun _ ↦ 1)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => Matrix.diagonal (fun _ ↦ q)

/-- Concrete graded Hecke–Frobenius cohomology representation of the smooth projective curve `ℙ¹`
(`d = 1`) over `ℚ` with identity Hecke correspondences and Frobenius eigenvalues `1` in degree `0`
and `q` in degree `2`. -/
def projectiveLineCohomology (q : ℚ) : GradedCohomologyRep ℚ 1 where
  rankAt := projectiveLineRank
  heckeOp _ := 1
  frobOp := projectiveLineFrob q
  comm_hecke_frob i := by
    rw [one_mul, mul_one]

/-- On `projectiveLineCohomology q`, the alternating Hecke–Frobenius trace equals `1 + q ^ r` for
every Frobenius power `r : ℕ`, matching the Lefschetz fixed-point count `|ℙ¹(𝔽_{q^r})| = 1 + q^r`
for `r ≥ 1` and Euler characteristic `2` at `r = 0`. -/
theorem alternatingHeckeFrobTrace_projectiveLineCohomology (q : ℚ) (r : ℕ) :
    alternatingHeckeFrobTrace (projectiveLineCohomology q) r = 1 + q ^ r := by
  unfold alternatingHeckeFrobTrace
  rw [Fin.sum_univ_three]
  have h0 : degreeHeckeFrobTrace (projectiveLineCohomology q) 0 r = 1 := by
    change ((1 : Matrix (Fin 1) (Fin 1) ℚ) * (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℚ))) ^ r).trace
      = 1
    rw [one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal, Finset.univ_unique,
      Finset.sum_singleton, Pi.pow_apply, one_pow]
  have h1 : degreeHeckeFrobTrace (projectiveLineCohomology q) 1 r = 0 := by
    change ((1 : Matrix (Fin 0) (Fin 0) ℚ) * (0 : Matrix (Fin 0) (Fin 0) ℚ) ^ r).trace = 0
    simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
  have h2 : degreeHeckeFrobTrace (projectiveLineCohomology q) 2 r = q ^ r := by
    change ((1 : Matrix (Fin 1) (Fin 1) ℚ) * (Matrix.diagonal (fun _ : Fin 1 ↦ q)) ^ r).trace =
      q ^ r
    rw [one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal, Finset.univ_unique,
      Finset.sum_singleton, Pi.pow_apply]
  rw [h0, h1, h2]
  norm_num

/-- Cohomological rank profile `(1, 0, 2, 0, 1)` of a compact Shimura surface (`d = 2`) with
1-dimensional boundary degrees `H^0, H^4` and a 2-dimensional middle degree `H^2`. -/
def cuspidalMiddleSurfaceRank : Fin (2 * 2 + 1) → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1

/-- Cuspidal Hecke projector `(0, 0, I_2, 0, 0)` annihilating boundary degrees `H^0, H^4` and
acting as the identity on the middle cuspidal cohomology `H^2`. -/
def cuspidalMiddleSurfaceHecke :
    ∀ i : Fin (2 * 2 + 1),
      Matrix (Fin (cuspidalMiddleSurfaceRank i)) (Fin (cuspidalMiddleSurfaceRank i)) ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0

/-- Frobenius matrices across `Fin 5` for a compact Shimura surface with middle Frobenius
eigenvalues `α₁, α₂` on `H^2` and determinant eigenvalue `α₁ * α₂` on `H^4`. -/
def cuspidalMiddleSurfaceFrob (α₁ α₂ : ℚ) :
    ∀ i : Fin (2 * 2 + 1),
      Matrix (Fin (cuspidalMiddleSurfaceRank i)) (Fin (cuspidalMiddleSurfaceRank i)) ℚ
  | ⟨0, _⟩ => Matrix.diagonal (fun _ ↦ 1)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => Matrix.diagonal ![α₁, α₂]
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => Matrix.diagonal (fun _ ↦ α₁ * α₂)

/-- Concrete graded Hecke–Frobenius representation of a compact Shimura surface (`d = 2`) whose
nonzero boundary cohomology in degrees `0` and `4` is killed by a cuspidal Hecke projector, leaving
Frobenius eigenvalues `α₁, α₂` in middle degree `H^2`. -/
def cuspidalMiddleSurfaceCohomology (α₁ α₂ : ℚ) : GradedCohomologyRep ℚ 2 where
  rankAt := cuspidalMiddleSurfaceRank
  heckeOp := cuspidalMiddleSurfaceHecke
  frobOp := cuspidalMiddleSurfaceFrob α₁ α₂
  comm_hecke_frob i := by
    rcases i with ⟨_ | _ | _ | _ | _ | n, hi⟩
    · simp only [cuspidalMiddleSurfaceHecke, zero_mul, mul_zero]
    · rfl
    · simp only [cuspidalMiddleSurfaceHecke, one_mul, mul_one]
    · rfl
    · simp only [cuspidalMiddleSurfaceHecke, zero_mul, mul_zero]
    · omega

/-- `cuspidalMiddleSurfaceCohomology α₁ α₂` has strictly positive boundary cohomology ranks in
degrees `0` and `4` yet satisfies `IsMiddleConcentrated` via its cuspidal Hecke projector. -/
theorem cuspidalMiddleSurfaceCohomology_isMiddleConcentrated (α₁ α₂ : ℚ) :
    (cuspidalMiddleSurfaceCohomology α₁ α₂).rankAt 0 = 1 ∧
      (cuspidalMiddleSurfaceCohomology α₁ α₂).rankAt 4 = 1 ∧
        (cuspidalMiddleSurfaceCohomology α₁ α₂).IsMiddleConcentrated := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  rcases i with ⟨_ | _ | _ | _ | _ | n, hlt⟩
  · rfl
  · rfl
  · exact absurd rfl hi
  · rfl
  · rfl
  · omega

/-- Alternating Hecke–Frobenius trace of `cuspidalMiddleSurfaceCohomology α₁ α₂`: middle
concentration collapses the 5-term alternating sum to `α₁ ^ r + α₂ ^ r` for every `r : ℕ`. -/
theorem alternatingHeckeFrobTrace_cuspidalMiddleSurfaceCohomology (α₁ α₂ : ℚ) (r : ℕ) :
    alternatingHeckeFrobTrace (cuspidalMiddleSurfaceCohomology α₁ α₂) r = α₁ ^ r + α₂ ^ r := by
  have hMid : (cuspidalMiddleSurfaceCohomology α₁ α₂).IsMiddleConcentrated :=
    (cuspidalMiddleSurfaceCohomology_isMiddleConcentrated α₁ α₂).2.2
  have hHecke :
      (cuspidalMiddleSurfaceCohomology α₁ α₂).heckeOp (middleIndex 2) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℚ)) := by
    change (1 : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℚ))
    exact Matrix.diagonal_one.symm
  have hFrob :
      (cuspidalMiddleSurfaceCohomology α₁ α₂).frobOp (middleIndex 2) =
        Matrix.diagonal ![α₁, α₂] :=
    rfl
  rw [alternatingHeckeFrobTrace_eq_middle_sum_pow (cuspidalMiddleSurfaceCohomology α₁ α₂)
    hMid (fun _ ↦ 1) ![α₁, α₂] hHecke hFrob r]
  change (-1 : ℚ) ^ 2 * ∑ j : Fin 2, (1 : ℚ) * (![α₁, α₂] j) ^ r = α₁ ^ r + α₂ ^ r
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  ring

/-- Sharpness of `IsMiddleConcentrated` in `alternatingHeckeFrobTrace_eq_middle`: without middle
concentration, `projectiveLineCohomology 2` satisfies `alternatingHeckeFrobTrace C r = 1 + 2^r`,
which strictly differs from `(-1)^1 * degreeHeckeFrobTrace C (middleIndex 1) r = 0` for all `r`. -/
theorem exists_nonConcentrated_alternatingTrace_ne_middle :
    ∃ C : GradedCohomologyRep ℚ 1,
      ¬ C.IsMiddleConcentrated ∧
        ∀ r : ℕ,
          alternatingHeckeFrobTrace C r ≠
            (-1 : ℚ) ^ 1 * degreeHeckeFrobTrace C (middleIndex 1) r := by
  refine ⟨projectiveLineCohomology 2, ?_, ?_⟩
  · intro hMid
    have h0Ne : (0 : Fin (2 * 1 + 1)) ≠ middleIndex 1 := by
      intro hEq
      have hVal : (0 : ℕ) = 1 := congrArg Fin.val hEq
      omega
    have hZeroMat : (projectiveLineCohomology 2).heckeOp 0 = 0 := hMid 0 h0Ne
    change (1 : Matrix (Fin 1) (Fin 1) ℚ) = 0 at hZeroMat
    have hEntry : (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 = (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 0 := by
      rw [hZeroMat]
    norm_num at hEntry
  · intro r
    rw [alternatingHeckeFrobTrace_projectiveLineCohomology 2 r]
    have hMidZero : degreeHeckeFrobTrace (projectiveLineCohomology 2) (middleIndex 1) r = 0 := by
      change ((1 : Matrix (Fin 0) (Fin 0) ℚ) * (0 : Matrix (Fin 0) (Fin 0) ℚ) ^ r).trace = 0
      simp only [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty]
    rw [hMidZero, mul_zero]
    have hPos : (0 : ℚ) < 1 + (2 : ℚ) ^ r := by positivity
    exact ne_of_gt hPos

/-- Sharpness of `Function.Injective α` in `weights_eq_of_powerSum_eq` and
`powerSum_weights_unique`: nonzero duplicate bases `α = ![3, 3]` admit distinct weight vectors
`a = ![1, 0]` and `b = ![0, 1]` whose power sums coincide for every `r : ℕ`. -/
theorem exists_duplicate_bases_powerSum_collision :
    ∃ α a b : Fin 2 → ℚ,
      (∀ j : Fin 2, α j ≠ 0) ∧
        ¬ Function.Injective α ∧
          a ≠ b ∧
            ∀ r : ℕ, ∑ j : Fin 2, a j * (α j) ^ r = ∑ j : Fin 2, b j * (α j) ^ r := by
  refine ⟨![3, 3], ![1, 0], ![0, 1], ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · norm_num
    · norm_num
  · intro hInj
    have h01 : (0 : Fin 2) = 1 := hInj rfl
    omega
  · intro hEq
    have h0 : (![(1 : ℚ), 0] : Fin 2 → ℚ) 0 = (![0, 1] : Fin 2 → ℚ) 0 := congrFun hEq 0
    norm_num at h0
  · intro r
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add]

/-- Sharpness of `∀ j, α j ≠ 0` in `weights_eq_of_powerSum_eq` and `powerSum_weights_unique`:
injective bases `α = ![0, 2]` containing `0` admit distinct weight vectors `a = ![1, 0]` and
`b = ![0, 0]` whose positive-exponent power sums coincide for every `r : ℕ`. -/
theorem exists_zero_base_powerSum_collision :
    ∃ α a b : Fin 2 → ℚ,
      Function.Injective α ∧
        (∃ j : Fin 2, α j = 0) ∧
          a ≠ b ∧
            ∀ r : ℕ,
              ∑ j : Fin 2, a j * (α j) ^ (r + 1) = ∑ j : Fin 2, b j * (α j) ^ (r + 1) := by
  refine ⟨![0, 2], ![1, 0], ![0, 0], ?_, ⟨0, rfl⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i
    · fin_cases j
      · rfl
      · norm_num at hij
    · fin_cases j
      · norm_num at hij
      · rfl
  · intro hEq
    have h0 : (![(1 : ℚ), 0] : Fin 2 → ℚ) 0 = (![0, 0] : Fin 2 → ℚ) 0 := congrFun hEq 0
    norm_num at h0
  · intro r
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow (Nat.succ_ne_zero r), mul_zero, zero_mul, add_zero]

end NumberTheory.KottwitzShinTrace
