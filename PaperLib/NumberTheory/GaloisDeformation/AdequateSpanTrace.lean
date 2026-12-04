/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adequacy Criteria, Trace-Pairing Duality, and Semisimple Endomorphism Spanning

Jack Thorne's adequacy criterion for subgroups of general linear groups, nondegeneracy and
annihilator duality of the matrix trace pairing, scalar-adjoint splitting on
$\mathfrak{gl}_n = K \cdot I_n \oplus \mathfrak{sl}_n$, Maschke averaging for first group
cohomology, and comparison with Clozel-Harris-Taylor bigness above $l > 2(n + 1)$.

1. **Prime threshold arithmetic**: `thornePrimeBound n = 2 * (n + 1)` controls prime divisibility
   of $n$, $2$, and $(n + 1)!$, giving invertibility of $(n : K)$ over fields of characteristic
   $l > 2(n + 1)$.
2. **Trace pairing and scalar-adjoint splitting**: `tracePairing`, `conjAct`,
   `tracelessSubmodule`, `scalarSubmodule`, `scalarPart`, and `tracelessPart` yield
   $M_n(K) = K \cdot I_n \oplus \mathfrak{sl}_n(K)$ and restricted trace nondegeneracy.
3. **Trace-orthogonal duality and spanning**: `traceOrthogonal` and `traceDualMap` prove
   $\dim_K W + \dim_K W^\perp = n^2$, $(W^\perp)^\perp = W$, and
   `span_eq_top_iff_traceOrthogonal_eq_bot`.
4. **Group cohomology, adequacy, and bigness**: `IsOneCocycle`, `IsOneCoboundary`,
   `FirstCohomologyVanishes`, `IsSemisimpleMatrix`, `IsThorneAdequate`, `IsTraceProjector`, and
   `IsBigRep`.
5. **Ground realizations and sharpness**: dihedral representations over $\mathbb{Z}/7\mathbb{Z}$
   and $\mathbb{Q}$ plus characteristic-$2$, diagonal, and order-$7$ unipotent counterexamples.
-/

public section

namespace PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace

/-! ### Section 1: Guralnick-Herzig-Taylor-Thorne prime threshold arithmetic -/

section PrimeBound

/-- The Guralnick-Herzig-Taylor-Thorne prime threshold $2(n + 1)$ in dimension $n$. -/
@[expose] def thornePrimeBound (n : ℕ) : ℕ := 2 * (n + 1)
/-- At dimension zero, `thornePrimeBound 0` equals $2$. -/
@[scoped simp] theorem thornePrimeBound_zero : thornePrimeBound 0 = 2 := rfl
/-- Incrementing $n$ increases `thornePrimeBound` by $2$. -/
theorem thornePrimeBound_succ (n : ℕ) : thornePrimeBound (n + 1) = thornePrimeBound n + 2 :=
  Nat.mul_succ 2 (n + 1)
/-- Strict monotonicity of `thornePrimeBound`. -/
theorem thornePrimeBound_strictMono {m n : ℕ} (hmn : m < n) :
    thornePrimeBound m < thornePrimeBound n :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hmn 1) Nat.zero_lt_two
/-- For $n \ge 1$, `thornePrimeBound n` is at least $4$. -/
theorem four_le_thornePrimeBound {n : ℕ} (hn : 1 ≤ n) : 4 ≤ thornePrimeBound n :=
  Nat.mul_le_mul_left 2 (Nat.succ_le_succ hn)
/-- Any integer $l > 2(n + 1)$ with $n \ge 1$ satisfies $5 \le l$. -/
theorem five_le_of_thornePrimeBound_lt {n l : ℕ} (hn : 1 ≤ n) (hbound : thornePrimeBound n < l) :
    5 ≤ l :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (four_le_thornePrimeBound hn) hbound)
/-- Any prime $l > 2(n + 1)$ with $n \ge 1$ is odd ($l \bmod 2 = 1$). -/
theorem odd_mod_of_thornePrimeBound_lt {n l : ℕ} (hl : Nat.Prime l) (hn : 1 ≤ n)
    (hbound : thornePrimeBound n < l) : l % 2 = 1 := by
  have h5 := five_le_of_thornePrimeBound_lt hn hbound
  exact hl.mod_two_eq_one_iff_ne_two.mpr (by omega)
/-- Any integer $l > 2(n + 1)$ strictly exceeds both $n$ and $n + 1$. -/
theorem lt_and_add_one_lt_of_thornePrimeBound_lt {n l : ℕ} (hbound : thornePrimeBound n < l) :
    n < l ∧ n + 1 < l := by
  unfold thornePrimeBound at hbound
  omega
/-- Whenever $1 \le n$ and $l > 2(n + 1)$, $l$ divides neither $n$ nor $2$. -/
theorem not_dvd_dim_and_two_of_thornePrimeBound_lt {n l : ℕ} (hn : 1 ≤ n)
    (hbound : thornePrimeBound n < l) : ¬ (l ∣ n) ∧ ¬ (l ∣ 2) := by
  have h5 := five_le_of_thornePrimeBound_lt hn hbound
  have hlt := (lt_and_add_one_lt_of_thornePrimeBound_lt hbound).1
  exact ⟨Nat.not_dvd_of_pos_of_lt (by omega) hlt, Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
/-- For any prime $l > 2(n + 1)$, $l$ does not divide $(n + 1)!$. -/
theorem not_dvd_factorial_of_thornePrimeBound_lt {n l : ℕ} (hl : Nat.Prime l)
    (hbound : thornePrimeBound n < l) : ¬ (l ∣ Nat.factorial (n + 1)) := by
  have hndvd : ∀ m : ℕ, m < l → ¬ (l ∣ Nat.factorial m) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ hl.not_dvd_one
    | succ k ih =>
      intro hkl hdvd
      rw [Nat.factorial_succ] at hdvd
      exact (hl.dvd_mul.mp hdvd).elim (Nat.not_dvd_of_pos_of_lt (by omega) hkl) (ih (by omega))
  exact hndvd (n + 1) (lt_and_add_one_lt_of_thornePrimeBound_lt hbound).2
/-- Over a field $K$ of characteristic $l > 2(n + 1)$ with $1 \le n$, $(n : K) \neq 0$. -/
theorem natCast_dim_ne_zero_of_thornePrimeBound {K : Type*} [Field K] {n l : ℕ}
    (hchar : ringChar K = l) (hn : 1 ≤ n) (hbound : thornePrimeBound n < l) : (n : K) ≠ 0 := by
  rw [Ne, ringChar.spec, hchar]
  exact (not_dvd_dim_and_two_of_thornePrimeBound_lt hn hbound).1
/-- Over a field $K$ of characteristic $l > 2(n + 1)$ with $1 \le n$, $(2 : K) \neq 0$. -/
theorem natCast_two_ne_zero_of_thornePrimeBound {K : Type*} [Field K] {n l : ℕ}
    (hchar : ringChar K = l) (hn : 1 ≤ n) (hbound : thornePrimeBound n < l) : (2 : K) ≠ 0 := by
  have h2 : ((2 : ℕ) : K) ≠ 0 := by
    rw [Ne, ringChar.spec, hchar]
    exact (not_dvd_dim_and_two_of_thornePrimeBound_lt hn hbound).2
  simpa using h2
/-- Over a field $K$ of characteristic $l > 2(n + 1)$ with $1 \le n$, $(n : K)$ is invertible. -/
theorem isUnit_and_mul_inv_of_thornePrimeBound {K : Type*} [Field K] {n l : ℕ}
    (hchar : ringChar K = l) (hn : 1 ≤ n) (hbound : thornePrimeBound n < l) :
    IsUnit (n : K) ∧ (n : K) * (n : K)⁻¹ = 1 := by
  have hne := natCast_dim_ne_zero_of_thornePrimeBound hchar hn hbound
  exact ⟨hne.isUnit, mul_inv_cancel₀ hne⟩
/-- Combined prime-characteristic nonvanishing above `thornePrimeBound n`. -/
theorem thornePrimeBound_char_nonvanishing {K : Type*} [Field K] {n l : ℕ}
    (hl : Nat.Prime l) (hchar : ringChar K = l) (hn : 1 ≤ n) (hbound : thornePrimeBound n < l) :
    l % 2 = 1 ∧ (n : K) ≠ 0 ∧ (2 : K) ≠ 0 ∧ (Nat.factorial (n + 1) : K) ≠ 0 := by
  refine ⟨odd_mod_of_thornePrimeBound_lt hl hn hbound,
    natCast_dim_ne_zero_of_thornePrimeBound hchar hn hbound,
    natCast_two_ne_zero_of_thornePrimeBound hchar hn hbound, ?_⟩
  rw [Ne, ringChar.spec, hchar]
  exact not_dvd_factorial_of_thornePrimeBound_lt hl hbound

end PrimeBound

/-! ### Section 2: Matrix trace pairing, conjugation action, and scalar-adjoint splitting -/

section TracePairing

/-- Symmetric bilinear trace pairing $\langle A, B \rangle = \mathrm{tr}(A B)$ on $M_n(R)$. -/
@[expose] def tracePairing {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) : R :=
  Matrix.trace (A * B)
/-- Symmetry $\mathrm{tr}(A B) = \mathrm{tr}(B A)$ of `tracePairing`. -/
theorem tracePairing_symm {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    tracePairing A B = tracePairing B A := Matrix.trace_mul_comm A B
/-- Left zero law for `tracePairing`. -/
@[scoped simp] theorem tracePairing_zero_left {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : tracePairing 0 B = 0 := by simp [tracePairing]
/-- Right zero law for `tracePairing`. -/
@[scoped simp] theorem tracePairing_zero_right {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : tracePairing A 0 = 0 := by simp [tracePairing]
/-- Left $R$-linearity of `tracePairing`. -/
theorem tracePairing_linear_left {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (A₁ A₂ B : Matrix (Fin n) (Fin n) R) :
    tracePairing (A₁ + A₂) B = tracePairing A₁ B + tracePairing A₂ B ∧
      tracePairing (c • A₁) B = c * tracePairing A₁ B :=
  ⟨by simp [tracePairing, add_mul], by simp [tracePairing]⟩
/-- Right $R$-linearity of `tracePairing`. -/
theorem tracePairing_linear_right {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (A B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    tracePairing A (B₁ + B₂) = tracePairing A B₁ + tracePairing A B₂ ∧
      tracePairing A (c • B₁) = c * tracePairing A B₁ :=
  ⟨by simp [tracePairing, mul_add], by simp [tracePairing]⟩
/-- Pairing `Matrix.single i j 1` on the left against $A$ extracts $A_{j, i}$. -/
theorem tracePairing_single_left {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n)
    (A : Matrix (Fin n) (Fin n) R) : tracePairing (Matrix.single i j (1 : R)) A = A j i := by
  unfold tracePairing
  rw [Matrix.trace_single_mul, one_smul]
/-- Pairing $A$ on the right against `Matrix.single i j 1` extracts $A_{j, i}$. -/
theorem tracePairing_single_right {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    tracePairing A (Matrix.single i j (1 : R)) = A j i := by
  rw [tracePairing_symm, tracePairing_single_left]
/-- Left nondegeneracy of `tracePairing` over any commutative ring $R$. -/
theorem forall_tracePairing_eq_zero_left_iff {R : Type*} [CommRing R] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) R} :
    (∀ X : Matrix (Fin n) (Fin n) R, tracePairing X B = 0) ↔ B = 0 :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ (tracePairing_single_left j i B).symm.trans (h _),
    fun h X ↦ by rw [h, tracePairing_zero_right]⟩
/-- Right nondegeneracy of `tracePairing` over any commutative ring $R$. -/
theorem forall_tracePairing_eq_zero_right_iff {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    (∀ Y : Matrix (Fin n) (Fin n) R, tracePairing A Y = 0) ↔ A = 0 :=
  ⟨fun h ↦ forall_tracePairing_eq_zero_left_iff.mp fun X ↦ (tracePairing_symm X A).trans (h X),
    fun h Y ↦ by rw [h, tracePairing_zero_left]⟩

/-- Adjoint conjugation action $g \cdot X = g X g^{-1}$ of $\mathrm{GL}_n(R)$ on $M_n(R)$. -/
@[expose] def conjAct {R : Type*} [CommRing R] {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := g.1 * X * (g⁻¹).1
/-- Identity element acts trivially under `conjAct`. -/
@[scoped simp] theorem conjAct_one {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    conjAct (1 : Matrix.GeneralLinearGroup (Fin n) R) X = X := by simp [conjAct]
/-- Multiplicative associativity $(g h) \cdot X = g \cdot (h \cdot X)$ of `conjAct`. -/
theorem conjAct_mul {R : Type*} [CommRing R] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    conjAct (g * h) X = conjAct g (conjAct h X) := by simp [conjAct, mul_inv_rev, Matrix.mul_assoc]
/-- $R$-linearity of `conjAct` in the matrix argument. -/
theorem conjAct_linear {R : Type*} [CommRing R] {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : R) (X Y : Matrix (Fin n) (Fin n) R) :
    conjAct g (X + Y) = conjAct g X + conjAct g Y ∧ conjAct g (c • X) = c • conjAct g X :=
  ⟨by simp [conjAct, mul_add, add_mul], by simp [conjAct]⟩
/-- Multiplicativity $g(X Y)g^{-1} = (g X g^{-1})(g Y g^{-1})$ of `conjAct`. -/
theorem conjAct_mul_matrix {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    conjAct g (X * Y) = conjAct g X * conjAct g Y := by
  unfold conjAct
  have hinv : (g⁻¹).1 * g.1 = (1 : Matrix (Fin n) (Fin n) R) := g.inv_val
  calc
    g.1 * (X * Y) * (g⁻¹).1 = g.1 * X * ((g⁻¹).1 * g.1) * Y * (g⁻¹).1 := by
      rw [hinv, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    _ = (g.1 * X * (g⁻¹).1) * (g.1 * Y * (g⁻¹).1) := by simp [Matrix.mul_assoc]
/-- Matrix trace is invariant under `conjAct`. -/
theorem trace_conjAct {R : Type*} [CommRing R] {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) : Matrix.trace (conjAct g X) = Matrix.trace X := by
  unfold conjAct
  have hinv : (g⁻¹).1 * g.1 = (1 : Matrix (Fin n) (Fin n) R) := g.inv_val
  rw [Matrix.trace_mul_comm (g.1 * X) (g⁻¹).1, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
/-- Simultaneous `conjAct`-invariance of `tracePairing`. -/
theorem tracePairing_conjAct {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) (A B : Matrix (Fin n) (Fin n) R) :
    tracePairing (conjAct g A) (conjAct g B) = tracePairing A B := by
  unfold tracePairing
  rw [← conjAct_mul_matrix, trace_conjAct]

end TracePairing

/-! ### Traceless adjoint Lie submodule and scalar-traceless decomposition -/

section TracelessSplit

/-- The $R$-submodule $\mathfrak{sl}_n(R) = \{X \in M_n(R) \mid \mathrm{tr}(X) = 0\}$. -/
@[expose] def tracelessSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {X : Matrix (Fin n) (Fin n) R | Matrix.trace X = 0}
  add_mem' {A B} hA hB := by
    change Matrix.trace (A + B) = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  zero_mem' := Matrix.trace_zero (Fin n) R
  smul_mem' c {A} hA := by
    change Matrix.trace (c • A) = 0
    rw [Matrix.trace_smul, hA, smul_zero]
/-- Membership in `tracelessSubmodule n R` iff `Matrix.trace X = 0`. -/
@[scoped simp] theorem mem_tracelessSubmodule_iff {R : Type*} [CommRing R] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) R} : X ∈ tracelessSubmodule n R ↔ Matrix.trace X = 0 := Iff.rfl
/-- `tracelessSubmodule n R` is stable under `conjAct`. -/
theorem conjAct_mem_tracelessSubmodule {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) {X : Matrix (Fin n) (Fin n) R}
    (hX : X ∈ tracelessSubmodule n R) : conjAct g X ∈ tracelessSubmodule n R := by
  rw [mem_tracelessSubmodule_iff, trace_conjAct]
  exact hX
/-- Every matrix commutator $A B - B A$ belongs to `tracelessSubmodule n R`. -/
theorem commutator_mem_tracelessSubmodule {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : A * B - B * A ∈ tracelessSubmodule n R := by
  rw [mem_tracelessSubmodule_iff, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The $R$-submodule $R \cdot I_n \le M_n(R)$ of scalar matrices. -/
@[expose] def scalarSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {X : Matrix (Fin n) (Fin n) R | ∃ c : R, c • (1 : Matrix (Fin n) (Fin n) R) = X}
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, add_smul c₁ c₂ (1 : Matrix (Fin n) (Fin n) R)⟩
  zero_mem' := ⟨0, zero_smul R (1 : Matrix (Fin n) (Fin n) R)⟩
  smul_mem' r := by
    rintro _ ⟨c, rfl⟩
    exact ⟨r * c, mul_smul r c (1 : Matrix (Fin n) (Fin n) R)⟩
/-- Membership in `scalarSubmodule n R` characterizes scalar multiples of $I_n$. -/
theorem mem_scalarSubmodule_iff {R : Type*} [CommRing R] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) R} :
    X ∈ scalarSubmodule n R ↔ ∃ c : R, c • (1 : Matrix (Fin n) (Fin n) R) = X := Iff.rfl
/-- The identity matrix lies in `scalarSubmodule n R`. -/
theorem one_mem_scalarSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    (1 : Matrix (Fin n) (Fin n) R) ∈ scalarSubmodule n R :=
  ⟨1, one_smul R (1 : Matrix (Fin n) (Fin n) R)⟩
/-- `conjAct g` acts trivially on `scalarSubmodule n R`. -/
theorem conjAct_eq_of_mem_scalarSubmodule {R : Type*} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) {X : Matrix (Fin n) (Fin n) R}
    (hX : X ∈ scalarSubmodule n R) : conjAct g X = X := by
  obtain ⟨c, rfl⟩ := hX
  rw [(conjAct_linear g c 1 0).2]
  unfold conjAct
  have hinv : g.1 * (g⁻¹).1 = (1 : Matrix (Fin n) (Fin n) R) := g.val_inv
  rw [Matrix.mul_one, hinv]

/-- Scalar component $(\mathrm{tr}(A) \cdot n^{-1}) \cdot I_n$ when $(n : K) \neq 0$. -/
@[expose] def scalarPart {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (Matrix.trace A * ((Units.mk0 (n : K) hn)⁻¹ : Kˣ).val) • (1 : Matrix (Fin n) (Fin n) K)

/-- Traceless component $A - \mathrm{scalarPart}(A)$ in $\mathfrak{sl}_n(K)$. -/
@[expose] def tracelessPart {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := A - scalarPart hn A
/-- Explicit field-inverse formula for `scalarPart hn A`. -/
@[scoped simp] theorem scalarPart_eq {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) :
    scalarPart hn A = (Matrix.trace A * (n : K)⁻¹) • (1 : Matrix (Fin n) (Fin n) K) := by
  simp [scalarPart]
/-- `scalarPart hn A` lies in `scalarSubmodule n K` and has trace `Matrix.trace A`. -/
theorem scalarPart_mem_and_trace {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) :
    scalarPart hn A ∈ scalarSubmodule n K ∧ Matrix.trace (scalarPart hn A) = Matrix.trace A := by
  refine ⟨⟨Matrix.trace A * (n : K)⁻¹, (scalarPart_eq hn A).symm⟩, ?_⟩
  rw [scalarPart_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    mul_assoc, inv_mul_cancel₀ hn, mul_one]
/-- `tracelessPart hn A` has trace zero and belongs to `tracelessSubmodule n K`. -/
theorem tracelessPart_trace_and_mem {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (tracelessPart hn A) = 0 ∧ tracelessPart hn A ∈ tracelessSubmodule n K := by
  have htr : Matrix.trace (tracelessPart hn A) = 0 := by
    unfold tracelessPart
    rw [Matrix.trace_sub, (scalarPart_mem_and_trace hn A).2, sub_self]
  exact ⟨htr, htr⟩
/-- Additive decomposition `scalarPart hn A + tracelessPart hn A = A`. -/
theorem scalarPart_add_tracelessPart {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) : scalarPart hn A + tracelessPart hn A = A :=
  add_sub_cancel (scalarPart hn A) A
/-- Trivial intersection of `scalarSubmodule` and `tracelessSubmodule` when $(n : K) \neq 0$. -/
theorem scalarSubmodule_inf_tracelessSubmodule {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0) :
    scalarSubmodule n K ⊓ tracelessSubmodule n K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro X ⟨⟨c, rfl⟩, htr⟩
  change Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) K)) = 0 at htr
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at htr
  exact htr.elim (fun hc ↦ hc ▸ zero_smul K (1 : Matrix (Fin n) (Fin n) K)) fun hz ↦ absurd hz hn
/-- Spanning `scalarSubmodule n K ⊔ tracelessSubmodule n K = ⊤` when $(n : K) \neq 0$. -/
theorem scalarSubmodule_sup_tracelessSubmodule {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0) :
    scalarSubmodule n K ⊔ tracelessSubmodule n K = ⊤ :=
  Submodule.eq_top_iff'.mpr fun A ↦ scalarPart_add_tracelessPart hn A ▸
    Submodule.add_mem_sup (scalarPart_mem_and_trace hn A).1 (tracelessPart_trace_and_mem hn A).2
/-- Direct-sum complementarity `IsCompl (scalarSubmodule n K) (tracelessSubmodule n K)`. -/
theorem isCompl_scalarSubmodule_tracelessSubmodule {K : Type*} [Field K] {n : ℕ}
    (hn : (n : K) ≠ 0) : IsCompl (scalarSubmodule n K) (tracelessSubmodule n K) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  exact ⟨scalarSubmodule_inf_tracelessSubmodule hn, scalarSubmodule_sup_tracelessSubmodule hn⟩
/-- Nondegeneracy of `tracePairing` restricted to `tracelessSubmodule n K` when $(n : K) \neq 0$. -/
theorem tracelessSubmodule_tracePairing_nondeg {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    {B : Matrix (Fin n) (Fin n) K} (hB : B ∈ tracelessSubmodule n K) :
    (∀ X ∈ tracelessSubmodule n K, tracePairing X B = 0) ↔ B = 0 := by
  refine ⟨fun h ↦ forall_tracePairing_eq_zero_left_iff.mp fun Y ↦ ?_,
    fun h X _ ↦ by rw [h, tracePairing_zero_right]⟩
  rw [← scalarPart_add_tracelessPart hn Y,
    (tracePairing_linear_left 1 (scalarPart hn Y) (tracelessPart hn Y) B).1,
    h (tracelessPart hn Y) (tracelessPart_trace_and_mem hn Y).2,
    scalarPart_eq, (tracePairing_linear_left (Matrix.trace Y * (n : K)⁻¹) 1 0 B).2]
  unfold tracePairing
  rw [Matrix.one_mul, mem_tracelessSubmodule_iff.mp hB, mul_zero, add_zero]

end TracelessSplit

/-! ### Section 3: Trace-orthogonal annihilator duality and semisimple matrix spanning -/

section TraceDuality

/-- Trace-orthogonal annihilator $W^\perp = \{B \in M_n(R) \mid \forall A \in W,\,
\mathrm{tr}(A B) = 0\}$. -/
@[expose] def traceOrthogonal {R : Type*} [CommRing R] {n : ℕ}
    (W : Submodule R (Matrix (Fin n) (Fin n) R)) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {B : Matrix (Fin n) (Fin n) R | ∀ A ∈ W, tracePairing A B = 0}
  add_mem' {B₁ B₂} h₁ h₂ A hA := by
    rw [(tracePairing_linear_right 1 A B₁ B₂).1, h₁ A hA, h₂ A hA, add_zero]
  zero_mem' A _ := tracePairing_zero_right A
  smul_mem' c {B} hB A hA := by
    rw [(tracePairing_linear_right c A B 0).2, hB A hA, mul_zero]
/-- Membership in `traceOrthogonal W` holds iff `tracePairing A B = 0` for all $A \in W$. -/
theorem mem_traceOrthogonal_iff {R : Type*} [CommRing R] {n : ℕ}
    {W : Submodule R (Matrix (Fin n) (Fin n) R)} {B : Matrix (Fin n) (Fin n) R} :
    B ∈ traceOrthogonal W ↔ ∀ A ∈ W, tracePairing A B = 0 := Iff.rfl
/-- Antitone inclusion $W_1 \le W_2 \implies W_2^\perp \le W_1^\perp$. -/
theorem traceOrthogonal_antitone {R : Type*} [CommRing R] {n : ℕ}
    {W₁ W₂ : Submodule R (Matrix (Fin n) (Fin n) R)} (h : W₁ ≤ W₂) :
    traceOrthogonal W₂ ≤ traceOrthogonal W₁ := fun _ hB A hA ↦ hB A (h hA)
/-- `traceOrthogonal` swaps $\top$ and $\bot$. -/
theorem traceOrthogonal_top_and_bot (n : ℕ) (R : Type*) [CommRing R] :
    traceOrthogonal (⊤ : Submodule R (Matrix (Fin n) (Fin n) R)) = ⊥ ∧
      traceOrthogonal (⊥ : Submodule R (Matrix (Fin n) (Fin n) R)) = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    exact fun _ hB ↦ forall_tracePairing_eq_zero_left_iff.mp fun X ↦ hB X Submodule.mem_top
  · rw [Submodule.eq_top_iff']
    intro B _ hA
    rw [(Submodule.mem_bot (R := R)).mp hA, tracePairing_zero_left]
/-- Inclusion $W \le (W^\perp)^\perp$ over any commutative ring $R$. -/
theorem le_traceOrthogonal_traceOrthogonal {R : Type*} [CommRing R] {n : ℕ}
    (W : Submodule R (Matrix (Fin n) (Fin n) R)) : W ≤ traceOrthogonal (traceOrthogonal W) :=
  fun A hA B hB ↦ (tracePairing_symm B A).trans (hB A hA)
/-- Equivariance of `traceOrthogonal` under `conjAct`. -/
theorem conjAct_mem_traceOrthogonal {R : Type*} [CommRing R] {n : ℕ}
    {W : Submodule R (Matrix (Fin n) (Fin n) R)} (g : Matrix.GeneralLinearGroup (Fin n) R)
    (hW : ∀ A ∈ W, conjAct g⁻¹ A ∈ W) {B : Matrix (Fin n) (Fin n) R} (hB : B ∈ traceOrthogonal W) :
    conjAct g B ∈ traceOrthogonal W := fun A hA ↦ by
  have hAg : conjAct g (conjAct g⁻¹ A) = A := by rw [← conjAct_mul, mul_inv_cancel, conjAct_one]
  rw [← hAg, tracePairing_conjAct]
  exact hB (conjAct g⁻¹ A) (hW A hA)
/-- `traceOrthogonal` of `Submodule.span R S` tests vanishing only on $S$. -/
theorem mem_traceOrthogonal_span_iff {R : Type*} [CommRing R] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) R)} {B : Matrix (Fin n) (Fin n) R} :
    B ∈ traceOrthogonal (Submodule.span R S) ↔ ∀ A ∈ S, tracePairing A B = 0 :=
  ⟨fun hB A hA ↦ hB A (Submodule.subset_span hA), fun hS _ hA ↦
    Submodule.span_induction (fun X hX ↦ hS X hX) (tracePairing_zero_left B)
      (fun X Y _ _ hX hY ↦ by rw [(tracePairing_linear_left 1 X Y B).1, hX, hY, add_zero])
      (fun c X _ hX ↦ by rw [(tracePairing_linear_left c X 0 B).2, hX, mul_zero]) hA⟩

/-- Canonical $R$-linear map $M_n(R) \to \mathrm{Hom}_R(W, R)$ induced by `tracePairing`. -/
@[expose]
def traceDualMap {R : Type*} [CommRing R] {n : ℕ} (W : Submodule R (Matrix (Fin n) (Fin n) R)) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Module.Dual R W where
  toFun B :=
    { toFun := fun A ↦ tracePairing A.1 B
      map_add' := fun A₁ A₂ ↦ (tracePairing_linear_left 1 A₁.1 A₂.1 B).1
      map_smul' := fun c A ↦ by
        simpa [smul_eq_mul] using (tracePairing_linear_left c A.1 0 B).2 }
  map_add' B₁ B₂ := LinearMap.ext fun A ↦ (tracePairing_linear_right 1 A.1 B₁ B₂).1
  map_smul' c B := LinearMap.ext fun A ↦ by
    simpa [smul_eq_mul] using (tracePairing_linear_right c A.1 B 0).2
/-- Evaluation of `traceDualMap W B` on $A \in W$. -/
@[scoped simp] theorem traceDualMap_apply {R : Type*} [CommRing R] {n : ℕ}
    (W : Submodule R (Matrix (Fin n) (Fin n) R)) (B : Matrix (Fin n) (Fin n) R) (A : W) :
    traceDualMap W B A = tracePairing A.1 B := rfl
/-- The kernel of `traceDualMap W` equals `traceOrthogonal W`. -/
theorem ker_traceDualMap {R : Type*} [CommRing R] {n : ℕ}
    (W : Submodule R (Matrix (Fin n) (Fin n) R)) :
    LinearMap.ker (traceDualMap W) = traceOrthogonal W := by
  ext X
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, traceDualMap_apply,
    mem_traceOrthogonal_iff]
  exact ⟨fun h Y hY ↦ h ⟨Y, hY⟩, fun h ⟨Y, hY⟩ ↦ h Y hY⟩
/-- Over a field $K$, `traceDualMap W` is surjective onto `Module.Dual K W`. -/
theorem surjective_traceDualMap {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) : Function.Surjective (traceDualMap W) := by
  intro φ
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend φ
  refine ⟨Matrix.of fun i j ↦ Φ (Matrix.single j i 1), LinearMap.ext fun ⟨A, hA⟩ ↦ ?_⟩
  change tracePairing A (Matrix.of fun i j ↦ Φ (Matrix.single j i 1)) = φ ⟨A, hA⟩
  have hA_eq : A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : K) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
  have hΦA : Φ A = tracePairing A (Matrix.of fun i j ↦ Φ (Matrix.single j i 1)) := by
    conv_lhs => rw [hA_eq]
    simp only [map_sum, map_smul, smul_eq_mul]
    unfold tracePairing Matrix.trace Matrix.diag
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
  exact hΦA.symm.trans (congrFun (congrArg DFunLike.coe hΦ) ⟨A, hA⟩)
/-- Dimension formula $\dim_K W + \dim_K W^\perp = n^2$ over a field $K$. -/
theorem finrank_add_finrank_traceOrthogonal {K : Type*} [Field K] {n : ℕ}
    [Module.Finite K (Matrix (Fin n) (Fin n) K)]
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Module.finrank K W + Module.finrank K (traceOrthogonal W) = n * n := by
  have hker := LinearMap.finrank_range_add_finrank_ker (traceDualMap W)
  have hrange : LinearMap.range (traceDualMap W) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_traceDualMap W)
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, ker_traceDualMap, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one] at hker
  exact hker
/-- Double trace-orthogonal involution $(W^\perp)^\perp = W$ over a field $K$. -/
theorem traceOrthogonal_traceOrthogonal {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    traceOrthogonal (traceOrthogonal W) = W := by
  have h1 := finrank_add_finrank_traceOrthogonal W
  have h2 := finrank_add_finrank_traceOrthogonal (traceOrthogonal W)
  exact (Submodule.eq_of_le_of_finrank_eq (le_traceOrthogonal_traceOrthogonal W) (by omega)).symm
/-- $W = \top$ if and only if `traceOrthogonal W = ⊥` over a field $K$. -/
theorem eq_top_iff_traceOrthogonal_eq_bot {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) : W = ⊤ ↔ traceOrthogonal W = ⊥ :=
  ⟨fun h ↦ h ▸ (traceOrthogonal_top_and_bot n K).1, fun h ↦ by
    rw [← traceOrthogonal_traceOrthogonal W, h, (traceOrthogonal_top_and_bot n K).2]⟩
/-- **Thorne's trace-annihilator spanning criterion**: $\mathrm{span}_K(S) = \top$ iff no nonzero
$B \in M_n(K)$ is trace-orthogonal to every element of $S$. -/
theorem span_eq_top_iff_traceOrthogonal_eq_bot {K : Type*} [Field K] {n : ℕ}
    (S : Set (Matrix (Fin n) (Fin n) K)) :
    Submodule.span K S = ⊤ ↔
      ∀ B : Matrix (Fin n) (Fin n) K, (∀ A ∈ S, tracePairing A B = 0) → B = 0 := by
  rw [eq_top_iff_traceOrthogonal_eq_bot, Submodule.eq_bot_iff]
  exact ⟨fun h B hB ↦ h B (mem_traceOrthogonal_span_iff.mpr hB),
    fun h B hB ↦ h B (mem_traceOrthogonal_span_iff.mp hB)⟩
/-- **Trace-pairing separation**: if $\mathrm{span}_K(S) = \top$ and $B \neq 0$, there exists
$A \in S$ with `tracePairing A B ≠ 0`. -/
theorem exists_mem_tracePairing_ne_zero {K : Type*} [Field K] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) K)} (hspan : Submodule.span K S = ⊤)
    {B : Matrix (Fin n) (Fin n) K} (hB : B ≠ 0) : ∃ A ∈ S, tracePairing A B ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hB ((span_eq_top_iff_traceOrthogonal_eq_bot S).mp hspan B hall)
/-- Traceless-projection trace separation on nonzero $B \in \mathfrak{sl}_n(K)$. -/
theorem exists_mem_tracelessPart_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : (n : K) ≠ 0)
    {S : Set (Matrix (Fin n) (Fin n) K)} (hspan : Submodule.span K S = ⊤)
    {B : Matrix (Fin n) (Fin n) K} (hB_tr : B ∈ tracelessSubmodule n K) (hB : B ≠ 0) :
    ∃ A ∈ S, tracePairing (tracelessPart hn A) B = tracePairing A B ∧ tracePairing A B ≠ 0 := by
  obtain ⟨A, hA, hne⟩ := exists_mem_tracePairing_ne_zero hspan hB
  refine ⟨A, hA, ?_, hne⟩
  have hsub : tracePairing (tracelessPart hn A) B =
      tracePairing A B - tracePairing (scalarPart hn A) B := by
    simp [tracelessPart, tracePairing, sub_mul]
  rw [hsub, scalarPart_eq, (tracePairing_linear_left (Matrix.trace A * (n : K)⁻¹) 1 0 B).2]
  unfold tracePairing
  rw [Matrix.one_mul, mem_tracelessSubmodule_iff.mp hB_tr, mul_zero, sub_zero]

end TraceDuality

/-! ### Section 4: First group cohomology, Maschke averaging, and Thorne adequacy -/

section GroupCohomology

/-- Inhomogeneous $1$-cocycle condition $c(g h) = c(g) + g \cdot c(h)$. -/
@[expose] def IsOneCocycle {G M : Type*} [Monoid G] [AddCommGroup M]
    (act : G → M →+ M) (c : G → M) : Prop := ∀ g h : G, c (g * h) = c g + act g (c h)

/-- Inhomogeneous $1$-coboundary condition $c(g) = g \cdot m - m$. -/
@[expose] def IsOneCoboundary {G M : Type*} [AddCommGroup M]
    (act : G → M →+ M) (c : G → M) : Prop := ∃ m : M, ∀ g : G, c g = act g m - m

/-- Vanishing of $H^1(G, M)$: every $1$-cocycle is a $1$-coboundary. -/
@[expose] def FirstCohomologyVanishes {G M : Type*} [Monoid G] [AddCommGroup M]
    (act : G → M →+ M) : Prop := ∀ c : G → M, IsOneCocycle act c → IsOneCoboundary act c
/-- Evaluation at $1 \in G$ for $1$-cocycles and cocycle/coboundary status of $0$. -/
theorem isOneCocycle_one_and_zero {G M : Type*} [Monoid G] [AddCommGroup M]
    (act : G → M →+ M) (h1 : ∀ x : M, act 1 x = x) {c : G → M} (hc : IsOneCocycle act c) :
    c 1 = 0 ∧ IsOneCocycle act (fun _ ↦ (0 : M)) ∧ IsOneCoboundary act (fun _ ↦ (0 : M)) := by
  have h := hc 1 1
  rw [mul_one, h1 (c 1)] at h
  exact ⟨left_eq_add.mp h, fun _ _ ↦ by simp, ⟨0, fun _ ↦ by simp⟩⟩
/-- Every $1$-coboundary is a $1$-cocycle when `act (g * h) x = act g (act h x)`. -/
theorem isOneCocycle_of_isOneCoboundary {G M : Type*} [Monoid G] [AddCommGroup M]
    {act : G → M →+ M} (hmul : ∀ g h : G, ∀ x : M, act (g * h) x = act g (act h x))
    {c : G → M} (hb : IsOneCoboundary act c) : IsOneCocycle act c := by
  obtain ⟨m, hm⟩ := hb
  intro g h
  rw [hm (g * h), hm g, hm h, hmul g h m, map_sub]
  abel
/-- Pointwise addition of $1$-cocycles and $1$-coboundaries. -/
theorem isOneCocycle_and_coboundary_add {G M : Type*} [Monoid G] [AddCommGroup M]
    {act : G → M →+ M} {c₁ c₂ : G → M} (hc₁ : IsOneCocycle act c₁) (hc₂ : IsOneCocycle act c₂)
    {b₁ b₂ : G → M} (hb₁ : IsOneCoboundary act b₁) (hb₂ : IsOneCoboundary act b₂) :
    IsOneCocycle act (fun g ↦ c₁ g + c₂ g) ∧ IsOneCoboundary act (fun g ↦ b₁ g + b₂ g) := by
  obtain ⟨m₁, hm₁⟩ := hb₁
  obtain ⟨m₂, hm₂⟩ := hb₂
  refine ⟨fun g h ↦ ?_, ⟨m₁ + m₂, fun g ↦ ?_⟩⟩
  · dsimp only
    rw [hc₁ g h, hc₂ g h, map_add]
    abel
  · dsimp only
    rw [hm₁ g, hm₂ g, map_add]
    abel
/-- Group-order annihilation $|G| \cdot c(g) = g \cdot (-S) - (-S)$ of $1$-cocycles. -/
theorem card_nsmul_cocycle_eq_coboundary {G M : Type*} [Group G] [Fintype G] [AddCommGroup M]
    {act : G → M →+ M} {c : G → M} (hc : IsOneCocycle act c) :
    (∀ g : G, Fintype.card G • c g = act g (-∑ h : G, c h) - (-∑ h : G, c h)) ∧
      IsOneCoboundary act (fun g ↦ Fintype.card G • c g) := by
  have hid : ∀ g : G, Fintype.card G • c g = act g (-∑ h : G, c h) - (-∑ h : G, c h) := fun g ↦ by
    have hsum : (∑ h : G, c (g * h)) = ∑ h : G, c h :=
      Fintype.sum_equiv (Equiv.mulLeft g) (fun h ↦ c (g * h)) c fun _ ↦ rfl
    have hexp : (∑ h : G, c h) = Fintype.card G • c g + act g (∑ h : G, c h) := by
      conv_lhs => rw [← hsum]
      calc
        (∑ h : G, c (g * h)) = ∑ h : G, (c g + act g (c h)) :=
          Finset.sum_congr rfl fun h _ ↦ hc g h
        _ = Fintype.card G • c g + act g (∑ h : G, c h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, map_sum]
    rw [map_neg]
    calc
      Fintype.card G • c g =
          (Fintype.card G • c g + act g (∑ h : G, c h)) - act g (∑ h : G, c h) := by abel
      _ = (∑ h : G, c h) - act g (∑ h : G, c h) := by rw [← hexp]
      _ = -(act g (∑ h : G, c h)) - -∑ h : G, c h := by abel
  exact ⟨hid, ⟨-∑ h : G, c h, hid⟩⟩
/-- **Maschke averaging theorem**: invertible $|G|$ in $R$ gives $H^1(G, M) = 0$. -/
theorem firstCohomologyVanishes_of_unit_card {R G M : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] {act : G → M →+ M}
    (hsmul : ∀ (g : G) (r : R) (x : M), act g (r • x) = r • act g x)
    (u : Rˣ) (hu : u.val = (Fintype.card G : R)) : FirstCohomologyVanishes act := fun c hc ↦ by
  have hid := (card_nsmul_cocycle_eq_coboundary hc).1
  refine ⟨-(u⁻¹.val • ∑ h : G, c h), fun g ↦ ?_⟩
  rw [← smul_neg, hsmul, ← smul_sub, ← hid g, ← Nat.cast_smul_eq_nsmul R (Fintype.card G) (c g),
    ← hu, smul_smul, Units.inv_mul, one_smul]
/-- Over a field $K$ with $(|G| : K) \neq 0$, every $K$-linear action has $H^1(G, M) = 0$. -/
theorem firstCohomologyVanishes_of_card_ne_zero {K G M : Type*} [Field K] [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] {act : G → M →+ M}
    (hsmul : ∀ (g : G) (r : K) (x : M), act g (r • x) = r • act g x)
    (hcard : (Fintype.card G : K) ≠ 0) : FirstCohomologyVanishes act :=
  firstCohomologyVanishes_of_unit_card hsmul (Units.mk0 (Fintype.card G : K) hcard) rfl
/-- Over a field $K$ of characteristic $l$ with $|G| < l$, $H^1(G, M) = 0$. -/
theorem firstCohomologyVanishes_of_card_lt_char {K G M : Type*} [Field K] [Group G] [Fintype G]
    [AddCommGroup M] [Module K M] {act : G → M →+ M}
    (hsmul : ∀ (g : G) (r : K) (x : M), act g (r • x) = r • act g x)
    {l : ℕ} (hchar : ringChar K = l) (hlt : Fintype.card G < l) :
    FirstCohomologyVanishes act := by
  apply firstCohomologyVanishes_of_card_ne_zero hsmul
  rw [Ne, ringChar.spec, hchar]
  exact Nat.not_dvd_of_pos_of_lt Fintype.card_pos hlt

/-- Trivial action of $G$ on an additive commutative group $M$. -/
@[expose] def trivialAct (G M : Type*) [AddCommGroup M] : G → M →+ M :=
  fun _ ↦ { toFun := fun m ↦ m, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
/-- Evaluation of `trivialAct`. -/
@[scoped simp] theorem trivialAct_apply {G M : Type*} [AddCommGroup M] (g : G) (m : M) :
    trivialAct G M g m = m := rfl
/-- Under `trivialAct G M`, $c$ is a $1$-coboundary if and only if $c = 0$. -/
theorem trivialAct_coboundary_iff_eq_zero {G M : Type*} [AddCommGroup M] (c : G → M) :
    IsOneCoboundary (trivialAct G M) c ↔ ∀ g : G, c g = 0 :=
  ⟨fun ⟨m, hm⟩ g ↦ by rw [hm g, trivialAct_apply, sub_self],
    fun hc ↦ ⟨0, fun g ↦ by simp [hc g]⟩⟩
/-- Vanishing of $H^1(G, M)$ under `trivialAct` when $|G|$ is invertible in $R$. -/
theorem firstCohomologyVanishes_trivialAct {R G M : Type*} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module R M] (u : Rˣ) (hu : u.val = (Fintype.card G : R)) :
    FirstCohomologyVanishes (trivialAct G M) :=
  firstCohomologyVanishes_of_unit_card (fun _ _ _ ↦ rfl) u hu

/-- Adjoint action of $G$ on $M_n(R)$ via $\rho : G \to \mathrm{GL}_n(R)$. -/
@[expose] def conjMatrixAct {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    G → Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) R :=
  fun g ↦ { toFun := conjAct (ρ g), map_zero' := by simp [conjAct],
            map_add' := fun X Y ↦ (conjAct_linear (ρ g) 1 X Y).1 }

/-- Adjoint action of $G$ on `tracelessSubmodule n R` via $\rho : G \to \mathrm{GL}_n(R)$. -/
@[expose] def conjSubmoduleAct {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    G → tracelessSubmodule n R →+ tracelessSubmodule n R :=
  fun g ↦
    { toFun := fun X ↦ ⟨conjAct (ρ g) X.1, conjAct_mem_tracelessSubmodule (ρ g) X.2⟩
      map_zero' := Subtype.ext (by simp [conjAct])
      map_add' := fun X Y ↦ Subtype.ext (conjAct_linear (ρ g) 1 X.1 Y.1).1 }
/-- Evaluation of `conjMatrixAct`. -/
@[scoped simp] theorem conjMatrixAct_apply {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (g : G) (X : Matrix (Fin n) (Fin n) R) :
    conjMatrixAct ρ g X = conjAct (ρ g) X := rfl
/-- Underlying matrix evaluation of `conjSubmoduleAct`. -/
@[scoped simp] theorem conjSubmoduleAct_apply_coe {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (g : G) (Y : tracelessSubmodule n R) :
    (conjSubmoduleAct ρ g Y).1 = conjAct (ρ g) Y.1 := rfl
/-- **Scalar-adjoint cohomology splitting** when $(n : K) \neq 0$. -/
theorem firstCohomologyVanishes_conjMatrixAct_iff {K G : Type*} [Field K] [Group G] {n : ℕ}
    (hn : (n : K) ≠ 0) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K) :
    FirstCohomologyVanishes (conjMatrixAct ρ) ↔
      FirstCohomologyVanishes (trivialAct G K) ∧
        FirstCohomologyVanishes (conjSubmoduleAct ρ) := by
  refine ⟨fun hfull ↦ ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, fun ⟨htriv, htr0⟩ c hc ↦ ?_⟩
  · let cM : G → Matrix (Fin n) (Fin n) K :=
      fun g ↦ (c g * (n : K)⁻¹) • (1 : Matrix (Fin n) (Fin n) K)
    have hcM : IsOneCocycle (conjMatrixAct ρ) cM := fun g h ↦ by
      have hfix := conjAct_eq_of_mem_scalarSubmodule (ρ g) ⟨c h * (n : K)⁻¹, rfl⟩
      change ((c (g * h)) * (n : K)⁻¹) • (1 : Matrix (Fin n) (Fin n) K) =
        cM g + conjAct (ρ g) (cM h)
      rw [hfix, hc g h, trivialAct_apply, add_mul, add_smul]
    obtain ⟨M, hM⟩ := hfull cM hcM
    refine ⟨Matrix.trace M, fun g ↦ ?_⟩
    simpa [cM, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hn, mul_one, Matrix.trace_sub, trace_conjAct, sub_self] using
      congrArg Matrix.trace (hM g)
  · obtain ⟨M, hM⟩ := hfull (fun g ↦ (c g).1) fun g h ↦ congrArg Subtype.val (hc g h)
    refine ⟨⟨tracelessPart hn M, (tracelessPart_trace_and_mem hn M).2⟩, fun g ↦ Subtype.ext ?_⟩
    change (c g).1 = conjAct (ρ g) (tracelessPart hn M) - tracelessPart hn M
    unfold tracelessPart
    have h1 := conjAct_eq_of_mem_scalarSubmodule (ρ g) (scalarPart_mem_and_trace hn M).1
    have hsub : conjAct (ρ g) (M - scalarPart hn M) = conjAct (ρ g) M - scalarPart hn M := by
      rw [sub_eq_add_neg, ← neg_one_smul K (scalarPart hn M), (conjAct_linear (ρ g) 1 M _).1,
        (conjAct_linear (ρ g) (-1) (scalarPart hn M) 0).2, h1, neg_one_smul, sub_eq_add_neg]
    rw [hsub, sub_sub_sub_cancel_right]
    exact hM g
  · let ctr : G → K := fun g ↦ Matrix.trace (c g)
    have hctr : IsOneCocycle (trivialAct G K) ctr := fun g h ↦ by
      simpa [ctr, Matrix.trace_add, trace_conjAct] using congrArg Matrix.trace (hc g h)
    obtain ⟨t, ht⟩ := htriv ctr hctr
    have htr0_all : ∀ x : G, Matrix.trace (c x) = 0 := fun x ↦ by simpa [ctr] using ht x
    let c0 : G → tracelessSubmodule n K := fun g ↦
      ⟨tracelessPart hn (c g), (tracelessPart_trace_and_mem hn (c g)).2⟩
    have hc0 : IsOneCocycle (conjSubmoduleAct ρ) c0 := fun g h ↦ Subtype.ext <| by
      simpa [c0, tracelessPart, scalarPart_eq, htr0_all] using hc g h
    obtain ⟨M₀, hM₀⟩ := htr0 c0 hc0
    exact ⟨M₀.1, fun g ↦ by
      simpa [c0, tracelessPart, scalarPart_eq, htr0_all g] using congrArg Subtype.val (hM₀ g)⟩

end GroupCohomology

/-! ### Separable matrix semisimplicity, Thorne adequacy, and CHT bigness comparison -/

section Adequacy

/-- Separable semisimplicity of $A \in M_n(R)$: annihilation by $P \in R[X]$ coprime to $P'$. -/
@[expose]
def IsSemisimpleMatrix {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ P : Polynomial R, IsCoprime P (Polynomial.derivative P) ∧ Polynomial.aeval A P = 0

/-- Separably semisimple matrix images $\{\rho(g) \in M_n(R) \mid g \in G\}$. -/
@[expose] def semisimpleImages {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Set (Matrix (Fin n) (Fin n) R) :=
  {A : Matrix (Fin n) (Fin n) R | ∃ g : G, IsSemisimpleMatrix (ρ g).1 ∧ (ρ g).1 = A}
/-- The identity matrix is separably semisimple and belongs to `semisimpleImages ρ`. -/
theorem one_mem_semisimpleImages {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    IsSemisimpleMatrix (1 : Matrix (Fin n) (Fin n) R) ∧
      (1 : Matrix (Fin n) (Fin n) R) ∈ semisimpleImages ρ := by
  have h1 : IsSemisimpleMatrix (1 : Matrix (Fin n) (Fin n) R) :=
    ⟨Polynomial.X - 1, ⟨0, 1, by simp⟩, by simp⟩
  exact ⟨h1, ⟨1, by simpa using h1, by simp⟩⟩
/-- Idempotents satisfy `IsSemisimpleMatrix`, and `conjAct` preserves `IsSemisimpleMatrix`. -/
theorem isSemisimpleMatrix_idempotent_and_conj {R : Type*} [CommRing R] {n : ℕ}
    {e : Matrix (Fin n) (Fin n) R} (he : e * e = e) (g : Matrix.GeneralLinearGroup (Fin n) R)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsSemisimpleMatrix A) :
    IsSemisimpleMatrix e ∧ IsSemisimpleMatrix (conjAct g A) := by
  refine ⟨⟨Polynomial.X ^ 2 - Polynomial.X, ⟨-4, 2 * Polynomial.X - 1, ?_⟩, by simp [sq, he]⟩, ?_⟩
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
      Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  · obtain ⟨P, hcop, hPA⟩ := hA
    let conjAlg : Matrix (Fin n) (Fin n) R →ₐ[R] Matrix (Fin n) (Fin n) R :=
      { toFun := conjAct g
        map_one' := conjAct_eq_of_mem_scalarSubmodule g (one_mem_scalarSubmodule n R)
        map_mul' := conjAct_mul_matrix g
        map_zero' := by simp [conjAct]
        map_add' := fun X Y ↦ (conjAct_linear g 1 X Y).1
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact conjAct_eq_of_mem_scalarSubmodule g ⟨c, rfl⟩ }
    refine ⟨P, hcop, ?_⟩
    have hmap := Polynomial.aeval_algHom_apply conjAlg A P
    change Polynomial.aeval (conjAlg A) P = 0
    rw [hmap, hPA, map_zero]
/-- Any matrix with $A^m = 1$, $m \ge 1$, and $(m : R)$ invertible is separably semisimple. -/
theorem isSemisimpleMatrix_of_pow_eq_one {R : Type*} [CommRing R] {n m : ℕ} (hm : 1 ≤ m)
    (u : Rˣ) (hu : u.val = (m : R)) {A : Matrix (Fin n) (Fin n) R} (hpow : A ^ m = 1) :
    IsSemisimpleMatrix A := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨Polynomial.X ^ (k + 1) - 1, ⟨-1, Polynomial.C u⁻¹.val * Polynomial.X, ?_⟩, by simp [hpow]⟩
  simp only [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.derivative_one, mul_one, sub_zero, Nat.add_sub_cancel]
  have hmul : Polynomial.C u⁻¹.val * Polynomial.C (((k + 1 : ℕ) : R)) = 1 := by
    rw [← Polynomial.C_mul, ← hu, Units.inv_mul, Polynomial.C_1]
  calc
    -1 * (Polynomial.X ^ (k + 1) - 1) +
        Polynomial.C u⁻¹.val * Polynomial.X *
          (Polynomial.C (((k + 1 : ℕ) : R)) * Polynomial.X ^ k) =
        1 - Polynomial.X ^ (k + 1) +
          (Polynomial.C u⁻¹.val * Polynomial.C (((k + 1 : ℕ) : R))) *
            Polynomial.X ^ (k + 1) := by ring
    _ = 1 := by
        rw [hmul, one_mul]
        ring
/-- When $|G|$ is invertible in $R$, every $\rho(g)$ lies in `semisimpleImages ρ`. -/
theorem mem_semisimpleImages_of_unit_card {R G : Type*} [CommRing R] [Group G] [Fintype G]
    {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (u : Rˣ) (hu : u.val = (Fintype.card G : R)) (g : G) :
    IsSemisimpleMatrix (ρ g).1 ∧ (ρ g).1 ∈ semisimpleImages ρ := by
  have hg : g ^ Fintype.card G = 1 := pow_card_eq_one
  have hpow : (ρ g).1 ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one]
  have hss := isSemisimpleMatrix_of_pow_eq_one Fintype.card_pos u hu hpow
  exact ⟨hss, ⟨g, hss, rfl⟩⟩

/-- **Jack Thorne's adequacy predicate** on $\rho : G \to \mathrm{GL}_n(R)$. -/
@[expose] def IsThorneAdequate {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  FirstCohomologyVanishes (trivialAct G R) ∧
    FirstCohomologyVanishes (conjSubmoduleAct ρ) ∧
    Submodule.span R (semisimpleImages ρ) = ⊤
/-- **Maschke criterion for Thorne adequacy** when $|G|$ is invertible and $\rho(G)$ spans. -/
theorem isThorneAdequate_of_unit_card_and_span {R G : Type*} [CommRing R] [Group G] [Fintype G]
    {n : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (u : Rˣ) (hu : u.val = (Fintype.card G : R))
    (hspan : Submodule.span R (Set.range fun g : G ↦ (ρ g).1) = ⊤) : IsThorneAdequate ρ := by
  have hadj : FirstCohomologyVanishes (conjSubmoduleAct ρ) :=
    firstCohomologyVanishes_of_unit_card
      (fun g r x ↦ Subtype.ext (conjAct_linear (ρ g) r x.1 0).2) u hu
  have hsub : Set.range (fun g : G ↦ (ρ g).1) ⊆ semisimpleImages ρ := fun _ ⟨g, hg⟩ ↦
    hg ▸ (mem_semisimpleImages_of_unit_card ρ u hu g).2
  exact ⟨firstCohomologyVanishes_trivialAct u hu, hadj,
    eq_top_iff.mpr (hspan ▸ Submodule.span_mono hsub)⟩

/-- Rank-one trace-one projector $e \in M_n(R)$: $e^2 = e$, $\mathrm{tr}(e) = 1$, and
$e M_n(R) e = R \cdot e$. -/
@[expose]
def IsTraceProjector {R : Type*} [CommRing R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R) : Prop :=
  e * e = e ∧ Matrix.trace e = 1 ∧ ∀ X : Matrix (Fin n) (Fin n) R, ∃ c : R, e * X * e = c • e
/-- Diagonal units `Matrix.single i i 1` and their conjugates satisfy `IsTraceProjector`. -/
theorem isTraceProjector_single_and_conjAct {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    IsTraceProjector (Matrix.single i i (1 : R)) ∧
      IsTraceProjector (conjAct g (Matrix.single i i (1 : R))) := by
  have hsingle : IsTraceProjector (Matrix.single i i (1 : R)) :=
    ⟨by simp, by simp, fun X ↦ ⟨X i i, by simp⟩⟩
  refine ⟨hsingle, ⟨by rw [← conjAct_mul_matrix, hsingle.1],
    by rw [trace_conjAct, hsingle.2.1], fun X ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := hsingle.2.2 (conjAct g⁻¹ X)
  have hX : X = conjAct g (conjAct g⁻¹ X) := by rw [← conjAct_mul, mul_inv_cancel, conjAct_one]
  refine ⟨c, ?_⟩
  conv_lhs => rw [hX]
  rw [← conjAct_mul_matrix, ← conjAct_mul_matrix, hc, (conjAct_linear g c _ 0).2]
/-- **Corner-trace identity**: if `IsTraceProjector e`, then $e X e = \mathrm{tr}(e X) \cdot e$. -/
theorem traceProjector_corner_eq_tracePairing {R : Type*} [CommRing R] {n : ℕ}
    {e : Matrix (Fin n) (Fin n) R} (he : IsTraceProjector e) (X : Matrix (Fin n) (Fin n) R) :
    e * X * e = tracePairing e X • e := by
  obtain ⟨c, hc⟩ := he.2.2 X
  have htr := congrArg Matrix.trace hc
  rw [Matrix.trace_smul, he.2.1, smul_eq_mul, mul_one, Matrix.mul_assoc,
    Matrix.trace_mul_comm e (X * e), Matrix.mul_assoc X e e, he.1,
    Matrix.trace_mul_comm X e] at htr
  change tracePairing e X = c at htr
  rw [hc, htr]

/-- **Clozel-Harris-Taylor split bigness predicate** on $\rho : G \to \mathrm{GL}_n(R)$. -/
@[expose] def IsBigRep {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  FirstCohomologyVanishes (trivialAct G R) ∧
    FirstCohomologyVanishes (conjSubmoduleAct ρ) ∧
    (∀ B : Matrix (Fin n) (Fin n) R, B ≠ 0 →
      ∃ g : G, (∀ k : ℕ, IsSemisimpleMatrix (ρ (g ^ k)).1) ∧
        ∃ Q : Polynomial R, IsTraceProjector (Polynomial.aeval (ρ g).1 Q) ∧
          Polynomial.aeval (ρ g).1 Q * B * Polynomial.aeval (ρ g).1 Q ≠ 0)
/-- **CHT bigness implies Thorne adequacy** over any field $K$. -/
theorem isThorneAdequate_of_isBigRep {K G : Type*} [Field K] [Group G] {n : ℕ}
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K} (hbig : IsBigRep ρ) : IsThorneAdequate ρ := by
  refine ⟨hbig.1, hbig.2.1, (span_eq_top_iff_traceOrthogonal_eq_bot _).mpr fun B hB_orth ↦ ?_⟩
  by_contra hB_ne
  obtain ⟨g, hg_ss, Q, hproj, hne⟩ := hbig.2.2 B hB_ne
  have he_mem : Polynomial.aeval (ρ g).1 Q ∈ Submodule.span K (semisimpleImages ρ) := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g ^ k,
      hg_ss k, ?_⟩)
    rw [map_pow]
    exact Units.val_pow_eq_pow_val (ρ g) k
  have htr0 := mem_traceOrthogonal_span_iff.mpr hB_orth (Polynomial.aeval (ρ g).1 Q) he_mem
  rw [traceProjector_corner_eq_tracePairing hproj B, htr0, zero_smul] at hne
  exact hne rfl

end Adequacy

/-! ### Section 5: Concrete modular and rational realizations and sharpness counterexamples -/

section GroundExamples

private theorem fin2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext fun
  | ⟨0, _⟩, ⟨0, _⟩ => h00
  | ⟨0, _⟩, ⟨1, _⟩ => h01
  | ⟨1, _⟩, ⟨0, _⟩ => h10
  | ⟨1, _⟩, ⟨1, _⟩ => h11
/-- Explicit diagonal reflection $\mathrm{diag}(1, -1)$ in $M_2(\mathbb{Z}/7\mathbb{Z})$. -/
@[expose] def diagSign7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.single 0 0 1 - Matrix.single 1 1 1
/-- Explicit coordinate-swap involution in $M_2(\mathbb{Z}/7\mathbb{Z})$. -/
@[expose] def swapMat7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.single 0 1 1 + Matrix.single 1 0 1
/-- Explicit order-$4$ skew-symmetric rotation `diagSign7 * swapMat7`. -/
@[expose] def antiSign7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.single 0 1 1 - Matrix.single 1 0 1
/-- Threshold prime check $2(2 + 1) < 7$, involutive squares of `diagSign7` and `swapMat7`, and
`diagSign7 * swapMat7 = antiSign7`. -/
theorem mod7_threshold_and_generator_relations :
    thornePrimeBound 2 < 7 ∧ diagSign7 * diagSign7 = 1 ∧
      swapMat7 * swapMat7 = 1 ∧ diagSign7 * swapMat7 = antiSign7 :=
  ⟨by norm_num [thornePrimeBound],
   Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagSign7, Matrix.mul_apply],
   Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [swapMat7, Matrix.mul_apply],
   Matrix.ext fun i j ↦ by
     fin_cases i <;> fin_cases j <;> simp [diagSign7, swapMat7, antiSign7, Matrix.mul_apply]⟩
/-- Explicit spanning of $M_2(\mathbb{Z}/7\mathbb{Z})$ by
$\{I_2, \mathrm{diagSign7}, \mathrm{swapMat7}, \mathrm{antiSign7}\}$. -/
theorem mod7_four_generators_span_top :
    Submodule.span (ZMod 7)
        ({1, diagSign7, swapMat7, antiSign7} : Set (Matrix (Fin 2) (Fin 2) (ZMod 7))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  let S : Set (Matrix (Fin 2) (Fin 2) (ZMod 7)) := {1, diagSign7, swapMat7, antiSign7}
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) ∈ Submodule.span (ZMod 7) S :=
    Submodule.subset_span (by simp [S])
  have hd : diagSign7 ∈ Submodule.span (ZMod 7) S := Submodule.subset_span (by simp [S])
  have hs : swapMat7 ∈ Submodule.span (ZMod 7) S := Submodule.subset_span (by simp [S])
  have ha : antiSign7 ∈ Submodule.span (ZMod 7) S := Submodule.subset_span (by simp [S])
  have he00 : Matrix.single (0 : Fin 2) 0 (1 : ZMod 7) = (4 : ZMod 7) • (1 + diagSign7) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagSign7]; rfl
  have he11 : Matrix.single (1 : Fin 2) 1 (1 : ZMod 7) = (4 : ZMod 7) • (1 - diagSign7) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagSign7]; rfl
  have he01 : Matrix.single (0 : Fin 2) 1 (1 : ZMod 7) = (4 : ZMod 7) • (swapMat7 + antiSign7) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [swapMat7, antiSign7]; rfl
  have he10 : Matrix.single (1 : Fin 2) 0 (1 : ZMod 7) = (4 : ZMod 7) • (swapMat7 - antiSign7) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [swapMat7, antiSign7]; rfl
  have hM : M = M 0 0 • Matrix.single 0 0 1 + M 0 1 • Matrix.single 0 1 1 +
      M 1 0 • Matrix.single 1 0 1 + M 1 1 • Matrix.single 1 1 1 :=
    fin2_ext (by simp) (by simp) (by simp) (by simp)
  rw [hM, he00, he11, he01, he10]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _ h1 hd)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hs ha))))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hs ha))))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 hd)))
/-- Standard order-$8$ monomial/dihedral representation
$\mathrm{DihedralGroup}\ 4 \to \mathrm{GL}_2(R)$. -/
@[expose] def dihedralFourRep (R : Type*) [CommRing R] :
    DihedralGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) R :=
  let ext2 {A B : Matrix (Fin 2) (Fin 2) R} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
      (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := Matrix.ext fun
    | ⟨0, _⟩, ⟨0, _⟩ => h00 | ⟨0, _⟩, ⟨1, _⟩ => h01
    | ⟨1, _⟩, ⟨0, _⟩ => h10 | ⟨1, _⟩, ⟨1, _⟩ => h11
  let r : Matrix.GeneralLinearGroup (Fin 2) R :=
    { val := Matrix.single 0 1 1 - Matrix.single 1 0 1
      inv := Matrix.single 1 0 1 - Matrix.single 0 1 1
      val_inv := ext2 (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
        (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
      inv_val := ext2 (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
        (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]) }
  let s : Matrix.GeneralLinearGroup (Fin 2) R :=
    { val := Matrix.single 0 0 1 - Matrix.single 1 1 1
      inv := Matrix.single 0 0 1 - Matrix.single 1 1 1
      val_inv := ext2 (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
        (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
      inv_val := ext2 (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
        (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]) }
  { toFun := fun | .r i => r ^ i.val | .sr i => s * r ^ i.val
    map_one' := by
      change r ^ (0 : ZMod 4).val = 1
      simp
    map_mul' := fun x y ↦ by
      have hr : r ^ 4 = 1 := Units.ext <| by
        have hsq : r.1 * r.1 = -1 := ext2 (by simp [r, Matrix.mul_apply])
          (by simp [r, Matrix.mul_apply]) (by simp [r, Matrix.mul_apply])
          (by simp [r, Matrix.mul_apply])
        change r.1 ^ 4 = 1
        have h4 : r.1 ^ 4 = (r.1 * r.1) * (r.1 * r.1) := by simp [pow_succ, Matrix.mul_assoc]
        rw [h4, hsq, neg_mul_neg, Matrix.one_mul]
      have hs : s * s = 1 := Units.ext s.val_inv
      have hrs : r * s = s * r⁻¹ := Units.ext <| ext2 (by simp [r, s, Matrix.mul_apply])
        (by simp [r, s, Matrix.mul_apply]) (by simp [r, s, Matrix.mul_apply])
        (by simp [r, s, Matrix.mul_apply])
      have hadd : ∀ a b : ZMod 4, r ^ (a + b).val = r ^ a.val * r ^ b.val := fun a b ↦ by
        rw [← pow_add]
        have hdiv := (Nat.div_add_mod (a.val + b.val) 4).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hr, one_pow, one_mul, ← ZMod.val_add a b]
      have hcomm : ∀ k : ℕ, r ^ k * s = s * (r ^ k)⁻¹ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          calc
            r ^ (k + 1) * s = (r ^ k * s) * r⁻¹ := by rw [pow_succ, mul_assoc, hrs, mul_assoc]
            _ = s * (r ^ (k + 1))⁻¹ := by rw [ih, mul_assoc, ← mul_inv_rev, pow_succ']
      have hsub : ∀ i j : ZMod 4, (r ^ i.val)⁻¹ * r ^ j.val = r ^ (j - i).val := fun i j ↦
        mul_left_cancel (a := r ^ i.val) <| by
          rw [← mul_assoc, mul_inv_cancel, one_mul, ← hadd, add_sub_cancel]
      match x, y with
      | .r i, .r j => exact (DihedralGroup.r_mul_r i j).symm ▸ hadd i j
      | .r i, .sr j =>
        rw [DihedralGroup.r_mul_sr]
        dsimp only
        rw [← mul_assoc, hcomm i.val, mul_assoc, hsub i j]
      | .sr i, .r j =>
        rw [DihedralGroup.sr_mul_r]
        dsimp only
        rw [mul_assoc, hadd i j]
      | .sr i, .sr j =>
        rw [DihedralGroup.sr_mul_sr]
        dsimp only
        rw [mul_assoc, ← mul_assoc (r ^ i.val), hcomm i.val, ← mul_assoc, ← mul_assoc,
          hs, one_mul, hsub i j] }
/-- Images of `sr 0`, `sr 1`, and `r 1` under `dihedralFourRep (ZMod 7)`. -/
theorem dihedralFourRep_zmod7_generators :
    (dihedralFourRep (ZMod 7) (DihedralGroup.sr 0)).1 = diagSign7 ∧
      (dihedralFourRep (ZMod 7) (DihedralGroup.sr 1)).1 = swapMat7 ∧
      (dihedralFourRep (ZMod 7) (DihedralGroup.r 1)).1 = antiSign7 := by
  have hv1 : ZMod.val (1 : ZMod 4) = 1 := rfl
  refine ⟨Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [dihedralFourRep, diagSign7],
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [dihedralFourRep, hv1, swapMat7, Matrix.mul_apply],
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [dihedralFourRep, hv1, antiSign7]⟩
/-- **Ground Realization 1**: `dihedralFourRep (ZMod 7)` satisfies `IsThorneAdequate`. -/
theorem isThorneAdequate_dihedralFour_zmod7 : IsThorneAdequate (dihedralFourRep (ZMod 7)) := by
  have hu : (1 : (ZMod 7)ˣ).val = (Fintype.card (DihedralGroup 4) : ZMod 7) := by
    rw [DihedralGroup.card]
    rfl
  refine isThorneAdequate_of_unit_card_and_span 1 hu
    (eq_top_iff.mpr (mod7_four_generators_span_top ▸ Submodule.span_mono fun X hX ↦ ?_))
  rcases hX with rfl | rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨DihedralGroup.sr 0, dihedralFourRep_zmod7_generators.1⟩
  · exact ⟨DihedralGroup.sr 1, dihedralFourRep_zmod7_generators.2.1⟩
  · exact ⟨DihedralGroup.r 1, dihedralFourRep_zmod7_generators.2.2⟩
private theorem not_isBigRep_dihedralFour_of_no_neg_one_sq {R : Type*} [CommRing R]
    (h10 : (1 : R) ≠ 0) (hnsq : ∀ x : R, x ^ 2 ≠ -1) : ¬ IsBigRep (dihedralFourRep R) := by
  intro hbig
  let J : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1 - Matrix.single 1 0 1
  let S : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1 - Matrix.single 1 1 1
  have hJ_ne : J ≠ 0 := fun h0 ↦ h10 (by simpa [J] using congrFun (congrFun h0 0) 1)
  obtain ⟨g, _, Q, hproj, hcorner⟩ := hbig.2.2 J hJ_ne
  have hJ_sq : J * J = -1 := fin2_ext (by simp [J, Matrix.mul_apply])
    (by simp [J, Matrix.mul_apply]) (by simp [J, Matrix.mul_apply]) (by simp [J, Matrix.mul_apply])
  cases g with
  | sr i =>
    let A := (dihedralFourRep R (DihedralGroup.sr i)).1
    have hA_eq : A = S * J ^ i.val := by
      change (dihedralFourRep R (DihedralGroup.sr i)).1 = S * J ^ i.val
      simp [dihedralFourRep, S, J, Units.val_pow_eq_pow_val]
    have hJ_tr : J.transpose = -J := fin2_ext (by simp [J]) (by simp [J])
      (by simp [J]) (by simp [J])
    have hS_tr : S.transpose = S := fin2_ext (by simp [S]) (by simp [S])
      (by simp [S]) (by simp [S])
    have hstep : (-J) * S = S * J := fin2_ext (by simp [J, S, Matrix.mul_apply])
      (by simp [J, S, Matrix.mul_apply]) (by simp [J, S, Matrix.mul_apply])
      (by simp [J, S, Matrix.mul_apply])
    have hcomm : ∀ k : ℕ, (-J) ^ k * S = S * J ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
    have hpow_tr : ∀ k : ℕ, (J ^ k).transpose = (-J) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Matrix.transpose_mul, hJ_tr, ih, ← pow_succ']
    have hsym : A.transpose = A := by
      rw [hA_eq, Matrix.transpose_mul, hpow_tr i.val, hS_tr, hcomm i.val]
    have hpow : ∀ k : ℕ, (A ^ k).transpose = A ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          (A ^ (k + 1)).transpose = A.transpose * (A ^ k).transpose := by
            rw [pow_succ, Matrix.transpose_mul]
          _ = A * A ^ k := by rw [hsym, ih]
          _ = A ^ (k + 1) := (pow_succ' A k).symm
    let E := Polynomial.aeval A Q
    have he_sym : E.transpose = E := by
      simp only [E, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_smul, hpow k]
    have hE10 : E 1 0 = E 0 1 := congrFun (congrFun he_sym 0) 1
    have htr0 : tracePairing E J = 0 := by
      unfold tracePairing Matrix.trace Matrix.diag
      rw [Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have hj : J 0 0 = 0 ∧ J 0 1 = 1 ∧ J 1 0 = -1 ∧ J 1 1 = 0 :=
        ⟨by simp [J], by simp [J], by simp [J], by simp [J]⟩
      rw [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2, hE10]
      ring
    rw [traceProjector_corner_eq_tracePairing hproj J, htr0, zero_smul] at hcorner
    exact hcorner rfl
  | r i =>
    have hplane : ∀ k : ℕ, ∃ a b : R, J ^ k = a • 1 + b • J := fun k ↦ by
      induction k with
      | zero => exact ⟨1, 0, by simp⟩
      | succ k ih =>
        obtain ⟨a, b, hk⟩ := ih
        refine ⟨-b, a, ?_⟩
        rw [pow_succ, hk, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hJ_sq, smul_neg,
          neg_smul]
        abel
    have haeval : ∃ a b : R,
        Polynomial.aeval (dihedralFourRep R (DihedralGroup.r i)).1 Q = a • 1 + b • J := by
      refine Polynomial.induction_on' Q (fun P₁ P₂ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ ↦ ⟨a₁ + a₂, b₁ + b₂,
        by
          rw [map_add, h₁, h₂, add_smul, add_smul]
          abel⟩) fun k c ↦ ?_
      obtain ⟨a, b, hk⟩ := hplane (i.val * k)
      refine ⟨c * a, c * b, ?_⟩
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hp : ((dihedralFourRep R (DihedralGroup.r i)).1) ^ k = J ^ (i.val * k) :=
        (pow_mul J i.val k).symm
      rw [hp, hk, smul_add, smul_smul, smul_smul]
    obtain ⟨a, b, hab⟩ := haeval
    rw [hab] at hproj
    have htr : 2 * a = 1 := by
      have htc : Matrix.trace (a • (1 : Matrix (Fin 2) (Fin 2) R) + b • J) = 2 * a := by
        simp [J, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        ring
      exact htc ▸ hproj.2.1
    have h00 : a * a + -(b * b) = a := by
      simpa [J, Matrix.mul_apply] using congrFun (congrFun hproj.1 0) 0
    have hsq : (2 * b) ^ 2 = -1 := by
      calc
        (2 * b) ^ 2 = (2 * a) ^ 2 - 4 * (a * a + -(b * b)) := by ring
        _ = 1 ^ 2 - 4 * a := by rw [htr, h00]
        _ = 1 - 2 * (2 * a) := by ring
        _ = -1 := by
          rw [htr]
          ring
    exact hnsq (2 * b) hsq
/-- **Strictness of Thorne adequacy vs. split CHT bigness**: `dihedralFourRep (ZMod 7)` does not
satisfy `IsBigRep`. -/
theorem not_isBigRep_dihedralFour_zmod7 : ¬ IsBigRep (dihedralFourRep (ZMod 7)) :=
  not_isBigRep_dihedralFour_of_no_neg_one_sq (fun h ↦ by cases h) fun x hx ↦ by
    fin_cases x <;> cases hx

/-- Irreducible order-$6$ representation
$\mathrm{DihedralGroup}\ 3 \to \mathrm{GL}_2(\mathbb{Z}/7\mathbb{Z})$. -/
@[expose] def dihedralThreeRep : DihedralGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
  let r : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
    { val := -Matrix.single 0 1 1 + Matrix.single 1 0 1 - Matrix.single 1 1 1
      inv := -Matrix.single 0 0 1 + Matrix.single 0 1 1 - Matrix.single 1 0 1
      val_inv := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  let s : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
    { val := swapMat7, inv := swapMat7
      val_inv := mod7_threshold_and_generator_relations.2.2.1
      inv_val := mod7_threshold_and_generator_relations.2.2.1 }
  { toFun := fun | .r i => r ^ i.val | .sr i => s * r ^ i.val
    map_one' := by change r ^ (0 : ZMod 3).val = 1; simp
    map_mul' := fun x y ↦ by
      have hr : r ^ 3 = 1 := Units.ext <| by
        change r.1 ^ 3 = 1; rw [pow_succ, pow_succ, pow_one]
        exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [r, Matrix.mul_apply]
      have hs : s * s = 1 := Units.ext s.val_inv
      have hrs : r * s = s * r⁻¹ := Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [r, s, swapMat7, Matrix.mul_apply]
      have hadd : ∀ a b : ZMod 3, r ^ (a + b).val = r ^ a.val * r ^ b.val := fun a b ↦ by
        rw [← pow_add]; have hdiv := (Nat.div_add_mod (a.val + b.val) 3).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hr, one_pow, one_mul, ← ZMod.val_add a b]
      have hcomm : ∀ k : ℕ, r ^ k * s = s * (r ^ k)⁻¹ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          calc r ^ (k + 1) * s = (r ^ k * s) * r⁻¹ := by rw [pow_succ, mul_assoc, hrs, mul_assoc]
            _ = s * (r ^ (k + 1))⁻¹ := by rw [ih, mul_assoc, ← mul_inv_rev, pow_succ']
      have hsub : ∀ i j : ZMod 3, (r ^ i.val)⁻¹ * r ^ j.val = r ^ (j - i).val := fun i j ↦
        mul_left_cancel (a := r ^ i.val) <| by
          rw [← mul_assoc, mul_inv_cancel, one_mul, ← hadd, add_sub_cancel]
      match x, y with
      | .r i, .r j => exact (DihedralGroup.r_mul_r i j).symm ▸ hadd i j
      | .r i, .sr j => rw [DihedralGroup.r_mul_sr]; dsimp only
                       rw [← mul_assoc, hcomm i.val, mul_assoc, hsub i j]
      | .sr i, .r j => rw [DihedralGroup.sr_mul_r]; dsimp only; rw [mul_assoc, hadd i j]
      | .sr i, .sr j => rw [DihedralGroup.sr_mul_sr]; dsimp only
                        rw [mul_assoc, ← mul_assoc (r ^ i.val), hcomm i.val, ← mul_assoc,
                          ← mul_assoc, hs, one_mul, hsub i j] }

private theorem zmod7_rank_one_factor {e : Matrix (Fin 2) (Fin 2) (ZMod 7)} (u0 u1 v0 v1 : ZMod 7)
    (hfac : e = Matrix.of fun i j ↦ (if i = 0 then u0 else u1) * (if j = 0 then v0 else v1))
    (he2 : e * e = e) (htr : Matrix.trace e = 1) : IsTraceProjector e := by
  refine ⟨he2, htr,
    fun X ↦ ⟨v0 * (u0 * X 0 0 + u1 * X 0 1) + v1 * (u0 * X 1 0 + u1 * X 1 1), ?_⟩⟩
  have h10 : ¬ ((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  conv_lhs => rw [hfac]
  conv_rhs => rw [hfac]
  simp only [Matrix.of_apply, ↓reduceIte, h10]
  ring
/-- Positive realization of `IsBigRep` over $\mathbb{Z}/7\mathbb{Z}$ via `dihedralThreeRep`. -/
theorem isBigRep_dihedralThreeRep : IsBigRep dihedralThreeRep := by
  have hu : (-1 : (ZMod 7)ˣ).val = (Fintype.card (DihedralGroup 3) : ZMod 7) := by
    rw [DihedralGroup.card]
    rfl
  let g1 : DihedralGroup 3 := DihedralGroup.sr 0
  let g3 : DihedralGroup 3 := DihedralGroup.sr 1
  let g4 : DihedralGroup 3 := DihedralGroup.r 1
  let Q1 : Polynomial (ZMod 7) := Polynomial.C 4 + Polynomial.C 4 * Polynomial.X
  let Q2 : Polynomial (ZMod 7) := Polynomial.C 4 - Polynomial.C 4 * Polynomial.X
  let Q4 : Polynomial (ZMod 7) := Polynomial.C 2 + Polynomial.C 3 * Polynomial.X
  let m1 := (4 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) +
    (4 : ZMod 7) • (dihedralThreeRep g1).1
  let m2 := (4 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) -
    (4 : ZMod 7) • (dihedralThreeRep g1).1
  let m3 := (4 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) +
    (4 : ZMod 7) • (dihedralThreeRep g3).1
  let m4 := (2 : ZMod 7) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) +
    (3 : ZMod 7) • (dihedralThreeRep g4).1
  have he1 : Polynomial.aeval (dihedralThreeRep g1).1 Q1 = m1 := by
    simp [m1, Q1, Algebra.algebraMap_eq_smul_one]
  have he2 : Polynomial.aeval (dihedralThreeRep g1).1 Q2 = m2 := by
    simp [m2, Q2, Algebra.algebraMap_eq_smul_one]
  have he3 : Polynomial.aeval (dihedralThreeRep g3).1 Q1 = m3 := by
    simp [m3, Q1, Algebra.algebraMap_eq_smul_one]
  have he4 : Polynomial.aeval (dihedralThreeRep g4).1 Q4 = m4 := by
    simp [m4, Q4, Algebra.algebraMap_eq_smul_one]
  have hm1_e : m1 = Matrix.of ![![(4 : ZMod 7), 4], ![4, 4]] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [m1, g1, dihedralThreeRep, swapMat7]
  have hm2_e : m2 = Matrix.of ![![(4 : ZMod 7), 3], ![3, 4]] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [m2, g1, dihedralThreeRep, swapMat7] <;> rfl
  have hv1_3 : ZMod.val (1 : ZMod 3) = 1 := rfl
  have hm3_e : m3 = Matrix.of ![![(1 : ZMod 7), 3], ![0, 0]] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [m3, g3, dihedralThreeRep, hv1_3, swapMat7, Matrix.mul_apply] <;> rfl
  have hm4_e : m4 = Matrix.of ![![(2 : ZMod 7), 4], ![3, 6]] := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [m4, g4, dihedralThreeRep, hv1_3] <;> rfl
  have hmk : ∀ {M : Matrix (Fin 2) (Fin 2) (ZMod 7)} (u0 u1 v0 v1 : ZMod 7),
      (M = Matrix.of fun i j ↦ (if i = 0 then u0 else u1) * (if j = 0 then v0 else v1)) →
      u0 * v0 + u1 * v1 = 1 → IsTraceProjector M := fun u0 u1 v0 v1 hfac htr ↦
    zmod7_rank_one_factor u0 u1 v0 v1 hfac
      (by have hstep : ∀ a b : ZMod 7, (a * v0) * (u0 * b) + (a * v1) * (u1 * b) = a * b :=
            fun a b ↦ by calc _ = a * b * (u0 * v0 + u1 * v1) := by ring
              _ = a * b := by rw [htr, mul_one]
          rw [hfac]; exact Matrix.ext fun i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hstep])
      (by rw [hfac]; simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr)
  have hp1 : IsTraceProjector (Polynomial.aeval (dihedralThreeRep g1).1 Q1) :=
    he1.symm ▸ hmk 1 1 4 4 (hm1_e.trans (fin2_ext rfl rfl rfl rfl)) rfl
  have hp2 : IsTraceProjector (Polynomial.aeval (dihedralThreeRep g1).1 Q2) :=
    he2.symm ▸ hmk 1 6 4 3 (hm2_e.trans (fin2_ext rfl rfl rfl rfl)) rfl
  have hp3 : IsTraceProjector (Polynomial.aeval (dihedralThreeRep g3).1 Q1) :=
    he3.symm ▸ hmk 1 0 1 3 (hm3_e.trans (fin2_ext rfl rfl rfl rfl)) rfl
  have hp4 : IsTraceProjector (Polynomial.aeval (dihedralThreeRep g4).1 Q4) :=
    he4.symm ▸ hmk 1 5 2 4 (hm4_e.trans (fin2_ext rfl rfl rfl rfl)) rfl
  have hadj : FirstCohomologyVanishes (conjSubmoduleAct dihedralThreeRep) :=
    firstCohomologyVanishes_of_unit_card
      (fun g r x ↦ Subtype.ext (conjAct_linear (dihedralThreeRep g) r x.1 0).2) (-1) hu
  have hss : ∀ g : DihedralGroup 3, ∀ k : ℕ,
      IsSemisimpleMatrix (dihedralThreeRep (g ^ k)).1 :=
    fun g k ↦ (mem_semisimpleImages_of_unit_card dihedralThreeRep (-1) hu (g ^ k)).1
  refine ⟨firstCohomologyVanishes_trivialAct (-1) hu, hadj, fun B hB ↦ ?_⟩
  by_contra hall
  push Not at hall
  have hkill : ∀ {g : DihedralGroup 3} {Q : Polynomial (ZMod 7)},
      IsTraceProjector (Polynomial.aeval (dihedralThreeRep g).1 Q) →
      Polynomial.aeval (dihedralThreeRep g).1 Q * B *
        Polynomial.aeval (dihedralThreeRep g).1 Q = 0 →
      tracePairing (Polynomial.aeval (dihedralThreeRep g).1 Q) B = 0 := fun hp h0 ↦ by
    have ht := congrArg Matrix.trace h0
    rw [traceProjector_corner_eq_tracePairing hp B, Matrix.trace_smul, hp.2.1,
      smul_eq_mul, mul_one, Matrix.trace_zero] at ht
    exact ht
  have ht1 : tracePairing m1 B = 0 := he1 ▸ hkill hp1 (hall g1 (hss g1) Q1 hp1)
  have ht2 : tracePairing m2 B = 0 := he2 ▸ hkill hp2 (hall g1 (hss g1) Q2 hp2)
  have ht3 : tracePairing m3 B = 0 := he3 ▸ hkill hp3 (hall g3 (hss g3) Q1 hp3)
  have ht4 : tracePairing m4 B = 0 := he4 ▸ hkill hp4 (hall g4 (hss g4) Q4 hp4)
  have hlin : ∀ c1 c2 c3 c4 : ZMod 7,
      tracePairing (c1 • m1 + c2 • m2 + c3 • m3 + c4 • m4) B = 0 := fun c1 c2 c3 c4 ↦ by
    unfold tracePairing at ht1 ht2 ht3 ht4 ⊢
    simp [add_mul, ht1, ht2, ht3, ht4]
  have hcomb : ∀ (i j : Fin 2) (c1 c2 c3 c4 : ZMod 7),
      Matrix.single i j (1 : ZMod 7) = c1 • Matrix.of ![![(4 : ZMod 7), 4], ![4, 4]] +
        c2 • Matrix.of ![![(4 : ZMod 7), 3], ![3, 4]] +
        c3 • Matrix.of ![![(1 : ZMod 7), 3], ![0, 0]] +
        c4 • Matrix.of ![![(2 : ZMod 7), 4], ![3, 6]] → B j i = 0 :=
    fun i j c1 c2 c3 c4 h ↦ by
      rw [← tracePairing_single_left i j B, h, ← hm1_e, ← hm2_e, ← hm3_e, ← hm4_e]
      exact hlin c1 c2 c3 c4
  have hb00 : B 0 0 = 0 := hcomb 0 0 1 5 6 3
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> rfl)
  have hb10 : B 1 0 = 0 := hcomb 0 1 2 3 3 6
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> rfl)
  have hb01 : B 0 1 = 0 := hcomb 1 0 6 3 4 1
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> rfl)
  have hb11 : B 1 1 = 0 := hcomb 1 1 7 3 1 4
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> rfl)
  exact hB (fin2_ext hb00 hb01 hb10 hb11)
/-- **Ground Realization 2**: over $\mathbb{Q}$, `dihedralFourRep ℚ` is Thorne adequate with
`traceOrthogonal = ⊥`, yet does not satisfy `IsBigRep`. -/
theorem rational_dihedralFour_adequate_and_not_big :
    IsThorneAdequate (dihedralFourRep ℚ) ∧
      traceOrthogonal (Submodule.span ℚ (semisimpleImages (dihedralFourRep ℚ))) = ⊥ ∧
      ¬ IsBigRep (dihedralFourRep ℚ) := by
  have hu : (Units.mk0 (8 : ℚ) (by norm_num)).val = (Fintype.card (DihedralGroup 4) : ℚ) := by
    rw [DihedralGroup.card]
    norm_num
  have hspan : Submodule.span ℚ
      (Set.range fun g : DihedralGroup 4 ↦ (dihedralFourRep ℚ g).1) = ⊤ := by
    rw [span_eq_top_iff_traceOrthogonal_eq_bot]
    intro B hB
    have hv1 : ZMod.val (1 : ZMod 4) = 1 := rfl
    have eq1 : B 0 0 + B 1 1 = 0 := by
      have h1 := hB (dihedralFourRep ℚ 1).1 ⟨1, rfl⟩
      rw [map_one] at h1
      simpa [tracePairing, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h1
    have eq2 : B 0 0 + -B 1 1 = 0 := by
      simpa [dihedralFourRep, tracePairing, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        using hB (dihedralFourRep ℚ (DihedralGroup.sr 0)).1 ⟨DihedralGroup.sr 0, rfl⟩
    have eq3 : B 1 0 + B 0 1 = 0 := by
      simpa [dihedralFourRep, hv1, tracePairing, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        using hB (dihedralFourRep ℚ (DihedralGroup.sr 1)).1 ⟨DihedralGroup.sr 1, rfl⟩
    have eq4 : B 1 0 + -B 0 1 = 0 := by
      simpa [dihedralFourRep, hv1, tracePairing, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        using hB (dihedralFourRep ℚ (DihedralGroup.r 1)).1 ⟨DihedralGroup.r 1, rfl⟩
    have b00 : B 0 0 = 0 := by linarith
    have b01 : B 0 1 = 0 := by linarith
    have b10 : B 1 0 = 0 := by linarith
    have b11 : B 1 1 = 0 := by linarith
    exact fin2_ext b00 b01 b10 b11
  have hadq := isThorneAdequate_of_unit_card_and_span (Units.mk0 (8 : ℚ) (by norm_num)) hu hspan
  exact ⟨hadq, (eq_top_iff_traceOrthogonal_eq_bot _).mp hadq.2.2,
    not_isBigRep_dihedralFour_of_no_neg_one_sq (by norm_num) fun x hx ↦ by nlinarith [sq_nonneg x]⟩
/-- Rational `scalarPart` evaluation and trace separation on nonzero traceless matrices. -/
theorem rational_dihedralFour_traceless_separation
    {B : Matrix (Fin 2) (Fin 2) ℚ} (hB_tr : B ∈ tracelessSubmodule 2 ℚ) (hB : B ≠ 0) :
    scalarPart (by norm_num : ((2 : ℕ) : ℚ) ≠ 0) (Matrix.single 0 0 (2 : ℚ)) = 1 ∧
      ∃ A ∈ semisimpleImages (dihedralFourRep ℚ),
        tracePairing (tracelessPart (by norm_num : ((2 : ℕ) : ℚ) ≠ 0) A) B =
          tracePairing A B ∧ tracePairing A B ≠ 0 :=
  ⟨fin2_ext (by simp [scalarPart_eq]) (by simp [scalarPart_eq])
    (by simp [scalarPart_eq]) (by simp [scalarPart_eq]),
    exists_mem_tracelessPart_ne_zero (by norm_num)
      rational_dihedralFour_adequate_and_not_big.1.2.2 hB_tr hB⟩
/-- **Sharpness Counterexample (a)**: at $n = 2, l = 2$ over $\mathbb{Z}/2\mathbb{Z}$, $I_2 \neq 0$
lies in `scalarSubmodule 2 (ZMod 2) ⊓ tracelessSubmodule 2 (ZMod 2)` and annihilates
`tracelessSubmodule 2 (ZMod 2)`. -/
theorem zmod2_scalar_traceless_splitting_fails :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
        scalarSubmodule 2 (ZMod 2) ⊓ tracelessSubmodule 2 (ZMod 2) ∧
      scalarSubmodule 2 (ZMod 2) ⊓ tracelessSubmodule 2 (ZMod 2) ≠ ⊥ ∧
      ∀ X ∈ tracelessSubmodule 2 (ZMod 2),
        tracePairing X (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 := fun h0 ↦
    by have h := congrFun (congrFun h0 0) 0; cases h
  have hmem : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
      scalarSubmodule 2 (ZMod 2) ⊓ tracelessSubmodule 2 (ZMod 2) :=
    ⟨one_mem_scalarSubmodule 2 (ZMod 2),
      mem_tracelessSubmodule_iff.mpr (by simp [Matrix.trace_one]; rfl)⟩
  refine ⟨h1_ne, hmem,
    fun hbot ↦ h1_ne ((Submodule.mem_bot (R := ZMod 2)).mp (hbot ▸ hmem)), fun X hX ↦ ?_⟩
  unfold tracePairing
  rw [Matrix.mul_one]
  exact hX
/-- **Sharpness Counterexample (b)**: diagonal $2 \times 2$ rational matrices are separably
semisimple, yet $E_{0, 1}$ lies in `traceOrthogonal` of their span, so their span is proper. -/
theorem diagonal_rat_semisimple_span_ne_top :
    (∀ a b : ℚ, IsSemisimpleMatrix (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b)) ∧
      Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∈ traceOrthogonal (Submodule.span ℚ
        {A : Matrix (Fin 2) (Fin 2) ℚ |
          ∃ a b : ℚ, A = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b}) ∧
      Submodule.span ℚ
        {A : Matrix (Fin 2) (Fin 2) ℚ |
          ∃ a b : ℚ, A = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b} ≠ ⊤ := by
  have hss : ∀ a b : ℚ,
      IsSemisimpleMatrix (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b) := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      exact ⟨Polynomial.X - Polynomial.C a, ⟨0, 1, by simp⟩,
        fin2_ext (by simp [Algebra.algebraMap_eq_smul_one])
          (by simp [Algebra.algebraMap_eq_smul_one]) (by simp [Algebra.algebraMap_eq_smul_one])
          (by simp [Algebra.algebraMap_eq_smul_one])⟩
    · have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hab
      let c : ℚ := (a - b)⁻¹
      let P : Polynomial ℚ := (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)
      refine ⟨P, ⟨Polynomial.C (-4 * c ^ 2), Polynomial.C (c ^ 2) * Polynomial.derivative P, ?_⟩,
        ?_⟩
      · have hc2 : Polynomial.C (c ^ 2) * Polynomial.C ((a - b) ^ 2) = 1 := by
          rw [← Polynomial.C_mul, ← mul_pow, inv_mul_cancel₀ hdiff, one_pow, Polynomial.C_1]
        have hderiv : Polynomial.derivative P =
            2 * Polynomial.X - Polynomial.C a - Polynomial.C b := by
          simp only [P, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
          ring
        rw [hderiv]
        calc
          Polynomial.C (-4 * c ^ 2) * P +
              Polynomial.C (c ^ 2) * (2 * Polynomial.X - Polynomial.C a - Polynomial.C b) *
                (2 * Polynomial.X - Polynomial.C a - Polynomial.C b) =
              Polynomial.C (c ^ 2) * ((Polynomial.C a - Polynomial.C b) ^ 2) := by
            simp only [P, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_ofNat]
            ring
          _ = 1 := by rw [← Polynomial.C_sub, ← Polynomial.C_pow, hc2]
      · simp only [P, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        exact fin2_ext (by simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply])
          (by simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply])
          (by simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply])
          (by simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply])
  have horth : Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∈ traceOrthogonal (Submodule.span ℚ
      {A : Matrix (Fin 2) (Fin 2) ℚ |
        ∃ a b : ℚ, A = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b}) := by
    rw [mem_traceOrthogonal_span_iff]
    rintro _ ⟨a, b, rfl⟩
    simp [tracePairing_single_right]
  refine ⟨hss, horth, fun htop ↦ ?_⟩
  rw [htop, (traceOrthogonal_top_and_bot 2 ℚ).1, Submodule.mem_bot] at horth
  have h01 : (1 : ℚ) = 0 := by simpa using congrFun (congrFun horth 0) 1
  norm_num at h01

/-- Modular order-$7$ upper-unipotent subgroup representation sending $a$ to $I_2 + a E_{0, 1}$. -/
@[expose] def unipotentMod7Rep :
    Multiplicative (ZMod 7) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) where
  toFun g :=
    { val := 1 + Multiplicative.toAdd g • Matrix.single 0 1 1
      inv := 1 - Multiplicative.toAdd g • Matrix.single 0 1 1
      val_inv := Matrix.ext fun
        | ⟨0, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply]
        | ⟨0, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply]
        | ⟨1, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply]
        | ⟨1, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply]
      inv_val := Matrix.ext fun
        | ⟨0, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply]
        | ⟨0, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply]
        | ⟨1, _⟩, ⟨0, _⟩ => by simp [Matrix.mul_apply]
        | ⟨1, _⟩, ⟨1, _⟩ => by simp [Matrix.mul_apply] }
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext <| by
    change 1 + Multiplicative.toAdd (g * h) • Matrix.single (0 : Fin 2) 1 (1 : ZMod 7) =
      (1 + Multiplicative.toAdd g • Matrix.single 0 1 1) *
        (1 + Multiplicative.toAdd h • Matrix.single 0 1 1)
    rw [toAdd_mul, add_smul, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc,
      mul_smul_comm, Matrix.single_mul_single_of_ne 1 0 1 0 Fin.zero_ne_one.symm 1,
      smul_zero, smul_zero, add_zero, ← add_assoc, add_right_comm (1 : Matrix (Fin 2) (Fin 2) _)]
/-- **Sharpness Counterexample (c), Part 1**: $c(g) = \mathrm{toAdd}(g)$ on
`Multiplicative (ZMod 7)` witnesses $H^1(\mathbb{Z}/7\mathbb{Z}, \mathbb{Z}/7\mathbb{Z}) \neq 0$. -/
theorem unipotentMod7_trivialCohomology_fails :
    IsOneCocycle (trivialAct (Multiplicative (ZMod 7)) (ZMod 7)) Multiplicative.toAdd ∧
      ¬ IsOneCoboundary (trivialAct (Multiplicative (ZMod 7)) (ZMod 7)) Multiplicative.toAdd ∧
      ¬ FirstCohomologyVanishes (trivialAct (Multiplicative (ZMod 7)) (ZMod 7)) := by
  have hcoc : IsOneCocycle (trivialAct (Multiplicative (ZMod 7)) (ZMod 7)) Multiplicative.toAdd :=
    fun g h ↦ toAdd_mul g h
  have hnot_cob :
      ¬ IsOneCoboundary (trivialAct (Multiplicative (ZMod 7)) (ZMod 7)) Multiplicative.toAdd := by
    rw [trivialAct_coboundary_iff_eq_zero]
    exact fun hall ↦ by have h := hall (Multiplicative.ofAdd 1); cases h
  exact ⟨hcoc, hnot_cob, fun hvan ↦ hnot_cob (hvan Multiplicative.toAdd hcoc)⟩
/-- **Sharpness Counterexample (c), Part 2**: `unipotentMod7Rep` has sole separably semisimple
matrix $I_2$, fails semisimple spanning, and fails `IsThorneAdequate`. -/
theorem unipotentMod7_semisimple_and_inadequate :
    (∀ a : ZMod 7,
      IsSemisimpleMatrix (unipotentMod7Rep (Multiplicative.ofAdd a)).1 ↔ a = 0) ∧
      semisimpleImages unipotentMod7Rep = {1} ∧
      Submodule.span (ZMod 7) (semisimpleImages unipotentMod7Rep) ≠ ⊤ ∧
      ¬ IsThorneAdequate unipotentMod7Rep := by
  let E : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.single 0 1 1
  have hE2 : E * E = 0 := Matrix.single_mul_single_of_ne 1 0 1 0 Fin.zero_ne_one.symm 1
  have hpow : ∀ (a : ZMod 7) (k : ℕ),
      (1 + a • E) ^ k = 1 + ((k : ZMod 7) * a) • E := fun a k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc,
        mul_smul_comm, smul_smul, hE2, smul_zero, add_zero]
      push_cast
      rw [add_mul, one_mul, add_smul]
      abel
  have haeval : ∀ (a : ZMod 7) (P : Polynomial (ZMod 7)),
      Polynomial.aeval (1 + a • E) P =
        Polynomial.eval 1 P • 1 + (a * Polynomial.eval 1 (Polynomial.derivative P)) • E :=
    fun a P ↦ Polynomial.induction_on' P
      (fun P₁ P₂ h₁ h₂ ↦ by
        rw [map_add, h₁, h₂, Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_add,
          add_smul, mul_add, add_smul]
        abel)
      fun k c ↦ by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          hpow a k, smul_add, smul_smul, Polynomial.eval_monomial, one_pow, mul_one,
          Polynomial.derivative_monomial, Polynomial.eval_monomial, one_pow, mul_one]
        congr 2
        ring
  have hiff : ∀ a : ZMod 7,
      IsSemisimpleMatrix (unipotentMod7Rep (Multiplicative.ofAdd a)).1 ↔ a = 0 := fun a ↦ by
    refine ⟨?_, fun ha ↦ ha ▸
      by simpa [unipotentMod7Rep] using (one_mem_semisimpleImages unipotentMod7Rep).1⟩
    rintro ⟨P, ⟨u, v, huv⟩, hPA⟩
    change Polynomial.aeval (1 + a • E) P = 0 at hPA
    rw [haeval a P] at hPA
    have hp0 : Polynomial.eval 1 P = 0 := by simpa [E] using congrFun (congrFun hPA 0) 0
    have hap' : a * Polynomial.eval 1 (Polynomial.derivative P) = 0 := by
      simpa [E] using congrFun (congrFun hPA 0) 1
    have hev := congrArg (Polynomial.eval 1) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hp0, mul_zero,
      zero_add] at hev
    calc
      a = a * (Polynomial.eval 1 v * Polynomial.eval 1 (Polynomial.derivative P)) := by
        rw [hev, mul_one]
      _ = Polynomial.eval 1 v * (a * Polynomial.eval 1 (Polynomial.derivative P)) := by ring
      _ = 0 := by rw [hap', mul_zero]
  have himg : semisimpleImages unipotentMod7Rep = {1} := by
    ext A
    simp only [semisimpleImages, Set.mem_ofPred, Set.mem_singleton_iff]
    refine ⟨fun ⟨g, hss, hgA⟩ ↦ ?_, fun hA ↦
      ⟨1, by simpa using (one_mem_semisimpleImages unipotentMod7Rep).1, by simpa using hA.symm⟩⟩
    have hg1 : g = 1 := Multiplicative.toAdd.injective ((hiff (Multiplicative.toAdd g)).mp hss)
    rw [← hgA, hg1, map_one]
    rfl
  have hne_top : Submodule.span (ZMod 7) (semisimpleImages unipotentMod7Rep) ≠ ⊤ := by
    rw [himg]
    intro htop
    have hE_mem : E ∈ (⊤ : Submodule (ZMod 7) (Matrix (Fin 2) (Fin 2) (ZMod 7))) :=
      Submodule.mem_top
    rw [← htop, Submodule.mem_span_singleton] at hE_mem
    obtain ⟨c, hc⟩ := hE_mem
    have hc0 : c = 0 := by simpa [E] using congrFun (congrFun hc 0) 0
    have h10 : (0 : ZMod 7) = 1 := by simpa [hc0, E] using congrFun (congrFun hc 0) 1
    cases h10
  exact ⟨hiff, himg, hne_top, fun hadq ↦ hne_top hadq.2.2⟩
/-- Ground cohomology vanishing, nontrivial matrix coboundary, and non-cocycle constant witness. -/
theorem ground_cohomology_pos_and_neg_cocycle :
    FirstCohomologyVanishes (conjSubmoduleAct dihedralThreeRep) ∧
      IsOneCoboundary (conjMatrixAct dihedralThreeRep)
        (fun g ↦ conjMatrixAct dihedralThreeRep g diagSign7 - diagSign7) ∧
      ¬ IsOneCocycle (trivialAct (Multiplicative (ZMod 7)) (ZMod 7)) (fun _ ↦ (1 : ZMod 7)) :=
  ⟨isBigRep_dihedralThreeRep.2.1, ⟨diagSign7, fun _ ↦ rfl⟩,
    fun hc ↦ by have h := (isOneCocycle_one_and_zero _ (fun _ ↦ rfl) hc).1; cases h⟩
/-- Ground rank-$2$ positive and negative witnesses for `IsTraceProjector` over $\mathbb{Q}$. -/
theorem isTraceProjector_single_rat_and_not_one :
    IsTraceProjector (Matrix.single (0 : Fin 2) 0 (1 : ℚ)) ∧
      ¬ IsTraceProjector (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨(isTraceProjector_single_and_conjAct 0 (1 : Matrix.GeneralLinearGroup (Fin 2) ℚ)).1,
    fun h ↦ (by norm_num : (2 : ℚ) ≠ 1)
      ((by simp [Matrix.trace_one] : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℚ) = 2) ▸ h.2.1)⟩
/-- Ground rank-$2$ positive and negative witnesses for `IsSemisimpleMatrix` mod $7$. -/
theorem isSemisimpleMatrix_ground_pos_neg :
    IsSemisimpleMatrix diagSign7 ∧
      ¬ IsSemisimpleMatrix (unipotentMod7Rep (Multiplicative.ofAdd 1)).1 :=
  ⟨by
    rw [← dihedralFourRep_zmod7_generators.1]
    have hu : (1 : (ZMod 7)ˣ).val = (Fintype.card (DihedralGroup 4) : ZMod 7) := by
      rw [DihedralGroup.card]
      rfl
    exact (mem_semisimpleImages_of_unit_card (dihedralFourRep (ZMod 7)) 1 hu _).1,
    fun hss ↦ by have h := (unipotentMod7_semisimple_and_inadequate.1 1).mp hss; cases h⟩

end GroundExamples
end PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace
end
