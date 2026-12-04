/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cartan Tangent Spaces, Curvature Tensors, and Ricci Spectra of $\mathrm{SL}_N$

Following Y. Matsushima (*Osaka Math. J.* **14** (1962), 1–20), A. Borel (*Ann. Sci. Éc. Norm.
Supér.* (4) **7** (1974), 235–272, §7), and S. Helgason (*Differential Geometry, Lie Groups, and
Symmetric Spaces*, GSM **34**, AMS, 2001), this module constructs the Cartan tangent spaces, trace
inner products, symmetric-space curvature tensors, alternating-form Frobenius inner products, and
exact Ricci and compact-isotropy bracket-trace eigenvalues for
$\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$ and $\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$.

## Main definitions and results

* `matBracket`, `RealCartanTangent`, `ComplexCartanTangent`: Cartan tangent spaces
  $\mathfrak{p}_{\mathbb{R}} = \mathrm{Sym}^0_N(\mathbb{R})$ and
  $\mathfrak{p}_{\mathbb{C}} = i\,\mathfrak{su}(N) = \mathrm{Herm}^0_N(\mathbb{C})$ with their
  Frobenius trace inner products and finite-dimensionality.
* `realCurvature`, `realCurvatureLin`, `complexCurvature`, `complexCurvatureLin`,
  `realCurvature_sectional_nonpos`, `complexCurvature_sectional_nonpos`: curvature tensors
  $R(X, Y)Z = -[[X, Y], Z]$ and non-positive sectional curvature.
* `altFormInner`, `altFormNormSq`, `covFormInner`, `covFormNormSq`, `altMapDeriv`: Frobenius inner
  products and derivation action on $\Lambda^q \mathfrak{p}^*$.
* `realRicci_eq`, `complexRicci_eq`, `realCompactTrace_eq`, `complexCompactTrace_eq`: exact Ricci
  eigenvalues ($-N$ real, $-2N$ complex) and Matsushima bracket-trace constants ($N + 2$ real,
  $2N$ complex).
-/

public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace PaperLib.Algebra.KTheory.BorelRegulator.CartanCurvatureSpectrum

/-! ### 1. Matrix Commutators, Sum Reordering, and Cartan Tangent Spaces -/

/-- Matrix commutator `[A, B] = A * B - B * A` (`\label{def:br-ccs-cartan}`). -/
@[expose] def matBracket {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B : Matrix n n R) : Matrix n n R :=
  A * B - B * A

theorem matBracket_antisymm {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B : Matrix n n R) : matBracket A B = -matBracket B A := by
  simp [matBracket]

theorem matBracket_neg_left {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B : Matrix n n R) : matBracket (-A) B = -matBracket A B := by
  simp only [matBracket, Matrix.neg_mul, Matrix.mul_neg]; abel

theorem matBracket_apply {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B : Matrix n n R) (i j : n) : matBracket A B i j = (A * B) i j - (B * A) i j := rfl

@[simp]
theorem matBracket_self {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A : Matrix n n R) : matBracket A A = 0 :=
  sub_self _

theorem matBracket_add_left {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B C : Matrix n n R) : matBracket (A + B) C = matBracket A C + matBracket B C := by
  simp only [matBracket, Matrix.add_mul, Matrix.mul_add]; abel

theorem matBracket_add_right {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B C : Matrix n n R) : matBracket A (B + C) = matBracket A B + matBracket A C := by
  simp only [matBracket, Matrix.add_mul, Matrix.mul_add]; abel

theorem matBracket_sub_left {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B C : Matrix n n R) : matBracket (A - B) C = matBracket A C - matBracket B C := by
  simp only [matBracket, Matrix.sub_mul, Matrix.mul_sub]; abel

theorem matBracket_sub_right {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A B C : Matrix n n R) : matBracket A (B - C) = matBracket A B - matBracket A C := by
  simp only [matBracket, Matrix.sub_mul, Matrix.mul_sub]; abel

theorem matBracket_smul_left {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (r : R) (A B : Matrix n n R) : matBracket (r • A) B = r • matBracket A B := by
  simp only [matBracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem matBracket_smul_right {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (r : R) (A B : Matrix n n R) : matBracket A (r • B) = r • matBracket A B := by
  simp only [matBracket, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem matBracket_sum_left {R : Type*} [Ring R] {n : Type*} [Fintype n]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix n n R) (B : Matrix n n R) :
    matBracket (∑ i ∈ s, f i) B = ∑ i ∈ s, matBracket (f i) B := by
  simp only [matBracket, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

theorem trace_matBracket_mul_sub {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A B C : Matrix n n R) :
    Matrix.trace (matBracket A B * C) = Matrix.trace (A * B * C) - Matrix.trace (B * A * C) := by
  rw [matBracket, Matrix.sub_mul, Matrix.trace_sub]

theorem trace_matBracket {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A B : Matrix n n R) : Matrix.trace (matBracket A B) = 0 := by
  rw [matBracket, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

theorem trace_matBracket_mul {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A B C : Matrix n n R) :
    Matrix.trace (matBracket A B * C) = Matrix.trace (A * matBracket B C) := by
  have hbac : Matrix.trace (B * (A * C)) = Matrix.trace (A * (C * B)) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (B * A) C, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (C * B) A]
  simp only [matBracket, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, hbac]

theorem transpose_matBracket {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    (A B : Matrix n n R) : (matBracket A B)ᵀ = -matBracket Aᵀ Bᵀ := by
  simp [matBracket, Matrix.transpose_mul]

theorem conjTranspose_matBracket {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) : (matBracket A B)ᴴ = -matBracket Aᴴ Bᴴ := by
  simp [matBracket, Matrix.conjTranspose_mul]

/-- Reorder a triple finite sum by moving the innermost index to the outside. -/
theorem sum_comm_2_1 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (h : α → β → γ → M) : ∑ a, ∑ b, ∑ c, h a b c = ∑ c, ∑ a, ∑ b, h a b c := by
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Reorder a 6-fold finite sum by moving the first two indices inside the remaining four. -/
theorem sum_comm_2_4 {α β γ δ ε ζ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] [Fintype ζ] [AddCommMonoid M]
    (f : α → β → γ → δ → ε → ζ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g =
      ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, ∑ b, f a b c d e g := by
  rw [sum_comm_2_1 (fun a b c ↦ ∑ d, ∑ e, ∑ g, f a b c d e g)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sum_comm_2_1 (fun a b d ↦ ∑ e, ∑ g, f a b c d e g)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [sum_comm_2_1 (fun a b e ↦ ∑ g, f a b c d e g)]
  exact Finset.sum_congr rfl fun e _ ↦ sum_comm_2_1 (fun a b g ↦ f a b c d e g)

/-- Collapse a double Kronecker-delta sum with bound variables on the left. -/
theorem sum_ite_pair {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a b : α) (f : α → α → β) :
    ∑ x : α, ∑ y : α, (if x = a ∧ y = b then f x y else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun y _ hy ↦ by simp [hy]) (by simp)]
  simp

/-- Collapse a double Kronecker-delta sum with bound variables on the right. -/
theorem sum_ite_pair' {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a b : α) (f : α → α → β) :
    ∑ x : α, ∑ y : α, (if a = x ∧ b = y then f x y else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx])
    (by simp), Finset.sum_eq_single b (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
  simp

/-- Cartan tangent space $\mathfrak{p}_{\mathbb{R}}(N) = \mathrm{Sym}^0_N(\mathbb{R})$ of
$\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$ (`\label{def:br-ccs-cartan}`). -/
@[ext]
structure RealCartanTangent (N : ℕ) where
  /-- Underlying real $N \times N$ matrix. -/
  mat : Matrix (Fin N) (Fin N) ℝ
  /-- Symmetry condition $X^{\mathsf{T}} = X$. -/
  isSymm : mat.IsSymm
  /-- Tracelessness condition $\mathrm{Tr}(X) = 0$. -/
  trace_zero : mat.trace = 0

/-- Cartan tangent space $\mathfrak{p}_{\mathbb{C}}(N) = i\,\mathfrak{su}(N) =
\mathrm{Herm}^0_N(\mathbb{C})$ of $\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$
(`\label{def:br-ccs-cartan}`). -/
@[ext]
structure ComplexCartanTangent (N : ℕ) where
  /-- Underlying complex $N \times N$ matrix. -/
  mat : Matrix (Fin N) (Fin N) ℂ
  /-- Hermiticity condition $X^* = X$. -/
  isHermitian : mat.IsHermitian
  /-- Tracelessness condition $\mathrm{Tr}(X) = 0$. -/
  trace_zero : mat.trace = 0

section CartanSpaceInstances

variable (N : ℕ)

instance instZeroRealCartanTangent : Zero (RealCartanTangent N) :=
  ⟨⟨0, Matrix.isSymm_zero, Matrix.trace_zero _ _⟩⟩

instance instAddRealCartanTangent : Add (RealCartanTangent N) :=
  ⟨fun X Y ↦ ⟨X.mat + Y.mat, X.isSymm.add Y.isSymm, by
    rw [Matrix.trace_add, X.trace_zero, Y.trace_zero, add_zero]⟩⟩

instance instNegRealCartanTangent : Neg (RealCartanTangent N) :=
  ⟨fun X ↦ ⟨-X.mat, X.isSymm.neg, by rw [Matrix.trace_neg, X.trace_zero, neg_zero]⟩⟩

instance instSubRealCartanTangent : Sub (RealCartanTangent N) :=
  ⟨fun X Y ↦ ⟨X.mat - Y.mat, X.isSymm.sub Y.isSymm, by
    rw [Matrix.trace_sub, X.trace_zero, Y.trace_zero, sub_zero]⟩⟩

instance instSMulRealCartanTangent : SMul ℝ (RealCartanTangent N) :=
  ⟨fun r X ↦ ⟨r • X.mat, by simp [Matrix.IsSymm, Matrix.transpose_smul, X.isSymm.eq], by
    rw [Matrix.trace_smul, X.trace_zero, smul_zero]⟩⟩

instance instAddCommGroupRealCartanTangent : AddCommGroup (RealCartanTangent N) where
  add_assoc a b c := RealCartanTangent.ext (add_assoc a.mat b.mat c.mat)
  zero_add a := RealCartanTangent.ext (zero_add a.mat)
  add_zero a := RealCartanTangent.ext (add_zero a.mat)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := RealCartanTangent.ext (neg_add_cancel a.mat)
  add_comm a b := RealCartanTangent.ext (add_comm a.mat b.mat)
  sub_eq_add_neg a b := RealCartanTangent.ext (sub_eq_add_neg a.mat b.mat)

instance instModuleRealCartanTangent : Module ℝ (RealCartanTangent N) where
  one_smul a := RealCartanTangent.ext (one_smul ℝ a.mat)
  mul_smul r s a := RealCartanTangent.ext (mul_smul r s a.mat)
  smul_zero r := RealCartanTangent.ext (smul_zero r)
  smul_add r a b := RealCartanTangent.ext (smul_add r a.mat b.mat)
  add_smul r s a := RealCartanTangent.ext (add_smul r s a.mat)
  zero_smul a := RealCartanTangent.ext (zero_smul ℝ a.mat)

theorem realTraceInner_eq_sum (X Y : RealCartanTangent N) :
    Matrix.trace (X.mat * Y.mat) = ∑ i : Fin N, ∑ j : Fin N, X.mat i j * Y.mat i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : Y.mat j i = Y.mat i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun Y.isSymm.eq i) j
  rw [hji]

/-- Frobenius trace inner product core on `RealCartanTangent N` (`\label{def:br-ccs-cartan}`). -/
@[instance_reducible, expose]
def realCartanCore : InnerProductSpace.Core ℝ (RealCartanTangent N) where
  inner X Y := Matrix.trace (X.mat * Y.mat)
  conj_inner_symm X Y := Matrix.trace_mul_comm Y.mat X.mat
  re_inner_nonneg X := by
    change 0 ≤ Matrix.trace (X.mat * X.mat); rw [realTraceInner_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  add_left X Y Z := by
    change Matrix.trace ((X.mat + Y.mat) * Z.mat) = _; rw [Matrix.add_mul, Matrix.trace_add]
  smul_left X Y r := by
    change Matrix.trace ((r • X.mat) * Y.mat) = (starRingEnd ℝ) r * Matrix.trace (X.mat * Y.mat)
    simp [Matrix.trace_smul]
  definite X hX := by
    change Matrix.trace (X.mat * X.mat) = 0 at hX; rw [realTraceInner_eq_sum] at hX; ext i j
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hX i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_self_nonneg _).mp hrow j (Finset.mem_univ j))

instance instNormedAddCommGroupRealCartanTangent : NormedAddCommGroup (RealCartanTangent N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (RealCartanTangent N) _ _ _ (realCartanCore N)

instance instInnerProductSpaceRealCartanTangent : InnerProductSpace ℝ (RealCartanTangent N) :=
  InnerProductSpace.ofCore (realCartanCore N).toCore

/-- Linear embedding of `RealCartanTangent N` into `Matrix (Fin N) (Fin N) ℝ`. -/
@[expose] def RealCartanTangent.toMatrixLinearMap :
    RealCartanTangent N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun := RealCartanTangent.mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem RealCartanTangent.toMatrixLinearMap_apply (X : RealCartanTangent N) :
    RealCartanTangent.toMatrixLinearMap N X = X.mat := rfl

instance instFiniteDimensionalRealCartanTangent : FiniteDimensional ℝ (RealCartanTangent N) :=
  Module.Finite.of_injective (RealCartanTangent.toMatrixLinearMap N) fun _ _ h ↦
    RealCartanTangent.ext h

@[simp]
theorem realCartan_inner_eq (X Y : RealCartanTangent N) :
    inner ℝ X Y = Matrix.trace (X.mat * Y.mat) := rfl

instance instZeroComplexCartanTangent : Zero (ComplexCartanTangent N) :=
  ⟨⟨0, Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩⟩

instance instAddComplexCartanTangent : Add (ComplexCartanTangent N) :=
  ⟨fun X Y ↦ ⟨X.mat + Y.mat, X.isHermitian.add Y.isHermitian, by
    rw [Matrix.trace_add, X.trace_zero, Y.trace_zero, add_zero]⟩⟩

instance instNegComplexCartanTangent : Neg (ComplexCartanTangent N) :=
  ⟨fun X ↦ ⟨-X.mat, X.isHermitian.neg, by rw [Matrix.trace_neg, X.trace_zero, neg_zero]⟩⟩

instance instSubComplexCartanTangent : Sub (ComplexCartanTangent N) :=
  ⟨fun X Y ↦ ⟨X.mat - Y.mat, X.isHermitian.sub Y.isHermitian, by
    rw [Matrix.trace_sub, X.trace_zero, Y.trace_zero, sub_zero]⟩⟩

instance instSMulComplexCartanTangent : SMul ℝ (ComplexCartanTangent N) :=
  ⟨fun r X ↦ ⟨(r : ℂ) • X.mat, by
    change ((r : ℂ) • X.mat)ᴴ = (r : ℂ) • X.mat
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, X.isHermitian.eq], by
    rw [Matrix.trace_smul, X.trace_zero, smul_zero]⟩⟩

instance instAddCommGroupComplexCartanTangent : AddCommGroup (ComplexCartanTangent N) where
  add_assoc a b c := ComplexCartanTangent.ext (add_assoc a.mat b.mat c.mat)
  zero_add a := ComplexCartanTangent.ext (zero_add a.mat)
  add_zero a := ComplexCartanTangent.ext (add_zero a.mat)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ComplexCartanTangent.ext (neg_add_cancel a.mat)
  add_comm a b := ComplexCartanTangent.ext (add_comm a.mat b.mat)
  sub_eq_add_neg a b := ComplexCartanTangent.ext (sub_eq_add_neg a.mat b.mat)

instance instModuleComplexCartanTangent : Module ℝ (ComplexCartanTangent N) where
  one_smul a := ComplexCartanTangent.ext (by change ((1 : ℝ) : ℂ) • a.mat = a.mat; simp)
  mul_smul r s a := ComplexCartanTangent.ext (by
    change (((r * s : ℝ) : ℂ)) • a.mat = (r : ℂ) • ((s : ℂ) • a.mat)
    rw [Complex.ofReal_mul, mul_smul])
  smul_zero r := ComplexCartanTangent.ext (by change (r : ℂ) • (0 : Matrix _ _ ℂ) = 0; simp)
  smul_add r a b := ComplexCartanTangent.ext (by
    change (r : ℂ) • (a.mat + b.mat) = (r : ℂ) • a.mat + (r : ℂ) • b.mat; rw [smul_add])
  add_smul r s a := ComplexCartanTangent.ext (by
    change (((r + s : ℝ) : ℂ)) • a.mat = (r : ℂ) • a.mat + (s : ℂ) • a.mat
    rw [Complex.ofReal_add, add_smul])
  zero_smul a := ComplexCartanTangent.ext (by change ((0 : ℝ) : ℂ) • a.mat = 0; simp)

theorem complexTrace_eq_sum (X Y : ComplexCartanTangent N) :
    Matrix.trace (X.mat * Y.mat) = ∑ i : Fin N, ∑ j : Fin N, X.mat i j * conj (Y.mat i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : Y.mat j i = conj (Y.mat i j) := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      (congrFun (congrFun Y.isHermitian.eq j) i).symm
  rw [hji]

theorem complexTrace_isReal (X Y : ComplexCartanTangent N) :
    (Matrix.trace (X.mat * Y.mat)).im = 0 := by
  have h1 : conj (Matrix.trace (X.mat * Y.mat)) = Matrix.trace (X.mat * Y.mat) := by
    rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      X.isHermitian.eq, Y.isHermitian.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im h1
  simp only [Complex.conj_im] at him; linarith

theorem complexTraceInner_self_eq_sum (X : ComplexCartanTangent N) :
    (Matrix.trace (X.mat * X.mat)).re =
      ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (X.mat i j) := by
  rw [complexTrace_eq_sum]; simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

/-- Real Frobenius trace inner product core on `ComplexCartanTangent N`
(`\label{def:br-ccs-cartan}`). -/
@[instance_reducible, expose]
def complexCartanCore : InnerProductSpace.Core ℝ (ComplexCartanTangent N) where
  inner X Y := (Matrix.trace (X.mat * Y.mat)).re
  conj_inner_symm X Y := by
    change (Matrix.trace (Y.mat * X.mat)).re = _; rw [Matrix.trace_mul_comm Y.mat X.mat]
  re_inner_nonneg X := by
    change 0 ≤ (Matrix.trace (X.mat * X.mat)).re; rw [complexTraceInner_self_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  add_left X Y Z := by
    change (Matrix.trace ((X.mat + Y.mat) * Z.mat)).re = _
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  smul_left X Y r := by
    change (Matrix.trace (((r : ℂ) • X.mat) * Y.mat)).re =
      (starRingEnd ℝ) r * (Matrix.trace (X.mat * Y.mat)).re
    simp [Matrix.trace_smul]
  definite X hX := by
    change (Matrix.trace (X.mat * X.mat)).re = 0 at hX
    rw [complexTraceInner_self_eq_sum] at hX; ext i j
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hX i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Complex.normSq_nonneg _).mp hrow j (Finset.mem_univ j))

instance instNormedAddCommGroupComplexCartanTangent :
    NormedAddCommGroup (ComplexCartanTangent N) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (ComplexCartanTangent N) _ _ _
    (complexCartanCore N)

instance instInnerProductSpaceComplexCartanTangent :
    InnerProductSpace ℝ (ComplexCartanTangent N) :=
  InnerProductSpace.ofCore (complexCartanCore N).toCore

/-- Real-linear embedding of `ComplexCartanTangent N` into `Matrix (Fin N) (Fin N) ℂ`. -/
@[expose] def ComplexCartanTangent.toMatrixLinearMap :
    ComplexCartanTangent N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := ComplexCartanTangent.mat
  map_add' _ _ := rfl
  map_smul' r X := by change (r : ℂ) • X.mat = r • X.mat; ext i j; simp [Complex.real_smul]

@[simp]
theorem ComplexCartanTangent.toMatrixLinearMap_apply (X : ComplexCartanTangent N) :
    ComplexCartanTangent.toMatrixLinearMap N X = X.mat := rfl

instance instFiniteDimensionalComplexCartanTangent :
    FiniteDimensional ℝ (ComplexCartanTangent N) :=
  Module.Finite.of_injective (ComplexCartanTangent.toMatrixLinearMap N) fun _ _ h ↦
    ComplexCartanTangent.ext h

@[simp]
theorem complexCartan_inner_eq (X Y : ComplexCartanTangent N) :
    inner ℝ X Y = (Matrix.trace (X.mat * Y.mat)).re := rfl

end CartanSpaceInstances

/-! ### 2. Symmetric-Space Curvature Tensor $R(X, Y)Z = -[[X, Y], Z]$ -/

/-- Symmetric-space curvature tensor `R(X, Y)Z = -[[X, Y], Z]` on
$\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$ (`\label{def:br-ccs-curvature}`). -/
@[expose] def realCurvature {N : ℕ} (X Y Z : RealCartanTangent N) : RealCartanTangent N where
  mat := -matBracket (matBracket X.mat Y.mat) Z.mat
  isSymm := by
    change (-matBracket (matBracket X.mat Y.mat) Z.mat)ᵀ = _
    rw [Matrix.transpose_neg, transpose_matBracket, transpose_matBracket, X.isSymm.eq,
      Y.isSymm.eq, Z.isSymm.eq, matBracket_neg_left, neg_neg]
  trace_zero := by rw [Matrix.trace_neg, trace_matBracket, neg_zero]

/-- Linear curvature endomorphism `Z ↦ R(X, Y)Z` on `RealCartanTangent N`
(`\label{def:br-ccs-curvature}`). -/
@[expose] def realCurvatureLin {N : ℕ} (X Y : RealCartanTangent N) :
    RealCartanTangent N →ₗ[ℝ] RealCartanTangent N where
  toFun := realCurvature X Y
  map_add' Z₁ Z₂ := RealCartanTangent.ext (by
    change -matBracket (matBracket X.mat Y.mat) (Z₁.mat + Z₂.mat) =
      -matBracket (matBracket X.mat Y.mat) Z₁.mat + -matBracket (matBracket X.mat Y.mat) Z₂.mat
    simp only [matBracket, Matrix.mul_add, Matrix.add_mul]; abel)
  map_smul' r Z := RealCartanTangent.ext (by
    change -matBracket (matBracket X.mat Y.mat) (r • Z.mat) =
      r • (-matBracket (matBracket X.mat Y.mat) Z.mat)
    simp [matBracket, smul_sub])

/-- Symmetric-space curvature tensor `R(X, Y)Z = -[[X, Y], Z]` on
$\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$ (`\label{def:br-ccs-curvature}`). -/
@[expose] def complexCurvature {N : ℕ} (X Y Z : ComplexCartanTangent N) :
    ComplexCartanTangent N where
  mat := -matBracket (matBracket X.mat Y.mat) Z.mat
  isHermitian := by
    change (-matBracket (matBracket X.mat Y.mat) Z.mat)ᴴ = _
    rw [Matrix.conjTranspose_neg, conjTranspose_matBracket, conjTranspose_matBracket,
      X.isHermitian.eq, Y.isHermitian.eq, Z.isHermitian.eq, matBracket_neg_left, neg_neg]
  trace_zero := by rw [Matrix.trace_neg, trace_matBracket, neg_zero]

/-- Real-linear curvature endomorphism `Z ↦ R(X, Y)Z` on `ComplexCartanTangent N`
(`\label{def:br-ccs-curvature}`). -/
@[expose] def complexCurvatureLin {N : ℕ} (X Y : ComplexCartanTangent N) :
    ComplexCartanTangent N →ₗ[ℝ] ComplexCartanTangent N where
  toFun := complexCurvature X Y
  map_add' Z₁ Z₂ := ComplexCartanTangent.ext (by
    change -matBracket (matBracket X.mat Y.mat) (Z₁.mat + Z₂.mat) =
      -matBracket (matBracket X.mat Y.mat) Z₁.mat + -matBracket (matBracket X.mat Y.mat) Z₂.mat
    simp only [matBracket, Matrix.mul_add, Matrix.add_mul]; abel)
  map_smul' r Z := ComplexCartanTangent.ext (by
    change -matBracket (matBracket X.mat Y.mat) ((r : ℂ) • Z.mat) =
      (r : ℂ) • (-matBracket (matBracket X.mat Y.mat) Z.mat)
    simp [matBracket, smul_sub])

theorem realCurvature_inner_eq {N : ℕ} (X Y Z W : RealCartanTangent N) :
    inner ℝ (realCurvature X Y Z) W =
      -Matrix.trace (matBracket X.mat Y.mat * matBracket Z.mat W.mat) := by
  rw [realCartan_inner_eq]
  change Matrix.trace ((-matBracket (matBracket X.mat Y.mat) Z.mat) * W.mat) = _
  rw [Matrix.neg_mul, Matrix.trace_neg, trace_matBracket_mul]

theorem complexCurvature_inner_eq {N : ℕ} (X Y Z W : ComplexCartanTangent N) :
    inner ℝ (complexCurvature X Y Z) W =
      -(Matrix.trace (matBracket X.mat Y.mat * matBracket Z.mat W.mat)).re := by
  rw [complexCartan_inner_eq]
  change (Matrix.trace ((-matBracket (matBracket X.mat Y.mat) Z.mat) * W.mat)).re = _
  rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, trace_matBracket_mul]

/-- **Non-positive sectional curvature** of $\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$
(`\label{prop:br-ccs-curv-symm}`). -/
theorem realCurvature_sectional_nonpos {N : ℕ} (X Y : RealCartanTangent N) :
    inner ℝ (realCurvature X Y Y) X =
      -∑ i : Fin N, ∑ j : Fin N, (matBracket X.mat Y.mat i j) ^ 2 ∧
      inner ℝ (realCurvature X Y Y) X ≤ 0 := by
  have hskew : (matBracket X.mat Y.mat)ᵀ = -matBracket X.mat Y.mat := by
    rw [transpose_matBracket, X.isSymm.eq, Y.isSymm.eq]
  have heq : inner ℝ (realCurvature X Y Y) X =
      -∑ i : Fin N, ∑ j : Fin N, (matBracket X.mat Y.mat i j) ^ 2 := by
    rw [realCurvature_inner_eq, matBracket_antisymm Y.mat X.mat, Matrix.mul_neg,
      Matrix.trace_neg, neg_neg]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : matBracket X.mat Y.mat j i = -matBracket X.mat Y.mat i j := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hskew i) j
    rw [hji]; ring
  exact ⟨heq, heq ▸ neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩

/-- **Non-positive sectional curvature** of $\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$
(`\label{prop:br-ccs-curv-symm}`). -/
theorem complexCurvature_sectional_nonpos {N : ℕ} (X Y : ComplexCartanTangent N) :
    inner ℝ (complexCurvature X Y Y) X =
      -∑ i : Fin N, ∑ j : Fin N, Complex.normSq (matBracket X.mat Y.mat i j) ∧
      inner ℝ (complexCurvature X Y Y) X ≤ 0 := by
  have hskew : (matBracket X.mat Y.mat)ᴴ = -matBracket X.mat Y.mat := by
    rw [conjTranspose_matBracket, X.isHermitian.eq, Y.isHermitian.eq]
  have heq : inner ℝ (complexCurvature X Y Y) X =
      -∑ i : Fin N, ∑ j : Fin N, Complex.normSq (matBracket X.mat Y.mat i j) := by
    rw [complexCurvature_inner_eq, matBracket_antisymm Y.mat X.mat, Matrix.mul_neg,
      Matrix.trace_neg, Complex.neg_re, neg_neg]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : matBracket X.mat Y.mat j i = -conj (matBracket X.mat Y.mat i j) := by
      have h := congrFun (congrFun hskew i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h
      simpa using congrArg conj h
    rw [hji, mul_neg, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re]
  exact ⟨heq, heq ▸ neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩

/-! ### 3. Alternating Forms, Frobenius Inner Products, and Curvature Derivation -/

section AlternatingInner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem altMap_sum_apply {ι : Type*} (s : Finset ι) {q : ℕ}
    (f : ι → AlternatingMap ℝ V ℝ (Fin q)) (v : Fin q → V) :
    (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a + ∑ x ∈ t, f x) v = _; rw [← ih]; rfl

/-- Natural derivation action `(D · α)(v₁, …, v_q) = -∑_r α(v₁, …, D v_r, …, v_q)`
(`\label{def:br-ccs-deriv}`). -/
@[expose] def altMapDeriv (q : ℕ) (D : V →ₗ[ℝ] V) (α : AlternatingMap ℝ V ℝ (Fin q)) :
    AlternatingMap ℝ V ℝ (Fin q) where
  toFun v := -∑ r : Fin q, α (Function.update v r (D (v r)))
  map_update_add' := @fun inst v i x y ↦ by
    obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r = i
    · subst hr
      rw [Function.update_self, Function.update_self, Function.update_self, Function.update_idem,
        Function.update_idem, Function.update_idem, map_add, AlternatingMap.map_update_add, neg_add]
    · have hu : ∀ z : V, Function.update (Function.update v i z) r
          (D (Function.update v i z r)) = Function.update (Function.update v r (D (v r))) i z :=
        fun z ↦ by rw [Function.update_of_ne hr, Function.update_comm (Ne.symm hr)]
      rw [hu (x + y), hu x, hu y, AlternatingMap.map_update_add, neg_add]
  map_update_smul' := @fun inst v i c x ↦ by
    obtain rfl : inst = instDecidableEqFin q := Subsingleton.elim _ _
    simp only [RingHom.id_apply, smul_eq_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r = i
    · subst hr
      rw [Function.update_self, Function.update_self, Function.update_idem, Function.update_idem,
        map_smul, AlternatingMap.map_update_smul, smul_eq_mul]
    · have hu : ∀ z : V, Function.update (Function.update v i z) r
          (D (Function.update v i z r)) = Function.update (Function.update v r (D (v r))) i z :=
        fun z ↦ by rw [Function.update_of_ne hr, Function.update_comm (Ne.symm hr)]
      rw [hu (c • x), hu x, AlternatingMap.map_update_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j hv hij := by
    rw [neg_eq_zero]
    have hsplit : ∑ r : Fin q, α (Function.update v r (D (v r))) =
        α (Function.update v i (D (v i))) + α (Function.update v j (D (v j))) +
        ∑ r ∈ (Finset.univ.erase i).erase j, α (Function.update v r (D (v r))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; ring
    rw [hsplit]
    have hrest :
        ∑ r ∈ (Finset.univ.erase i).erase j, α (Function.update v r (D (v r))) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      exact α.map_eq_zero_of_eq _ (i := i) (j := j)
        (by rw [Function.update_of_ne hri.symm, Function.update_of_ne hrj.symm, hv]) hij
    rw [hrest, add_zero, hv]
    have hswap : Function.update v j (D (v j)) =
        (Function.update v i (D (v j))) ∘ Equiv.swap i j := by
      ext k; simp only [Function.comp_apply]
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left, Function.update_of_ne hij,
          Function.update_of_ne hij.symm, hv]
      · by_cases hkj : k = j
        · subst hkj; rw [Equiv.swap_apply_right, Function.update_self, Function.update_self]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Function.update_of_ne hkj,
            Function.update_of_ne hki]
    rw [hswap, AlternatingMap.map_perm, Equiv.Perm.sign_swap hij, Units.smul_def]; simp

theorem altMapDeriv_apply (q : ℕ) (D : V →ₗ[ℝ] V) (α : AlternatingMap ℝ V ℝ (Fin q))
    (v : Fin q → V) :
    altMapDeriv q D α v = -∑ r : Fin q, α (Function.update v r (D (v r))) := rfl

end AlternatingInner

section AlternatingFrobenius

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Canonical Frobenius inner product on `AlternatingMap ℝ V ℝ (Fin q)`
(`\label{def:br-ccs-alt-inner}`). -/
@[expose] def altFormInner (q : ℕ) (α β : AlternatingMap ℝ V ℝ (Fin q)) : ℝ :=
  ∑ J : Fin q → Fin (Module.finrank ℝ V),
    α (stdOrthonormalBasis ℝ V ∘ J) * β (stdOrthonormalBasis ℝ V ∘ J)

/-- Squared norm on `AlternatingMap ℝ V ℝ (Fin q)` (`\label{def:br-ccs-alt-inner}`). -/
@[expose] def altFormNormSq (q : ℕ) (α : AlternatingMap ℝ V ℝ (Fin q)) : ℝ :=
  altFormInner V q α α

/-- Canonical inner product on `V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)`
(`\label{def:br-ccs-alt-inner}`). -/
@[expose] def covFormInner (q : ℕ) (ξ η : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V),
    altFormInner V q (ξ (stdOrthonormalBasis ℝ V i)) (η (stdOrthonormalBasis ℝ V i))

/-- Squared norm on `V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)`
(`\label{def:br-ccs-alt-inner}`). -/
@[expose] def covFormNormSq (q : ℕ) (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) : ℝ :=
  covFormInner V q ξ ξ

variable {V}

theorem altFormInner_eq_sum (q : ℕ) (α β : AlternatingMap ℝ V ℝ (Fin q)) :
    altFormInner V q α β = ∑ J : Fin q → Fin (Module.finrank ℝ V),
      α (stdOrthonormalBasis ℝ V ∘ J) * β (stdOrthonormalBasis ℝ V ∘ J) := rfl

theorem altFormNormSq_eq_sum (q : ℕ) (α : AlternatingMap ℝ V ℝ (Fin q)) :
    altFormNormSq V q α = ∑ J : Fin q → Fin (Module.finrank ℝ V),
      α (stdOrthonormalBasis ℝ V ∘ J) * α (stdOrthonormalBasis ℝ V ∘ J) := rfl

theorem covFormInner_eq_sum (q : ℕ) (ξ η : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    covFormInner V q ξ η = ∑ i : Fin (Module.finrank ℝ V),
      altFormInner V q (ξ (stdOrthonormalBasis ℝ V i)) (η (stdOrthonormalBasis ℝ V i)) := rfl

theorem covFormNormSq_eq_sum (q : ℕ) (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    covFormNormSq V q ξ = ∑ i : Fin (Module.finrank ℝ V),
      altFormNormSq V q (ξ (stdOrthonormalBasis ℝ V i)) := rfl

@[simp]
theorem altFormInner_zero_left (q : ℕ) (β : AlternatingMap ℝ V ℝ (Fin q)) :
    altFormInner V q 0 β = 0 := by
  simp [altFormInner]

@[simp]
theorem altFormNormSq_zero (q : ℕ) : altFormNormSq V q 0 = 0 := by
  simp [altFormNormSq]

@[simp]
theorem covFormNormSq_zero (q : ℕ) : covFormNormSq V q 0 = 0 := by
  simp [covFormNormSq, covFormInner]

theorem altFormNormSq_nonneg (q : ℕ) (α : AlternatingMap ℝ V ℝ (Fin q)) :
    0 ≤ altFormNormSq V q α :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem covFormNormSq_nonneg (q : ℕ) (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    0 ≤ covFormNormSq V q ξ := by
  unfold covFormNormSq covFormInner
  exact Finset.sum_nonneg fun i _ ↦ altFormNormSq_nonneg q (ξ (stdOrthonormalBasis ℝ V i))

theorem altFormNormSq_eq_zero_iff (q : ℕ) (α : AlternatingMap ℝ V ℝ (Fin q)) :
    altFormNormSq V q α = 0 ↔ α = 0 := by
  constructor
  · intro h0
    have hb : ∀ J : Fin q → Fin (Module.finrank ℝ V),
        α (stdOrthonormalBasis ℝ V ∘ J) = 0 :=
      fun J ↦ mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_self_nonneg _).mp h0 J (Finset.mem_univ J))
    ext v
    have hfun : v = fun k ↦
        ∑ i ∈ Finset.univ,
          inner ℝ (stdOrthonormalBasis ℝ V i) (v k) • stdOrthonormalBasis ℝ V i :=
      funext fun k ↦ ((stdOrthonormalBasis ℝ V).sum_repr' (v k)).symm
    change α.toMultilinearMap v = 0
    rw [hfun, α.toMultilinearMap.map_sum_finset]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    change α (fun k ↦ inner ℝ (stdOrthonormalBasis ℝ V (J k)) (v k) •
      stdOrthonormalBasis ℝ V (J k)) = 0
    rw [AlternatingMap.map_smul_univ]; exact smul_eq_zero_of_right _ (hb J)
  · rintro rfl; simp [altFormNormSq, altFormInner]

theorem covFormNormSq_eq_zero_iff (q : ℕ) (ξ : V →ₗ[ℝ] AlternatingMap ℝ V ℝ (Fin q)) :
    covFormNormSq V q ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    have hsum : ∑ i : Fin (Module.finrank ℝ V),
        altFormNormSq V q (ξ (stdOrthonormalBasis ℝ V i)) = 0 := h0
    have hbi : ∀ i, ξ (stdOrthonormalBasis ℝ V i) = 0 := fun i ↦
      (altFormNormSq_eq_zero_iff q _).mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        altFormNormSq_nonneg q (ξ (stdOrthonormalBasis ℝ V j))).mp hsum i (Finset.mem_univ i))
    ext X v
    rw [← (stdOrthonormalBasis ℝ V).sum_repr' X, map_sum, altMap_sum_apply]; simp [hbi]
  · rintro rfl; simp [covFormNormSq, covFormInner, altFormInner]

end AlternatingFrobenius

/-! ### 4. Exact Ricci Eigenvalues and Matsushima Bracket-Trace Constants -/

section RealRicciAndTrace

variable {N : ℕ}

private def realCartanProj (N : ℕ) (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ) :
    RealCartanTangent N where
  mat := (1 / 2 : ℝ) • (A + Aᵀ) - (A.trace / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ)
  isSymm := by
    change ((1 / 2 : ℝ) • (A + Aᵀ) -
      (A.trace / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ))ᵀ = _
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, Matrix.transpose_one, add_comm]
  trace_zero := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    field_simp [hN0]; ring

private lemma realCartanProj_inner (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (X : RealCartanTangent N) :
    inner ℝ (realCartanProj N hN A) X = Matrix.trace (Aᵀ * X.mat) := by
  rw [realCartan_inner_eq]
  change Matrix.trace (((1 / 2 : ℝ) • (A + Aᵀ) - (A.trace / (N : ℝ)) • 1) * X.mat) = _
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, X.trace_zero, smul_zero, sub_zero, Matrix.add_mul,
    Matrix.trace_add, smul_eq_mul]
  have hsym : Matrix.trace (A * X.mat) = Matrix.trace (Aᵀ * X.mat) := by
    rw [← Matrix.trace_transpose (A * X.mat), Matrix.transpose_mul, X.isSymm.eq]
    exact Matrix.trace_mul_comm X.mat Aᵀ
  rw [hsym]; ring

private lemma realBasis_trace_adjoint (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hTr : A.trace = 0) :
    ∑ k : Fin (Module.finrank ℝ (RealCartanTangent N)),
      Matrix.trace ((matBracket A (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat)ᵀ *
        matBracket A (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat) =
      ((N : ℝ) + 1) * Matrix.trace (Aᵀ * A) - Matrix.trace (A * A) := by
  let b := stdOrthonormalBasis ℝ (RealCartanTangent N)
  let L : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun Z ↦ matBracket Aᵀ (matBracket A Z)
  let E : Fin N → Fin N → Matrix (Fin N) (Fin N) ℝ := fun p q ↦ Matrix.single p q 1
  have hadj : ∀ Z : Matrix (Fin N) (Fin N) ℝ,
      Matrix.trace ((matBracket A Z)ᵀ * matBracket A Z) = Matrix.trace (Zᵀ * L Z) :=
    fun Z ↦ by
      have h1 : (matBracket A Z)ᵀ = Zᵀ * Aᵀ - Aᵀ * Zᵀ := by
        simp [matBracket, Matrix.transpose_mul]
      have h2 : Matrix.trace (Aᵀ * Zᵀ * matBracket A Z) =
          Matrix.trace (Zᵀ * (matBracket A Z * Aᵀ)) := by
        rw [Matrix.trace_mul_comm (Aᵀ * Zᵀ), ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (matBracket A Z * Aᵀ)]
      rw [h1, Matrix.sub_mul, Matrix.trace_sub, h2, Matrix.mul_assoc]
      simp [L, matBracket, Matrix.mul_sub, Matrix.trace_sub]
  have hL_sum : ∀ k, L (b k).mat = ∑ p, ∑ q, (b k).mat p q • L (E p q) := fun k ↦ by
    have hb : (b k).mat = ∑ p, ∑ q, (b k).mat p q • E p q := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      exact (sum_ite_pair r s fun p q ↦ (b k).mat p q).symm
    conv_lhs => rw [hb]
    simp only [L, matBracket, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_sub_distrib, ← smul_sub]
  have hE_in : ∀ (p q : Fin N) (X : RealCartanTangent N),
      inner ℝ (realCartanProj N hN (E p q)) X = X.mat p q := fun p q X ↦ by
    rw [realCartanProj_inner hN]
    simp only [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.single_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]; exact sum_ite_pair' p q fun r s ↦ X.mat r s
  have hstep1 :
      ∑ k, Matrix.trace ((matBracket A (b k).mat)ᵀ * matBracket A (b k).mat) =
        ∑ p, ∑ q, (1 / 2 : ℝ) * (L (E p q) p q + L (E p q) q p) := by
    have hterm : ∀ k, Matrix.trace ((matBracket A (b k).mat)ᵀ * matBracket A (b k).mat) =
        ∑ p, ∑ q, inner ℝ (realCartanProj N hN (E p q)) (b k) *
          inner ℝ (b k) (realCartanProj N hN (L (E p q))) := fun k ↦ by
      rw [hadj, hL_sum k, (b k).isSymm.eq, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hin : Matrix.trace ((b k).mat * L (E p q)) =
          inner ℝ (b k) (realCartanProj N hN (L (E p q))) := by
        rw [real_inner_comm, realCartanProj_inner hN,
          ← Matrix.trace_transpose ((L (E p q))ᵀ * (b k).mat), Matrix.transpose_mul,
          Matrix.transpose_transpose, (b k).isSymm.eq]
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hE_in p q (b k), hin]
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [b.sum_inner_mul_inner, hE_in p q]
    change ((1 / 2 : ℝ) • (L (E p q) + (L (E p q))ᵀ) -
      ((L (E p q)).trace / (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ)) p q = _
    rw [show (L (E p q)).trace = 0 from trace_matBracket Aᵀ (matBracket A (E p q))]
    simp [zero_div]; ring
  rw [hstep1]
  have hL_ent : ∀ p q r s : Fin N, L (E p q) r s =
      (if q = s then (Aᵀ * A) r p else 0) - Aᵀ r p * A q s - A r p * Aᵀ q s +
        (if r = p then (A * Aᵀ) q s else 0) := fun p q r s ↦ by
    have he : ∀ M₁ M₂ : Matrix (Fin N) (Fin N) ℝ,
        (M₁ * E p q * M₂) r s = M₁ r p * M₂ q s := fun M₁ M₂ ↦ by
      simp only [E, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul, mul_one,
        mul_zero, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hl : ∀ M : Matrix (Fin N) (Fin N) ℝ, (M * E p q) r s = if q = s then M r p else 0 :=
      fun M ↦ by simp only [E, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
        ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hr : ∀ M : Matrix (Fin N) (Fin N) ℝ, (E p q * M) r s = if r = p then M q s else 0 :=
      fun M ↦ by
        by_cases hrp : r = p
        · subst hrp; simp [E, Matrix.mul_apply, Matrix.single_apply]
        · simp [E, Matrix.mul_apply, hrp, Ne.symm hrp]
    have hL : L (E p q) =
        (Aᵀ * A) * E p q - Aᵀ * E p q * A - A * E p q * Aᵀ + E p q * (A * Aᵀ) := by
      simp only [L, matBracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hL, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, hl, he, he, hr]
  simp_rw [hL_ent, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdiag : ∑ p : Fin N, ∑ q : Fin N, (Aᵀ * A) p p =
      (N : ℝ) * Matrix.trace (Aᵀ * A) := by
    simp [Matrix.trace, Matrix.diag_apply, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hdiag2 : ∑ p : Fin N, ∑ q : Fin N, (A * Aᵀ) q q =
      (N : ℝ) * Matrix.trace (Aᵀ * A) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    exact congrArg ((N : ℝ) * ·) (Matrix.trace_mul_comm A Aᵀ)
  have htr0 : ∑ p : Fin N, ∑ q : Fin N, Aᵀ p p * A q q = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change Aᵀ.trace * A.trace = 0; rw [hTr, mul_zero]
  have htr0' : ∑ p : Fin N, ∑ q : Fin N, A p p * Aᵀ q q = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change A.trace * Aᵀ.trace = 0; rw [hTr, zero_mul]
  have hq1 : ∑ p : Fin N, ∑ q : Fin N, (if q = p then (Aᵀ * A) q p else 0) =
      Matrix.trace (Aᵀ * A) := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  have hq2 : ∑ p : Fin N, ∑ q : Fin N, (if q = p then (A * Aᵀ) q p else 0) =
      Matrix.trace (Aᵀ * A) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; exact Matrix.trace_mul_comm A Aᵀ
  have hq3 : ∑ p : Fin N, ∑ q : Fin N, Aᵀ q p * A q p = Matrix.trace (A * A) := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hq4 : ∑ p : Fin N, ∑ q : Fin N, A q p * Aᵀ q p = Matrix.trace (A * A) := by
    simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  simp only [ite_true, hdiag, hdiag2, htr0, htr0', hq1, hq2, hq3, hq4]; ring

/-- **Exact Ricci eigenvalue** on $\mathrm{SL}_N(\mathbb{R})/\mathrm{SO}(N)$:
$\mathrm{Ric}(X, X) = -N \|X\|^2$ (`\label{thm:br-ccs-ricci}`). -/
theorem realRicci_eq (N : ℕ) (X : RealCartanTangent N) :
    ∑ k : Fin (Module.finrank ℝ (RealCartanTangent N)),
      inner ℝ (realCurvature (stdOrthonormalBasis ℝ (RealCartanTangent N) k) X X)
        (stdOrthonormalBasis ℝ (RealCartanTangent N) k) =
      -(N : ℝ) * inner ℝ X X := by
  by_cases hN : N = 0
  · subst hN; have hX : X = 0 := RealCartanTangent.ext (by ext i; exact Fin.elim0 i)
    subst hX; simp [realCurvature, matBracket]
  · have hterm : ∀ k,
        inner ℝ (realCurvature (stdOrthonormalBasis ℝ (RealCartanTangent N) k) X X)
          (stdOrthonormalBasis ℝ (RealCartanTangent N) k) =
        -Matrix.trace ((matBracket X.mat (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat)ᵀ *
          matBracket X.mat (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat) := fun k ↦ by
      rw [realCurvature_inner_eq]
      have hskew : (matBracket X.mat (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat)ᵀ =
          -matBracket X.mat (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat := by
        rw [transpose_matBracket, X.isSymm.eq,
          (stdOrthonormalBasis ℝ (RealCartanTangent N) k).isSymm.eq]
      rw [hskew, Matrix.neg_mul, Matrix.trace_neg, neg_neg,
        matBracket_antisymm (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat X.mat,
        Matrix.neg_mul, Matrix.trace_neg, neg_neg]
    simp_rw [hterm, Finset.sum_neg_distrib]
    rw [realBasis_trace_adjoint (Nat.pos_of_ne_zero hN) X.mat X.trace_zero, X.isSymm.eq,
      realCartan_inner_eq]; ring

/-- **Exact Matsushima bracket-trace constant** $\lambda_{\mathfrak{k}}^{\mathbb{R}} = N + 2$ on
$\mathfrak{so}(N)$ (`\label{thm:br-ccs-ricci}`). -/
theorem realCompactTrace_eq (N : ℕ) (U : Matrix (Fin N) (Fin N) ℝ) (hU : Uᵀ = -U) :
    ∑ k : Fin (Module.finrank ℝ (RealCartanTangent N)),
      Matrix.trace ((matBracket U (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat)ᵀ *
        matBracket U (stdOrthonormalBasis ℝ (RealCartanTangent N) k).mat) =
      ((N : ℝ) + 2) * Matrix.trace (Uᵀ * U) := by
  by_cases hN : N = 0
  · subst hN; simp [Matrix.trace]
  · have htr : U.trace = 0 := by
      have h1 := congrArg Matrix.trace hU; rw [Matrix.trace_transpose, Matrix.trace_neg] at h1
      linarith
    rw [realBasis_trace_adjoint (Nat.pos_of_ne_zero hN) U htr]
    have hUU : Matrix.trace (U * U) = -Matrix.trace (Uᵀ * U) := by
      rw [hU, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
    rw [hUU]; ring

end RealRicciAndTrace

section ComplexRicciAndTrace

variable {N : ℕ}

private def complexCartanProj (N : ℕ) (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) :
    ComplexCartanTangent N where
  mat := ((1 / 2 : ℝ) : ℂ) • (A + Aᴴ) -
    (((A.trace.re / (N : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  isHermitian := by
    change (((1 / 2 : ℝ) : ℂ) • (A + Aᴴ) -
      (((A.trace.re / (N : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ = _
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, add_comm]
  trace_zero := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
      Complex.star_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul, Complex.add_conj]
    push_cast; field_simp [hN0]; ring

private lemma complexCartanProj_inner (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ)
    (X : ComplexCartanTangent N) :
    inner ℝ (complexCartanProj N hN A) X = (Matrix.trace (Aᴴ * X.mat)).re := by
  rw [complexCartan_inner_eq]
  change (Matrix.trace ((((1 / 2 : ℝ) : ℂ) • (A + Aᴴ) -
    (((A.trace.re / (N : ℝ)) : ℝ) : ℂ) • 1) * X.mat)).re = _
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, X.trace_zero, smul_zero, sub_zero, Matrix.add_mul,
    Matrix.trace_add, smul_eq_mul]
  have hsym : (Matrix.trace (A * X.mat)).re = (Matrix.trace (Aᴴ * X.mat)).re := by
    have h1 : Matrix.trace ((A * X.mat)ᴴ) = conj (Matrix.trace (A * X.mat)) := by
      rw [Matrix.trace_conjTranspose, Complex.star_def]
    rw [Matrix.conjTranspose_mul, X.isHermitian.eq, Matrix.trace_mul_comm X.mat Aᴴ] at h1
    simpa using (congrArg Complex.re h1).symm
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, hsym]; ring

private lemma complexBasis_trace_adjoint (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ)
    (hTr : A.trace = 0) :
    ∑ k : Fin (Module.finrank ℝ (ComplexCartanTangent N)),
      (Matrix.trace ((matBracket A (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)ᴴ *
        matBracket A (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)).re =
      2 * (N : ℝ) * (Matrix.trace (Aᴴ * A)).re := by
  let b := stdOrthonormalBasis ℝ (ComplexCartanTangent N)
  let L : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
    fun Z ↦ matBracket Aᴴ (matBracket A Z)
  let E : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ := fun p q ↦ Matrix.single p q 1
  let iE : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ := fun p q ↦ Complex.I • E p q
  have hE_H : ∀ p q : Fin N, (E p q)ᴴ = E q p := fun p q ↦ by
    ext i j; simp only [E, Matrix.conjTranspose_apply, Matrix.single_apply, Complex.star_def]
    by_cases h : p = j ∧ q = i
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬(q = i ∧ p = j) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩; simp [h, h']
  have hadj : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      Matrix.trace ((matBracket A Z)ᴴ * matBracket A Z) = Matrix.trace (Zᴴ * L Z) :=
    fun Z ↦ by
      have h1 : (matBracket A Z)ᴴ = Zᴴ * Aᴴ - Aᴴ * Zᴴ := by
        simp [matBracket, Matrix.conjTranspose_mul]
      have h2 : Matrix.trace (Aᴴ * Zᴴ * matBracket A Z) =
          Matrix.trace (Zᴴ * (matBracket A Z * Aᴴ)) := by
        rw [Matrix.trace_mul_comm (Aᴴ * Zᴴ), ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (matBracket A Z * Aᴴ)]
      rw [h1, Matrix.sub_mul, Matrix.trace_sub, h2, Matrix.mul_assoc]
      simp [L, matBracket, Matrix.mul_sub, Matrix.trace_sub]
  have hL_sum : ∀ k, L (b k).mat = ∑ p, ∑ q,
      ((((b k).mat p q).re : ℂ) • L (E p q) +
        (((b k).mat p q).im : ℂ) • L (iE p q)) := fun k ↦ by
    have hb : (b k).mat = ∑ p, ∑ q,
        ((((b k).mat p q).re : ℂ) • E p q + (((b k).mat p q).im : ℂ) • iE p q) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, iE, E,
        Matrix.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
      rw [sum_ite_pair r s fun p q ↦ (((b k).mat p q).re : ℂ),
        sum_ite_pair r s fun p q ↦ (((b k).mat p q).im : ℂ) * Complex.I, Complex.re_add_im]
    conv_lhs => rw [hb]
    simp only [L, matBracket, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib, add_sub_add_comm, ← smul_sub]
  have hE_tr : ∀ (p q : Fin N) (X : Matrix (Fin N) (Fin N) ℂ),
      Matrix.trace ((E p q)ᴴ * X) = X p q := fun p q X ↦ by
    rw [hE_H]
    simp only [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
      ite_mul, one_mul, zero_mul]
    exact sum_ite_pair' q p fun i x ↦ X x i
  have hE_in : ∀ (p q : Fin N) (X : ComplexCartanTangent N),
      inner ℝ (complexCartanProj N hN (E p q)) X = (X.mat p q).re := fun p q X ↦ by
    rw [complexCartanProj_inner hN, hE_tr]
  have hiE_in : ∀ (p q : Fin N) (X : ComplexCartanTangent N),
      inner ℝ (complexCartanProj N hN (iE p q)) X = (X.mat p q).im := fun p q X ↦ by
    rw [complexCartanProj_inner hN]
    have htr : Matrix.trace ((iE p q)ᴴ * X.mat) = (-Complex.I) * X.mat p q := by
      simp only [iE, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hE_tr]
    rw [htr]; simp [Complex.mul_re]
  have hstep1 :
      ∑ k, (Matrix.trace ((matBracket A (b k).mat)ᴴ * matBracket A (b k).mat)).re =
        ∑ p, ∑ q, (L (E p q) p q).re := by
    have hterm : ∀ k, (Matrix.trace ((matBracket A (b k).mat)ᴴ * matBracket A (b k).mat)).re =
        ∑ p, ∑ q, (inner ℝ (complexCartanProj N hN (E p q)) (b k) *
            inner ℝ (b k) (complexCartanProj N hN (L (E p q))) +
          inner ℝ (complexCartanProj N hN (iE p q)) (b k) *
            inner ℝ (b k) (complexCartanProj N hN (L (iE p q)))) := fun k ↦ by
      rw [hadj, hL_sum k, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hre_adj : ∀ M : Matrix (Fin N) (Fin N) ℂ,
          (Matrix.trace ((b k).matᴴ * M)).re =
            inner ℝ (b k) (complexCartanProj N hN M) := fun M ↦ by
        rw [real_inner_comm, complexCartanProj_inner hN]
        have h1 := congrArg Complex.re (Matrix.trace_conjTranspose ((b k).matᴴ * M))
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Complex.star_def, Complex.conj_re] at h1
        exact h1.symm
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.mul_re,
        Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← hE_in p q (b k), ← hiE_in p q (b k), hre_adj]
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_add_distrib, b.sum_inner_mul_inner, b.sum_inner_mul_inner, hE_in p q, hiE_in p q]
    have hLi : L (iE p q) = Complex.I • L (E p q) := by
      simp only [L, iE, matBracket, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    have htr1 : (L (E p q)).trace = 0 := trace_matBracket Aᴴ (matBracket A (E p q))
    have htr2 : (L (iE p q)).trace = 0 := trace_matBracket Aᴴ (matBracket A (iE p q))
    change ((((1 / 2 : ℝ) : ℂ) • (L (E p q) + (L (E p q))ᴴ) -
      ((((L (E p q)).trace.re / (N : ℝ)) : ℝ) : ℂ) • 1) p q).re +
      ((((1 / 2 : ℝ) : ℂ) • (L (iE p q) + (L (iE p q))ᴴ) -
      ((((L (iE p q)).trace.re / (N : ℝ)) : ℝ) : ℂ) • 1) p q).im = (L (E p q) p q).re
    rw [htr1, htr2, hLi]
    simp only [Complex.zero_re, zero_div, Complex.ofReal_zero, zero_smul, sub_zero,
      Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_I, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hstep1]
  have hL_ent : ∀ p q : Fin N, L (E p q) p q =
      (Aᴴ * A) p p - Aᴴ p p * A q q - A p p * Aᴴ q q + (A * Aᴴ) q q := fun p q ↦ by
    have hL : L (E p q) =
        (Aᴴ * A) * E p q - Aᴴ * E p q * A - A * E p q * Aᴴ + E p q * (A * Aᴴ) := by
      simp only [L, matBracket, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    have he : ∀ M₁ M₂ : Matrix (Fin N) (Fin N) ℂ,
        (M₁ * E p q * M₂) p q = M₁ p p * M₂ q q := fun M₁ M₂ ↦ by
      simp only [E, Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul, mul_one,
        mul_zero, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hl : ∀ M : Matrix (Fin N) (Fin N) ℂ, (M * E p q) p q = M p p := fun M ↦ by
      simp only [E, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (E p q * M) p q = M q q := fun M ↦ by
      simp only [E, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul, ite_and,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hL, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, hl, he, he, hr]
  simp_rw [hL_ent, ← Complex.re_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ p : Fin N, ∑ q : Fin N, (Aᴴ * A) p p = (N : ℂ) * Matrix.trace (Aᴴ * A) := by
    simp [Matrix.trace, Matrix.diag_apply, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ p : Fin N, ∑ q : Fin N, (A * Aᴴ) q q = (N : ℂ) * Matrix.trace (Aᴴ * A) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    exact congrArg ((N : ℂ) * ·) (Matrix.trace_mul_comm A Aᴴ)
  have h3 : ∑ p : Fin N, ∑ q : Fin N, Aᴴ p p * A q q = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change Aᴴ.trace * A.trace = 0; rw [hTr, mul_zero]
  have h4 : ∑ p : Fin N, ∑ q : Fin N, A p p * Aᴴ q q = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change A.trace * Aᴴ.trace = 0; rw [hTr, zero_mul]
  rw [h1, h2, h3, h4]; simp [Complex.add_re, Complex.mul_re]; ring

/-- **Exact Ricci eigenvalue** on $\mathrm{SL}_N(\mathbb{C})/\mathrm{SU}(N)$:
$\mathrm{Ric}(X, X) = -2N \|X\|^2$ (`\label{thm:br-ccs-ricci}`). -/
theorem complexRicci_eq (N : ℕ) (X : ComplexCartanTangent N) :
    ∑ k : Fin (Module.finrank ℝ (ComplexCartanTangent N)),
      inner ℝ (complexCurvature (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) X X)
        (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) =
      -2 * (N : ℝ) * inner ℝ X X := by
  by_cases hN : N = 0
  · subst hN; have hX : X = 0 := ComplexCartanTangent.ext (by ext i; exact Fin.elim0 i)
    subst hX; simp [complexCurvature, matBracket]
  · have hterm : ∀ k,
        inner ℝ (complexCurvature (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) X X)
          (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k) =
        -(Matrix.trace ((matBracket X.mat
            (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)ᴴ *
          matBracket X.mat
            (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)).re := fun k ↦ by
      rw [complexCurvature_inner_eq]
      have hskew : (matBracket X.mat (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)ᴴ =
          -matBracket X.mat (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat := by
        rw [conjTranspose_matBracket, X.isHermitian.eq,
          (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).isHermitian.eq]
      rw [hskew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg,
        matBracket_antisymm (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat X.mat,
        Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]
    simp_rw [hterm, Finset.sum_neg_distrib]
    rw [complexBasis_trace_adjoint (Nat.pos_of_ne_zero hN) X.mat X.trace_zero, X.isHermitian.eq,
      complexCartan_inner_eq]; ring

/-- **Exact Matsushima bracket-trace constant** $\lambda_{\mathfrak{k}}^{\mathbb{C}} = 2N$ on
$\mathfrak{su}(N)$ (`\label{thm:br-ccs-ricci}`). -/
theorem complexCompactTrace_eq (N : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) (hTr : U.trace = 0) :
    ∑ k : Fin (Module.finrank ℝ (ComplexCartanTangent N)),
      (Matrix.trace ((matBracket U (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)ᴴ *
        matBracket U (stdOrthonormalBasis ℝ (ComplexCartanTangent N) k).mat)).re =
      2 * (N : ℝ) * (Matrix.trace (Uᴴ * U)).re := by
  by_cases hN : N = 0
  · subst hN; simp [Matrix.trace]
  · exact complexBasis_trace_adjoint (Nat.pos_of_ne_zero hN) U hTr

end ComplexRicciAndTrace

end PaperLib.Algebra.KTheory.BorelRegulator.CartanCurvatureSpectrum
