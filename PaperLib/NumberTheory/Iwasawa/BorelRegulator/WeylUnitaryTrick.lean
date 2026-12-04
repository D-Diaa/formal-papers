module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weyl's Unitary Trick and Invariant Alternating Cochains

This module develops Hermann Weyl's unitary trick (Weyl 1925--1926, Borel 1974 Section 7.1--7.2,
Helgason 1978 Chapter V Section 2, Burgos Gil 2002 Section 1.2.4) for the symmetric pairs
$(\mathfrak{sl}_n(\mathbb{R}), \mathfrak{so}_n(\mathbb{R}))$ and
$(\mathfrak{sl}_n(\mathbb{C}), \mathfrak{su}_n)$ across arbitrary matrix dimension
$n \in \mathbb{N}$ and cochain degree $q \in \mathbb{N}$:

1. **Real-to-complex embedding and Weyl sign-flip commutator law**:
   * `NumberTheory.KTheory.realToComplexMat` embeds
     $M_n(\mathbb{R}) \hookrightarrow M_n(\mathbb{C})$ entrywise via `Complex.ofReal`.
   * `NumberTheory.KTheory.weylCompactMapReal` sends $(K, P) \mapsto K + i P$, with inverse
     coordinate projections `NumberTheory.KTheory.suRealDecompRe` and
     `NumberTheory.KTheory.suRealDecompIm`.
   * `NumberTheory.KTheory.weylCompactMapReal_lie` and
     `NumberTheory.KTheory.weylCompactMapReal_pure_imag_lie` establish the exact commutator
     formula $[K_1 + i P_1, K_2 + i P_2] = ([K_1, K_2] - [P_1, P_2]) + i([K_1, P_2] + [P_1, K_2])$,
     exhibiting the Killing/curvature sign reversal $[i P_1, i P_2] = -[P_1, P_2]$.
2. **Compact dual $\mathfrak{su}_n = \mathfrak{so}_n(\mathbb{R}) \oplus
   i\,\mathfrak{p}_n(\mathbb{R})$**:
   * `NumberTheory.KTheory.compactDualSoSubmodule`,
     `NumberTheory.KTheory.compactDualCartanSubmodule`, and
     `NumberTheory.KTheory.compactDualSuSubmodule` realize $\mathfrak{so}_n(\mathbb{R})$,
     $\mathfrak{p}_n(\mathbb{R})$, and $\mathfrak{su}_n$ as $\mathbb{R}$-submodules.
   * `NumberTheory.KTheory.suRealDecompEquiv` proves the canonical $\mathbb{R}$-linear
     isomorphism $\mathfrak{so}_n(\mathbb{R}) \times \mathfrak{p}_n(\mathbb{R})
     \simeq_{\mathbb{R}} \mathfrak{su}_n$ for every $n \in \mathbb{N}$.
3. **Complex $\mathfrak{sl}_n(\mathbb{C}) \simeq \mathfrak{su}_n \oplus i\,\mathfrak{su}_n$ and
   compact dual $(\mathfrak{su}_n \times \mathfrak{su}_n, \Delta\mathfrak{su}_n)$**:
   * `NumberTheory.KTheory.slComplexSplitEquiv` splits every trace-free complex matrix
     $W \in \mathfrak{sl}_n(\mathbb{C})$ uniquely as
     $W = \frac{1}{2}(W - W^{\mathrm{H}}) + i \cdot \bigl(-\frac{i}{2}(W + W^{\mathrm{H}})\bigr)$
     with both components in $\mathfrak{su}_n$.
   * `NumberTheory.KTheory.compactDualSuProdEquiv` splits $\mathfrak{su}_n \times \mathfrak{su}_n$
     into the diagonal subalgebra $\Delta\mathfrak{su}_n$ and anti-diagonal complement.
4. **Weyl cochain isomorphism on $\mathrm{SO}_n(\mathbb{R})$-invariant $q$-forms and trace
   scaling**:
   * `NumberTheory.KTheory.weylTangentIso` identifies
     $\mathfrak{p}_n(\mathbb{R}) \simeq_{\mathbb{R}} i\,\mathfrak{p}_n(\mathbb{R})$
     equivariantly under orthogonal conjugation $X \mapsto k X k^\top$.
   * `NumberTheory.KTheory.weylCochainIso` lifts `weylTangentIso` via
     `AlternatingMap.compLinearMap` to
     $(\bigwedge^q \mathfrak{p}_n(\mathbb{R})^*)^{\mathrm{SO}_n(\mathbb{R})} \simeq_{\mathbb{R}}
     (\bigwedge^q (i\,\mathfrak{p}_n(\mathbb{R}))^*)^{\mathrm{SO}_n(\mathbb{R})}$ for all $n, q$.
   * `NumberTheory.KTheory.weylUnitaryTraceScaling` and
     `NumberTheory.KTheory.weylUnitaryTraceScaling_borelDegree` prove
     $\mathrm{tr}((i P_1)\cdots(i P_q)) = i^q\,\mathrm{tr}(P_1\cdots P_q)$ and $i^{4j+1} = i$.
5. **Concrete $n = 2, 3$ witnesses, invariant Euler $2$-form, and Lie-homomorphism sharpness**:
   * Explicit nonzero elements in $\mathfrak{so}_n(\mathbb{R})$, $\mathfrak{p}_n(\mathbb{R})$,
     $\mathfrak{su}_n$, $\mathfrak{sl}_n(\mathbb{C})$, $i\,\mathfrak{p}_n(\mathbb{R})$, and
     $(\bigwedge^2 \mathfrak{p}_2(\mathbb{R})^*)^{\mathrm{SO}_2(\mathbb{R})}$, together with the
     sharpness dichotomy `NumberTheory.KTheory.weylCompactMapReal_exists_lie_mismatch_two` and
     `NumberTheory.KTheory.weylCompactMapReal_exists_lie_mismatch_of_two_le` vs
     `NumberTheory.KTheory.weylCompactMapReal_lie_compat_of_le_one`.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.BorelRegulator

open scoped Matrix

/-! ### 1. Real-to-complex matrix embedding and Weyl sign-flip commutator law -/

/-- Canonical $\mathbb{R}$-linear embedding $M_n(\mathbb{R}) \to M_n(\mathbb{C})$ induced
entrywise by `Complex.ofReal`. -/
@[expose]
noncomputable def realToComplexMat (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := X.map Complex.ofReal
  map_add' X Y := by
    ext i j
    simp
  map_smul' c X := by
    ext i j
    simp

@[simp]
theorem realToComplexMat_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    realToComplexMat n X i j = (X i j : ℂ) :=
  rfl

@[simp]
theorem realToComplexMat_re (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (realToComplexMat n X i j).re = X i j := by
  simp

@[simp]
theorem realToComplexMat_im (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (realToComplexMat n X i j).im = 0 := by
  simp

theorem realToComplexMat_injective (n : ℕ) : Function.Injective (realToComplexMat n) := by
  intro X Y hXY
  ext i j
  have hij := congr_fun (congr_fun hXY i) j
  exact Complex.ofReal_injective hij

@[simp]
theorem realToComplexMat_transpose (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (realToComplexMat n X)ᵀ = realToComplexMat n Xᵀ := by
  ext i j
  rfl

@[simp]
theorem realToComplexMat_conjTranspose (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (realToComplexMat n X)ᴴ = realToComplexMat n Xᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

@[simp]
theorem realToComplexMat_trace (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (realToComplexMat n X).trace = (X.trace : ℂ) := by
  simp [Matrix.trace]

@[simp]
theorem realToComplexMat_one (n : ℕ) :
    realToComplexMat n 1 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.one_apply_ne hij]

@[simp]
theorem realToComplexMat_mul (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexMat n (X * Y) = realToComplexMat n X * realToComplexMat n Y := by
  ext i j
  simp [Matrix.mul_apply]

theorem realToComplexMat_lie (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexMat n ⁅X, Y⁆ = ⁅realToComplexMat n X, realToComplexMat n Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, realToComplexMat_mul, realToComplexMat_mul]

/-- Weyl's real-to-compact linear combination $(K, P) \mapsto K + i P \in M_n(\mathbb{C})$. -/
@[expose]
noncomputable def weylCompactMapReal (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  realToComplexMat n K + Complex.I • realToComplexMat n P

@[simp]
theorem weylCompactMapReal_apply (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    weylCompactMapReal n K P i j = (K i j : ℂ) + Complex.I * (P i j : ℂ) := by
  simp [weylCompactMapReal]

theorem weylCompactMapReal_re (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (weylCompactMapReal n K P i j).re = K i j := by
  simp [weylCompactMapReal]

theorem weylCompactMapReal_im (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (weylCompactMapReal n K P i j).im = P i j := by
  simp [weylCompactMapReal]

@[simp]
theorem weylCompactMapReal_zero_right (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) :
    weylCompactMapReal n K 0 = realToComplexMat n K := by
  simp [weylCompactMapReal]

@[simp]
theorem weylCompactMapReal_zero_left (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) :
    weylCompactMapReal n 0 P = Complex.I • realToComplexMat n P := by
  simp [weylCompactMapReal]

theorem weylCompactMapReal_add (n : ℕ) (K₁ P₁ K₂ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    weylCompactMapReal n (K₁ + K₂) (P₁ + P₂) =
      weylCompactMapReal n K₁ P₁ + weylCompactMapReal n K₂ P₂ := by
  ext i j
  simp [weylCompactMapReal]
  ring

theorem weylCompactMapReal_smul (n : ℕ) (c : ℝ) (K P : Matrix (Fin n) (Fin n) ℝ) :
    weylCompactMapReal n (c • K) (c • P) = c • weylCompactMapReal n K P := by
  ext i j
  simp [weylCompactMapReal, Complex.real_smul]
  ring

theorem weylCompactMapReal_conjTranspose (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℝ) :
    (weylCompactMapReal n K P)ᴴ = weylCompactMapReal n Kᵀ (-Pᵀ) := by
  ext i j
  simp [weylCompactMapReal, Matrix.conjTranspose_apply]

theorem weylCompactMapReal_trace (n : ℕ) (K P : Matrix (Fin n) (Fin n) ℝ) :
    (weylCompactMapReal n K P).trace = (K.trace : ℂ) + Complex.I * (P.trace : ℂ) := by
  simp [weylCompactMapReal, Matrix.trace_add, Matrix.trace_smul]

/-- Entrywise real part of a complex $n \times n$ matrix. -/
@[expose]
def suRealDecompRe (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Z i j).re

/-- Entrywise imaginary part of a complex $n \times n$ matrix. -/
@[expose]
def suRealDecompIm (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Z i j).im

@[simp]
theorem suRealDecompRe_apply (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    suRealDecompRe n Z i j = (Z i j).re :=
  rfl

@[simp]
theorem suRealDecompIm_apply (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    suRealDecompIm n Z i j = (Z i j).im :=
  rfl

@[simp]
theorem weylCompactMapReal_suRealDecomp (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    weylCompactMapReal n (suRealDecompRe n Z) (suRealDecompIm n Z) = Z := by
  ext i j
  rw [weylCompactMapReal_apply, suRealDecompRe_apply, suRealDecompIm_apply, mul_comm]
  exact Complex.re_add_im (Z i j)

theorem suRealDecomp_unique (n : ℕ) {K P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : weylCompactMapReal n K P = Z) :
    K = suRealDecompRe n Z ∧ P = suRealDecompIm n Z := by
  subst hZ
  refine ⟨?_, ?_⟩
  · ext i j
    simp
  · ext i j
    simp

/-- Product expansion under `weylCompactMapReal`:
$(K_1 + i P_1)(K_2 + i P_2) = (K_1 K_2 - P_1 P_2) + i(K_1 P_2 + P_1 K_2)$. -/
theorem weylCompactMapReal_mul (n : ℕ) (K₁ P₁ K₂ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    weylCompactMapReal n K₁ P₁ * weylCompactMapReal n K₂ P₂ =
      weylCompactMapReal n (K₁ * K₂ - P₁ * P₂) (K₁ * P₂ + P₁ * K₂) := by
  unfold weylCompactMapReal
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  rw [smul_smul, Complex.I_mul_I]
  rw [map_sub, map_add, realToComplexMat_mul, realToComplexMat_mul, realToComplexMat_mul,
    realToComplexMat_mul]
  ext i j
  simp
  ring

/-- **Weyl's sign-flip commutator law**:
$[K_1 + i P_1, K_2 + i P_2] = ([K_1, K_2] - [P_1, P_2]) + i([K_1, P_2] + [P_1, K_2])$. -/
theorem weylCompactMapReal_lie (n : ℕ) (K₁ P₁ K₂ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    ⁅weylCompactMapReal n K₁ P₁, weylCompactMapReal n K₂ P₂⁆ =
      weylCompactMapReal n (⁅K₁, K₂⁆ - ⁅P₁, P₂⁆) (⁅K₁, P₂⁆ + ⁅P₁, K₂⁆) := by
  rw [Ring.lie_def, weylCompactMapReal_mul, weylCompactMapReal_mul]
  ext i j
  simp [Ring.lie_def]
  ring

/-- Pure-imaginary Cartan specialization $[i P_1, i P_2] = -[P_1, P_2]$, reversing the sign of
the Cartan curvature bracket $+[\mathfrak{p}_n, \mathfrak{p}_n] \mapsto -[i\mathfrak{p}_n,
i\mathfrak{p}_n] \subseteq \mathfrak{so}_n(\mathbb{R})$. -/
theorem weylCompactMapReal_pure_imag_lie (n : ℕ) (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    ⁅weylCompactMapReal n 0 P₁, weylCompactMapReal n 0 P₂⁆ =
      -realToComplexMat n ⁅P₁, P₂⁆ := by
  rw [weylCompactMapReal_lie]
  have hzero :
      ⁅(0 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin n) ℝ)⁆ - ⁅P₁, P₂⁆ = -⁅P₁, P₂⁆ := by
    simp [Ring.lie_def]
  have himag :
      ⁅(0 : Matrix (Fin n) (Fin n) ℝ), P₂⁆ + ⁅P₁, (0 : Matrix (Fin n) (Fin n) ℝ)⁆ = 0 := by
    simp [Ring.lie_def]
  rw [hzero, himag, weylCompactMapReal_zero_right, map_neg]

/-! ### 2. Compact dual decomposition of $\mathfrak{su}_n$ -/

/-- The real skew-symmetric Lie subalgebra $\mathfrak{so}_n(\mathbb{R}) = \{K \in M_n(\mathbb{R})
\mid K^\top = -K\}$ as an $\mathbb{R}$-submodule of $M_n(\mathbb{R})$. -/
@[expose]
def compactDualSoSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {K | Kᵀ = -K}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b)ᵀ = -(a + b)
    rw [Matrix.transpose_add, ha, hb, neg_add]
  smul_mem' c {a} ha := by
    change (c • a)ᵀ = -(c • a)
    rw [Matrix.transpose_smul, ha, smul_neg]

@[simp]
theorem mem_compactDualSoSubmodule_iff (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) :
    K ∈ compactDualSoSubmodule n ↔ Kᵀ = -K :=
  Iff.rfl

/-- Every real skew-symmetric matrix $K \in \mathfrak{so}_n(\mathbb{R})$ automatically has
vanishing trace. -/
theorem compactDualSoSubmodule_trace_eq_zero (n : ℕ) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K ∈ compactDualSoSubmodule n) : K.trace = 0 := by
  have htr : Kᵀ.trace = (-K).trace := congr_arg Matrix.trace hK
  rw [Matrix.trace_transpose, Matrix.trace_neg] at htr
  linarith

/-- The non-compact Cartan complement $\mathfrak{p}_n(\mathbb{R}) = \{P \in M_n(\mathbb{R}) \mid
P^\top = P \wedge \mathrm{tr}(P) = 0\}$ inside $\mathfrak{sl}_n(\mathbb{R})$ as an
$\mathbb{R}$-submodule of $M_n(\mathbb{R})$. -/
@[expose]
def compactDualCartanSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {P | Pᵀ = P ∧ P.trace = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_add, ha.1, hb.1]
    · rw [Matrix.trace_add, ha.2, hb.2, add_zero]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_smul, ha.1]
    · rw [Matrix.trace_smul, ha.2, smul_zero]

@[simp]
theorem mem_compactDualCartanSubmodule_iff (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) :
    P ∈ compactDualCartanSubmodule n ↔ Pᵀ = P ∧ P.trace = 0 :=
  Iff.rfl

/-- The compact special unitary Lie algebra $\mathfrak{su}_n = \{Z \in M_n(\mathbb{C}) \mid
Z^{\mathrm{H}} = -Z \wedge \mathrm{tr}(Z) = 0\}$ as an $\mathbb{R}$-submodule of
$M_n(\mathbb{C})$. -/
@[expose]
def compactDualSuSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {Z | Zᴴ = -Z ∧ Z.trace = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, ha.1, hb.1, neg_add]
    · rw [Matrix.trace_add, ha.2, hb.2, add_zero]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, star_trivial, ha.1, smul_neg]
    · rw [Matrix.trace_smul, ha.2, smul_zero]

@[simp]
theorem mem_compactDualSuSubmodule_iff (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Z ∈ compactDualSuSubmodule n ↔ Zᴴ = -Z ∧ Z.trace = 0 :=
  Iff.rfl

private theorem trace_lie_eq_zero {R : Type*} [CommRing R] (n : ℕ)
    (A B : Matrix (Fin n) (Fin n) R) : (⁅A, B⁆).trace = 0 := by
  rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Closure of $\mathfrak{so}_n(\mathbb{R})$ under the matrix commutator
$[\mathfrak{so}_n, \mathfrak{so}_n] \subseteq \mathfrak{so}_n$. -/
theorem compactDualSoSubmodule_lie_mem (n : ℕ) {K₁ K₂ : Matrix (Fin n) (Fin n) ℝ}
    (hK₁ : K₁ ∈ compactDualSoSubmodule n) (hK₂ : K₂ ∈ compactDualSoSubmodule n) :
    ⁅K₁, K₂⁆ ∈ compactDualSoSubmodule n := by
  rw [mem_compactDualSoSubmodule_iff, Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, hK₁, hK₂, neg_mul_neg, neg_mul_neg]
  abel

/-- Symmetric Cartan parity $[\mathfrak{p}_n(\mathbb{R}), \mathfrak{p}_n(\mathbb{R})] \subseteq
\mathfrak{so}_n(\mathbb{R})$. -/
theorem compactDualCartanSubmodule_lie_mem_so (n : ℕ) {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ}
    (hP₁ : P₁ ∈ compactDualCartanSubmodule n) (hP₂ : P₂ ∈ compactDualCartanSubmodule n) :
    ⁅P₁, P₂⁆ ∈ compactDualSoSubmodule n := by
  rw [mem_compactDualSoSubmodule_iff, Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, hP₁.1, hP₂.1]
  abel

/-- Mixed Cartan isotropy action $[\mathfrak{so}_n(\mathbb{R}), \mathfrak{p}_n(\mathbb{R})]
\subseteq \mathfrak{p}_n(\mathbb{R})$. -/
theorem compactDualMixed_lie_mem_cartan (n : ℕ) {K P : Matrix (Fin n) (Fin n) ℝ}
    (hK : K ∈ compactDualSoSubmodule n) (hP : P ∈ compactDualCartanSubmodule n) :
    ⁅K, P⁆ ∈ compactDualCartanSubmodule n := by
  refine ⟨?_, trace_lie_eq_zero n K P⟩
  rw [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hK, hP.1,
    mul_neg, neg_mul, sub_neg_eq_add, add_comm]
  rfl

/-- Closure of $\mathfrak{su}_n$ under the matrix commutator $[\mathfrak{su}_n, \mathfrak{su}_n]
\subseteq \mathfrak{su}_n$. -/
theorem compactDualSuSubmodule_lie_mem (n : ℕ) {Z₁ Z₂ : Matrix (Fin n) (Fin n) ℂ}
    (hZ₁ : Z₁ ∈ compactDualSuSubmodule n) (hZ₂ : Z₂ ∈ compactDualSuSubmodule n) :
    ⁅Z₁, Z₂⁆ ∈ compactDualSuSubmodule n := by
  refine ⟨?_, trace_lie_eq_zero n Z₁ Z₂⟩
  rw [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hZ₁.1, hZ₂.1, neg_mul_neg, neg_mul_neg]
  abel

/-- Forward compact-dual embedding: whenever $K^\top = -K$ and $P^\top = P$ with
$\mathrm{tr}(P) = 0$, $K + i P$ satisfies $(K + i P)^{\mathrm{H}} = -(K + i P)$ and
$\mathrm{tr}(K + i P) = 0$, i.e., lies in $\mathfrak{su}_n$. -/
theorem weylCompactMapReal_mem_su (n : ℕ) {K P : Matrix (Fin n) (Fin n) ℝ}
    (hK : K ∈ compactDualSoSubmodule n) (hP : P ∈ compactDualCartanSubmodule n) :
    weylCompactMapReal n K P ∈ compactDualSuSubmodule n := by
  have hKtr : K.trace = 0 := compactDualSoSubmodule_trace_eq_zero n hK
  refine ⟨?_, ?_⟩
  · rw [weylCompactMapReal_conjTranspose, hK, hP.1]
    ext i j
    simp [weylCompactMapReal]
    ring
  · rw [weylCompactMapReal_trace, hKtr, hP.2]
    simp

/-- Converse real-part projection: for every $Z \in \mathfrak{su}_n$, its entrywise real part
$K_{ij} = \mathrm{Re}(Z_{ij})$ is skew-symmetric ($K \in \mathfrak{so}_n(\mathbb{R})$). -/
theorem suRealDecompRe_mem_so (n : ℕ) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ compactDualSuSubmodule n) :
    suRealDecompRe n Z ∈ compactDualSoSubmodule n := by
  rw [mem_compactDualSoSubmodule_iff]
  ext i j
  have hij : Zᴴ i j = (-Z) i j := congr_fun (congr_fun hZ.1 i) j
  have hre : (Zᴴ i j).re = ((-Z) i j).re := congr_arg Complex.re hij
  simpa [Matrix.conjTranspose_apply] using hre

/-- Converse imaginary-part projection: for every $Z \in \mathfrak{su}_n$, its entrywise
imaginary part $P_{ij} = \mathrm{Im}(Z_{ij})$ lies in $\mathfrak{p}_n(\mathbb{R})$. -/
theorem suRealDecompIm_mem_cartan (n : ℕ) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ compactDualSuSubmodule n) :
    suRealDecompIm n Z ∈ compactDualCartanSubmodule n := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, suRealDecompIm_apply]
    have hij : Zᴴ i j = (-Z) i j := congr_fun (congr_fun hZ.1 i) j
    have him : (Zᴴ i j).im = ((-Z) i j).im := congr_arg Complex.im hij
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im,
      Matrix.neg_apply, Complex.neg_im, neg_inj] at him
    exact him
  · have htr := congr_arg Complex.im hZ.2
    simpa [Matrix.trace, suRealDecompIm] using htr

/-- Unique real-imaginary Cartan decomposition of every $Z \in \mathfrak{su}_n$ as $Z = K + i P$
with $K \in \mathfrak{so}_n(\mathbb{R})$ and $P \in \mathfrak{p}_n(\mathbb{R})$. -/
theorem suRealDecomp_exists_unique (n : ℕ) {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ compactDualSuSubmodule n) :
    ∃! KP : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      KP.1 ∈ compactDualSoSubmodule n ∧
        KP.2 ∈ compactDualCartanSubmodule n ∧
          weylCompactMapReal n KP.1 KP.2 = Z := by
  refine ⟨(suRealDecompRe n Z, suRealDecompIm n Z), ?_, ?_⟩
  · exact ⟨suRealDecompRe_mem_so n hZ, suRealDecompIm_mem_cartan n hZ,
      weylCompactMapReal_suRealDecomp n Z⟩
  · rintro ⟨K, P⟩ ⟨_, _, hKP⟩
    have huniq := suRealDecomp_unique n hKP
    exact Prod.ext huniq.1 huniq.2

/-- Canonical $\mathbb{R}$-linear isomorphism $\mathfrak{so}_n(\mathbb{R}) \times
\mathfrak{p}_n(\mathbb{R}) \simeq_{\mathbb{R}} \mathfrak{su}_n$ realizing $\mathfrak{su}_n =
\mathfrak{so}_n(\mathbb{R}) \oplus i\,\mathfrak{p}_n(\mathbb{R})$ for all $n \in \mathbb{N}$. -/
@[expose]
noncomputable def suRealDecompEquiv (n : ℕ) :
    (compactDualSoSubmodule n × compactDualCartanSubmodule n) ≃ₗ[ℝ]
      compactDualSuSubmodule n where
  toFun KP := ⟨weylCompactMapReal n KP.1.1 KP.2.1, weylCompactMapReal_mem_su n KP.1.2 KP.2.2⟩
  map_add' KP₁ KP₂ := by
    apply Subtype.ext
    exact weylCompactMapReal_add n KP₁.1.1 KP₁.2.1 KP₂.1.1 KP₂.2.1
  map_smul' c KP := by
    apply Subtype.ext
    exact weylCompactMapReal_smul n c KP.1.1 KP.2.1
  invFun Z := (⟨suRealDecompRe n Z.1, suRealDecompRe_mem_so n Z.2⟩,
    ⟨suRealDecompIm n Z.1, suRealDecompIm_mem_cartan n Z.2⟩)
  left_inv KP := by
    have huniq := suRealDecomp_unique n (Z := weylCompactMapReal n KP.1.1 KP.2.1) rfl
    ext i j
    · exact (congr_fun (congr_fun huniq.1 i) j).symm
    · exact (congr_fun (congr_fun huniq.2 i) j).symm
  right_inv Z := by
    apply Subtype.ext
    exact weylCompactMapReal_suRealDecomp n Z.1

@[simp]
theorem suRealDecompEquiv_apply_coe (n : ℕ)
    (KP : compactDualSoSubmodule n × compactDualCartanSubmodule n) :
    (suRealDecompEquiv n KP : Matrix (Fin n) (Fin n) ℂ) =
      weylCompactMapReal n KP.1.1 KP.2.1 :=
  rfl

@[simp]
theorem suRealDecompEquiv_symm_fst_coe (n : ℕ) (Z : compactDualSuSubmodule n) :
    ((suRealDecompEquiv n).symm Z).1.1 = suRealDecompRe n Z.1 :=
  rfl

@[simp]
theorem suRealDecompEquiv_symm_snd_coe (n : ℕ) (Z : compactDualSuSubmodule n) :
    ((suRealDecompEquiv n).symm Z).2.1 = suRealDecompIm n Z.1 :=
  rfl

/-! ### 3. Complex $\mathfrak{sl}_n(\mathbb{C})$ and its compact dual -/

/-- The complex special linear Lie algebra $\mathfrak{sl}_n(\mathbb{C}) = \{W \in M_n(\mathbb{C})
\mid \mathrm{tr}(W) = 0\}$ as a $\mathbb{C}$-submodule of $M_n(\mathbb{C})$. -/
@[expose]
def slComplexSplitSubmodule (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {W | W.trace = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b).trace = 0
    rw [Matrix.trace_add, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change (c • a).trace = 0
    rw [Matrix.trace_smul, ha, smul_zero]

@[simp]
theorem mem_slComplexSplitSubmodule_iff (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    W ∈ slComplexSplitSubmodule n ↔ W.trace = 0 :=
  Iff.rfl

/-- Skew-Hermitian Cartan component $\frac{1}{2}(W - W^{\mathrm{H}})$ of $W \in M_n(\mathbb{C})$. -/
@[expose]
noncomputable def slComplexSplitSkewPart (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (W - Wᴴ)

/-- Rotated Hermitian Cartan component $-\frac{i}{2}(W + W^{\mathrm{H}}) =
\frac{1}{2i}(W + W^{\mathrm{H}})$ of $W \in M_n(\mathbb{C})$. -/
@[expose]
noncomputable def slComplexSplitHermPart (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (-(Complex.I / 2)) • (W + Wᴴ)

/-- Algebraic equivalence $-\frac{i}{2}(W + W^{\mathrm{H}}) = \frac{1}{2i}(W + W^{\mathrm{H}})$. -/
theorem slComplexSplitHermPart_eq_inv_two_I (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    slComplexSplitHermPart n W = ((2 * Complex.I)⁻¹ : ℂ) • (W + Wᴴ) := by
  unfold slComplexSplitHermPart
  congr 1
  rw [mul_inv, Complex.inv_I]
  ring

/-- Complexification map $(U, V) \mapsto U + i V$ from $\mathfrak{su}_n \times \mathfrak{su}_n$
into $M_n(\mathbb{C})$. -/
@[expose]
noncomputable def slComplexSplitCombine (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U + Complex.I • V

@[simp]
theorem slComplexSplitCombine_parts (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ) :
    slComplexSplitCombine n (slComplexSplitSkewPart n W) (slComplexSplitHermPart n W) = W := by
  ext i j
  simp only [slComplexSplitCombine, slComplexSplitSkewPart, slComplexSplitHermPart,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (-(W i j + Wᴴ i j) / 2) * Complex.I_sq

private theorem conjTranspose_trace_eq_zero_of_trace_eq_zero (n : ℕ)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.trace = 0) : (Wᴴ).trace = 0 := by
  have hstar : (Wᴴ).trace = star W.trace := by
    simp [Matrix.trace, Matrix.conjTranspose_apply]
  rw [hstar, hW, star_zero]

/-- For every trace-free complex matrix $W \in \mathfrak{sl}_n(\mathbb{C})$, its skew-Hermitian
part $\frac{1}{2}(W - W^{\mathrm{H}})$ lies in $\mathfrak{su}_n$. -/
theorem slComplexSplitSkewPart_mem_su (n : ℕ) {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ slComplexSplitSubmodule n) :
    slComplexSplitSkewPart n W ∈ compactDualSuSubmodule n := by
  have hWtr : W.trace = 0 := hW
  have hWH : (Wᴴ).trace = 0 := conjTranspose_trace_eq_zero_of_trace_eq_zero n hWtr
  refine ⟨?_, ?_⟩
  · ext i j
    simp [slComplexSplitSkewPart, Matrix.conjTranspose_apply]
    ring
  · rw [slComplexSplitSkewPart, Matrix.trace_smul, Matrix.trace_sub, hWtr, hWH, sub_zero,
      smul_zero]

/-- For every trace-free complex matrix $W \in \mathfrak{sl}_n(\mathbb{C})$, its rotated Hermitian
part $-\frac{i}{2}(W + W^{\mathrm{H}}) = \frac{1}{2i}(W + W^{\mathrm{H}})$ lies in
$\mathfrak{su}_n$. -/
theorem slComplexSplitHermPart_mem_su (n : ℕ) {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W ∈ slComplexSplitSubmodule n) :
    slComplexSplitHermPart n W ∈ compactDualSuSubmodule n := by
  have hWtr : W.trace = 0 := hW
  have hWH : (Wᴴ).trace = 0 := conjTranspose_trace_eq_zero_of_trace_eq_zero n hWtr
  refine ⟨?_, ?_⟩
  · ext i j
    simp [slComplexSplitHermPart, Matrix.conjTranspose_apply]
    ring
  · rw [slComplexSplitHermPart, Matrix.trace_smul, Matrix.trace_add, hWtr, hWH, add_zero,
      smul_zero]

/-- Whenever $U, V \in \mathfrak{su}_n$, $U + i V$ lies in $\mathfrak{sl}_n(\mathbb{C})$. -/
theorem slComplexSplitCombine_mem_sl (n : ℕ) {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ compactDualSuSubmodule n) (hV : V ∈ compactDualSuSubmodule n) :
    slComplexSplitCombine n U V ∈ slComplexSplitSubmodule n := by
  rw [mem_slComplexSplitSubmodule_iff, slComplexSplitCombine, Matrix.trace_add, Matrix.trace_smul,
    hU.2, hV.2]
  simp

/-- Uniqueness of the decomposition $W = U + i V$ with $U, V$ skew-Hermitian: necessarily
$U = \frac{1}{2}(W - W^{\mathrm{H}})$ and $V = -\frac{i}{2}(W + W^{\mathrm{H}})$. -/
theorem slComplexSplit_unique (n : ℕ) {U V W : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ = -U) (hV : Vᴴ = -V) (hW : slComplexSplitCombine n U V = W) :
    U = slComplexSplitSkewPart n W ∧ V = slComplexSplitHermPart n W := by
  subst hW
  have hWH : (slComplexSplitCombine n U V)ᴴ = -U + Complex.I • V := by
    rw [slComplexSplitCombine, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hU, hV]
    ext i j
    simp
  refine ⟨?_, ?_⟩
  · unfold slComplexSplitSkewPart
    rw [hWH, slComplexSplitCombine]
    ext i j
    simp
    ring
  · unfold slComplexSplitHermPart
    rw [hWH, slComplexSplitCombine]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (V i j) * Complex.I_sq

/-- Canonical $\mathbb{R}$-linear isomorphism $\mathfrak{sl}_n(\mathbb{C}) \simeq_{\mathbb{R}}
\mathfrak{su}_n \times \mathfrak{su}_n$ realizing $\mathfrak{su}_n \otimes_{\mathbb{R}} \mathbb{C}
\simeq \mathfrak{sl}_n(\mathbb{C})$ via $W \mapsto \bigl(\frac{1}{2}(W - W^{\mathrm{H}}),
-\frac{i}{2}(W + W^{\mathrm{H}})\bigr)$. -/
@[expose]
noncomputable def slComplexSplitEquiv (n : ℕ) :
    slComplexSplitSubmodule n ≃ₗ[ℝ]
      (compactDualSuSubmodule n × compactDualSuSubmodule n) where
  toFun W := (⟨slComplexSplitSkewPart n W.1, slComplexSplitSkewPart_mem_su n W.2⟩,
    ⟨slComplexSplitHermPart n W.1, slComplexSplitHermPart_mem_su n W.2⟩)
  map_add' W₁ W₂ := by
    ext i j
    · simp [slComplexSplitSkewPart, Matrix.conjTranspose_apply]
      ring
    · simp [slComplexSplitHermPart, Matrix.conjTranspose_apply]
      ring
  map_smul' c W := by
    ext i j
    · simp [slComplexSplitSkewPart, Matrix.conjTranspose_apply, Complex.real_smul]
      ring
    · simp [slComplexSplitHermPart, Matrix.conjTranspose_apply, Complex.real_smul]
      ring
  invFun UV := ⟨slComplexSplitCombine n UV.1.1 UV.2.1,
    slComplexSplitCombine_mem_sl n UV.1.2 UV.2.2⟩
  left_inv W := by
    apply Subtype.ext
    exact slComplexSplitCombine_parts n W.1
  right_inv UV := by
    have huniq := slComplexSplit_unique n UV.1.2.1 UV.2.2.1 rfl
    ext i j
    · exact (congr_fun (congr_fun huniq.1 i) j).symm
    · exact (congr_fun (congr_fun huniq.2 i) j).symm

@[simp]
theorem slComplexSplitEquiv_symm_apply_coe (n : ℕ)
    (UV : compactDualSuSubmodule n × compactDualSuSubmodule n) :
    ((slComplexSplitEquiv n).symm UV : Matrix (Fin n) (Fin n) ℂ) =
      slComplexSplitCombine n UV.1.1 UV.2.1 :=
  rfl

/-- Complex-structure intertwining: multiplying $W \in \mathfrak{sl}_n(\mathbb{C})$ by $i$ acts on
$\mathfrak{su}_n \times \mathfrak{su}_n$ via $(U, V) \mapsto (-V, U)$. -/
theorem slComplexSplitEquiv_smul_I (n : ℕ) (W : slComplexSplitSubmodule n) :
    slComplexSplitEquiv n (Complex.I • W) =
      (-(slComplexSplitEquiv n W).2, (slComplexSplitEquiv n W).1) := by
  ext i j
  · change slComplexSplitSkewPart n (Complex.I • W.1) i j = -slComplexSplitHermPart n W.1 i j
    simp [slComplexSplitSkewPart, slComplexSplitHermPart, Matrix.conjTranspose_apply]
    ring
  · change slComplexSplitHermPart n (Complex.I • W.1) i j = slComplexSplitSkewPart n W.1 i j
    simp only [slComplexSplitSkewPart, slComplexSplitHermPart, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_I, neg_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination (-(W.1 i j - W.1ᴴ i j) / 2) * Complex.I_sq

/-- Non-compact Cartan commutator law on $\mathfrak{sl}_n(\mathbb{C}) = \mathfrak{su}_n \oplus
i\,\mathfrak{su}_n$: $[U_1 + i V_1, U_2 + i V_2] = ([U_1, U_2] - [V_1, V_2]) + i([U_1, V_2] +
[V_1, U_2])$. -/
theorem slComplexSplitCombine_lie (n : ℕ) (U₁ V₁ U₂ V₂ : Matrix (Fin n) (Fin n) ℂ) :
    ⁅slComplexSplitCombine n U₁ V₁, slComplexSplitCombine n U₂ V₂⁆ =
      slComplexSplitCombine n (⁅U₁, U₂⁆ - ⁅V₁, V₂⁆) (⁅U₁, V₂⁆ + ⁅V₁, U₂⁆) := by
  unfold slComplexSplitCombine
  rw [Ring.lie_def, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  rw [smul_smul, smul_smul, Complex.I_mul_I]
  ext i j
  simp [Ring.lie_def]
  ring

/-- Compact-dual symmetric splitting $(\mathfrak{su}_n \times \mathfrak{su}_n,
\Delta\mathfrak{su}_n)$ sending $(U, V) \mapsto (U + V, U - V)$ with inverse
$(X, Y) \mapsto \bigl(\frac{1}{2}(X + Y), \frac{1}{2}(X - Y)\bigr)$. -/
@[expose]
noncomputable def compactDualSuProdEquiv (n : ℕ) :
    (compactDualSuSubmodule n × compactDualSuSubmodule n) ≃ₗ[ℝ]
      (compactDualSuSubmodule n × compactDualSuSubmodule n) where
  toFun UV := (UV.1 + UV.2, UV.1 - UV.2)
  map_add' UV₁ UV₂ := by
    ext i j
    · simp
      ring
    · simp
      ring
  map_smul' c UV := by
    ext i j
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
      ring
  invFun XY := ((1 / 2 : ℝ) • (XY.1 + XY.2), (1 / 2 : ℝ) • (XY.1 - XY.2))
  left_inv UV := by
    ext i j
    · simp
      ring
    · simp
      ring
  right_inv XY := by
    ext i j
    · simp
      ring
    · simp
      ring

/-- Positive-sign Cartan commutator on the anti-diagonal compact-dual tangent space
$\{(V, -V) \mid V \in \mathfrak{su}_n\} \subseteq \mathfrak{su}_n \times \mathfrak{su}_n$:
$[(V_1, -V_1), (V_2, -V_2)] = ([V_1, V_2], [V_1, V_2]) \in \Delta\mathfrak{su}_n$. -/
theorem compactDualSuProdEquiv_antiDiag_lie (n : ℕ) (V₁ V₂ : compactDualSuSubmodule n) :
    (⁅((compactDualSuProdEquiv n (0, V₁)).1 : Matrix (Fin n) (Fin n) ℂ),
        ((compactDualSuProdEquiv n (0, V₂)).1 : Matrix (Fin n) (Fin n) ℂ)⁆,
      ⁅((compactDualSuProdEquiv n (0, V₁)).2 : Matrix (Fin n) (Fin n) ℂ),
        ((compactDualSuProdEquiv n (0, V₂)).2 : Matrix (Fin n) (Fin n) ℂ)⁆) =
      (⁅V₁.1, V₂.1⁆, ⁅V₁.1, V₂.1⁆) := by
  have h1 : ((compactDualSuProdEquiv n (0, V₁)).1 : Matrix (Fin n) (Fin n) ℂ) = V₁.1 := by
    simp [compactDualSuProdEquiv]
  have h2 : ((compactDualSuProdEquiv n (0, V₂)).1 : Matrix (Fin n) (Fin n) ℂ) = V₂.1 := by
    simp [compactDualSuProdEquiv]
  have h3 : ((compactDualSuProdEquiv n (0, V₁)).2 : Matrix (Fin n) (Fin n) ℂ) = -V₁.1 := by
    simp [compactDualSuProdEquiv]
  have h4 : ((compactDualSuProdEquiv n (0, V₂)).2 : Matrix (Fin n) (Fin n) ℂ) = -V₂.1 := by
    simp [compactDualSuProdEquiv]
  rw [h1, h2, h3, h4]
  congr 1
  simp [Ring.lie_def]

/-! ### 4. Weyl cochain isomorphism on invariant $q$-forms and trace scaling -/

/-- The compactified symmetric tangent space $i\,\mathfrak{p}_n(\mathbb{R}) =
\{Q \in M_n(\mathbb{C}) \mid Q^{\mathrm{H}} = -Q \wedge \mathrm{tr}(Q) = 0 \wedge
\forall i\,j,\;\mathrm{Re}(Q_{ij}) = 0\}$ of $\mathrm{SU}_n / \mathrm{SO}_n(\mathbb{R})$ as an
$\mathbb{R}$-submodule of $M_n(\mathbb{C})$. -/
@[expose]
def compactDualImagCartanSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {Q | Qᴴ = -Q ∧ Q.trace = 0 ∧ ∀ i j, (Q i j).re = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_add, ha.1, hb.1, neg_add]
    · rw [Matrix.trace_add, ha.2.1, hb.2.1, add_zero]
    · intro i j
      simp [ha.2.2 i j, hb.2.2 i j]
  smul_mem' c {a} ha := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, star_trivial, ha.1, smul_neg]
    · rw [Matrix.trace_smul, ha.2.1, smul_zero]
    · intro i j
      simp [Complex.real_smul, ha.2.2 i j]

theorem mem_compactDualImagCartanSubmodule_iff (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Q ∈ compactDualImagCartanSubmodule n ↔
      Qᴴ = -Q ∧ Q.trace = 0 ∧ ∀ i j, (Q i j).re = 0 :=
  Iff.rfl

/-- Canonical $\mathbb{R}$-linear Weyl tangent isomorphism
$\mathfrak{p}_n(\mathbb{R}) \simeq_{\mathbb{R}} i\,\mathfrak{p}_n(\mathbb{R})$ sending
$P \mapsto i P$ with inverse $Q \mapsto \mathrm{Im}(Q)$. -/
@[expose]
noncomputable def weylTangentIso (n : ℕ) :
    compactDualCartanSubmodule n ≃ₗ[ℝ] compactDualImagCartanSubmodule n where
  toFun P := ⟨Complex.I • realToComplexMat n P.1, by
    have hsu := weylCompactMapReal_mem_su n (compactDualSoSubmodule n).zero_mem P.2
    rw [weylCompactMapReal_zero_left] at hsu
    refine ⟨hsu.1, hsu.2, ?_⟩
    intro i j
    simp⟩
  map_add' P₁ P₂ := by
    apply Subtype.ext
    ext i j
    simp
    ring
  map_smul' c P := by
    apply Subtype.ext
    ext i j
    simp [Complex.real_smul]
    ring
  invFun Q := ⟨suRealDecompIm n Q.1, suRealDecompIm_mem_cartan n ⟨Q.2.1, Q.2.2.1⟩⟩
  left_inv P := by
    apply Subtype.ext
    ext i j
    simp
  right_inv Q := by
    apply Subtype.ext
    ext i j
    have hre : (Q.1 i j).re = 0 := Q.2.2.2 i j
    have hdecomp := (Complex.re_add_im (Q.1 i j)).symm
    rw [hre, Complex.ofReal_zero, zero_add] at hdecomp
    simpa [mul_comm] using hdecomp.symm

@[simp]
theorem weylTangentIso_apply_coe (n : ℕ) (P : compactDualCartanSubmodule n) :
    (weylTangentIso n P : Matrix (Fin n) (Fin n) ℂ) = Complex.I • realToComplexMat n P.1 :=
  rfl

@[simp]
theorem weylTangentIso_symm_apply_coe (n : ℕ) (Q : compactDualImagCartanSubmodule n) :
    ((weylTangentIso n).symm Q : Matrix (Fin n) (Fin n) ℝ) = suRealDecompIm n Q.1 :=
  rfl

/-- Orthogonal conjugation endomorphism $P \mapsto k P k^\top$ on $\mathfrak{p}_n(\mathbb{R})$ for
any orthogonal matrix $k \in M_n(\mathbb{R})$ satisfying $k k^\top = 1$. -/
@[expose]
def weylUnitaryConjCartanReal (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1) :
    compactDualCartanSubmodule n →ₗ[ℝ] compactDualCartanSubmodule n where
  toFun P := ⟨k * P.1 * kᵀ, by
    have hk' : kᵀ * k = 1 := mul_eq_one_comm.mp hk
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, P.2.1, mul_assoc]
    · rw [Matrix.trace_mul_comm (k * P.1) kᵀ, ← mul_assoc, hk', one_mul, P.2.2]⟩
  map_add' P₁ P₂ := by
    apply Subtype.ext
    simp [mul_add, add_mul]
  map_smul' c P := by
    apply Subtype.ext
    simp

@[simp]
theorem weylUnitaryConjCartanReal_apply_coe (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ)
    (hk : k * kᵀ = 1) (P : compactDualCartanSubmodule n) :
    (weylUnitaryConjCartanReal n k hk P : Matrix (Fin n) (Fin n) ℝ) = k * P.1 * kᵀ :=
  rfl

/-- Orthogonal conjugation endomorphism $Q \mapsto k Q k^\top$ on $i\,\mathfrak{p}_n(\mathbb{R})$
for any orthogonal matrix $k \in M_n(\mathbb{R})$ satisfying $k k^\top = 1$. -/
@[expose]
noncomputable def weylUnitaryConjCartanImag (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ)
    (hk : k * kᵀ = 1) :
    compactDualImagCartanSubmodule n →ₗ[ℝ] compactDualImagCartanSubmodule n where
  toFun Q := ⟨realToComplexMat n k * Q.1 * realToComplexMat n kᵀ, by
    have hk' : kᵀ * k = 1 := mul_eq_one_comm.mp hk
    have hkC : realToComplexMat n kᵀ * realToComplexMat n k = 1 := by
      rw [← realToComplexMat_mul, hk', realToComplexMat_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, realToComplexMat_conjTranspose,
        realToComplexMat_conjTranspose, Matrix.transpose_transpose, Q.2.1]
      simp [mul_assoc]
    · rw [Matrix.trace_mul_comm (realToComplexMat n k * Q.1) (realToComplexMat n kᵀ),
        ← mul_assoc, hkC, one_mul, Q.2.2.1]
    · intro i j
      simp only [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum, realToComplexMat_apply,
        Matrix.transpose_apply]
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro a _
      have hre : (Q.1 a b).re = 0 := Q.2.2.2 a b
      simp [Complex.mul_re, hre]⟩
  map_add' Q₁ Q₂ := by
    apply Subtype.ext
    simp [mul_add, add_mul]
  map_smul' c Q := by
    apply Subtype.ext
    simp

@[simp]
theorem weylUnitaryConjCartanImag_apply_coe (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ)
    (hk : k * kᵀ = 1) (Q : compactDualImagCartanSubmodule n) :
    (weylUnitaryConjCartanImag n k hk Q : Matrix (Fin n) (Fin n) ℂ) =
      realToComplexMat n k * Q.1 * realToComplexMat n kᵀ :=
  rfl

/-- Orthogonal conjugation equivariance of `weylTangentIso`:
$i(k P k^\top) = k (i P) k^\top$ for all $k \in M_n(\mathbb{R})$ with $k k^\top = 1$. -/
theorem weylTangentIso_conj_equivariant (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ)
    (hk : k * kᵀ = 1) (P : compactDualCartanSubmodule n) :
    weylTangentIso n (weylUnitaryConjCartanReal n k hk P) =
      weylUnitaryConjCartanImag n k hk (weylTangentIso n P) := by
  apply Subtype.ext
  rw [weylTangentIso_apply_coe, weylUnitaryConjCartanImag_apply_coe, weylTangentIso_apply_coe,
    weylUnitaryConjCartanReal_apply_coe, realToComplexMat_mul, realToComplexMat_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Orthogonal conjugation equivariance of `(weylTangentIso n).symm`. -/
theorem weylTangentIso_symm_conj_equivariant (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ)
    (hk : k * kᵀ = 1) (Q : compactDualImagCartanSubmodule n) :
    (weylTangentIso n).symm (weylUnitaryConjCartanImag n k hk Q) =
      weylUnitaryConjCartanReal n k hk ((weylTangentIso n).symm Q) := by
  apply (weylTangentIso n).injective
  rw [LinearEquiv.apply_symm_apply, weylTangentIso_conj_equivariant,
    LinearEquiv.apply_symm_apply]

/-- Linear-map-level equivariance identity $(i\,\cdot)^{-1} \circ \mathrm{Ad}(k) =
\mathrm{Ad}(k) \circ (i\,\cdot)^{-1}$. -/
theorem weylTangentIso_symm_comp_conj (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1) :
    (weylTangentIso n).symm.toLinearMap.comp (weylUnitaryConjCartanImag n k hk) =
      (weylUnitaryConjCartanReal n k hk).comp (weylTangentIso n).symm.toLinearMap := by
  ext Q : 1
  exact weylTangentIso_symm_conj_equivariant n k hk Q

/-- Linear-map-level equivariance identity $(i\,\cdot) \circ \mathrm{Ad}(k) =
\mathrm{Ad}(k) \circ (i\,\cdot)$. -/
theorem weylTangentIso_comp_conj (n : ℕ) (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1) :
    (weylTangentIso n).toLinearMap.comp (weylUnitaryConjCartanReal n k hk) =
      (weylUnitaryConjCartanImag n k hk).comp (weylTangentIso n).toLinearMap := by
  ext P : 1
  exact weylTangentIso_conj_equivariant n k hk P

/-- The $\mathbb{R}$-submodule
$(\bigwedge^q \mathfrak{p}_n(\mathbb{R})^*)^{\mathrm{SO}_n(\mathbb{R})}$ of
$\mathrm{SO}_n(\mathbb{R})$-invariant alternating $q$-forms on $\mathfrak{p}_n(\mathbb{R})$. -/
@[expose]
def weylUnitaryInvRealSubmodule (n q : ℕ) :
    Submodule ℝ ((compactDualCartanSubmodule n) [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := {ω | ∀ (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1),
    k.det = 1 → ω.compLinearMap (weylUnitaryConjCartanReal n k hk) = ω}
  zero_mem' := by
    intro k hk _
    exact AlternatingMap.zero_compLinearMap (weylUnitaryConjCartanReal n k hk)
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    intro k hk hdet
    rw [AlternatingMap.add_compLinearMap, h₁ k hk hdet, h₂ k hk hdet]
  smul_mem' c {ω} hω := by
    intro k hk hdet
    ext v
    simp only [smul_apply, AlternatingMap.compLinearMap_apply]
    have hv : (ω.compLinearMap (weylUnitaryConjCartanReal n k hk)) v = ω v := by
      rw [hω k hk hdet]
    rw [AlternatingMap.compLinearMap_apply] at hv
    rw [hv]

theorem mem_weylUnitaryInvRealSubmodule_iff (n q : ℕ)
    (ω : (compactDualCartanSubmodule n) [⋀^Fin q]→ₗ[ℝ] ℝ) :
    ω ∈ weylUnitaryInvRealSubmodule n q ↔
      ∀ (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1),
        k.det = 1 → ω.compLinearMap (weylUnitaryConjCartanReal n k hk) = ω :=
  Iff.rfl

/-- The $\mathbb{R}$-submodule
$(\bigwedge^q (i\,\mathfrak{p}_n(\mathbb{R}))^*)^{\mathrm{SO}_n(\mathbb{R})}$ of
$\mathrm{SO}_n(\mathbb{R})$-invariant alternating $q$-forms on
$i\,\mathfrak{p}_n(\mathbb{R})$. -/
@[expose]
noncomputable def weylUnitaryInvImagSubmodule (n q : ℕ) :
    Submodule ℝ ((compactDualImagCartanSubmodule n) [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := {η | ∀ (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1),
    k.det = 1 → η.compLinearMap (weylUnitaryConjCartanImag n k hk) = η}
  zero_mem' := by
    intro k hk _
    exact AlternatingMap.zero_compLinearMap (weylUnitaryConjCartanImag n k hk)
  add_mem' {η₁ η₂} h₁ h₂ := by
    intro k hk hdet
    rw [AlternatingMap.add_compLinearMap, h₁ k hk hdet, h₂ k hk hdet]
  smul_mem' c {η} hη := by
    intro k hk hdet
    ext v
    simp only [smul_apply, AlternatingMap.compLinearMap_apply]
    have hv : (η.compLinearMap (weylUnitaryConjCartanImag n k hk)) v = η v := by
      rw [hη k hk hdet]
    rw [AlternatingMap.compLinearMap_apply] at hv
    rw [hv]

theorem mem_weylUnitaryInvImagSubmodule_iff (n q : ℕ)
    (η : (compactDualImagCartanSubmodule n) [⋀^Fin q]→ₗ[ℝ] ℝ) :
    η ∈ weylUnitaryInvImagSubmodule n q ↔
      ∀ (k : Matrix (Fin n) (Fin n) ℝ) (hk : k * kᵀ = 1),
        k.det = 1 → η.compLinearMap (weylUnitaryConjCartanImag n k hk) = η :=
  Iff.rfl

/-- **Weyl's cochain isomorphism** between $\mathrm{SO}_n(\mathbb{R})$-invariant alternating
$q$-forms on $\mathfrak{p}_n(\mathbb{R})$ and on $i\,\mathfrak{p}_n(\mathbb{R})$ for arbitrary
$n, q \in \mathbb{N}$, induced via `AlternatingMap.compLinearMap` along `weylTangentIso`. -/
@[expose]
noncomputable def weylCochainIso (n q : ℕ) :
    weylUnitaryInvRealSubmodule n q ≃ₗ[ℝ] weylUnitaryInvImagSubmodule n q where
  toFun ω := ⟨ω.1.compLinearMap (weylTangentIso n).symm.toLinearMap, by
    intro k hk hdet
    rw [AlternatingMap.compLinearMap_assoc, weylTangentIso_symm_comp_conj,
      ← AlternatingMap.compLinearMap_assoc, ω.2 k hk hdet]⟩
  map_add' ω₁ ω₂ := by
    apply Subtype.ext
    exact AlternatingMap.add_compLinearMap ω₁.1 ω₂.1 (weylTangentIso n).symm.toLinearMap
  map_smul' c ω := by
    apply Subtype.ext
    ext v
    rfl
  invFun η := ⟨η.1.compLinearMap (weylTangentIso n).toLinearMap, by
    intro k hk hdet
    rw [AlternatingMap.compLinearMap_assoc, weylTangentIso_comp_conj,
      ← AlternatingMap.compLinearMap_assoc, η.2 k hk hdet]⟩
  left_inv ω := by
    apply Subtype.ext
    ext v
    simp [AlternatingMap.compLinearMap_apply]
  right_inv η := by
    apply Subtype.ext
    ext v
    simp [AlternatingMap.compLinearMap_apply]

@[simp]
theorem weylCochainIso_apply_coe (n q : ℕ) (ω : weylUnitaryInvRealSubmodule n q) :
    (weylCochainIso n q ω : (compactDualImagCartanSubmodule n) [⋀^Fin q]→ₗ[ℝ] ℝ) =
      ω.1.compLinearMap (weylTangentIso n).symm.toLinearMap :=
  rfl

@[simp]
theorem weylCochainIso_symm_apply_coe (n q : ℕ) (η : weylUnitaryInvImagSubmodule n q) :
    ((weylCochainIso n q).symm η : (compactDualCartanSubmodule n) [⋀^Fin q]→ₗ[ℝ] ℝ) =
      η.1.compLinearMap (weylTangentIso n).toLinearMap :=
  rfl

/-- Matrix-list product scaling under $X \mapsto i X$:
$(i X_1)\cdots(i X_m) = i^m\,(X_1\cdots X_m)$. -/
theorem weylUnitaryListProd_smul_I (n : ℕ) (L : List (Matrix (Fin n) (Fin n) ℝ)) :
    (L.map fun X => Complex.I • realToComplexMat n X).prod =
      (Complex.I ^ L.length) • realToComplexMat n L.prod := by
  induction L with
  | nil =>
    simp
  | cons X xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.prod_cons, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ', realToComplexMat_mul]

/-- Ordered $q$-fold product scaling for a `Fin q`-indexed family $P_r \mapsto i P_r$. -/
theorem weylUnitaryOfFnProd_smul_I (n q : ℕ) (P : Fin q → Matrix (Fin n) (Fin n) ℝ) :
    (List.ofFn fun r => Complex.I • realToComplexMat n (P r)).prod =
      (Complex.I ^ q) • realToComplexMat n (List.ofFn P).prod := by
  have hmap : (List.ofFn fun r => Complex.I • realToComplexMat n (P r)) =
      (List.ofFn P).map (fun X => Complex.I • realToComplexMat n X) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, weylUnitaryListProd_smul_I, List.length_ofFn]

/-- **Complex trace scaling under Weyl's unitary trick**:
$\mathrm{tr}((i P_1)\cdots(i P_q)) = i^q\,\mathrm{tr}(P_1\cdots P_q)$ for all
$n, q \in \mathbb{N}$. -/
theorem weylUnitaryTraceScaling (n q : ℕ) (P : Fin q → Matrix (Fin n) (Fin n) ℝ) :
    ((List.ofFn fun r => Complex.I • realToComplexMat n (P r)).prod).trace =
      Complex.I ^ q * (((List.ofFn P).prod).trace : ℂ) := by
  rw [weylUnitaryOfFnProd_smul_I, Matrix.trace_smul, realToComplexMat_trace, smul_eq_mul]

/-- Periodicity $i^{4j+1} = i$ in Borel's stable cohomology degrees $q = 4j + 1$. -/
@[scoped simp]
theorem weylUnitaryIPow_four_mul_add_one (j : ℕ) :
    Complex.I ^ (4 * j + 1) = Complex.I := by
  rw [pow_add, pow_one, pow_mul, Complex.I_pow_four, one_pow, one_mul]

/-- Periodicity $i^{4j+3} = -i$ in complementary odd degrees $q = 4j + 3$. -/
@[scoped simp]
theorem weylUnitaryIPow_four_mul_add_three (j : ℕ) :
    Complex.I ^ (4 * j + 3) = -Complex.I := by
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_pow_three]

/-- Specialization of `weylUnitaryTraceScaling` to Borel's stable odd degrees $q = 4j + 1$:
$\mathrm{tr}((i P_1)\cdots(i P_{4j+1})) = i\,\mathrm{tr}(P_1\cdots P_{4j+1})$. -/
theorem weylUnitaryTraceScaling_borelDegree (n j : ℕ)
    (P : Fin (4 * j + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ((List.ofFn fun r => Complex.I • realToComplexMat n (P r)).prod).trace =
      Complex.I * (((List.ofFn P).prod).trace : ℂ) := by
  rw [weylUnitaryTraceScaling, weylUnitaryIPow_four_mul_add_one]

/-! ### 5. Concrete $n = 2, 3$ witnesses, invariant Euler $2$-form, and sharpness dichotomy -/

/-- Parametrized $2 \times 2$ Cartan membership criterion
$\bigl(\begin{smallmatrix}a & b\\ b & -a\end{smallmatrix}\bigr) \in \mathfrak{p}_2(\mathbb{R})$. -/
theorem weylUnitaryCartanTwo_mem (a b : ℝ) :
    Matrix.of ![![a, b], ![b, -a]] ∈ compactDualCartanSubmodule 2 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  · simp [Matrix.trace, Fin.sum_univ_two]

/-- Explicit nonzero rotation generator $J_2 = \bigl(\begin{smallmatrix}0 & -1\\ 1 & 0
\end{smallmatrix}\bigr) \in \mathfrak{so}_2(\mathbb{R})$. -/
private def weylUnitaryWitnessSo2 : compactDualSoSubmodule 2 :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by
    rw [mem_compactDualSoSubmodule_iff]
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp⟩

private theorem weylUnitaryWitnessSo2_ne_zero : weylUnitaryWitnessSo2 ≠ 0 := by
  intro h
  have h10 : weylUnitaryWitnessSo2.1 1 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 :=
    congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
  norm_num [weylUnitaryWitnessSo2] at h10

/-- Explicit nonzero element in $\mathfrak{so}_3(\mathbb{R})$. -/
private def weylUnitaryWitnessSo3 : compactDualSoSubmodule 3 :=
  ⟨Matrix.single 1 0 (1 : ℝ) - Matrix.single 0 1 (1 : ℝ), by
    rw [mem_compactDualSoSubmodule_iff, Matrix.transpose_sub]
    simp [sub_eq_add_neg]⟩

private theorem weylUnitaryWitnessSo3_ne_zero : weylUnitaryWitnessSo3 ≠ 0 := by
  intro h
  have h10 : weylUnitaryWitnessSo3.1 1 0 = (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 :=
    congr_fun (congr_fun (congr_arg Subtype.val h) 1) 0
  simp [weylUnitaryWitnessSo3] at h10

/-- Diagonal Cartan basis matrix $H_2 = \mathrm{diag}(1, -1) \in \mathfrak{p}_2(\mathbb{R})$. -/
private def weylUnitaryWitnessCartan2Diag : compactDualCartanSubmodule 2 :=
  ⟨Matrix.of ![![1, 0], ![0, -1]], weylUnitaryCartanTwo_mem 1 0⟩

private theorem weylUnitaryWitnessCartan2Diag_ne_zero : weylUnitaryWitnessCartan2Diag ≠ 0 := by
  intro h
  have h00 : weylUnitaryWitnessCartan2Diag.1 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
    congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
  norm_num [weylUnitaryWitnessCartan2Diag] at h00

/-- Off-diagonal symmetric Cartan basis matrix $E_2 = \bigl(\begin{smallmatrix}0 & 1\\ 1 & 0
\end{smallmatrix}\bigr) \in \mathfrak{p}_2(\mathbb{R})$. -/
private def weylUnitaryWitnessCartan2Off : compactDualCartanSubmodule 2 :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], by simpa using weylUnitaryCartanTwo_mem 0 1⟩

private theorem weylUnitaryWitnessCartan2Off_ne_zero : weylUnitaryWitnessCartan2Off ≠ 0 := by
  intro h
  have h01 : weylUnitaryWitnessCartan2Off.1 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
    congr_fun (congr_fun (congr_arg Subtype.val h) 0) 1
  norm_num [weylUnitaryWitnessCartan2Off] at h01

/-- Explicit nonzero symmetric trace-free matrix in $\mathfrak{p}_3(\mathbb{R})$. -/
private def weylUnitaryWitnessCartan3 : compactDualCartanSubmodule 3 :=
  ⟨Matrix.single 0 0 (1 : ℝ) - Matrix.single 2 2 (1 : ℝ), by
    refine ⟨?_, ?_⟩
    · simp [Matrix.transpose_sub]
    · simp [Matrix.trace_sub]⟩

private theorem weylUnitaryWitnessCartan3_ne_zero : weylUnitaryWitnessCartan3 ≠ 0 := by
  intro h
  have h00 : weylUnitaryWitnessCartan3.1 0 0 = (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 :=
    congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
  simp [weylUnitaryWitnessCartan3] at h00

/-- Explicit nonzero element in $\mathfrak{su}_2$ combining real skew-symmetric and imaginary
Cartan components via `suRealDecompEquiv 2`. -/
private noncomputable def weylUnitaryWitnessSu2 : compactDualSuSubmodule 2 :=
  suRealDecompEquiv 2 (weylUnitaryWitnessSo2, weylUnitaryWitnessCartan2Diag)

private theorem weylUnitaryWitnessSu2_ne_zero : weylUnitaryWitnessSu2 ≠ 0 := by
  intro h
  have hinj := (suRealDecompEquiv 2).injective (h.trans (map_zero _).symm)
  exact weylUnitaryWitnessSo2_ne_zero (congr_arg Prod.fst hinj)

/-- Explicit nonzero element in $\mathfrak{su}_3$ combining real skew-symmetric and imaginary
Cartan components via `suRealDecompEquiv 3`. -/
private noncomputable def weylUnitaryWitnessSu3 : compactDualSuSubmodule 3 :=
  suRealDecompEquiv 3 (weylUnitaryWitnessSo3, weylUnitaryWitnessCartan3)

private theorem weylUnitaryWitnessSu3_ne_zero : weylUnitaryWitnessSu3 ≠ 0 := by
  intro h
  have hinj := (suRealDecompEquiv 3).injective (h.trans (map_zero _).symm)
  exact weylUnitaryWitnessSo3_ne_zero (congr_arg Prod.fst hinj)

/-- Explicit nonzero element in $\mathfrak{sl}_2(\mathbb{C})$ with nontrivial skew-Hermitian and
Hermitian parts. -/
private noncomputable def weylUnitaryWitnessSl2Complex : slComplexSplitSubmodule 2 :=
  (slComplexSplitEquiv 2).symm (weylUnitaryWitnessSu2, weylUnitaryWitnessSu2)

private theorem weylUnitaryWitnessSl2Complex_ne_zero : weylUnitaryWitnessSl2Complex ≠ 0 := by
  intro h
  have hinj := (slComplexSplitEquiv 2).symm.injective (h.trans (map_zero _).symm)
  exact weylUnitaryWitnessSu2_ne_zero (congr_arg Prod.fst hinj)

/-- Explicit nonzero element in $\mathfrak{sl}_3(\mathbb{C})$ with nontrivial skew-Hermitian and
Hermitian parts. -/
private noncomputable def weylUnitaryWitnessSl3Complex : slComplexSplitSubmodule 3 :=
  (slComplexSplitEquiv 3).symm (weylUnitaryWitnessSu3, weylUnitaryWitnessSu3)

private theorem weylUnitaryWitnessSl3Complex_ne_zero : weylUnitaryWitnessSl3Complex ≠ 0 := by
  intro h
  have hinj := (slComplexSplitEquiv 3).symm.injective (h.trans (map_zero _).symm)
  exact weylUnitaryWitnessSu3_ne_zero (congr_arg Prod.fst hinj)

/-- Explicit nonzero element in $i\,\mathfrak{p}_2(\mathbb{R})$. -/
private noncomputable def weylUnitaryWitnessImagCartan2 : compactDualImagCartanSubmodule 2 :=
  weylTangentIso 2 weylUnitaryWitnessCartan2Diag

private theorem weylUnitaryWitnessImagCartan2_ne_zero : weylUnitaryWitnessImagCartan2 ≠ 0 := by
  intro h
  exact weylUnitaryWitnessCartan2Diag_ne_zero
    ((weylTangentIso 2).injective (h.trans (map_zero _).symm))

/-- Explicit nonzero element in $i\,\mathfrak{p}_3(\mathbb{R})$. -/
private noncomputable def weylUnitaryWitnessImagCartan3 : compactDualImagCartanSubmodule 3 :=
  weylTangentIso 3 weylUnitaryWitnessCartan3

private theorem weylUnitaryWitnessImagCartan3_ne_zero : weylUnitaryWitnessImagCartan3 ≠ 0 := by
  intro h
  exact weylUnitaryWitnessCartan3_ne_zero
    ((weylTangentIso 3).injective (h.trans (map_zero _).symm))

/-- Constant unit $0$-form in
$(\bigwedge^0 \mathfrak{p}_n(\mathbb{R})^*)^{\mathrm{SO}_n(\mathbb{R})}$ for every
$n \in \mathbb{N}$. -/
@[expose]
def weylUnitaryConstZeroFormReal (n : ℕ) : weylUnitaryInvRealSubmodule n 0 :=
  ⟨AlternatingMap.constOfIsEmpty ℝ (compactDualCartanSubmodule n) (Fin 0) (1 : ℝ), by
    intro k hk _
    ext v
    rfl⟩

theorem weylUnitaryConstZeroFormReal_ne_zero (n : ℕ) :
    weylUnitaryConstZeroFormReal n ≠ 0 := by
  intro h
  have hv := congr_arg (fun ω : weylUnitaryInvRealSubmodule n 0 => ω.1 Fin.elim0) h
  norm_num [weylUnitaryConstZeroFormReal] at hv

/-- Constant unit $0$-form in
$(\bigwedge^0 (i\,\mathfrak{p}_n(\mathbb{R}))^*)^{\mathrm{SO}_n(\mathbb{R})}$ obtained via
`weylCochainIso n 0`. -/
@[expose]
noncomputable def weylUnitaryConstZeroFormImag (n : ℕ) : weylUnitaryInvImagSubmodule n 0 :=
  weylCochainIso n 0 (weylUnitaryConstZeroFormReal n)

theorem weylUnitaryConstZeroFormImag_ne_zero (n : ℕ) :
    weylUnitaryConstZeroFormImag n ≠ 0 := by
  intro h
  exact weylUnitaryConstZeroFormReal_ne_zero n
    ((weylCochainIso n 0).injective (h.trans (map_zero _).symm))

/-- The geometric $\mathrm{SO}_2(\mathbb{R})$-invariant Euler/area alternating $2$-form
$\omega_{\mathrm{Euler}}(P_1, P_2) = [P_1, P_2]_{0, 1}$ on $\mathfrak{p}_2(\mathbb{R})$
(tangent space to the hyperbolic plane $\mathrm{SL}_2(\mathbb{R})/\mathrm{SO}_2(\mathbb{R})$). -/
@[expose]
def weylUnitaryEulerTwoFormReal : weylUnitaryInvRealSubmodule 2 2 :=
  ⟨{ toFun := fun v => ((v 0).1 * (v 1).1 - (v 1).1 * (v 0).1) 0 1
     map_update_add' := by
       intro _ v i x y
       fin_cases i
       · simp [Matrix.mul_apply, Fin.sum_univ_two]
         ring
       · simp [Matrix.mul_apply, Fin.sum_univ_two]
         ring
     map_update_smul' := by
       intro _ v i c x
       fin_cases i
       · simp [Matrix.mul_apply, Fin.sum_univ_two]
         ring
       · simp [Matrix.mul_apply, Fin.sum_univ_two]
         ring
     map_eq_zero_of_eq' := by
       intro v i j hv hij
       fin_cases i
       · fin_cases j
         · exact absurd rfl hij
         · dsimp at hv
           rw [hv, sub_self, Matrix.zero_apply]
       · fin_cases j
         · dsimp at hv
           rw [hv, sub_self, Matrix.zero_apply]
         · exact absurd rfl hij }, by
    intro k hk hdet
    have hk' : kᵀ * k = 1 := mul_eq_one_comm.mp hk
    ext v
    change ((k * (v 0).1 * kᵀ) * (k * (v 1).1 * kᵀ) -
        (k * (v 1).1 * kᵀ) * (k * (v 0).1 * kᵀ)) 0 1 =
      ((v 0).1 * (v 1).1 - (v 1).1 * (v 0).1) 0 1
    have hmul : (k * (v 0).1 * kᵀ) * (k * (v 1).1 * kᵀ) -
        (k * (v 1).1 * kᵀ) * (k * (v 0).1 * kᵀ) =
        k * ((v 0).1 * (v 1).1 - (v 1).1 * (v 0).1) * kᵀ := by
      have h01 : (k * (v 0).1 * kᵀ) * (k * (v 1).1 * kᵀ) = k * ((v 0).1 * (v 1).1) * kᵀ := by
        calc
          (k * (v 0).1 * kᵀ) * (k * (v 1).1 * kᵀ) =
              k * (v 0).1 * (kᵀ * k) * (v 1).1 * kᵀ := by
            simp [mul_assoc]
          _ = k * ((v 0).1 * (v 1).1) * kᵀ := by
            rw [hk', mul_one]
            simp [mul_assoc]
      have h10 : (k * (v 1).1 * kᵀ) * (k * (v 0).1 * kᵀ) = k * ((v 1).1 * (v 0).1) * kᵀ := by
        calc
          (k * (v 1).1 * kᵀ) * (k * (v 0).1 * kᵀ) =
              k * (v 1).1 * (kᵀ * k) * (v 0).1 * kᵀ := by
            simp [mul_assoc]
          _ = k * ((v 1).1 * (v 0).1) * kᵀ := by
            rw [hk', mul_one]
            simp [mul_assoc]
      rw [h01, h10, mul_sub, sub_mul]
    rw [hmul]
    set A : Matrix (Fin 2) (Fin 2) ℝ := (v 0).1 * (v 1).1 - (v 1).1 * (v 0).1
    have hA : A ∈ compactDualSoSubmodule 2 :=
      compactDualCartanSubmodule_lie_mem_so 2 (v 0).2 (v 1).2
    have hA00 : A 0 0 = 0 := by
      have h : Aᵀ 0 0 = (-A) 0 0 := congr_fun (congr_fun hA 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have hA11 : A 1 1 = 0 := by
      have h : Aᵀ 1 1 = (-A) 1 1 := congr_fun (congr_fun hA 1) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have hA10 : A 1 0 = -A 0 1 := by
      have h : Aᵀ 0 1 = (-A) 0 1 := congr_fun (congr_fun hA 0) 1
      simpa using h
    have hdet2 : k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 := by
      rw [← Matrix.det_fin_two, hdet]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hA00, hA11, hA10]
    linear_combination A 0 1 * hdet2⟩

theorem weylUnitaryEulerTwoFormReal_ne_zero : weylUnitaryEulerTwoFormReal ≠ 0 := by
  intro h
  have hv : weylUnitaryEulerTwoFormReal.1
      ![weylUnitaryWitnessCartan2Diag, weylUnitaryWitnessCartan2Off] = 0 := by
    rw [h]
    rfl
  norm_num [weylUnitaryEulerTwoFormReal, weylUnitaryWitnessCartan2Diag,
    weylUnitaryWitnessCartan2Off, Matrix.mul_apply, Fin.sum_univ_two] at hv

/-- Compact-dual $\mathrm{SO}_2(\mathbb{R})$-invariant Euler/area $2$-form on
$i\,\mathfrak{p}_2(\mathbb{R})$ (tangent space to
$S^2 \cong \mathrm{SU}_2/\mathrm{SO}_2(\mathbb{R})$) transferred via `weylCochainIso 2 2`. -/
@[expose]
noncomputable def weylUnitaryEulerTwoFormImag : weylUnitaryInvImagSubmodule 2 2 :=
  weylCochainIso 2 2 weylUnitaryEulerTwoFormReal

theorem weylUnitaryEulerTwoFormImag_ne_zero : weylUnitaryEulerTwoFormImag ≠ 0 := by
  intro h
  exact weylUnitaryEulerTwoFormReal_ne_zero
    ((weylCochainIso 2 2).injective (h.trans (map_zero _).symm))

/-- Low-rank degeneracy ($n \le 1$): every matrix in $\mathfrak{p}_n(\mathbb{R})$ vanishes for
$n \le 1$, so `weylCompactMapReal n` trivially preserves Cartan commutators when $n \le 1$. -/
theorem weylCompactMapReal_lie_compat_of_le_one {n : ℕ} (hn : n ≤ 1)
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ}
    (hP₁ : P₁ ∈ compactDualCartanSubmodule n) (_hP₂ : P₂ ∈ compactDualCartanSubmodule n) :
    weylCompactMapReal n ⁅P₁, P₂⁆ 0 =
      ⁅weylCompactMapReal n 0 P₁, weylCompactMapReal n 0 P₂⁆ := by
  have hP₁_zero : P₁ = 0 := by
    ext i j
    have hij : i = j := by
      omega
    subst hij
    have htr : P₁.trace = P₁ i i := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_eq_single i]
      · intro b _ hbi
        exfalso
        omega
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp only [Matrix.zero_apply]
    linarith [hP₁.2]
  subst hP₁_zero
  simp [Ring.lie_def]

/-- **Sharpness counterexample ($n = 2$)**: `weylCompactMapReal 2` is NOT a Lie algebra
homomorphism from $\mathfrak{sl}_2(\mathbb{R}) = \mathfrak{so}_2(\mathbb{R}) \oplus
\mathfrak{p}_2(\mathbb{R})$ to $\mathfrak{su}_2$, because for
$H_2, E_2 \in \mathfrak{p}_2(\mathbb{R})$ we have $[H_2, E_2] \neq 0$ whereas
$[i H_2, i E_2] = -[H_2, E_2]$ flips sign. -/
theorem weylCompactMapReal_exists_lie_mismatch_two :
    ∃ P₁ ∈ compactDualCartanSubmodule 2,
      ∃ P₂ ∈ compactDualCartanSubmodule 2,
        weylCompactMapReal 2 ⁅P₁, P₂⁆ 0 ≠
          ⁅weylCompactMapReal 2 0 P₁, weylCompactMapReal 2 0 P₂⁆ := by
  refine ⟨weylUnitaryWitnessCartan2Diag.1, weylUnitaryWitnessCartan2Diag.2,
    weylUnitaryWitnessCartan2Off.1, weylUnitaryWitnessCartan2Off.2, ?_⟩
  rw [weylCompactMapReal_pure_imag_lie, weylCompactMapReal_zero_right]
  intro hEq
  have h01 := congr_arg Complex.re (congr_fun (congr_fun hEq 0) 1)
  norm_num [Ring.lie_def, weylUnitaryWitnessCartan2Diag, weylUnitaryWitnessCartan2Off,
    Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- **Sharp rank threshold ($n \ge 2$)**: in every dimension $n \ge 2$, the real Weyl map
`weylCompactMapReal n` fails to preserve Lie brackets on the Cartan complement
$\mathfrak{p}_n(\mathbb{R})$. -/
theorem weylCompactMapReal_exists_lie_mismatch_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ P₁ ∈ compactDualCartanSubmodule n,
      ∃ P₂ ∈ compactDualCartanSubmodule n,
        weylCompactMapReal n ⁅P₁, P₂⁆ 0 ≠
          ⁅weylCompactMapReal n 0 P₁, weylCompactMapReal n 0 P₂⁆ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv := congr_arg Fin.val h
    norm_num [i₀, i₁] at hv
  let P₁ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.single i₀ i₀ (1 : ℝ) - Matrix.single i₁ i₁ (1 : ℝ)
  let P₂ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.single i₀ i₁ (1 : ℝ) + Matrix.single i₁ i₀ (1 : ℝ)
  have hP₁ : P₁ ∈ compactDualCartanSubmodule n := by
    refine ⟨?_, ?_⟩
    · simp [P₁, Matrix.transpose_sub]
    · simp [P₁, Matrix.trace_sub]
  have hP₂ : P₂ ∈ compactDualCartanSubmodule n := by
    refine ⟨?_, ?_⟩
    · simp [P₂, Matrix.transpose_add, add_comm]
    · simp [P₂, Matrix.trace_add, hi01, hi01.symm]
  refine ⟨P₁, hP₁, P₂, hP₂, ?_⟩
  rw [weylCompactMapReal_pure_imag_lie, weylCompactMapReal_zero_right]
  intro hEq
  have h01 := congr_arg Complex.re (congr_fun (congr_fun hEq i₀) i₁)
  simp only [Matrix.neg_apply, Complex.neg_re, realToComplexMat_re] at h01
  have hcomm : (⁅P₁, P₂⁆ : Matrix (Fin n) (Fin n) ℝ) i₀ i₁ = 2 := by
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hmul1 : (∑ k : Fin n, P₁ i₀ k * P₂ k i₁) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [P₁, P₂, hi01, hi01.symm]
      · intro k _ hk0
        have hleft : P₁ i₀ k = 0 := by
          simp [P₁, hk0.symm, hi01.symm]
        rw [hleft, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    have hmul2 : (∑ k : Fin n, P₂ i₀ k * P₁ k i₁) = -1 := by
      rw [Finset.sum_eq_single i₁]
      · simp [P₁, P₂, hi01, hi01.symm]
      · intro k _ hk1
        have hright : P₁ k i₁ = 0 := by
          simp [P₁, hi01, hk1.symm]
        rw [hright, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ i₁) hmem
    linarith
  linarith

end PaperLib.NumberTheory.Iwasawa.BorelRegulator

end
