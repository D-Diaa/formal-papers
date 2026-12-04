module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Involutive Hermitian Gram Matrices, Congruence Pullbacks, and Modular Representation Counts

Algebraic and arithmetic foundations of involutive Hermitian Gram matrices over commutative rings
$(R, \sigma)$ following Shimura (1997, *Euler Products and Eisenstein Series*, CBMS Regional
Conference Series in Mathematics 93, Chapter 3, Sections 11--13):

1. **Involutive Hermitian Gram forms (`InvolutiveGramForm`):** rank-$r$ matrices $B \in M_r(R)$
   equipped with an involutive ring endomorphism $\sigma : R \to R$ ($\sigma^2 = \mathrm{id}_R$)
   satisfying $\sigma(B)^{\mathsf{T}} = B$, together with entrywise conjugate symmetry, fixed
   diagonal entries, fixed determinant $\sigma(\det B) = \det B$, additive structure, fixed-scalar
   rescaling (`scaleFixedGram`), scalar identity forms (`scalarIdentityGram`), and orthogonal block
   direct sums (`directSumGram`).
2. **Concrete unconditional ground instances:** the diagonal integer family (`diagonalIntGram`),
   the split rank-two hyperbolic plane (`rankTwoHyperbolicGram`, $\det = -1$), the positive-definite
   Eisenstein binary form (`eisensteinDiscThreeGram`, $\det = 3$), and the skew-off-diagonal
   Gaussian integer Hermitian plane (`gaussianHermitianPlaneGram`, $\det = 0$) over $\mathbb{Z}[i]$
   with nontrivial conjugation.
3. **Sesquilinear and quadratic evaluation (`hermitianSesquiEval`, `hermitianQuadEval`):**
   $\sigma$-conjugate symmetry $\sigma(B(u, v)) = B(v, u)$, fixed-subring invariance
   $\sigma(B[v]) = B[v]$ (`conj_hermitianQuadEval`), sesquilinearity in both arguments,
   parallelogram and polarization laws, and explicit positivity of `eisensteinDiscThreeGram`.
4. **Congruence pullbacks (`congruenceGram`):** contravariant right action
   $B[g] = \sigma(g)^{\mathsf{T}} B g$ satisfying $B[I_r] = B$ (`congruenceGram_one`),
   $B[g_1 g_2] = (B[g_1])[g_2]$ (`congruenceGram_mul`), invertibility under nonsingular matrices,
   evaluation pullback $B[g][v] = B[g v]$ (`hermitianQuadEval_congruenceGram`), and determinant norm
   scaling $\det(B[g]) = \sigma(\det g) \cdot (\det B) \cdot (\det g)$ (`det_congruenceGram`).
5. **Modular representation counts (`modQuadEval`, `zmodRepCount`, `modRepCount`):** residue-class
   counts $N(B, m, q) = \#\{v \in (\mathbb{Z}/q\mathbb{Z})^r \mid B[v] \equiv m \pmod q\}$,
   unit-modulus normalization (`modRepCount_one`), fiberwise partition of
   $(\mathbb{Z}/q\mathbb{Z})^r$, invariance under unimodular matrices over $\mathbb{Z}/q\mathbb{Z}$
   and $\mathrm{GL}_r(\mathbb{Z})$, orthogonal block sum-convolution, and exact Chinese Remainder
   multiplicativity $N(B, m, q_1 q_2) = N(B, m, q_1)\,N(B, m, q_2)$ (`modRepCount_coprime_mul`).
6. **Hypothesis sharpness (`exists_nonHermitian_conj_eval_ne`):** characterization of Hermitian
   matrix symmetry via sesquilinear conjugate symmetry, and explicit counterexample over
   $\mathbb{Z}[i] = \mathbb{Z}[\sqrt{-1}]$ showing that omitting $\sigma(B)^{\mathsf{T}} = B$ breaks
   invariance $\overline{B[v]} = B[v]$ already in rank $1$.

## Main declarations

* `UnitaryShimura.InvolutiveGramRing.InvolutiveGramForm`
* `UnitaryShimura.InvolutiveGramRing.scalarIdentityGram`
* `UnitaryShimura.InvolutiveGramRing.scaleFixedGram`
* `UnitaryShimura.InvolutiveGramRing.directSumGram`
* `UnitaryShimura.InvolutiveGramRing.diagonalIntGram`
* `UnitaryShimura.InvolutiveGramRing.rankTwoHyperbolicGram`
* `UnitaryShimura.InvolutiveGramRing.eisensteinDiscThreeGram`
* `UnitaryShimura.InvolutiveGramRing.gaussianHermitianPlaneGram`
* `UnitaryShimura.InvolutiveGramRing.hermitianSesquiEval`
* `UnitaryShimura.InvolutiveGramRing.hermitianQuadEval`
* `UnitaryShimura.InvolutiveGramRing.conj_hermitianQuadEval`
* `UnitaryShimura.InvolutiveGramRing.congruenceGram`
* `UnitaryShimura.InvolutiveGramRing.det_congruenceGram`
* `UnitaryShimura.InvolutiveGramRing.modRepCount`
* `UnitaryShimura.InvolutiveGramRing.modRepCount_coprime_mul`
* `UnitaryShimura.InvolutiveGramRing.exists_nonHermitian_conj_eval_ne`
-/

@[expose] public section

namespace UnitaryShimura.InvolutiveGramRing

open Finset Matrix

/-! ### Section 1: Involutive Hermitian Gram Forms and Algebraic Constructions -/

/-- An involutive Hermitian Gram form of rank `r` over a commutative ring `R` equipped with a ring
endomorphism `σ : R →+* R`, consisting of a matrix `gram : Matrix (Fin r) (Fin r) R` such that `σ`
is involutive (`σ (σ x) = x`) and `(gram.map σ).transpose = gram`. -/
structure InvolutiveGramForm (R : Type*) [CommRing R] (σ : R →+* R) (r : ℕ) where
  /-- Underlying `r × r` Gram matrix over `R`. -/
  gram : Matrix (Fin r) (Fin r) R
  /-- Involutive law `σ (σ x) = x` for the ring endomorphism `σ`. -/
  involutive_conj : Function.Involutive σ
  /-- Hermitian symmetry `(gram.map σ)ᵀ = gram`, meaning `σ (gram j i) = gram i j`. -/
  hermitian_symm : (gram.map σ).transpose = gram

section BasicCarrier

variable {R : Type*} [CommRing R] {σ : R →+* R} {r : ℕ}

/-- Two involutive Hermitian Gram forms over the same `(R, σ, r)` are equal when their underlying
Gram matrices agree. -/
theorem InvolutiveGramForm.ext {H₁ H₂ : InvolutiveGramForm R σ r}
    (h : H₁.gram = H₂.gram) : H₁ = H₂ := by
  cases H₁
  cases H₂
  congr

/-- Equality of involutive Hermitian Gram forms reduces to equality of their Gram matrices. -/
theorem InvolutiveGramForm.ext_iff {H₁ H₂ : InvolutiveGramForm R σ r} :
    H₁ = H₂ ↔ H₁.gram = H₂.gram := by
  constructor
  · intro h
    rw [h]
  · exact InvolutiveGramForm.ext

/-- Applying `σ` twice in the presence of an `InvolutiveGramForm` acts as the identity on `R`. -/
theorem InvolutiveGramForm.conj_conj (H : InvolutiveGramForm R σ r) (x : R) :
    σ (σ x) = x :=
  H.involutive_conj x

/-- Entrywise Hermitian symmetry: `σ` swaps the row and column indices of `H.gram`. -/
theorem InvolutiveGramForm.conj_gram_entry (H : InvolutiveGramForm R σ r) (i j : Fin r) :
    σ (H.gram i j) = H.gram j i := by
  have h := congr_fun (congr_fun H.hermitian_symm j) i
  simpa [Matrix.transpose_apply, Matrix.map_apply] using h

/-- Every diagonal entry of an involutive Hermitian Gram matrix is fixed by `σ`. -/
theorem InvolutiveGramForm.conj_diag_entry (H : InvolutiveGramForm R σ r) (i : Fin r) :
    σ (H.gram i i) = H.gram i i :=
  H.conj_gram_entry i i

/-- The determinant of any involutive Hermitian Gram matrix is fixed by `σ`. -/
theorem InvolutiveGramForm.conj_det (H : InvolutiveGramForm R σ r) :
    σ H.gram.det = H.gram.det := by
  have hmap : σ H.gram.det = (H.gram.map σ).det := by
    rw [← RingHom.mapMatrix_apply]
    exact RingHom.map_det σ H.gram
  rw [hmap]
  rw [← Matrix.det_transpose]
  rw [H.hermitian_symm]

end BasicCarrier

/-- The zero involutive Hermitian Gram form of rank `r` associated with an involutive ring
endomorphism `σ : R →+* R`. -/
def zeroGram (R : Type*) [CommRing R] (σ : R →+* R) (hσ : Function.Involutive σ) (r : ℕ) :
    InvolutiveGramForm R σ r where
  gram := 0
  involutive_conj := hσ
  hermitian_symm := by
    ext i j
    simp

/-- Underlying matrix of `zeroGram`. -/
@[scoped simp]
theorem zeroGram_gram (R : Type*) [CommRing R] (σ : R →+* R) (hσ : Function.Involutive σ)
    (r : ℕ) : (zeroGram R σ hσ r).gram = 0 :=
  rfl

section BasicCarrier

variable {R : Type*} [CommRing R] {σ : R →+* R} {r : ℕ}

/-- Negation of an involutive Hermitian Gram form. -/
def InvolutiveGramForm.neg (H : InvolutiveGramForm R σ r) : InvolutiveGramForm R σ r where
  gram := -H.gram
  involutive_conj := H.involutive_conj
  hermitian_symm := by
    ext i j
    simp [H.conj_gram_entry]

/-- Underlying matrix of `InvolutiveGramForm.neg`. -/
@[scoped simp]
theorem InvolutiveGramForm.neg_gram (H : InvolutiveGramForm R σ r) :
    H.neg.gram = -H.gram :=
  rfl

/-- Pointwise sum of two involutive Hermitian Gram forms of rank `r`. -/
def InvolutiveGramForm.add (H₁ H₂ : InvolutiveGramForm R σ r) : InvolutiveGramForm R σ r where
  gram := H₁.gram + H₂.gram
  involutive_conj := H₁.involutive_conj
  hermitian_symm := by
    ext i j
    simp [H₁.conj_gram_entry, H₂.conj_gram_entry]

/-- Underlying matrix of `InvolutiveGramForm.add`. -/
@[scoped simp]
theorem InvolutiveGramForm.add_gram (H₁ H₂ : InvolutiveGramForm R σ r) :
    (H₁.add H₂).gram = H₁.gram + H₂.gram :=
  rfl

/-- Pointwise difference of two involutive Hermitian Gram forms of rank `r`. -/
def InvolutiveGramForm.sub (H₁ H₂ : InvolutiveGramForm R σ r) : InvolutiveGramForm R σ r where
  gram := H₁.gram - H₂.gram
  involutive_conj := H₁.involutive_conj
  hermitian_symm := by
    ext i j
    simp [H₁.conj_gram_entry, H₂.conj_gram_entry]

/-- Underlying matrix of `InvolutiveGramForm.sub`. -/
@[scoped simp]
theorem InvolutiveGramForm.sub_gram (H₁ H₂ : InvolutiveGramForm R σ r) :
    (H₁.sub H₂).gram = H₁.gram - H₂.gram :=
  rfl

/-- Rescaling an involutive Hermitian Gram form by a scalar `c : R` fixed by `σ` (`σ c = c`). -/
def scaleFixedGram (H : InvolutiveGramForm R σ r) (c : R) (hc : σ c = c) :
    InvolutiveGramForm R σ r where
  gram := c • H.gram
  involutive_conj := H.involutive_conj
  hermitian_symm := by
    ext i j
    simp [hc, H.conj_gram_entry]

/-- Underlying matrix of `scaleFixedGram`. -/
@[scoped simp]
theorem scaleFixedGram_gram (H : InvolutiveGramForm R σ r) (c : R) (hc : σ c = c) :
    (scaleFixedGram H c hc).gram = c • H.gram :=
  rfl

/-- Determinant scaling of `scaleFixedGram`: multiplying `H` by a `σ`-fixed scalar `c` multiplies
the determinant by `c ^ r`. -/
theorem det_scaleFixedGram (H : InvolutiveGramForm R σ r) (c : R) (hc : σ c = c) :
    (scaleFixedGram H c hc).gram.det = c ^ r * H.gram.det := by
  rw [scaleFixedGram_gram]
  rw [Matrix.det_smul]
  simp

end BasicCarrier

/-- Scalar multiple `c • I_r` of the rank-`r` identity matrix as an involutive Hermitian Gram form
whenever `σ c = c`. -/
def scalarIdentityGram (R : Type*) [CommRing R] (σ : R →+* R) (hσ : Function.Involutive σ)
    (r : ℕ) (c : R) (hc : σ c = c) : InvolutiveGramForm R σ r where
  gram := c • (1 : Matrix (Fin r) (Fin r) R)
  involutive_conj := hσ
  hermitian_symm := by
    ext i j
    by_cases hij : j = i
    · subst hij
      simp [hc]
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]

/-- Underlying matrix of `scalarIdentityGram`. -/
@[scoped simp]
theorem scalarIdentityGram_gram (R : Type*) [CommRing R] (σ : R →+* R)
    (hσ : Function.Involutive σ) (r : ℕ) (c : R) (hc : σ c = c) :
    (scalarIdentityGram R σ hσ r c hc).gram = c • (1 : Matrix (Fin r) (Fin r) R) :=
  rfl

/-- Determinant of `scalarIdentityGram`: `det(c • I_r) = c ^ r`. -/
theorem det_scalarIdentityGram (R : Type*) [CommRing R] (σ : R →+* R)
    (hσ : Function.Involutive σ) (r : ℕ) (c : R) (hc : σ c = c) :
    (scalarIdentityGram R σ hσ r c hc).gram.det = c ^ r := by
  rw [scalarIdentityGram_gram]
  rw [Matrix.det_smul]
  simp

section BasicCarrier

variable {R : Type*} [CommRing R] {σ : R →+* R} {r : ℕ}

/-- Orthogonal block direct sum `H₁ ⊕ H₂` of involutive Hermitian Gram forms of ranks `r₁` and
`r₂`, realized on `Fin (r₁ + r₂)` by reindexing `Matrix.fromBlocks H₁.gram 0 0 H₂.gram` along
`finSumFinEquiv`. -/
def directSumGram {r₁ r₂ : ℕ} (H₁ : InvolutiveGramForm R σ r₁)
    (H₂ : InvolutiveGramForm R σ r₂) : InvolutiveGramForm R σ (r₁ + r₂) where
  gram := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H₁.gram 0 0 H₂.gram)
  involutive_conj := H₁.involutive_conj
  hermitian_symm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases hi : finSumFinEquiv.symm i with a | b
    · rcases hj : finSumFinEquiv.symm j with a' | b'
      · simpa [Matrix.fromBlocks_apply₁₁] using H₁.conj_gram_entry a' a
      · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · rcases hj : finSumFinEquiv.symm j with a' | b'
      · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
      · simpa [Matrix.fromBlocks_apply₂₂] using H₂.conj_gram_entry b' b

/-- Underlying matrix of `directSumGram`. -/
@[scoped simp]
theorem directSumGram_gram {r₁ r₂ : ℕ} (H₁ : InvolutiveGramForm R σ r₁)
    (H₂ : InvolutiveGramForm R σ r₂) :
    (directSumGram H₁ H₂).gram =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H₁.gram 0 0 H₂.gram) :=
  rfl

/-- Determinant multiplicativity for orthogonal block direct sums:
`det (H₁ ⊕ H₂) = det H₁ * det H₂`. -/
theorem det_directSumGram {r₁ r₂ : ℕ} (H₁ : InvolutiveGramForm R σ r₁)
    (H₂ : InvolutiveGramForm R σ r₂) :
    (directSumGram H₁ H₂).gram.det = H₁.gram.det * H₂.gram.det := by
  rw [directSumGram_gram]
  rw [Matrix.det_reindex_self]
  exact Matrix.det_fromBlocks_zero₂₁ H₁.gram 0 H₂.gram

end BasicCarrier

/-! ### Section 2: Concrete Ground Producers over `ℤ` and `ℤ[i]` -/

/-- Diagonal integer Gram form `diag(d_0, ..., d_{r-1}) ∈ M_r(ℤ)` over `(ℤ, id)`. -/
def diagonalIntGram (r : ℕ) (d : Fin r → ℤ) : InvolutiveGramForm ℤ (RingHom.id ℤ) r where
  gram := Matrix.diagonal d
  involutive_conj := fun _ ↦ rfl
  hermitian_symm := by
    ext i j
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji]

/-- Underlying matrix of `diagonalIntGram`. -/
@[scoped simp]
theorem diagonalIntGram_gram (r : ℕ) (d : Fin r → ℤ) :
    (diagonalIntGram r d).gram = Matrix.diagonal d :=
  rfl

/-- Determinant of `diagonalIntGram` equals the product of its diagonal entries. -/
theorem det_diagonalIntGram (r : ℕ) (d : Fin r → ℤ) :
    (diagonalIntGram r d).gram.det = ∏ i, d i := by
  rw [diagonalIntGram_gram]
  exact Matrix.det_diagonal

/-- Rank-two split hyperbolic Gram matrix `![![0, 1], ![1, 0]] ∈ M_2(ℤ)` of determinant `-1`. -/
def rankTwoHyperbolicGram : InvolutiveGramForm ℤ (RingHom.id ℤ) 2 where
  gram := ![![0, 1], ![1, 0]]
  involutive_conj := fun _ ↦ rfl
  hermitian_symm := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl

/-- Underlying matrix of `rankTwoHyperbolicGram`. -/
@[scoped simp]
theorem rankTwoHyperbolicGram_gram :
    rankTwoHyperbolicGram.gram = ![![0, 1], ![1, 0]] :=
  rfl

/-- The rank-two split hyperbolic Gram matrix has determinant `-1`. -/
theorem det_rankTwoHyperbolicGram : rankTwoHyperbolicGram.gram.det = -1 := by
  rw [Matrix.det_fin_two]
  norm_num [rankTwoHyperbolicGram_gram]

/-- Positive-definite Eisenstein binary Gram matrix `![![2, 1], ![1, 2]] ∈ M_2(ℤ)` of determinant
`3` (representing norms on the Eisenstein lattice `ℤ[(1 + √-3)/2]`). -/
def eisensteinDiscThreeGram : InvolutiveGramForm ℤ (RingHom.id ℤ) 2 where
  gram := ![![2, 1], ![1, 2]]
  involutive_conj := fun _ ↦ rfl
  hermitian_symm := by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl

/-- Underlying matrix of `eisensteinDiscThreeGram`. -/
@[scoped simp]
theorem eisensteinDiscThreeGram_gram :
    eisensteinDiscThreeGram.gram = ![![2, 1], ![1, 2]] :=
  rfl

/-- The Eisenstein binary Gram matrix `![![2, 1], ![1, 2]]` has determinant `3`. -/
theorem det_eisensteinDiscThreeGram : eisensteinDiscThreeGram.gram.det = 3 := by
  rw [Matrix.det_fin_two]
  norm_num [eisensteinDiscThreeGram_gram]

/-- Rank-two Gaussian-integer Hermitian Gram form `![![1, i], ![-i, 1]]` over `Zsqrtd (-1)`
equipped with complex conjugation `starRingEnd (Zsqrtd (-1))`, exhibiting genuinely non-symmetric
off-diagonal imaginary entries `i ≠ -i`. -/
def gaussianHermitianPlaneGram :
    InvolutiveGramForm (Zsqrtd (-1)) (starRingEnd (Zsqrtd (-1))) 2 where
  gram := ![![1, ⟨0, 1⟩], ![⟨0, -1⟩, 1]]
  involutive_conj := starRingEnd_self_apply
  hermitian_symm := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl

/-- Underlying matrix of `gaussianHermitianPlaneGram`. -/
@[scoped simp]
theorem gaussianHermitianPlaneGram_gram :
    gaussianHermitianPlaneGram.gram = ![![1, ⟨0, 1⟩], ![⟨0, -1⟩, 1]] :=
  rfl

/-- The degenerate Gaussian Hermitian plane `![![1, i], ![-i, 1]]` has determinant `0` since
`1 * 1 - i * (-i) = 1 - 1 = 0` in `ℤ[i]`. -/
theorem det_gaussianHermitianPlaneGram : gaussianHermitianPlaneGram.gram.det = 0 := by
  rw [Matrix.det_fin_two]
  exact Zsqrtd.ext (by simp [gaussianHermitianPlaneGram_gram])
    (by simp [gaussianHermitianPlaneGram_gram])

/-! ### Section 3: Sesquilinear Pairing, Quadratic Evaluation, and Polarization -/

section Evaluation

variable {R : Type*} [CommRing R] {σ : R →+* R} {r : ℕ}

/-- Hermitian sesquilinear pairing `B(u, v) := ∑ i, ∑ j, σ(u_i) * B_{i, j} * v_j` associated with
an involutive Hermitian Gram form `H`. -/
def hermitianSesquiEval (H : InvolutiveGramForm R σ r) (u v : Fin r → R) : R :=
  ∑ i, ∑ j, σ (u i) * H.gram i j * v j

/-- Hermitian quadratic evaluation `B[v] := B(v, v) = ∑ i, ∑ j, σ(v_i) * B_{i, j} * v_j`. -/
def hermitianQuadEval (H : InvolutiveGramForm R σ r) (v : Fin r → R) : R :=
  hermitianSesquiEval H v v

/-- Explicit double-sum expansion of `hermitianQuadEval`. -/
theorem hermitianQuadEval_eq_sum (H : InvolutiveGramForm R σ r) (v : Fin r → R) :
    hermitianQuadEval H v = ∑ i, ∑ j, σ (v i) * H.gram i j * v j :=
  rfl

/-- Matrix-vector representation of `hermitianSesquiEval` as `(σ ∘ u) ⬝ᵥ (H.gram *ᵥ v)`. -/
theorem hermitianSesquiEval_eq_dotProduct (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianSesquiEval H u v = dotProduct (σ ∘ u) (H.gram *ᵥ v) := by
  simp only [hermitianSesquiEval, dotProduct, mulVec, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `σ`-conjugate symmetry of the sesquilinear pairing: `σ (B(u, v)) = B(v, u)`. -/
theorem conj_hermitianSesquiEval (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    σ (hermitianSesquiEval H u v) = hermitianSesquiEval H v u := by
  simp only [hermitianSesquiEval, map_sum, map_mul, H.conj_conj, H.conj_gram_entry]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Involutive invariance of Hermitian quadratic evaluation: `σ (B[v]) = B[v]`. -/
theorem conj_hermitianQuadEval (H : InvolutiveGramForm R σ r) (v : Fin r → R) :
    σ (hermitianQuadEval H v) = hermitianQuadEval H v :=
  conj_hermitianSesquiEval H v v

/-- Left zero law for `hermitianSesquiEval`. -/
@[scoped simp]
theorem hermitianSesquiEval_zero_left (H : InvolutiveGramForm R σ r) (v : Fin r → R) :
    hermitianSesquiEval H 0 v = 0 := by
  simp [hermitianSesquiEval]

/-- Right zero law for `hermitianSesquiEval`. -/
@[scoped simp]
theorem hermitianSesquiEval_zero_right (H : InvolutiveGramForm R σ r) (u : Fin r → R) :
    hermitianSesquiEval H u 0 = 0 := by
  simp [hermitianSesquiEval]

/-- Left additivity of `hermitianSesquiEval`. -/
theorem hermitianSesquiEval_add_left (H : InvolutiveGramForm R σ r) (u₁ u₂ v : Fin r → R) :
    hermitianSesquiEval H (u₁ + u₂) v =
      hermitianSesquiEval H u₁ v + hermitianSesquiEval H u₂ v := by
  simp only [hermitianSesquiEval, Pi.add_apply, map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right additivity of `hermitianSesquiEval`. -/
theorem hermitianSesquiEval_add_right (H : InvolutiveGramForm R σ r) (u v₁ v₂ : Fin r → R) :
    hermitianSesquiEval H u (v₁ + v₂) =
      hermitianSesquiEval H u v₁ + hermitianSesquiEval H u v₂ := by
  simp only [hermitianSesquiEval, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `σ`-semilinearity of `hermitianSesquiEval` in its first argument. -/
theorem hermitianSesquiEval_smul_left (H : InvolutiveGramForm R σ r) (c : R)
    (u v : Fin r → R) :
    hermitianSesquiEval H (c • u) v = σ c * hermitianSesquiEval H u v := by
  simp only [hermitianSesquiEval, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `R`-linearity of `hermitianSesquiEval` in its second argument. -/
theorem hermitianSesquiEval_smul_right (H : InvolutiveGramForm R σ r) (c : R)
    (u v : Fin r → R) :
    hermitianSesquiEval H u (c • v) = c * hermitianSesquiEval H u v := by
  simp only [hermitianSesquiEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left negation law for `hermitianSesquiEval`. -/
@[scoped simp]
theorem hermitianSesquiEval_neg_left (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianSesquiEval H (-u) v = -hermitianSesquiEval H u v := by
  have h := hermitianSesquiEval_smul_left H (-1 : R) u v
  simpa using h

/-- Right negation law for `hermitianSesquiEval`. -/
@[scoped simp]
theorem hermitianSesquiEval_neg_right (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianSesquiEval H u (-v) = -hermitianSesquiEval H u v := by
  have h := hermitianSesquiEval_smul_right H (-1 : R) u v
  simpa using h

/-- Left subtraction law for `hermitianSesquiEval`. -/
theorem hermitianSesquiEval_sub_left (H : InvolutiveGramForm R σ r) (u₁ u₂ v : Fin r → R) :
    hermitianSesquiEval H (u₁ - u₂) v =
      hermitianSesquiEval H u₁ v - hermitianSesquiEval H u₂ v := by
  rw [sub_eq_add_neg]
  rw [hermitianSesquiEval_add_left]
  rw [hermitianSesquiEval_neg_left]
  rw [← sub_eq_add_neg]

/-- Right subtraction law for `hermitianSesquiEval`. -/
theorem hermitianSesquiEval_sub_right (H : InvolutiveGramForm R σ r) (u v₁ v₂ : Fin r → R) :
    hermitianSesquiEval H u (v₁ - v₂) =
      hermitianSesquiEval H u v₁ - hermitianSesquiEval H u v₂ := by
  rw [sub_eq_add_neg]
  rw [hermitianSesquiEval_add_right]
  rw [hermitianSesquiEval_neg_right]
  rw [← sub_eq_add_neg]

/-- Evaluating `hermitianQuadEval` at the zero vector gives `0`. -/
@[scoped simp]
theorem hermitianQuadEval_zero (H : InvolutiveGramForm R σ r) :
    hermitianQuadEval H 0 = 0 := by
  simp [hermitianQuadEval]

/-- Evenness of `hermitianQuadEval` under negation: `B[-v] = B[v]`. -/
@[scoped simp]
theorem hermitianQuadEval_neg (H : InvolutiveGramForm R σ r) (v : Fin r → R) :
    hermitianQuadEval H (-v) = hermitianQuadEval H v := by
  simp [hermitianQuadEval]

/-- Norm-square homogeneity of `hermitianQuadEval` under scalar multiplication:
`B[c • v] = (σ c * c) * B[v]`. -/
theorem hermitianQuadEval_smul (H : InvolutiveGramForm R σ r) (c : R) (v : Fin r → R) :
    hermitianQuadEval H (c • v) = (σ c * c) * hermitianQuadEval H v := by
  unfold hermitianQuadEval
  rw [hermitianSesquiEval_smul_left]
  rw [hermitianSesquiEval_smul_right]
  ring

/-- Expansion of `B[u + v]` into quadratic and cross-sesquilinear terms. -/
theorem hermitianQuadEval_add (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianQuadEval H (u + v) =
      hermitianQuadEval H u + hermitianSesquiEval H u v +
        hermitianSesquiEval H v u + hermitianQuadEval H v := by
  unfold hermitianQuadEval
  rw [hermitianSesquiEval_add_left]
  rw [hermitianSesquiEval_add_right]
  rw [hermitianSesquiEval_add_right]
  ring

/-- Expansion of `B[u - v]` into quadratic and cross-sesquilinear terms. -/
theorem hermitianQuadEval_sub (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianQuadEval H (u - v) =
      hermitianQuadEval H u - hermitianSesquiEval H u v -
        hermitianSesquiEval H v u + hermitianQuadEval H v := by
  unfold hermitianQuadEval
  rw [hermitianSesquiEval_sub_left]
  rw [hermitianSesquiEval_sub_right]
  rw [hermitianSesquiEval_sub_right]
  ring

/-- Parallelogram identity for involutive Hermitian quadratic evaluation:
`B[u + v] + B[u - v] = 2 * (B[u] + B[v])`. -/
theorem hermitianQuadEval_parallelogram (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianQuadEval H (u + v) + hermitianQuadEval H (u - v) =
      2 * (hermitianQuadEval H u + hermitianQuadEval H v) := by
  rw [hermitianQuadEval_add]
  rw [hermitianQuadEval_sub]
  ring

/-- Polarization identity recovering `2 * (B(u, v) + B(v, u))` from `B[u + v] - B[u - v]`. -/
theorem hermitianQuadEval_polarization (H : InvolutiveGramForm R σ r) (u v : Fin r → R) :
    hermitianQuadEval H (u + v) - hermitianQuadEval H (u - v) =
      2 * (hermitianSesquiEval H u v + hermitianSesquiEval H v u) := by
  rw [hermitianQuadEval_add]
  rw [hermitianQuadEval_sub]
  ring

/-- Additivity of `hermitianQuadEval` with respect to form addition `InvolutiveGramForm.add`. -/
theorem hermitianQuadEval_add_gram (H₁ H₂ : InvolutiveGramForm R σ r) (v : Fin r → R) :
    hermitianQuadEval (H₁.add H₂) v = hermitianQuadEval H₁ v + hermitianQuadEval H₂ v := by
  simp only [hermitianQuadEval, hermitianSesquiEval, InvolutiveGramForm.add_gram,
    Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Compatibility of `hermitianQuadEval` with `scaleFixedGram`. -/
theorem hermitianQuadEval_scaleFixedGram (H : InvolutiveGramForm R σ r) (c : R)
    (hc : σ c = c) (v : Fin r → R) :
    hermitianQuadEval (scaleFixedGram H c hc) v = c * hermitianQuadEval H v := by
  simp only [hermitianQuadEval, hermitianSesquiEval, scaleFixedGram_gram, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic evaluation of `scalarIdentityGram` equals `c * ∑ i, σ (v i) * v i`. -/
theorem hermitianQuadEval_scalarIdentityGram (hσ : Function.Involutive σ) (c : R)
    (hc : σ c = c) (v : Fin r → R) :
    hermitianQuadEval (scalarIdentityGram R σ hσ r c hc) v =
      c * ∑ i, σ (v i) * v i := by
  simp only [hermitianQuadEval, hermitianSesquiEval, scalarIdentityGram_gram, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_assoc, mul_left_comm]
  · intro j _ hji
    have hij : ¬ i = j := Ne.symm hji
    simp [hij]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Orthogonal decomposition of `hermitianQuadEval` on `directSumGram H₁ H₂` into the sum of
evaluations on the left and right coordinate blocks. -/
theorem hermitianQuadEval_directSumGram {r₁ r₂ : ℕ} (H₁ : InvolutiveGramForm R σ r₁)
    (H₂ : InvolutiveGramForm R σ r₂) (v : Fin (r₁ + r₂) → R) :
    hermitianQuadEval (directSumGram H₁ H₂) v =
      hermitianQuadEval H₁ (fun a ↦ v (finSumFinEquiv (Sum.inl a))) +
        hermitianQuadEval H₂ (fun b ↦ v (finSumFinEquiv (Sum.inr b))) := by
  unfold hermitianQuadEval hermitianSesquiEval
  rw [directSumGram_gram]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply]

end Evaluation

/-! ### Explicit Evaluations on Ground Forms (`diagonalIntGram`, Hyperbolic, Eisenstein) -/

/-- Quadratic evaluation of `diagonalIntGram r d` at `v` equals `∑ i, d i * v i ^ 2`. -/
theorem hermitianQuadEval_diagonalIntGram (r : ℕ) (d : Fin r → ℤ) (v : Fin r → ℤ) :
    hermitianQuadEval (diagonalIntGram r d) v = ∑ i, d i * v i ^ 2 := by
  simp only [hermitianQuadEval, hermitianSesquiEval, diagonalIntGram_gram, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq]
    ring
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    simp [Matrix.diagonal_apply_ne _ hij]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Quadratic evaluation of the rank-two split hyperbolic plane equals `2 * v 0 * v 1`. -/
theorem hermitianQuadEval_rankTwoHyperbolicGram (v : Fin 2 → ℤ) :
    hermitianQuadEval rankTwoHyperbolicGram v = 2 * v 0 * v 1 := by
  simp only [hermitianQuadEval, hermitianSesquiEval, rankTwoHyperbolicGram_gram,
    Fin.sum_univ_two, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Quadratic evaluation of `eisensteinDiscThreeGram` satisfies the sum-of-three-squares identity
`2 x^2 + 2 x y + 2 y^2 = (x + y)^2 + x^2 + y^2`. -/
theorem hermitianQuadEval_eisensteinDiscThreeGram (v : Fin 2 → ℤ) :
    hermitianQuadEval eisensteinDiscThreeGram v =
      (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
  simp only [hermitianQuadEval, hermitianSesquiEval, eisensteinDiscThreeGram_gram,
    Fin.sum_univ_two, RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The Eisenstein binary Gram form is nonnegative on all integer vectors `v : Fin 2 → ℤ`. -/
theorem hermitianQuadEval_eisensteinDiscThreeGram_nonneg (v : Fin 2 → ℤ) :
    0 ≤ hermitianQuadEval eisensteinDiscThreeGram v := by
  rw [hermitianQuadEval_eisensteinDiscThreeGram]
  exact add_nonneg (add_nonneg (sq_nonneg (v 0 + v 1)) (sq_nonneg (v 0))) (sq_nonneg (v 1))

/-- Positive definiteness of `eisensteinDiscThreeGram`: `B[v] = 0 ↔ v = 0` over `ℤ`. -/
theorem hermitianQuadEval_eisensteinDiscThreeGram_eq_zero_iff (v : Fin 2 → ℤ) :
    hermitianQuadEval eisensteinDiscThreeGram v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [hermitianQuadEval_eisensteinDiscThreeGram] at h
    have hs0 : 0 ≤ (v 0 + v 1) ^ 2 := sq_nonneg (v 0 + v 1)
    have hx0 : 0 ≤ v 0 ^ 2 := sq_nonneg (v 0)
    have hy0 : 0 ≤ v 1 ^ 2 := sq_nonneg (v 1)
    have hx_zero : v 0 ^ 2 = 0 := by
      omega
    have hy_zero : v 1 ^ 2 = 0 := by
      omega
    have hv0 : v 0 = 0 := by
      rw [sq] at hx_zero
      exact mul_self_eq_zero.mp hx_zero
    have hv1 : v 1 = 0 := by
      rw [sq] at hy_zero
      exact mul_self_eq_zero.mp hy_zero
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  · intro hv
    rw [hv]
    exact hermitianQuadEval_zero eisensteinDiscThreeGram

/-- Strict positivity of `eisensteinDiscThreeGram` on every nonzero vector `v : Fin 2 → ℤ`. -/
theorem hermitianQuadEval_eisensteinDiscThreeGram_pos {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    0 < hermitianQuadEval eisensteinDiscThreeGram v := by
  have hle := hermitianQuadEval_eisensteinDiscThreeGram_nonneg v
  have hne : hermitianQuadEval eisensteinDiscThreeGram v ≠ 0 := by
    intro hzero
    exact hv ((hermitianQuadEval_eisensteinDiscThreeGram_eq_zero_iff v).mp hzero)
  exact lt_of_le_of_ne hle hne.symm

/-! ### Section 4: Congruence Pullback (`congruenceGram`) and Determinant Scaling -/

section Congruence

variable {R : Type*} [CommRing R] {σ : R →+* R} {r : ℕ}

/-- Congruence pullback `B[g] := σ(g)ᵀ * B * g` of an involutive Hermitian Gram form `H` along
any `r × r` matrix `g : Matrix (Fin r) (Fin r) R`. -/
def congruenceGram (H : InvolutiveGramForm R σ r) (g : Matrix (Fin r) (Fin r) R) :
    InvolutiveGramForm R σ r where
  gram := (g.map σ).transpose * H.gram * g
  involutive_conj := H.involutive_conj
  hermitian_symm := by
    have hmap :
        (((g.map σ).transpose * H.gram * g).map σ).transpose =
          (g.map σ).transpose * (H.gram.map σ).transpose *
            (((g.map σ).transpose).map σ).transpose := by
      simp only [← RingHom.mapMatrix_apply, map_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmap]
    rw [H.hermitian_symm]
    have hg : (((g.map σ).transpose).map σ).transpose = g := by
      ext i j
      simp [H.conj_conj]
    rw [hg]

/-- Underlying Gram matrix of `congruenceGram H g`. -/
@[scoped simp]
theorem congruenceGram_gram (H : InvolutiveGramForm R σ r) (g : Matrix (Fin r) (Fin r) R) :
    (congruenceGram H g).gram = (g.map σ).transpose * H.gram * g :=
  rfl

/-- Identity congruence law: `B[I_r] = B`. -/
@[scoped simp]
theorem congruenceGram_one (H : InvolutiveGramForm R σ r) :
    congruenceGram H 1 = H := by
  apply InvolutiveGramForm.ext
  have hone : ((1 : Matrix (Fin r) (Fin r) R).map σ).transpose = 1 := by
    rw [← RingHom.mapMatrix_apply]
    rw [map_one]
    exact Matrix.transpose_one
  rw [congruenceGram_gram]
  rw [hone]
  simp

/-- Zero congruence law: `B[0] = 0`. -/
theorem congruenceGram_zero (H : InvolutiveGramForm R σ r) :
    congruenceGram H 0 = zeroGram R σ H.involutive_conj r := by
  apply InvolutiveGramForm.ext
  have hzero : ((0 : Matrix (Fin r) (Fin r) R).map σ).transpose = 0 := by
    ext i j
    simp
  rw [congruenceGram_gram]
  rw [hzero]
  simp

/-- Associative right-action law for congruence pullbacks: `B[g₁ * g₂] = (B[g₁])[g₂]`. -/
theorem congruenceGram_mul (H : InvolutiveGramForm R σ r)
    (g₁ g₂ : Matrix (Fin r) (Fin r) R) :
    congruenceGram H (g₁ * g₂) = congruenceGram (congruenceGram H g₁) g₂ := by
  apply InvolutiveGramForm.ext
  have hmap : ((g₁ * g₂).map σ).transpose = (g₂.map σ).transpose * (g₁.map σ).transpose := by
    simp only [← RingHom.mapMatrix_apply, map_mul, Matrix.transpose_mul]
  simp only [congruenceGram_gram, hmap, Matrix.mul_assoc]

/-- Sesquilinear evaluation under congruence pullback:
`B[g](u, v) = B(g *ᵥ u, g *ᵥ v)`. -/
theorem hermitianSesquiEval_congruenceGram (H : InvolutiveGramForm R σ r)
    (g : Matrix (Fin r) (Fin r) R) (u v : Fin r → R) :
    hermitianSesquiEval (congruenceGram H g) u v =
      hermitianSesquiEval H (g *ᵥ u) (g *ᵥ v) := by
  rw [hermitianSesquiEval_eq_dotProduct]
  rw [hermitianSesquiEval_eq_dotProduct]
  rw [congruenceGram_gram]
  rw [Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.mulVec, map_sum, map_mul,
    mul_comm]

/-- Quadratic evaluation under congruence pullback: `B[g][v] = B[g *ᵥ v]`. -/
theorem hermitianQuadEval_congruenceGram (H : InvolutiveGramForm R σ r)
    (g : Matrix (Fin r) (Fin r) R) (v : Fin r → R) :
    hermitianQuadEval (congruenceGram H g) v = hermitianQuadEval H (g *ᵥ v) :=
  hermitianSesquiEval_congruenceGram H g v v

/-- Determinant norm-scaling identity under congruence pullback:
`det (B[g]) = σ (det g) * det B * det g`. -/
theorem det_congruenceGram (H : InvolutiveGramForm R σ r) (g : Matrix (Fin r) (Fin r) R) :
    (congruenceGram H g).gram.det = σ g.det * H.gram.det * g.det := by
  rw [congruenceGram_gram]
  rw [Matrix.det_mul]
  rw [Matrix.det_mul]
  rw [Matrix.det_transpose]
  rw [← RingHom.mapMatrix_apply]
  rw [RingHom.map_det]

/-- Right-inverse cancellation for nonsingular congruence pullbacks: if `IsUnit g.det`, then
`(B[g])[g⁻¹] = B`. -/
theorem congruenceGram_nonsing_inv (H : InvolutiveGramForm R σ r)
    {g : Matrix (Fin r) (Fin r) R} (hg : IsUnit g.det) :
    congruenceGram (congruenceGram H g) g⁻¹ = H := by
  rw [← congruenceGram_mul]
  rw [Matrix.mul_nonsing_inv g hg]
  exact congruenceGram_one H

/-- Left-inverse cancellation for nonsingular congruence pullbacks: if `IsUnit g.det`, then
`(B[g⁻¹])[g] = B`. -/
theorem nonsing_inv_congruenceGram (H : InvolutiveGramForm R σ r)
    {g : Matrix (Fin r) (Fin r) R} (hg : IsUnit g.det) :
    congruenceGram (congruenceGram H g⁻¹) g = H := by
  rw [← congruenceGram_mul]
  rw [Matrix.nonsing_inv_mul g hg]
  exact congruenceGram_one H

/-- Nonsingular congruence pullback preserves unit-determinant nondegeneracy of `H.gram`. -/
theorem isUnit_det_congruenceGram_iff (H : InvolutiveGramForm R σ r)
    {g : Matrix (Fin r) (Fin r) R} (hg : IsUnit g.det) :
    IsUnit (congruenceGram H g).gram.det ↔ IsUnit H.gram.det := by
  rw [det_congruenceGram]
  have hσg : IsUnit (σ g.det) := hg.map σ
  constructor
  · intro hprod
    have hleft : IsUnit (σ g.det * H.gram.det) := isUnit_of_mul_isUnit_left hprod
    exact isUnit_of_mul_isUnit_right hleft
  · intro hB
    exact (hσg.mul hB).mul hg

end Congruence

/-! ### Section 5: Modular Representation Counts, Unimodular Invariance, and CRT Factorization -/

/-- Homogeneous quadratic evaluation `A[v] := ∑ i, ∑ j, v_i * A_{i, j} * v_j` of an `r × r`
matrix `A` over a commutative ring `S`. -/
def modQuadEval {r : ℕ} {S : Type*} [CommRing S] (A : Matrix (Fin r) (Fin r) S)
    (v : Fin r → S) : S :=
  ∑ i, ∑ j, v i * A i j * v j

/-- Congruence pullback identity for `modQuadEval`: `(gᵀ * A * g)[v] = A[g *ᵥ v]`. -/
theorem modQuadEval_congruence {r : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin r) (Fin r) S) (g : Matrix (Fin r) (Fin r) S) (v : Fin r → S) :
    modQuadEval (g.transpose * A * g) v = modQuadEval A (g *ᵥ v) := by
  have hdot : ∀ (M : Matrix (Fin r) (Fin r) S) (w : Fin r → S),
      modQuadEval M w = dotProduct w (M *ᵥ w) := by
    intro M w
    simp only [modQuadEval, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  rw [hdot]
  rw [Matrix.mul_assoc]
  rw [← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp [Matrix.vecMul, dotProduct, Matrix.mulVec, mul_comm]

/-- Ring homomorphisms commute with `modQuadEval`. -/
theorem map_modQuadEval {r : ℕ} {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A : Matrix (Fin r) (Fin r) S₁) (v : Fin r → S₁) :
    f (modQuadEval A v) = modQuadEval (A.map f) (f ∘ v) := by
  simp [modQuadEval, map_sum, map_mul]

/-- Modular representation count `zmodRepCount A t` for `A : Matrix (Fin r) (Fin r) (ZMod q)`
and target residue `t : ZMod q`. -/
def zmodRepCount {r : ℕ} {q : ℕ} [NeZero q] (A : Matrix (Fin r) (Fin r) (ZMod q))
    (t : ZMod q) : ℕ :=
  Fintype.card {v : Fin r → ZMod q // modQuadEval A v = t}

/-- Modular representation count `N(B, m, q)` of an integer Gram matrix `B ∈ M_r(ℤ)` for target
`m ∈ ℤ` modulo a positive integer `q`:
`#{v ∈ (ℤ/qℤ)^r | ∑ i, ∑ j, v_i * B_{i,j} * v_j ≡ m (mod q)}`. -/
def modRepCount {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m : ℤ) (q : ℕ) [NeZero q] : ℕ :=
  Fintype.card {v : Fin r → ZMod q //
    (∑ i, ∑ j, v i * (B i j : ZMod q) * v j : ZMod q) = (m : ZMod q)}

/-- Identification of `modRepCount B m q` with `zmodRepCount` of the mod-`q` cast matrix. -/
theorem modRepCount_eq_zmodRepCount {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m : ℤ)
    (q : ℕ) [NeZero q] :
    modRepCount B m q = zmodRepCount (B.map (Int.cast : ℤ → ZMod q)) (m : ZMod q) :=
  rfl

/-- Modulo `q = 1`, every integer matrix `B` represents every target `m` with count `1`. -/
@[scoped simp]
theorem modRepCount_one {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m : ℤ) :
    modRepCount B m 1 = 1 := by
  unfold modRepCount
  refine Fintype.card_eq_one_iff.mpr ?_
  refine ⟨⟨0, Subsingleton.elim _ _⟩, ?_⟩
  intro x
  ext i
  exact Subsingleton.elim _ _

/-- In rank `0`, the empty quadratic sum equals `0`, so `N(B, 0, q) = 1` for every `q ≠ 0`. -/
theorem modRepCount_zero_rank_zero (B : Matrix (Fin 0) (Fin 0) ℤ) (q : ℕ) [NeZero q] :
    modRepCount B 0 q = 1 := by
  unfold modRepCount
  refine Fintype.card_eq_one_iff.mpr ?_
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro x
  ext i
  exact Fin.elim0 i

/-- Modular target periodicity: shifting `m` by any integer multiple of `q` leaves
`modRepCount B m q` unchanged. -/
theorem modRepCount_add_mul_mod {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m k : ℤ)
    (q : ℕ) [NeZero q] :
    modRepCount B (m + k * q) q = modRepCount B m q := by
  unfold modRepCount
  have hm : ((m + k * (q : ℤ) : ℤ) : ZMod q) = (m : ZMod q) := by
    push_cast
    simp
  rw [hm]

/-- Fiberwise partition identity: summing `zmodRepCount A t` over all residues `t : ZMod q`
equals the total cardinality `q ^ r` of `(Fin r → ZMod q)`. -/
theorem sum_zmodRepCount {r : ℕ} {q : ℕ} [NeZero q]
    (A : Matrix (Fin r) (Fin r) (ZMod q)) :
    ∑ t : ZMod q, zmodRepCount A t = q ^ r := by
  have hcard : Fintype.card (Fin r → ZMod q) = q ^ r := by
    simp [ZMod.card]
  rw [← hcard]
  have hpart :
      (∑ t : ZMod q, zmodRepCount A t) =
        Fintype.card (Σ t : ZMod q, {v : Fin r → ZMod q // modQuadEval A v = t}) := by
    rw [Fintype.card_sigma]
    rfl
  rw [hpart]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun s ↦ s.2.1
      invFun := fun v ↦ ⟨modQuadEval A v, ⟨v, rfl⟩⟩
      left_inv := by
        rintro ⟨t, ⟨v, rfl⟩⟩
        rfl
      right_inv := fun _ ↦ rfl }

/-- Explicit linear bijection on `Fin r → S` induced by a nonsingular matrix `g`
(`IsUnit g.det`). -/
noncomputable def unimodularVecEquiv {r : ℕ} {S : Type*} [CommRing S]
    (g : Matrix (Fin r) (Fin r) S) (hg : IsUnit g.det) : (Fin r → S) ≃ (Fin r → S) where
  toFun v := g *ᵥ v
  invFun w := g⁻¹ *ᵥ w
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul g hg]
    exact Matrix.one_mulVec v
  right_inv w := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv g hg]
    exact Matrix.one_mulVec w

/-- Invariance of `zmodRepCount` under congruence by any unimodular matrix `g ∈ GL_r(ℤ/qℤ)`
(`IsUnit g.det`). -/
theorem zmodRepCount_congruence_of_isUnit_det {r : ℕ} {q : ℕ} [NeZero q]
    (A : Matrix (Fin r) (Fin r) (ZMod q)) {g : Matrix (Fin r) (Fin r) (ZMod q)}
    (hg : IsUnit g.det) (t : ZMod q) :
    zmodRepCount (g.transpose * A * g) t = zmodRepCount A t := by
  unfold zmodRepCount
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquiv (unimodularVecEquiv g hg) ?_
  intro v
  simp [unimodularVecEquiv, modQuadEval_congruence]

/-- Invariance of `modRepCount` under integer matrix congruence `gᵀ * B * g` whenever `g.det` is
invertible modulo `q`. -/
theorem modRepCount_congruence_of_isUnit_det_cast {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ)
    {g : Matrix (Fin r) (Fin r) ℤ} (m : ℤ) (q : ℕ) [NeZero q]
    (hg : IsUnit (g.det : ZMod q)) :
    modRepCount (g.transpose * B * g) m q = modRepCount B m q := by
  rw [modRepCount_eq_zmodRepCount]
  rw [modRepCount_eq_zmodRepCount]
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hcast : ∀ M : Matrix (Fin r) (Fin r) ℤ, M.map (Int.cast : ℤ → ZMod q) = φ.mapMatrix M := by
    intro M
    rfl
  have hmat :
      (g.transpose * B * g).map (Int.cast : ℤ → ZMod q) =
        (g.map (Int.cast : ℤ → ZMod q)).transpose *
          B.map (Int.cast : ℤ → ZMod q) *
            g.map (Int.cast : ℤ → ZMod q) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have hdet : IsUnit (g.map (Int.cast : ℤ → ZMod q)).det := by
    rw [hcast g]
    rw [← RingHom.map_det]
    simpa [φ] using hg
  rw [hmat]
  exact zmodRepCount_congruence_of_isUnit_det (B.map (Int.cast : ℤ → ZMod q)) hdet (m : ZMod q)

/-- Invariance of `modRepCount` under unimodular congruence `g ∈ GL_r(ℤ)` (`IsUnit g.det`) on an
integer `InvolutiveGramForm`. -/
theorem modRepCount_congruenceGram_of_isUnit_det {r : ℕ}
    (H : InvolutiveGramForm ℤ (RingHom.id ℤ) r) {g : Matrix (Fin r) (Fin r) ℤ}
    (hg : IsUnit g.det) (m : ℤ) (q : ℕ) [NeZero q] :
    modRepCount (congruenceGram H g).gram m q = modRepCount H.gram m q := by
  have hg_mod : IsUnit (g.det : ZMod q) := by
    simpa using hg.map (Int.castRingHom (ZMod q))
  have hgram : (congruenceGram H g).gram = g.transpose * H.gram * g := by
    ext i j
    simp [congruenceGram_gram]
  rw [hgram]
  exact modRepCount_congruence_of_isUnit_det_cast H.gram m q hg_mod

/-- Block-diagonal matrix assembly on `Fin (r₁ + r₂)` over any commutative ring `S`. -/
def blockDiagMatrix {r₁ r₂ : ℕ} {S : Type*} [CommRing S]
    (A₁ : Matrix (Fin r₁) (Fin r₁) S) (A₂ : Matrix (Fin r₂) (Fin r₂) S) :
    Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) S :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂)

/-- Coordinate splitting equivalence `(Fin (r₁ + r₂) → S) ≃ (Fin r₁ → S) × (Fin r₂ → S)` along
`finSumFinEquiv`. -/
def splitFinVecEquiv {r₁ r₂ : ℕ} {S : Type*} :
    (Fin (r₁ + r₂) → S) ≃ (Fin r₁ → S) × (Fin r₂ → S) where
  toFun v := (fun a ↦ v (finSumFinEquiv (Sum.inl a)), fun b ↦ v (finSumFinEquiv (Sum.inr b)))
  invFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  left_inv v := by
    ext i
    dsimp only
    rcases h : finSumFinEquiv.symm i with a | b
    · dsimp only [Sum.elim_inl]
      rw [← h]
      exact congr_arg v (finSumFinEquiv.apply_symm_apply i)
    · dsimp only [Sum.elim_inr]
      rw [← h]
      exact congr_arg v (finSumFinEquiv.apply_symm_apply i)
  right_inv p := by
    ext a
    · simp
    · simp

/-- `modQuadEval` on `blockDiagMatrix A₁ A₂` splits additively across `splitFinVecEquiv`. -/
theorem modQuadEval_blockDiagMatrix {r₁ r₂ : ℕ} {S : Type*} [CommRing S]
    (A₁ : Matrix (Fin r₁) (Fin r₁) S) (A₂ : Matrix (Fin r₂) (Fin r₂) S)
    (v : Fin (r₁ + r₂) → S) :
    modQuadEval (blockDiagMatrix A₁ A₂) v =
      modQuadEval A₁ (splitFinVecEquiv v).1 + modQuadEval A₂ (splitFinVecEquiv v).2 := by
  unfold modQuadEval blockDiagMatrix splitFinVecEquiv
  simp only [Equiv.coe_fn_mk]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Orthogonal block sum-convolution law for `zmodRepCount`: representations of `t` by
`blockDiagMatrix A₁ A₂` decompose over all pairs `(a, t - a)` in `ZMod q`. -/
theorem zmodRepCount_blockDiagMatrix {r₁ r₂ : ℕ} {q : ℕ} [NeZero q]
    (A₁ : Matrix (Fin r₁) (Fin r₁) (ZMod q)) (A₂ : Matrix (Fin r₂) (Fin r₂) (ZMod q))
    (t : ZMod q) :
    zmodRepCount (blockDiagMatrix A₁ A₂) t =
      ∑ a : ZMod q, zmodRepCount A₁ a * zmodRepCount A₂ (t - a) := by
  have hprod :
      ∀ a : ZMod q,
        zmodRepCount A₁ a * zmodRepCount A₂ (t - a) =
          Fintype.card
            ({v₁ : Fin r₁ → ZMod q // modQuadEval A₁ v₁ = a} ×
              {v₂ : Fin r₂ → ZMod q // modQuadEval A₂ v₂ = t - a}) := by
    intro a
    rw [Fintype.card_prod]
    rfl
  simp_rw [hprod]
  rw [← Fintype.card_sigma]
  unfold zmodRepCount
  have heq₁ :
      {v : Fin (r₁ + r₂) → ZMod q // modQuadEval (blockDiagMatrix A₁ A₂) v = t} ≃
        {p : (Fin r₁ → ZMod q) × (Fin r₂ → ZMod q) //
          modQuadEval A₁ p.1 + modQuadEval A₂ p.2 = t} :=
    Equiv.subtypeEquiv
      (p := fun v ↦ modQuadEval (blockDiagMatrix A₁ A₂) v = t)
      (q := fun p ↦ modQuadEval A₁ p.1 + modQuadEval A₂ p.2 = t)
      splitFinVecEquiv
      (fun v ↦ by rw [modQuadEval_blockDiagMatrix])
  have heq₂ :
      {p : (Fin r₁ → ZMod q) × (Fin r₂ → ZMod q) //
          modQuadEval A₁ p.1 + modQuadEval A₂ p.2 = t} ≃
        (Σ a : ZMod q,
          {v₁ : Fin r₁ → ZMod q // modQuadEval A₁ v₁ = a} ×
            {v₂ : Fin r₂ → ZMod q // modQuadEval A₂ v₂ = t - a}) :=
    { toFun := fun p ↦
        ⟨modQuadEval A₁ p.1.1, (⟨p.1.1, rfl⟩, ⟨p.1.2, eq_sub_of_add_eq' p.2⟩)⟩
      invFun := fun w ↦
        ⟨(w.2.1.1, w.2.2.1), by
          rw [w.2.1.2]
          rw [w.2.2.2]
          ring⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := by
        rintro ⟨a, ⟨⟨v₁, rfl⟩, ⟨v₂, hv₂⟩⟩⟩
        rfl }
  exact Fintype.card_congr (heq₁.trans heq₂)

/-- Zero-target lower bound for orthogonal direct sums: pairs of zero-target vectors on `H₁` and
`H₂` inject into zero-target vectors on `directSumGram H₁ H₂`, giving
`N(H₁, 0, q) * N(H₂, 0, q) ≤ N(H₁ ⊕ H₂, 0, q)`. -/
theorem modRepCount_zero_mul_le_directSumGram {r₁ r₂ : ℕ}
    (H₁ : InvolutiveGramForm ℤ (RingHom.id ℤ) r₁)
    (H₂ : InvolutiveGramForm ℤ (RingHom.id ℤ) r₂) (q : ℕ) [NeZero q] :
    modRepCount H₁.gram 0 q * modRepCount H₂.gram 0 q ≤
      modRepCount (directSumGram H₁ H₂).gram 0 q := by
  rw [modRepCount_eq_zmodRepCount]
  rw [modRepCount_eq_zmodRepCount]
  rw [modRepCount_eq_zmodRepCount]
  have hmap :
      (directSumGram H₁ H₂).gram.map (Int.cast : ℤ → ZMod q) =
        blockDiagMatrix (H₁.gram.map (Int.cast : ℤ → ZMod q))
          (H₂.gram.map (Int.cast : ℤ → ZMod q)) := by
    ext i j
    simp only [directSumGram_gram, blockDiagMatrix, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm i with a | b
    · rcases finSumFinEquiv.symm j with a' | b'
      · simp
      · simp
    · rcases finSumFinEquiv.symm j with a' | b'
      · simp
      · simp
  rw [hmap]
  rw [zmodRepCount_blockDiagMatrix]
  have hmem : (0 : ZMod q) ∈ (Finset.univ : Finset (ZMod q)) := Finset.mem_univ 0
  have hle :=
    Finset.single_le_sum
      (f := fun a : ZMod q ↦
        zmodRepCount (H₁.gram.map (Int.cast : ℤ → ZMod q)) a *
          zmodRepCount (H₂.gram.map (Int.cast : ℤ → ZMod q)) ((0 : ℤ) - a))
      (fun _ _ ↦ Nat.zero_le _) hmem
  simpa using hle

/-- Coordinatewise Chinese Remainder vector equivalence
`(Fin r → ZMod (q₁ * q₂)) ≃ (Fin r → ZMod q₁) × (Fin r → ZMod q₂)` for coprime `q₁, q₂`. -/
def crtVecEquiv (r : ℕ) {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    (Fin r → ZMod (q₁ * q₂)) ≃ (Fin r → ZMod q₁) × (Fin r → ZMod q₂) where
  toFun v :=
    (fun i ↦ (ZMod.chineseRemainder hcop (v i)).1,
      fun i ↦ (ZMod.chineseRemainder hcop (v i)).2)
  invFun p i := (ZMod.chineseRemainder hcop).symm (p.1 i, p.2 i)
  left_inv v := by
    ext i
    simp
  right_inv p := by
    ext i
    · simp
    · simp

/-- Chinese Remainder equivalence between the mod-`(q₁ * q₂)` representation subtype of `B` and
the product of its mod-`q₁` and mod-`q₂` representation subtypes. -/
def crtRepSubtypeEquiv {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m : ℤ)
    {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    {v : Fin r → ZMod (q₁ * q₂) //
        (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j : ZMod (q₁ * q₂)) =
          (m : ZMod (q₁ * q₂))} ≃
      {v₁ : Fin r → ZMod q₁ //
          (∑ i, ∑ j, v₁ i * (B i j : ZMod q₁) * v₁ j : ZMod q₁) = (m : ZMod q₁)} ×
        {v₂ : Fin r → ZMod q₂ //
          (∑ i, ∑ j, v₂ i * (B i j : ZMod q₂) * v₂ j : ZMod q₂) = (m : ZMod q₂)} := by
  let φ₁ : ZMod (q₁ * q₂) →+* ZMod q₁ :=
    (RingHom.fst (ZMod q₁) (ZMod q₂)).comp (ZMod.chineseRemainder hcop).toRingHom
  let φ₂ : ZMod (q₁ * q₂) →+* ZMod q₂ :=
    (RingHom.snd (ZMod q₁) (ZMod q₂)).comp (ZMod.chineseRemainder hcop).toRingHom
  have hiff :
      ∀ v : Fin r → ZMod (q₁ * q₂),
        ((∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j : ZMod (q₁ * q₂)) =
            (m : ZMod (q₁ * q₂))) ↔
          ((∑ i, ∑ j, (crtVecEquiv r hcop v).1 i * (B i j : ZMod q₁) *
              (crtVecEquiv r hcop v).1 j : ZMod q₁) = (m : ZMod q₁)) ∧
            ((∑ i, ∑ j, (crtVecEquiv r hcop v).2 i * (B i j : ZMod q₂) *
                (crtVecEquiv r hcop v).2 j : ZMod q₂) = (m : ZMod q₂)) := by
    intro v
    have hinj :
        ((∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j : ZMod (q₁ * q₂)) =
            (m : ZMod (q₁ * q₂))) ↔
          ZMod.chineseRemainder hcop
              (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j) =
            ZMod.chineseRemainder hcop (m : ZMod (q₁ * q₂)) := by
      exact (ZMod.chineseRemainder hcop).injective.eq_iff.symm
    rw [hinj]
    rw [Prod.ext_iff]
    have hfst :
        (ZMod.chineseRemainder hcop
            (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j)).1 =
          ∑ i, ∑ j, (crtVecEquiv r hcop v).1 i * (B i j : ZMod q₁) *
            (crtVecEquiv r hcop v).1 j := by
      change φ₁ (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j) = _
      simp [φ₁, crtVecEquiv, map_sum, map_mul, map_intCast]
    have hsnd :
        (ZMod.chineseRemainder hcop
            (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j)).2 =
          ∑ i, ∑ j, (crtVecEquiv r hcop v).2 i * (B i j : ZMod q₂) *
            (crtVecEquiv r hcop v).2 j := by
      change φ₂ (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j) = _
      simp [φ₂, crtVecEquiv, map_sum, map_mul, map_intCast]
    have hm₁ : (ZMod.chineseRemainder hcop (m : ZMod (q₁ * q₂))).1 = (m : ZMod q₁) := by
      change φ₁ (m : ZMod (q₁ * q₂)) = (m : ZMod q₁)
      exact map_intCast φ₁ m
    have hm₂ : (ZMod.chineseRemainder hcop (m : ZMod (q₁ * q₂))).2 = (m : ZMod q₂) := by
      change φ₂ (m : ZMod (q₁ * q₂)) = (m : ZMod q₂)
      exact map_intCast φ₂ m
    rw [hfst]
    rw [hsnd]
    rw [hm₁]
    rw [hm₂]
  refine
    (Equiv.subtypeEquiv
        (p := fun v : Fin r → ZMod (q₁ * q₂) ↦
          (∑ i, ∑ j, v i * (B i j : ZMod (q₁ * q₂)) * v j : ZMod (q₁ * q₂)) =
            (m : ZMod (q₁ * q₂)))
        (q := fun w : (Fin r → ZMod q₁) × (Fin r → ZMod q₂) ↦
          ((∑ i, ∑ j, w.1 i * (B i j : ZMod q₁) * w.1 j : ZMod q₁) = (m : ZMod q₁)) ∧
            ((∑ i, ∑ j, w.2 i * (B i j : ZMod q₂) * w.2 j : ZMod q₂) = (m : ZMod q₂)))
        (crtVecEquiv r hcop) hiff).trans
      { toFun := fun w ↦ (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)
        invFun := fun w ↦ ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

/-- **Chinese Remainder multiplicativity of modular representation counts**: for any integer
matrix `B ∈ M_r(ℤ)`, target `m ∈ ℤ`, and coprime nonzero moduli `q₁, q₂ ∈ ℕ`,
`N(B, m, q₁ * q₂) = N(B, m, q₁) * N(B, m, q₂)`. -/
theorem modRepCount_coprime_mul {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) (m : ℤ)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂) :
    modRepCount B m (q₁ * q₂) = modRepCount B m q₁ * modRepCount B m q₂ := by
  unfold modRepCount
  rw [Fintype.card_congr (crtRepSubtypeEquiv B m hcop)]
  exact Fintype.card_prod _ _

/-! ### Section 6: Characterization of Hermitian Symmetry and Non-Hermitian Sharpness -/

/-- Raw sesquilinear evaluation `∑ i, ∑ j, σ(u_i) * B_{i, j} * v_j` of an arbitrary matrix `B`
without assuming `(B.map σ)ᵀ = B`. -/
def rawSesquiEval {R : Type*} [CommRing R] (σ : R →+* R) {r : ℕ}
    (B : Matrix (Fin r) (Fin r) R) (u v : Fin r → R) : R :=
  ∑ i, ∑ j, σ (u i) * B i j * v j

/-- Evaluating `rawSesquiEval σ B` on standard basis vectors `Pi.single i 1` and `Pi.single j 1`
recovers the `(i, j)` matrix entry `B i j`. -/
theorem rawSesquiEval_single {R : Type*} [CommRing R] (σ : R →+* R) {r : ℕ}
    (B : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    rawSesquiEval σ B (Pi.single i 1) (Pi.single j 1) = B i j := by
  unfold rawSesquiEval
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Pi.single_eq_of_ne hbj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Pi.single_eq_of_ne hai]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Exact characterization of Hermitian Gram symmetry: for an involutive ring endomorphism `σ`, a
matrix `B ∈ M_r(R)` satisfies `(B.map σ)ᵀ = B` if and only if `rawSesquiEval σ B` is `σ`-conjugate
symmetric on all vector pairs `u, v : Fin r → R`. -/
theorem hermitian_symm_iff_forall_conj_rawSesquiEval {R : Type*} [CommRing R]
    {σ : R →+* R} (hσ : Function.Involutive σ) {r : ℕ} (B : Matrix (Fin r) (Fin r) R) :
    (B.map σ).transpose = B ↔
      ∀ u v : Fin r → R, σ (rawSesquiEval σ B u v) = rawSesquiEval σ B v u := by
  constructor
  · intro hsymm u v
    let H : InvolutiveGramForm R σ r :=
      { gram := B
        involutive_conj := hσ
        hermitian_symm := hsymm }
    exact conj_hermitianSesquiEval H u v
  · intro hconj
    ext i j
    have hij := hconj (Pi.single j 1) (Pi.single i 1)
    rw [rawSesquiEval_single] at hij
    rw [rawSesquiEval_single] at hij
    simpa [Matrix.transpose_apply, Matrix.map_apply] using hij

/-- **Hypothesis sharpness over `ℤ[i] = Zsqrtd (-1)`**: if the Hermitian symmetry condition
`(B.map σ)ᵀ = B` is omitted over Gaussian integers under complex conjugation `star`, there exist a
`1 × 1` matrix `B = ![![⟨0, 1⟩]]` and vector `v = ![1]` whose quadratic evaluation `B[v] = i`
fails conjugation invariance `star (B[v]) = B[v]`. -/
theorem exists_nonHermitian_conj_eval_ne :
    ∃ (B : Matrix (Fin 1) (Fin 1) (Zsqrtd (-1))) (v : Fin 1 → Zsqrtd (-1)),
      star (∑ i : Fin 1, ∑ j : Fin 1, star (v i) * B i j * v j) ≠
        ∑ i : Fin 1, ∑ j : Fin 1, star (v i) * B i j * v j := by
  refine ⟨![![(⟨0, 1⟩ : Zsqrtd (-1))]], ![(1 : Zsqrtd (-1))], ?_⟩
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, star_one, one_mul, mul_one, Zsqrtd.star_mk]
  intro hEq
  have him : (⟨0, -1⟩ : Zsqrtd (-1)).im = (⟨0, 1⟩ : Zsqrtd (-1)).im :=
    congr_arg Zsqrtd.im hEq
  dsimp only at him
  omega

end UnitaryShimura.InvolutiveGramRing
