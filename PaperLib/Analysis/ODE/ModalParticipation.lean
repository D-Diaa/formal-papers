/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Computational Singular Perturbation: Biorthogonal Modal Frames and Participation Indices

Algebraic and linear-analytic infrastructure for **Computational Singular Perturbation (CSP)**
(Lam--Goussis 1989, 1994; Goussis--Valorani 2006) on finite-dimensional stoichiometric reaction
systems `y' = S *ᵥ r(y)` indexed by arbitrary finite species and reaction types `σ` and `ρ`:

1. **Biorthogonal modal frames (`Matrix.IsBiorthogonalFrame`)**: dual row/column pairing
   `B * A = 1`, left-right inverse commutativity `A * B = 1` over commutative rings, rank-one
   projector resolution of the identity, modal vector and covector expansions, invariance under
   modewise sign transformations `s n * s n = 1`, and automatic biorthogonality of left and right
   eigenvectors associated with distinct eigenvalues
   (`Matrix.dotProduct_eq_zero_of_eigenvectors_ne`).
2. **Stoichiometric reaction drift, Fréchet Jacobian decomposition, and CSP mode amplitudes**:
   `ODE.stoichiometricDrift`, exact Fréchet derivative decomposition into rank-one reaction
   operators and elementary reaction Jacobian matrices, `ODE.cspModeAmplitude`, modewise sign
   normalization rendering all amplitudes nonnegative, fast/slow modal splitting across
   `ODE.cspSlowManifold` and `ODE.cspSlowDrift`, and a norm residual bound on the fast-mode tail.
3. **Amplitude Participation Index (`ODE.amplitudeParticipationIndex`)**: `ℓ¹`-normalized signed
   reaction contributions to a CSP mode amplitude, uniform bound `|P| ≤ 1`, unit `ℓ¹` sum, and
   exact positive/negative sub-sum identities specializing on `ODE.cspSlowManifold` to `+1 / 2`
   and `-1 / 2` flux cancellation.
4. **Eigenvalue reaction contributions, modal timescale, and Timescale Participation Index**:
   `ODE.eigenvalueReactionContrib`, rank-one stoichiometric gradient factorization, exact additive
   eigenvalue decomposition `∑ k, β ⬝ᵥ (J_k *ᵥ α) = μ` over any commutative ring (covering both `ℝ`
   and `ℂ`), `ODE.modalTimescale`, and `ODE.timescaleParticipationIndex` with explosive (`0 < μ`)
   and dissipative (`μ < 0`) sign characterizations.
5. **CSP Pointer (`ODE.cspPointer`) and reversible two-reaction benchmark**: diagonal outer-product
   representation, simultaneous sign invariance, species and modal sum-to-unity laws, and a
   complete `Fin 2` reversible isomerization benchmark (`X₀ ⇌ X₁` with `k₁, k₂ > 0`) including an
   equilibrium slow-manifold witness and an off-manifold sharpness witness for `k₁ ≠ k₂`.

## Main declarations

- `Matrix.IsBiorthogonalFrame`, `Matrix.isBiorthogonalFrame_iff`,
  `Matrix.IsBiorthogonalFrame.dotProduct_col`, `Matrix.isBiorthogonalFrame_iff_dotProduct_col`,
  `Matrix.IsBiorthogonalFrame.mul_comm`, `Matrix.IsBiorthogonalFrame.sum_col_mul_row`,
  `Matrix.IsBiorthogonalFrame.sum_vecMulVec_col_row`,
  `Matrix.IsBiorthogonalFrame.sum_dotProduct_smul_col`,
  `Matrix.IsBiorthogonalFrame.of_mul_row_col`, `Matrix.IsBiorthogonalFrame.sign_scale`,
  `Matrix.dotProduct_eq_zero_of_eigenvectors_ne`, `Matrix.isBiorthogonalFrame_of_eigenvectors`.
- `ODE.stoichiometricDrift`, `ODE.stoichiometricDrift_eq_sum_smul_col`,
  `ODE.hasFDerivAt_stoichiometricDrift`, `ODE.sum_reactionJacobian_mulVec`,
  `ODE.fderiv_stoichiometricDrift_apply`, `ODE.cspModeAmplitude`, `ODE.cspModeAmplitude_eq_sum`,
  `Matrix.IsBiorthogonalFrame.sum_cspModeAmplitude_smul_col`, `ODE.cspModeSign`,
  `ODE.exists_signNormalized_biorthogonalFrame`, `ODE.cspSlowManifold`, `ODE.cspSlowDrift`,
  `ODE.stoichiometricDrift_eq_fast_add_cspSlowDrift`,
  `ODE.stoichiometricDrift_eq_cspSlowDrift_of_mem`,
  `ODE.norm_stoichiometricDrift_sub_cspSlowDrift_le`.
- `ODE.amplitudeParticipationIndex`, `ODE.abs_amplitudeParticipationIndex_le_one`,
  `ODE.sum_abs_amplitudeParticipationIndex_eq_one`, `ODE.sum_amplitudeParticipationIndex_eq_div`,
  `ODE.sum_pos_amplitudeParticipationIndex`, `ODE.sum_neg_amplitudeParticipationIndex`,
  `ODE.sum_pos_amplitudeParticipationIndex_of_eq_zero`,
  `ODE.sum_neg_amplitudeParticipationIndex_of_eq_zero`,
  `ODE.sum_abs_neg_amplitudeParticipationIndex_of_eq_zero`.
- `ODE.eigenvalueReactionContrib`, `ODE.eigenvalueReactionContrib_of_eq_mul`,
  `ODE.sum_eigenvalueReactionContrib_eq_eigenvalue`, `ODE.modalTimescale`,
  `ODE.modalTimescale_pos`, `ODE.modalTimescale_real`, `ODE.timescaleParticipationIndex`,
  `ODE.sum_abs_timescaleParticipationIndex_eq_one`,
  `ODE.sum_abs_timescaleParticipationIndex_eq_one_of_eigenvalue_ne_zero`,
  `ODE.sum_timescaleParticipationIndex_eq_div`,
  `ODE.sum_timescaleParticipationIndex_pos_iff`, `ODE.sum_timescaleParticipationIndex_neg_iff`.
- `ODE.cspPointer`, `ODE.cspPointer_eq_diag_vecMulVec`, `ODE.sum_cspPointer_eq_one`,
  `ODE.sum_modes_cspPointer_eq_one`, `ODE.cspPointer_neg_neg`, `ODE.revIsomStoich`,
  `ODE.revIsomRate`, `ODE.revIsomJacobianPart`, `ODE.revIsomBasis`, `ODE.revIsomDualBasis`,
  `ODE.isBiorthogonalFrame_revIsom`, `ODE.revIsomEquilibrium_api_pos_neg_sums`,
  `ODE.revIsomUniform_api_pos_sum_ne_half`, `ODE.revIsom_fast_eigenvalue_tpi`,
  `ODE.revIsom_cspPointer_witness`.
-/

@[expose] public section

open scoped Matrix

/-! ## 1. Biorthogonal Modal Frames and Eigenvector Duality -/

namespace Matrix

section Semiring
variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Semiring K]

/-- An ordered pair `(B, A)` of `σ × σ` matrices over a semiring `K` is a **biorthogonal modal
frame** if `B * A = 1`, where row `B n` is the `n`-th dual covector and column `fun i ↦ A i n` is
the `n`-th modal basis vector. -/
def IsBiorthogonalFrame (B A : Matrix σ σ K) : Prop := B * A = 1

theorem isBiorthogonalFrame_def (B A : Matrix σ σ K) : IsBiorthogonalFrame B A = (B * A = 1) := rfl

@[simp, grind =]
theorem isBiorthogonalFrame_iff {B A : Matrix σ σ K} : IsBiorthogonalFrame B A ↔ B * A = 1 :=
  Iff.rfl

/-- Underlying matrix identity `B * A = 1` of a biorthogonal modal frame. -/
theorem IsBiorthogonalFrame.mul_eq_one {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A) :
    B * A = 1 := h

/-- Kronecker-delta biorthogonality between dual rows of `B` and modal columns of `A`. -/
theorem IsBiorthogonalFrame.dotProduct_col {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A)
    (i j : σ) : B i ⬝ᵥ (fun k ↦ A k j) = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply, dotProduct] using congrFun (congrFun h i) j

/-- Unit pairing between the `n`-th dual row of `B` and the `n`-th modal column of `A`. -/
theorem IsBiorthogonalFrame.dotProduct_col_self {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) (n : σ) : B n ⬝ᵥ (fun k ↦ A k n) = 1 := by
  simpa using h.dotProduct_col n n

/-- Vanishing pairing between distinct dual row `i` of `B` and modal column `j` of `A`. -/
theorem IsBiorthogonalFrame.dotProduct_col_of_ne {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) {i j : σ} (hne : i ≠ j) : B i ⬝ᵥ (fun k ↦ A k j) = 0 := by
  simpa [hne] using h.dotProduct_col i j

/-- Entrywise row-column dot-product characterization of `Matrix.IsBiorthogonalFrame`. -/
theorem isBiorthogonalFrame_iff_dotProduct_col {B A : Matrix σ σ K} :
    IsBiorthogonalFrame B A ↔ ∀ i j : σ, B i ⬝ᵥ (fun k ↦ A k j) = if i = j then 1 else 0 := by
  refine ⟨fun h i j ↦ h.dotProduct_col i j, fun h ↦ ?_⟩
  ext i j
  simpa only [Matrix.mul_apply, Matrix.one_apply, dotProduct] using h i j

/-- The identity matrix forms a biorthogonal modal frame with itself. -/
theorem isBiorthogonalFrame_one : IsBiorthogonalFrame (1 : Matrix σ σ K) 1 := Matrix.one_mul 1

/-- Left inversion `B *ᵥ (A *ᵥ v) = v` for any biorthogonal modal frame `(B, A)`. -/
theorem IsBiorthogonalFrame.mulVec_mulVec {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A)
    (v : σ → K) : B *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, h.mul_eq_one, Matrix.one_mulVec]

/-- Modewise scaling of row `n` of `B` on the left by `s n` and column `n` of `A` on the right by
`s n`, where `s n * s n = 1` for every `n`, preserves `Matrix.IsBiorthogonalFrame`. -/
theorem IsBiorthogonalFrame.of_mul_row_col {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A)
    {s : σ → K} (hs : ∀ n : σ, s n * s n = 1) :
    IsBiorthogonalFrame (Matrix.of fun n i ↦ s n * B n i) (Matrix.of fun i n ↦ A i n * s n) := by
  rw [isBiorthogonalFrame_iff]
  ext m n
  have hmn := h.dotProduct_col m n
  simp only [dotProduct] at hmn
  have hsum : ∑ i : σ, (s m * B m i) * (A i n * s n) = s m * (∑ i : σ, B m i * A i n) * s n := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [mul_assoc]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hsum, hmn]
  split_ifs with h_eq
  · subst h_eq; simp [hs]
  · simp

end Semiring

section CommSemiring
variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring K]

/-- Over a commutative semiring, transposing `(B, A)` swaps the roles of modal and dual matrices. -/
theorem IsBiorthogonalFrame.transpose {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A) :
    IsBiorthogonalFrame Aᵀ Bᵀ := by
  rw [isBiorthogonalFrame_iff, ← Matrix.transpose_mul, h.mul_eq_one, Matrix.transpose_one]

/-- Over a commutative semiring, scaling both row `n` of `B` and column `n` of `A` by `s n` with
`s n * s n = 1` preserves `Matrix.IsBiorthogonalFrame`. -/
theorem IsBiorthogonalFrame.sign_scale {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A)
    {s : σ → K} (hs : ∀ n : σ, s n * s n = 1) :
    IsBiorthogonalFrame (Matrix.of fun n i ↦ s n * B n i) (Matrix.of fun i n ↦ s n * A i n) := by
  simpa only [mul_comm (A _ _)] using h.of_mul_row_col hs

end CommSemiring

section CommRing
variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [CommRing K]

/-- Over a commutative ring, `B * A = 1` implies the reverse matrix identity `A * B = 1`. -/
theorem IsBiorthogonalFrame.mul_comm {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A) :
    A * B = 1 := mul_eq_one_comm.mp h

/-- Symmetry of `Matrix.IsBiorthogonalFrame` over a commutative ring. -/
theorem IsBiorthogonalFrame.symm {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A) :
    IsBiorthogonalFrame A B := h.mul_comm

/-- Right inversion `A *ᵥ (B *ᵥ v) = v` over a commutative ring. -/
theorem IsBiorthogonalFrame.mulVec_mulVec_symm {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) (v : σ → K) : A *ᵥ (B *ᵥ v) = v := h.symm.mulVec_mulVec v

/-- Coordinatewise resolution of the identity `∑ m, A i m * B m j = δ_{i, j}` over a commutative
ring. -/
theorem IsBiorthogonalFrame.sum_col_mul_row {B A : Matrix σ σ K} (h : IsBiorthogonalFrame B A)
    (i j : σ) : ∑ m : σ, A i m * B m j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h.mul_comm i) j

/-- Outer-product modal projector resolution `∑ n, vecMulVec (fun i ↦ A i n) (B n) = 1`. -/
theorem IsBiorthogonalFrame.sum_vecMulVec_col_row {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) :
    ∑ n : σ, Matrix.vecMulVec (fun i ↦ A i n) (B n) = 1 := by
  ext i j
  simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply] using
    h.sum_col_mul_row i j

/-- Coordinatewise modal expansion `∑ n, (B n ⬝ᵥ v) * A i n = v i` of `v : σ → K` along `(B, A)`. -/
theorem IsBiorthogonalFrame.sum_dotProduct_mul_col {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) (v : σ → K) (i : σ) :
    ∑ n : σ, (B n ⬝ᵥ v) * A i n = v i := by
  have hv := congrFun (h.mulVec_mulVec_symm v) i
  simpa only [Matrix.mulVec, dotProduct, _root_.mul_comm (A i _)] using hv

/-- **Modal resolution of the identity**: every vector `v : σ → K` expands along the modal columns
of `A` with scalar amplitudes `B n ⬝ᵥ v`. -/
theorem IsBiorthogonalFrame.sum_dotProduct_smul_col {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) (v : σ → K) :
    ∑ n : σ, (B n ⬝ᵥ v) • (fun i ↦ A i n) = v := by
  ext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.sum_dotProduct_mul_col v i

/-- Dual modal expansion of any covector `w : σ → K` along the rows of `B`. -/
theorem IsBiorthogonalFrame.sum_dotProduct_smul_row {B A : Matrix σ σ K}
    (h : IsBiorthogonalFrame B A) (w : σ → K) :
    ∑ n : σ, (w ⬝ᵥ fun i ↦ A i n) • B n = w := by
  ext j
  calc
    (∑ n : σ, (w ⬝ᵥ fun i ↦ A i n) • B n) j
      = ∑ n : σ, (∑ i : σ, w i * A i n) * B n j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    _ = ∑ i : σ, w i * (∑ n : σ, A i n * B n j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = w j := by simp [h.sum_col_mul_row]

end CommRing

section Eigenvectors
variable {σ K : Type*} [Fintype σ]

/-- **Biorthogonality of left and right eigenvectors**: over a commutative ring without zero
divisors, a right eigenvector `α` of `J` with eigenvalue `μ₁` and a left eigenvector `β` of `J`
with distinct eigenvalue `μ₂ ≠ μ₁` satisfy `β ⬝ᵥ α = 0`. -/
theorem dotProduct_eq_zero_of_eigenvectors_ne [CommRing K] [NoZeroDivisors K]
    {J : Matrix σ σ K} {α β : σ → K} {μ₁ μ₂ : K}
    (hα : J *ᵥ α = μ₁ • α) (hβ : β ᵥ* J = μ₂ • β) (hne : μ₁ ≠ μ₂) :
    β ⬝ᵥ α = 0 := by
  have hpair : μ₁ * (β ⬝ᵥ α) = μ₂ * (β ⬝ᵥ α) := by
    calc
      μ₁ * (β ⬝ᵥ α) = β ⬝ᵥ (μ₁ • α) := by rw [dotProduct_smul, smul_eq_mul]
      _ = β ⬝ᵥ (J *ᵥ α) := by rw [hα]
      _ = (β ᵥ* J) ⬝ᵥ α := Matrix.dotProduct_mulVec β J α
      _ = (μ₂ • β) ⬝ᵥ α := by rw [hβ]
      _ = μ₂ * (β ⬝ᵥ α) := by rw [smul_dotProduct, smul_eq_mul]
  have hsub : (μ₁ - μ₂) * (β ⬝ᵥ α) = 0 := by rw [sub_mul, hpair, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Families of right eigenvectors (columns of `A`) and normalized left eigenvectors (rows of `B`)
associated with pairwise distinct eigenvalues `μ` automatically form a biorthogonal modal frame. -/
theorem isBiorthogonalFrame_of_eigenvectors [DecidableEq σ] [CommRing K] [NoZeroDivisors K]
    {J B A : Matrix σ σ K} {μ : σ → K}
    (hA : ∀ n : σ, J *ᵥ (fun i ↦ A i n) = μ n • (fun i ↦ A i n))
    (hB : ∀ n : σ, B n ᵥ* J = μ n • B n) (hnorm : ∀ n : σ, B n ⬝ᵥ (fun i ↦ A i n) = 1)
    (hμ : Function.Injective μ) : IsBiorthogonalFrame B A := by
  rw [isBiorthogonalFrame_iff_dotProduct_col]
  intro i j
  split_ifs with hij
  · subst hij; exact hnorm i
  · exact dotProduct_eq_zero_of_eigenvectors_ne (hA j) (hB i) (hμ.ne (Ne.symm hij))

/-- A biorthogonal right-eigenframe `(B, A)` with `J *ᵥ col_n(A) = μ n • col_n(A)` diagonalizes
`J` via `B * J * A = diagonal μ`. -/
theorem mul_mul_eq_diagonal_of_eigenvectors [DecidableEq σ] [CommSemiring K]
    {J B A : Matrix σ σ K} {μ : σ → K} (hBA : IsBiorthogonalFrame B A)
    (hA : ∀ n : σ, J *ᵥ (fun i ↦ A i n) = μ n • (fun i ↦ A i n)) :
    B * J * A = Matrix.diagonal μ := by
  ext m n
  have hentry : (B * J * A) m n = B m ⬝ᵥ (J *ᵥ fun i ↦ A i n) := by rw [Matrix.mul_assoc]; rfl
  rw [hentry, hA n, dotProduct_smul, smul_eq_mul, hBA.dotProduct_col m n, Matrix.diagonal_apply]
  split_ifs with hmn
  · subst hmn; simp
  · simp

end Eigenvectors

end Matrix

/-! ## 2. Stoichiometric Reaction Drift, Jacobian Decomposition, and CSP Mode Amplitudes -/

namespace ODE

section StoichiometricDrift
variable {σ ρ R : Type*} [Fintype ρ]

/-- The **stoichiometric reaction drift** `g(y) = S *ᵥ r(y)` of a reaction system with
stoichiometric matrix `S : Matrix σ ρ R` and reaction-rate map `r : (σ → R) → ρ → R`. -/
def stoichiometricDrift [Semiring R] (S : Matrix σ ρ R) (r : (σ → R) → ρ → R) (y : σ → R) :
    σ → R := S *ᵥ r y

theorem stoichiometricDrift_def [Semiring R] (S : Matrix σ ρ R) (r : (σ → R) → ρ → R)
    (y : σ → R) : stoichiometricDrift S r y = S *ᵥ r y := rfl

@[simp, grind =]
theorem stoichiometricDrift_apply [Semiring R] (S : Matrix σ ρ R) (r : (σ → R) → ρ → R)
    (y : σ → R) (i : σ) : stoichiometricDrift S r y i = ∑ k : ρ, S i k * r y k := rfl

/-- Decomposition of `ODE.stoichiometricDrift` as a reaction-rate-weighted sum of stoichiometric
column vectors `fun i ↦ S i k`. -/
theorem stoichiometricDrift_eq_sum_smul_col [CommSemiring R] (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (y : σ → R) :
    stoichiometricDrift S r y = ∑ k : ρ, r y k • (fun i ↦ S i k) := by
  ext i; simp [Finset.sum_apply, mul_comm]

end StoichiometricDrift

section StoichiometricJacobian
variable {σ ρ : Type*} [Fintype ρ]

/-- **Fréchet derivative of the stoichiometric drift**: if each reaction rate `z ↦ r z k` has
Fréchet derivative `dr k` at `y`, then `stoichiometricDrift S r` has Fréchet derivative
`∑ k, (dr k).smulRight (fun i ↦ S i k)` at `y`. -/
theorem hasFDerivAt_stoichiometricDrift [Finite σ] {S : Matrix σ ρ ℝ} {r : (σ → ℝ) → ρ → ℝ}
    {dr : ρ → (σ → ℝ) →L[ℝ] ℝ} {y : σ → ℝ}
    (hdr : ∀ k : ρ, HasFDerivAt (fun z ↦ r z k) (dr k) y) :
    HasFDerivAt (stoichiometricDrift S r) (∑ k : ρ, (dr k).smulRight (fun i ↦ S i k)) y := by
  cases nonempty_fintype σ
  rw [funext (stoichiometricDrift_eq_sum_smul_col S r)]
  exact HasFDerivAt.fun_sum fun k _ ↦ (hdr k).smul_const (fun i ↦ S i k)

/-- **Elementary reaction Jacobian matrix representation**: the matrix-vector action of the sum of
rank-one reaction Jacobian matrices `Matrix.of (fun i j ↦ S i k * dr k (Pi.single j 1))` coincides
with the Fréchet derivative operator `∑ k, (dr k).smulRight (fun i ↦ S i k)`. -/
theorem sum_reactionJacobian_mulVec [Fintype σ] [DecidableEq σ] (S : Matrix σ ρ ℝ)
    (dr : ρ → (σ → ℝ) →L[ℝ] ℝ) (v : σ → ℝ) :
    (∑ k : ρ, Matrix.of (fun i j ↦ S i k * dr k (Pi.single j 1))) *ᵥ v =
      (∑ k : ρ, (dr k).smulRight (fun i ↦ S i k)) v := by
  have hv : ∑ j : σ, v j • Pi.single j (1 : ℝ) = v := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hdr_apply (k : ρ) : dr k v = ∑ j : σ, dr k (Pi.single j 1) * v j := by
    conv_lhs => rw [← hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : σ, (∑ k : ρ, S i k * dr k (Pi.single j 1)) * v j
      = ∑ k : ρ, S i k * (∑ j : σ, dr k (Pi.single j 1) * v j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ k : ρ, dr k v * S i k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← hdr_apply k, mul_comm]

/-- Evaluation of `fderiv ℝ (stoichiometricDrift S r) y` via the sum of elementary reaction
Jacobian matrices. -/
theorem fderiv_stoichiometricDrift_apply [Fintype σ] [DecidableEq σ] {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {dr : ρ → (σ → ℝ) →L[ℝ] ℝ} {y : σ → ℝ}
    (hdr : ∀ k : ρ, HasFDerivAt (fun z ↦ r z k) (dr k) y) (v : σ → ℝ) :
    fderiv ℝ (stoichiometricDrift S r) y v =
      (∑ k : ρ, Matrix.of (fun i j ↦ S i k * dr k (Pi.single j 1))) *ᵥ v := by
  rw [(hasFDerivAt_stoichiometricDrift hdr).fderiv, sum_reactionJacobian_mulVec]

end StoichiometricJacobian

section ModeAmplitudes
variable {σ ρ R : Type*} [Fintype σ] [Fintype ρ]

/-- The `n`-th **CSP mode amplitude** `f^n(y) = B n ⬝ᵥ stoichiometricDrift S r y` obtained by
projecting the stoichiometric drift onto the `n`-th dual row vector `B n`. -/
def cspModeAmplitude [Semiring R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (n : σ) (y : σ → R) : R := B n ⬝ᵥ stoichiometricDrift S r y

theorem cspModeAmplitude_def [Semiring R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (n : σ) (y : σ → R) :
    cspModeAmplitude B S r n y = B n ⬝ᵥ stoichiometricDrift S r y := rfl

/-- Reaction-by-reaction expansion `f^n(y) = ∑ k, (B n ⬝ᵥ col_k(S)) * r(y)_k` of the `n`-th CSP
mode amplitude. -/
theorem cspModeAmplitude_eq_sum [Semiring R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (n : σ) (y : σ → R) :
    cspModeAmplitude B S r n y = ∑ k : ρ, (B n ⬝ᵥ fun i ↦ S i k) * r y k := by
  simp only [cspModeAmplitude, stoichiometricDrift, Matrix.mulVec, dotProduct]
  calc
    ∑ i : σ, B n i * ∑ k : ρ, S i k * r y k
      = ∑ k : ρ, ∑ i : σ, (B n i * S i k) * r y k := by
        simp_rw [Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
    _ = ∑ k : ρ, (∑ i : σ, B n i * S i k) * r y k := by simp_rw [Finset.sum_mul]

@[simp]
theorem cspModeAmplitude_scale_row [Semiring R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (s : σ → R) (n : σ) (y : σ → R) :
    cspModeAmplitude (Matrix.of fun m i ↦ s m * B m i) S r n y =
      s n * cspModeAmplitude B S r n y := by
  simp only [cspModeAmplitude, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_assoc]

end ModeAmplitudes

end ODE

namespace Matrix

/-- **Exact CSP modal expansion of the stoichiometric drift**: for any biorthogonal modal frame
`(B, A)` over a commutative ring, summing `cspModeAmplitude B S r n y • col_n(A)` over all modes
recovers `stoichiometricDrift S r y`. -/
theorem IsBiorthogonalFrame.sum_cspModeAmplitude_smul_col {σ ρ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype ρ] [CommRing R] {B A : Matrix σ σ R}
    (hBA : IsBiorthogonalFrame B A) (S : Matrix σ ρ R) (r : (σ → R) → ρ → R) (y : σ → R) :
    ∑ n : σ, ODE.cspModeAmplitude B S r n y • (fun i ↦ A i n) = ODE.stoichiometricDrift S r y :=
  hBA.sum_dotProduct_smul_col (ODE.stoichiometricDrift S r y)

end Matrix

namespace ODE

section SignNormalization
variable {σ ρ R : Type*} [Fintype σ] [Fintype ρ]

/-- Pointwise CSP mode-sign factor `+1` when `0 ≤ cspModeAmplitude B S r n y` and `-1` otherwise,
used to orient mode directions so that all mode amplitudes at `y` are nonnegative. -/
def cspModeSign [Ring R] [LinearOrder R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (y : σ → R) (n : σ) : R :=
  if 0 ≤ cspModeAmplitude B S r n y then 1 else -1

theorem cspModeSign_def [Ring R] [LinearOrder R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (y : σ → R) (n : σ) :
    cspModeSign B S r y n = if 0 ≤ cspModeAmplitude B S r n y then 1 else -1 := rfl

@[simp, grind =]
theorem cspModeSign_mul_self [Ring R] [LinearOrder R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (y : σ → R) (n : σ) :
    cspModeSign B S r y n * cspModeSign B S r y n = 1 := by
  unfold cspModeSign; split_ifs <;> simp

/-- Rescaling `(B, A)` by `cspModeSign B S r y` preserves `Matrix.IsBiorthogonalFrame`. -/
theorem isBiorthogonalFrame_signNormalized [DecidableEq σ] [CommRing R] [LinearOrder R]
    {B A : Matrix σ σ R} (hBA : Matrix.IsBiorthogonalFrame B A) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (y : σ → R) :
    Matrix.IsBiorthogonalFrame
      (Matrix.of fun n i ↦ cspModeSign B S r y n * B n i)
      (Matrix.of fun i n ↦ cspModeSign B S r y n * A i n) :=
  hBA.sign_scale (cspModeSign_mul_self B S r y)

/-- After rescaling rows of `B` by `cspModeSign B S r y`, the `n`-th CSP mode amplitude at `y`
equals `|cspModeAmplitude B S r n y|`. -/
theorem cspModeAmplitude_signNormalized_eq_abs [Ring R] [LinearOrder R] [AddLeftMono R]
    (B : Matrix σ σ R) (S : Matrix σ ρ R) (r : (σ → R) → ρ → R) (n : σ) (y : σ → R) :
    cspModeAmplitude (Matrix.of fun m i ↦ cspModeSign B S r y m * B m i) S r n y =
      |cspModeAmplitude B S r n y| := by
  rw [cspModeAmplitude_scale_row, cspModeSign]
  split_ifs with hnonneg
  · rw [one_mul, abs_of_nonneg hnonneg]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnonneg)]

/-- After rescaling rows of `B` by `cspModeSign B S r y`, every CSP mode amplitude at `y` is
nonnegative. -/
theorem cspModeAmplitude_signNormalized_nonneg [Ring R] [LinearOrder R] [AddLeftMono R]
    (B : Matrix σ σ R) (S : Matrix σ ρ R) (r : (σ → R) → ρ → R) (n : σ) (y : σ → R) :
    0 ≤ cspModeAmplitude (Matrix.of fun m i ↦ cspModeSign B S r y m * B m i) S r n y := by
  rw [cspModeAmplitude_signNormalized_eq_abs]; exact abs_nonneg _

/-- **CSP mode-sign normalization**: given a biorthogonal modal frame `(B, A)` and state `y` over
an ordered commutative ring, rescaling each mode `n` by
`if 0 ≤ cspModeAmplitude B S r n y then 1 else -1` yields a biorthogonal modal frame `(B', A')`
with nonnegative mode amplitudes equal to `|cspModeAmplitude B S r n y|`. -/
theorem exists_signNormalized_biorthogonalFrame [DecidableEq σ] [CommRing R] [LinearOrder R]
    [AddLeftMono R] {B A : Matrix σ σ R} (hBA : Matrix.IsBiorthogonalFrame B A)
    (S : Matrix σ ρ R) (r : (σ → R) → ρ → R) (y : σ → R) :
    ∃ B' A' : Matrix σ σ R, Matrix.IsBiorthogonalFrame B' A' ∧
      (∀ n i, B' n i = (if 0 ≤ cspModeAmplitude B S r n y then 1 else -1) * B n i) ∧
      (∀ i n, A' i n = (if 0 ≤ cspModeAmplitude B S r n y then 1 else -1) * A i n) ∧
      (∀ n, 0 ≤ cspModeAmplitude B' S r n y) ∧
      (∀ n, cspModeAmplitude B' S r n y = |cspModeAmplitude B S r n y|) :=
  ⟨Matrix.of fun n i ↦ cspModeSign B S r y n * B n i,
    Matrix.of fun i n ↦ cspModeSign B S r y n * A i n,
    isBiorthogonalFrame_signNormalized hBA S r y, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun n ↦ cspModeAmplitude_signNormalized_nonneg B S r n y,
    fun n ↦ cspModeAmplitude_signNormalized_eq_abs B S r n y⟩

end SignNormalization

section FastSlowPartition
variable {σ ρ R : Type*} [Fintype σ] [Fintype ρ]

/-- The **zero-order CSP slow manifold** associated with a fast-mode index set `fast : Finset σ`,
defined as the state locus `{y | ∀ m ∈ fast, cspModeAmplitude B S r m y = 0}` where all designated
fast modes are exhausted. -/
def cspSlowManifold [Semiring R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) : Set (σ → R) :=
  {y | ∀ m ∈ fast, cspModeAmplitude B S r m y = 0}

theorem cspSlowManifold_def [Semiring R] (B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) :
    cspSlowManifold B S r fast = {y | ∀ m ∈ fast, cspModeAmplitude B S r m y = 0} := rfl

@[simp, grind =]
theorem mem_cspSlowManifold_iff [Semiring R] {B : Matrix σ σ R} {S : Matrix σ ρ R}
    {r : (σ → R) → ρ → R} {fast : Finset σ} {y : σ → R} :
    y ∈ cspSlowManifold B S r fast ↔ ∀ m ∈ fast, cspModeAmplitude B S r m y = 0 := Iff.rfl

/-- The **CSP slow drift** obtained by retaining only the slow-mode projections `m ∈ fastᶜ` in the
modal expansion of `stoichiometricDrift S r y`. -/
def cspSlowDrift [DecidableEq σ] [Semiring R] (A B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) (y : σ → R) : σ → R :=
  ∑ m ∈ fastᶜ, cspModeAmplitude B S r m y • (fun i ↦ A i m)

theorem cspSlowDrift_def [DecidableEq σ] [Semiring R] (A B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) (y : σ → R) :
    cspSlowDrift A B S r fast y = ∑ m ∈ fastᶜ, cspModeAmplitude B S r m y • (fun i ↦ A i m) := rfl

@[simp, grind =]
theorem cspSlowDrift_apply [DecidableEq σ] [Semiring R] (A B : Matrix σ σ R) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) (y : σ → R) (i : σ) :
    cspSlowDrift A B S r fast y i = ∑ m ∈ fastᶜ, cspModeAmplitude B S r m y * A i m := by
  simp [cspSlowDrift, Finset.sum_apply]

/-- **Exact fast-slow CSP drift splitting**: for any biorthogonal modal frame `(B, A)` over a
commutative ring, `stoichiometricDrift S r y` splits into its `fast` modal component plus
`cspSlowDrift A B S r fast y`. -/
theorem stoichiometricDrift_eq_fast_add_cspSlowDrift [DecidableEq σ] [CommRing R]
    {B A : Matrix σ σ R} (hBA : Matrix.IsBiorthogonalFrame B A) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) (y : σ → R) :
    stoichiometricDrift S r y =
      (∑ m ∈ fast, cspModeAmplitude B S r m y • (fun i ↦ A i m)) +
        cspSlowDrift A B S r fast y := by
  rw [← hBA.sum_cspModeAmplitude_smul_col S r y, cspSlowDrift, ← Finset.sum_add_sum_compl fast]

/-- Difference between the full stoichiometric drift and `cspSlowDrift` equals the fast modal
sum. -/
theorem stoichiometricDrift_sub_cspSlowDrift [DecidableEq σ] [CommRing R]
    {B A : Matrix σ σ R} (hBA : Matrix.IsBiorthogonalFrame B A) (S : Matrix σ ρ R)
    (r : (σ → R) → ρ → R) (fast : Finset σ) (y : σ → R) :
    stoichiometricDrift S r y - cspSlowDrift A B S r fast y =
      ∑ m ∈ fast, cspModeAmplitude B S r m y • (fun i ↦ A i m) := by
  rw [stoichiometricDrift_eq_fast_add_cspSlowDrift hBA S r fast y, add_sub_cancel_right]

/-- **Slow-manifold drift coincidence**: on `cspSlowManifold B S r fast`, the full stoichiometric
drift coincides identically with `cspSlowDrift A B S r fast y`. -/
theorem stoichiometricDrift_eq_cspSlowDrift_of_mem [DecidableEq σ] [CommRing R]
    {B A : Matrix σ σ R} (hBA : Matrix.IsBiorthogonalFrame B A) {S : Matrix σ ρ R}
    {r : (σ → R) → ρ → R} {fast : Finset σ} {y : σ → R}
    (hy : y ∈ cspSlowManifold B S r fast) :
    stoichiometricDrift S r y = cspSlowDrift A B S r fast y := by
  rw [stoichiometricDrift_eq_fast_add_cspSlowDrift hBA S r fast y,
    Finset.sum_eq_zero fun m hm ↦ by rw [hy m hm, zero_smul], zero_add]

end FastSlowPartition

section FastSlowNorm
variable {σ ρ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ρ]

/-- **Quantitative fast-mode residual bound**: over `ℝ`, the norm discrepancy between
`stoichiometricDrift S r y` and `cspSlowDrift A B S r fast y` is bounded by
`∑ m ∈ fast, |cspModeAmplitude B S r m y| * ‖fun i ↦ A i m‖`. -/
theorem norm_stoichiometricDrift_sub_cspSlowDrift_le {B A : Matrix σ σ ℝ}
    (hBA : Matrix.IsBiorthogonalFrame B A) (S : Matrix σ ρ ℝ) (r : (σ → ℝ) → ρ → ℝ)
    (fast : Finset σ) (y : σ → ℝ) :
    ‖stoichiometricDrift S r y - cspSlowDrift A B S r fast y‖ ≤
      ∑ m ∈ fast, |cspModeAmplitude B S r m y| * ‖fun i ↦ A i m‖ := by
  rw [stoichiometricDrift_sub_cspSlowDrift hBA S r fast y]
  exact (norm_sum_le fast _).trans_eq <|
    Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs]

end FastSlowNorm

/-! ## 3. Amplitude Participation Index (`API`) and Slow-Manifold Flux Balance -/

section L1RatioHelpers
variable {ρ : Type*} [Fintype ρ]

private lemma abs_div_sum_abs_le_one (c : ρ → ℝ) (k : ρ) :
    |(c k / ∑ j : ρ, |c j|)| ≤ 1 := by
  set D : ℝ := ∑ j : ρ, |c j|
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hD : D = 0
  · simp [hD]
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD)
    rw [abs_div, abs_of_pos hD_pos, div_le_one hD_pos]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j)) (Finset.mem_univ k)

private lemma sum_abs_div_sum_abs_eq_one {c : ρ → ℝ} (hden : ∑ j : ρ, |c j| ≠ 0) :
    ∑ k : ρ, |(c k / ∑ j : ρ, |c j|)| = 1 := by
  set D : ℝ := ∑ j : ρ, |c j|
  have hD_pos : 0 < D :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hden)
  simp_rw [abs_div, abs_of_pos hD_pos, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self hden

private lemma sum_filter_pos_eq_half_add (P : ρ → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < P k), P k =
      ((∑ k : ρ, |P k|) + ∑ k : ρ, P k) / 2 := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [abs_of_pos hk]; ring
  · rw [abs_of_nonpos (le_of_not_gt hk)]; ring

private lemma sum_filter_neg_eq_neg_half_sub (P : ρ → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ P k < 0), P k =
      -((∑ k : ρ, |P k|) - ∑ k : ρ, P k) / 2 := by
  rw [Finset.sum_filter, show -((∑ k : ρ, |P k|) - ∑ k : ρ, P k) / 2 =
      ((∑ k : ρ, P k) - ∑ k : ρ, |P k|) * 2⁻¹ by ring,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · rw [abs_of_neg hk]; ring
  · rw [abs_of_nonneg (le_of_not_gt hk)]; ring

end L1RatioHelpers

section AmplitudeParticipationIndex
variable {σ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- The CSP **Amplitude Participation Index** (`API`) measuring the relative signed contribution of
elementary reaction `k : ρ` to the `n`-th CSP mode amplitude at state `y : σ → ℝ`. -/
noncomputable def amplitudeParticipationIndex (B : Matrix σ σ ℝ) (S : Matrix σ ρ ℝ)
    (r : (σ → ℝ) → ρ → ℝ) (n : σ) (k : ρ) (y : σ → ℝ) : ℝ :=
  ((B n ⬝ᵥ fun i ↦ S i k) * r y k) / ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j|

theorem amplitudeParticipationIndex_def (B : Matrix σ σ ℝ) (S : Matrix σ ρ ℝ)
    (r : (σ → ℝ) → ρ → ℝ) (n : σ) (k : ρ) (y : σ → ℝ) :
    amplitudeParticipationIndex B S r n k y =
      ((B n ⬝ᵥ fun i ↦ S i k) * r y k) / ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| := rfl

/-- When all projected reaction fluxes vanish (`∑ j, |(B n ⬝ᵥ col_j(S)) * r(y)_j| = 0`), every
Amplitude Participation Index vanishes. -/
theorem amplitudeParticipationIndex_eq_zero_of_sum_abs_eq_zero {B : Matrix σ σ ℝ}
    {S : Matrix σ ρ ℝ} {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ}
    (hz : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| = 0) (k : ρ) :
    amplitudeParticipationIndex B S r n k y = 0 := by
  rw [amplitudeParticipationIndex, hz, div_zero]

/-- Every Amplitude Participation Index has magnitude at most `1`. -/
theorem abs_amplitudeParticipationIndex_le_one (B : Matrix σ σ ℝ) (S : Matrix σ ρ ℝ)
    (r : (σ → ℝ) → ρ → ℝ) (n : σ) (k : ρ) (y : σ → ℝ) :
    |amplitudeParticipationIndex B S r n k y| ≤ 1 :=
  abs_div_sum_abs_le_one (fun j ↦ (B n ⬝ᵥ fun i ↦ S i j) * r y j) k

/-- **Unit `ℓ¹`-normalization of `API`**: whenever at least one projected reaction flux is active,
`∑ k, |amplitudeParticipationIndex B S r n k y| = 1`. -/
theorem sum_abs_amplitudeParticipationIndex_eq_one {B : Matrix σ σ ℝ} {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ}
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k : ρ, |amplitudeParticipationIndex B S r n k y| = 1 :=
  sum_abs_div_sum_abs_eq_one hden

/-- Signed sum of `amplitudeParticipationIndex` over all reactions equals `cspModeAmplitude`
divided by total absolute projected reaction flux. -/
theorem sum_amplitudeParticipationIndex_eq_div (B : Matrix σ σ ℝ) (S : Matrix σ ρ ℝ)
    (r : (σ → ℝ) → ρ → ℝ) (n : σ) (y : σ → ℝ) :
    ∑ k : ρ, amplitudeParticipationIndex B S r n k y =
      cspModeAmplitude B S r n y / ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| := by
  simp_rw [amplitudeParticipationIndex, cspModeAmplitude_eq_sum, div_eq_mul_inv, ← Finset.sum_mul]

/-- **Positive `API` sub-sum law**: whenever the total absolute projected reaction flux `D` is
nonzero, the strictly positive `API` terms sum to `(1 + cspModeAmplitude B S r n y / D) / 2`. -/
theorem sum_pos_amplitudeParticipationIndex {B : Matrix σ σ ℝ} {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ}
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < amplitudeParticipationIndex B S r n k y),
        amplitudeParticipationIndex B S r n k y =
      (1 + cspModeAmplitude B S r n y / ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j|) / 2 := by
  rw [sum_filter_pos_eq_half_add, sum_abs_amplitudeParticipationIndex_eq_one hden,
    sum_amplitudeParticipationIndex_eq_div]

/-- **Negative `API` sub-sum law**: whenever the total absolute projected reaction flux `D` is
nonzero, the strictly negative `API` terms sum to `-(1 - cspModeAmplitude B S r n y / D) / 2`. -/
theorem sum_neg_amplitudeParticipationIndex {B : Matrix σ σ ℝ} {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ}
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ amplitudeParticipationIndex B S r n k y < 0),
        amplitudeParticipationIndex B S r n k y =
      -(1 - cspModeAmplitude B S r n y / ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j|) / 2 := by
  rw [sum_filter_neg_eq_neg_half_sub, sum_abs_amplitudeParticipationIndex_eq_one hden,
    sum_amplitudeParticipationIndex_eq_div]

/-- **Slow-manifold positive `API` balance**: on an active exhausted mode (`cspModeAmplitude = 0`
and nonzero flux denominator), the strictly positive `API` terms sum to `1 / 2`. -/
theorem sum_pos_amplitudeParticipationIndex_of_eq_zero {B : Matrix σ σ ℝ} {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ} (hf : cspModeAmplitude B S r n y = 0)
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < amplitudeParticipationIndex B S r n k y),
      amplitudeParticipationIndex B S r n k y = 1 / 2 := by
  rw [sum_pos_amplitudeParticipationIndex hden, hf, zero_div, add_zero]

/-- **Slow-manifold negative `API` balance**: on an active exhausted mode (`cspModeAmplitude = 0`
and nonzero flux denominator), the strictly negative `API` terms sum to `-(1 / 2)`. -/
theorem sum_neg_amplitudeParticipationIndex_of_eq_zero {B : Matrix σ σ ℝ} {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ} (hf : cspModeAmplitude B S r n y = 0)
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ amplitudeParticipationIndex B S r n k y < 0),
      amplitudeParticipationIndex B S r n k y = -(1 / 2) := by
  rw [sum_neg_amplitudeParticipationIndex hden, hf, zero_div, sub_zero, neg_div]

/-- On an active exhausted mode, the magnitudes of the strictly negative `API` terms sum to
`1 / 2`. -/
theorem sum_abs_neg_amplitudeParticipationIndex_of_eq_zero {B : Matrix σ σ ℝ} {S : Matrix σ ρ ℝ}
    {r : (σ → ℝ) → ρ → ℝ} {n : σ} {y : σ → ℝ} (hf : cspModeAmplitude B S r n y = 0)
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ amplitudeParticipationIndex B S r n k y < 0),
      |amplitudeParticipationIndex B S r n k y| = 1 / 2 := by
  have hneg : ∑ k ∈ Finset.univ.filter (fun k ↦ amplitudeParticipationIndex B S r n k y < 0),
        |amplitudeParticipationIndex B S r n k y| =
      -(∑ k ∈ Finset.univ.filter (fun k ↦ amplitudeParticipationIndex B S r n k y < 0),
        amplitudeParticipationIndex B S r n k y) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ abs_of_neg (Finset.mem_filter.mp hk).2
  rw [hneg, sum_neg_amplitudeParticipationIndex_of_eq_zero hf hden, neg_neg]

/-- Specialization of `sum_pos_amplitudeParticipationIndex_of_eq_zero` to a state
`y ∈ cspSlowManifold B S r fast` along any fast mode `n ∈ fast`. -/
theorem sum_pos_amplitudeParticipationIndex_of_mem_cspSlowManifold {B : Matrix σ σ ℝ}
    {S : Matrix σ ρ ℝ} {r : (σ → ℝ) → ρ → ℝ} {fast : Finset σ} {n : σ} {y : σ → ℝ}
    (hy : y ∈ cspSlowManifold B S r fast) (hn : n ∈ fast)
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ 0 < amplitudeParticipationIndex B S r n k y),
      amplitudeParticipationIndex B S r n k y = 1 / 2 :=
  sum_pos_amplitudeParticipationIndex_of_eq_zero (hy n hn) hden

/-- Specialization of `sum_neg_amplitudeParticipationIndex_of_eq_zero` to a state
`y ∈ cspSlowManifold B S r fast` along any fast mode `n ∈ fast`. -/
theorem sum_neg_amplitudeParticipationIndex_of_mem_cspSlowManifold {B : Matrix σ σ ℝ}
    {S : Matrix σ ρ ℝ} {r : (σ → ℝ) → ρ → ℝ} {fast : Finset σ} {n : σ} {y : σ → ℝ}
    (hy : y ∈ cspSlowManifold B S r fast) (hn : n ∈ fast)
    (hden : ∑ j : ρ, |(B n ⬝ᵥ fun i ↦ S i j) * r y j| ≠ 0) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ amplitudeParticipationIndex B S r n k y < 0),
      amplitudeParticipationIndex B S r n k y = -(1 / 2) :=
  sum_neg_amplitudeParticipationIndex_of_eq_zero (hy n hn) hden

end AmplitudeParticipationIndex

/-! ## 4. Eigenvalue Reaction Contributions, Modal Timescale, and Timescale Participation Index -/

section EigenvalueReactionContrib
variable {σ ρ K : Type*} [Fintype σ]

/-- The **eigenvalue reaction contribution** `β ⬝ᵥ (Jpart k *ᵥ α)` measuring the additive
contribution of elementary reaction Jacobian `Jpart k` to a modal eigenvalue paired by `(β, α)`. -/
def eigenvalueReactionContrib [Semiring K] (β : σ → K) (Jpart : ρ → Matrix σ σ K) (α : σ → K)
    (k : ρ) : K := β ⬝ᵥ (Jpart k *ᵥ α)

theorem eigenvalueReactionContrib_def [Semiring K] (β : σ → K) (Jpart : ρ → Matrix σ σ K)
    (α : σ → K) (k : ρ) : eigenvalueReactionContrib β Jpart α k = β ⬝ᵥ (Jpart k *ᵥ α) := rfl

/-- **Rank-one stoichiometric reaction-gradient formula**: when `Jpart k` has rank-one entries
`S i k * gradR k j`, `eigenvalueReactionContrib β Jpart α k` factors into the scalar product
`(β ⬝ᵥ col_k(S)) * (gradR k ⬝ᵥ α)`. -/
theorem eigenvalueReactionContrib_of_eq_mul [Semiring K] (β : σ → K)
    {Jpart : ρ → Matrix σ σ K} (α : σ → K) {S : Matrix σ ρ K} {gradR : ρ → σ → K} {k : ρ}
    (hJ : Jpart k = Matrix.of fun i j ↦ S i k * gradR k j) :
    eigenvalueReactionContrib β Jpart α k = (β ⬝ᵥ fun i ↦ S i k) * (gradR k ⬝ᵥ α) := by
  rw [eigenvalueReactionContrib, hJ]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  calc
    ∑ i : σ, β i * ∑ j : σ, (S i k * gradR k j) * α j
      = ∑ i : σ, (β i * S i k) * ∑ j : σ, gradR k j * α j :=
        Finset.sum_congr rfl fun i _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = (∑ i : σ, β i * S i k) * ∑ j : σ, gradR k j * α j := by rw [← Finset.sum_mul]

@[simp]
theorem eigenvalueReactionContrib_vecMulVec [Semiring K] (β : σ → K) (S : Matrix σ ρ K)
    (gradR : ρ → σ → K) (α : σ → K) (k : ρ) :
    eigenvalueReactionContrib β (fun j ↦ Matrix.vecMulVec (fun i ↦ S i j) (gradR j)) α k =
      (β ⬝ᵥ fun i ↦ S i k) * (gradR k ⬝ᵥ α) :=
  eigenvalueReactionContrib_of_eq_mul β α rfl

/-- **Exact eigenvalue reaction decomposition**: over any commutative ring `K` (including `ℝ` and
`ℂ`), if `(∑ k, Jpart k) *ᵥ α = μ • α` and `β ⬝ᵥ α = 1`, then summing
`eigenvalueReactionContrib β Jpart α k` over all reactions `k : ρ` yields the eigenvalue `μ`. -/
theorem sum_eigenvalueReactionContrib_eq_eigenvalue [Fintype ρ] [CommRing K]
    {β : σ → K} {Jpart : ρ → Matrix σ σ K} {α : σ → K} {μ : K}
    (heig : (∑ k : ρ, Jpart k) *ᵥ α = μ • α) (hnorm : β ⬝ᵥ α = 1) :
    ∑ k : ρ, eigenvalueReactionContrib β Jpart α k = μ := by
  have hsum_mulVec : ∑ k : ρ, Jpart k *ᵥ α = (∑ k : ρ, Jpart k) *ᵥ α := by
    ext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  calc
    ∑ k : ρ, eigenvalueReactionContrib β Jpart α k
      = β ⬝ᵥ ∑ k : ρ, Jpart k *ᵥ α := (dotProduct_sum β Finset.univ _).symm
    _ = β ⬝ᵥ ((∑ k : ρ, Jpart k) *ᵥ α) := by rw [hsum_mulVec]
    _ = β ⬝ᵥ (μ • α) := by rw [heig]
    _ = μ := by rw [dotProduct_smul, smul_eq_mul, hnorm, mul_one]

end EigenvalueReactionContrib

section ModalTimescale
variable {𝕜 : Type*} [NormedField 𝕜]

/-- The **modal timescale** `τ(μ) = ‖μ‖⁻¹` associated with an eigenvalue `μ` in a normed field
`𝕜` (such as `ℝ` or `ℂ`). -/
noncomputable def modalTimescale (μ : 𝕜) : ℝ := ‖μ‖⁻¹

theorem modalTimescale_def (μ : 𝕜) : modalTimescale μ = ‖μ‖⁻¹ := rfl

@[simp, grind =]
theorem modalTimescale_zero : modalTimescale (0 : 𝕜) = 0 := by simp [modalTimescale]

@[simp, grind =]
theorem modalTimescale_neg (μ : 𝕜) : modalTimescale (-μ) = modalTimescale μ := by
  simp [modalTimescale]

/-- Every nonzero eigenvalue `μ ≠ 0` has strictly positive modal timescale
`0 < modalTimescale μ`. -/
theorem modalTimescale_pos {μ : 𝕜} (hμ : μ ≠ 0) : 0 < modalTimescale μ :=
  inv_pos.mpr (norm_pos_iff.mpr hμ)

/-- Real specialization `modalTimescale (μ : ℝ) = |μ|⁻¹`. -/
theorem modalTimescale_real (μ : ℝ) : modalTimescale μ = |μ|⁻¹ := by
  rw [modalTimescale, Real.norm_eq_abs]

end ModalTimescale

section TimescaleParticipationIndex
variable {σ ρ : Type*} [Fintype σ] [Fintype ρ]

/-- The CSP **Timescale Participation Index** (`TPI`) measuring the relative signed contribution of
elementary reaction `k : ρ` to a real modal eigenvalue paired by `(β, α)`. -/
noncomputable def timescaleParticipationIndex (β : σ → ℝ) (Jpart : ρ → Matrix σ σ ℝ)
    (α : σ → ℝ) (k : ρ) : ℝ :=
  eigenvalueReactionContrib β Jpart α k / ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j|

theorem timescaleParticipationIndex_def (β : σ → ℝ) (Jpart : ρ → Matrix σ σ ℝ)
    (α : σ → ℝ) (k : ρ) :
    timescaleParticipationIndex β Jpart α k =
      eigenvalueReactionContrib β Jpart α k /
        ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j| := rfl

/-- Every Timescale Participation Index has magnitude at most `1`. -/
theorem abs_timescaleParticipationIndex_le_one (β : σ → ℝ) (Jpart : ρ → Matrix σ σ ℝ)
    (α : σ → ℝ) (k : ρ) : |timescaleParticipationIndex β Jpart α k| ≤ 1 :=
  abs_div_sum_abs_le_one (eigenvalueReactionContrib β Jpart α) k

/-- **Unit `ℓ¹`-normalization of `TPI`**: whenever at least one reaction eigenvalue contribution
is nonzero, `∑ k, |timescaleParticipationIndex β Jpart α k| = 1`. -/
theorem sum_abs_timescaleParticipationIndex_eq_one {β : σ → ℝ} {Jpart : ρ → Matrix σ σ ℝ}
    {α : σ → ℝ} (hden : ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j| ≠ 0) :
    ∑ k : ρ, |timescaleParticipationIndex β Jpart α k| = 1 :=
  sum_abs_div_sum_abs_eq_one hden

/-- For any nonzero eigenvalue `μ ≠ 0` paired by `(β, α)`, the total absolute eigenvalue reaction
contribution `∑ j, |eigenvalueReactionContrib β Jpart α j|` is strictly positive. -/
theorem sum_abs_eigenvalueReactionContrib_pos_of_eigenvalue_ne_zero {β : σ → ℝ}
    {Jpart : ρ → Matrix σ σ ℝ} {α : σ → ℝ} {μ : ℝ}
    (heig : (∑ k : ρ, Jpart k) *ᵥ α = μ • α) (hnorm : β ⬝ᵥ α = 1) (hμ : μ ≠ 0) :
    0 < ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j| := by
  have hle : |μ| ≤ ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j| := by
    rw [← sum_eigenvalueReactionContrib_eq_eigenvalue heig hnorm]
    exact Finset.abs_sum_le_sum_abs _ _
  exact (abs_pos.mpr hμ).trans_le hle

/-- **Automatic unit `ℓ¹`-normalization of `TPI` for nonzero eigenvalues**: if
`(∑ k, Jpart k) *ᵥ α = μ • α`, `β ⬝ᵥ α = 1`, and `μ ≠ 0`, then
`∑ k, |timescaleParticipationIndex β Jpart α k| = 1`. -/
theorem sum_abs_timescaleParticipationIndex_eq_one_of_eigenvalue_ne_zero {β : σ → ℝ}
    {Jpart : ρ → Matrix σ σ ℝ} {α : σ → ℝ} {μ : ℝ}
    (heig : (∑ k : ρ, Jpart k) *ᵥ α = μ • α) (hnorm : β ⬝ᵥ α = 1) (hμ : μ ≠ 0) :
    ∑ k : ρ, |timescaleParticipationIndex β Jpart α k| = 1 :=
  sum_abs_timescaleParticipationIndex_eq_one
    (sum_abs_eigenvalueReactionContrib_pos_of_eigenvalue_ne_zero heig hnorm hμ).ne'

/-- Signed sum of `timescaleParticipationIndex` over all reactions equals the sum of eigenvalue
reaction contributions divided by the `ℓ¹` denominator. -/
theorem sum_timescaleParticipationIndex_eq_div (β : σ → ℝ) (Jpart : ρ → Matrix σ σ ℝ)
    (α : σ → ℝ) :
    ∑ k : ρ, timescaleParticipationIndex β Jpart α k =
      (∑ k : ρ, eigenvalueReactionContrib β Jpart α k) /
        ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j| := by
  simp_rw [timescaleParticipationIndex, div_eq_mul_inv, ← Finset.sum_mul]

/-- For an eigenpair `(β, α)` with eigenvalue `μ` and `β ⬝ᵥ α = 1`, the signed sum of `TPI` equals
`μ / ∑ j, |eigenvalueReactionContrib β Jpart α j|`. -/
theorem sum_timescaleParticipationIndex_eq_eigenvalue_div {β : σ → ℝ}
    {Jpart : ρ → Matrix σ σ ℝ} {α : σ → ℝ} {μ : ℝ}
    (heig : (∑ k : ρ, Jpart k) *ᵥ α = μ • α) (hnorm : β ⬝ᵥ α = 1) :
    ∑ k : ρ, timescaleParticipationIndex β Jpart α k =
      μ / ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j| := by
  rw [sum_timescaleParticipationIndex_eq_div,
    sum_eigenvalueReactionContrib_eq_eigenvalue heig hnorm]

/-- **Explosive mode characterization**: for `(∑ k, Jpart k) *ᵥ α = μ • α` and `β ⬝ᵥ α = 1`, the
signed sum of `timescaleParticipationIndex` is strictly positive if and only if `0 < μ`. -/
theorem sum_timescaleParticipationIndex_pos_iff {β : σ → ℝ} {Jpart : ρ → Matrix σ σ ℝ}
    {α : σ → ℝ} {μ : ℝ} (heig : (∑ k : ρ, Jpart k) *ᵥ α = μ • α) (hnorm : β ⬝ᵥ α = 1) :
    0 < ∑ k : ρ, timescaleParticipationIndex β Jpart α k ↔ 0 < μ := by
  rw [sum_timescaleParticipationIndex_eq_eigenvalue_div heig hnorm]
  set D : ℝ := ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j|
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨fun hpos ↦ ?_, fun hμ ↦ div_pos hμ
    (sum_abs_eigenvalueReactionContrib_pos_of_eigenvalue_ne_zero heig hnorm hμ.ne')⟩
  have hD_ne : D ≠ 0 := fun hD ↦ by simp [hD] at hpos
  exact (div_pos_iff_of_pos_right (lt_of_le_of_ne hD_nonneg (Ne.symm hD_ne))).mp hpos

/-- **Dissipative mode characterization**: for `(∑ k, Jpart k) *ᵥ α = μ • α` and `β ⬝ᵥ α = 1`, the
signed sum of `timescaleParticipationIndex` is strictly negative if and only if `μ < 0`. -/
theorem sum_timescaleParticipationIndex_neg_iff {β : σ → ℝ} {Jpart : ρ → Matrix σ σ ℝ}
    {α : σ → ℝ} {μ : ℝ} (heig : (∑ k : ρ, Jpart k) *ᵥ α = μ • α) (hnorm : β ⬝ᵥ α = 1) :
    ∑ k : ρ, timescaleParticipationIndex β Jpart α k < 0 ↔ μ < 0 := by
  rw [sum_timescaleParticipationIndex_eq_eigenvalue_div heig hnorm]
  set D : ℝ := ∑ j : ρ, |eigenvalueReactionContrib β Jpart α j|
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨fun hneg ↦ ?_, fun hμ ↦ div_neg_of_neg_of_pos hμ
    (sum_abs_eigenvalueReactionContrib_pos_of_eigenvalue_ne_zero heig hnorm hμ.ne)⟩
  have hD_ne : D ≠ 0 := fun hD ↦ by simp [hD] at hneg
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD_ne)
  exact ((div_neg_iff.mp hneg).resolve_left fun h ↦ absurd h.2 (not_lt_of_ge hD_pos.le)).1

end TimescaleParticipationIndex

/-! ## 5. CSP Pointer (`Po`) and `Fin 2` Reversible Isomerization Benchmark -/

section Pointer
variable {σ K : Type*}

/-- The **CSP Pointer** `Po(α, β) i = α i * β i` giving the diagonal weight of species `i` in the
rank-one modal projector associated with right mode vector `α` and left dual vector `β`. -/
def cspPointer [Mul K] (α β : σ → K) (i : σ) : K := α i * β i

theorem cspPointer_def [Mul K] (α β : σ → K) : cspPointer α β = fun i ↦ α i * β i := rfl

@[simp, grind =]
theorem cspPointer_apply [Mul K] (α β : σ → K) (i : σ) : cspPointer α β i = α i * β i := rfl

/-- `ODE.cspPointer α β` coincides with the diagonal of the outer-product matrix `vecMulVec α β`. -/
theorem cspPointer_eq_diag_vecMulVec [Mul K] (α β : σ → K) :
    cspPointer α β = Matrix.diag (Matrix.vecMulVec α β) := rfl

/-- Simultaneous negation invariance `cspPointer (-α) (-β) = cspPointer α β` over any ring. -/
@[simp, grind =]
theorem cspPointer_neg_neg [Ring K] (α β : σ → K) : cspPointer (-α) (-β) = cspPointer α β := by
  ext i; simp [cspPointer]

/-- Invariance of `ODE.cspPointer` under simultaneous unit-sign scaling `s * s = 1` over a
commutative semiring. -/
theorem cspPointer_smul_of_mul_self_eq_one [CommSemiring K] {s : K} (hs : s * s = 1)
    (α β : σ → K) : cspPointer (s • α) (s • β) = cspPointer α β := by
  ext i; calc
    (s * α i) * (s * β i) = (s * s) * (α i * β i) := by ring
    _ = α i * β i := by rw [hs, one_mul]

/-- Sum of `cspPointer α β` over all species equals `α ⬝ᵥ β`. -/
theorem sum_cspPointer_eq_dotProduct [Fintype σ] [NonUnitalNonAssocSemiring K] (α β : σ → K) :
    ∑ i : σ, cspPointer α β i = α ⬝ᵥ β := rfl

/-- **Species sum-to-unity law for the CSP Pointer**: over a commutative semiring, if
`β ⬝ᵥ α = 1`, then `∑ i, cspPointer α β i = 1`. -/
theorem sum_cspPointer_eq_one [Fintype σ] [CommSemiring K] {α β : σ → K} (h : β ⬝ᵥ α = 1) :
    ∑ i : σ, cspPointer α β i = 1 := by
  rw [sum_cspPointer_eq_dotProduct, dotProduct_comm, h]

/-- **Modal sum-to-unity law for the CSP Pointer**: for any biorthogonal modal frame `(B, A)` over
a commutative ring and every species `i : σ`, summing `cspPointer (col_m A) (B m) i` over all modes
`m : σ` equals `1`. -/
theorem sum_modes_cspPointer_eq_one [Fintype σ] [DecidableEq σ] [CommRing K]
    {B A : Matrix σ σ K} (hBA : Matrix.IsBiorthogonalFrame B A) (i : σ) :
    ∑ m : σ, cspPointer (fun j ↦ A j m) (B m) i = 1 := by
  simpa only [cspPointer_apply, ↓reduceIte] using hBA.sum_col_mul_row i i

end Pointer

section ReversibleBenchmark

/-- Stoichiometric matrix `S = [[-1, 1], [1, -1]]` of the reversible two-species isomerization
network `X₀ ⇌ X₁` on `Fin 2`. -/
def revIsomStoich : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1

/-- Elementary reaction-rate map `r(y) = (k₁ y₀, k₂ y₁)` of `X₀ ⇌ X₁` with rates `k₁, k₂`. -/
def revIsomRate (k₁ k₂ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => k₁ * y 0
  | 1 => k₂ * y 1

/-- Elementary reaction Jacobian matrices `J₀ = [[-k₁, 0], [k₁, 0]]` and
`J₁ = [[0, k₂], [0, -k₂]]` of `X₀ ⇌ X₁`. -/
def revIsomJacobianPart (k₁ k₂ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of fun i j ↦ match i, j with | 0, 0 => -k₁ | 0, 1 => 0 | 1, 0 => k₁ | 1, 1 => 0
  | 1 => Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => k₂ | 1, 0 => 0 | 1, 1 => -k₂

/-- Modal right-eigenvector basis matrix `A(k₁, k₂)` of `X₀ ⇌ X₁`, whose column `0` is the fast
reaction mode `(-1, 1)` and column `1` is the conserved mode `(k₂, k₁) / (k₁ + k₂)`. -/
noncomputable def revIsomBasis (k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => k₂ / (k₁ + k₂) | 1, 0 => 1 | 1, 1 => k₁ / (k₁ + k₂)

/-- Dual left-eigenvector matrix `B(k₁, k₂)` of `X₀ ⇌ X₁`, whose row `0` is
`(-k₁, k₂) / (k₁ + k₂)` and row `1` is the total-mass conservation covector `(1, 1)`. -/
noncomputable def revIsomDualBasis (k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -k₁ / (k₁ + k₂) | 0, 1 => k₂ / (k₁ + k₂) | 1, 0 => 1 | 1, 1 => 1

/-- Biorthogonality `IsBiorthogonalFrame (revIsomDualBasis k₁ k₂) (revIsomBasis k₁ k₂)` for
positive rate constants `k₁, k₂ > 0`. -/
theorem isBiorthogonalFrame_revIsom {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    Matrix.IsBiorthogonalFrame (revIsomDualBasis k₁ k₂) (revIsomBasis k₁ k₂) := by
  have hsum : k₁ + k₂ ≠ 0 := (add_pos hk₁ hk₂).ne'
  rw [Matrix.isBiorthogonalFrame_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, revIsomDualBasis, revIsomBasis] <;>
    field_simp [hsum] <;> ring

private lemma revIsom_dot_stoich_zero {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (revIsomDualBasis k₁ k₂ 0 ⬝ᵥ fun i ↦ revIsomStoich i 0) = 1 ∧
      (revIsomDualBasis k₁ k₂ 0 ⬝ᵥ fun i ↦ revIsomStoich i 1) = -1 := by
  have hsum : k₁ + k₂ ≠ 0 := (add_pos hk₁ hk₂).ne'
  refine ⟨?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two, revIsomDualBasis, revIsomStoich]; field_simp [hsum]
  · simp [dotProduct, Fin.sum_univ_two, revIsomDualBasis, revIsomStoich]; field_simp [hsum]; ring

/-- Fast CSP mode amplitude `f^0(y) = k₁ y₀ - k₂ y₁` of the reversible isomerization network. -/
theorem cspModeAmplitude_revIsom_zero {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (y : Fin 2 → ℝ) :
    cspModeAmplitude (revIsomDualBasis k₁ k₂) revIsomStoich (revIsomRate k₁ k₂) 0 y =
      k₁ * y 0 - k₂ * y 1 := by
  obtain ⟨h0, h1⟩ := revIsom_dot_stoich_zero hk₁ hk₂
  rw [cspModeAmplitude_eq_sum, Fin.sum_univ_two, h0, h1]; simp [revIsomRate, sub_eq_add_neg]

/-- Conserved slow CSP mode amplitude `f^1(y) = 0` of the reversible isomerization network. -/
theorem cspModeAmplitude_revIsom_one (k₁ k₂ : ℝ) (y : Fin 2 → ℝ) :
    cspModeAmplitude (revIsomDualBasis k₁ k₂) revIsomStoich (revIsomRate k₁ k₂) 1 y = 0 := by
  simp [cspModeAmplitude, stoichiometricDrift, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    revIsomDualBasis, revIsomStoich, revIsomRate]; ring

/-- The positive equilibrium state `y_eq = (k₂, k₁)` belongs to the CSP slow manifold for
`fast = {0}`. -/
theorem revIsomEquilibrium_mem_cspSlowManifold {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    (fun i : Fin 2 ↦ if i = 0 then k₂ else k₁) ∈
      cspSlowManifold (revIsomDualBasis k₁ k₂) revIsomStoich (revIsomRate k₁ k₂) {0} := by
  rw [mem_cspSlowManifold_iff]; intro m hm
  rw [Finset.mem_singleton.mp hm, cspModeAmplitude_revIsom_zero hk₁ hk₂]; simp [mul_comm]

/-- **Equilibrium slow-manifold `API` balance on `X₀ ⇌ X₁`**: at `y_eq = (k₂, k₁)` with
`k₁, k₂ > 0`, the individual `API` values are `+1 / 2` and `-1 / 2`, and the strictly positive and
strictly negative `API` sub-sums equal `1 / 2` and `-(1 / 2)`. -/
theorem revIsomEquilibrium_api_pos_neg_sums {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let yEq : Fin 2 → ℝ := fun i ↦ if i = 0 then k₂ else k₁
    let P := fun k ↦ amplitudeParticipationIndex (revIsomDualBasis k₁ k₂) revIsomStoich
      (revIsomRate k₁ k₂) 0 k yEq
    P 0 = 1 / 2 ∧ P 1 = -(1 / 2) ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ 0 < P k), P k) = 1 / 2 ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ P k < 0), P k) = -(1 / 2) := by
  dsimp only
  set yEq : Fin 2 → ℝ := fun i ↦ if i = 0 then k₂ else k₁
  have hy0 : yEq 0 = k₂ := rfl
  have hy1 : yEq 1 = k₁ := rfl
  obtain ⟨h0, h1⟩ := revIsom_dot_stoich_zero hk₁ hk₂
  have hprod_pos : 0 < k₁ * k₂ := mul_pos hk₁ hk₂
  have hden_eq : ∑ j : Fin 2,
      |(revIsomDualBasis k₁ k₂ 0 ⬝ᵥ fun i ↦ revIsomStoich i j) * revIsomRate k₁ k₂ yEq j| =
      2 * (k₁ * k₂) := by
    rw [Fin.sum_univ_two, h0, h1]
    simp only [revIsomRate, hy0, hy1, one_mul, neg_one_mul, abs_neg, mul_comm k₂ k₁,
      abs_of_pos hprod_pos]; ring
  have hden_ne : ∑ j : Fin 2,
      |(revIsomDualBasis k₁ k₂ 0 ⬝ᵥ fun i ↦ revIsomStoich i j) * revIsomRate k₁ k₂ yEq j| ≠ 0 := by
    rw [hden_eq]; positivity
  have hapi0 : amplitudeParticipationIndex (revIsomDualBasis k₁ k₂) revIsomStoich
      (revIsomRate k₁ k₂) 0 0 yEq = 1 / 2 := by
    rw [amplitudeParticipationIndex, hden_eq, h0]; simp only [revIsomRate, hy0, one_mul]
    field_simp [hprod_pos.ne']
  have hapi1 : amplitudeParticipationIndex (revIsomDualBasis k₁ k₂) revIsomStoich
      (revIsomRate k₁ k₂) 0 1 yEq = -(1 / 2) := by
    rw [amplitudeParticipationIndex, hden_eq, h1]
    simp only [revIsomRate, hy1, neg_one_mul, mul_comm k₂ k₁]; field_simp [hprod_pos.ne']
  have hmem := revIsomEquilibrium_mem_cspSlowManifold hk₁ hk₂
  exact ⟨hapi0, hapi1,
    sum_pos_amplitudeParticipationIndex_of_mem_cspSlowManifold hmem (Finset.mem_singleton_self 0)
      hden_ne,
    sum_neg_amplitudeParticipationIndex_of_mem_cspSlowManifold hmem (Finset.mem_singleton_self 0)
      hden_ne⟩

/-- When `k₁ ≠ k₂`, the strictly positive uniform state `y = (1, 1)` does **not** lie on the CSP
slow manifold `cspSlowManifold (revIsomDualBasis k₁ k₂) revIsomStoich (revIsomRate k₁ k₂) {0}`. -/
theorem revIsomUniform_not_mem_cspSlowManifold {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hne : k₁ ≠ k₂) :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∉
      cspSlowManifold (revIsomDualBasis k₁ k₂) revIsomStoich (revIsomRate k₁ k₂) {0} := by
  rw [mem_cspSlowManifold_iff]; intro h
  have h0 := h 0 (Finset.mem_singleton_self 0)
  rw [cspModeAmplitude_revIsom_zero hk₁ hk₂] at h0
  simp only [mul_one, sub_eq_zero] at h0; exact hne h0

/-- **Off-manifold `API` sharpness witness**: for `k₁, k₂ > 0` with `k₁ ≠ k₂`, at `y = (1, 1)`
both reactions are strictly active (`API` denominator `k₁ + k₂ > 0`), yet the positive `API`
sub-sum equals `k₁ / (k₁ + k₂) ≠ 1 / 2`, certifying sharpness of the `cspSlowManifold` hypothesis
in `sum_pos_amplitudeParticipationIndex_of_mem_cspSlowManifold`. -/
theorem revIsomUniform_api_pos_sum_ne_half {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hne : k₁ ≠ k₂) :
    let P := fun k ↦ amplitudeParticipationIndex (revIsomDualBasis k₁ k₂) revIsomStoich
      (revIsomRate k₁ k₂) 0 k (fun _ ↦ 1)
    (∑ k ∈ Finset.univ.filter (fun k ↦ 0 < P k), P k) = k₁ / (k₁ + k₂) ∧
      (∑ k ∈ Finset.univ.filter (fun k ↦ 0 < P k), P k) ≠ 1 / 2 := by
  dsimp only
  set yUnif : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨h0, h1⟩ := revIsom_dot_stoich_zero hk₁ hk₂
  have hsum_pos : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hden_eq : ∑ j : Fin 2,
      |(revIsomDualBasis k₁ k₂ 0 ⬝ᵥ fun i ↦ revIsomStoich i j) * revIsomRate k₁ k₂ yUnif j| =
      k₁ + k₂ := by
    rw [Fin.sum_univ_two, h0, h1]; simp [revIsomRate, yUnif, abs_of_pos hk₁, abs_of_pos hk₂]
  have hpos_sum : (∑ k ∈ Finset.univ.filter (fun k ↦ 0 < amplitudeParticipationIndex
        (revIsomDualBasis k₁ k₂) revIsomStoich (revIsomRate k₁ k₂) 0 k yUnif),
      amplitudeParticipationIndex (revIsomDualBasis k₁ k₂) revIsomStoich
        (revIsomRate k₁ k₂) 0 k yUnif) = k₁ / (k₁ + k₂) := by
    rw [sum_pos_amplitudeParticipationIndex (by rw [hden_eq]; exact hsum_pos.ne'), hden_eq,
      cspModeAmplitude_revIsom_zero hk₁ hk₂]
    simp only [yUnif, mul_one]; field_simp [hsum_pos.ne']; ring
  refine ⟨hpos_sum, ?_⟩
  rw [hpos_sum]; intro heq
  have hsum_ne : k₁ + k₂ ≠ 0 := hsum_pos.ne'
  field_simp [hsum_ne] at heq; exact hne (by linarith)

/-- **Dissipative `TPI` decomposition on `X₀ ⇌ X₁`**: along fast mode `0`, the elementary reaction
eigenvalue contributions are `-k₁` and `-k₂`, summing to the dissipative eigenvalue `-(k₁ + k₂)`
with modal timescale `(k₁ + k₂)⁻¹`, `TPI` values `-k₁ / (k₁ + k₂)` and `-k₂ / (k₁ + k₂)`, unit
`ℓ¹` sum, and negative signed sum `-1 < 0`. -/
theorem revIsom_fast_eigenvalue_tpi {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let α₀ : Fin 2 → ℝ := fun i ↦ revIsomBasis k₁ k₂ i 0
    let β₀ : Fin 2 → ℝ := revIsomDualBasis k₁ k₂ 0
    let Jpart := revIsomJacobianPart k₁ k₂
    (∑ k : Fin 2, Jpart k) *ᵥ α₀ = (-(k₁ + k₂)) • α₀ ∧
      eigenvalueReactionContrib β₀ Jpart α₀ 0 = -k₁ ∧
      eigenvalueReactionContrib β₀ Jpart α₀ 1 = -k₂ ∧
      modalTimescale (-(k₁ + k₂)) = (k₁ + k₂)⁻¹ ∧
      timescaleParticipationIndex β₀ Jpart α₀ 0 = -k₁ / (k₁ + k₂) ∧
      timescaleParticipationIndex β₀ Jpart α₀ 1 = -k₂ / (k₁ + k₂) ∧
      (∑ k : Fin 2, |timescaleParticipationIndex β₀ Jpart α₀ k|) = 1 ∧
      (∑ k : Fin 2, timescaleParticipationIndex β₀ Jpart α₀ k) < 0 := by
  dsimp only
  set α₀ : Fin 2 → ℝ := fun i ↦ revIsomBasis k₁ k₂ i 0
  set β₀ : Fin 2 → ℝ := revIsomDualBasis k₁ k₂ 0
  set Jpart := revIsomJacobianPart k₁ k₂
  have hsum_pos : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hsum_ne : k₁ + k₂ ≠ 0 := hsum_pos.ne'
  have heig : (∑ k : Fin 2, Jpart k) *ᵥ α₀ = (-(k₁ + k₂)) • α₀ := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Jpart, revIsomJacobianPart, α₀,
        revIsomBasis]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Jpart, revIsomJacobianPart, α₀,
        revIsomBasis]; ring
  have hnorm : β₀ ⬝ᵥ α₀ = 1 := (isBiorthogonalFrame_revIsom hk₁ hk₂).dotProduct_col_self 0
  have hc0 : eigenvalueReactionContrib β₀ Jpart α₀ 0 = -k₁ := by
    simp [eigenvalueReactionContrib, Matrix.mulVec, dotProduct, Fin.sum_univ_two, β₀, α₀, Jpart,
      revIsomDualBasis, revIsomBasis, revIsomJacobianPart]; field_simp [hsum_ne]; ring
  have hc1 : eigenvalueReactionContrib β₀ Jpart α₀ 1 = -k₂ := by
    simp [eigenvalueReactionContrib, Matrix.mulVec, dotProduct, Fin.sum_univ_two, β₀, α₀, Jpart,
      revIsomDualBasis, revIsomBasis, revIsomJacobianPart]; field_simp [hsum_ne]; ring
  have hden : ∑ j : Fin 2, |eigenvalueReactionContrib β₀ Jpart α₀ j| = k₁ + k₂ := by
    rw [Fin.sum_univ_two, hc0, hc1, abs_neg, abs_neg, abs_of_pos hk₁, abs_of_pos hk₂]
  exact ⟨heig, hc0, hc1,
    by rw [modalTimescale_neg, modalTimescale_real, abs_of_pos hsum_pos],
    by rw [timescaleParticipationIndex, hc0, hden],
    by rw [timescaleParticipationIndex, hc1, hden],
    sum_abs_timescaleParticipationIndex_eq_one_of_eigenvalue_ne_zero heig hnorm
      (neg_ne_zero.mpr hsum_ne),
    (sum_timescaleParticipationIndex_neg_iff heig hnorm).mpr (neg_lt_zero.mpr hsum_pos)⟩

/-- **CSP Pointer attribution on `X₀ ⇌ X₁`**: along fast mode `0`, the species pointer weights are
`k₁ / (k₁ + k₂)` and `k₂ / (k₁ + k₂)`, satisfying both species and modal sum-to-unity laws and
assigning distinct weights whenever `k₁ ≠ k₂`. -/
theorem revIsom_cspPointer_witness {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let A := revIsomBasis k₁ k₂
    let B := revIsomDualBasis k₁ k₂
    cspPointer (fun i ↦ A i 0) (B 0) 0 = k₁ / (k₁ + k₂) ∧
      cspPointer (fun i ↦ A i 0) (B 0) 1 = k₂ / (k₁ + k₂) ∧
      (∑ i : Fin 2, cspPointer (fun j ↦ A j 0) (B 0) i) = 1 ∧
      (∀ i : Fin 2, (∑ m : Fin 2, cspPointer (fun j ↦ A j m) (B m) i) = 1) ∧
      (k₁ ≠ k₂ → cspPointer (fun i ↦ A i 0) (B 0) 0 ≠ cspPointer (fun i ↦ A i 0) (B 0) 1) := by
  dsimp only
  have hBA := isBiorthogonalFrame_revIsom hk₁ hk₂
  have hsum_ne : k₁ + k₂ ≠ 0 := (add_pos hk₁ hk₂).ne'
  have hp0 : cspPointer (fun i ↦ revIsomBasis k₁ k₂ i 0) (revIsomDualBasis k₁ k₂ 0) 0 =
      k₁ / (k₁ + k₂) := by simp [cspPointer, revIsomBasis, revIsomDualBasis]; ring
  have hp1 : cspPointer (fun i ↦ revIsomBasis k₁ k₂ i 0) (revIsomDualBasis k₁ k₂ 0) 1 =
      k₂ / (k₁ + k₂) := by simp [cspPointer, revIsomBasis, revIsomDualBasis]
  refine ⟨hp0, hp1, sum_cspPointer_eq_one (hBA.dotProduct_col_self 0),
    sum_modes_cspPointer_eq_one hBA, fun hne heq ↦ hne ?_⟩
  rw [hp0, hp1, div_left_inj₀ hsum_ne] at heq; exact heq

end ReversibleBenchmark

end ODE
