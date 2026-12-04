/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Spectral Theory and Euclidean Representations of Strongly Regular Graphs

Spectral theory, orthogonal spectral projections, cosine sequences, and canonical unit-vector
Euclidean representations of strongly regular graphs on top of Mathlib's `SimpleGraph.IsSRGWith`,
`PaperLib.Combinatorics.SpectralGraph.SpectralProjection`, and
`PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues`:

1. **Matrix identities, connectedness, and parameter bounds**: `A * J = J * A = k • J`,
   `A ^ 2 + (μ - ℓ) • A + (μ - k) • 1 = μ • J`; when `0 < μ` and `k + 1 < n`, `G` is connected and
   non-complete with `0 < k`, `ℓ + 1 < k`, `μ ≤ k`, and strictly positive discriminant
   `srgDiscriminant k ℓ μ = (ℓ - μ) ^ 2 + 4 * (k - μ) = (ℓ - μ + 2) ^ 2 + 4 * (k - ℓ - 1) > 0`.
2. **Exact eigenvalues and multiplicities**: `G.HasThreeEigenvalues k r s` with `s < r < k`,
   multiplicity sum `1 + f + g = n`, trace identity `k + f * r + g * s = 0`, closed-form
   multiplicities, and `Module.finrank ℝ (G.adjEuclideanEigenspace θ) = G.eigenvalueMultiplicity θ`.
3. **Explicit spectral projections and Euclidean representations**:
   `E_k = (1 / n) • J`, `E_θ = (1 / (θ - θ')) • (A - θ' • 1 - ((k - θ') / n) • J)`, distance-only
   entry formulas, canonical unit-vector representation `G.srgRep θ`, cosine sequence `(1, θ / k,
   (θ ^ 2 - ℓ * θ - k) / (k * (k - ℓ - 1)))`, eigenspace spanning, neighborhood sum
   `∑ y ∈ G.neighborFinset x, G.srgRep θ y = θ • G.srgRep θ x`, and Gram matrix PSD + rank bound.
4. **Concrete `[Nontrivial]` witnesses**: `cycleGraph 4` (`μ = k`) and `cycleGraph 5` (`μ < k`).

## Main declarations

- `SimpleGraph.IsSRGWith.adjMatrix_mul_allOnes`, `SimpleGraph.IsSRGWith.allOnes_mul_adjMatrix`,
  `SimpleGraph.IsSRGWith.adjMatrix_sq_add_smul_adjMatrix`, `SimpleGraph.IsSRGWith.ne_top`,
  `SimpleGraph.IsSRGWith.connected`, `SimpleGraph.IsSRGWith.k_pos`,
  `SimpleGraph.IsSRGWith.add_one_lt_k`, `SimpleGraph.IsSRGWith.μ_le_k`,
  `SimpleGraph.IsSRGWith.param_eq_real`.
- `SimpleGraph.srgDiscriminant`, `SimpleGraph.srgEigPos`, `SimpleGraph.srgEigNeg`,
  `SimpleGraph.IsSRGWith.srgDiscriminant_pos`, `SimpleGraph.IsSRGWith.srgEigNeg_lt_srgEigPos`,
  `SimpleGraph.IsSRGWith.srgEigPos_lt_k`, `SimpleGraph.IsSRGWith.hasThreeEigenvalues`,
  `SimpleGraph.IsSRGWith.eigenvalueMultiplicity_k`,
  `SimpleGraph.IsSRGWith.sum_eigenvalueMultiplicity`,
  `SimpleGraph.IsSRGWith.trace_eigenvalueMultiplicity_eq`,
  `SimpleGraph.IsSRGWith.eigenvalueMultiplicity_srgEigPos_eq_div`,
  `SimpleGraph.IsSRGWith.eigenvalueMultiplicity_srgEigPos_eq`,
  `SimpleGraph.IsSRGWith.eigenvalueMultiplicity_srgEigNeg_eq_div`,
  `SimpleGraph.IsSRGWith.eigenvalueMultiplicity_srgEigNeg_eq`,
  `SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity`.
- `SimpleGraph.IsSRGWith.spectralProj_k`, `SimpleGraph.IsSRGWith.spectralProj_eq`,
  `SimpleGraph.IsSRGWith.spectralProj_diag`, `SimpleGraph.IsSRGWith.spectralProj_diag_pos`,
  `SimpleGraph.IsSRGWith.spectralProj_apply_of_adj`,
  `SimpleGraph.IsSRGWith.spectralProj_apply_of_ne_of_not_adj`,
  `SimpleGraph.IsSRGWith.spectralProj_apply_of_ne_of_not_adj_eq`.
- `SimpleGraph.srgRep`, `SimpleGraph.srgRep_mem_adjEuclideanEigenspace`, `SimpleGraph.inner_srgRep`,
  `SimpleGraph.IsSRGWith.inner_srgRep_self`, `SimpleGraph.IsSRGWith.inner_srgRep_of_adj`,
  `SimpleGraph.IsSRGWith.inner_srgRep_of_ne_of_not_adj`,
  `SimpleGraph.IsSRGWith.inner_srgRep_of_ne_of_not_adj_eq`, `SimpleGraph.span_range_srgRep`,
  `SimpleGraph.IsSRGWith.span_range_srgRep`, `SimpleGraph.sum_neighborFinset_srgRep`,
  `SimpleGraph.posSemidef_gram_srgRep`, `SimpleGraph.rank_gram_srgRep_le`.
- `SimpleGraph.srgEigPos_two_zero_two`, `SimpleGraph.srgEigNeg_two_zero_two`,
  `SimpleGraph.hasThreeEigenvalues_cycleGraph_four`,
  `SimpleGraph.eigenvalueMultiplicity_cycleGraph_four_zero`,
  `SimpleGraph.eigenvalueMultiplicity_cycleGraph_four_neg_two`,
  `SimpleGraph.isSRGWith_cycleGraph_five`, `SimpleGraph.hasThreeEigenvalues_cycleGraph_five`,
  `SimpleGraph.eigenvalueMultiplicity_cycleGraph_five_pos`,
  `SimpleGraph.eigenvalueMultiplicity_cycleGraph_five_neg`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hntop : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h
  exact hntop (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

/-! ### 1. Matrix Identities, Connectedness, and Parameter Bounds -/

section MatrixAndConnectedness

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- For a strongly regular graph `G` of valency `k`, multiplying the adjacency matrix on the right
by the all-ones matrix scales it by `k`. -/
theorem IsSRGWith.adjMatrix_mul_allOnes (R : Type*) [Semiring R] (hG : G.IsSRGWith n k ℓ μ) :
    G.adjMatrix R * Matrix.of (fun _ _ ↦ (1 : R)) = (k : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hterm : ∀ w : V, G.adjMatrix R u w * Matrix.of (fun _ _ ↦ (1 : R)) w v =
      if G.Adj u w then (1 : R) else 0 := fun w ↦ by
    by_cases hw : G.Adj u w <;> simp [adjMatrix_apply, hw]
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun w ↦ G.Adj u w).card = k := by
    simpa [← G.card_neighborFinset_eq_degree, neighborFinset_def] using hG.regular u
  rw [hcard]

/-- For a strongly regular graph `G` of valency `k`, multiplying the all-ones matrix on the right
by the adjacency matrix scales it by `k`. -/
theorem IsSRGWith.allOnes_mul_adjMatrix (R : Type*) [Semiring R] (hG : G.IsSRGWith n k ℓ μ) :
    Matrix.of (fun _ _ ↦ (1 : R)) * G.adjMatrix R = (k : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  have hterm : ∀ w : V, Matrix.of (fun _ _ ↦ (1 : R)) u w * G.adjMatrix R w v =
      if G.Adj v w then (1 : R) else 0 := fun w ↦ by
    by_cases hw : G.Adj v w <;> simp [adjMatrix_apply, adj_comm, hw]
  simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun w ↦ G.Adj v w).card = k := by
    simpa [← G.card_neighborFinset_eq_degree, neighborFinset_def] using hG.regular v
  rw [hcard]

/-- The quadratic adjacency matrix identity of a strongly regular graph with parameters
`(n, k, ℓ, μ)` over any ring `R`:
`A ^ 2 + (μ - ℓ) • A + (μ - k) • 1 = μ • J`. -/
theorem IsSRGWith.adjMatrix_sq_add_smul_adjMatrix [DecidableEq V] (R : Type*) [Ring R]
    (hG : G.IsSRGWith n k ℓ μ) :
    (G.adjMatrix R) ^ 2 + ((μ : R) - (ℓ : R)) • G.adjMatrix R + ((μ : R) - (k : R)) • 1 =
      (μ : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  have hC : Gᶜ.adjMatrix R = Matrix.of (fun _ _ ↦ (1 : R)) - 1 - G.adjMatrix R := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [adjMatrix_apply]
    · by_cases hadj : G.Adj u v <;>
        simp [adjMatrix_apply, compl_adj, Matrix.one_apply_ne huv, huv, hadj]
  have hsq := hG.matrix_eq (α := R)
  rw [hC, ← Nat.cast_smul_eq_nsmul R k, ← Nat.cast_smul_eq_nsmul R ℓ,
    ← Nat.cast_smul_eq_nsmul R μ] at hsq
  ext u v
  have huv := congrArg (fun M : Matrix V V R ↦ M u v) hsq
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul, mul_sub, sub_mul, mul_one] at huv ⊢
  rw [huv]; abel

/-- A strongly regular graph with `k + 1 < n` is not complete. -/
theorem IsSRGWith.ne_top (hG : G.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) : G ≠ ⊤ := by
  intro htop; subst htop
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [hG.card]; omega)
  have hreg := hG.regular v
  have htopdeg : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by classical simp
  rw [htopdeg, hG.card] at hreg; omega

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` is connected (indeed of diameter `2`). -/
theorem IsSRGWith.connected (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [hG.card]; omega)
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨⟨w, hwu, hwv⟩⟩ :=
        Fintype.card_pos_iff.mp (show 0 < Fintype.card (G.commonNeighbors u v) by
          rw [hG.of_not_adj huv hadj]; exact hμ)
      exact hwu.reachable.trans hwv.symm.reachable

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` has positive valency `0 < k`. -/
theorem IsSRGWith.k_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) : 0 < k := by
  obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top (hG.ne_top hkn)
  obtain ⟨⟨w, hwu, _⟩⟩ :=
    Fintype.card_pos_iff.mp (show 0 < Fintype.card (G.commonNeighbors u v) by
      rw [hG.of_not_adj huv hnuv]; exact hμ)
  have hdeg : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hwu⟩
  rwa [hG.regular u] at hdeg

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` satisfies `ℓ + 1 < k`. -/
theorem IsSRGWith.add_one_lt_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    ℓ + 1 < k := by
  have hpos : 0 < k * (k - ℓ - 1) := by
    rw [IsSRGWith.param_eq G hG (by omega : 0 < n)]; exact Nat.mul_pos (by omega) hμ
  have hsub : 0 < k - ℓ - 1 := Nat.pos_of_mul_pos_left hpos
  omega

/-- A strongly regular graph with `k + 1 < n` satisfies `μ ≤ k`. -/
theorem IsSRGWith.μ_le_k (hG : G.IsSRGWith n k ℓ μ) (hkn : k + 1 < n) : μ ≤ k := by
  obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top (hG.ne_top hkn)
  rw [← hG.of_not_adj huv hnuv, ← hG.regular u]
  exact G.card_commonNeighbors_le_degree_left u v

/-- Real-cast parameter identity `k * (k - ℓ - 1) = (n - k - 1) * μ` for a strongly regular graph
with `0 < μ` and `k + 1 < n`. -/
theorem IsSRGWith.param_eq_real (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    (k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1) = ((n : ℝ) - (k : ℝ) - 1) * (μ : ℝ) := by
  have hlk := hG.add_one_lt_k hμ hkn
  have hpar : ((k * (k - ℓ - 1) : ℕ) : ℝ) = (((n - k - 1) * μ : ℕ) : ℝ) := by
    exact_mod_cast IsSRGWith.param_eq G hG (by omega : 0 < n)
  have hksub : ((k - ℓ - 1 : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - ℓ), Nat.cast_sub (by omega : ℓ ≤ k), Nat.cast_one]
  have hnsub : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  push_cast at hpar; rwa [hksub, hnsub] at hpar

end MatrixAndConnectedness

/-! ### 2. Discriminant, Exact Eigenvalues, and Multiplicities -/

section SpectrumAndMultiplicities

/-- The discriminant `(ℓ - μ) ^ 2 + 4 * (k - μ)` of the quadratic equation satisfied by the
non-principal eigenvalues of a strongly regular graph with parameters `(n, k, ℓ, μ)`. -/
def srgDiscriminant (k ℓ μ : ℕ) : ℝ :=
  ((ℓ : ℝ) - (μ : ℝ)) ^ 2 + 4 * ((k : ℝ) - (μ : ℝ))

/-- Definitional expansion of `SimpleGraph.srgDiscriminant`. -/
theorem srgDiscriminant_def (k ℓ μ : ℕ) :
    srgDiscriminant k ℓ μ = ((ℓ : ℝ) - (μ : ℝ)) ^ 2 + 4 * ((k : ℝ) - (μ : ℝ)) := rfl

/-- Completed-square form of `srgDiscriminant`:
`srgDiscriminant k ℓ μ = (ℓ - μ + 2) ^ 2 + 4 * (k - ℓ - 1)`. -/
theorem srgDiscriminant_eq_sq_add (k ℓ μ : ℕ) :
    srgDiscriminant k ℓ μ =
      ((ℓ : ℝ) - (μ : ℝ) + 2) ^ 2 + 4 * ((k : ℝ) - (ℓ : ℝ) - 1) := by
  rw [srgDiscriminant_def]; ring

/-- Whenever `ℓ + 1 < k`, the discriminant `srgDiscriminant k ℓ μ` is strictly positive. -/
theorem srgDiscriminant_pos_of_add_one_lt {k ℓ μ : ℕ} (hlk : ℓ + 1 < k) :
    0 < srgDiscriminant k ℓ μ := by
  rw [srgDiscriminant_eq_sq_add]
  have h1 : (ℓ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hlk
  nlinarith [sq_nonneg ((ℓ : ℝ) - (μ : ℝ) + 2)]

/-- The larger non-principal eigenvalue `r = ((ℓ - μ) + √Δ) / 2` of a strongly regular graph with
parameters `(n, k, ℓ, μ)`. -/
noncomputable def srgEigPos (k ℓ μ : ℕ) : ℝ :=
  (((ℓ : ℝ) - (μ : ℝ)) + Real.sqrt (srgDiscriminant k ℓ μ)) / 2

/-- Definitional expansion of `SimpleGraph.srgEigPos`. -/
theorem srgEigPos_def (k ℓ μ : ℕ) :
    srgEigPos k ℓ μ = (((ℓ : ℝ) - (μ : ℝ)) + Real.sqrt (srgDiscriminant k ℓ μ)) / 2 := rfl

/-- The smaller non-principal eigenvalue `s = ((ℓ - μ) - √Δ) / 2` of a strongly regular graph with
parameters `(n, k, ℓ, μ)`. -/
noncomputable def srgEigNeg (k ℓ μ : ℕ) : ℝ :=
  (((ℓ : ℝ) - (μ : ℝ)) - Real.sqrt (srgDiscriminant k ℓ μ)) / 2

/-- Definitional expansion of `SimpleGraph.srgEigNeg`. -/
theorem srgEigNeg_def (k ℓ μ : ℕ) :
    srgEigNeg k ℓ μ = (((ℓ : ℝ) - (μ : ℝ)) - Real.sqrt (srgDiscriminant k ℓ μ)) / 2 := rfl

/-- Sum of the two non-principal eigenvalues: `r + s = ℓ - μ`. -/
@[simp, grind =]
theorem srgEigPos_add_srgEigNeg (k ℓ μ : ℕ) :
    srgEigPos k ℓ μ + srgEigNeg k ℓ μ = (ℓ : ℝ) - (μ : ℝ) := by
  rw [srgEigPos_def, srgEigNeg_def]; ring

/-- Difference of the two non-principal eigenvalues: `r - s = √(srgDiscriminant k ℓ μ)`. -/
@[simp, grind =]
theorem srgEigPos_sub_srgEigNeg (k ℓ μ : ℕ) :
    srgEigPos k ℓ μ - srgEigNeg k ℓ μ = Real.sqrt (srgDiscriminant k ℓ μ) := by
  rw [srgEigPos_def, srgEigNeg_def]; ring

/-- Product of the two non-principal eigenvalues: `r * s = μ - k` whenever the discriminant is
nonnegative. -/
theorem srgEigPos_mul_srgEigNeg {k ℓ μ : ℕ} (hΔ : 0 ≤ srgDiscriminant k ℓ μ) :
    srgEigPos k ℓ μ * srgEigNeg k ℓ μ = (μ : ℝ) - (k : ℝ) := by
  have hsq : Real.sqrt (srgDiscriminant k ℓ μ) ^ 2 = srgDiscriminant k ℓ μ := Real.sq_sqrt hΔ
  rw [srgEigPos_def, srgEigNeg_def]
  linear_combination -(1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * srgDiscriminant_def k ℓ μ

/-- Both `srgEigPos k ℓ μ` and `srgEigNeg k ℓ μ` satisfy the quadratic equation
`θ ^ 2 + (μ - ℓ) * θ + (μ - k) = 0` when the discriminant is nonnegative. -/
theorem srgEig_quad {k ℓ μ : ℕ} {θ : ℝ} (hΔ : 0 ≤ srgDiscriminant k ℓ μ)
    (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    θ ^ 2 + ((μ : ℝ) - (ℓ : ℝ)) * θ + ((μ : ℝ) - (k : ℝ)) = 0 := by
  have hsum := srgEigPos_add_srgEigNeg k ℓ μ
  have hmul := srgEigPos_mul_srgEigNeg hΔ
  rcases hθ with rfl | rfl
  · linear_combination srgEigPos k ℓ μ * hsum - hmul
  · linear_combination srgEigNeg k ℓ μ * hsum - hmul

/-- Equivalent quadratic identity `θ ^ 2 - ℓ * θ - k = -μ * (θ + 1)` for `θ ∈ {r, s}`. -/
theorem srgEig_sq_sub_mul_sub {k ℓ μ : ℕ} {θ : ℝ} (hΔ : 0 ≤ srgDiscriminant k ℓ μ)
    (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    θ ^ 2 - (ℓ : ℝ) * θ - (k : ℝ) = -(μ : ℝ) * (θ + 1) := by
  linarith [srgEig_quad hΔ hθ]

section NoDecidableEq

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- A strongly regular graph with `0 < μ` and `k + 1 < n` has strictly positive discriminant. -/
theorem IsSRGWith.srgDiscriminant_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    0 < srgDiscriminant k ℓ μ :=
  srgDiscriminant_pos_of_add_one_lt (hG.add_one_lt_k hμ hkn)

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, `srgEigNeg k ℓ μ < srgEigPos k ℓ μ`.
-/
theorem IsSRGWith.srgEigNeg_lt_srgEigPos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    srgEigNeg k ℓ μ < srgEigPos k ℓ μ := by
  have hdiff : 0 < srgEigPos k ℓ μ - srgEigNeg k ℓ μ := by
    rw [srgEigPos_sub_srgEigNeg]; exact Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)
  linarith

end NoDecidableEq

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The geometric multiplicity `Module.finrank ℝ (G.adjEuclideanEigenspace θ)` equals the algebraic
multiplicity `G.eigenvalueMultiplicity θ`. -/
theorem finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : ℝ) :
    Module.finrank ℝ (G.adjEuclideanEigenspace θ) = G.eigenvalueMultiplicity θ := by
  rw [G.finrank_adjEuclideanEigenspace_eq_count_roots, eigenvalueMultiplicity_def,
    spectrumMultiset_def]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- **Spectrum of a strongly regular graph**: if `G.IsSRGWith n k ℓ μ` with `0 < μ` and
`k + 1 < n`, then `G` is a connected graph with three distinct eigenvalues
`k > srgEigPos k ℓ μ > srgEigNeg k ℓ μ`. -/
theorem IsSRGWith.hasThreeEigenvalues (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.HasThreeEigenvalues (k : ℝ) (srgEigPos k ℓ μ) (srgEigNeg k ℓ μ) := by
  have hconn := hG.connected hμ hkn
  have hntop := hG.ne_top hkn
  have hΔ := hG.srgDiscriminant_pos hμ hkn
  have hsr := hG.srgEigNeg_lt_srgEigPos hμ hkn
  let α : V → ℝ := Function.const V (Real.sqrt (μ : ℝ))
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr hμ
  have hα_pos : ∀ x : V, 0 < α x := fun _ ↦ Real.sqrt_pos.mpr hμ_pos
  have hquad : (G.adjMatrix ℝ) ^ 2 - (srgEigPos k ℓ μ + srgEigNeg k ℓ μ) • G.adjMatrix ℝ +
      (srgEigPos k ℓ μ * srgEigNeg k ℓ μ) • 1 = Matrix.vecMulVec α α := by
    rw [srgEigPos_add_srgEigNeg, srgEigPos_mul_srgEigNeg hΔ.le]
    have hmat := hG.adjMatrix_sq_add_smul_adjMatrix ℝ
    have hvec : Matrix.vecMulVec α α = (μ : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
      ext u v
      simp only [Matrix.vecMulVec_apply, α, Function.const_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, mul_one, Real.mul_self_sqrt hμ_pos.le]
    rw [hvec, ← hmat]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨θ₀, hthree, hα_eig, _⟩ :=
    hasThreeEigenvalues_of_rank_one hconn hntop hsr hα_pos hquad
  obtain ⟨x₀⟩ := hconn.nonempty
  have hreg_eig : G.adjMatrix ℝ *ᵥ α = (k : ℝ) • α := by
    ext x
    simp [α, hG.regular x]
  have hθ₀ : θ₀ = (k : ℝ) := by
    have hx := congrFun (hα_eig.symm.trans hreg_eig) x₀
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    exact mul_right_cancel₀ (hα_pos x₀).ne' hx
  rwa [hθ₀] at hthree

omit [DecidableEq V] in
/-- For a strongly regular graph with `0 < μ` and `k + 1 < n`, `srgEigPos k ℓ μ < (k : ℝ)`. -/
theorem IsSRGWith.srgEigPos_lt_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    srgEigPos k ℓ μ < (k : ℝ) := by
  classical
  exact (hG.hasThreeEigenvalues hμ hkn).lt_right

/-- The principal eigenvalue `k` of a strongly regular graph with `0 < μ` and `k + 1 < n` has
multiplicity `1`. -/
theorem IsSRGWith.eigenvalueMultiplicity_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    G.eigenvalueMultiplicity (k : ℝ) = 1 :=
  (hG.hasThreeEigenvalues hμ hkn).eigenvalueMultiplicity_θ₀

/-- The multiplicities `1`, `f`, and `g` of `k`, `r`, and `s` sum to `n`. -/
theorem IsSRGWith.sum_eigenvalueMultiplicity (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    1 + G.eigenvalueMultiplicity (srgEigPos k ℓ μ) +
      G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) = n := by
  simpa [hG.card] using (hG.hasThreeEigenvalues hμ hkn).sum_eigenvalueMultiplicity

/-- The trace identity `k + f * r + g * s = 0` for a strongly regular graph with `0 < μ` and
`k + 1 < n`. -/
theorem IsSRGWith.trace_eigenvalueMultiplicity_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (k : ℝ) + (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) * srgEigPos k ℓ μ +
      (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) : ℝ) * srgEigNeg k ℓ μ = 0 :=
  (hG.hasThreeEigenvalues hμ hkn).trace_eq

/-- Multiplicity of `r = srgEigPos k ℓ μ` in terms of `r` and `s`:
`f = ((n - 1) * (-s) - k) / (r - s)`. -/
theorem IsSRGWith.eigenvalueMultiplicity_srgEigPos_eq_div (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) =
      (((n : ℝ) - 1) * (-srgEigNeg k ℓ μ) - (k : ℝ)) /
        (srgEigPos k ℓ μ - srgEigNeg k ℓ μ) := by
  have hdiff : srgEigPos k ℓ μ - srgEigNeg k ℓ μ ≠ 0 :=
    sub_ne_zero.mpr (hG.srgEigNeg_lt_srgEigPos hμ hkn).ne'
  have hsum : (1 : ℝ) + (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) +
      (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hG.sum_eigenvalueMultiplicity hμ hkn
  have htr := hG.trace_eigenvalueMultiplicity_eq hμ hkn
  rw [eq_div_iff hdiff]; linear_combination htr - srgEigNeg k ℓ μ * hsum

/-- Explicit closed-form multiplicity of `r = srgEigPos k ℓ μ`:
`f = (1 / 2) * ((n - 1) - (2 * k + (n - 1) * (ℓ - μ)) / √Δ)`. -/
theorem IsSRGWith.eigenvalueMultiplicity_srgEigPos_eq (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) =
      1 / 2 * (((n : ℝ) - 1) -
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ μ)) := by
  have hsqrt : Real.sqrt (srgDiscriminant k ℓ μ) ≠ 0 :=
    (Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)).ne'
  rw [hG.eigenvalueMultiplicity_srgEigPos_eq_div hμ hkn, srgEigPos_sub_srgEigNeg, srgEigNeg_def]
  field_simp [hsqrt]; ring

/-- Multiplicity of `s = srgEigNeg k ℓ μ` in terms of `r` and `s`:
`g = ((n - 1) * r + k) / (r - s)`. -/
theorem IsSRGWith.eigenvalueMultiplicity_srgEigNeg_eq_div (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) : ℝ) =
      (((n : ℝ) - 1) * srgEigPos k ℓ μ + (k : ℝ)) /
        (srgEigPos k ℓ μ - srgEigNeg k ℓ μ) := by
  have hdiff : srgEigPos k ℓ μ - srgEigNeg k ℓ μ ≠ 0 :=
    sub_ne_zero.mpr (hG.srgEigNeg_lt_srgEigPos hμ hkn).ne'
  have hsum : (1 : ℝ) + (G.eigenvalueMultiplicity (srgEigPos k ℓ μ) : ℝ) +
      (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hG.sum_eigenvalueMultiplicity hμ hkn
  have htr := hG.trace_eigenvalueMultiplicity_eq hμ hkn
  rw [eq_div_iff hdiff]; linear_combination srgEigPos k ℓ μ * hsum - htr

/-- Explicit closed-form multiplicity of `s = srgEigNeg k ℓ μ`:
`g = (1 / 2) * ((n - 1) + (2 * k + (n - 1) * (ℓ - μ)) / √Δ)`. -/
theorem IsSRGWith.eigenvalueMultiplicity_srgEigNeg_eq (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) : ℝ) =
      1 / 2 * (((n : ℝ) - 1) +
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ μ)) := by
  have hsqrt : Real.sqrt (srgDiscriminant k ℓ μ) ≠ 0 :=
    (Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)).ne'
  rw [hG.eigenvalueMultiplicity_srgEigNeg_eq_div hμ hkn, srgEigPos_sub_srgEigNeg, srgEigPos_def]
  field_simp [hsqrt]; ring

end SpectrumAndMultiplicities

/-! ### 3. Explicit Spectral Projections and Euclidean Representations -/

section SpectralProjectionsAndRepresentations

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma roots_toFinset_of_hasThreeEigenvalues {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ₀ θ₁ θ₂ : ℝ} (h : G.HasThreeEigenvalues θ₀ θ₁ θ₂) :
    ((G.adjMatrix ℝ).charpoly).roots.toFinset = {θ₀, θ₁, θ₂} := by
  rw [← G.spectrumMultiset_def]; ext θ
  simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨h.mem_spectrum_imp θ, fun hθ ↦ by
    rcases hθ with rfl | rfl | rfl <;> [exact h.mem_θ₀; exact h.mem_θ₁; exact h.mem_θ₂]⟩

section SRGProjections

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- The principal spectral projection of a strongly regular graph with `0 < μ` and `k + 1 < n`
equals `(1 / n) • J`. -/
theorem IsSRGWith.spectralProj_k (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.spectralProj (k : ℝ) = (1 / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hcnt : ((G.adjMatrix ℝ).charpoly).roots.count (k : ℝ) = 1 := by
    simpa [eigenvalueMultiplicity_def, spectrumMultiset_def] using
      hG.eigenvalueMultiplicity_k hμ hkn
  let ones : V → ℝ := Function.const V 1
  obtain ⟨x₀⟩ := (hG.connected hμ hkn).nonempty
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 x₀)
  have hones_eig : G.adjMatrix ℝ *ᵥ ones = (k : ℝ) • ones := by
    ext x; simp [ones, hG.regular x]
  have hdot : ones ⬝ᵥ ones = (n : ℝ) := by simp [ones, dotProduct, hG.card]
  ext u v
  rw [G.spectralProj_apply_of_count_roots_eq_one hcnt hones_ne hones_eig u v, hdot]
  simp [ones]

/-- Explicit matrix formula for the orthogonal spectral projection `G.spectralProj θ` onto a
non-principal eigenspace `θ ∈ {r, s}` (with companion non-principal eigenvalue `θ'`):
`E_θ = (1 / (θ - θ')) • (A - θ' • 1 - ((k - θ') / n) • J)`. -/
theorem IsSRGWith.spectralProj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ θ' : ℝ}
    (hθ : (θ = srgEigPos k ℓ μ ∧ θ' = srgEigNeg k ℓ μ) ∨
      (θ = srgEigNeg k ℓ μ ∧ θ' = srgEigPos k ℓ μ)) :
    G.spectralProj θ =
      (1 / (θ - θ')) •
        (G.adjMatrix ℝ - θ' • (1 : Matrix V V ℝ) -
          (((k : ℝ) - θ') / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hkr : (k : ℝ) ≠ srgEigPos k ℓ μ := hthree.lt_right.ne'
  have hks : (k : ℝ) ≠ srgEigNeg k ℓ μ := (hthree.lt_left.trans hthree.lt_right).ne'
  have hrs : srgEigPos k ℓ μ ≠ srgEigNeg k ℓ μ := hthree.lt_left.ne'
  have hsum1 := G.sum_spectralProj_eq_one
  have hsumA := G.sum_smul_spectralProj_eq_adjMatrix
  rw [roots_toFinset_of_hasThreeEigenvalues hthree, Finset.sum_insert (by simp [hkr, hks]),
    Finset.sum_insert (by simp [hrs]), Finset.sum_singleton] at hsum1 hsumA
  have hEk := hG.spectralProj_k hμ hkn
  have hne : θ - θ' ≠ 0 := by
    rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sub_ne_zero.mpr hrs
    · exact sub_ne_zero.mpr hrs.symm
  have hlin : (θ - θ') • G.spectralProj θ =
      G.adjMatrix ℝ - θ' • (1 : Matrix V V ℝ) -
        (((k : ℝ) - θ') / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    ext u v
    have h1 := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsum1
    have hA := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsumA
    have hk := congrArg (fun M : Matrix V V ℝ ↦ M u v) hEk
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one] at h1 hA hk ⊢
    rcases hθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linear_combination hA - srgEigNeg k ℓ μ * h1 - ((k : ℝ) - srgEigNeg k ℓ μ) * hk
    · linear_combination hA - srgEigPos k ℓ μ * h1 - ((k : ℝ) - srgEigPos k ℓ μ) * hk
  rw [← hlin, smul_smul, one_div_mul_cancel hne, one_smul]

private lemma IsSRGWith.exists_spectralProj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    ∃ θ' : ℝ, G.spectralProj θ =
      (1 / (θ - θ')) •
        (G.adjMatrix ℝ - θ' • (1 : Matrix V V ℝ) -
          (((k : ℝ) - θ') / (n : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  rcases hθ with rfl | rfl
  · exact ⟨srgEigNeg k ℓ μ, hG.spectralProj_eq hμ hkn (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨srgEigPos k ℓ μ, hG.spectralProj_eq hμ hkn (Or.inr ⟨rfl, rfl⟩)⟩

/-- Every diagonal entry of a non-principal spectral projection `G.spectralProj θ` equals
`G.eigenvalueMultiplicity θ / n`. -/
theorem IsSRGWith.spectralProj_diag (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) (u : V) :
    G.spectralProj θ u u = (G.eigenvalueMultiplicity θ : ℝ) / (n : ℝ) := by
  obtain ⟨θ', hE⟩ := hG.exists_spectralProj_eq hμ hkn hθ
  have hconst : ∀ w : V, G.spectralProj θ w w = G.spectralProj θ u u := fun w ↦ by
    have hw := congrArg (fun M : Matrix V V ℝ ↦ M w w) hE
    have hu := congrArg (fun M : Matrix V V ℝ ↦ M u u) hE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq,
      adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte] at hw hu
    rw [hw, hu]
  have htr := G.trace_spectralProj_eq_count_roots θ
  rw [Matrix.trace] at htr
  simp only [Matrix.diag_apply, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hG.card] at htr
  rw [eq_div_iff (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0), mul_comm, htr,
    eigenvalueMultiplicity_def, spectrumMultiset_def]

/-- Every diagonal entry of a non-principal spectral projection `G.spectralProj θ` is strictly
positive. -/
theorem IsSRGWith.spectralProj_diag_pos (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) (u : V) :
    0 < G.spectralProj θ u u := by
  rw [hG.spectralProj_diag hμ hkn hθ u]
  have hthree := hG.hasThreeEigenvalues hμ hkn
  refine div_pos (Nat.cast_pos.mpr ?_) (Nat.cast_pos.mpr (by omega))
  rcases hθ with rfl | rfl
  · exact hthree.eigenvalueMultiplicity_θ₁_pos
  · exact hthree.eigenvalueMultiplicity_θ₂_pos

/-- For adjacent vertices `u` and `v`, the `(u, v)` entry of a non-principal spectral projection
`G.spectralProj θ` equals `(m_θ / n) * (θ / k)`. -/
theorem IsSRGWith.spectralProj_apply_of_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hadj : G.Adj u v) :
    G.spectralProj θ u v = ((G.eigenvalueMultiplicity θ : ℝ) / (n : ℝ)) * (θ / (k : ℝ)) := by
  obtain ⟨θ', hE⟩ := hG.exists_spectralProj_eq hμ hkn hθ
  have hconst_adj : ∀ w : V, G.Adj u w → G.spectralProj θ w u = G.spectralProj θ u v := by
    intro w hw
    have hwu := congrArg (fun M : Matrix V V ℝ ↦ M w u) hE
    have huv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.one_apply_ne hw.symm.ne, Matrix.one_apply_ne hadj.ne, adjMatrix_apply, hw.symm, hadj,
      ↓reduceIte] at hwu huv
    rw [hwu, huv]
  have hAE := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.adjMatrix_mul_spectralProj θ)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hG.spectralProj_diag hμ hkn hθ u] at hAE
  have hsum : ∑ w : V, G.adjMatrix ℝ u w * G.spectralProj θ w u =
      (k : ℝ) * G.spectralProj θ u v := by
    have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.spectralProj θ w u =
        if w ∈ G.neighborFinset u then G.spectralProj θ u v else 0 := fun w ↦ by
      by_cases hw : G.Adj u w
      · simp [adjMatrix_apply, hw, mem_neighborFinset, hconst_adj w hw]
      · simp [adjMatrix_apply, hw, mem_neighborFinset]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, G.card_neighborFinset_eq_degree, hG.regular u,
      nsmul_eq_mul]
  rw [hsum] at hAE
  rw [mul_div_assoc', eq_div_iff (Nat.cast_pos.mpr (hG.k_pos hμ hkn)).ne', mul_comm]; linarith

/-- For distinct non-adjacent vertices `u` and `v`, the `(u, v)` entry of a non-principal spectral
projection `G.spectralProj θ` equals `(m_θ / n) * (-(θ + 1) / (n - k - 1))`. -/
theorem IsSRGWith.spectralProj_apply_of_ne_of_not_adj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.spectralProj θ u v =
      ((G.eigenvalueMultiplicity θ : ℝ) / (n : ℝ)) * (-(θ + 1) / ((n : ℝ) - (k : ℝ) - 1)) := by
  obtain ⟨θ', hE⟩ := hG.exists_spectralProj_eq hμ hkn hθ
  have hconst : ∀ w : V, w ≠ u → ¬ G.Adj u w → G.spectralProj θ w u = G.spectralProj θ u v := by
    intro w hwu hnw
    have hnw' : ¬ G.Adj w u := fun h ↦ hnw h.symm
    have hw1 := congrArg (fun M : Matrix V V ℝ ↦ M w u) hE
    have hv1 := congrArg (fun M : Matrix V V ℝ ↦ M u v) hE
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hwu,
      Matrix.one_apply_ne hne, adjMatrix_apply, hnw', hnadj, ↓reduceIte] at hw1 hv1
    rw [hw1, hv1]
  have hne_k : (k : ℝ) ≠ θ := by
    have hthree := hG.hasThreeEigenvalues hμ hkn
    rcases hθ with rfl | rfl
    · exact hthree.lt_right.ne'
    · exact (hthree.lt_left.trans hthree.lt_right).ne'
  have hcol : ∑ w : V, G.spectralProj θ w u = 0 := by
    have hmul := G.spectralProj_mul_spectralProj_of_ne hne_k
    rw [hG.spectralProj_k hμ hkn, Matrix.smul_mul] at hmul
    have hJE0 := (smul_eq_zero.mp hmul).resolve_left
      (one_div_ne_zero (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0))
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix V V ℝ ↦ M u u) hJE0
  let N : Finset V := G.neighborFinset u
  let S : Finset V := (Finset.univ.erase u) \ N
  have hN_sub : N ⊆ Finset.univ.erase u := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).symm.ne, Finset.mem_univ w⟩
  have hsplit : ∑ w : V, G.spectralProj θ w u =
      G.spectralProj θ u u + (∑ w ∈ N, G.spectralProj θ w u) +
        ∑ w ∈ S, G.spectralProj θ w u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), add_assoc, ← Finset.sum_sdiff hN_sub,
      add_comm (∑ w ∈ S, _)]
  have hsumN : ∑ w ∈ N, G.spectralProj θ w u =
      θ * ((G.eigenvalueMultiplicity θ : ℝ) / (n : ℝ)) := by
    have hAE := congrArg (fun M : Matrix V V ℝ ↦ M u u) (G.adjMatrix_mul_spectralProj θ)
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hG.spectralProj_diag hμ hkn hθ u] at hAE
    rw [← hAE]
    have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.spectralProj θ w u =
        if w ∈ N then G.spectralProj θ w u else 0 := fun w ↦ by
      by_cases hw : G.Adj u w <;> simp [N, adjMatrix_apply, hw, mem_neighborFinset]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hcardS : (S.card : ℝ) = (n : ℝ) - (k : ℝ) - 1 := by
    have hnat : S.card = n - k - 1 := by
      rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, hG.card, G.card_neighborFinset_eq_degree, hG.regular u]; omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]
  have hsumS : ∑ w ∈ S, G.spectralProj θ w u = ((n : ℝ) - (k : ℝ) - 1) * G.spectralProj θ u v := by
    have hcongr : ∑ w ∈ S, G.spectralProj θ w u = ∑ _w ∈ S, G.spectralProj θ u v :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [Finset.mem_sdiff, Finset.mem_erase, G.mem_neighborFinset] at hw
        exact hconst w hw.1.1 hw.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcardS]
  rw [hsplit, hG.spectralProj_diag hμ hkn hθ u, hsumN, hsumS] at hcol
  have hden : (n : ℝ) - (k : ℝ) - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
    linarith
  rw [mul_div_assoc', eq_div_iff hden, mul_comm]; linarith

/-- For distinct non-adjacent vertices `u` and `v`, the `(u, v)` entry of a non-principal spectral
projection `G.spectralProj θ` equals `(m_θ / n) * ((θ ^ 2 - ℓ * θ - k) / (k * (k - ℓ - 1)))`. -/
theorem IsSRGWith.spectralProj_apply_of_ne_of_not_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.spectralProj θ u v =
      ((G.eigenvalueMultiplicity θ : ℝ) / (n : ℝ)) *
        ((θ ^ 2 - (ℓ : ℝ) * θ - (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1))) := by
  rw [hG.spectralProj_apply_of_ne_of_not_adj_eq hμ hkn hθ hne hnadj,
    srgEig_sq_sub_mul_sub (hG.srgDiscriminant_pos hμ hkn).le hθ, hG.param_eq_real hμ hkn]
  have hden : (n : ℝ) - (k : ℝ) - 1 ≠ 0 := by
    linarith [(by exact_mod_cast hkn : (k : ℝ) + 1 < (n : ℝ))]
  congr 1; field_simp [(Nat.cast_pos.mpr hμ).ne', hden]

end SRGProjections

/-! ### 4. Canonical Euclidean Representation, Cosine Sequence, Spanning, and Gram Matrices -/

section EuclideanRepresentation

/-- The canonical unit-vector Euclidean representation of a finite simple graph `G` in the
`θ`-eigenspace, assigning to each vertex `u` the normalized orthogonal projection
`√(|V| / m_θ) • (E_θ e_u)` in `EuclideanSpace ℝ V`. -/
noncomputable def srgRep (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    EuclideanSpace ℝ V :=
  Real.sqrt ((Fintype.card V : ℝ) / (G.eigenvalueMultiplicity θ : ℝ)) •
    WithLp.toLp 2 (G.spectralProj θ *ᵥ Pi.single u 1)

/-- Definitional expansion of `SimpleGraph.srgRep`. -/
theorem srgRep_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u : V) :
    G.srgRep θ u =
      Real.sqrt ((Fintype.card V : ℝ) / (G.eigenvalueMultiplicity θ : ℝ)) •
        WithLp.toLp 2 (G.spectralProj θ *ᵥ Pi.single u 1) := rfl

/-- Coordinatewise evaluation of `G.srgRep θ u`. -/
@[simp, grind =]
theorem srgRep_apply (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u w : V) :
    (G.srgRep θ u) w =
      Real.sqrt ((Fintype.card V : ℝ) / (G.eigenvalueMultiplicity θ : ℝ)) *
        G.spectralProj θ w u := by
  simp [srgRep_def]

/-- Every representation vector `G.srgRep θ u` belongs to `G.adjEuclideanEigenspace θ`. -/
theorem srgRep_mem_adjEuclideanEigenspace (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ)
    (u : V) :
    G.srgRep θ u ∈ G.adjEuclideanEigenspace θ := by
  rw [srgRep_def]
  exact Submodule.smul_mem _ _ (G.toLp_spectralProj_mulVec θ _ ▸
    (G.adjEuclideanEigenspace θ).starProjection_apply_mem _)

/-- Inner product of two representation vectors `G.srgRep θ u` and `G.srgRep θ v`:
`⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = (|V| / m_θ) * (E_θ)_{u, v}`. -/
theorem inner_srgRep (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (u v : V) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ =
      ((Fintype.card V : ℝ) / (G.eigenvalueMultiplicity θ : ℝ)) * G.spectralProj θ u v := by
  let r : ℝ := (Fintype.card V : ℝ) / (G.eigenvalueMultiplicity θ : ℝ)
  have hsq : Real.sqrt r * Real.sqrt r = r :=
    Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hmul : ∑ w : V, G.spectralProj θ w u * G.spectralProj θ w v = G.spectralProj θ u v := by
    have hE := congrArg (fun M : Matrix V V ℝ ↦ M u v) (G.spectralProj_mul_self θ)
    rw [Matrix.mul_apply] at hE
    rw [← hE]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hsym : G.spectralProj θ w u = G.spectralProj θ u w := by
      simpa using congrArg (fun M : Matrix V V ℝ ↦ M u w) (G.spectralProj_transpose θ)
    rw [hsym]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, srgRep_apply]
  rw [show (∑ w : V, (Real.sqrt r * G.spectralProj θ w v) * (Real.sqrt r * G.spectralProj θ w u)) =
      (Real.sqrt r * Real.sqrt r) * ∑ w : V, G.spectralProj θ w u * G.spectralProj θ w v from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsq, hmul]

/-- **Neighborhood sum identity**: for every finite simple graph `G`, scalar `θ : ℝ`, and vertex
`x : V`, the sum of `G.srgRep θ y` over all neighbors `y` of `x` equals `θ • G.srgRep θ x`. -/
theorem sum_neighborFinset_srgRep (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (x : V) :
    ∑ y ∈ G.neighborFinset x, G.srgRep θ y = θ • G.srgRep θ x := by
  ext w
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, srgRep_apply, ← Finset.mul_sum]
  have hEA := congrArg (fun M : Matrix V V ℝ ↦ M w x) (G.spectralProj_mul_adjMatrix θ)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hEA
  have hsum : ∑ y ∈ G.neighborFinset x, G.spectralProj θ w y = θ * G.spectralProj θ w x := by
    rw [← hEA]
    have hterm : ∀ y : V, G.spectralProj θ w y * G.adjMatrix ℝ y x =
        if y ∈ G.neighborFinset x then G.spectralProj θ w y else 0 := fun y ↦ by
      by_cases hy : G.Adj x y
      · simp [adjMatrix_apply, hy.symm, mem_neighborFinset, hy]
      · simp [adjMatrix_apply, show ¬ G.Adj y x from fun h ↦ hy h.symm, mem_neighborFinset, hy]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hsum]; ring

/-- Whenever `θ` is an eigenvalue of `G` (`0 < G.eigenvalueMultiplicity θ`), the representation
vectors `{G.srgRep θ u | u ∈ V}` span the entire Euclidean eigenspace `G.adjEuclideanEigenspace θ`.
-/
theorem span_range_srgRep (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (hm : 0 < G.eigenvalueMultiplicity θ) :
    Submodule.span ℝ (Set.range (G.srgRep θ)) = G.adjEuclideanEigenspace θ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨u, rfl⟩
    exact G.srgRep_mem_adjEuclideanEigenspace θ u
  intro x hx
  have hcard_pos : 0 < Fintype.card V := by
    rw [← G.card_spectrumMultiset]
    exact lt_of_lt_of_le hm (by rw [eigenvalueMultiplicity_def]; exact Multiset.count_le_card _ _)
  let c : ℝ := Real.sqrt ((Fintype.card V : ℝ) / (G.eigenvalueMultiplicity θ : ℝ))
  have hc_ne : c ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hcard_pos) (Nat.cast_pos.mpr hm))).ne'
  have hfix := G.spectralProj_mulVec_eq_self ((G.mem_adjEuclideanEigenspace_iff θ x).mp hx)
  have hlin : x = ∑ u : V, (x u / c) • G.srgRep θ u := by
    ext w
    rw [WithLp.ofLp_sum, Finset.sum_apply, ← congrFun hfix w, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, srgRep_apply, c]
    field_simp [hc_ne]
  rw [hlin]
  exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

/-- For any family of vertices `t : ι → V`, the Gram matrix of `G.srgRep θ ∘ t` is positive
semidefinite. -/
theorem posSemidef_gram_srgRep {ι : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (t : ι → V) :
    (Matrix.of fun i j : ι ↦ ⟪G.srgRep θ (t i), G.srgRep θ (t j)⟫_ℝ).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun i ↦ G.srgRep θ (t i))

/-- For any finite family of vertices `t : ι → V`, the rank of the Gram matrix of `G.srgRep θ ∘ t`
is at most `G.eigenvalueMultiplicity θ`. -/
theorem rank_gram_srgRep_le {ι : Type*} [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : ℝ) (t : ι → V) :
    (Matrix.of fun i j : ι ↦ ⟪G.srgRep θ (t i), G.srgRep θ (t j)⟫_ℝ).rank ≤
      G.eigenvalueMultiplicity θ := by
  let B : Matrix V ι ℝ := Matrix.of fun v i ↦ (G.srgRep θ (t i)) v
  have hgram : Matrix.of (fun i j : ι ↦ ⟪G.srgRep θ (t i), G.srgRep θ (t j)⟫_ℝ) = Bᵀ * B := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [B, mul_comm]
  rw [hgram]
  have hle1 : (Bᵀ * B).rank ≤ B.rank := Matrix.rank_mul_le_right Bᵀ B
  have hle2 : B.rank ≤ G.eigenvalueMultiplicity θ := by
    rw [Matrix.rank_eq_finrank_span_cols, ← G.finrank_eigenspace_eq_eigenvalueMultiplicity θ]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    have hmem := (G.mem_adjEuclideanEigenspace_iff θ (G.srgRep θ (t i))).mp
      (G.srgRep_mem_adjEuclideanEigenspace θ (t i))
    exact (G.mem_eigenspace_iff θ _).mpr hmem
  exact hle1.trans hle2

section SRGCosineSequence

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private lemma IsSRGWith.inner_srgRep_eq_of_spectralProj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) {u v : V}
    {c : ℝ} (hE : G.spectralProj θ u v = ((G.eigenvalueMultiplicity θ : ℝ) / (n : ℝ)) * c) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = c := by
  rw [G.inner_srgRep, hG.card, hE]
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hm_ne : (G.eigenvalueMultiplicity θ : ℝ) ≠ 0 := by
    rcases hθ with rfl | rfl
    · exact (Nat.cast_pos.mpr hthree.eigenvalueMultiplicity_θ₁_pos).ne'
    · exact (Nat.cast_pos.mpr hthree.eigenvalueMultiplicity_θ₂_pos).ne'
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hm_ne, hn_ne]

/-- In a strongly regular graph with `0 < μ` and `k + 1 < n`, every vector `G.srgRep θ u` for
`θ ∈ {r, s}` is a unit vector: `⟪G.srgRep θ u, G.srgRep θ u⟫_ℝ = 1`. -/
theorem IsSRGWith.inner_srgRep_self (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) (u : V) :
    ⟪G.srgRep θ u, G.srgRep θ u⟫_ℝ = 1 :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ (by
    rw [hG.spectralProj_diag hμ hkn hθ u, mul_one])

/-- **Cosine sequence at distance `1`**: for adjacent vertices `u` and `v` in a strongly regular
graph with `0 < μ` and `k + 1 < n`, `⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = θ / k`. -/
theorem IsSRGWith.inner_srgRep_of_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) {u v : V} (hadj : G.Adj u v) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = θ / (k : ℝ) :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ (hG.spectralProj_apply_of_adj hμ hkn hθ hadj)

/-- **Cosine sequence at distance `2` (parameter form)**: for distinct non-adjacent vertices `u`
and `v` in a strongly regular graph with `0 < μ` and `k + 1 < n`,
`⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = (θ ^ 2 - ℓ * θ - k) / (k * (k - ℓ - 1))`. -/
theorem IsSRGWith.inner_srgRep_of_ne_of_not_adj (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ =
      (θ ^ 2 - (ℓ : ℝ) * θ - (k : ℝ)) / ((k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1)) :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ
    (hG.spectralProj_apply_of_ne_of_not_adj hμ hkn hθ hne hnadj)

/-- **Cosine sequence at distance `2` (order form)**: for distinct non-adjacent vertices `u` and
`v` in a strongly regular graph with `0 < μ` and `k + 1 < n`,
`⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = -(θ + 1) / (n - k - 1)`. -/
theorem IsSRGWith.inner_srgRep_of_ne_of_not_adj_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ⟪G.srgRep θ u, G.srgRep θ v⟫_ℝ = -(θ + 1) / ((n : ℝ) - (k : ℝ) - 1) :=
  hG.inner_srgRep_eq_of_spectralProj hμ hkn hθ
    (hG.spectralProj_apply_of_ne_of_not_adj_eq hμ hkn hθ hne hnadj)

/-- For a strongly regular graph with `0 < μ` and `k + 1 < n` and `θ ∈ {r, s}`, the canonical unit
vectors `G.srgRep θ u` span `G.adjEuclideanEigenspace θ`. -/
theorem IsSRGWith.span_range_srgRep (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    {θ : ℝ} (hθ : θ = srgEigPos k ℓ μ ∨ θ = srgEigNeg k ℓ μ) :
    Submodule.span ℝ (Set.range (G.srgRep θ)) = G.adjEuclideanEigenspace θ := by
  have hthree := hG.hasThreeEigenvalues hμ hkn
  refine G.span_range_srgRep ?_
  rcases hθ with rfl | rfl
  · exact hthree.eigenvalueMultiplicity_θ₁_pos
  · exact hthree.eigenvalueMultiplicity_θ₂_pos

end SRGCosineSequence

end EuclideanRepresentation

end SpectralProjectionsAndRepresentations

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The larger non-principal eigenvalue of `srg(4, 2, 0, 2)` is `0`. -/
theorem srgEigPos_two_zero_two : srgEigPos 2 0 2 = 0 := by
  rw [srgEigPos_def, srgDiscriminant_def]; norm_num [sqrt_four]

/-- The smaller non-principal eigenvalue of `srg(4, 2, 0, 2)` is `-2`. -/
theorem srgEigNeg_two_zero_two : srgEigNeg 2 0 2 = -2 := by
  rw [srgEigNeg_def, srgDiscriminant_def]; norm_num [sqrt_four]

/-- The `4`-cycle `cycleGraph 4` has three distinct eigenvalues `2 > 0 > -2`. -/
theorem hasThreeEigenvalues_cycleGraph_four : (cycleGraph 4).HasThreeEigenvalues 2 0 (-2) := by
  have h := isSRGWith_cycleGraph_four.hasThreeEigenvalues (by decide) (by decide)
  rwa [srgEigPos_two_zero_two, srgEigNeg_two_zero_two, Nat.cast_ofNat] at h

/-- The eigenvalue `0` of `cycleGraph 4` has multiplicity `2`. -/
theorem eigenvalueMultiplicity_cycleGraph_four_zero :
    (cycleGraph 4).eigenvalueMultiplicity 0 = 2 := by
  have h := isSRGWith_cycleGraph_four.eigenvalueMultiplicity_srgEigPos_eq (by decide) (by decide)
  rw [srgEigPos_two_zero_two, srgDiscriminant_def] at h
  norm_num [sqrt_four] at h; exact_mod_cast h

/-- The eigenvalue `-2` of `cycleGraph 4` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_cycleGraph_four_neg_two :
    (cycleGraph 4).eigenvalueMultiplicity (-2) = 1 := by
  have h := isSRGWith_cycleGraph_four.eigenvalueMultiplicity_srgEigNeg_eq (by decide) (by decide)
  rw [srgEigNeg_two_zero_two, srgDiscriminant_def] at h
  norm_num [sqrt_four] at h; exact_mod_cast h

/-- The `5`-cycle `cycleGraph 5` is strongly regular with parameters `(5, 2, 0, 1)`, witnessing the
strict inequality `μ < k`. -/
theorem isSRGWith_cycleGraph_five : (cycleGraph 5).IsSRGWith 5 2 0 1 where
  card := Fintype.card_fin 5
  regular _ := cycleGraph_degree_three_le
  of_adj u v huv := by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v huv; decide
  of_not_adj u v hne hnadj := by
    rw [← card_neighborFinset_inter_eq_card_commonNeighbors]; revert u v hne hnadj; decide

private lemma srgEigPos_two_zero_one : srgEigPos 2 0 1 = (Real.sqrt 5 - 1) / 2 := by
  rw [srgEigPos_def, srgDiscriminant_def]; norm_num; ring

private lemma srgEigNeg_two_zero_one : srgEigNeg 2 0 1 = (-1 - Real.sqrt 5) / 2 := by
  rw [srgEigNeg_def, srgDiscriminant_def]; norm_num

/-- The `5`-cycle `cycleGraph 5` has three distinct eigenvalues
`2 > (√5 - 1) / 2 > (-1 - √5) / 2`. -/
theorem hasThreeEigenvalues_cycleGraph_five :
    (cycleGraph 5).HasThreeEigenvalues 2 ((Real.sqrt 5 - 1) / 2) ((-1 - Real.sqrt 5) / 2) := by
  have h := isSRGWith_cycleGraph_five.hasThreeEigenvalues (by decide) (by decide)
  rwa [srgEigPos_two_zero_one, srgEigNeg_two_zero_one, Nat.cast_ofNat] at h

/-- The eigenvalue `(√5 - 1) / 2` of `cycleGraph 5` has multiplicity `2`. -/
theorem eigenvalueMultiplicity_cycleGraph_five_pos :
    (cycleGraph 5).eigenvalueMultiplicity ((Real.sqrt 5 - 1) / 2) = 2 := by
  have h := isSRGWith_cycleGraph_five.eigenvalueMultiplicity_srgEigPos_eq (by decide) (by decide)
  rw [srgEigPos_two_zero_one, srgDiscriminant_def] at h
  norm_num at h; exact_mod_cast h

/-- The eigenvalue `(-1 - √5) / 2` of `cycleGraph 5` has multiplicity `2`. -/
theorem eigenvalueMultiplicity_cycleGraph_five_neg :
    (cycleGraph 5).eigenvalueMultiplicity ((-1 - Real.sqrt 5) / 2) = 2 := by
  have h := isSRGWith_cycleGraph_five.eigenvalueMultiplicity_srgEigNeg_eq (by decide) (by decide)
  rw [srgEigNeg_two_zero_one, srgDiscriminant_def] at h
  norm_num at h; exact_mod_cast h

end ConcreteWitnesses

end SimpleGraph
