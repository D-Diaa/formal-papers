/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Quantum.Entropy.MultipartiteChannels
public import PaperLib.LinearAlgebra.TensorProduct.OmegaGDecomp
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Multipartite Classical, Quantum-Classical, and Quantum-Quantum Correlation Sets

Under standard Lean axioms, this module defines classical, quantum-classical, and quantum-quantum
multipartite correlation sets parametrized by a weighted simplicial complex `Ω` on a finite vertex
set `V`, a compatible group action `A : WSCAction G Ω`, and an equivariant rank parameter `r : ℕ`,
and establishes their foundational structural properties:

1. **Correlation set predicates**:
   - `Matrix.IsClassicalCorr r P`: classical latent-variable factorization of a joint probability
     table `P : (∀ i, α i) → ℝ` with `r` hidden states.
   - `Matrix.IsQuantumClassicalCorr A r P`: probability distributions
     `P : (V → β) → ℝ` realized by `G`-invariant local POVMs `M : V → β → Matrix (Fin k) (Fin k) ℂ`
     measuring a normalized multipartite pure state `ψ` admitting an equivariant `(Ω, G)` tensor
     decomposition of rank `r`.
   - `Matrix.IsQuantumQuantumCorr A r ρ`: multipartite density matrices
     `ρ : Matrix (V → β) (V → β) ℂ` obtained by applying `G`-invariant local quantum channels `Φ i`
     to a normalized pure state `ψ` with `HasOmegaGDecomp A ψ r`.
2. **Normalization, rank monotonicity, and rank-zero emptiness**:
   - `Matrix.IsClassicalCorr.isProbDist`, `Matrix.IsQuantumClassicalCorr.isProbDist`, and
     `Matrix.IsQuantumQuantumCorr.isDensityMatrix`.
   - Upward monotonicity in `r` (`Matrix.IsClassicalCorr.mono`,
     `Matrix.IsQuantumClassicalCorr.mono`, `Matrix.IsQuantumQuantumCorr.mono`) and emptiness at
     rank `r = 0` (`Matrix.isClassicalCorr_zero`, `Matrix.isQuantumClassicalCorr_zero`,
     `Matrix.isQuantumQuantumCorr_zero`).
3. **Product embeddings, diagonal channel realization, and concrete witnesses**:
   - Compatibility of `Matrix.piQuantumMap` with `Matrix.povmChannel`
     (`Matrix.piQuantumMap_povmChannel`) and embedding of quantum-classical correlations as diagonal
     quantum-quantum states (`Matrix.IsQuantumClassicalCorr.isQuantumQuantumCorr_diagonal`).
   - Rank-`1` product realizations (`Matrix.isClassicalCorr_one_prod`,
     `Matrix.isQuantumClassicalCorr_one_prod`, `Matrix.isQuantumQuantumCorr_one_prod_pure`) and a
     concrete non-degenerate `Fin 2` witness (`Matrix.exists_corr_fin_two_witness`).

## Main definitions

- `Matrix.IsClassicalCorr`: classical latent-variable factorization of a joint distribution.
- `Matrix.IsQuantumClassicalCorr`: Born-rule probability table from `G`-invariant local POVMs on a
  unit pure state with `HasOmegaGDecomp A ψ r`.
- `Matrix.IsQuantumQuantumCorr`: multipartite density matrix obtained from `G`-invariant local
  quantum channels on a unit pure state with `HasOmegaGDecomp A ψ r`.

## Main results

- `Matrix.isClassicalCorr_def`, `Matrix.isClassicalCorr_iff`, `Matrix.isQuantumClassicalCorr_def`,
  `Matrix.isQuantumClassicalCorr_iff`, `Matrix.isQuantumQuantumCorr_def`,
  `Matrix.isQuantumQuantumCorr_iff`.
- `Matrix.IsPOVM.isProbDist_povmBornProb`, `Matrix.isDensityMatrix_pureVecDensity_of_dotProduct`,
  `Matrix.IsClassicalCorr.isProbDist`, `Matrix.IsQuantumClassicalCorr.isProbDist`,
  `Matrix.IsQuantumQuantumCorr.isDensityMatrix`.
- `Matrix.IsClassicalCorr.mono`, `Matrix.IsQuantumClassicalCorr.mono`,
  `Matrix.IsQuantumQuantumCorr.mono`, `Matrix.isClassicalCorr_zero`,
  `Matrix.isQuantumClassicalCorr_zero`, `Matrix.isQuantumQuantumCorr_zero`.
- `Matrix.piQuantumMap_povmChannel`, `Matrix.IsQuantumClassicalCorr.isQuantumQuantumCorr_diagonal`,
  `Matrix.isClassicalCorr_one_prod`, `Matrix.isQuantumClassicalCorr_one_prod`,
  `Matrix.isQuantumQuantumCorr_one_prod_pure`, `Matrix.exists_corr_fin_two_witness`.

## References

* A. Acín, T. Fritz, A. Leverrier, and A. B. Sainz, *A Combinatorial Approach to Nonlocality and
  Contextuality*, Comm. Math. Phys. **334** (2015), 533–628, doi:10.1007/s00220-014-2260-1.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press (2018),
  ISBN 9781107180567, doi:10.1017/9781316848142.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), ISBN 9780521635035.

## Tags

quantum correlation, classical correlation, Bell nonlocality, weighted simplicial complex, POVM,
quantum channel
-/

public section

noncomputable section

namespace Matrix

open AlgebraicTopology ProbabilityTheory
open scoped ComplexOrder

/-! ### Section 1: Classical, Quantum-Classical, and Quantum-Quantum Correlation Predicates -/

section CorrelationDefs

/-- A joint distribution `P : (∀ i, α i) → ℝ` admits a classical hidden-variable factorization
of rank `r` if there exist a latent distribution `pZ : Fin r → ℝ` and local conditional
distributions `pCond i a : α i → ℝ` such that `P j = ∑ a, pZ a * ∏ i, pCond i a (j i)`. -/
def IsClassicalCorr {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (r : ℕ) (P : (∀ i, α i) → ℝ) : Prop :=
  ∃ (pZ : Fin r → ℝ) (pCond : ∀ i : V, Fin r → α i → ℝ),
    IsProbDist pZ ∧ (∀ i a, IsProbDist (pCond i a)) ∧
      ∀ j, P j = ∑ a : Fin r, pZ a * ∏ i : V, pCond i a (j i)

/-- Definitional expansion of `Matrix.IsClassicalCorr`. -/
theorem isClassicalCorr_def {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (r : ℕ) (P : (∀ i, α i) → ℝ) :
    IsClassicalCorr r P =
      ∃ (pZ : Fin r → ℝ) (pCond : ∀ i : V, Fin r → α i → ℝ),
        IsProbDist pZ ∧ (∀ i a, IsProbDist (pCond i a)) ∧
          ∀ j, P j = ∑ a : Fin r, pZ a * ∏ i : V, pCond i a (j i) := by
  rfl

/-- Characterization of `Matrix.IsClassicalCorr`. -/
@[simp, grind =]
theorem isClassicalCorr_iff {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (r : ℕ) (P : (∀ i, α i) → ℝ) :
    IsClassicalCorr r P ↔
      ∃ (pZ : Fin r → ℝ) (pCond : ∀ i : V, Fin r → α i → ℝ),
        IsProbDist pZ ∧ (∀ i a, IsProbDist (pCond i a)) ∧
          ∀ j, P j = ∑ a : Fin r, pZ a * ∏ i : V, pCond i a (j i) := by
  rfl

/-- A real table `P : (V → β) → ℝ` is an `(A, r)`-quantum-classical correlation if it arises as
Born-rule measurement statistics of `G`-invariant local POVMs `M i` applied to a unit pure state
`ψ : (V → Fin k) → ℂ` admitting an equivariant `(Ω, G)` decomposition of rank `r`. -/
def IsQuantumClassicalCorr {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (r : ℕ) (P : (V → β) → ℝ) : Prop :=
  ∃ (k : ℕ) (ψ : (V → Fin k) → ℂ) (M : V → β → Matrix (Fin k) (Fin k) ℂ),
    (star ψ ⬝ᵥ ψ = 1) ∧ HasOmegaGDecomp A ψ r ∧ (∀ i, IsPOVM (M i)) ∧
      (∀ g i, M (A.actV g i) = M i) ∧
      ∀ j, (P j : ℂ) = (piPOVM (fun i ↦ M i) j * pureVecDensity ψ).trace

/-- Definitional expansion of `Matrix.IsQuantumClassicalCorr`. -/
theorem isQuantumClassicalCorr_def {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (r : ℕ) (P : (V → β) → ℝ) :
    IsQuantumClassicalCorr A r P =
      ∃ (k : ℕ) (ψ : (V → Fin k) → ℂ) (M : V → β → Matrix (Fin k) (Fin k) ℂ),
        (star ψ ⬝ᵥ ψ = 1) ∧ HasOmegaGDecomp A ψ r ∧ (∀ i, IsPOVM (M i)) ∧
          (∀ g i, M (A.actV g i) = M i) ∧
          ∀ j, (P j : ℂ) = (piPOVM (fun i ↦ M i) j * pureVecDensity ψ).trace := by
  rfl

/-- Characterization of `Matrix.IsQuantumClassicalCorr`. -/
@[simp, grind =]
theorem isQuantumClassicalCorr_iff {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (r : ℕ) (P : (V → β) → ℝ) :
    IsQuantumClassicalCorr A r P ↔
      ∃ (k : ℕ) (ψ : (V → Fin k) → ℂ) (M : V → β → Matrix (Fin k) (Fin k) ℂ),
        (star ψ ⬝ᵥ ψ = 1) ∧ HasOmegaGDecomp A ψ r ∧ (∀ i, IsPOVM (M i)) ∧
          (∀ g i, M (A.actV g i) = M i) ∧
          ∀ j, (P j : ℂ) = (piPOVM (fun i ↦ M i) j * pureVecDensity ψ).trace := by
  rfl

/-- A multipartite matrix `ρ : Matrix (V → β) (V → β) ℂ` is an `(A, r)`-quantum-quantum
correlation if it is the image of a pure state `|ψ⟩⟨ψ|` (with `star ψ ⬝ᵥ ψ = 1` and
`HasOmegaGDecomp A ψ r`) under a tensor product `piQuantumMap Φ` of `G`-invariant local quantum
channels `Φ i`. -/
def IsQuantumQuantumCorr {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (r : ℕ) (ρ : Matrix (V → β) (V → β) ℂ) : Prop :=
  ∃ (k : ℕ) (ψ : (V → Fin k) → ℂ)
    (Φ : V → (Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix β β ℂ)),
    (star ψ ⬝ᵥ ψ = 1) ∧ HasOmegaGDecomp A ψ r ∧ (∀ i, IsQuantumChannel (Φ i)) ∧
      (∀ g i, Φ (A.actV g i) = Φ i) ∧ ρ = piQuantumMap Φ (pureVecDensity ψ)

/-- Definitional expansion of `Matrix.IsQuantumQuantumCorr`. -/
theorem isQuantumQuantumCorr_def {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (r : ℕ) (ρ : Matrix (V → β) (V → β) ℂ) :
    IsQuantumQuantumCorr A r ρ =
      ∃ (k : ℕ) (ψ : (V → Fin k) → ℂ)
        (Φ : V → (Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix β β ℂ)),
        (star ψ ⬝ᵥ ψ = 1) ∧ HasOmegaGDecomp A ψ r ∧ (∀ i, IsQuantumChannel (Φ i)) ∧
          (∀ g i, Φ (A.actV g i) = Φ i) ∧ ρ = piQuantumMap Φ (pureVecDensity ψ) := by
  rfl

/-- Characterization of `Matrix.IsQuantumQuantumCorr`. -/
@[simp, grind =]
theorem isQuantumQuantumCorr_iff {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (r : ℕ) (ρ : Matrix (V → β) (V → β) ℂ) :
    IsQuantumQuantumCorr A r ρ ↔
      ∃ (k : ℕ) (ψ : (V → Fin k) → ℂ)
        (Φ : V → (Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix β β ℂ)),
        (star ψ ⬝ᵥ ψ = 1) ∧ HasOmegaGDecomp A ψ r ∧ (∀ i, IsQuantumChannel (Φ i)) ∧
          (∀ g i, Φ (A.actV g i) = Φ i) ∧ ρ = piQuantumMap Φ (pureVecDensity ψ) := by
  rfl

end CorrelationDefs

/-! ### Section 2: Normalization, Monotonicity in Rank, and Rank-Zero Emptiness -/

section BasicProperties

/-- The Born-rule probability vector `povmBornProb P ψ` of a POVM `P` on a unit vector `ψ`
(`star ψ ⬝ᵥ ψ = 1`) is a finite probability distribution. -/
theorem IsPOVM.isProbDist_povmBornProb {ι m 𝕜 : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    [RCLike 𝕜] {P : ι → Matrix m m 𝕜} (hP : IsPOVM P) {ψ : m → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsProbDist (povmBornProb P ψ) :=
  (isProbDist_iff (p := povmBornProb P ψ)).mpr
    ⟨hP.povmBornProb_nonneg ψ, hP.sum_povmBornProb_eq_one hψ⟩

/-- For any unit vector `ψ : m → 𝕜` (`star ψ ⬝ᵥ ψ = 1`), `pureVecDensity ψ` is a density
matrix. -/
theorem isDensityMatrix_pureVecDensity_of_dotProduct {m 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    {ψ : m → 𝕜} (hψ : star ψ ⬝ᵥ ψ = 1) : (pureVecDensity ψ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨pureVecDensity_posSemidef ψ, by
    simpa only [trace, diag_apply, pureVecDensity_apply, dotProduct, Pi.star_apply, mul_comm]
      using hψ⟩

/-- Every classical correlation table is a finite probability distribution. -/
theorem IsClassicalCorr.isProbDist {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ i, Fintype (α i)] {r : ℕ} {P : (∀ i, α i) → ℝ} (h : IsClassicalCorr r P) :
    IsProbDist P := by
  rcases (isClassicalCorr_iff r P).mp h with ⟨pZ, pCond, hpZ, hpCond, hP⟩
  refine (isProbDist_iff (p := P)).mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [hP j]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hpZ.nonneg a) (Finset.prod_nonneg fun i _ ↦ (hpCond i a).nonneg (j i))
  · simp_rw [hP]
    rw [Finset.sum_comm]
    calc ∑ a : Fin r, ∑ j : ∀ i, α i, pZ a * ∏ i : V, pCond i a (j i)
        = ∑ a : Fin r, pZ a * ∑ j : ∀ i, α i, ∏ i : V, pCond i a (j i) :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ a : Fin r, pZ a * ∏ i : V, ∑ x : α i, pCond i a x :=
          Finset.sum_congr rfl fun a _ ↦ by rw [Fintype.prod_sum]
      _ = ∑ a : Fin r, pZ a * 1 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.prod_eq_one fun i _ ↦ (hpCond i a).sum_eq_one]
      _ = 1 := by simp [hpZ.sum_eq_one]

/-- Every quantum-classical correlation table is a finite probability distribution. -/
theorem IsQuantumClassicalCorr.isProbDist {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω} [Fintype β] {r : ℕ}
    {P : (V → β) → ℝ} (h : IsQuantumClassicalCorr A r P) : IsProbDist P := by
  rcases (isQuantumClassicalCorr_iff A r P).mp h with ⟨k, ψ, M, hψ, _, hM, _, hP⟩
  have hborn : P = povmBornProb (piPOVM fun i ↦ M i) ψ := by
    ext j
    have hre := congrArg Complex.re (hP j)
    simpa [povmBornProb_apply] using hre
  rw [hborn]
  exact (isPOVM_piPOVM hM).isProbDist_povmBornProb hψ

/-- Every quantum-quantum correlation matrix is a density matrix. -/
theorem IsQuantumQuantumCorr.isDensityMatrix {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω} [Fintype β] {r : ℕ}
    {ρ : Matrix (V → β) (V → β) ℂ} (h : IsQuantumQuantumCorr A r ρ) : ρ.IsDensityMatrix := by
  rcases (isQuantumQuantumCorr_iff A r ρ).mp h with ⟨k, ψ, Φ, hψ, _, hΦ, _, rfl⟩
  exact (IsQuantumChannel.piQuantumMap hΦ).isDensityMatrix
    (isDensityMatrix_pureVecDensity_of_dotProduct hψ)

/-- Classical correlation sets are monotone in the latent rank parameter `r`. -/
theorem IsClassicalCorr.mono {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    {r₁ r₂ : ℕ} {P : (∀ i, α i) → ℝ} (h : IsClassicalCorr r₁ P) (hle : r₁ ≤ r₂) :
    IsClassicalCorr r₂ P := by
  rcases (isClassicalCorr_iff r₁ P).mp h with ⟨pZ, pCond, hpZ, hpCond, hP⟩
  have hr₁ : 0 < r₁ := Fin.pos hpZ.nonempty.some
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  let pZ' : Fin (r₁ + d) → ℝ := fun a ↦ if ha : a.1 < r₁ then pZ ⟨a.1, ha⟩ else 0
  let pCond' : ∀ i : V, Fin (r₁ + d) → α i → ℝ := fun i a ↦
    if ha : a.1 < r₁ then pCond i ⟨a.1, ha⟩ else pCond i ⟨0, hr₁⟩
  refine (isClassicalCorr_iff (r₁ + d) P).mpr ⟨pZ', pCond', ?_, fun i a ↦ ?_, fun j ↦ ?_⟩
  · refine (isProbDist_iff (p := pZ')).mpr ⟨fun a ↦ ?_, ?_⟩
    · dsimp only [pZ']
      split_ifs with ha
      · exact hpZ.nonneg ⟨a.1, ha⟩
      · exact le_rfl
    · rw [Fin.sum_univ_add, ← hpZ.sum_eq_one]
      have h1 : (∑ a : Fin r₁, pZ' (Fin.castAdd d a)) = ∑ a : Fin r₁, pZ a :=
        Finset.sum_congr rfl fun a _ ↦ by simp [pZ', a.isLt]
      have h2 : (∑ b : Fin d, pZ' (Fin.natAdd r₁ b)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [pZ']
      rw [h1, h2, add_zero]
  · dsimp only [pCond']
    split_ifs with ha
    · exact hpCond i ⟨a.1, ha⟩
    · exact hpCond i ⟨0, hr₁⟩
  · rw [hP j, Fin.sum_univ_add]
    have h1 :
        (∑ a : Fin r₁, pZ' (Fin.castAdd d a) * ∏ i : V, pCond' i (Fin.castAdd d a) (j i)) =
          ∑ a : Fin r₁, pZ a * ∏ i : V, pCond i a (j i) :=
      Finset.sum_congr rfl fun a _ ↦ by simp [pZ', pCond', a.isLt]
    have h2 :
        (∑ b : Fin d, pZ' (Fin.natAdd r₁ b) * ∏ i : V, pCond' i (Fin.natAdd r₁ b) (j i)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [pZ']
    rw [h1, h2, add_zero]

/-- Quantum-classical correlation sets are monotone in the rank `r` when `V` is nonempty. -/
theorem IsQuantumClassicalCorr.mono {V G β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Group G] {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω} [Fintype β]
    {r₁ r₂ : ℕ} {P : (V → β) → ℝ} (h : IsQuantumClassicalCorr A r₁ P) (hle : r₁ ≤ r₂) :
    IsQuantumClassicalCorr A r₂ P := by
  rcases (isQuantumClassicalCorr_iff A r₁ P).mp h with ⟨k, ψ, M, hψ, hdec, hM, heq, hP⟩
  exact (isQuantumClassicalCorr_iff A r₂ P).mpr ⟨k, ψ, M, hψ, hdec.mono hle, hM, heq, hP⟩

/-- Quantum-quantum correlation sets are monotone in the rank `r` when `V` is nonempty. -/
theorem IsQuantumQuantumCorr.mono {V G β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Group G] {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω} [Fintype β]
    {r₁ r₂ : ℕ} {ρ : Matrix (V → β) (V → β) ℂ} (h : IsQuantumQuantumCorr A r₁ ρ)
    (hle : r₁ ≤ r₂) : IsQuantumQuantumCorr A r₂ ρ := by
  rcases (isQuantumQuantumCorr_iff A r₁ ρ).mp h with ⟨k, ψ, Φ, hψ, hdec, hΦ, heq, hρ⟩
  exact (isQuantumQuantumCorr_iff A r₂ ρ).mpr ⟨k, ψ, Φ, hψ, hdec.mono hle, hΦ, heq, hρ⟩

/-- No distribution admits a rank-`0` classical correlation factorization. -/
theorem isClassicalCorr_zero {V : Type*} [Fintype V] {α : V → Type*} [∀ i, Fintype (α i)]
    (P : (∀ i, α i) → ℝ) : ¬ IsClassicalCorr 0 P := by
  intro h
  rcases (isClassicalCorr_iff 0 P).mp h with ⟨pZ, _, hpZ, _, _⟩
  exact IsEmpty.false (hpZ.nonempty.some : Fin 0)

/-- When `V` is nonempty, no table admits a rank-`0` quantum-classical correlation factorization. -/
theorem isQuantumClassicalCorr_zero {V G β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Group G] {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (P : (V → β) → ℝ) : ¬ IsQuantumClassicalCorr A 0 P := by
  intro h
  rcases (isQuantumClassicalCorr_iff A 0 P).mp h with ⟨k, ψ, _, hψ, hdec, _, _, _⟩
  have hzero : ψ = 0 := (hasOmegaGDecomp_zero_iff A ψ).mp hdec
  rw [hzero, dotProduct_zero] at hψ
  exact zero_ne_one hψ

/-- When `V` is nonempty, no matrix admits a rank-`0` quantum-quantum correlation factorization. -/
theorem isQuantumQuantumCorr_zero {V G β : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Group G] {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β]
    (ρ : Matrix (V → β) (V → β) ℂ) : ¬ IsQuantumQuantumCorr A 0 ρ := by
  intro h
  rcases (isQuantumQuantumCorr_iff A 0 ρ).mp h with ⟨k, ψ, _, hψ, hdec, _, _, _⟩
  have hzero : ψ = 0 := (hasOmegaGDecomp_zero_iff A ψ).mp hdec
  rw [hzero, dotProduct_zero] at hψ
  exact zero_ne_one hψ

end BasicProperties

/-! ### Section 3: Diagonal Channel Realization and Rank-1 Product Embeddings -/

section Embeddings

private lemma single_eq_piKronecker {V : Type*} [Fintype V] {α : V → Type*}
    [∀ i, DecidableEq (α i)] [DecidableEq (∀ i, α i)] {𝕜 : Type*} [CommMonoidWithZero 𝕜]
    (σ σ' : ∀ i, α i) :
    Matrix.single σ σ' (1 : 𝕜) =
      piKronecker (fun i ↦ Matrix.single (σ i) (σ' i) (1 : 𝕜)) := by
  ext ρ ρ'
  rw [piKronecker_apply, Matrix.single_apply]
  by_cases h : σ = ρ ∧ σ' = ρ'
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    have hex : ∃ i : V, σ i ≠ ρ i ∨ σ' i ≠ ρ' i := by
      rcases not_and_or.mp h with hne | hne
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; exact ⟨i, Or.inl hi⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; exact ⟨i, Or.inr hi⟩
    obtain ⟨i, hi | hi⟩ := hex <;>
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

/-- The tensor product of local measure-and-prepare maps `povmChannel (P i)` equals the
measure-and-prepare map `povmChannel (piPOVM P)` of the tensor-product family `piPOVM P`. -/
theorem piQuantumMap_povmChannel {V : Type*} [Fintype V] [DecidableEq V] {ι α : V → Type*}
    [∀ i, DecidableEq (ι i)] [DecidableEq (∀ i, ι i)] [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {𝕜 : Type*} [CommRing 𝕜] (P : ∀ i, ι i → Matrix (α i) (α i) 𝕜) :
    piQuantumMap (fun i ↦ povmChannel (P i)) = povmChannel (piPOVM P) := by
  refine (Matrix.stdBasis 𝕜 (∀ i, α i) (∀ i, α i)).ext fun ⟨σ, σ'⟩ ↦ ?_
  rw [Matrix.stdBasis_eq_single, piQuantumMap_single, povmChannel_apply]
  ext τ τ'
  simp only [piKronecker_apply, povmChannel_apply, diagonal_apply]
  by_cases hτ : τ = τ'
  · subst hτ
    simp only [↓reduceIte, piPOVM_apply]
    have hprod : (∏ i : V, (P i (τ i) * Matrix.single (σ i) (σ' i) (1 : 𝕜)).trace) =
        (piKronecker (fun i ↦ P i (τ i) * Matrix.single (σ i) (σ' i) (1 : 𝕜))).trace :=
      (trace_piKronecker _).symm
    rw [hprod, ← piKronecker_mul, ← single_eq_piKronecker]
  · simp only [hτ, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hτ
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Every `(A, r)`-quantum-classical correlation `P` induces the diagonal `(A, r)`-quantum-quantum
correlation `diagonal (fun j ↦ (P j : ℂ))`. -/
theorem IsQuantumClassicalCorr.isQuantumQuantumCorr_diagonal {V G β : Type*} [Fintype V]
    [DecidableEq V] [Group G] {Ω : WeightedSimplicialComplex V} {A : WSCAction G Ω}
    [Fintype β] [DecidableEq (V → β)] {r : ℕ} {P : (V → β) → ℝ}
    (h : IsQuantumClassicalCorr A r P) :
    IsQuantumQuantumCorr A r (diagonal fun j ↦ (P j : ℂ)) := by
  classical
  rcases (isQuantumClassicalCorr_iff A r P).mp h with ⟨k, ψ, M, hψ, hdec, hM, heq, hP⟩
  refine (isQuantumQuantumCorr_iff A r (diagonal fun j ↦ (P j : ℂ))).mpr
    ⟨k, ψ, fun i ↦ povmChannel (M i), hψ, hdec, fun i ↦ isQuantumChannel_povmChannel (hM i),
      fun g i ↦ congrArg povmChannel (heq g i), ?_⟩
  rw [piQuantumMap_povmChannel, povmChannel_apply]
  congr 1
  ext j
  exact hP j

private lemma hasOmegaGDecomp_const_one {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) :
    HasOmegaGDecomp A (fun _ : V → Fin 1 ↦ (1 : ℂ)) 1 :=
  (hasOmegaGDecomp_iff A _ 1).mpr
    ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ rfl, funext fun _ ↦ by simp⟩

/-- Any local probability distribution `p : β → ℝ` generates a rank-`1` classical product
correlation `j ↦ ∏ i, p (j i)`. -/
theorem isClassicalCorr_one_prod {V β : Type*} [Fintype V] [Fintype β] {p : β → ℝ}
    (hp : IsProbDist p) : IsClassicalCorr 1 (fun j : V → β ↦ ∏ i : V, p (j i)) := by
  refine (isClassicalCorr_iff 1 _).mpr ⟨fun _ ↦ 1, fun _ _ ↦ p, ?_, fun _ _ ↦ hp, fun j ↦ ?_⟩
  · exact (isProbDist_iff (p := fun _ : Fin 1 ↦ (1 : ℝ))).mpr ⟨fun _ ↦ zero_le_one, by simp⟩
  · simp

/-- Any local probability distribution `p : β → ℝ` generates a rank-`1` quantum-classical product
correlation `j ↦ ∏ i, p (j i)` for every complex action `A`. -/
theorem isQuantumClassicalCorr_one_prod {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β] {p : β → ℝ}
    (hp : IsProbDist p) : IsQuantumClassicalCorr A 1 (fun j : V → β ↦ ∏ i : V, p (j i)) := by
  let ψ : (V → Fin 1) → ℂ := fun _ ↦ 1
  let M : V → β → Matrix (Fin 1) (Fin 1) ℂ := fun _ b ↦ Matrix.of fun _ _ ↦ (p b : ℂ)
  refine (isQuantumClassicalCorr_iff A 1 _).mpr ⟨1, ψ, M, by simp [dotProduct, ψ],
    hasOmegaGDecomp_const_one A, fun _ ↦ ⟨fun b ↦ ?_, ?_⟩, fun _ _ ↦ rfl, fun j ↦ ?_⟩
  · have hM_eq : Matrix.of (fun _ _ : Fin 1 ↦ (p b : ℂ)) =
        pureVecDensity (fun _ : Fin 1 ↦ (Real.sqrt (p b) : ℂ)) := by
      ext _ _
      simp [pureVecDensity_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp.nonneg b)]
    change (Matrix.of fun _ _ : Fin 1 ↦ (p b : ℂ)).PosSemidef
    rw [hM_eq]
    exact pureVecDensity_posSemidef _
  · ext a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [M, Matrix.sum_apply, ← Complex.ofReal_sum, hp.sum_eq_one]
  · simp [piPOVM_apply, piKronecker_apply, pureVecDensity_apply, trace, diag_apply,
      Matrix.mul_apply, M, ψ]

/-- Any unit vector `φ : β → ℂ` (`star φ ⬝ᵥ φ = 1`) generates a rank-`1` quantum-quantum pure
product correlation `piKronecker (fun _ ↦ pureVecDensity φ)` for every complex action `A`. -/
theorem isQuantumQuantumCorr_one_prod_pure {V G β : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) [Fintype β] {φ : β → ℂ}
    (hφ : star φ ⬝ᵥ φ = 1) :
    IsQuantumQuantumCorr A 1 (piKronecker fun _ : V ↦ pureVecDensity φ) := by
  let ψ : (V → Fin 1) → ℂ := fun _ ↦ 1
  let K : Unit → Matrix β (Fin 1) ℂ := fun _ b _ ↦ φ b
  have hK : ∑ u : Unit, (K u)ᴴ * K u = 1 := by
    ext a b
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
      Matrix.one_apply, Subsingleton.elim a 0, Subsingleton.elim b 0, ↓reduceIte]
    simpa [dotProduct, K] using hφ
  let Φ : V → (Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix β β ℂ) := fun _ ↦ krausChannel K
  refine (isQuantumQuantumCorr_iff A 1 _).mpr ⟨1, ψ, Φ, by simp [dotProduct, ψ],
    hasOmegaGDecomp_const_one A, fun _ ↦ isQuantumChannel_krausChannel hK, fun _ _ ↦ rfl, ?_⟩
  have hpure : pureVecDensity ψ = Matrix.single (fun _ ↦ (0 : Fin 1)) (fun _ ↦ (0 : Fin 1)) 1 := by
    ext a b
    have ha : a = fun _ ↦ 0 := Subsingleton.elim a _
    have hb : b = fun _ ↦ 0 := Subsingleton.elim b _
    subst ha hb
    simp [ψ, pureVecDensity_apply]
  rw [hpure, piQuantumMap_single]
  congr 1
  ext i b₁ b₂
  change pureVecDensity φ b₁ b₂ = krausChannel K (Matrix.single 0 0 1) b₁ b₂
  have hsingle : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ) = 1 := by
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp
  rw [krausChannel_apply, Finset.univ_unique, Finset.sum_singleton, hsingle, Matrix.mul_one]
  simp_rw [Matrix.mul_apply, conjTranspose_apply]
  simp [K, pureVecDensity_apply]

end Embeddings

/-! ### Section 4: Concrete Two-Party Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness on `fullSimplexWSC (Fin 2)` with `permWSCAction (Fin 2)`: the uniform
distribution `P = fun _ ↦ 1 / 4` belongs to `IsClassicalCorr 1`, `IsQuantumClassicalCorr ... 1`,
and diagonally to `IsQuantumQuantumCorr ... 1`, the pure product state of `φ = fun _ ↦ 1 / √2`
is a genuinely non-diagonal rank-`1` quantum-quantum correlation, and all three rank-`0` sets
are empty. -/
theorem exists_corr_fin_two_witness :
    ∃ (P : (Fin 2 → Fin 2) → ℝ) (ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      IsProbDist P ∧ ρ.IsDensityMatrix ∧
        IsClassicalCorr 1 P ∧
        IsQuantumClassicalCorr (permWSCAction (Fin 2)) 1 P ∧
        IsQuantumQuantumCorr (permWSCAction (Fin 2)) 1 (diagonal fun j ↦ (P j : ℂ)) ∧
        IsQuantumQuantumCorr (permWSCAction (Fin 2)) 1 ρ ∧
        ρ ≠ diagonal (fun j ↦ (P j : ℂ)) ∧
        ¬ IsClassicalCorr 0 P ∧
        ¬ IsQuantumClassicalCorr (permWSCAction (Fin 2)) 0 P ∧
        ¬ IsQuantumQuantumCorr (permWSCAction (Fin 2)) 0 ρ := by
  let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hp : IsProbDist p := (isProbDist_iff (p := p)).mpr ⟨fun _ ↦ by norm_num, by norm_num [p]⟩
  let P : (Fin 2 → Fin 2) → ℝ := fun j ↦ ∏ i : Fin 2, p (j i)
  let φ : Fin 2 → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hφ : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, φ, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) +
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
      have hhalf : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hhalf]
      norm_num
    rw [hsq, Complex.ofReal_one]
  let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
    piKronecker fun _ : Fin 2 ↦ pureVecDensity φ
  have hcl : IsClassicalCorr 1 P := isClassicalCorr_one_prod hp
  have hqc : IsQuantumClassicalCorr (permWSCAction (Fin 2)) 1 P :=
    isQuantumClassicalCorr_one_prod (permWSCAction (Fin 2)) hp
  have hqq_diag : IsQuantumQuantumCorr (permWSCAction (Fin 2)) 1 (diagonal fun j ↦ (P j : ℂ)) :=
    hqc.isQuantumQuantumCorr_diagonal
  have hqq : IsQuantumQuantumCorr (permWSCAction (Fin 2)) 1 ρ :=
    isQuantumQuantumCorr_one_prod_pure (permWSCAction (Fin 2)) hφ
  have hne : ρ ≠ diagonal (fun j ↦ (P j : ℂ)) := by
    intro heq
    have hent := congrFun₂ heq (fun _ ↦ 0) (fun _ ↦ 1)
    have h01 : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
      have h0 := congrFun h 0
      simp at h0
    simp only [ρ, piKronecker_apply, pureVecDensity_apply, φ, RCLike.star_def,
      Complex.conj_ofReal, diagonal_apply_ne _ h01, Fin.prod_univ_two] at hent
    have hre := congrArg Complex.re hent
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.zero_re] at hre
    have hne0 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) *
        ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) ≠ 0 := by positivity
    exact hne0 hre
  exact ⟨P, ρ, hcl.isProbDist, hqq.isDensityMatrix, hcl, hqc, hqq_diag, hqq, hne,
    isClassicalCorr_zero P, isQuantumClassicalCorr_zero (permWSCAction (Fin 2)) P,
    isQuantumQuantumCorr_zero (permWSCAction (Fin 2)) ρ⟩

end Witnesses

end Matrix
