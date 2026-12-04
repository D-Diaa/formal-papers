/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.BipartiteWishartClt

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sparse Spiked Wigner and Spiked Sample Covariance Ensembles

This module develops textbook signal sets, population covariance and coloring matrices, generative
probability laws, signal-to-noise thresholds, and cosine-squared alignment loss for high-dimensional
sparse spiked Wigner and spiked sample covariance models:

1. **Sparse unit-sphere signal classes**: `PaperLib.Statistics.l0Norm`,
   `PaperLib.Statistics.kSparseUnitSphere`, `PaperLib.Statistics.kSparseUnitBall`,
   `PaperLib.Statistics.kSparseFlatUnitSphere`, and `PaperLib.Statistics.kBoundedSparseUnitSphere`.
2. **Rank-one spiked population covariance and coloring**: `PaperLib.Statistics.spikedCovariance`
   (`σ² I_d + θ u uᵀ`) and `PaperLib.Statistics.spikedColoring`, with symmetry, positive
   semidefiniteness, and square-root factorization `C * C = spikedCovariance σ² θ u`.
3. **Generative laws**: `PaperLib.Statistics.spikedWignerLaw` (`λ u uᵀ + W` with
   `W ~ unscaledGoeLaw d`) and `PaperLib.Statistics.spikedCovarianceMatrixLaw` (`n` i.i.d. rows
   from `N(0, I_d + θ u uᵀ)` via `matrixNormalMeasure`), proved equivalent both to the rank-one
   factor model `X + √θ g uᵀ` (`PaperLib.Statistics.spikedCovarianceMatrixLaw_eq_map_add_mul`)
   and to right-coloring (`PaperLib.Statistics.spikedCovarianceMatrixLaw_eq_map_spikedColoring`).
4. **Finite-sample SNR thresholds and cosine-squared alignment loss**:
   `PaperLib.Statistics.spikedWignerCompThresh`, `PaperLib.Statistics.spikedWignerStatThresh`,
   `PaperLib.Statistics.spikedCovCompThresh`, `PaperLib.Statistics.spikedCovStatThresh`, and
   `PaperLib.Statistics.cosineSqLoss`.

## Main definitions

* `PaperLib.Statistics.l0Norm`, `PaperLib.Statistics.kSparseUnitSphere`,
  `PaperLib.Statistics.kSparseUnitBall`, `PaperLib.Statistics.kSparseFlatUnitSphere`,
  `PaperLib.Statistics.kBoundedSparseUnitSphere`.
* `PaperLib.Statistics.spikedCovariance`, `PaperLib.Statistics.spikedColoring`.
* `PaperLib.Statistics.spikedWignerLaw`, `PaperLib.Statistics.spikedCovarianceMatrixLaw`.
* `PaperLib.Statistics.spikedWignerCompThresh`, `PaperLib.Statistics.spikedWignerStatThresh`,
  `PaperLib.Statistics.spikedCovCompThresh`, `PaperLib.Statistics.spikedCovStatThresh`,
  `PaperLib.Statistics.cosineSqLoss`.

## Main results

* `PaperLib.Statistics.kSparseFlatUnitSphere_subset_kSparseUnitSphere`,
  `PaperLib.Statistics.kSparseUnitSphere_subset_kSparseUnitBall`,
  `PaperLib.Statistics.kSparseFlatUnitSphere_subset_kBoundedSparseUnitSphere`,
  `PaperLib.Statistics.nonempty_kSparseFlatUnitSphere`: inclusions and non-emptiness of sparse
  signal classes.
* `PaperLib.Statistics.posSemidef_spikedCovariance`,
  `PaperLib.Statistics.spikedColoring_mul_self`: positive semidefiniteness and symmetric square
  root of rank-one spiked covariance matrices.
* `PaperLib.Statistics.spikedWignerLaw_map_conj_orthogonal`,
  `PaperLib.Statistics.spikedCovarianceMatrixLaw_eq_map_add_mul`,
  `PaperLib.Statistics.spikedCovarianceMatrixLaw_eq_map_spikedColoring`,
  `PaperLib.Statistics.map_row_spikedCovarianceMatrixLaw`: orthogonal equivariance, Gaussian factor
  representation, coloring representation, and row marginals.
* `PaperLib.Statistics.spikedCovCompThresh_mul_sqrt_eq`,
  `PaperLib.Statistics.spikedCovStatThresh_mul_sqrt_eq`,
  `PaperLib.Statistics.cosineSqLoss_nonneg_of_unit`: threshold scaling under `λ = θ √n` and
  Cauchy–Schwarz bounds for `cosineSqLoss`.

## References

* I. M. Johnstone, *On the distribution of the largest eigenvalue in principal components analysis*,
  Ann. Statist. **29** (2001), no. 2, 295–327.
* I. M. Johnstone and A. Y. Lu, *On consistency and sparsity for principal components analysis in
  high dimensions*, J. Amer. Statist. Assoc. **104** (2009), no. 486, 682–693.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge University Press, 2018.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace PaperLib.Statistics

/-! ### 1. Sparse Unit-Sphere Signal Classes -/

section SparseSpheres

/-- Support cardinality (`ℓ₀`-norm) of a finitely indexed real vector `v : ι → ℝ`. -/
def l0Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ v i ≠ 0).card

/-- The zero vector has `l0Norm` equal to `0`. -/
@[simp]
theorem l0Norm_zero {ι : Type*} [Fintype ι] : l0Norm (0 : ι → ℝ) = 0 := by
  classical
  simp [l0Norm]

/-- Negation preserves `l0Norm`. -/
@[simp]
theorem l0Norm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : l0Norm (-v) = l0Norm v := by
  classical
  simp [l0Norm]

/-- `l0Norm v` never exceeds `Fintype.card ι`. -/
theorem l0Norm_le_card {ι : Type*} [Fintype ι] (v : ι → ℝ) : l0Norm v ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- `l0Norm v = 0` if and only if `v = 0`. -/
theorem l0Norm_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} : l0Norm v = 0 ↔ v = 0 := by
  classical
  simp [l0Norm, Finset.filter_eq_empty_iff, funext_iff]

/-- Reindexing along an equivalence preserves `l0Norm`. -/
theorem l0Norm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ℝ) :
    l0Norm (v ∘ e) = l0Norm v := by
  classical
  unfold l0Norm
  refine Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ by simpa using hi)
    (fun i₁ _ i₂ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)

/-- Support-set characterization of `l0Norm`: if `{i | v i ≠ 0}` agrees pointwise with a decidable
predicate `p`, then `l0Norm v = (Finset.univ.filter p).card`. -/
theorem l0Norm_eq_card_of_forall_iff {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (p : ι → Prop) [DecidablePred p] (h : ∀ i, v i ≠ 0 ↔ p i) :
    l0Norm v = (Finset.univ.filter p).card := by
  classical
  unfold l0Norm
  congr 1
  ext i
  simp [h i]

/-- Unit vectors in `ℝ^d` with exact support size `k`. -/
def kSparseUnitSphere (d k : ℕ) : Set (Fin d → ℝ) :=
  {v | (∑ i, v i ^ 2 = 1) ∧ l0Norm v = k}

/-- Membership characterization of `kSparseUnitSphere`. -/
theorem mem_kSparseUnitSphere_iff {d k : ℕ} {v : Fin d → ℝ} :
    v ∈ kSparseUnitSphere d k ↔ (∑ i, v i ^ 2 = 1) ∧ l0Norm v = k :=
  Iff.rfl

/-- Unit vectors in `ℝ^d` with support size at most `k`. -/
def kSparseUnitBall (d k : ℕ) : Set (Fin d → ℝ) :=
  {v | (∑ i, v i ^ 2 = 1) ∧ l0Norm v ≤ k}

/-- Membership characterization of `kSparseUnitBall`. -/
theorem mem_kSparseUnitBall_iff {d k : ℕ} {v : Fin d → ℝ} :
    v ∈ kSparseUnitBall d k ↔ (∑ i, v i ^ 2 = 1) ∧ l0Norm v ≤ k :=
  Iff.rfl

/-- Flat `k`-sparse unit vectors in `ℝ^d`: unit `ℓ₂`-norm, `l0Norm v = k`, and every coordinate
lies in `{0, ±k⁻¹/²}`. -/
def kSparseFlatUnitSphere (d k : ℕ) : Set (Fin d → ℝ) :=
  {v | v ∈ kSparseUnitSphere d k ∧ ∀ i, v i = 0 ∨ |v i| = (Real.sqrt (k : ℝ))⁻¹}

/-- Membership characterization of `kSparseFlatUnitSphere`. -/
theorem mem_kSparseFlatUnitSphere_iff {d k : ℕ} {v : Fin d → ℝ} :
    v ∈ kSparseFlatUnitSphere d k ↔
      (∑ i, v i ^ 2 = 1) ∧ l0Norm v = k ∧ ∀ i, v i = 0 ∨ |v i| = (Real.sqrt (k : ℝ))⁻¹ := by
  simp [kSparseFlatUnitSphere, kSparseUnitSphere, and_assoc]

/-- Bounded-entry `k`-sparse unit vectors in `ℝ^d`: unit `ℓ₂`-norm, `l0Norm v = k`, and
`|v i| ≤ c * k⁻¹/²` for every coordinate `i`. -/
def kBoundedSparseUnitSphere (d k : ℕ) (c : ℝ) : Set (Fin d → ℝ) :=
  {v | v ∈ kSparseUnitSphere d k ∧ ∀ i, |v i| ≤ c * (Real.sqrt (k : ℝ))⁻¹}

/-- Membership characterization of `kBoundedSparseUnitSphere`. -/
theorem mem_kBoundedSparseUnitSphere_iff {d k : ℕ} {c : ℝ} {v : Fin d → ℝ} :
    v ∈ kBoundedSparseUnitSphere d k c ↔
      (∑ i, v i ^ 2 = 1) ∧ l0Norm v = k ∧ ∀ i, |v i| ≤ c * (Real.sqrt (k : ℝ))⁻¹ := by
  simp [kBoundedSparseUnitSphere, kSparseUnitSphere, and_assoc]

/-- Every flat `k`-sparse unit vector lies in `kSparseUnitSphere d k`. -/
theorem kSparseFlatUnitSphere_subset_kSparseUnitSphere (d k : ℕ) :
    kSparseFlatUnitSphere d k ⊆ kSparseUnitSphere d k :=
  fun _ hv ↦ hv.1

/-- Every exact `k`-sparse unit vector lies in `kSparseUnitBall d k`. -/
theorem kSparseUnitSphere_subset_kSparseUnitBall (d k : ℕ) :
    kSparseUnitSphere d k ⊆ kSparseUnitBall d k :=
  fun _ hv ↦ ⟨hv.1, hv.2.le⟩

/-- For `1 ≤ c`, every flat `k`-sparse unit vector lies in `kBoundedSparseUnitSphere d k c`. -/
theorem kSparseFlatUnitSphere_subset_kBoundedSparseUnitSphere (d k : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    kSparseFlatUnitSphere d k ⊆ kBoundedSparseUnitSphere d k c := by
  intro v hv
  refine ⟨hv.1, fun i ↦ ?_⟩
  rcases hv.2 i with h0 | hmag
  · rw [h0, abs_zero]
    positivity
  · rw [hmag]
    exact le_mul_of_one_le_left (by positivity) hc

/-- Every coordinate of a flat `k`-sparse unit vector satisfies `|v i| ≤ (Real.sqrt k)⁻¹`. -/
theorem abs_le_of_mem_kSparseFlatUnitSphere {d k : ℕ} {v : Fin d → ℝ}
    (hv : v ∈ kSparseFlatUnitSphere d k) (i : Fin d) :
    |v i| ≤ (Real.sqrt (k : ℝ))⁻¹ := by
  rcases hv.2 i with h0 | hmag
  · rw [h0, abs_zero]; positivity
  · rw [hmag]

/-- For `d < k`, `kSparseUnitSphere d k` is empty. -/
theorem kSparseUnitSphere_eq_empty_of_lt {d k : ℕ} (hdk : d < k) :
    kSparseUnitSphere d k = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ⟨_, hk⟩
  have hle : l0Norm v ≤ d := by simpa using l0Norm_le_card v
  omega

/-- For `k = 0`, `kSparseUnitSphere d 0` is empty. -/
theorem kSparseUnitSphere_zero_eq_empty (d : ℕ) : kSparseUnitSphere d 0 = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ⟨hsum, hk⟩
  have hv0 : v = 0 := l0Norm_eq_zero_iff.mp hk
  simp [hv0] at hsum

/-- Whenever `1 ≤ k` and `k ≤ d`, the flat `k`-sparse unit sphere is nonempty (witnessed by
setting the first `k` coordinates to `(Real.sqrt k)⁻¹` and the remaining coordinates to `0`). -/
theorem nonempty_kSparseFlatUnitSphere {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
    (kSparseFlatUnitSphere d k).Nonempty := by
  classical
  let v : Fin d → ℝ := fun i ↦ if (i : ℕ) < k then (Real.sqrt (k : ℝ))⁻¹ else 0
  have hbij : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k) =
      Finset.univ.map ⟨Fin.castLE hkd, Fin.castLE_injective hkd⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  have hcard : (Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k).card = k := by
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨v, ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · have hsum : ∑ i : Fin d, v i ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k),
          ((Real.sqrt (k : ℝ))⁻¹) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ (i : ℕ) < k)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ (i : ℕ) < k), v i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [v, (Finset.mem_filter.mp hi).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [v, (Finset.mem_filter.mp hi).2]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hk_pos.le, mul_inv_cancel₀ hk_pos.ne']
  · have hne : (Real.sqrt (k : ℝ))⁻¹ ≠ 0 := by positivity
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ v i ≠ 0) =
        Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k := by
      ext i; simp [v, hne]
    rw [l0Norm, hfilt, hcard]
  · dsimp only [v]
    split_ifs
    · right; exact abs_of_nonneg (by positivity)
    · left; rfl

end SparseSpheres

/-! ### 2. Rank-One Spiked Population Covariance and Symmetric Coloring Matrix -/

section SpikedCovariance

/-- Rank-one spiked population covariance matrix `σ² I_d + θ u uᵀ` on `ℝ^d`. -/
def spikedCovariance {d : ℕ} (σ_sq θ : ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  σ_sq • (1 : Matrix (Fin d) (Fin d) ℝ) + θ • Matrix.vecMulVec u u

/-- Entrywise formula for `spikedCovariance`. -/
@[simp]
theorem spikedCovariance_apply {d : ℕ} (σ_sq θ : ℝ) (u : Fin d → ℝ) (i j : Fin d) :
    spikedCovariance σ_sq θ u i j = (if i = j then σ_sq else 0) + θ * (u i * u j) := by
  simp [spikedCovariance, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- `spikedCovariance` with `θ = 0` reduces to `σ_sq • 1`. -/
@[simp]
theorem spikedCovariance_zero_snr {d : ℕ} (σ_sq : ℝ) (u : Fin d → ℝ) :
    spikedCovariance σ_sq 0 u = σ_sq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [spikedCovariance]

/-- `spikedCovariance` along `u = 0` reduces to `σ_sq • 1`. -/
@[simp]
theorem spikedCovariance_zero_vec {d : ℕ} (σ_sq θ : ℝ) :
    spikedCovariance σ_sq θ (0 : Fin d → ℝ) = σ_sq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [spikedCovariance]

/-- Every `spikedCovariance σ_sq θ u` is real symmetric (`IsHermitian`). -/
theorem isHermitian_spikedCovariance {d : ℕ} (σ_sq θ : ℝ) (u : Fin d → ℝ) :
    (spikedCovariance σ_sq θ u).IsHermitian := by
  ext i j
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [Matrix.conjTranspose_apply, h, h', mul_comm]

private lemma posSemidef_vecMulVec_self {d : ℕ} (u : Fin d → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have hsq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Matrix.vecMulVec u u i j) * xj) =
        (x.sum fun i xi ↦ xi * u i) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]
    exact sq_nonneg _

/-- For `0 ≤ σ_sq` and `0 ≤ θ`, `spikedCovariance σ_sq θ u` is positive semidefinite for any
`u : Fin d → ℝ`. -/
theorem posSemidef_spikedCovariance {d : ℕ} {σ_sq θ : ℝ} (hσ : 0 ≤ σ_sq) (hθ : 0 ≤ θ)
    (u : Fin d → ℝ) :
    (spikedCovariance σ_sq θ u).PosSemidef :=
  (Matrix.PosSemidef.one.smul hσ).add ((posSemidef_vecMulVec_self u).smul hθ)

/-- Symmetric square-root coloring matrix
`√σ² I_d + (√(σ² + θ) - √σ²) u uᵀ` associated with `spikedCovariance σ² θ u` for unit `u`. -/
def spikedColoring {d : ℕ} (σ_sq θ : ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt σ_sq • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (Real.sqrt (σ_sq + θ) - Real.sqrt σ_sq) • Matrix.vecMulVec u u

/-- Every `spikedColoring σ_sq θ u` is real symmetric (`IsHermitian`). -/
theorem isHermitian_spikedColoring {d : ℕ} (σ_sq θ : ℝ) (u : Fin d → ℝ) :
    (spikedColoring σ_sq θ u).IsHermitian := by
  ext i j
  by_cases h : j = i
  · subst h; simp [spikedColoring]
  · have h' : i ≠ j := Ne.symm h
    simp [spikedColoring, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, h, h', mul_comm]

/-- For unit `u` (`∑ i, u i ^ 2 = 1`), `0 ≤ σ_sq`, and `0 ≤ σ_sq + θ`, the square of
`spikedColoring σ_sq θ u` equals `spikedCovariance σ_sq θ u`. -/
theorem spikedColoring_mul_self {d : ℕ} {σ_sq θ : ℝ} (hσ : 0 ≤ σ_sq) (hσθ : 0 ≤ σ_sq + θ)
    {u : Fin d → ℝ} (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    spikedColoring σ_sq θ u * spikedColoring σ_sq θ u = spikedCovariance σ_sq θ u := by
  have hvv : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin d, u i * u k * (u k * u j)
        = (u i * u j) * ∑ k : Fin d, u k ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = u i * u j := by rw [hu, mul_one]
  let a : ℝ := Real.sqrt σ_sq
  let b : ℝ := Real.sqrt (σ_sq + θ) - Real.sqrt σ_sq
  change (a • (1 : Matrix (Fin d) (Fin d) ℝ) + b • Matrix.vecMulVec u u) *
    (a • (1 : Matrix (Fin d) (Fin d) ℝ) + b • Matrix.vecMulVec u u) = _
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hvv,
    smul_smul, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul, ← add_smul]
  have ha2 : a * a = σ_sq := Real.mul_self_sqrt hσ
  have hab : a * b + (b * a + b * b) = θ := by
    calc a * b + (b * a + b * b)
        = (a + b) * (a + b) - a * a := by ring
      _ = Real.sqrt (σ_sq + θ) * Real.sqrt (σ_sq + θ) - σ_sq := by
          dsimp only [a, b]; rw [add_sub_cancel, ha2]
      _ = (σ_sq + θ) - σ_sq := by rw [Real.mul_self_sqrt hσθ]
      _ = θ := by ring
  rw [ha2, hab, spikedCovariance]

end SpikedCovariance

/-! ### 3. Generative Laws: Spiked Wigner and Spiked Sample Covariance -/

section GenerativeLaws

private lemma measurable_spikedWigner_add {d : ℕ} (lam : ℝ) (u : Fin d → ℝ) :
    Measurable fun W : Matrix (Fin d) (Fin d) ℝ ↦ lam • Matrix.vecMulVec u u + W :=
  (continuous_const.add continuous_id).measurable

/-- The `d`-dimensional Spiked Wigner law: the distribution of `λ u uᵀ + W` where
`W ~ PaperLib.ProbabilityTheory.unscaledGoeLaw d`. -/
def spikedWignerLaw (d : ℕ) (lam : ℝ) (u : Fin d → ℝ) :
    Measure (Matrix (Fin d) (Fin d) ℝ) :=
  (unscaledGoeLaw d).map fun W ↦ lam • Matrix.vecMulVec u u + W

/-- Every `spikedWignerLaw d lam u` is a probability measure. -/
instance isProbabilityMeasure_spikedWignerLaw (d : ℕ) (lam : ℝ) (u : Fin d → ℝ) :
    IsProbabilityMeasure (spikedWignerLaw d lam u) := by
  rw [spikedWignerLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_spikedWigner_add lam u).aemeasurable).mpr inferInstance

/-- With zero SNR (`lam = 0`), `spikedWignerLaw d 0 u` reduces to `unscaledGoeLaw d`. -/
@[simp]
theorem spikedWignerLaw_zero_snr (d : ℕ) (u : Fin d → ℝ) :
    spikedWignerLaw d 0 u = unscaledGoeLaw d := by
  simp [spikedWignerLaw]

/-- Along the zero signal vector, `spikedWignerLaw d lam 0` reduces to `unscaledGoeLaw d`. -/
@[simp]
theorem spikedWignerLaw_zero_vec (d : ℕ) (lam : ℝ) :
    spikedWignerLaw d lam 0 = unscaledGoeLaw d := by
  simp [spikedWignerLaw]

/-- Sign flips `u ↦ -u` leave `spikedWignerLaw d lam u` invariant. -/
@[simp]
theorem spikedWignerLaw_neg_vec (d : ℕ) (lam : ℝ) (u : Fin d → ℝ) :
    spikedWignerLaw d lam (-u) = spikedWignerLaw d lam u := by
  simp [spikedWignerLaw, Matrix.vecMulVec_neg]

/-- `spikedWignerLaw d lam u` equals the pushforward of `ginibreReal d d` under
`G ↦ lam • vecMulVec u u + (G + Gᵀ) / √2`. -/
theorem spikedWignerLaw_eq_map_add_symmetrize (d : ℕ) (lam : ℝ) (u : Fin d → ℝ) :
    (ginibreReal d d).map
        (fun G ↦ lam • Matrix.vecMulVec u u + (Real.sqrt 2)⁻¹ • (G + Gᵀ)) =
      spikedWignerLaw d lam u := by
  have hsymm : Measurable fun G : Matrix (Fin d) (Fin d) ℝ ↦ (Real.sqrt 2)⁻¹ • (G + Gᵀ) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
      measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)
  rw [spikedWignerLaw, ← (hasLaw_symmetrize_ginibreReal d).map_eq,
    Measure.map_map (measurable_spikedWigner_add lam u) hsymm]
  rfl

/-- Symmetrizing `(lam / √2) u uᵀ + G` via `M ↦ (M + Mᵀ) / √2` for `G ~ ginibreReal d d` yields
`spikedWignerLaw d lam u`. -/
theorem spikedWignerLaw_eq_map_symmetrize_ginibreReal (d : ℕ) (lam : ℝ) (u : Fin d → ℝ) :
    (ginibreReal d d).map (fun G ↦ (Real.sqrt 2)⁻¹ •
        (((lam / Real.sqrt 2) • Matrix.vecMulVec u u + G) +
          ((lam / Real.sqrt 2) • Matrix.vecMulVec u u + G)ᵀ)) =
      spikedWignerLaw d lam u := by
  rw [← spikedWignerLaw_eq_map_add_symmetrize]
  congr 1
  funext G
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hne]
  have hs2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  linear_combination -lam * (u i * u j) * hs2'

/-- Every sample from `spikedWignerLaw d lam u` is almost surely real symmetric (`IsHermitian`). -/
theorem ae_isHermitian_spikedWignerLaw (d : ℕ) (lam : ℝ) (u : Fin d → ℝ) :
    ∀ᵐ Y ∂spikedWignerLaw d lam u, Y.IsHermitian := by
  have hS : MeasurableSet {Y : Matrix (Fin d) (Fin d) ℝ | Y.IsHermitian} := by
    have heq : {Y : Matrix (Fin d) (Fin d) ℝ | Y.IsHermitian} =
        ⋂ i : Fin d, ⋂ j : Fin d, {Y : Matrix (Fin d) (Fin d) ℝ | Y j i = Y i j} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact ⟨fun h i j ↦ by
          simpa [Matrix.transpose_apply] using
            congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) h,
        fun h ↦ Matrix.ext fun i j ↦ by simpa [Matrix.transpose_apply] using h i j⟩
    rw [heq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_eq_fun Matrix.measurable_apply Matrix.measurable_apply
  rw [spikedWignerLaw, ae_map_iff (measurable_spikedWigner_add lam u).aemeasurable hS]
  filter_upwards [ae_isHermitian_unscaledGoeLaw d] with W hW
  have hrank : (lam • Matrix.vecMulVec u u).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  exact hrank.add hW

/-- Conjugating `spikedWignerLaw d lam u` by an orthogonal matrix `Q` rotates the signal vector
to `Q *ᵥ u`. -/
theorem spikedWignerLaw_map_conj_orthogonal (d : ℕ) (lam : ℝ) (u : Fin d → ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (spikedWignerLaw d lam u).map (fun Y ↦ Q * Y * Qᵀ) = spikedWignerLaw d lam (Q *ᵥ u) := by
  have hmeas_conj : Measurable fun Y : Matrix (Fin d) (Fin d) ℝ ↦ Q * Y * Qᵀ :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hcomm : (fun Y : Matrix (Fin d) (Fin d) ℝ ↦ Q * Y * Qᵀ) ∘
      (fun W ↦ lam • Matrix.vecMulVec u u + W) =
      (fun W ↦ lam • Matrix.vecMulVec (Q *ᵥ u) (Q *ᵥ u) + W) ∘
      (fun W ↦ Q * W * Qᵀ) := by
    funext W
    simp only [Function.comp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul]
    calc lam * ∑ x, (∑ y, Q i y * (u y * u x)) * Q j x
        = ∑ x, ∑ y, lam * (Q i y * u y * (Q j x * u x)) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ y, ∑ x, lam * (Q i y * u y * (Q j x * u x)) := Finset.sum_comm
      _ = lam * ((∑ y, Q i y * u y) * (∑ x, Q j x * u x)) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [spikedWignerLaw, Measure.map_map hmeas_conj (measurable_spikedWigner_add lam u), hcomm,
    ← Measure.map_map (measurable_spikedWigner_add lam (Q *ᵥ u)) hmeas_conj,
    unscaledGoeLaw_map_conj_orthogonal hQ]
  rfl

/-- The `n × d` Spiked Covariance law: `n` i.i.d. rows from `N(0, I_d + θ u uᵀ)`, defined via
`TauCeti.Probability.matrixNormalMeasure` and `spikedCovariance 1 θ u`. -/
def spikedCovarianceMatrixLaw (n d : ℕ) (θ : ℝ) (u : Fin d → ℝ) :
    Measure (Matrix (Fin n) (Fin d) ℝ) :=
  matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) (spikedCovariance 1 θ u)

/-- Every `spikedCovarianceMatrixLaw n d θ u` is a probability measure. -/
instance isProbabilityMeasure_spikedCovarianceMatrixLaw (n d : ℕ) (θ : ℝ) (u : Fin d → ℝ) :
    IsProbabilityMeasure (spikedCovarianceMatrixLaw n d θ u) :=
  isProbabilityMeasure_matrixNormalMeasure _ _ _

/-- With zero SNR (`θ = 0`), `spikedCovarianceMatrixLaw n d 0 u` reduces to `ginibreReal n d`. -/
@[simp]
theorem spikedCovarianceMatrixLaw_zero_snr (n d : ℕ) (u : Fin d → ℝ) :
    spikedCovarianceMatrixLaw n d 0 u = ginibreReal n d := by
  simp [spikedCovarianceMatrixLaw, ginibreReal_def]

/-- Along the zero signal vector, `spikedCovarianceMatrixLaw n d θ 0` reduces to
`ginibreReal n d`. -/
@[simp]
theorem spikedCovarianceMatrixLaw_zero_vec (n d : ℕ) (θ : ℝ) :
    spikedCovarianceMatrixLaw n d θ 0 = ginibreReal n d := by
  simp [spikedCovarianceMatrixLaw, ginibreReal_def]

/-- Sign flips `u ↦ -u` leave `spikedCovarianceMatrixLaw n d θ u` invariant. -/
@[simp]
theorem spikedCovarianceMatrixLaw_neg_vec (n d : ℕ) (θ : ℝ) (u : Fin d → ℝ) :
    spikedCovarianceMatrixLaw n d θ (-u) = spikedCovarianceMatrixLaw n d θ u := by
  have hcov : spikedCovariance 1 θ (-u) = spikedCovariance 1 θ u := by
    ext i j; simp
  rw [spikedCovarianceMatrixLaw, spikedCovarianceMatrixLaw, hcov]

/-- **Generative representation `Z = X + √θ g uᵀ`**: for `0 ≤ θ` and any vector `u : Fin d → ℝ`,
`spikedCovarianceMatrixLaw n d θ u` equals the law of
`X + Real.sqrt θ • Matrix.of (fun i j ↦ g i * u j)` where `X ~ ginibreReal n d` and
`g ~ N(0, I_n)` are independent. -/
theorem spikedCovarianceMatrixLaw_eq_map_add_mul (n d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (u : Fin d → ℝ) :
    ((ginibreReal n d).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).map
        (fun p ↦ p.1 + Real.sqrt θ • Matrix.of fun i j ↦ p.2 i * u j) =
      spikedCovarianceMatrixLaw n d θ u := by
  let eIdx : (Fin n × Fin d) ⊕ Fin n ≃ Fin n × Fin (d + 1) :=
    { toFun := Sum.elim (fun p ↦ (p.1, Fin.castSucc p.2)) (fun i ↦ (i, Fin.last d))
      invFun := fun p ↦ Fin.lastCases (Sum.inr p.1) (fun j ↦ Sum.inl (p.1, j)) p.2
      left_inv := fun s ↦ by
        rcases s with ⟨i, j⟩ | i
        · simp [Fin.lastCases_castSucc]
        · simp [Fin.lastCases_last]
      right_inv := fun ⟨i, r⟩ ↦ by
        induction r using Fin.lastCases with
        | last => simp
        | cast j => simp }
  let splitMat : Matrix (Fin n) (Fin (d + 1)) ℝ → Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) :=
    fun W ↦ (Matrix.of fun i j ↦ W i (Fin.castSucc j), fun i ↦ W i (Fin.last d))
  have hsplit_meas : Measurable splitMat :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply).prodMk
      (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
  have h1 : MeasurePreserving
      (fun W : Matrix (Fin n) (Fin (d + 1)) ℝ ↦ fun p : Fin n × Fin (d + 1) ↦ W p.1 p.2)
      (ginibreReal n (d + 1))
      (Measure.pi fun _ : Fin n × Fin (d + 1) ↦ gaussianReal 0 1) := by
    have hflat_m : Measurable
        (fun W : Matrix (Fin n) (Fin (d + 1)) ℝ ↦ fun p : Fin n × Fin (d + 1) ↦ W p.1 p.2) :=
      measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
    have hunflat_m : Measurable
        (fun z : Fin n × Fin (d + 1) → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
    refine ⟨hflat_m, ?_⟩
    rw [ginibreReal_eq_map_pi n (d + 1), Measure.map_map hflat_m hunflat_m]
    have hid : ((fun W : Matrix (Fin n) (Fin (d + 1)) ℝ ↦ fun p : Fin n × Fin (d + 1) ↦ W p.1 p.2) ∘
        fun z : Fin n × Fin (d + 1) → ℝ ↦ Matrix.of fun i j ↦ z (i, j)) = id := by
      funext z; ext ⟨i, j⟩; rfl
    rw [hid, Measure.map_id]
  have h4_left : MeasurePreserving
      (fun z : Fin n × Fin d → ℝ ↦ Matrix.of fun i j ↦ z (i, j))
      (Measure.pi fun _ : Fin n × Fin d ↦ gaussianReal 0 1) (ginibreReal n d) :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j),
      (ginibreReal_eq_map_pi n d).symm⟩
  have hsplit_mp : MeasurePreserving splitMat (ginibreReal n (d + 1))
      ((ginibreReal n d).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := by
    have h2 := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin (d + 1) ↦ gaussianReal 0 1)
      eIdx).symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eIdx)
    have h3 := measurePreserving_sumPiEquivProdPi (X := fun _ : (Fin n × Fin d) ⊕ Fin n ↦ ℝ)
      (fun _ ↦ gaussianReal 0 1)
    have h4 := h4_left.prod
      (MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
    refine (h4.comp (h3.comp (h2.comp h1))).congr hsplit_meas (ae_of_all _ fun W ↦ ?_)
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun i ↦ ?_)
    · change W (eIdx (Sum.inl (i, j))).1 (eIdx (Sum.inl (i, j))).2 = W i (Fin.castSucc j)
      rfl
    · change W (eIdx (Sum.inr i)).1 (eIdx (Sum.inr i)).2 = W i (Fin.last d)
      rfl
  let B : Matrix (Fin (d + 1)) (Fin d) ℝ :=
    Matrix.of (Fin.lastCases (fun k ↦ Real.sqrt θ * u k) fun j k ↦ if j = k then 1 else 0)
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  have hlin : (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      p.1 + Real.sqrt θ • Matrix.of fun i j ↦ p.2 i * u j) ∘ splitMat =
      fun W : Matrix (Fin n) (Fin (d + 1)) ℝ ↦ Iₙ * W * B + (0 : Matrix (Fin n) (Fin d) ℝ) := by
    funext W
    ext i k
    simp only [Function.comp_def, splitMat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Iₙ, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, B,
      Fin.lastCases_castSucc, Fin.lastCases_last, Matrix.zero_apply, add_zero]
    have hdiag : ∑ x : Fin d, W i x.castSucc * (if x = k then (1 : ℝ) else 0) =
        W i k.castSucc := by
      simp
    rw [hdiag]
    ring
  have hBtB : Bᵀ * B = spikedCovariance 1 θ u := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply,
      Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
      spikedCovariance_apply]
    have hsum : ∑ x : Fin d, (if x = k then (1 : ℝ) else 0) * (if x = l then 1 else 0) =
        if k = l then 1 else 0 := by
      rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    rw [hsum]
    calc (if k = l then (1 : ℝ) else 0) + Real.sqrt θ * u k * (Real.sqrt θ * u l)
        = (if k = l then 1 else 0) + (Real.sqrt θ * Real.sqrt θ) * (u k * u l) := by ring
      _ = (if k = l then 1 else 0) + θ * (u k * u l) := by rw [Real.mul_self_sqrt hθ]
  have hmap_add : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      p.1 + Real.sqrt θ • Matrix.of fun i j ↦ p.2 i * u j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      exact (Matrix.measurable_apply.comp measurable_fst).add
        (measurable_const.mul (((measurable_pi_apply i).comp measurable_snd).mul measurable_const))
  have haff := map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin n) (Fin (d + 1)) ℝ)
    Matrix.PosSemidef.one Matrix.PosSemidef.one Iₙ B 0
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Iₙ, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one] at haff
  rw [← hsplit_mp.map_eq, Measure.map_map hmap_add hsplit_meas, hlin, ginibreReal_def]
  dsimp only [Iₙ]
  simp only [Matrix.one_mul, add_zero]
  rw [haff, hBtB, spikedCovarianceMatrixLaw]

/-- **Coloring representation**: for `-1 ≤ θ` (`0 ≤ 1 + θ`) and unit `u`,
`spikedCovarianceMatrixLaw n d θ u` equals the pushforward of `ginibreReal n d` under right
multiplication by `spikedColoring 1 θ u`. -/
theorem spikedCovarianceMatrixLaw_eq_map_spikedColoring (n d : ℕ) {θ : ℝ} (hθ : 0 ≤ 1 + θ)
    {u : Fin d → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    (ginibreReal n d).map (fun X ↦ X * spikedColoring 1 θ u) =
      spikedCovarianceMatrixLaw n d θ u := by
  let C : Matrix (Fin d) (Fin d) ℝ := spikedColoring 1 θ u
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  have hCtC : Cᵀ * C = spikedCovariance 1 θ u := by
    have hH := isHermitian_spikedColoring 1 θ u
    have hCeq : Cᵀ = C := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
    rw [hCeq, spikedColoring_mul_self zero_le_one hθ hu]
  have haff := map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin n) (Fin d) ℝ)
    Matrix.PosSemidef.one Matrix.PosSemidef.one Iₙ C 0
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Iₙ, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one] at haff
  rw [hCtC] at haff
  rw [ginibreReal_def, spikedCovarianceMatrixLaw, ← haff]

/-- Each row of `spikedCovarianceMatrixLaw n d θ u` (for `0 ≤ θ`) is distributed as
`multivariateGaussian 0 (spikedCovariance 1 θ u)`. -/
theorem map_row_spikedCovarianceMatrixLaw (n d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (u : Fin d → ℝ)
    (i : Fin n) :
    (spikedCovarianceMatrixLaw n d θ u).map (fun Z ↦ WithLp.toLp 2 (Z i)) =
      multivariateGaussian 0 (spikedCovariance 1 θ u) := by
  rw [spikedCovarianceMatrixLaw,
    map_row_matrixNormalMeasure 0 Matrix.PosSemidef.one
      (posSemidef_spikedCovariance zero_le_one hθ u) i]
  have hz : WithLp.toLp 2 ((0 : Matrix (Fin n) (Fin d) ℝ) i) = 0 := by ext j; simp
  rw [hz]
  simp

end GenerativeLaws

/-! ### 4. Finite-Sample SNR Thresholds and Cosine-Squared Alignment Loss -/

section ThresholdsAndLoss

/-- Computational SNR threshold `λ_comp(d, k) = min {k, √d}` for the sparse spiked Wigner model. -/
def spikedWignerCompThresh (d k : ℕ) : ℝ :=
  min (k : ℝ) (Real.sqrt (d : ℝ))

/-- Statistical SNR threshold `λ_stat(k) = √k` for the sparse spiked Wigner model. -/
def spikedWignerStatThresh (k : ℕ) : ℝ :=
  Real.sqrt (k : ℝ)

/-- Computational SNR threshold `θ_comp(d, k, n) = min {k / √n, √(d / n)}` for the sparse spiked
sample covariance model. -/
def spikedCovCompThresh (d k n : ℕ) : ℝ :=
  min ((k : ℝ) / Real.sqrt (n : ℝ)) (Real.sqrt ((d : ℝ) / (n : ℝ)))

/-- Statistical SNR threshold `θ_stat(k, n) = √(k / n)` for the sparse spiked sample covariance
model. -/
def spikedCovStatThresh (k n : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) / (n : ℝ))

/-- First-branch upper bound `spikedWignerCompThresh d k ≤ k`. -/
theorem spikedWignerCompThresh_le_cast (d k : ℕ) :
    spikedWignerCompThresh d k ≤ (k : ℝ) :=
  min_le_left _ _

/-- Second-branch upper bound `spikedWignerCompThresh d k ≤ √d`. -/
theorem spikedWignerCompThresh_le_sqrt (d k : ℕ) :
    spikedWignerCompThresh d k ≤ Real.sqrt (d : ℝ) :=
  min_le_right _ _

/-- Lower-bound characterization `x ≤ spikedWignerCompThresh d k ↔ x ≤ k ∧ x ≤ √d`. -/
theorem le_spikedWignerCompThresh_iff {x : ℝ} {d k : ℕ} :
    x ≤ spikedWignerCompThresh d k ↔ x ≤ (k : ℝ) ∧ x ≤ Real.sqrt (d : ℝ) :=
  le_min_iff

/-- Strict lower-bound characterization `x < spikedWignerCompThresh d k ↔ x < k ∧ x < √d`. -/
theorem lt_spikedWignerCompThresh_iff {x : ℝ} {d k : ℕ} :
    x < spikedWignerCompThresh d k ↔ x < (k : ℝ) ∧ x < Real.sqrt (d : ℝ) :=
  lt_min_iff

/-- First-branch upper bound `spikedCovCompThresh d k n ≤ k / √n`. -/
theorem spikedCovCompThresh_le_div_sqrt (d k n : ℕ) :
    spikedCovCompThresh d k n ≤ (k : ℝ) / Real.sqrt (n : ℝ) :=
  min_le_left _ _

/-- Second-branch upper bound `spikedCovCompThresh d k n ≤ √(d / n)`. -/
theorem spikedCovCompThresh_le_sqrt_div (d k n : ℕ) :
    spikedCovCompThresh d k n ≤ Real.sqrt ((d : ℝ) / (n : ℝ)) :=
  min_le_right _ _

/-- Lower-bound characterization `x ≤ spikedCovCompThresh d k n ↔ x ≤ k / √n ∧ x ≤ √(d / n)`. -/
theorem le_spikedCovCompThresh_iff {x : ℝ} {d k n : ℕ} :
    x ≤ spikedCovCompThresh d k n ↔
      x ≤ (k : ℝ) / Real.sqrt (n : ℝ) ∧ x ≤ Real.sqrt ((d : ℝ) / (n : ℝ)) :=
  le_min_iff

/-- Strict lower-bound characterization
`x < spikedCovCompThresh d k n ↔ x < k / √n ∧ x < √(d / n)`. -/
theorem lt_spikedCovCompThresh_iff {x : ℝ} {d k n : ℕ} :
    x < spikedCovCompThresh d k n ↔
      x < (k : ℝ) / Real.sqrt (n : ℝ) ∧ x < Real.sqrt ((d : ℝ) / (n : ℝ)) :=
  lt_min_iff

/-- Nonnegativity of `spikedWignerStatThresh`. -/
theorem spikedWignerStatThresh_nonneg (k : ℕ) :
    0 ≤ spikedWignerStatThresh k :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `spikedCovStatThresh`. -/
theorem spikedCovStatThresh_nonneg (k n : ℕ) :
    0 ≤ spikedCovStatThresh k n :=
  Real.sqrt_nonneg _

/-- Squared statistical threshold `(spikedCovStatThresh k n) ^ 2 = k / n`. -/
theorem spikedCovStatThresh_sq (k n : ℕ) :
    spikedCovStatThresh k n ^ 2 = (k : ℝ) / (n : ℝ) :=
  Real.sq_sqrt (by positivity)

/-- Under `λ = θ √n`, the spiked covariance computational threshold scales to the spiked Wigner
computational threshold whenever `1 ≤ n`. -/
theorem spikedCovCompThresh_mul_sqrt_eq (d k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    spikedCovCompThresh d k n * Real.sqrt (n : ℝ) = spikedWignerCompThresh d k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [spikedCovCompThresh, spikedWignerCompThresh, min_mul_of_nonneg _ _ hsq_pos.le,
    div_mul_cancel₀ _ hsq_pos.ne', ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn_pos.ne']

/-- Under `λ = θ √n`, the spiked covariance statistical threshold scales to the spiked Wigner
statistical threshold whenever `1 ≤ n`. -/
theorem spikedCovStatThresh_mul_sqrt_eq (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    spikedCovStatThresh k n * Real.sqrt (n : ℝ) = spikedWignerStatThresh k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [spikedCovStatThresh, spikedWignerStatThresh, ← Real.sqrt_mul (by positivity),
    div_mul_cancel₀ _ hn_pos.ne']

/-- Cosine-squared alignment loss `1 - ⟨u, v⟩² = 1 - (∑ i, u i * v i) ^ 2` on `Fin d → ℝ`. -/
def cosineSqLoss {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  1 - (∑ i : Fin d, u i * v i) ^ 2

/-- Congruence for `cosineSqLoss` across index dimensions whenever inner products agree. -/
theorem cosineSqLoss_eq_of_sum_mul_eq {d₁ d₂ : ℕ} {u₁ v₁ : Fin d₁ → ℝ} {u₂ v₂ : Fin d₂ → ℝ}
    (h : ∑ i, u₁ i * v₁ i = ∑ j, u₂ j * v₂ j) :
    cosineSqLoss u₁ v₁ = cosineSqLoss u₂ v₂ := by
  simp only [cosineSqLoss, h]

/-- Symmetry of `cosineSqLoss`. -/
theorem cosineSqLoss_comm {d : ℕ} (u v : Fin d → ℝ) :
    cosineSqLoss u v = cosineSqLoss v u := by
  simp only [cosineSqLoss, mul_comm]

/-- Sign-flip invariance of `cosineSqLoss` in both arguments. -/
@[simp]
theorem cosineSqLoss_neg_left {d : ℕ} (u v : Fin d → ℝ) :
    cosineSqLoss (-u) v = cosineSqLoss u v := by
  simp [cosineSqLoss]

/-- Sign-flip invariance of `cosineSqLoss` in the right argument. -/
@[simp]
theorem cosineSqLoss_neg_right {d : ℕ} (u v : Fin d → ℝ) :
    cosineSqLoss u (-v) = cosineSqLoss u v := by
  simp [cosineSqLoss]

/-- Upper bound `cosineSqLoss u v ≤ 1` for all `u, v : Fin d → ℝ`. -/
theorem cosineSqLoss_le_one {d : ℕ} (u v : Fin d → ℝ) :
    cosineSqLoss u v ≤ 1 := by
  rw [cosineSqLoss]
  linarith [sq_nonneg (∑ i : Fin d, u i * v i)]

/-- On unit vectors (`∑ i, u i ^ 2 = 1` and `∑ i, v i ^ 2 = 1`), `0 ≤ cosineSqLoss u v` by the
Cauchy–Schwarz inequality. -/
theorem cosineSqLoss_nonneg_of_unit {d : ℕ} {u v : Fin d → ℝ}
    (hu : ∑ i : Fin d, u i ^ 2 = 1) (hv : ∑ i : Fin d, v i ^ 2 = 1) :
    0 ≤ cosineSqLoss u v := by
  have hcs : (∑ i : Fin d, u i * v i) ^ 2 ≤
      (∑ i : Fin d, u i ^ 2) * ∑ i : Fin d, v i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu, hv, one_mul] at hcs
  rw [cosineSqLoss]
  linarith

/-- Orthogonal vectors (`∑ i, u i * v i = 0`) have maximal `cosineSqLoss u v = 1`. -/
theorem cosineSqLoss_eq_one_of_dot_eq_zero {d : ℕ} {u v : Fin d → ℝ}
    (h : ∑ i : Fin d, u i * v i = 0) :
    cosineSqLoss u v = 1 := by
  simp [cosineSqLoss, h]

/-- Collinear unit vectors (`(∑ i, u i * v i) ^ 2 = 1`) have `cosineSqLoss u v = 0`. -/
theorem cosineSqLoss_eq_zero_of_dot_sq_eq_one {d : ℕ} {u v : Fin d → ℝ}
    (h : (∑ i : Fin d, u i * v i) ^ 2 = 1) :
    cosineSqLoss u v = 0 := by
  simp [cosineSqLoss, h]

/-- Any unit vector has zero alignment loss with itself. -/
theorem cosineSqLoss_self_of_unit {d : ℕ} {u : Fin d → ℝ} (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    cosineSqLoss u u = 0 := by
  apply cosineSqLoss_eq_zero_of_dot_sq_eq_one
  simp_rw [← sq]
  rw [hu, one_pow]

/-- `cosineSqLoss u` is Borel measurable in its second argument. -/
@[fun_prop]
theorem measurable_cosineSqLoss {d : ℕ} (u : Fin d → ℝ) :
    Measurable (cosineSqLoss u) :=
  measurable_const.sub
    ((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)).pow_const 2)

end ThresholdsAndLoss

end PaperLib.Statistics
