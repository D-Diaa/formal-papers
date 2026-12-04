module

public import PaperLib.NumberTheory.FlatExponentialSum.ComplexRIP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flat Restricted Isometry Property and Dyadic-Shell Lifting to Full RIP

This module formalizes the Flat Restricted Isometry Property (`Matrix.IsFlatRestrictedIsometry`)
and the uniform disjoint flat-vector bound (`Matrix.IsUniformDisjointFlatBounded`), proving that
controlling inner products solely between disjoint `{0, 1}`-valued column sums of support size at
most `k` suffices (for `k ≥ 2 ^ 10`) to certify the full Complex Restricted Isometry Property of
order `2 * s * k` with logarithmic overhead `44 * s * δ * log k` (and `44 * s * √δ * log k` under
mutual coherence `μ ≤ 1 / k`).

The lifting proceeds through four stages:
1. Multilinear convex-combination reduction from `[0, 1]`-valued weights to `{0, 1}` indicator
   subsets on disjoint supports `J₁, J₂` of size at most `k`.
2. Finite dyadic shell decomposition (`t = ⌊3 + log k / (2 log 2)⌋₊` shells plus one small-entry
   bucket) and Cauchy–Schwarz, giving `(11 / 2) * δ * log k * ‖x‖_2 * ‖y‖_2` for nonnegative
   vectors on disjoint supports of size at most `k`.
3. Four-quadrant real/imaginary sign splitting and `s`-block support partitioning, giving
   `22 * s * δ * log k * ‖x‖_2 * ‖y‖_2` for arbitrary complex vectors on disjoint supports of size
   at most `s * k`.
4. Symmetrized balanced-halves averaging over `powersetCard (s * k)` (with isometric identity-block
   extension when `Fintype.card n < 2 * s * k`), yielding `44 * s * δ * log k`.

## Main declarations

- `Matrix.IsFlatRestrictedIsometry`, `Matrix.isFlatRestrictedIsometry_def`: Flat-RIP predicate
  requiring unit-norm columns and `‖⟨∑_{J₁} u_j, ∑_{J₂} u_j⟩‖ ≤ δ √(|J₁| |J₂|)` on disjoint sets
  of size `≤ k`.
- `Matrix.IsUniformDisjointFlatBounded`, `Matrix.isUniformDisjointFlatBounded_def`: uniform
  disjoint flat inner-product bound `‖⟨∑_{J₁} u_j, ∑_{J₂} u_j⟩‖ ≤ δ k`.
- `Matrix.IsFlatRestrictedIsometry.norm_cvecInner_disjoint_le`: bilinear disjoint-support bound
  `22 * s * δ * log k * ‖x‖_2 * ‖y‖_2` on supports of size `≤ s * k`.
- `Matrix.IsFlatRestrictedIsometry.isComplexRestrictedIsometry`: Flat-RIP of order `k ≥ 2 ^ 10`
  and constant `δ` implies Complex RIP of order `2 * s * k` with constant `44 * s * δ * log k`.
- `Matrix.isFlatRestrictedIsometry_of_coherence_and_uniform`: coherence `μ ≤ 1 / k` plus uniform
  disjoint flat bound `δ k` implies Flat-RIP with constant `√δ`.
- `Matrix.isComplexRestrictedIsometry_of_coherence_and_flat`: coherence `μ ≤ 1 / k` plus uniform
  disjoint flat bound `δ k` (`k ≥ 2 ^ 10`, `s ≥ 1`) implies Complex RIP of order `2 * s * k` with
  constant `44 * s * √δ * log k`.
- `Matrix.flatRIP_witness_identity`: concrete nontrivial witness at `k = 2 ^ 10`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Flat-RIP definitions and `[0, 1]` cube convexity reduction -/

section DefinitionsAndCube

/-- Flat Restricted Isometry Property of order `k` and constant `δ`: `0 ≤ δ`, every column of `Φ`
has unit $\ell_2$ norm, and for all disjoint subsets `J₁, J₂ ⊆ n` of size at most `k`,
`‖⟨∑_{j ∈ J₁} u_j, ∑_{j ∈ J₂} u_j⟩‖ ≤ δ √(|J₁| |J₂|)`. -/
def IsFlatRestrictedIsometry {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℂ) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ Φ.IsUnitNormCols ∧
    ∀ J₁ J₂ : Finset n, Disjoint J₁ J₂ → J₁.card ≤ k → J₂.card ≤ k →
      ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖ ≤
        δ * Real.sqrt ((J₁.card : ℝ) * (J₂.card : ℝ))

/-- Definitional unfolding of `Matrix.IsFlatRestrictedIsometry`. -/
lemma isFlatRestrictedIsometry_def {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℂ) (k : ℕ) (δ : ℝ) :
    IsFlatRestrictedIsometry Φ k δ =
      (0 ≤ δ ∧ Φ.IsUnitNormCols ∧
        ∀ J₁ J₂ : Finset n, Disjoint J₁ J₂ → J₁.card ≤ k → J₂.card ≤ k →
          ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖ ≤
            δ * Real.sqrt ((J₁.card : ℝ) * (J₂.card : ℝ))) := rfl

/-- Uniform disjoint flat-vector bound `‖⟨∑_{j ∈ J₁} u_j, ∑_{j ∈ J₂} u_j⟩‖ ≤ δ k` for disjoint
subsets `J₁, J₂` of size at most `k`. -/
def IsUniformDisjointFlatBounded {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℂ) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ J₁ J₂ : Finset n, Disjoint J₁ J₂ → J₁.card ≤ k → J₂.card ≤ k →
    ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖ ≤ δ * (k : ℝ)

/-- Definitional unfolding of `Matrix.IsUniformDisjointFlatBounded`. -/
lemma isUniformDisjointFlatBounded_def {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℂ) (k : ℕ) (δ : ℝ) :
    IsUniformDisjointFlatBounded Φ k δ =
      (0 ≤ δ ∧ ∀ J₁ J₂ : Finset n, Disjoint J₁ J₂ → J₁.card ≤ k → J₂.card ≤ k →
        ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖ ≤ δ * (k : ℝ)) := rfl

/-- Order-zero characterization of `Matrix.IsUniformDisjointFlatBounded`. -/
@[simp] theorem isUniformDisjointFlatBounded_zero_iff {m n : Type*} [Fintype m]
    (Φ : Matrix m n ℂ) (δ : ℝ) :
    Φ.IsUniformDisjointFlatBounded 0 δ ↔ 0 ≤ δ := by
  rw [isUniformDisjointFlatBounded_def]
  refine ⟨And.left, fun hδ ↦ ⟨hδ, fun J₁ J₂ _ hJ₁ hJ₂ ↦ ?_⟩⟩
  rw [Nat.le_zero, Finset.card_eq_zero] at hJ₁ hJ₂
  subst hJ₁ hJ₂
  simp [cvecInner_def]

private lemma norm_add_sum_mul_le_of_subset {ι : Type*} (J : Finset ι) (w : ι → ℂ)
    (c₀ : ℂ) {M : ℝ} (hsub : ∀ S ⊆ J, ‖c₀ + ∑ j ∈ S, w j‖ ≤ M)
    (x : ι → ℝ) (hx : ∀ j ∈ J, 0 ≤ x j ∧ x j ≤ 1) :
    ‖c₀ + ∑ j ∈ J, (x j : ℂ) * w j‖ ≤ M := by
  classical
  induction J using Finset.induction_on generalizing c₀ with
  | empty =>
    simpa using hsub ∅ (Finset.Subset.refl ∅)
  | insert a s ha ih =>
    have h0 : ‖c₀ + ∑ j ∈ s, (x j : ℂ) * w j‖ ≤ M :=
      ih c₀ (fun S hS ↦ hsub S (hS.trans (Finset.subset_insert a s)))
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
    have h1 : ‖(c₀ + w a) + ∑ j ∈ s, (x j : ℂ) * w j‖ ≤ M :=
      ih (c₀ + w a) (fun S hS ↦ by
        rw [add_assoc, ← Finset.sum_insert (fun h ↦ ha (hS h))]
        exact hsub (insert a S) (Finset.insert_subset_insert a hS))
        (fun j hj ↦ hx j (Finset.mem_insert_of_mem hj))
    obtain ⟨hxa0, hxa1⟩ := hx a (Finset.mem_insert_self a s)
    have hconv : c₀ + ∑ j ∈ insert a s, (x j : ℂ) * w j =
        ((1 - x a : ℝ) : ℂ) * (c₀ + ∑ j ∈ s, (x j : ℂ) * w j) +
          (x a : ℂ) * ((c₀ + w a) + ∑ j ∈ s, (x j : ℂ) * w j) := by
      rw [Finset.sum_insert ha]
      push_cast
      ring
    rw [hconv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hxa0]
    nlinarith

private lemma norm_cvecInner_unitCube_le {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} (hΦ : Φ.IsFlatRestrictedIsometry k δ)
    {J₁ J₂ : Finset n} (hdisj : Disjoint J₁ J₂) (hJ₁ : J₁.card ≤ k) (hJ₂ : J₂.card ≤ k)
    (x y : n → ℝ) (hx : ∀ j ∈ J₁, 0 ≤ x j ∧ x j ≤ 1)
    (hy : ∀ j ∈ J₂, 0 ≤ y j ∧ y j ≤ 1) :
    ‖cvecInner (∑ j ∈ J₁, (x j : ℂ) • fun i ↦ Φ i j)
        (∑ j ∈ J₂, (y j : ℂ) • fun i ↦ Φ i j)‖ ≤
      δ * Real.sqrt ((J₁.card : ℝ) * (J₂.card : ℝ)) := by
  set M : ℝ := δ * Real.sqrt ((J₁.card : ℝ) * (J₂.card : ℝ))
  set v₂ : m → ℂ := ∑ j ∈ J₂, (y j : ℂ) • fun i ↦ Φ i j
  have hrew₁ : cvecInner (∑ j ∈ J₁, (x j : ℂ) • fun i ↦ Φ i j) v₂ =
      0 + ∑ j ∈ J₁, (x j : ℂ) * cvecInner (fun i ↦ Φ i j) v₂ := by
    rw [zero_add, cvecInner_sum_left]
    exact Finset.sum_congr rfl fun j _ ↦ cvecInner_smul_left (x j : ℂ) _ _
  rw [hrew₁]
  refine norm_add_sum_mul_le_of_subset J₁ _ 0 (fun S₁ hS₁ ↦ ?_) x hx
  rw [zero_add, ← cvecInner_sum_left, norm_cvecInner_comm]
  set u₁ : m → ℂ := ∑ j ∈ S₁, fun i ↦ Φ i j
  have hrew₂ : cvecInner v₂ u₁ =
      0 + ∑ j ∈ J₂, (y j : ℂ) * cvecInner (fun i ↦ Φ i j) u₁ := by
    rw [zero_add, cvecInner_sum_left]
    exact Finset.sum_congr rfl fun j _ ↦ cvecInner_smul_left (y j : ℂ) _ _
  rw [hrew₂]
  refine norm_add_sum_mul_le_of_subset J₂ _ 0 (fun S₂ hS₂ ↦ ?_) y hy
  rw [zero_add, ← cvecInner_sum_left, norm_cvecInner_comm]
  have hdS : Disjoint S₁ S₂ := Disjoint.mono hS₁ hS₂ hdisj
  have hc1 : S₁.card ≤ J₁.card := Finset.card_le_card hS₁
  have hc2 : S₂.card ≤ J₂.card := Finset.card_le_card hS₂
  refine (hΦ.2.2 S₁ S₂ hdS (hc1.trans hJ₁) (hc2.trans hJ₂)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hΦ.1
  exact mul_le_mul (by exact_mod_cast hc1) (by exact_mod_cast hc2)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end DefinitionsAndCube

/-! ### 2. Finite dyadic shell lifting on nonnegative vectors -/

section DyadicShells

private noncomputable def dyadicShell {n : Type*} (t : ℕ) (J : Finset n)
    (x : n → ℝ) (ν : ℕ) : Finset n := by
  classical
  exact if ν < t then
    J.filter fun j ↦ (1 : ℝ) / (2 : ℝ) ^ (ν + 1) < x j ∧ x j ≤ (1 : ℝ) / (2 : ℝ) ^ ν
  else
    J.filter fun j ↦ x j ≤ (1 : ℝ) / (2 : ℝ) ^ t

private noncomputable def dyadicScale (t ν : ℕ) : ℝ :=
  if ν < t then (1 : ℝ) / (2 : ℝ) ^ ν else (1 : ℝ) / (2 : ℝ) ^ t

private lemma dyadicScale_pos (t ν : ℕ) : 0 < dyadicScale t ν := by
  unfold dyadicScale
  split_ifs <;> positivity

private lemma dyadicShell_disjoint {n : Type*} (t : ℕ) (J : Finset n) (x : n → ℝ)
    {ν₁ ν₂ : ℕ} (h1 : ν₁ ∈ Finset.range (t + 1)) (h2 : ν₂ ∈ Finset.range (t + 1))
    (hne : ν₁ ≠ ν₂) :
    Disjoint (dyadicShell t J x ν₁) (dyadicShell t J x ν₂) := by
  classical
  rw [Finset.mem_range] at h1 h2
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  unfold dyadicShell at hj1 hj2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hν1 : ν₁ < t := by omega
    simp only [hν1, ↓reduceIte, Finset.mem_filter] at hj1
    by_cases hν2 : ν₂ < t
    · simp only [hν2, ↓reduceIte, Finset.mem_filter] at hj2
      have hpow : (1 : ℝ) / (2 : ℝ) ^ ν₂ ≤ (1 : ℝ) / (2 : ℝ) ^ (ν₁ + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · simp only [hν2, ↓reduceIte, Finset.mem_filter] at hj2
      have hpow : (1 : ℝ) / (2 : ℝ) ^ t ≤ (1 : ℝ) / (2 : ℝ) ^ (ν₁ + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  · have hν2 : ν₂ < t := by omega
    simp only [hν2, ↓reduceIte, Finset.mem_filter] at hj2
    by_cases hν1 : ν₁ < t
    · simp only [hν1, ↓reduceIte, Finset.mem_filter] at hj1
      have hpow : (1 : ℝ) / (2 : ℝ) ^ ν₁ ≤ (1 : ℝ) / (2 : ℝ) ^ (ν₂ + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · simp only [hν1, ↓reduceIte, Finset.mem_filter] at hj1
      have hpow : (1 : ℝ) / (2 : ℝ) ^ t ≤ (1 : ℝ) / (2 : ℝ) ^ (ν₂ + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith

private lemma exists_mem_dyadicShell {n : Type*} (t : ℕ) {J : Finset n} {x : n → ℝ}
    {j : n} (hj : j ∈ J) (hx1 : x j ≤ 1) :
    ∃ ν ∈ Finset.range (t + 1), j ∈ dyadicShell t J x ν := by
  classical
  induction t with
  | zero =>
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp [dyadicShell, hj, hx1]
  | succ m ih =>
    by_cases hsmall : x j ≤ (1 : ℝ) / (2 : ℝ) ^ (m + 1)
    · refine ⟨m + 1, Finset.mem_range.mpr (by omega), ?_⟩
      unfold dyadicShell
      have hnot : ¬ (m + 1 < m + 1) := lt_irrefl _
      simp only [hnot, ↓reduceIte, Finset.mem_filter]
      exact ⟨hj, hsmall⟩
    · push Not at hsmall
      obtain ⟨ν, hν_mem, hν⟩ := ih
      rw [Finset.mem_range] at hν_mem
      by_cases hνm : ν < m
      · refine ⟨ν, Finset.mem_range.mpr (by omega), ?_⟩
        have hlt : ν < m + 1 := by omega
        unfold dyadicShell at hν ⊢
        simp only [hνm, hlt, ↓reduceIte] at hν ⊢
        exact hν
      · have hνeq : ν = m := by omega
        have hnot : ¬ (ν < m) := hνm
        have hlt : m < m + 1 := Nat.lt_succ_self m
        unfold dyadicShell at hν
        simp only [hnot, ↓reduceIte, Finset.mem_filter] at hν
        refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
        unfold dyadicShell
        simp only [hlt, ↓reduceIte, Finset.mem_filter]
        exact ⟨hj, hsmall, hν.2⟩

private lemma biUnion_dyadicShell {n : Type*} [DecidableEq n] (t : ℕ) (J : Finset n)
    (x : n → ℝ) (hx1 : ∀ j ∈ J, x j ≤ 1) :
    (Finset.range (t + 1)).biUnion (dyadicShell t J x) = J := by
  ext j
  simp only [Finset.mem_biUnion]
  refine ⟨fun ⟨ν, _, hj⟩ ↦ ?_, fun hj ↦ exists_mem_dyadicShell t hj (hx1 j hj)⟩
  unfold dyadicShell at hj
  split_ifs at hj <;> exact (Finset.mem_filter.mp hj).1

private lemma dyadic_weight_sum_le {n : Type*} (J : Finset n) {k : ℕ}
    (hk : 2 ^ 10 ≤ k) (hJ : J.card ≤ k) (x : n → ℝ)
    (hsq : ∑ j ∈ J, x j ^ 2 ≤ 1) :
    let t : ℕ := ⌊3 + Real.log (k : ℝ) / (2 * Real.log 2)⌋₊
    (∑ ν ∈ Finset.range (t + 1),
        dyadicScale t ν * Real.sqrt ((dyadicShell t J x ν).card : ℝ)) ≤
      2 * (Real.sqrt (t : ℝ) + 1 / 4) := by
  classical
  intro t
  rw [Finset.sum_range_succ]
  have hmain : (∑ ν ∈ Finset.range t,
        dyadicScale t ν * Real.sqrt ((dyadicShell t J x ν).card : ℝ)) ≤
      2 * Real.sqrt (t : ℝ) := by
    have hrew : (∑ ν ∈ Finset.range t,
          dyadicScale t ν * Real.sqrt ((dyadicShell t J x ν).card : ℝ)) =
        2 * ∑ ν ∈ Finset.range t,
          1 * (((1 : ℝ) / (2 : ℝ) ^ (ν + 1)) *
            Real.sqrt ((dyadicShell t J x ν).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [Finset.mem_range] at hν
      unfold dyadicScale
      simp only [hν, ↓reduceIte, pow_succ]
      ring
    rw [hrew]
    have hsum_sq : (∑ ν ∈ Finset.range t,
          (((1 : ℝ) / (2 : ℝ) ^ (ν + 1)) *
            Real.sqrt ((dyadicShell t J x ν).card : ℝ)) ^ 2) ≤ 1 := by
      have h1 : (∑ ν ∈ Finset.range t,
            (((1 : ℝ) / (2 : ℝ) ^ (ν + 1)) *
              Real.sqrt ((dyadicShell t J x ν).card : ℝ)) ^ 2) ≤
          ∑ ν ∈ Finset.range t, ∑ j ∈ dyadicShell t J x ν, x j ^ 2 := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [Finset.mem_range] at hν
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm, ← nsmul_eq_mul,
          ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        unfold dyadicShell at hj
        simp only [hν, ↓reduceIte, Finset.mem_filter] at hj
        exact pow_le_pow_left₀ (by positivity) hj.2.1.le 2
      have hdisj : (Finset.range t : Set ℕ).PairwiseDisjoint (dyadicShell t J x) := by
        intro ν₁ h1 ν₂ h2 hne
        exact dyadicShell_disjoint t J x
          (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp h1) (Nat.lt_succ_self t)))
          (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp h2) (Nat.lt_succ_self t))) hne
      have hsub : (Finset.range t).biUnion (dyadicShell t J x) ⊆ J := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨ν, hν, hjν⟩
        rw [Finset.mem_range] at hν
        unfold dyadicShell at hjν
        simp only [hν, ↓reduceIte] at hjν
        exact (Finset.mem_filter.mp hjν).1
      refine h1.trans ?_
      rw [← Finset.sum_biUnion hdisj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ sq_nonneg (x j)).trans hsq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t) (fun _ ↦ (1 : ℝ))
      (fun ν ↦ ((1 : ℝ) / (2 : ℝ) ^ (ν + 1)) * Real.sqrt ((dyadicShell t J x ν).card : ℝ))
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hbound_sq : (∑ ν ∈ Finset.range t,
        1 * (((1 : ℝ) / (2 : ℝ) ^ (ν + 1)) *
          Real.sqrt ((dyadicShell t J x ν).card : ℝ))) ^ 2 ≤ (t : ℝ) :=
      hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg t) hsum_sq)
    have hnn : 0 ≤ ∑ ν ∈ Finset.range t,
        1 * (((1 : ℝ) / (2 : ℝ) ^ (ν + 1)) *
          Real.sqrt ((dyadicShell t J x ν).card : ℝ)) :=
      Finset.sum_nonneg fun ν _ ↦ by positivity
    have hle := Real.sqrt_le_sqrt hbound_sq
    rw [Real.sqrt_sq hnn] at hle
    linarith
  have htail : dyadicScale t t * Real.sqrt ((dyadicShell t J x t).card : ℝ) ≤ 1 / 2 := by
    have hnot : ¬ (t < t) := lt_irrefl t
    unfold dyadicScale
    simp only [hnot, ↓reduceIte]
    have hc_le : (dyadicShell t J x t).card ≤ k := by
      unfold dyadicShell
      simp only [hnot, ↓reduceIte]
      exact (Finset.card_filter_le J _).trans hJ
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have ht_gt : 2 + Real.log (k : ℝ) / (2 * Real.log 2) < (t : ℝ) := by
      have hfl := Nat.lt_floor_add_one (3 + Real.log (k : ℝ) / (2 * Real.log 2))
      dsimp only [t]
      linarith
    have hpow_gt : 4 * Real.sqrt (k : ℝ) ≤ (2 : ℝ) ^ t := by
      rw [← Real.rpow_natCast (2 : ℝ) t, Real.sqrt_eq_rpow]
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hk2 : (k : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (Real.log (k : ℝ) / (2 * Real.log 2)) := by
        rw [Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        field_simp [hlog2_pos.ne']
      rw [h4, hk2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_gt.le
    have hsqrt_le : Real.sqrt ((dyadicShell t J x t).card : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hc_le)
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]
  linarith

private lemma four_mul_sq_dyadic_le_log {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    let t : ℕ := ⌊3 + Real.log (k : ℝ) / (2 * Real.log 2)⌋₊
    4 * (Real.sqrt (t : ℝ) + 1 / 4) ^ 2 ≤ (11 / 2 : ℝ) * Real.log (k : ℝ) := by
  intro t
  have hlog2_lo : (693147 : ℝ) / 1000000 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hkR : ((2 ^ 10 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_ge : 10 * Real.log 2 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hkR
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have ht_le : (t : ℝ) ≤ 3 + Real.log (k : ℝ) / (2 * Real.log 2) :=
    Nat.floor_le (by positivity)
  by_cases ht8 : t ≤ 8
  · have htR : (t : ℝ) ≤ 8 := by exact_mod_cast ht8
    have hsq8 : Real.sqrt (t : ℝ) ≤ 17 / 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 6)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h1 : 4 * (Real.sqrt (t : ℝ) + 1 / 4) ^ 2 ≤ 4 * (17 / 6 + 1 / 4) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (t : ℝ)]
    linarith
  · push Not at ht8
    have ht9 : (9 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht8
    have hsqrt_le : Real.sqrt (t : ℝ) ≤ (t : ℝ) / 3 := by
      have hnn : 0 ≤ (t : ℝ) / 3 := by linarith
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hexp : 4 * (Real.sqrt (t : ℝ) + 1 / 4) ^ 2 ≤ (14 / 3 : ℝ) * (t : ℝ) + 1 / 4 := by
      have hsq_eq : (Real.sqrt (t : ℝ)) ^ 2 = (t : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have hdiv_le : Real.log (k : ℝ) / (2 * Real.log 2) ≤ (361 : ℝ) / 500 * Real.log (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

private lemma norm_cvecInner_unitL2_le {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} (hk : 2 ^ 10 ≤ k)
    (hΦ : Φ.IsFlatRestrictedIsometry k δ)
    {J₁ J₂ : Finset n} (hdisj : Disjoint J₁ J₂) (hJ₁ : J₁.card ≤ k) (hJ₂ : J₂.card ≤ k)
    (x' y' : n → ℝ) (hx'0 : ∀ j ∈ J₁, 0 ≤ x' j) (hy'0 : ∀ j ∈ J₂, 0 ≤ y' j)
    (hx'1 : ∀ j ∈ J₁, x' j ≤ 1) (hy'1 : ∀ j ∈ J₂, y' j ≤ 1)
    (hx'sq : ∑ j ∈ J₁, x' j ^ 2 ≤ 1) (hy'sq : ∑ j ∈ J₂, y' j ^ 2 ≤ 1) :
    ‖cvecInner (∑ j ∈ J₁, (x' j : ℂ) • fun i ↦ Φ i j)
        (∑ j ∈ J₂, (y' j : ℂ) • fun i ↦ Φ i j)‖ ≤
      (11 / 2 : ℝ) * δ * Real.log (k : ℝ) := by
  classical
  let t : ℕ := ⌊3 + Real.log (k : ℝ) / (2 * Real.log 2)⌋₊
  have hdecomp₁ : (∑ j ∈ J₁, (x' j : ℂ) • fun i ↦ Φ i j) =
      ∑ ν ∈ Finset.range (t + 1), (dyadicScale t ν : ℂ) •
        ∑ j ∈ dyadicShell t J₁ x' ν, ((x' j / dyadicScale t ν : ℝ) : ℂ) • fun i ↦ Φ i j := by
    conv_lhs => rw [← biUnion_dyadicShell t J₁ x' hx'1]
    rw [Finset.sum_biUnion (fun ν₁ h1 ν₂ h2 hne ↦ dyadicShell_disjoint t J₁ x' h1 h2 hne)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    exact (mul_div_cancel₀ _ (dyadicScale_pos t ν).ne').symm
  have hdecomp₂ : (∑ j ∈ J₂, (y' j : ℂ) • fun i ↦ Φ i j) =
      ∑ ν ∈ Finset.range (t + 1), (dyadicScale t ν : ℂ) •
        ∑ j ∈ dyadicShell t J₂ y' ν, ((y' j / dyadicScale t ν : ℝ) : ℂ) • fun i ↦ Φ i j := by
    conv_lhs => rw [← biUnion_dyadicShell t J₂ y' hy'1]
    rw [Finset.sum_biUnion (fun ν₁ h1 ν₂ h2 hne ↦ dyadicShell_disjoint t J₂ y' h1 h2 hne)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    exact (mul_div_cancel₀ _ (dyadicScale_pos t ν).ne').symm
  rw [hdecomp₁, hdecomp₂, cvecInner_sum_left]
  refine (norm_sum_le _ _).trans ?_
  have hrow : ∀ ν₁ ∈ Finset.range (t + 1),
      ‖cvecInner ((dyadicScale t ν₁ : ℂ) •
          ∑ j ∈ dyadicShell t J₁ x' ν₁, ((x' j / dyadicScale t ν₁ : ℝ) : ℂ) • fun i ↦ Φ i j)
        (∑ ν₂ ∈ Finset.range (t + 1), (dyadicScale t ν₂ : ℂ) •
          ∑ j ∈ dyadicShell t J₂ y' ν₂,
            ((y' j / dyadicScale t ν₂ : ℝ) : ℂ) • fun i ↦ Φ i j)‖ ≤
        dyadicScale t ν₁ * Real.sqrt ((dyadicShell t J₁ x' ν₁).card : ℝ) *
          (δ * ∑ ν₂ ∈ Finset.range (t + 1),
            dyadicScale t ν₂ * Real.sqrt ((dyadicShell t J₂ y' ν₂).card : ℝ)) := by
    intro ν₁ _
    rw [cvecInner_sum_right]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ν₂ ∈ Finset.range (t + 1),
        ‖cvecInner ((dyadicScale t ν₁ : ℂ) •
            ∑ j ∈ dyadicShell t J₁ x' ν₁,
              ((x' j / dyadicScale t ν₁ : ℝ) : ℂ) • fun i ↦ Φ i j)
          ((dyadicScale t ν₂ : ℂ) •
            ∑ j ∈ dyadicShell t J₂ y' ν₂,
              ((y' j / dyadicScale t ν₂ : ℝ) : ℂ) • fun i ↦ Φ i j)‖ ≤
          (dyadicScale t ν₁ * Real.sqrt ((dyadicShell t J₁ x' ν₁).card : ℝ)) *
            (δ * (dyadicScale t ν₂ * Real.sqrt ((dyadicShell t J₂ y' ν₂).card : ℝ))) := by
      intro ν₂ _
      rw [cvecInner_smul_left, cvecInner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (dyadicScale_pos t ν₁).le,
        Real.norm_of_nonneg (dyadicScale_pos t ν₂).le]
      have hsub₁ : dyadicShell t J₁ x' ν₁ ⊆ J₁ := by
        unfold dyadicShell; split_ifs <;> exact Finset.filter_subset _ _
      have hsub₂ : dyadicShell t J₂ y' ν₂ ⊆ J₂ := by
        unfold dyadicShell; split_ifs <;> exact Finset.filter_subset _ _
      have hcube := norm_cvecInner_unitCube_le hΦ (Disjoint.mono hsub₁ hsub₂ hdisj)
        ((Finset.card_le_card hsub₁).trans hJ₁) ((Finset.card_le_card hsub₂).trans hJ₂)
        (fun j ↦ x' j / dyadicScale t ν₁) (fun j ↦ y' j / dyadicScale t ν₂)
        (fun j hj ↦ by
          refine ⟨div_nonneg (hx'0 j (hsub₁ hj)) (dyadicScale_pos t ν₁).le,
            (div_le_one (dyadicScale_pos t ν₁)).mpr ?_⟩
          unfold dyadicShell at hj; unfold dyadicScale
          split_ifs at hj ⊢ with hlt
          · exact (Finset.mem_filter.mp hj).2.2
          · exact (Finset.mem_filter.mp hj).2)
        (fun j hj ↦ by
          refine ⟨div_nonneg (hy'0 j (hsub₂ hj)) (dyadicScale_pos t ν₂).le,
            (div_le_one (dyadicScale_pos t ν₂)).mpr ?_⟩
          unfold dyadicShell at hj; unfold dyadicScale
          split_ifs at hj ⊢ with hlt
          · exact (Finset.mem_filter.mp hj).2.2
          · exact (Finset.mem_filter.mp hj).2)
      rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hcube
      have hprod := mul_le_mul_of_nonneg_left hcube
        (mul_nonneg (dyadicScale_pos t ν₁).le (dyadicScale_pos t ν₂).le)
      linarith
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.sum_mul]
  have hw₁ := dyadic_weight_sum_le J₁ hk hJ₁ x' hx'sq
  have hw₂ := dyadic_weight_sum_le J₂ hk hJ₂ y' hy'sq
  have hlog := four_mul_sq_dyadic_le_log hk
  have hw2_nn : 0 ≤ ∑ ν₂ ∈ Finset.range (t + 1),
      dyadicScale t ν₂ * Real.sqrt ((dyadicShell t J₂ y' ν₂).card : ℝ) :=
    Finset.sum_nonneg fun ν _ ↦ mul_nonneg (dyadicScale_pos t ν).le (Real.sqrt_nonneg _)
  have hprod1 : (∑ ν₁ ∈ Finset.range (t + 1),
        dyadicScale t ν₁ * Real.sqrt ((dyadicShell t J₁ x' ν₁).card : ℝ)) *
      (∑ ν₂ ∈ Finset.range (t + 1),
        dyadicScale t ν₂ * Real.sqrt ((dyadicShell t J₂ y' ν₂).card : ℝ)) ≤
      4 * (Real.sqrt (t : ℝ) + 1 / 4) ^ 2 := by
    calc _ ≤ (2 * (Real.sqrt (t : ℝ) + 1 / 4)) * (2 * (Real.sqrt (t : ℝ) + 1 / 4)) :=
          mul_le_mul hw₁ hw₂ hw2_nn (by positivity)
      _ = 4 * (Real.sqrt (t : ℝ) + 1 / 4) ^ 2 := by ring
  calc (∑ ν₁ ∈ Finset.range (t + 1),
          dyadicScale t ν₁ * Real.sqrt ((dyadicShell t J₁ x' ν₁).card : ℝ)) *
        (δ * ∑ ν₂ ∈ Finset.range (t + 1),
          dyadicScale t ν₂ * Real.sqrt ((dyadicShell t J₂ y' ν₂).card : ℝ))
      = δ * ((∑ ν₁ ∈ Finset.range (t + 1),
            dyadicScale t ν₁ * Real.sqrt ((dyadicShell t J₁ x' ν₁).card : ℝ)) *
          (∑ ν₂ ∈ Finset.range (t + 1),
            dyadicScale t ν₂ * Real.sqrt ((dyadicShell t J₂ y' ν₂).card : ℝ))) := by ring
    _ ≤ δ * ((11 / 2 : ℝ) * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hprod1.trans hlog) hΦ.1
    _ = (11 / 2 : ℝ) * δ * Real.log (k : ℝ) := by ring

private lemma norm_cvecInner_nonneg_le {m n : Type*} [Fintype m]
    {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ} (hk : 2 ^ 10 ≤ k)
    (hΦ : Φ.IsFlatRestrictedIsometry k δ)
    {J₁ J₂ : Finset n} (hdisj : Disjoint J₁ J₂) (hJ₁ : J₁.card ≤ k) (hJ₂ : J₂.card ≤ k)
    (x y : n → ℝ) (hx : ∀ j ∈ J₁, 0 ≤ x j) (hy : ∀ j ∈ J₂, 0 ≤ y j) :
    ‖cvecInner (∑ j ∈ J₁, (x j : ℂ) • fun i ↦ Φ i j)
        (∑ j ∈ J₂, (y j : ℂ) • fun i ↦ Φ i j)‖ ≤
      (11 / 2 : ℝ) * δ * Real.log (k : ℝ) *
        Real.sqrt (∑ j ∈ J₁, x j ^ 2) * Real.sqrt (∑ j ∈ J₂, y j ^ 2) := by
  classical
  set nx : ℝ := Real.sqrt (∑ j ∈ J₁, x j ^ 2)
  set ny : ℝ := Real.sqrt (∑ j ∈ J₂, y j ^ 2)
  by_cases hnx0 : nx = 0
  · have hsum0 : ∑ j ∈ J₁, x j ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp hnx0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp hsum0
    have hvec0 : (∑ j ∈ J₁, (x j : ℂ) • fun i ↦ Φ i j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [sq_eq_zero_iff.mp (hall0 j hj)]
    rw [hvec0, cvecInner_zero_left, norm_zero, hnx0]; ring_nf; rfl
  by_cases hny0 : ny = 0
  · have hsum0 : ∑ j ∈ J₂, y j ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mp hny0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (y j)).mp hsum0
    have hvec0 : (∑ j ∈ J₂, (y j : ℂ) • fun i ↦ Φ i j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [sq_eq_zero_iff.mp (hall0 j hj)]
    rw [hvec0, cvecInner_zero_right, norm_zero, hny0]; ring_nf; rfl
  have hnx_pos : 0 < nx := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnx0)
  have hny_pos : 0 < ny := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hny0)
  have hsumx_pos : 0 < ∑ j ∈ J₁, x j ^ 2 := by
    have hsq := Real.sq_sqrt (Finset.sum_nonneg (s := J₁) fun j _ ↦ sq_nonneg (x j))
    dsimp only [nx] at hnx_pos; nlinarith
  have hsumy_pos : 0 < ∑ j ∈ J₂, y j ^ 2 := by
    have hsq := Real.sq_sqrt (Finset.sum_nonneg (s := J₂) fun j _ ↦ sq_nonneg (y j))
    dsimp only [ny] at hny_pos; nlinarith
  let x' : n → ℝ := fun j ↦ x j / nx
  let y' : n → ℝ := fun j ↦ y j / ny
  have hx'0 : ∀ j ∈ J₁, 0 ≤ x' j := fun j hj ↦ div_nonneg (hx j hj) hnx_pos.le
  have hy'0 : ∀ j ∈ J₂, 0 ≤ y' j := fun j hj ↦ div_nonneg (hy j hj) hny_pos.le
  have hx'sq : ∑ j ∈ J₁, x' j ^ 2 = 1 := by
    simp only [x', div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt hsumx_pos.le, div_self hsumx_pos.ne']
  have hy'sq : ∑ j ∈ J₂, y' j ^ 2 = 1 := by
    simp only [y', div_pow, ← Finset.sum_div]
    rw [Real.sq_sqrt hsumy_pos.le, div_self hsumy_pos.ne']
  have hx'1 : ∀ j ∈ J₁, x' j ≤ 1 := fun j hj ↦ by
    have hle : x' j ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x' i)) hj).trans hx'sq.le
    nlinarith [hx'0 j hj]
  have hy'1 : ∀ j ∈ J₂, y' j ≤ 1 := fun j hj ↦ by
    have hle : y' j ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y' i)) hj).trans hy'sq.le
    nlinarith [hy'0 j hj]
  have hunit_inner := norm_cvecInner_unitL2_le hk hΦ hdisj hJ₁ hJ₂ x' y' hx'0 hy'0
    hx'1 hy'1 hx'sq.le hy'sq.le
  have hscale₁ : (∑ j ∈ J₁, (x j : ℂ) • fun i ↦ Φ i j) =
      (nx : ℂ) • ∑ j ∈ J₁, (x' j : ℂ) • fun i ↦ Φ i j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp only [x']
    push_cast
    exact (mul_div_cancel₀ _ ( Complex.ofReal_ne_zero.mpr hnx_pos.ne')).symm
  have hscale₂ : (∑ j ∈ J₂, (y j : ℂ) • fun i ↦ Φ i j) =
      (ny : ℂ) • ∑ j ∈ J₂, (y' j : ℂ) • fun i ↦ Φ i j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp only [y']
    push_cast
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hny_pos.ne')).symm
  rw [hscale₁, hscale₂, cvecInner_smul_left, cvecInner_smul_right, norm_mul, norm_mul,
    RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hnx_pos.le, Real.norm_of_nonneg hny_pos.le]
  have hmul := mul_le_mul_of_nonneg_left hunit_inner (mul_nonneg hnx_pos.le hny_pos.le)
  linarith

end DyadicShells

/-! ### 3. Complex `s * k`-block lifting and balanced-halves averaging to Full RIP -/

section ComplexBlockAndAveraging

private def quadPhaseUnit : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

private def quadPart (z : ℂ) : Fin 4 → ℝ
  | 0 => max z.re 0
  | 1 => max (-z.re) 0
  | 2 => max z.im 0
  | 3 => max (-z.im) 0

private lemma quadPart_nonneg (z : ℂ) (ν : Fin 4) : 0 ≤ quadPart z ν := by
  fin_cases ν <;> simp [quadPart]

private lemma norm_quadPhaseUnit (ν : Fin 4) : ‖quadPhaseUnit ν‖ = 1 := by
  fin_cases ν <;> simp [quadPhaseUnit]

private lemma sum_quadPhaseUnit_mul_quadPart (z : ℂ) :
    (∑ ν : Fin 4, quadPhaseUnit ν * (quadPart z ν : ℂ)) = z := by
  rw [Fin.sum_univ_four]
  apply Complex.ext
  · dsimp only [quadPhaseUnit, quadPart]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.neg_re, Complex.I_re, Complex.I_im, one_mul, neg_mul]
    rcases le_total 0 z.re with hre | hre
    · rw [max_eq_left hre, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hre, max_eq_left (by linarith)]; ring
  · dsimp only [quadPhaseUnit, quadPart]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, mul_zero,
      Complex.ofReal_re, zero_add, add_zero, Complex.neg_im, neg_zero, Complex.I_re,
      Complex.I_im, one_mul, neg_mul]
    rcases le_total 0 z.im with him | him
    · rw [max_eq_left him, max_eq_right (by linarith)]; ring
    · rw [max_eq_right him, max_eq_left (by linarith)]; ring

private lemma sum_quadPart_sq (z : ℂ) :
    (∑ ν : Fin 4, (quadPart z ν) ^ 2) = ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_four, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [quadPart]
  have hre : (max z.re 0) ^ 2 + (max (-z.re) 0) ^ 2 = z.re * z.re := by
    rcases le_total 0 z.re with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have him : (max z.im 0) ^ 2 + (max (-z.im) 0) ^ 2 = z.im * z.im := by
    rcases le_total 0 z.im with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  linarith

private lemma exists_fin_partition_card_le {n : Type*} [DecidableEq n] {k : ℕ} :
    ∀ (s : ℕ) (J : Finset n), J.card ≤ s * k →
      ∃ P : Fin s → Finset n,
        (∀ μ, (P μ).card ≤ k) ∧
        Pairwise (fun μ₁ μ₂ ↦ Disjoint (P μ₁) (P μ₂)) ∧
        Finset.univ.biUnion P = J
  | 0, J, hJ => by
    rw [zero_mul, Nat.le_zero, Finset.card_eq_zero] at hJ
    subst hJ
    exact ⟨Fin.elim0, fun μ ↦ μ.elim0, fun μ ↦ μ.elim0, by simp⟩
  | s + 1, J, hJ => by
    by_cases hJk : J.card ≤ k
    · refine ⟨Fin.cons J (fun _ ↦ ∅), ?_, ?_, ?_⟩
      · intro μ
        refine Fin.cases hJk (fun _ ↦ by simp) μ
      · intro μ₁ μ₂ hne
        cases μ₁ using Fin.cases with
        | zero =>
          cases μ₂ using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ _ => simp
        | succ _ =>
          cases μ₂ using Fin.cases <;> simp
      · ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨μ, hj⟩ ↦ Fin.cases (fun h ↦ h) (fun _ h ↦ (Finset.notMem_empty j h).elim) μ hj,
          fun hj ↦ ⟨0, hj⟩⟩
    · push Not at hJk
      obtain ⟨A, hAJ, hAc⟩ := Finset.exists_subset_card_eq hJk.le
      have hrem : (J \ A).card ≤ s * k := by
        rw [Finset.card_sdiff_of_subset hAJ, hAc]
        rw [Nat.succ_mul] at hJ
        omega
      obtain ⟨Q, hQc, hQdisj, hQunion⟩ := exists_fin_partition_card_le s (J \ A) hrem
      refine ⟨Fin.cons A Q, ?_, ?_, ?_⟩
      · intro μ
        exact Fin.cases hAc.le hQc μ
      · intro μ₁ μ₂ hne
        cases μ₁ using Fin.cases with
        | zero =>
          cases μ₂ using Fin.cases with
          | zero => exact (hne rfl).elim
          | succ i₂ =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [Finset.disjoint_left]
            intro j hjA hjQ
            have hmem : j ∈ J \ A := by
              rw [← hQunion, Finset.mem_biUnion]
              exact ⟨i₂, Finset.mem_univ i₂, hjQ⟩
            exact (Finset.mem_sdiff.mp hmem).2 hjA
        | succ i₁ =>
          cases μ₂ using Fin.cases with
          | zero =>
            simp only [Fin.cons_succ, Fin.cons_zero]
            rw [Finset.disjoint_left]
            intro j hjQ hjA
            have hmem : j ∈ J \ A := by
              rw [← hQunion, Finset.mem_biUnion]
              exact ⟨i₁, Finset.mem_univ i₁, hjQ⟩
            exact (Finset.mem_sdiff.mp hmem).2 hjA
          | succ i₂ =>
            simp only [Fin.cons_succ]
            exact hQdisj (fun h ↦ hne (congrArg Fin.succ h))
      · ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun ⟨μ, hj⟩ ↦ ?_, fun hj ↦ ?_⟩
        · cases μ using Fin.cases with
          | zero => exact hAJ hj
          | succ i =>
            have hmem : j ∈ J \ A := by
              rw [← hQunion, Finset.mem_biUnion]
              exact ⟨i, Finset.mem_univ i, hj⟩
            exact (Finset.mem_sdiff.mp hmem).1
        · by_cases hjA : j ∈ A
          · exact ⟨0, hjA⟩
          · have hmem : j ∈ Finset.univ.biUnion Q := by
              rw [hQunion]
              exact Finset.mem_sdiff.mpr ⟨hj, hjA⟩
            rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hji⟩
            exact ⟨i.succ, hji⟩

/-- Disjoint complex-support bilinear bound: if `Φ` satisfies Flat-RIP of order `k ≥ 2 ^ 10`
with constant `δ`, then for `s ≥ 1` and disjoint supports `J₁, J₂` of size `≤ s * k`,
`‖⟨∑_{j ∈ J₁} x_j u_j, ∑_{j ∈ J₂} y_j u_j⟩‖ ≤ 22 * s * δ * log k * ‖x|_{J₁}‖_2 * ‖y|_{J₂}‖_2`. -/
theorem IsFlatRestrictedIsometry.norm_cvecInner_disjoint_le
    {m n : Type*} [Fintype m] {Φ : Matrix m n ℂ} {k s : ℕ} {δ : ℝ}
    (hk : 2 ^ 10 ≤ k) (hs : 1 ≤ s) (hΦ : Φ.IsFlatRestrictedIsometry k δ)
    {J₁ J₂ : Finset n} (hdisj : Disjoint J₁ J₂) (hJ₁ : J₁.card ≤ s * k) (hJ₂ : J₂.card ≤ s * k)
    (x y : n → ℂ) :
    ‖cvecInner (∑ j ∈ J₁, x j • fun i ↦ Φ i j) (∑ j ∈ J₂, y j • fun i ↦ Φ i j)‖ ≤
      22 * (s : ℝ) * δ * Real.log (k : ℝ) *
        Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2) * Real.sqrt (∑ j ∈ J₂, ‖y j‖ ^ 2) := by
  classical
  obtain ⟨P₁, hP₁c, hP₁d, hP₁u⟩ := exists_fin_partition_card_le s J₁ hJ₁
  obtain ⟨P₂, hP₂c, hP₂d, hP₂u⟩ := exists_fin_partition_card_le s J₂ hJ₂
  have hdec₁ : (∑ j ∈ J₁, x j • fun i ↦ Φ i j) =
      ∑ p : Fin s × Fin 4, quadPhaseUnit p.2 •
        ∑ j ∈ P₁ p.1, (quadPart (x j) p.2 : ℂ) • fun i ↦ Φ i j := by
    rw [← hP₁u, Finset.sum_biUnion (fun a _ b _ hab ↦ hP₁d hab), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    trans ∑ j ∈ P₁ μ, ∑ ν : Fin 4, (quadPhaseUnit ν * (quadPart (x j) ν : ℂ)) • fun i ↦ Φ i j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, sum_quadPhaseUnit_mul_quadPart]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm
  have hdec₂ : (∑ j ∈ J₂, y j • fun i ↦ Φ i j) =
      ∑ q : Fin s × Fin 4, quadPhaseUnit q.2 •
        ∑ j ∈ P₂ q.1, (quadPart (y j) q.2 : ℂ) • fun i ↦ Φ i j := by
    rw [← hP₂u, Finset.sum_biUnion (fun a _ b _ hab ↦ hP₂d hab), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    trans ∑ j ∈ P₂ μ, ∑ ν : Fin 4, (quadPhaseUnit ν * (quadPart (y j) ν : ℂ)) • fun i ↦ Φ i j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, sum_quadPhaseUnit_mul_quadPart]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm
  let C : ℝ := (11 / 2 : ℝ) * δ * Real.log (k : ℝ)
  have hC_nn : 0 ≤ C := by
    have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hδ0 : 0 ≤ δ := hΦ.1
    dsimp [C]; positivity
  rw [hdec₁, hdec₂, cvecInner_sum_left]
  have hstep : ‖∑ p : Fin s × Fin 4,
        cvecInner (quadPhaseUnit p.2 • ∑ j ∈ P₁ p.1, (quadPart (x j) p.2 : ℂ) • fun i ↦ Φ i j)
          (∑ q : Fin s × Fin 4,
            quadPhaseUnit q.2 • ∑ j ∈ P₂ q.1, (quadPart (y j) q.2 : ℂ) • fun i ↦ Φ i j)‖ ≤
      C * (∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) *
        (∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2)) := by
    have hstep_rhs :
        C * (∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) *
          (∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2)) =
        ∑ p : Fin s × Fin 4, ∑ q : Fin s × Fin 4,
          C * Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2) *
            Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2) := by
      have hL : C * (∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) =
          ∑ p : Fin s × Fin 4, C * Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2) :=
        Finset.mul_sum _ _ _
      rw [hL, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
    rw [hstep_rhs]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [cvecInner_sum_right]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [cvecInner_smul_left, cvecInner_smul_right, norm_mul, norm_mul, RCLike.norm_conj,
      norm_quadPhaseUnit, norm_quadPhaseUnit, one_mul, one_mul]
    have hsub₁ : P₁ p.1 ⊆ J₁ := by
      rw [← hP₁u]; exact Finset.subset_biUnion_of_mem P₁ (Finset.mem_univ p.1)
    have hsub₂ : P₂ q.1 ⊆ J₂ := by
      rw [← hP₂u]; exact Finset.subset_biUnion_of_mem P₂ (Finset.mem_univ q.1)
    have hnn_bound := norm_cvecInner_nonneg_le hk hΦ (Disjoint.mono hsub₁ hsub₂ hdisj)
      (hP₁c p.1) (hP₂c q.1) (fun j ↦ quadPart (x j) p.2) (fun j ↦ quadPart (y j) q.2)
      (fun j _ ↦ quadPart_nonneg (x j) p.2) (fun j _ ↦ quadPart_nonneg (y j) q.2)
    exact hnn_bound
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcs₁ : (∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) ≤
      2 * Real.sqrt (s : ℝ) * Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin s × Fin 4 ↦ (1 : ℝ))
      (fun p ↦ Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hsq
    have hsum_id : (∑ p : Fin s × Fin 4,
          (Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) ^ 2) =
        ∑ j ∈ J₁, ‖x j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      trans ∑ μ : Fin s, ∑ j ∈ P₁ μ, ‖x j‖ ^ 2
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        trans ∑ ν : Fin 4, ∑ j ∈ P₁ μ, (quadPart (x j) ν) ^ 2
        · refine Finset.sum_congr rfl fun ν _ ↦
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ sum_quadPart_sq (x j)
      · rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hP₁d hab), hP₁u]
    rw [hsum_id] at hsq
    have hnn : 0 ≤ ∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hnn, Nat.cast_mul, Nat.cast_ofNat,
      show (s : ℝ) * 4 = 4 * (s : ℝ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), hsqrt4] at hrt
    exact hrt
  have hcs₂ : (∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2)) ≤
      2 * Real.sqrt (s : ℝ) * Real.sqrt (∑ j ∈ J₂, ‖y j‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin s × Fin 4 ↦ (1 : ℝ))
      (fun q ↦ Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hsq
    have hsum_id : (∑ q : Fin s × Fin 4,
          (Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2)) ^ 2) =
        ∑ j ∈ J₂, ‖y j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      trans ∑ μ : Fin s, ∑ j ∈ P₂ μ, ‖y j‖ ^ 2
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        trans ∑ ν : Fin 4, ∑ j ∈ P₂ μ, (quadPart (y j) ν) ^ 2
        · refine Finset.sum_congr rfl fun ν _ ↦
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ sum_quadPart_sq (y j)
      · rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ hP₂d hab), hP₂u]
    rw [hsum_id] at hsq
    have hnn : 0 ≤ ∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hnn, Nat.cast_mul, Nat.cast_ofNat,
      show (s : ℝ) * 4 = 4 * (s : ℝ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), hsqrt4] at hrt
    exact hrt
  have hs_sq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg s)
  have h1_nn : 0 ≤ ∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h2_nn : 0 ≤ ∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hprod := mul_le_mul hcs₁ hcs₂ h2_nn (by positivity)
  refine hstep.trans ?_
  calc C * (∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) *
        (∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2))
      = C * ((∑ p : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₁ p.1, (quadPart (x j) p.2) ^ 2)) *
          (∑ q : Fin s × Fin 4, Real.sqrt (∑ j ∈ P₂ q.1, (quadPart (y j) q.2) ^ 2))) := by ring
    _ ≤ C * ((2 * Real.sqrt (s : ℝ) * Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2)) *
          (2 * Real.sqrt (s : ℝ) * Real.sqrt (∑ j ∈ J₂, ‖y j‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hprod hC_nn
    _ = 4 * C * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) *
          Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2) * Real.sqrt (∑ j ∈ J₂, ‖y j‖ ^ 2) := by ring
    _ = 22 * (s : ℝ) * δ * Real.log (k : ℝ) *
          Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2) * Real.sqrt (∑ j ∈ J₂, ‖y j‖ ^ 2) := by
        rw [hs_sq]; dsimp [C]; ring

private lemma choose_two_mul_le_four_mul {M : ℕ} (hM : 1 ≤ M) :
    Nat.choose (2 * M) M ≤ 4 * Nat.choose (2 * M - 2) (M - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have h1 : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
      (2 * m + 2) * Nat.choose (2 * m + 1) m := by
    linarith [Nat.add_one_mul_choose_eq (2 * m + 1) m]
  have h2 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) =
      (2 * m + 1) * Nat.choose (2 * m) m := by
    linarith [Nat.add_one_mul_choose_eq (2 * m) m]
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    conv_lhs => rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1), hsub]
  have hprod : (m + 1) * (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
      (2 * m + 2) * (2 * m + 1) * Nat.choose (2 * m) m := by
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m, mul_assoc (m + 1), h1, hsym, ← mul_assoc, mul_comm (m + 1), mul_assoc, h2, mul_assoc]
  have hineq : (m + 1) * (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) ≤
      (m + 1) * (m + 1) * (4 * Nat.choose (2 * m) m) := by
    rw [hprod]
    have hcoef : (2 * m + 2) * (2 * m + 1) ≤ 4 * ((m + 1) * (m + 1)) := by nlinarith
    calc (2 * m + 2) * (2 * m + 1) * Nat.choose (2 * m) m
        ≤ 4 * ((m + 1) * (m + 1)) * Nat.choose (2 * m) m := Nat.mul_le_mul_right _ hcoef
      _ = (m + 1) * (m + 1) * (4 * Nat.choose (2 * m) m) := by ring
  have hsub1 : 2 * (m + 1) - 2 = 2 * m := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  rw [hsub1, hsub2]
  exact Nat.le_of_mul_le_mul_left hineq (by positivity)

private lemma card_powersetCard_mem_notMem {n : Type*} [DecidableEq n]
    {J : Finset n} {M : ℕ} (hM : 1 ≤ M) (hJ : J.card = 2 * M)
    {r c : n} (hr : r ∈ J) (hc : c ∈ J) (hrc : r ≠ c) :
    ((J.powersetCard M).filter fun J₁ ↦ r ∈ J₁ ∧ c ∉ J₁).card =
      Nat.choose (2 * M - 2) (M - 1) := by
  let J' : Finset n := (J.erase r).erase c
  have hcJ' : c ∈ J.erase r := Finset.mem_erase.mpr ⟨hrc.symm, hc⟩
  have hJ'card : J'.card = 2 * M - 2 := by
    dsimp [J']
    rw [Finset.card_erase_of_mem hcJ', Finset.card_erase_of_mem hr, hJ]
    omega
  rw [← hJ'card, ← Finset.card_powersetCard (M - 1) J']
  refine Finset.card_bij (fun J₁ _ ↦ J₁.erase r)
    (fun J₁ hJ₁ ↦ ?_)
    (fun A hA B hB heq ↦ ?_)
    (fun K hK ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ₁ ⊢
    rcases hJ₁ with ⟨⟨hsub, hcard⟩, hr1, hc1⟩
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hr1, hcard]⟩
    rcases Finset.mem_erase.mp hx with ⟨hxr, hx1⟩
    have hxc : x ≠ c := fun h ↦ hc1 (h ▸ hx1)
    exact Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxr, hsub hx1⟩⟩
  · simp only [Finset.mem_filter] at hA hB
    rw [← Finset.insert_erase hA.2.1, ← Finset.insert_erase hB.2.1, heq]
  · simp only [Finset.mem_powersetCard] at hK
    rcases hK with ⟨hKsub, hKcard⟩
    have hrK : r ∉ K := fun h ↦ by
      have h1 := hKsub h
      simp [J'] at h1
    have hcK : c ∉ K := fun h ↦ by
      have h1 := hKsub h
      simp [J'] at h1
    refine ⟨insert r K, ?_, Finset.erase_insert hrK⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hr fun x hx ↦ ?_, ?_⟩,
      Finset.mem_insert_self r K, ?_⟩
    · have h1 := hKsub hx
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1)
    · rw [Finset.card_insert_of_notMem hrK, hKcard, Nat.sub_add_cancel hM]
    · simp [Finset.mem_insert, hrc.symm, hcK]

private lemma offDiag_sum_eq_powersetCard_sum {m n : Type*} [Fintype m] [DecidableEq n]
    (Φ : Matrix m n ℂ) {J : Finset n} {M : ℕ} (hM1 : 1 ≤ M) (hJM : J.card = 2 * M)
    (x : n → ℂ) :
    ((Nat.choose (2 * M - 2) (M - 1) : ℕ) : ℂ) * ∑ p ∈ J.offDiag,
        cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2) =
      ∑ J₁ ∈ J.powersetCard M,
        cvecInner (∑ r ∈ J₁, x r • fun i ↦ Φ i r)
          (∑ c ∈ J \ J₁, x c • fun i ↦ Φ i c) := by
  have hrhs : (∑ J₁ ∈ J.powersetCard M,
        cvecInner (∑ r ∈ J₁, x r • fun i ↦ Φ i r)
          (∑ c ∈ J \ J₁, x c • fun i ↦ Φ i c)) =
      ∑ p ∈ J.offDiag, ∑ J₁ ∈ (J.powersetCard M).filter (fun J₁ ↦ p.1 ∈ J₁ ∧ p.2 ∉ J₁),
        cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2) := by
    trans ∑ J₁ ∈ J.powersetCard M, ∑ p ∈ J.offDiag,
      if p.1 ∈ J₁ ∧ p.2 ∉ J₁ then
        cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2)
      else 0
    · refine Finset.sum_congr rfl fun J₁ hJ₁ ↦ ?_
      have hJ₁sub : J₁ ⊆ J := (Finset.mem_powersetCard.mp hJ₁).1
      rw [cvecInner_sum_left]
      trans ∑ p ∈ J₁ ×ˢ (J \ J₁),
        cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2)
      · rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun r _ ↦ cvecInner_sum_right _ _ _
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext ⟨r, c⟩
        simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_offDiag]
        refine ⟨fun ⟨hr, hcJ, hc1⟩ ↦ ⟨⟨hJ₁sub hr, hcJ, fun h ↦ hc1 (h ▸ hr)⟩, hr, hc1⟩,
          fun ⟨⟨_, hcJ, _⟩, hr, hc1⟩ ↦ ⟨hr, hcJ, hc1⟩⟩
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_filter _ _).symm
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
  rw [Finset.sum_const, card_powersetCard_mem_notMem hM1 hJM hp1 hp2 hne, nsmul_eq_mul]

private lemma isComplexRestrictedIsometry_of_card_ge
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {k s : ℕ} {δ : ℝ}
    (hk : 2 ^ 10 ≤ k) (hs : 1 ≤ s) (hΦ : Φ.IsFlatRestrictedIsometry k δ)
    (hcard : 2 * s * k ≤ Fintype.card n) :
    Φ.IsComplexRestrictedIsometry (2 * s * k) (44 * (s : ℝ) * δ * Real.log (k : ℝ)) := by
  classical
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hδ0 : 0 ≤ δ := hΦ.1
  rw [isComplexRestrictedIsometry_iff_abs]
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  rcases hx with ⟨S, hS, hx0⟩
  have hcompl : 2 * s * k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
  let J : Finset n := S ∪ T
  have hSJ : S ⊆ J := Finset.subset_union_left
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    exact fun a haS haT ↦ (Finset.mem_sdiff.mp (hTsub haT)).2 haS
  have hJcard : J.card = 2 * s * k := by
    rw [Finset.card_union_of_disjoint hST_disj, hTcard]
    omega
  have hxJ : ∀ j ∉ J, x j = 0 := fun j hj ↦ hx0 j fun hjS ↦ hj (hSJ hjS)
  have hnormJ : cvecL2NormSq x = ∑ j ∈ J, ‖x j‖ ^ 2 := by
    rw [cvecL2NormSq_def]
    symm
    refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hxJ j hj]
  have hmulJ : Φ *ᵥ x = ∑ j ∈ J, x j • fun i ↦ Φ i j := by
    ext i
    change (∑ j : n, Φ i j * x j) = (∑ j ∈ J, x j • fun i' ↦ Φ i' j) i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    symm
    refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_).trans
      (Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (Φ i j))
    rw [hxJ j hj, zero_mul]
  let M : ℕ := s * k
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith
  have hJM : J.card = 2 * M := by dsimp [M]; linarith
  have hoff_eq : cvecL2NormSq (Φ *ᵥ x) - cvecL2NormSq x =
      (∑ p ∈ J.offDiag, cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2)).re := by
    rw [hmulJ, ← re_cvecInner_self, cvecInner_sum_left, hnormJ]
    have hdiag_split : (∑ r ∈ J, cvecInner (x r • fun i ↦ Φ i r) (∑ c ∈ J, x c • fun i ↦ Φ i c)) =
        (∑ r ∈ J, ((‖x r‖ ^ 2 : ℝ) : ℂ)) +
          ∑ p ∈ J.offDiag, cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2) := by
      have hprod_eq : J ×ˢ J = J.diag ∪ J.offDiag := by
        ext ⟨a, b⟩
        by_cases hab : a = b <;> simp [hab]
      trans ∑ p ∈ J ×ˢ J, cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2)
      · rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun r _ ↦ cvecInner_sum_right J _ _
      · rw [hprod_eq, Finset.sum_union (Finset.disjoint_diag_offDiag J), Finset.sum_diag]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [cvecInner_smul_left, cvecInner_smul_right, hΦ.2.1.cvecInner_col_self r, mul_one,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdiag_split, Complex.add_re, ← Complex.ofReal_sum, Complex.ofReal_re, add_sub_cancel_left]
  let B : ℕ := Nat.choose (2 * M - 2) (M - 1)
  have hB_pos : 0 < B := Nat.choose_pos (by omega)
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have havg_id := offDiag_sum_eq_powersetCard_sum Φ hM1 hJM x
  have hnorm_sum : (B : ℝ) * |cvecL2NormSq (Φ *ᵥ x) - cvecL2NormSq x| ≤
      ((Nat.choose (2 * M) M : ℕ) : ℝ) *
        (11 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x) := by
    have h1 : (B : ℝ) * |cvecL2NormSq (Φ *ᵥ x) - cvecL2NormSq x| ≤
        ‖(B : ℂ) * ∑ p ∈ J.offDiag,
          cvecInner (x p.1 • fun i ↦ Φ i p.1) (x p.2 • fun i ↦ Φ i p.2)‖ := by
      rw [hoff_eq, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg B)
    rw [havg_id] at h1
    have h2 : ‖∑ J₁ ∈ J.powersetCard M,
          cvecInner (∑ r ∈ J₁, x r • fun i ↦ Φ i r)
            (∑ c ∈ J \ J₁, x c • fun i ↦ Φ i c)‖ ≤
        ∑ J₁ ∈ J.powersetCard M,
          11 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J₁ hJ₁ ↦ ?_)
      rcases Finset.mem_powersetCard.mp hJ₁ with ⟨hJ₁sub, hJ₁c⟩
      have hJ₂c : (J \ J₁).card = M := by
        rw [Finset.card_sdiff_of_subset hJ₁sub, hJM, hJ₁c]
        omega
      have hJ₁₂_disj : Disjoint J₁ (J \ J₁) := by
        rw [Finset.disjoint_left]
        exact fun a ha1 ha2 ↦ (Finset.mem_sdiff.mp ha2).2 ha1
      have hdisj_bound := hΦ.norm_cvecInner_disjoint_le hk hs hJ₁₂_disj
        (hJ₁c.le) (hJ₂c.le) x x
      have hamgm : Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2) * Real.sqrt (∑ j ∈ J \ J₁, ‖x j‖ ^ 2) ≤
          (1 / 2 : ℝ) * cvecL2NormSq x := by
        set a := Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2)
        set b := Real.sqrt (∑ j ∈ J \ J₁, ‖x j‖ ^ 2)
        have ha2 : a ^ 2 = ∑ j ∈ J₁, ‖x j‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hb2 : b ^ 2 = ∑ j ∈ J \ J₁, ‖x j‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hab_sum : a ^ 2 + b ^ 2 = cvecL2NormSq x := by
          rw [ha2, hb2, hnormJ, Finset.sum_sdiff_eq_sub hJ₁sub]
          ring
        nlinarith [sq_nonneg (a - b)]
      have hC22 : 0 ≤ 22 * (s : ℝ) * δ * Real.log (k : ℝ) := by positivity
      calc ‖cvecInner (∑ r ∈ J₁, x r • fun i ↦ Φ i r)
              (∑ c ∈ J \ J₁, x c • fun i ↦ Φ i c)‖
          ≤ (22 * (s : ℝ) * δ * Real.log (k : ℝ)) *
              (Real.sqrt (∑ j ∈ J₁, ‖x j‖ ^ 2) * Real.sqrt (∑ j ∈ J \ J₁, ‖x j‖ ^ 2)) := by
            linarith
        _ ≤ (22 * (s : ℝ) * δ * Real.log (k : ℝ)) * ((1 / 2 : ℝ) * cvecL2NormSq x) :=
            mul_le_mul_of_nonneg_left hamgm hC22
        _ = 11 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x := by ring
    rw [Finset.sum_const, Finset.card_powersetCard, hJM, nsmul_eq_mul] at h2
    exact h1.trans h2
  have hchoose : ((Nat.choose (2 * M) M : ℕ) : ℝ) ≤ 4 * (B : ℝ) := by
    exact_mod_cast choose_two_mul_le_four_mul hM1
  have hrhs_nn : 0 ≤ 11 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x := by
    have := cvecL2NormSq_nonneg x
    positivity
  have htot : (B : ℝ) * |cvecL2NormSq (Φ *ᵥ x) - cvecL2NormSq x| ≤
      (B : ℝ) * (44 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x) := by
    calc (B : ℝ) * |cvecL2NormSq (Φ *ᵥ x) - cvecL2NormSq x|
        ≤ (4 * (B : ℝ)) * (11 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x) :=
          hnorm_sum.trans (mul_le_mul_of_nonneg_right hchoose hrhs_nn)
      _ = (B : ℝ) * (44 * (s : ℝ) * δ * Real.log (k : ℝ) * cvecL2NormSq x) := by ring
  exact le_of_mul_le_mul_left htot hB_real_pos

private def padIdentityBlock {m n : Type*} (d : ℕ) [DecidableEq (Fin d)]
    (Φ : Matrix m n ℂ) : Matrix (m ⊕ Fin d) (n ⊕ Fin d) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl i₀, Sum.inl j₀ => Φ i₀ j₀
    | Sum.inr r, Sum.inr c => if r = c then 1 else 0
    | _, _ => 0

private lemma isFlatRestrictedIsometry_padIdentityBlock
    {m n : Type*} [Fintype m] (d : ℕ) {Φ : Matrix m n ℂ} {k : ℕ} {δ : ℝ}
    (hΦ : Φ.IsFlatRestrictedIsometry k δ) :
    (padIdentityBlock d Φ).IsFlatRestrictedIsometry k δ := by
  classical
  refine ⟨hΦ.1, ?_, fun J₁ J₂ hdisj hJ₁ hJ₂ ↦ ?_⟩
  · intro j
    cases j with
    | inl j₀ =>
      rw [cvecL2Norm_def, cvecL2NormSq_def, Fintype.sum_sum_type]
      have h1 : (∑ i : m, ‖padIdentityBlock d Φ (Sum.inl i) (Sum.inl j₀)‖ ^ 2) =
          cvecL2NormSq (fun i ↦ Φ i j₀) := by
        simp [padIdentityBlock, cvecL2NormSq_def]
      have h2 : (∑ r : Fin d, ‖padIdentityBlock d Φ (Sum.inr r) (Sum.inl j₀)‖ ^ 2) = 0 := by
        simp [padIdentityBlock]
      rw [h1, h2, add_zero, hΦ.2.1.cvecL2NormSq_col j₀, Real.sqrt_one]
    | inr c =>
      rw [cvecL2Norm_def, cvecL2NormSq_def, Fintype.sum_sum_type]
      have h1 : (∑ i : m, ‖padIdentityBlock d Φ (Sum.inl i) (Sum.inr c)‖ ^ 2) = 0 := by
        simp [padIdentityBlock]
      have h2 : (∑ r : Fin d, ‖padIdentityBlock d Φ (Sum.inr r) (Sum.inr c)‖ ^ 2) = 1 := by
        have hite : ∀ r : Fin d, ‖padIdentityBlock d Φ (Sum.inr r) (Sum.inr c)‖ ^ 2 =
            if r = c then 1 else 0 := by
          intro r
          by_cases hrc : r = c <;> simp [padIdentityBlock, hrc]
        simp [hite]
      rw [h1, h2, zero_add, Real.sqrt_one]
  · let L₁ : Finset n := J₁.preimage Sum.inl Sum.inl_injective.injOn
    let L₂ : Finset n := J₂.preimage Sum.inl Sum.inl_injective.injOn
    have hLdisj : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_preimage.mp ha1)
        (Finset.mem_preimage.mp ha2)
    have hL₁c : L₁.card ≤ J₁.card := by
      have hmap : L₁.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ J₁ := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_preimage.mp ha
      simpa using Finset.card_le_card hmap
    have hL₂c : L₂.card ≤ J₂.card := by
      have hmap : L₂.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ J₂ := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_preimage.mp ha
      simpa using Finset.card_le_card hmap
    have hinner_eq :
        cvecInner (∑ j ∈ J₁, fun i ↦ padIdentityBlock d Φ i j)
          (∑ j ∈ J₂, fun i ↦ padIdentityBlock d Φ i j) =
          cvecInner (∑ j ∈ L₁, fun i ↦ Φ i j) (∑ j ∈ L₂, fun i ↦ Φ i j) := by
      rw [cvecInner_def, Fintype.sum_sum_type]
      have hinr : (∑ r : Fin d,
            (∑ j ∈ J₁, fun i ↦ padIdentityBlock d Φ i j) (Sum.inr r) *
              starRingEnd ℂ ((∑ j ∈ J₂, fun i ↦ padIdentityBlock d Φ i j) (Sum.inr r))) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr1 : Sum.inr r ∈ J₁
        · have hr2 : Sum.inr r ∉ J₂ := Finset.disjoint_left.mp hdisj hr1
          have hval2 : (∑ j ∈ J₂, fun i ↦ padIdentityBlock d Φ i j) (Sum.inr r) = 0 := by
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            cases j with
            | inl _ => rfl
            | inr c =>
              have hrc : r ≠ c := fun h ↦ hr2 (h ▸ hj)
              simp [padIdentityBlock, hrc]
          simp [hval2]
        · have hval1 : (∑ j ∈ J₁, fun i ↦ padIdentityBlock d Φ i j) (Sum.inr r) = 0 := by
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            cases j with
            | inl _ => rfl
            | inr c =>
              have hrc : r ≠ c := fun h ↦ hr1 (h ▸ hj)
              simp [padIdentityBlock, hrc]
          simp [hval1]
      rw [hinr, add_zero, cvecInner_def]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      have hsum_inl : ∀ (J : Finset (n ⊕ Fin d)),
          (∑ j ∈ J, fun i ↦ padIdentityBlock d Φ i j) (Sum.inl i₀) =
            ∑ j₀ ∈ J.preimage Sum.inl Sum.inl_injective.injOn, Φ i₀ j₀ := by
        intro J
        rw [Finset.sum_apply]
        have hsplit : (∑ j ∈ J, padIdentityBlock d Φ (Sum.inl i₀) j) =
            ∑ j ∈ (J.preimage Sum.inl Sum.inl_injective.injOn).map ⟨Sum.inl, Sum.inl_injective⟩,
              padIdentityBlock d Φ (Sum.inl i₀) j := by
          symm
          refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hxJ hxnot ↦ ?_)
          · rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
            exact Finset.mem_preimage.mp ha
          · cases x with
            | inl a =>
              exfalso
              exact hxnot (Finset.mem_map.mpr ⟨a, Finset.mem_preimage.mpr hxJ, rfl⟩)
            | inr _ => rfl
        rw [hsplit, Finset.sum_map]
        rfl
      rw [hsum_inl J₁, hsum_inl J₂, Finset.sum_apply, Finset.sum_apply]
    rw [hinner_eq]
    refine (hΦ.2.2 L₁ L₂ hLdisj (hL₁c.trans hJ₁) (hL₂c.trans hJ₂)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hΦ.1
    exact mul_le_mul (by exact_mod_cast hL₁c) (by exact_mod_cast hL₂c)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Flat-RIP Lifting Theorem**: if `Φ : Matrix m n ℂ` satisfies Flat-RIP of order `k ≥ 2 ^ 10`
with constant `δ`, then for every integer `s ≥ 1`, `Φ` satisfies Complex RIP of order `2 * s * k`
with distortion constant `44 * s * δ * log k` (unconditionally in the column count of `Φ`). -/
theorem IsFlatRestrictedIsometry.isComplexRestrictedIsometry
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {k s : ℕ} {δ : ℝ}
    (hk : 2 ^ 10 ≤ k) (hs : 1 ≤ s) (hΦ : Φ.IsFlatRestrictedIsometry k δ) :
    Φ.IsComplexRestrictedIsometry (2 * s * k) (44 * (s : ℝ) * δ * Real.log (k : ℝ)) := by
  let d : ℕ := 2 * s * k
  have hpad_flat : (padIdentityBlock d Φ).IsFlatRestrictedIsometry k δ :=
    isFlatRestrictedIsometry_padIdentityBlock d hΦ
  have hcard : 2 * s * k ≤ Fintype.card (n ⊕ Fin d) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hpad_rip := isComplexRestrictedIsometry_of_card_ge hk hs hpad_flat hcard
  have hsub_rip := hpad_rip.submatrixCols (e := Sum.inl) Sum.inl_injective
  have heq : (padIdentityBlock d Φ).submatrixCols Sum.inl = Φ.padZeroRows (Fin d) := by
    ext i j
    cases i <;> rfl
  rw [heq] at hsub_rip
  refine ⟨hsub_rip.1, fun x hx ↦ ?_⟩
  simpa only [cvecL2NormSq_padZeroRows_mulVec] using hsub_rip.2 x hx

/-- Mutual coherence `μ ≤ 1 / k` combined with the uniform disjoint flat bound `δ k` implies
Flat-RIP of order `k` with constant `√δ`. -/
theorem isFlatRestrictedIsometry_of_coherence_and_uniform
    {m n : Type*} [Fintype m] {Φ : Matrix m n ℂ} {k : ℕ} {μ δ : ℝ}
    (hk : 1 ≤ k) (hunit : Φ.IsUnitNormCols) (hcoh : Φ.IsCoherenceBounded μ)
    (hμ : μ ≤ 1 / (k : ℝ)) (hflat : Φ.IsUniformDisjointFlatBounded k δ) :
    Φ.IsFlatRestrictedIsometry k (Real.sqrt δ) := by
  refine ⟨Real.sqrt_nonneg δ, hunit, fun J₁ J₂ hdisj hJ₁ hJ₂ ↦ ?_⟩
  have h1 : ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖ ≤ δ * (k : ℝ) :=
    hflat.2 J₁ J₂ hdisj hJ₁ hJ₂
  have h2 : ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖ ≤
      (J₁.card : ℝ) * (J₂.card : ℝ) / (k : ℝ) := by
    rw [cvecInner_sum_left]
    have hpair : ‖∑ r ∈ J₁, cvecInner (fun i ↦ Φ i r) (∑ s ∈ J₂, fun i ↦ Φ i s)‖ ≤
        ∑ r ∈ J₁, ∑ s ∈ J₂, μ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      rw [cvecInner_sum_right]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
      exact hcoh.2 r s (fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ hs))
    simp only [Finset.sum_const, nsmul_eq_mul] at hpair
    calc ‖∑ r ∈ J₁, cvecInner (fun i ↦ Φ i r) (∑ s ∈ J₂, fun i ↦ Φ i s)‖
        ≤ (J₁.card : ℝ) * ((J₂.card : ℝ) * μ) := hpair
      _ = ((J₁.card : ℝ) * (J₂.card : ℝ)) * μ := by ring
      _ ≤ ((J₁.card : ℝ) * (J₂.card : ℝ)) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hμ (by positivity)
      _ = (J₁.card : ℝ) * (J₂.card : ℝ) / (k : ℝ) := by ring
  set L := ‖cvecInner (∑ j ∈ J₁, fun i ↦ Φ i j) (∑ j ∈ J₂, fun i ↦ Φ i j)‖
  have hL0 : 0 ≤ L := norm_nonneg _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsq : L ^ 2 ≤ δ * ((J₁.card : ℝ) * (J₂.card : ℝ)) := by
    calc L ^ 2 = L * L := sq L
      _ ≤ (δ * (k : ℝ)) * ((J₁.card : ℝ) * (J₂.card : ℝ) / (k : ℝ)) :=
          mul_le_mul h1 h2 hL0 (mul_nonneg hflat.1 hk_pos.le)
      _ = δ * ((J₁.card : ℝ) * (J₂.card : ℝ)) := by
          field_simp [hk_pos.ne']
  rw [← Real.sqrt_sq hL0, ← Real.sqrt_mul hflat.1]
  exact Real.sqrt_le_sqrt hsq

/-- **Coherence + Uniform Disjoint Flat-RIP Lifting**: for `k ≥ 2 ^ 10` and `s ≥ 1`, if `Φ` has
unit-norm columns, mutual coherence `μ ≤ 1 / k`, and disjoint flat-sum inner products bounded by
`δ k`, then `Φ` satisfies Complex RIP of order `2 * s * k` with constant
`44 * s * √δ * log k`. -/
theorem isComplexRestrictedIsometry_of_coherence_and_flat
    {m n : Type*} [Fintype m] [Fintype n] {Φ : Matrix m n ℂ} {k s : ℕ} {μ δ : ℝ}
    (hk : 2 ^ 10 ≤ k) (hs : 1 ≤ s) (hunit : Φ.IsUnitNormCols)
    (hcoh : Φ.IsCoherenceBounded μ) (hμ : μ ≤ 1 / (k : ℝ))
    (hflat : Φ.IsUniformDisjointFlatBounded k δ) :
    Φ.IsComplexRestrictedIsometry (2 * s * k)
      (44 * (s : ℝ) * Real.sqrt δ * Real.log (k : ℝ)) :=
  (isFlatRestrictedIsometry_of_coherence_and_uniform (by omega) hunit hcoh hμ
    hflat).isComplexRestrictedIsometry hk hs

/-- Concrete nontrivial witness at `k = 2 ^ 10` and `s = 1` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem flatRIP_witness_identity :
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := 1
    Φ.IsFlatRestrictedIsometry (2 ^ 10) 0 ∧
      Φ.IsComplexRestrictedIsometry (2 * 1 * 2 ^ 10) 0 := by
  intro Φ
  obtain ⟨hunit, hcc, _, _⟩ := complexRIP_witness_identity_two
  have hcoh0 : Φ.IsCoherenceBounded 0 := by
    rw [← columnCoherence_le_iff, hcc]
  have huf : Φ.IsUniformDisjointFlatBounded (2 ^ 10) 0 := by
    refine ⟨le_rfl, fun J₁ J₂ hdisj _ _ ↦ ?_⟩
    rw [cvecInner_sum_left]
    have h0 : (∑ r ∈ J₁, cvecInner (fun i ↦ Φ i r) (∑ s ∈ J₂, fun i ↦ Φ i s)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [cvecInner_sum_right]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hrs : r ≠ s := fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ hs)
      exact norm_le_zero_iff.mp (hcoh0.2 r s hrs)
    simp [h0]
  have hflat : Φ.IsFlatRestrictedIsometry (2 ^ 10) 0 := by
    simpa using isFlatRestrictedIsometry_of_coherence_and_uniform (k := 2 ^ 10) (by omega)
      hunit hcoh0 (by positivity) huf
  have hrip : Φ.IsComplexRestrictedIsometry (2 * 1 * 2 ^ 10) 0 := by
    simpa using hflat.isComplexRestrictedIsometry (s := 1) le_rfl le_rfl
  exact ⟨hflat, hrip⟩

end ComplexBlockAndAveraging

end Matrix

