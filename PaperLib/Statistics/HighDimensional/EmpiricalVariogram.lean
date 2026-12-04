/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Empirical Extremal Variogram and Second-Order Regular Variation

This module develops the finite-sample empirical extremal variogram estimator and the population
multivariate Pareto counterparts under standard Lean axioms.

Given `n` vector observations `X : Fin n → V → ℝ` and an exceedance count `k : ℕ`, each
coordinate marginal is empirically standardized via the `(n + 1)`-scaled empirical distribution
function `scaledEmpiricalCdf (fun s ↦ X s i) x = (n + 1)⁻¹ * ∑ s, 1_{(-∞, x]}(X s i)` (which
satisfies `(n + 1)⁻¹ ≤ 1 - scaledEmpiricalCdf (fun s ↦ X s i) x`, avoiding `log 0` degeneracy at
sample maxima). The rooted empirical extremal variogram `empiricalExtremalVariogramRooted X k m`
at root `m : V` evaluates `ProbabilityTheory.sampleVariance` of the pairwise log-survival
differences `log (1 - F̂_{n+1,i}(X_t(i))) - log (1 - F̂_{n+1,j}(X_t(j)))` over strict exceedance
indices `t ∈ exceedanceIndices X k m`, i.e., `1 - k / n < empiricalCdfOfFintype (X · m) (X t m)`.
Averaging over all root nodes `m ∈ V` yields the symmetric, zero-diagonal, entrywise nonnegative
matrix estimator `empiricalExtremalVariogram X k`.

We also define the generalized root-normalized multivariate tail exceedance ratio `tailLimitRatio`
on arbitrary finite coordinate subsets `S : Finset V` and threshold vectors `x : V → ℝ`, the
population extremal variogram matrices `extremalVariogramRooted` and `extremalVariogram`, and
the second-order regular variation condition `IsSecondOrderRegularVariation`.

## Main declarations

- `PaperLib.Statistics.scaledEmpiricalCdf`: `(n + 1)`-scaled empirical CDF bounded away from `1`.
- `PaperLib.Statistics.exceedanceIndices`, `PaperLib.Statistics.mem_exceedanceIndices_iff`,
  `PaperLib.Statistics.card_exceedanceIndices_of_injective`: strict exceedance index set at root
  node `m` (empty for `k = 0`, cardinality `k` for tie-free coordinates with `k ≤ n`).
- `PaperLib.Statistics.empiricalExtremalVariogramRooted`,
  `PaperLib.Statistics.empiricalExtremalVariogram`: rooted and node-averaged empirical extremal
  variogram matrices, with symmetry, zero-diagonal, nonnegativity, permutation invariance, node
  relabeling, and measurability theorems.
- `PaperLib.Statistics.tailLimitRatio`, `PaperLib.Statistics.extremalVariogramRooted`,
  `PaperLib.Statistics.extremalVariogram`: root-normalized tail limit ratio on finite subsets
  `S : Finset V` and multivariate Pareto variogram matrices.
- `PaperLib.Statistics.IsSecondOrderRegularVariation`: second-order regular variation condition on
  continuous marginal distribution functions and tail exceedance probabilities.
- `PaperLib.Statistics.exists_empiricalExtremalVariogram_pos_and_zero_fin_two`,
  `PaperLib.Statistics.exists_isSecondOrderRegularVariation_comonotonic`: non-vacuity and
  separation theorems.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Matrix ProbabilityTheory Topology

namespace PaperLib.Statistics

/-! ### 1. Empirical Extremal Variogram Matrices -/

section EmpiricalVariogramDefs

variable {V V' : Type*}

/-- The `(n + 1)`-scaled empirical cumulative distribution function of a finite real sample
`x : Fin n → ℝ`, given by `(n + 1)⁻¹ * ∑ s, 1_{(-∞, t]}(x s)`. Because the sum is at most `n`,
`(n + 1)⁻¹ ≤ 1 - scaledEmpiricalCdf x t` holds everywhere, preventing `log 0` degeneracy at
sample maxima. -/
@[expose] def scaledEmpiricalCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ s : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x s)

/-- Pointwise evaluation of `scaledEmpiricalCdf`. -/
lemma scaledEmpiricalCdf_apply {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    scaledEmpiricalCdf x t =
      ((n : ℝ) + 1)⁻¹ * ∑ s : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x s) :=
  rfl

/-- For `n = 0`, `scaledEmpiricalCdf` vanishes identically. -/
@[simp, grind =]
lemma scaledEmpiricalCdf_zero (x : Fin 0 → ℝ) (t : ℝ) : scaledEmpiricalCdf x t = 0 := by
  simp [scaledEmpiricalCdf]

/-- Nonnegativity of `scaledEmpiricalCdf`. -/
lemma scaledEmpiricalCdf_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ scaledEmpiricalCdf x t := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ ?_)
  by_cases hs : x s ≤ t <;> simp [hs]

/-- Uniform upper bound `scaledEmpiricalCdf x t ≤ n / (n + 1)`. -/
lemma scaledEmpiricalCdf_le {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    scaledEmpiricalCdf x t ≤ (n : ℝ) / ((n : ℝ) + 1) := by
  have hsum : ∑ s : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x s) ≤ (n : ℝ) := by
    calc ∑ s : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x s)
        ≤ ∑ _s : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          by_cases hs : x s ≤ t <;> simp [hs]
      _ = (n : ℝ) := by simp
  rw [scaledEmpiricalCdf, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Every survival probability `1 - scaledEmpiricalCdf x t` is at least `(n + 1)⁻¹`. -/
lemma inv_le_one_sub_scaledEmpiricalCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    ((n : ℝ) + 1)⁻¹ ≤ 1 - scaledEmpiricalCdf x t := by
  have hle := scaledEmpiricalCdf_le x t
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 - (n : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by
    field_simp [hpos.ne']
    ring
  linarith

/-- Every survival probability `1 - scaledEmpiricalCdf x t` is strictly positive. -/
theorem one_sub_scaledEmpiricalCdf_pos {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    0 < 1 - scaledEmpiricalCdf x t :=
  lt_of_lt_of_le (by positivity) (inv_le_one_sub_scaledEmpiricalCdf x t)

/-- Monotonicity of `scaledEmpiricalCdf`. -/
theorem monotone_scaledEmpiricalCdf {n : ℕ} (x : Fin n → ℝ) :
    Monotone (scaledEmpiricalCdf x) := by
  intro a b hab
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
  by_cases ha : x s ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : x s ≤ b <;> simp [ha, hb]

/-- Reindexing a sample along an equivalence leaves `scaledEmpiricalCdf` unchanged. -/
@[simp]
lemma scaledEmpiricalCdf_comp_equiv {n n' : ℕ} (e : Fin n' ≃ Fin n)
    (x : Fin n → ℝ) (t : ℝ) :
    scaledEmpiricalCdf (x ∘ e) t = scaledEmpiricalCdf x t := by
  have hcard : n' = n := by simpa using Fintype.card_congr e
  subst hcard
  simp only [scaledEmpiricalCdf]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Relation between `scaledEmpiricalCdf` and `empiricalCdfOfFintype` on nonempty samples. -/
lemma scaledEmpiricalCdf_eq_mul_empiricalCdfOfFintype {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) (t : ℝ) :
    scaledEmpiricalCdf x t = ((n : ℝ) / ((n : ℝ) + 1)) * empiricalCdfOfFintype x t := by
  have hn : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by simpa using (Fintype.card_ne_zero (α := Fin n)))
  rw [scaledEmpiricalCdf, empiricalCdfOfFintype_apply, Fintype.card_fin]
  field_simp [hn]

/-- Exceedance index set at root coordinate `m : V` consisting of sample indices `t : Fin n`
whose empirical coordinate CDF satisfies `1 - k / n < empiricalCdfOfFintype (X · m) (X t m)`
(empty when `n = 0` or `k = 0`). -/
def exceedanceIndices {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) (m : V) : Finset (Fin n) :=
  if hn : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    @Finset.filter _ (fun t : Fin n ↦
      1 - (k : ℝ) / (n : ℝ) < empiricalCdfOfFintype (fun s : Fin n ↦ X s m) (X t m))
      (Classical.decPred _) Finset.univ
  else ∅

/-- When `n = 0`, `exceedanceIndices X k m` is empty. -/
@[simp, grind =]
lemma exceedanceIndices_zero (X : Fin 0 → V → ℝ) (k : ℕ) (m : V) :
    exceedanceIndices X k m = ∅ := by
  simp [exceedanceIndices]

/-- Membership characterization for `exceedanceIndices` on nonempty sample sizes `Fin n`. -/
@[simp, grind =]
lemma mem_exceedanceIndices_iff {n : ℕ} [Nonempty (Fin n)] (X : Fin n → V → ℝ)
    (k : ℕ) (m : V) (t : Fin n) :
    t ∈ exceedanceIndices X k m ↔
      1 - (k : ℝ) / (n : ℝ) < empiricalCdfOfFintype (fun s : Fin n ↦ X s m) (X t m) := by
  have hn : 0 < n := Nat.zero_lt_of_lt t.isLt
  simp [exceedanceIndices, hn]

/-- When `k = 0`, `exceedanceIndices X 0 m` is empty. -/
@[simp, grind =]
lemma exceedanceIndices_zero_count {n : ℕ} (X : Fin n → V → ℝ) (m : V) :
    exceedanceIndices X 0 m = ∅ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ext t
    rw [mem_exceedanceIndices_iff]
    simp only [Nat.cast_zero, zero_div, sub_zero, Finset.notMem_empty, iff_false, not_lt]
    exact empiricalCdfOfFintype_le_one _ _

/-- When `n ≤ k`, every sample index belongs to `exceedanceIndices X k m`. -/
lemma exceedanceIndices_eq_univ_of_le {n : ℕ} (X : Fin n → V → ℝ) {k : ℕ}
    (hk : n ≤ k) (m : V) :
    exceedanceIndices X k m = Finset.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext t; exact Fin.elim0 t
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    ext t
    simp only [Finset.mem_univ, iff_true, mem_exceedanceIndices_iff]
    have h1 : (1 : ℝ) / (n : ℝ) ≤
        empiricalCdfOfFintype (fun s : Fin n ↦ X s m) (X t m) := by
      have hsingle : (1 : ℝ) ≤
          ∑ s : Fin n, (Set.Iic (X t m)).indicator (1 : ℝ → ℝ) (X s m) := by
        have ht_val : (Set.Iic (X t m)).indicator (1 : ℝ → ℝ) (X t m) = 1 := by simp
        rw [← ht_val]
        exact Finset.single_le_sum
          (f := fun s : Fin n ↦ (Set.Iic (X t m)).indicator (1 : ℝ → ℝ) (X s m))
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (Finset.mem_univ t)
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin, one_div]
      simpa using mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle_zero : 1 - (k : ℝ) / (n : ℝ) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hn_pos, one_mul]
      exact_mod_cast hk
    exact lt_of_le_of_lt hle_zero (lt_of_lt_of_le (by positivity) h1)

/-- Reindexing sample times along an equivalence `e : Fin n' ≃ Fin n` transports
`exceedanceIndices` via `e`. -/
lemma mem_exceedanceIndices_comp_equiv {n n' : ℕ}
    (e : Fin n' ≃ Fin n) (X : Fin n → V → ℝ) (k : ℕ) (m : V) (t : Fin n') :
    t ∈ exceedanceIndices (X ∘ e) k m ↔ e t ∈ exceedanceIndices X k m := by
  have hn : n' = n := by simpa using Fintype.card_congr e
  subst hn
  have : Nonempty (Fin n') := ⟨t⟩
  rw [mem_exceedanceIndices_iff, mem_exceedanceIndices_iff]
  have hcomp : (fun s : Fin n' ↦ (X ∘ e) s m) = (fun s : Fin n' ↦ X s m) ∘ e := rfl
  rw [hcomp, empiricalCdfOfFintype_comp_equiv]
  rfl

/-- For tie-free coordinate values `X · m` and `k ≤ n`, `exceedanceIndices X k m` contains
exactly `k` indices. -/
theorem card_exceedanceIndices_of_injective {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) (m : V)
    (hinj : Function.Injective (fun t : Fin n ↦ X t m)) (hk : k ≤ n) :
    (exceedanceIndices X k m).card = k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hk]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    classical
    let rk : Fin n → ℕ := fun t ↦ (Finset.univ.filter fun s : Fin n ↦ X s m < X t m).card
    have hrk_lt : ∀ t : Fin n, rk t < n := fun t ↦ by
      have hssub : (Finset.univ.filter fun s : Fin n ↦ X s m < X t m) ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro huniv
        have htmem : t ∈ Finset.univ.filter fun s : Fin n ↦ X s m < X t m := by
          rw [huniv]; exact Finset.mem_univ t
        exact (Finset.mem_filter.mp htmem).2.false
      simpa [rk] using Finset.card_lt_card hssub
    have hrk_strict : ∀ {a b : Fin n}, X a m < X b m → rk a < rk b := fun {a b} hab ↦ by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, ?_⟩
        simp
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, hs.2.trans hab⟩
    have hrk_inj : Function.Injective (fun t : Fin n ↦ (⟨rk t, hrk_lt t⟩ : Fin n)) := by
      intro a b hab
      have heq : rk a = rk b := congrArg Fin.val hab
      rcases lt_trichotomy (X a m) (X b m) with hlt | hval | hgt
      · exact absurd heq (hrk_strict hlt).ne
      · exact hinj hval
      · exact absurd heq (hrk_strict hgt).ne'
    let e : Fin n ≃ Fin n := Equiv.ofBijective (fun t ↦ ⟨rk t, hrk_lt t⟩)
      (Finite.injective_iff_bijective.mp hrk_inj)
    have hcount_eq : ∀ t : Fin n,
        ∑ s : Fin n, (Set.Iic (X t m)).indicator (1 : ℝ → ℝ) (X s m) = (rk t : ℝ) + 1 := by
      intro t
      have hfilt : (Finset.univ.filter fun s : Fin n ↦ X s m ≤ X t m) =
          insert t (Finset.univ.filter fun s : Fin n ↦ X s m < X t m) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (hinj heq)
        · rintro (rfl | hlt)
          · exact le_rfl
          · exact hlt.le
      have hnot : t ∉ (Finset.univ.filter fun s : Fin n ↦ X s m < X t m) := by simp
      have hsum :
          ∑ s : Fin n, (Set.Iic (X t m)).indicator (1 : ℝ → ℝ) (X s m) =
            ((Finset.univ.filter fun s : Fin n ↦ X s m ≤ X t m).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : X s m ≤ X t m <;> simp [hs]
      rw [hsum, hfilt, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    have hmem_rk : ∀ t : Fin n,
        t ∈ exceedanceIndices X k m ↔ n - k ≤ rk t := by
      intro t
      rw [mem_exceedanceIndices_iff, empiricalCdfOfFintype_apply, Fintype.card_fin, hcount_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) by
        field_simp [hn_pos.ne'], ← div_eq_inv_mul, div_lt_div_iff_of_pos_right hn_pos]
      have hnat : (n : ℝ) - (k : ℝ) < (rk t : ℝ) + 1 ↔ n - k ≤ rk t := by
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
        rw [← hsub]
        norm_cast
        omega
      exact hnat
    have hbij_card : (exceedanceIndices X k m).card =
        (Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1).card := by
      refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_rk t).mp ht⟩
      · intro a _ b _ hab
        exact e.injective hab
      · intro j hj
        refine ⟨e.symm j, (hmem_rk (e.symm j)).mpr ?_, e.apply_symm_apply j⟩
        have hj_ge : n - k ≤ j.1 := (Finset.mem_filter.mp hj).2
        have heval : rk (e.symm j) = j.1 := congrArg Fin.val (e.apply_symm_apply j)
        rw [heval]
        exact hj_ge
    rw [hbij_card]
    have hset_eq : (Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1) =
        Finset.univ.filter fun j : Fin n ↦ j.1 ∈ Finset.Ico (n - k) n := by
      ext j
      simp
    rw [hset_eq]
    have hcard_ico : (Finset.univ.filter fun j : Fin n ↦ j.1 ∈ Finset.Ico (n - k) n).card =
        (Finset.Ico (n - k) n).card := by
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro x hx
        have hlt : x < n := (Finset.mem_Ico.mp hx).2
        exact ⟨⟨x, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [hcard_ico, Nat.card_Ico]
    omega

/-- Rooted empirical extremal variogram matrix `Γ̂^{(m)}` at node `m : V`: for `0 < n`, its
`(i, j)` entry is the sample variance of
`log (1 - scaledEmpiricalCdf (X · i) (X t i)) - log (1 - scaledEmpiricalCdf (X · j) (X t j))`
over indices `t ∈ exceedanceIndices X k m`, and `0` when `n = 0`. -/
def empiricalExtremalVariogramRooted {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) (m : V) :
    Matrix V V ℝ :=
  if hn : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    Matrix.of fun i j ↦
      sampleVariance (fun t : exceedanceIndices X k m ↦
        Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s i) (X t.1 i)) -
          Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s j) (X t.1 j)))
  else 0

/-- When `n = 0`, `empiricalExtremalVariogramRooted` vanishes identically. -/
@[simp, grind =]
lemma empiricalExtremalVariogramRooted_zero (X : Fin 0 → V → ℝ) (k : ℕ) (m : V) :
    empiricalExtremalVariogramRooted X k m = 0 := by
  simp [empiricalExtremalVariogramRooted]

/-- When `k = 0`, `empiricalExtremalVariogramRooted` vanishes identically. -/
@[simp, grind =]
lemma empiricalExtremalVariogramRooted_zero_count {n : ℕ} (X : Fin n → V → ℝ) (m : V) :
    empiricalExtremalVariogramRooted X 0 m = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · ext i j
    simp only [empiricalExtremalVariogramRooted, hn, ↓reduceDIte, Matrix.of_apply,
      Matrix.zero_apply]
    have hempty : IsEmpty (exceedanceIndices X 0 m) := by
      rw [exceedanceIndices_zero_count]
      infer_instance
    exact sampleVariance_of_isEmpty _

/-- Entrywise evaluation of `empiricalExtremalVariogramRooted` for nonempty sample sizes
`Fin n`. -/
@[simp, grind =]
lemma empiricalExtremalVariogramRooted_apply {n : ℕ} [Nonempty (Fin n)]
    (X : Fin n → V → ℝ) (k : ℕ) (m i j : V) :
    empiricalExtremalVariogramRooted X k m i j =
      sampleVariance (fun t : exceedanceIndices X k m ↦
        Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s i) (X t.1 i)) -
          Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s j) (X t.1 j))) := by
  have hn : 0 < n := by
    have h : 0 < Fintype.card (Fin n) := Fintype.card_pos
    simpa using h
  simp [empiricalExtremalVariogramRooted, hn]

/-- Entrywise swap symmetry of `empiricalExtremalVariogramRooted`. -/
theorem empiricalExtremalVariogramRooted_comm {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ)
    (m i j : V) :
    empiricalExtremalVariogramRooted X k m i j =
      empiricalExtremalVariogramRooted X k m j i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [empiricalExtremalVariogramRooted_apply, empiricalExtremalVariogramRooted_apply]
    have hneg :
        (fun t : exceedanceIndices X k m ↦
          Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s i) (X t.1 i)) -
            Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s j) (X t.1 j))) =
          -(fun t : exceedanceIndices X k m ↦
            Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s j) (X t.1 j)) -
              Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s i) (X t.1 i))) := by
      ext t
      simp [neg_sub]
    rw [hneg, sampleVariance_neg]

/-- Matrix symmetry of `empiricalExtremalVariogramRooted`. -/
theorem empiricalExtremalVariogramRooted_symm {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) (m : V) :
    (empiricalExtremalVariogramRooted X k m).IsSymm := by
  ext i j
  exact empiricalExtremalVariogramRooted_comm X k m j i

/-- Every diagonal entry of `empiricalExtremalVariogramRooted` vanishes. -/
theorem empiricalExtremalVariogramRooted_diag {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) (m i : V) :
    empiricalExtremalVariogramRooted X k m i i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [empiricalExtremalVariogramRooted_apply]
    simp [sub_self]

/-- Every entry of `empiricalExtremalVariogramRooted` is nonnegative. -/
theorem empiricalExtremalVariogramRooted_nonneg {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ)
    (m i j : V) :
    0 ≤ empiricalExtremalVariogramRooted X k m i j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [empiricalExtremalVariogramRooted_apply]
    exact sampleVariance_nonneg _

/-- Permutation invariance of `empiricalExtremalVariogramRooted` under reindexing sample times. -/
@[simp]
theorem empiricalExtremalVariogramRooted_comp_equiv {n n' : ℕ} (e : Fin n' ≃ Fin n)
    (X : Fin n → V → ℝ) (k : ℕ) (m : V) :
    empiricalExtremalVariogramRooted (X ∘ e) k m = empiricalExtremalVariogramRooted X k m := by
  have hcard : n' = n := by simpa using Fintype.card_congr e
  subst hcard
  rcases Nat.eq_zero_or_pos n' with rfl | hn
  · simp
  · have : Nonempty (Fin n') := ⟨⟨0, hn⟩⟩
    ext i j
    rw [empiricalExtremalVariogramRooted_apply, empiricalExtremalVariogramRooted_apply]
    let eS : exceedanceIndices (X ∘ e) k m ≃ exceedanceIndices X k m :=
      { toFun := fun t ↦ ⟨e t.1, (mem_exceedanceIndices_comp_equiv e X k m t.1).mp t.2⟩
        invFun := fun t ↦ ⟨e.symm t.1, (mem_exceedanceIndices_comp_equiv e X k m (e.symm t.1)).mpr
          (by simp)⟩
        left_inv := fun t ↦ Subtype.ext (e.symm_apply_apply t.1)
        right_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1) }
    have hci : (fun x : ℝ ↦ scaledEmpiricalCdf (fun s : Fin n' ↦ (X ∘ e) s i) x) =
        scaledEmpiricalCdf (fun s : Fin n' ↦ X s i) :=
      funext fun x ↦ scaledEmpiricalCdf_comp_equiv e (fun s : Fin n' ↦ X s i) x
    have hcj : (fun x : ℝ ↦ scaledEmpiricalCdf (fun s : Fin n' ↦ (X ∘ e) s j) x) =
        scaledEmpiricalCdf (fun s : Fin n' ↦ X s j) :=
      funext fun x ↦ scaledEmpiricalCdf_comp_equiv e (fun s : Fin n' ↦ X s j) x
    have hfun :
        (fun t : exceedanceIndices (X ∘ e) k m ↦
          Real.log (1 - scaledEmpiricalCdf (fun s : Fin n' ↦ (X ∘ e) s i) ((X ∘ e) t.1 i)) -
            Real.log (1 - scaledEmpiricalCdf
              (fun s : Fin n' ↦ (X ∘ e) s j) ((X ∘ e) t.1 j))) =
          (fun t : exceedanceIndices X k m ↦
            Real.log (1 - scaledEmpiricalCdf (fun s : Fin n' ↦ X s i) (X t.1 i)) -
              Real.log (1 - scaledEmpiricalCdf (fun s : Fin n' ↦ X s j) (X t.1 j))) ∘
            eS := by
      ext t
      exact congrArg₂ (· - ·)
        (congrArg Real.log (congrArg (1 - ·) (congrFun hci ((X ∘ e) t.1 i))))
        (congrArg Real.log (congrArg (1 - ·) (congrFun hcj ((X ∘ e) t.1 j))))
    rw [hfun, sampleVariance_comp_equiv]

/-- The averaged empirical extremal variogram matrix `Γ̂ := |V|⁻¹ • ∑ m, Γ̂^{(m)}`. -/
def empiricalExtremalVariogram [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) :
    Matrix V V ℝ :=
  ((Fintype.card V : ℝ)⁻¹) • ∑ m : V, empiricalExtremalVariogramRooted X k m

/-- Entrywise evaluation of `PaperLib.Statistics.empiricalExtremalVariogram`. -/
@[simp, grind =]
lemma empiricalExtremalVariogram_apply [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ)
    (i j : V) :
    empiricalExtremalVariogram X k i j =
      ((Fintype.card V : ℝ)⁻¹) * ∑ m : V, empiricalExtremalVariogramRooted X k m i j := by
  rw [empiricalExtremalVariogram, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]

/-- When `n = 0`, `empiricalExtremalVariogram` vanishes identically. -/
@[simp, grind =]
lemma empiricalExtremalVariogram_zero [Fintype V] (X : Fin 0 → V → ℝ) (k : ℕ) :
    empiricalExtremalVariogram X k = 0 := by
  simp [empiricalExtremalVariogram]

/-- When `k = 0`, `empiricalExtremalVariogram` vanishes identically. -/
@[simp, grind =]
lemma empiricalExtremalVariogram_zero_count [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) :
    empiricalExtremalVariogram X 0 = 0 := by
  simp [empiricalExtremalVariogram]

/-- Entrywise swap symmetry of `empiricalExtremalVariogram`. -/
theorem empiricalExtremalVariogram_comm [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ)
    (i j : V) :
    empiricalExtremalVariogram X k i j = empiricalExtremalVariogram X k j i := by
  simp only [empiricalExtremalVariogram_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact empiricalExtremalVariogramRooted_comm X k m i j

/-- Matrix symmetry of `empiricalExtremalVariogram`. -/
theorem isSymm_empiricalExtremalVariogram [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) :
    (empiricalExtremalVariogram X k).IsSymm := by
  ext i j
  exact empiricalExtremalVariogram_comm X k j i

/-- Every diagonal entry of `empiricalExtremalVariogram` vanishes. -/
theorem diag_empiricalExtremalVariogram [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ)
    (i : V) :
    empiricalExtremalVariogram X k i i = 0 := by
  rw [empiricalExtremalVariogram_apply,
    Finset.sum_congr rfl fun m _ ↦ empiricalExtremalVariogramRooted_diag X k m i]
  simp

/-- Every entry of `empiricalExtremalVariogram` is nonnegative. -/
theorem nonneg_empiricalExtremalVariogram [Fintype V] {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ)
    (i j : V) :
    0 ≤ empiricalExtremalVariogram X k i j := by
  rw [empiricalExtremalVariogram_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun m _ ↦ empiricalExtremalVariogramRooted_nonneg X k m i j)

/-- Permutation invariance of `empiricalExtremalVariogram` under reindexing sample times. -/
@[simp]
theorem empiricalExtremalVariogram_comp_equiv [Fintype V] {n n' : ℕ} (e : Fin n' ≃ Fin n)
    (X : Fin n → V → ℝ) (k : ℕ) :
    empiricalExtremalVariogram (X ∘ e) k = empiricalExtremalVariogram X k := by
  simp [empiricalExtremalVariogram]

/-- Reindexing nodes along an equivalence `e : V' ≃ V` transforms `empiricalExtremalVariogram`
by congruence. -/
theorem empiricalExtremalVariogram_reindex_nodes [Fintype V] [Fintype V'] (e : V' ≃ V)
    {n : ℕ} (X : Fin n → V → ℝ) (k : ℕ) (i j : V') :
    empiricalExtremalVariogram (fun t v' ↦ X t (e v')) k i j =
      empiricalExtremalVariogram X k (e i) (e j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp only [empiricalExtremalVariogram_apply, Fintype.card_congr e]
    congr 1
    refine Fintype.sum_equiv e _ _ fun m' ↦ ?_
    rw [empiricalExtremalVariogramRooted_apply, empiricalExtremalVariogramRooted_apply]
    let eS : exceedanceIndices (fun t v' ↦ X t (e v')) k m' ≃
        exceedanceIndices X k (e m') :=
      { toFun := fun t ↦ ⟨t.1, (mem_exceedanceIndices_iff X k (e m') t.1).mpr
          ((mem_exceedanceIndices_iff (fun t v' ↦ X t (e v')) k m' t.1).mp t.2)⟩
        invFun := fun t ↦ ⟨t.1, (mem_exceedanceIndices_iff (fun t v' ↦ X t (e v')) k m' t.1).mpr
          ((mem_exceedanceIndices_iff X k (e m') t.1).mp t.2)⟩
        left_inv := fun t ↦ Subtype.ext rfl
        right_inv := fun t ↦ Subtype.ext rfl }
    have hfun :
        (fun t : exceedanceIndices (fun t v' ↦ X t (e v')) k m' ↦
          Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s (e i)) (X t.1 (e i))) -
            Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s (e j)) (X t.1 (e j)))) =
          (fun t : exceedanceIndices X k (e m') ↦
            Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s (e i)) (X t.1 (e i))) -
              Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s (e j)) (X t.1 (e j)))) ∘
            eS := rfl
    rw [hfun, sampleVariance_comp_equiv]

end EmpiricalVariogramDefs

/-! ### 2. Borel Measurability of Empirical Extremal Variograms -/

section EmpiricalVariogramMeasurability

private lemma measurable_empiricalCdfOfFintype_eval {V Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [Nonempty (Fin n)] {X : Fin n → Ω → V → ℝ}
    (hX : ∀ t, Measurable (X t)) (i : V) (t : Fin n) :
    Measurable (fun ω ↦ empiricalCdfOfFintype (fun s : Fin n ↦ X s ω i) (X t ω i)) := by
  simp only [empiricalCdfOfFintype_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ ↦ ?_)
  have hind :
      (fun ω ↦ (Set.Iic (X t ω i)).indicator (1 : ℝ → ℝ) (X s ω i)) =
        fun ω ↦ if X s ω i ≤ X t ω i then (1 : ℝ) else 0 := by
    ext ω
    by_cases h : X s ω i ≤ X t ω i <;> simp [h]
  rw [hind]
  have hle : MeasurableSet {ω : Ω | X s ω i ≤ X t ω i} :=
    measurableSet_le ((measurable_pi_apply i).comp (hX s))
      ((measurable_pi_apply i).comp (hX t))
  exact Measurable.ite hle measurable_const measurable_const

private lemma measurable_scaledEmpiricalCdf_eval {V Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [Nonempty (Fin n)] {X : Fin n → Ω → V → ℝ}
    (hX : ∀ t, Measurable (X t)) (i : V) (t : Fin n) :
    Measurable (fun ω ↦ scaledEmpiricalCdf (fun s : Fin n ↦ X s ω i) (X t ω i)) := by
  simp_rw [scaledEmpiricalCdf_eq_mul_empiricalCdfOfFintype]
  exact measurable_const.mul (measurable_empiricalCdfOfFintype_eval hX i t)

private lemma sampleVariance_coe_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    sampleVariance (fun t : s ↦ g t.1) =
      (∑ t ∈ s, (g t - (∑ u ∈ s, g u) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) := by
  have hmean : sampleMean (fun t : s ↦ g t.1) = (∑ u ∈ s, g u) / (s.card : ℝ) := by
    rw [sampleMean_def, Fintype.card_coe]
    exact congrArg (· / (s.card : ℝ)) (Finset.sum_coe_sort s g)
  rw [sampleVariance_def, sampleCentralMoment_def, Fintype.card_coe, hmean]
  exact congrArg (· / (s.card : ℝ))
    (Finset.sum_coe_sort s (fun t ↦ (g t - (∑ u ∈ s, g u) / (s.card : ℝ)) ^ 2))

private lemma measurable_sampleVariance_filter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Fin n → Prop} (hp : ∀ t : Fin n, MeasurableSet {ω | p ω t})
    {g : Ω → Fin n → ℝ} (hg : ∀ t : Fin n, Measurable (fun ω ↦ g ω t)) :
    Measurable (fun ω ↦
      sampleVariance (fun t : @Finset.filter (Fin n) (p ω) (Classical.decPred _) Finset.univ ↦
        g ω t.1)) := by
  classical
  let S : Ω → Finset (Fin n) := fun ω ↦ Finset.filter (p ω) Finset.univ
  have hcard : Measurable (fun ω ↦ ((S ω).card : ℝ)) := by
    have hsum : (fun ω ↦ ((S ω).card : ℝ)) =
        fun ω ↦ ∑ t : Fin n, if p ω t then (1 : ℝ) else 0 := by
      ext ω
      simp only [S, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      Measurable.ite (hp t) measurable_const measurable_const
  have hsum_g : Measurable (fun ω ↦ ∑ t ∈ S ω, g ω t) := by
    have hsum : (fun ω ↦ ∑ t ∈ S ω, g ω t) =
        fun ω ↦ ∑ t : Fin n, if p ω t then g ω t else 0 := by
      ext ω
      simp only [S, Finset.sum_filter]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      Measurable.ite (hp t) (hg t) measurable_const
  have hmean : Measurable (fun ω ↦ (∑ u ∈ S ω, g ω u) / ((S ω).card : ℝ)) :=
    hsum_g.div hcard
  have hvar_eq :
      (fun ω ↦ sampleVariance (fun t : @Finset.filter (Fin n) (p ω)
          (Classical.decPred _) Finset.univ ↦ g ω t.1)) =
        fun ω ↦ (∑ t : Fin n, if p ω t then
          (g ω t - (∑ u ∈ S ω, g ω u) / ((S ω).card : ℝ)) ^ 2 else 0) / ((S ω).card : ℝ) := by
    ext ω
    have hsub : (@Finset.filter (Fin n) (p ω) (Classical.decPred _) Finset.univ) = S ω := by
      congr 1
    rw [hsub, sampleVariance_coe_finset]
    congr 1
    simp only [S, Finset.sum_filter]
  rw [hvar_eq]
  refine (Finset.measurable_sum Finset.univ fun t _ ↦ ?_).div hcard
  exact Measurable.ite (hp t) (((hg t).sub hmean).pow_const 2) measurable_const

/-- For measurable sample vectors `X t : Ω → V → ℝ`, each entry `(i, j)` of the rooted empirical
extremal variogram is Borel measurable on `Ω`. -/
theorem measurable_empiricalExtremalVariogramRooted_apply {V Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Fin n → Ω → V → ℝ} (hX : ∀ t, Measurable (X t)) (k : ℕ) (m i j : V) :
    Measurable (fun ω ↦
      empiricalExtremalVariogramRooted (fun t : Fin n ↦ X t ω) k m i j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [measurable_const]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let p : Ω → Fin n → Prop := fun ω t ↦
      1 - (k : ℝ) / (n : ℝ) < empiricalCdfOfFintype (fun s : Fin n ↦ X s ω m) (X t ω m)
    let g : Ω → Fin n → ℝ := fun ω t ↦
      Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s ω i) (X t ω i)) -
        Real.log (1 - scaledEmpiricalCdf (fun s : Fin n ↦ X s ω j) (X t ω j))
    have h_eq :
        (fun ω ↦ empiricalExtremalVariogramRooted (fun t : Fin n ↦ X t ω) k m i j) =
          fun ω ↦ sampleVariance
            (fun t : @Finset.filter (Fin n) (p ω) (Classical.decPred _) Finset.univ ↦
              g ω t.1) := by
      ext ω
      rw [empiricalExtremalVariogramRooted_apply]
      have hS : exceedanceIndices (fun t : Fin n ↦ X t ω) k m =
          @Finset.filter (Fin n) (p ω) (Classical.decPred _) Finset.univ := by
        rw [exceedanceIndices]
        exact dite_eq_left hn
      have hcong : ∀ {s₁ s₂ : Finset (Fin n)} (hs : s₁ = s₂) (f₁ : s₁ → ℝ) (f₂ : s₂ → ℝ),
          (∀ t : Fin n, ∀ h1 : t ∈ s₁, ∀ h2 : t ∈ s₂, f₁ ⟨t, h1⟩ = f₂ ⟨t, h2⟩) →
          sampleVariance f₁ = sampleVariance f₂ := by
        rintro s₁ _ rfl f₁ f₂ hf
        congr 1
        ext t
        exact hf t.1 t.2 t.2
      exact hcong hS _ _ fun t _ _ ↦ rfl
    rw [h_eq]
    refine measurable_sampleVariance_filter (fun t ↦ ?_) (fun t ↦ ?_)
    · exact measurableSet_lt measurable_const (measurable_empiricalCdfOfFintype_eval hX m t)
    · exact ((measurable_const.sub (measurable_scaledEmpiricalCdf_eval hX i t)).log).sub
        ((measurable_const.sub (measurable_scaledEmpiricalCdf_eval hX j t)).log)

/-- For measurable sample vectors `X t : Ω → V → ℝ`, each entry `(i, j)` of the averaged
empirical extremal variogram is Borel measurable on `Ω`. -/
theorem measurable_empiricalExtremalVariogram_apply {V Ω : Type*} [MeasurableSpace Ω]
    [Fintype V] {n : ℕ} {X : Fin n → Ω → V → ℝ} (hX : ∀ t, Measurable (X t))
    (k : ℕ) (i j : V) :
    Measurable (fun ω ↦ empiricalExtremalVariogram (fun t : Fin n ↦ X t ω) k i j) := by
  simp_rw [empiricalExtremalVariogram_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ ↦
    measurable_empiricalExtremalVariogramRooted_apply hX k m i j)

end EmpiricalVariogramMeasurability

/-! ### 3. Population Tail Limit Ratio and Extremal Variogram Matrices -/

section PopulationVariogram

variable {V : Type*}

/-- Root-normalized multivariate Pareto tail exceedance ratio on a finite coordinate subset
`S : Finset V` with threshold vector `x : V → ℝ` relative to root coordinate `m : V`:
`ν.real {y | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v} / ν.real {y | 1 < y m}`.
Guarding each coordinate with `0 < x v` ensures that any nonpositive threshold evaluates to `0`
rather than triggering Lean's totalized `0⁻¹ = 0`. -/
def tailLimitRatio (ν : Measure (V → ℝ)) (m : V) (S : Finset V) (x : V → ℝ) : ℝ :=
  ν.real {y : V → ℝ | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v} /
    ν.real {y : V → ℝ | 1 < y m}

/-- On strictly positive threshold coordinates `∀ v ∈ S, 0 < x v`, `tailLimitRatio` reduces
directly to the exceedance ratio on `{y | ∀ v ∈ S, (x v)⁻¹ < y v}`. -/
@[simp, grind =]
lemma tailLimitRatio_of_pos (ν : Measure (V → ℝ)) (m : V) (S : Finset V) {x : V → ℝ}
    (hx : ∀ v ∈ S, 0 < x v) :
    tailLimitRatio ν m S x =
      ν.real {y : V → ℝ | ∀ v ∈ S, (x v)⁻¹ < y v} / ν.real {y : V → ℝ | 1 < y m} := by
  rw [tailLimitRatio]
  congr 2
  ext y
  exact forall₂_congr fun v hv ↦ and_iff_right (hx v hv)

/-- If any threshold coordinate in `S` is nonpositive, `tailLimitRatio` vanishes. -/
lemma tailLimitRatio_of_nonpos (ν : Measure (V → ℝ)) (m : V) (S : Finset V) {x : V → ℝ}
    (hx : ∃ v ∈ S, x v ≤ 0) :
    tailLimitRatio ν m S x = 0 := by
  rcases hx with ⟨v, hv, hxv⟩
  have hempty : {y : V → ℝ | ∀ u ∈ S, 0 < x u ∧ (x u)⁻¹ < y u} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_and]
    exact ⟨v, hv, fun hpos _ ↦ (not_lt.mpr hxv) hpos⟩
  rw [tailLimitRatio, hempty, measureReal_empty, zero_div]

/-- `tailLimitRatio` is always nonnegative. -/
theorem tailLimitRatio_nonneg (ν : Measure (V → ℝ)) (m : V) (S : Finset V) (x : V → ℝ) :
    0 ≤ tailLimitRatio ν m S x :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- For `m ∈ S`, `x m ≤ 1`, and finite root exceedance mass `ν {y | 1 < y m} ≠ ⊤`,
`tailLimitRatio ν m S x ≤ 1`. -/
theorem tailLimitRatio_le_one (ν : Measure (V → ℝ)) (m : V) (S : Finset V) (x : V → ℝ)
    (hm : m ∈ S) (hxm : x m ≤ 1) (hfin : ν {y : V → ℝ | 1 < y m} ≠ ⊤) :
    tailLimitRatio ν m S x ≤ 1 := by
  by_cases hpos : ∀ v ∈ S, 0 < x v
  · have hsub : {y : V → ℝ | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v} ⊆
        {y : V → ℝ | 1 < y m} := by
      intro y hy
      have h1 : 1 ≤ (x m)⁻¹ := (one_le_inv₀ (hpos m hm)).mpr hxm
      exact lt_of_le_of_lt h1 (hy m hm).2
    have hle : ν.real {y : V → ℝ | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v} ≤
        ν.real {y : V → ℝ | 1 < y m} :=
      measureReal_mono hsub hfin
    rw [tailLimitRatio]
    exact div_le_one_of_le₀ hle measureReal_nonneg
  · push Not at hpos
    rw [tailLimitRatio_of_nonpos ν m S hpos]
    exact zero_le_one

/-- Antitonicity of `tailLimitRatio` in the coordinate set `S`. -/
theorem tailLimitRatio_mono_set (ν : Measure (V → ℝ)) (m : V) {S₁ S₂ : Finset V}
    (hS : S₁ ⊆ S₂) (x : V → ℝ)
    (hfin : ν {y : V → ℝ | ∀ v ∈ S₁, 0 < x v ∧ (x v)⁻¹ < y v} ≠ ⊤) :
    tailLimitRatio ν m S₂ x ≤ tailLimitRatio ν m S₁ x := by
  rw [tailLimitRatio, tailLimitRatio]
  refine div_le_div_of_nonneg_right (measureReal_mono (fun y hy v hv ↦ hy v (hS hv)) hfin)
    measureReal_nonneg

/-- Monotonicity of `tailLimitRatio` in the threshold vector `x` on `S`. -/
theorem tailLimitRatio_mono_threshold (ν : Measure (V → ℝ)) (m : V) (S : Finset V)
    {x x' : V → ℝ} (hx : ∀ v ∈ S, x v ≤ x' v)
    (hfin : ν {y : V → ℝ | ∀ v ∈ S, 0 < x' v ∧ (x' v)⁻¹ < y v} ≠ ⊤) :
    tailLimitRatio ν m S x ≤ tailLimitRatio ν m S x' := by
  rw [tailLimitRatio, tailLimitRatio]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_ hfin) measureReal_nonneg
  intro y hy v hv
  obtain ⟨hpos, hy_gt⟩ := hy v hv
  have hpos' : 0 < x' v := lt_of_lt_of_le hpos (hx v hv)
  refine ⟨hpos', lt_of_le_of_lt ?_ hy_gt⟩
  exact inv_anti₀ hpos (hx v hv)

/-- Congruence of `tailLimitRatio` under threshold agreement on `S`. -/
theorem tailLimitRatio_congr (ν : Measure (V → ℝ)) (m : V) (S : Finset V) {x x' : V → ℝ}
    (h : ∀ v ∈ S, x v = x' v) :
    tailLimitRatio ν m S x = tailLimitRatio ν m S x' := by
  rw [tailLimitRatio, tailLimitRatio]
  congr 2
  ext y
  exact forall₂_congr fun v hv ↦ by rw [h v hv]

/-- At the singleton `{m}` with threshold `x m = 1` and positive root exceedance mass,
`tailLimitRatio ν m {m} x = 1`. -/
theorem tailLimitRatio_singleton_self_one (ν : Measure (V → ℝ)) (m : V) {x : V → ℝ}
    (hx : x m = 1) (hpos : 0 < ν.real {y : V → ℝ | 1 < y m}) :
    tailLimitRatio ν m {m} x = 1 := by
  rw [tailLimitRatio_of_pos ν m {m} (fun v hv ↦ by
    rw [Finset.mem_singleton.mp hv, hx]; exact zero_lt_one)]
  have hset : {y : V → ℝ | ∀ v ∈ ({m} : Finset V), (x v)⁻¹ < y v} =
      {y : V → ℝ | 1 < y m} := by
    ext y
    simp [hx]
  rw [hset, div_self hpos.ne']

/-- Population rooted extremal variogram matrix of a multivariate Pareto measure `ν` at root
node `m : V`: its `(i, j)` entry is `Var_{ν(· | y m > 1)} (log (y i) - log (y j))`. -/
def extremalVariogramRooted (ν : Measure (V → ℝ)) (m : V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    variance (fun y : V → ℝ ↦ Real.log (y i) - Real.log (y j)) (ν[| {y : V → ℝ | 1 < y m}])

/-- Entrywise evaluation of `PaperLib.Statistics.extremalVariogramRooted`. -/
@[simp, grind =]
lemma extremalVariogramRooted_apply (ν : Measure (V → ℝ)) (m i j : V) :
    extremalVariogramRooted ν m i j =
      variance (fun y : V → ℝ ↦ Real.log (y i) - Real.log (y j))
        (ν[| {y : V → ℝ | 1 < y m}]) := by
  rw [extremalVariogramRooted, Matrix.of_apply]

/-- Entrywise swap symmetry of `extremalVariogramRooted`. -/
theorem extremalVariogramRooted_comm (ν : Measure (V → ℝ)) (m i j : V) :
    extremalVariogramRooted ν m i j = extremalVariogramRooted ν m j i := by
  rw [extremalVariogramRooted_apply, extremalVariogramRooted_apply]
  have hneg : (fun y : V → ℝ ↦ Real.log (y i) - Real.log (y j)) =
      fun y : V → ℝ ↦ (-1 : ℝ) * (Real.log (y j) - Real.log (y i)) := by
    ext y
    ring
  rw [hneg, variance_const_mul]
  norm_num

/-- Matrix symmetry of `extremalVariogramRooted`. -/
theorem extremalVariogramRooted_symm (ν : Measure (V → ℝ)) (m : V) :
    (extremalVariogramRooted ν m).IsSymm := by
  ext i j
  exact extremalVariogramRooted_comm ν m j i

/-- Every diagonal entry of `extremalVariogramRooted` vanishes. -/
theorem extremalVariogramRooted_diag (ν : Measure (V → ℝ)) (m i : V) :
    extremalVariogramRooted ν m i i = 0 := by
  rw [extremalVariogramRooted_apply]
  have hz : (fun y : V → ℝ ↦ Real.log (y i) - Real.log (y i)) = 0 := by
    ext y
    simp
  rw [hz, variance_zero]

/-- Every entry of `extremalVariogramRooted` is nonnegative. -/
theorem extremalVariogramRooted_nonneg (ν : Measure (V → ℝ)) (m i j : V) :
    0 ≤ extremalVariogramRooted ν m i j :=
  variance_nonneg _ _

/-- Node-averaged population extremal variogram matrix of `ν : Measure (V → ℝ)`. -/
def extremalVariogram [Fintype V] (ν : Measure (V → ℝ)) : Matrix V V ℝ :=
  ((Fintype.card V : ℝ)⁻¹) • ∑ m : V, extremalVariogramRooted ν m

/-- Entrywise evaluation of `PaperLib.Statistics.extremalVariogram`. -/
@[simp, grind =]
lemma extremalVariogram_apply [Fintype V] (ν : Measure (V → ℝ)) (i j : V) :
    extremalVariogram ν i j =
      ((Fintype.card V : ℝ)⁻¹) * ∑ m : V, extremalVariogramRooted ν m i j := by
  rw [extremalVariogram, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]

/-- Entrywise swap symmetry of `extremalVariogram`. -/
theorem extremalVariogram_comm [Fintype V] (ν : Measure (V → ℝ)) (i j : V) :
    extremalVariogram ν i j = extremalVariogram ν j i := by
  simp only [extremalVariogram_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact extremalVariogramRooted_comm ν m i j

/-- Matrix symmetry of `extremalVariogram`. -/
theorem isSymm_extremalVariogram [Fintype V] (ν : Measure (V → ℝ)) :
    (extremalVariogram ν).IsSymm := by
  ext i j
  exact extremalVariogram_comm ν j i

/-- Every diagonal entry of `extremalVariogram` vanishes. -/
theorem diag_extremalVariogram [Fintype V] (ν : Measure (V → ℝ)) (i : V) :
    extremalVariogram ν i i = 0 := by
  rw [extremalVariogram_apply,
    Finset.sum_congr rfl fun m _ ↦ extremalVariogramRooted_diag ν m i]
  simp

/-- Every entry of `extremalVariogram` is nonnegative. -/
theorem nonneg_extremalVariogram [Fintype V] (ν : Measure (V → ℝ)) (i j : V) :
    0 ≤ extremalVariogram ν i j := by
  rw [extremalVariogram_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun m _ ↦ extremalVariogramRooted_nonneg ν m i j)

/-- When all rooted population variograms coincide with `Γstar` on a nonempty index type `V`,
the node-averaged `extremalVariogram ν` equals `Γstar`. -/
theorem extremalVariogram_eq_of_forall_rooted [Fintype V] [Nonempty V]
    {ν : Measure (V → ℝ)} {Γstar : Matrix V V ℝ}
    (h : ∀ m : V, extremalVariogramRooted ν m = Γstar) :
    extremalVariogram ν = Γstar := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [extremalVariogram]
  simp_rw [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, inv_mul_cancel₀ hcard, one_smul]

end PopulationVariogram

/-! ### 4. Second-Order Regular Variation -/

section SecondOrderRegularVariation

variable {Ω V : Type*} [MeasurableSpace Ω]

/-- Second-order regular variation condition on continuous marginal cumulative distribution
functions `F` and multivariate Pareto tail limit measure `ν`:
`F i` are the continuous marginal CDFs of `X · i` under `μ`, `ν` assigns strictly positive mass
to `{y | 1 < y i}` in every coordinate, and for every finite coordinate subset `S : Finset V` of
size at most `3` containing a root coordinate `m ∈ S`, every `q ∈ (0, 1]`, and every threshold
vector `x : V → ℝ` with `x v ∈ [0, q⁻¹]` for `v ∈ S \ {m}` and `x m ∈ [0, 1]`, the normalized
tail exceedance probability approximates `tailLimitRatio ν m S x` at rate `K * q ^ ξ`. -/
@[expose] def IsSecondOrderRegularVariation (μ : Measure Ω) (X : Ω → V → ℝ) (F : V → ℝ → ℝ)
    (ν : Measure (V → ℝ)) (ξ K : ℝ) : Prop :=
  0 < ξ ∧ 0 ≤ K ∧
  (∀ i, Continuous (F i)) ∧
  (∀ i x, F i x = μ.real {ω | X ω i ≤ x}) ∧
  (∀ i, 0 < ν.real {y : V → ℝ | 1 < y i}) ∧
  ∀ (m : V) (S : Finset V), m ∈ S → S.card ≤ 3 →
    ∀ q ∈ Set.Ioc (0 : ℝ) 1, ∀ x : V → ℝ,
      (∀ v ∈ S, v ≠ m → x v ∈ Set.Icc (0 : ℝ) q⁻¹) →
      x m ∈ Set.Icc (0 : ℝ) 1 →
      |q⁻¹ * μ.real {ω | ∀ v ∈ S, 1 - q * x v < F v (X ω v)} -
        tailLimitRatio ν m S x| ≤ K * q ^ ξ

/-- Characterization of `PaperLib.Statistics.IsSecondOrderRegularVariation`. -/
lemma isSecondOrderRegularVariation_iff {μ : Measure Ω} {X : Ω → V → ℝ} {F : V → ℝ → ℝ}
    {ν : Measure (V → ℝ)} {ξ K : ℝ} :
    IsSecondOrderRegularVariation μ X F ν ξ K ↔
      0 < ξ ∧ 0 ≤ K ∧
      (∀ i, Continuous (F i)) ∧
      (∀ i x, F i x = μ.real {ω | X ω i ≤ x}) ∧
      (∀ i, 0 < ν.real {y : V → ℝ | 1 < y i}) ∧
      ∀ (m : V) (S : Finset V), m ∈ S → S.card ≤ 3 →
        ∀ q ∈ Set.Ioc (0 : ℝ) 1, ∀ x : V → ℝ,
          (∀ v ∈ S, v ≠ m → x v ∈ Set.Icc (0 : ℝ) q⁻¹) →
          x m ∈ Set.Icc (0 : ℝ) 1 →
          |q⁻¹ * μ.real {ω | ∀ v ∈ S, 1 - q * x v < F v (X ω v)} -
            tailLimitRatio ν m S x| ≤ K * q ^ ξ := Iff.rfl

/-- Monotonicity of `IsSecondOrderRegularVariation` in the decay exponent `ξ` and constant `K`:
decreasing `0 < ξ' ≤ ξ` and increasing `K ≤ K'` preserves the condition on `q ∈ (0, 1]`. -/
theorem IsSecondOrderRegularVariation.mono {μ : Measure Ω} {X : Ω → V → ℝ}
    {F : V → ℝ → ℝ} {ν : Measure (V → ℝ)} {ξ ξ' K K' : ℝ}
    (h : IsSecondOrderRegularVariation μ X F ν ξ K) (hξ' : 0 < ξ') (hξ : ξ' ≤ ξ)
    (hK : K ≤ K') :
    IsSecondOrderRegularVariation μ X F ν ξ' K' := by
  rcases h with ⟨_, hK0, hcont, hF, hν, hbound⟩
  refine ⟨hξ', hK0.trans hK, hcont, hF, hν, fun m S hm hS q hq x hxm hx_root ↦ ?_⟩
  have h1 := hbound m S hm hS q hq x hxm hx_root
  have hqpow : q ^ ξ ≤ q ^ ξ' := Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2 hξ
  have hKq : K * q ^ ξ ≤ K' * q ^ ξ' :=
    mul_le_mul hK hqpow (Real.rpow_nonneg hq.1.le ξ) (hK0.trans hK)
  exact h1.trans hKq

end SecondOrderRegularVariation

/-! ### 5. Concrete Evaluations and Non-Vacuity Theorems -/

section NonVacuity

private def sampleFinFourTwo (t : Fin 4) (i : Fin 2) : ℝ :=
  match t, i with
  | 0, 0 => 0
  | 0, 1 => 0
  | 1, 0 => 1
  | 1, 1 => 3
  | 2, 0 => 2
  | 2, 1 => 1
  | 3, 0 => 3
  | 3, 1 => 2

private lemma sampleFinFourTwo_cdf_zero (x : ℝ) :
    empiricalCdfOfFintype (fun s : Fin 4 ↦ sampleFinFourTwo s 0) x =
      (1 / 4 : ℝ) * ((if 0 ≤ x then 1 else 0) + (if 1 ≤ x then 1 else 0) +
        (if 2 ≤ x then 1 else 0) + (if 3 ≤ x then 1 else 0)) := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, Fin.sum_univ_four]
  norm_num [sampleFinFourTwo, Set.indicator_apply]

private lemma sampleFinFourTwo_scaled_zero (x : ℝ) :
    scaledEmpiricalCdf (fun s : Fin 4 ↦ sampleFinFourTwo s 0) x =
      (1 / 5 : ℝ) * ((if 0 ≤ x then 1 else 0) + (if 1 ≤ x then 1 else 0) +
        (if 2 ≤ x then 1 else 0) + (if 3 ≤ x then 1 else 0)) := by
  rw [scaledEmpiricalCdf, Fin.sum_univ_four]
  norm_num [sampleFinFourTwo, Set.indicator_apply]

private lemma sampleFinFourTwo_scaled_one (x : ℝ) :
    scaledEmpiricalCdf (fun s : Fin 4 ↦ sampleFinFourTwo s 1) x =
      (1 / 5 : ℝ) * ((if 0 ≤ x then 1 else 0) + (if 3 ≤ x then 1 else 0) +
        (if 1 ≤ x then 1 else 0) + (if 2 ≤ x then 1 else 0)) := by
  rw [scaledEmpiricalCdf, Fin.sum_univ_four]
  norm_num [sampleFinFourTwo, Set.indicator_apply]

/-- Concrete evaluation and separation theorem for `empiricalExtremalVariogram`:
there exists `X : Fin 4 → Fin 2 → ℝ` whose empirical extremal variogram at `k = 2` is symmetric,
zero on the diagonal, nonnegative, and strictly positive on `(0, 1)`, whereas a comonotonic
`Fin 4 → Fin 2 → ℝ` sample yields the zero matrix. -/
theorem exists_empiricalExtremalVariogram_pos_and_zero_fin_two :
    (∃ X : Fin 4 → Fin 2 → ℝ,
      (empiricalExtremalVariogram X 2).IsSymm ∧
      (∀ i, empiricalExtremalVariogram X 2 i i = 0) ∧
      (∀ i j, 0 ≤ empiricalExtremalVariogram X 2 i j) ∧
      0 < empiricalExtremalVariogram X 2 0 1) ∧
    (∃ X₀ : Fin 4 → Fin 2 → ℝ, empiricalExtremalVariogram X₀ 2 = 0) := by
  refine ⟨⟨sampleFinFourTwo, isSymm_empiricalExtremalVariogram _ _,
      diag_empiricalExtremalVariogram _ _, nonneg_empiricalExtremalVariogram _ _, ?_⟩,
    ⟨fun t _ ↦ (t : ℝ), ?_⟩⟩
  · have hmem2 : (2 : Fin 4) ∈ exceedanceIndices sampleFinFourTwo 2 0 := by
      rw [mem_exceedanceIndices_iff, sampleFinFourTwo_cdf_zero]; norm_num [sampleFinFourTwo]
    have hmem3 : (3 : Fin 4) ∈ exceedanceIndices sampleFinFourTwo 2 0 := by
      rw [mem_exceedanceIndices_iff, sampleFinFourTwo_cdf_zero]; norm_num [sampleFinFourTwo]
    have hpos0 : 0 < empiricalExtremalVariogramRooted sampleFinFourTwo 2 0 0 1 := by
      rw [empiricalExtremalVariogramRooted_apply, sampleVariance_pos_iff]
      refine ⟨⟨2, hmem2⟩, ⟨3, hmem3⟩, ?_⟩
      have h20 : scaledEmpiricalCdf (fun s : Fin 4 ↦ sampleFinFourTwo s 0)
          (sampleFinFourTwo 2 0) = 3 / 5 := by
        rw [sampleFinFourTwo_scaled_zero]; norm_num [sampleFinFourTwo]
      have h21 : scaledEmpiricalCdf (fun s : Fin 4 ↦ sampleFinFourTwo s 1)
          (sampleFinFourTwo 2 1) = 2 / 5 := by
        rw [sampleFinFourTwo_scaled_one]; norm_num [sampleFinFourTwo]
      have h30 : scaledEmpiricalCdf (fun s : Fin 4 ↦ sampleFinFourTwo s 0)
          (sampleFinFourTwo 3 0) = 4 / 5 := by
        rw [sampleFinFourTwo_scaled_zero]; norm_num [sampleFinFourTwo]
      have h31 : scaledEmpiricalCdf (fun s : Fin 4 ↦ sampleFinFourTwo s 1)
          (sampleFinFourTwo 3 1) = 3 / 5 := by
        rw [sampleFinFourTwo_scaled_one]; norm_num [sampleFinFourTwo]
      rw [h20, h21, h30, h31]
      norm_num
      intro heq
      have h1 : Real.log (2 / 5 : ℝ) - Real.log (3 / 5 : ℝ) =
          Real.log ((2 / 5 : ℝ) / (3 / 5)) := (Real.log_div (by norm_num) (by norm_num)).symm
      have h2 : Real.log (1 / 5 : ℝ) - Real.log (2 / 5 : ℝ) =
          Real.log ((1 / 5 : ℝ) / (2 / 5)) := (Real.log_div (by norm_num) (by norm_num)).symm
      have hlog : Real.log ((2 / 5 : ℝ) / (3 / 5)) = Real.log ((1 / 5 : ℝ) / (2 / 5)) := by
        rw [← h1, ← h2]
        exact heq
      have hratio : (2 / 5 : ℝ) / (3 / 5) = (1 / 5 : ℝ) / (2 / 5) :=
        Real.log_injOn_pos (by norm_num) (by norm_num) hlog
      norm_num at hratio
    rw [empiricalExtremalVariogram_apply, Fintype.card_fin, Fin.sum_univ_two]
    have hpos1 : 0 ≤ empiricalExtremalVariogramRooted sampleFinFourTwo 2 1 0 1 :=
      empiricalExtremalVariogramRooted_nonneg _ _ _ _ _
    linarith
  · ext i j
    rw [empiricalExtremalVariogram_apply]
    have hzero : ∀ m : Fin 2,
        empiricalExtremalVariogramRooted (fun (t : Fin 4) (_ : Fin 2) ↦ (t : ℝ)) 2 m i j = 0 := by
      intro m
      rw [empiricalExtremalVariogramRooted_apply]
      simp [sub_self]
    simp_rw [hzero]
    simp

private noncomputable def unitUniformMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)

private local instance instIsProbabilityMeasureUnitUniform :
    IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    rw [unitUniformMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioc]
    norm_num

private lemma unitUniformMeasure_real_Iic (x : ℝ) :
    unitUniformMeasure.real (Set.Iic x) = max 0 (min 1 x) := by
  have hinter : Set.Iic x ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (min 1 x) := by
    ext u
    simp [and_comm, and_left_comm]
  rw [unitUniformMeasure, Measure.real, Measure.restrict_apply measurableSet_Iic, hinter]
  rcases le_or_gt x 0 with hx0 | hx0
  · have he : Set.Ioc (0 : ℝ) (min 1 x) = ∅ :=
      Set.Ioc_eq_empty (by linarith [min_le_right 1 x])
    rw [he, measure_empty, ENNReal.toReal_zero]
    have hmin : min 1 x = x := min_eq_right (by linarith)
    rw [hmin, max_eq_left hx0]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hmin : min 1 x = 1 := min_eq_left hx1
      rw [hmin, Real.volume_Ioc]
      norm_num [hx1]
    · have hmin : min 1 x = x := min_eq_right hx1.le
      rw [hmin, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx0.le, max_eq_right hx0.le]

private lemma unitUniformMeasure_real_Ioi (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitUniformMeasure.real (Set.Ioi t) = 1 - t := by
  have hinter : Set.Ioi t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc t 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht0.trans_lt h1, h2⟩⟩
  rw [unitUniformMeasure, Measure.real, Measure.restrict_apply measurableSet_Ioi, hinter,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

private noncomputable def comonotonicInfiniteMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)

private noncomputable def comonotonicParetoMeasure : Measure (Fin 3 → ℝ) :=
  unitUniformMeasure.map (fun u (_ : Fin 3) ↦ u⁻¹)

private lemma measurable_const_inv_fin3 :
    Measurable (fun u : ℝ ↦ fun (_ : Fin 3) ↦ u⁻¹) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_inv

private lemma comonotonicParetoMeasure_real_gt_one (i : Fin 3) :
    comonotonicParetoMeasure.real {y : Fin 3 → ℝ | 1 < y i} = 1 := by
  have hmeas := measurable_const_inv_fin3
  have hs : MeasurableSet {y : Fin 3 → ℝ | 1 < y i} :=
    measurableSet_lt measurable_const (measurable_pi_apply i)
  rw [comonotonicParetoMeasure, map_measureReal_apply hmeas hs]
  have hpre : ((fun u (_ : Fin 3) ↦ u⁻¹) ⁻¹' {y : Fin 3 → ℝ | 1 < y i}) ∩ Set.Ioc (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨hu, hu0, _⟩
      exact ⟨hu0, (one_lt_inv₀ hu0).mp hu⟩
    · rintro ⟨hu0, hu1⟩
      exact ⟨(one_lt_inv₀ hu0).mpr hu1, hu0, hu1.le⟩
  rw [Measure.real, unitUniformMeasure, Measure.restrict_apply
    (measurableSet_preimage hmeas hs), hpre, Real.volume_Ioo]
  norm_num

private lemma comonotonicParetoMeasure_tailLimitRatio (m : Fin 3) (S : Finset (Fin 3))
    (hm : m ∈ S) {x : Fin 3 → ℝ} (hx_nn : ∀ v ∈ S, 0 ≤ x v) (hxm : x m ≤ 1) :
    tailLimitRatio comonotonicParetoMeasure m S x = S.inf' ⟨m, hm⟩ x := by
  rw [tailLimitRatio, comonotonicParetoMeasure_real_gt_one m, div_one]
  by_cases hpos : ∀ v ∈ S, 0 < x v
  · have hmeas := measurable_const_inv_fin3
    have hc : ∀ (r : ℝ) (k : Fin 3),
        MeasurableSet {y : Fin 3 → ℝ | 0 < r ∧ r⁻¹ < y k} := by
      intro r k
      by_cases hr : 0 < r
      · have hset : {y : Fin 3 → ℝ | 0 < r ∧ r⁻¹ < y k} = {y : Fin 3 → ℝ | r⁻¹ < y k} := by
          ext y; simp [hr]
        rw [hset]
        exact measurableSet_lt measurable_const (measurable_pi_apply k)
      · have hset : {y : Fin 3 → ℝ | 0 < r ∧ r⁻¹ < y k} = ∅ := by
          ext y; simp [hr]
        rw [hset]
        exact MeasurableSet.empty
    have hs : MeasurableSet {y : Fin 3 → ℝ | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v} := by
      have hset : {y : Fin 3 → ℝ | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v} =
          ⋂ v ∈ S, {y : Fin 3 → ℝ | 0 < x v ∧ (x v)⁻¹ < y v} := by
        ext y; simp
      rw [hset]
      exact MeasurableSet.biInter S.countable_toSet fun v _ ↦ hc (x v) v
    rw [comonotonicParetoMeasure, map_measureReal_apply hmeas hs]
    let a : ℝ := S.inf' ⟨m, hm⟩ x
    have ha_nn : 0 ≤ a := (Finset.le_inf'_iff ⟨m, hm⟩ x).mpr hx_nn
    have ha_le : a ≤ 1 := (Finset.inf'_le x hm).trans hxm
    have hpre :
        ((fun u (_ : Fin 3) ↦ u⁻¹) ⁻¹'
          {y : Fin 3 → ℝ | ∀ v ∈ S, 0 < x v ∧ (x v)⁻¹ < y v}) ∩ Set.Ioc (0 : ℝ) 1 =
          Set.Ioo (0 : ℝ) a := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨hu, hupos, _⟩
        refine ⟨hupos, (Finset.lt_inf'_iff ⟨m, hm⟩).mpr fun v hv ↦ ?_⟩
        exact (inv_lt_inv₀ (hpos v hv) hupos).mp (hu v hv).2
      · rintro ⟨hupos, hua⟩
        have hu_lt : ∀ v ∈ S, u < x v := (Finset.lt_inf'_iff ⟨m, hm⟩).mp hua
        refine ⟨fun v hv ↦ ⟨hpos v hv, (inv_lt_inv₀ (hpos v hv) hupos).mpr (hu_lt v hv)⟩,
          hupos, hua.le.trans ha_le⟩
    rw [Measure.real, unitUniformMeasure, Measure.restrict_apply
      (measurableSet_preimage hmeas hs), hpre, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ha_nn]
  · push Not at hpos
    rcases hpos with ⟨v, hv, hxv⟩
    have hv0 : x v = 0 := le_antisymm hxv (hx_nn v hv)
    have ha0 : S.inf' ⟨m, hm⟩ x = 0 :=
      le_antisymm ((Finset.inf'_le x hv).trans_eq hv0) ((Finset.le_inf'_iff ⟨m, hm⟩ x).mpr hx_nn)
    have hempty : {y : Fin 3 → ℝ | ∀ u ∈ S, 0 < x u ∧ (x u)⁻¹ < y u} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_and]
      exact ⟨v, hv, fun hlt _ ↦ (not_lt.mpr hxv) hlt⟩
    rw [hempty, measureReal_empty, ha0]

private noncomputable def comonotonicX : ℕ → (ℕ → ℝ) → Fin 3 → ℝ :=
  fun t ω _ ↦ ω t

private noncomputable def comonotonicF : Fin 3 → ℝ → ℝ :=
  fun _ x ↦ max 0 (min 1 x)

/-- Intended-domain non-vacuity theorem: there exists a genuine i.i.d. continuous-marginal
process `X : ℕ → Ω → Fin 3 → ℝ` on an infinite product probability space `(Ω, μ)` together with a
strictly positive multivariate Pareto limit measure `ν` satisfying all hypotheses of
`IsSecondOrderRegularVariation` (with `ξ = 1`, `K = 0`), equal unit marginal exceedance masses,
square-integrable conditional log-differences, and `extremalVariogram ν = 0`. -/
theorem exists_isSecondOrderRegularVariation_comonotonic :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (ν : Measure (Fin 3 → ℝ))
      (X : ℕ → Ω → Fin 3 → ℝ) (F : Fin 3 → ℝ → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ t, Measurable (X t)) ∧
      iIndepFun X μ ∧
      (∀ t, μ.map (X t) = μ.map (X 0)) ∧
      IsSecondOrderRegularVariation μ (X 0) F ν 1 0 ∧
      (∀ᵐ y ∂ν, ∀ i : Fin 3, 0 < y i) ∧
      (∀ i j : Fin 3,
        ν.real {y : Fin 3 → ℝ | 1 < y i} = ν.real {y : Fin 3 → ℝ | 1 < y j}) ∧
      (∀ i j m : Fin 3, MemLp (fun y : Fin 3 → ℝ ↦ Real.log (y i) - Real.log (y j)) 2
        (ν[| {y : Fin 3 → ℝ | 1 < y m}])) ∧
      extremalVariogram ν = 0 := by
  let μ : Measure (ℕ → ℝ) := comonotonicInfiniteMeasure
  let ν : Measure (Fin 3 → ℝ) := comonotonicParetoMeasure
  let X : ℕ → (ℕ → ℝ) → Fin 3 → ℝ := comonotonicX
  let F : Fin 3 → ℝ → ℝ := comonotonicF
  have hμ : IsProbabilityMeasure μ := by dsimp [μ, comonotonicInfiniteMeasure]; infer_instance
  have hX : ∀ t, Measurable (X t) := fun t ↦
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply t
  have hconst_fin3 : Measurable (fun (u : ℝ) (_ : Fin 3) ↦ u) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ unitUniformMeasure)
      (X := fun _ (u : ℝ) (_ : Fin 3) ↦ u) (fun _ ↦ hconst_fin3)
  have heval_map : ∀ t : ℕ, μ.map (fun ω : ℕ → ℝ ↦ ω t) = unitUniformMeasure := fun t ↦ by
    dsimp [μ, comonotonicInfiniteMeasure]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitUniformMeasure) t
  have hmap_t : ∀ t : ℕ,
      μ.map (X t) = unitUniformMeasure.map (fun u (_ : Fin 3) ↦ u) := fun t ↦ by
    have hcomp : X t = (fun u (_ : Fin 3) ↦ u) ∘ (fun ω : ℕ → ℝ ↦ ω t) := rfl
    rw [hcomp, ← Measure.map_map hconst_fin3 (measurable_pi_apply t), heval_map t]
  have hident : ∀ t, μ.map (X t) = μ.map (X 0) := fun t ↦ by rw [hmap_t t, hmap_t 0]
  have hF_eq : ∀ (i : Fin 3) (x : ℝ), F i x = μ.real {ω | X 0 ω i ≤ x} := fun i x ↦ by
    have hs : MeasurableSet (Set.Iic x) := measurableSet_Iic
    have hpre : {ω : ℕ → ℝ | X 0 ω i ≤ x} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic x := rfl
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hs, heval_map 0,
      unitUniformMeasure_real_Iic]
    rfl
  have hsorv : IsSecondOrderRegularVariation μ (X 0) F ν 1 0 := by
    refine ⟨one_pos, le_rfl, ?_, hF_eq, ?_, ?_⟩
    · intro _
      exact continuous_const.max (continuous_const.min continuous_id)
    · intro i
      rw [comonotonicParetoMeasure_real_gt_one i]
      exact one_pos
    · intro m S hm _ q hq x hx_nonroot hxm
      have hqpos : 0 < q := hq.1
      have hq1 : q ≤ 1 := hq.2
      have hx_nn : ∀ v ∈ S, 0 ≤ x v := fun v hv ↦ by
        by_cases hvm : v = m
        · subst hvm; exact hxm.1
        · exact (hx_nonroot v hv hvm).1
      let a : ℝ := S.inf' ⟨m, hm⟩ x
      have ha0 : 0 ≤ a := (Finset.le_inf'_iff ⟨m, hm⟩ x).mpr hx_nn
      have ha1 : a ≤ 1 := (Finset.inf'_le x hm).trans hxm.2
      have hqa0 : 0 ≤ q * a := mul_nonneg hqpos.le ha0
      have hqa1 : q * a ≤ 1 := (mul_le_mul_of_nonneg_left ha1 hqpos.le).trans (by linarith)
      have hset : μ.real {ω | ∀ v ∈ S, 1 - q * x v < F v (X 0 ω v)} = q * a := by
        have h_eq : {ω : ℕ → ℝ | ∀ v ∈ S, 1 - q * x v < F v (X 0 ω v)} =
            (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {u : ℝ | ∀ v ∈ S, 1 - q * x v < F 0 u} := rfl
        have hs : MeasurableSet {u : ℝ | ∀ v ∈ S, 1 - q * x v < F 0 u} := by
          have hc : Continuous (F 0) := continuous_const.max (continuous_const.min continuous_id)
          have hset : {u : ℝ | ∀ v ∈ S, 1 - q * x v < F 0 u} =
              ⋂ v ∈ S, {u : ℝ | 1 - q * x v < F 0 u} := by
            ext u; simp
          rw [hset]
          exact MeasurableSet.biInter S.countable_toSet fun v _ ↦
            (isOpen_lt continuous_const hc).measurableSet
        rw [h_eq, ← map_measureReal_apply (measurable_pi_apply 0) hs, heval_map 0]
        have hIoi : unitUniformMeasure.real {u : ℝ | ∀ v ∈ S, 1 - q * x v < F 0 u} =
            unitUniformMeasure.real (Set.Ioi (1 - q * a)) := by
          rw [unitUniformMeasure, Measure.real, Measure.real]
          congr 1
          rw [Measure.restrict_apply hs, Measure.restrict_apply measurableSet_Ioi]
          congr 1
          ext u
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioi,
            F, comonotonicF]
          constructor
          · rintro ⟨hu, hu0, hu1⟩
            have hFu : max 0 (min 1 u) = u := by
              rw [min_eq_right hu1, max_eq_right hu0.le]
            have hlt : 1 - u < q * a := by
              have hq_inf : q * a = S.inf' ⟨m, hm⟩ (fun v ↦ q * x v) := by
                classical
                refine le_antisymm ?_ ?_
                · refine (Finset.le_inf'_iff ⟨m, hm⟩ (fun v ↦ q * x v)).mpr fun v hv ↦ ?_
                  exact mul_le_mul_of_nonneg_left (Finset.inf'_le x hv) hqpos.le
                · have hdiv : (S.inf' ⟨m, hm⟩ (fun v ↦ q * x v)) / q ≤ a := by
                    refine (Finset.le_inf'_iff ⟨m, hm⟩ x).mpr fun v hv ↦ ?_
                    rw [div_le_iff₀' hqpos]
                    exact Finset.inf'_le (fun w ↦ q * x w) hv
                  exact (div_le_iff₀' hqpos).mp hdiv
              rw [hq_inf, Finset.lt_inf'_iff ⟨m, hm⟩]
              intro v hv
              have h1 := hu v hv
              rw [hFu] at h1
              linarith
            exact ⟨by linarith, hu0, hu1⟩
          · rintro ⟨hgt, hu0, hu1⟩
            have hFu : max 0 (min 1 u) = u := by
              rw [min_eq_right hu1, max_eq_right hu0.le]
            refine ⟨fun v hv ↦ ?_, hu0, hu1⟩
            rw [hFu]
            have hminv : a ≤ x v := Finset.inf'_le x hv
            linarith [mul_le_mul_of_nonneg_left hminv hqpos.le]
        rw [hIoi, unitUniformMeasure_real_Ioi (1 - q * a) (by linarith) (by linarith)]
        ring
      rw [hset, comonotonicParetoMeasure_tailLimitRatio m S hm hx_nn hxm.2,
        ← mul_assoc, inv_mul_cancel₀ hqpos.ne', one_mul]
      simp [a]
  have hae_eq : ∀ᵐ y ∂ν, ∀ a b : Fin 3, y a = y b := by
    have hmeas := measurable_const_inv_fin3
    rw [ae_iff]
    have hs_eq : {y : Fin 3 → ℝ | ¬∀ a b : Fin 3, y a = y b} =
        (⋂ a : Fin 3, ⋂ b : Fin 3, {y : Fin 3 → ℝ | y a = y b})ᶜ := by
      ext y; simp
    have hs : MeasurableSet {y : Fin 3 → ℝ | ¬∀ a b : Fin 3, y a = y b} := by
      rw [hs_eq]
      exact (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
        measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl
    dsimp [ν, comonotonicParetoMeasure]
    rw [Measure.map_apply hmeas hs]
    have hemp : ((fun u (_ : Fin 3) ↦ u⁻¹) ⁻¹'
        {y : Fin 3 → ℝ | ¬∀ a b : Fin 3, y a = y b}) = ∅ := by
      ext u; simp
    rw [hemp, measure_empty]
  have hνpos : ∀ᵐ y ∂ν, ∀ i : Fin 3, 0 < y i := by
    have hmeas := measurable_const_inv_fin3
    rw [ae_iff]
    have hs_eq : {y : Fin 3 → ℝ | ¬∀ i : Fin 3, 0 < y i} =
        (⋂ i : Fin 3, {y : Fin 3 → ℝ | 0 < y i})ᶜ := by
      ext y; simp
    have hs : MeasurableSet {y : Fin 3 → ℝ | ¬∀ i : Fin 3, 0 < y i} := by
      rw [hs_eq]
      exact (MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_const (measurable_pi_apply i)).compl
    dsimp [ν, comonotonicParetoMeasure]
    rw [Measure.map_apply hmeas hs, unitUniformMeasure,
      Measure.restrict_apply (measurableSet_preimage hmeas hs)]
    have hemp : ((fun u (_ : Fin 3) ↦ u⁻¹) ⁻¹' {y : Fin 3 → ℝ | ¬∀ i : Fin 3, 0 < y i}) ∩
        Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc, not_forall,
        not_lt, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hu⟩ hu0 _
      exact absurd (inv_pos.mpr hu0) (not_lt.mpr hu)
    rw [hemp, measure_empty]
  have hνeq : ∀ i j : Fin 3, ν.real {y : Fin 3 → ℝ | 1 < y i} =
      ν.real {y : Fin 3 → ℝ | 1 < y j} := fun i j ↦ by
    rw [comonotonicParetoMeasure_real_gt_one i, comonotonicParetoMeasure_real_gt_one j]
  have hνLp : ∀ i j m : Fin 3,
      MemLp (fun y : Fin 3 → ℝ ↦ Real.log (y i) - Real.log (y j)) 2
        (ν[| {y : Fin 3 → ℝ | 1 < y m}]) := by
    intro i j m
    have hzero : (fun y : Fin 3 → ℝ ↦ Real.log (y i) - Real.log (y j)) =ᵐ[ν[| {y | 1 < y m}]]
        0 := by
      filter_upwards [cond_absolutelyContinuous hae_eq] with y hy
      simp [hy i j]
    exact (MemLp.zero).ae_eq hzero.symm
  have hΓ : extremalVariogram ν = 0 := by
    ext i j
    rw [extremalVariogram_apply]
    have hr : ∀ m : Fin 3, extremalVariogramRooted ν m i j = 0 := by
      intro m
      rw [extremalVariogramRooted_apply]
      have hzero : (fun y : Fin 3 → ℝ ↦ Real.log (y i) - Real.log (y j)) =ᵐ[ν[| {y | 1 < y m}]]
          0 := by
        filter_upwards [cond_absolutelyContinuous hae_eq] with y hy
        simp [hy i j]
      rw [variance_congr hzero, variance_zero]
    simp_rw [hr]
    simp
  exact ⟨ℕ → ℝ, inferInstance, comonotonicInfiniteMeasure, comonotonicParetoMeasure,
    comonotonicX, comonotonicF, hμ, hX, hind, hident, hsorv, hνpos, hνeq, hνLp, hΓ⟩

end NonVacuity

end PaperLib.Statistics
