/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Compressible Vectors, Spread Coordinates, and Column-Distance Reductions

This module formalizes the Rudelson--Vershynin decomposition of the Euclidean unit sphere into
coordinate-compressible and coordinate-incompressible vectors, together with the deterministic
spread-coordinate, column-distance, and bordered Schur-complement reductions for random symmetric
matrices:

1. **Sparse, compressible, and incompressible vectors**: `ProbabilityTheory.sparseVectors n m`
   collects vectors with at most `m` nonzero coordinates; `ProbabilityTheory.compressibleVectors`
   (`Comp_n(δ, ρ)`) and `ProbabilityTheory.incompressibleVectors` (`Incomp_n(δ, ρ)`) partition the
   unit sphere of `EuclideanSpace ℝ (Fin n)`.
2. **Tail-energy and spread-coordinate bounds**: every `v ∈ incompressibleVectors n δ ρ` retains
   tail `ℓ₂` energy at least `ρ ^ 2` outside any coordinate subset of size `≤ δ * n` and possesses
   at least `(1 / 2) * δ * n` (hence `(1 / 2) * δ * ρ ^ 2 * n` when `ρ ≤ 1`) well-spread
   coordinates with `ρ / √(2n) ≤ |v_i| ≤ √(2 / (δn))`.
3. **Column-distance and Schur-complement reductions**: deterministic lower bounds relating
   `‖M v‖₂` and `M.minSingularValue` to single-column distances, Markov reduction of the
   incompressible small-ball event to single-column hyperplane distances, and the exact
   Schur-complement hyperplane distance identity for bordered symmetric matrices.

## Main declarations

* `ProbabilityTheory.sparseVectors`, `ProbabilityTheory.compressibleVectors`,
  `ProbabilityTheory.incompressibleVectors`,
  `ProbabilityTheory.compressibleVectors_union_incompressibleVectors`.
* `ProbabilityTheory.single_zero_mem_compressibleVectors_fin_two`,
  `ProbabilityTheory.balanced_mem_incompressibleVectors_fin_two`: concrete `[Nontrivial]` witnesses
  on `EuclideanSpace ℝ (Fin 2)`.
* `ProbabilityTheory.sum_sq_compl_ge_of_mem_incompressible`,
  `ProbabilityTheory.card_spread_coords_of_mem_incompressible`,
  `ProbabilityTheory.card_spread_coords_ge_mul_sq_of_mem_incompressible`.
* `ProbabilityTheory.abs_apply_mul_infDist_col_le_norm_mulVec`,
  `ProbabilityTheory.abs_apply_mul_infDist_col_le_minSingularValue`,
  `ProbabilityTheory.measureReal_exists_incompressible_le_of_col_dist`.
* `ProbabilityTheory.borderedSymmMatrix`, `ProbabilityTheory.isSymm_borderedSymmMatrix_iff`,
  `ProbabilityTheory.infDist_lastCol_eq_of_isUnit`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sparse, compressible, and incompressible vectors -/

section CompressibleDefs

/-- The set of vectors in `EuclideanSpace ℝ (Fin n)` with at most `m` nonzero coordinates. -/
def sparseVectors (n : ℕ) (m : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ((Finset.univ.filter fun i ↦ x.ofLp i ≠ 0).card : ℝ) ≤ m}

/-- Definitional expansion of `ProbabilityTheory.sparseVectors`. -/
theorem sparseVectors_def (n : ℕ) (m : ℝ) :
    sparseVectors n m = {x | ((Finset.univ.filter fun i ↦ x.ofLp i ≠ 0).card : ℝ) ≤ m} := by rfl

@[simp, grind =] theorem mem_sparseVectors_iff {n : ℕ} {m : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sparseVectors n m ↔ ((Finset.univ.filter fun i ↦ x.ofLp i ≠ 0).card : ℝ) ≤ m := by rfl

/-- Zero belongs to `sparseVectors n m` whenever `0 ≤ m`. -/
theorem zero_mem_sparseVectors {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ sparseVectors n m := by simpa [sparseVectors_def] using hm

/-- Scaling preserves `sparseVectors n m` when `0 ≤ m`. -/
theorem smul_mem_sparseVectors {n : ℕ} {m : ℝ} (hm : 0 ≤ m) (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseVectors n m) : c • x ∈ sparseVectors n m := by
  by_cases hc : c = 0
  · subst hc; simpa using zero_mem_sparseVectors (n := n) hm
  · rw [mem_sparseVectors_iff] at hx ⊢
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)) hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hi ⊢; exact hi.2

/-- Monotonicity of `sparseVectors n m` in the sparsity parameter `m`. -/
theorem sparseVectors_mono {n : ℕ} {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    sparseVectors n m₁ ⊆ sparseVectors n m₂ := fun _ hx ↦ le_trans hx hm

/-- Any coordinate projection supported on `S` with `(S.card : ℝ) ≤ m` is `m`-sparse. -/
theorem toLp_ite_mem_sparseVectors {n : ℕ} {m : ℝ} {S : Finset (Fin n)} (hS : (S.card : ℝ) ≤ m)
    (f : Fin n → ℝ) : (WithLp.toLp 2 fun i ↦ if i ∈ S then f i else 0) ∈ sparseVectors n m := by
  rw [mem_sparseVectors_iff]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)) hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff,
    not_forall] at hi
  exact hi.1

/-- Rudelson--Vershynin `(δ, ρ)`-compressible unit vectors in `EuclideanSpace ℝ (Fin n)`. -/
def compressibleVectors (n : ℕ) (δ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∃ y ∈ sparseVectors n (δ * n), ‖x - y‖ ≤ ρ}

/-- Definitional expansion of `ProbabilityTheory.compressibleVectors`. -/
theorem compressibleVectors_def (n : ℕ) (δ ρ : ℝ) :
    compressibleVectors n δ ρ =
      {x | ‖x‖ = 1 ∧ ∃ y ∈ sparseVectors n (δ * n), ‖x - y‖ ≤ ρ} := by rfl

@[simp, grind =] theorem mem_compressibleVectors_iff {n : ℕ} {δ ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ compressibleVectors n δ ρ ↔
      ‖x‖ = 1 ∧ ∃ y ∈ sparseVectors n (δ * n), ‖x - y‖ ≤ ρ := by rfl

/-- Every `(δ, ρ)`-compressible vector has unit Euclidean norm. -/
theorem norm_eq_one_of_mem_compressibleVectors {n : ℕ} {δ ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ compressibleVectors n δ ρ) : ‖x‖ = 1 := hx.1

/-- Monotonicity of `compressibleVectors n δ ρ` in both `δ` and `ρ`. -/
theorem compressibleVectors_mono {n : ℕ} {δ₁ δ₂ ρ₁ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    compressibleVectors n δ₁ ρ₁ ⊆ compressibleVectors n δ₂ ρ₂ := fun _ ⟨hx1, y, hy, hxy⟩ ↦
  ⟨hx1, y, sparseVectors_mono (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n)) hy, hxy.trans hρ⟩

/-- When `δ * n < 1` and `ρ < 1`, `compressibleVectors n δ ρ` is empty. -/
theorem compressibleVectors_eq_empty_of_mul_lt_one {n : ℕ} {δ ρ : ℝ}
    (hδn : δ * n < 1) (hρ : ρ < 1) : compressibleVectors n δ ρ = ∅ := by
  ext x
  simp only [mem_compressibleVectors_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hx1 y hy hxy
  have hlt : (Finset.univ.filter fun i : Fin n ↦ y.ofLp i ≠ 0).card < 1 := by
    exact_mod_cast (mem_sparseVectors_iff.mp hy).trans_lt hδn
  have hemp := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt))
  have hy0 : y = 0 := by
    apply WithLp.ofLp_injective 2; ext i
    exact not_ne_iff.mp (hemp (Finset.mem_univ i))
  rw [hy0, sub_zero, hx1] at hxy; linarith

/-- Rudelson--Vershynin `(δ, ρ)`-incompressible unit vectors in `EuclideanSpace ℝ (Fin n)`. -/
def incompressibleVectors (n : ℕ) (δ ρ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ x ∉ compressibleVectors n δ ρ}

/-- Definitional expansion of `ProbabilityTheory.incompressibleVectors`. -/
theorem incompressibleVectors_def (n : ℕ) (δ ρ : ℝ) :
    incompressibleVectors n δ ρ = {x | ‖x‖ = 1 ∧ x ∉ compressibleVectors n δ ρ} := by rfl

@[simp, grind =] theorem mem_incompressibleVectors_iff {n : ℕ} {δ ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ incompressibleVectors n δ ρ ↔ ‖x‖ = 1 ∧ x ∉ compressibleVectors n δ ρ := by rfl

/-- Expanded membership characterization of `incompressibleVectors n δ ρ`. -/
theorem mem_incompressibleVectors_iff_forall {n : ℕ} {δ ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ incompressibleVectors n δ ρ ↔ ‖x‖ = 1 ∧ ∀ y ∈ sparseVectors n (δ * n), ρ < ‖x - y‖ := by
  rw [mem_incompressibleVectors_iff, mem_compressibleVectors_iff]
  exact ⟨fun ⟨hx1, hnot⟩ ↦ ⟨hx1, fun y hy ↦ lt_of_not_ge fun hle ↦ hnot ⟨hx1, y, hy, hle⟩⟩,
    fun ⟨hx1, hall⟩ ↦ ⟨hx1, fun ⟨_, y, hy, hle⟩ ↦ (hall y hy).not_ge hle⟩⟩

/-- Every `(δ, ρ)`-incompressible vector has unit Euclidean norm. -/
theorem norm_eq_one_of_mem_incompressibleVectors {n : ℕ} {δ ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ incompressibleVectors n δ ρ) : ‖x‖ = 1 := hx.1

/-- Antitonicity of `incompressibleVectors n δ ρ` in `(δ, ρ)`. -/
theorem incompressibleVectors_anti {n : ℕ} {δ₁ δ₂ ρ₁ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    incompressibleVectors n δ₂ ρ₂ ⊆ incompressibleVectors n δ₁ ρ₁ :=
  fun _ ⟨hx1, hnot⟩ ↦ ⟨hx1, fun hc ↦ hnot (compressibleVectors_mono hδ hρ hc)⟩

/-- `compressibleVectors n δ ρ` and `incompressibleVectors n δ ρ` are disjoint. -/
theorem disjoint_compressibleVectors_incompressibleVectors (n : ℕ) (δ ρ : ℝ) :
    Disjoint (compressibleVectors n δ ρ) (incompressibleVectors n δ ρ) :=
  Set.disjoint_left.mpr fun _ hc hi ↦ hi.2 hc

/-- `compressibleVectors n δ ρ` and `incompressibleVectors n δ ρ` partition the unit sphere. -/
theorem compressibleVectors_union_incompressibleVectors (n : ℕ) (δ ρ : ℝ) :
    compressibleVectors n δ ρ ∪ incompressibleVectors n δ ρ = {x | ‖x‖ = 1} := by
  ext x; simp only [mem_union, mem_incompressibleVectors_iff, mem_ofPred_eq]
  by_cases hc : x ∈ compressibleVectors n δ ρ
  · exact ⟨fun _ ↦ hc.1, fun _ ↦ Or.inl hc⟩
  · simp [hc]

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` for `compressibleVectors`. -/
theorem single_zero_mem_compressibleVectors_fin_two :
    (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) ∈ compressibleVectors 2 (1 / 2) (1 / 4) ∧
      (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) ∉ incompressibleVectors 2 (1 / 2) (1 / 4) := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  have he_eq : PiLp.single 2 (0 : Fin 2) (1 : ℝ) = e := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e]
  rw [he_eq]
  have he_norm : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg e) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e]
  have he_sparse : e ∈ sparseVectors 2 ((1 / 2 : ℝ) * (2 : ℕ)) := by
    rw [mem_sparseVectors_iff]
    have hsub : (Finset.univ.filter fun i : Fin 2 ↦ e.ofLp i ≠ 0) ⊆ {0} := fun i hi ↦ by
      fin_cases i <;> simp [e] at hi ⊢
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by norm_num)
  have hmem : e ∈ compressibleVectors 2 (1 / 2) (1 / 4) := ⟨he_norm, e, he_sparse, by simp⟩
  exact ⟨hmem, fun hi ↦ hi.2 hmem⟩

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)` for `incompressibleVectors`. -/
theorem balanced_mem_incompressibleVectors_fin_two :
    (WithLp.toLp 2 fun _ : Fin 2 ↦ 1 / Real.sqrt 2) ∈ incompressibleVectors 2 (1 / 2) (1 / 2) ∧
      (WithLp.toLp 2 fun _ : Fin 2 ↦ 1 / Real.sqrt 2) ∉ compressibleVectors 2 (1 / 2) (1 / 2) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ 1 / Real.sqrt 2
  have h12 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hu_norm : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(1 : ℝ) / Real.sqrt 2‖ ^ 2 + ‖(1 : ℝ) / Real.sqrt 2‖ ^ 2 = 1 ^ 2
    rw [Real.norm_eq_abs, sq_abs, h12]; norm_num
  have hnot : u ∉ compressibleVectors 2 (1 / 2) (1 / 2) := by
    rintro ⟨_, y, hy, huy⟩; rw [mem_sparseVectors_iff] at hy
    have hcard_le : (Finset.univ.filter fun i : Fin 2 ↦ y.ofLp i ≠ 0).card ≤ 1 := by
      exact_mod_cast
        (by linarith : ((Finset.univ.filter fun i : Fin 2 ↦ y.ofLp i ≠ 0).card : ℝ) ≤ 1)
    have hex_zero : ∃ i : Fin 2, y.ofLp i = 0 := by
      by_contra hall; push Not at hall
      have h2 : (Finset.univ.filter fun i : Fin 2 ↦ y.ofLp i ≠ 0) = Finset.univ := by
        ext i; simp [hall i]
      rw [h2] at hcard_le; simp at hcard_le
    rcases hex_zero with ⟨i, hyi⟩
    have hsq_le : (1 / Real.sqrt 2) ^ 2 ≤ ‖u - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, show (1 / Real.sqrt 2) ^ 2 = ‖(u - y).ofLp i‖ ^ 2 by
        simp [u, hyi, Real.norm_eq_abs, sq_abs]]
      exact Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(u - y).ofLp j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith [pow_le_pow_left₀ (norm_nonneg (u - y)) huy 2]
  exact ⟨⟨hu_norm, hnot⟩, hnot⟩

end CompressibleDefs

/-! ### 2. Spread-coordinate and tail-energy lemmas -/

section SpreadLemmas

/-- **Tail-energy lower bound for incompressible vectors**: if `0 ≤ ρ`,
`v ∈ incompressibleVectors n δ ρ`, and `(S.card : ℝ) ≤ δ * n`, then
`ρ ^ 2 ≤ ∑ i ∈ Sᶜ, (v.ofLp i) ^ 2`. -/
theorem sum_sq_compl_ge_of_mem_incompressible {n : ℕ} {δ ρ : ℝ} (hρ : 0 ≤ ρ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ incompressibleVectors n δ ρ)
    {S : Finset (Fin n)} (hS : (S.card : ℝ) ≤ δ * n) : ρ ^ 2 ≤ ∑ i ∈ Sᶜ, (v.ofLp i) ^ 2 := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i ∈ S then v.ofLp i else 0
  have hgt : ρ < ‖v - y‖ :=
    (mem_incompressibleVectors_iff_forall.mp hv).2 y (toLp_ite_mem_sparseVectors hS v.ofLp)
  have hsq : ρ ^ 2 ≤ ‖v - y‖ ^ 2 := (pow_lt_pow_left₀ hgt hρ two_ne_zero).le
  have hnorm : ‖v - y‖ ^ 2 = ∑ i ∈ Sᶜ, (v.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_sum_compl S,
      Finset.sum_eq_zero fun i hi ↦ by simp [y, hi], zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [y, Finset.mem_compl.mp hi, Real.norm_eq_abs, sq_abs]
  rwa [hnorm] at hsq

/-- **Spread-coordinate lower bound for incompressible vectors**: if `0 < δ`, `0 < ρ`, and
`v ∈ incompressibleVectors n δ ρ`, then at least `(1 / 2) * δ * n` coordinates satisfy
`ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ * n))`. -/
theorem card_spread_coords_of_mem_incompressible {n : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ incompressibleVectors n δ ρ) :
    (1 / 2) * δ * n ≤ ((Finset.univ.filter fun i : Fin n ↦
      ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ * n))).card : ℝ) := by
  have hv_norm : ‖v‖ = 1 := hv.1
  have hn_pos : (0 : ℝ) < n := by
    rcases eq_or_ne n 0 with rfl | hn
    · exfalso; have hv0 : v = 0 := Subsingleton.elim v 0
      rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Real.sqrt (2 / (δ * n)) < |v.ofLp i|
  let S₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ρ / Real.sqrt (2 * n) ≤ |v.ofLp i|
  have hsum_v : ∑ i : Fin n, (v.ofLp i) ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
  have hS₁_card : (S₁.card : ℝ) < δ * n / 2 := by
    by_contra hge; push Not at hge
    have hpos_dn : 0 < δ * n := mul_pos hδ hn_pos
    have hS₁_ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hge; linarith
    have hsum_lt : (S₁.card : ℝ) * (2 / (δ * n)) < ∑ i ∈ S₁, (v.ofLp i) ^ 2 :=
      (by simp [Finset.sum_const, nsmul_eq_mul] :
        (S₁.card : ℝ) * (2 / (δ * n)) = ∑ _i ∈ S₁, (2 / (δ * n))).trans_lt <|
        Finset.sum_lt_sum_of_nonempty hS₁_ne fun i hi ↦ by
          have hsq := pow_lt_pow_left₀ (Finset.mem_filter.mp hi).2 (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (by positivity), sq_abs] at hsq
    have hsum_le : ∑ i ∈ S₁, (v.ofLp i) ^ 2 ≤ 1 :=
      hsum_v ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₁) fun _ _ _ ↦ sq_nonneg _
    have h1_le : 1 ≤ (S₁.card : ℝ) * (2 / (δ * n)) :=
      (by field_simp [hpos_dn.ne'] : (1 : ℝ) = (δ * n / 2) * (2 / (δ * n))).trans_le
        (mul_le_mul_of_nonneg_right hge (by positivity))
    linarith
  by_contra hsmall; push Not at hsmall
  let B : Finset (Fin n) := S₂ \ S₁
  have hB_eq : B = Finset.univ.filter fun i : Fin n ↦
      ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ * n)) := by
    ext i; simp [B, S₁, S₂, not_lt]
  rw [← hB_eq] at hsmall
  have hS₂_card : (S₂.card : ℝ) ≤ δ * n := by
    have hsub : S₂ ⊆ S₁ ∪ B := fun i hi ↦ by
      by_cases hi1 : i ∈ S₁
      · exact Finset.mem_union_left B hi1
      · exact Finset.mem_union_right S₁ (Finset.mem_sdiff.mpr ⟨hi, hi1⟩)
    have h1 : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ B)
    linarith
  have htail := sum_sq_compl_ge_of_mem_incompressible hρ.le hv hS₂_card
  have hcompl_lt : ∑ i ∈ S₂ᶜ, (v.ofLp i) ^ 2 ≤ (S₂ᶜ.card : ℝ) * (ρ ^ 2 / (2 * n)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ ρ ^ 2 / (2 * n)) fun i hi ↦ ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
    have hni : |v.ofLp i| < ρ / Real.sqrt (2 * n) := lt_of_not_ge fun hge ↦
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
    have hsq := (pow_lt_pow_left₀ hni (abs_nonneg _) two_ne_zero).le
    rwa [sq_abs, div_pow, Real.sq_sqrt (by positivity)] at hsq
  have hcard_compl : (S₂ᶜ.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S₂ᶜ).trans_eq (Fintype.card_fin n)
  have hub : ∑ i ∈ S₂ᶜ, (v.ofLp i) ^ 2 ≤ ρ ^ 2 / 2 :=
    hcompl_lt.trans ((mul_le_mul_of_nonneg_right hcard_compl (by positivity)).trans_eq
      (by field_simp [hn_pos.ne']))
  linarith [sq_pos_of_pos hρ]

/-- Corollary of `card_spread_coords_of_mem_incompressible` with bound `(1 / 2) * δ * ρ ^ 2 * n`. -/
theorem card_spread_coords_ge_mul_sq_of_mem_incompressible {n : ℕ} {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ incompressibleVectors n δ ρ) :
    (1 / 2) * δ * ρ ^ 2 * n ≤ ((Finset.univ.filter fun i : Fin n ↦
      ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ * n))).card : ℝ) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  calc (1 / 2) * δ * ρ ^ 2 * n ≤ (1 / 2) * δ * 1 * n := by gcongr
    _ = (1 / 2) * δ * n := by ring
    _ ≤ _ := card_spread_coords_of_mem_incompressible hδ hρ hv

end SpreadLemmas

/-! ### 3. Deterministic column-distance and Schur-complement reductions -/

section ColumnDistance

/-- **Deterministic column-distance lower bound**: for any `M : Matrix (Fin n) (Fin n) ℝ`, vector
`v`, and column `i`, `|v.ofLp i| * d_i(M) ≤ ‖M.toEuclideanLin v‖`. -/
theorem abs_apply_mul_infDist_col_le_norm_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v.ofLp i| * Metric.infDist (WithLp.toLp 2 fun k ↦ M k i)
      (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦ WithLp.toLp 2 fun k ↦ M k j.1)) ≤
      ‖M.toEuclideanLin v‖ := by
  by_cases hvi : v.ofLp i = 0
  · simp [hvi]
  · have hvi_pos : 0 < |v.ofLp i| := abs_pos.mpr hvi
    let c : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun k ↦ M k j
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦ c j.1)
    let w : EuclideanSpace ℝ (Fin n) := ∑ j ∈ Finset.univ.erase i, (-(v.ofLp j / v.ofLp i)) • c j
    have hw_mem : w ∈ H := Submodule.sum_mem H fun j hj ↦
      Submodule.smul_mem H _ (Submodule.subset_span ⟨⟨j, Finset.ne_of_mem_erase hj⟩, rfl⟩)
    have hinf_le : Metric.infDist (c i) (H : Set (EuclideanSpace ℝ (Fin n))) ≤ ‖c i - w‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hw_mem
    have hcomb : (v.ofLp i) • (c i - w) = M.toEuclideanLin v := by
      apply WithLp.ofLp_injective 2; ext k
      rw [show (M.toEuclideanLin v).ofLp k = ∑ j : Fin n, M k j * v.ofLp j by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct],
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_sum, Pi.smul_apply,
        Pi.sub_apply, Finset.sum_apply, smul_eq_mul, c, w]
      rw [mul_sub, Finset.mul_sum, show
        ∑ j ∈ Finset.univ.erase i, v.ofLp i * (-(v.ofLp j / v.ofLp i) * M k j) =
          -(∑ j ∈ Finset.univ.erase i, M k j * v.ofLp j) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hvi]]
      ring
    calc |v.ofLp i| * Metric.infDist (c i) (H : Set (EuclideanSpace ℝ (Fin n)))
        ≤ |v.ofLp i| * ‖c i - w‖ := mul_le_mul_of_nonneg_left hinf_le hvi_pos.le
      _ = ‖(v.ofLp i) • (c i - w)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖M.toEuclideanLin v‖ := by rw [hcomb]

/-- Specialization of `abs_apply_mul_infDist_col_le_norm_mulVec` to `M.minSingularValue`. -/
theorem abs_apply_mul_infDist_col_le_minSingularValue {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)}
    (hmin : ‖M.toEuclideanLin v‖ = M.minSingularValue) (i : Fin n) :
    |v.ofLp i| * Metric.infDist (WithLp.toLp 2 fun k ↦ M k i)
      (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦ WithLp.toLp 2 fun k ↦ M k j.1)) ≤
      M.minSingularValue :=
  (abs_apply_mul_infDist_col_le_norm_mulVec M v i).trans_eq hmin

/-- **Rudelson--Vershynin column-distance Markov bound** for incompressible vectors. -/
theorem measureReal_exists_incompressible_le_of_col_dist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    {δ ρ ε : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    P.real {ω | ∃ v ∈ incompressibleVectors n δ ρ, ‖(A ω).toEuclideanLin v‖ ≤ ε} ≤
      (δ * n / 2)⁻¹ * ∑ i : Fin n, P.real {ω | Metric.infDist (WithLp.toLp 2 fun j ↦ A ω j i)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
          WithLp.toLp 2 fun k ↦ A ω k j.1)) ≤ ε * Real.sqrt (2 * n) / ρ} := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hemp : {ω : Ω | ∃ v ∈ incompressibleVectors 0 δ ρ, ‖(A ω).toEuclideanLin v‖ ≤ ε} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro v hv; have hv0 : v = 0 := Subsingleton.elim v 0; have hv1 := hv.1
      rw [hv0, norm_zero] at hv1; exact False.elim (zero_ne_one hv1)
    rw [hemp]; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hdn_pos : 0 < δ * n / 2 := by positivity
    let E : Fin n → Set Ω := fun i ↦ {ω | Metric.infDist (WithLp.toLp 2 fun j ↦ A ω j i)
      (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
        WithLp.toLp 2 fun k ↦ A ω k j.1)) ≤ ε * Real.sqrt (2 * n) / ρ}
    let U : Fin n → Set Ω := fun i ↦ toMeasurable P (E i)
    have hU_meas (i : Fin n) : MeasurableSet (U i) := measurableSet_toMeasurable P (E i)
    let F : Ω → ℝ≥0∞ := fun ω ↦ ∑ i : Fin n, (U i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
    have hF_meas : Measurable F :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hU_meas i)
    let Ev : Set Ω := {ω | ∃ v ∈ incompressibleVectors n δ ρ, ‖(A ω).toEuclideanLin v‖ ≤ ε}
    have hEv_sub : Ev ⊆ {ω | ENNReal.ofReal (δ * n / 2) ≤ F ω} := by
      intro ω ⟨v, hv, hAv⟩
      have hspread := card_spread_coords_of_mem_incompressible hδ hρ hv
      let G : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
        ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ * n))
      have hG_sub : ∀ i ∈ G, ω ∈ U i := fun i hi ↦ subset_toMeasurable P (E i) <| by
        have hvi : ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| := (Finset.mem_filter.mp hi).2.1
        have hsqrt_pos : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
        let d := Metric.infDist (WithLp.toLp 2 fun j ↦ A ω j i)
          (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
            WithLp.toLp 2 fun k ↦ A ω k j.1))
        have hprod : (ρ / Real.sqrt (2 * n)) * d ≤ ε :=
          (mul_le_mul_of_nonneg_right hvi Metric.infDist_nonneg).trans
            ((abs_apply_mul_infDist_col_le_norm_mulVec (A ω) v i).trans hAv)
        change d ≤ ε * Real.sqrt (2 * n) / ρ; rw [le_div_iff₀ hρ]
        have h1 : ρ * d / Real.sqrt (2 * n) ≤ ε := by rwa [div_mul_eq_mul_div] at hprod
        linarith [(div_le_iff₀ hsqrt_pos).mp h1]
      have hcard_le : (G.card : ℝ≥0∞) ≤ F ω :=
        (by simp : (G.card : ℝ≥0∞) = ∑ _i ∈ G, (1 : ℝ≥0∞)).trans_le <|
          (Finset.sum_le_sum fun i hi ↦ by rw [Set.indicator_of_mem (hG_sub i hi)]).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le)
      have hle_ofR : ENNReal.ofReal (δ * n / 2) ≤ (G.card : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast G.card]
        exact ENNReal.ofReal_le_ofReal (by dsimp [G]; linarith)
      exact hle_ofR.trans hcard_le
    have hlint_eq : ∫⁻ ω, F ω ∂P = ∑ i : Fin n, P (E i) := by
      dsimp [F]; rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hU_meas i)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [lintegral_indicator (hU_meas i), lintegral_const, one_mul,
          Measure.restrict_apply_univ, measure_toMeasurable]
    have hmeas_le : ENNReal.ofReal (δ * n / 2) * P Ev ≤ ∑ i : Fin n, P (E i) :=
      (mul_le_mul_right (measure_mono hEv_sub) _).trans
        ((mul_meas_ge_le_lintegral₀ hF_meas.aemeasurable _).trans_eq hlint_eq)
    have htoReal := ENNReal.toReal_mono
      (ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top P (E i))) hmeas_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdn_pos.le,
      ENNReal.toReal_sum fun i _ ↦ measure_ne_top P (E i)] at htoReal
    change P.real Ev ≤ (δ * n / 2)⁻¹ * ∑ i : Fin n, P.real (E i)
    rw [measureReal_def]; simp_rw [measureReal_def]; exact (le_inv_mul_iff₀ hdn_pos).mpr htoReal

/-- Bordered `(n + 1) × (n + 1)` matrix with top-left `A` and last row/column `(X, a)`. -/
def borderedSymmMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) (a : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases a (fun j' ↦ X j') j)
    (fun i' ↦ Fin.lastCases (X i') (fun j' ↦ A i' j') j) i

/-- Definitional expansion of `ProbabilityTheory.borderedSymmMatrix`. -/
theorem borderedSymmMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → ℝ) (a : ℝ) :
    borderedSymmMatrix A X a = Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases a (fun j' ↦ X j') j)
      (fun i' ↦ Fin.lastCases (X i') (fun j' ↦ A i' j') j) i := by rfl

@[simp, grind =] theorem borderedSymmMatrix_castSucc_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (a : ℝ) (i j : Fin n) :
    borderedSymmMatrix A X a i.castSucc j.castSucc = A i j := by simp [borderedSymmMatrix_def]

@[simp, grind =] theorem borderedSymmMatrix_castSucc_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    borderedSymmMatrix A X a i.castSucc (Fin.last n) = X i := by simp [borderedSymmMatrix_def]

@[simp, grind =] theorem borderedSymmMatrix_last_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (a : ℝ) (j : Fin n) :
    borderedSymmMatrix A X a (Fin.last n) j.castSucc = X j := by simp [borderedSymmMatrix_def]

@[simp, grind =] theorem borderedSymmMatrix_last_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (a : ℝ) :
    borderedSymmMatrix A X a (Fin.last n) (Fin.last n) = a := by simp [borderedSymmMatrix_def]

/-- `borderedSymmMatrix A X a` is symmetric if and only if `A` is symmetric. -/
@[simp] theorem isSymm_borderedSymmMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → ℝ) (a : ℝ) : (borderedSymmMatrix A X a).IsSymm ↔ A.IsSymm := by
  refine ⟨fun h ↦ Matrix.IsSymm.ext fun i j ↦ by simpa using h.apply i.castSucc j.castSucc,
    fun h ↦ Matrix.IsSymm.ext fun i j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simpa using h.apply i' j'

/-- **Schur-complement hyperplane distance identity**: for symmetric invertible `A`, the Euclidean
distance from the last column `(X, a)` of `B = borderedSymmMatrix A X a` to the span of the first
`n` columns equals `|dotProduct X (A⁻¹ *ᵥ X) - a| / √(1 + ‖A⁻¹ *ᵥ X‖₂ ^ 2)`. -/
theorem infDist_lastCol_eq_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hdet : IsUnit A.det) (X : Fin n → ℝ) (a : ℝ) :
    let B := borderedSymmMatrix A X a
    Metric.infDist (WithLp.toLp 2 fun k : Fin (n + 1) ↦ B k (Fin.last n))
      (Submodule.span ℝ (Set.range fun j : {j : Fin (n + 1) // j ≠ Fin.last n} ↦
        WithLp.toLp 2 fun k : Fin (n + 1) ↦ B k j.1)) =
      |dotProduct X (A⁻¹ *ᵥ X) - a| / Real.sqrt (1 + ‖WithLp.toLp 2 (A⁻¹ *ᵥ X)‖ ^ 2) := by
  intro B; let u : Fin n → ℝ := A⁻¹ *ᵥ X
  have hAu : A *ᵥ u = X := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let ν : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 fun k : Fin (n + 1) ↦ Fin.lastCases (-1 : ℝ) (fun i ↦ u i) k
  have hν_norm_sq : ‖ν‖ ^ 2 = 1 + ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
    simp only [ν, Fin.lastCases_last, Fin.lastCases_castSucc, Real.norm_eq_abs, sq_abs]; ring
  have hν_norm_pos : 0 < ‖ν‖ := lt_of_le_of_ne (norm_nonneg ν) fun h0 ↦ by
    have hsq_pos : 0 < ‖ν‖ ^ 2 := by linarith [sq_nonneg ‖WithLp.toLp 2 u‖]
    rw [← h0, zero_pow two_ne_zero] at hsq_pos; linarith
  have hν_norm : ‖ν‖ = Real.sqrt (1 + ‖WithLp.toLp 2 u‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ν), hν_norm_sq]
  let colLast : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 fun k : Fin (n + 1) ↦ B k (Fin.last n)
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    Submodule.span ℝ (Set.range fun j : {j : Fin (n + 1) // j ≠ Fin.last n} ↦
      WithLp.toLp 2 fun k : Fin (n + 1) ↦ B k j.1)
  have hν_ortho : ∀ w ∈ H, ⟪ν, w⟫_ℝ = 0 := by
    refine fun w hw ↦ Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨⟨j, hj⟩, rfl⟩; obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [ν, B, borderedSymmMatrix_castSucc_castSucc, borderedSymmMatrix_last_castSucc,
      Fin.lastCases_castSucc, Fin.lastCases_last, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : Fin n, A i j' * u i = X j' := by
      have h1 := congrFun hAu j'; simp only [Matrix.mulVec, dotProduct] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j']
    linarith
  have hinner_colLast : ⟪ν, colLast⟫_ℝ = dotProduct X u - a := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [ν, colLast, B, borderedSymmMatrix_castSucc_last, borderedSymmMatrix_last_last,
      Fin.lastCases_castSucc, Fin.lastCases_last, RCLike.inner_apply, conj_trivial, dotProduct]
    ring
  let c₀ : ℝ := (dotProduct X u - a) / ‖ν‖ ^ 2
  let y₀ : Fin n → ℝ := fun i ↦ X i - c₀ * u i
  let z₀ : Fin n → ℝ := A⁻¹ *ᵥ y₀
  have hAz₀ : A *ᵥ z₀ = y₀ := by
    dsimp [z₀]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let wStar : EuclideanSpace ℝ (Fin (n + 1)) :=
    ∑ j : Fin n, (z₀ j) • (WithLp.toLp 2 fun k : Fin (n + 1) ↦ B k j.castSucc)
  have hwStar_mem : wStar ∈ H := Submodule.sum_mem H fun j _ ↦ Submodule.smul_mem H _
    (Submodule.subset_span ⟨⟨j.castSucc, Fin.castSucc_ne_last j⟩, rfl⟩)
  have hXz₀ : dotProduct X z₀ = a + c₀ := by
    have h1 : dotProduct u y₀ = dotProduct X z₀ := by
      rw [← hAz₀, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, hAu]
    have h2 : dotProduct u y₀ = dotProduct X u - c₀ * ‖WithLp.toLp 2 u‖ ^ 2 := by
      simp only [y₀, dotProduct, mul_sub, Finset.sum_sub_distrib, EuclideanSpace.norm_sq_eq]
      congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]; ring
    have hν_ne : ‖ν‖ ^ 2 ≠ 0 := (pow_pos hν_norm_pos 2).ne'
    have h3 : dotProduct X u - c₀ * ‖WithLp.toLp 2 u‖ ^ 2 = a + c₀ := by
      dsimp [c₀]; rw [hν_norm_sq] at hν_ne ⊢; field_simp [hν_ne]; ring
    linarith
  have hdiff_eq : colLast - wStar = c₀ • ν := by
    apply WithLp.ofLp_injective 2; ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colLast, wStar, ν, B,
        borderedSymmMatrix_last_last, borderedSymmMatrix_last_castSucc, Fin.lastCases_last]
      rw [show ∑ j : Fin n, z₀ j * X j = dotProduct X z₀ from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hXz₀]; ring
    · simp only [WithLp.ofLp_sub, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colLast, wStar, ν, B,
        borderedSymmMatrix_castSucc_last, borderedSymmMatrix_castSucc_castSucc,
        Fin.lastCases_castSucc]
      have hi := congrFun hAz₀ i; simp only [Matrix.mulVec, dotProduct] at hi
      rw [show ∑ j : Fin n, z₀ j * A i j = y₀ i by
        rw [← hi]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; dsimp [y₀]; ring
  have hnorm_c₀ν : ‖c₀ • ν‖ = |dotProduct X u - a| / Real.sqrt (1 + ‖WithLp.toLp 2 u‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hν_norm_pos 2),
      show |dotProduct X u - a| / ‖ν‖ ^ 2 * ‖ν‖ = |dotProduct X u - a| / ‖ν‖ by
        field_simp [hν_norm_pos.ne'], hν_norm]
  apply le_antisymm
  · calc Metric.infDist colLast (H : Set (EuclideanSpace ℝ (Fin (n + 1))))
        ≤ dist colLast wStar := Metric.infDist_le_dist_of_mem hwStar_mem
      _ = |dotProduct X u - a| / Real.sqrt (1 + ‖WithLp.toLp 2 u‖ ^ 2) := by
          rw [dist_eq_norm, hdiff_eq, hnorm_c₀ν]
  · refine (Metric.le_infDist ⟨0, H.zero_mem⟩).mpr fun w hw ↦ ?_
    have hcs := abs_real_inner_le_norm ν (colLast - w)
    rw [inner_sub_right, hinner_colLast, hν_ortho w hw, sub_zero] at hcs
    rw [dist_eq_norm, ← hν_norm, div_le_iff₀ hν_norm_pos]; linarith

end ColumnDistance

end ProbabilityTheory
