/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.RealPolyhedra

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Multi-Disjunct Balas Extended Formulations and Disjunctive Vertex Structure

This module develops Balas's multi-disjunct perspective extended formulation for finite unions of
real half-space polyhedra, its exact convex-hull projection under shared recession structure, the
extreme-point characterizations of both projected disjunctive hulls and lifted extended polyhedra,
and linear minimum attainment at extreme points on bounded optimal faces. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `Optimization.balasExtendedLift`: canonical lift of `w : n → ℝ` into the `k`-th disjunct slot
  `(w, Pi.single k w, Pi.single k 1)`.
* `Optimization.balasExtendedSet`: Balas's lifted perspective extended polyhedron in
  `(n → ℝ) × (κ → n → ℝ) × (κ → ℝ)` for a finite family of half-space systems `A k *ᵥ z ≤ b k`.
* `Optimization.balasExtendedProj`: projection onto `n → ℝ` of `Optimization.balasExtendedSet`.

## Main results

* `Optimization.convex_balasExtendedSet`, `Optimization.convex_balasExtendedProj`,
  `Optimization.balasExtendedProj_eq_image_fst`,
  `Optimization.balasExtendedLift_mem_balasExtendedSet`,
  `Optimization.convexHull_iUnion_halfspacePolyhedron_subset_balasExtendedProj`: convexity,
  projection identity, single-disjunct lift characterization, and unconditional convex-hull
  containment.
* `Optimization.convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj`,
  `Optimization.convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj_of_trivialRecession`,
  `Optimization.convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj_of_isBounded`,
  `Optimization.isClosed_convexHull_iUnion_halfspacePolyhedron`: Balas's multi-disjunct
  convex-hull exactness under recession absorption (with trivial-recession and bounded
  specializations) and closedness of the disjunctive convex hull under shared recession cones.
* `Optimization.extremePoints_convexHull_iUnion_subset`,
  `Optimization.mem_extremePoints_balasExtendedSet_imp`,
  `Optimization.balasExtendedLift_mem_extremePoints_balasExtendedSet`: projected and lifted
  extreme-point characterizations showing that lifted vertices activate a unique binary multiplier
  with zero inactive copies and an extreme point of the active disjunct.
* `Optimization.exists_mem_extremePoints_isLeast_convexHull_iUnion_halfspacePolyhedron`,
  `Optimization.exists_mem_extremePoints_isLeast_balasExtendedSet`: attainment of linear minima
  at extreme points of the disjunctive convex hull and the lifted extended polyhedron when
  sublevel sets are bounded.
* `Optimization.balasExtendedProj_three_disjunct_exact_fin2`,
  `Optimization.balasExtendedProj_distinct_recession_strict_fin1`,
  `Optimization.balasExtendedProj_empty_unbounded_strict_fin1`: concrete three-disjunct exactness
  and recession/emptiness sharpness witnesses.

## References

* E. Balas, *Disjunctive Programming*, Annals of Discrete Mathematics **5** (1979), 3–51,
  `doi:10.1016/s0167-5060(08)70342-x`.
* E. Balas, *Disjunctive programming: Properties of the convex hull of feasible points*, Discrete
  Applied Mathematics **89** (1998), no. 1–3, 3–44, `doi:10.1016/s0166-218x(98)00136-x`.
* E. Balas, *Disjunctive Programming*, Springer International Publishing, 2018, Chapter 2,
  Theorem 2.1 and Corollary 2.2, `doi:10.1007/978-3-030-00148-3`.
* M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer International
  Publishing, 2014, `doi:10.1007/978-3-319-11008-0`.
-/

public section

open Set
open scoped Matrix Pointwise

namespace Optimization

/-! ### 1. Multi-Disjunct Balas Extended Set and Projection -/

section SingleLift

/-- Canonical lift of a vector `w : n → ℝ` into the `k`-th disjunct slot of the Balas extended
space, placing `w` in copy `k`, `0` in all other copies, and `1` in multiplier `k`. -/
@[expose]
def balasExtendedLift {κ n : Type*} [DecidableEq κ] (k : κ) (w : n → ℝ) :
    (n → ℝ) × (κ → n → ℝ) × (κ → ℝ) :=
  (w, Pi.single k w, Pi.single k 1)

/-- Definitional equality for `Optimization.balasExtendedLift`. -/
lemma balasExtendedLift_def {κ n : Type*} [DecidableEq κ] (k : κ) (w : n → ℝ) :
    balasExtendedLift k w = (w, Pi.single k w, Pi.single k 1) :=
  rfl

/-- First coordinate of `balasExtendedLift k w`. -/
@[simp]
lemma balasExtendedLift_fst {κ n : Type*} [DecidableEq κ] (k : κ) (w : n → ℝ) :
    (balasExtendedLift k w).1 = w :=
  rfl

end SingleLift

section ExtendedFormulation

variable {κ n : Type*} [Fintype κ] [Fintype n] {m : κ → Type*}

/-- Balas's lifted perspective extended set in `(n → ℝ) × (κ → n → ℝ) × (κ → ℝ)` associated with a
finite family of half-space systems `A k *ᵥ z ≤ b k` (`k : κ`), consisting of triples
`(w, wCopy, lam)` with `lam ≥ 0`, `∑ k, lam k = 1`, `w = ∑ k, wCopy k`, and
`A k *ᵥ wCopy k ≤ lam k • b k` for every `k : κ`. -/
@[expose]
def balasExtendedSet (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    Set ((n → ℝ) × (κ → n → ℝ) × (κ → ℝ)) :=
  {ξ | (∀ k, 0 ≤ ξ.2.2 k) ∧ ∑ k, ξ.2.2 k = 1 ∧ ξ.1 = ∑ k, ξ.2.1 k ∧
    ∀ k, A k *ᵥ ξ.2.1 k ≤ ξ.2.2 k • b k}

/-- Definitional equality for `Optimization.balasExtendedSet`. -/
lemma balasExtendedSet_def (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    balasExtendedSet A b =
      {ξ | (∀ k, 0 ≤ ξ.2.2 k) ∧ ∑ k, ξ.2.2 k = 1 ∧ ξ.1 = ∑ k, ξ.2.1 k ∧
        ∀ k, A k *ᵥ ξ.2.1 k ≤ ξ.2.2 k • b k} :=
  rfl

/-- Membership characterization for `Optimization.balasExtendedSet`. -/
@[simp, grind =]
lemma mem_balasExtendedSet_iff {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    {ξ : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ)} :
    ξ ∈ balasExtendedSet A b ↔
      (∀ k, 0 ≤ ξ.2.2 k) ∧ ∑ k, ξ.2.2 k = 1 ∧ ξ.1 = ∑ k, ξ.2.1 k ∧
        ∀ k, A k *ᵥ ξ.2.1 k ≤ ξ.2.2 k • b k :=
  Iff.rfl

/-- Every Balas extended set `balasExtendedSet A b` is convex. -/
theorem convex_balasExtendedSet (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    Convex ℝ (balasExtendedSet A b) := by
  rintro ξ₁ ⟨hnn₁, hsumLam₁, hsumw₁, hA₁⟩ ξ₂ ⟨hnn₂, hsumLam₂, hsumw₂, hA₂⟩ α β hα hβ hαβ
  refine ⟨fun k ↦ add_nonneg (mul_nonneg hα (hnn₁ k)) (mul_nonneg hβ (hnn₂ k)), ?_, ?_,
    fun k i ↦ ?_⟩
  · calc ∑ k, (α * ξ₁.2.2 k + β * ξ₂.2.2 k)
      _ = α * (∑ k, ξ₁.2.2 k) + β * (∑ k, ξ₂.2.2 k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hsumLam₁, hsumLam₂]; linarith
  · ext j
    calc α * ξ₁.1 j + β * ξ₂.1 j
      _ = α * (∑ k, ξ₁.2.1 k j) + β * (∑ k, ξ₂.2.1 k j) := by
          rw [hsumw₁, hsumw₂, Finset.sum_apply, Finset.sum_apply]
      _ = ∑ k, (α * ξ₁.2.1 k j + β * ξ₂.2.1 k j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = (∑ k, (α • ξ₁.2.1 + β • ξ₂.2.1) k) j := by rw [Finset.sum_apply]; rfl
  · have h₁ : (A k *ᵥ ξ₁.2.1 k) i ≤ ξ₁.2.2 k * b k i := hA₁ k i
    have h₂ : (A k *ᵥ ξ₂.2.1 k) i ≤ ξ₂.2.2 k * b k i := hA₂ k i
    change (A k *ᵥ (α • ξ₁.2.1 k + β • ξ₂.2.1 k)) i ≤ (α * ξ₁.2.2 k + β * ξ₂.2.2 k) * b k i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc α * (A k *ᵥ ξ₁.2.1 k) i + β * (A k *ᵥ ξ₂.2.1 k) i
      _ ≤ α * (ξ₁.2.2 k * b k i) + β * (ξ₂.2.2 k * b k i) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ hα) (mul_le_mul_of_nonneg_left h₂ hβ)
      _ = (α * ξ₁.2.2 k + β * ξ₂.2.2 k) * b k i := by ring

/-- Projection onto `n → ℝ` of `balasExtendedSet A b`, consisting of all vectors `w : n → ℝ`
admitting disjunct copies `wCopy : κ → n → ℝ` and convex weights `lam : κ → ℝ` in
`balasExtendedSet A b`. -/
@[expose]
def balasExtendedProj (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) : Set (n → ℝ) :=
  {w | ∃ (wCopy : κ → n → ℝ) (lam : κ → ℝ),
    (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧ w = ∑ k, wCopy k ∧
    ∀ k, A k *ᵥ wCopy k ≤ lam k • b k}

/-- Definitional equality for `Optimization.balasExtendedProj`. -/
lemma balasExtendedProj_def (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    balasExtendedProj A b =
      {w | ∃ (wCopy : κ → n → ℝ) (lam : κ → ℝ),
        (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧ w = ∑ k, wCopy k ∧
        ∀ k, A k *ᵥ wCopy k ≤ lam k • b k} :=
  rfl

/-- Membership characterization for `Optimization.balasExtendedProj`. -/
@[simp, grind =]
lemma mem_balasExtendedProj_iff {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ} {w : n → ℝ} :
    w ∈ balasExtendedProj A b ↔
      ∃ (wCopy : κ → n → ℝ) (lam : κ → ℝ),
        (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧ w = ∑ k, wCopy k ∧
        ∀ k, A k *ᵥ wCopy k ≤ lam k • b k :=
  Iff.rfl

/-- `balasExtendedProj A b` is the first-coordinate image of `balasExtendedSet A b`. -/
theorem balasExtendedProj_eq_image_fst (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    balasExtendedProj A b = Prod.fst '' balasExtendedSet A b := by
  ext w
  simp only [mem_balasExtendedProj_iff, Set.mem_image, Prod.exists, mem_balasExtendedSet_iff]
  constructor
  · rintro ⟨wCopy, lam, h1, h2, h3, h4⟩
    exact ⟨w, wCopy, lam, ⟨h1, h2, h3, h4⟩, rfl⟩
  · rintro ⟨_, wCopy, lam, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨wCopy, lam, h1, h2, h3, h4⟩

/-- `balasExtendedProj A b` is convex in `n → ℝ`. -/
theorem convex_balasExtendedProj (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    Convex ℝ (balasExtendedProj A b) := by
  rw [balasExtendedProj_eq_image_fst]
  exact (convex_balasExtendedSet A b).linear_image (LinearMap.fst ℝ (n → ℝ) _)

/-- `balasExtendedLift k w` lies in `balasExtendedSet A b` if and only if `w` lies in the `k`-th
disjunct `(A k).halfspacePolyhedron (b k)`. -/
theorem balasExtendedLift_mem_balasExtendedSet [DecidableEq κ]
    {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ} {k : κ} {w : n → ℝ} :
    balasExtendedLift k w ∈ balasExtendedSet A b ↔ w ∈ (A k).halfspacePolyhedron (b k) := by
  rw [mem_balasExtendedSet_iff, Matrix.mem_halfspacePolyhedron_iff]
  simp only [balasExtendedLift_def]
  constructor
  · rintro ⟨_, _, _, hA⟩
    simpa using hA k
  · intro hw
    refine ⟨fun j ↦ ?_, by simp, by simp, fun j ↦ ?_⟩
    · by_cases hjk : j = k <;> simp [hjk]
    · by_cases hjk : j = k
      · subst hjk; simpa using hw
      · simp [hjk]

/-- Every disjunct `(A k).halfspacePolyhedron (b k)` is contained in `balasExtendedProj A b`. -/
theorem iUnion_halfspacePolyhedron_subset_balasExtendedProj
    (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    (⋃ k : κ, (A k).halfspacePolyhedron (b k)) ⊆ balasExtendedProj A b := by
  classical
  rintro w ⟨_, ⟨k, rfl⟩, hw⟩
  rw [balasExtendedProj_eq_image_fst]
  exact ⟨balasExtendedLift k w, balasExtendedLift_mem_balasExtendedSet.mpr hw, rfl⟩

/-- Unconditional inclusion of the convex hull of a finite union of half-space polyhedra inside
`balasExtendedProj A b`. -/
theorem convexHull_iUnion_halfspacePolyhedron_subset_balasExtendedProj
    (A : ∀ k, Matrix (m k) n ℝ) (b : ∀ k, m k → ℝ) :
    convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) ⊆ balasExtendedProj A b :=
  convexHull_min (iUnion_halfspacePolyhedron_subset_balasExtendedProj A b)
    (convex_balasExtendedProj A b)

end ExtendedFormulation

/-! ### 2. Multi-Disjunct Balas Convex-Hull Theorem and Closedness -/

section HullExactness

variable {κ n : Type*} [Fintype κ] [Fintype n] {m : κ → Type*}

private lemma inv_smul_mem_halfspacePolyhedron {μ : Type*} {M : Matrix μ n ℝ} {d : μ → ℝ}
    {t : ℝ} {v : n → ℝ} (ht : 0 < t) (hM : M *ᵥ v ≤ t • d) :
    t⁻¹ • v ∈ M.halfspacePolyhedron d := fun i ↦ by
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc t⁻¹ * (M *ᵥ v) i
    _ ≤ t⁻¹ * (t * d i) := mul_le_mul_of_nonneg_left (hM i) (inv_nonneg.mpr ht.le)
    _ = d i := inv_mul_cancel_left₀ ht.ne' (d i)

/-- **Balas multi-disjunct convex-hull theorem (recession-absorption form).** If every homogeneous
vector `d` satisfying `A j *ᵥ d ≤ 0` for any index `j : κ` also satisfies `A k *ᵥ d ≤ 0` for every
index `k : κ` whose disjunct `(A k).halfspacePolyhedron (b k)` is nonempty (in particular, whenever
all disjuncts are nonempty and share a common recession cone), then the convex hull of
`⋃ k, (A k).halfspacePolyhedron (b k)` coincides with `balasExtendedProj A b`. -/
theorem convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj
    {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hrec : ∀ j k : κ, ((A k).halfspacePolyhedron (b k)).Nonempty →
      ∀ d : n → ℝ, A j *ᵥ d ≤ 0 → A k *ᵥ d ≤ 0) :
    convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) = balasExtendedProj A b := by
  classical
  refine Subset.antisymm
    (convexHull_iUnion_halfspacePolyhedron_subset_balasExtendedProj A b) ?_
  rintro w ⟨wCopy, lam, hnn, hsumLam, rfl, hAw⟩
  -- Step 1: Partition indices into active (`0 < lam k`) and inactive (`lam k = 0`) disjuncts.
  let P : Finset κ := Finset.univ.filter fun k ↦ 0 < lam k
  let Z : Finset κ := Finset.univ.filter fun k ↦ ¬ 0 < lam k
  have hP_ne : P.Nonempty := by
    by_contra hP_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hP_emp
    have hzero : ∀ k ∈ (Finset.univ : Finset κ), lam k = 0 := fun k hk ↦ by
      have hk_not : k ∉ P := by rw [hP_emp]; exact Finset.notMem_empty k
      have hle : lam k ≤ 0 := not_lt.mp (fun hpos ↦ hk_not (Finset.mem_filter.mpr ⟨hk, hpos⟩))
      exact le_antisymm hle (hnn k)
    have hsum0 : ∑ k, lam k = 0 := Finset.sum_eq_zero hzero
    linarith
  obtain ⟨k₀, hk₀P⟩ := hP_ne
  have hk₀_pos : 0 < lam k₀ := (Finset.mem_filter.mp hk₀P).2
  have hk₀_ne : ((A k₀).halfspacePolyhedron (b k₀)).Nonempty :=
    ⟨_, inv_smul_mem_halfspacePolyhedron hk₀_pos (hAw k₀)⟩
  -- Step 2: Absorb the sum `r` of inactive copies into the active disjunct `k₀`.
  let r : n → ℝ := ∑ j ∈ Z, wCopy j
  have hr_rec : A k₀ *ᵥ r ≤ 0 := by
    have hZ_zero : ∀ j ∈ Z, A k₀ *ᵥ wCopy j ≤ 0 := fun j hjZ ↦ by
      have hj_eq : lam j = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hjZ).2) (hnn j)
      exact hrec j k₀ hk₀_ne (wCopy j) (by simpa [hj_eq] using hAw j)
    intro i
    have hmul_sum : (A k₀ *ᵥ r) i = ∑ j ∈ Z, (A k₀ *ᵥ wCopy j) i := by
      simp only [r, Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hmul_sum]
    exact Finset.sum_nonpos fun j hjZ ↦ hZ_zero j hjZ i
  let z : κ → n → ℝ := fun k ↦
    if k = k₀ then (lam k₀)⁻¹ • (wCopy k₀ + r) else (lam k)⁻¹ • wCopy k
  have hz_mem : ∀ k ∈ P, z k ∈ ⋃ j : κ, (A j).halfspacePolyhedron (b j) := fun k hkP ↦ by
    have hk_pos : 0 < lam k := (Finset.mem_filter.mp hkP).2
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      simp only [z, ↓reduceIte]
      refine inv_smul_mem_halfspacePolyhedron hk_pos fun i ↦ ?_
      rw [Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [show (A k *ᵥ wCopy k) i ≤ lam k * b k i from hAw k i,
        show (A k *ᵥ r) i ≤ 0 from hr_rec i]
    · simp only [z, hkk₀, ↓reduceIte]
      exact inv_smul_mem_halfspacePolyhedron hk_pos (hAw k)
  -- Step 3: Express `∑ k, wCopy k` as the `lam`-weighted center of mass of `z` on `P`.
  have hsumP_lam : ∑ k ∈ P, lam k = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun k : κ ↦ 0 < lam k) lam
    have hZ0 : ∑ k ∈ Z, lam k = 0 := Finset.sum_eq_zero fun k hkZ ↦
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hkZ).2) (hnn k)
    change ∑ k ∈ P, lam k + ∑ k ∈ Z, lam k = ∑ k, lam k at hsplit
    linarith
  have hcomb : ∑ k ∈ P, lam k • z k = ∑ k, wCopy k := by
    have hterm : ∀ k ∈ P, lam k • z k = if k = k₀ then wCopy k₀ + r else wCopy k := fun k hkP ↦ by
      have hk_pos : 0 < lam k := (Finset.mem_filter.mp hkP).2
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        simp [z, smul_smul, mul_inv_cancel₀ hk_pos.ne']
      · simp [z, hkk₀, smul_smul, mul_inv_cancel₀ hk_pos.ne']
    rw [Finset.sum_congr rfl hterm]
    have hadd : (∑ k ∈ P, if k = k₀ then wCopy k₀ + r else wCopy k) =
        (∑ k ∈ P, wCopy k) + r := by
      have hsplit_r : ∀ k ∈ P,
          (if k = k₀ then wCopy k₀ + r else wCopy k) =
            wCopy k + (if k = k₀ then r else 0) := fun k _ ↦ by
        by_cases h : k = k₀
        · subst h; simp
        · simp [h]
      rw [Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib, Finset.sum_ite_eq' P k₀]
      simp [hk₀P]
    rw [hadd]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : κ ↦ 0 < lam k) wCopy
  have hcm : P.centerMass lam z ∈ convexHull ℝ (⋃ j : κ, (A j).halfspacePolyhedron (b j)) :=
    P.centerMass_mem_convexHull (fun k hkP ↦ (Finset.mem_filter.mp hkP).2.le)
      (by rw [hsumP_lam]; exact zero_lt_one) hz_mem
  have hcm_eq : P.centerMass lam z = ∑ k, wCopy k := by
    simp [Finset.centerMass, hsumP_lam, hcomb]
  rwa [hcm_eq] at hcm

/-- Specialization of Balas's convex-hull theorem when every homogeneous system `A k *ᵥ d ≤ 0` has
trivial recession cone `{0}` (requiring no nonemptiness hypothesis on individual disjuncts). -/
theorem convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj_of_trivialRecession
    {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hrec : ∀ (k : κ) (d : n → ℝ), A k *ᵥ d ≤ 0 → d = 0) :
    convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) = balasExtendedProj A b :=
  convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj fun j _ _ d hd ↦ by
    rw [hrec j d hd, Matrix.mulVec_zero]

private lemma trivialRecession_of_nonempty_isBounded {μ : Type*} {M : Matrix μ n ℝ} {d₀ : μ → ℝ}
    (hne : (M.halfspacePolyhedron d₀).Nonempty)
    (hbdd : Bornology.IsBounded (M.halfspacePolyhedron d₀)) :
    ∀ d : n → ℝ, M *ᵥ d ≤ 0 → d = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  intro d hd
  by_contra hne0
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hne0
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0 + 1) / ‖d‖)
  have hxN : x₀ + (N : ℝ) • d ∈ M.halfspacePolyhedron d₀ := fun i ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [show (M *ᵥ x₀) i ≤ d₀ i from hx₀ i, show (M *ᵥ d) i ≤ 0 from hd i,
      Nat.cast_nonneg (α := ℝ) N]
  have hball : x₀ + (N : ℝ) • d ∈ Metric.closedBall x₀ C := hC hxN
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg N)] at hball
  linarith [(div_lt_iff₀ hpos).mp hN, le_max_left C 0]

/-- **Balas extended formulation for nonempty bounded polyhedra.** When every disjunct
`(A k).halfspacePolyhedron (b k)` is nonempty and bounded, the convex hull of
`⋃ k, (A k).halfspacePolyhedron (b k)` coincides with `balasExtendedProj A b`. -/
theorem convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj_of_isBounded
    {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hne : ∀ k : κ, ((A k).halfspacePolyhedron (b k)).Nonempty)
    (hbdd : ∀ k : κ, Bornology.IsBounded ((A k).halfspacePolyhedron (b k))) :
    convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) = balasExtendedProj A b :=
  convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj_of_trivialRecession fun k ↦
    trivialRecession_of_nonempty_isBounded (hne k) (hbdd k)

end HullExactness

section ClosedHull

/-- Under shared recession cones across all nonempty finite-row disjuncts, the convex hull
`convexHull ℝ (⋃ k, (A k).halfspacePolyhedron (b k))` is closed in `n → ℝ`. -/
theorem isClosed_convexHull_iUnion_halfspacePolyhedron {κ n : Type*} [Finite κ] [Fintype n]
    {m : κ → Type*} [∀ k, Finite (m k)] {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hrec : ∀ j k : κ, ((A j).halfspacePolyhedron (b j)).Nonempty →
      ((A k).halfspacePolyhedron (b k)).Nonempty →
      ∀ d : n → ℝ, A j *ᵥ d ≤ 0 → A k *ᵥ d ≤ 0) :
    IsClosed (convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k))) := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let K_ne : Finset κ := Finset.univ.filter fun k ↦ ((A k).halfspacePolyhedron (b k)).Nonempty
  rcases K_ne.eq_empty_or_nonempty with hK_emp | ⟨k₀, hk₀⟩
  · have hunion_emp : (⋃ k : κ, (A k).halfspacePolyhedron (b k)) = ∅ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro k hxk
      have hk_mem : k ∈ K_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hxk⟩⟩
      rw [hK_emp] at hk_mem
      exact Finset.notMem_empty k hk_mem
    rw [hunion_emp, convexHull_empty]
    exact isClosed_empty
  · -- Step 1: Extract a shared finitely generated recession cone `C₀` and finite vertex sets `Vk`.
    have hk₀_ne : ((A k₀).halfspacePolyhedron (b k₀)).Nonempty := (Finset.mem_filter.mp hk₀).2
    obtain ⟨_, R₀, _, _, _, hR₀_eq⟩ :=
      exists_finset_conv_add_cone_of_halfspacePolyhedron (A k₀) (b k₀) hk₀_ne
    have hVR_k : ∀ k : κ, ∃ Vk : Finset (n → ℝ),
        (((A k).halfspacePolyhedron (b k)).Nonempty →
          Vk.Nonempty ∧ (Vk : Set (n → ℝ)) ⊆ (A k).halfspacePolyhedron (b k) ∧
          (A k).halfspacePolyhedron (b k) =
            convexHull ℝ (Vk : Set (n → ℝ)) +
              (PointedCone.hull ℝ (R₀ : Set (n → ℝ)) : Set (n → ℝ))) := fun k ↦ by
      by_cases hne_k : ((A k).halfspacePolyhedron (b k)).Nonempty
      · obtain ⟨Vk, h1, h2, h3⟩ :=
          exists_finset_conv_add_recession_of_halfspacePolyhedron (A k) (b k) hne_k
        have hcone_eq : (A k).halfspacePolyhedron 0 =
            (PointedCone.hull ℝ (R₀ : Set (n → ℝ)) : Set (n → ℝ)) := by
          rw [← hR₀_eq]
          ext d
          exact ⟨hrec k k₀ hne_k hk₀_ne d, hrec k₀ k hk₀_ne hne_k d⟩
        exact ⟨Vk, fun _ ↦ ⟨h1, h2, hcone_eq ▸ h3⟩⟩
      · exact ⟨∅, fun h ↦ absurd h hne_k⟩
    choose Vk hVk using hVR_k
    -- Step 2: Identify the disjunctive hull with `conv(V_all) + C₀` and close via Minkowski–Weyl.
    let V_all : Finset (n → ℝ) := K_ne.biUnion Vk
    let C₀ : Set (n → ℝ) := (PointedCone.hull ℝ (R₀ : Set (n → ℝ)) : Set (n → ℝ))
    have hC₀_conv : Convex ℝ C₀ := (PointedCone.hull ℝ (R₀ : Set (n → ℝ))).convex
    have heq_hull : convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) =
        convexHull ℝ (V_all : Set (n → ℝ)) + C₀ := by
      refine Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ((convex_convexHull ℝ (V_all : Set (n → ℝ))).add hC₀_conv)
        rintro x ⟨_, ⟨k, rfl⟩, hxk⟩
        dsimp only at hxk
        have hk_mem : k ∈ K_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hxk⟩⟩
        have hdecomp := (hVk k ⟨x, hxk⟩).2.2
        rw [hdecomp] at hxk
        rcases hxk with ⟨u, hu, r, hr, rfl⟩
        have hsub : (Vk k : Set (n → ℝ)) ⊆ (V_all : Set (n → ℝ)) := fun v hv ↦
          Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_coe.mp hv⟩)
        exact ⟨u, convexHull_mono hsub hu, r, hr, rfl⟩
      · rintro _ ⟨u, hu, r, hr, rfl⟩
        have hV_sub : (V_all : Set (n → ℝ)) + C₀ ⊆
            convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) := by
          rintro _ ⟨v, hv, r', hr', rfl⟩
          obtain ⟨k, hk_mem, hvk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
          have hne_k := (Finset.mem_filter.mp hk_mem).2
          have hvr_mem : v + r' ∈ (A k).halfspacePolyhedron (b k) := by
            rw [(hVk k hne_k).2.2]
            exact ⟨v, subset_convexHull ℝ _ (Finset.mem_coe.mpr hvk), r', hr', rfl⟩
          exact subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨k, hvr_mem⟩)
        have hconv_rhs : Convex ℝ (convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k))) :=
          convex_convexHull ℝ _
        have hur_mem : ∀ v ∈ (V_all : Set (n → ℝ)),
            v + r ∈ convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) := fun v hv ↦
          hV_sub ⟨v, hv, r, hr, rfl⟩
        let τ : (n → ℝ) →ᵃ[ℝ] (n → ℝ) := AffineMap.id ℝ (n → ℝ) + AffineMap.const ℝ (n → ℝ) r
        have hτ_img : τ '' convexHull ℝ (V_all : Set (n → ℝ)) =
            convexHull ℝ (τ '' (V_all : Set (n → ℝ))) := τ.image_convexHull _
        have huτ : u + r ∈ τ '' convexHull ℝ (V_all : Set (n → ℝ)) := ⟨u, hu, rfl⟩
        rw [hτ_img] at huτ
        refine convexHull_min ?_ hconv_rhs huτ
        rintro _ ⟨v, hv, rfl⟩
        exact hur_mem v hv
    obtain ⟨_, M, d, hMd⟩ := exists_halfspacePolyhedron_of_conv_add_cone V_all R₀
    rw [heq_hull, hMd]
    exact M.isClosed_halfspacePolyhedron d

end ClosedHull

/-! ### 3. Disjunctive Extreme-Point Characterizations (Projected and Lifted) -/

section ExtremePointStructure

/-- **Projected disjunctive vertex characterization.** For any family of sets
`S : κ → Set E` in a real module `E`, every extreme point of `convexHull ℝ (⋃ k, S k)` is an
extreme point of at least one disjunct `S k`. -/
theorem extremePoints_convexHull_iUnion_subset {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    (S : κ → Set E) :
    (convexHull ℝ (⋃ k : κ, S k)).extremePoints ℝ ⊆ ⋃ k : κ, (S k).extremePoints ℝ := by
  intro w hw
  have hw_union : w ∈ ⋃ k : κ, S k := extremePoints_convexHull_subset hw
  obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hw_union
  refine Set.mem_iUnion.mpr ⟨k, hwk, ?_⟩
  intro x hx y hy hw_seg
  have hsub : S k ⊆ convexHull ℝ (⋃ j : κ, S j) :=
    (Set.subset_iUnion S k).trans (subset_convexHull ℝ _)
  exact hw.2 (hsub hx) (hsub hy) hw_seg

private lemma eq_of_pos_of_mem_extremePoints_balasExtendedSet {κ n : Type*} [Fintype κ] [Fintype n]
    {m : κ → Type*} {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    {ξ : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ)}
    (hξ : ξ ∈ (balasExtendedSet A b).extremePoints ℝ)
    {k₁ k₂ : κ} (hpos₁ : 0 < ξ.2.2 k₁) (hpos₂ : 0 < ξ.2.2 k₂) : k₁ = k₂ := by
  classical
  obtain ⟨⟨hnn, hsumLam, hsumw, hAw⟩, hext⟩ := hξ
  by_contra hne
  let ε : ℝ := min (ξ.2.2 k₁) (ξ.2.2 k₂) / 2
  have hε_pos : 0 < ε := half_pos (lt_min hpos₁ hpos₂)
  have hε_lt₁ : ε < ξ.2.2 k₁ :=
    (half_lt_self (lt_min hpos₁ hpos₂)).trans_le (min_le_left _ _)
  have hε_lt₂ : ε < ξ.2.2 k₂ :=
    (half_lt_self (lt_min hpos₁ hpos₂)).trans_le (min_le_right _ _)
  let z₁ : n → ℝ := (ξ.2.2 k₁)⁻¹ • ξ.2.1 k₁
  let z₂ : n → ℝ := (ξ.2.2 k₂)⁻¹ • ξ.2.1 k₂
  have hz₁ : A k₁ *ᵥ z₁ ≤ b k₁ := inv_smul_mem_halfspacePolyhedron hpos₁ (hAw k₁)
  have hz₂ : A k₂ *ᵥ z₂ ≤ b k₂ := inv_smul_mem_halfspacePolyhedron hpos₂ (hAw k₂)
  have hw_k₁ : ξ.2.2 k₁ • z₁ = ξ.2.1 k₁ := by
    simp [z₁, smul_smul, mul_inv_cancel₀ hpos₁.ne']
  have hw_k₂ : ξ.2.2 k₂ • z₂ = ξ.2.1 k₂ := by
    simp [z₂, smul_smul, mul_inv_cancel₀ hpos₂.ne']
  let mkPt (δ : ℝ) : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ) :=
    (ξ.1 + δ • (z₁ - z₂),
     fun k ↦ if k = k₁ then (ξ.2.2 k₁ + δ) • z₁
             else if k = k₂ then (ξ.2.2 k₂ - δ) • z₂ else ξ.2.1 k,
     fun k ↦ if k = k₁ then ξ.2.2 k₁ + δ else if k = k₂ then ξ.2.2 k₂ - δ else ξ.2.2 k)
  have hmk_mem (δ : ℝ) (hδ₁ : 0 < ξ.2.2 k₁ + δ) (hδ₂ : 0 < ξ.2.2 k₂ - δ) :
      mkPt δ ∈ balasExtendedSet A b := by
    refine ⟨fun k ↦ ?_, ?_, ?_, fun k ↦ ?_⟩
    · by_cases hk1 : k = k₁
      · subst hk1; simp [mkPt, hδ₁.le]
      · by_cases hk2 : k = k₂
        · subst hk2; simp [mkPt, hk1, hδ₂.le]
        · simp [mkPt, hk1, hk2, hnn k]
    · have hdiff : ∀ k : κ, (mkPt δ).2.2 k =
          ξ.2.2 k + (if k = k₁ then δ else 0) - (if k = k₂ then δ else 0) := fun k ↦ by
        by_cases hk1 : k = k₁
        · subst hk1; simp [mkPt, hne]
        · by_cases hk2 : k = k₂
          · subst hk2; simp [mkPt, hk1]
          · simp [mkPt, hk1, hk2]
      simp only [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hsumLam]
      ring
    · have hw_add : (ξ.2.2 k₁ + δ) • z₁ = ξ.2.1 k₁ + δ • z₁ := by rw [add_smul, hw_k₁]
      have hw_sub : (ξ.2.2 k₂ - δ) • z₂ = ξ.2.1 k₂ - δ • z₂ := by rw [sub_smul, hw_k₂]
      have hdiff_w : ∀ k : κ, ∀ j : n, (mkPt δ).2.1 k j =
          ξ.2.1 k j + (if k = k₁ then δ * z₁ j else 0) -
            (if k = k₂ then δ * z₂ j else 0) := fun k j ↦ by
        by_cases hk1 : k = k₁
        · subst hk1
          have hj := congrFun hw_add j
          simp only [mkPt, ↓reduceIte, hne, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
          linarith
        · by_cases hk2 : k = k₂
          · subst hk2
            have hj := congrFun hw_sub j
            simp only [mkPt, hk1, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
            linarith
          · simp [mkPt, hk1, hk2]
      ext j
      have hsum_rhs : (∑ k, (mkPt δ).2.1 k) j =
          (∑ k, ξ.2.1 k j) + δ * z₁ j - δ * z₂ j := by
        rw [Finset.sum_apply, Finset.sum_congr rfl fun k _ ↦ hdiff_w k j]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum_rhs]
      have hsum_lhs : ξ.1 j = ∑ k, ξ.2.1 k j := by rw [hsumw, Finset.sum_apply]
      simp only [mkPt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsum_lhs]
      ring
    · by_cases hk1 : k = k₁
      · subst hk1
        intro i
        simp only [mkPt, ↓reduceIte, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hz₁ i) hδ₁.le
      · by_cases hk2 : k = k₂
        · subst hk2
          intro i
          simp only [mkPt, hk1, ↓reduceIte, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hz₂ i) hδ₂.le
        · simpa [mkPt, hk1, hk2] using hAw k
  have hplus : mkPt ε ∈ balasExtendedSet A b := hmk_mem ε (by linarith) (by linarith)
  have hminus : mkPt (-ε) ∈ balasExtendedSet A b := hmk_mem (-ε) (by linarith) (by linarith)
  have hseg : ξ ∈ openSegment ℝ (mkPt ε) (mkPt (-ε)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext j
      simp only [mkPt, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    · ext k j
      by_cases hk1 : k = k₁
      · subst hk1
        have hmid : (1 / 2 : ℝ) • ((ξ.2.2 k + ε) • z₁) + (1 / 2 : ℝ) • ((ξ.2.2 k + -ε) • z₁) =
            ξ.2.2 k • z₁ := by module
        simpa [mkPt] using congrFun (hmid.trans hw_k₁) j
      · by_cases hk2 : k = k₂
        · subst hk2
          have hmid : (1 / 2 : ℝ) • ((ξ.2.2 k - ε) • z₂) +
              (1 / 2 : ℝ) • ((ξ.2.2 k - -ε) • z₂) = ξ.2.2 k • z₂ := by module
          simpa [mkPt, hk1] using congrFun (hmid.trans hw_k₂) j
        · simp only [mkPt, hk1, hk2, ↓reduceIte, Prod.smul_snd, Prod.snd_add, Prod.smul_fst,
            Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
    · ext k
      by_cases hk1 : k = k₁
      · subst hk1; simp [mkPt]; ring
      · by_cases hk2 : k = k₂
        · subst hk2; simp [mkPt, hk1]; ring
        · simp [mkPt, hk1, hk2]; ring
  have heq_plus : mkPt ε = ξ := hext hplus hminus hseg
  have hlam_eq : (mkPt ε).2.2 k₁ = ξ.2.2 k₁ :=
    congrFun (congrArg (Prod.snd ∘ Prod.snd) heq_plus) k₁
  simp only [mkPt, ↓reduceIte] at hlam_eq
  linarith

private lemma copy_eq_zero_of_weight_zero_of_mem_extremePoints_balasExtendedSet {κ n : Type*}
    [Fintype κ] [Fintype n] {m : κ → Type*} {A : ∀ k, Matrix (m k) n ℝ}
    {b : ∀ k, m k → ℝ} {ξ : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ)}
    (hξ : ξ ∈ (balasExtendedSet A b).extremePoints ℝ) {k : κ} (hlamk0 : ξ.2.2 k = 0) :
    ξ.2.1 k = 0 := by
  classical
  obtain ⟨⟨hnn, hsumLam, hsumw, hAw⟩, hext⟩ := hξ
  have hAk0 : A k *ᵥ ξ.2.1 k ≤ 0 := by simpa [hlamk0] using hAw k
  let mkScale (c : ℝ) : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ) :=
    (ξ.1 + (c - 1) • ξ.2.1 k, Function.update ξ.2.1 k (c • ξ.2.1 k), ξ.2.2)
  have hscale_mem (c : ℝ) (hc : 0 ≤ c) : mkScale c ∈ balasExtendedSet A b := by
    refine ⟨hnn, hsumLam, ?_, fun j ↦ ?_⟩
    · ext i
      have hupd : ∑ j, Function.update ξ.2.1 k (c • ξ.2.1 k) j i =
          (∑ j, ξ.2.1 j i) + (c - 1) * ξ.2.1 k i := by
        have hterm : ∀ j : κ, Function.update ξ.2.1 k (c • ξ.2.1 k) j i =
            ξ.2.1 j i + (if j = k then (c - 1) * ξ.2.1 k i else 0) := fun j ↦ by
          by_cases hjk : j = k
          · subst hjk; simp [Pi.smul_apply, smul_eq_mul]; ring
          · simp [hjk]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [mkScale, Finset.sum_apply, hupd, hsumw, smul_eq_mul]
    · by_cases hjk : j = k
      · subst hjk
        intro i
        simp only [mkScale, Function.update_self, hlamk0, Matrix.mulVec_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hc (hAk0 i)
      · simpa [mkScale, Function.update_of_ne hjk] using hAw j
  have hseg : ξ ∈ openSegment ℝ (mkScale (1 / 2)) (mkScale (3 / 2)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [mkScale, smul_eq_mul]; ring
    · ext j i
      by_cases hjk : j = k
      · subst hjk; simp [mkScale, smul_eq_mul]; ring
      · simp [mkScale, hjk, smul_eq_mul]; ring
    · ext j; simp [mkScale, smul_eq_mul]; ring
  have heq_half : mkScale (1 / 2) = ξ :=
    hext (hscale_mem (1 / 2) (by norm_num)) (hscale_mem (3 / 2) (by norm_num)) hseg
  have hwk_eq : (mkScale (1 / 2)).2.1 k = ξ.2.1 k :=
    congrFun (congrArg (Prod.fst ∘ Prod.snd) heq_half) k
  simp only [mkScale, Function.update_self] at hwk_eq
  ext i
  have hi := congrFun hwk_eq i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  linarith

/-- **Lifted extreme-point characterization for `balasExtendedSet` (forward direction).** Without
any boundedness or cone assumptions on `A` or `b`, every extreme point `ξ` of
`balasExtendedSet A b` activates a unique disjunct `k : κ` with binary weight
`ξ.2.2 = Pi.single k 1`, copied variables `ξ.2.1 = Pi.single k ξ.1`, and
`ξ.1 ∈ ((A k).halfspacePolyhedron (b k)).extremePoints ℝ`. -/
theorem mem_extremePoints_balasExtendedSet_imp {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq κ] {m : κ → Type*} {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    {ξ : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ)}
    (hξ : ξ ∈ (balasExtendedSet A b).extremePoints ℝ) :
    ∃ k : κ, ξ = balasExtendedLift k ξ.1 ∧
      ξ.1 ∈ ((A k).halfspacePolyhedron (b k)).extremePoints ℝ := by
  have ⟨⟨hnn, hsumLam, hsumw, hAw⟩, hext⟩ := hξ
  -- Step 1: Identify the unique active disjunct `kStar` with weight `1`.
  have hex_pos : ∃ k : κ, 0 < ξ.2.2 k := by
    by_contra hno
    push Not at hno
    have h0 : ∑ k, ξ.2.2 k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hno k) (hnn k)
    linarith
  obtain ⟨kStar, hkStar_pos⟩ := hex_pos
  have hlam_other : ∀ k : κ, k ≠ kStar → ξ.2.2 k = 0 := fun k hk ↦ by
    by_contra hnz
    exact hk (eq_of_pos_of_mem_extremePoints_balasExtendedSet hξ
      (lt_of_le_of_ne (hnn k) (Ne.symm hnz)) hkStar_pos)
  have hlam_single : ξ.2.2 = Pi.single kStar 1 := by
    have hkStar_one : ξ.2.2 kStar = 1 := by
      have hsum_single : ∑ k, ξ.2.2 k = ξ.2.2 kStar :=
        Finset.sum_eq_single kStar (fun k _ hk ↦ hlam_other k hk)
          (fun h ↦ False.elim (h (Finset.mem_univ kStar)))
      linarith
    ext k
    by_cases hk : k = kStar
    · subst hk; simp [hkStar_one]
    · simp [Pi.single_eq_of_ne hk, hlam_other k hk]
  -- Step 2: Zero out all inactive copies and recover `ξ = balasExtendedLift kStar ξ.1`.
  have hw_other : ∀ k : κ, k ≠ kStar → ξ.2.1 k = 0 := fun k hk ↦
    copy_eq_zero_of_weight_zero_of_mem_extremePoints_balasExtendedSet hξ (hlam_other k hk)
  have hwkStar_eq : ξ.2.1 kStar = ξ.1 := by
    rw [hsumw]
    exact (Finset.sum_eq_single kStar (fun k _ hk ↦ hw_other k hk)
      (fun h ↦ False.elim (h (Finset.mem_univ kStar)))).symm
  have hw_single : ξ.2.1 = Pi.single kStar ξ.1 := by
    ext k i
    by_cases hk : k = kStar
    · subst hk; simp [hwkStar_eq]
    · simp [Pi.single_eq_of_ne hk, hw_other k hk]
  have hξ_eq : ξ = balasExtendedLift kStar ξ.1 :=
    Prod.ext rfl (Prod.ext hw_single hlam_single)
  have hξ1_mem : ξ.1 ∈ (A kStar).halfspacePolyhedron (b kStar) :=
    balasExtendedLift_mem_balasExtendedSet.mp (hξ_eq ▸ ⟨hnn, hsumLam, hsumw, hAw⟩)
  -- Step 3: Lift any open-segment decomposition inside the active disjunct to `balasExtendedSet`.
  refine ⟨kStar, hξ_eq, hξ1_mem, fun u hu v hv hseg_uv ↦ ?_⟩
  rcases hseg_uv with ⟨α, β, hα, hβ, hαβ, huv⟩
  have hu_lift : balasExtendedLift kStar u ∈ balasExtendedSet A b :=
    balasExtendedLift_mem_balasExtendedSet.mpr hu
  have hv_lift : balasExtendedLift kStar v ∈ balasExtendedSet A b :=
    balasExtendedLift_mem_balasExtendedSet.mpr hv
  have hseg_lift : ξ ∈ openSegment ℝ (balasExtendedLift kStar u) (balasExtendedLift kStar v) := by
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    rw [hξ_eq]
    refine Prod.ext huv (Prod.ext ?_ ?_)
    · ext k i
      by_cases hk : k = kStar
      · subst hk; simpa [balasExtendedLift] using congrFun huv i
      · simp [balasExtendedLift, Pi.single_eq_of_ne hk]
    · ext k
      by_cases hk : k = kStar
      · subst hk; simp [balasExtendedLift, smul_eq_mul, hαβ]
      · simp [balasExtendedLift, Pi.single_eq_of_ne hk]
  exact congrArg Prod.fst (hext hu_lift hv_lift hseg_lift)

/-- **Lifted extreme-point characterization (converse direction).** When every homogeneous cone
`{d | A j *ᵥ d ≤ 0}` is pointed (`A j *ᵥ d ≤ 0 → A j *ᵥ (-d) ≤ 0 → d = 0`), for every `k : κ` and
every `w ∈ ((A k).halfspacePolyhedron (b k)).extremePoints ℝ`, the single-disjunct lift
`balasExtendedLift k w` is an extreme point of `balasExtendedSet A b`. -/
theorem balasExtendedLift_mem_extremePoints_balasExtendedSet {κ n : Type*} [Fintype κ]
    [Fintype n] [DecidableEq κ] {m : κ → Type*} {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hpointed : ∀ (j : κ) (d : n → ℝ), A j *ᵥ d ≤ 0 → A j *ᵥ (-d) ≤ 0 → d = 0)
    {k : κ} {w : n → ℝ} (hw : w ∈ ((A k).halfspacePolyhedron (b k)).extremePoints ℝ) :
    balasExtendedLift k w ∈ (balasExtendedSet A b).extremePoints ℝ := by
  refine ⟨balasExtendedLift_mem_balasExtendedSet.mpr hw.1, fun ξ₁ hξ₁ ξ₂ hξ₂ hseg ↦ ?_⟩
  rcases hseg with ⟨α, β, hα, hβ, hαβ, heq⟩
  obtain ⟨hnn₁, hsumLam₁, hsumw₁, hA₁⟩ := hξ₁
  obtain ⟨hnn₂, hsumLam₂, hsumw₂, hA₂⟩ := hξ₂
  -- Step 1: Nonnegativity forces inactive weights to `0` and active weights to `1`.
  have hlam_zero : ∀ j : κ, j ≠ k → ξ₁.2.2 j = 0 ∧ ξ₂.2.2 j = 0 := fun j hj ↦ by
    have hj_comb : α * ξ₁.2.2 j + β * ξ₂.2.2 j = 0 := by
      simpa [balasExtendedLift, Pi.single_eq_of_ne hj, smul_eq_mul] using
        congrFun (congrArg (Prod.snd ∘ Prod.snd) heq) j
    exact ⟨by nlinarith [hnn₁ j, hnn₂ j], by nlinarith [hnn₁ j, hnn₂ j]⟩
  have hlamk₁ : ξ₁.2.2 k = 1 := by
    have h := Finset.sum_eq_single k (fun j _ hj ↦ (hlam_zero j hj).1)
      (fun h ↦ False.elim (h (Finset.mem_univ k)))
    linarith
  have hlamk₂ : ξ₂.2.2 k = 1 := by
    have h := Finset.sum_eq_single k (fun j _ hj ↦ (hlam_zero j hj).2)
      (fun h ↦ False.elim (h (Finset.mem_univ k)))
    linarith
  -- Step 2: Pointedness of each homogeneous cone forces all inactive copies to `0`.
  have hw_zero : ∀ j : κ, j ≠ k → ξ₁.2.1 j = 0 ∧ ξ₂.2.1 j = 0 := fun j hj ↦ by
    obtain ⟨hlam₁0, hlam₂0⟩ := hlam_zero j hj
    have hj_comb : α • ξ₁.2.1 j + β • ξ₂.2.1 j = 0 := by
      ext i
      simpa [balasExtendedLift, Pi.single_eq_of_ne hj] using
        congrFun (congrFun (congrArg (Prod.fst ∘ Prod.snd) heq) j) i
    have hneg : -ξ₁.2.1 j = (α⁻¹ * β) • ξ₂.2.1 j := by
      ext i
      have hi := congrFun hj_comb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hα_ne : α ≠ 0 := hα.ne'
      calc -ξ₁.2.1 j i = α⁻¹ * (-(α * ξ₁.2.1 j i)) := by field_simp
        _ = α⁻¹ * (β * ξ₂.2.1 j i) := by congr 1; linarith
        _ = (α⁻¹ * β) * ξ₂.2.1 j i := by ring
    have hA₁0 : A j *ᵥ ξ₁.2.1 j ≤ 0 := by simpa [hlam₁0] using hA₁ j
    have hA₂0 : A j *ᵥ ξ₂.2.1 j ≤ 0 := by simpa [hlam₂0] using hA₂ j
    have hA₁_neg : A j *ᵥ (-ξ₁.2.1 j) ≤ 0 := fun i ↦ by
      rw [hneg, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (inv_nonneg.mpr hα.le) hβ.le) (hA₂0 i)
    have hz₁ : ξ₁.2.1 j = 0 := hpointed j (ξ₁.2.1 j) hA₁0 hA₁_neg
    have hz₂ : ξ₂.2.1 j = 0 := by
      ext i
      have hi := congrFun hj_comb i
      simp only [hz₁, Pi.zero_apply, smul_zero, zero_add, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left hβ.ne'
    exact ⟨hz₁, hz₂⟩
  -- Step 3: Project the open-segment relation onto the active disjunct and apply `hw.2`.
  have hwk₁ : ξ₁.2.1 k = ξ₁.1 := by
    rw [hsumw₁]
    exact (Finset.sum_eq_single k (fun j _ hj ↦ (hw_zero j hj).1)
      (fun h ↦ False.elim (h (Finset.mem_univ k)))).symm
  have hwk₂ : ξ₂.2.1 k = ξ₂.1 := by
    rw [hsumw₂]
    exact (Finset.sum_eq_single k (fun j _ hj ↦ (hw_zero j hj).2)
      (fun h ↦ False.elim (h (Finset.mem_univ k)))).symm
  have hξ₁_mem : ξ₁.1 ∈ (A k).halfspacePolyhedron (b k) := by
    simpa [hwk₁, hlamk₁] using hA₁ k
  have hξ₂_mem : ξ₂.1 ∈ (A k).halfspacePolyhedron (b k) := by
    simpa [hwk₂, hlamk₂] using hA₂ k
  have hseg_fst : w ∈ openSegment ℝ ξ₁.1 ξ₂.1 :=
    ⟨α, β, hα, hβ, hαβ, congrArg Prod.fst heq⟩
  have hξ₁_eq_w : ξ₁.1 = w := hw.2 hξ₁_mem hξ₂_mem hseg_fst
  refine Prod.ext hξ₁_eq_w (Prod.ext ?_ ?_)
  · ext j i
    by_cases hj : j = k
    · subst hj; simp [balasExtendedLift, hwk₁, hξ₁_eq_w]
    · simp [balasExtendedLift, Pi.single_eq_of_ne hj, (hw_zero j hj).1]
  · ext j
    by_cases hj : j = k
    · subst hj; simp [balasExtendedLift, hlamk₁]
    · simp [balasExtendedLift, Pi.single_eq_of_ne hj, (hlam_zero j hj).1]

end ExtremePointStructure

/-! ### 4. Attainment of Linear Minima at Disjunctive Extreme Points -/

section ExtremePointAttainment

/-- **Extreme-point linear attainment on disjunctive convex hulls.** Let
`U = ⋃ k, (A k).halfspacePolyhedron (b k)` be nonempty, with shared recession cones across all
nonempty disjuncts, and let `c : n → ℝ` be bounded below on `convexHull ℝ U` such that every
sublevel set `{w ∈ convexHull ℝ U | c ⬝ᵥ w ≤ α}` is bounded (for example, when `U` is bounded, or
in epigraph-lifted `ℓ₁` formulations where primal variables are bounded and `c ⬝ᵥ w = ∑_i η_i` with
`η ≥ 0`). Then `c ⬝ᵥ ·` attains its global minimum on `convexHull ℝ U` at an extreme point
`wStar ∈ (convexHull ℝ U).extremePoints ℝ`. -/
theorem exists_mem_extremePoints_isLeast_convexHull_iUnion_halfspacePolyhedron
    {κ n : Type*} [Finite κ] [Fintype n] {m : κ → Type*} [∀ k, Finite (m k)]
    {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hne : (⋃ k : κ, (A k).halfspacePolyhedron (b k)).Nonempty)
    (hrec : ∀ j k : κ, ((A j).halfspacePolyhedron (b j)).Nonempty →
      ((A k).halfspacePolyhedron (b k)).Nonempty →
      ∀ d : n → ℝ, A j *ᵥ d ≤ 0 → A k *ᵥ d ≤ 0)
    (c : n → ℝ)
    (hbdd_below : BddBelow ((c ⬝ᵥ ·) '' convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k))))
    (hbdd_sublevel : ∀ α : ℝ,
      Bornology.IsBounded
        {w ∈ convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) | c ⬝ᵥ w ≤ α}) :
    ∃ wStar ∈ (convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k))).extremePoints ℝ,
      IsLeast ((c ⬝ᵥ ·) '' convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)))
        (c ⬝ᵥ wStar) := by
  let U : Set (n → ℝ) := ⋃ k : κ, (A k).halfspacePolyhedron (b k)
  let H : Set (n → ℝ) := convexHull ℝ U
  -- Step 1: Attain the linear minimum `μ` on `U` and extend the lower bound to `H = conv(U)`.
  have hU_fup : IsFiniteUnionPolyhedra U := isFiniteUnionPolyhedra_of_finite_iUnion A b
  have hbdd_U : BddBelow ((c ⬝ᵥ ·) '' U) :=
    hbdd_below.mono (Set.image_mono (subset_convexHull ℝ U))
  obtain ⟨V, _, hV_sub, hleast_U⟩ := hU_fup.exists_finset_isLeast_dotProduct hne
  obtain ⟨v₀, hv₀V, hv₀_least⟩ := hleast_U c hbdd_U
  let μ : ℝ := c ⬝ᵥ v₀
  have hv₀H : v₀ ∈ H := subset_convexHull ℝ U (hV_sub hv₀V)
  have hμ_le_H : ∀ w ∈ H, μ ≤ c ⬝ᵥ w := by
    have hsub_half : U ⊆ {w : n → ℝ | μ ≤ c ⬝ᵥ w} := fun u hu ↦ hv₀_least.2 ⟨u, hu, rfl⟩
    have hconv_half : Convex ℝ {w : n → ℝ | μ ≤ c ⬝ᵥ w} := fun x hx y hy α β hα hβ hαβ ↦ by
      have hx' : μ ≤ c ⬝ᵥ x := hx
      have hy' : μ ≤ c ⬝ᵥ y := hy
      change μ ≤ c ⬝ᵥ (α • x + β • y)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc μ = (α + β) * μ := by rw [hαβ, one_mul]
        _ = α * μ + β * μ := add_mul α β μ
        _ ≤ α * (c ⬝ᵥ x) + β * (c ⬝ᵥ y) :=
            add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)
    exact fun w hw ↦ convexHull_min hsub_half hconv_half hw
  -- Step 2: Show the optimal face `M = H ∩ {w | c ⬝ᵥ w ≤ μ}` is nonempty, compact, and extreme.
  let M : Set (n → ℝ) := H ∩ {w : n → ℝ | c ⬝ᵥ w ≤ μ}
  have hM_ne : M.Nonempty := ⟨v₀, Set.mem_inter hv₀H (show c ⬝ᵥ v₀ ≤ μ from le_rfl)⟩
  have hH_closed : IsClosed H := isClosed_convexHull_iUnion_halfspacePolyhedron hrec
  have hhalf_closed : IsClosed {w : n → ℝ | c ⬝ᵥ w ≤ μ} := by
    have heq_hp : {w : n → ℝ | c ⬝ᵥ w ≤ μ} =
        (Matrix.of fun (_ : Unit) j ↦ c j).halfspacePolyhedron (fun _ ↦ μ) := by
      ext w
      simp [Matrix.mulVec, Pi.le_def]
    rw [heq_hp]
    exact (Matrix.of fun (_ : Unit) j ↦ c j).isClosed_halfspacePolyhedron (fun _ ↦ μ)
  have hM_closed : IsClosed M := hH_closed.inter hhalf_closed
  have hM_bdd : Bornology.IsBounded M :=
    (hbdd_sublevel μ).subset fun w hw ↦ ⟨hw.1, hw.2⟩
  have hM_compact : IsCompact M :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hM_closed, hM_bdd⟩
  have hM_ext : IsExtreme ℝ H M := by
    refine ⟨Set.inter_subset_left, fun x hxH y hyH w hwM hw_seg ↦ ?_⟩
    rcases hw_seg with ⟨α, β, hα, hβ, hαβ, rfl⟩
    have hx_ge : μ ≤ c ⬝ᵥ x := hμ_le_H x hxH
    have hy_ge : μ ≤ c ⬝ᵥ y := hμ_le_H y hyH
    have hw_le : c ⬝ᵥ (α • x + β • y) ≤ μ := hwM.2
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw_le
    have hsum_nonpos : α * (c ⬝ᵥ x - μ) + β * (c ⬝ᵥ y - μ) ≤ 0 := by
      calc α * (c ⬝ᵥ x - μ) + β * (c ⬝ᵥ y - μ)
        _ = (α * (c ⬝ᵥ x) + β * (c ⬝ᵥ y)) - (α + β) * μ := by ring
        _ = (α * (c ⬝ᵥ x) + β * (c ⬝ᵥ y)) - μ := by rw [hαβ, one_mul]
        _ ≤ 0 := sub_nonpos.mpr hw_le
    have hx_le : c ⬝ᵥ x ≤ μ := by nlinarith
    exact Set.mem_inter hxH hx_le
  -- Step 3: Extract an extreme point of `H` inside `M` via the Krein–Milman theorem.
  obtain ⟨wStar, hwStarM_ext⟩ := hM_compact.extremePoints_nonempty hM_ne
  rw [hM_ext.extremePoints_eq] at hwStarM_ext
  rcases hwStarM_ext with ⟨⟨hwStarH, hwStar_le⟩, hwStar_ext⟩
  have hwStar_eq : c ⬝ᵥ wStar = μ := le_antisymm hwStar_le (hμ_le_H wStar hwStarH)
  refine ⟨wStar, hwStar_ext, ⟨wStar, hwStarH, rfl⟩, ?_⟩
  rintro _ ⟨w, hwH, rfl⟩
  rw [hwStar_eq]
  exact hμ_le_H w hwH

/-- **Extreme-point linear attainment in the lifted Balas extended polyhedron.** Under the
recession-absorption and pointed-cone hypotheses together with bounded sublevel sets on
`balasExtendedProj A b`, any linear objective `ξ ↦ c ⬝ᵥ ξ.1` attains its global minimum over
`balasExtendedSet A b` at an extreme point `xiStar ∈ (balasExtendedSet A b).extremePoints ℝ`. -/
theorem exists_mem_extremePoints_isLeast_balasExtendedSet
    {κ n : Type*} [Fintype κ] [Fintype n] {m : κ → Type*} [∀ k, Finite (m k)]
    {A : ∀ k, Matrix (m k) n ℝ} {b : ∀ k, m k → ℝ}
    (hne : (⋃ k : κ, (A k).halfspacePolyhedron (b k)).Nonempty)
    (hrec : ∀ j k : κ, ((A k).halfspacePolyhedron (b k)).Nonempty →
      ∀ d : n → ℝ, A j *ᵥ d ≤ 0 → A k *ᵥ d ≤ 0)
    (hpointed : ∀ (j : κ) (d : n → ℝ), A j *ᵥ d ≤ 0 → A j *ᵥ (-d) ≤ 0 → d = 0)
    (c : n → ℝ)
    (hbdd_below : BddBelow ((c ⬝ᵥ ·) '' balasExtendedProj A b))
    (hbdd_sublevel : ∀ α : ℝ, Bornology.IsBounded {w ∈ balasExtendedProj A b | c ⬝ᵥ w ≤ α}) :
    ∃ xiStar ∈ (balasExtendedSet A b).extremePoints ℝ,
      IsLeast ((fun ξ : (n → ℝ) × (κ → n → ℝ) × (κ → ℝ) ↦ c ⬝ᵥ ξ.1) '' balasExtendedSet A b)
        (c ⬝ᵥ xiStar.1) := by
  classical
  have hhull_eq : convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) = balasExtendedProj A b :=
    convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj hrec
  obtain ⟨wStar, hwStar_ext, hwStar_least⟩ :=
    exists_mem_extremePoints_isLeast_convexHull_iUnion_halfspacePolyhedron hne
      (fun j k _ hnek ↦ hrec j k hnek) c (hhull_eq ▸ hbdd_below) (hhull_eq ▸ hbdd_sublevel)
  obtain ⟨kStar, hwkStar_ext⟩ :=
    Set.mem_iUnion.mp (extremePoints_convexHull_iUnion_subset _ hwStar_ext)
  let xiStar := balasExtendedLift kStar wStar
  have hxiStar_ext : xiStar ∈ (balasExtendedSet A b).extremePoints ℝ :=
    balasExtendedLift_mem_extremePoints_balasExtendedSet hpointed hwkStar_ext
  refine ⟨xiStar, hxiStar_ext, ⟨xiStar, hxiStar_ext.1, rfl⟩, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have hξ1_proj : ξ.1 ∈ convexHull ℝ (⋃ k : κ, (A k).halfspacePolyhedron (b k)) := by
    rw [hhull_eq, balasExtendedProj_eq_image_fst]
    exact ⟨ξ, hξ, rfl⟩
  simpa [xiStar] using hwStar_least.2 ⟨ξ.1, hξ1_proj, rfl⟩

end ExtremePointAttainment

/-! ### 5. Base-Case and Recession-Sharpness Witnesses -/

section Witnesses

/-- **Three-disjunct 2D exactness witness**: for the three singleton-box polyhedra `{(0, 0)}`,
`{(2, 0)}`, and `{(0, 2)}` in `Fin 2 → ℝ`, `balasExtendedProj` equals the convex hull triangle
and contains `(1 / 2, 1 / 2)` outside all three disjuncts. -/
theorem balasExtendedProj_three_disjunct_exact_fin2 :
    ∃ (A : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 3 → Fin 4 → ℝ),
      (∀ k, ((A k).halfspacePolyhedron (b k)).Nonempty ∧
        Bornology.IsBounded ((A k).halfspacePolyhedron (b k))) ∧
      convexHull ℝ (⋃ k : Fin 3, (A k).halfspacePolyhedron (b k)) = balasExtendedProj A b ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ balasExtendedProj A b ∧
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∉ ⋃ k : Fin 3, (A k).halfspacePolyhedron (b k) := by
  let boxMat : Matrix (Fin 4) (Fin 2) ℝ := !![-1, 0; 1, 0; 0, -1; 0, 1]
  let pt : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![2, 0], ![0, 2]]
  let A : Fin 3 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxMat
  let b : Fin 3 → Fin 4 → ℝ := fun k ↦ ![-pt k 0, pt k 0, -pt k 1, pt k 1]
  have hsingle (k : Fin 3) : (A k).halfspacePolyhedron (b k) = {pt k} := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : -x 0 ≤ -pt k 0 := by simpa [A, b, boxMat, Matrix.mulVec, dotProduct] using h 0
      have h1 : x 0 ≤ pt k 0 := by simpa [A, b, boxMat, Matrix.mulVec, dotProduct] using h 1
      have h2 : -x 1 ≤ -pt k 1 := by simpa [A, b, boxMat, Matrix.mulVec, dotProduct] using h 2
      have h3 : x 1 ≤ pt k 1 := by simpa [A, b, boxMat, Matrix.mulVec, dotProduct] using h 3
      ext j
      fin_cases j
      · change x 0 = pt k 0; linarith
      · change x 1 = pt k 1; linarith
    · rintro rfl i
      fin_cases i <;> simp [A, b, boxMat, Matrix.mulVec, dotProduct]
  refine ⟨A, b, fun k ↦ ?_, ?_, ?_, ?_⟩
  · rw [hsingle k]
    exact ⟨Set.singleton_nonempty _, Bornology.isBounded_singleton⟩
  · exact convexHull_iUnion_halfspacePolyhedron_eq_balasExtendedProj_of_isBounded
      (fun k ↦ by rw [hsingle k]; exact Set.singleton_nonempty _)
      (fun k ↦ by rw [hsingle k]; exact Bornology.isBounded_singleton)
  · refine ⟨![0, ![1 / 2, 0], ![0, 1 / 2]], ![1 / 2, 1 / 4, 1 / 4],
      fun k ↦ by fin_cases k <;> norm_num, ?_, ?_, fun k i ↦ ?_⟩
    · simp [Fin.sum_univ_three]; norm_num
    · ext j; fin_cases j <;> simp [Fin.sum_univ_three]
    · fin_cases k <;> fin_cases i <;>
        simp [A, b, pt, boxMat, Matrix.mulVec, dotProduct] <;> norm_num
  · rw [Set.mem_iUnion]
    rintro ⟨k, hk⟩
    rw [hsingle k, Set.mem_singleton_iff] at hk
    fin_cases k
    · have h0 := congrFun hk 0; norm_num [pt] at h0
    · have h0 := congrFun hk 0; norm_num [pt] at h0
    · have h0 := congrFun hk 0; norm_num [pt] at h0

/-- **Sharpness of shared recession cones**: for the two nonempty polyhedra `S₀ = {(0, 0)}` and
`S₁ = {(1, y₁) | 0 ≤ y₁}` in `Fin 2 → ℝ` (having distinct recession cones `{(0, 0)}` and
`{0} × [0, ∞)`), `(0, 1) ∈ balasExtendedProj A b \ convexHull ℝ (S₀ ∪ S₁)`. -/
theorem balasExtendedProj_distinct_recession_strict_fin1 :
    ∃ (A : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 2 → Fin 4 → ℝ),
      (∀ k, ((A k).halfspacePolyhedron (b k)).Nonempty) ∧
      convexHull ℝ (⋃ k : Fin 2, (A k).halfspacePolyhedron (b k)) ⊂ balasExtendedProj A b := by
  let A₀ : Matrix (Fin 4) (Fin 2) ℝ := !![-1, 0; 1, 0; 0, -1; 0, 1]
  let A₁ : Matrix (Fin 4) (Fin 2) ℝ := !![-1, 0; 1, 0; 0, -1; 0, -1]
  let A : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ := ![A₀, A₁]
  let b : Fin 2 → Fin 4 → ℝ := ![![0, 0, 0, 0], ![-1, 1, 0, 0]]
  refine ⟨A, b, fun k ↦ ?_,
    ⟨convexHull_iUnion_halfspacePolyhedron_subset_balasExtendedProj A b, ?_⟩⟩
  · fin_cases k
    · refine ⟨![0, 0], fun i ↦ ?_⟩
      fin_cases i <;> simp [A, b, A₀, Matrix.mulVec, dotProduct]
    · refine ⟨![1, 0], fun i ↦ ?_⟩
      fin_cases i <;> simp [A, b, A₁, Matrix.mulVec, dotProduct]
  · intro hsub
    have hmem_proj : (![0, 1] : Fin 2 → ℝ) ∈ balasExtendedProj A b := by
      refine ⟨![![0, 0], ![0, 1]], ![1, 0], fun k ↦ by fin_cases k <;> norm_num,
        by simp [Fin.sum_univ_two], ?_, fun k i ↦ ?_⟩
      · ext j; fin_cases j <;> simp [Fin.sum_univ_two]
      · fin_cases k <;> fin_cases i <;>
          simp [A, b, A₀, A₁, Matrix.mulVec, dotProduct]
    have hmem_hull : (![0, 1] : Fin 2 → ℝ) ∈
        convexHull ℝ (⋃ k : Fin 2, (A k).halfspacePolyhedron (b k)) := hsub hmem_proj
    let K : Set (Fin 2 → ℝ) := {x | (x 0 = 0 ∧ x 1 = 0) ∨ 0 < x 0}
    have hK_conv : Convex ℝ K := by
      rintro x hx y hy α β hα hβ hαβ
      rcases hα.eq_or_lt with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1; simpa using hy
      · rcases hβ.eq_or_lt with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          subst hα1; simpa using hx
        · rcases hx with ⟨hx0, hx1⟩ | hx_pos <;> rcases hy with ⟨hy0, hy1⟩ | hy_pos
          · left; simp [hx0, hx1, hy0, hy1]
          · right
            simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0, mul_zero,
              zero_add]
            exact mul_pos hβ_pos hy_pos
          · right
            simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, mul_zero,
              add_zero]
            exact mul_pos hα_pos hx_pos
          · right
            simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact add_pos (mul_pos hα_pos hx_pos) (mul_pos hβ_pos hy_pos)
    have hU_sub_K : (⋃ k : Fin 2, (A k).halfspacePolyhedron (b k)) ⊆ K := by
      rintro x ⟨_, ⟨k, rfl⟩, hxk⟩
      fin_cases k
      · have h0 : -x 0 ≤ 0 := by simpa [A, b, A₀, Matrix.mulVec, dotProduct] using hxk 0
        have h1 : x 0 ≤ 0 := by simpa [A, b, A₀, Matrix.mulVec, dotProduct] using hxk 1
        have h2 : -x 1 ≤ 0 := by simpa [A, b, A₀, Matrix.mulVec, dotProduct] using hxk 2
        have h3 : x 1 ≤ 0 := by simpa [A, b, A₀, Matrix.mulVec, dotProduct] using hxk 3
        exact Or.inl ⟨by linarith, by linarith⟩
      · have h0 : -x 0 ≤ -1 := by simpa [A, b, A₁, Matrix.mulVec, dotProduct] using hxk 0
        exact Or.inr (by linarith)
    have h01_K : (![0, 1] : Fin 2 → ℝ) ∈ K := convexHull_min hU_sub_K hK_conv hmem_hull
    rcases h01_K with ⟨_, h10⟩ | hpos
    · norm_num at h10
    · norm_num at hpos

/-- **Sharpness of nonemptiness in bounded polyhedral unions**: for `S₀ = {0}` and the empty
(hence bounded) polyhedron `S₁ = {x : Fin 1 → ℝ | 0 * x 0 ≤ -1} = ∅` presented with zero matrix,
`convexHull ℝ (S₀ ∪ S₁) = {0}` is strictly contained in `balasExtendedProj A b = Set.univ`. -/
theorem balasExtendedProj_empty_unbounded_strict_fin1 :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → Fin 2 → ℝ),
      (∀ k, Bornology.IsBounded ((A k).halfspacePolyhedron (b k))) ∧
      convexHull ℝ (⋃ k : Fin 2, (A k).halfspacePolyhedron (b k)) ⊂ balasExtendedProj A b := by
  let A₀ : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 1]
  let A₁ : Matrix (Fin 2) (Fin 1) ℝ := 0
  let A : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := ![A₀, A₁]
  let b : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![-1, -1]]
  have hS₀ : (A 0).halfspacePolyhedron (b 0) = {0} := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : -x 0 ≤ 0 := by simpa [A, b, A₀, Matrix.mulVec, dotProduct] using h 0
      have h1 : x 0 ≤ 0 := by simpa [A, b, A₀, Matrix.mulVec, dotProduct] using h 1
      ext j
      fin_cases j
      change x 0 = 0
      linarith
    · rintro rfl i; fin_cases i <;> simp [A, b, A₀, Matrix.mulVec, dotProduct]
  have hS₁ : (A 1).halfspacePolyhedron (b 1) = ∅ := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_empty_iff_false, iff_false,
      not_forall]
    exact ⟨0, by simp [A, b, A₁, Matrix.mulVec]⟩
  refine ⟨A, b, fun k ↦ ?_,
    ⟨convexHull_iUnion_halfspacePolyhedron_subset_balasExtendedProj A b, ?_⟩⟩
  · fin_cases k
    · change Bornology.IsBounded ((A 0).halfspacePolyhedron (b 0))
      rw [hS₀]; exact Bornology.isBounded_singleton
    · change Bornology.IsBounded ((A 1).halfspacePolyhedron (b 1))
      rw [hS₁]; exact Bornology.isBounded_empty
  · intro hsub
    have h1_proj : (![1] : Fin 1 → ℝ) ∈ balasExtendedProj A b := by
      refine ⟨![0, ![1]], ![1, 0], fun k ↦ by fin_cases k <;> norm_num,
        by simp [Fin.sum_univ_two], ?_, fun k i ↦ ?_⟩
      · ext j; fin_cases j; simp [Fin.sum_univ_two]
      · fin_cases k <;> fin_cases i <;> simp [A, b, A₀, A₁, Matrix.mulVec, dotProduct]
    have h1_hull : (![1] : Fin 1 → ℝ) ∈
        convexHull ℝ (⋃ k : Fin 2, (A k).halfspacePolyhedron (b k)) := hsub h1_proj
    have hunion : (⋃ k : Fin 2, (A k).halfspacePolyhedron (b k)) = {0} := by
      ext x
      rw [Set.mem_iUnion, Fin.exists_fin_two, hS₀, hS₁]
      simp
    rw [hunion, convexHull_singleton, Set.mem_singleton_iff] at h1_hull
    have h01 := congrFun h1_hull 0
    norm_num at h01

end Witnesses

end Optimization
