/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Extreme

import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Ordered Probability Simplex, Consecutive Partitions, and Block-Averaging Matrices

This module develops the convex-geometric structure of the nonincreasing probability simplex
(`Antitone`) and the combinatorics and majorization properties of consecutive interval partitions
and their associated symmetric doubly stochastic block-averaging matrices:

1. **Nonincreasing probability simplex (`HoffmanMajorization.NonincreasingSimplex`)**:
   convexity, strict positivity of the leading coordinate, antisymmetry of majorization on
   antitone tuples, the uniform prefix vectors `HoffmanMajorization.extremalNonincreasing`, and
   the convex-hull and extreme-point characterizations
   (`HoffmanMajorization.nonincreasingSimplex_eq_convexHull_extremal`,
   `HoffmanMajorization.extremePoints_nonincreasingSimplex`).
2. **Consecutive partitions and block-averaging matrices
   (`HoffmanMajorization.ConsecutivePartition`, `Matrix.blockAvgMatrix`)**:
   encoding consecutive intervals of `Fin d` via cut sets `Finset (Fin (d - 1))`, equivalence
   blocks `blockOf S i = Finset.Icc (blockStart S i) (blockEnd S i)`, symmetry, double
   stochasticity, order preservation on antitone vectors, invariance of the nonincreasing
   probability simplex, and majorization `blockAvgMatrix S *ᵥ y ≺ y`.

## Main declarations

* `HoffmanMajorization.NonincreasingSimplex`, `HoffmanMajorization.extremalNonincreasing`,
  `HoffmanMajorization.nonincreasingSimplex_eq_convexHull_extremal`,
  `HoffmanMajorization.extremePoints_nonincreasingSimplex`,
  `HoffmanMajorization.antitone_eq_of_majorizedBy_of_majorizedBy`
* `HoffmanMajorization.ConsecutivePartition`, `HoffmanMajorization.sameBlock`,
  `HoffmanMajorization.blockOf`, `HoffmanMajorization.blockStart`, `HoffmanMajorization.blockEnd`,
  `Matrix.blockAvgMatrix`, `Matrix.blockAvgMatrix_isSymm`,
  `Matrix.blockAvgMatrix_mem_doublyStochastic`, `Matrix.blockAvgMatrix_mulVec_antitone`,
  `Matrix.blockAvgMatrix_mulVec_mem_nonincreasingSimplex`,
  `Matrix.blockAvgMatrix_mulVec_majorizedBy`

## References

- A. J. Hoffman, *A special class of doubly stochastic matrices*, Aequationes Mathematicae **2**
  (1969), 319–326.
- A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, Chapters 2 and 16.
- J. Kästner, A. Borobia, A. Dress, Ch. Zylka, *Extremal majorizing and anti-majorizing matrices*,
  Linear Algebra and its Applications **278** (1998), 133–145.
-/

public section

open Finset Function

/-! ### 1. Nonincreasing probability simplex -/

namespace HoffmanMajorization

/-- The nonincreasing probability simplex in `ℝ^d`: nonnegative tuples summing to `1` whose
coordinates are arranged in nonincreasing (`Antitone`) order. -/
def NonincreasingSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Antitone p}

/-- Definitional unfolding of `HoffmanMajorization.NonincreasingSimplex`. -/
theorem nonincreasingSimplex_def (d : ℕ) :
    NonincreasingSimplex d = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Antitone p} := by
  rw [NonincreasingSimplex]

/-- Membership characterization for `HoffmanMajorization.NonincreasingSimplex`. -/
theorem mem_nonincreasingSimplex_iff {d : ℕ} {p : Fin d → ℝ} :
    p ∈ NonincreasingSimplex d ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Antitone p := by
  rw [NonincreasingSimplex]; rfl

/-- Every coordinate of a point in `NonincreasingSimplex d` is nonnegative. -/
theorem NonincreasingSimplex.nonneg {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ NonincreasingSimplex d)
    (i : Fin d) : 0 ≤ p i :=
  (mem_nonincreasingSimplex_iff.mp hp).1 i

/-- The coordinates of any point in `NonincreasingSimplex d` sum to `1`. -/
theorem NonincreasingSimplex.sum_eq_one {d : ℕ} {p : Fin d → ℝ}
    (hp : p ∈ NonincreasingSimplex d) : ∑ i, p i = 1 :=
  (mem_nonincreasingSimplex_iff.mp hp).2.1

/-- Every point in `NonincreasingSimplex d` is antitone. -/
theorem NonincreasingSimplex.antitone {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ NonincreasingSimplex d) :
    Antitone p :=
  (mem_nonincreasingSimplex_iff.mp hp).2.2

/-- Every coordinate of a point in `NonincreasingSimplex d` is at most `1`. -/
theorem NonincreasingSimplex.le_one {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ NonincreasingSimplex d)
    (i : Fin d) : p i ≤ 1 := by
  rw [← NonincreasingSimplex.sum_eq_one hp]
  exact single_le_sum (fun j _ ↦ NonincreasingSimplex.nonneg hp j) (mem_univ i)

@[simp]
theorem nonincreasingSimplex_zero : NonincreasingSimplex 0 = ∅ := by
  ext p
  simp [mem_nonincreasingSimplex_iff]

/-- In positive dimension, the leading coordinate of any point in `NonincreasingSimplex d` is
strictly positive. -/
theorem NonincreasingSimplex.pos_zero {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : p ∈ NonincreasingSimplex d) : 0 < p 0 := by
  have hle : ∀ i : Fin d, p i ≤ p 0 :=
    fun i ↦ NonincreasingSimplex.antitone hp (Fin.zero_le i)
  have hsum : (1 : ℝ) ≤ d * p 0 := by
    have h1 := sum_le_card_nsmul univ p (p 0) (fun i _ ↦ hle i)
    simpa [NonincreasingSimplex.sum_eq_one hp] using h1
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  by_contra! hnp
  have : (d : ℝ) * p 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hnp
  linarith

/-- The nonincreasing probability simplex `NonincreasingSimplex d` is convex. -/
theorem convex_nonincreasingSimplex (d : ℕ) : Convex ℝ (NonincreasingSimplex d) := by
  intro p hp q hq a b ha hb hab
  rw [mem_nonincreasingSimplex_iff] at hp hq ⊢
  rcases hp with ⟨hp0, hpsum, hpanti⟩
  rcases hq with ⟨hq0, hqsum, hqanti⟩
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp0 i)) (mul_nonneg hb (hq0 i)), ?_, ?_⟩
  · simp [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← mul_sum, hpsum, hqsum, hab]
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hpanti hij) ha)
      (mul_le_mul_of_nonneg_left (hqanti hij) hb)

/-- Antisymmetry of majorization on antitone tuples: if `x` and `y` are both antitone and
mutually majorize each other, then `x = y`. -/
theorem antitone_eq_of_majorizedBy_of_majorizedBy {d : ℕ} {x y : Fin d → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hxy : TauCeti.MajorizedBy x y)
    (hyx : TauCeti.MajorizedBy y x) : x = y := by
  rw [← TauCeti.decSort_eq_self_of_antitone hx, ← TauCeti.decSort_eq_self_of_antitone hy]
  exact TauCeti.decSort_eq_iff_exists_perm.mpr (TauCeti.majorizedBy_antisymm_iff.mp ⟨hxy, hyx⟩)

/-- The `k`-th extremal vector of `NonincreasingSimplex d`: uniform weight `(k + 1)⁻¹` on the
first `k + 1` coordinates `0, …, k` and `0` on `k + 1, …, d - 1`. -/
noncomputable def extremalNonincreasing (d : ℕ) (k : Fin d) : Fin d → ℝ :=
  fun i ↦ if i ≤ k then ((k.val + 1 : ℕ) : ℝ)⁻¹ else 0

/-- Definitional unfolding of `HoffmanMajorization.extremalNonincreasing`. -/
theorem extremalNonincreasing_def (d : ℕ) (k : Fin d) :
    extremalNonincreasing d k = fun i ↦ if i ≤ k then ((k.val + 1 : ℕ) : ℝ)⁻¹ else 0 := by
  funext i; rw [extremalNonincreasing]

@[simp, grind =]
theorem extremalNonincreasing_apply (d : ℕ) (k i : Fin d) :
    extremalNonincreasing d k i = if i ≤ k then ((k.val + 1 : ℕ) : ℝ)⁻¹ else 0 :=
  congr_fun (extremalNonincreasing_def d k) i

/-- Every uniform prefix vector `extremalNonincreasing d k` belongs to `NonincreasingSimplex d`. -/
theorem extremalNonincreasing_mem_nonincreasingSimplex (d : ℕ) (k : Fin d) :
    extremalNonincreasing d k ∈ NonincreasingSimplex d := by
  rw [mem_nonincreasingSimplex_iff]
  refine ⟨fun i ↦ by rw [extremalNonincreasing_apply]; split_ifs <;> positivity, ?_,
    fun i j hij ↦ ?_⟩
  · have hfilter : (univ.filter fun i : Fin d ↦ i ≤ k) = Iic k := by
      ext i; simp
    rw [extremalNonincreasing_def, ← sum_filter, hfilter, sum_const, Fin.card_Iic, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  · simp only [extremalNonincreasing_apply]
    split_ifs with hjk hik
    · exact le_rfl
    · exact absurd (hij.trans hjk) hik
    · positivity
    · exact le_rfl

/-- The map `k ↦ extremalNonincreasing d k` is injective. -/
theorem extremalNonincreasing_injective (d : ℕ) :
    Function.Injective (extremalNonincreasing d) := by
  intro k₁ k₂ h
  have hz := congr_fun h ⟨0, k₁.pos⟩
  have h0₁ : (⟨0, k₁.pos⟩ : Fin d) ≤ k₁ := Fin.le_def.mpr (Nat.zero_le _)
  have h0₂ : (⟨0, k₁.pos⟩ : Fin d) ≤ k₂ := Fin.le_def.mpr (Nat.zero_le _)
  simp only [extremalNonincreasing_apply, h0₁, h0₂, ↓reduceIte, inv_inj, Nat.cast_inj] at hz
  exact Fin.ext (by omega)

/-- The nonincreasing probability simplex `NonincreasingSimplex d` equals the convex hull of the
`d` uniform prefix vectors `extremalNonincreasing d k` (`k : Fin d`). -/
theorem nonincreasingSimplex_eq_convexHull_extremal (d : ℕ) :
    NonincreasingSimplex d = convexHull ℝ (Set.range (extremalNonincreasing d)) := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (convexHull_min (by rintro _ ⟨k, rfl⟩; exact extremalNonincreasing_mem_nonincreasingSimplex d k)
      (convex_nonincreasingSimplex d))
  rcases mem_nonincreasingSimplex_iff.mp hp with ⟨hp0, hpsum, hpanti⟩
  let g : ℕ → ℝ := fun m ↦ if hm : m < d then p ⟨m, hm⟩ else 0
  let w : Fin d → ℝ := fun k ↦ ((k.val + 1 : ℕ) : ℝ) * (g k.val - g (k.val + 1))
  have hw0 : ∀ k : Fin d, 0 ≤ w k := fun k ↦ by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    have hgk : g k.val = p k := by simp [g, k.isLt]
    rw [hgk]
    dsimp only [g]
    split_ifs with hk
    · exact hpanti (Fin.le_def.mpr (Nat.le_succ k.val))
    · exact hp0 k
  have hp_eq : ∑ k : Fin d, w k • extremalNonincreasing d k = p := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extremalNonincreasing_apply, mul_ite,
      mul_zero]
    have hterm : ∀ k : Fin d, (if i ≤ k then w k * ((k.val + 1 : ℕ) : ℝ)⁻¹ else 0) =
        if i ≤ k then g k.val - g (k.val + 1) else 0 := fun k ↦ by
      split_ifs
      · dsimp only [w]
        rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
      · rfl
    simp_rw [hterm, ← sum_filter]
    have hbij : ∑ k ∈ univ.filter (fun k : Fin d ↦ i ≤ k), (g k.val - g (k.val + 1)) =
        ∑ m ∈ Ico i.val d, (g m - g (m + 1)) := by
      refine sum_bij (fun k _ ↦ k.val) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (mem_Ico.mp hm).2⟩, ?_, rfl⟩) (fun _ _ ↦ rfl)
      · simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hk
        exact mem_Ico.mpr ⟨hk, k.isLt⟩
      · simp only [mem_filter, mem_univ, true_and, Fin.le_def]
        exact (mem_Ico.mp hm).1
    have htele : ∀ a b : ℕ, a ≤ b → ∑ m ∈ Ico a b, (g m - g (m + 1)) = g a - g b := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; ring
    rw [hbij, htele i.val d i.isLt.le]
    have hgi : g i.val = p i := by simp [g, i.isLt]
    have hgd : g d = 0 := by simp [g]
    rw [hgi, hgd, sub_zero]
  have hw1 : ∑ k : Fin d, w k = 1 := by
    have hsum := congr_arg (fun v : Fin d → ℝ ↦ ∑ i : Fin d, v i) hp_eq
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    rw [sum_comm] at hsum
    have hextr : ∀ k : Fin d, ∑ i : Fin d, extremalNonincreasing d k i = 1 :=
      fun k ↦ NonincreasingSimplex.sum_eq_one (extremalNonincreasing_mem_nonincreasingSimplex d k)
    simp_rw [← mul_sum, hextr, mul_one, hpsum] at hsum
    exact hsum
  rw [← hp_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hw0 k) hw1
    (fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩)

/-- Every uniform prefix vector `extremalNonincreasing d k` is an extreme point of
`NonincreasingSimplex d`. -/
theorem extremalNonincreasing_mem_extremePoints (d : ℕ) (k : Fin d) :
    extremalNonincreasing d k ∈ (NonincreasingSimplex d).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨extremalNonincreasing_mem_nonincreasingSimplex d k, fun p hp q hq hseg ↦ ?_⟩
  rcases mem_nonincreasingSimplex_iff.mp hp with ⟨hp0, hpsum, hpanti⟩
  rcases mem_nonincreasingSimplex_iff.mp hq with ⟨hq0, _, hqanti⟩
  rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
  have hzero : ∀ i : Fin d, ¬ i ≤ k → p i = 0 := fun i hik ↦ by
    have hi := congr_fun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extremalNonincreasing_apply, hik,
      ↓reduceIte] at hi
    nlinarith [hp0 i, hq0 i]
  have hp_const : ∀ i : Fin d, i ≤ k → p i = p k := fun i hik ↦ by
    let z : Fin d := ⟨0, k.pos⟩
    have hz : z ≤ k := Fin.le_def.mpr (Nat.zero_le _)
    have heq_z := congr_fun heq z
    have heq_k := congr_fun heq k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extremalNonincreasing_apply, hz, le_rfl,
      ↓reduceIte] at heq_z heq_k
    have hdiff : a * (p z - p k) + b * (q z - q k) = 0 := by linarith
    have hpzk : p k ≤ p z := hpanti hz
    have hqzk : q k ≤ q z := hqanti hz
    have hp_eq_zk : p z = p k := by nlinarith
    exact le_antisymm ((hpanti (Fin.le_def.mpr (Nat.zero_le _))).trans hp_eq_zk.le)
      (hpanti hik)
  have hpk : p k = ((k.val + 1 : ℕ) : ℝ)⁻¹ := by
    rw [← sum_filter_add_sum_filter_not univ (fun i : Fin d ↦ i ≤ k) p] at hpsum
    have h1 : ∑ i ∈ univ.filter (fun i : Fin d ↦ i ≤ k), p i = ((k.val + 1 : ℕ) : ℝ) * p k := by
      have hcongr : ∑ i ∈ univ.filter (fun i : Fin d ↦ i ≤ k), p i =
          ∑ _i ∈ Iic k, p k := by
        refine sum_congr (by ext i; simp) (fun i hi ↦ hp_const i (mem_Iic.mp hi))
      rw [hcongr, sum_const, Fin.card_Iic, nsmul_eq_mul]
    have h2 : ∑ i ∈ univ.filter (fun i : Fin d ↦ ¬ i ≤ k), p i = 0 :=
      sum_eq_zero fun i hi ↦ hzero i (mem_filter.mp hi).2
    rw [h1, h2, add_zero] at hpsum
    exact eq_inv_of_mul_eq_one_right hpsum
  ext i
  rw [extremalNonincreasing_apply]
  split_ifs with hik
  · exact (hp_const i hik).trans hpk
  · exact hzero i hik

/-- The extreme points of `NonincreasingSimplex d` are precisely the `d` uniform prefix vectors
`extremalNonincreasing d k` (`k : Fin d`). -/
theorem extremePoints_nonincreasingSimplex (d : ℕ) :
    (NonincreasingSimplex d).extremePoints ℝ = Set.range (extremalNonincreasing d) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [nonincreasingSimplex_eq_convexHull_extremal d]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨k, rfl⟩
    exact extremalNonincreasing_mem_extremePoints d k

/-! ### 2. Consecutive partitions and block-averaging matrices -/

/-- A consecutive partition of `Fin d`, represented by the set `S ⊆ Fin (d - 1)` of cut positions
`c` separating `c` from `c + 1`. -/
abbrev ConsecutivePartition (d : ℕ) : Type :=
  Finset (Fin (d - 1))

/-- For every `d : ℕ` (including `d = 0`, where `2 ^ (0 - 1) = 1`), there are `2 ^ (d - 1)`
consecutive partitions of `Fin d`. -/
theorem card_consecutivePartition (d : ℕ) :
    Fintype.card (ConsecutivePartition d) = 2 ^ (d - 1) := by
  simp [ConsecutivePartition]

/-- Two indices `i, j : Fin d` lie in the same consecutive block of `S : ConsecutivePartition d`
iff no cut `c ∈ S` (separating `c` from `c + 1`) lies between `min i j` and `max i j`. -/
def sameBlock {d : ℕ} (S : ConsecutivePartition d) (i j : Fin d) : Prop :=
  ∀ c : Fin (d - 1), min i.val j.val ≤ c.val → c.val < max i.val j.val → c ∉ S

/-- Definitional unfolding of `HoffmanMajorization.sameBlock`. -/
theorem sameBlock_def {d : ℕ} (S : ConsecutivePartition d) (i j : Fin d) :
    sameBlock S i j ↔
      ∀ c : Fin (d - 1), min i.val j.val ≤ c.val → c.val < max i.val j.val → c ∉ S := by
  rw [sameBlock]

/-- Implicit-binder form of `HoffmanMajorization.sameBlock_def`. -/
theorem sameBlock_iff {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d} :
    sameBlock S i j ↔
      ∀ c : Fin (d - 1), min i.val j.val ≤ c.val → c.val < max i.val j.val → c ∉ S :=
  sameBlock_def S i j

/-- Decidability of `HoffmanMajorization.sameBlock`. -/
instance instDecidableRelSameBlock {d : ℕ} (S : ConsecutivePartition d) :
    DecidableRel (sameBlock S) :=
  fun _ _ ↦ decidable_of_iff' _ sameBlock_iff

@[refl, simp]
theorem sameBlock_refl {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) : sameBlock S i i :=
  sameBlock_iff.mpr fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl _)

@[symm]
theorem sameBlock_symm {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d}
    (h : sameBlock S i j) : sameBlock S j i :=
  sameBlock_iff.mpr fun c h1 h2 ↦ sameBlock_iff.mp h c (by rwa [min_comm]) (by rwa [max_comm])

theorem sameBlock_comm {d : ℕ} (S : ConsecutivePartition d) (i j : Fin d) :
    sameBlock S i j ↔ sameBlock S j i :=
  ⟨sameBlock_symm, sameBlock_symm⟩

@[trans]
theorem sameBlock_trans {d : ℕ} {S : ConsecutivePartition d} {i j k : Fin d}
    (hij : sameBlock S i j) (hjk : sameBlock S j k) : sameBlock S i k := by
  rw [sameBlock_iff] at hij hjk ⊢
  intro c hmin hmax
  by_cases hcj : c.val < j.val
  · rcases le_total i.val k.val with hik | hki
    · exact hij c (by omega) (by omega)
    · exact hjk c (by omega) (by omega)
  · rcases le_total i.val k.val with hik | hki
    · exact hjk c (by omega) (by omega)
    · exact hij c (by omega) (by omega)

/-- `sameBlock S` is an equivalence relation on `Fin d`. -/
theorem equivalence_sameBlock {d : ℕ} (S : ConsecutivePartition d) :
    Equivalence (sameBlock S) :=
  ⟨sameBlock_refl S, sameBlock_symm, sameBlock_trans⟩

/-- Order-convexity of `sameBlock S`: if `i ≤ j ≤ k` and `sameBlock S i k`, then `sameBlock S i j`
and `sameBlock S j k`. -/
theorem sameBlock_of_le_of_le {d : ℕ} {S : ConsecutivePartition d} {i j k : Fin d}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : sameBlock S i k) :
    sameBlock S i j ∧ sameBlock S j k := by
  rw [sameBlock_iff] at hik
  exact ⟨sameBlock_iff.mpr fun c h1 h2 ↦ hik c (by omega) (by omega),
    sameBlock_iff.mpr fun c h1 h2 ↦ hik c (by omega) (by omega)⟩

/-- The consecutive block of `S : ConsecutivePartition d` containing `i : Fin d`. -/
def blockOf {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) : Finset (Fin d) :=
  univ.filter (sameBlock S i)

/-- Definitional unfolding of `HoffmanMajorization.blockOf`. -/
theorem blockOf_def {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockOf S i = univ.filter (sameBlock S i) := by
  rw [blockOf]

@[simp, grind =]
theorem mem_blockOf_iff {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d} :
    j ∈ blockOf S i ↔ sameBlock S i j := by
  simp [blockOf]

theorem self_mem_blockOf {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    i ∈ blockOf S i :=
  mem_blockOf_iff.mpr (sameBlock_refl S i)

/-- Every block `blockOf S i` is nonempty. -/
theorem blockOf_nonempty {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    (blockOf S i).Nonempty :=
  ⟨i, self_mem_blockOf S i⟩

/-- Every block `blockOf S i` has positive cardinality. -/
theorem card_blockOf_pos {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    0 < (blockOf S i).card :=
  (blockOf_nonempty S i).card_pos

theorem card_blockOf_ne_zero {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    (blockOf S i).card ≠ 0 :=
  (card_blockOf_pos S i).ne'

/-- Two indices in the same block have identical blocks. -/
theorem blockOf_eq_of_sameBlock {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d}
    (h : sameBlock S i j) : blockOf S i = blockOf S j := by
  ext k
  simp only [mem_blockOf_iff]
  exact ⟨fun hik ↦ sameBlock_trans (sameBlock_symm h) hik, fun hjk ↦ sameBlock_trans h hjk⟩

@[simp]
theorem blockOf_eq_iff_sameBlock {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d} :
    blockOf S i = blockOf S j ↔ sameBlock S i j :=
  ⟨fun h ↦ mem_blockOf_iff.mp (h ▸ self_mem_blockOf S j), blockOf_eq_of_sameBlock⟩

/-- Distinct blocks of `S` are disjoint. -/
theorem disjoint_blockOf_of_not_sameBlock {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d}
    (h : ¬ sameBlock S i j) : Disjoint (blockOf S i) (blockOf S j) :=
  disjoint_left.mpr fun _ hki hkj ↦
    h (sameBlock_trans (mem_blockOf_iff.mp hki) (sameBlock_symm (mem_blockOf_iff.mp hkj)))

/-- The starting (least) index of the consecutive block of `S` containing `i`. -/
def blockStart {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) : Fin d :=
  (blockOf S i).min' (blockOf_nonempty S i)

/-- The ending (greatest) index of the consecutive block of `S` containing `i`. -/
def blockEnd {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) : Fin d :=
  (blockOf S i).max' (blockOf_nonempty S i)

/-- Definitional unfolding of `HoffmanMajorization.blockStart`. -/
theorem blockStart_def {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockStart S i = (blockOf S i).min' (blockOf_nonempty S i) := by
  rw [blockStart]

/-- Definitional unfolding of `HoffmanMajorization.blockEnd`. -/
theorem blockEnd_def {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockEnd S i = (blockOf S i).max' (blockOf_nonempty S i) := by
  rw [blockEnd]

theorem blockStart_mem_blockOf {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockStart S i ∈ blockOf S i := by
  rw [blockStart_def]; exact min'_mem _ _

theorem blockEnd_mem_blockOf {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockEnd S i ∈ blockOf S i := by
  rw [blockEnd_def]; exact max'_mem _ _

@[simp]
theorem sameBlock_blockStart {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    sameBlock S i (blockStart S i) :=
  mem_blockOf_iff.mp (blockStart_mem_blockOf S i)

@[simp]
theorem sameBlock_blockEnd {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    sameBlock S i (blockEnd S i) :=
  mem_blockOf_iff.mp (blockEnd_mem_blockOf S i)

theorem blockStart_le_self {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockStart S i ≤ i := by
  rw [blockStart_def]; exact min'_le _ _ (self_mem_blockOf S i)

theorem self_le_blockEnd {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    i ≤ blockEnd S i := by
  rw [blockEnd_def]; exact le_max' _ _ (self_mem_blockOf S i)

theorem blockStart_le_blockEnd {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockStart S i ≤ blockEnd S i :=
  (blockStart_le_self S i).trans (self_le_blockEnd S i)

/-- Every block `blockOf S i` is the closed interval `Finset.Icc (blockStart S i) (blockEnd S i)`.
-/
theorem blockOf_eq_Icc {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockOf S i = Icc (blockStart S i) (blockEnd S i) := by
  ext j
  simp only [mem_blockOf_iff, mem_Icc]
  refine ⟨fun hij ↦ ⟨by rw [blockStart_def]; exact min'_le _ _ (mem_blockOf_iff.mpr hij),
      by rw [blockEnd_def]; exact le_max' _ _ (mem_blockOf_iff.mpr hij)⟩,
    fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hse : sameBlock S (blockStart S i) (blockEnd S i) :=
    sameBlock_trans (sameBlock_symm (sameBlock_blockStart S i)) (sameBlock_blockEnd S i)
  exact sameBlock_trans (sameBlock_blockStart S i) (sameBlock_of_le_of_le hlo hhi hse).1

/-- Explicit cardinality of `blockOf S i` in terms of `blockStart S i` and `blockEnd S i`. -/
theorem card_blockOf_eq {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    (blockOf S i).card = (blockEnd S i).val + 1 - (blockStart S i).val := by
  rw [blockOf_eq_Icc, Fin.card_Icc]

theorem blockStart_eq_of_sameBlock {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d}
    (h : sameBlock S i j) : blockStart S i = blockStart S j := by
  simp only [blockStart_def, blockOf_eq_of_sameBlock h]

theorem blockEnd_eq_of_sameBlock {d : ℕ} {S : ConsecutivePartition d} {i j : Fin d}
    (h : sameBlock S i j) : blockEnd S i = blockEnd S j := by
  simp only [blockEnd_def, blockOf_eq_of_sameBlock h]

@[simp]
theorem blockStart_blockStart {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockStart S (blockStart S i) = blockStart S i :=
  (blockStart_eq_of_sameBlock (sameBlock_blockStart S i)).symm

@[simp]
theorem blockEnd_blockStart {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockEnd S (blockStart S i) = blockEnd S i :=
  (blockEnd_eq_of_sameBlock (sameBlock_blockStart S i)).symm

@[simp]
theorem blockStart_blockEnd {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockStart S (blockEnd S i) = blockStart S i :=
  (blockStart_eq_of_sameBlock (sameBlock_blockEnd S i)).symm

@[simp]
theorem blockEnd_blockEnd {d : ℕ} (S : ConsecutivePartition d) (i : Fin d) :
    blockEnd S (blockEnd S i) = blockEnd S i :=
  (blockEnd_eq_of_sameBlock (sameBlock_blockEnd S i)).symm

/-- If `i ≤ j` lie in distinct blocks of `S`, the entire block of `i` strictly precedes the block
of `j`. -/
theorem blockEnd_lt_blockStart_of_le_of_not_sameBlock {d : ℕ} {S : ConsecutivePartition d}
    {i j : Fin d} (hij : i ≤ j) (hnot : ¬ sameBlock S i j) :
    blockEnd S i < blockStart S j := by
  by_contra! hle
  rcases le_or_gt j (blockEnd S i) with hj | hj
  · have hmem : j ∈ blockOf S i := by
      rw [blockOf_eq_Icc]
      exact mem_Icc.mpr ⟨(blockStart_le_self S i).trans hij, hj⟩
    exact hnot (mem_blockOf_iff.mp hmem)
  · have hmem : blockEnd S i ∈ blockOf S j := by
      rw [blockOf_eq_Icc]
      exact mem_Icc.mpr ⟨hle, hj.le.trans (self_le_blockEnd S j)⟩
    exact hnot (sameBlock_trans (sameBlock_blockEnd S i) (sameBlock_symm (mem_blockOf_iff.mp hmem)))

end HoffmanMajorization

namespace Matrix

/-- The block-averaging matrix associated to a consecutive partition `S : ConsecutivePartition d`,
replacing each coordinate in a block `B` by the uniform average `|B|⁻¹ ∑_{j ∈ B} y_j`. -/
noncomputable def blockAvgMatrix {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if HoffmanMajorization.sameBlock S i j then
      ((HoffmanMajorization.blockOf S i).card : ℝ)⁻¹
    else 0

/-- Definitional unfolding of `Matrix.blockAvgMatrix`. -/
theorem blockAvgMatrix_def {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d) :
    blockAvgMatrix S = Matrix.of fun i j ↦
      if HoffmanMajorization.sameBlock S i j then
        ((HoffmanMajorization.blockOf S i).card : ℝ)⁻¹
      else 0 := by
  rw [blockAvgMatrix]

@[simp, grind =]
theorem blockAvgMatrix_apply {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (i j : Fin d) :
    blockAvgMatrix S i j =
      if HoffmanMajorization.sameBlock S i j then
        ((HoffmanMajorization.blockOf S i).card : ℝ)⁻¹
      else 0 := by
  rw [blockAvgMatrix]; rfl

/-- Every entry of `blockAvgMatrix S` is nonnegative. -/
theorem blockAvgMatrix_nonneg {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (i j : Fin d) : 0 ≤ blockAvgMatrix S i j := by
  rw [blockAvgMatrix_apply]
  split_ifs <;> positivity

/-- Every block-averaging matrix `blockAvgMatrix S` is symmetric. -/
theorem blockAvgMatrix_isSymm {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d) :
    (blockAvgMatrix S).IsSymm := by
  ext i j
  simp only [transpose_apply, blockAvgMatrix_apply]
  by_cases h : HoffmanMajorization.sameBlock S j i
  · have h' : HoffmanMajorization.sameBlock S i j := HoffmanMajorization.sameBlock_symm h
    simp only [h, h', ↓reduceIte, HoffmanMajorization.blockOf_eq_of_sameBlock h]
  · have h' : ¬ HoffmanMajorization.sameBlock S i j :=
      fun hij ↦ h (HoffmanMajorization.sameBlock_symm hij)
    simp only [h, h', ↓reduceIte]

@[simp]
theorem blockAvgMatrix_transpose {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d) :
    (blockAvgMatrix S)ᵀ = blockAvgMatrix S :=
  (blockAvgMatrix_isSymm S).eq

/-- Each row of `blockAvgMatrix S` sums to `1`. -/
theorem blockAvgMatrix_sum_row {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (i : Fin d) : ∑ j, blockAvgMatrix S i j = 1 := by
  simp only [blockAvgMatrix_apply, ← sum_filter, ← HoffmanMajorization.blockOf_def, sum_const,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (HoffmanMajorization.card_blockOf_ne_zero S i))

/-- Each column of `blockAvgMatrix S` sums to `1`. -/
theorem blockAvgMatrix_sum_col {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (j : Fin d) : ∑ i, blockAvgMatrix S i j = 1 := by
  have hcongr : ∑ i, blockAvgMatrix S i j = ∑ i, blockAvgMatrix S j i :=
    sum_congr rfl fun i _ ↦ (blockAvgMatrix_isSymm S).apply j i
  rw [hcongr, blockAvgMatrix_sum_row]

/-- Every block-averaging matrix `blockAvgMatrix S` is doubly stochastic. -/
theorem blockAvgMatrix_mem_doublyStochastic {d : ℕ}
    (S : HoffmanMajorization.ConsecutivePartition d) :
    blockAvgMatrix S ∈ doublyStochastic ℝ (Fin d) :=
  mem_doublyStochastic_iff_sum.mpr
    ⟨blockAvgMatrix_nonneg S, blockAvgMatrix_sum_row S, blockAvgMatrix_sum_col S⟩

/-- Explicit coordinate formula for `blockAvgMatrix S *ᵥ y` as the block average over
`blockOf S i`. -/
theorem blockAvgMatrix_mulVec_apply {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (y : Fin d → ℝ) (i : Fin d) :
    (blockAvgMatrix S *ᵥ y) i =
      ((HoffmanMajorization.blockOf S i).card : ℝ)⁻¹ *
        ∑ j ∈ HoffmanMajorization.blockOf S i, y j := by
  simp only [mulVec, dotProduct, blockAvgMatrix_apply, ite_mul, zero_mul, ← sum_filter,
    ← HoffmanMajorization.blockOf_def, mul_sum]

/-- `blockAvgMatrix S *ᵥ y` is constant on each block of `S`. -/
theorem blockAvgMatrix_mulVec_eq_of_sameBlock {d : ℕ}
    {S : HoffmanMajorization.ConsecutivePartition d} (y : Fin d → ℝ) {i j : Fin d}
    (h : HoffmanMajorization.sameBlock S i j) :
    (blockAvgMatrix S *ᵥ y) i = (blockAvgMatrix S *ᵥ y) j := by
  rw [blockAvgMatrix_mulVec_apply, blockAvgMatrix_mulVec_apply,
    HoffmanMajorization.blockOf_eq_of_sameBlock h]

@[simp]
theorem sum_blockAvgMatrix_mulVec {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (y : Fin d → ℝ) : ∑ i, (blockAvgMatrix S *ᵥ y) i = ∑ i, y i := by
  simp only [mulVec, dotProduct]
  rw [sum_comm]
  simp_rw [← sum_mul, blockAvgMatrix_sum_col, one_mul]

/-- Multiplying an antitone vector by `blockAvgMatrix S` preserves antitonicity. -/
theorem blockAvgMatrix_mulVec_antitone {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    {y : Fin d → ℝ} (hy : Antitone y) : Antitone (blockAvgMatrix S *ᵥ y) := by
  intro i j hij
  by_cases hsame : HoffmanMajorization.sameBlock S i j
  · exact (blockAvgMatrix_mulVec_eq_of_sameBlock y hsame).ge
  · have hsep := HoffmanMajorization.blockEnd_lt_blockStart_of_le_of_not_sameBlock hij hsame
    set m := y (HoffmanMajorization.blockEnd S i)
    have hhi : (blockAvgMatrix S *ᵥ y) j ≤ m := by
      rw [blockAvgMatrix_mulVec_apply]
      have hpos : (0 : ℝ) < (HoffmanMajorization.blockOf S j).card :=
        Nat.cast_pos.mpr (HoffmanMajorization.card_blockOf_pos S j)
      rw [inv_mul_le_iff₀ hpos]
      have hle : ∀ v ∈ HoffmanMajorization.blockOf S j, y v ≤ m := fun v hv ↦ by
        rw [HoffmanMajorization.blockOf_eq_Icc] at hv
        exact hy (hsep.le.trans (mem_Icc.mp hv).1)
      simpa using sum_le_card_nsmul _ _ _ hle
    have hlo : m ≤ (blockAvgMatrix S *ᵥ y) i := by
      rw [blockAvgMatrix_mulVec_apply]
      have hpos : (0 : ℝ) < (HoffmanMajorization.blockOf S i).card :=
        Nat.cast_pos.mpr (HoffmanMajorization.card_blockOf_pos S i)
      rw [le_inv_mul_iff₀ hpos]
      have hge : ∀ u ∈ HoffmanMajorization.blockOf S i, m ≤ y u := fun u hu ↦ by
        rw [HoffmanMajorization.blockOf_eq_Icc] at hu
        exact hy (mem_Icc.mp hu).2
      simpa using card_nsmul_le_sum _ _ _ hge
    exact hhi.trans hlo

/-- `blockAvgMatrix S` maps `NonincreasingSimplex d` into itself. -/
theorem blockAvgMatrix_mulVec_mem_nonincreasingSimplex {d : ℕ}
    (S : HoffmanMajorization.ConsecutivePartition d) {p : Fin d → ℝ}
    (hp : p ∈ HoffmanMajorization.NonincreasingSimplex d) :
    blockAvgMatrix S *ᵥ p ∈ HoffmanMajorization.NonincreasingSimplex d := by
  rw [HoffmanMajorization.mem_nonincreasingSimplex_iff]
  refine ⟨fun i ↦ ?_,
    (sum_blockAvgMatrix_mulVec S p).trans (HoffmanMajorization.NonincreasingSimplex.sum_eq_one hp),
    blockAvgMatrix_mulVec_antitone S (HoffmanMajorization.NonincreasingSimplex.antitone hp)⟩
  rw [blockAvgMatrix_mulVec_apply]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun j _ ↦ HoffmanMajorization.NonincreasingSimplex.nonneg hp j)

/-- For every vector `y : Fin d → ℝ`, `blockAvgMatrix S *ᵥ y` is majorized by `y`. -/
theorem blockAvgMatrix_mulVec_majorizedBy {d : ℕ} (S : HoffmanMajorization.ConsecutivePartition d)
    (y : Fin d → ℝ) : TauCeti.MajorizedBy (blockAvgMatrix S *ᵥ y) y :=
  TauCeti.majorizedBy_iff_exists_doublyStochastic.mpr
    ⟨blockAvgMatrix S, blockAvgMatrix_mem_doublyStochastic S, rfl⟩

end Matrix
