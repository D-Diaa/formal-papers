/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DifferenceEquation.DiscreteHardy.Basic
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Cubes, Dyadic Grid, and Lattice Polynomials on `ℤ^n`

Foundational lattice-geometry and multivariate polynomial infrastructure on `ℤ^n` (`Fin n → ℤ`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Euclidean lattice norm (`PaperLib.BozaCarroDiscreteHardy.discreteLatticeNorm`)**: triangle
   inequality,
   coordinate-to-norm bounds, and unit lower bound on nonzero lattice sites.
2. **General and dyadic discrete cubes (`PaperLib.BozaCarroDiscreteHardy.discreteCube`,
   `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCube`,
   `PaperLib.BozaCarroDiscreteHardy.discreteDyadicCube`)**:
   axis-aligned cubes `a + {0, ..., L - 1}^n` of side length `L ≥ 1` and cardinality `L^n`,
   equivalence with `MeasureTheory.discreteSymmCube`, dyadic nested-or-disjoint grid structure,
   and dyadic enclosure of translated cubes.
3. **Multivariate lattice polynomials (`PaperLib.BozaCarroDiscreteHardy.discreteHardyOrder`,
   `PaperLib.BozaCarroDiscreteHardy.multiPow`, `PaperLib.BozaCarroDiscreteHardy.polyIdxFinset`,
   `PaperLib.BozaCarroDiscreteHardy.polySubmodule`,
   `PaperLib.BozaCarroDiscreteHardy.IsPolyOfDeg`)**:
   finite-dimensional subspace of lattice polynomials of total degree `≤ d`, closed under
   products and lattice translations.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteLatticeNorm`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCube`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCube`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDyadicCube`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDyadicCubeIndex`,
  `PaperLib.BozaCarroDiscreteHardy.discreteHardyOrder`,
  `PaperLib.BozaCarroDiscreteHardy.multiPow`, `PaperLib.BozaCarroDiscreteHardy.polyIdxFinset`,
  `PaperLib.BozaCarroDiscreteHardy.polySubmodule`, `PaperLib.BozaCarroDiscreteHardy.IsPolyOfDeg`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.discreteLatticeNorm_add_le`,
  `PaperLib.BozaCarroDiscreteHardy.one_le_discreteLatticeNorm_of_ne_zero`,
  `PaperLib.BozaCarroDiscreteHardy.discreteSymmCube_eq_discreteCube`,
  `PaperLib.BozaCarroDiscreteHardy.discreteDyadicCube_nested_or_disjoint`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteDyadicCube_superset_zero`,
  `PaperLib.BozaCarroDiscreteHardy.mul_mem_polySubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.translate_mem_polySubmodule`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Euclidean Lattice Norm, General Discrete Cubes, and Dyadic Grid -/

section LatticeCubes

/-- Euclidean lattice norm `√(∑ l, (j l)^2)` on `Fin n → ℤ`. -/
@[expose] noncomputable def discreteLatticeNorm {n : ℕ} (j : Fin n → ℤ) : ℝ :=
  √(PaperLib.Lattice.latticeNormSq j : ℝ)

/-- Definitional equation for `discreteLatticeNorm`. -/
theorem discreteLatticeNorm_def {n : ℕ} (j : Fin n → ℤ) :
    discreteLatticeNorm j = √(PaperLib.Lattice.latticeNormSq j : ℝ) := rfl

/-- The Euclidean lattice norm is nonnegative. -/
theorem discreteLatticeNorm_nonneg {n : ℕ} (j : Fin n → ℤ) : 0 ≤ discreteLatticeNorm j :=
  Real.sqrt_nonneg _

/-- The Euclidean lattice norm of the zero site vanishes. -/
@[simp] theorem discreteLatticeNorm_zero {n : ℕ} :
    discreteLatticeNorm (0 : Fin n → ℤ) = 0 := by
  simp [discreteLatticeNorm_def]

/-- The Euclidean lattice norm is invariant under lattice negation. -/
@[simp] theorem discreteLatticeNorm_neg {n : ℕ} (j : Fin n → ℤ) :
    discreteLatticeNorm (-j) = discreteLatticeNorm j := by
  simp [discreteLatticeNorm_def]

/-- The Euclidean lattice norm vanishes if and only if the site is zero. -/
@[simp] theorem discreteLatticeNorm_eq_zero_iff {n : ℕ} {j : Fin n → ℤ} :
    discreteLatticeNorm j = 0 ↔ j = 0 := by
  rw [discreteLatticeNorm_def, Real.sqrt_eq_zero (Nat.cast_nonneg _), Nat.cast_eq_zero,
    PaperLib.Lattice.latticeNormSq_eq_zero_iff]

/-- The Euclidean lattice norm is positive if and only if the lattice site is nonzero. -/
theorem discreteLatticeNorm_pos_iff {n : ℕ} {j : Fin n → ℤ} :
    0 < discreteLatticeNorm j ↔ j ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun ⟨_, h⟩ ↦ mt discreteLatticeNorm_eq_zero_iff.mpr h,
    fun h ↦ ⟨discreteLatticeNorm_nonneg j, mt discreteLatticeNorm_eq_zero_iff.mp h⟩⟩

/-- Every nonzero lattice site has Euclidean lattice norm at least `1`. -/
theorem one_le_discreteLatticeNorm_of_ne_zero {n : ℕ} {j : Fin n → ℤ} (hj : j ≠ 0) :
    1 ≤ discreteLatticeNorm j := by
  rw [discreteLatticeNorm_def]
  have h1 : (1 : ℝ) ≤ (PaperLib.Lattice.latticeNormSq j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (PaperLib.Lattice.latticeNormSq_pos_iff.mpr hj)
  simpa using Real.sqrt_le_sqrt h1

/-- The square of `discreteLatticeNorm j` equals `PaperLib.Lattice.latticeNormSq j`. -/
theorem discreteLatticeNorm_sq {n : ℕ} (j : Fin n → ℤ) :
    discreteLatticeNorm j ^ 2 = (PaperLib.Lattice.latticeNormSq j : ℝ) := by
  rw [discreteLatticeNorm_def, Real.sq_sqrt (Nat.cast_nonneg _)]

private def latticeToEuclid {n : ℕ} (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun l ↦ (j l : ℝ))

private lemma discreteLatticeNorm_eq_euclid {n : ℕ} (j : Fin n → ℤ) :
    discreteLatticeNorm j = ‖latticeToEuclid j‖ := by
  rw [discreteLatticeNorm_def, PaperLib.Lattice.cast_latticeNormSq]
  have hsq : ‖latticeToEuclid j‖ ^ 2 = ∑ l : Fin n, (j l : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [latticeToEuclid, Real.norm_eq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for the Euclidean lattice norm. -/
theorem discreteLatticeNorm_add_le {n : ℕ} (i j : Fin n → ℤ) :
    discreteLatticeNorm (i + j) ≤ discreteLatticeNorm i + discreteLatticeNorm j := by
  have hadd : latticeToEuclid (i + j) = latticeToEuclid i + latticeToEuclid j := by
    ext l; simp [latticeToEuclid]
  simp only [discreteLatticeNorm_eq_euclid, hadd]
  exact norm_add_le _ _

/-- Subadditivity of the Euclidean lattice norm under differences. -/
theorem discreteLatticeNorm_sub_le {n : ℕ} (i j : Fin n → ℤ) :
    discreteLatticeNorm (i - j) ≤ discreteLatticeNorm i + discreteLatticeNorm j := by
  rw [sub_eq_add_neg, ← discreteLatticeNorm_neg j]
  exact discreteLatticeNorm_add_le i (-j)

/-- Each coordinate of `j` is bounded in absolute value by `discreteLatticeNorm j`. -/
theorem abs_coord_le_discreteLatticeNorm {n : ℕ} (j : Fin n → ℤ) (l : Fin n) :
    |(j l : ℝ)| ≤ discreteLatticeNorm j := by
  rw [discreteLatticeNorm_eq_euclid]
  simpa [latticeToEuclid] using PiLp.norm_apply_le (latticeToEuclid j) l

/-- The `ℓ¹` coordinate sum of `j` is at most `n * discreteLatticeNorm j`. -/
theorem sum_abs_coord_le_mul_discreteLatticeNorm {n : ℕ} (j : Fin n → ℤ) :
    ∑ l : Fin n, |(j l : ℝ)| ≤ (n : ℝ) * discreteLatticeNorm j :=
  calc
    ∑ l : Fin n, |(j l : ℝ)| ≤ ∑ _l : Fin n, discreteLatticeNorm j :=
      Finset.sum_le_sum fun l _ ↦ abs_coord_le_discreteLatticeNorm j l
    _ = (n : ℝ) * discreteLatticeNorm j := by simp [Finset.sum_const, nsmul_eq_mul]

/-- If all coordinates of `j` are bounded by `M`, then `discreteLatticeNorm j ≤ √n * M`. -/
theorem discreteLatticeNorm_le_sqrt_mul_of_forall_abs_le {n : ℕ} {j : Fin n → ℤ} {M : ℝ}
    (hM : 0 ≤ M) (hj : ∀ l : Fin n, |(j l : ℝ)| ≤ M) :
    discreteLatticeNorm j ≤ √(n : ℝ) * M := by
  rw [discreteLatticeNorm_def, ← Real.sqrt_sq hM, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  refine Real.sqrt_le_sqrt ?_
  rw [PaperLib.Lattice.cast_latticeNormSq]
  calc
    ∑ l : Fin n, (j l : ℝ) ^ 2 ≤ ∑ _l : Fin n, M ^ 2 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [← sq_abs (j l : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hj l) 2
    _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- General axis-aligned discrete cube `a + {0, ..., L - 1}^n` in `ℤ^n`. -/
@[expose] def discreteCube {n : ℕ} (a : Fin n → ℤ) (L : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (a i) (a i + L)

/-- Definitional equation for `discreteCube`. -/
theorem discreteCube_def {n : ℕ} (a : Fin n → ℤ) (L : ℕ) :
    discreteCube a L = Fintype.piFinset fun i ↦ Finset.Ico (a i) (a i + L) := rfl

/-- Membership characterization for `discreteCube a L`. -/
@[simp, grind =] theorem mem_discreteCube {n : ℕ} {a k : Fin n → ℤ} {L : ℕ} :
    k ∈ discreteCube a L ↔ ∀ i, a i ≤ k i ∧ k i < a i + L := by
  simp [discreteCube]

/-- Cardinality of `discreteCube a L` equals `L ^ n`. -/
@[simp] theorem card_discreteCube {n : ℕ} (a : Fin n → ℤ) (L : ℕ) :
    (discreteCube a L).card = L ^ n := by
  rw [discreteCube, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, (Finset.Ico (a i) (a i + L)).card = L := fun i ↦ by
    rw [Int.card_Ico]; omega
  simp [hcard]

/-- A discrete cube of side length `L ≥ 1` is nonempty. -/
theorem discreteCube_nonempty {n : ℕ} (a : Fin n → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    (discreteCube a L).Nonempty :=
  ⟨a, mem_discreteCube.mpr fun _ ↦ ⟨le_rfl, by omega⟩⟩

/-- A discrete cube of side length `0` in positive dimension is empty. -/
@[simp] theorem discreteCube_zero {n : ℕ} (a : Fin n → ℤ) (hn : 1 ≤ n) :
    discreteCube a 0 = ∅ := by
  ext k
  simp only [mem_discreteCube, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false, not_forall]
  exact ⟨⟨0, hn⟩, fun h ↦ by omega⟩

/-- A discrete cube of side length `1` is the singleton `{a}`. -/
@[simp] theorem discreteCube_one {n : ℕ} (a : Fin n → ℤ) :
    discreteCube a 1 = {a} := by
  ext k
  simp only [mem_discreteCube, Nat.cast_one, Finset.mem_singleton, funext_iff]
  exact forall_congr' fun _ ↦ by omega

/-- Identification of `MeasureTheory.discreteSymmCube k₀ m` as `discreteCube` of side `2m + 1`. -/
theorem discreteSymmCube_eq_discreteCube {n : ℕ} (k₀ : Fin n → ℤ) (m : ℕ) :
    MeasureTheory.discreteSymmCube k₀ m = discreteCube (fun i ↦ k₀ i - m) (2 * m + 1) := by
  ext j
  simp only [MeasureTheory.mem_discreteSymmCube, MeasureTheory.mem_discreteSymmInterval,
    mem_discreteCube]
  exact forall_congr' fun i ↦ by omega

/-- Every `discreteCube a L` is contained in `MeasureTheory.discreteSymmCube a L`. -/
theorem discreteCube_subset_discreteSymmCube {n : ℕ} (a : Fin n → ℤ) (L : ℕ) :
    discreteCube a L ⊆ MeasureTheory.discreteSymmCube a L := fun j hj ↦ by
  rw [mem_discreteCube] at hj
  rw [MeasureTheory.mem_discreteSymmCube]
  intro i
  rw [MeasureTheory.mem_discreteSymmInterval]
  have hi := hj i
  omega

/-- Predicate characterizing valid nonempty discrete cubes in `ℤ^n`. -/
@[expose] def IsDiscreteCube {n : ℕ} (Q : Finset (Fin n → ℤ)) : Prop :=
  ∃ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L ∧ Q = discreteCube a L

/-- Characterization of `IsDiscreteCube Q`. -/
theorem isDiscreteCube_def {n : ℕ} (Q : Finset (Fin n → ℤ)) :
    IsDiscreteCube Q ↔ ∃ (a : Fin n → ℤ) (L : ℕ), 1 ≤ L ∧ Q = discreteCube a L := Iff.rfl

/-- Every `discreteCube a L` with `L ≥ 1` satisfies `IsDiscreteCube`. -/
theorem isDiscreteCube_discreteCube {n : ℕ} (a : Fin n → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    IsDiscreteCube (discreteCube a L) := ⟨a, L, hL, rfl⟩

/-- Every symmetric discrete cube `MeasureTheory.discreteSymmCube k₀ m` is a discrete cube. -/
theorem isDiscreteCube_discreteSymmCube {n : ℕ} (k₀ : Fin n → ℤ) (m : ℕ) :
    IsDiscreteCube (MeasureTheory.discreteSymmCube k₀ m) :=
  ⟨fun i ↦ k₀ i - m, 2 * m + 1, by omega, discreteSymmCube_eq_discreteCube k₀ m⟩

/-- Every valid discrete cube is nonempty. -/
theorem IsDiscreteCube.nonempty {n : ℕ} {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) :
    Q.Nonempty := by
  rcases hQ with ⟨a, L, hL, rfl⟩
  exact discreteCube_nonempty a hL

/-- Every valid discrete cube has strictly positive cardinality. -/
theorem IsDiscreteCube.card_pos {n : ℕ} {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) :
    0 < Q.card :=
  hQ.nonempty.card_pos

/-- Translates of discrete cubes are discrete cubes. -/
theorem IsDiscreteCube.translate {n : ℕ} {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q)
    (v : Fin n → ℤ) : IsDiscreteCube (Q.image (· + v)) := by
  rcases hQ with ⟨a, L, hL, rfl⟩
  refine ⟨a + v, L, hL, ?_⟩
  ext j
  simp only [Finset.mem_image, mem_discreteCube]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hxi := hx i
    simp only [Pi.add_apply]
    omega
  · intro hj
    refine ⟨j - v, fun i ↦ ?_, sub_add_cancel j v⟩
    have hji := hj i
    simp only [Pi.add_apply, Pi.sub_apply] at hji ⊢
    omega

/-- Canonical discrete dyadic cube at scale `r : ℕ` and index `k : Fin n → ℤ`:
`∏ i, [k i * 2^r, (k i + 1) * 2^r)`. -/
@[expose] def discreteDyadicCube {n : ℕ} (r : ℕ) (k : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  discreteCube (fun i ↦ k i * (2 ^ r : ℤ)) (2 ^ r)

/-- Definitional equation for `discreteDyadicCube`. -/
theorem discreteDyadicCube_def {n : ℕ} (r : ℕ) (k : Fin n → ℤ) :
    discreteDyadicCube r k = discreteCube (fun i ↦ k i * (2 ^ r : ℤ)) (2 ^ r) := rfl

/-- Every discrete dyadic cube satisfies `IsDiscreteCube`. -/
theorem isDiscreteCube_discreteDyadicCube {n : ℕ} (r : ℕ) (k : Fin n → ℤ) :
    IsDiscreteCube (discreteDyadicCube r k) :=
  isDiscreteCube_discreteCube _ (Nat.one_le_two_pow)

/-- Cardinality of a scale-`r` discrete dyadic cube is `(2 ^ r) ^ n`. -/
@[simp] theorem card_discreteDyadicCube {n : ℕ} (r : ℕ) (k : Fin n → ℤ) :
    (discreteDyadicCube r k).card = (2 ^ r) ^ n := by
  simp [discreteDyadicCube_def]

/-- A scale-`0` discrete dyadic cube is the singleton `{k}`. -/
@[simp] theorem discreteDyadicCube_zero {n : ℕ} (k : Fin n → ℤ) :
    discreteDyadicCube 0 k = {k} := by
  simp [discreteDyadicCube_def]

/-- Unique dyadic cube index at scale `r` containing `j : Fin n → ℤ`. -/
@[expose] def discreteDyadicCubeIndex {n : ℕ} (r : ℕ) (j : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ j i / (2 ^ r : ℤ)

/-- Definitional equation for `discreteDyadicCubeIndex`. -/
theorem discreteDyadicCubeIndex_def {n : ℕ} (r : ℕ) (j : Fin n → ℤ) :
    discreteDyadicCubeIndex r j = fun i ↦ j i / (2 ^ r : ℤ) := rfl

/-- At scale `0`, the dyadic cube index of `j` is `j` itself. -/
@[simp] theorem discreteDyadicCubeIndex_zero {n : ℕ} (j : Fin n → ℤ) :
    discreteDyadicCubeIndex 0 j = j := by
  ext i; simp [discreteDyadicCubeIndex_def]

/-- A site belongs to `discreteDyadicCube r k` iff its scale-`r` dyadic index equals `k`. -/
theorem mem_discreteDyadicCube_iff_index_eq {n : ℕ} {r : ℕ} {k j : Fin n → ℤ} :
    j ∈ discreteDyadicCube r k ↔ discreteDyadicCubeIndex r j = k := by
  rw [discreteDyadicCube_def, mem_discreteCube, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have h2 : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
  have hdiv := Int.mul_ediv_add_emod (j i) (2 ^ r : ℤ)
  have hmod0 : 0 ≤ j i % (2 ^ r : ℤ) := Int.emod_nonneg _ h2.ne'
  have hmodlt : j i % (2 ^ r : ℤ) < (2 ^ r : ℤ) := Int.emod_lt_of_pos _ h2
  have hcast : ((2 ^ r : ℕ) : ℤ) = (2 ^ r : ℤ) := by push_cast; rfl
  constructor
  · rintro ⟨h1, h2'⟩
    dsimp [discreteDyadicCubeIndex]
    rw [hcast] at h2'
    have hq1 : k i * (2 ^ r : ℤ) < (j i / (2 ^ r : ℤ) + 1) * (2 ^ r : ℤ) := by linarith
    have hq2 : (j i / (2 ^ r : ℤ)) * (2 ^ r : ℤ) < (k i + 1) * (2 ^ r : ℤ) := by linarith
    have hq1' : k i < j i / (2 ^ r : ℤ) + 1 := (mul_lt_mul_iff_left₀ h2).mp hq1
    have hq2' : j i / (2 ^ r : ℤ) < k i + 1 := (mul_lt_mul_iff_left₀ h2).mp hq2
    omega
  · intro hq
    dsimp [discreteDyadicCubeIndex] at hq
    rw [← hq, hcast]
    constructor
    · linarith [mul_comm (2 ^ r : ℤ) (j i / (2 ^ r : ℤ))]
    · linarith [mul_comm (2 ^ r : ℤ) (j i / (2 ^ r : ℤ))]

/-- Every site belongs to the dyadic cube indexed by its own `discreteDyadicCubeIndex`. -/
theorem mem_discreteDyadicCube_self {n : ℕ} (r : ℕ) (j : Fin n → ℤ) :
    j ∈ discreteDyadicCube r (discreteDyadicCubeIndex r j) :=
  mem_discreteDyadicCube_iff_index_eq.mpr rfl

/-- Every scale-`r` dyadic cube lies inside its parent scale-`(r + 1)` dyadic cube. -/
theorem discreteDyadicCube_subset_parent {n : ℕ} (r : ℕ) (k : Fin n → ℤ) :
    discreteDyadicCube r k ⊆ discreteDyadicCube (r + 1) (fun i ↦ k i / 2) := by
  intro j hj
  rw [discreteDyadicCube_def, mem_discreteCube] at hj ⊢
  intro i
  have hji := hj i
  have h2 : (0 : ℤ) < (2 ^ r : ℤ) := by positivity
  have hdiv := Int.mul_ediv_add_emod (k i) 2
  have hm0 : 0 ≤ k i % 2 := Int.emod_nonneg _ (by norm_num)
  have hm2 : k i % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  push_cast [pow_succ'] at hji ⊢
  constructor <;> nlinarith

private lemma exists_discreteDyadicCube_superset {n : ℕ} (r d : ℕ) (k : Fin n → ℤ) :
    ∃ k' : Fin n → ℤ, discreteDyadicCube r k ⊆ discreteDyadicCube (r + d) k' := by
  induction d with
  | zero => exact ⟨k, subset_rfl⟩
  | succ d ih =>
    obtain ⟨k', hk'⟩ := ih
    exact ⟨fun i ↦ k' i / 2, hk'.trans (discreteDyadicCube_subset_parent (r + d) k')⟩

/-- Distinct dyadic cubes at the same scale are disjoint. -/
theorem discreteDyadicCube_disjoint_of_ne {n : ℕ} {r : ℕ} {k₁ k₂ : Fin n → ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (discreteDyadicCube r k₁) (discreteDyadicCube r k₂) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  exact hne ((mem_discreteDyadicCube_iff_index_eq.mp h1).symm.trans
    (mem_discreteDyadicCube_iff_index_eq.mp h2))

/-- Dyadic grid property in `ℤ^n`: any two discrete dyadic cubes are either nested or disjoint. -/
theorem discreteDyadicCube_nested_or_disjoint {n : ℕ} (r₁ r₂ : ℕ) (k₁ k₂ : Fin n → ℤ) :
    discreteDyadicCube r₁ k₁ ⊆ discreteDyadicCube r₂ k₂ ∨
      discreteDyadicCube r₂ k₂ ⊆ discreteDyadicCube r₁ k₁ ∨
      Disjoint (discreteDyadicCube r₁ k₁) (discreteDyadicCube r₂ k₂) := by
  by_cases hdisj : Disjoint (discreteDyadicCube r₁ k₁) (discreteDyadicCube r₂ k₂)
  · exact Or.inr (Or.inr hdisj)
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨j, hj₁, hj₂⟩ := hdisj
    rcases le_total r₁ r₂ with hle | hle
    · left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨k', hk'⟩ := exists_discreteDyadicCube_superset r₁ d k₁
      have heq : k' = k₂ :=
        (mem_discreteDyadicCube_iff_index_eq.mp (hk' hj₁)).symm.trans
          (mem_discreteDyadicCube_iff_index_eq.mp hj₂)
      rwa [← heq]
    · right; left
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨k', hk'⟩ := exists_discreteDyadicCube_superset r₂ d k₂
      have heq : k' = k₁ :=
        (mem_discreteDyadicCube_iff_index_eq.mp (hk' hj₂)).symm.trans
          (mem_discreteDyadicCube_iff_index_eq.mp hj₁)
      rwa [← heq]

/-- Every cube `discreteCube 0 L` (`L ≥ 1`) fits in a dyadic cube `discreteDyadicCube M 0` of
cardinality at most `2^n * L^n`. -/
theorem exists_discreteDyadicCube_superset_zero {n L : ℕ} (hL : 1 ≤ L) :
    ∃ M : ℕ, discreteCube (0 : Fin n → ℤ) L ⊆ discreteDyadicCube M 0 ∧
      (discreteDyadicCube (n := n) M 0).card ≤ 2 ^ n * (discreteCube (0 : Fin n → ℤ) L).card := by
  classical
  have hex : ∃ M : ℕ, L ≤ 2 ^ M := ⟨L, Nat.lt_two_pow_self.le⟩
  let M : ℕ := Nat.find hex
  have hM : L ≤ 2 ^ M := Nat.find_spec hex
  have h2M_le : 2 ^ M ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0, pow_zero]; omega
    · have hlt : ¬ L ≤ 2 ^ (M - 1) := Nat.find_min hex (by omega)
      have hp : 2 ^ M = 2 * 2 ^ (M - 1) := by
        conv_lhs => rw [show M = M - 1 + 1 by omega, pow_succ']
      omega
  refine ⟨M, fun j hj ↦ ?_, ?_⟩
  · rw [discreteDyadicCube_def, mem_discreteCube]
    rw [mem_discreteCube] at hj
    intro i
    have hi := hj i
    simp only [Pi.zero_apply, zero_add, zero_mul] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le (by exact_mod_cast hM)⟩
  · simp only [card_discreteDyadicCube, card_discreteCube, ← mul_pow]
    exact Nat.pow_le_pow_left h2M_le n

end LatticeCubes

/-! ### 2. Lattice Polynomials -/

section PolynomialSubmodule

/-- Critical vanishing-moment order `⌊n (p⁻¹ - 1)⌋₊` for discrete Hardy spaces on `ℤ^n`. -/
@[expose] noncomputable def discreteHardyOrder (n : ℕ) (p : ℝ) : ℕ :=
  Nat.floor ((n : ℝ) * (p⁻¹ - 1))

/-- Definitional equation for `discreteHardyOrder`. -/
theorem discreteHardyOrder_def (n : ℕ) (p : ℝ) :
    discreteHardyOrder n p = Nat.floor ((n : ℝ) * (p⁻¹ - 1)) := rfl

/-- For `p = 1`, the critical vanishing-moment order vanishes. -/
@[simp] theorem discreteHardyOrder_one (n : ℕ) : discreteHardyOrder n 1 = 0 := by
  simp [discreteHardyOrder_def]

/-- Upper bound `(discreteHardyOrder n p : ℝ) ≤ n * (p⁻¹ - 1)` for `0 < p ≤ 1`. -/
theorem discreteHardyOrder_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (discreteHardyOrder n p : ℝ) ≤ (n : ℝ) * (p⁻¹ - 1) := by
  rw [discreteHardyOrder_def]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr ((one_le_inv₀ hp₀).mpr hp₁)))

/-- Strict upper bound `n * (p⁻¹ - 1) < discreteHardyOrder n p + 1`. -/
theorem lt_discreteHardyOrder_add_one (n : ℕ) (p : ℝ) :
    (n : ℝ) * (p⁻¹ - 1) < (discreteHardyOrder n p : ℝ) + 1 := by
  rw [discreteHardyOrder_def]
  exact Nat.lt_floor_add_one _

/-- Multi-index monomial `j^β = ∏ l, (j l : ℂ) ^ (β l)` on `ℤ^n`. -/
@[expose] def multiPow {n : ℕ} (j : Fin n → ℤ) (β : Fin n → ℕ) : ℂ :=
  ∏ l : Fin n, (j l : ℂ) ^ β l

/-- Definitional equation for `multiPow`. -/
theorem multiPow_def {n : ℕ} (j : Fin n → ℤ) (β : Fin n → ℕ) :
    multiPow j β = ∏ l : Fin n, (j l : ℂ) ^ β l := rfl

/-- The zero multi-index monomial evaluates to `1`. -/
@[simp] theorem multiPow_zero_exp {n : ℕ} (j : Fin n → ℤ) : multiPow j 0 = 1 := by
  simp [multiPow_def]

/-- Monomial multiplication corresponds to multi-index addition. -/
@[simp] theorem multiPow_add_exp {n : ℕ} (j : Fin n → ℤ) (β₁ β₂ : Fin n → ℕ) :
    multiPow j (β₁ + β₂) = multiPow j β₁ * multiPow j β₂ := by
  simp only [multiPow_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Single-coordinate monomial evaluates to `(j l : ℂ) ^ k`. -/
@[simp] theorem multiPow_single_exp {n : ℕ} (j : Fin n → ℤ) (l : Fin n) (k : ℕ) :
    multiPow j (Function.update 0 l k) = (j l : ℂ) ^ k := by
  rw [multiPow_def, Finset.prod_eq_single l]
  · simp
  · intro i _ hi; simp [hi]
  · intro hl; exact False.elim (hl (Finset.mem_univ l))

/-- Finite set of multi-indices `β : Fin n → ℕ` with total degree `∑ l, β l ≤ d`. -/
@[expose] def polyIdxFinset (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun β ↦ ∑ l : Fin n, β l ≤ d

/-- Definitional equation for `polyIdxFinset`. -/
theorem polyIdxFinset_def (n d : ℕ) :
    polyIdxFinset n d =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
        fun β ↦ ∑ l : Fin n, β l ≤ d := rfl

/-- Membership characterization for `polyIdxFinset n d`. -/
@[simp] theorem mem_polyIdxFinset {n d : ℕ} {β : Fin n → ℕ} :
    β ∈ polyIdxFinset n d ↔ ∑ l : Fin n, β l ≤ d := by
  simp only [polyIdxFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h l
  have hl := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  omega

/-- Submodule of complex-valued lattice polynomials on `ℤ^n` of total degree at most `d`. -/
@[expose] def polySubmodule (n d : ℕ) : Submodule ℂ ((Fin n → ℤ) → ℂ) :=
  Submodule.span ℂ ((fun β (j : Fin n → ℤ) ↦ multiPow j β) '' (polyIdxFinset n d : Set (Fin n → ℕ)))

/-- Definitional equation for `polySubmodule`. -/
theorem polySubmodule_def (n d : ℕ) :
    polySubmodule n d =
      Submodule.span ℂ
        ((fun β (j : Fin n → ℤ) ↦ multiPow j β) '' (polyIdxFinset n d : Set (Fin n → ℕ))) := rfl

/-- Predicate characterizing lattice polynomials of total degree at most `d`. -/
@[expose] def IsPolyOfDeg {n : ℕ} (d : ℕ) (P : (Fin n → ℤ) → ℂ) : Prop :=
  P ∈ polySubmodule n d

/-- Characterization of `IsPolyOfDeg d P` via `polySubmodule n d`. -/
theorem isPolyOfDeg_def {n : ℕ} (d : ℕ) (P : (Fin n → ℤ) → ℂ) :
    IsPolyOfDeg d P ↔ P ∈ polySubmodule n d := Iff.rfl

/-- Every monomial `multiPow · β` with `∑ l, β l ≤ d` lies in `polySubmodule n d`. -/
theorem multiPow_mem_polySubmodule {n d : ℕ} {β : Fin n → ℕ} (hβ : ∑ l : Fin n, β l ≤ d) :
    (fun j : Fin n → ℤ ↦ multiPow j β) ∈ polySubmodule n d :=
  Submodule.subset_span ⟨β, mem_polyIdxFinset.mpr hβ, rfl⟩

/-- Characterization of `IsPolyOfDeg d P` as a finite linear combination over `polyIdxFinset n d`.
-/
theorem isPolyOfDeg_iff {n d : ℕ} {P : (Fin n → ℤ) → ℂ} :
    IsPolyOfDeg d P ↔
      ∃ c : (Fin n → ℕ) → ℂ, P = fun j ↦ ∑ β ∈ polyIdxFinset n d, c β * multiPow j β := by
  classical
  constructor
  · intro hP
    rw [isPolyOfDeg_def, polySubmodule_def] at hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨β, hβ, rfl⟩
      refine ⟨fun β' ↦ if β' = β then 1 else 0, ?_⟩
      ext j
      rw [Finset.sum_eq_single β (fun b _ hb ↦ by simp [hb]) (fun h ↦ False.elim (h hβ))]
      simp
    | zero => exact ⟨0, by ext j; simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨c₁, rfl⟩
      rcases ihy with ⟨c₂, rfl⟩
      refine ⟨c₁ + c₂, ?_⟩
      ext j
      simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    | smul r x _ ihx =>
      rcases ihx with ⟨c, rfl⟩
      refine ⟨fun β ↦ r * c β, ?_⟩
      ext j
      simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  · rintro ⟨c, rfl⟩
    have hsum : (fun j : Fin n → ℤ ↦ ∑ β ∈ polyIdxFinset n d, c β * multiPow j β) =
        ∑ β ∈ polyIdxFinset n d, c β • fun j : Fin n → ℤ ↦ multiPow j β := by
      ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [isPolyOfDeg_def, hsum]
    exact Submodule.sum_mem _ fun β hβ ↦
      Submodule.smul_mem _ (c β) (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp hβ))

/-- Monotonicity of `polySubmodule n d` with respect to the degree bound `d`. -/
theorem polySubmodule_mono {n : ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    polySubmodule n d₁ ≤ polySubmodule n d₂ := by
  refine Submodule.span_le.mpr ?_
  rintro P ⟨β, hβ, rfl⟩
  exact multiPow_mem_polySubmodule ((mem_polyIdxFinset.mp hβ).trans hd)

/-- Constant functions belong to `polySubmodule n d` for every degree `d`. -/
theorem const_mem_polySubmodule {n d : ℕ} (c : ℂ) :
    (fun _ : Fin n → ℤ ↦ c) ∈ polySubmodule n d := by
  have h0 : (fun j : Fin n → ℤ ↦ multiPow j 0) ∈ polySubmodule n d :=
    multiPow_mem_polySubmodule (by simp)
  have hsm := Submodule.smul_mem (polySubmodule n d) c h0
  convert hsm using 1
  ext j; simp

/-- Coordinate projections belong to `polySubmodule n d` whenever `d ≥ 1`. -/
theorem coord_mem_polySubmodule {n d : ℕ} (l : Fin n) (hd : 1 ≤ d) :
    (fun j : Fin n → ℤ ↦ (j l : ℂ)) ∈ polySubmodule n d := by
  have h1 : ∑ i : Fin n, Function.update (0 : Fin n → ℕ) l 1 i = 1 := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hi; simp [hi]
    · intro hl; exact False.elim (hl (Finset.mem_univ l))
  have hm := multiPow_mem_polySubmodule (n := n) (d := d)
    (β := Function.update 0 l 1) (by omega)
  simpa using hm

/-- Graded multiplication: products of degree `d₁` and `d₂` polynomials have degree `≤ d`. -/
theorem mul_mem_polySubmodule {n d₁ d₂ d : ℕ} (hd : d₁ + d₂ ≤ d)
    {P₁ P₂ : (Fin n → ℤ) → ℂ} (h₁ : P₁ ∈ polySubmodule n d₁) (h₂ : P₂ ∈ polySubmodule n d₂) :
    P₁ * P₂ ∈ polySubmodule n d := by
  obtain ⟨c₁, rfl⟩ := isPolyOfDeg_iff.mp h₁
  obtain ⟨c₂, rfl⟩ := isPolyOfDeg_iff.mp h₂
  have hprod :
      ((fun j : Fin n → ℤ ↦ ∑ β₁ ∈ polyIdxFinset n d₁, c₁ β₁ * multiPow j β₁) *
          (fun j : Fin n → ℤ ↦ ∑ β₂ ∈ polyIdxFinset n d₂, c₂ β₂ * multiPow j β₂)) =
        fun j ↦ ∑ β₁ ∈ polyIdxFinset n d₁, ∑ β₂ ∈ polyIdxFinset n d₂,
          (c₁ β₁ * c₂ β₂) • multiPow j (β₁ + β₂) := by
    ext j
    simp only [Pi.mul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
    rw [multiPow_add_exp]
    ring
  rw [hprod]
  have hsum :
      (fun j : Fin n → ℤ ↦ ∑ β₁ ∈ polyIdxFinset n d₁, ∑ β₂ ∈ polyIdxFinset n d₂,
        (c₁ β₁ * c₂ β₂) • multiPow j (β₁ + β₂)) =
      ∑ β₁ ∈ polyIdxFinset n d₁, ∑ β₂ ∈ polyIdxFinset n d₂,
        (c₁ β₁ * c₂ β₂) • fun j : Fin n → ℤ ↦ multiPow j (β₁ + β₂) := by
    ext j; simp [Finset.sum_apply, Pi.smul_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun β₁ hβ₁ ↦ Submodule.sum_mem _ fun β₂ hβ₂ ↦ ?_
  refine Submodule.smul_mem _ _ (multiPow_mem_polySubmodule ?_)
  rw [mem_polyIdxFinset] at hβ₁ hβ₂
  calc
    ∑ l : Fin n, (β₁ + β₂) l = (∑ l, β₁ l) + (∑ l, β₂ l) := by simp [Finset.sum_add_distrib]
    _ ≤ d₁ + d₂ := Nat.add_le_add hβ₁ hβ₂
    _ ≤ d := hd

/-- `polySubmodule n d` is closed under lattice translations `P (· + v)`. -/
theorem translate_mem_polySubmodule {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n d) (v : Fin n → ℤ) :
    (fun j ↦ P (j + v)) ∈ polySubmodule n d := by
  induction hP using Submodule.span_induction with
  | mem P hmem =>
    rcases hmem with ⟨β, hβ, rfl⟩
    have hdeg : ∑ l : Fin n, β l ≤ d := mem_polyIdxFinset.mp hβ
    have hmul : (fun j : Fin n → ℤ ↦ multiPow (j + v) β) =
        fun j ↦ ∏ l : Fin n, ((j l : ℂ) + (v l : ℂ)) ^ β l := by
      ext j; simp [multiPow_def]
    rw [hmul]
    suffices h : ∀ s : Finset (Fin n),
        (fun j : Fin n → ℤ ↦ ∏ l ∈ s, ((j l : ℂ) + (v l : ℂ)) ^ β l) ∈
          polySubmodule n (∑ l ∈ s, β l) from
      polySubmodule_mono hdeg (h Finset.univ)
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact const_mem_polySubmodule 1
    | @insert l s hl ih =>
      simp_rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have hfac : (fun j : Fin n → ℤ ↦ ((j l : ℂ) + (v l : ℂ)) ^ β l) ∈
          polySubmodule n (β l) := by
        have hlin : (fun j : Fin n → ℤ ↦ (j l : ℂ) + (v l : ℂ)) ∈ polySubmodule n 1 :=
          Submodule.add_mem _ (coord_mem_polySubmodule l le_rfl) (const_mem_polySubmodule _)
        clear hl ih hdeg hmul
        induction (β l) with
        | zero => simpa using const_mem_polySubmodule (1 : ℂ)
        | succ k ihk =>
          have heq : (fun j : Fin n → ℤ ↦ ((j l : ℂ) + (v l : ℂ)) ^ (k + 1)) =
              (fun j ↦ ((j l : ℂ) + (v l : ℂ)) ^ k) * (fun j ↦ (j l : ℂ) + (v l : ℂ)) := by
            ext j; simp [pow_succ]
          rw [heq]
          exact mul_mem_polySubmodule le_rfl ihk hlin
      exact mul_mem_polySubmodule le_rfl hfac ih
  | zero => exact Submodule.zero_mem (polySubmodule n d)
  | add x y _ _ hx hy => exact Submodule.add_mem (polySubmodule n d) hx hy
  | smul c x _ hx => exact Submodule.smul_mem (polySubmodule n d) c hx

end PolynomialSubmodule

end PaperLib.BozaCarroDiscreteHardy
