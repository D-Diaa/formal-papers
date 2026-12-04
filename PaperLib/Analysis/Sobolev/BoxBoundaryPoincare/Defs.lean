/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Discrete Lattice Operators, Finite $L^p$ Norms, and Box Geometry

This module provides the foundational definitions and structural API for discrete harmonic
analysis on the $d$-dimensional integer lattice $\mathbb{Z}^d$ (`Fin d → ℤ`):

* oriented nearest-neighbor edges (`IsLatticeEdge`) and characterization via single-coordinate
  shifts (`isLatticeEdge_iff_exists`),
* forward/backward coordinate differences (`fwdDiff`, `bwdDiff`), edge gradients (`edgeDiff`),
  and the discrete Laplacian (`discreteLaplacian`) over an arbitrary ring `𝕜`,
* finite discrete $L^p$ and $L^\infty$ norms (`finLpNorm`, `finLinfNorm`) with homogeneity,
  Minkowski triangle inequality, monotonicity, and the bridge `finLpNorm_eq_eLpNorm` to
  `MeasureTheory.eLpNorm` with counting measure,
* discrete boxes `boxVerts`, interiors `boxInterior`, boundaries `boxBoundary`, faces `boxFace`,
  tangential edges `boxTanEdges`, inward normal edges `boxNormEdges`, and full edges `boxEdges`,
  together with cardinality and non-emptiness results.

## Main definitions

* `PaperLib.DiscreteBox.IsLatticeEdge`
* `PaperLib.DiscreteBox.fwdDiff`, `PaperLib.DiscreteBox.bwdDiff`,
  `PaperLib.DiscreteBox.edgeDiff`, `PaperLib.DiscreteBox.discreteLaplacian`
* `PaperLib.DiscreteBox.finLpNorm`, `PaperLib.DiscreteBox.finLinfNorm`
* `PaperLib.DiscreteBox.boxVerts`, `PaperLib.DiscreteBox.boxInterior`,
  `PaperLib.DiscreteBox.boxBoundary`, `PaperLib.DiscreteBox.boxFace`,
  `PaperLib.DiscreteBox.boxTanEdges`, `PaperLib.DiscreteBox.boxNormEdges`,
  `PaperLib.DiscreteBox.boxEdges`

## Main results

* `PaperLib.DiscreteBox.isLatticeEdge_iff_exists`
* `PaperLib.DiscreteBox.discreteLaplacian_eq_sum_fwdDiff_sub_bwdDiff`
* `PaperLib.DiscreteBox.finLpNorm_add_le`, `PaperLib.DiscreteBox.finLpNorm_sum_le`,
  `PaperLib.DiscreteBox.finLpNorm_eq_eLpNorm`
* `PaperLib.DiscreteBox.card_boxVerts`, `PaperLib.DiscreteBox.card_boxInterior`,
  `PaperLib.DiscreteBox.card_boxBoundary`, `PaperLib.DiscreteBox.card_boxFace`

## References

* Richard J. Duffin, *Discrete potential theory*, Duke Mathematical Journal (1953),
  DOI `10.1215/s0012-7094-53-02023-7`.
* Bogdan Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics
  (2018), DOI `10.4171/188`.
-/

public section

open scoped BigOperators NNReal ENNReal

namespace PaperLib.DiscreteBox

/-! ### Nearest-neighbor edges and difference operators -/

section LatticeOps

variable {d : ℕ}

/-- Two lattice points `x, y : Fin d → ℤ` form an oriented nearest-neighbor edge if their
$\ell^1$-distance equals `1`. -/
@[expose] def IsLatticeEdge (x y : Fin d → ℤ) : Prop :=
  ∑ i : Fin d, |x i - y i| = 1

lemma isLatticeEdge_def (x y : Fin d → ℤ) :
    IsLatticeEdge x y ↔ ∑ i : Fin d, |x i - y i| = 1 :=
  Iff.rfl

/-- Decidability of the nearest-neighbor lattice edge relation. -/
instance instDecidableIsLatticeEdge (x y : Fin d → ℤ) : Decidable (IsLatticeEdge x y) :=
  inferInstanceAs (Decidable (∑ i : Fin d, |x i - y i| = 1))

lemma isLatticeEdge_symm {x y : Fin d → ℤ} (h : IsLatticeEdge x y) : IsLatticeEdge y x := by
  rw [isLatticeEdge_def] at h ⊢
  convert h using 2 with i
  exact abs_sub_comm (y i) (x i)

lemma isLatticeEdge_symm_iff (x y : Fin d → ℤ) : IsLatticeEdge x y ↔ IsLatticeEdge y x :=
  ⟨isLatticeEdge_symm, isLatticeEdge_symm⟩

@[simp]
lemma not_isLatticeEdge_self (x : Fin d → ℤ) : ¬ IsLatticeEdge x x := by
  simp [isLatticeEdge_def]

lemma isLatticeEdge_ne {x y : Fin d → ℤ} (h : IsLatticeEdge x y) : x ≠ y := by
  rintro rfl
  exact not_isLatticeEdge_self x h

@[simp]
lemma isLatticeEdge_add_single (x : Fin d → ℤ) (i : Fin d) :
    IsLatticeEdge x (x + Pi.single i (1 : ℤ)) := by
  rw [isLatticeEdge_def]
  have hterm : ∀ j : Fin d,
      |x j - (x j + (Pi.single i (1 : ℤ) : Fin d → ℤ) j)| = if j = i then 1 else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [Pi.add_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp]
lemma isLatticeEdge_sub_single (x : Fin d → ℤ) (i : Fin d) :
    IsLatticeEdge x (x - Pi.single i (1 : ℤ)) := by
  rw [isLatticeEdge_def]
  have hterm : ∀ j : Fin d,
      |x j - (x j - (Pi.single i (1 : ℤ) : Fin d → ℤ) j)| = if j = i then 1 else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [Pi.sub_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The `2 * d` signed unit shifts `(i, b) ↦ x ± e_i` from a lattice point `x` are pairwise
distinct. -/
lemma lattice_neighbor_injective (x : Fin d → ℤ) :
    Function.Injective fun p : Fin d × Bool ↦
      if p.2 then x + Pi.single p.1 (1 : ℤ) else x - Pi.single p.1 (1 : ℤ) := by
  rintro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
  have hval := congr_fun heq i
  cases b₁ <;> cases b₂ <;> by_cases hij : i = j
  · subst hij; rfl
  · simp [Pi.single_eq_of_ne hij] at hval
  · subst hij; simp at hval; omega
  · simp [Pi.single_eq_of_ne hij] at hval
  · subst hij; simp at hval; omega
  · simp [Pi.single_eq_of_ne hij] at hval
  · subst hij; rfl
  · simp [Pi.single_eq_of_ne hij] at hval

/-- Nearest-neighbor edges on `Fin d → ℤ` are precisely single-coordinate shifts by `± 1`. -/
theorem isLatticeEdge_iff_exists (x y : Fin d → ℤ) :
    IsLatticeEdge x y ↔
      ∃ i : Fin d, y = x + Pi.single i (1 : ℤ) ∨ y = x - Pi.single i (1 : ℤ) := by
  constructor
  · intro h
    rw [isLatticeEdge_def] at h
    have hex : ∃ i : Fin d, |x i - y i| ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : (∑ i : Fin d, |x i - y i|) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨i, hi⟩ := hex
    have hsplit :=
      Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ |x j - y j|) (Finset.mem_univ i)
    have hge1 : 1 ≤ |x i - y i| := by
      have hpos : 0 < |x i - y i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi)
      omega
    have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have habs_eq : |x i - y i| = 1 := by linarith
    have hrest_zero : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by linarith
    have hother : ∀ j : Fin d, j ≠ i → y j = x j := by
      intro j hji
      have hj : |x j - y j| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (x k - y k)).mp hrest_zero j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have := abs_eq_zero.mp hj
      omega
    have hcases : x i - y i = 1 ∨ x i - y i = -1 :=
      (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs_eq
    refine ⟨i, ?_⟩
    rcases hcases with h1 | h2
    · right
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Pi.single_eq_of_ne hji, hother j hji]
    · left
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [Pi.single_eq_of_ne hji, hother j hji]
  · rintro ⟨i, rfl | rfl⟩
    · exact isLatticeEdge_add_single x i
    · exact isLatticeEdge_sub_single x i

/-- Forward difference operator in coordinate `i`: `u (x + e_i) - u x`. -/
@[expose] def fwdDiff {𝕜 : Type*} [Sub 𝕜] (i : Fin d) (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    𝕜 :=
  u (x + Pi.single i (1 : ℤ)) - u x

lemma fwdDiff_def {𝕜 : Type*} [Sub 𝕜] (i : Fin d) (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    fwdDiff i u x = u (x + Pi.single i (1 : ℤ)) - u x :=
  rfl

/-- Backward difference operator in coordinate `i`: `u x - u (x - e_i)`. -/
@[expose] def bwdDiff {𝕜 : Type*} [Sub 𝕜] (i : Fin d) (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    𝕜 :=
  u x - u (x - Pi.single i (1 : ℤ))

lemma bwdDiff_def {𝕜 : Type*} [Sub 𝕜] (i : Fin d) (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    bwdDiff i u x = u x - u (x - Pi.single i (1 : ℤ)) :=
  rfl

/-- Oriented edge gradient `u e.2 - u e.1`. -/
@[expose] def edgeDiff {𝕜 : Type*} [Sub 𝕜] (u : (Fin d → ℤ) → 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) : 𝕜 :=
  u e.2 - u e.1

lemma edgeDiff_def {𝕜 : Type*} [Sub 𝕜] (u : (Fin d → ℤ) → 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff u e = u e.2 - u e.1 :=
  rfl

@[simp]
lemma edgeDiff_pair {𝕜 : Type*} [Sub 𝕜] (u : (Fin d → ℤ) → 𝕜) (x y : Fin d → ℤ) :
    edgeDiff u (x, y) = u y - u x :=
  rfl

@[simp]
lemma edgeDiff_swap {𝕜 : Type*} [AddCommGroup 𝕜] (u : (Fin d → ℤ) → 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff u e.swap = -edgeDiff u e := by
  simp [edgeDiff_def, neg_sub]

@[simp]
lemma edgeDiff_const {𝕜 : Type*} [AddCommGroup 𝕜] (c : 𝕜) (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (fun _ ↦ c) e = 0 := by
  simp [edgeDiff_def]

@[simp]
lemma edgeDiff_add_const {𝕜 : Type*} [AddCommGroup 𝕜] (u : (Fin d → ℤ) → 𝕜) (c : 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (fun x ↦ u x + c) e = edgeDiff u e := by
  simp [edgeDiff_def]

@[simp]
lemma edgeDiff_sub_const {𝕜 : Type*} [AddCommGroup 𝕜] (u : (Fin d → ℤ) → 𝕜) (c : 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (fun x ↦ u x - c) e = edgeDiff u e := by
  simp [edgeDiff_def]

lemma edgeDiff_add {𝕜 : Type*} [AddCommGroup 𝕜] (u v : (Fin d → ℤ) → 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (u + v) e = edgeDiff u e + edgeDiff v e := by
  simp [edgeDiff_def, add_sub_add_comm]

lemma edgeDiff_sub {𝕜 : Type*} [AddCommGroup 𝕜] (u v : (Fin d → ℤ) → 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (u - v) e = edgeDiff u e - edgeDiff v e := by
  simp [edgeDiff_def, sub_sub_sub_comm]

lemma edgeDiff_neg {𝕜 : Type*} [AddCommGroup 𝕜] (u : (Fin d → ℤ) → 𝕜)
    (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (-u) e = -edgeDiff u e := by
  simp [edgeDiff_def, sub_eq_add_neg, add_comm]

lemma edgeDiff_smul {R 𝕜 : Type*} [AddCommGroup 𝕜] [DistribSMul R 𝕜] (c : R)
    (u : (Fin d → ℤ) → 𝕜) (e : (Fin d → ℤ) × (Fin d → ℤ)) :
    edgeDiff (c • u) e = c • edgeDiff u e := by
  simp [edgeDiff_def, smul_sub]

/-- The unnormalized discrete Laplacian on `Fin d → ℤ` over an arbitrary ring `𝕜`:
`(Δ u)(x) = (∑ i, (u (x + e_i) + u (x - e_i))) - 2 * d * u x`. -/
@[expose] def discreteLaplacian {𝕜 : Type*} [Ring 𝕜] (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    𝕜 :=
  (∑ i : Fin d, (u (x + Pi.single i (1 : ℤ)) + u (x - Pi.single i (1 : ℤ)))) -
    2 * (d : 𝕜) * u x

lemma discreteLaplacian_def {𝕜 : Type*} [Ring 𝕜] (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian u x =
      (∑ i : Fin d, (u (x + Pi.single i (1 : ℤ)) + u (x - Pi.single i (1 : ℤ)))) -
        2 * (d : 𝕜) * u x :=
  rfl

/-- The discrete Laplacian equals the sum of second coordinate differences
`fwdDiff i u x - bwdDiff i u x`. -/
lemma discreteLaplacian_eq_sum_fwdDiff_sub_bwdDiff {𝕜 : Type*} [Ring 𝕜]
    (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian u x = ∑ i : Fin d, (fwdDiff i u x - bwdDiff i u x) := by
  rw [discreteLaplacian_def]
  have h1 : ∑ i : Fin d, (fwdDiff i u x - bwdDiff i u x) =
      ∑ i : Fin d,
        ((u (x + Pi.single i (1 : ℤ)) + u (x - Pi.single i (1 : ℤ))) - (u x + u x)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fwdDiff_def, bwdDiff_def]
    abel
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h2 : d • (u x + u x) = 2 * (d : 𝕜) * u x := by
    rw [nsmul_eq_mul, ← two_mul, mul_assoc, ← mul_assoc (d : 𝕜) 2 (u x), Nat.cast_comm, mul_assoc]
  rw [h2]

lemma discreteLaplacian_eq_sum_sub {𝕜 : Type*} [Ring 𝕜] (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian u x =
      ∑ i : Fin d,
        ((u (x + Pi.single i (1 : ℤ)) - u x) + (u (x - Pi.single i (1 : ℤ)) - u x)) := by
  rw [discreteLaplacian_eq_sum_fwdDiff_sub_bwdDiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [fwdDiff_def, bwdDiff_def]
  abel

@[simp]
lemma discreteLaplacian_zero {𝕜 : Type*} [Ring 𝕜] (x : Fin d → ℤ) :
    discreteLaplacian (0 : (Fin d → ℤ) → 𝕜) x = 0 := by
  simp [discreteLaplacian_def]

@[simp]
lemma discreteLaplacian_const {𝕜 : Type*} [Ring 𝕜] (c : 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian (fun _ ↦ c) x = 0 := by
  simp [discreteLaplacian_eq_sum_sub]

lemma discreteLaplacian_add {𝕜 : Type*} [Ring 𝕜] (u v : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian (u + v) x = discreteLaplacian u x + discreteLaplacian v x := by
  simp only [discreteLaplacian_eq_sum_sub, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by abel

lemma discreteLaplacian_sub {𝕜 : Type*} [Ring 𝕜] (u v : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian (u - v) x = discreteLaplacian u x - discreteLaplacian v x := by
  simp only [discreteLaplacian_eq_sum_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by abel

lemma discreteLaplacian_neg {𝕜 : Type*} [Ring 𝕜] (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian (-u) x = -discreteLaplacian u x := by
  simp only [discreteLaplacian_eq_sum_sub, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by abel

lemma discreteLaplacian_smul {R 𝕜 : Type*} [Ring 𝕜] [Semiring R] [Module R 𝕜]
    (c : R) (u : (Fin d → ℤ) → 𝕜) (x : Fin d → ℤ) :
    discreteLaplacian (c • u) x = c • discreteLaplacian u x := by
  simp only [discreteLaplacian_eq_sum_sub, Pi.smul_apply, Finset.smul_sum, smul_add, smul_sub]

lemma discreteLaplacian_congr {𝕜 : Type*} [Ring 𝕜] {u v : (Fin d → ℤ) → 𝕜} {x : Fin d → ℤ}
    (hx : u x = v x)
    (hplus : ∀ i : Fin d, u (x + Pi.single i (1 : ℤ)) = v (x + Pi.single i (1 : ℤ)))
    (hminus : ∀ i : Fin d, u (x - Pi.single i (1 : ℤ)) = v (x - Pi.single i (1 : ℤ))) :
    discreteLaplacian u x = discreteLaplacian v x := by
  simp only [discreteLaplacian_def, hx]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hplus i, hminus i]

end LatticeOps

/-! ### Finite discrete $L^p$ and $L^\infty$ norms -/

section FinLpNorm

variable {α E : Type*} [NormedAddCommGroup E]

/-- Finite discrete $L^p$ norm of `f : α → E` over a finite set `s : Finset α`:
`(∑ x ∈ s, ‖f x‖ ^ p) ^ (1 / p)`. Meaningful for `0 < p` (at `p ≤ 0`, `Real.rpow` totalizes). -/
@[expose] noncomputable def finLpNorm (s : Finset α) (p : ℝ) (f : α → E) : ℝ :=
  (∑ x ∈ s, ‖f x‖ ^ p) ^ (1 / p)

lemma finLpNorm_def (s : Finset α) (p : ℝ) (f : α → E) :
    finLpNorm s p f = (∑ x ∈ s, ‖f x‖ ^ p) ^ (1 / p) :=
  rfl

/-- Finite discrete $L^\infty$ norm of `f : α → E` over `s : Finset α`, valued at `0` on `∅`. -/
@[expose] noncomputable def finLinfNorm (s : Finset α) (f : α → E) : ℝ :=
  ((s.sup fun x ↦ ‖f x‖₊ : ℝ≥0) : ℝ)

lemma finLinfNorm_def (s : Finset α) (f : α → E) :
    finLinfNorm s f = ((s.sup fun x ↦ ‖f x‖₊ : ℝ≥0) : ℝ) :=
  rfl

@[simp]
lemma finLpNorm_nonneg (s : Finset α) (p : ℝ) (f : α → E) : 0 ≤ finLpNorm s p f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

lemma finLpNorm_rpow_eq {s : Finset α} {p : ℝ} (hp : 0 < p) (f : α → E) :
    finLpNorm s p f ^ p = ∑ x ∈ s, ‖f x‖ ^ p := by
  have hsum : 0 ≤ ∑ x ∈ s, ‖f x‖ ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [finLpNorm_def, ← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]

@[simp]
lemma finLpNorm_empty {p : ℝ} (hp : 0 < p) (f : α → E) : finLpNorm (∅ : Finset α) p f = 0 := by
  rw [finLpNorm_def, Finset.sum_empty, Real.zero_rpow (one_div_pos.mpr hp).ne']

@[simp]
lemma finLpNorm_zero (s : Finset α) {p : ℝ} (hp : 0 < p) :
    finLpNorm s p (0 : α → E) = 0 := by
  rw [finLpNorm_def]
  simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_pos.mpr hp).ne'

lemma finLpNorm_congr {s : Finset α} {p : ℝ} {f g : α → E} (h : ∀ x ∈ s, f x = g x) :
    finLpNorm s p f = finLpNorm s p g := by
  simp only [finLpNorm_def]
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

lemma finLpNorm_congr_norm {s : Finset α} {p : ℝ} {f g : α → E} (h : ∀ x ∈ s, ‖f x‖ = ‖g x‖) :
    finLpNorm s p f = finLpNorm s p g := by
  simp only [finLpNorm_def]
  congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

@[simp]
lemma finLpNorm_neg (s : Finset α) (p : ℝ) (f : α → E) :
    finLpNorm s p (-f) = finLpNorm s p f :=
  finLpNorm_congr_norm fun x _ ↦ norm_neg (f x)

lemma finLpNorm_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (s : Finset α) {p : ℝ} (hp : 0 < p) (c : 𝕜) (f : α → E) :
    finLpNorm s p (c • f) = ‖c‖ * finLpNorm s p f := by
  rw [finLpNorm_def, finLpNorm_def]
  have hsum : (∑ x ∈ s, ‖(c • f) x‖ ^ p) = ‖c‖ ^ p * ∑ x ∈ s, ‖f x‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg (f x))]
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

lemma finLpNorm_eq_zero_iff {s : Finset α} {p : ℝ} (hp : 0 < p) (f : α → E) :
    finLpNorm s p f = 0 ↔ ∀ x ∈ s, f x = 0 := by
  constructor
  · intro h x hx
    have hpow : ∑ y ∈ s, ‖f y‖ ^ p = 0 := by
      rw [← finLpNorm_rpow_eq hp f, h, Real.zero_rpow hp.ne']
    have hx0 : ‖f x‖ ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _).mp hpow x hx
    by_contra hne
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hx0
  · intro h
    rw [finLpNorm_congr (g := (0 : α → E)) h, finLpNorm_zero s hp]

lemma finLpNorm_mono {s t : Finset α} (hst : s ⊆ t) {p : ℝ} (hp : 0 < p) (f : α → E) :
    finLpNorm s p f ≤ finLpNorm t p f := by
  rw [finLpNorm_def, finLpNorm_def]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (one_div_nonneg.mpr hp.le)

lemma finLpNorm_mono_fun {s : Finset α} {p : ℝ} (hp : 0 < p) {f g : α → E}
    (h : ∀ x ∈ s, ‖f x‖ ≤ ‖g x‖) :
    finLpNorm s p f ≤ finLpNorm s p g := by
  rw [finLpNorm_def, finLpNorm_def]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun x hx ↦ Real.rpow_le_rpow (norm_nonneg _) (h x hx) hp.le)
    (one_div_nonneg.mpr hp.le)

/-- Minkowski's triangle inequality for `finLpNorm` when `1 ≤ p`. -/
lemma finLpNorm_add_le (s : Finset α) {p : ℝ} (hp : 1 ≤ p) (f g : α → E) :
    finLpNorm s p (f + g) ≤ finLpNorm s p f + finLpNorm s p g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc
    finLpNorm s p (f + g)
      = (∑ x ∈ s, ‖f x + g x‖ ^ p) ^ (1 / p) := rfl
    _ ≤ (∑ x ∈ s, (‖f x‖ + ‖g x‖) ^ p) ^ (1 / p) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun _ _ ↦ Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le)
          (one_div_nonneg.mpr hp0.le)
    _ ≤ (∑ x ∈ s, ‖f x‖ ^ p) ^ (1 / p) + (∑ x ∈ s, ‖g x‖ ^ p) ^ (1 / p) :=
        Real.Lp_add_le_of_nonneg (s := s) (f := fun x ↦ ‖f x‖) (g := fun x ↦ ‖g x‖) hp
          (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)

/-- Triangle inequality for finite sums in `finLpNorm` when `1 ≤ p`. -/
lemma finLpNorm_sum_le {ι : Type*} (s : Finset α) {p : ℝ} (hp : 1 ≤ p)
    (t : Finset ι) (f : ι → α → E) :
    finLpNorm s p (fun x ↦ ∑ i ∈ t, f i x) ≤ ∑ i ∈ t, finLpNorm s p (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : finLpNorm s p (fun x ↦ ∑ i ∈ (∅ : Finset ι), f i x) = finLpNorm s p (0 : α → E) :=
      finLpNorm_congr fun _ _ ↦ by simp
    rw [this, finLpNorm_zero s (zero_lt_one.trans_le hp)]
  | insert a t ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (finLpNorm_add_le s hp _ _).trans (add_le_add le_rfl ih)

lemma finLpNorm_union_rpow_le [DecidableEq α] (s t : Finset α) {p : ℝ} (hp : 0 < p) (f : α → E) :
    finLpNorm (s ∪ t) p f ^ p ≤ finLpNorm s p f ^ p + finLpNorm t p f ^ p := by
  rw [finLpNorm_rpow_eq hp, finLpNorm_rpow_eq hp, finLpNorm_rpow_eq hp]
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun x ↦ ‖f x‖ ^ p)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, ‖f x‖ ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  linarith

lemma finLpNorm_union_le [DecidableEq α] (s t : Finset α) {p : ℝ} (hp : 1 ≤ p) (f : α → E) :
    finLpNorm (s ∪ t) p f ≤ finLpNorm s p f + finLpNorm t p f := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha : 0 ≤ finLpNorm s p f := finLpNorm_nonneg s p f
  have hb : 0 ≤ finLpNorm t p f := finLpNorm_nonneg t p f
  have h1 : finLpNorm (s ∪ t) p f ^ p ≤ (finLpNorm s p f + finLpNorm t p f) ^ p :=
    (finLpNorm_union_rpow_le s t hp0 f).trans (Real.add_rpow_le_rpow_add ha hb hp)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (finLpNorm_nonneg _ _ _) p) h1
    (one_div_nonneg.mpr hp0.le)
  rwa [← Real.rpow_mul (finLpNorm_nonneg _ _ _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul (add_nonneg ha hb), mul_one_div_cancel hp0.ne', Real.rpow_one] at h2

lemma finLpNorm_const (s : Finset α) {p : ℝ} (hp : 0 < p) (c : E) :
    finLpNorm s p (fun _ ↦ c) = (s.card : ℝ) ^ (1 / p) * ‖c‖ := by
  rw [finLpNorm_def, Finset.sum_const, nsmul_eq_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg c) p),
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Bridge between `finLpNorm` and Mathlib's `MeasureTheory.eLpNorm` with the counting measure. -/
theorem finLpNorm_eq_eLpNorm [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (s : Finset α) {p : ℝ} (hp : 0 < p) (f : α → E) :
    ENNReal.ofReal (finLpNorm s p f) =
      MeasureTheory.eLpNorm ((s : Set α).indicator f)
        (ENNReal.ofReal p) MeasureTheory.Measure.count := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [MeasureTheory.eLpNorm_count_eq_tsum hp0 hp_top, ENNReal.toReal_ofReal hp.le, finLpNorm_def]
  have htsum : (∑' x : α, ‖(s : Set α).indicator f x‖ₑ ^ p) =
      ∑ x ∈ s, ‖f x‖ₑ ^ p := by
    rw [tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp]
  have hsum_nonneg : 0 ≤ ∑ x ∈ s, ‖f x‖ ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [htsum, ← ENNReal.ofReal_rpow_of_nonneg hsum_nonneg (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

@[simp]
lemma finLinfNorm_nonneg (s : Finset α) (f : α → E) : 0 ≤ finLinfNorm s f :=
  NNReal.coe_nonneg _

@[simp]
lemma finLinfNorm_empty (f : α → E) : finLinfNorm (∅ : Finset α) f = 0 := by
  simp [finLinfNorm_def]

lemma norm_le_finLinfNorm {s : Finset α} {x : α} (hx : x ∈ s) (f : α → E) :
    ‖f x‖ ≤ finLinfNorm s f := by
  rw [finLinfNorm_def]
  exact_mod_cast Finset.le_sup (f := fun y ↦ ‖f y‖₊) hx

lemma finLinfNorm_le_iff {s : Finset α} {f : α → E} {c : ℝ} (hc : 0 ≤ c) :
    finLinfNorm s f ≤ c ↔ ∀ x ∈ s, ‖f x‖ ≤ c := by
  rw [finLinfNorm_def]
  constructor
  · intro h x hx
    exact (norm_le_finLinfNorm hx f).trans h
  · intro h
    lift c to ℝ≥0 using hc
    exact_mod_cast Finset.sup_le fun x hx ↦ by exact_mod_cast h x hx

lemma finLpNorm_le_finLinfNorm (s : Finset α) {p : ℝ} (hp : 0 < p) (f : α → E) :
    finLpNorm s p f ≤ (s.card : ℝ) ^ (1 / p) * finLinfNorm s f := by
  calc
    finLpNorm s p f
      ≤ finLpNorm s p (fun _ ↦ finLinfNorm s f) := by
        rw [finLpNorm_def, finLpNorm_def]
        refine Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun x hx ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
          (one_div_nonneg.mpr hp.le)
        rw [Real.norm_of_nonneg (finLinfNorm_nonneg s f)]
        exact norm_le_finLinfNorm hx f
    _ = (s.card : ℝ) ^ (1 / p) * finLinfNorm s f := by
        rw [finLpNorm_const s hp, Real.norm_of_nonneg (finLinfNorm_nonneg s f)]

end FinLpNorm

/-! ### Discrete box geometry -/

section BoxGeometry

/-- Vertices of the discrete box `{0, ..., N}^d ⊆ ℤ^d`. -/
@[expose] def boxVerts (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ)

/-- Interior vertices `{1, ..., N - 1}^d ⊆ ℤ^d` of the discrete box. -/
@[expose] def boxInterior (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) ((N : ℤ) - 1)

/-- Boundary vertices of the discrete box: `boxVerts d N \ boxInterior d N`. -/
@[expose] def boxBoundary (d N : ℕ) : Finset (Fin d → ℤ) :=
  boxVerts d N \ boxInterior d N

/-- The `(i, top)`-face of the discrete box: vertices with `x i = N` if `top`, or `x i = 0` if
`!top`. -/
@[expose] def boxFace (d N : ℕ) (i : Fin d) (top : Bool) : Finset (Fin d → ℤ) :=
  (boxVerts d N).filter fun x ↦ x i = if top then (N : ℤ) else 0

/-- Tangential oriented boundary edges: nearest-neighbor edges with both endpoints in
`boxBoundary d N`. -/
@[expose] def boxTanEdges (d N : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (boxBoundary d N ×ˢ boxBoundary d N).filter fun e ↦ IsLatticeEdge e.1 e.2

/-- Inward normal oriented edges: nearest-neighbor edges from `boxBoundary d N` into
`boxInterior d N`. -/
@[expose] def boxNormEdges (d N : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (boxBoundary d N ×ˢ boxInterior d N).filter fun e ↦ IsLatticeEdge e.1 e.2

/-- All oriented nearest-neighbor edges inside `boxVerts d N`. -/
@[expose] def boxEdges (d N : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (boxVerts d N ×ˢ boxVerts d N).filter fun e ↦ IsLatticeEdge e.1 e.2

lemma boxVerts_def (d N : ℕ) :
    boxVerts d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ) := rfl

lemma boxInterior_def (d N : ℕ) :
    boxInterior d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (1 : ℤ) ((N : ℤ) - 1) := rfl

lemma boxBoundary_def (d N : ℕ) :
    boxBoundary d N = boxVerts d N \ boxInterior d N := rfl

lemma boxFace_def (d N : ℕ) (i : Fin d) (top : Bool) :
    boxFace d N i top = (boxVerts d N).filter fun x ↦ x i = if top then (N : ℤ) else 0 := rfl

lemma boxTanEdges_def (d N : ℕ) :
    boxTanEdges d N =
      (boxBoundary d N ×ˢ boxBoundary d N).filter fun e ↦ IsLatticeEdge e.1 e.2 := rfl

lemma boxNormEdges_def (d N : ℕ) :
    boxNormEdges d N =
      (boxBoundary d N ×ˢ boxInterior d N).filter fun e ↦ IsLatticeEdge e.1 e.2 := rfl

lemma boxEdges_def (d N : ℕ) :
    boxEdges d N = (boxVerts d N ×ˢ boxVerts d N).filter fun e ↦ IsLatticeEdge e.1 e.2 := rfl

@[simp]
lemma mem_boxVerts {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ boxVerts d N ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ (N : ℤ) := by
  simp [boxVerts_def]

@[simp]
lemma mem_boxInterior {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ boxInterior d N ↔ ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (N : ℤ) - 1 := by
  simp [boxInterior_def]

lemma boxInterior_subset_boxVerts (d N : ℕ) : boxInterior d N ⊆ boxVerts d N := fun _ hx ↦
  mem_boxVerts.mpr fun i ↦ by have := (mem_boxInterior.mp hx) i; omega

lemma boxBoundary_subset_boxVerts (d N : ℕ) : boxBoundary d N ⊆ boxVerts d N :=
  Finset.sdiff_subset

lemma disjoint_boxBoundary_boxInterior (d N : ℕ) :
    Disjoint (boxBoundary d N) (boxInterior d N) :=
  Finset.sdiff_disjoint

lemma boxBoundary_union_boxInterior (d N : ℕ) :
    boxBoundary d N ∪ boxInterior d N = boxVerts d N :=
  Finset.sdiff_union_of_subset (boxInterior_subset_boxVerts d N)

@[simp]
lemma mem_boxBoundary {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ boxBoundary d N ↔
      x ∈ boxVerts d N ∧ ∃ i : Fin d, x i = 0 ∨ x i = (N : ℤ) := by
  rw [boxBoundary_def, Finset.mem_sdiff, mem_boxInterior]
  constructor
  · rintro ⟨hx, hni⟩
    refine ⟨hx, ?_⟩
    push Not at hni
    obtain ⟨i, hi⟩ := hni
    obtain ⟨h0, hN⟩ := (mem_boxVerts.mp hx) i
    refine ⟨i, ?_⟩
    by_cases h1 : 1 ≤ x i
    · right; have := hi h1; omega
    · left; omega
  · rintro ⟨hx, ⟨i, hi⟩⟩
    exact ⟨hx, fun hall ↦ by obtain ⟨h1, h2⟩ := hall i; omega⟩

@[simp]
lemma mem_boxFace {d N : ℕ} {i : Fin d} {top : Bool} {x : Fin d → ℤ} :
    x ∈ boxFace d N i top ↔ x ∈ boxVerts d N ∧ x i = if top then (N : ℤ) else 0 := by
  simp [boxFace_def]

@[simp]
lemma mem_boxTanEdges {d N : ℕ} {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ boxTanEdges d N ↔
      e.1 ∈ boxBoundary d N ∧ e.2 ∈ boxBoundary d N ∧ IsLatticeEdge e.1 e.2 := by
  simp [boxTanEdges_def, and_assoc]

@[simp]
lemma mem_boxNormEdges {d N : ℕ} {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ boxNormEdges d N ↔
      e.1 ∈ boxBoundary d N ∧ e.2 ∈ boxInterior d N ∧ IsLatticeEdge e.1 e.2 := by
  simp [boxNormEdges_def, and_assoc]

@[simp]
lemma mem_boxEdges {d N : ℕ} {e : (Fin d → ℤ) × (Fin d → ℤ)} :
    e ∈ boxEdges d N ↔
      e.1 ∈ boxVerts d N ∧ e.2 ∈ boxVerts d N ∧ IsLatticeEdge e.1 e.2 := by
  simp [boxEdges_def, and_assoc]

lemma boxFace_subset_boxBoundary (d N : ℕ) (i : Fin d) (top : Bool) :
    boxFace d N i top ⊆ boxBoundary d N := by
  intro x hx
  rw [mem_boxFace] at hx
  refine mem_boxBoundary.mpr ⟨hx.1, i, ?_⟩
  cases top <;> simp_all

lemma boxBoundary_eq_biUnion_boxFace (d N : ℕ) :
    boxBoundary d N =
      Finset.univ.biUnion fun p : Fin d × Bool ↦ boxFace d N p.1 p.2 := by
  ext x
  simp only [mem_boxBoundary, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_boxFace,
    Prod.exists, Bool.exists_bool]
  constructor
  · rintro ⟨hx, i, h0 | hN⟩
    · exact ⟨i, Or.inl ⟨hx, by simpa using h0⟩⟩
    · exact ⟨i, Or.inr ⟨hx, by simpa using hN⟩⟩
  · rintro ⟨i, ⟨hx, h0⟩ | ⟨hx, hN⟩⟩
    · exact ⟨hx, i, Or.inl (by simpa using h0)⟩
    · exact ⟨hx, i, Or.inr (by simpa using hN)⟩

lemma boxTanEdges_subset_boxEdges (d N : ℕ) : boxTanEdges d N ⊆ boxEdges d N := by
  intro e he
  rw [mem_boxTanEdges] at he
  exact mem_boxEdges.mpr
    ⟨boxBoundary_subset_boxVerts d N he.1, boxBoundary_subset_boxVerts d N he.2.1, he.2.2⟩

lemma boxNormEdges_subset_boxEdges (d N : ℕ) : boxNormEdges d N ⊆ boxEdges d N := by
  intro e he
  rw [mem_boxNormEdges] at he
  exact mem_boxEdges.mpr
    ⟨boxBoundary_subset_boxVerts d N he.1, boxInterior_subset_boxVerts d N he.2.1, he.2.2⟩

lemma disjoint_boxTanEdges_boxNormEdges (d N : ℕ) :
    Disjoint (boxTanEdges d N) (boxNormEdges d N) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact Finset.disjoint_left.mp (disjoint_boxBoundary_boxInterior d N)
    (mem_boxTanEdges.mp he1).2.1 (mem_boxNormEdges.mp he2).2.1

lemma add_single_mem_boxVerts {d N : ℕ} {x : Fin d → ℤ} (hx : x ∈ boxInterior d N) (i : Fin d) :
    x + Pi.single i (1 : ℤ) ∈ boxVerts d N := by
  rw [mem_boxVerts]
  intro j
  obtain ⟨h1, h2⟩ := (mem_boxInterior.mp hx) j
  by_cases hji : j = i
  · subst hji; simp; omega
  · simp [Pi.single_eq_of_ne hji]; omega

lemma sub_single_mem_boxVerts {d N : ℕ} {x : Fin d → ℤ} (hx : x ∈ boxInterior d N) (i : Fin d) :
    x - Pi.single i (1 : ℤ) ∈ boxVerts d N := by
  rw [mem_boxVerts]
  intro j
  obtain ⟨h1, h2⟩ := (mem_boxInterior.mp hx) j
  by_cases hji : j = i
  · subst hji; simp; omega
  · simp [Pi.single_eq_of_ne hji]; omega

@[simp]
lemma card_boxVerts (d N : ℕ) : (boxVerts d N).card = (N + 1) ^ d := by
  rw [boxVerts_def, Fintype.card_piFinset]
  have h : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
  simp [h]

@[simp]
lemma card_boxInterior (d N : ℕ) : (boxInterior d N).card = (N - 1) ^ d := by
  rw [boxInterior_def, Fintype.card_piFinset]
  have h : (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card = N - 1 := by rw [Int.card_Icc]; omega
  simp [h]

@[simp]
lemma card_boxBoundary (d N : ℕ) : (boxBoundary d N).card = (N + 1) ^ d - (N - 1) ^ d := by
  rw [boxBoundary_def, Finset.card_sdiff_of_subset (boxInterior_subset_boxVerts d N),
    card_boxVerts, card_boxInterior]

lemma card_boxFace (d N : ℕ) (i : Fin d) (top : Bool) :
    (boxFace d N i top).card = (N + 1) ^ (d - 1) := by
  let t : Fin d → Finset ℤ := fun j ↦
    if j = i then {if top then (N : ℤ) else 0} else Finset.Icc (0 : ℤ) (N : ℤ)
  have heq : boxFace d N i top = Fintype.piFinset t := by
    ext x
    simp only [mem_boxFace, mem_boxVerts, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨hx, hxi⟩ j
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji, hx j]
    · intro h
      refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hji : j = i
      · subst hji
        have := h j
        simp only [↓reduceIte, Finset.mem_singleton] at this
        rw [this]; cases top <;> simp
      · have := h j; simp only [hji, ↓reduceIte, Finset.mem_Icc] at this; exact this
  rw [heq, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hIcc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
  have hprod : (∏ j ∈ Finset.univ.erase i, (t j).card) = (N + 1) ^ (d - 1) := by
    have hcongr : ∀ j ∈ Finset.univ.erase i, (t j).card = N + 1 := fun j hj ↦ by
      simp [t, (Finset.mem_erase.mp hj).1, hIcc]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp [t, hprod]

lemma boxVerts_nonempty (d N : ℕ) : (boxVerts d N).Nonempty :=
  ⟨0, mem_boxVerts.mpr fun _ ↦ ⟨le_rfl, Nat.cast_nonneg N⟩⟩

lemma boxInterior_nonempty (d : ℕ) {N : ℕ} (hN : 2 ≤ N) : (boxInterior d N).Nonempty :=
  ⟨fun _ ↦ 1, mem_boxInterior.mpr fun _ ↦ ⟨le_rfl, by omega⟩⟩

lemma boxBoundary_nonempty {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : (boxBoundary d N).Nonempty :=
  ⟨0, mem_boxBoundary.mpr ⟨mem_boxVerts.mpr fun _ ↦ ⟨le_rfl, Nat.cast_nonneg N⟩,
    ⟨0, hd⟩, Or.inl rfl⟩⟩

lemma boxNormEdges_nonempty {d N : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N) :
    (boxNormEdges d N).Nonempty := by
  let i0 : Fin d := ⟨0, hd⟩
  let y : Fin d → ℤ := fun _ ↦ 1
  have hy : y ∈ boxInterior d N := mem_boxInterior.mpr fun _ ↦ ⟨le_rfl, by simp [y]; omega⟩
  refine ⟨(y - Pi.single i0 (1 : ℤ), y), mem_boxNormEdges.mpr ⟨?_, hy, ?_⟩⟩
  · exact mem_boxBoundary.mpr ⟨sub_single_mem_boxVerts hy i0, i0, Or.inl (by simp [y])⟩
  · exact isLatticeEdge_symm (isLatticeEdge_sub_single y i0)

lemma boxTanEdges_nonempty {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (boxTanEdges d N).Nonempty := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  let x : Fin d → ℤ := 0
  let y : Fin d → ℤ := x + Pi.single i0 (1 : ℤ)
  refine ⟨(x, y), mem_boxTanEdges.mpr ⟨?_, ?_, isLatticeEdge_add_single x i0⟩⟩
  · exact mem_boxBoundary.mpr ⟨mem_boxVerts.mpr fun _ ↦ ⟨le_rfl, Nat.cast_nonneg N⟩,
      i1, Or.inl rfl⟩
  · refine mem_boxBoundary.mpr ⟨mem_boxVerts.mpr fun j ↦ ?_, i1, Or.inl ?_⟩
    · by_cases hji : j = i0
      · subst hji; simp [y, x]; omega
      · simp [y, x, Pi.single_eq_of_ne hji]
    · simp [y, x, Pi.single_eq_of_ne hne]

/-! ### Concrete witnesses at `d = 2, N = 2` -/

lemma card_boxVerts_two_two : (boxVerts 2 2).card = 9 := by rw [card_boxVerts]; rfl

lemma card_boxInterior_two_two : (boxInterior 2 2).card = 1 := by rw [card_boxInterior]; rfl

lemma card_boxBoundary_two_two : (boxBoundary 2 2).card = 8 := by rw [card_boxBoundary]; rfl

lemma boxInterior_eq_singleton_two (d : ℕ) :
    boxInterior d 2 = {fun _ : Fin d ↦ (1 : ℤ)} := by
  ext x
  simp only [mem_boxInterior, Finset.mem_singleton, funext_iff]
  exact ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by rw [h i]; omega⟩

lemma card_boxNormEdges_two_two : (boxNormEdges 2 2).card = 4 := by
  let c : Fin 2 → ℤ := fun _ ↦ 1
  have hset : boxNormEdges 2 2 =
      Finset.univ.image (fun p : Fin 2 × Bool ↦
        (if p.2 then c + Pi.single p.1 (1 : ℤ) else c - Pi.single p.1 (1 : ℤ), c)) := by
    ext ⟨x, y⟩
    simp only [mem_boxNormEdges, boxInterior_eq_singleton_two, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists, Bool.exists_bool]
    constructor
    · rintro ⟨_, rfl, hedge⟩
      rw [isLatticeEdge_symm_iff, isLatticeEdge_iff_exists] at hedge
      obtain ⟨i, rfl | rfl⟩ := hedge
      · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hc : c ∈ boxInterior 2 2 := by
          rw [boxInterior_eq_singleton_two]; exact Finset.mem_singleton_self _
        exact ⟨mem_boxBoundary.mpr ⟨sub_single_mem_boxVerts hc i, i, Or.inl (by simp [c])⟩,
          rfl, isLatticeEdge_symm (isLatticeEdge_sub_single c i)⟩
      · have hc : c ∈ boxInterior 2 2 := by
          rw [boxInterior_eq_singleton_two]; exact Finset.mem_singleton_self _
        exact ⟨mem_boxBoundary.mpr ⟨add_single_mem_boxVerts hc i, i, Or.inr (by simp [c])⟩,
          rfl, isLatticeEdge_symm (isLatticeEdge_add_single c i)⟩
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro p q heq
    exact lattice_neighbor_injective c (Prod.mk.inj heq).1

private lemma witness_isLatticeEdge_pos :
    IsLatticeEdge (0 : Fin 2 → ℤ) (Pi.single 0 (1 : ℤ)) := by
  simpa using isLatticeEdge_add_single (0 : Fin 2 → ℤ) 0

private lemma witness_isLatticeEdge_neg :
    ¬ IsLatticeEdge (0 : Fin 2 → ℤ) (fun _ ↦ 1) := by
  rw [isLatticeEdge_def]
  decide

private lemma witness_discreteHarmonic_pos (x : Fin 2 → ℤ) :
    discreteLaplacian (fun y : Fin 2 → ℤ ↦ (y 0 : ℝ) - (y 1 : ℝ)) x = 0 := by
  rw [discreteLaplacian_def]
  simp [Fin.sum_univ_two]
  ring

private lemma witness_discreteHarmonic_neg (x : Fin 2 → ℤ) :
    discreteLaplacian (fun y : Fin 2 → ℤ ↦ (y 0 : ℝ) ^ 2) x = 2 := by
  rw [discreteLaplacian_def]
  simp [Fin.sum_univ_two]
  ring

end BoxGeometry

end PaperLib.DiscreteBox
