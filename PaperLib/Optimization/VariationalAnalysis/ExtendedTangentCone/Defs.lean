/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Basic

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Real.Sqrt

/-!
# High-Order Proper and Extended Tangent Cones: Definitions and Basic Structure

This module defines high-order proper tangent sets, extended tangent cones, and extended tangent
slices in real vector and seminormed spaces, together with positive cones, positive
conic hulls, admissible and polynomially admissible direction tuples, and horizon direction rays:

1. **Positive cones and positive conic hulls (`PaperLib.VariationalAnalysis.IsPosCone`,
   `PaperLib.VariationalAnalysis.posConicHull`)**: closedness under strictly positive scaling,
   lattice and closure stability, and minimal positive-cone characterization of
   `Set.Ioi (0 : ℝ) • M`.
2. **High-order tangent sets and slices (`PaperLib.VariationalAnalysis.properTangentSet`,
   `PaperLib.VariationalAnalysis.extendedTangentCone`,
   `PaperLib.VariationalAnalysis.extendedTangentSlice`)**: sequential definitions of order `k ≥ 1`
   (empty for `k = 0`) along direction tuples `h : Fin (k - 1) → E`, with `α`-slices indexed by
   `α : ℝ≥0∞` via `ENNReal.ofReal (τ n / t n)`.
3. **Admissibility and horizon rays (`PaperLib.VariationalAnalysis.IsAdmissibleDirections`,
   `PaperLib.VariationalAnalysis.IsPolyAdmissibleDirections`,
   `PaperLib.VariationalAnalysis.HorizonRay`, `PaperLib.VariationalAnalysis.horizonDir`,
   `PaperLib.VariationalAnalysis.TendstoHorizon`)**: recursive admissibility and equivalence with
   last-direction proper tangency, polynomial admissibility, and positive-scaling ray equivalence
   classes on `E \ {0}` with horizon convergence.
4. **Basic structure and slice decomposition**: emptiness at `k = 0` and outside `closure S`,
   collapse to `posTangentConeAt S x` at `k = 1`, monotonicity, translation invariance, proper-set
   inclusions, finite-slice scaling `T^k_α = α⁻¹ • T^k_{pr}`, and union decompositions over
   `α : ℝ≥0∞` and `posConicHull (properTangentSet k S x h) ∪ T^k_0 ∪ T^k_⊤`.

## Main declarations

- `PaperLib.VariationalAnalysis.IsPosCone`, `PaperLib.VariationalAnalysis.isPosCone_def`,
  `PaperLib.VariationalAnalysis.isPosCone_iff`, `PaperLib.VariationalAnalysis.posConicHull`,
  `PaperLib.VariationalAnalysis.posConicHull_def`,
  `PaperLib.VariationalAnalysis.mem_posConicHull_iff`.
- `PaperLib.VariationalAnalysis.properTangentSet`,
  `PaperLib.VariationalAnalysis.properTangentSet_def`,
  `PaperLib.VariationalAnalysis.mem_properTangentSet_iff`,
  `PaperLib.VariationalAnalysis.extendedTangentCone`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_def`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentCone_iff`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_def`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentSlice_iff`.
- `PaperLib.VariationalAnalysis.IsAdmissibleDirections`,
  `PaperLib.VariationalAnalysis.isAdmissibleDirections_def`,
  `PaperLib.VariationalAnalysis.isAdmissibleDirections_iff`,
  `PaperLib.VariationalAnalysis.isAdmissibleDirections_iff_last`,
  `PaperLib.VariationalAnalysis.IsPolyAdmissibleDirections`,
  `PaperLib.VariationalAnalysis.isPolyAdmissibleDirections_def`,
  `PaperLib.VariationalAnalysis.isPolyAdmissibleDirections_iff`.
- `PaperLib.VariationalAnalysis.HorizonRay`, `PaperLib.VariationalAnalysis.horizonDir`,
  `PaperLib.VariationalAnalysis.horizonDir_eq_iff`,
  `PaperLib.VariationalAnalysis.TendstoHorizon`,
  `PaperLib.VariationalAnalysis.tendstoHorizon_def`,
  `PaperLib.VariationalAnalysis.tendstoHorizon_iff`,
  `PaperLib.VariationalAnalysis.tendstoHorizon_horizonDir_iff`.
- `PaperLib.VariationalAnalysis.properTangentSet_one`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_one`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_one`,
  `PaperLib.VariationalAnalysis.properTangentSet_subset_extendedTangentCone`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_subset_extendedTangentCone`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_one_eq_properTangentSet`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_ofReal_eq_inv_smul`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_ofReal_mul_eq`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_eq_iUnion_slice`,
  `PaperLib.VariationalAnalysis.extendedTangentCone_eq_posConicHull_union`,
  `PaperLib.VariationalAnalysis.tendsto_ennreal_ofReal_iff_of_nonneg`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology Pointwise ENNReal

namespace PaperLib.VariationalAnalysis

/-! ### Positive cones and positive conic hulls -/

section PosCone

variable {E : Type*}

/-- A set `K` is a positive cone if it is closed under multiplication by strictly positive real
scalars. -/
def IsPosCone [SMul ℝ E] (K : Set E) : Prop :=
  ∀ ⦃v : E⦄, v ∈ K → ∀ ⦃c : ℝ⦄, 0 < c → c • v ∈ K

lemma isPosCone_def [SMul ℝ E] (K : Set E) :
    IsPosCone K = ∀ ⦃v : E⦄, v ∈ K → ∀ ⦃c : ℝ⦄, 0 < c → c • v ∈ K :=
  by rfl

@[grind =]
lemma isPosCone_iff [SMul ℝ E] {K : Set E} :
    IsPosCone K ↔ ∀ ⦃v : E⦄, v ∈ K → ∀ ⦃c : ℝ⦄, 0 < c → c • v ∈ K :=
  Iff.rfl

/-- Positive scaling preserves membership in a positive cone. -/
theorem IsPosCone.smul [SMul ℝ E] {K : Set E} (hK : IsPosCone K) {v : E} (hv : v ∈ K)
    {c : ℝ} (hc : 0 < c) : c • v ∈ K :=
  hK hv hc

/-- The empty set is a positive cone. -/
theorem isPosCone_empty [SMul ℝ E] : IsPosCone (∅ : Set E) := by
  intro _ hv
  exact hv.elim

/-- The whole space is a positive cone. -/
theorem isPosCone_univ [SMul ℝ E] : IsPosCone (Set.univ : Set E) :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two positive cones is a positive cone. -/
theorem IsPosCone.inter [SMul ℝ E] {K₁ K₂ : Set E} (h₁ : IsPosCone K₁) (h₂ : IsPosCone K₂) :
    IsPosCone (K₁ ∩ K₂) :=
  fun _ hv _ hc ↦ ⟨h₁ hv.1 hc, h₂ hv.2 hc⟩

/-- The union of two positive cones is a positive cone. -/
theorem IsPosCone.union [SMul ℝ E] {K₁ K₂ : Set E} (h₁ : IsPosCone K₁) (h₂ : IsPosCone K₂) :
    IsPosCone (K₁ ∪ K₂) := by
  rintro v (hv | hv) c hc
  · exact Or.inl (h₁ hv hc)
  · exact Or.inr (h₂ hv hc)

/-- An indexed union of positive cones is a positive cone. -/
theorem IsPosCone.iUnion [SMul ℝ E] {ι : Type*} {K : ι → Set E}
    (hK : ∀ i, IsPosCone (K i)) : IsPosCone (⋃ i, K i) := by
  intro v hv c hc
  rw [mem_iUnion] at hv ⊢
  rcases hv with ⟨i, hi⟩
  exact ⟨i, hK i hi hc⟩

/-- The closure of a positive cone under continuous scalar multiplication is a positive cone. -/
theorem IsPosCone.closure [SMul ℝ E] [TopologicalSpace E] [ContinuousConstSMul ℝ E]
    {K : Set E} (hK : IsPosCone K) : IsPosCone (closure K) := by
  intro v hv c hc
  have hmaps : MapsTo (c • ·) K K := fun _ hw ↦ hK hw hc
  exact hmaps.closure (continuous_const_smul c) hv

/-- The positive conic hull of a set `M`, consisting of all `c • v` with `c > 0` and `v ∈ M`. -/
def posConicHull [SMul ℝ E] (M : Set E) : Set E :=
  Set.Ioi (0 : ℝ) • M

lemma posConicHull_def [SMul ℝ E] (M : Set E) :
    posConicHull M = Set.Ioi (0 : ℝ) • M :=
  by rfl

@[grind =]
lemma mem_posConicHull_iff [SMul ℝ E] {M : Set E} {w : E} :
    w ∈ posConicHull M ↔ ∃ c : ℝ, 0 < c ∧ ∃ v ∈ M, c • v = w := by
  simp only [posConicHull_def, Set.mem_smul, Set.mem_Ioi]

/-- Every set is contained in its positive conic hull. -/
theorem subset_posConicHull [MulAction ℝ E] (M : Set E) : M ⊆ posConicHull M :=
  fun v hv ↦ mem_posConicHull_iff.mpr ⟨1, one_pos, v, hv, one_smul ℝ v⟩

/-- The positive conic hull of any set is a positive cone. -/
theorem isPosCone_posConicHull [MulAction ℝ E] (M : Set E) : IsPosCone (posConicHull M) := by
  intro w hw c hc
  rcases mem_posConicHull_iff.mp hw with ⟨a, ha, v, hv, rfl⟩
  exact mem_posConicHull_iff.mpr ⟨c * a, mul_pos hc ha, v, hv, mul_smul c a v⟩

/-- The positive conic hull is monotone with respect to set inclusion. -/
theorem posConicHull_mono [SMul ℝ E] {M₁ M₂ : Set E} (h : M₁ ⊆ M₂) :
    posConicHull M₁ ⊆ posConicHull M₂ :=
  Set.smul_subset_smul_left h

/-- The positive conic hull of the empty set is empty. -/
@[simp]
theorem posConicHull_empty [SMul ℝ E] : posConicHull (∅ : Set E) = ∅ := by
  ext w
  simp [mem_posConicHull_iff]

/-- The positive conic hull distributes over binary unions. -/
theorem posConicHull_union [SMul ℝ E] (M₁ M₂ : Set E) :
    posConicHull (M₁ ∪ M₂) = posConicHull M₁ ∪ posConicHull M₂ := by
  ext w
  simp only [mem_posConicHull_iff, mem_union]
  constructor
  · rintro ⟨c, hc, v, hv | hv, rfl⟩
    · exact Or.inl ⟨c, hc, v, hv, rfl⟩
    · exact Or.inr ⟨c, hc, v, hv, rfl⟩
  · rintro (⟨c, hc, v, hv, rfl⟩ | ⟨c, hc, v, hv, rfl⟩)
    · exact ⟨c, hc, v, Or.inl hv, rfl⟩
    · exact ⟨c, hc, v, Or.inr hv, rfl⟩

/-- `posConicHull M` is the smallest positive cone containing `M`. -/
theorem posConicHull_subset_iff [MulAction ℝ E] {M K : Set E} (hK : IsPosCone K) :
    posConicHull M ⊆ K ↔ M ⊆ K := by
  constructor
  · exact (subset_posConicHull M).trans
  · intro hMK w hw
    rcases mem_posConicHull_iff.mp hw with ⟨c, hc, v, hv, rfl⟩
    exact hK (hMK hv) hc

/-- A positive cone equals its own positive conic hull. -/
theorem posConicHull_eq_self_of_isPosCone [MulAction ℝ E] {K : Set E} (hK : IsPosCone K) :
    posConicHull K = K :=
  Subset.antisymm ((posConicHull_subset_iff hK).mpr Subset.rfl) (subset_posConicHull K)

end PosCone

/-! ### High-order proper tangent sets, extended tangent cones, and slices -/

section CoreDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The `k`-th order proper tangent set `T^k_{pr} S(x, h_1, ..., h_{k-1})` (empty when `k = 0`).
For `k = 1`, `h : Fin 0 → E` is vacuous and the set coincides in seminormed spaces with
`posTangentConeAt S x`. -/
def properTangentSet (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) : Set E :=
  {w : E | 1 ≤ k ∧ ∃ (t : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
    Tendsto t atTop (𝓝 0) ∧ Tendsto wseq atTop (𝓝 w) ∧
    ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S}

lemma properTangentSet_def (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    properTangentSet k S x h =
      {w : E | 1 ≤ k ∧ ∃ (t : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S} :=
  by rfl

@[grind =]
lemma mem_properTangentSet_iff {k : ℕ} {S : Set E} {x : E} {h : Fin (k - 1) → E} {w : E} :
    w ∈ properTangentSet k S x h ↔
      1 ≤ k ∧ ∃ (t : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S :=
  Iff.rfl

/-- The `k`-th order extended tangent cone `T^k S(x, h_1, ..., h_{k-1})` (empty when `k = 0`). -/
def extendedTangentCone (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) : Set E :=
  {w : E | 1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
    Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
    Tendsto wseq atTop (𝓝 w) ∧
    ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      ((t n) ^ (k - 1) * τ n) • wseq n ∈ S}

lemma extendedTangentCone_def (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentCone k S x h =
      {w : E | 1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S} :=
  by rfl

@[grind =]
lemma mem_extendedTangentCone_iff {k : ℕ} {S : Set E} {x : E} {h : Fin (k - 1) → E} {w : E} :
    w ∈ extendedTangentCone k S x h ↔
      1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S :=
  Iff.rfl

/-- The `α`-slice `T^k_α S(x, h_1, ..., h_{k-1})` (`α : ℝ≥0∞`) of the `k`-th order extended
tangent cone, enforcing `ENNReal.ofReal (τ n / t n) → α`. -/
def extendedTangentSlice (k : ℕ) (α : ℝ≥0∞) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) : Set E :=
  {w : E | 1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
    Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ENNReal.ofReal (τ n / t n)) atTop (𝓝 α) ∧
    Tendsto wseq atTop (𝓝 w) ∧
    ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      ((t n) ^ (k - 1) * τ n) • wseq n ∈ S}

lemma extendedTangentSlice_def (k : ℕ) (α : ℝ≥0∞) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x h =
      {w : E | 1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ENNReal.ofReal (τ n / t n)) atTop (𝓝 α) ∧
        Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S} :=
  by rfl

@[grind =]
lemma mem_extendedTangentSlice_iff {k : ℕ} {α : ℝ≥0∞} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} :
    w ∈ extendedTangentSlice k α S x h ↔
      1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ENNReal.ofReal (τ n / t n)) atTop (𝓝 α) ∧
        Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S :=
  Iff.rfl

/-- Admissibility of a direction tuple `(h_1, ..., h_{k-1})` for `S` at `x`: `2 ≤ k`,
`x ∈ closure S`, and each `h_j` lies in the `(j + 1)`-th order proper tangent set along its
prefix. -/
def IsAdmissibleDirections (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) : Prop :=
  2 ≤ k ∧ x ∈ closure S ∧
    ∀ j : Fin (k - 1), h j ∈ properTangentSet (j.val + 1) S x (fun r ↦ h ⟨r.val, by omega⟩)

lemma isAdmissibleDirections_def (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsAdmissibleDirections k S x h =
      (2 ≤ k ∧ x ∈ closure S ∧
        ∀ j : Fin (k - 1), h j ∈ properTangentSet (j.val + 1) S x (fun r ↦ h ⟨r.val, by omega⟩)) :=
  by rfl

@[grind =]
lemma isAdmissibleDirections_iff {k : ℕ} {S : Set E} {x : E} {h : Fin (k - 1) → E} :
    IsAdmissibleDirections k S x h ↔
      2 ≤ k ∧ x ∈ closure S ∧
        ∀ j : Fin (k - 1),
          h j ∈ properTangentSet (j.val + 1) S x (fun r ↦ h ⟨r.val, by omega⟩) :=
  Iff.rfl

end CoreDefs

section PolyAdmissible

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Polynomial admissibility of `(h_1, ..., h_{k-1})` for `S` at `x`: `1 ≤ k` and there exists a
sequence `t n > 0` tending to `0` such that the polynomial curve
`x + ∑_{j=0}^{k-2} t_n^{j+1} • h_j` lies in `S` for all `n`. -/
def IsPolyAdmissibleDirections (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) : Prop :=
  1 ≤ k ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
    ∀ n, x + ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j ∈ S

lemma isPolyAdmissibleDirections_def (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    IsPolyAdmissibleDirections k S x h =
      (1 ≤ k ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        ∀ n, x + ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j ∈ S) :=
  by rfl

@[grind =]
lemma isPolyAdmissibleDirections_iff {k : ℕ} {S : Set E} {x : E} {h : Fin (k - 1) → E} :
    IsPolyAdmissibleDirections k S x h ↔
      1 ≤ k ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        ∀ n, x + ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j ∈ S :=
  Iff.rfl

end PolyAdmissible

/-! ### Horizon rays and horizon convergence -/

section Horizon

/-- The positive-scaling setoid on nonzero vectors `{v : E // v ≠ 0}`. -/
def horizonSetoid (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Setoid {v : E // v ≠ 0} where
  r a b := ∃ c : ℝ, 0 < c ∧ b.1 = c • a.1
  iseqv :=
    ⟨fun a ↦ ⟨1, one_pos, (one_smul ℝ a.1).symm⟩,
     fun ⟨c, hc, hba⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, by rw [hba, inv_smul_smul₀ hc.ne']⟩,
     fun ⟨c₁, hc₁, hba⟩ ⟨c₂, hc₂, hcb⟩ ↦
      ⟨c₂ * c₁, mul_pos hc₂ hc₁, by rw [hcb, hba, mul_smul]⟩⟩

/-- The space of horizon direction rays in `E`, obtained as the quotient of nonzero vectors
`{v : E // v ≠ 0}` by strictly positive scalar multiplication. -/
def HorizonRay (E : Type*) [AddCommGroup E] [Module ℝ E] : Type _ :=
  Quotient (horizonSetoid E)

/-- The canonical horizon direction ray `dir v` associated with a nonzero vector `v ≠ 0`. -/
def horizonDir {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (hv : v ≠ 0) :
    HorizonRay E :=
  Quotient.mk (horizonSetoid E) ⟨v, hv⟩

/-- Two nonzero vectors determine the same horizon ray iff one is a strictly positive scalar
multiple of the other. -/
theorem horizonDir_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    horizonDir u hu = horizonDir v hv ↔ ∃ c : ℝ, 0 < c ∧ v = c • u :=
  Quotient.eq (r := horizonSetoid E)

/-- Positive scaling does not change the horizon direction ray of a nonzero vector. -/
@[simp]
theorem horizonDir_smul_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : E} (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) :
    horizonDir (c • v) (smul_ne_zero hc.ne' hv) = horizonDir v hv :=
  (horizonDir_eq_iff (smul_ne_zero hc.ne' hv) hv).mpr
    ⟨c⁻¹, inv_pos.mpr hc, (inv_smul_smul₀ hc.ne' v).symm⟩

/-- Convergence of a sequence `wseq : ℕ → E` to a horizon direction ray `r : HorizonRay E`:
there exist a representative `v ≠ 0` of `r` and scalars `γ n > 0` tending to `0` such that
`γ n • wseq n → v`. -/
def TendstoHorizon {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (wseq : ℕ → E) (r : HorizonRay E) : Prop :=
  ∃ v : E, ∃ hv : v ≠ 0, r = horizonDir v hv ∧
    ∃ γ : ℕ → ℝ, (∀ n, 0 < γ n) ∧ Tendsto γ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ γ n • wseq n) atTop (𝓝 v)

lemma tendstoHorizon_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (wseq : ℕ → E) (r : HorizonRay E) :
    TendstoHorizon wseq r =
      (∃ v : E, ∃ hv : v ≠ 0, r = horizonDir v hv ∧
        ∃ γ : ℕ → ℝ, (∀ n, 0 < γ n) ∧ Tendsto γ atTop (𝓝 0) ∧
          Tendsto (fun n ↦ γ n • wseq n) atTop (𝓝 v)) :=
  by rfl

@[grind =]
lemma tendstoHorizon_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {wseq : ℕ → E} {r : HorizonRay E} :
    TendstoHorizon wseq r ↔
      ∃ v : E, ∃ hv : v ≠ 0, r = horizonDir v hv ∧
        ∃ γ : ℕ → ℝ, (∀ n, 0 < γ n) ∧ Tendsto γ atTop (𝓝 0) ∧
          Tendsto (fun n ↦ γ n • wseq n) atTop (𝓝 v) :=
  Iff.rfl

/-- A sequence converges to the horizon ray `horizonDir v hv` iff there exist scalars
`γ n > 0` tending to `0` such that `γ n • wseq n → v`. -/
@[grind =]
theorem tendstoHorizon_horizonDir_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousConstSMul ℝ E]
    {wseq : ℕ → E} {v : E} (hv : v ≠ 0) :
    TendstoHorizon wseq (horizonDir v hv) ↔
      ∃ γ : ℕ → ℝ, (∀ n, 0 < γ n) ∧ Tendsto γ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ γ n • wseq n) atTop (𝓝 v) := by
  constructor
  · rintro ⟨u, hu, hdir, γ, hγpos, hγ0, hγu⟩
    rcases (horizonDir_eq_iff hv hu).mp hdir with ⟨c, hc, rfl⟩
    refine ⟨fun n ↦ c⁻¹ * γ n, fun n ↦ mul_pos (inv_pos.mpr hc) (hγpos n), ?_, ?_⟩
    · simpa only [mul_zero] using hγ0.const_mul c⁻¹
    · have hlim : Tendsto (fun n ↦ c⁻¹ • (γ n • wseq n)) atTop (𝓝 (c⁻¹ • (c • v))) :=
        (continuous_const_smul c⁻¹).tendsto (c • v) |>.comp hγu
      simpa only [smul_smul, inv_smul_smul₀ hc.ne'] using hlim
  · intro h
    exact ⟨v, hv, rfl, h⟩

end Horizon

/-! ### Basic properties, congruences, and slice structure -/

section BasicProperties

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Order-congruence for `properTangentSet` when two order indices coincide. -/
theorem properTangentSet_congr_order {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {h₁ : Fin (k₁ - 1) → E} {h₂ : Fin (k₂ - 1) → E}
    (hh : ∀ j : Fin (k₁ - 1), h₁ j = h₂ ⟨j.val, by omega⟩)
    (S : Set E) (x : E) :
    properTangentSet k₁ S x h₁ = properTangentSet k₂ S x h₂ := by
  subst hk
  have hfun : h₁ = h₂ := funext fun j ↦ hh j
  rw [hfun]

/-- Order-congruence for `extendedTangentCone` when two order indices coincide. -/
theorem extendedTangentCone_congr_order {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {h₁ : Fin (k₁ - 1) → E} {h₂ : Fin (k₂ - 1) → E}
    (hh : ∀ j : Fin (k₁ - 1), h₁ j = h₂ ⟨j.val, by omega⟩)
    (S : Set E) (x : E) :
    extendedTangentCone k₁ S x h₁ = extendedTangentCone k₂ S x h₂ := by
  subst hk
  have hfun : h₁ = h₂ := funext fun j ↦ hh j
  rw [hfun]

/-- Order-congruence for `extendedTangentSlice` when two order indices coincide. -/
theorem extendedTangentSlice_congr_order {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {h₁ : Fin (k₁ - 1) → E} {h₂ : Fin (k₂ - 1) → E}
    (hh : ∀ j : Fin (k₁ - 1), h₁ j = h₂ ⟨j.val, by omega⟩)
    (α : ℝ≥0∞) (S : Set E) (x : E) :
    extendedTangentSlice k₁ α S x h₁ = extendedTangentSlice k₂ α S x h₂ := by
  subst hk
  have hfun : h₁ = h₂ := funext fun j ↦ hh j
  rw [hfun]

/-- The `0`-th order proper tangent set is empty. -/
@[simp]
theorem properTangentSet_zero (S : Set E) (x : E) (h : Fin (0 - 1) → E) :
    properTangentSet 0 S x h = ∅ := by
  ext w
  simp [mem_properTangentSet_iff]

/-- The `0`-th order extended tangent cone is empty. -/
@[simp]
theorem extendedTangentCone_zero (S : Set E) (x : E) (h : Fin (0 - 1) → E) :
    extendedTangentCone 0 S x h = ∅ := by
  ext w
  simp [mem_extendedTangentCone_iff]

/-- Every `0`-th order extended tangent slice is empty. -/
@[simp]
theorem extendedTangentSlice_zero (α : ℝ≥0∞) (S : Set E) (x : E) (h : Fin (0 - 1) → E) :
    extendedTangentSlice 0 α S x h = ∅ := by
  ext w
  simp [mem_extendedTangentSlice_iff]

/-- The proper tangent set of the empty set is empty. -/
@[simp]
theorem properTangentSet_empty (k : ℕ) (x : E) (h : Fin (k - 1) → E) :
    properTangentSet k (∅ : Set E) x h = ∅ := by
  ext w
  simp [mem_properTangentSet_iff]

/-- The extended tangent cone of the empty set is empty. -/
@[simp]
theorem extendedTangentCone_empty (k : ℕ) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentCone k (∅ : Set E) x h = ∅ := by
  ext w
  simp [mem_extendedTangentCone_iff]

/-- Every extended tangent slice of the empty set is empty. -/
@[simp]
theorem extendedTangentSlice_empty (k : ℕ) (α : ℝ≥0∞) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice k α (∅ : Set E) x h = ∅ := by
  ext w
  simp [mem_extendedTangentSlice_iff]

/-- Proper tangent sets are contained in extended tangent cones. -/
theorem properTangentSet_subset_extendedTangentCone (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    properTangentSet k S x h ⊆ extendedTangentCone k S x h := by
  rintro w ⟨hk, t, wseq, htpos, ht0, hw, hS⟩
  refine ⟨hk, t, t, wseq, htpos, ht0, htpos, ht0, hw, fun n ↦ ?_⟩
  have hpow : (t n) ^ (k - 1) * t n = (t n) ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  simpa only [hpow] using hS n

/-- Every extended tangent slice is contained in the extended tangent cone. -/
theorem extendedTangentSlice_subset_extendedTangentCone (k : ℕ) (α : ℝ≥0∞) (S : Set E)
    (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x h ⊆ extendedTangentCone k S x h := by
  rintro w ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, -, hw, hS⟩
  exact ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hw, hS⟩

/-- Proper tangent sets are monotone in `S`. -/
theorem properTangentSet_mono {k : ℕ} {S T : Set E} (hST : S ⊆ T) (x : E)
    (h : Fin (k - 1) → E) :
    properTangentSet k S x h ⊆ properTangentSet k T x h := by
  rintro w ⟨hk, t, wseq, htpos, ht0, hw, hS⟩
  exact ⟨hk, t, wseq, htpos, ht0, hw, fun n ↦ hST (hS n)⟩

/-- Extended tangent cones are monotone in `S`. -/
theorem extendedTangentCone_mono {k : ℕ} {S T : Set E} (hST : S ⊆ T) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentCone k S x h ⊆ extendedTangentCone k T x h := by
  rintro w ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hw, hS⟩
  exact ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hw, fun n ↦ hST (hS n)⟩

/-- Extended tangent slices are monotone in `S`. -/
theorem extendedTangentSlice_mono {k : ℕ} (α : ℝ≥0∞) {S T : Set E} (hST : S ⊆ T) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x h ⊆ extendedTangentSlice k α T x h := by
  rintro w ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hw, hS⟩
  exact ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hw, fun n ↦ hST (hS n)⟩

omit [Module ℝ E] [TopologicalSpace E] in
private lemma add_right_mem_image_iff {y a : E} {S : Set E} :
    y + a ∈ (· + a) '' S ↔ y ∈ S := by
  constructor
  · rintro ⟨z, hz, hza⟩
    rwa [add_right_cancel hza] at hz
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- Proper tangent sets are invariant under simultaneous translation of the set and base point. -/
theorem properTangentSet_translate (k : ℕ) (S : Set E) (x a : E) (h : Fin (k - 1) → E) :
    properTangentSet k ((· + a) '' S) (x + a) h = properTangentSet k S x h := by
  ext w
  simp only [mem_properTangentSet_iff]
  have hmem : ∀ (t : ℝ) (w' : E),
      x + a + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + t ^ k • w' ∈ (· + a) '' S ↔
        x + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + t ^ k • w' ∈ S := fun t w' ↦ by
    have hrearr : x + a + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + t ^ k • w' =
        (x + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + t ^ k • w') + a := by abel
    rw [hrearr, add_right_mem_image_iff]
  simp_rw [hmem]

/-- Extended tangent cones are invariant under simultaneous translation of the set and base
point. -/
theorem extendedTangentCone_translate (k : ℕ) (S : Set E) (x a : E) (h : Fin (k - 1) → E) :
    extendedTangentCone k ((· + a) '' S) (x + a) h = extendedTangentCone k S x h := by
  ext w
  simp only [mem_extendedTangentCone_iff]
  have hmem : ∀ (t τ : ℝ) (w' : E),
      x + a + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w' ∈
          (· + a) '' S ↔
        x + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w' ∈ S :=
    fun t τ w' ↦ by
    have hrearr : x + a + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w' =
        (x + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w') + a := by abel
    rw [hrearr, add_right_mem_image_iff]
  simp_rw [hmem]

/-- Extended tangent slices are invariant under simultaneous translation of the set and base
point. -/
theorem extendedTangentSlice_translate (k : ℕ) (α : ℝ≥0∞) (S : Set E) (x a : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k α ((· + a) '' S) (x + a) h = extendedTangentSlice k α S x h := by
  ext w
  simp only [mem_extendedTangentSlice_iff]
  have hmem : ∀ (t τ : ℝ) (w' : E),
      x + a + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w' ∈
          (· + a) '' S ↔
        x + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w' ∈ S :=
    fun t τ w' ↦ by
    have hrearr : x + a + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w' =
        (x + (∑ j : Fin (k - 1), t ^ (j.val + 1) • h j) + (t ^ (k - 1) * τ) • w') + a := by abel
    rw [hrearr, add_right_mem_image_iff]
  simp_rw [hmem]

section ClosureAndAdmissibility

variable [ContinuousAdd E] [ContinuousSMul ℝ E]

private lemma tendsto_sum_pow_smul {ι : Type*} [Fintype ι] {t : ℕ → ℝ}
    (ht0 : Tendsto t atTop (𝓝 0)) (v : ι → E) (p : ι → ℕ) (hp : ∀ i, p i ≠ 0) :
    Tendsto (fun n ↦ ∑ i : ι, (t n) ^ (p i) • v i) atTop (𝓝 (0 : E)) := by
  have hterm : ∀ i : ι, Tendsto (fun n ↦ (t n) ^ (p i) • v i) atTop (𝓝 (0 : E)) := fun i ↦ by
    simpa only [zero_pow (hp i), zero_smul] using (ht0.pow (p i)).smul_const (v i)
  have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  rwa [Finset.sum_eq_zero (fun _ _ ↦ rfl)] at hsum

/-- Nonemptiness of a proper tangent set implies `x ∈ closure S`. -/
theorem mem_closure_of_nonempty_properTangentSet {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (properTangentSet k S x h).Nonempty) :
    x ∈ closure S := by
  rcases hne with ⟨w, hk, t, wseq, -, ht0, hw, hS⟩
  have hsum : Tendsto (fun n ↦ ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) atTop (𝓝 (0 : E)) :=
    tendsto_sum_pow_smul ht0 h (fun j ↦ j.val + 1) (fun _ ↦ Nat.succ_ne_zero _)
  have htail : Tendsto (fun n ↦ (t n) ^ k • wseq n) atTop (𝓝 (0 : E)) := by
    have hpow : Tendsto (fun n ↦ (t n) ^ k) atTop (𝓝 (0 : ℝ)) := by
      simpa [zero_pow (by omega : k ≠ 0)] using ht0.pow k
    simpa only [zero_smul] using hpow.smul hw
  have hlim : Tendsto (fun n ↦ x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      (t n) ^ k • wseq n) atTop (𝓝 x) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := x)).add hsum).add htail
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hS)

/-- Nonemptiness of an extended tangent cone implies `x ∈ closure S`. -/
theorem mem_closure_of_nonempty_extendedTangentCone {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (extendedTangentCone k S x h).Nonempty) :
    x ∈ closure S := by
  rcases hne with ⟨w, -, t, τ, wseq, -, ht0, -, hτ0, hw, hS⟩
  have hsum : Tendsto (fun n ↦ ∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) atTop (𝓝 (0 : E)) :=
    tendsto_sum_pow_smul ht0 h (fun j ↦ j.val + 1) (fun _ ↦ Nat.succ_ne_zero _)
  have htail : Tendsto (fun n ↦ ((t n) ^ (k - 1) * τ n) • wseq n) atTop (𝓝 (0 : E)) := by
    have hcoeff : Tendsto (fun n ↦ (t n) ^ (k - 1) * τ n) atTop (𝓝 (0 : ℝ)) := by
      rcases eq_or_lt_of_le (Nat.zero_le (k - 1)) with hk1 | hk1
      · simp [← hk1, hτ0]
      · simpa only [zero_pow hk1.ne', zero_mul] using (ht0.pow (k - 1)).mul hτ0
    simpa only [zero_smul] using hcoeff.smul hw
  have hlim : Tendsto (fun n ↦ x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
      ((t n) ^ (k - 1) * τ n) • wseq n) atTop (𝓝 x) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := x)).add hsum).add htail
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hS)

/-- Nonemptiness of an extended tangent slice implies `x ∈ closure S`. -/
theorem mem_closure_of_nonempty_extendedTangentSlice {k : ℕ} {α : ℝ≥0∞} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} (hne : (extendedTangentSlice k α S x h).Nonempty) :
    x ∈ closure S :=
  mem_closure_of_nonempty_extendedTangentCone
    (hne.mono (extendedTangentSlice_subset_extendedTangentCone k α S x h))

/-- If `x ∉ closure S`, then `properTangentSet k S x h` is empty. -/
theorem properTangentSet_of_notMem_closure {k : ℕ} {S : Set E} {x : E} (hx : x ∉ closure S)
    (h : Fin (k - 1) → E) : properTangentSet k S x h = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun w hw ↦ hx (mem_closure_of_nonempty_properTangentSet ⟨w, hw⟩)

/-- If `x ∉ closure S`, then `extendedTangentCone k S x h` is empty. -/
theorem extendedTangentCone_of_notMem_closure {k : ℕ} {S : Set E} {x : E} (hx : x ∉ closure S)
    (h : Fin (k - 1) → E) : extendedTangentCone k S x h = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun w hw ↦ hx (mem_closure_of_nonempty_extendedTangentCone ⟨w, hw⟩)

/-- If `x ∉ closure S`, then `extendedTangentSlice k α S x h` is empty. -/
theorem extendedTangentSlice_of_notMem_closure {k : ℕ} (α : ℝ≥0∞) {S : Set E} {x : E}
    (hx : x ∉ closure S) (h : Fin (k - 1) → E) : extendedTangentSlice k α S x h = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun w hw ↦ hx (mem_closure_of_nonempty_extendedTangentSlice ⟨w, hw⟩)

omit [TopologicalSpace E] in
private lemma sum_fin_pred_split {k : ℕ} (hk : 2 ≤ k) (t : ℝ) (h : Fin (k - 1) → E)
    (j : Fin (k - 1)) (hjlt : j.val < k - 2) :
    ∑ r : Fin (k - 1 - 1), t ^ (r.val + 1) • h ⟨r.val, by omega⟩ =
      (∑ r : Fin j.val, t ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
        t ^ (j.val + 1) • h j +
        ∑ m : Fin (k - 2 - (j.val + 1)),
          t ^ (j.val + 1 + (m.val + 1)) • h ⟨j.val + 1 + m.val, by omega⟩ := by
  have hcast :
      ∑ r : Fin (k - 1 - 1), t ^ (r.val + 1) • h ⟨r.val, by omega⟩ =
        ∑ r : Fin ((j.val + 1) + (k - 2 - (j.val + 1))),
          t ^ (r.val + 1) • h ⟨r.val, by omega⟩ :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun r ↦ by
      simp only [finCongr_apply, Fin.val_cast]
  rw [hcast, Fin.sum_univ_add, Fin.sum_univ_castSucc]
  simp only [Fin.val_natAdd]
  have htail_sum :
      ∑ m : Fin (k - 2 - (j.val + 1)),
          t ^ (j.val + 1 + m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩ =
        ∑ m : Fin (k - 2 - (j.val + 1)),
          t ^ (j.val + 1 + (m.val + 1)) • h ⟨j.val + 1 + m.val, by omega⟩ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring_nf
  rw [htail_sum]
  rfl

/-- A direction tuple `(h_1, ..., h_{k-1})` (`2 ≤ k`) is admissible iff its last direction
`h_{k-1}` belongs to `properTangentSet (k - 1) S x (h_1, ..., h_{k-2})`. -/
theorem isAdmissibleDirections_iff_last {k : ℕ} (hk : 2 ≤ k) {S : Set E} {x : E}
    {h : Fin (k - 1) → E} :
    IsAdmissibleDirections k S x h ↔
      h ⟨k - 2, by omega⟩ ∈
        properTangentSet (k - 1) S x (fun r : Fin (k - 1 - 1) ↦ h ⟨r.val, by omega⟩) := by
  constructor
  · rintro ⟨-, -, hall⟩
    have hlast := hall ⟨k - 2, by omega⟩
    have hval : (⟨k - 2, by omega⟩ : Fin (k - 1)).val + 1 = k - 1 := by
      change (k - 2) + 1 = k - 1
      omega
    have heq := properTangentSet_congr_order hval
      (h₁ := fun r ↦ h ⟨r.val, by omega⟩)
      (h₂ := fun r : Fin (k - 1 - 1) ↦ h ⟨r.val, by omega⟩) (fun _ ↦ rfl) S x
    exact heq ▸ hlast
  · intro hlast
    have hx : x ∈ closure S := mem_closure_of_nonempty_properTangentSet ⟨_, hlast⟩
    refine ⟨hk, hx, fun j ↦ ?_⟩
    by_cases hj : j.val = k - 2
    · have hj_val : j.val + 1 = k - 1 := by omega
      have heq := properTangentSet_congr_order hj_val
        (h₁ := fun r ↦ h ⟨r.val, by omega⟩)
        (h₂ := fun r : Fin (k - 1 - 1) ↦ h ⟨r.val, by omega⟩) (fun _ ↦ rfl) S x
      have hj_eq : h j = h ⟨k - 2, by omega⟩ := congrArg h (Fin.ext hj)
      rw [hj_eq]
      exact heq.symm ▸ hlast
    · have hjlt : j.val < k - 2 := by omega
      rcases mem_properTangentSet_iff.mp hlast with ⟨-, t, wseq, htpos, ht0, hw, hS⟩
      let tail : ℕ → E := fun n ↦
        h j + (∑ m : Fin (k - 2 - (j.val + 1)),
            (t n) ^ (m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩) +
          (t n) ^ (k - 2 - j.val) • wseq n
      refine ⟨Nat.succ_pos j.val, t, tail, htpos, ht0, ?_, fun n ↦ ?_⟩
      · have hsum0 : Tendsto
            (fun n ↦ ∑ m : Fin (k - 2 - (j.val + 1)),
              (t n) ^ (m.val + 1) • h ⟨j.val + 1 + m.val, by omega⟩)
            atTop (𝓝 (0 : E)) :=
          tendsto_sum_pow_smul ht0 (fun m : Fin (k - 2 - (j.val + 1)) ↦
              h ⟨j.val + 1 + m.val, by omega⟩)
            (fun m ↦ m.val + 1) (fun _ ↦ Nat.succ_ne_zero _)
        have hpow0 : Tendsto (fun n ↦ (t n) ^ (k - 2 - j.val) • wseq n) atTop (𝓝 (0 : E)) := by
          have hp : Tendsto (fun n ↦ (t n) ^ (k - 2 - j.val)) atTop (𝓝 (0 : ℝ)) := by
            simpa [zero_pow (by omega : k - 2 - j.val ≠ 0)] using ht0.pow (k - 2 - j.val)
          simpa only [zero_smul] using hp.smul hw
        simpa only [tail, add_zero] using ((tendsto_const_nhds (x := h j)).add hsum0).add hpow0
      · have htail_expand :
            (t n) ^ (j.val + 1) • tail n =
              (t n) ^ (j.val + 1) • h j +
                (∑ m : Fin (k - 2 - (j.val + 1)),
                  (t n) ^ (j.val + 1 + (m.val + 1)) • h ⟨j.val + 1 + m.val, by omega⟩) +
                (t n) ^ (k - 1) • wseq n := by
          dsimp only [tail]
          rw [smul_add, smul_add, Finset.smul_sum]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [smul_smul, ← pow_add]
          · rw [smul_smul, ← pow_add]
            congr 2
            omega
        have hpre :
            ∑ r : Fin (j.val + 1 - 1), (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩ =
              ∑ r : Fin j.val, (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩ :=
          rfl
        have hfull :
            x + (∑ r : Fin (j.val + 1 - 1), (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
                (t n) ^ (j.val + 1) • tail n =
              x + (∑ r : Fin (k - 1 - 1), (t n) ^ (r.val + 1) • h ⟨r.val, by omega⟩) +
                (t n) ^ (k - 1) • wseq n := by
          rw [hpre, htail_expand, sum_fin_pred_split hk (t n) h j hjlt]
          abel
        rw [hfull]
        exact hS n

end ClosureAndAdmissibility

end BasicProperties

/-! ### `ENNReal.ofReal` convergence and slice calculus -/

section SliceCalculus

/-- For nonnegative functions `f`, `ENNReal.ofReal (f n) → ENNReal.ofReal r` (`0 ≤ r`) iff
`f n → r`. -/
theorem tendsto_ennreal_ofReal_iff_of_nonneg {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ᶠ a in l, 0 ≤ f a) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun a ↦ ENNReal.ofReal (f a)) l (𝓝 (ENNReal.ofReal r)) ↔ Tendsto f l (𝓝 r) := by
  constructor
  · intro h
    have htoReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rw [ENNReal.toReal_ofReal hr] at htoReal
    refine htoReal.congr' ?_
    filter_upwards [hf] with a ha
    exact ENNReal.toReal_ofReal ha
  · exact ENNReal.tendsto_ofReal

private lemma tendsto_ennreal_ofReal_zero_iff_of_nonneg {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ᶠ a in l, 0 ≤ f a) :
    Tendsto (fun a ↦ ENNReal.ofReal (f a)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  simpa only [ENNReal.ofReal_zero] using tendsto_ennreal_ofReal_iff_of_nonneg hf le_rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Sequential real-limit characterization of the `0`-slice `extendedTangentSlice k 0 S x h`. -/
theorem mem_extendedTangentSlice_zero_iff {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} :
    w ∈ extendedTangentSlice k 0 S x h ↔
      1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ τ n / t n) atTop (𝓝 0) ∧ Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S := by
  simp only [mem_extendedTangentSlice_iff]
  refine and_congr_right fun _ ↦ exists₃_congr fun t τ wseq ↦ ?_
  refine and_congr_right fun htpos ↦ and_congr_right fun _ ↦
    and_congr_right fun hτpos ↦ and_congr_right fun _ ↦ ?_
  rw [tendsto_ennreal_ofReal_zero_iff_of_nonneg
    (Eventually.of_forall fun n ↦ div_nonneg (hτpos n).le (htpos n).le)]

/-- Sequential real-limit characterization of the finite slice
`extendedTangentSlice k (ENNReal.ofReal α) S x h` for `0 ≤ α`. -/
theorem mem_extendedTangentSlice_ofReal_iff_seq {k : ℕ} {α : ℝ} (hα : 0 ≤ α) {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} :
    w ∈ extendedTangentSlice k (ENNReal.ofReal α) S x h ↔
      1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ τ n / t n) atTop (𝓝 α) ∧ Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S := by
  simp only [mem_extendedTangentSlice_iff]
  refine and_congr_right fun _ ↦ exists₃_congr fun t τ wseq ↦ ?_
  refine and_congr_right fun htpos ↦ and_congr_right fun _ ↦
    and_congr_right fun hτpos ↦ and_congr_right fun _ ↦ ?_
  rw [tendsto_ennreal_ofReal_iff_of_nonneg
    (Eventually.of_forall fun n ↦ div_nonneg (hτpos n).le (htpos n).le) hα]

/-- Sequential `atTop`-limit characterization of the asymptotic slice
`extendedTangentSlice k ⊤ S x h`. -/
theorem mem_extendedTangentSlice_top_iff {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} :
    w ∈ extendedTangentSlice k ⊤ S x h ↔
      1 ≤ k ∧ ∃ (t τ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < τ n) ∧ Tendsto τ atTop (𝓝 0) ∧
        Tendsto (fun n ↦ τ n / t n) atTop atTop ∧ Tendsto wseq atTop (𝓝 w) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) +
          ((t n) ^ (k - 1) * τ n) • wseq n ∈ S := by
  simp only [mem_extendedTangentSlice_iff, ENNReal.tendsto_ofReal_nhds_top]

/-- Every extended tangent cone equals the union of its `α`-slices over `α : ℝ≥0∞`. -/
theorem extendedTangentCone_eq_iUnion_slice (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentCone k S x h = ⋃ α : ℝ≥0∞, extendedTangentSlice k α S x h := by
  refine Subset.antisymm (fun w hw ↦ ?_)
    (iUnion_subset fun α ↦ extendedTangentSlice_subset_extendedTangentCone k α S x h)
  rcases mem_extendedTangentCone_iff.mp hw with
    ⟨hk, t, τ, wseq, htpos, ht0, hτpos, hτ0, hwseq, hS⟩
  have hcomp : ∃ α ∈ (Set.univ : Set ℝ≥0∞), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto ((fun n ↦ ENNReal.ofReal (τ n / t n)) ∘ φ) atTop (𝓝 α) :=
    isCompact_univ.tendsto_subseq fun _ ↦ mem_univ _
  rcases hcomp with ⟨α, -, φ, hφ, hlim⟩
  refine mem_iUnion.mpr ⟨α, hk, t ∘ φ, τ ∘ φ, wseq ∘ φ, fun n ↦ htpos (φ n),
    ht0.comp hφ.tendsto_atTop, fun n ↦ hτpos (φ n), hτ0.comp hφ.tendsto_atTop, hlim,
    hwseq.comp hφ.tendsto_atTop, fun n ↦ hS (φ n)⟩

section PositiveSlices

variable [ContinuousSMul ℝ E]

/-- For every `α : ℝ` with `0 < α`, `extendedTangentSlice k (ENNReal.ofReal α) S x h` equals
`α⁻¹ • properTangentSet k S x h`. -/
theorem extendedTangentSlice_ofReal_eq_inv_smul {α : ℝ} (hα : 0 < α) (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k (ENNReal.ofReal α) S x h = α⁻¹ • properTangentSet k S x h := by
  ext w
  rw [mem_extendedTangentSlice_ofReal_iff_seq hα.le, Set.mem_inv_smul_set_iff₀ hα.ne',
    mem_properTangentSet_iff]
  constructor
  · rintro ⟨hk, t, τ, wseq, htpos, ht0, -, -, hrat, hwseq, hS⟩
    refine ⟨hk, t, fun n ↦ (τ n / t n) • wseq n, htpos, ht0, hrat.smul hwseq, fun n ↦ ?_⟩
    have hcoeff : (t n) ^ k * (τ n / t n) = (t n) ^ (k - 1) * τ n := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have htn : t n ≠ 0 := (htpos n).ne'
      field_simp [htn]
    have hsmul : (t n) ^ k • ((τ n / t n) • wseq n) = ((t n) ^ (k - 1) * τ n) • wseq n := by
      rw [smul_smul, hcoeff]
    rw [hsmul]
    exact hS n
  · rintro ⟨hk, t, wseq, htpos, ht0, hwseq, hS⟩
    refine ⟨hk, t, fun n ↦ α * t n, fun n ↦ α⁻¹ • wseq n, htpos, ht0,
      fun n ↦ mul_pos hα (htpos n), ?_, ?_, ?_, fun n ↦ ?_⟩
    · simpa only [mul_zero] using ht0.const_mul α
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      have htn : t n ≠ 0 := (htpos n).ne'
      field_simp [htn]
    · have hlim : Tendsto (fun n ↦ α⁻¹ • wseq n) atTop (𝓝 (α⁻¹ • (α • w))) :=
        (continuous_const_smul α⁻¹).tendsto (α • w) |>.comp hwseq
      simpa only [inv_smul_smul₀ hα.ne'] using hlim
    · have hcoeff : (t n) ^ (k - 1) * (α * t n) * α⁻¹ = (t n) ^ k := by
        conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        field_simp [hα.ne']
      have hsmul : ((t n) ^ (k - 1) * (α * t n)) • (α⁻¹ • wseq n) = (t n) ^ k • wseq n := by
        rw [smul_smul, hcoeff]
      rw [hsmul]
      exact hS n

/-- The `1`-slice of the extended tangent cone coincides with the proper tangent set. -/
theorem extendedTangentSlice_one_eq_properTangentSet (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentSlice k 1 S x h = properTangentSet k S x h := by
  have h1 := extendedTangentSlice_ofReal_eq_inv_smul zero_lt_one k S x h
  simpa only [ENNReal.ofReal_one, inv_one, one_smul] using h1

/-- Two positive finite slices satisfy `α₁ • T^k_{α₁} = α₂ • T^k_{α₂}`. -/
theorem extendedTangentSlice_ofReal_mul_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (k : ℕ) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    α₁ • extendedTangentSlice k (ENNReal.ofReal α₁) S x h =
      α₂ • extendedTangentSlice k (ENNReal.ofReal α₂) S x h := by
  rw [extendedTangentSlice_ofReal_eq_inv_smul hα₁, extendedTangentSlice_ofReal_eq_inv_smul hα₂,
    smul_smul, smul_smul, mul_inv_cancel₀ hα₁.ne', mul_inv_cancel₀ hα₂.ne', one_smul]

/-- Every extended tangent cone decomposes as the union of the positive conic hull of the proper
tangent set with the `0`-slice and the `⊤`-slice. -/
theorem extendedTangentCone_eq_posConicHull_union (k : ℕ) (S : Set E) (x : E)
    (h : Fin (k - 1) → E) :
    extendedTangentCone k S x h =
      posConicHull (properTangentSet k S x h) ∪
        extendedTangentSlice k 0 S x h ∪
        extendedTangentSlice k ⊤ S x h := by
  rw [extendedTangentCone_eq_iUnion_slice]
  refine Subset.antisymm ?_ ?_
  · refine iUnion_subset fun α ↦ ?_
    rcases eq_or_ne α 0 with rfl | hα0
    · exact subset_union_right.trans subset_union_left
    · rcases eq_or_ne α ⊤ with rfl | hαtop
      · exact subset_union_right
      · have hpos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
        have hcoe : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal hαtop
        rw [← hcoe, extendedTangentSlice_ofReal_eq_inv_smul hpos]
        refine subset_trans (fun w hw ↦ ?_) (subset_union_left.trans subset_union_left)
        rcases hw with ⟨v, hv, rfl⟩
        exact mem_posConicHull_iff.mpr ⟨α.toReal⁻¹, inv_pos.mpr hpos, v, hv, rfl⟩
  · refine union_subset (union_subset ?_ ?_) ?_
    · intro w hw
      rcases mem_posConicHull_iff.mp hw with ⟨c, hc, v, hv, rfl⟩
      refine mem_iUnion.mpr ⟨ENNReal.ofReal c⁻¹, ?_⟩
      rw [extendedTangentSlice_ofReal_eq_inv_smul (inv_pos.mpr hc), inv_inv]
      exact ⟨v, hv, rfl⟩
    · exact subset_iUnion (fun α ↦ extendedTangentSlice k α S x h) 0
    · exact subset_iUnion (fun α ↦ extendedTangentSlice k α S x h) ⊤

end PositiveSlices

end SliceCalculus

/-! ### Order-one collapse to `posTangentConeAt` in seminormed spaces -/

section OrderOne

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- At order `k = 1`, the proper tangent set equals Mathlib's positive Bouligand tangent cone
`posTangentConeAt S x`. -/
theorem properTangentSet_one (S : Set E) (x : E) (h : Fin (1 - 1) → E) :
    properTangentSet 1 S x h = posTangentConeAt S x := by
  ext w
  rw [mem_properTangentSet_iff, mem_posTangentConeAt_iff_exists_seq_pos]
  simp

/-- At order `k = 1`, the extended tangent cone equals `posTangentConeAt S x`. -/
theorem extendedTangentCone_one (S : Set E) (x : E) (h : Fin (1 - 1) → E) :
    extendedTangentCone 1 S x h = posTangentConeAt S x := by
  refine Subset.antisymm ?_ ?_
  · intro w hw
    rcases mem_extendedTangentCone_iff.mp hw with
      ⟨-, t, τ, wseq, -, -, hτpos, hτ0, hwseq, hS⟩
    refine mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨τ, wseq, hτpos, hτ0, hwseq, fun n ↦ ?_⟩
    have hn := hS n
    simp only [Nat.sub_self, pow_zero, one_mul] at hn
    rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j), add_zero] at hn
    exact hn
  · rw [← properTangentSet_one S x h]
    exact properTangentSet_subset_extendedTangentCone 1 S x h

/-- At order `k = 1`, every `α`-slice of the extended tangent cone equals `posTangentConeAt S x`.
-/
theorem extendedTangentSlice_one (α : ℝ≥0∞) (S : Set E) (x : E) (h : Fin (1 - 1) → E) :
    extendedTangentSlice 1 α S x h = posTangentConeAt S x := by
  refine Subset.antisymm
    ((extendedTangentSlice_subset_extendedTangentCone 1 α S x h).trans
      (extendedTangentCone_one S x h).le)
    fun w hw ↦ ?_
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hw with ⟨τ, wseq, hτpos, hτ0, hwseq, hS⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · refine mem_extendedTangentSlice_zero_iff.mpr
      ⟨le_rfl, fun n ↦ Real.sqrt (τ n), τ, wseq, fun n ↦ Real.sqrt_pos.mpr (hτpos n), ?_,
        hτpos, hτ0, ?_, hwseq, fun n ↦ ?_⟩
    · simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hτ0
    · have hsqrt : (fun n ↦ τ n / Real.sqrt (τ n)) = fun n ↦ Real.sqrt (τ n) := by
        ext n
        rw [div_eq_iff (Real.sqrt_pos.mpr (hτpos n)).ne', Real.mul_self_sqrt (hτpos n).le]
      rw [hsqrt]
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hτ0
    · simp only [Nat.sub_self, pow_zero, one_mul]
      rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j), add_zero]
      exact hS n
  · rcases eq_or_ne α ⊤ with rfl | hαtop
    · refine mem_extendedTangentSlice_top_iff.mpr
        ⟨le_rfl, fun n ↦ (τ n) ^ 2, τ, wseq, fun n ↦ sq_pos_of_pos (hτpos n), ?_,
          hτpos, hτ0, ?_, hwseq, fun n ↦ ?_⟩
      · simpa only [sq, mul_zero] using hτ0.pow 2
      · have hinv : (fun n ↦ τ n / (τ n) ^ 2) = fun n ↦ (τ n)⁻¹ := by
          ext n
          have hτ : τ n ≠ 0 := (hτpos n).ne'
          field_simp [hτ]
        rw [hinv]
        exact tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within τ hτ0
            (Eventually.of_forall hτpos))
      · simp only [Nat.sub_self, pow_zero, one_mul]
        rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j), add_zero]
        exact hS n
    · have hpos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
      have hcoe : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal hαtop
      rw [← hcoe]
      refine (mem_extendedTangentSlice_ofReal_iff_seq hpos.le).mpr
        ⟨le_rfl, fun n ↦ τ n / α.toReal, τ, wseq, fun n ↦ div_pos (hτpos n) hpos, ?_,
          hτpos, hτ0, ?_, hwseq, fun n ↦ ?_⟩
      · simpa only [zero_div] using hτ0.div_const α.toReal
      · refine tendsto_const_nhds.congr fun n ↦ ?_
        have hτ : τ n ≠ 0 := (hτpos n).ne'
        field_simp [hτ, hpos.ne']
      · simp only [Nat.sub_self, pow_zero, one_mul]
        rw [Finset.sum_eq_zero (fun j _ ↦ Fin.elim0 j), add_zero]
        exact hS n

end OrderOne

end PaperLib.VariationalAnalysis
