/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Discrepancy.Basic

/-!
# Semidefinite Relaxation and Vector Balancing for Prefix Komlós Discrepancy

This module develops the Euclidean vector-balancing semidefinite programming (SDP) relaxation of
online prefix discrepancy on `EuclideanSpace ℝ (Fin d)` together with isometric dimension reduction,
sphere-product compactness, orthogonal-basis $\sqrt{n}$ Komlós balancing, rank-one combinatorial
sign embeddings, and inductive greedy one-dimensional sign balancing. All constructions and
theorems are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Discrepancy.IsSdpPrefixSolution`: unit-norm vector assignment
  `w : Fin n → EuclideanSpace ℝ (Fin d)` bounding every coordinate-prefix vector sum
  `∑ j ∈ Finset.Iic k, v j i • w j` in Euclidean norm by `C`.
- `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost`: existence of an SDP prefix discrepancy
  solution for `v : Fin n → Fin m → ℝ` in dimension `d` with bound `C`.
- `PaperLib.Discrepancy.greedyPrefixSum`, `PaperLib.Discrepancy.greedyPrefixSign`: inductive
  one-dimensional greedy signed prefix sums and sign choices `∈ {-1, 1}`.

## Main results

- `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost.mono_dim`,
  `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost.to_horizon`: dimension monotonicity and
  unconditional dimension reduction from any ambient dimension `d` to the horizon `n`.
- `PaperLib.Discrepancy.isClosed_setOf_isSdpPrefixSolution`,
  `PaperLib.Discrepancy.isCompact_setOf_isSdpPrefixSolution`,
  `PaperLib.Discrepancy.hasSdpPrefixDiscrepancyAtMost_of_forall_pos_add`,
  `PaperLib.Discrepancy.hasSdpPrefixDiscrepancyAtMost_of_forall_pos_mul`: closedness and compactness
  inside the product of unit spheres $(\mathbb{S}^{d-1})^{[n]}$ and additive/multiplicative
  perturbation limit theorems.
- `PaperLib.Discrepancy.norm_sq_prefixSum_single`,
  `PaperLib.Discrepancy.IsKomlosSeq.isSdpPrefixSolution_single`,
  `PaperLib.Discrepancy.IsKomlosSeq.hasSdpPrefixDiscrepancyAtMost_sqrt`: exact Pythagorean identity
  for the standard orthonormal basis and the unconditional $\sqrt{n}$ SDP prefix bound for every
  Komlós sequence.
- `PaperLib.Discrepancy.greedyPrefixSum_sq_le_sum_sq`,
  `PaperLib.Discrepancy.abs_greedyPrefixSum_le`,
  `PaperLib.Discrepancy.exists_isSignVector_abs_prefixSum_le`,
  `PaperLib.Discrepancy.hasPrefixDiscrepancyAtMost_of_abs_le_of_subsingleton`,
  `PaperLib.Discrepancy.IsKomlosSeq.hasSdpPrefixDiscrepancyAtMost_one`: quadratic and uniform
  bounds for greedy 1D sign balancing and exact bound `1` when `m ≤ 1` or `n ≤ 1`.

## References

* [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in Mathematics
  212, Springer, New York, ISBN 978-0-387-95373-1, doi:10.1007/978-1-4613-0039-7.
* J. Spencer, *Six standard deviations suffice*, Trans. Amer. Math. Soc. **289** (1985), 679–706.
* W. Banaszczyk, *Balancing vectors and Gaussian measures of $n$-dimensional convex bodies*, Random
  Structures Algorithms **12** (1998), 351–360.

## Tags

discrepancy theory, semidefinite relaxation, vector balancing, Komlos conjecture, greedy balancing
-/

public section

open _root_.Discrepancy

namespace PaperLib.Discrepancy

/-! ### Section 1: Semidefinite Prefix Discrepancy Relaxation -/

section Definitions

variable {m n d : ℕ}

/-- A tuple `w : Fin n → EuclideanSpace ℝ (Fin d)` is an SDP prefix discrepancy solution for
`v : Fin n → Fin m → ℝ` with bound `C` if every `w j` has unit Euclidean norm and every
coordinate-prefix vector sum `∑ j ∈ Finset.Iic k, v j i • w j` has norm at most `C`. -/
def IsSdpPrefixSolution (v : Fin n → Fin m → ℝ) (C : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j : Fin n, ‖w j‖ = 1) ∧
    ∀ (i : Fin m) (k : Fin n), ‖∑ j ∈ Finset.Iic k, v j i • w j‖ ≤ C

/-- Characterization of `PaperLib.Discrepancy.IsSdpPrefixSolution`. -/
lemma isSdpPrefixSolution_iff {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsSdpPrefixSolution v C w ↔
      (∀ j : Fin n, ‖w j‖ = 1) ∧
        ∀ (i : Fin m) (k : Fin n), ‖∑ j ∈ Finset.Iic k, v j i • w j‖ ≤ C :=
  Iff.rfl

/-- Every vector in an SDP prefix discrepancy solution has unit Euclidean norm. -/
lemma IsSdpPrefixSolution.norm_eq_one {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w) (j : Fin n) :
    ‖w j‖ = 1 :=
  hw.1 j

/-- Every coordinate-prefix sum of an SDP prefix discrepancy solution has Euclidean norm at most
`C`. -/
lemma IsSdpPrefixSolution.norm_prefixSum_le {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w)
    (i : Fin m) (k : Fin n) :
    ‖∑ j ∈ Finset.Iic k, v j i • w j‖ ≤ C :=
  hw.2 i k

/-- Monotonicity of `PaperLib.Discrepancy.IsSdpPrefixSolution` in the discrepancy bound `C`. -/
lemma IsSdpPrefixSolution.mono {v : Fin n → Fin m → ℝ} {C₁ C₂ : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C₁ w) (hC : C₁ ≤ C₂) :
    IsSdpPrefixSolution v C₂ w :=
  ⟨hw.1, fun i k ↦ (hw.2 i k).trans hC⟩

/-- Negating an SDP prefix discrepancy solution preserves the bound `C`. -/
lemma IsSdpPrefixSolution.neg {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w) :
    IsSdpPrefixSolution v C (-w) := by
  refine ⟨fun j ↦ by rw [Pi.neg_apply, norm_neg, hw.norm_eq_one j], fun i k ↦ ?_⟩
  have hneg : (∑ j ∈ Finset.Iic k, v j i • (-w) j) = -∑ j ∈ Finset.Iic k, v j i • w j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ smul_neg (v j i) (w j)
  rw [hneg, norm_neg]
  exact hw.norm_prefixSum_le i k

/-- Negating a vector tuple preserves `PaperLib.Discrepancy.IsSdpPrefixSolution`. -/
@[simp]
lemma isSdpPrefixSolution_neg_iff {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsSdpPrefixSolution v C (-w) ↔ IsSdpPrefixSolution v C w :=
  ⟨fun h ↦ neg_neg w ▸ h.neg, IsSdpPrefixSolution.neg⟩

/-- When `m > 0` and `n > 0`, any SDP prefix discrepancy bound is nonnegative. -/
lemma IsSdpPrefixSolution.nonneg [NeZero m] [NeZero n] {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w) : 0 ≤ C :=
  (norm_nonneg _).trans (hw.norm_prefixSum_le ⟨0, NeZero.pos m⟩ ⟨0, NeZero.pos n⟩)

/-- A sequence `v : Fin n → Fin m → ℝ` has SDP prefix discrepancy at most `C` in dimension `d`
if it admits an SDP prefix discrepancy solution in `EuclideanSpace ℝ (Fin d)` with bound `C`. -/
def HasSdpPrefixDiscrepancyAtMost (d : ℕ) {m n : ℕ} (v : Fin n → Fin m → ℝ) (C : ℝ) : Prop :=
  ∃ w : Fin n → EuclideanSpace ℝ (Fin d), IsSdpPrefixSolution v C w

/-- Characterization of `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost`. -/
lemma hasSdpPrefixDiscrepancyAtMost_iff {v : Fin n → Fin m → ℝ} {C : ℝ} :
    HasSdpPrefixDiscrepancyAtMost d v C ↔
      ∃ w : Fin n → EuclideanSpace ℝ (Fin d), IsSdpPrefixSolution v C w :=
  Iff.rfl

/-- An SDP prefix discrepancy solution in dimension `d` yields
`PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost d v C`. -/
lemma IsSdpPrefixSolution.hasSdpPrefixDiscrepancyAtMost {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w) :
    HasSdpPrefixDiscrepancyAtMost d v C :=
  ⟨w, hw⟩

/-- Monotonicity of `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost` in the bound `C`. -/
lemma HasSdpPrefixDiscrepancyAtMost.mono {v : Fin n → Fin m → ℝ} {C₁ C₂ : ℝ}
    (h : HasSdpPrefixDiscrepancyAtMost d v C₁) (hC : C₁ ≤ C₂) :
    HasSdpPrefixDiscrepancyAtMost d v C₂ :=
  let ⟨_, hw⟩ := h
  (hw.mono hC).hasSdpPrefixDiscrepancyAtMost

/-- When `m > 0` and `n > 0`, any feasible SDP prefix discrepancy bound is nonnegative. -/
lemma HasSdpPrefixDiscrepancyAtMost.nonneg [NeZero m] [NeZero n] {v : Fin n → Fin m → ℝ} {C : ℝ}
    (h : HasSdpPrefixDiscrepancyAtMost d v C) : 0 ≤ C :=
  let ⟨_, hw⟩ := h
  hw.nonneg

/-- In ambient dimension `d = 0`, the unit sphere in `EuclideanSpace ℝ (Fin 0)` is empty, so no
nonempty horizon `n > 0` admits an SDP prefix discrepancy solution. -/
lemma not_hasSdpPrefixDiscrepancyAtMost_zero_of_neZero [NeZero n] (v : Fin n → Fin m → ℝ)
    (C : ℝ) : ¬ HasSdpPrefixDiscrepancyAtMost 0 v C := by
  rintro ⟨w, hw⟩
  have h1 := hw.norm_eq_one ⟨0, NeZero.pos n⟩
  rw [Subsingleton.elim (w ⟨0, NeZero.pos n⟩) 0, norm_zero] at h1
  exact zero_ne_one h1

/-! #### Nonzero Feasibility and Separation on `Fin 2` -/

/-- Nonzero feasibility on `(ℝ²)²`: there exists a nonzero sequence `v` and nonzero unit-vector
tuple `w` satisfying `IsSdpPrefixSolution v 1 w`. -/
lemma exists_ne_zero_isSdpPrefixSolution :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      v ≠ 0 ∧ w ≠ 0 ∧ IsSdpPrefixSolution v 1 w := by
  let v : Fin 2 → Fin 2 → ℝ := fun j i ↦ if j = 0 ∧ i = 0 then 1 else 0
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u
  have hv0 : v ≠ 0 := fun h ↦
    one_ne_zero (α := ℝ) (by simpa [v] using congr_fun (congr_fun h 0) 0)
  have hw0 : w ≠ 0 := fun h ↦ by
    have h1 : u 0 = 0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (congr_fun h 0)
    simp [u] at h1
  have hu1 : ‖u‖ = 1 := by simp [u]
  refine ⟨v, w, hv0, hw0, fun _ ↦ hu1, fun i k ↦ ?_⟩
  calc
    ‖∑ j ∈ Finset.Iic k, v j i • w j‖
      ≤ ∑ j ∈ Finset.Iic k, ‖v j i • u‖ := norm_sum_le (Finset.Iic k) _
    _ = ∑ j ∈ Finset.Iic k, |v j i| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, hu1, mul_one]
    _ ≤ ∑ j : Fin 2, |v j i| := Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (v j i)
    _ ≤ 1 := by fin_cases i <;> norm_num [v, Fin.sum_univ_two]

/-- Nonzero feasibility of `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost` on `(ℝ²)²`. -/
lemma exists_ne_zero_hasSdpPrefixDiscrepancyAtMost :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ HasSdpPrefixDiscrepancyAtMost 2 v 1 :=
  let ⟨v, _, hv0, _, hw⟩ := exists_ne_zero_isSdpPrefixSolution
  ⟨v, hv0, hw.hasSdpPrefixDiscrepancyAtMost⟩

/-- Non-tautology separation on `(ℝ²)²`: there exists a nonzero sequence failing to have SDP
prefix discrepancy at most `1` in dimension `2`. -/
lemma exists_ne_zero_not_hasSdpPrefixDiscrepancyAtMost :
    ∃ v : Fin 2 → Fin 2 → ℝ, v ≠ 0 ∧ ¬ HasSdpPrefixDiscrepancyAtMost 2 v 1 := by
  let v : Fin 2 → Fin 2 → ℝ := fun j i ↦ if j = 0 ∧ i = 0 then 2 else 0
  refine ⟨v, fun h ↦ two_ne_zero (by simpa [v] using congr_fun (congr_fun h 0) 0), ?_⟩
  rintro ⟨w, hw⟩
  have hIic : Finset.Iic (0 : Fin 2) = {0} := by
    rw [← bot_eq_zero, Finset.Iic_bot, bot_eq_zero]
  have h0 := hw.norm_prefixSum_le 0 0
  rw [hIic, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, hw.norm_eq_one 0, mul_one] at h0
  norm_num [v] at h0

/-- Non-tautology separation on `EuclideanSpace ℝ (Fin 2)` for
`PaperLib.Discrepancy.IsSdpPrefixSolution`. -/
lemma exists_ne_zero_not_isSdpPrefixSolution :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      v ≠ 0 ∧ w ≠ 0 ∧ ¬ IsSdpPrefixSolution v 1 w := by
  obtain ⟨v, hv0, hnot⟩ := exists_ne_zero_not_hasSdpPrefixDiscrepancyAtMost
  obtain ⟨_, w, _, hw0, _⟩ := exists_ne_zero_isSdpPrefixSolution
  exact ⟨v, w, hv0, hw0, fun hw ↦ hnot hw.hasSdpPrefixDiscrepancyAtMost⟩

end Definitions

/-! ### Section 2: Isometric Invariance and Unconditional Dimension Reduction to Horizon `n` -/

section DimensionReduction

variable {m n d d' : ℕ}

/-- Composing an SDP prefix discrepancy solution with any linear isometry
`EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d')` preserves the SDP prefix solution
property and bound `C`. -/
theorem IsSdpPrefixSolution.comp_linearIsometry {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w)
    (L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d')) :
    IsSdpPrefixSolution v C (L ∘ w) := by
  refine ⟨fun j ↦ (L.norm_map (w j)).trans (hw.norm_eq_one j), fun i k ↦ ?_⟩
  have hsum : (∑ j ∈ Finset.Iic k, v j i • L (w j)) = L (∑ j ∈ Finset.Iic k, v j i • w j) := by
    simp only [map_sum, map_smul]
  simpa only [Function.comp_apply, hsum, L.norm_map] using hw.norm_prefixSum_le i k

/-- Submodule linear-isometry transfer: if a submodule `S` contains every `w j`, composing with
any linear isometry `S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d')` preserves the SDP prefix solution
property with bound `C`. -/
theorem IsSdpPrefixSolution.comp_submodule_linearIsometry {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hwS : ∀ j : Fin n, w j ∈ S)
    (L : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d')) :
    IsSdpPrefixSolution v C (fun j ↦ L ⟨w j, hwS j⟩) := by
  refine ⟨fun j ↦ (L.norm_map ⟨w j, hwS j⟩).trans (hw.norm_eq_one j), fun i k ↦ ?_⟩
  let wS : Fin n → S := fun j ↦ ⟨w j, hwS j⟩
  have hsumL :
      (∑ j ∈ Finset.Iic k, v j i • L (wS j)) = L (∑ j ∈ Finset.Iic k, v j i • wS j) := by
    simp only [map_sum, map_smul]
  have hsumCoe :
      S.subtype (∑ j ∈ Finset.Iic k, v j i • wS j) = ∑ j ∈ Finset.Iic k, v j i • w j := by
    simp only [map_sum, map_smul, Submodule.coe_subtype, wS]
  calc
    ‖∑ j ∈ Finset.Iic k, v j i • L (wS j)‖
      = ‖L (∑ j ∈ Finset.Iic k, v j i • wS j)‖ := by rw [hsumL]
    _ = ‖(∑ j ∈ Finset.Iic k, v j i • wS j : S)‖ := L.norm_map _
    _ = ‖S.subtype (∑ j ∈ Finset.Iic k, v j i • wS j)‖ :=
          (S.subtypeₗᵢ.norm_map (∑ j ∈ Finset.Iic k, v j i • wS j)).symm
    _ = ‖∑ j ∈ Finset.Iic k, v j i • w j‖ := by rw [hsumCoe]
    _ ≤ C := hw.norm_prefixSum_le i k

/-- Zero-padding an SDP prefix discrepancy solution from dimension `d` to `d' ≥ d` along
`Fin.castLEEmb` preserves the bound `C`. -/
lemma IsSdpPrefixSolution.zeroPad {v : Fin n → Fin m → ℝ} {C : ℝ}
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : IsSdpPrefixSolution v C w) (h : d ≤ d') :
    IsSdpPrefixSolution v C (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h) ∘ w) :=
  hw.comp_linearIsometry (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h))

/-- Dimension monotonicity of `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost`: feasibility in
dimension `d` implies feasibility in every dimension `d' ≥ d`. -/
theorem HasSdpPrefixDiscrepancyAtMost.mono_dim (h : d ≤ d') {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hd : HasSdpPrefixDiscrepancyAtMost d v C) : HasSdpPrefixDiscrepancyAtMost d' v C :=
  let ⟨_, hw⟩ := hd
  (hw.zeroPad h).hasSdpPrefixDiscrepancyAtMost

/-- Unconditional dimension reduction to the horizon `n`: if `v` has SDP prefix discrepancy at
most `C` in any ambient dimension `d`, then `v` has SDP prefix discrepancy at most `C` in dimension
`n`. -/
theorem HasSdpPrefixDiscrepancyAtMost.to_horizon {v : Fin n → Fin m → ℝ} {C : ℝ}
    (h : HasSdpPrefixDiscrepancyAtMost d v C) : HasSdpPrefixDiscrepancyAtMost n v C := by
  obtain ⟨w, hw⟩ := h
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range w)
  have hwS : ∀ j : Fin n, w j ∈ S := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hr : Module.finrank ℝ S ≤ n :=
    (finrank_range_le_card w).trans_eq (Fintype.card_fin n)
  let L : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hr)).comp
      (stdOrthonormalBasis ℝ S).repr.toLinearIsometry
  exact (hw.comp_submodule_linearIsometry hwS L).hasSdpPrefixDiscrepancyAtMost

end DimensionReduction

/-! ### Section 3: Closedness, Sphere-Product Compactness, and Perturbation Limit Theorems -/

section Compactness

variable {m n : ℕ}

private lemma continuous_norm_prefixSum (d : ℕ) (v : Fin n → Fin m → ℝ) (i : Fin m) (k : Fin n) :
    Continuous (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖∑ j ∈ Finset.Iic k, v j i • w j‖) := by
  refine Continuous.norm ?_
  refine continuous_finsetSum (Finset.Iic k) fun j _ ↦ ?_
  exact (continuous_apply j).const_smul (v j i)

/-- The set of SDP prefix discrepancy solutions in dimension `d` with bound `C` is closed in
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_setOf_isSdpPrefixSolution (d : ℕ) (v : Fin n → Fin m → ℝ) (C : ℝ) :
    IsClosed {w : Fin n → EuclideanSpace ℝ (Fin d) | IsSdpPrefixSolution v C w} := by
  have h₁ : IsClosed {w : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j : Fin n, ‖w j‖ = 1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j : Fin n ↦ isClosed_eq (continuous_apply j).norm continuous_const
  have h₂ : IsClosed {w : Fin n → EuclideanSpace ℝ (Fin d) |
      ∀ (i : Fin m) (k : Fin n), ‖∑ j ∈ Finset.Iic k, v j i • w j‖ ≤ C} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i : Fin m ↦ isClosed_iInter fun k : Fin n ↦
      isClosed_le (continuous_norm_prefixSum d v i k) continuous_const
  have heq : {w : Fin n → EuclideanSpace ℝ (Fin d) | IsSdpPrefixSolution v C w} =
      {w | ∀ j : Fin n, ‖w j‖ = 1} ∩
        {w | ∀ (i : Fin m) (k : Fin n), ‖∑ j ∈ Finset.Iic k, v j i • w j‖ ≤ C} :=
    Set.ext fun _ ↦ isSdpPrefixSolution_iff
  rw [heq]
  exact h₁.inter h₂

/-- The set of SDP prefix discrepancy solutions in dimension `d` with bound `C` is compact in
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_setOf_isSdpPrefixSolution (d : ℕ) (v : Fin n → Fin m → ℝ) (C : ℝ) :
    IsCompact {w : Fin n → EuclideanSpace ℝ (Fin d) | IsSdpPrefixSolution v C w} := by
  refine (isCompact_univ_pi fun _ : Fin n ↦
    isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
      (isClosed_setOf_isSdpPrefixSolution d v C) fun w hw j _ ↦ ?_
  simp [hw.norm_eq_one j]

/-- Additive perturbation limit theorem: if for every `δ > 0` there exists some dimension `d` in
which `v` has SDP prefix discrepancy at most `C + δ`, then `v` has SDP prefix discrepancy at most
`C` in dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_forall_pos_add {v : Fin n → Fin m → ℝ} {C : ℝ}
    (h : ∀ δ > 0, ∃ d : ℕ, HasSdpPrefixDiscrepancyAtMost d v (C + δ)) :
    HasSdpPrefixDiscrepancyAtMost n v C := by
  -- Step 1: Compress solutions at `δ = 1 / (t + 1)` into dimension `n`.
  have hseq : ∀ t : ℕ, ∃ w : Fin n → EuclideanSpace ℝ (Fin n),
      IsSdpPrefixSolution v (C + 1 / ((t : ℝ) + 1)) w := fun t ↦ by
    obtain ⟨d, hd⟩ := h (1 / ((t : ℝ) + 1)) (by positivity)
    exact hd.to_horizon
  choose w_seq hw_seq using hseq
  -- Step 2: Extract a convergent subsequence from the compact sphere product.
  let K : Set (Fin n → EuclideanSpace ℝ (Fin n)) :=
    Set.univ.pi fun _ : Fin n ↦ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hwK : ∀ t : ℕ, w_seq t ∈ K := fun t j _ ↦ by
    simp [(hw_seq t).norm_eq_one j]
  obtain ⟨w_lim, hw_lim, φ, hφ, htend⟩ := hK.tendsto_subseq hwK
  -- Step 3: Pass to the limit in both the unit-norm and prefix-sum inequalities.
  refine ⟨w_lim, ⟨fun j ↦ ?_, fun i k ↦ ?_⟩⟩
  · simpa using hw_lim j (Set.mem_univ j)
  · let g : (Fin n → EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun w ↦ ‖∑ j ∈ Finset.Iic k, v j i • w j‖
    have hg : Continuous g := continuous_norm_prefixSum n v i k
    have hlim_lhs : Filter.Tendsto (fun t : ℕ ↦ g (w_seq (φ t)))
        Filter.atTop (nhds (g w_lim)) :=
      (hg.tendsto w_lim).comp htend
    have hlim_rhs : Filter.Tendsto (fun t : ℕ ↦ C + 1 / ((φ t : ℝ) + 1))
        Filter.atTop (nhds C) := by
      simpa only [Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := C)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun t ↦
      (hw_seq (φ t)).norm_prefixSum_le i k

/-- Multiplicative perturbation limit theorem: if for every `δ > 0` there exists some dimension `d`
in which `v` has SDP prefix discrepancy at most `C * (1 + δ)`, then `v` has SDP prefix discrepancy
at most `C` in dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_forall_pos_mul {v : Fin n → Fin m → ℝ} {C : ℝ}
    (h : ∀ δ > 0, ∃ d : ℕ, HasSdpPrefixDiscrepancyAtMost d v (C * (1 + δ))) :
    HasSdpPrefixDiscrepancyAtMost n v C := by
  rcases le_or_gt C 0 with hC | hC
  · obtain ⟨d, hd⟩ := h 1 zero_lt_one
    exact hd.to_horizon.mono (by linarith)
  · refine hasSdpPrefixDiscrepancyAtMost_of_forall_pos_add fun ε hε ↦ ?_
    obtain ⟨d, hd⟩ := h (ε / C) (div_pos hε hC)
    have heq : C * (1 + ε / C) = C + ε := by
      rw [mul_add, mul_one, mul_div_cancel₀ ε hC.ne']
    exact ⟨d, heq ▸ hd⟩

end Compactness

/-! ### Section 4: Orthogonal-Basis Pythagorean Identity and `√n` Komlós Bound -/

section OrthogonalBalancing

variable {m n : ℕ}

/-- Exact Pythagorean prefix identity for the standard orthonormal basis
`e j = EuclideanSpace.single j (1 : ℝ)` in `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_sq_prefixSum_single (v : Fin n → Fin m → ℝ) (i : Fin m) (k : Fin n) :
    ‖∑ j ∈ Finset.Iic k, v j i • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 =
      ∑ j ∈ Finset.Iic k, (v j i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    (EuclideanSpace.orthonormal_single (ι := Fin n) (𝕜 := ℝ)).inner_sum
      (fun j ↦ v j i) (fun j ↦ v j i) (Finset.Iic k)]
  simp [sq]

/-- Full-horizon Pythagorean upper bound
`‖∑ j ∈ Finset.Iic k, v j i • EuclideanSpace.single j 1‖ ^ 2 ≤ ∑ j, (v j i) ^ 2`. -/
theorem norm_sq_prefixSum_single_le_sum_sq (v : Fin n → Fin m → ℝ) (i : Fin m) (k : Fin n) :
    ‖∑ j ∈ Finset.Iic k, v j i • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 ≤
      ∑ j : Fin n, (v j i) ^ 2 := by
  rw [norm_sq_prefixSum_single]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (v j i)

/-- Row-`ℓ₂` orthogonal balancing: if `0 ≤ C` and `∑ j, (v j i) ^ 2 ≤ C ^ 2` for every row `i`,
then the standard orthonormal basis is an SDP prefix solution with bound `C`. -/
theorem isSdpPrefixSolution_single_of_row_sum_sq_le {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hrow : ∀ i : Fin m, ∑ j : Fin n, (v j i) ^ 2 ≤ C ^ 2) :
    IsSdpPrefixSolution v C (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) := by
  refine ⟨fun j ↦ by simp, fun i k ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) hC]
  exact (norm_sq_prefixSum_single_le_sum_sq v i k).trans (hrow i)

/-- Row-`ℓ₂` bound for `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost` in dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_row_sum_sq_le {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hrow : ∀ i : Fin m, ∑ j : Fin n, (v j i) ^ 2 ≤ C ^ 2) :
    HasSdpPrefixDiscrepancyAtMost n v C :=
  (isSdpPrefixSolution_single_of_row_sum_sq_le hC hrow).hasSdpPrefixDiscrepancyAtMost

/-- Entrywise `M * √n` orthogonal balancing: if `0 ≤ M` and `|v j i| ≤ M` for all `j, i`, then
the standard orthonormal basis achieves SDP prefix bound `M * √n`. -/
theorem isSdpPrefixSolution_single_of_abs_le {v : Fin n → Fin m → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ (j : Fin n) (i : Fin m), |v j i| ≤ M) :
    IsSdpPrefixSolution v (M * √n) (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) := by
  refine isSdpPrefixSolution_single_of_row_sum_sq_le (by positivity) fun i ↦ ?_
  calc
    ∑ j : Fin n, (v j i) ^ 2
      ≤ ∑ _j : Fin n, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (v j i)]
          exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (hv j i)
    _ = (n : ℝ) * M ^ 2 := by simp
    _ = (M * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]

/-- Entrywise `M * √n` bound for `PaperLib.Discrepancy.HasSdpPrefixDiscrepancyAtMost` in
dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_abs_le {v : Fin n → Fin m → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ (j : Fin n) (i : Fin m), |v j i| ≤ M) :
    HasSdpPrefixDiscrepancyAtMost n v (M * √n) :=
  (isSdpPrefixSolution_single_of_abs_le hM hv).hasSdpPrefixDiscrepancyAtMost

/-- For any Komlós sequence `v` of length `n`, the standard orthonormal basis is an SDP prefix
discrepancy solution in `EuclideanSpace ℝ (Fin n)` with bound `√n`. -/
theorem IsKomlosSeq.isSdpPrefixSolution_single {v : Fin n → Fin m → ℝ} (hv : IsKomlosSeq v) :
    IsSdpPrefixSolution v √n (fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) := by
  simpa only [one_mul] using
    isSdpPrefixSolution_single_of_abs_le zero_le_one fun j i ↦ hv.abs_le_one j i

/-- Unconditional `√n` SDP prefix Komlós bound: every Komlós sequence of length `n` in `Fin m → ℝ`
has SDP prefix discrepancy at most `√n` in dimension `n`. -/
theorem IsKomlosSeq.hasSdpPrefixDiscrepancyAtMost_sqrt {v : Fin n → Fin m → ℝ}
    (hv : IsKomlosSeq v) : HasSdpPrefixDiscrepancyAtMost n v √n :=
  (IsKomlosSeq.isSdpPrefixSolution_single hv).hasSdpPrefixDiscrepancyAtMost

end OrthogonalBalancing

/-! ### Section 5: Rank-One Sign Embeddings and Inductive Greedy Sign Balancing -/

section GreedyBalancing

section RankOne

variable {m n d : ℕ}

/-- Norm identity for rank-one scalar-vector prefix sums along a unit vector `u` in any
seminormed real vector space `E`:
`‖∑ j ∈ Finset.Iic k, v j i • (ε j • u)‖ = |∑ j ∈ Finset.Iic k, ε j * v j i|`. -/
theorem norm_prefixSum_smul_eq_abs {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin n → Fin m → ℝ) (ε : Fin n → ℝ) {u : E} (hu : ‖u‖ = 1)
    (i : Fin m) (k : Fin n) :
    ‖∑ j ∈ Finset.Iic k, v j i • (ε j • u)‖ = |∑ j ∈ Finset.Iic k, ε j * v j i| := by
  have hsum : (∑ j ∈ Finset.Iic k, v j i • (ε j • u)) =
      (∑ j ∈ Finset.Iic k, ε j * v j i) • u := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  rw [hsum, norm_smul, Real.norm_eq_abs, hu, mul_one]

/-- Scaling a unit vector `u` in a seminormed real vector space by coordinates of a hypercube sign
vector `ε` produces unit vectors. -/
theorem IsSignVector.norm_smul_eq_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : Fin n → ℝ} (hε : IsSignVector ε) {u : E} (hu : ‖u‖ = 1) (j : Fin n) :
    ‖ε j • u‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, hε.abs_eq_one j, hu, one_mul]

/-- Rank-one SDP embedding of a combinatorial prefix-discrepancy signing along any unit vector
`u : EuclideanSpace ℝ (Fin d)`. -/
theorem IsSignVector.isSdpPrefixSolution_smul {v : Fin n → Fin m → ℝ} {C : ℝ}
    {ε : Fin n → ℝ} (hε : IsSignVector ε) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hbound : ∀ (k : Fin n) (i : Fin m), |∑ j ∈ Finset.Iic k, ε j * v j i| ≤ C) :
    IsSdpPrefixSolution v C (fun j ↦ ε j • u) :=
  ⟨IsSignVector.norm_smul_eq_one hε hu, fun i k ↦
    (norm_prefixSum_smul_eq_abs v ε hu i k).trans_le (hbound k i)⟩

/-- Combinatorial prefix discrepancy at most `C` implies SDP prefix discrepancy at most `C` in
every positive ambient dimension `d > 0`. -/
theorem HasPrefixDiscrepancyAtMost.hasSdpPrefixDiscrepancyAtMost_of_pos
    {v : Fin n → Fin m → ℝ} {C : ℝ} (hv : HasPrefixDiscrepancyAtMost v C) (hd : 0 < d) :
    HasSdpPrefixDiscrepancyAtMost d v C := by
  obtain ⟨ε, hε, hbound⟩ := hasPrefixDiscrepancyAtMost_iff.mp hv
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  exact (IsSignVector.isSdpPrefixSolution_smul hε hu hbound).hasSdpPrefixDiscrepancyAtMost

/-- Unconditional relaxation bound: combinatorial prefix discrepancy at most `C` implies SDP
prefix discrepancy at most `C` in horizon dimension `n` (including when `n = 0`). -/
theorem HasPrefixDiscrepancyAtMost.hasSdpPrefixDiscrepancyAtMost_horizon
    {v : Fin n → Fin m → ℝ} {C : ℝ} (hv : HasPrefixDiscrepancyAtMost v C) :
    HasSdpPrefixDiscrepancyAtMost n v C :=
  (HasPrefixDiscrepancyAtMost.hasSdpPrefixDiscrepancyAtMost_of_pos hv zero_lt_one).to_horizon

end RankOne

section GreedyOneDim

/-- Recursive one-dimensional greedy signed prefix sum for `f : ℕ → ℝ`, defined by `S 0 = 0` and
`S (k + 1) = S k + ε k * f k`, where `ε k = -1` if `0 ≤ S k * f k` and `ε k = 1` otherwise. -/
noncomputable def greedyPrefixSum (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let s := greedyPrefixSum f k
    s + (if 0 ≤ s * f k then -1 else 1) * f k

/-- One-dimensional greedy sign choice `ε k ∈ {-1, 1}` at step `k` for `f : ℕ → ℝ`, equal to `-1`
when `0 ≤ greedyPrefixSum f k * f k` and `1` when `greedyPrefixSum f k * f k < 0`. -/
noncomputable def greedyPrefixSign (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if 0 ≤ greedyPrefixSum f k * f k then -1 else 1

/-- The greedy one-dimensional prefix sum vanishes at index `0`. -/
@[simp, grind =] lemma greedyPrefixSum_zero (f : ℕ → ℝ) :
    greedyPrefixSum f 0 = 0 := by
  unfold greedyPrefixSum
  rfl

/-- One-step recurrence for `PaperLib.Discrepancy.greedyPrefixSum`. -/
@[simp, grind =] lemma greedyPrefixSum_succ (f : ℕ → ℝ) (k : ℕ) :
    greedyPrefixSum f (k + 1) = greedyPrefixSum f k + greedyPrefixSign f k * f k := by
  conv_lhs => unfold greedyPrefixSum
  unfold greedyPrefixSign
  rfl

/-- When `0 ≤ greedyPrefixSum f k * f k`, the greedy sign choice is `-1`. -/
lemma greedyPrefixSign_of_mul_nonneg {f : ℕ → ℝ} {k : ℕ}
    (h : 0 ≤ greedyPrefixSum f k * f k) : greedyPrefixSign f k = -1 := by
  unfold greedyPrefixSign
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- When `greedyPrefixSum f k * f k < 0`, the greedy sign choice is `1`. -/
lemma greedyPrefixSign_of_mul_neg {f : ℕ → ℝ} {k : ℕ}
    (h : greedyPrefixSum f k * f k < 0) : greedyPrefixSign f k = 1 := by
  unfold greedyPrefixSign
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr h)

/-- Characterization of when `PaperLib.Discrepancy.greedyPrefixSign f k` equals `-1`. -/
lemma greedyPrefixSign_eq_neg_one_iff {f : ℕ → ℝ} {k : ℕ} :
    greedyPrefixSign f k = -1 ↔ 0 ≤ greedyPrefixSum f k * f k := by
  refine ⟨fun hsign ↦ ?_, greedyPrefixSign_of_mul_nonneg⟩
  by_contra! hlt
  rw [greedyPrefixSign_of_mul_neg hlt] at hsign
  norm_num at hsign

/-- Characterization of when `PaperLib.Discrepancy.greedyPrefixSign f k` equals `1`. -/
lemma greedyPrefixSign_eq_one_iff {f : ℕ → ℝ} {k : ℕ} :
    greedyPrefixSign f k = 1 ↔ greedyPrefixSum f k * f k < 0 := by
  refine ⟨fun hsign ↦ ?_, greedyPrefixSign_of_mul_neg⟩
  by_contra! hle
  rw [greedyPrefixSign_of_mul_nonneg hle] at hsign
  norm_num at hsign

/-- At index `0`, the greedy sign choice is `-1`. -/
@[simp] lemma greedyPrefixSign_zero (f : ℕ → ℝ) : greedyPrefixSign f 0 = -1 :=
  greedyPrefixSign_of_mul_nonneg (by simp)

/-- At index `1`, the greedy one-dimensional prefix sum equals `-f 0`. -/
lemma greedyPrefixSum_one (f : ℕ → ℝ) : greedyPrefixSum f 1 = -f 0 := by
  simp

/-- Explicit finite-sum representation `S k = ∑ j ∈ Finset.range k, ε j * f j` of
`PaperLib.Discrepancy.greedyPrefixSum`. -/
theorem greedyPrefixSum_eq_sum (f : ℕ → ℝ) (k : ℕ) :
    greedyPrefixSum f k = ∑ j ∈ Finset.range k, greedyPrefixSign f j * f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [greedyPrefixSum_succ, Finset.sum_range_succ, ih]

/-- Every greedy sign choice `PaperLib.Discrepancy.greedyPrefixSign f k` equals `1` or `-1`. -/
lemma greedyPrefixSign_eq_one_or_neg_one (f : ℕ → ℝ) (k : ℕ) :
    greedyPrefixSign f k = 1 ∨ greedyPrefixSign f k = -1 := by
  rcases lt_or_ge (greedyPrefixSum f k * f k) 0 with h | h
  · exact Or.inl (greedyPrefixSign_of_mul_neg h)
  · exact Or.inr (greedyPrefixSign_of_mul_nonneg h)

/-- The sequence `PaperLib.Discrepancy.greedyPrefixSign f` is a hypercube sign vector on `ℕ`. -/
lemma isSignVector_greedyPrefixSign (f : ℕ → ℝ) : IsSignVector (greedyPrefixSign f) :=
  isSignVector_iff.mpr (greedyPrefixSign_eq_one_or_neg_one f)

/-- Every greedy sign choice has absolute value `1`. -/
@[simp, grind =] lemma abs_greedyPrefixSign (f : ℕ → ℝ) (k : ℕ) :
    |greedyPrefixSign f k| = 1 :=
  (isSignVector_greedyPrefixSign f).abs_eq_one k

/-- Every greedy sign choice squares to `1`. -/
@[simp, grind =] lemma sq_greedyPrefixSign (f : ℕ → ℝ) (k : ℕ) :
    (greedyPrefixSign f k) ^ 2 = 1 :=
  (isSignVector_greedyPrefixSign f).sq_eq_one k

/-- Exact greedy sign cancellation identity: `S k * (ε k * f k) = -|S k * f k|`. -/
lemma greedyPrefixSum_mul_greedyPrefixSign_mul_eq_neg_abs (f : ℕ → ℝ) (k : ℕ) :
    greedyPrefixSum f k * (greedyPrefixSign f k * f k) = -|greedyPrefixSum f k * f k| := by
  have heq : greedyPrefixSum f k * (greedyPrefixSign f k * f k) =
      greedyPrefixSign f k * (greedyPrefixSum f k * f k) := by ring
  rw [heq]
  rcases lt_or_ge (greedyPrefixSum f k * f k) 0 with h | h
  · rw [greedyPrefixSign_of_mul_neg h, one_mul, abs_of_neg h, neg_neg]
  · rw [greedyPrefixSign_of_mul_nonneg h, abs_of_nonneg h, neg_one_mul]

/-- The greedy sign choice ensures `S k * (ε k * f k) ≤ 0` at every step `k`. -/
lemma greedyPrefixSum_mul_greedyPrefixSign_mul_nonpos (f : ℕ → ℝ) (k : ℕ) :
    greedyPrefixSum f k * (greedyPrefixSign f k * f k) ≤ 0 := by
  rw [greedyPrefixSum_mul_greedyPrefixSign_mul_eq_neg_abs]
  exact neg_nonpos.mpr (abs_nonneg _)

/-- Quadratic invariant for greedy one-dimensional sign balancing:
`(greedyPrefixSum f k) ^ 2 ≤ ∑ j ∈ Finset.range k, (f j) ^ 2` for all `k`. -/
theorem greedyPrefixSum_sq_le_sum_sq (f : ℕ → ℝ) (k : ℕ) :
    (greedyPrefixSum f k) ^ 2 ≤ ∑ j ∈ Finset.range k, (f j) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [greedyPrefixSum_succ, Finset.sum_range_succ]
    have hsq : (greedyPrefixSign f k * f k) ^ 2 = (f k) ^ 2 := by
      rw [mul_pow, (isSignVector_greedyPrefixSign f).sq_eq_one k, one_mul]
    have hexp : (greedyPrefixSum f k + greedyPrefixSign f k * f k) ^ 2 =
        (greedyPrefixSum f k) ^ 2 +
          2 * (greedyPrefixSum f k * (greedyPrefixSign f k * f k)) +
          (greedyPrefixSign f k * f k) ^ 2 := by ring
    linarith [ih, hsq, greedyPrefixSum_mul_greedyPrefixSign_mul_nonpos f k]

private lemma abs_add_le_of_mul_nonpos {s y C : ℝ} (hs : |s| ≤ C) (hy : |y| ≤ C)
    (hsy : s * y ≤ 0) : |s + y| ≤ C := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  rw [abs_le]
  rcases lt_trichotomy s 0 with hsn | rfl | hsp
  · have hy0 : 0 ≤ y := by
      by_contra! hyn
      linarith [mul_pos_of_neg_of_neg hsn hyn]
    constructor <;> linarith
  · constructor <;> linarith
  · have hy0 : y ≤ 0 := by
      by_contra! hyp
      linarith [mul_pos hsp hyp]
    constructor <;> linarith

/-- Uniform prefix bound for greedy one-dimensional sign balancing: if `0 ≤ C` and `|f j| ≤ C`
for all `j < k`, then `|greedyPrefixSum f k| ≤ C`. -/
theorem abs_greedyPrefixSum_le (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hf : ∀ j < k, |f j| ≤ C) : |greedyPrefixSum f k| ≤ C := by
  induction k with
  | zero => simpa only [greedyPrefixSum_zero, abs_zero] using hC
  | succ k ih =>
    have hprev : |greedyPrefixSum f k| ≤ C :=
      ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hy : |greedyPrefixSign f k * f k| ≤ C := by
      rw [(isSignVector_greedyPrefixSign f).abs_mul k (f k)]
      exact hf k (Nat.lt_succ_self k)
    rw [greedyPrefixSum_succ]
    exact abs_add_le_of_mul_nonpos hprev hy (greedyPrefixSum_mul_greedyPrefixSign_mul_nonpos f k)

/-- Finite-horizon greedy 1D sign balancing: every `a : Fin n → ℝ` with `|a j| ≤ C` (`0 ≤ C`)
admits a sign vector `ε ∈ {-1, 1}^n` such that `|∑ j ∈ Finset.Iic k, ε j * a j| ≤ C` for every
prefix `k : Fin n`. -/
theorem exists_isSignVector_abs_prefixSum_le {n : ℕ} (a : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ j : Fin n, |a j| ≤ C) :
    ∃ ε : Fin n → ℝ, IsSignVector ε ∧
      ∀ k : Fin n, |∑ j ∈ Finset.Iic k, ε j * a j| ≤ C := by
  -- Step 1: Extend `a` by zero to `ℕ` preserving the uniform bound `C`.
  let f : ℕ → ℝ := fun j ↦ if hj : j < n then a ⟨j, hj⟩ else 0
  have hf : ∀ j : ℕ, |f j| ≤ C := fun j ↦ by
    dsimp only [f]
    split_ifs with hj
    · exact ha ⟨j, hj⟩
    · simpa only [abs_zero] using hC
  -- Step 2: Restrict `greedyPrefixSign f` to `Fin n` and identify prefix sums via `Finset.Iic`.
  let ε : Fin n → ℝ := fun j ↦ greedyPrefixSign f j.1
  refine ⟨ε, (isSignVector_greedyPrefixSign f).comp Fin.val, fun k ↦ ?_⟩
  have hmap : (Finset.Iic k).map Fin.valEmbedding = Finset.range (k.1 + 1) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Iic, Fin.le_def, Fin.valEmbedding_apply,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨by rintro ⟨j, hjk, rfl⟩; exact hjk,
      fun hxk ↦ ⟨⟨x, Nat.lt_of_le_of_lt hxk k.isLt⟩, hxk, rfl⟩⟩
  have hsum : (∑ j ∈ Finset.Iic k, ε j * a j) = greedyPrefixSum f (k.1 + 1) := by
    calc
      ∑ j ∈ Finset.Iic k, ε j * a j
        = ∑ j ∈ Finset.Iic k, greedyPrefixSign f j.1 * f j.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hfj : f j.1 = a j := dite_eq_left j.isLt
            rw [hfj]
      _ = ∑ x ∈ (Finset.Iic k).map Fin.valEmbedding, greedyPrefixSign f x * f x :=
            (Finset.sum_map (Finset.Iic k) Fin.valEmbedding
              (fun x ↦ greedyPrefixSign f x * f x)).symm
      _ = ∑ x ∈ Finset.range (k.1 + 1), greedyPrefixSign f x * f x := by rw [hmap]
      _ = greedyPrefixSum f (k.1 + 1) := (greedyPrefixSum_eq_sum f (k.1 + 1)).symm
  rw [hsum]
  exact abs_greedyPrefixSum_le f hC (k.1 + 1) fun j _ ↦ hf j

end GreedyOneDim

section SingleRowAndStep

variable {m n : ℕ}

/-- Subsingleton-row combinatorial prefix bound: if `0 ≤ C`, `|v j i| ≤ C` for all `j, i`, and
`ι` is a subsingleton, then `v` has combinatorial prefix discrepancy at most `C`. -/
theorem hasPrefixDiscrepancyAtMost_of_abs_le_of_subsingleton {ι : Type*} [Subsingleton ι]
    {v : Fin n → ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ (j : Fin n) (i : ι), |v j i| ≤ C) :
    HasPrefixDiscrepancyAtMost v C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact hasPrefixDiscrepancyAtMost_iff.mpr
      ⟨fun _ ↦ 1, isSignVector_const_one (Fin n), fun _ i ↦ IsEmpty.elim hι i⟩
  · obtain ⟨ε, hε, hbound⟩ :=
      exists_isSignVector_abs_prefixSum_le (fun j : Fin n ↦ v j i₀) hC fun j ↦ hv j i₀
    exact hasPrefixDiscrepancyAtMost_iff.mpr
      ⟨ε, hε, fun k i ↦ Subsingleton.elim i i₀ ▸ hbound k⟩

/-- Single-row combinatorial prefix bound: if `0 ≤ C`, `|v j i| ≤ C` for all `j, i`, and
`m ≤ 1`, then `v` has combinatorial prefix discrepancy at most `C`. -/
theorem hasPrefixDiscrepancyAtMost_of_abs_le_of_le_one {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ (j : Fin n) (i : Fin m), |v j i| ≤ C) (hm : m ≤ 1) :
    HasPrefixDiscrepancyAtMost v C := by
  have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr hm
  exact hasPrefixDiscrepancyAtMost_of_abs_le_of_subsingleton hC hv

/-- Single-row SDP prefix bound: if `0 ≤ C`, `|v j i| ≤ C` for all `j, i`, and `m ≤ 1`, then `v`
has SDP prefix discrepancy at most `C` in dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_rows_le_one {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ (j : Fin n) (i : Fin m), |v j i| ≤ C) (hm : m ≤ 1) :
    HasSdpPrefixDiscrepancyAtMost n v C :=
  HasPrefixDiscrepancyAtMost.hasSdpPrefixDiscrepancyAtMost_horizon
    (hasPrefixDiscrepancyAtMost_of_abs_le_of_le_one hC hv hm)

/-- Single-step SDP prefix bound: if `0 ≤ C`, `|v j i| ≤ C` for all `j, i`, and `n ≤ 1`, then `v`
has SDP prefix discrepancy at most `C` in dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_horizon_le_one {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ (j : Fin n) (i : Fin m), |v j i| ≤ C) (hn : n ≤ 1) :
    HasSdpPrefixDiscrepancyAtMost n v C := by
  refine (hasSdpPrefixDiscrepancyAtMost_of_abs_le hC hv).mono ?_
  have hsqrt : √(n : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by exact_mod_cast hn)
  exact mul_le_of_le_one_right hC hsqrt

/-- Combined single-row or single-step SDP prefix bound: if `0 ≤ C`, `|v j i| ≤ C` for all
`j, i`, and `m ≤ 1 ∨ n ≤ 1`, then `v` has SDP prefix discrepancy at most `C` in dimension `n`. -/
theorem hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_le_one {v : Fin n → Fin m → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ (j : Fin n) (i : Fin m), |v j i| ≤ C) (hmn : m ≤ 1 ∨ n ≤ 1) :
    HasSdpPrefixDiscrepancyAtMost n v C :=
  hmn.elim (hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_rows_le_one hC hv)
    (hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_horizon_le_one hC hv)

/-- Every Komlós sequence with at most one row (`m ≤ 1`) has combinatorial prefix discrepancy at
most `1`. -/
theorem IsKomlosSeq.hasPrefixDiscrepancyAtMost_one_of_le_one {v : Fin n → Fin m → ℝ}
    (hv : IsKomlosSeq v) (hm : m ≤ 1) : HasPrefixDiscrepancyAtMost v 1 :=
  hasPrefixDiscrepancyAtMost_of_abs_le_of_le_one zero_le_one (fun j i ↦ hv.abs_le_one j i) hm

/-- When `m ≤ 1`, `1` is a valid prefix Komlós discrepancy bound at every horizon `n`. -/
theorem isPrefixKomlosBound_one_of_le_one (n : ℕ) {m : ℕ} (hm : m ≤ 1) :
    IsPrefixKomlosBound n m 1 :=
  isPrefixKomlosBound_iff.mpr fun _ hv ↦ IsKomlosSeq.hasPrefixDiscrepancyAtMost_one_of_le_one hv hm

/-- When `m ≤ 1`, the optimal prefix Komlós discrepancy is at most `1` at every horizon `n`. -/
theorem prefixKomlosDiscrepancy_le_one_of_le_one (n : ℕ) {m : ℕ} (hm : m ≤ 1) :
    prefixKomlosDiscrepancy n m ≤ 1 :=
  prefixKomlosDiscrepancy_le_of_isPrefixKomlosBound zero_le_one
    (isPrefixKomlosBound_one_of_le_one n hm)

/-- Every Komlós sequence with `m ≤ 1` has SDP prefix discrepancy at most `1` in dimension `n`. -/
theorem IsKomlosSeq.hasSdpPrefixDiscrepancyAtMost_one_of_rows_le_one {v : Fin n → Fin m → ℝ}
    (hv : IsKomlosSeq v) (hm : m ≤ 1) : HasSdpPrefixDiscrepancyAtMost n v 1 :=
  hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_rows_le_one zero_le_one
    (fun j i ↦ hv.abs_le_one j i) hm

/-- Every Komlós sequence of horizon `n ≤ 1` has SDP prefix discrepancy at most `1` in dimension
`n`. -/
theorem IsKomlosSeq.hasSdpPrefixDiscrepancyAtMost_one_of_horizon_le_one {v : Fin n → Fin m → ℝ}
    (hv : IsKomlosSeq v) (hn : n ≤ 1) : HasSdpPrefixDiscrepancyAtMost n v 1 :=
  hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_horizon_le_one zero_le_one
    (fun j i ↦ hv.abs_le_one j i) hn

/-- Every Komlós sequence with `m ≤ 1` or `n ≤ 1` has SDP prefix discrepancy at most `1` in
dimension `n`. -/
theorem IsKomlosSeq.hasSdpPrefixDiscrepancyAtMost_one {v : Fin n → Fin m → ℝ}
    (hv : IsKomlosSeq v) (hmn : m ≤ 1 ∨ n ≤ 1) : HasSdpPrefixDiscrepancyAtMost n v 1 :=
  hasSdpPrefixDiscrepancyAtMost_of_abs_le_of_le_one zero_le_one
    (fun j i ↦ hv.abs_le_one j i) hmn

end SingleRowAndStep

end GreedyBalancing

end PaperLib.Discrepancy
