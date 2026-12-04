/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import PaperLib.Probability.EmpiricalProcess.UniformStability

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Algorithmic Robustness, Classification Margin, and Argmax Classifiers

Canonical statistical learning definitions and foundational theorems for algorithmic robustness
(following H. Xu and S. Mannor, *Robustness and generalization*, Machine Learning 86, 391–423,
2012), Bretagnolle–Huber–Carol multinomial $L^1$ concentration, multi-cell algorithmic robustness
generalization bounds, metric classification margin in extended nonnegative reals, and finite-class
argmax classifiers, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Statistics.IsRobustPartition`: sample-independent $(K, \varepsilon)$-robust partition
  of a sample domain $S_{\mathrm{dom}}$ for a learning algorithm $A : (\mathrm{Fin}\,n \to Z) \to
  \Theta$ and loss $\ell$.
- `PaperLib.Statistics.IsAlgorithmicallyRobust`: existence of a $(K, \varepsilon)$-robust
  partition of $S_{\mathrm{dom}}$ for $(A, \ell)$.
- `PaperLib.Statistics.classificationMargin`: extended-real metric classification margin
  $\gamma_D(g; x_0, y_0) \in [0, \infty]$ of a classifier $g$ on $D$ at $(x_0, y_0)$.
- `PaperLib.Statistics.argmaxClassifier`: finite-class argmax decision rule selecting a class
  maximizing the score function $y \mapsto S(x, y)$.

## Main results

- **Algorithmic robustness API and covering criteria**:
  `PaperLib.Statistics.IsRobustPartition.subset`, `PaperLib.Statistics.isRobustPartition_iff`,
  `PaperLib.Statistics.isAlgorithmicallyRobust_iff`,
  `PaperLib.Statistics.isAlgorithmicallyRobust_mono_eps`,
  `PaperLib.Statistics.isAlgorithmicallyRobust_mono_K`,
  `PaperLib.Statistics.isRobustPartition_disjointed`,
  `PaperLib.Statistics.isAlgorithmicallyRobust_of_cover`,
  `PaperLib.Statistics.isAlgorithmicallyRobust_of_lipschitz_cover`,
  `PaperLib.Statistics.isAlgorithmicallyRobust_of_coveringNumber`.
- **Single-cell and multi-cell generalization bounds**:
  `PaperLib.Statistics.abs_empiricalRisk_sub_le_of_isAlgorithmicallyRobust_one`,
  `PaperLib.Statistics.abs_generalizationError_le_of_isAlgorithmicallyRobust_one`,
  `PaperLib.Statistics.abs_generalizationError_le_of_isRobustPartition`,
  `PaperLib.Statistics.measureReal_sum_abs_empiricalExpectation_sub_ge_le`,
  `PaperLib.Statistics.measureReal_abs_generalizationError_gt_le_of_isRobustPartition`,
  `PaperLib.Statistics.measureReal_abs_generalizationError_gt_le_of_coveringNumber`.
- **Classification margin API**: `PaperLib.Statistics.classificationMargin_def`,
  `PaperLib.Statistics.le_classificationMargin_of_forall`,
  `PaperLib.Statistics.classificationMargin_eq_zero_of_ne`,
  `PaperLib.Statistics.classificationMargin_const`,
  `PaperLib.Statistics.eq_of_edist_lt_classificationMargin`,
  `PaperLib.Statistics.classificationMargin_le_edist_of_ne`,
  `PaperLib.Statistics.classificationMargin_mono_set`.
- **Argmax classifier, Lipschitz margin, and half-space evaluation**:
  `PaperLib.Statistics.argmaxClassifier_def`, `PaperLib.Statistics.le_apply_argmaxClassifier`,
  `PaperLib.Statistics.argmaxClassifier_eq_of_strict_max`,
  `PaperLib.Statistics.argmaxClassifier_eq_iff_of_strict_max`,
  `PaperLib.Statistics.ofReal_le_classificationMargin_argmaxClassifier_of_lipschitz`,
  `PaperLib.Statistics.classificationMargin_halfSpace_euclidean`.

## References

- H. Xu and S. Mannor, *Robustness and generalization*, Machine Learning **86** (2012), no. 3,
  391–423, `doi:10.1007/s10994-011-5268-1` (arXiv:1005.2243).
- L. Devroye, L. Györfi, and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*,
  Applications of Mathematics, vol. 31, Springer, New York, 1996,
  `doi:10.1007/978-1-4612-0711-5`.

## Tags

algorithmic robustness, generalization error, covering number, Bretagnolle-Huber-Carol inequality,
classification margin, argmax classifier, Lipschitz loss
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.Statistics

/-! ### Algorithmic Robustness -/

section AlgorithmicRobustness

/-- A family `part : Fin K → Set Z` is a `(K, ε)`-robust partition of `S_dom` for learning
algorithm `A : (Fin n → Z) → Θ` and loss `ℓ` if it partitions `S_dom` into `K` pairwise disjoint
cells on each of which `ℓ (A S)` varies by at most `ε S` between any sample point `S i` and any
point `z` in the same cell whenever `S` lies in `S_dom`. -/
@[expose] def IsRobustPartition {n K : ℕ} {Z Θ : Type*}
    (S_dom : Set Z) (ℓ : Θ → Z → ℝ) (A : (Fin n → Z) → Θ) (part : Fin K → Set Z)
    (ε : (Fin n → Z) → ℝ) : Prop :=
  S_dom = ⋃ k, part k ∧
  Pairwise (fun k₁ k₂ ↦ Disjoint (part k₁) (part k₂)) ∧
  ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
    ∀ k : Fin K, ∀ i : Fin n, ∀ z : Z, S i ∈ part k → z ∈ part k →
      |ℓ (A S) (S i) - ℓ (A S) z| ≤ ε S

/-- Every cell of a robust partition of `S_dom` is a subset of `S_dom`. -/
theorem IsRobustPartition.subset {n K : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {part : Fin K → Set Z}
    {ε : (Fin n → Z) → ℝ} (h : IsRobustPartition S_dom ℓ A part ε) (k : Fin K) :
    part k ⊆ S_dom := by
  rw [h.1]
  exact Set.subset_iUnion part k

/-- Characterization of `PaperLib.Statistics.IsRobustPartition`. -/
theorem isRobustPartition_iff {n K : ℕ} {Z Θ : Type*}
    (S_dom : Set Z) (ℓ : Θ → Z → ℝ) (A : (Fin n → Z) → Θ) (part : Fin K → Set Z)
    (ε : (Fin n → Z) → ℝ) :
    IsRobustPartition S_dom ℓ A part ε ↔
      S_dom = ⋃ k, part k ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (part k₁) (part k₂)) ∧
      ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
        ∀ k : Fin K, ∀ i : Fin n, ∀ z : Z, S i ∈ part k → z ∈ part k →
          |ℓ (A S) (S i) - ℓ (A S) z| ≤ ε S :=
  Iff.rfl

/-- A learning algorithm `A : (Fin n → Z) → Θ` is `(K, ε)`-algorithmically robust on `S_dom`
with respect to loss `ℓ` if there exists a sample-independent `(K, ε)`-robust partition of
`S_dom` for `(A, ℓ)`. -/
@[expose] def IsAlgorithmicallyRobust {n : ℕ} {Z Θ : Type*}
    (S_dom : Set Z) (ℓ : Θ → Z → ℝ) (A : (Fin n → Z) → Θ) (K : ℕ)
    (ε : (Fin n → Z) → ℝ) : Prop :=
  ∃ part : Fin K → Set Z, IsRobustPartition S_dom ℓ A part ε

/-- Characterization of `PaperLib.Statistics.IsAlgorithmicallyRobust` in terms of an explicit
robust partition. -/
theorem isAlgorithmicallyRobust_iff {n : ℕ} {Z Θ : Type*}
    (S_dom : Set Z) (ℓ : Θ → Z → ℝ) (A : (Fin n → Z) → Θ) (K : ℕ)
    (ε : (Fin n → Z) → ℝ) :
    IsAlgorithmicallyRobust S_dom ℓ A K ε ↔
      ∃ part : Fin K → Set Z, IsRobustPartition S_dom ℓ A part ε :=
  Iff.rfl

/-- Increasing the loss tolerance on samples in `S_dom` preserves algorithmic robustness. -/
theorem isAlgorithmicallyRobust_mono_eps {n : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {K : ℕ} {ε₁ ε₂ : (Fin n → Z) → ℝ}
    (h : IsAlgorithmicallyRobust S_dom ℓ A K ε₁)
    (hε : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → ε₁ S ≤ ε₂ S) :
    IsAlgorithmicallyRobust S_dom ℓ A K ε₂ := by
  rcases h with ⟨part, hcov, hdisj, hbound⟩
  exact ⟨part, hcov, hdisj, fun S hS k i z hSi hzk ↦
    (hbound S hS k i z hSi hzk).trans (hε S hS)⟩

private theorem isRobustPartition_pad {n K₁ K₂ : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {part : Fin K₁ → Set Z}
    {ε : (Fin n → Z) → ℝ} (h : IsRobustPartition S_dom ℓ A part ε) (hK : K₁ ≤ K₂) :
    IsRobustPartition S_dom ℓ A
      (fun k : Fin K₂ ↦ if hk : k.val < K₁ then part ⟨k.val, hk⟩ else ∅) ε := by
  rcases h with ⟨hcov, hdisj, hbound⟩
  let part' : Fin K₂ → Set Z := fun k ↦ if hk : k.val < K₁ then part ⟨k.val, hk⟩ else ∅
  have hsub' : ∀ k, part' k ⊆ S_dom := fun k ↦ by
    by_cases hk : k.val < K₁
    · simp only [part', hk, ↓reduceDIte]
      rw [hcov]
      exact Set.subset_iUnion part ⟨k.val, hk⟩
    · simp [part', hk]
  refine ⟨?_, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ (Set.iUnion_subset hsub')
    intro z hz
    rw [hcov] at hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨⟨k.val, lt_of_lt_of_le k.isLt hK⟩, by simpa [part', k.isLt] using hk⟩
  · intro k₁ k₂ hne
    dsimp only [part']
    by_cases h1 : k₁.val < K₁ <;> by_cases h2 : k₂.val < K₁
    · simp only [h1, h2, ↓reduceDIte]
      exact hdisj (by simpa [Fin.ext_iff] using hne)
    · simp [h2]
    · simp [h1]
    · simp [h1]
  · intro S hS k i z hSi hzk
    dsimp only [part'] at hSi hzk
    by_cases hk : k.val < K₁
    · simp only [hk, ↓reduceDIte] at hSi hzk
      exact hbound S hS ⟨k.val, hk⟩ i z hSi hzk
    · simp [hk] at hzk

/-- Increasing the number of partition cells preserves algorithmic robustness by padding with
empty cells. -/
theorem isAlgorithmicallyRobust_mono_K {n : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {K₁ K₂ : ℕ}
    {ε : (Fin n → Z) → ℝ} (h : IsAlgorithmicallyRobust S_dom ℓ A K₁ ε) (hK : K₁ ≤ K₂) :
    IsAlgorithmicallyRobust S_dom ℓ A K₂ ε := by
  rcases h with ⟨part, hpart⟩
  exact ⟨_, isRobustPartition_pad hpart hK⟩

/-- Disjointifying a finite cover of `S_dom` on whose cells the loss varies by at most `ε S`
yields a `(K, ε)`-robust partition of `S_dom`. -/
theorem isRobustPartition_disjointed {n K : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {ε : (Fin n → Z) → ℝ}
    (cover : Fin K → Set Z) (hcov : S_dom ⊆ ⋃ k, cover k)
    (hvar : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      ∀ k : Fin K, ∀ z₁ ∈ S_dom, ∀ z₂ ∈ S_dom,
        z₁ ∈ cover k → z₂ ∈ cover k → |ℓ (A S) z₁ - ℓ (A S) z₂| ≤ ε S) :
    IsRobustPartition S_dom ℓ A (disjointed (fun k ↦ S_dom ∩ cover k)) ε := by
  refine ⟨?_, disjoint_disjointed _, fun S hS k i z hSi hzk ↦ ?_⟩
  · rw [iUnion_disjointed, ← Set.inter_iUnion, Set.inter_eq_left.mpr hcov]
  · exact hvar S hS k (S i) (disjointed_subset _ k hSi).1 z (disjointed_subset _ k hzk).1
      (disjointed_subset _ k hSi).2 (disjointed_subset _ k hzk).2

/-- Any finite cover of `S_dom` on whose cells the loss varies by at most `ε S` induces a
pairwise disjoint partition witnessing `(K, ε)`-algorithmic robustness. -/
theorem isAlgorithmicallyRobust_of_cover {n : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {K : ℕ} {ε : (Fin n → Z) → ℝ}
    (cover : Fin K → Set Z) (hcov : S_dom ⊆ ⋃ k, cover k)
    (hvar : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      ∀ k : Fin K, ∀ z₁ ∈ S_dom, ∀ z₂ ∈ S_dom,
        z₁ ∈ cover k → z₂ ∈ cover k → |ℓ (A S) z₁ - ℓ (A S) z₂| ≤ ε S) :
    IsAlgorithmicallyRobust S_dom ℓ A K ε :=
  ⟨_, isRobustPartition_disjointed cover hcov hvar⟩

private theorem isRobustPartition_of_lipschitz_cover {n : ℕ} {Z Θ : Type*} [PseudoMetricSpace Z]
    {S_dom C : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {ρ : ℝ≥0}
    {L : (Fin n → Z) → ℝ≥0} {K : ℕ}
    (hC_fin : C.Finite) (hC_card : C.ncard ≤ K)
    (hcov : Metric.IsCover ρ S_dom C)
    (hlip : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      LipschitzOnWith (L S) (ℓ (A S)) S_dom) :
    let e : Fin C.ncard ≃ hC_fin.toFinset :=
      (Fintype.equivFinOfCardEq
        (by rw [Fintype.card_coe, Set.ncard_eq_toFinset_card C hC_fin])).symm
    let part₀ : Fin C.ncard → Set Z :=
      disjointed (fun k ↦ S_dom ∩ Metric.closedBall (e k).1 (ρ : ℝ))
    IsRobustPartition S_dom ℓ A
      (fun k : Fin K ↦ if hk : k.val < C.ncard then part₀ ⟨k.val, hk⟩ else ∅)
      (fun S ↦ 2 * (L S : ℝ) * (ρ : ℝ)) := by
  classical
  have hcard : Fintype.card hC_fin.toFinset = C.ncard := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card C hC_fin]
  let e : Fin C.ncard ≃ hC_fin.toFinset := (Fintype.equivFinOfCardEq hcard).symm
  let cover : Fin C.ncard → Set Z := fun k ↦ Metric.closedBall (e k).1 (ρ : ℝ)
  have hcov' : S_dom ⊆ ⋃ k, cover k := by
    intro z hz
    rcases Set.mem_iUnion₂.mp ((Metric.isCover_iff_subset_iUnion_closedBall.mp hcov) hz) with
      ⟨c, hc, hzc⟩
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨c, hC_fin.mem_toFinset.mpr hc⟩, by simpa [cover] using hzc⟩
  have hvar : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      ∀ k : Fin C.ncard, ∀ z₁ ∈ S_dom, ∀ z₂ ∈ S_dom,
        z₁ ∈ cover k → z₂ ∈ cover k →
          |ℓ (A S) z₁ - ℓ (A S) z₂| ≤ 2 * (L S : ℝ) * (ρ : ℝ) := by
    intro S hS k z₁ hz₁ z₂ hz₂ h₁ h₂
    have hdist : dist z₁ z₂ ≤ 2 * (ρ : ℝ) := by
      have hd₁ : dist z₁ (e k).1 ≤ (ρ : ℝ) := Metric.mem_closedBall.mp h₁
      have hd₂ : dist z₂ (e k).1 ≤ (ρ : ℝ) := Metric.mem_closedBall.mp h₂
      calc
        dist z₁ z₂ ≤ dist z₁ (e k).1 + dist (e k).1 z₂ := dist_triangle z₁ (e k).1 z₂
        _ = dist z₁ (e k).1 + dist z₂ (e k).1 := by rw [dist_comm (e k).1 z₂]
        _ ≤ (ρ : ℝ) + (ρ : ℝ) := add_le_add hd₁ hd₂
        _ = 2 * (ρ : ℝ) := by ring
    have hlip_dist : |ℓ (A S) z₁ - ℓ (A S) z₂| ≤ (L S : ℝ) * dist z₁ z₂ := by
      simpa [Real.dist_eq] using (hlip S hS).dist_le_mul z₁ hz₁ z₂ hz₂
    calc
      |ℓ (A S) z₁ - ℓ (A S) z₂| ≤ (L S : ℝ) * dist z₁ z₂ := hlip_dist
      _ ≤ (L S : ℝ) * (2 * (ρ : ℝ)) := by gcongr
      _ = 2 * (L S : ℝ) * (ρ : ℝ) := by ring
  exact isRobustPartition_pad (isRobustPartition_disjointed cover hcov' hvar) hC_card

/-- If `S_dom` admits a finite `ρ`-cover `C` of cardinality at most `K` and `z ↦ ℓ (A S) z` is
`L S`-Lipschitz on `S_dom` for every sample `S` in `S_dom`, then `A` is
`(K, fun S ↦ 2 * L S * ρ)`-algorithmically robust. -/
theorem isAlgorithmicallyRobust_of_lipschitz_cover {n : ℕ} {Z Θ : Type*} [PseudoMetricSpace Z]
    {S_dom C : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {ρ : ℝ≥0}
    {L : (Fin n → Z) → ℝ≥0} {K : ℕ}
    (hC_fin : C.Finite) (hC_card : C.ncard ≤ K) (hcov : Metric.IsCover ρ S_dom C)
    (hlip : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      LipschitzOnWith (L S) (ℓ (A S)) S_dom) :
    IsAlgorithmicallyRobust S_dom ℓ A K (fun S ↦ 2 * (L S : ℝ) * (ρ : ℝ)) :=
  ⟨_, isRobustPartition_of_lipschitz_cover hC_fin hC_card hcov hlip⟩

/-- If the `ρ`-covering number of `S_dom` is at most `K` and `z ↦ ℓ (A S) z` is `L S`-Lipschitz
on `S_dom` for every sample `S` in `S_dom`, then `A` is
`(K, fun S ↦ 2 * L S * ρ)`-algorithmically robust. -/
theorem isAlgorithmicallyRobust_of_coveringNumber {n : ℕ} {Z Θ : Type*} [PseudoMetricSpace Z]
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {ρ : ℝ≥0}
    {L : (Fin n → Z) → ℝ≥0} {K : ℕ}
    (hcov : Metric.coveringNumber ρ S_dom ≤ K)
    (hlip : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      LipschitzOnWith (L S) (ℓ (A S)) S_dom) :
    IsAlgorithmicallyRobust S_dom ℓ A K (fun S ↦ 2 * (L S : ℝ) * (ρ : ℝ)) := by
  have hne : Metric.coveringNumber ρ S_dom ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top K) hcov
  obtain ⟨C, _, hC_fin, hC_cov, hC_encard⟩ := Metric.exists_set_encard_eq_coveringNumber hne
  have hC_card : C.ncard ≤ K := by
    have hle : (C.ncard : ℕ∞) ≤ (K : ℕ∞) := by
      rw [hC_fin.cast_ncard_eq, hC_encard]
      exact hcov
    exact Nat.cast_le.mp hle
  exact isAlgorithmicallyRobust_of_lipschitz_cover hC_fin hC_card hC_cov hlip

/-- For a single-cell `(1, ε)`-algorithmically robust algorithm on a nonempty sample contained in
`S_dom`, the empirical risk deviates from `ℓ (A S) z` by at most `ε S` for every `z ∈ S_dom`. -/
theorem abs_empiricalRisk_sub_le_of_isAlgorithmicallyRobust_one {n : ℕ} {Z Θ : Type*}
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {ε : (Fin n → Z) → ℝ}
    (hn : 0 < n) {S : Fin n → Z} (hS : ∀ i : Fin n, S i ∈ S_dom)
    (hrob : IsAlgorithmicallyRobust S_dom ℓ A 1 ε) {z : Z} (hz : z ∈ S_dom) :
    |PaperLib.ProbabilityTheory.empiricalRisk ℓ (A S) S - ℓ (A S) z| ≤ ε S := by
  rcases hrob with ⟨part, hcov, _, hbound⟩
  have hpart0 : part 0 = S_dom := by
    rw [hcov]
    ext x
    simp
  have hpt : ∀ i : Fin n, |ℓ (A S) (S i) - ℓ (A S) z| ≤ ε S := fun i ↦
    hbound S hS 0 i z (hpart0.symm ▸ hS i) (hpart0.symm ▸ hz)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hdiff :
      PaperLib.ProbabilityTheory.empiricalRisk ℓ (A S) S - ℓ (A S) z =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (ℓ (A S) (S i) - ℓ (A S) z) := by
    rw [PaperLib.ProbabilityTheory.empiricalRisk_apply, Fintype.card_fin,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    field_simp [hn_ne]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc
    (n : ℝ)⁻¹ * |∑ i : Fin n, (ℓ (A S) (S i) - ℓ (A S) z)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |ℓ (A S) (S i) - ℓ (A S) z| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, ε S := by
          gcongr with i
          exact hpt i
    _ = ε S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]

/-- For a `(1, ε)`-algorithmically robust algorithm on a nonempty sample in `S_dom`, the
generalization error with respect to any probability measure supported on `S_dom` is bounded
in absolute value by `ε S`. -/
theorem abs_generalizationError_le_of_isAlgorithmicallyRobust_one {n : ℕ} {Z Θ : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {ε : (Fin n → Z) → ℝ}
    (hn : 0 < n) {S : Fin n → Z} (hS : ∀ i : Fin n, S i ∈ S_dom)
    (hD : ∀ᵐ z ∂D, z ∈ S_dom) (hint : Integrable (ℓ (A S)) D)
    (hrob : IsAlgorithmicallyRobust S_dom ℓ A 1 ε) :
    |PaperLib.ProbabilityTheory.generalizationError D ℓ A S| ≤ ε S := by
  have hgen :
      PaperLib.ProbabilityTheory.generalizationError D ℓ A S =
        ∫ z, (ℓ (A S) z - PaperLib.ProbabilityTheory.empiricalRisk ℓ (A S) S) ∂D := by
    rw [PaperLib.ProbabilityTheory.generalizationError_apply,
      _root_.ProbabilityTheory.populationRisk_apply, integral_sub hint (integrable_const _)]
    simp
  rw [hgen]
  have hae :
      ∀ᵐ z ∂D, |ℓ (A S) z - PaperLib.ProbabilityTheory.empiricalRisk ℓ (A S) S| ≤ ε S := by
    filter_upwards [hD] with z hz
    rw [abs_sub_comm]
    exact abs_empiricalRisk_sub_le_of_isAlgorithmicallyRobust_one hn hS hrob hz
  calc
    |∫ z, (ℓ (A S) z - PaperLib.ProbabilityTheory.empiricalRisk ℓ (A S) S) ∂D|
        ≤ ∫ z, |ℓ (A S) z - PaperLib.ProbabilityTheory.empiricalRisk ℓ (A S) S| ∂D :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _z, ε S ∂D :=
          integral_mono_ae (hint.sub (integrable_const _)).abs (integrable_const _) hae
    _ = ε S := by simp

private theorem sum_measureReal_eq_one {K : ℕ} {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {part : Fin K → Set Z}
    (hpart_meas : ∀ k, MeasurableSet (part k))
    (hpart_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (part k₁) (part k₂)))
    (hpart_ae : ∀ᵐ z ∂D, z ∈ ⋃ k, part k) :
    ∑ k : Fin K, D.real (part k) = 1 := by
  have hUnion : D (⋃ k, part k) = 1 := by
    rw [← measure_univ (μ := D)]
    exact measure_congr (ae_eq_univ.mpr hpart_ae)
  have hdisj_on : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint part :=
    fun k₁ _ k₂ _ hne ↦ hpart_disj hne
  have hmeas_sum : (∑ k : Fin K, D (part k)) = 1 := by
    rw [← measure_biUnion_finset hdisj_on (fun k _ ↦ hpart_meas k)]
    simpa only [Finset.mem_univ, Set.iUnion_true] using hUnion
  have hreal : (∑ k : Fin K, D (part k)).toReal = ∑ k : Fin K, D.real (part k) :=
    ENNReal.toReal_sum (fun k _ ↦ measure_ne_top D (part k))
  rw [← hreal, hmeas_sum, ENNReal.toReal_one]

/-- Deterministic multi-cell generalization decomposition: for any measurable `(K, ε)`-robust
partition of `S_dom` and any sample `S` in `S_dom` with `D`-integrable loss bounded in `[a, b]`
on `S_dom`, the generalization error is bounded by `ε S` plus `((b - a) / 2)` times the `L¹`
discrepancy between the population and empirical cell probabilities. -/
theorem abs_generalizationError_le_of_isRobustPartition {n K : ℕ} {Z Θ : Type*}
    [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D]
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {part : Fin K → Set Z}
    {ε : (Fin n → Z) → ℝ} {a b : ℝ}
    (hn : 0 < n) (hpart : IsRobustPartition S_dom ℓ A part ε)
    (hpart_meas : ∀ k, MeasurableSet (part k)) (hD : ∀ᵐ z ∂D, z ∈ S_dom)
    {S : Fin n → Z} (hS : ∀ i : Fin n, S i ∈ S_dom) (hint : Integrable (ℓ (A S)) D)
    (ha : ∀ z ∈ S_dom, a ≤ ℓ (A S) z) (hb : ∀ z ∈ S_dom, ℓ (A S) z ≤ b) :
    |PaperLib.ProbabilityTheory.generalizationError D ℓ A S| ≤
      ε S + ((b - a) / 2) *
        ∑ k : Fin K, |D.real (part k) -
          _root_.ProbabilityTheory.empiricalExpectation S
            ((part k).indicator (fun _ ↦ (1 : ℝ)))| := by
  classical
  rcases hpart with ⟨hcov, hdisj, hbound⟩
  have hε_nonneg : 0 ≤ ε S := by
    let i₀ : Fin n := ⟨0, hn⟩
    have hi₀ : S i₀ ∈ ⋃ k, part k := hcov ▸ hS i₀
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi₀
    have h0 := hbound S hS k i₀ (S i₀) hk hk
    simpa using h0
  let m : ℝ := (a + b) / 2
  let f : Z → ℝ := fun z ↦ ℓ (A S) z - m
  have hf_int : Integrable f D := hint.sub (integrable_const m)
  have hf_bdd : ∀ z ∈ S_dom, |f z| ≤ (b - a) / 2 := fun z hz ↦ by
    dsimp only [f, m]
    exact abs_le.mpr ⟨by linarith [ha z hz, hb z hz], by linarith [ha z hz, hb z hz]⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hgen_shift :
      PaperLib.ProbabilityTheory.generalizationError D ℓ A S =
        (∫ z, f z ∂D) - (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) := by
    rw [PaperLib.ProbabilityTheory.generalizationError_apply,
      _root_.ProbabilityTheory.populationRisk_apply,
      PaperLib.ProbabilityTheory.empiricalRisk_apply, Fintype.card_fin]
    have hint_f : ∫ z, f z ∂D = (∫ z, ℓ (A S) z ∂D) - m := by
      simp [f, integral_sub hint (integrable_const m)]
    have hsum_f : (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i) =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (A S) (S i)) - m := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [hn_ne]
    rw [hint_f, hsum_f]
    ring
  have hpart_ae : ∀ᵐ z ∂D, z ∈ ⋃ k, part k := hcov ▸ hD
  have hsum_real : ∑ k : Fin K, D.real (part k) = 1 :=
    sum_measureReal_eq_one D hpart_meas hdisj hpart_ae
  have hint_decomp : ∫ z, f z ∂D = ∑ k : Fin K, ∫ z in part k, f z ∂D := by
    have hae_univ : (⋃ k, part k : Set Z) =ᵐ[D] Set.univ := ae_eq_univ.mpr hpart_ae
    rw [← setIntegral_univ (μ := D) (f := f), ← setIntegral_congr_set hae_univ]
    exact integral_iUnion_fintype hpart_meas hdisj (fun _ ↦ hf_int.integrableOn)
  let I : Fin K → Finset (Fin n) := fun k ↦ Finset.univ.filter (fun i : Fin n ↦ S i ∈ part k)
  have hsum_decomp : ∑ i : Fin n, f (S i) = ∑ k : Fin K, ∑ i ∈ I k, f (S i) := by
    have hswap : ∑ k : Fin K, ∑ i ∈ I k, f (S i) =
        ∑ i : Fin n, ∑ k : Fin K, if S i ∈ part k then f (S i) else 0 := by
      simp only [I, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : S i ∈ ⋃ k, part k := hcov ▸ hS i
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hi
    symm
    refine (Finset.sum_eq_single k₀ ?_ (fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim)).trans ?_
    · intro k _ hkne
      have hnot : S i ∉ part k := fun hmem ↦ (hdisj hkne).le_bot ⟨hmem, hk₀⟩
      simp [hnot]
    · simp [hk₀]
  have hp_hat : ∀ k : Fin K,
      _root_.ProbabilityTheory.empiricalExpectation S ((part k).indicator (fun _ ↦ (1 : ℝ))) =
        (n : ℝ)⁻¹ * ((I k).card : ℝ) := by
    intro k
    rw [_root_.ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
    congr 1
    simp only [I, Set.indicator_apply, Finset.sum_boole]
  have hcell_bound : ∀ k : Fin K,
      |(∫ z in part k, f z ∂D) - (n : ℝ)⁻¹ * ∑ i ∈ I k, f (S i)| ≤
        D.real (part k) * ε S +
          ((b - a) / 2) * |D.real (part k) -
            _root_.ProbabilityTheory.empiricalExpectation S
              ((part k).indicator (fun _ ↦ (1 : ℝ)))| := by
    intro k
    rw [hp_hat k]
    by_cases hIk : (I k).Nonempty
    · let c : ℝ := ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, f (S i)
      have hcard_pos : (0 : ℝ) < ((I k).card : ℝ) := Nat.cast_pos.mpr hIk.card_pos
      have hcard_ne : ((I k).card : ℝ) ≠ 0 := hcard_pos.ne'
      have hc_eq : (n : ℝ)⁻¹ * ∑ i ∈ I k, f (S i) = ((n : ℝ)⁻¹ * ((I k).card : ℝ)) * c := by
        simp only [c]
        field_simp [hcard_ne, hn_ne]
      have hc_bdd : |c| ≤ (b - a) / 2 := by
        rw [show c = ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, f (S i) from rfl,
          abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc
          ((I k).card : ℝ)⁻¹ * |∑ i ∈ I k, f (S i)|
              ≤ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, |f (S i)| := by
                gcongr
                exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ((I k).card : ℝ)⁻¹ * ∑ _i ∈ I k, ((b - a) / 2) := by
                gcongr with i hi
                exact hf_bdd (S i) (hS i)
          _ = (b - a) / 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                field_simp [hcard_ne]
      have hcell_osc : ∀ z ∈ part k, |f z - c| ≤ ε S := by
        intro z hz
        have hdiff_c : f z - c = ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (f z - f (S i)) := by
          simp only [c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
          field_simp [hcard_ne]
        rw [hdiff_c, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc
          ((I k).card : ℝ)⁻¹ * |∑ i ∈ I k, (f z - f (S i))|
              ≤ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, |f z - f (S i)| := by
                gcongr
                exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ((I k).card : ℝ)⁻¹ * ∑ _i ∈ I k, ε S := by
                gcongr with i hi
                have hi_mem : S i ∈ part k := (Finset.mem_filter.mp hi).2
                have hfz : f z - f (S i) = -(ℓ (A S) (S i) - ℓ (A S) z) := by
                  dsimp only [f]
                  ring
                rw [hfz, abs_neg]
                exact hbound S hS k i z hi_mem hz
          _ = ε S := by
                rw [Finset.sum_const, nsmul_eq_mul]
                field_simp [hcard_ne]
      have hsplit :
          (∫ z in part k, f z ∂D) - ((n : ℝ)⁻¹ * ((I k).card : ℝ)) * c =
            (∫ z in part k, (f z - c) ∂D) +
              (D.real (part k) - (n : ℝ)⁻¹ * ((I k).card : ℝ)) * c := by
        have hint_c : ∫ _z in part k, c ∂D = D.real (part k) * c := by
          rw [setIntegral_const, smul_eq_mul]
        rw [integral_sub hf_int.integrableOn (integrableOn_const (hs := measure_ne_top D (part k))),
          hint_c]
        ring
      have hint_diff : |∫ z in part k, (f z - c) ∂D| ≤ D.real (part k) * ε S := by
        have hae_k : ∀ᵐ z ∂(D.restrict (part k)), |f z - c| ≤ ε S := by
          rw [ae_restrict_iff' (hpart_meas k)]
          exact Filter.Eventually.of_forall hcell_osc
        have hint_sub : Integrable (fun z ↦ f z - c) (D.restrict (part k)) :=
          (hf_int.integrableOn).sub (integrableOn_const (hs := measure_ne_top D (part k)))
        calc
          |∫ z in part k, (f z - c) ∂D|
              ≤ ∫ z in part k, |f z - c| ∂D := abs_integral_le_integral_abs
          _ ≤ ∫ _z in part k, ε S ∂D :=
                integral_mono_ae hint_sub.abs
                  (integrableOn_const (hs := measure_ne_top D (part k))) hae_k
          _ = D.real (part k) * ε S := by
                rw [setIntegral_const, smul_eq_mul]
      rw [hc_eq, hsplit]
      calc
        |(∫ z in part k, (f z - c) ∂D) +
            (D.real (part k) - (n : ℝ)⁻¹ * ((I k).card : ℝ)) * c|
            ≤ |∫ z in part k, (f z - c) ∂D| +
                |(D.real (part k) - (n : ℝ)⁻¹ * ((I k).card : ℝ)) * c| := abs_add_le _ _
        _ = |∫ z in part k, (f z - c) ∂D| +
              |D.real (part k) - (n : ℝ)⁻¹ * ((I k).card : ℝ)| * |c| := by rw [abs_mul]
        _ ≤ D.real (part k) * ε S +
              |D.real (part k) - (n : ℝ)⁻¹ * ((I k).card : ℝ)| * ((b - a) / 2) := by
                gcongr
        _ = D.real (part k) * ε S +
              ((b - a) / 2) * |D.real (part k) - (n : ℝ)⁻¹ * ((I k).card : ℝ)| := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hIk
      simp only [hIk, Finset.sum_empty, mul_zero, sub_zero, Finset.card_empty, Nat.cast_zero]
      have hae_k : ∀ᵐ z ∂(D.restrict (part k)), |f z| ≤ (b - a) / 2 := by
        rw [ae_restrict_iff' (hpart_meas k)]
        exact Filter.Eventually.of_forall fun z hz ↦
          hf_bdd z (hcov ▸ Set.mem_iUnion.mpr ⟨k, hz⟩)
      have hint_k : |∫ z in part k, f z ∂D| ≤ D.real (part k) * ((b - a) / 2) := by
        calc
          |∫ z in part k, f z ∂D|
              ≤ ∫ z in part k, |f z| ∂D := abs_integral_le_integral_abs
          _ ≤ ∫ _z in part k, ((b - a) / 2) ∂D :=
                integral_mono_ae hf_int.integrableOn.abs
                  (integrableOn_const (hs := measure_ne_top D (part k))) hae_k
          _ = D.real (part k) * ((b - a) / 2) := by
                rw [setIntegral_const, smul_eq_mul]
      have hD_nonneg : 0 ≤ D.real (part k) := measureReal_nonneg
      calc
        |∫ z in part k, f z ∂D| ≤ D.real (part k) * ((b - a) / 2) := hint_k
        _ ≤ D.real (part k) * ε S + ((b - a) / 2) * |D.real (part k)| := by
              rw [abs_of_nonneg hD_nonneg]
              nlinarith [mul_nonneg hD_nonneg hε_nonneg]
  rw [hgen_shift, hint_decomp, hsum_decomp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ k : Fin K, ((∫ z in part k, f z ∂D) - (n : ℝ)⁻¹ * ∑ i ∈ I k, f (S i))|
        ≤ ∑ k : Fin K, |(∫ z in part k, f z ∂D) - (n : ℝ)⁻¹ * ∑ i ∈ I k, f (S i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin K, (D.real (part k) * ε S +
          ((b - a) / 2) * |D.real (part k) -
            _root_.ProbabilityTheory.empiricalExpectation S
              ((part k).indicator (fun _ ↦ (1 : ℝ)))|) :=
          Finset.sum_le_sum fun k _ ↦ hcell_bound k
    _ = (∑ k : Fin K, D.real (part k)) * ε S +
          ((b - a) / 2) * ∑ k : Fin K, |D.real (part k) -
            _root_.ProbabilityTheory.empiricalExpectation S
              ((part k).indicator (fun _ ↦ (1 : ℝ)))| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = ε S + ((b - a) / 2) * ∑ k : Fin K, |D.real (part k) -
          _root_.ProbabilityTheory.empiricalExpectation S
            ((part k).indicator (fun _ ↦ (1 : ℝ)))| := by
          rw [hsum_real, one_mul]

/-- **Bretagnolle–Huber–Carol multinomial `L¹` concentration inequality**: for a probability
measure `D` supported almost everywhere on a finite measurable partition `(part k)_{k ∈ Fin K}`,
the `L¹` deviation between the empirical and population cell probabilities exceeds `t ≥ 0` with
`D^{\otimes n}`-probability at most `2^K * exp (-n * t^2 / 2)`. -/
theorem measureReal_sum_abs_empiricalExpectation_sub_ge_le {n K : ℕ} {Z : Type*}
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (hn : 0 < n) {part : Fin K → Set Z} (hpart_meas : ∀ k, MeasurableSet (part k))
    (hpart_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (part k₁) (part k₂)))
    (hpart_ae : ∀ᵐ z ∂D, z ∈ ⋃ k, part k) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ D).real
      {S : Fin n → Z | t ≤ ∑ k : Fin K,
        |_root_.ProbabilityTheory.empiricalExpectation S
            ((part k).indicator (fun _ ↦ (1 : ℝ))) - D.real (part k)|} ≤
      (2 : ℝ) ^ K * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ D
  let pEmp : (Fin n → Z) → Fin K → ℝ := fun S k ↦
    _root_.ProbabilityTheory.empiricalExpectation S ((part k).indicator (fun _ ↦ (1 : ℝ)))
  let indUnion : Finset (Fin K) → Z → ℝ := fun A ↦
    (⋃ k ∈ A, part k).indicator (fun _ ↦ (1 : ℝ))
  have hae_pi : ∀ᵐ S ∂μ, ∀ i : Fin n, S i ∈ ⋃ k, part k := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ D) i).quasiMeasurePreserving.ae hpart_ae
  have hsum_real : ∑ k : Fin K, D.real (part k) = 1 :=
    sum_measureReal_eq_one D hpart_meas hpart_disj hpart_ae
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsum_emp : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ ⋃ k, part k) →
      ∑ k : Fin K, pEmp S k = 1 := by
    intro S hS
    simp only [pEmp, _root_.ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ i : Fin n, ∑ k : Fin K, (part k).indicator (fun _ ↦ (1 : ℝ)) (S i) = 1 := by
      intro i
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hS i)
      refine (Finset.sum_eq_single k₀ ?_ (fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim)).trans ?_
      · intro k _ hkne
        have hnot : S i ∉ part k := fun hmem ↦ (hpart_disj hkne).le_bot ⟨hmem, hk₀⟩
        simp [Set.indicator_of_notMem hnot]
      · simp [Set.indicator_of_mem hk₀]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hn_ne
  have hsubset_ae : ∀ᵐ S ∂μ, S ∈ {S : Fin n → Z | t ≤ ∑ k : Fin K, |pEmp S k - D.real (part k)|} →
      S ∈ ⋃ A ∈ (Finset.univ : Finset (Fin K)).powerset,
        {S : Fin n → Z | t / 2 ≤
          _root_.ProbabilityTheory.empiricalExpectation S (indUnion A) - ∫ z, indUnion A z ∂D} := by
    filter_upwards [hae_pi] with S hS hL1
    have hsum_diff : ∑ k : Fin K, (pEmp S k - D.real (part k)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_emp S hS, hsum_real, sub_self]
    let Apos : Finset (Fin K) :=
      Finset.univ.filter (fun k : Fin K ↦ D.real (part k) ≤ pEmp S k)
    have hl1_eq : ∑ k : Fin K, |pEmp S k - D.real (part k)| =
        2 * ∑ k ∈ Apos, (pEmp S k - D.real (part k)) := by
      have hsplit_abs : ∑ k : Fin K, |pEmp S k - D.real (part k)| =
          (∑ k ∈ Apos, |pEmp S k - D.real (part k)|) +
            (∑ k ∈ Aposᶜ, |pEmp S k - D.real (part k)|) :=
        (Finset.sum_add_sum_compl Apos _).symm
      have hpos_sum : ∑ k ∈ Apos, |pEmp S k - D.real (part k)| =
          ∑ k ∈ Apos, (pEmp S k - D.real (part k)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hk).2)
      have hneg_sum : ∑ k ∈ Aposᶜ, |pEmp S k - D.real (part k)| =
          - ∑ k ∈ Aposᶜ, (pEmp S k - D.real (part k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : pEmp S k < D.real (part k) := by
          simpa [Apos, Finset.mem_compl, Finset.mem_filter] using hk
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hcomp_eq : - ∑ k ∈ Aposᶜ, (pEmp S k - D.real (part k)) =
          ∑ k ∈ Apos, (pEmp S k - D.real (part k)) := by
        have htot := Finset.sum_add_sum_compl Apos (fun k ↦ pEmp S k - D.real (part k))
        linarith [hsum_diff]
      linarith [hsplit_abs, hpos_sum, hneg_sum, hcomp_eq]
    have hApos_ge : t / 2 ≤ ∑ k ∈ Apos, (pEmp S k - D.real (part k)) := by linarith
    have hInd_eq : indUnion Apos = fun z ↦ ∑ k ∈ Apos, (part k).indicator (fun _ ↦ (1 : ℝ)) z := by
      ext z
      dsimp only [indUnion]
      by_cases hz : z ∈ ⋃ k ∈ Apos, part k
      · obtain ⟨k₀, hk₀A, hk₀z⟩ := Set.mem_iUnion₂.mp hz
        rw [Set.indicator_of_mem hz]
        symm
        refine (Finset.sum_eq_single k₀ ?_ (fun hmem ↦ (hmem hk₀A).elim)).trans ?_
        · intro k _ hkne
          have hnot : z ∉ part k := fun hmem ↦ (hpart_disj hkne).le_bot ⟨hmem, hk₀z⟩
          simp [Set.indicator_of_notMem hnot]
        · simp [Set.indicator_of_mem hk₀z]
      · rw [Set.indicator_of_notMem hz]
        symm
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : z ∉ part k := fun hmem ↦ hz (Set.mem_iUnion₂.mpr ⟨k, hk, hmem⟩)
        simp [Set.indicator_of_notMem hnot]
    have hemp_union : _root_.ProbabilityTheory.empiricalExpectation S (indUnion Apos) =
        ∑ k ∈ Apos, pEmp S k := by
      simp only [pEmp, _root_.ProbabilityTheory.empiricalExpectation_def, hInd_eq, Fintype.card_fin]
      rw [Finset.sum_comm, Finset.mul_sum]
    have hint_union : ∫ z, indUnion Apos z ∂D = ∑ k ∈ Apos, D.real (part k) := by
      have hmeas_u : MeasurableSet (⋃ k ∈ Apos, part k) :=
        Finset.measurableSet_biUnion Apos fun k _ ↦ hpart_meas k
      dsimp only [indUnion]
      rw [integral_indicator hmeas_u, setIntegral_const, smul_eq_mul, mul_one]
      have hdisj_on : (Apos : Set (Fin K)).PairwiseDisjoint part :=
        fun k₁ _ k₂ _ hne ↦ hpart_disj hne
      have hmeas_sum := measure_biUnion_finset (μ := D) hdisj_on fun k _ ↦ hpart_meas k
      simp only [Measure.real, hmeas_sum]
      exact ENNReal.toReal_sum fun k _ ↦ measure_ne_top D (part k)
    refine Set.mem_iUnion₂.mpr ⟨Apos, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    change t / 2 ≤
      _root_.ProbabilityTheory.empiricalExpectation S (indUnion Apos) - ∫ z, indUnion Apos z ∂D
    rw [hemp_union, hint_union, ← Finset.sum_sub_distrib]
    exact hApos_ge
  have hsingle_bound : ∀ A : Finset (Fin K),
      μ.real {S : Fin n → Z | t / 2 ≤
        _root_.ProbabilityTheory.empiricalExpectation S (indUnion A) - ∫ z, indUnion A z ∂D} ≤
        Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
    intro A
    have hmeas_u : MeasurableSet (⋃ k ∈ A, part k) :=
      Finset.measurableSet_biUnion A fun k _ ↦ hpart_meas k
    have hf_meas : Measurable (indUnion A) := measurable_const.indicator hmeas_u
    have hf_int : Integrable (indUnion A) D := (integrable_const (1 : ℝ)).indicator hmeas_u
    have hf_osc : ∀ a b : Z, |indUnion A a - indUnion A b| ≤ 1 := by
      intro a b
      have ha01 : 0 ≤ indUnion A a ∧ indUnion A a ≤ 1 := by
        by_cases ha : a ∈ ⋃ k ∈ A, part k <;> simp [indUnion, ha]
      have hb01 : 0 ≤ indUnion A b ∧ indUnion A b ≤ 1 := by
        by_cases hb : b ∈ ⋃ k ∈ A, part k <;> simp [indUnion, hb]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hexcess_int :
        ∫ y, _root_.ProbabilityTheory.empiricalSupExcess D {indUnion A} y ∂μ = 0 := by
      simp only [_root_.ProbabilityTheory.empiricalSupExcess_singleton]
      rw [integral_sub
        (_root_.ProbabilityTheory.integrable_empiricalExpectation
          (fun i ↦ measurable_pi_apply i)
          (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq) hf_int)
        (integrable_const _),
        _root_.ProbabilityTheory.integral_empiricalExpectation_pi hf_int]
      simp
    have htail := _root_.ProbabilityTheory.measureReal_empiricalSupExcess_sub_ge_le_of_osc
      (κ := Fin n) D (Set.countable_singleton (indUnion A))
      (fun f hf ↦ (Set.mem_singleton_iff.mp hf) ▸ hf_meas)
      (fun f hf ↦ (Set.mem_singleton_iff.mp hf) ▸ hf_int)
      zero_lt_one (fun f hf ↦ (Set.mem_singleton_iff.mp hf) ▸ hf_osc)
      (t := t / 2) (div_nonneg ht zero_le_two)
    simp only [_root_.ProbabilityTheory.empiricalSupExcess_singleton] at htail hexcess_int
    dsimp only [μ] at hexcess_int
    rw [hexcess_int] at htail
    simp only [sub_zero, Fintype.card_fin] at htail
    refine htail.trans_eq ?_
    congr 1
    ring
  calc
    μ.real {S : Fin n → Z | t ≤ ∑ k : Fin K, |pEmp S k - D.real (part k)|}
        ≤ μ.real (⋃ A ∈ (Finset.univ : Finset (Fin K)).powerset,
            {S : Fin n → Z | t / 2 ≤
              _root_.ProbabilityTheory.empiricalExpectation S (indUnion A) -
                ∫ z, indUnion A z ∂D}) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsubset_ae)
    _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin K)).powerset,
          μ.real {S : Fin n → Z | t / 2 ≤
            _root_.ProbabilityTheory.empiricalExpectation S (indUnion A) -
              ∫ z, indUnion A z ∂D} :=
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ (Finset.univ : Finset (Fin K)).powerset, Real.exp (-(n : ℝ) * t ^ 2 / 2) :=
          Finset.sum_le_sum fun A _ ↦ hsingle_bound A
    _ = (2 : ℝ) ^ K * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **Multi-cell Xu–Mannor generalization bound** for an explicit measurable `(K, ε)`-robust
partition: if `S_dom` has full `D`-measure, `(part k)` is a measurable `(K, ε)`-robust partition,
and `ℓ (A S)` is `D`-integrable and `[a, b]`-valued on `S_dom` for every sample `S` in `S_dom`,
then `|generalizationError D ℓ A S| ≤ ε S + t` holds except with `D^{\otimes n}`-probability at
most `2^K * exp (-2 * n * t^2 / (b - a)^2)`. -/
theorem measureReal_abs_generalizationError_gt_le_of_isRobustPartition {n K : ℕ} {Z Θ : Type*}
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ} {part : Fin K → Set Z}
    {ε : (Fin n → Z) → ℝ} {a b : ℝ}
    (hn : 0 < n) (hD : ∀ᵐ z ∂D, z ∈ S_dom) (hab : a < b)
    (hpart : IsRobustPartition S_dom ℓ A part ε) (hpart_meas : ∀ k, MeasurableSet (part k))
    (hint : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → Integrable (ℓ (A S)) D)
    (ha : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → ∀ z ∈ S_dom, a ≤ ℓ (A S) z)
    (hb : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → ∀ z ∈ S_dom, ℓ (A S) z ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ D).real
      {S : Fin n → Z | ε S + t < |PaperLib.ProbabilityTheory.generalizationError D ℓ A S|} ≤
      (2 : ℝ) ^ K * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  let μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ D
  have hae_pi : ∀ᵐ S ∂μ, ∀ i : Fin n, S i ∈ S_dom := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ D) i).quasiMeasurePreserving.ae hD
  let u : ℝ := 2 * t / (b - a)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) ht) (sub_pos.mpr hab).le
  have hsub_ae : ∀ᵐ S ∂μ,
      S ∈ {S : Fin n → Z | ε S + t < |PaperLib.ProbabilityTheory.generalizationError D ℓ A S|} →
      S ∈ {S : Fin n → Z | u ≤ ∑ k : Fin K,
        |_root_.ProbabilityTheory.empiricalExpectation S
            ((part k).indicator (fun _ ↦ (1 : ℝ))) - D.real (part k)|} := by
    filter_upwards [hae_pi] with S hS hgt
    have hdet := abs_generalizationError_le_of_isRobustPartition hn hpart hpart_meas hD hS
      (hint S hS) (ha S hS) (hb S hS)
    have hsum_comm :
        (∑ k : Fin K, |D.real (part k) -
          _root_.ProbabilityTheory.empiricalExpectation S ((part k).indicator (fun _ ↦ (1 : ℝ)))|) =
        (∑ k : Fin K, |_root_.ProbabilityTheory.empiricalExpectation S
          ((part k).indicator (fun _ ↦ (1 : ℝ))) - D.real (part k)|) := by
      refine Finset.sum_congr rfl fun k _ ↦ abs_sub_comm _ _
    rw [hsum_comm] at hdet
    have hmul : t < ((b - a) / 2) * ∑ k : Fin K,
        |_root_.ProbabilityTheory.empiricalExpectation S
          ((part k).indicator (fun _ ↦ (1 : ℝ))) - D.real (part k)| := by
      linarith
    have hhalf_pos : 0 < (b - a) / 2 := div_pos (sub_pos.mpr hab) (by norm_num)
    have hdiv : t / ((b - a) / 2) < ∑ k : Fin K,
        |_root_.ProbabilityTheory.empiricalExpectation S
          ((part k).indicator (fun _ ↦ (1 : ℝ))) - D.real (part k)| :=
      (div_lt_iff₀' hhalf_pos).mpr hmul
    have hu_eq : u = t / ((b - a) / 2) := by
      simp only [u]
      field_simp
    exact (hu_eq ▸ hdiv).le
  have hpart_ae : ∀ᵐ z ∂D, z ∈ ⋃ k, part k := hpart.1 ▸ hD
  have hbhc := measureReal_sum_abs_empiricalExpectation_sub_ge_le D hn hpart_meas hpart.2.1
    hpart_ae hu
  have hexp_eq : -(n : ℝ) * u ^ 2 / 2 = -2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    simp only [u]
    field_simp [hne]
  calc
    μ.real {S : Fin n → Z | ε S + t < |PaperLib.ProbabilityTheory.generalizationError D ℓ A S|}
        ≤ μ.real {S : Fin n → Z | u ≤ ∑ k : Fin K,
            |_root_.ProbabilityTheory.empiricalExpectation S
                ((part k).indicator (fun _ ↦ (1 : ℝ))) - D.real (part k)|} :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
    _ ≤ (2 : ℝ) ^ K * Real.exp (-(n : ℝ) * u ^ 2 / 2) := hbhc
    _ = (2 : ℝ) ^ K * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by rw [hexp_eq]

/-- **Covering-number Xu–Mannor generalization bound**: if `S_dom` is measurable with
`ρ`-covering number at most `K` in a pseudometric space with measurable Borel sets, `D` is
supported almost everywhere on `S_dom`, and for every sample `S` in `S_dom` the loss
`z ↦ ℓ (A S) z` is `D`-integrable, `[a, b]`-valued on `S_dom`, and `L S`-Lipschitz on `S_dom`,
then `|generalizationError D ℓ A S| ≤ 2 * L S * ρ + t` holds except with
`D^{\otimes n}`-probability at most `2^K * exp (-2 * n * t^2 / (b - a)^2)`. -/
theorem measureReal_abs_generalizationError_gt_le_of_coveringNumber {n K : ℕ} {Z Θ : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D]
    {S_dom : Set Z} {ℓ : Θ → Z → ℝ} {A : (Fin n → Z) → Θ}
    {ρ : ℝ≥0} {L : (Fin n → Z) → ℝ≥0} {a b : ℝ}
    (hn : 0 < n) (hS_meas : MeasurableSet S_dom) (hD : ∀ᵐ z ∂D, z ∈ S_dom) (hab : a < b)
    (hcov : Metric.coveringNumber ρ S_dom ≤ K)
    (hint : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → Integrable (ℓ (A S)) D)
    (ha : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → ∀ z ∈ S_dom, a ≤ ℓ (A S) z)
    (hb : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) → ∀ z ∈ S_dom, ℓ (A S) z ≤ b)
    (hlip : ∀ S : Fin n → Z, (∀ i : Fin n, S i ∈ S_dom) →
      LipschitzOnWith (L S) (ℓ (A S)) S_dom)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n ↦ D).real
      {S : Fin n → Z | 2 * (L S : ℝ) * (ρ : ℝ) + t <
        |PaperLib.ProbabilityTheory.generalizationError D ℓ A S|} ≤
      (2 : ℝ) ^ K * Real.exp (-2 * (n : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  classical
  have hne : Metric.coveringNumber ρ S_dom ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top K) hcov
  obtain ⟨C, _, hC_fin, hC_cov, hC_encard⟩ := Metric.exists_set_encard_eq_coveringNumber hne
  have hC_card : C.ncard ≤ K := by
    have hle : (C.ncard : ℕ∞) ≤ (K : ℕ∞) := by
      rw [hC_fin.cast_ncard_eq, hC_encard]
      exact hcov
    exact Nat.cast_le.mp hle
  have hcard : Fintype.card hC_fin.toFinset = C.ncard := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card C hC_fin]
  let e : Fin C.ncard ≃ hC_fin.toFinset := (Fintype.equivFinOfCardEq hcard).symm
  let base : Fin C.ncard → Set Z := fun k ↦ S_dom ∩ Metric.closedBall (e k).1 (ρ : ℝ)
  let part₀ : Fin C.ncard → Set Z := disjointed base
  let part : Fin K → Set Z := fun k ↦ if hk : k.val < C.ncard then part₀ ⟨k.val, hk⟩ else ∅
  have hpart : IsRobustPartition S_dom ℓ A part (fun S ↦ 2 * (L S : ℝ) * (ρ : ℝ)) :=
    isRobustPartition_of_lipschitz_cover hC_fin hC_card hC_cov hlip
  have hbase_meas : ∀ k : Fin C.ncard, MeasurableSet (base k) := fun k ↦
    hS_meas.inter Metric.isClosed_closedBall.measurableSet
  have hpart₀_meas : ∀ k : Fin C.ncard, MeasurableSet (part₀ k) := fun k ↦
    disjointedRec (p := MeasurableSet) (fun _ _ ht ↦ ht.diff (hbase_meas _)) (hbase_meas k)
  have hpart_meas : ∀ k : Fin K, MeasurableSet (part k) := fun k ↦ by
    by_cases hk : k.val < C.ncard
    · simp only [part, hk, ↓reduceDIte]
      exact hpart₀_meas ⟨k.val, hk⟩
    · simp [part, hk]
  exact measureReal_abs_generalizationError_gt_le_of_isRobustPartition D hn hD hab hpart hpart_meas
    hint ha hb ht

end AlgorithmicRobustness

/-! ### Metric Classification Margin -/

section ClassificationMargin

/-- The metric classification margin of a classifier `g : X → Y` on a domain `D ⊆ X` at point
`x₀` for target label `y₀`, defined in `ℝ≥0∞` as the supremum of all radii `a` such that every
point `x ∈ D` with `edist x₀ x ≤ a` satisfies `g x = y₀`. -/
@[expose] noncomputable def classificationMargin {X Y : Type*} [PseudoEMetricSpace X]
    (D : Set X) (g : X → Y) (x₀ : X) (y₀ : Y) : ℝ≥0∞ :=
  sSup {a : ℝ≥0∞ | ∀ x ∈ D, edist x₀ x ≤ a → g x = y₀}

/-- Definitional equation for `PaperLib.Statistics.classificationMargin`. -/
theorem classificationMargin_def {X Y : Type*} [PseudoEMetricSpace X]
    (D : Set X) (g : X → Y) (x₀ : X) (y₀ : Y) :
    classificationMargin D g x₀ y₀ =
      sSup {a : ℝ≥0∞ | ∀ x ∈ D, edist x₀ x ≤ a → g x = y₀} :=
  rfl

/-- If every point of `D` within extended distance `a` of `x₀` is assigned label `y₀`, then
`a` is a lower bound on `classificationMargin D g x₀ y₀`. -/
theorem le_classificationMargin_of_forall {X Y : Type*} [PseudoEMetricSpace X]
    {D : Set X} {g : X → Y} {x₀ : X} {y₀ : Y} {a : ℝ≥0∞}
    (h : ∀ x ∈ D, edist x₀ x ≤ a → g x = y₀) :
    a ≤ classificationMargin D g x₀ y₀ :=
  le_sSup h

/-- If `x₀ ∈ D` is misclassified (`g x₀ ≠ y₀`), then its classification margin is `0`. -/
theorem classificationMargin_eq_zero_of_ne {X Y : Type*} [PseudoEMetricSpace X]
    {D : Set X} {g : X → Y} {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∈ D) (hne : g x₀ ≠ y₀) :
    classificationMargin D g x₀ y₀ = 0 := by
  rw [classificationMargin_def, ← bot_eq_zero, sSup_eq_bot]
  exact fun _ ha ↦ (hne (ha x₀ hx₀ (by simp))).elim

/-- If `g` is constantly `y₀` on `D`, then its classification margin is `⊤`. -/
theorem classificationMargin_const {X Y : Type*} [PseudoEMetricSpace X]
    {D : Set X} {g : X → Y} {x₀ : X} {y₀ : Y}
    (h : ∀ x ∈ D, g x = y₀) :
    classificationMargin D g x₀ y₀ = ⊤ :=
  eq_top_iff.mpr (le_classificationMargin_of_forall fun x hx _ ↦ h x hx)

/-- Every point `x ∈ D` strictly within the classification margin of `x₀` receives label
`y₀`. -/
theorem eq_of_edist_lt_classificationMargin {X Y : Type*} [PseudoEMetricSpace X]
    {D : Set X} {g : X → Y} {x₀ x : X} {y₀ : Y}
    (hx : x ∈ D) (hlt : edist x₀ x < classificationMargin D g x₀ y₀) :
    g x = y₀ := by
  rw [classificationMargin_def, lt_sSup_iff] at hlt
  rcases hlt with ⟨a, ha, hxa⟩
  exact ha x hx hxa.le

/-- Any point `x ∈ D` with a label different from `y₀` bounds the classification margin from
above by `edist x₀ x`. -/
theorem classificationMargin_le_edist_of_ne {X Y : Type*} [PseudoEMetricSpace X]
    {D : Set X} {g : X → Y} {x₀ x : X} {y₀ : Y}
    (hx : x ∈ D) (hne : g x ≠ y₀) :
    classificationMargin D g x₀ y₀ ≤ edist x₀ x :=
  le_of_not_gt fun hlt ↦ hne (eq_of_edist_lt_classificationMargin hx hlt)

/-- Enlarging the domain `D` can only decrease the classification margin. -/
@[gcongr]
theorem classificationMargin_mono_set {X Y : Type*} [PseudoEMetricSpace X]
    {D₁ D₂ : Set X} {g : X → Y} {x₀ : X} {y₀ : Y}
    (hD : D₁ ⊆ D₂) :
    classificationMargin D₂ g x₀ y₀ ≤ classificationMargin D₁ g x₀ y₀ :=
  sSup_le_sSup fun _ ha x hx hdist ↦ ha x (hD hx) hdist

end ClassificationMargin

/-! ### Argmax Classifier and Lipschitz Score Margin -/

section ArgmaxClassifier

/-- Finite-class argmax decision rule selecting a class maximizing the score function
`y ↦ S x y`. -/
@[expose] noncomputable def argmaxClassifier {X Y : Type*} [Fintype Y] [Nonempty Y]
    (S : X → Y → ℝ) (x : X) : Y :=
  Classical.choose (Finset.exists_max_image Finset.univ (S x) Finset.univ_nonempty)

/-- Definitional equation for `PaperLib.Statistics.argmaxClassifier`. -/
theorem argmaxClassifier_def {X Y : Type*} [Fintype Y] [Nonempty Y] (S : X → Y → ℝ) :
    argmaxClassifier S = fun x ↦
      Classical.choose (Finset.exists_max_image Finset.univ (S x) Finset.univ_nonempty) :=
  rfl

/-- The class selected by `argmaxClassifier S x` attains the maximum score at `x`. -/
theorem le_apply_argmaxClassifier {X Y : Type*} [Fintype Y] [Nonempty Y]
    (S : X → Y → ℝ) (x : X) (y : Y) :
    S x y ≤ S x (argmaxClassifier S x) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (S x) Finset.univ_nonempty)).2 y (Finset.mem_univ y)

/-- If class `y` strictly maximizes the score at `x`, then `argmaxClassifier S x = y`
independently of tie-breaking. -/
theorem argmaxClassifier_eq_of_strict_max {X Y : Type*} [Fintype Y] [Nonempty Y]
    {S : X → Y → ℝ} {x : X} {y : Y}
    (h : ∀ j : Y, j ≠ y → S x j < S x y) :
    argmaxClassifier S x = y := by
  by_contra hne
  exact not_lt_of_ge (le_apply_argmaxClassifier S x y) (h (argmaxClassifier S x) hne)

/-- Under existence of a strict score maximizer at `x`, `argmaxClassifier S x = y` if and only
if `y` is that strict maximizer. -/
theorem argmaxClassifier_eq_iff_of_strict_max {X Y : Type*} [Fintype Y] [Nonempty Y]
    {S : X → Y → ℝ} {x : X}
    (h : ∃ y : Y, ∀ j : Y, j ≠ y → S x j < S x y) (y : Y) :
    argmaxClassifier S x = y ↔ ∀ j : Y, j ≠ y → S x j < S x y := by
  constructor
  · intro heq
    rcases h with ⟨y₀, hy₀⟩
    have hy : argmaxClassifier S x = y₀ := argmaxClassifier_eq_of_strict_max hy₀
    rwa [← heq, hy]
  · exact argmaxClassifier_eq_of_strict_max

/-- If each class score `x ↦ S x j` is `L`-Lipschitz on `D` with `0 < L`, and at `x₀ ∈ D`
class `y₀` beats every rival class by at least `δ : ℝ`, then the classification margin of
`argmaxClassifier S` at `x₀` for `y₀` is at least `ENNReal.ofReal (δ / (2 * L))`. -/
theorem ofReal_le_classificationMargin_argmaxClassifier_of_lipschitz
    {X Y : Type*} [PseudoMetricSpace X] [Fintype Y] [Nonempty Y]
    {D : Set X} {S : X → Y → ℝ} {L : ℝ≥0} {x₀ : X} {y₀ : Y} {δ : ℝ}
    (hx₀ : x₀ ∈ D) (hL : 0 < (L : ℝ))
    (hlip : ∀ j : Y, LipschitzOnWith L (fun x ↦ S x j) D)
    (hgap : ∀ j : Y, j ≠ y₀ → δ ≤ S x₀ y₀ - S x₀ j) :
    ENNReal.ofReal (δ / (2 * (L : ℝ))) ≤
      classificationMargin D (argmaxClassifier S) x₀ y₀ := by
  by_cases hδ : δ ≤ 0
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hδ (by positivity))]
    exact bot_le
  · push Not at hδ
    have hsub : ∀ r : ℝ, 0 ≤ r → r < δ / (2 * (L : ℝ)) →
        ENNReal.ofReal r ≤ classificationMargin D (argmaxClassifier S) x₀ y₀ := by
      intro r hr hlt
      apply le_classificationMargin_of_forall
      intro x hx hdist
      apply argmaxClassifier_eq_of_strict_max
      intro j hj
      have hd_le : dist x₀ x ≤ r := by
        rw [edist_dist] at hdist
        exact (ENNReal.ofReal_le_ofReal_iff hr).mp hdist
      have hlj : S x j - S x₀ j ≤ (L : ℝ) * dist x₀ x := by
        have habs : |S x₀ j - S x j| ≤ (L : ℝ) * dist x₀ x := by
          simpa [Real.dist_eq] using (hlip j).dist_le_mul x₀ hx₀ x hx
        linarith [neg_le_of_abs_le habs]
      have hly : S x₀ y₀ - S x y₀ ≤ (L : ℝ) * dist x₀ x := by
        have habs : |S x₀ y₀ - S x y₀| ≤ (L : ℝ) * dist x₀ x := by
          simpa [Real.dist_eq] using (hlip y₀).dist_le_mul x₀ hx₀ x hx
        exact le_of_abs_le habs
      have h2Lr : 2 * (L : ℝ) * r < δ := by
        have hpos : 0 < 2 * (L : ℝ) := by positivity
        linarith [(lt_div_iff₀ hpos).mp hlt]
      have h2Ld : 2 * (L : ℝ) * dist x₀ x ≤ 2 * (L : ℝ) * r := by nlinarith
      have hgj : δ ≤ S x₀ y₀ - S x₀ j := hgap j hj
      linarith
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hbig : δ / (2 * (L : ℝ)) ≤ (ε : ℝ)
    · calc
        ENNReal.ofReal (δ / (2 * (L : ℝ))) ≤ ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_le_ofReal hbig
        _ = (ε : ℝ≥0∞) := by simp
        _ ≤ classificationMargin D (argmaxClassifier S) x₀ y₀ + (ε : ℝ≥0∞) := le_add_self
    · push Not at hbig
      have hsub_pos : 0 < δ / (2 * (L : ℝ)) - (ε : ℝ) := sub_pos.mpr hbig
      have hr_lt : δ / (2 * (L : ℝ)) - (ε : ℝ) < δ / (2 * (L : ℝ)) :=
        sub_lt_self _ (NNReal.coe_pos.mpr hε)
      have hle := hsub (δ / (2 * (L : ℝ)) - (ε : ℝ)) hsub_pos.le hr_lt
      calc
        ENNReal.ofReal (δ / (2 * (L : ℝ)))
            = ENNReal.ofReal ((δ / (2 * (L : ℝ)) - (ε : ℝ)) + (ε : ℝ)) := by ring_nf
        _ = ENNReal.ofReal (δ / (2 * (L : ℝ)) - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) :=
            ENNReal.ofReal_add hsub_pos.le ε.coe_nonneg
        _ = ENNReal.ofReal (δ / (2 * (L : ℝ)) - (ε : ℝ)) + (ε : ℝ≥0∞) := by simp
        _ ≤ classificationMargin D (argmaxClassifier S) x₀ y₀ + (ε : ℝ≥0∞) := by gcongr

end ArgmaxClassifier

/-! ### Euclidean Half-Space Classification Margin -/

section HalfSpace

/-- Euclidean half-space margin witness: for any unit vector `w` in `EuclideanSpace ℝ (Fin d)`
and any `r ≥ 0`, the linear threshold classifier `x ↦ if 0 ≤ ⟪w, x⟫ then true else false` has
exact classification margin `ENNReal.ofReal r` at `r • w` for label `true`. -/
theorem classificationMargin_halfSpace_euclidean {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    classificationMargin Set.univ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ if 0 ≤ inner ℝ w x then true else false)
      (r • w) true = ENNReal.ofReal r := by
  let g : EuclideanSpace ℝ (Fin d) → Bool := fun x ↦ if 0 ≤ inner ℝ w x then true else false
  change classificationMargin Set.univ g (r • w) true = ENNReal.ofReal r
  have hww : inner ℝ w w = 1 := by
    rw [real_inner_self_eq_norm_sq, hw]
    norm_num
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let x : EuclideanSpace ℝ (Fin d) := (-(δ : ℝ)) • w
    have hinner : inner ℝ w x = -(δ : ℝ) := by
      simp [x, inner_smul_right, hw]
    have hne : g x ≠ true := by
      simp [g, hinner, not_le.mpr (neg_lt_zero.mpr hδ_pos)]
    have hle := classificationMargin_le_edist_of_ne (x₀ := r • w) (Set.mem_univ x) hne
    have hed : edist (r • w) x = ENNReal.ofReal r + (δ : ℝ≥0∞) := by
      rw [edist_dist, dist_eq_norm]
      have hsub : r • w - x = (r + (δ : ℝ)) • w := by
        simp [x, neg_smul, sub_neg_eq_add, add_smul]
      rw [hsub, norm_smul, hw, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [δ.coe_nonneg]),
        ENNReal.ofReal_add hr δ.coe_nonneg]
      simp
    exact hle.trans hed.le
  · apply le_classificationMargin_of_forall
    intro x _ hdist
    rw [edist_dist, dist_eq_norm] at hdist
    have hnorm : ‖r • w - x‖ ≤ r := (ENNReal.ofReal_le_ofReal_iff hr).mp hdist
    have hcs : inner ℝ w (r • w - x) ≤ r := by
      calc
        inner ℝ w (r • w - x) ≤ ‖w‖ * ‖r • w - x‖ := real_inner_le_norm w (r • w - x)
        _ = ‖r • w - x‖ := by rw [hw, one_mul]
        _ ≤ r := hnorm
    have hrew : inner ℝ w (r • w - x) = r - inner ℝ w x := by
      rw [inner_sub_right, inner_smul_right, hww, mul_one]
    have hx : 0 ≤ inner ℝ w x := by linarith
    simp [g, hx]

end HalfSpace

/-! ### Non-Vacuity and Sharpness Checks -/

section Checks

-- Non-constant algorithm on `Bool`: `(2, 0)`-algorithmically robust, but not `(1, 0)`-robust.
example :
    let ℓ : Bool → Bool → ℝ := fun θ b ↦ if θ = b then 0 else 1
    let A : (Fin 2 → Bool) → Bool := fun S ↦ S 0
    IsAlgorithmicallyRobust (Set.univ : Set Bool) ℓ A 2 (fun _ ↦ 0) ∧
      ¬ IsAlgorithmicallyRobust (Set.univ : Set Bool) ℓ A 1 (fun _ ↦ 0) ∧
      ∃ S₁ S₂, A S₁ ≠ A S₂ := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun k ↦ if k.val = 0 then {false} else {true}, ?_, ?_, ?_⟩
    · ext b
      cases b <;> simp
    · intro k₁ k₂ hne
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all
    · intro S _ k i z hSi hzk
      fin_cases k <;> fin_cases i <;> simp_all
  · rintro ⟨part, hcov, _, hbound⟩
    have hpart0 : part 0 = Set.univ := by
      rw [hcov]
      ext b
      simp
    let S : Fin 2 → Bool := fun i ↦ if i.val = 0 then false else true
    have h0 := hbound S (fun _ ↦ Set.mem_univ _) 0 0 true
      (hpart0 ▸ Set.mem_univ _) (hpart0 ▸ Set.mem_univ _)
    norm_num [S] at h0
  · refine ⟨fun _ ↦ false, fun _ ↦ true, by decide⟩

-- Non-vacuity of `abs_generalizationError_le_of_isRobustPartition` and
-- `measureReal_abs_generalizationError_gt_le_of_isRobustPartition` under Rademacher law on `ℝ`.
example :
    let D : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let part : Fin 2 → Set ℝ := fun k ↦ if k.val = 0 then Set.Iio 0 else Set.Ici 0
    let ℓ : Bool → ℝ → ℝ := fun θ z ↦ if θ = decide (0 ≤ z) then 0 else 1
    let A : (Fin 2 → ℝ) → Bool := fun S ↦ decide (0 ≤ S 0)
    (∀ S : Fin 2 → ℝ,
      |PaperLib.ProbabilityTheory.generalizationError D ℓ A S| ≤
        (0 : ℝ) + ((1 - 0) / 2) * ∑ k : Fin 2, |D.real (part k) -
          _root_.ProbabilityTheory.empiricalExpectation S
            ((part k).indicator (fun _ ↦ (1 : ℝ)))|) ∧
      (Measure.pi fun _ : Fin 2 ↦ D).real
        {S : Fin 2 → ℝ |
          (0 : ℝ) + 1 / 2 < |PaperLib.ProbabilityTheory.generalizationError D ℓ A S|} ≤
        (2 : ℝ) ^ 2 * Real.exp (-2 * (2 : ℝ) * (1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2) := by
  let D : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let part : Fin 2 → Set ℝ := fun k ↦ if k.val = 0 then Set.Iio 0 else Set.Ici 0
  let ℓ : Bool → ℝ → ℝ := fun θ z ↦ if θ = decide (0 ≤ z) then 0 else 1
  let A : (Fin 2 → ℝ) → Bool := fun S ↦ decide (0 ≤ S 0)
  have hpart : IsRobustPartition Set.univ ℓ A part (fun _ ↦ 0) := by
    refine ⟨?_, ?_, ?_⟩
    · ext z
      simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
      by_cases hz : 0 ≤ z
      · exact ⟨1, by simp [part, hz]⟩
      · exact ⟨0, by simp [part, not_le.mp hz]⟩
    · intro k₁ k₂ hne
      fin_cases k₁ <;> fin_cases k₂
      · exact (hne rfl).elim
      · simp [part, Set.disjoint_left]
      · simp [part, Set.disjoint_left]
      · exact (hne rfl).elim
    · intro S _ k i z hSi hzk
      fin_cases k
      · simp only [part, ↓reduceIte, Set.mem_Iio] at hSi hzk
        simp [ℓ, not_le.mpr hSi, not_le.mpr hzk]
      · have hSi' : 0 ≤ S i := by simpa [part] using hSi
        have hzk' : 0 ≤ z := by simpa [part] using hzk
        simp [ℓ, hSi', hzk']
  have hmeas : ∀ k : Fin 2, MeasurableSet (part k) := fun k ↦ by
    fin_cases k <;> simp [part, measurableSet_Iio, measurableSet_Ici]
  have ha : ∀ (S : Fin 2 → ℝ), ∀ z ∈ Set.univ, (0 : ℝ) ≤ ℓ (A S) z := fun S z _ ↦ by
    by_cases h : A S = decide (0 ≤ z) <;> simp [ℓ, h]
  have hb : ∀ (S : Fin 2 → ℝ), ∀ z ∈ Set.univ, ℓ (A S) z ≤ 1 := fun S z _ ↦ by
    by_cases h : A S = decide (0 ≤ z) <;> simp [ℓ, h]
  have hint : ∀ S : Fin 2 → ℝ, Integrable (ℓ (A S)) D := fun S ↦ by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hm : Measurable (fun z : ℝ ↦ ℓ (A S) z) := by
        cases hA : A S
        · have heq : (fun z : ℝ ↦ ℓ false z) = (Set.Ici 0).indicator (fun _ ↦ 1) := by
            ext z
            by_cases hz : 0 ≤ z <;> simp [ℓ, hz]
          rw [heq]
          exact measurable_const.indicator measurableSet_Ici
        · have heq : (fun z : ℝ ↦ ℓ true z) = (Set.Iio 0).indicator (fun _ ↦ 1) := by
            ext z
            by_cases hz : 0 ≤ z <;> simp [ℓ, Set.indicator_apply, hz]
          rw [heq]
          exact measurable_const.indicator measurableSet_Iio
      exact hm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ha S z (Set.mem_univ z)], hb S z (Set.mem_univ z)⟩
  refine ⟨fun S ↦ abs_generalizationError_le_of_isRobustPartition (by norm_num) hpart hmeas
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) (hint S)
      (ha S) (hb S),
    measureReal_abs_generalizationError_gt_le_of_isRobustPartition D (by norm_num)
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (by norm_num) hpart hmeas
      (fun S _ ↦ hint S) (fun S _ ↦ ha S) (fun S _ ↦ hb S) (by norm_num)⟩

-- Non-vacuity of `ofReal_le_classificationMargin_argmaxClassifier_of_lipschitz` for positive
-- and negative score gaps.
example :
    let S : ℝ → Bool → ℝ := fun x b ↦ if b then x else -x
    ENNReal.ofReal ((2 : ℝ) / (2 * (1 : ℝ≥0))) ≤
        classificationMargin Set.univ (argmaxClassifier S) 1 true ∧
      ENNReal.ofReal ((-2 : ℝ) / (2 * (1 : ℝ≥0))) ≤
        classificationMargin Set.univ (argmaxClassifier S) (-1) true := by
  let S : ℝ → Bool → ℝ := fun x b ↦ if b then x else -x
  have hlip : ∀ j : Bool, LipschitzOnWith (1 : ℝ≥0) (fun x ↦ S x j) Set.univ := by
    intro j
    cases j
    · exact (LipschitzWith.id (α := ℝ)).neg.lipschitzOnWith
    · exact (LipschitzWith.id (α := ℝ)).lipschitzOnWith
  refine ⟨?_, ?_⟩
  · refine ofReal_le_classificationMargin_argmaxClassifier_of_lipschitz (Set.mem_univ 1)
      zero_lt_one hlip fun j hj ↦ ?_
    cases j
    · simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · exact (hj rfl).elim
  · refine ofReal_le_classificationMargin_argmaxClassifier_of_lipschitz (Set.mem_univ (-1))
      zero_lt_one hlip fun j hj ↦ ?_
    cases j
    · simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
    · exact (hj rfl).elim

end Checks

end PaperLib.Statistics
