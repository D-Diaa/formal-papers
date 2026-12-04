/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import PaperLib.Topology.MetricSpace.LowerBoxDimension

import PaperLib.Topology.MetricSpace.DyadicBoxDimension

/-!
# Assouad, Box, and Hausdorff Dimensions, Metric Doubling, and Strict Separation

Unified metric-geometric theory built directly on the canonical `Metric` dimension API
(`Metric.assouadDim`, `Metric.lowerBoxDim`, `Metric.upperBoxDim`) and `dimH`: quantitative Assouad
dimension bound from metric doubling, the bounded-set dimension inequality chain
$\dim_{\mathrm{H}} \le \underline{\dim}_{\mathrm{B}} \le \overline{\dim}_{\mathrm{B}} \le
\dim_{\mathrm{A}}$, finite-union stability for Assouad and upper box dimensions, and sharp
compact separation sets together with the unit-interval evaluation.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Metric.harmonicSet`: the compact harmonic set $\{0\} \cup \{1 / (n + 1) \mid n \in
  \mathbb{N}\} \subseteq \mathbb{R}$.
* `PaperLib.Metric.superExpBlockSet`: the compact super-exponential arithmetic block set in
  $[0, 1] \subseteq \mathbb{R}$.

## Main results

* `PaperLib.Metric.assouadDim_univ_le_of_isDoublingWith`: quantitative Assouad dimension bound
  for a metric doubling space.
* `PaperLib.Metric.hausdorff_le_upperBox_le_assouadDim`,
  `PaperLib.Metric.dimensionChain_of_isBounded`: four-term dimension inequality chain on bounded
  subsets of metric spaces.
* `PaperLib.Metric.assouadDim_union`, `PaperLib.Metric.assouadDim_biUnion_finset`,
  `PaperLib.Metric.upperBoxDim_biUnion_finset_eq_sup`: finite-union stability for Assouad and
  upper box-counting dimensions.
* `PaperLib.Metric.harmonicSet_strict_dimension_separation`: strict separation
  $\dim_{\mathrm{H}} = 0 < \underline{\dim}_{\mathrm{B}} = \overline{\dim}_{\mathrm{B}} = 1/2 <
  \dim_{\mathrm{A}} = 1$ on `PaperLib.Metric.harmonicSet`.
* `PaperLib.Metric.superExpBlockSet_strict_dimension_separation`: strict separation
  $\dim_{\mathrm{H}} = \underline{\dim}_{\mathrm{B}} = \overline{\dim}_{\mathrm{B}} = 0 <
  \dim_{\mathrm{A}} = 1$ on `PaperLib.Metric.superExpBlockSet`.
* `PaperLib.Metric.unitInterval_dimension_chain_eq_one`: coincidence of all four dimensions at $1$
  on $[0, 1] \subseteq \mathbb{R}$.

## References

* [P. Assouad, *Densité et dimension*][assouad1983] (1983), Annales de l'Institut Fourier 33(3),
  233--282, doi:10.5802/aif.938.
* [P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*][mattila1995] (1995), Cambridge
  Studies in Advanced Mathematics 44, doi:10.1017/cbo9780511623813, ISBN 0-521-46576-1.
* [J. Heinonen, *Lectures on Analysis on Metric Spaces*][heinonen2001] (2001), Universitext,
  doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0, MR1800917.

## Tags

Assouad dimension, box-counting dimension, Hausdorff dimension, doubling metric space
-/

public section

open scoped ENNReal NNReal Topology
open Filter Set
open _root_.Metric

namespace PaperLib

namespace Metric

/-! ### Quantitative Doubling Bound -/

section DoublingBound

variable {X : Type*} [PseudoMetricSpace X]

/-- Quantitative Assouad dimension bound for a metric doubling space with constant $N$. -/
theorem assouadDim_univ_le_of_isDoublingWith {N : ℕ} (hN : IsDoublingWith N X) :
    assouadDim (Set.univ : Set X) ≤
      ENNReal.ofReal (Real.log ((max N 2 : ℕ) : ℝ) / Real.log 2) := by
  have hle := assouadDim_le_of_isAssouadHomogeneous hN.isAssouadHomogeneous_univ
  have hnn : 0 ≤ Real.log ((max N 2 : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) (le_max_right N 2)))
      (Real.log_nonneg one_le_two)
  rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hnn] at hle

end DoublingBound

/-! ### Bounded Dimension Inequality Chain -/

section BoundedDimensionChain

/-- For any bounded subset $E$ of a metric space, $\dim_{\mathrm{H}}(E) \le
\overline{\dim}_{\mathrm{B}}(E) \le \dim_{\mathrm{A}}(E)$. -/
theorem hausdorff_le_upperBox_le_assouadDim {X : Type*} [MetricSpace X] {E : Set X}
    (hE : Bornology.IsBounded E) :
    dimH E ≤ upperBoxDim E ∧ upperBoxDim E ≤ assouadDim E :=
  ⟨(dimH_le_lowerBoxDim E).trans (lowerBoxDim_le_upperBoxDim E),
    hE.upperBoxDim_le_assouadDim⟩

/-- Four-term dimension inequality chain for bounded subsets of arbitrary metric spaces. -/
theorem dimensionChain_of_isBounded {X : Type*} [MetricSpace X] {E : Set X}
    (hE : Bornology.IsBounded E) :
    dimH E ≤ lowerBoxDim E ∧ lowerBoxDim E ≤ upperBoxDim E ∧ upperBoxDim E ≤ assouadDim E :=
  ⟨dimH_le_lowerBoxDim E, lowerBoxDim_le_upperBoxDim E, hE.upperBoxDim_le_assouadDim⟩

end BoundedDimensionChain

/-! ### Finite-Union Stability of Assouad and Upper Box-Counting Dimensions -/

section FiniteUnionStability

variable {X : Type*} [PseudoMetricSpace X]

private lemma isCover_union {r : ℝ≥0} {A B CA CB : Set X}
    (hA : IsCover r A CA) (hB : IsCover r B CB) : IsCover r (A ∪ B) (CA ∪ CB) := by
  rw [isCover_iff_subset_iUnion_closedBall] at hA hB ⊢
  exact Set.union_subset (hA.trans (biUnion_subset_biUnion_left subset_union_left))
    (hB.trans (biUnion_subset_biUnion_left subset_union_right))

private lemma externalCoveringNumber_union_le (r : ℝ≥0) (A B : Set X) :
    externalCoveringNumber r (A ∪ B) ≤ externalCoveringNumber r A + externalCoveringNumber r B := by
  by_cases hA : externalCoveringNumber r A = ⊤
  · simp [hA]
  by_cases hB : externalCoveringNumber r B = ⊤
  · simp [hB]
  obtain ⟨mA, hmA⟩ := ENat.ne_top_iff_exists.mp hA
  obtain ⟨mB, hmB⟩ := ENat.ne_top_iff_exists.mp hB
  have hltA : externalCoveringNumber r A < (mA + 1 : ℕ) :=
    hmA ▸ by exact_mod_cast Nat.lt_succ_self mA
  have hltB : externalCoveringNumber r B < (mB + 1 : ℕ) :=
    hmB ▸ by exact_mod_cast Nat.lt_succ_self mB
  simp only [externalCoveringNumber, iInf_lt_iff] at hltA hltB
  obtain ⟨CA, hCA, hCA_lt⟩ := hltA
  obtain ⟨CB, hCB, hCB_lt⟩ := hltB
  exact (isCover_union hCA hCB).externalCoveringNumber_le_encard.trans <|
    (Set.encard_union_le CA CB).trans <| hmA ▸ hmB ▸ add_le_add
      (Order.le_of_lt_add_one (by simpa using hCA_lt))
        (Order.le_of_lt_add_one (by simpa using hCB_lt))

private lemma isAssouadHomogeneous_mono_exp {C s₁ s₂ : ℝ≥0} {A : Set X}
    (h : IsAssouadHomogeneous C s₁ A) (hs : s₁ ≤ s₂) :
    IsAssouadHomogeneous C s₂ A := fun _ hx _ _ hr hrR ↦
  (h hx hr hrR).trans <| ENNReal.coe_le_coe.mpr <| by gcongr; exact (one_le_div hr).mpr hrR

private lemma externalCoveringNumber_inter_closedBall_le_of_isAssouadHomogeneous
    {C s : ℝ≥0} {S : Set X} (hS : IsAssouadHomogeneous C s S) (x : X) {r R : ℝ≥0}
    (hr : 0 < r) (hrR : r ≤ R) :
    (externalCoveringNumber r (S ∩ closedBall x (R : ℝ)) : ℝ≥0∞) ≤
      ↑(2 ^ (s : ℝ) * C * (R / r) ^ (s : ℝ)) := by
  by_cases hne : (S ∩ closedBall x (R : ℝ)).Nonempty
  · obtain ⟨y, hyS, hyB⟩ := hne
    have hsub : S ∩ closedBall x (R : ℝ) ⊆ S ∩ closedBall y ((2 * R : ℝ≥0) : ℝ) :=
      fun z ⟨hzS, hzB⟩ ↦ ⟨hzS, mem_closedBall.mpr <| by
        have := dist_triangle z x y
        linarith [mem_closedBall.mp hzB, dist_comm x y ▸ mem_closedBall.mp hyB,
          show ((2 * R : ℝ≥0) : ℝ) = 2 * (R : ℝ) by push_cast; ring]⟩
    exact (ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans <|
      (hS hyS hr (hrR.trans (le_mul_of_one_le_left (by positivity) one_le_two))).trans_eq <| by
        congr 1
        rw [mul_div_assoc, NNReal.mul_rpow]
        ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, externalCoveringNumber_empty]
    simp

private lemma isAssouadHomogeneous_union {C₁ C₂ s : ℝ≥0} {A B : Set X}
    (hA : IsAssouadHomogeneous C₁ s A) (hB : IsAssouadHomogeneous C₂ s B) :
    IsAssouadHomogeneous (2 ^ (s : ℝ) * (C₁ + C₂)) s (A ∪ B) := by
  intro x _ r R hr hrR
  rw [Set.union_inter_distrib_right]
  calc (externalCoveringNumber r ((A ∩ closedBall x R) ∪ (B ∩ closedBall x R)) : ℝ≥0∞)
      ≤ (externalCoveringNumber r (A ∩ closedBall x R) : ℝ≥0∞) +
          (externalCoveringNumber r (B ∩ closedBall x R) : ℝ≥0∞) := by
        rw [← ENat.toENNReal_add]
        exact ENat.toENNReal_mono (externalCoveringNumber_union_le r _ _)
    _ ≤ ↑(2 ^ (s : ℝ) * C₁ * (R / r) ^ (s : ℝ)) +
          ↑(2 ^ (s : ℝ) * C₂ * (R / r) ^ (s : ℝ)) :=
        add_le_add
          (externalCoveringNumber_inter_closedBall_le_of_isAssouadHomogeneous hA x hr hrR)
          (externalCoveringNumber_inter_closedBall_le_of_isAssouadHomogeneous hB x hr hrR)
    _ = ↑(2 ^ (s : ℝ) * (C₁ + C₂) * (R / r) ^ (s : ℝ)) := by
        rw [← ENNReal.coe_add]
        congr 1
        ring

/-- Finite-union stability of Assouad dimension:
$\dim_{\mathrm{A}}(A \cup B) = \max(\dim_{\mathrm{A}}(A), \dim_{\mathrm{A}}(B))$. -/
theorem assouadDim_union (A B : Set X) :
    assouadDim (A ∪ B) = max (assouadDim A) (assouadDim B) := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_)
    (max_le (assouadDim_mono subset_union_left) (assouadDim_mono subset_union_right))
  obtain ⟨s₁, hs₁, C₁, hC₁⟩ :=
    exists_isAssouadHomogeneous_of_assouadDim_lt (lt_of_le_of_lt (le_max_left _ _) ht)
  obtain ⟨s₂, hs₂, C₂, hC₂⟩ :=
    exists_isAssouadHomogeneous_of_assouadDim_lt (lt_of_le_of_lt (le_max_right _ _) ht)
  refine (assouadDim_le_of_isAssouadHomogeneous (isAssouadHomogeneous_union
    (isAssouadHomogeneous_mono_exp hC₁ (le_max_left s₁ s₂))
    (isAssouadHomogeneous_mono_exp hC₂ (le_max_right s₁ s₂)))).trans ?_
  rw [ENNReal.coe_max]
  exact (max_lt hs₁ hs₂).le

omit [PseudoMetricSpace X] in
private lemma biUnion_finset_eq_sup {ι : Type*} (dim : Set X → ℝ≥0∞) (h0 : dim ∅ = 0)
    (hunion : ∀ A B : Set X, dim (A ∪ B) = max (dim A) (dim B)) (s : Finset ι)
    (f : ι → Set X) :
    dim (⋃ i ∈ s, f i) = s.sup (fun i ↦ dim (f i)) := by
  classical
  refine Finset.induction_on s (by simp [h0]) fun a s _ ih ↦ ?_
  rw [Finset.set_biUnion_insert, hunion, ih, Finset.sup_insert]

/-- Finite-union stability of Assouad dimension over arbitrary `Finset`-indexed unions. -/
theorem assouadDim_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set X) :
    assouadDim (⋃ i ∈ s, f i) = s.sup (fun i ↦ assouadDim (f i)) :=
  biUnion_finset_eq_sup assouadDim assouadDim_empty assouadDim_union s f

/-- Finite-union stability of upper box-counting dimension over arbitrary `Finset`-indexed unions
in `s.sup` form. -/
theorem upperBoxDim_biUnion_finset_eq_sup {ι : Type*} (s : Finset ι) (f : ι → Set X) :
    upperBoxDim (⋃ i ∈ s, f i) = s.sup (fun i ↦ upperBoxDim (f i)) :=
  biUnion_finset_eq_sup upperBoxDim upperBoxDim_empty upperBoxDim_union s f

end FiniteUnionStability

/-! ### Exact Separation Sets and Unit Interval Equality -/

section SeparationExamples

private lemma card_le_externalCoveringNumber_of_sep {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {r : ℝ≥0} {n : ℕ} (p : Fin n → X) (hpA : ∀ i, p i ∈ A)
    (hsep : ∀ i j : Fin n, i ≠ j → 2 * (r : ℝ) < dist (p i) (p j)) :
    (n : ℝ≥0∞) ≤ (externalCoveringNumber r A : ℝ≥0∞) := by
  have hinj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    have hlt := hsep i j hne
    rw [hij, dist_self] at hlt
    linarith [r.coe_nonneg]
  have hS_sep : IsSeparated (2 * r) (Set.range p) := fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ hne ↦ by
    subst hi hj
    have hlt := hsep i j fun h ↦ hne (congrArg p h)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      show (2 : ℝ≥0∞) * ENNReal.ofReal (r : ℝ) = ENNReal.ofReal (2 * (r : ℝ)) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hlt)).mpr hlt
  have hcard : (Set.range p).encard = (n : ℕ∞) := by
    rw [← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact_mod_cast (hcard ▸ (hS_sep.encard_le_packingNumber (Set.range_subset_iff.mpr hpA)).trans
    (packingNumber_two_mul_le_externalCoveringNumber r A))

private lemma card_le_coveringNumber_of_sep {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {r : ℝ≥0} {n : ℕ} (p : Fin n → X) (hpA : ∀ i, p i ∈ A)
    (hsep : ∀ i j : Fin n, i ≠ j → 2 * (r : ℝ) < dist (p i) (p j)) :
    (n : ℝ≥0∞) ≤ (coveringNumber r A : ℝ≥0∞) :=
  (card_le_externalCoveringNumber_of_sep p hpA hsep).trans
    (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber r A))

private lemma one_le_of_power_bound {s : ℝ≥0} {A : ℝ} {u : ℕ → ℝ}
    (hu_pos : ∀ k, 0 < u k) (hu_top : Tendsto u atTop atTop)
    (hbound : ∀ k, u k ≤ A * (u k) ^ (s : ℝ)) : (1 : ℝ≥0) ≤ s := by
  by_contra hs
  push Not at hs
  have hdiff : 0 < 1 - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  have hle (k : ℕ) : (u k) ^ (1 - (s : ℝ)) ≤ A := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos (hu_pos k) (s : ℝ))
    rw [← Real.rpow_add (hu_pos k), sub_add_cancel, Real.rpow_one]
    exact hbound k
  obtain ⟨k, hk⟩ :=
    (((tendsto_rpow_atTop hdiff).comp hu_top).eventually (eventually_gt_atTop A)).exists
  exact (hk.trans_le (hle k)).false

private lemma one_le_assouadDim_of_sep {E : Set ℝ} (A : ℝ) (hA : 0 < A) (n : ℕ → ℕ)
    (hn_pos : ∀ k, 0 < n k) (hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop)
    (hwit : ∀ k, ∃ (x : ℝ) (R r : ℝ≥0) (p : Fin (n k) → ℝ),
      x ∈ E ∧ 0 < r ∧ r ≤ R ∧ (R : ℝ) / (r : ℝ) = A * (n k : ℝ) ∧
        (∀ j, p j ∈ E ∩ closedBall x (R : ℝ)) ∧
        (∀ i j, i ≠ j → 2 * (r : ℝ) < dist (p i) (p j))) : 1 ≤ assouadDim E := by
  rw [assouadDim_def]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  suffices h : (1 : ℝ≥0) ≤ s by exact_mod_cast h
  refine one_le_of_power_bound (A := (C : ℝ) * A ^ (s : ℝ))
    (u := fun k ↦ (n k : ℝ)) (fun k ↦ by exact_mod_cast hn_pos k) hn_top fun k ↦ ?_
  obtain ⟨x, R, r, p, hx, hr0, hrR, hRr, hp_mem, hp_sep⟩ := hwit k
  have hN_le := (card_le_externalCoveringNumber_of_sep p hp_mem hp_sep).trans (hC hx hr0 hrR)
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hN_le
  simpa [hRr, Real.mul_rpow hA.le (Nat.cast_nonneg _), mul_assoc] using hN_le

/-! #### Harmonic Set: $\dim_{\mathrm{H}} = 0 < \dim_{\mathrm{B}} = 1/2 < \dim_{\mathrm{A}} = 1$ -/

/-- The harmonic set $\{0\} \cup \{1 / (n + 1) \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def harmonicSet : Set ℝ := {0} ∪ Set.range (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹))

/-- Definitional unfolding of `PaperLib.Metric.harmonicSet`. -/
theorem harmonicSet_def :
    harmonicSet = {0} ∪ Set.range (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) :=
  rfl

/-- Membership characterization for `PaperLib.Metric.harmonicSet`. -/
theorem mem_harmonicSet_iff (x : ℝ) :
    x ∈ harmonicSet ↔ x = 0 ∨ ∃ n : ℕ, ((n + 1 : ℝ)⁻¹) = x := by
  simp [harmonicSet_def]

/-- Zero belongs to `PaperLib.Metric.harmonicSet`. -/
@[simp]
theorem zero_mem_harmonicSet : (0 : ℝ) ∈ harmonicSet :=
  (mem_harmonicSet_iff 0).mpr (Or.inl rfl)

/-- Every reciprocal `(n + 1 : ℝ)⁻¹` belongs to `PaperLib.Metric.harmonicSet`. -/
theorem inv_natCast_add_one_mem_harmonicSet (n : ℕ) : ((n + 1 : ℝ)⁻¹) ∈ harmonicSet :=
  (mem_harmonicSet_iff _).mpr (Or.inr ⟨n, rfl⟩)

/-- The harmonic set is contained in `[0, 1]`. -/
theorem harmonicSet_subset_Icc_zero_one : harmonicSet ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rcases (mem_harmonicSet_iff x).mp hx with rfl | ⟨n, rfl⟩
  · exact ⟨le_refl 0, zero_le_one⟩
  · have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact ⟨by positivity, inv_le_one_of_one_le₀ hn1⟩

/-- The harmonic set is compact in $\mathbb{R}$. -/
theorem isCompact_harmonicSet : IsCompact harmonicSet := by
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [harmonicSet_def, Set.singleton_union] using htend.isCompact_insert_range

/-- The harmonic set is countable, hence has Hausdorff dimension $0$. -/
theorem dimH_harmonicSet : dimH harmonicSet = 0 :=
  ((Set.countable_singleton (0 : ℝ)).union (Set.countable_range _)).dimH_zero

private lemma reciprocal_sep_of_le {K M : ℕ} (hK : 1 ≤ K) (r : ℝ)
    (hr : 2 * r < (((K : ℝ) + (M : ℝ)) ^ 2)⁻¹) :
    ∀ i j : Fin M, i ≠ j → 2 * r < dist (((K + i.1 : ℝ)⁻¹)) (((K + j.1 : ℝ)⁻¹)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hlt {a b : Fin M} (hab : a.1 < b.1) :
      2 * r < dist (((K + a.1 : ℝ)⁻¹)) (((K + b.1 : ℝ)⁻¹)) := by
    have ha : (0 : ℝ) < K + a.1 := add_pos_of_pos_of_nonneg hK_pos (Nat.cast_nonneg _)
    have hb : (0 : ℝ) < K + b.1 := add_pos_of_pos_of_nonneg hK_pos (Nat.cast_nonneg _)
    have hab' : (a.1 : ℝ) < b.1 := by exact_mod_cast hab
    have haM : (K + a.1 : ℝ) ≤ K + M := by linarith [show (a.1 : ℝ) ≤ M by exact_mod_cast a.2.le]
    have hbM : (K + b.1 : ℝ) ≤ K + M := by linarith [show (b.1 : ℝ) ≤ M by exact_mod_cast b.2.le]
    rw [show dist (((K + a.1 : ℝ)⁻¹)) (((K + b.1 : ℝ)⁻¹)) =
        ((K + b.1 : ℝ) - (K + a.1 : ℝ)) / ((K + a.1 : ℝ) * (K + b.1 : ℝ)) by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (inv_strictAnti₀ ha (by linarith)))]
      field_simp]
    calc 2 * r < 1 / (K + M : ℝ) ^ 2 := by simpa [one_div] using hr
      _ ≤ 1 / ((K + a.1 : ℝ) * (K + b.1 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
      _ ≤ ((K + b.1 : ℝ) - (K + a.1 : ℝ)) / ((K + a.1 : ℝ) * (K + b.1 : ℝ)) :=
          div_le_div_of_nonneg_right
            (by linarith [show (a.1 + 1 : ℝ) ≤ b.1 by exact_mod_cast hab]) (mul_pos ha hb).le
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  exacts [hlt h, by rw [dist_comm]; exact hlt h]

private lemma upperBoxDim_harmonicSet_le : upperBoxDim harmonicSet ≤ 1 / 2 := by
  refine (upperBoxDim_le_of_hasBoxScaling (C := 8) (s := 1 / 2)
    ⟨isCompact_harmonicSet.isBounded, fun ε hε0 hε1 ↦ ?_⟩).trans_eq (by simp)
  classical
  -- Step 1: Split `harmonicSet` at index `K = ⌊ε⁻¹/²⌋ + 1` and build a hybrid `ε/2`-cover.
  have hεp : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  let r := (ε : ℝ) / 2
  have hrp : 0 < r := half_pos hεp
  let sε := Real.sqrt (ε : ℝ)⁻¹
  have hsεp : 0 < sε := Real.sqrt_pos.mpr (inv_pos.mpr hεp)
  let K := ⌊sε⌋₊ + 1
  let J := ⌊(2 : ℝ) * sε⌋₊ + 1
  let S₁ := (Finset.range K).image (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹))
  let S₂ := (Finset.range J).image (fun j : ℕ ↦ (j : ℝ) * r)
  have hcov : IsCover (ε / 2) harmonicSet ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hx
    rcases (mem_harmonicSet_iff x).mp hx with rfl | ⟨n, rfl⟩
    · exact mem_iUnion₂.mpr ⟨0, Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩)),
        mem_closedBall_self (by positivity)⟩
    · by_cases hnK : n < K
      · exact mem_iUnion₂.mpr ⟨_, Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnK, rfl⟩)),
          mem_closedBall_self (by positivity)⟩
      · push Not at hnK
        have hle : ((n + 1 : ℝ)⁻¹) ≤ sε⁻¹ := inv_anti₀ hsεp <| by
          have : (K : ℝ) ≤ n := by exact_mod_cast hnK
          linarith [show sε < K by dsimp [K]; push_cast; exact Nat.lt_floor_add_one sε]
        have hdiv : sε⁻¹ / r = 2 * sε := by
          dsimp [r, sε]
          rw [Real.sqrt_inv, inv_inv]
          have := Real.mul_self_sqrt hεp.le
          field_simp
          linarith
        have hlt : ((n + 1 : ℝ)⁻¹) / r < J :=
          (div_le_div_of_nonneg_right hle hrp.le).trans_lt <| hdiv.symm ▸ by
            dsimp [J]
            push_cast
            exact Nat.lt_floor_add_one (2 * sε)
        refine mem_iUnion₂.mpr ⟨(⌊((n + 1 : ℝ)⁻¹) / r⌋₊ : ℝ) * r, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr
            ((Nat.floor_lt (by positivity)).mpr hlt), rfl⟩)), ?_⟩
        rw [mem_closedBall, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr <| (le_div_iff₀ hrp).mp
          (Nat.floor_le (by positivity : 0 ≤ ((n + 1 : ℝ)⁻¹) / r))),
          show ((ε / 2 : ℝ≥0) : ℝ) = r by rfl]
        linarith [(div_lt_iff₀ hrp).mp (Nat.lt_floor_add_one (((n + 1 : ℝ)⁻¹) / r))]
  -- Step 2: Convert the external `(ε/2)`-cover to an internal `ε`-cover bound `≤ 8 * ε⁻¹/²`.
  have hcov_int : coveringNumber ε harmonicSet ≤ ((S₁ ∪ S₂).card : ℕ∞) :=
    ((congrArg (coveringNumber · harmonicSet) (by ext; push_cast; ring : ε = 2 * (ε / 2))).trans_le
      (coveringNumber_two_mul_le_externalCoveringNumber _ _)).trans <|
      hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard _)
  have hsε1 : 1 ≤ sε := by
    simpa [sε] using Real.sqrt_le_sqrt ((one_le_inv₀ hεp).mpr (by exact_mod_cast hε1))
  have hle_r : ((S₁ ∪ S₂).card : ℝ) ≤ K + J := by
    exact_mod_cast (Finset.card_union_le S₁ S₂).trans
      (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
  refine (ENat.toENNReal_mono hcov_int).trans ?_
  rw [show (((S₁ ∪ S₂).card : ℕ∞) : ℝ≥0∞) = (S₁ ∪ S₂).card by simp,
    ← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  have hpow : (ε : ℝ)⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ) = sε := by
    dsimp [sε]
    rw [Real.sqrt_eq_rpow]
  have hK : (K : ℝ) ≤ sε + 1 := by
    dsimp [K]
    push_cast
    linarith [Nat.floor_le hsεp.le]
  have hJ : (J : ℝ) ≤ 2 * sε + 1 := by
    dsimp [J]
    push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * sε)]
  change ((S₁ ∪ S₂).card : ℝ) ≤ 8 * (ε : ℝ)⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ)
  rw [hpow]
  linarith

private lemma one_half_le_lowerBoxDim_harmonicSet :
    (1 / 2 : ℝ≥0∞) ≤ lowerBoxDim harmonicSet := by
  rw [lowerBoxDim_def]
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra hs_lt
  push Not at hs_lt
  -- Step 1: Choose a small scale `ε` where `(ε⁻¹)^(1/2 - s) > 4 * C` and `ε⁻¹ ≥ 64`.
  have hdiff : 0 < (1 / 2 : ℝ) - (s : ℝ) := sub_pos.mpr (by
    simpa using NNReal.coe_lt_coe.mpr
      (ENNReal.coe_lt_coe.mp (show (s : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simpa using hs_lt)))
  obtain ⟨u, hupow, hu64⟩ := (((tendsto_rpow_atTop hdiff).eventually
    (eventually_gt_atTop (4 * (C : ℝ)))).and (eventually_ge_atTop (64 : ℝ))).exists
  have hup : 0 < u := lt_of_lt_of_le (by norm_num) hu64
  let δ := Real.toNNReal u⁻¹
  have hδ : (δ : ℝ) = u⁻¹ := Real.coe_toNNReal _ (by positivity)
  obtain ⟨ε, hε0, hεδ, hε_cov⟩ := hC.2 (by rw [← NNReal.coe_pos, hδ]; positivity)
  have hεp : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  have hu_le : u ≤ (ε : ℝ)⁻¹ :=
    (le_inv_comm₀ hup hεp).mpr (by rw [← hδ]; exact NNReal.coe_le_coe.mpr hεδ)
  -- Step 2: Separate the first `M = ⌊ε⁻¹/² / 2⌋` reciprocal points by distance `> 2ε`.
  let sε := Real.sqrt (ε : ℝ)⁻¹
  let M := ⌊sε / 2⌋₊
  have hsε8 : (8 : ℝ) ≤ sε := by
    have h8 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [sε]
    rw [← h8]
    exact Real.sqrt_le_sqrt (hu64.trans hu_le)
  have hsep : 2 * (ε : ℝ) < ((((1 : ℕ) : ℝ) + M) ^ 2)⁻¹ := by
    have hMl : (M : ℝ) ≤ sε / 2 := Nat.floor_le (by positivity)
    have hsq : (((1 : ℕ) : ℝ) + M) ^ 2 ≤ (25 / 64 : ℝ) * (ε : ℝ)⁻¹ := calc
      (((1 : ℕ) : ℝ) + M) ^ 2 ≤ ((5 / 8 : ℝ) * sε) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by norm_num; linarith) 2
      _ = (25 / 64 : ℝ) * (ε : ℝ)⁻¹ := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hεp.le)]
          norm_num
    exact (lt_inv_comm₀ (by positivity) (by positivity)).mp (by rw [mul_inv]; linarith)
  have hMc := (card_le_coveringNumber_of_sep (fun i : Fin M ↦ (((1 : ℕ) + i.1 : ℝ)⁻¹))
    (fun i ↦ by simpa [add_comm] using inv_natCast_add_one_mem_harmonicSet i.1)
    (reciprocal_sep_of_le (K := 1) (M := M) le_rfl (ε : ℝ) hsep)).trans hε_cov
  -- Step 3: Compare `M ≤ C * (ε⁻¹)^s` with the asymptotic lower bound `M > (1/4) * ε⁻¹/²`.
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hMc
  have hmul := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le hupow (Real.rpow_le_rpow hup.le hu_le hdiff.le))
    (Real.rpow_pos_of_pos (inv_pos.mpr hεp) (s : ℝ))
  rw [← Real.rpow_add (inv_pos.mpr hεp), sub_add_cancel, ← Real.sqrt_eq_rpow] at hmul
  linarith [show (M : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) by simpa using hMc,
    Nat.lt_floor_add_one (sε / 2)]

/-- Exact lower box-counting dimension of the harmonic set ($\underline{\dim}_{\mathrm{B}} =
1/2$). -/
theorem lowerBoxDim_harmonicSet : lowerBoxDim harmonicSet = 1 / 2 :=
  le_antisymm ((lowerBoxDim_le_upperBoxDim _).trans upperBoxDim_harmonicSet_le)
    one_half_le_lowerBoxDim_harmonicSet

/-- Exact upper box-counting dimension of the harmonic set ($\overline{\dim}_{\mathrm{B}} =
1/2$). -/
theorem upperBoxDim_harmonicSet : upperBoxDim harmonicSet = 1 / 2 :=
  le_antisymm upperBoxDim_harmonicSet_le
    (one_half_le_lowerBoxDim_harmonicSet.trans (lowerBoxDim_le_upperBoxDim _))

/-- Exact Assouad dimension of the harmonic set ($\dim_{\mathrm{A}} = 1$). -/
theorem assouadDim_harmonicSet : assouadDim harmonicSet = 1 := by
  refine le_antisymm ((assouadDim_mono (subset_univ _)).trans assouadDim_univ_real.le)
    (one_le_assouadDim_of_sep 8 (by norm_num) (fun k ↦ k + 2) (fun _ ↦ by omega)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)) fun k ↦ ?_)
  let N := k + 2
  have hNp : (0 : ℝ) < N := by positivity
  let R := Real.toNNReal ((2 * (N : ℝ))⁻¹)
  let r := Real.toNNReal ((16 * (N : ℝ) ^ 2)⁻¹)
  have hR : (R : ℝ) = (2 * (N : ℝ))⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hr : (r : ℝ) = (16 * (N : ℝ) ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  refine ⟨((N : ℝ)⁻¹), R, r, fun j ↦ ((N + j.1 : ℝ)⁻¹),
    (mem_harmonicSet_iff _).mpr (Or.inr ⟨k + 1, by dsimp [N]; push_cast; ring_nf⟩),
    by rw [← NNReal.coe_pos, hr]; positivity,
    by rw [← NNReal.coe_le_coe, hr, hR]
       exact inv_anti₀ (by positivity)
         (by nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast (show 2 ≤ k + 2 by omega)]),
    by rw [hR, hr]; field_simp; ring,
    fun j ↦ ⟨(mem_harmonicSet_iff _).mpr (Or.inr ⟨k + 1 + j.1, by dsimp [N]; push_cast; ring_nf⟩),
      by rw [mem_closedBall, Real.dist_eq, hR, abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hNp
           (by linarith [Nat.cast_nonneg (α := ℝ) j.1]))), neg_sub]
         have : (j.1 : ℝ) ≤ N := by exact_mod_cast j.2.le
         have := inv_anti₀ (by positivity : (0 : ℝ) < N + j.1) (by linarith : (N + j.1 : ℝ) ≤ 2 * N)
         have : (N : ℝ)⁻¹ - (2 * (N : ℝ))⁻¹ = (2 * (N : ℝ))⁻¹ := by field_simp; ring
         linarith⟩,
    reciprocal_sep_of_le (K := N) (M := N) (by omega) (r : ℝ) (by
      rw [hr, show ((N : ℝ) + N) ^ 2 = 4 * (N : ℝ) ^ 2 by ring]
      calc 2 * (16 * (N : ℝ) ^ 2)⁻¹ = (1 / 8 : ℝ) / (N : ℝ) ^ 2 := by field_simp; ring
        _ < (1 / 4 : ℝ) / (N : ℝ) ^ 2 := by gcongr; norm_num
        _ = (4 * (N : ℝ) ^ 2)⁻¹ := by field_simp)⟩

/-- Strict three-way dimension separation on the compact harmonic set. -/
theorem harmonicSet_strict_dimension_separation :
    IsCompact harmonicSet ∧ dimH harmonicSet = 0 ∧
      lowerBoxDim harmonicSet = 1 / 2 ∧ upperBoxDim harmonicSet = 1 / 2 ∧
      assouadDim harmonicSet = 1 ∧ dimH harmonicSet < upperBoxDim harmonicSet ∧
      upperBoxDim harmonicSet < assouadDim harmonicSet :=
  ⟨isCompact_harmonicSet, dimH_harmonicSet, lowerBoxDim_harmonicSet,
    upperBoxDim_harmonicSet, assouadDim_harmonicSet,
    by rw [dimH_harmonicSet, upperBoxDim_harmonicSet]; norm_num,
    by rw [upperBoxDim_harmonicSet, assouadDim_harmonicSet]; norm_num⟩

/-! #### Super-Exponential Arithmetic Block Set: $\dim_{\mathrm{H}} = \dim_{\mathrm{B}} = 0 <
\dim_{\mathrm{A}} = 1$ -/

/-- The super-exponential arithmetic block set in $[0, 1] \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def superExpBlockSet : Set ℝ :=
  {0} ∪ ⋃ (k : ℕ), (fun j : Fin (2 ^ (k + 1)) ↦
    (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) + (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ))) '' Set.univ

/-- Definitional unfolding of `PaperLib.Metric.superExpBlockSet`. -/
theorem superExpBlockSet_def :
    superExpBlockSet = {0} ∪ ⋃ (k : ℕ), (fun j : Fin (2 ^ (k + 1)) ↦
      (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) +
        (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ))) '' Set.univ :=
  rfl

/-- Membership characterization for `PaperLib.Metric.superExpBlockSet`. -/
theorem mem_superExpBlockSet_iff (x : ℝ) :
    x ∈ superExpBlockSet ↔ x = 0 ∨ ∃ (k : ℕ) (j : Fin (2 ^ (k + 1))),
      (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) +
        (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ)) = x := by
  simp only [superExpBlockSet_def, mem_union, mem_singleton_iff, mem_iUnion, mem_image, mem_univ,
    true_and]

/-- Zero belongs to `PaperLib.Metric.superExpBlockSet`. -/
@[simp]
theorem zero_mem_superExpBlockSet : (0 : ℝ) ∈ superExpBlockSet :=
  (mem_superExpBlockSet_iff 0).mpr (Or.inl rfl)

private lemma superExpBlock_bounds (k : ℕ) (j : Fin (2 ^ (k + 1))) :
    0 < (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) + (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ)) ∧
    (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) + (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ)) <
      2 * (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) := by
  have hδp : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ)) := by positivity
  have hprod : (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ)) =
      (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (k + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    push_cast
    ring
  have hst := hprod ▸ mul_lt_mul_of_pos_right (show (j : ℝ) < 2 ^ (k + 1) by exact_mod_cast j.2) hδp
  exact ⟨by positivity, by linarith⟩

/-- The super-exponential arithmetic block set is contained in `[0, 1]`. -/
theorem superExpBlockSet_subset_Icc_zero_one : superExpBlockSet ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  rcases (mem_superExpBlockSet_iff x).mp hx with rfl | ⟨k, j, rfl⟩
  · exact ⟨le_refl 0, zero_le_one⟩
  · obtain ⟨hlo, hhi⟩ := superExpBlock_bounds k j
    have hpow : (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) ≤ (1 / 2 : ℝ) := by
      refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (m := -((k + 1) ^ 2 : ℤ))
        (n := -1) ?_).trans_eq (by norm_num)
      have : (0 : ℤ) ≤ k := Nat.cast_nonneg k
      nlinarith
    exact ⟨hlo.le, by linarith⟩

/-- The super-exponential arithmetic block set is compact in $\mathbb{R}$. -/
theorem isCompact_superExpBlockSet : IsCompact superExpBlockSet := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (closure_subset_iff_isClosed.mp fun x hx ↦ ?_) superExpBlockSet_subset_Icc_zero_one
  by_cases hx0 : x = 0
  · exact (mem_superExpBlockSet_iff x).mpr (Or.inl hx0)
  have ht2 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
    simpa using h0
  obtain ⟨K, hK⟩ := (ht2.eventually (gt_mem_nhds (abs_pos.mpr hx0))).exists
  let F : Set ℝ := ⋃ k ∈ Finset.range K, (fun j : Fin (2 ^ (k + 1)) ↦
    (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) +
      (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ))) '' Set.univ
  have hF_sub : F ⊆ superExpBlockSet := fun y hy ↦ by
    rcases mem_iUnion₂.mp hy with ⟨k, _, j, _, rfl⟩
    exact (mem_superExpBlockSet_iff _).mpr (Or.inr ⟨k, j, rfl⟩)
  have hF_fin : F.Finite := (Finset.range K).finite_toSet.biUnion fun _ _ ↦ Set.toFinite _
  rw [← hF_fin.isClosed.closure_eq] at hF_sub
  refine hF_sub (_root_.Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_)
  obtain ⟨y, hyS, hyd⟩ := _root_.Metric.mem_closure_iff.mp hx
    (min δ (|x| - 2 * (1 / 2 : ℝ) ^ K)) (lt_min hδ (sub_pos.mpr (by simpa using hK)))
  have hy_abs : 2 * (1 / 2 : ℝ) ^ K < |y| := by
    have : |x - y| < |x| - 2 * (1 / 2 : ℝ) ^ K := by
      simpa [Real.dist_eq] using lt_of_lt_of_le hyd (min_le_right _ _)
    linarith [abs_sub_abs_le_abs_sub x y]
  refine ⟨y, ?_, lt_of_lt_of_le hyd (min_le_left _ _)⟩
  rcases (mem_superExpBlockSet_iff y).mp hyS with rfl | ⟨k, j, rfl⟩
  · simp only [abs_zero] at hy_abs
    linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K by positivity]
  · by_cases hkK : k < K
    · exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkK, ⟨j, mem_univ _, rfl⟩⟩
    · push Not at hkK
      obtain ⟨hlo, hhi⟩ := superExpBlock_bounds k j
      rw [abs_of_pos hlo] at hy_abs
      have hpow : (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) ≤ (1 / 2 : ℝ) ^ K := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have : (K : ℤ) ≤ k := by exact_mod_cast hkK
        nlinarith
      linarith

/-- The super-exponential arithmetic block set is countable, hence has Hausdorff dimension $0$. -/
theorem dimH_superExpBlockSet : dimH superExpBlockSet = 0 :=
  ((Set.countable_singleton (0 : ℝ)).union
    (Set.countable_iUnion fun _ ↦ (Set.toFinite _).countable)).dimH_zero

/-- Exact upper box-counting dimension of `PaperLib.Metric.superExpBlockSet`
($\overline{\dim}_{\mathrm{B}} = 0$). -/
theorem upperBoxDim_superExpBlockSet : upperBoxDim superExpBlockSet = 0 := by
  classical
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_) bot_le
  by_cases htop : t = ⊤
  · simp [htop]
  lift t to ℝ≥0 using htop
  have htp : (0 : ℝ) < t := NNReal.coe_pos.mpr (by exact_mod_cast ht)
  let C := Real.toNNReal (1 + 4 * (2 : ℝ) ^ (1 / (4 * (t : ℝ)) + t))
  have hCc : (C : ℝ) = 1 + 4 * (2 : ℝ) ^ (1 / (4 * (t : ℝ)) + t) :=
    Real.coe_toNNReal _ (by positivity)
  refine upperBoxDim_le_of_hasBoxScaling
    (C := C) (s := t) ⟨isCompact_superExpBlockSet.isBounded, fun ε hε0 hε1 ↦ ?_⟩
  -- Step 1: Truncate blocks at `K = ⌊√(log₂(2/ε))⌋ + 1` and cover tail blocks by `closedBall 0 ε`.
  have hεp : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε0
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L := Real.log (2 / ε) / Real.log 2
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one <| (one_le_div hl2).mpr <|
    Real.log_le_log zero_lt_two ((le_div_iff₀ hεp).mpr (by linarith [show (ε : ℝ) ≤ 1 from hε1]))
  have h2L : (2 : ℝ) ^ L = 2 / ε := by
    rw [Real.rpow_def_of_pos zero_lt_two,
      show Real.log 2 * L = Real.log (2 / ε) from mul_div_cancel₀ _ hl2.ne',
      Real.exp_log (by positivity)]
  let K := ⌊Real.sqrt L⌋₊ + 1
  let S := insert 0 ((Finset.range K).biUnion fun k : ℕ ↦
    Finset.univ.image fun j : Fin (2 ^ (k + 1)) ↦
      (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) + (j : ℝ) * (2 : ℝ) ^ (-((k + 1) ^ 2 + (k + 1) : ℤ)))
  have hS_sub : (S : Set ℝ) ⊆ superExpBlockSet := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyU
    · exact zero_mem_superExpBlockSet
    · obtain ⟨k, _, hyB⟩ := Finset.mem_biUnion.mp hyU
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyB
      exact (mem_superExpBlockSet_iff _).mpr (Or.inr ⟨k, j, rfl⟩)
  have hS_cov : IsCover ε superExpBlockSet (S : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro x hx
    rcases (mem_superExpBlockSet_iff x).mp hx with rfl | ⟨k, j, rfl⟩
    · exact mem_iUnion₂.mpr ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        mem_closedBall_self hεp.le⟩
    · by_cases hkK : k < K
      · exact mem_iUnion₂.mpr ⟨_, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)), mem_closedBall_self hεp.le⟩
      · push Not at hkK
        refine mem_iUnion₂.mpr ⟨0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (superExpBlock_bounds k j).1.le]
        have hLsq : L ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have : (K : ℝ) ≤ k := by exact_mod_cast hkK
          have h1 : Real.sqrt L < ((k + 1 : ℕ) : ℝ) := by
            push_cast
            linarith [show Real.sqrt L < K by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _]
          simpa [Real.sq_sqrt hLp.le] using pow_le_pow_left₀ (Real.sqrt_nonneg L) h1.le 2
        have hpow : (2 : ℝ) ^ (-((k + 1) ^ 2 : ℤ)) ≤ (2 : ℝ) ^ (-L) := by
          rw [← Real.rpow_intCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [Int.cast_neg]
          push_cast at hLsq ⊢
          linarith
        rw [Real.rpow_neg zero_le_two, h2L, inv_div] at hpow
        linarith [(superExpBlock_bounds k j).2]
  -- Step 2: Bound `S.card ≤ 1 + 2^(K + 1) ≤ C * ε^(-t)` via `√L ≤ t * L + 1 / (4 * t)`.
  have hsum2 : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ (k + 1) ≤ 2 ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := Nat.one_le_pow m 2 (by norm_num)
      omega
  have hS_card : (S.card : ℝ) ≤ 1 + (2 : ℝ) ^ (K + 1) := by
    exact_mod_cast (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      ((Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun _ _ ↦
        Finset.card_image_le.trans (by simp)).trans (hsum2 K))) 1 |>.trans (by omega)
  have hsqrt : Real.sqrt L ≤ (t : ℝ) * L + 1 / (4 * (t : ℝ)) := by
    have := mul_nonneg htp.le (sq_nonneg (Real.sqrt L - 1 / (2 * (t : ℝ))))
    have : (t : ℝ) * (Real.sqrt L - 1 / (2 * (t : ℝ))) ^ 2 =
        (t : ℝ) * L - Real.sqrt L + 1 / (4 * (t : ℝ)) := by
      rw [sub_sq, Real.sq_sqrt hLp.le]
      field_simp
      ring
    linarith
  have h2K : (2 : ℝ) ^ (K + 1) ≤ 4 * (2 : ℝ) ^ (1 / (4 * (t : ℝ)) + t) * (ε : ℝ)⁻¹ ^ (t : ℝ) := by
    have hK_le : (K : ℝ) ≤ Real.sqrt L + 1 := by
      dsimp [K]
      push_cast
      linarith [Nat.floor_le (Real.sqrt_nonneg L)]
    have h4 : (2 : ℝ) ^ ((t : ℝ) * L) = (2 : ℝ) ^ (t : ℝ) * (ε : ℝ)⁻¹ ^ (t : ℝ) := by
      rw [mul_comm, Real.rpow_mul zero_le_two, h2L, div_eq_mul_inv,
        Real.mul_rpow zero_le_two (inv_nonneg.mpr hεp.le)]
    calc (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ (Real.sqrt L + 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 4 * (2 : ℝ) ^ (Real.sqrt L) := by
          rw [Real.rpow_add zero_lt_two]
          norm_num
          ring
      _ ≤ 4 * (2 : ℝ) ^ ((t : ℝ) * L + 1 / (4 * (t : ℝ))) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt) (by positivity)
      _ = 4 * (2 : ℝ) ^ (1 / (4 * (t : ℝ)) + t) * (ε : ℝ)⁻¹ ^ (t : ℝ) := by
          rw [Real.rpow_add zero_lt_two, h4, Real.rpow_add zero_lt_two]
          ring
  have h1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ ^ (t : ℝ) :=
    Real.one_le_rpow ((one_le_inv₀ hεp).mpr (by exact_mod_cast hε1)) htp.le
  have hfinal : (S.card : ℝ) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (t : ℝ) := by
    rw [hCc]
    nlinarith
  refine (ENat.toENNReal_mono (show coveringNumber ε superExpBlockSet ≤ (S.card : ℕ∞) by
    simpa [Set.encard_coe_eq_coe_finsetCard] using hS_cov.coveringNumber_le_encard hS_sub)).trans ?_
  rw [show ((S.card : ℕ∞) : ℝ≥0∞) = (S.card : ℝ≥0∞) by simp, ← ENNReal.coe_natCast,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa using hfinal

/-- Exact lower box-counting dimension of `PaperLib.Metric.superExpBlockSet`. -/
theorem lowerBoxDim_superExpBlockSet : lowerBoxDim superExpBlockSet = 0 :=
  le_antisymm ((lowerBoxDim_le_upperBoxDim superExpBlockSet).trans
    upperBoxDim_superExpBlockSet.le) bot_le

/-- Exact Assouad dimension of `PaperLib.Metric.superExpBlockSet` ($\dim_{\mathrm{A}} = 1$). -/
theorem assouadDim_superExpBlockSet : assouadDim superExpBlockSet = 1 := by
  have htend : Tendsto (fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℝ)) atTop atTop := by
    have hf : (fun k : ℕ ↦ ((2 ^ (k + 1) : ℕ) : ℝ)) = (fun n : ℕ ↦ (2 : ℝ) ^ n) ∘ (· + 1) := by
      ext k
      push_cast
      rfl
    rw [hf]
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  refine le_antisymm ((assouadDim_mono (subset_univ _)).trans assouadDim_univ_real.le)
    (one_le_assouadDim_of_sep 4 (by norm_num) (fun k ↦ 2 ^ (k + 1))
      (fun _ ↦ pow_pos zero_lt_two _) htend fun k ↦ ?_)
  let m := k + 1
  let a : ℝ := (2 : ℝ) ^ (-(m ^ 2 : ℤ))
  let δ : ℝ := (2 : ℝ) ^ (-(m ^ 2 + m : ℤ))
  let R := Real.toNNReal a
  let r := Real.toNNReal (δ / 4)
  have hR : (R : ℝ) = a := Real.coe_toNNReal _ (by positivity)
  have hr : (r : ℝ) = δ / 4 := Real.coe_toNNReal _ (by positivity)
  have hδp : 0 < δ := by positivity
  have hprod : (2 : ℝ) ^ m * δ = a := by
    dsimp [a, δ]
    rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    ring
  refine ⟨a, R, r, fun j ↦ a + (j : ℝ) * δ,
    (mem_superExpBlockSet_iff _).mpr (Or.inr ⟨k, ⟨0, pow_pos zero_lt_two _⟩, by simp [a, m]⟩),
    by rw [← NNReal.coe_pos, hr]; positivity,
    by rw [← NNReal.coe_le_coe, hr, hR, ← hprod]
       nlinarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := m)],
    by rw [hR, hr, ← hprod]; push_cast [m]; field_simp,
    fun j ↦ ⟨(mem_superExpBlockSet_iff _).mpr (Or.inr ⟨k, j, rfl⟩), by
      rw [mem_closedBall, Real.dist_eq, hR, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast j.2.le) hδp.le).trans hprod.le⟩,
    fun i j hij ↦ by
      rw [Real.dist_eq, hr, show a + (i : ℝ) * δ - (a + (j : ℝ) * δ) = ((i : ℝ) - j) * δ by ring,
        abs_mul, abs_of_pos hδp]
      have hge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast hlt)), neg_sub]
          linarith [show (i.1 + 1 : ℝ) ≤ j.1 by exact_mod_cast hlt]
        · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))]
          linarith [show (j.1 + 1 : ℝ) ≤ i.1 by exact_mod_cast hgt]
      nlinarith⟩

/-- Strict dimension separation on the compact super-exponential arithmetic block set. -/
theorem superExpBlockSet_strict_dimension_separation :
    IsCompact superExpBlockSet ∧ dimH superExpBlockSet = 0 ∧
      lowerBoxDim superExpBlockSet = 0 ∧ upperBoxDim superExpBlockSet = 0 ∧
      assouadDim superExpBlockSet = 1 ∧
      upperBoxDim superExpBlockSet < assouadDim superExpBlockSet :=
  ⟨isCompact_superExpBlockSet, dimH_superExpBlockSet, lowerBoxDim_superExpBlockSet,
    upperBoxDim_superExpBlockSet, assouadDim_superExpBlockSet,
    by rw [upperBoxDim_superExpBlockSet, assouadDim_superExpBlockSet]; norm_num⟩

/-! #### Unit Interval Equality and Bi-Lipschitz Invariance Check -/

/-- On the compact unit interval $[0, 1] \subseteq \mathbb{R}$, all four dimensions equal $1$. -/
theorem unitInterval_dimension_chain_eq_one :
    dimH (Set.Icc (0 : ℝ) 1) = 1 ∧ lowerBoxDim (Set.Icc (0 : ℝ) 1) = 1 ∧
      upperBoxDim (Set.Icc (0 : ℝ) 1) = 1 ∧ assouadDim (Set.Icc (0 : ℝ) 1) = 1 := by
  have hdimH : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [← segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1), Real.dimH_segment zero_ne_one]
  exact ⟨hdimH, lowerBoxDim_Icc_zero_one, upperBoxDim_Icc_zero_one, assouadDim_Icc_zero_one⟩

-- Sanity check for bi-Lipschitz invariance on `[0, 1]` under `x ↦ 2 * x + 1`.
example :
    BiLipschitzOnWith (1 / 2 : ℝ≥0) 2 (fun x : ℝ ↦ 2 * x + 1) (Set.Icc (0 : ℝ) 1) ∧
      assouadDim ((fun x : ℝ ↦ 2 * x + 1) '' Set.Icc (0 : ℝ) 1) = 1 ∧
      lowerBoxDim ((fun x : ℝ ↦ 2 * x + 1) '' Set.Icc (0 : ℝ) 1) = 1 ∧
      upperBoxDim ((fun x : ℝ ↦ 2 * x + 1) '' Set.Icc (0 : ℝ) 1) = 1 := by
  have hbl : BiLipschitzOnWith (1 / 2 : ℝ≥0) 2 (fun x : ℝ ↦ 2 * x + 1) (Set.Icc (0 : ℝ) 1) := by
    rw [biLipschitzOnWith_iff_dist]
    intro x _ y _
    simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show 2 * x + 1 - (2 * y + 1) = 2 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> linarith
  exact ⟨hbl, hbl.assouadDim_image.trans assouadDim_Icc_zero_one,
    hbl.lowerBoxDim_image.trans lowerBoxDim_Icc_zero_one,
    hbl.upperBoxDim_image.trans upperBoxDim_Icc_zero_one⟩

end SeparationExamples

end Metric

end PaperLib

end
