/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Internal Points, Operator Weak-Separation Compactness, and DNF Chebyshev Separation

Reusable functional-analytic and probability infrastructure for nonparametric uniform hypothesis
testing:

1. **Relative internal points and Baire-category radial scaling**:
   `Analysis.IsInternalPoint`, `Analysis.IsInternalZero`, and
   `Convex.exists_neg_smul_subset_of_isClosed_of_isBounded_of_isInternalZero`, establishing via the
   Baire category theorem that if `0` is a relative internal point (in the intrinsic core) of a
   closed, bounded, convex subset `K` of a real Banach space `E`, then `r₀ • K ⊆ K` for some
   uniform scalar `r₀ < 0`.
2. **Operator weak-separation compactness**:
   `Statistics.isCompact_closure_of_not_mem_weakClosure_image`,
   `Statistics.isCompact_closure_of_not_mem_weakClosure_image'`, and
   `Statistics.isCompact_closure_of_not_mem_weakClosure_inter`, proving that if `U ⊆ E` is bounded
   and convex with `0` (or `x₀`) an internal point of `closure U`, and a bounded linear operator
   `B : E →L[ℝ] F` maps `U \ closedBall x₀ ρ` away from `B x₀` in the weak topology of `F` for
   every `ρ > 0`, then `closure U` is compact in `E` (without requiring `B` to be bounded below
   or `E, F` separable).
3. **Uniformly convex weak-to-norm compactness**:
   `Statistics.isCompact_closure_of_clusterPt_norm_eq`, proving via the Radon–Riesz property in
   reflexive uniformly convex Banach spaces that if every weak cluster point along a sequence in a
   bounded set `U` preserves the limit norm, then `closure U` is compact.
4. **DNF Chebyshev separation and diagonal extraction**:
   `Statistics.exists_uniformlyConsistent_dnf_tests_of_variance`,
   `Statistics.exists_seq_tendsto_zero_diagonal`, and
   `Statistics.exists_nhdsWithin_tendsto_zero_diagonal`, constructing finite disjunctive-normal-form
   empirical tests with $O(1/n)$ error bounds when two families of distributions are separated in
   expectation by finitely many bounded-variance observables, and extracting approaching radius
   sequences `ρ_n → 0` and `ρ_ε → 0` by diagonalization.

All results are proved under standard Lean axioms.

## Main definitions

- `Analysis.IsInternalPoint`, `Analysis.IsInternalZero`: relative algebraic internal-point
  (intrinsic core) predicates.

## Main results

- `Convex.exists_neg_smul_subset_of_isClosed_of_isBounded_of_isInternalZero`,
  `Convex.exists_pos_smul_sub_mem_of_isClosed_of_isBounded_of_isInternalZero`: uniform negative
  radial and difference scaling on closed bounded convex sets via Baire category.
- `Statistics.exists_finset_dual_sep_of_not_mem_weakClosure`,
  `Statistics.isCompact_closure_of_not_mem_weakClosure_inter`,
  `Statistics.isCompact_closure_of_not_mem_weakClosure_image`,
  `Statistics.isCompact_closure_of_not_mem_weakClosure_image'`: weak-separation compactness
  criteria.
- `Statistics.isCompact_closure_of_clusterPt_norm_eq`: uniformly convex weak-to-norm compactness
  criterion.
- `Statistics.exists_uniformlyConsistent_dnf_tests_of_variance`: DNF Chebyshev separation tests.
- `Statistics.exists_seq_tendsto_zero_diagonal`,
  `Statistics.exists_nhdsWithin_tendsto_zero_diagonal`: diagonal radius extraction for discrete
  sample sizes and continuous noise levels.

## References

- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991, ISBN 0-07-054236-8.
- R. D. Shah and J. Peters, "The hardness of conditional independence testing and the generalised
  covariance measure", *Ann. Statist.* **48** (2020), no. 3, 1514–1538,
  doi:10.1214/19-aos1857.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511802256.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Analysis

section InternalPoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point `x₀` is a *relative internal point* (in the intrinsic core) of `K : Set E` if
`x₀ ∈ K` and for every `v ∈ K` there exists `r < 0` such that `x₀ + r • (v - x₀) ∈ K`.
Note that this quantifies over `v ∈ K` rather than over the ambient space `E`. -/
@[expose] def IsInternalPoint (K : Set E) (x₀ : E) : Prop :=
  x₀ ∈ K ∧ ∀ v ∈ K, ∃ r : ℝ, r < 0 ∧ x₀ + r • (v - x₀) ∈ K

/-- Definitional unfolding of `Analysis.IsInternalPoint`. -/
lemma isInternalPoint_def (K : Set E) (x₀ : E) :
    IsInternalPoint K x₀ =
      (x₀ ∈ K ∧ ∀ v ∈ K, ∃ r : ℝ, r < 0 ∧ x₀ + r • (v - x₀) ∈ K) := rfl

/-- Equivalence characterization of `Analysis.IsInternalPoint`. -/
lemma isInternalPoint_iff {K : Set E} {x₀ : E} :
    IsInternalPoint K x₀ ↔
      x₀ ∈ K ∧ ∀ v ∈ K, ∃ r : ℝ, r < 0 ∧ x₀ + r • (v - x₀) ∈ K := Iff.rfl

/-- `0` is a *relative internal point* (in the intrinsic core) of `K : Set E` if `0 ∈ K` and
every `v ∈ K` admits `r < 0` with `r • v ∈ K` (quantifying over `v ∈ K`, not all of `E`). -/
@[expose] def IsInternalZero (K : Set E) : Prop :=
  (0 : E) ∈ K ∧ ∀ v ∈ K, ∃ r : ℝ, r < 0 ∧ r • v ∈ K

/-- Definitional unfolding of `Analysis.IsInternalZero`. -/
lemma isInternalZero_def (K : Set E) :
    IsInternalZero K = ((0 : E) ∈ K ∧ ∀ v ∈ K, ∃ r : ℝ, r < 0 ∧ r • v ∈ K) := rfl

/-- Equivalence characterization of `Analysis.IsInternalZero`. -/
lemma isInternalZero_iff {K : Set E} :
    IsInternalZero K ↔ (0 : E) ∈ K ∧ ∀ v ∈ K, ∃ r : ℝ, r < 0 ∧ r • v ∈ K := Iff.rfl

/-- `IsInternalPoint K 0` coincides with `IsInternalZero K`. -/
lemma isInternalPoint_zero_iff (K : Set E) :
    IsInternalPoint K 0 ↔ IsInternalZero K := by
  simp [isInternalPoint_iff, isInternalZero_iff]

/-- Translation characterization of `IsInternalPoint`: `x₀` is an internal point of `K` iff `0`
is an internal point of `(fun v ↦ v - x₀) '' K`. -/
lemma isInternalPoint_iff_isInternalZero_image_sub (K : Set E) (x₀ : E) :
    IsInternalPoint K x₀ ↔ IsInternalZero ((fun v ↦ v - x₀) '' K) := by
  simp only [isInternalPoint_iff, isInternalZero_iff, mem_image]
  constructor
  · rintro ⟨hx₀, h⟩
    refine ⟨⟨x₀, hx₀, sub_self x₀⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨r, hr, hrv⟩ := h v hv
    refine ⟨r, hr, x₀ + r • (v - x₀), hrv, ?_⟩
    abel
  · rintro ⟨⟨y, hy, hy0⟩, h⟩
    have hyx : y = x₀ := sub_eq_zero.mp hy0
    refine ⟨hyx ▸ hy, fun v hv ↦ ?_⟩
    obtain ⟨r, hr, z, hz, hzr⟩ := h (v - x₀) ⟨v, hv, rfl⟩
    have hzx : z = x₀ + r • (v - x₀) := by
      rw [← hzr]
      abel
    exact ⟨r, hr, hzx ▸ hz⟩

/-- If `0` is an internal point of `K`, then `0 ∈ K`. -/
lemma IsInternalZero.zero_mem {K : Set E} (h : IsInternalZero K) : (0 : E) ∈ K := h.1

/-- If `x₀` is an internal point of `K`, then `x₀ ∈ K`. -/
lemma IsInternalPoint.mem {K : Set E} {x₀ : E} (h : IsInternalPoint K x₀) : x₀ ∈ K := h.1

end InternalPoint

end Analysis

open Analysis

section BaireScaling

/-- **Baire-category uniform radial scaling**: if `K` is a closed, bounded, convex subset of a
real Banach space `E` with `0` as an internal point, then there exists a single negative scalar
`r₀ < 0` such that `r₀ • K ⊆ K`. -/
theorem Convex.exists_neg_smul_subset_of_isClosed_of_isBounded_of_isInternalZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hclosed : IsClosed K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hint : IsInternalZero K) :
    ∃ r₀ : ℝ, r₀ < 0 ∧ ∀ v ∈ K, r₀ • v ∈ K := by
  let F : ℕ → Set E := fun n ↦ {v ∈ K | (-1 / ((n : ℝ) + 1)) • v ∈ K}
  have hF_closed (n : ℕ) : IsClosed (F n) :=
    hclosed.inter (hclosed.preimage (continuous_const_smul _))
  have hF_union : (⋃ n : ℕ, F n) = K := by
    refine subset_antisymm (iUnion_subset fun n v hv ↦ hv.1) fun v hv ↦ ?_
    obtain ⟨r, hr, hrv⟩ := hint.2 v hv
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hr)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set c : ℝ := -1 / ((n : ℝ) + 1)
    have hc_neg : c < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
    have hcr : r < c := by
      have h1 : 1 / ((n : ℝ) + 1) < -r := by simpa [one_div] using hn
      have h2 : c = -(1 / ((n : ℝ) + 1)) := by simp [c, neg_div]
      linarith
    set t : ℝ := c / r
    have ht_pos : 0 < t := div_pos_of_neg_of_neg hc_neg hr
    have ht_le : t ≤ 1 := by
      rw [div_le_iff_of_neg hr, one_mul]
      exact hcr.le
    have hcv : c • v = (1 - t) • (0 : E) + t • (r • v) := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hr.ne]
    exact mem_iUnion.mpr ⟨n, hv, hcv ▸ hconv hint.zero_mem hrv (sub_nonneg.mpr ht_le)
      ht_pos.le (sub_add_cancel 1 t)⟩
  have hK_complete : CompleteSpace K := hclosed.completeSpace_coe
  have hK_baire : BaireSpace K := inferInstance
  have hK_ne : Nonempty K := ⟨⟨0, hint.zero_mem⟩⟩
  have hsub_union : (⋃ n : ℕ, ((↑) : K → E) ⁻¹' F n) = univ := by
    ext ⟨v, hv⟩
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hF_union ▸ hv)
  obtain ⟨n, ⟨⟨u₀, hu₀⟩, hu₀_int⟩⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n ↦ (hF_closed n).preimage continuous_subtype_val) hsub_union
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu₀_int
  obtain ⟨δ, hδ, hball⟩ := hu₀_int
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : E)
  set M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hnorm_le : ∀ w ∈ K, ‖w‖ ≤ M₁ := fun w hw ↦
    (mem_closedBall_zero_iff.mp (hM hw)).trans (le_max_left M 1)
  set t : ℝ := min 1 (δ / (3 * M₁))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have ht_le : t ≤ 1 := min_le_left 1 _
  set a : ℝ := 1 / ((n : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  have hcn_eq : -1 / ((n : ℝ) + 1) = -a := by simp [a, neg_div]
  set s : ℝ := (a * (1 - t)) / (1 + a * (1 - t))
  have hden_pos : 0 < 1 + a * (1 - t) := by positivity
  have hs_nonneg : 0 ≤ s := div_nonneg (mul_nonneg ha_pos.le (sub_nonneg.mpr ht_le)) hden_pos.le
  have hs_le : s ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  set r₀ : ℝ := -(a * t) / (1 + a * (1 - t))
  refine ⟨r₀, div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ha_pos ht_pos)) hden_pos,
    fun v hv ↦ ?_⟩
  set w : E := (1 - t) • u₀ + t • v
  have hw_mem : w ∈ K := hconv hu₀ hv (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hw_dist : dist (⟨w, hw_mem⟩ : K) ⟨u₀, hu₀⟩ < δ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have hwu : w - u₀ = t • (v - u₀) := by
      simp only [w]
      module
    rw [hwu, norm_smul_of_nonneg ht_pos.le]
    calc
      t * ‖v - u₀‖ ≤ (δ / (3 * M₁)) * (‖v‖ + ‖u₀‖) :=
        mul_le_mul (min_le_right _ _) (norm_sub_le v u₀) (norm_nonneg _) (by positivity)
      _ ≤ (δ / (3 * M₁)) * (M₁ + M₁) := by
        gcongr
        · exact hnorm_le v hv
        · exact hnorm_le u₀ hu₀
      _ = (2 / 3) * δ := by
        field_simp
        ring
      _ < δ := by linarith
  have hcw_mem : (-a) • w ∈ K := by
    have : (⟨w, hw_mem⟩ : K) ∈ ((↑) : K → E) ⁻¹' F n := hball hw_dist
    simpa [F, hcn_eq] using this.2
  have hr₀_eq : r₀ • v = (1 - s) • ((-a) • w) + s • u₀ := by
    have h1s : 1 - s = 1 / (1 + a * (1 - t)) := by
      simp only [s]
      field_simp
      ring
    simp only [w, smul_add, smul_smul, h1s]
    have h_u₀ : (1 / (1 + a * (1 - t)) * (-a * (1 - t))) • u₀ + s • u₀ = 0 := by
      rw [← add_smul]
      have hcoef : 1 / (1 + a * (1 - t)) * (-a * (1 - t)) + s = 0 := by
        simp only [s]
        field_simp
        ring
      rw [hcoef, zero_smul]
    have h_v : (1 / (1 + a * (1 - t)) * (-a * t)) • v = r₀ • v := by
      congr 1
      simp only [r₀]
      field_simp
    calc
      r₀ • v = 0 + r₀ • v := (zero_add _).symm
      _ = ((1 / (1 + a * (1 - t)) * (-a * (1 - t))) • u₀ + s • u₀) +
          (1 / (1 + a * (1 - t)) * (-a * t)) • v := by rw [h_u₀, h_v]
      _ = (1 / (1 + a * (1 - t)) * (-a * (1 - t))) • u₀ +
          (1 / (1 + a * (1 - t)) * (-a * t)) • v + s • u₀ := by abel
  rw [hr₀_eq]
  exact hconv hcw_mem hu₀ (sub_nonneg.mpr hs_le) hs_nonneg (sub_add_cancel 1 s)

/-- Difference scaling on closed bounded convex sets with `0` as an internal point:
there exists `c > 0` such that `c • (u - v) ∈ K` for all `u, v ∈ K`. -/
theorem Convex.exists_pos_smul_sub_mem_of_isClosed_of_isBounded_of_isInternalZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hclosed : IsClosed K) (hbdd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hint : IsInternalZero K) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, ∀ v ∈ K, c • (u - v) ∈ K := by
  obtain ⟨r₀, hr₀, hsub⟩ :=
    hconv.exists_neg_smul_subset_of_isClosed_of_isBounded_of_isInternalZero hclosed hbdd hint
  have hden : 0 < 1 - r₀ := by linarith
  refine ⟨-r₀ / (1 - r₀), div_pos (neg_pos.mpr hr₀) hden, fun u hu v hv ↦ ?_⟩
  have hrv : r₀ • v ∈ K := hsub v hv
  have hw1 : 0 ≤ -r₀ / (1 - r₀) := div_nonneg (neg_nonneg.mpr hr₀.le) hden.le
  have hw2 : 0 ≤ 1 / (1 - r₀) := div_nonneg zero_le_one hden.le
  have hsum : -r₀ / (1 - r₀) + 1 / (1 - r₀) = 1 := by
    field_simp
    ring
  have hcomb : (-r₀ / (1 - r₀)) • u + (1 / (1 - r₀)) • (r₀ • v) = (-r₀ / (1 - r₀)) • (u - v) := by
    rw [smul_smul, smul_sub]
    have hcoeff : 1 / (1 - r₀) * r₀ = -(-r₀ / (1 - r₀)) := by field_simp
    rw [hcoeff, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  rw [← hcomb]
  exact hconv hu hrv hw1 hw2 hsum

end BaireScaling

namespace Statistics

section WeakSeparationCompactness

/-- A weak neighborhood of `0` in `WeakSpace ℝ F` disjoint from `toWeakSpace ℝ F '' S` yields
finitely many continuous linear functionals `φ ∈ I` and `η > 0` separating `S` from `0`. -/
theorem exists_finset_dual_sep_of_not_mem_weakClosure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F}
    (h0 : (0 : WeakSpace ℝ F) ∉ closure (toWeakSpace ℝ F '' S)) :
    ∃ (I : Finset (StrongDual ℝ F)) (η : ℝ), 0 < η ∧ ∀ w ∈ S, ∃ φ ∈ I, η ≤ |φ w| := by
  classical
  have hnhds : (closure (toWeakSpace ℝ F '' S))ᶜ ∈ 𝓝 (0 : WeakSpace ℝ F) :=
    isClosed_closure.isOpen_compl.mem_nhds h0
  rw [_root_.mem_nhds_iff] at hnhds
  obtain ⟨V, hV_sub, hV_open, h0V⟩ := hnhds
  change IsOpen (V : Set (WeakBilin (topDualPairing ℝ F).flip)) at hV_open
  obtain ⟨W, hW_open, hVW⟩ := isOpen_induced_iff.mp hV_open
  have hW_nhds : W ∈ 𝓝 (0 : StrongDual ℝ F → ℝ) := by
    rw [← hVW] at h0V
    change (fun y : StrongDual ℝ F ↦ y (0 : F)) ∈ W at h0V
    simp only [map_zero] at h0V
    exact hW_open.mem_nhds h0V
  rw [nhds_pi, Filter.mem_pi] at hW_nhds
  obtain ⟨I_set, hI_fin, t, ht_nhds, ht_sub⟩ := hW_nhds
  let I : Finset (StrongDual ℝ F) := hI_fin.toFinset
  have h_ball (φ : StrongDual ℝ F) : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℝ) r ⊆ t φ :=
    Metric.mem_nhds_iff.mp (ht_nhds φ)
  choose r hr_pos hr_sub using h_ball
  let J : Finset (StrongDual ℝ F) := insert 0 I
  have hJ_ne : J.Nonempty := Finset.insert_nonempty 0 I
  set η : ℝ := J.inf' hJ_ne r
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hJ_ne).mpr fun φ _ ↦ hr_pos φ
  refine ⟨I, η, hη_pos, fun w hw ↦ ?_⟩
  have hw_not_V : toWeakSpace ℝ F w ∉ V :=
    fun hmem ↦ hV_sub hmem (subset_closure (mem_image_of_mem _ hw))
  have hw_not_pi : (fun φ : StrongDual ℝ F ↦ φ w) ∉ I_set.pi t :=
    fun hmem ↦ hw_not_V (hVW ▸ ht_sub hmem)
  simp only [Set.mem_pi, not_forall] at hw_not_pi
  obtain ⟨φ, hφI_set, hφ_not_t⟩ := hw_not_pi
  have hφI : φ ∈ I := hI_fin.mem_toFinset.mpr hφI_set
  refine ⟨φ, hφI, ?_⟩
  by_contra! hlt
  apply hφ_not_t
  apply hr_sub φ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact lt_of_lt_of_le hlt (Finset.inf'_le r (Finset.mem_insert_of_mem hφI))

private lemma totallyBounded_image_of_finite_dual_control
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    (B : E →L[ℝ] F) (ι : E → G) {U : Set E} (hU_bdd : Bornology.IsBounded U)
    (hctrl : ∀ ε : ℝ, 0 < ε → ∃ (I : Finset (StrongDual ℝ F)) (δ : ℝ), 0 < δ ∧
      ∀ u ∈ U, ∀ v ∈ U, (∀ φ ∈ I, |φ (B u) - φ (B v)| < δ) → ‖ι u - ι v‖ < ε) :
    TotallyBounded (ι '' U) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨I, δ, hδ_pos, huv⟩ := hctrl ε hε
  let T : E →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun φ : I ↦ φ.1.comp B
  have hT_bdd : Bornology.IsBounded (T '' U) := T.lipschitzWith.isBounded_image hU_bdd
  obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall (0 : I → ℝ)
  have hT_tb : TotallyBounded (T '' U) :=
    (isCompact_closedBall (0 : I → ℝ) R).totallyBounded.subset hR
  rcases Metric.finite_approx_of_totallyBounded hT_tb δ hδ_pos with ⟨t, ht_sub, ht_fin, ht_cov⟩
  let t_fin : Finset (I → ℝ) := ht_fin.toFinset
  choose g hgU hgT using fun y : t_fin ↦ ht_sub (ht_fin.mem_toFinset.mp y.2)
  refine ⟨Finset.image (ι ∘ g) Finset.univ, Finset.finite_toSet _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨y, hy, huy⟩ := mem_iUnion₂.mp (ht_cov (mem_image_of_mem T hu))
  have hy' : y ∈ t_fin := ht_fin.mem_toFinset.mpr hy
  refine mem_iUnion₂.mpr ⟨ι (g ⟨y, hy'⟩),
    Finset.mem_coe.mpr (Finset.mem_image_of_mem (ι ∘ g) (Finset.mem_univ _)), ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine huv u hu (g ⟨y, hy'⟩) (hgU ⟨y, hy'⟩) fun φ hφI ↦ ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos] at huy
  have hcoord : |φ (B u) - y ⟨φ, hφI⟩| < δ := by simpa [T, Real.dist_eq] using huy ⟨φ, hφI⟩
  have hT_eq : y ⟨φ, hφI⟩ = φ (B (g ⟨y, hy'⟩)) := by
    simpa [T] using (congr_fun (hgT ⟨y, hy'⟩) ⟨φ, hφI⟩).symm
  rwa [hT_eq] at hcoord

/-- **Mixed-norm operator weak-separation compactness**: if `V ⊆ F` is bounded and convex in a
real Banach space `F` with `0` an internal point of `closure V`, and `ι : F →L[ℝ] E` is a
continuous linear map into a real Banach space `E` such that for every `ρ > 0`, `0` lies outside
the weak closure in `F` of `{v ∈ V | ρ < ‖ι v‖}`, then `closure (ι '' V)` is compact in `E`. -/
theorem isCompact_closure_of_not_mem_weakClosure_inter
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ι : F →L[ℝ] E)
    {V : Set F} (hV_bdd : Bornology.IsBounded V) (hV_conv : Convex ℝ V)
    (hV_int : IsInternalZero (closure V))
    (hsep : ∀ ρ : ℝ, 0 < ρ →
      (0 : WeakSpace ℝ F) ∉ closure (toWeakSpace ℝ F '' {v ∈ V | ρ < ‖ι v‖})) :
    IsCompact (closure (ι '' V)) := by
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  obtain ⟨c, hc_pos, hc_sub⟩ :=
    hV_conv.closure.exists_pos_smul_sub_mem_of_isClosed_of_isBounded_of_isInternalZero
      isClosed_closure hV_bdd.closure hV_int
  refine totallyBounded_image_of_finite_dual_control (ContinuousLinearMap.id ℝ F) ι hV_bdd
    fun ε hε ↦ ?_
  set ρ : ℝ := c * ε / 2
  have hρ_pos : 0 < ρ := by positivity
  obtain ⟨I, η, hη_pos, hI⟩ := exists_finset_dual_sep_of_not_mem_weakClosure (hsep ρ hρ_pos)
  have h_closure_bound : ∀ w ∈ closure V, (∀ φ ∈ I, |φ w| < η) → ‖ι w‖ ≤ ρ := by
    intro w hw hφ_lt
    by_contra! hρ_lt
    have hopen1 : IsOpen {x : F | ρ < ‖ι x‖} :=
      isOpen_lt continuous_const (continuous_norm.comp ι.continuous)
    have hopen2 : IsOpen {x : F | ∀ φ ∈ I, |φ x| < η} := by
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun φ _ ↦ isOpen_lt (continuous_abs.comp φ.continuous)
        continuous_const
    have hnhds : ({x : F | ρ < ‖ι x‖} ∩ {x : F | ∀ φ ∈ I, |φ x| < η}) ∈ 𝓝 w :=
      (hopen1.inter hopen2).mem_nhds ⟨hρ_lt, hφ_lt⟩
    obtain ⟨x, ⟨hxρ, hxφ⟩, hxV⟩ := mem_closure_iff_nhds.mp hw _ hnhds
    obtain ⟨φ, hφI, hle⟩ := hI x ⟨hxV, hxρ⟩
    exact (hxφ φ hφI).not_ge hle
  refine ⟨I, η / c, div_pos hη_pos hc_pos, fun u hu v hv huv ↦ ?_⟩
  have hmem : c • (u - v) ∈ closure V := hc_sub u (subset_closure hu) v (subset_closure hv)
  have hsmall : ∀ φ ∈ I, |φ (c • (u - v))| < η := by
    intro φ hφI
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hc_pos, map_sub]
    calc
      c * |φ u - φ v| < c * (η / c) := mul_lt_mul_of_pos_left (huv φ hφI) hc_pos
      _ = η := mul_div_cancel₀ η hc_pos.ne'
  have hle := h_closure_bound (c • (u - v)) hmem hsmall
  rw [map_smul, norm_smul_of_nonneg hc_pos.le] at hle
  have hdiv : ‖ι (u - v)‖ ≤ ε / 2 := by
    calc
      ‖ι (u - v)‖ = (c * ‖ι (u - v)‖) / c := (mul_div_cancel_left₀ _ hc_pos.ne').symm
      _ ≤ ρ / c := div_le_div_of_nonneg_right hle hc_pos.le
      _ = ε / 2 := by
        simp only [ρ]
        field_simp
  rw [map_sub] at hdiv
  linarith

/-- **Operator weak-separation compactness**: if `U ⊆ E` is bounded and convex with `0` an internal
point of `closure U`, and a continuous linear operator `B : E →L[ℝ] F` maps `U \ closedBall 0 ρ`
away from `0` in `WeakSpace ℝ F` for every `ρ > 0`, then `closure U` is compact in `E`. -/
theorem isCompact_closure_of_not_mem_weakClosure_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F)
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    (hU_int : IsInternalZero (closure U))
    (hsep : ∀ ρ : ℝ, 0 < ρ →
      (0 : WeakSpace ℝ F) ∉ closure (toWeakSpace ℝ F '' (B '' (U \ Metric.closedBall 0 ρ)))) :
    IsCompact (closure U) := by
  obtain ⟨c, hc_pos, hc_sub⟩ :=
    hU_conv.closure.exists_pos_smul_sub_mem_of_isClosed_of_isBounded_of_isInternalZero
      isClosed_closure hU_bdd.closure hU_int
  have hid : TotallyBounded (id '' U) := by
    refine totallyBounded_image_of_finite_dual_control B id hU_bdd fun ε hε ↦ ?_
    set ρ : ℝ := c * ε / 2
    have hρ_pos : 0 < ρ := by positivity
    obtain ⟨I, η, hη_pos, hI⟩ := exists_finset_dual_sep_of_not_mem_weakClosure (hsep ρ hρ_pos)
    have h_closure_bound : ∀ w ∈ closure U, (∀ φ ∈ I, |φ (B w)| < η) → ‖w‖ ≤ ρ := by
      intro w hw hφ_lt
      by_contra! hρ_lt
      have hopen1 : IsOpen {x : E | ρ < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hopen2 : IsOpen {x : E | ∀ φ ∈ I, |φ (B x)| < η} := by
        simp only [Set.ofPred_forall]
        exact isOpen_biInter_finset fun φ _ ↦
          isOpen_lt (continuous_abs.comp (φ.continuous.comp B.continuous)) continuous_const
      have hnhds : ({x : E | ρ < ‖x‖} ∩ {x : E | ∀ φ ∈ I, |φ (B x)| < η}) ∈ 𝓝 w :=
        (hopen1.inter hopen2).mem_nhds ⟨hρ_lt, hφ_lt⟩
      obtain ⟨x, ⟨hxρ, hxφ⟩, hxU⟩ := mem_closure_iff_nhds.mp hw _ hnhds
      have hxρ' : ρ < ‖x‖ := hxρ
      have hx_sdiff : x ∈ U \ Metric.closedBall 0 ρ := by
        refine ⟨hxU, ?_⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hxρ'.not_ge
      obtain ⟨φ, hφI, hle⟩ := hI (B x) (mem_image_of_mem B hx_sdiff)
      exact (hxφ φ hφI).not_ge hle
    refine ⟨I, η / c, div_pos hη_pos hc_pos, fun u hu v hv huv ↦ ?_⟩
    have hmem : c • (u - v) ∈ closure U := hc_sub u (subset_closure hu) v (subset_closure hv)
    have hsmall : ∀ φ ∈ I, |φ (B (c • (u - v)))| < η := by
      intro φ hφI
      rw [map_smul, map_smul, smul_eq_mul, abs_mul, abs_of_pos hc_pos, map_sub, map_sub]
      calc
        c * |φ (B u) - φ (B v)| < c * (η / c) := mul_lt_mul_of_pos_left (huv φ hφI) hc_pos
        _ = η := mul_div_cancel₀ η hc_pos.ne'
    have hle := h_closure_bound (c • (u - v)) hmem hsmall
    rw [norm_smul_of_nonneg hc_pos.le] at hle
    have hdiv : ‖u - v‖ ≤ ε / 2 := by
      calc
        ‖u - v‖ = (c * ‖u - v‖) / c := (mul_div_cancel_left₀ _ hc_pos.ne').symm
        _ ≤ ρ / c := div_le_div_of_nonneg_right hle hc_pos.le
        _ = ε / 2 := by
          simp only [ρ]
          field_simp
    change ‖u - v‖ < ε
    linarith
  rw [image_id] at hid
  exact hid.closure.isCompact_of_isClosed isClosed_closure

/-- Translated **operator weak-separation compactness** around an arbitrary center `x₀ : E`:
if `U ⊆ E` is bounded and convex with `x₀` an internal point of `closure U`, and
`B : E →L[ℝ] F` maps `U \ closedBall x₀ ρ` away from `B x₀` in `WeakSpace ℝ F` for every
`ρ > 0`, then `closure U` is compact in `E`. -/
theorem isCompact_closure_of_not_mem_weakClosure_image'
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F) (x₀ : E)
    {U : Set E} (hU_bdd : Bornology.IsBounded U) (hU_conv : Convex ℝ U)
    (hU_int : IsInternalPoint (closure U) x₀)
    (hsep : ∀ ρ : ℝ, 0 < ρ →
      toWeakSpace ℝ F (B x₀) ∉ closure (toWeakSpace ℝ F '' (B '' (U \ Metric.closedBall x₀ ρ)))) :
    IsCompact (closure U) := by
  let U₀ : Set E := (fun u ↦ u - x₀) '' U
  have hcl_eq : closure U₀ = (fun u ↦ u - x₀) '' closure U :=
    ((Homeomorph.subRight x₀).image_closure U).symm
  have hU₀_bdd : Bornology.IsBounded U₀ := by
    obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall x₀
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR hu
  have hU₀_conv : Convex ℝ U₀ := by
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, hU_conv hu hv ha hb hab, ?_⟩
    calc
      a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (u - x₀) + b • (v - x₀) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have hU₀_int : IsInternalZero (closure U₀) := by
    rw [hcl_eq]
    exact (isInternalPoint_iff_isInternalZero_image_sub (closure U) x₀).mp hU_int
  have hsep₀ : ∀ ρ : ℝ, 0 < ρ →
      (0 : WeakSpace ℝ F) ∉ closure (toWeakSpace ℝ F '' (B '' (U₀ \ Metric.closedBall 0 ρ))) := by
    intro ρ hρ hmem
    apply hsep ρ hρ
    let T : WeakSpace ℝ F → WeakSpace ℝ F := fun y ↦ y + toWeakSpace ℝ F (B x₀)
    have hT_cont : Continuous T := continuous_id.add continuous_const
    have hT_mem : T 0 ∈ closure (T '' (toWeakSpace ℝ F '' (B '' (U₀ \ Metric.closedBall 0 ρ)))) :=
      (hT_cont.continuousOn.image_closure) (mem_image_of_mem T hmem)
    have h0_eq : T 0 = toWeakSpace ℝ F (B x₀) := zero_add _
    have himg_eq : T '' (toWeakSpace ℝ F '' (B '' (U₀ \ Metric.closedBall 0 ρ))) =
        toWeakSpace ℝ F '' (B '' (U \ Metric.closedBall x₀ ρ)) := by
      ext y
      simp only [T, mem_image, U₀, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨⟨u, hu, rfl⟩, hru⟩, rfl⟩, rfl⟩, rfl⟩
        have hru' : ¬‖u - x₀‖ ≤ ρ := by simpa using hru
        refine ⟨B u, ⟨u, ⟨hu, hru'⟩, rfl⟩, ?_⟩
        rw [← map_add, map_sub, sub_add_cancel]
      · rintro ⟨_, ⟨u, ⟨hu, hru⟩, rfl⟩, rfl⟩
        have hru' : ¬‖u - x₀ - 0‖ ≤ ρ := by simpa using hru
        refine ⟨toWeakSpace ℝ F (B (u - x₀)), ⟨B (u - x₀),
          ⟨u - x₀, ⟨⟨u, hu, rfl⟩, hru'⟩, rfl⟩, rfl⟩, ?_⟩
        rw [← map_add, map_sub, sub_add_cancel]
    rwa [h0_eq, himg_eq] at hT_mem
  have hcomp₀ := isCompact_closure_of_not_mem_weakClosure_image B hU₀_bdd hU₀_conv hU₀_int hsep₀
  rw [hcl_eq] at hcomp₀
  have hsub : closure U ⊆ (fun u ↦ u + x₀) '' ((fun u ↦ u - x₀) '' closure U) := by
    intro u hu
    exact ⟨u - x₀, ⟨u, hu, rfl⟩, sub_add_cancel u x₀⟩
  exact ((hcomp₀.image (continuous_id.add continuous_const)).of_isClosed_subset
    isClosed_closure hsub)

end WeakSeparationCompactness

section UniformConvexCompactness

/-- **Radon–Riesz cluster-point compactness**: in a reflexive uniformly convex real Banach space
`E`, if `U ⊆ E` is bounded and every weak-and-norm cluster point `(z, L)` of a sequence in `U`
satisfies `‖(toWeakSpace ℝ E).symm z‖ = L`, then `closure U` is compact in `E`. -/
theorem isCompact_closure_of_clusterPt_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {U : Set E} (hU_bdd : Bornology.IsBounded U)
    (hnorm : ∀ (u : ℕ → E), (∀ n, u n ∈ U) → ∀ (z : WeakSpace ℝ E) (L : ℝ),
      ClusterPt (z, L) (Filter.map (fun n ↦ (toWeakSpace ℝ E (u n), ‖u n‖)) atTop) →
      ‖(toWeakSpace ℝ E).symm z‖ = L) :
    IsCompact (closure U) := by
  classical
  -- Step 1: Assume `U` is not totally bounded and extract an `ε`-separated sequence `(u n)`.
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  by_contra hnot_tb
  rw [Metric.totallyBounded_iff] at hnot_tb
  push Not at hnot_tb
  obtain ⟨ε, hε_pos, hno_cov⟩ := hnot_tb
  have hex_next : ∀ s : Finset E, ∃ y ∈ U, ∀ x ∈ s, ε ≤ ‖y - x‖ := by
    intro s
    have hnot : ¬ (U ⊆ ⋃ y ∈ (↑s : Set E), Metric.ball y ε) :=
      hno_cov (↑s) (Finset.finite_toSet s)
    rw [not_subset] at hnot
    obtain ⟨y, hyU, hy_not⟩ := hnot
    refine ⟨y, hyU, fun x hx ↦ ?_⟩
    simp only [mem_iUnion, Finset.mem_coe, Metric.mem_ball, dist_eq_norm, not_exists,
      not_lt] at hy_not
    exact hy_not x hx
  choose next hnext_U hnext_dist using hex_next
  let seq : ℕ → Finset E := Nat.rec ∅ fun _ s ↦ insert (next s) s
  let u : ℕ → E := fun n ↦ next (seq n)
  have hu_mem (n : ℕ) : u n ∈ U := hnext_U (seq n)
  have hu_mem_seq : ∀ k n : ℕ, k < n → u k ∈ seq n := by
    intro k n hkn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self _ _
  have hu_sep : ∀ j k : ℕ, j ≠ k → ε ≤ ‖u j - u k‖ := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [norm_sub_rev]
      exact hnext_dist (seq k) (u j) (hu_mem_seq j k hlt)
    · exact hnext_dist (seq j) (u k) (hu_mem_seq k j hgt)
  -- Step 2: Extract a weak-and-norm cluster point `(z, L)` and rule out `L = 0`.
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : E)
  set R₁ : ℝ := max R 0
  have hK_comp : IsCompact (closure (toWeakSpace ℝ E '' U)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hRefl hU_bdd
  have hprod_comp : IsCompact (closure (toWeakSpace ℝ E '' U) ×ˢ Set.Icc (0 : ℝ) R₁) :=
    hK_comp.prod isCompact_Icc
  let f : ℕ → WeakSpace ℝ E × ℝ := fun n ↦ (toWeakSpace ℝ E (u n), ‖u n‖)
  have hf_mem : ∀ n, f n ∈ closure (toWeakSpace ℝ E '' U) ×ˢ Set.Icc (0 : ℝ) R₁ := by
    intro n
    exact mem_prod.mpr ⟨subset_closure (mem_image_of_mem _ (hu_mem n)),
      ⟨norm_nonneg _, (mem_closedBall_zero_iff.mp (hR (hu_mem n))).trans (le_max_left R 0)⟩⟩
  obtain ⟨⟨z, L⟩, _, hzL_cl⟩ := hprod_comp.exists_clusterPt
    (f := Filter.map f atTop) (le_principal_iff.mpr (Eventually.of_forall
      (p := fun n ↦ f n ∈ closure (toWeakSpace ℝ E '' U) ×ˢ Set.Icc (0 : ℝ) R₁) hf_mem))
  set w : E := (toWeakSpace ℝ E).symm z
  have hw_norm : ‖w‖ = L := hnorm u hu_mem z L hzL_cl
  rw [clusterPt_iff_frequently] at hzL_cl
  have hL_pos : 0 < L := by
    by_contra! hL_le
    have hL_zero : L = 0 := le_antisymm hL_le (hw_norm ▸ norm_nonneg w)
    have hW_nhds : (univ ×ˢ Metric.ball L (ε / 2)) ∈ 𝓝 (z, L) :=
      prod_mem_nhds univ_mem (Metric.ball_mem_nhds L (half_pos hε_pos))
    have hfreq := hzL_cl _ hW_nhds
    rw [frequently_map, frequently_atTop] at hfreq
    obtain ⟨j, _, hj⟩ := hfreq 0
    obtain ⟨k, hjk, hk⟩ := hfreq (j + 1)
    have hne : j ≠ k := by omega
    have hj_norm : ‖u j‖ < ε / 2 := by
      have : dist ‖u j‖ L < ε / 2 := hj.2
      rwa [hL_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    have hk_norm : ‖u k‖ < ε / 2 := by
      have : dist ‖u k‖ L < ε / 2 := hk.2
      rwa [hL_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    have hle : ‖u j - u k‖ < ε := calc
      ‖u j - u k‖ ≤ ‖u j‖ + ‖u k‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hj_norm hk_norm
      _ = ε := add_halves ε
    exact (hu_sep j k hne).not_gt hle
  -- Step 3: Derive a uniform-convexity contradiction via a supporting dual functional at `w`.
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hL_pos)
  obtain ⟨φ, hφ_norm, hφ_w⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hw_ne)
  have hφ_w' : φ w = L := by simpa [hw_norm] using hφ_w
  have h_eps_pos : 0 < ε / (L + 1) := div_pos hε_pos (by positivity)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E h_eps_pos
  set δ₁ : ℝ := min δ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos zero_lt_one
  have hδ₁_le : δ₁ ≤ 1 := min_le_right δ 1
  set η : ℝ := min (1 / 2) (L * δ₁ / 8)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let V : Set (WeakSpace ℝ E) := {y | |φ ((toWeakSpace ℝ E).symm y - w)| < η}
  have hV_open : IsOpen V := by
    have hcont : Continuous (fun y : WeakSpace ℝ E ↦ φ ((toWeakSpace ℝ E).symm y - w)) := by
      simp_rw [map_sub]
      exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ).sub continuous_const
    exact isOpen_lt (continuous_abs.comp hcont) continuous_const
  have hz_V : z ∈ V := by simp [V, w, hη_pos]
  have hW_nhds : (V ×ˢ Metric.ball L η) ∈ 𝓝 (z, L) :=
    prod_mem_nhds (hV_open.mem_nhds hz_V) (Metric.ball_mem_nhds L hη_pos)
  have hfreq := hzL_cl _ hW_nhds
  rw [frequently_map, frequently_atTop] at hfreq
  obtain ⟨j, _, hj⟩ := hfreq 0
  obtain ⟨k, hjk, hk⟩ := hfreq (j + 1)
  have hne : j ≠ k := by omega
  set M₀ : ℝ := L + η
  have hM₀_pos : 0 < M₀ := by positivity
  have hj_norm : ‖u j‖ < M₀ := by
    have : dist ‖u j‖ L < η := hj.2
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hk_norm : ‖u k‖ < M₀ := by
    have : dist ‖u k‖ L < η := hk.2
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hxj : ‖M₀⁻¹ • u j‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hM₀_pos.le), inv_mul_le_one₀ hM₀_pos]
    exact hj_norm.le
  have hxk : ‖M₀⁻¹ • u k‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hM₀_pos.le), inv_mul_le_one₀ hM₀_pos]
    exact hk_norm.le
  have hdiff : ε / (L + 1) ≤ ‖M₀⁻¹ • u j - M₀⁻¹ • u k‖ := by
    rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hM₀_pos.le), ← div_eq_inv_mul]
    have hM₀_le : M₀ ≤ L + 1 := by linarith
    calc
      ε / (L + 1) ≤ ε / M₀ := div_le_div_of_nonneg_left hε_pos.le hM₀_pos hM₀_le
      _ ≤ ‖u j - u k‖ / M₀ := div_le_div_of_nonneg_right (hu_sep j k hne) hM₀_pos.le
  have huc : ‖M₀⁻¹ • u j + M₀⁻¹ • u k‖ ≤ 2 - δ₁ :=
    (hδ_uc hxj hxk hdiff).trans (sub_le_sub_left (min_le_left δ 1) 2)
  have hnorm_sum_lt : ‖u j + u k‖ < 2 * (L - η) := by
    have h1 : ‖u j + u k‖ ≤ M₀ * (2 - δ₁) := by
      rw [← smul_add, norm_smul_of_nonneg (inv_nonneg.mpr hM₀_pos.le),
        inv_mul_le_iff₀ hM₀_pos] at huc
      exact huc
    have hη_le : η ≤ L * δ₁ / 8 := min_le_right _ _
    have h2 : M₀ * (2 - δ₁) < 2 * (L - η) := by
      have hpos : 0 < L * δ₁ := mul_pos hL_pos hδ₁_pos
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hφ_j : L - η < φ (u j) := by
    have hvj : |φ (u j - w)| < η := hj.1
    rw [map_sub, hφ_w'] at hvj
    linarith [(abs_lt.mp hvj).1]
  have hφ_k : L - η < φ (u k) := by
    have hvk : |φ (u k - w)| < η := hk.1
    rw [map_sub, hφ_w'] at hvk
    linarith [(abs_lt.mp hvk).1]
  have hnorm_sum_gt : 2 * (L - η) < ‖u j + u k‖ := by
    calc
      2 * (L - η) < φ (u j) + φ (u k) := by linarith
      _ = φ (u j + u k) := (map_add φ (u j) (u k)).symm
      _ ≤ ‖φ‖ * ‖u j + u k‖ := (le_abs_self _).trans (φ.le_opNorm (u j + u k))
      _ = ‖u j + u k‖ := by rw [hφ_norm, one_mul]
  exact hnorm_sum_lt.not_gt hnorm_sum_gt

end UniformConvexCompactness

section DnfChebyshevTests

private lemma sampleAvg_chebyshev_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg_meas : Measurable g) {σSq η : ℝ} (hη : 0 < η)
    (hvar : MemLp g 2 P ∧ Var[g; P] ≤ σSq) {n : ℕ} (hn : 0 < n) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {x : Fin n → Ω | η / 2 ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g]|} ≤
      (4 * σSq) / (n * η ^ 2) := by
  set Q : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let Y : (Fin n → Ω) → ℝ := ∑ i : Fin n, g ∘ Function.eval i
  have hY_apply (x : Fin n → Ω) : Y x = ∑ i : Fin n, g (x i) := by simp [Y]
  have hY_mem : MemLp Y 2 Q :=
    memLp_finsetSum' Finset.univ fun i _ ↦
      hvar.1.comp_measurePreserving (measurePreserving_eval _ i)
  have hY_mean : Q[Y] = (n : ℝ) * P[g] := by
    have hY_pt : Y = fun x ↦ ∑ i : Fin n, (g ∘ Function.eval i) x := by
      ext x
      simp [Y]
    rw [hY_pt, integral_finsetSum Finset.univ fun i _ ↦
      (hvar.1.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two]
    have hi (i : Fin n) : ∫ x : Fin n → Ω, (g ∘ Function.eval i) x ∂Q = P[g] := by
      rw [← (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq,
        integral_map_of_stronglyMeasurable (measurable_pi_apply i) hg_meas.stronglyMeasurable]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hY_var : Var[Y; Q] ≤ (n : ℝ) * σSq := by
    have hv : Var[Y; Q] = ∑ _i : Fin n, Var[g; P] :=
      variance_sum_pi (fun _ : Fin n ↦ hvar.1)
    rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hvar.2 (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_sub : {x : Fin n → Ω | η / 2 ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g]|} ⊆
      {x | (n : ℝ) * (η / 2) ≤ |Y x - Q[Y]|} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    rw [hY_mean]
    simp only [mem_ofPred_eq, hY_apply]
    have h_eq : (n : ℝ) * ((1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g]) =
        (∑ i : Fin n, g (x i)) - (n : ℝ) * P[g] := by
      field_simp
    calc
      (n : ℝ) * (η / 2) ≤ (n : ℝ) * |(1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g]| :=
        mul_le_mul_of_nonneg_left hx hn_pos.le
      _ = |(n : ℝ)| * |(1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g]| := by
        rw [abs_of_pos hn_pos]
      _ = |(n : ℝ) * ((1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g])| := (abs_mul _ _).symm
      _ = |(∑ i : Fin n, g (x i)) - (n : ℝ) * P[g]| := by rw [h_eq]
  have hcheb := meas_ge_le_variance_div_sq hY_mem (by positivity : 0 < (n : ℝ) * (η / 2))
  have hm := (measure_mono h_sub).trans hcheb
  have hreal : Q.real {x : Fin n → Ω | η / 2 ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, g (x i)) - P[g]|} ≤
      Var[Y; Q] / ((n : ℝ) * (η / 2)) ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Y Q) (sq_nonneg _)))
  refine hreal.trans ?_
  have hden_pos : 0 < ((n : ℝ) * (η / 2)) ^ 2 := by positivity
  calc
    Var[Y; Q] / ((n : ℝ) * (η / 2)) ^ 2 ≤ ((n : ℝ) * σSq) / ((n : ℝ) * (η / 2)) ^ 2 :=
      div_le_div_of_nonneg_right hY_var hden_pos.le
    _ = (4 * σSq) / (n * η ^ 2) := by
      field_simp
      ring

/-- **DNF Chebyshev separation tests**: if a family of probability distributions `P θ` (`θ ∈ V`)
is separated in expectation from `P₀` by at least `η > 0` on at least one of finitely many
observables `g : Fin m → Ω → ℝ` whose variances under `P₀` and all `P θ` (`θ ∈ V`) are bounded
by `σ²`, then for every sample size `n ≥ 1`, there exists a deterministic indicator test
`K : (Fin n → Ω) → ℝ` with Type I error at most `(4 * m * σ²) / (n * η ^ 2)` and Type II error
at most `(4 * σ²) / (n * η ^ 2)` uniformly over `θ ∈ V`. -/
theorem exists_uniformlyConsistent_dnf_tests_of_variance
    {Ω Θ : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {V : Set Θ} {m : ℕ} (g : Fin m → Ω → ℝ) (hg_meas : ∀ j, Measurable (g j))
    {σSq η : ℝ} (hη : 0 < η)
    (hvar₀ : ∀ j, MemLp (g j) 2 P₀ ∧ Var[g j; P₀] ≤ σSq)
    (hvar : ∀ θ ∈ V, ∀ j, MemLp (g j) 2 (P θ) ∧ Var[g j; P θ] ≤ σSq)
    (hsep : ∀ θ ∈ V, ∃ j : Fin m, η ≤ |(P θ)[g j] - P₀[g j]|)
    (n : ℕ) (hn : 0 < n) :
    ∃ K : (Fin n → Ω) → ℝ, IsRandomizedTest K ∧
      testPower K (Measure.pi fun _ : Fin n ↦ P₀) ≤ (4 * m * σSq) / (n * η ^ 2) ∧
      ∀ θ ∈ V, 1 - testPower K (Measure.pi fun _ : Fin n ↦ P θ) ≤ (4 * σSq) / (n * η ^ 2) := by
  let S_j : Fin m → Set (Fin n → Ω) := fun j ↦
    {x | η / 2 ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, g j (x i)) - P₀[g j]|}
  have hS_meas (j : Fin m) : MeasurableSet (S_j j) := by
    refine measurableSet_le measurable_const ?_
    refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    exact (hg_meas j).comp (measurable_pi_apply i)
  let A : Set (Fin n → Ω) := ⋃ j : Fin m, S_j j
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion hS_meas
  refine ⟨A.indicator 1, isRandomizedTest_indicator_one hA_meas, ?_, ?_⟩
  · rw [testPower_indicator_one hA_meas]
    set Q₀ : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P₀
    calc
      Q₀.real (⋃ j : Fin m, S_j j) ≤ ∑ j : Fin m, Q₀.real (S_j j) :=
        measureReal_iUnion_fintype_le S_j
      _ ≤ ∑ _j : Fin m, (4 * σSq) / (n * η ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ sampleAvg_chebyshev_bound P₀ (hg_meas j) hη (hvar₀ j) hn
      _ = (4 * m * σSq) / (n * η ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  · intro θ hθ
    obtain ⟨j, hj⟩ := hsep θ hθ
    rw [testPower_indicator_one hA_meas]
    set Q : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P θ
    have h_compl : 1 - Q.real A = Q.real Aᶜ := by
      rw [measureReal_compl hA_meas]
      simp
    rw [h_compl]
    have hAc_sub : Aᶜ ⊆
        {x : Fin n → Ω | η / 2 ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, g j (x i)) - (P θ)[g j]|} := by
      intro x hx
      have hxS : x ∉ S_j j := fun hmem ↦ hx (subset_iUnion S_j j hmem)
      simp only [S_j, mem_ofPred_eq, not_le] at hxS
      simp only [mem_ofPred_eq]
      set avg : ℝ := (1 / (n : ℝ)) * (∑ i : Fin n, g j (x i))
      have hsub : (P θ)[g j] - P₀[g j] = ((P θ)[g j] - avg) + (avg - P₀[g j]) := by ring
      have habs : |(P θ)[g j] - P₀[g j]| ≤ |avg - (P θ)[g j]| + |avg - P₀[g j]| := by
        rw [abs_sub_comm avg ((P θ)[g j])]
        exact hsub ▸ abs_add_le _ _
      linarith
    exact (measureReal_mono hAc_sub).trans
      (sampleAvg_chebyshev_bound (P θ) (hg_meas j) hη (hvar θ hθ j) hn)

end DnfChebyshevTests

section DiagonalExtraction

/-- **Discrete diagonal radius extraction**: if `P : ℕ → ℝ → Prop` holds eventually as `n → ∞`
at `r = 1 / (k + 1)` for every `k : ℕ`, then there exists a positive sequence `ρ : ℕ → ℝ` with
`Tendsto ρ atTop (𝓝 0)` such that `P n (ρ n)` holds for all sufficiently large `n`. -/
theorem exists_seq_tendsto_zero_diagonal (P : ℕ → ℝ → Prop)
    (hevent : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, P n (1 / ((k : ℝ) + 1))) :
    ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (ρ n) := by
  choose M hM using hevent
  let N : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hN_strict : StrictMono N := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hM_le (k : ℕ) : M k ≤ N k := by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hN_ge (k : ℕ) : k ≤ N k := hN_strict.id_le k
  have hk_bound : ∀ m n : ℕ, N 0 ≤ n → n < N (m + 1) → ∃ k ≤ m, N k ≤ n ∧ n < N (k + 1) := by
    intro m
    induction m with
    | zero =>
      intro n hn0 hn1
      exact ⟨0, le_rfl, hn0, hn1⟩
    | succ m ih =>
      intro n hn0 hn2
      rcases Classical.em (n < N (m + 1)) with hlt | hge
      · obtain ⟨k, hkm, hk1, hk2⟩ := ih n hn0 hlt
        exact ⟨k, hkm.trans (Nat.le_succ m), hk1, hk2⟩
      · exact ⟨m + 1, le_rfl, not_lt.mp hge, hn2⟩
  have hk_all : ∀ n : ℕ, ∃ k : ℕ, N 0 ≤ n → N k ≤ n ∧ n < N (k + 1) := by
    intro n
    rcases Classical.em (N 0 ≤ n) with hn0 | hn0
    · obtain ⟨k, _, hk1, hk2⟩ := hk_bound n n hn0
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hN_ge (n + 1)))
      exact ⟨k, fun _ ↦ ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hn0⟩
  choose k_of hk_spec using hk_all
  let ρ : ℕ → ℝ := fun n ↦ 1 / ((k_of n : ℝ) + 1)
  refine ⟨ρ, fun _ ↦ by positivity, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨N K, fun n hn ↦ ?_⟩
    have hn0 : N 0 ≤ n := (hN_strict.monotone (Nat.zero_le K)).trans hn
    have h_lt : n < N (k_of n + 1) := (hk_spec n hn0).2
    have hK_lt : K < k_of n + 1 := hN_strict.lt_iff_lt.mp (lt_of_le_of_lt hn h_lt)
    have hK_le : K ≤ k_of n := Nat.lt_succ_iff.mp hK_lt
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hle : (1 : ℝ) / ((k_of n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    exact lt_of_le_of_lt hle (by simpa [one_div] using hK)
  · rw [eventually_atTop]
    refine ⟨N 0, fun n hn ↦ ?_⟩
    exact hM (k_of n) n ((hM_le (k_of n)).trans (hk_spec n hn).1)

/-- **Continuous-noise diagonal radius extraction**: if `Q : ℝ → ℝ → Prop` holds for all
sufficiently small `ε > 0` at `r = 1 / (k + 1)` for every `k : ℕ`, then there exists
`ρ : ℝ → ℝ` positive on `(0, ∞)` with `Tendsto ρ (𝓝[>] 0) (𝓝 0)` such that `Q ε (ρ ε)`
holds for all sufficiently small `ε > 0`. -/
theorem exists_nhdsWithin_tendsto_zero_diagonal (Q : ℝ → ℝ → Prop)
    (hevent : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo 0 δ, Q ε (1 / ((k : ℝ) + 1))) :
    ∃ ρ : ℝ → ℝ, (∀ ε > 0, 0 < ρ ε) ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ε ∈ Set.Ioo 0 δ₀, Q ε (ρ ε) := by
  choose δ hδ_pos hQ using hevent
  let e : ℕ → ℝ := Nat.rec (min 1 (δ 0 / 2)) fun k prev ↦ min (prev / 2) (δ (k + 1) / 2)
  have he_pos (k : ℕ) : 0 < e k := by
    induction k with
    | zero => exact lt_min zero_lt_one (half_pos (hδ_pos 0))
    | succ m ih => exact lt_min (half_pos ih) (half_pos (hδ_pos (m + 1)))
  have he_strict : StrictAnti e := by
    refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (he_pos k))
  have he_le_half (k : ℕ) : e k ≤ (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => exact min_le_left (1 : ℝ) (δ 0 / 2)
    | succ m ih =>
      calc
        e (m + 1) ≤ e m / 2 := min_le_left _ _
        _ ≤ (1 / 2 : ℝ) ^ m / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) := by ring
  have he_lt_δ (k : ℕ) : e k < δ k := by
    cases k with
    | zero => exact lt_of_le_of_lt (min_le_right 1 (δ 0 / 2)) (half_lt_self (hδ_pos 0))
    | succ m =>
      exact lt_of_le_of_lt (min_le_right _ (δ (m + 1) / 2)) (half_lt_self (hδ_pos (m + 1)))
  have hex_le : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, e (k + 1) ≤ ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, (he_le_half (k + 1)).trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ k)).trans hk.le)⟩
  have hk_bound : ∀ (m : ℕ) (ε : ℝ), e (m + 1) ≤ ε → ε < e 0 →
      ∃ k ≤ m, e (k + 1) ≤ ε ∧ ε < e k := by
    intro m
    induction m with
    | zero =>
      intro ε h1 h0
      exact ⟨0, le_rfl, h1, h0⟩
    | succ m ih =>
      intro ε h2 h0
      rcases Classical.em (e (m + 1) ≤ ε) with h1 | h1
      · obtain ⟨k, hkm, hk1, hk2⟩ := ih ε h1 h0
        exact ⟨k, hkm.trans (Nat.le_succ m), hk1, hk2⟩
      · exact ⟨m + 1, le_rfl, h2, not_le.mp h1⟩
  have hk_all : ∀ ε : ℝ, ∃ k : ℕ, 0 < ε → ε < e 0 → e (k + 1) ≤ ε ∧ ε < e k := by
    intro ε
    rcases Classical.em (0 < ε) with hε | hε
    · rcases Classical.em (ε < e 0) with hε0 | hε0
      · obtain ⟨m, hm⟩ := hex_le ε hε
        obtain ⟨k, _, hk1, hk2⟩ := hk_bound m ε hm hε0
        exact ⟨k, fun _ _ ↦ ⟨hk1, hk2⟩⟩
      · exact ⟨0, fun _ h ↦ absurd h hε0⟩
    · exact ⟨0, fun h _ ↦ absurd h hε⟩
  choose k_of hk_spec using hk_all
  let ρ : ℝ → ℝ := fun ε ↦ 1 / ((k_of ε : ℝ) + 1)
  refine ⟨ρ, fun _ _ ↦ by positivity, ?_, e 0, he_pos 0, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hr
    refine ⟨e K, he_pos K, fun ε hε_pos hdist ↦ ?_⟩
    have hε0_pos : 0 < ε := hε_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0_pos] at hdist
    have hε0 : ε < e 0 := lt_of_lt_of_le hdist (he_strict.antitone (Nat.zero_le K))
    have hk_ge : K ≤ k_of ε := by
      by_contra! hk_lt
      have h_le : e K ≤ ε :=
        (he_strict.antitone hk_lt).trans (hk_spec ε hε0_pos hε0).1
      exact hdist.not_ge h_le
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hle : (1 : ℝ) / ((k_of ε : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    exact lt_of_le_of_lt hle (by simpa [one_div] using hK)
  · intro ε hε
    exact hQ (k_of ε) ε ⟨hε.1, lt_trans (hk_spec ε hε.1 hε.2).2 (he_lt_δ (k_of ε))⟩

end DiagonalExtraction

end Statistics
