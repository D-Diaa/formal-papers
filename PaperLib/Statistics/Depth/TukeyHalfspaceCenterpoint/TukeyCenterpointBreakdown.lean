/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Depth.TukeyHalfspaceCenterpoint.ZuoSerflingDepth
public import PaperLib.Statistics.Robust.FiniteSampleBreakdown
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Rado's Centerpoint Theorem, Canonical Tukey Median, and Donoho–Gasko Breakdown Point

Formalizes Rado's (1946) measure-theoretic centerpoint theorem and Donoho–Gasko's (1992)
finite-sample breakdown theory for the Tukey halfspace median on `EuclideanSpace ℝ ι` under
standard Lean axioms:

1. **Rado's centerpoint theorem and simplex sharpness**: every Borel probability measure on a
   nonempty finite-dimensional Euclidean space attains Tukey halfspace depth at least
   `1 / (d + 1)`, centrally symmetric laws attain at least `1 / 2` (and exactly `1 / 2` under
   hyperplane atomlessness), and the uniform empirical law on the `d + 1` vertices of the standard
   simplex in `ℝ^d` achieves exact maximum depth `1 / (d + 1)`.
2. **Canonical translation-equivariant Tukey median and Donoho–Gasko breakdown point**: constructs
   a lexicographic-minimum selector `PaperLib.Statistics.Depth.canonicalCenter` on compact sets,
   defines the deepest central region `PaperLib.Statistics.Depth.deepestCentralRegion` and
   canonical `PaperLib.Statistics.Depth.tukeyMedian`, proves compactness, convexity, affine
   equivariance, global depth maximality, permutation invariance, and exact translation
   equivariance, establishes the universal replacement breakdown bound `≥ 1 / (d + 2)` (giving
   `≥ 1 / 3` in dimension `1`), and proves the `1 / 3` addition breakdown confinement bound in
   every dimension `d ≥ 1` at clean samples attaining depth `≥ 1 / 2`.

## Main definitions

* `PaperLib.Statistics.Depth.canonicalCenter`: lexicographic-minimum selector on compact subsets of
  `EuclideanSpace ℝ ι`.
* `PaperLib.Statistics.Depth.deepestCentralRegion`: top halfspace central region of a Borel
  measure.
* `PaperLib.Statistics.Depth.tukeyMedian`: canonical translation-equivariant Tukey halfspace median
  of a nonempty finite sample.

## Main results

* `PaperLib.Statistics.Depth.radoCenterpoint_tukeyDepth_geOneOverDPlusOne`
* `PaperLib.Statistics.Depth.centrallySymmetric_tukeyDepth_ge_half`
* `PaperLib.Statistics.Depth.radoCenterpoint_simplex_sharpness`
* `PaperLib.Statistics.Depth.canonicalCenter_mem`,
  `PaperLib.Statistics.Depth.canonicalCenter_singleton`,
  `PaperLib.Statistics.Depth.canonicalCenter_image_add`
* `PaperLib.Statistics.Depth.deepestCentralRegion_def`,
  `PaperLib.Statistics.Depth.mem_deepestCentralRegion_iff`,
  `PaperLib.Statistics.Depth.isClosed_deepestCentralRegion`,
  `PaperLib.Statistics.Depth.convex_deepestCentralRegion`,
  `PaperLib.Statistics.Depth.nonempty_deepestCentralRegion`,
  `PaperLib.Statistics.Depth.isCompact_deepestCentralRegion`,
  `PaperLib.Statistics.Depth.mem_deepestCentralRegion_iff_isMaxOn`,
  `PaperLib.Statistics.Depth.deepestCentralRegion_map_affine`,
  `PaperLib.Statistics.Depth.deepestCentralRegion_map_add_right`
* `PaperLib.Statistics.Depth.tukeyMedian_def`,
  `PaperLib.Statistics.Depth.tukeyMedian_mem_deepestCentralRegion`,
  `PaperLib.Statistics.Depth.isMaxOn_halfspaceDepth_tukeyMedian`,
  `PaperLib.Statistics.Depth.halfspaceDepth_tukeyMedian_ge_inv_card_add_one`,
  `PaperLib.Statistics.Depth.tukeyMedian_comp_equiv`,
  `PaperLib.Statistics.Depth.tukeyMedian_add_const`
* `PaperLib.Statistics.Depth.not_estimatorBreaksAt_of_isMaxOn_halfspaceDepth`,
  `PaperLib.Statistics.Depth.estimatorBreakdownPoint_ge_inv_card_add_two`,
  `PaperLib.Statistics.Depth.tukeyMedian_additionBreakdown_confinement`,
  `PaperLib.Statistics.Depth.tukeyMedian_breakdownPoint_atLeastOneThird`

## References

* [R. Rado, *A theorem on general measure*][rado_1946], J. London Math. Soc. **21** (1946),
  no. 4, 291–300, doi:10.1112/jlms/s1-21.4.291.
* [D. L. Donoho and M. Gasko, *Breakdown properties of location estimates based on halfspace
  depth and projected outlyingness*][donoho_gasko_1992], Ann. Statist. **20** (1992), no. 4,
  1803–1827, doi:10.1214/aos/1176348890.

## Tags

Tukey halfspace depth, Rado centerpoint theorem, Tukey median, Donoho–Gasko breakdown point,
robust statistics
-/

public section

namespace PaperLib.Statistics.Depth

open Bornology Filter MeasureTheory Metric _root_.ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Topology

/-! ### Private Auxiliary Lemmas -/

section Aux

private lemma nonempty_halfspace_set {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    ((fun H ↦ μ.real H) '' {H | Measure.IsClosedHalfspace H ∧ x ∈ H}).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let u : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hu : u ≠ 0 := fun h0 ↦ by
    simpa [u] using congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h0
  exact ⟨_, ⟨{y | ⟪u, x⟫_ℝ ≤ ⟪u, y⟫_ℝ},
    ⟨Measure.isClosedHalfspace_iff.mpr ⟨u, hu, ⟪u, x⟫_ℝ, rfl⟩, mem_ofPred_eq.mpr le_rfl⟩, rfl⟩⟩

end Aux

/-! ### 1. Rado's Centerpoint Theorem and Simplex Sharpness -/

section RadoCenterpoint

variable {ι : Type*} [Fintype ι]

/-- **Rado's measure-theoretic centerpoint theorem**: every Borel probability measure `μ` on a
nonempty Euclidean space admits a global Tukey median `θ` attaining
`1 / (d + 1) ≤ μ.halfspaceDepth θ`, and every global maximizer satisfies this lower bound. -/
theorem radoCenterpoint_tukeyDepth_geOneOverDPlusOne [Nonempty ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    (∃ θ : EuclideanSpace ℝ ι, IsMaxOn μ.halfspaceDepth Set.univ θ ∧
        (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ μ.halfspaceDepth θ) ∧
      ∀ θ : EuclideanSpace ℝ ι, IsMaxOn μ.halfspaceDepth Set.univ θ →
        (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤ μ.halfspaceDepth θ := by
  obtain ⟨θ, hθ⟩ := μ.exists_isMaxOn_halfspaceDepth
  exact ⟨⟨θ, hθ, Measure.IsMaxOn.halfspaceDepth_ge_inv_card_add_one hθ⟩,
    fun _ h ↦ Measure.IsMaxOn.halfspaceDepth_ge_inv_card_add_one h⟩

/-- **Central-symmetry strengthening of Rado's centerpoint bound**: any symmetry center `m` attains
Tukey depth at least `1 / 2` (and exactly `1 / 2` under hyperplane atomlessness). -/
theorem centrallySymmetric_tukeyDepth_ge_half [Nonempty ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] {m : EuclideanSpace ℝ ι}
    (hμ : Statistics.LauritzenHSICTukey.IsCentrallySymmetricMeasure μ m) :
    (1 : ℝ) / 2 ≤ μ.halfspaceDepth m ∧ IsMaxOn μ.halfspaceDepth Set.univ m ∧
      (μ.IsHyperplaneAtomless → μ.halfspaceDepth m = (1 : ℝ) / 2) :=
  ⟨Statistics.LauritzenHSICTukey.half_le_halfspaceDepth_of_centrallySymmetric hμ,
   Statistics.LauritzenHSICTukey.isMaxOn_halfspaceDepth_of_centrallySymmetric hμ,
   fun hatom ↦ hatom.halfspaceDepth_eq_half_of_map_reflect
     (Statistics.LauritzenHSICTukey.isCentrallySymmetricMeasure_iff.mp hμ)⟩

omit [Fintype ι] in
private lemma empiricalMeasureOfFintype_real_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → EuclideanSpace ℝ ι) {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s)
    [DecidablePred fun i : κ ↦ x i ∈ s] :
    (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure.real s =
      ((Finset.univ.filter (fun i : κ ↦ x i ∈ s)).card : ℝ) / (Fintype.card κ : ℝ) := by
  rw [measureReal_def, show (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ ι)) from rfl,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by by_cases h : x i ∈ s <;> simp [h])]
  have hsum : (∑ i : κ, (s.indicator (1 : EuclideanSpace ℝ ι → ℝ≥0∞) (x i)).toReal) =
      ((Finset.univ.filter (fun i : κ ↦ x i ∈ s)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i ∈ s <;> simp [Set.indicator, h]
  rw [hsum, inv_mul_eq_div]

/-- **Sharpness of Rado's centerpoint bound in arbitrary dimension `d ≥ 1`**: the uniform
empirical law on the `d + 1` vertices of the standard simplex in `EuclideanSpace ℝ (Fin d)` has
Tukey depth `≤ 1 / (d + 1)` everywhere and attains exact maximum depth `1 / (d + 1)`. -/
theorem radoCenterpoint_simplex_sharpness (d : ℕ) [NeZero d] :
    ∃ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)),
      let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
        (TauCeti.Probability.empiricalMeasureOfFintype v).toMeasure
      (∀ x : EuclideanSpace ℝ (Fin d), μ.halfspaceDepth x ≤ (1 : ℝ) / ((d : ℝ) + 1)) ∧
        μ.halfspaceDepth θ = (1 : ℝ) / ((d : ℝ) + 1) := by
  classical
  -- Step 1: Place `v` at `0` and the `d` standard basis vectors `e_i` of `ℝ^d`.
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases 0 (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))
  set μ := (TauCeti.Probability.empiricalMeasureOfFintype v).toMeasure
  -- Step 2: Upper-bound `μ.halfspaceDepth x` by `1 / (d + 1)` for every `x : ℝ^d`.
  have hle : ∀ x : EuclideanSpace ℝ (Fin d), μ.halfspaceDepth x ≤ (1 : ℝ) / ((d : ℝ) + 1) := by
    intro x
    have hcard : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        (Finset.univ.filter (fun k : Fin (d + 1) ↦ 0 ≤ ⟪u, v k - x⟫_ℝ)).card ≤ 1 →
        μ.halfspaceDepth x ≤ (1 : ℝ) / ((d : ℝ) + 1) := fun u hu hflt ↦ by
      refine (μ.halfspaceDepth_le_measureReal_halfspace x hu).trans ?_
      rw [empiricalMeasureOfFintype_real_eq v
          (isClosed_le continuous_const (by fun_prop)).measurableSet,
        Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hflt) (by positivity)
    by_cases hex : ∃ i : Fin d, 0 < x i
    · obtain ⟨i, hi⟩ := hex
      let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
      have hu : u ≠ 0 := fun h0 ↦ by
        simpa [u] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h0
      refine hcard u hu ((Finset.card_le_card (t := {i.succ}) fun k hk ↦ ?_).trans (by simp))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · simp only [v, Fin.cases_zero, zero_sub, inner_neg_right, u,
          EuclideanSpace.inner_single_left, conj_trivial, one_mul] at hk
        linarith
      · by_cases hji : j = i
        · exact congrArg Fin.succ hji
        · simp only [v, Fin.cases_succ, u, EuclideanSpace.inner_single_left, conj_trivial, one_mul,
            PiLp.sub_apply, PiLp.single_apply, Ne.symm hji, ↓reduceIte] at hk
          linarith
    · push Not at hex
      let u : EuclideanSpace ℝ (Fin d) := ∑ i : Fin d, EuclideanSpace.single i (-1 : ℝ)
      have hu_ap : ∀ j : Fin d, u j = -1 := fun j ↦ by simp [u]
      have hu : u ≠ 0 := fun h0 ↦ by
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, NeZero.pos d⟩) h0
        rw [hu_ap] at h
        norm_num at h
      refine hcard u hu ((Finset.card_le_card (t := {0}) fun k hk ↦ ?_).trans (by simp))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · rfl
      · have hinner : ⟪u, v j.succ - x⟫_ℝ = (∑ i : Fin d, x i) - 1 := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, v, Fin.cases_succ,
            PiLp.sub_apply, hu_ap, mul_neg, mul_one, PiLp.single_apply]
          have hs : (∑ i : Fin d, -((if i = j then (1 : ℝ) else 0) - x i)) =
              (∑ i : Fin d, x i) - (∑ i : Fin d, if i = j then (1 : ℝ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs, Finset.sum_ite_eq' Finset.univ j]
          simp only [Finset.mem_univ, ↓reduceIte]
        linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hex i]
  -- Step 3: Match the uniform upper bound against Rado's global maximizer lower bound.
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  obtain ⟨⟨θ, _, hθ⟩, _⟩ := radoCenterpoint_tukeyDepth_geOneOverDPlusOne μ
  rw [Fintype.card_fin] at hθ
  exact ⟨v, θ, hle, le_antisymm (hle θ) hθ⟩

end RadoCenterpoint

/-! ### 2. Canonical Translation-Equivariant Tukey Median and Donoho–Gasko Breakdown Point -/

section TukeyMedianBreakdown

variable {ι : Type*} [Fintype ι]

private noncomputable def coordMinSlice (e : ι ≃ Fin (Fintype.card ι)) :
    ℕ → Set (EuclideanSpace ℝ ι) → Set (EuclideanSpace ℝ ι)
  | 0, K => K
  | k + 1, K =>
    let K' := coordMinSlice e k K
    if hk : k < Fintype.card ι then
      {z ∈ K' |
        z (e.symm ⟨k, hk⟩) = sInf ((fun w : EuclideanSpace ℝ ι ↦ w (e.symm ⟨k, hk⟩)) '' K')}
    else K'

private lemma coordMinSlice_props (e : ι ≃ Fin (Fintype.card ι)) {K : Set (EuclideanSpace ℝ ι)}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    ∀ k : ℕ, (coordMinSlice e k K).Nonempty ∧ IsCompact (coordMinSlice e k K) ∧
      coordMinSlice e k K ⊆ K ∧
      ∀ (j : ℕ) (hj : j < min k (Fintype.card ι))
        (x : EuclideanSpace ℝ ι) (_ : x ∈ coordMinSlice e k K)
        (y : EuclideanSpace ℝ ι) (_ : y ∈ coordMinSlice e k K),
        x (e.symm ⟨j, lt_of_lt_of_le hj (min_le_right _ _)⟩) =
          y (e.symm ⟨j, lt_of_lt_of_le hj (min_le_right _ _)⟩) := by
  intro k
  induction k with
  | zero => exact ⟨hK_ne, hK_comp, Subset.rfl, fun _ hj ↦ by simp at hj⟩
  | succ k ih =>
    obtain ⟨hne, hcomp, hsub, hcoord⟩ := ih
    dsimp only [coordMinSlice]
    split_ifs with hk
    · set K' := coordMinSlice e k K
      set i : ι := e.symm ⟨k, hk⟩
      have hcont : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i) := by fun_prop
      obtain ⟨z₁, hz₁, hz₁min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
      have hinf : sInf ((fun z : EuclideanSpace ℝ ι ↦ z i) '' K') = z₁ i :=
        le_antisymm (csInf_le ⟨z₁ i, by rintro _ ⟨z, hz, rfl⟩; exact hz₁min hz⟩ ⟨z₁, hz₁, rfl⟩)
          (le_csInf (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hz₁min hz))
      refine ⟨⟨z₁, hz₁, hinf.symm⟩, hcomp.inter_right (isClosed_eq hcont continuous_const),
        fun _ hz ↦ hsub hz.1, fun j hj x hx y hy ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (lt_of_lt_of_le hj (min_le_left _ _)))
        with hjk | rfl
      · exact hcoord j (lt_min hjk (lt_of_lt_of_le hj (min_le_right _ _))) x hx.1 y hy.1
      · exact hx.2.trans hy.2.symm
    · exact ⟨hne, hcomp, hsub, fun j hj ↦
        hcoord j (by rw [min_eq_right (not_lt.mp hk)]; exact lt_of_lt_of_le hj (min_le_right _ _))⟩

private lemma coordMinSlice_translate (e : ι ≃ Fin (Fintype.card ι)) {K : Set (EuclideanSpace ℝ ι)}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (c : EuclideanSpace ℝ ι) :
    ∀ k : ℕ, coordMinSlice e k ((fun z ↦ z + c) '' K) = (fun z ↦ z + c) '' coordMinSlice e k K := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hne, hcomp, _, _⟩ := coordMinSlice_props e hK_ne hK_comp k
    dsimp only [coordMinSlice]
    split_ifs with hk
    · rw [ih]
      set K' := coordMinSlice e k K
      set i : ι := e.symm ⟨k, hk⟩
      obtain ⟨z₁, _, hz₁min⟩ := hcomp.exists_isMinOn hne
        (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ z i).continuousOn
      have himg : (fun z : EuclideanSpace ℝ ι ↦ z i) '' ((fun z ↦ z + c) '' K') =
          (fun t ↦ t + c i) '' ((fun z : EuclideanSpace ℝ ι ↦ z i) '' K') := by
        ext t
        simp only [mem_image]
        exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z i, ⟨z, hz, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z + c, ⟨z, hz, rfl⟩, rfl⟩⟩
      have hinf :=
        Monotone.map_csInf_of_continuousAt
          ((by fun_prop : Continuous fun t : ℝ ↦ t + c i).continuousAt)
          (monotone_id.add_const (c i)) (hne.image _)
          ⟨z₁ i, by rintro _ ⟨z, hz, rfl⟩; exact hz₁min hz⟩
      rw [himg, ← hinf]
      ext w
      simp only [mem_ofPred_eq, mem_image]
      exact ⟨by
          rintro ⟨⟨z, hz, rfl⟩, hwi⟩
          exact ⟨z, ⟨hz, by simp only [PiLp.add_apply] at hwi; linarith⟩, rfl⟩,
        by
          rintro ⟨z, ⟨hz, hzi⟩, rfl⟩
          exact ⟨⟨z, hz, rfl⟩, by simp only [PiLp.add_apply, hzi]⟩⟩
    · exact ih

/-- Canonical lexicographic-minimum selector on compact subsets of `EuclideanSpace ℝ ι`. -/
noncomputable def canonicalCenter (K : Set (EuclideanSpace ℝ ι)) : EuclideanSpace ℝ ι := by
  classical
  exact if h : (coordMinSlice (Fintype.equivFin ι) (Fintype.card ι) K).Nonempty then h.some else 0

private lemma canonicalCenter_mem_and_translate {K : Set (EuclideanSpace ℝ ι)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (c : EuclideanSpace ℝ ι) :
    canonicalCenter K ∈ K ∧ canonicalCenter ((fun z ↦ z + c) '' K) = canonicalCenter K + c := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 := coordMinSlice_props e hK_ne hK_comp (Fintype.card ι)
  have h2 := coordMinSlice_props e (hK_ne.image _)
    (hK_comp.image (by fun_prop : Continuous fun z : EuclideanSpace ℝ ι ↦ z + c)) (Fintype.card ι)
  have hm1 : canonicalCenter K ∈ coordMinSlice e (Fintype.card ι) K := by
    dsimp only [canonicalCenter]
    split_ifs with h
    exacts [h.some_mem, absurd h1.1 h]
  have hm2 : canonicalCenter ((fun z ↦ z + c) '' K) ∈
      coordMinSlice e (Fintype.card ι) ((fun z ↦ z + c) '' K) := by
    dsimp only [canonicalCenter]
    split_ifs with h
    exacts [h.some_mem, absurd h2.1 h]
  have hm2' : canonicalCenter K + c ∈ coordMinSlice e (Fintype.card ι) ((fun z ↦ z + c) '' K) := by
    rw [coordMinSlice_translate e hK_ne hK_comp c]
    exact ⟨_, hm1, rfl⟩
  exact ⟨h1.2.2.1 hm1,
    by ext i; simpa using h2.2.2.2 (e i).val (by simp [(e i).isLt]) _ hm2 _ hm2'⟩

/-- Every nonempty compact subset `K ⊆ EuclideanSpace ℝ ι` contains its `canonicalCenter`. -/
theorem canonicalCenter_mem {K : Set (EuclideanSpace ℝ ι)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) : canonicalCenter K ∈ K :=
  (canonicalCenter_mem_and_translate hK_ne hK_comp 0).1

/-- The canonical center of a singleton `{x}` is `x`. -/
@[simp]
theorem canonicalCenter_singleton (x : EuclideanSpace ℝ ι) :
    canonicalCenter ({x} : Set (EuclideanSpace ℝ ι)) = x :=
  Set.mem_singleton_iff.mp (canonicalCenter_mem (Set.singleton_nonempty x) isCompact_singleton)

/-- Translation equivariance of `canonicalCenter` on nonempty compact subsets. -/
theorem canonicalCenter_image_add {K : Set (EuclideanSpace ℝ ι)} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (c : EuclideanSpace ℝ ι) :
    canonicalCenter ((fun z ↦ z + c) '' K) = canonicalCenter K + c :=
  (canonicalCenter_mem_and_translate hK_ne hK_comp c).2

/-- The deepest Tukey halfspace central region of a measure `μ`. -/
noncomputable def deepestCentralRegion (μ : Measure (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ ι) :=
  μ.halfspaceCentralRegion (sSup (Set.range μ.halfspaceDepth))

/-- Unfolding lemma for `deepestCentralRegion`. -/
theorem deepestCentralRegion_def (μ : Measure (EuclideanSpace ℝ ι)) :
    deepestCentralRegion μ = μ.halfspaceCentralRegion (sSup (Set.range μ.halfspaceDepth)) := by
  rfl

/-- Membership characterization for `deepestCentralRegion`. -/
@[simp, grind =]
theorem mem_deepestCentralRegion_iff {μ : Measure (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} :
    x ∈ deepestCentralRegion μ ↔ sSup (Set.range μ.halfspaceDepth) ≤ μ.halfspaceDepth x := by
  rw [deepestCentralRegion_def, Measure.mem_halfspaceCentralRegion_iff]

/-- For any Borel probability measure on a nonempty Euclidean space, `deepestCentralRegion μ` is
closed. -/
theorem isClosed_deepestCentralRegion [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] : IsClosed (deepestCentralRegion μ) :=
  μ.isClosed_halfspaceCentralRegion _

/-- For any Borel probability measure on a nonempty Euclidean space, `deepestCentralRegion μ` is
convex over `ℝ`. -/
theorem convex_deepestCentralRegion [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] : Convex ℝ (deepestCentralRegion μ) :=
  μ.convex_halfspaceCentralRegion _

private lemma deepestCentralRegion_props [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    (deepestCentralRegion μ).Nonempty ∧ IsCompact (deepestCentralRegion μ) ∧
      ∀ x, x ∈ deepestCentralRegion μ ↔ IsMaxOn μ.halfspaceDepth Set.univ x := by
  obtain ⟨θ, hθ⟩ := μ.exists_isMaxOn_halfspaceDepth
  have hsup : sSup (Set.range μ.halfspaceDepth) = μ.halfspaceDepth θ :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hθ (mem_univ x)))
      (le_csSup ⟨μ.halfspaceDepth θ, by rintro _ ⟨x, rfl⟩; exact hθ (mem_univ x)⟩ ⟨θ, rfl⟩)
  have hiff : ∀ x, x ∈ deepestCentralRegion μ ↔ IsMaxOn μ.halfspaceDepth Set.univ x := fun x ↦ by
    rw [deepestCentralRegion_def, Measure.mem_halfspaceCentralRegion_iff, hsup]
    exact ⟨fun hx y _ ↦ (hθ (mem_univ y)).trans hx, fun hx ↦ hx (mem_univ θ)⟩
  have hα : 0 < sSup (Set.range μ.halfspaceDepth) := by
    rw [hsup]
    linarith [Measure.IsMaxOn.halfspaceDepth_ge_inv_card_add_one hθ,
      show (0 : ℝ) < 1 / ((Fintype.card ι : ℝ) + 1) by positivity]
  obtain ⟨V, hV_cob, hV_sub⟩ := Filter.eventually_iff_exists_mem.mp
    ((Metric.tendsto_nhds.mp μ.tendsto_halfspaceDepth_cobounded) _ hα)
  obtain ⟨R, hR⟩ := (show Bornology.IsBounded Vᶜ by
    simpa [Bornology.isBounded_def] using hV_cob).subset_closedBall 0
  have hsub : deepestCentralRegion μ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := fun x hx ↦ by
    by_contra hnot
    have hlt := hV_sub x (by by_contra hv; exact hnot (hR hv))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (μ.halfspaceDepth_nonneg x)] at hlt
    rw [deepestCentralRegion_def, Measure.mem_halfspaceCentralRegion_iff] at hx
    linarith
  exact ⟨⟨θ, (hiff θ).mpr hθ⟩,
    (isCompact_closedBall 0 R).of_isClosed_subset (μ.isClosed_halfspaceCentralRegion _) hsub, hiff⟩

/-- For any Borel probability measure on a nonempty Euclidean space, `deepestCentralRegion μ` is
nonempty. -/
theorem nonempty_deepestCentralRegion [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] : (deepestCentralRegion μ).Nonempty :=
  (deepestCentralRegion_props μ).1

/-- For any Borel probability measure on a nonempty Euclidean space, `deepestCentralRegion μ` is
compact. -/
theorem isCompact_deepestCentralRegion [Nonempty ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] : IsCompact (deepestCentralRegion μ) :=
  (deepestCentralRegion_props μ).2.1

/-- For any Borel probability measure on a nonempty Euclidean space, a point belongs to
`deepestCentralRegion μ` if and only if it globally maximizes `μ.halfspaceDepth`. -/
theorem mem_deepestCentralRegion_iff_isMaxOn [Nonempty ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] {x : EuclideanSpace ℝ ι} :
    x ∈ deepestCentralRegion μ ↔ IsMaxOn μ.halfspaceDepth Set.univ x :=
  (deepestCentralRegion_props μ).2.2 x

/-- Affine equivariance of `deepestCentralRegion` under invertible affine pushforwards
`y ↦ L y + b`. -/
theorem deepestCentralRegion_map_affine (μ : Measure (EuclideanSpace ℝ ι))
    (L : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ ι) :
    deepestCentralRegion (μ.map (fun y ↦ L y + b)) =
      (fun x ↦ L x + b) '' deepestCentralRegion μ := by
  have hsup : sSup (Set.range (μ.map (fun y ↦ L y + b)).halfspaceDepth) =
      sSup (Set.range μ.halfspaceDepth) := by
    congr 1
    ext r
    refine ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      refine ⟨L.symm (w - b), ?_⟩
      simpa using (μ.halfspaceDepth_map_affine L b (L.symm (w - b))).symm
    · rintro ⟨w, rfl⟩
      exact ⟨L w + b, μ.halfspaceDepth_map_affine L b w⟩
  rw [deepestCentralRegion_def, deepestCentralRegion_def, hsup,
    μ.halfspaceCentralRegion_map_affine L b _]

/-- Translation equivariance of `deepestCentralRegion` under `y ↦ y + b`. -/
theorem deepestCentralRegion_map_add_right (μ : Measure (EuclideanSpace ℝ ι))
    (b : EuclideanSpace ℝ ι) :
    deepestCentralRegion (μ.map (fun y ↦ y + b)) = (fun x ↦ x + b) '' deepestCentralRegion μ :=
  deepestCentralRegion_map_affine μ (ContinuousLinearEquiv.refl ℝ _) b

/-- **Canonical translation-equivariant Tukey median** for a finite sample `x : Fin n → ℝ^d`. -/
noncomputable def tukeyMedian {n : ℕ} [NeZero n] (x : Fin n → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  canonicalCenter (deepestCentralRegion (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure)

/-- Unfolding lemma for `tukeyMedian`. -/
theorem tukeyMedian_def {n : ℕ} [NeZero n] (x : Fin n → EuclideanSpace ℝ ι) :
    tukeyMedian x = canonicalCenter (deepestCentralRegion
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure) := by rfl

/-- The canonical `tukeyMedian` lies in the deepest central region of the empirical measure. -/
theorem tukeyMedian_mem_deepestCentralRegion [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) :
    tukeyMedian x ∈
      deepestCentralRegion (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  exact canonicalCenter_mem (nonempty_deepestCentralRegion _) (isCompact_deepestCentralRegion _)

/-- The canonical `tukeyMedian` is a global maximizer of empirical Tukey halfspace depth. -/
theorem isMaxOn_halfspaceDepth_tukeyMedian [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) :
    IsMaxOn (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure.halfspaceDepth
      Set.univ (tukeyMedian x) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  exact mem_deepestCentralRegion_iff_isMaxOn.mp (tukeyMedian_mem_deepestCentralRegion x)

/-- By Rado's centerpoint theorem, the canonical `tukeyMedian` always attains empirical halfspace
depth at least `1 / (Fintype.card ι + 1)`. -/
theorem halfspaceDepth_tukeyMedian_ge_inv_card_add_one [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) :
    (1 : ℝ) / ((Fintype.card ι : ℝ) + 1) ≤
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure.halfspaceDepth (tukeyMedian x) :=
  Measure.IsMaxOn.halfspaceDepth_ge_inv_card_add_one (isMaxOn_halfspaceDepth_tukeyMedian x)

/-- Permutation invariance of the canonical `tukeyMedian`. -/
theorem tukeyMedian_comp_equiv {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n)
    (x : Fin n → EuclideanSpace ℝ ι) :
    tukeyMedian (x ∘ e) = tukeyMedian x := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [tukeyMedian_def, tukeyMedian_def]
  congr 2
  exact congrArg ProbabilityMeasure.toMeasure
    (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv e x)

/-- **Exact translation equivariance** of the canonical `tukeyMedian`. -/
theorem tukeyMedian_add_const [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) :
    tukeyMedian (fun i ↦ x i + c) = tukeyMedian x + c := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  set μ := (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
  have hmap : (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i + c)).toMeasure =
      μ.map (fun y ↦ y + c) := by
    rw [← ProbabilityMeasure.toMeasure_map,
      TauCeti.Probability.map_empiricalMeasureOfFintype
        (by fun_prop : Measurable fun y : EuclideanSpace ℝ ι ↦ y + c) x]
    rfl
  rw [tukeyMedian_def, tukeyMedian_def, hmap, deepestCentralRegion_map_add_right]
  exact canonicalCenter_image_add (nonempty_deepestCentralRegion μ)
    (isCompact_deepestCentralRegion μ) c

private lemma tukey_median_confinement {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) {θ w : EuclideanSpace ℝ ι} (hw : IsMaxOn ν.halfspaceDepth Set.univ w)
    (hlt : ν.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ < ν.halfspaceDepth θ) :
    w ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
  by_contra hnot
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt hR hnot
  have hsub : {z : EuclideanSpace ℝ ι | 0 ≤ ⟪w, z - w⟫_ℝ} ⊆
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ := fun z hz ↦ by
    simp only [mem_ofPred_eq, inner_sub_right, real_inner_self_eq_norm_sq, sub_nonneg] at hz
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [le_of_mul_le_mul_left
      (by nlinarith [real_inner_le_norm w z] : ‖w‖ * ‖w‖ ≤ ‖w‖ * ‖z‖) hw_pos]
  linarith [(ν.halfspaceDepth_le_measureReal_halfspace w (norm_pos_iff.mp hw_pos)).trans
      (measureReal_mono hsub),
    show ν.halfspaceDepth θ ≤ ν.halfspaceDepth w from hw (mem_univ θ)]

private lemma halfspaceDepth_empirical_ge_of_embedding [Nonempty ι]
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁] [Fintype κ₂] [Nonempty κ₂]
    {x : κ₁ → EuclideanSpace ℝ ι} {y : κ₂ → EuclideanSpace ℝ ι}
    (f : κ₁ ↪ κ₂) (hf : ∀ i, y (f i) = x i) (θ : EuclideanSpace ℝ ι) :
    ((Fintype.card κ₁ : ℝ) / (Fintype.card κ₂ : ℝ)) *
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure.halfspaceDepth θ ≤
    (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth θ := by
  classical
  set μx := (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
  set μy := (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure
  conv_rhs => rw [Measure.halfspaceDepth_def]
  refine le_csInf (nonempty_halfspace_set μy θ) ?_
  rintro _ ⟨H, ⟨hH, hθH⟩, rfl⟩
  dsimp only
  rw [empiricalMeasureOfFintype_real_eq y hH.measurableSet]
  have hcard : (Finset.univ.filter (fun i : κ₁ ↦ x i ∈ H)).card ≤
      (Finset.univ.filter (fun j : κ₂ ↦ y j ∈ H)).card := by
    rw [← Finset.card_image_of_injective _ f.injective]
    exact Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨i, hi, rfl⟩ := hj
      rwa [hf i]
  have hμx_H : μx.halfspaceDepth θ ≤ μx.real H := by
    obtain ⟨u, hu, c, rfl⟩ := Measure.isClosedHalfspace_iff.mp hH
    refine (μx.halfspaceDepth_le_measureReal_halfspace θ hu).trans (measureReal_mono fun z hz ↦ ?_)
    simp only [mem_ofPred_eq, inner_sub_right, sub_nonneg] at hz ⊢
    exact hθH.trans hz
  rw [empiricalMeasureOfFintype_real_eq x hH.measurableSet] at hμx_H
  have h1p : (0 : ℝ) < Fintype.card κ₁ := by exact_mod_cast Fintype.card_pos (α := κ₁)
  have h2p : (0 : ℝ) < Fintype.card κ₂ := by exact_mod_cast Fintype.card_pos (α := κ₂)
  have hmul : ((Fintype.card κ₁ : ℝ) / (Fintype.card κ₂ : ℝ)) *
      (((Finset.univ.filter (fun i : κ₁ ↦ x i ∈ H)).card : ℝ) / (Fintype.card κ₁ : ℝ)) =
      ((Finset.univ.filter (fun i : κ₁ ↦ x i ∈ H)).card : ℝ) / (Fintype.card κ₂ : ℝ) := by
    field_simp [h1p.ne', h2p.ne']
  exact (hmul ▸ mul_le_mul_of_nonneg_left hμx_H (div_nonneg h1p.le h2p.le)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hcard) h2p.le)

private lemma replacement_frac_lt {d n m u : ℕ} (hn : 0 < n) (hm : (d + 2) * m < n)
    (hu : n - m ≤ u) :
    (m : ℝ) / (n : ℝ) < ((u : ℝ) / (n : ℝ)) * (1 / ((d : ℝ) + 1)) := by
  have hmn : m < n := by nlinarith [show 1 ≤ d + 2 by omega]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hUge : (n : ℝ) - m ≤ u := by
    have hcast : ((n - m : ℕ) : ℝ) ≤ u := by exact_mod_cast hu
    rwa [Nat.cast_sub hmn.le] at hcast
  have hm_lt : (m : ℝ) * ((d : ℝ) + 1) < (n : ℝ) - m := by
    have hcast : (((d + 2) * m : ℕ) : ℝ) < n := by exact_mod_cast hm
    push_cast at hcast
    linarith
  have h1 : (m : ℝ) < (u : ℝ) / ((d : ℝ) + 1) :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mpr (lt_of_lt_of_le hm_lt hUge)
  have h2 := div_lt_div_of_pos_right h1 hn_pos
  have h3 : ((u : ℝ) / ((d : ℝ) + 1)) / (n : ℝ) = ((u : ℝ) / (n : ℝ)) * (1 / ((d : ℝ) + 1)) := by
    ring
  rwa [h3] at h2

private lemma replacement_confinement_aux [Nonempty ι] {n m : ℕ} [NeZero n]
    {x y : Fin n → EuclideanSpace ℝ ι} {R : ℝ} (hR : 0 ≤ R) (hRx : ∀ i : Fin n, ‖x i‖ ≤ R)
    {S : Finset (Fin n)} (hScard : S.card ≤ m) (hSagree : ∀ i : Fin n, i ∉ S → y i = x i)
    (hm : (Fintype.card ι + 2) * m < n) {w : EuclideanSpace ℝ ι}
    (hw : IsMaxOn (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth
      Set.univ w) :
    ‖w‖ ≤ R := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  let U : Finset (Fin n) := Sᶜ
  have hmn : m < n := by nlinarith [show 1 ≤ Fintype.card ι + 2 by omega]
  have hU_card : n - S.card = U.card := by
    simpa [U, Fintype.card_fin] using (Finset.card_compl S).symm
  have : Nonempty {i : Fin n // i ∈ U} := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    exact ⟨⟨i, hi⟩⟩
  set μU :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun j : {i : Fin n // i ∈ U} ↦ x j.1)).toMeasure
  set μy := (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure
  -- Step 1: Obtain a Rado centerpoint `θ` of the uncorrupted subsample `U`.
  obtain ⟨⟨θ, _, hθ⟩, _⟩ := radoCenterpoint_tukeyDepth_geOneOverDPlusOne μU
  -- Step 2: Lower-bound the depth of `θ` under the contaminated sample `y`.
  have hdepth_y : ((U.card : ℝ) / (n : ℝ)) * (1 / ((Fintype.card ι : ℝ) + 1)) ≤
      μy.halfspaceDepth θ := by
    have h1 := halfspaceDepth_empirical_ge_of_embedding (Function.Embedding.subtype (· ∈ U))
      (fun j ↦ hSagree j.1 (Finset.mem_compl.mp j.2)) θ
    rw [Fintype.card_coe, Fintype.card_fin] at h1
    exact (mul_le_mul_of_nonneg_left hθ (by positivity)).trans h1
  -- Step 3: Upper-bound the exterior mass `(closedBall 0 R)ᶜ` under `μy` by `m / n`.
  have hcompl_y :
      μy.real (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ ≤ (m : ℝ) / (n : ℝ) := by
    rw [empiricalMeasureOfFintype_real_eq y Metric.isClosed_closedBall.measurableSet.compl,
      Fintype.card_fin]
    have hsub :
        Finset.univ.filter (fun i : Fin n ↦ y i ∈ (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ)
          ⊆ S := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_compl_iff] at hi
      by_contra hnotS
      apply hi
      rw [hSagree i hnotS, Metric.mem_closedBall, dist_zero_right]
      exact hRx i
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans hScard)
      (by positivity)
  -- Step 4: Compare fractions and confine `w` inside `closedBall 0 R`.
  have hstrict :
      (m : ℝ) / (n : ℝ) < ((U.card : ℝ) / (n : ℝ)) * (1 / ((Fintype.card ι : ℝ) + 1)) :=
    replacement_frac_lt (NeZero.pos n) hm (by omega)
  have hmem :=
    tukey_median_confinement hR hw (lt_of_le_of_lt hcompl_y (lt_of_lt_of_le hstrict hdepth_y))
  simpa only [Metric.mem_closedBall, dist_zero_right] using hmem

/-- **Donoho–Gasko (1992) non-breakdown lemma**: if `(d + 2) * m < n`, replacing up to `m`
observations cannot break any Tukey median selector `T`. -/
theorem not_estimatorBreaksAt_of_isMaxOn_halfspaceDepth [Nonempty ι] {n m : ℕ} [NeZero n]
    {T : (Fin n → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    (hT : ∀ y : Fin n → EuclideanSpace ℝ ι,
      IsMaxOn (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth
        Set.univ (T y))
    (x : Fin n → EuclideanSpace ℝ ι) (hm : (Fintype.card ι + 2) * m < n) :
    ¬ ProbabilityTheory.EstimatorBreaksAt T x m := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [ProbabilityTheory.estimatorBreaksAt_iff]
  rintro ⟨_, hunbdd⟩
  apply hunbdd
  set R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖x i‖)
  have hRx : ∀ i : Fin n, ‖x i‖ ≤ R := fun i ↦
    Finset.le_sup' (fun j : Fin n ↦ ‖x j‖) (Finset.mem_univ i)
  have hR : 0 ≤ R := (norm_nonneg (x ⟨0, NeZero.pos n⟩)).trans (hRx ⟨0, NeZero.pos n⟩)
  refine ⟨R + ‖T x‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨S, hScard, hSagree⟩ := ProbabilityTheory.mem_sampleHammingBall_iff.mp hy
  have hTy : ‖T y‖ ≤ R := replacement_confinement_aux hR hRx hScard hSagree hm (hT y)
  have hdist : dist (T y) (T x) ≤ ‖T y‖ + ‖T x‖ := by
    rw [dist_eq_norm]
    exact norm_sub_le _ _
  linarith

/-- **Donoho–Gasko (1992) universal replacement breakdown bound** for any Tukey median selector. -/
theorem estimatorBreakdownPoint_ge_inv_card_add_two [Nonempty ι] {n : ℕ} [NeZero n]
    {T : (Fin n → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι}
    (hT : ∀ y : Fin n → EuclideanSpace ℝ ι,
      IsMaxOn (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth
        Set.univ (T y))
    (x : Fin n → EuclideanSpace ℝ ι) :
    (∀ m : ℕ, (Fintype.card ι + 2) * m < n →
        (m : ℕ∞) < ProbabilityTheory.estimatorBreakdownENat T x) ∧
      (ProbabilityTheory.HasEstimatorBreakdown T x →
        1 / ((Fintype.card ι : ℝ) + 2) ≤ ProbabilityTheory.estimatorBreakdownPoint T x) := by
  refine ⟨fun m hm ↦ ?_, fun hhas ↦ ?_⟩
  · by_cases hhas : ProbabilityTheory.HasEstimatorBreakdown T x
    · rw [ProbabilityTheory.estimatorBreakdownENat_eq_coe_of_has hhas, Nat.cast_lt]
      by_contra hle
      push Not at hle
      exact not_estimatorBreaksAt_of_isMaxOn_halfspaceDepth hT x
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hm)
        (ProbabilityTheory.estimatorBreakdownCount_mem hhas)
    · rw [ProbabilityTheory.estimatorBreakdownENat_eq_top_iff.mpr hhas]
      exact WithTop.coe_lt_top m
  · have hge : n ≤ (Fintype.card ι + 2) * ProbabilityTheory.estimatorBreakdownCount T x := by
      by_contra hlt
      push Not at hlt
      exact not_estimatorBreaksAt_of_isMaxOn_halfspaceDepth hT x hlt
        (ProbabilityTheory.estimatorBreakdownCount_mem hhas)
    have hcast : (n : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) *
        (ProbabilityTheory.estimatorBreakdownCount T x : ℝ) := by exact_mod_cast hge
    change 1 / ((Fintype.card ι : ℝ) + 2) ≤
      (ProbabilityTheory.estimatorBreakdownCount T x : ℝ) / (n : ℝ)
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast NeZero.pos n)]
    linarith

/-- **Donoho–Gasko (1992) addition breakdown confinement theorem**: adding `m` arbitrary outliers
with `m / (n + m) < α₀ / (1 + α₀)` to a clean sample of depth `≥ α₀` bounded by `R` keeps every
Tukey median inside `closedBall 0 R`. -/
theorem tukeyMedian_additionBreakdown_confinement [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) {R : ℝ} (hRx : ∀ i : Fin n, ‖x i‖ ≤ R)
    {θ : EuclideanSpace ℝ ι} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hdepth : α₀ ≤ (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure.halfspaceDepth θ)
    (m : ℕ) (y : Fin (n + m) → EuclideanSpace ℝ ι)
    (hy_ext : ∀ i : Fin n, y (Fin.castAdd m i) = x i)
    (hfrac : (m : ℝ) / ((n + m : ℝ)) < α₀ / (1 + α₀))
    (w : EuclideanSpace ℝ ι)
    (hw : IsMaxOn (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth
      Set.univ w) :
    w ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : Nonempty (Fin (n + m)) := ⟨⟨0, Nat.add_pos_left (NeZero.pos n) m⟩⟩
  have hR : 0 ≤ R := (norm_nonneg (x ⟨0, NeZero.pos n⟩)).trans (hRx ⟨0, NeZero.pos n⟩)
  have hnm : (0 : ℝ) < (n : ℝ) + m := by
    have : 0 < n + m := Nat.add_pos_left (NeZero.pos n) m
    exact_mod_cast this
  -- Step 1: Lower-bound the depth of `θ` under the extended sample `y`.
  have hdepth_y : ((n : ℝ) / ((n : ℝ) + m)) * α₀ ≤
      (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth θ := by
    have h1 := halfspaceDepth_empirical_ge_of_embedding (Fin.castAddEmb m) hy_ext θ
    rw [Fintype.card_fin, Fintype.card_fin,
      show ((n + m : ℕ) : ℝ) = (n : ℝ) + m by push_cast; ring] at h1
    exact (mul_le_mul_of_nonneg_left hdepth (by positivity)).trans h1
  -- Step 2: Bound the mass outside `closedBall 0 R` by the appended outlier fraction `m / (n + m)`.
  have hcompl_y : (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.real
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ ≤ (m : ℝ) / ((n : ℝ) + m) := by
    rw [empiricalMeasureOfFintype_real_eq y Metric.isClosed_closedBall.measurableSet.compl,
      Fintype.card_fin, show ((n + m : ℕ) : ℝ) = (n : ℝ) + m by push_cast; ring]
    have hsub :
        Finset.univ.filter
          (fun j : Fin (n + m) ↦ y j ∈ (Metric.closedBall (0 : EuclideanSpace ℝ ι) R)ᶜ) ⊆
          Finset.univ.image (Fin.natAdd n : Fin m → Fin (n + m)) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_compl_iff] at hj
      by_cases hlt : (j : ℕ) < n
      · exfalso
        rw [show j = Fin.castAdd m ⟨(j : ℕ), hlt⟩ from Fin.ext rfl, hy_ext,
          Metric.mem_closedBall, dist_zero_right] at hj
        exact hj (hRx ⟨(j : ℕ), hlt⟩)
      · push Not at hlt
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨(j : ℕ) - n, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
    have hcard : (Finset.univ.filter _).card ≤ m :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Fintype.card_fin m))
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hnm.le
  -- Step 3: Compare fractions and confine `w` inside `closedBall 0 R`.
  have hstrict : (m : ℝ) / ((n : ℝ) + m) < ((n : ℝ) / ((n : ℝ) + m)) * α₀ := by
    rw [div_lt_div_iff₀ hnm (by linarith)] at hfrac
    simpa [mul_div_right_comm] using
      div_lt_div_of_pos_right (show (m : ℝ) < (n : ℝ) * α₀ by linarith) hnm
  exact tukey_median_confinement hR hw (lt_of_le_of_lt hcompl_y (lt_of_lt_of_le hstrict hdepth_y))

private lemma hasEstimatorBreakdown_tukeyMedian [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) : ProbabilityTheory.HasEstimatorBreakdown tukeyMedian x := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := by
    classical
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨⟨EuclideanSpace.single i 1, 0,
      fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h⟩⟩
  exact ⟨(n + 1) / 2, @ProbabilityTheory.estimatorBreaksAt_half_ceil_of_translationEquivariant
    (EuclideanSpace ℝ ι) _ _ hnt n (NeZero.pos n) tukeyMedian
    (fun Y c ↦ tukeyMedian_add_const Y c) x⟩

/-- **Donoho–Gasko (1992) breakdown point theorem for the Tukey median**: universal replacement
breakdown `≥ 1 / (d + 2)`, exact `≥ 1 / 3` replacement breakdown in dimension `1`, and `1 / 3`
addition breakdown in every dimension `d ≥ 1` for clean samples attaining depth `≥ 1 / 2`. -/
theorem tukeyMedian_breakdownPoint_atLeastOneThird [Nonempty ι] {n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) :
    (1 / ((Fintype.card ι : ℝ) + 2) ≤
        ProbabilityTheory.estimatorBreakdownPoint tukeyMedian x) ∧
      (Fintype.card ι = 1 →
        (1 : ℝ) / 3 ≤ ProbabilityTheory.estimatorBreakdownPoint tukeyMedian x) ∧
      (∀ θ : EuclideanSpace ℝ ι,
        (1 : ℝ) / 2 ≤
          (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure.halfspaceDepth θ →
        ∃ R : ℝ, ∀ (m : ℕ) (y : Fin (n + m) → EuclideanSpace ℝ ι),
          (∀ i : Fin n, y (Fin.castAdd m i) = x i) →
          (m : ℝ) / ((n + m : ℝ)) < (1 : ℝ) / 3 →
          ∀ w : EuclideanSpace ℝ ι,
            IsMaxOn (TauCeti.Probability.empiricalMeasureOfFintype y).toMeasure.halfspaceDepth
              Set.univ w →
            w ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R) := by
  have hge := (estimatorBreakdownPoint_ge_inv_card_add_two isMaxOn_halfspaceDepth_tukeyMedian x).2
    (hasEstimatorBreakdown_tukeyMedian x)
  refine ⟨hge, fun hd1 ↦ by rwa [show ((Fintype.card ι : ℝ) + 2) = 3 by rw [hd1]; norm_num] at hge,
    fun θ hθ ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖x i‖)
  exact ⟨R, fun m y hy hfrac w hw ↦ tukeyMedian_additionBreakdown_confinement x
    (fun i ↦ Finset.le_sup' (fun j : Fin n ↦ ‖x j‖) (Finset.mem_univ i)) (by norm_num) hθ m y hy
    (by linarith) w hw⟩

end TukeyMedianBreakdown

/-! ### 3. Private Non-Vacuity and Sharpness Checks -/

section Witnesses

private theorem stdGaussian_depth_nonvacuity_witness :
    let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    IsProbabilityMeasure μ ∧
      Statistics.LauritzenHSICTukey.IsCentrallySymmetricMeasure μ 0 ∧ MemLp id 2 μ ∧
      (TauCeti.covMatrix μ).PosDef ∧ μ.halfspaceDepth 0 = 1 / 2 ∧
      Statistics.LauritzenHSICTukey.momentMahalanobisDepth μ 0 = 1 ∧
      Statistics.LauritzenHSICTukey.momentMahalanobisDepth μ
        (EuclideanSpace.single 0 (1 : ℝ)) = 1 / 2 := by
  set μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hmem : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_id μ 2 (by simp)
  have hcov : TauCeti.covMatrix μ = 1 := by
    ext i j
    rw [TauCeti.covMatrix_apply]
    have hbil := ProbabilityTheory.covarianceBilin_apply_eq_cov hmem
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [ProbabilityTheory.covarianceBilin_stdGaussian, innerSL_apply_apply] at hbil
    simpa [Matrix.one_apply, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]
      using hbil.symm
  have hmean : ∫ y, y ∂μ = 0 := ProbabilityTheory.integral_id_stdGaussian
  refine ⟨inferInstance, Statistics.LauritzenHSICTukey.isCentrallySymmetricMeasure_stdGaussian_zero,
    hmem, by rw [hcov]; exact Matrix.PosDef.one,
    Measure.halfspaceDepth_stdGaussian_fin_two_zero,
    by rw [Statistics.LauritzenHSICTukey.momentMahalanobisDepth_apply, hmean,
      Statistics.LauritzenHSICTukey.mahalanobisDepth_self], ?_⟩
  rw [Statistics.LauritzenHSICTukey.momentMahalanobisDepth_apply, hmean, hcov,
    Statistics.LauritzenHSICTukey.mahalanobisDepth_apply, ProbabilityTheory.mahalanobisSq_one,
    sub_zero, show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp]
  norm_num

private theorem symmetric_diamond_and_sampleMean_contrast_witness :
    (∃ x : Fin 4 → EuclideanSpace ℝ (Fin 2),
      let μ := (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
      Statistics.LauritzenHSICTukey.IsCentrallySymmetricMeasure μ 0 ∧
        (1 : ℝ) / 2 ≤ μ.halfspaceDepth 0 ∧
        (1 : ℝ) / 4 ≤ ProbabilityTheory.estimatorBreakdownPoint tukeyMedian x) ∧
      (∀ (x₁ : Fin 4 → ℝ) (x : Fin 4 → EuclideanSpace ℝ (Fin 1)),
        ProbabilityTheory.estimatorBreakdownPoint
          (fun Y : Fin 4 → ℝ ↦ (∑ i : Fin 4, Y i) / 4) x₁ <
          ProbabilityTheory.estimatorBreakdownPoint tukeyMedian x) := by
  refine ⟨?_, fun x₁ x ↦ ?_⟩
  · let x : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1),
        EuclideanSpace.single 1 1, EuclideanSpace.single 1 (-1)]
    have hsym : Statistics.LauritzenHSICTukey.IsCentrallySymmetricMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure 0 := by
      rw [Statistics.LauritzenHSICTukey.isCentrallySymmetricMeasure_iff,
        ← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype
          (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 • 0 - y) x]
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
      rw [show ((fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 • 0 - y) ∘ x) = x ∘ σ by
        ext k i; fin_cases k <;> fin_cases i <;> simp [x, σ, Equiv.swap_apply_def]]
      exact congrArg ProbabilityMeasure.toMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ x)
    have hbd := (tukeyMedian_breakdownPoint_atLeastOneThird x).1
    rw [show (1 : ℝ) / ((Fintype.card (Fin 2) : ℝ) + 2) = 1 / 4 by
      norm_num [Fintype.card_fin]] at hbd
    exact ⟨x, hsym,
      Statistics.LauritzenHSICTukey.half_le_halfspaceDepth_of_centrallySymmetric hsym, hbd⟩
  · have hmean : ProbabilityTheory.estimatorBreakdownPoint
        (fun Y : Fin 4 → ℝ ↦ (∑ i : Fin 4, Y i) / 4) x₁ = 1 / 4 := by
      simpa using (ProbabilityTheory.estimatorBreakdownPoint_sampleMean (n := 4)
        (by norm_num) x₁).2.2
    linarith [(tukeyMedian_breakdownPoint_atLeastOneThird x).2.1 (Fintype.card_fin 1)]

end Witnesses

end PaperLib.Statistics.Depth
