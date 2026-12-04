/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.TravelingSalesman
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Multiscale Covering-Number Chaining and Space-Filling Folding

This module establishes dyadic multiscale covering-number integral upper bounds for
`Metric.metricMstWeight` and `Metric.metricTspWeight` on finite pseudometric spaces and constructs
bijective `1`-Lipschitz space-filling foldings from finite subsets of `[0, metricTspWeight T]`
onto finite metric spaces.

## Main declarations

- `Metric.integrableOn_coveringNumber_Icc_diam`,
  `Metric.integrableOn_coveringNumber_sub_one_Ioi`,
  `Metric.integral_coveringNumber_sub_one_Ioi_eq`
- `Metric.metricMstWeight_le_eight_mul_integral_coveringNumber`,
  `Metric.metricTspWeight_le_sixteen_mul_integral_coveringNumber`,
  `Metric.metricMstWeight_le_eight_mul_integral_Icc_diam`,
  `Metric.metricTspWeight_le_sixteen_mul_integral_Icc_diam`
- `Metric.exists_folding`
-/

public section

open scoped ENNReal NNReal

namespace Metric

/-! ### 1. Multiscale Covering-Number Chaining Bounds -/

section CoveringChaining

private lemma coveringNumber_univ_ne_top (T : Type*) [PseudoMetricSpace T] [Finite T]
    (ε : ℝ≥0) : coveringNumber ε (Set.univ : Set T) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr Set.finite_univ)
    (coveringNumber_le_encard_self _)

private lemma antitone_coveringNumber_toNat (T : Type*) [PseudoMetricSpace T] [Finite T] :
    Antitone (fun x : ℝ ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ)) := by
  intro x y hxy; dsimp only
  exact_mod_cast ENat.toNat_le_toNat (coveringNumber_anti (Real.toNNReal_mono hxy))
    (coveringNumber_univ_ne_top T x.toNNReal)

private lemma coveringNumber_toNat_eq_one_of_diam_le (T : Type*) [PseudoMetricSpace T]
    [Finite T] [Nonempty T] {x : ℝ} (hx : diam (Set.univ : Set T) ≤ x) :
    (coveringNumber x.toNNReal (Set.univ : Set T)).toNat = 1 := by
  have hed : ediam (Set.univ : Set T) ≤ (x.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal Set.finite_univ.isBounded.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal hx
  rw [coveringNumber_eq_one_of_ediam_le Set.univ_nonempty hed]; rfl

private lemma one_le_coveringNumber_toNat (T : Type*) [PseudoMetricSpace T] [Finite T]
    [Nonempty T] (ε : ℝ≥0) : 1 ≤ (coveringNumber ε (Set.univ : Set T)).toNat := by
  have hpos : 0 < coveringNumber ε (Set.univ : Set T) :=
    coveringNumber_pos_iff.mpr Set.univ_nonempty
  rw [← ENat.natCast_toNat (coveringNumber_univ_ne_top T ε)] at hpos; exact_mod_cast hpos

/-- The real-valued covering-number function `x ↦ (coveringNumber x.toNNReal univ).toNat` is
Lebesgue integrable on `Set.Icc 0 (Metric.diam (Set.univ : Set T))`. -/
theorem integrableOn_coveringNumber_Icc_diam (T : Type*) [PseudoMetricSpace T] [Finite T] :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ))
      (Set.Icc 0 (diam (Set.univ : Set T))) :=
  ((antitone_coveringNumber_toNat T).antitoneOn _).integrableOn_isCompact isCompact_Icc

/-- For every nonempty finite pseudometric space `T`, the shifted covering-number function
`x ↦ (coveringNumber x.toNNReal univ).toNat - 1` is Lebesgue integrable on `Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_coveringNumber_sub_one_Ioi (T : Type*) [PseudoMetricSpace T] [Finite T]
    [Nonempty T] :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1)
      (Set.Ioi (0 : ℝ)) := by
  let D := diam (Set.univ : Set T)
  have hanti : Antitone
      (fun x : ℝ ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1) :=
    fun _ _ hxy ↦ sub_le_sub_right (antitone_coveringNumber_toNat T hxy) 1
  have hIcc : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1)
      (Set.Icc 0 D) := (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hIoiD : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1)
      (Set.Ioi D) :=
    MeasureTheory.integrableOn_zero.congr_fun
      (fun _ hx ↦ by simp [coveringNumber_toNat_eq_one_of_diam_le T (Set.mem_Ioi.mp hx).le])
      measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (diam_nonneg (s := (Set.univ : Set T))),
    MeasureTheory.integrableOn_union]
  exact ⟨hIcc.mono_set Set.Ioc_subset_Icc_self, hIoiD⟩

/-- Exact relation between the improper covering-number integral over `(0, ∞)` and the compact
integral over `[0, diam univ]`. -/
theorem integral_coveringNumber_sub_one_Ioi_eq (T : Type*) [PseudoMetricSpace T] [Finite T]
    [Nonempty T] :
    (∫ x in Set.Ioi (0 : ℝ),
        (((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1)) =
      (∫ x in Set.Icc (0 : ℝ) (diam (Set.univ : Set T)),
        ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ)) -
      diam (Set.univ : Set T) := by
  let D := diam (Set.univ : Set T)
  let g : ℝ → ℝ := fun x ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ)
  let f : ℝ → ℝ := fun x ↦ g x - 1
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    integrableOn_coveringNumber_sub_one_Ioi T
  have hunion : Set.Ioc (0 : ℝ) D ∪ Set.Ioi D = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi diam_nonneg
  rw [← hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf_int.mono_set (hunion ▸ Set.subset_union_left))
    (hf_int.mono_set (hunion ▸ Set.subset_union_right))]
  have hzero : ∫ x in Set.Ioi D, f x = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      dsimp only [f, g]; rw [coveringNumber_toNat_eq_one_of_diam_le T (Set.mem_Ioi.mp hx).le]; ring
  rw [hzero, add_zero, ← MeasureTheory.integral_Icc_eq_integral_Ioc]; dsimp only [f]
  rw [MeasureTheory.integral_sub (integrableOn_coveringNumber_Icc_diam T)
      continuous_const.integrableOn_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le diam_nonneg,
    sub_zero]

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  linarith [Finset.sum_nonneg fun x (_ : x ∈ s₁ ∩ s₂) ↦ hf x]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    linarith [sum_union_le_of_nonneg (t a) (s.biUnion t) hf]

private lemma exists_nat_two_pow_inv_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ((2 : ℝ) ^ m)⁻¹ < δ := by
  let m : ℕ := Nat.ceil (1 / δ) + 1
  have h1δ : 1 / δ < (2 : ℝ) ^ m := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have h2 : (Nat.ceil (1 / δ) : ℝ) < (m : ℝ) := by dsimp only [m]; push_cast; linarith
    have h3 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  exact ⟨m, by rw [inv_eq_one_div, div_lt_iff₀ hpow_pos]; linarith [(div_lt_iff₀ hδ).mp h1δ]⟩

private lemma dyadic_level_integral_bound (T : Type*) [PseudoMetricSpace T] [Finite T]
    [Nonempty T] (j : ℤ)
    (hj2 : 2 ≤ (coveringNumber ((2 : ℝ≥0) ^ (-j)) (Set.univ : Set T)).toNat) :
    ((coveringNumber ((2 : ℝ≥0) ^ (-j)) (Set.univ : Set T)).toNat : ℝ) *
        (((2 : ℝ≥0) ^ (-(j - 1)) : ℝ≥0) : ℝ) ≤
      8 * ∫ x in Set.Ioc ((((2 : ℝ≥0) ^ (-(j + 1)) : ℝ≥0) : ℝ))
          ((((2 : ℝ≥0) ^ (-j) : ℝ≥0) : ℝ)),
        (((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1) := by
  let ε : ℤ → ℝ≥0 := fun k ↦ (2 : ℝ≥0) ^ (-k)
  have hε_coe : ∀ k : ℤ, ((ε k : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-k) := fun k ↦ NNReal.coe_zpow 2 (-k)
  have hε_pos : ∀ k : ℤ, 0 < ((ε k : ℝ≥0) : ℝ) := fun k ↦ by rw [hε_coe]; positivity
  let f : ℝ → ℝ := fun x ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1
  let N_j : ℝ := ((coveringNumber (ε j) (Set.univ : Set T)).toNat : ℝ)
  have hj2_real : (2 : ℝ) ≤ N_j := by dsimp only [N_j]; exact_mod_cast hj2
  have hrad_eq : (ε (j - 1) : ℝ) = 4 * ((ε j : ℝ) - (ε (j + 1) : ℝ)) := by
    have hr1 : (ε (j - 1) : ℝ) = 2 * (ε j : ℝ) := by
      rw [hε_coe (j - 1), hε_coe j, show -(j - 1) = -j + 1 by omega,
        zpow_add_one₀ (by norm_num)]; ring
    have hr2 : (ε j : ℝ) = 2 * (ε (j + 1) : ℝ) := by
      rw [hε_coe j, hε_coe (j + 1), show -j = -(j + 1) + 1 by omega,
        zpow_add_one₀ (by norm_num)]; ring
    linarith
  have hε_le_j : (ε (j + 1) : ℝ) ≤ (ε j : ℝ) := by
    rw [hε_coe, hε_coe]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hI_sub : Set.Ioc (ε (j + 1) : ℝ) (ε j : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun _ hx ↦
    Set.mem_Ioi.mpr ((hε_pos (j + 1)).trans hx.1)
  have hconst_int :
      ((ε j : ℝ) - (ε (j + 1) : ℝ)) * (N_j - 1) ≤
        ∫ x in Set.Ioc (ε (j + 1) : ℝ) (ε j : ℝ), f x := by
    have hc_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ N_j - 1)
        (Set.Ioc (ε (j + 1) : ℝ) (ε j : ℝ)) := continuous_const.integrableOn_Ioc
    have hmono := MeasureTheory.setIntegral_mono_on hc_int
      ((integrableOn_coveringNumber_sub_one_Ioi T).mono_set hI_sub)
      measurableSet_Ioc fun x hx ↦ by
        dsimp only [N_j, f]
        have hto_le : x.toNNReal ≤ ε j := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal x ((hε_pos (j + 1)).trans hx.1).le]
          exact hx.2
        have hle_real : ((coveringNumber (ε j) (Set.univ : Set T)).toNat : ℝ) ≤
            ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) := by
          exact_mod_cast ENat.toNat_le_toNat (coveringNumber_anti hto_le)
            (coveringNumber_univ_ne_top T x.toNNReal)
        linarith
    rwa [MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hε_le_j] at hmono
  calc N_j * (ε (j - 1) : ℝ)
      ≤ (2 * (N_j - 1)) * (4 * ((ε j : ℝ) - (ε (j + 1) : ℝ))) :=
        mul_le_mul (by linarith) hrad_eq.le (by positivity) (by linarith)
    _ = 8 * (((ε j : ℝ) - (ε (j + 1) : ℝ)) * (N_j - 1)) := by ring
    _ ≤ 8 * ∫ x in Set.Ioc (ε (j + 1) : ℝ) (ε j : ℝ), f x :=
        mul_le_mul_of_nonneg_left hconst_int (by norm_num)

private lemma exists_dyadic_chaining_scales (T : Type*) [PseudoMetricSpace T] [Finite T]
    [Nonempty T] (hDpos : 0 < diam (Set.univ : Set T)) :
    ∃ j₀ j₁ : ℤ, j₀ + 1 ≤ j₁ ∧
      (coveringNumber ((2 : ℝ≥0) ^ (-j₀)) (Set.univ : Set T)).toNat = 1 ∧
      (∀ j : ℤ, j₀ + 1 ≤ j →
        2 ≤ (coveringNumber ((2 : ℝ≥0) ^ (-j)) (Set.univ : Set T)).toNat) ∧
      (∀ t : T, ∃ y ∈ minimalCover ((2 : ℝ≥0) ^ (-j₁)) (Set.univ : Set T), dist t y = 0) := by
  have : Fintype T := Fintype.ofFinite T
  classical
  let D : ℝ := diam (Set.univ : Set T)
  let ε : ℤ → ℝ≥0 := fun j ↦ (2 : ℝ≥0) ^ (-j)
  have hε_coe : ∀ j : ℤ, ((ε j : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-j) := fun j ↦ NNReal.coe_zpow 2 (-j)
  let cNum : ℤ → ℕ := fun j ↦ (coveringNumber (ε j) (Set.univ : Set T)).toNat
  have hc_mono : Monotone cNum := fun i j hij ↦ by
    have hε_anti : ε j ≤ ε i := by
      rw [← NNReal.coe_le_coe, hε_coe, hε_coe]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact ENat.toNat_le_toNat (coveringNumber_anti hε_anti) (coveringNumber_univ_ne_top T (ε j))
  have hcov : ∀ j : ℤ, ∀ x : T, ∃ y ∈ minimalCover (ε j) (Set.univ : Set T),
      dist x y ≤ (ε j : ℝ) := fun j x ↦ by
    obtain ⟨y, hyN, hxy⟩ := Set.mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
      (isCover_minimalCover (coveringNumber_univ_ne_top T (ε j))) (Set.mem_univ x))
    exact ⟨y, hyN, mem_closedBall.mp hxy⟩
  let m₀ : ℕ := Nat.ceil D
  let j_low : ℤ := -(m₀ : ℤ)
  have hj_low_one : cNum j_low = 1 := by
    have hD_le : D ≤ (ε j_low : ℝ) := by
      have hm₀ : D ≤ (m₀ : ℝ) := Nat.le_ceil D
      have hpow : (m₀ : ℝ) ≤ (2 : ℝ) ^ m₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := m₀)).le
      have hε_eq : ((ε j_low : ℝ≥0) : ℝ) = (2 : ℝ) ^ m₀ := by rw [hε_coe, neg_neg, zpow_natCast]
      linarith
    simpa [cNum, Real.toNNReal_coe] using coveringNumber_toNat_eq_one_of_diam_le T hD_le
  obtain ⟨m₁, hm₁_lt⟩ := exists_nat_two_pow_inv_lt (half_pos hDpos)
  have hm₁_two : 2 ≤ cNum (m₁ : ℤ) := by
    have h1 : 1 ≤ cNum (m₁ : ℤ) := one_le_coveringNumber_toNat T _
    by_contra hlt
    have henc : (minimalCover (ε (m₁ : ℤ)) (Set.univ : Set T)).encard = 1 := by
      rw [encard_minimalCover (coveringNumber_univ_ne_top T _),
        ← ENat.natCast_toNat (coveringNumber_univ_ne_top T _)]
      exact_mod_cast (by omega : cNum (m₁ : ℤ) = 1)
    obtain ⟨c, hc⟩ := Set.encard_eq_one.mp henc
    have hD_le : D ≤ 2 * (ε (m₁ : ℤ) : ℝ) := by
      refine diam_le_of_forall_dist_le (by rw [hε_coe]; positivity) fun x _ y _ ↦ ?_
      obtain ⟨yx, hyx_mem, hdx⟩ := hcov (m₁ : ℤ) x
      obtain ⟨yy, hyy_mem, hdy⟩ := hcov (m₁ : ℤ) y
      rw [hc, Set.mem_singleton_iff] at hyx_mem hyy_mem
      rw [hyx_mem] at hdx; rw [hyy_mem] at hdy
      calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
        _ ≤ (ε (m₁ : ℤ) : ℝ) + (ε (m₁ : ℤ) : ℝ) := add_le_add hdx (dist_comm c y ▸ hdy)
        _ = 2 * (ε (m₁ : ℤ) : ℝ) := by ring
    have hε_eq : ((ε (m₁ : ℤ) : ℝ≥0) : ℝ) = ((2 : ℝ) ^ m₁)⁻¹ := by
      rw [hε_coe, zpow_neg, zpow_natCast]
    linarith
  let S₀ : Finset ℤ := (Finset.Icc j_low (m₁ : ℤ)).filter (fun j ↦ cNum j = 1)
  have hS₀_ne : S₀.Nonempty :=
    ⟨j_low, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hj_low_one⟩⟩
  let j₀ : ℤ := S₀.max' hS₀_ne
  have hj₀_mem : j₀ ∈ S₀ := S₀.max'_mem hS₀_ne
  have hj₀_one : cNum j₀ = 1 := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_low : j_low ≤ j₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1).1
  have hj_two : ∀ j : ℤ, j₀ + 1 ≤ j → 2 ≤ cNum j := fun j hj ↦ by
    by_cases hjm₁ : j ≤ (m₁ : ℤ)
    · have h1 : 1 ≤ cNum j := one_le_coveringNumber_toNat T _
      by_contra hlt
      have hj_le := S₀.le_max' j
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjm₁⟩, by omega⟩)
      omega
    · exact hm₁_two.trans (hc_mono (by omega))
  let posPairs : Finset (T × T) := Finset.univ.filter (fun p ↦ 0 < dist p.1 p.2)
  have hpos_ne : posPairs.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ x y : T, dist x y ≤ 0 := fun x y ↦ by
      by_contra hgt; push Not at hgt
      exact Finset.notMem_empty (x, y) (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    linarith [diam_le_of_forall_dist_le (s := (Set.univ : Set T)) le_rfl fun x _ y _ ↦ hall0 x y]
  let δ_min : ℝ := posPairs.inf' hpos_ne (fun p ↦ dist p.1 p.2)
  have hδ_pos : 0 < δ_min :=
    (Finset.lt_inf'_iff hpos_ne).mpr fun _ hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨m₂, hm₂_lt⟩ := exists_nat_two_pow_inv_lt hδ_pos
  let j₁ : ℤ := max (j₀ + 1) (m₂ : ℤ)
  refine ⟨j₀, j₁, le_max_left _ _, hj₀_one, hj_two, fun t ↦ ?_⟩
  have hε_j₁_lt : (ε j₁ : ℝ) < δ_min := by
    have hε_le : (ε j₁ : ℝ) ≤ ((2 : ℝ) ^ m₂)⁻¹ := by
      rw [hε_coe, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (le_max_right _ _))
    exact hε_le.trans_lt hm₂_lt
  obtain ⟨y, hy, hd⟩ := hcov j₁ t
  refine ⟨y, hy, ?_⟩; by_contra hne
  have hgt : 0 < dist t y := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  exact not_le_of_gt (hd.trans_lt hε_j₁_lt)
    (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (t, y), hgt⟩))

/-- **Multiscale Covering-Number Integral Bound for Metric MST**: for every nonempty finite
pseudometric space `T`, `Metric.metricMstWeight T` is at most
`8 * ∫ x in Set.Ioi 0, ((coveringNumber x.toNNReal univ).toNat - 1)`. -/
theorem metricMstWeight_le_eight_mul_integral_coveringNumber (T : Type*) [PseudoMetricSpace T]
    [Fintype T] [Nonempty T] :
    metricMstWeight T ≤
      8 * ∫ x in Set.Ioi (0 : ℝ),
        (((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1) := by
  classical
  let f : ℝ → ℝ := fun x ↦ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    have h1 : (1 : ℝ) ≤ ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) := by
      exact_mod_cast one_le_coveringNumber_toNat T x.toNNReal
    linarith
  rcases eq_or_lt_of_le (diam_nonneg (s := (Set.univ : Set T))) with hD0 | hDpos
  · have hdist0 : ∀ x y : T, dist x y = 0 := fun x y ↦
      le_antisymm ((dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ x)
        (Set.mem_univ y)).trans_eq hD0.symm) dist_nonneg
    have hmst0 : metricMstWeight T = 0 := by
      rw [metricMstWeight_eq_connectedMstWeight]
      obtain ⟨S, hS⟩ := SimpleGraph.exists_spanningTree_weight_eq_connectedMstWeight
        (G := (⊤ : SimpleGraph T)) SimpleGraph.connected_top dist
      rw [← hS, SimpleGraph.SpanningTree.weight_def]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [SimpleGraph.sym2Weight_def, hdist0]
    rw [hmst0]; exact mul_nonneg (by norm_num)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nonneg x)
  · obtain ⟨j₀, j₁, hj₀_lt_j₁, hj₀_one_cov, hj_two_cov, hleaf_raw⟩ :=
      exists_dyadic_chaining_scales T hDpos
    let ε : ℤ → ℝ≥0 := fun j ↦ (2 : ℝ≥0) ^ (-j)
    have hε_coe : ∀ j : ℤ, ((ε j : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-j) := fun j ↦ NNReal.coe_zpow 2 (-j)
    have hε_pos : ∀ j : ℤ, 0 < ((ε j : ℝ≥0) : ℝ) := fun j ↦ by rw [hε_coe]; positivity
    let N_fin : ℤ → Finset T := fun j ↦
      (Set.toFinite (minimalCover (ε j) (Set.univ : Set T))).toFinset
    have hN_cov : ∀ j : ℤ, ∀ x : T, ∃ y ∈ N_fin j, dist x y ≤ (ε j : ℝ) := fun j x ↦ by
      obtain ⟨y, hyN, hxy⟩ := Set.mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
        (isCover_minimalCover (coveringNumber_univ_ne_top T (ε j))) (Set.mem_univ x))
      exact ⟨y, (Set.Finite.mem_toFinset _).mpr hyN, mem_closedBall.mp hxy⟩
    have hN_card : ∀ j : ℤ, (N_fin j).card = (coveringNumber (ε j) (Set.univ : Set T)).toNat :=
      fun j ↦ by
        have henc := encard_minimalCover (coveringNumber_univ_ne_top T (ε j))
        have hfin_enc : ((N_fin j).card : ℕ∞) = (minimalCover (ε j) (Set.univ : Set T)).encard := by
          rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        rw [← hfin_enc] at henc; simpa using congrArg ENat.toNat henc
    have hj₀_one : (N_fin j₀).card = 1 := (hN_card j₀).trans hj₀_one_cov
    have hleaf_zero : ∀ t : T, ∃ y ∈ N_fin j₁, dist t y = 0 := fun t ↦
      let ⟨y, hy, hd⟩ := hleaf_raw t; ⟨y, (Set.Finite.mem_toFinset _).mpr hy, hd⟩
    choose π hπ_mem hπ_dist using hN_cov
    choose π_leaf hπ_leaf_mem hπ_leaf_dist using hleaf_zero
    let E_level : ℤ → Finset (Sym2 T) := fun j ↦ (N_fin j).image (fun x ↦ s(x, π (j - 1) x))
    let E_zero : Finset (Sym2 T) := Finset.univ.image (fun t ↦ s(t, π_leaf t))
    let E_all : Finset (Sym2 T) := (Finset.Icc (j₀ + 1) j₁).biUnion E_level ∪ E_zero
    let H : SimpleGraph T := SimpleGraph.fromEdgeSet (E_all : Set (Sym2 T))
    have hreach_of_mem : ∀ {a b : T}, s(a, b) ∈ E_all → H.Reachable a b := fun {a b} hab ↦ by
      by_cases heq : a = b
      · subst heq; exact SimpleGraph.Reachable.rfl
      · have hadj : H.Adj a b := by
          dsimp only [H]; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hab, heq⟩
        exact hadj.reachable
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hj₀_one
    have hreach_level : ∀ k : ℕ, (j₀ + (k : ℤ)) ≤ j₁ →
        ∀ x ∈ N_fin (j₀ + (k : ℤ)), H.Reachable r₀ x := by
      intro k; induction k with
      | zero =>
        intro _ x hx; simp only [Nat.cast_zero, add_zero, hr₀, Finset.mem_singleton] at hx
        exact hx ▸ SimpleGraph.Reachable.rfl
      | succ k ih =>
        intro hk x hx
        let j : ℤ := j₀ + ((k + 1 : ℕ) : ℤ)
        have hedge : s(x, π (j - 1) x) ∈ E_all := Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hk⟩,
            Finset.mem_image_of_mem _ hx⟩)
        have hjm1 : j - 1 = j₀ + (k : ℤ) := by omega
        exact (ih (by omega) _ (hjm1 ▸ hπ_mem (j - 1) x)).trans (hreach_of_mem hedge).symm
    have hreach_j₁ : ∀ y ∈ N_fin j₁, H.Reachable r₀ y := by
      let K : ℕ := (j₁ - j₀).toNat
      have hK : j₀ + (K : ℤ) = j₁ := by omega
      simpa [hK] using hreach_level K (by omega)
    have hH_conn : H.Connected := SimpleGraph.Connected.mk fun u v ↦
      ((hreach_j₁ _ (hπ_leaf_mem u)).trans
        (hreach_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ u)))).symm).symm.trans
      ((hreach_j₁ _ (hπ_leaf_mem v)).trans
        (hreach_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))).symm)
    have hsym_nn : ∀ e : Sym2 T, 0 ≤ SimpleGraph.sym2Weight dist e := fun _ ↦ dist_nonneg
    have hmst_le_H : metricMstWeight T ≤ ∑ e ∈ E_all, SimpleGraph.sym2Weight dist e := by
      rw [metricMstWeight_eq_connectedMstWeight]
      refine (SimpleGraph.connectedMstWeight_le_sum_of_connected_le
        SimpleGraph.connected_top le_top hH_conn (fun _ _ _ ↦ dist_nonneg)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ hsym_nn e)
      rw [Set.Finite.mem_toFinset, SimpleGraph.edgeSet_fromEdgeSet] at he; exact he.1
    have hE_zero_sum : ∑ e ∈ E_zero, SimpleGraph.sym2Weight dist e = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
        rw [SimpleGraph.sym2Weight_mk_of_symm dist_comm, hπ_leaf_dist t]
    have hE_all_le : ∑ e ∈ E_all, SimpleGraph.sym2Weight dist e ≤
        ∑ j ∈ Finset.Icc (j₀ + 1) j₁, ((N_fin j).card : ℝ) * (ε (j - 1) : ℝ) := by
      have hunion_le := sum_union_le_of_nonneg
        ((Finset.Icc (j₀ + 1) j₁).biUnion E_level) E_zero hsym_nn
      rw [hE_zero_sum, add_zero] at hunion_le
      refine hunion_le.trans ((sum_biUnion_le_of_nonneg _ _ hsym_nn).trans
        (Finset.sum_le_sum fun j _ ↦ ?_))
      calc ∑ e ∈ E_level j, SimpleGraph.sym2Weight dist e
          ≤ ∑ x ∈ N_fin j, SimpleGraph.sym2Weight dist s(x, π (j - 1) x) :=
            Finset.sum_image_le_of_nonneg fun _ _ ↦ hsym_nn _
        _ = ∑ x ∈ N_fin j, dist x (π (j - 1) x) :=
            Finset.sum_congr rfl fun x _ ↦ SimpleGraph.sym2Weight_mk_of_symm dist_comm x _
        _ ≤ ∑ _x ∈ N_fin j, (ε (j - 1) : ℝ) := Finset.sum_le_sum fun x _ ↦ hπ_dist (j - 1) x
        _ = ((N_fin j).card : ℝ) * (ε (j - 1) : ℝ) := by simp
    have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
      integrableOn_coveringNumber_sub_one_Ioi T
    let I_j : ℤ → Set ℝ := fun j ↦ Set.Ioc (ε (j + 1) : ℝ) (ε j : ℝ)
    have hI_sub : ∀ j : ℤ, I_j j ⊆ Set.Ioi (0 : ℝ) := fun j _ hx ↦
      Set.mem_Ioi.mpr ((hε_pos (j + 1)).trans hx.1)
    have hlevel_int : ∀ j ∈ Finset.Icc (j₀ + 1) j₁,
        ((N_fin j).card : ℝ) * (ε (j - 1) : ℝ) ≤ 8 * ∫ x in I_j j, f x := fun j hj ↦ by
      rw [hN_card j]
      exact dyadic_level_integral_bound T j (hj_two_cov j (Finset.mem_Icc.mp hj).1)
    have hdisj : Set.Pairwise (Finset.Icc (j₀ + 1) j₁ : Set ℤ) (Function.onFun Disjoint I_j) := by
      intro i _ j _ hij; refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hle : (ε j : ℝ) ≤ (ε (i + 1) : ℝ) := by
          rw [hε_coe, hε_coe]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [hxi.1, hxj.2]
      · exact hij rfl
      · have hle : (ε i : ℝ) ≤ (ε (j + 1) : ℝ) := by
          rw [hε_coe, hε_coe]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [hxj.1, hxi.2]
    have hsum_int :
        ∑ j ∈ Finset.Icc (j₀ + 1) j₁, ∫ x in I_j j, f x ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
      rw [← MeasureTheory.integral_biUnion_finset (Finset.Icc (j₀ + 1) j₁)
        (fun _ _ ↦ measurableSet_Ioc) hdisj (fun j _ ↦ hf_int.mono_set (hI_sub j))]
      refine MeasureTheory.setIntegral_mono_set hf_int
        (Filter.Eventually.of_forall fun x ↦ hf_nonneg x)
        (Filter.Eventually.of_forall fun x hx ↦ ?_)
      obtain ⟨j, _, hjx⟩ := Set.mem_iUnion₂.mp hx; exact hI_sub j hjx
    calc metricMstWeight T ≤ ∑ e ∈ E_all, SimpleGraph.sym2Weight dist e := hmst_le_H
      _ ≤ ∑ j ∈ Finset.Icc (j₀ + 1) j₁, ((N_fin j).card : ℝ) * (ε (j - 1) : ℝ) := hE_all_le
      _ ≤ ∑ j ∈ Finset.Icc (j₀ + 1) j₁, 8 * ∫ x in I_j j, f x := Finset.sum_le_sum hlevel_int
      _ = 8 * ∑ j ∈ Finset.Icc (j₀ + 1) j₁, ∫ x in I_j j, f x := (Finset.mul_sum ..).symm
      _ ≤ 8 * ∫ x in Set.Ioi (0 : ℝ), f x := mul_le_mul_of_nonneg_left hsum_int (by norm_num)

/-- **Multiscale Covering-Number Integral Bound for Metric TSP**: for every nonempty finite
pseudometric space `T`, `Metric.metricTspWeight T` is at most
`16 * ∫ x in Set.Ioi 0, ((coveringNumber x.toNNReal univ).toNat - 1)`. -/
theorem metricTspWeight_le_sixteen_mul_integral_coveringNumber (T : Type*) [PseudoMetricSpace T]
    [Finite T] [Nonempty T] :
    metricTspWeight T ≤ 16 * ∫ x in Set.Ioi (0 : ℝ),
      (((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) - 1) := by
  have : Fintype T := Fintype.ofFinite T
  linarith [metricTspWeight_le_two_mul_metricMstWeight T,
    metricMstWeight_le_eight_mul_integral_coveringNumber T]

/-- Compact-interval covering-number bound for `Metric.metricMstWeight` up to `diam univ`. -/
theorem metricMstWeight_le_eight_mul_integral_Icc_diam (T : Type*) [PseudoMetricSpace T]
    [Fintype T] :
    metricMstWeight T ≤ 8 * ∫ x in Set.Icc (0 : ℝ) (diam (Set.univ : Set T)),
      ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) := by
  rcases isEmpty_or_nonempty T with _ | _
  · rw [metricMstWeight_of_isEmpty]
    exact mul_nonneg (by norm_num)
      (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Nat.cast_nonneg _)
  · have h1 := metricMstWeight_le_eight_mul_integral_coveringNumber T
    rw [integral_coveringNumber_sub_one_Ioi_eq T] at h1
    linarith [diam_nonneg (s := (Set.univ : Set T))]

/-- **Compact-Interval Covering-Number Integral Bound for Metric TSP**: for every finite
pseudometric space `T`, `Metric.metricTspWeight T` is at most
`16 * ∫ x in Set.Icc 0 (diam univ), (coveringNumber x.toNNReal univ).toNat`. -/
theorem metricTspWeight_le_sixteen_mul_integral_Icc_diam (T : Type*) [PseudoMetricSpace T]
    [Finite T] :
    metricTspWeight T ≤ 16 * ∫ x in Set.Icc (0 : ℝ) (diam (Set.univ : Set T)),
      ((coveringNumber x.toNNReal (Set.univ : Set T)).toNat : ℝ) := by
  have : Fintype T := Fintype.ofFinite T
  linarith [metricTspWeight_le_two_mul_metricMstWeight T,
    metricMstWeight_le_eight_mul_integral_Icc_diam T]

end CoveringChaining

/-! ### 2. One-Lipschitz Space-Filling Folding of Finite Metric Spaces -/

section SpaceFillingFolding

/-- **Space-Filling Folding**: every finite metric space `T` admits a finite subset
`Ω ⊆ Set.Icc 0 (Metric.metricTspWeight T)` and a `1`-Lipschitz bijection `F : Ω ≃ T`. -/
theorem exists_folding (T : Type*) [MetricSpace T] [Finite T] :
    ∃ (Ω : Finset ℝ) (F : Ω ≃ T),
      (Ω : Set ℝ) ⊆ Set.Icc 0 (metricTspWeight T) ∧ LipschitzWith 1 (fun x : Ω ↦ F x) := by
  have : Fintype T := Fintype.ofFinite T
  rcases hcard : Fintype.card T with _ | m
  · have : IsEmpty T := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨∅, Equiv.equivOfIsEmpty _ _, by simp,
      LipschitzWith.of_dist_le_mul fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
  · let e₀ : Fin (m + 1) ≃ T := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨σ, hσ⟩ := ProbabilityTheory.exists_perm_euclideanTourLength_eq e₀
    have htsp : ProbabilityTheory.cycleTourLength e₀ σ = metricTspWeight T :=
      hσ.trans (metricTspWeight_eq_euclideanTourLength e₀).symm
    let z : Fin (m + 1) ≃ T := σ.trans e₀
    let step : ℕ → ℝ := fun j ↦
      if hj : j < m then dist (z ⟨j, Nat.lt_succ_of_lt hj⟩) (z ⟨j + 1, Nat.succ_lt_succ hj⟩) else 0
    have hstep_pos : ∀ {j : ℕ}, j < m → 0 < step j := fun {j} hj ↦ by
      dsimp only [step]; split_ifs; refine dist_pos.mpr fun heq ↦ ?_
      have hinj : j = j + 1 := congrArg Fin.val (z.injective heq); omega
    have hstep_nonneg : ∀ j : ℕ, 0 ≤ step j := fun j ↦
      if hj : j < m then (hstep_pos hj).le else by simp [step, hj]
    let x : Fin (m + 1) → ℝ := fun k ↦ ∑ j ∈ Finset.range k.1, step j
    have hx_strict : StrictMono x := fun a b hab ↦ by
      have hlt : a.1 < b.1 := hab
      have hsplit := Finset.sum_range_add_sum_Ico step hlt.le
      have ha_pos : 0 < step a.1 := hstep_pos (by omega)
      have hmem : a.1 ∈ Finset.Ico a.1 b.1 := Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
      have hico_pos : 0 < ∑ j ∈ Finset.Ico a.1 b.1, step j := by
        rw [← Finset.add_sum_erase _ _ hmem]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ (Finset.Ico a.1 b.1).erase a.1) ↦ hstep_nonneg j]
      dsimp only [x]; linarith
    have hx_dist : ∀ a b : Fin (m + 1), dist (z a) (z b) ≤ dist (x a) (x b) := by
      have hle_case : ∀ {a b : ℕ} (hb : b < m + 1) (hab : a ≤ b),
          dist (z ⟨a, Nat.lt_of_le_of_lt hab hb⟩) (z ⟨b, hb⟩) ≤ ∑ j ∈ Finset.Ico a b, step j := by
        intro a b hb hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ih =>
          have hbd : a + d < m := by omega
          have hstep_eq : step (a + d) = dist (z ⟨a + d, by omega⟩) (z ⟨a + d + 1, hb⟩) := by
            dsimp only [step]; split_ifs; rfl
          calc dist (z ⟨a, by omega⟩) (z ⟨a + (d + 1), hb⟩)
              ≤ dist (z ⟨a, by omega⟩) (z ⟨a + d, by omega⟩) +
                  dist (z ⟨a + d, by omega⟩) (z ⟨a + (d + 1), hb⟩) := dist_triangle ..
            _ ≤ ∑ j ∈ Finset.Ico a (a + d), step j + step (a + d) := by
                  rw [hstep_eq]; exact add_le_add (ih (by omega) (Nat.le_add_right a d)) le_rfl
            _ = ∑ j ∈ Finset.Ico a (a + (d + 1)), step j := by
                  rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
      intro a b; rcases le_total a.1 b.1 with hab | hba
      · have hsplit := Finset.sum_range_add_sum_Ico step hab
        have hdiff : ∑ j ∈ Finset.Ico a.1 b.1, step j = x b - x a := by dsimp only [x]; linarith
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hx_strict.monotone hab)), neg_sub, ← hdiff]
        exact hle_case b.2 hab
      · have hsplit := Finset.sum_range_add_sum_Ico step hba
        have hdiff : ∑ j ∈ Finset.Ico b.1 a.1, step j = x a - x b := by dsimp only [x]; linarith
        rw [dist_comm (z a) (z b), Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hx_strict.monotone hba)), ← hdiff]
        exact hle_case a.2 hba
    have hx_max_le : x ⟨m, Nat.lt_succ_self m⟩ ≤ metricTspWeight T := by
      rcases m with _ | m'
      · simp [x, metricTspWeight_nonneg T]
      · rw [← htsp, ProbabilityTheory.cycleTourLength_def]
        let cycTerm : ℕ → ℝ := fun j ↦
          dist (e₀ (σ ⟨j % (m' + 2), Nat.mod_lt _ (by omega)⟩))
            (e₀ (σ ⟨(j + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩))
        have hcyc_sum : ∑ i : Fin (m' + 2),
              dist (e₀ (σ i)) (e₀ (σ ⟨(i.1 + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩)) =
            ∑ j ∈ Finset.range (m' + 2), cycTerm j := by
          rw [← Fin.sum_univ_eq_sum_range cycTerm (m' + 2)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [cycTerm]; congr 3; ext; exact (Nat.mod_eq_of_lt i.2).symm
        rw [hcyc_sum, Finset.sum_range_succ]; dsimp only [x]
        have hle_sum : ∑ j ∈ Finset.range (m' + 1), step j ≤
            ∑ j ∈ Finset.range (m' + 1), cycTerm j := Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_range] at hj; dsimp only [step, cycTerm, z, Equiv.trans_apply]; split_ifs
          simp [Nat.mod_eq_of_lt (by omega : j < m' + 2),
            Nat.mod_eq_of_lt (by omega : j + 1 < m' + 2)]
        have hnn_last : 0 ≤ cycTerm (m' + 1) := dist_nonneg
        linarith
    let Ω : Finset ℝ := Finset.univ.map ⟨x, hx_strict.injective⟩
    let xΩ : Fin (m + 1) → Ω := fun k ↦ ⟨x k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
    let e_x : Fin (m + 1) ≃ Ω := Equiv.ofBijective xΩ
      ⟨fun _ _ h ↦ hx_strict.injective (congrArg Subtype.val h),
       fun ⟨_, hr⟩ ↦ let ⟨k, _, hk⟩ := Finset.mem_map.mp hr; ⟨k, Subtype.ext hk⟩⟩
    refine ⟨Ω, e_x.symm.trans z, fun r hr ↦ ?_, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hr; dsimp only [Function.Embedding.coeFn_mk]
      exact ⟨Finset.sum_nonneg fun j _ ↦ hstep_nonneg j,
        (hx_strict.monotone (Nat.le_of_lt_succ k.2)).trans hx_max_le⟩
    · rw [NNReal.coe_one, one_mul, Equiv.trans_apply, Equiv.trans_apply]
      have ha : x (e_x.symm a) = a.1 := congrArg Subtype.val (e_x.apply_symm_apply a)
      have hb : x (e_x.symm b) = b.1 := congrArg Subtype.val (e_x.apply_symm_apply b)
      have hdist : dist (x (e_x.symm a)) (x (e_x.symm b)) = dist a b := by
        rw [Subtype.dist_eq, ha, hb]
      exact hdist ▸ hx_dist (e_x.symm a) (e_x.symm b)

end SpaceFillingFolding

/-! ### 3. Explicit `[Nontrivial]` Metric Witness on the Two-Point Unit Space -/

section ChainingWitness

/-- The two-point subset `{0, 1} ⊂ ℝ`, serving as a concrete `[Nontrivial]` finite metric space of
unit diameter. -/
@[expose] noncomputable def unitPairFinset : Finset ℝ := {0, 1}

/-- Definitional expansion of `Metric.unitPairFinset`. -/
theorem unitPairFinset_def : unitPairFinset = {0, 1} := rfl

@[simp, grind =]
theorem mem_unitPairFinset_iff {x : ℝ} : x ∈ unitPairFinset ↔ x = 0 ∨ x = 1 := by
  simp [unitPairFinset]

@[simp, grind =]
theorem card_unitPairFinset : unitPairFinset.card = 2 := by simp [unitPairFinset]

/-- `Metric.unitPairFinset` is nonempty. -/
instance instNonemptyUnitPairFinset : Nonempty unitPairFinset := ⟨⟨0, by simp⟩⟩

/-- `Metric.unitPairFinset` is a `[Nontrivial]` finite metric space. -/
instance instNontrivialUnitPairFinset : Nontrivial unitPairFinset :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp⟩

private noncomputable def unitPairFun : Fin 2 → unitPairFinset
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨1, by simp⟩

private lemma bijective_unitPairFun : Function.Bijective unitPairFun := by
  refine ⟨fun i j h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [unitPairFun] at h ⊢
  · rcases mem_unitPairFinset_iff.mp hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private lemma dist_le_one_unitPairFinset (a b : unitPairFinset) : dist a b ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases mem_unitPairFinset_iff.mp a.2 with ha | ha <;>
    rcases mem_unitPairFinset_iff.mp b.2 with hb | hb <;>
    simp [ha, hb]

/-- On `Metric.unitPairFinset`, `Metric.metricTspWeight = 2`. -/
theorem metricTspWeight_unitPairFinset : metricTspWeight unitPairFinset = 2 := by
  let e : Fin 2 ≃ unitPairFinset := Equiv.ofBijective unitPairFun bijective_unitPairFun
  rw [metricTspWeight_eq_euclideanTourLength e, ProbabilityTheory.euclideanTourLength_two]
  have hd : dist (e 0) (e 1) = 1 := by
    change dist (unitPairFun 0) (unitPairFun 1) = 1
    simp [unitPairFun, Subtype.dist_eq]
  linarith

/-- On `Metric.unitPairFinset`, `Metric.metricMstWeight = 1`. -/
theorem metricMstWeight_unitPairFinset : metricMstWeight unitPairFinset = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [metricMstWeight_eq_connectedMstWeight]
    obtain ⟨S, hS⟩ := SimpleGraph.exists_spanningTree_weight_eq_connectedMstWeight
      (G := (⊤ : SimpleGraph unitPairFinset)) SimpleGraph.connected_top dist
    rw [← hS, S.weight_eq_sum_edgeFinset]
    have hcard_V : Fintype.card unitPairFinset = 2 := by simp
    have htree_c := S.isTree.card_edgeFinset
    have hcard_e : S.toSimpleGraph.edgeFinset.card = 1 := by omega
    calc ∑ e ∈ S.toSimpleGraph.edgeFinset, SimpleGraph.sym2Weight dist e
        ≤ ∑ _e ∈ S.toSimpleGraph.edgeFinset, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ dist_le_one_unitPairFinset _ _
      _ = 1 := by simp [hcard_e]
  · have h2 := metricTspWeight_le_two_mul_metricMstWeight unitPairFinset
    rw [metricTspWeight_unitPairFinset] at h2; linarith

/-- The diameter of `Metric.unitPairFinset` is `1`. -/
theorem diam_univ_unitPairFinset : diam (Set.univ : Set unitPairFinset) = 1 := by
  refine le_antisymm
    (diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ dist_le_one_unitPairFinset a b) ?_
  have hd : dist (⟨0, by simp⟩ : unitPairFinset) ⟨1, by simp⟩ = 1 := by simp [Subtype.dist_eq]
  exact hd ▸ dist_le_diam_of_mem Set.finite_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)

/-- On `Metric.unitPairFinset`, the improper covering-number integral
`∫ x in Set.Ioi 0, ((coveringNumber x.toNNReal univ).toNat - 1)` evaluates to `1`, witnessing strict
positivity on both sides of the multiscale chaining bounds (`1 ≤ 8` and `2 ≤ 16`). -/
theorem integral_coveringNumber_sub_one_unitPairFinset :
    (∫ x in Set.Ioi (0 : ℝ),
        (((coveringNumber x.toNNReal (Set.univ : Set unitPairFinset)).toNat : ℝ) - 1)) = 1 := by
  rw [integral_coveringNumber_sub_one_Ioi_eq unitPairFinset, diam_univ_unitPairFinset,
    MeasureTheory.integral_Icc_eq_integral_Ico]
  have htwo : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      ((coveringNumber x.toNNReal (Set.univ : Set unitPairFinset)).toNat : ℝ) = 2 := by
    intro x hx
    have hle : (coveringNumber x.toNNReal (Set.univ : Set unitPairFinset)).toNat ≤ 2 := by
      have henc := coveringNumber_le_encard_self (ε := x.toNNReal) (Set.univ : Set unitPairFinset)
      have huniv : (Set.univ : Set unitPairFinset).encard = (2 : ℕ) := by
        rw [← Finset.coe_univ, Set.encard_coe_eq_coe_finsetCard, Finset.card_univ,
          Fintype.card_coe, card_unitPairFinset]
      rw [huniv] at henc
      exact ENat.toNat_le_of_le_natCast henc
    have hge : 2 ≤ (coveringNumber x.toNNReal (Set.univ : Set unitPairFinset)).toNat := by
      have h1 := one_le_coveringNumber_toNat unitPairFinset x.toNNReal
      by_contra hlt
      have henc : (minimalCover x.toNNReal (Set.univ : Set unitPairFinset)).encard = 1 := by
        rw [encard_minimalCover (coveringNumber_univ_ne_top _ _),
          ← ENat.natCast_toNat (coveringNumber_univ_ne_top _ _)]
        exact_mod_cast (by omega : (coveringNumber x.toNNReal
          (Set.univ : Set unitPairFinset)).toNat = 1)
      obtain ⟨c, hc⟩ := Set.encard_eq_one.mp henc
      have hcov_all : ∀ p : unitPairFinset, dist p c ≤ x := fun p ↦ by
        obtain ⟨y, hy, hpy⟩ := Set.mem_iUnion₂.mp (isCover_iff_subset_iUnion_closedBall.mp
          (isCover_minimalCover (coveringNumber_univ_ne_top _ x.toNNReal)) (Set.mem_univ p))
        rw [hc, Set.mem_singleton_iff] at hy; subst hy
        have hd := mem_closedBall.mp hpy
        rwa [Real.coe_toNNReal x hx.1] at hd
      rcases mem_unitPairFinset_iff.mp c.2 with hc0 | hc1
      · have h1c := hcov_all ⟨1, by simp⟩
        have hd1 : dist (⟨1, by simp⟩ : unitPairFinset) c = 1 := by
          simp [Subtype.dist_eq, hc0]
        linarith [hx.2]
      · have h0c := hcov_all ⟨0, by simp⟩
        have hd0 : dist (⟨0, by simp⟩ : unitPairFinset) c = 1 := by
          simp [Subtype.dist_eq, hc1]
        linarith [hx.2]
    exact_mod_cast le_antisymm hle hge
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico htwo,
    MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le zero_le_one]
  ring

/-- Concrete `[Nontrivial]` witness for `Metric.exists_folding` on `Metric.unitPairFinset`: there
exists a `2`-element subset `Ω ⊆ Set.Icc 0 2` with a `1`-Lipschitz bijection onto
`Metric.unitPairFinset`. -/
theorem exists_folding_unitPairFinset :
    ∃ (Ω : Finset ℝ) (F : Ω ≃ unitPairFinset),
      Ω.card = 2 ∧ (Ω : Set ℝ) ⊆ Set.Icc 0 2 ∧ LipschitzWith 1 (fun x : Ω ↦ F x) := by
  obtain ⟨Ω, F, hsub, hlip⟩ := exists_folding unitPairFinset
  rw [metricTspWeight_unitPairFinset] at hsub
  have hcard : Ω.card = 2 := by
    rw [← Fintype.card_coe, Fintype.card_congr F, Fintype.card_coe, card_unitPairFinset]
  exact ⟨Ω, F, hcard, hsub, hlip⟩

end ChainingWitness
end Metric
