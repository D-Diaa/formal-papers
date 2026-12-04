/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.MetricSpace.SphericalCompleteness
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Local Compactness and Spherical (In)Completeness of Ultrametric Valued Fields

This module establishes the valuation-theoretic invariants, local compactness characterization, and
spherical completeness dichotomy for ultrametric normed fields:

1. **Valued field invariants**: for any ultrametric normed field `K`, the unit valuation subring
   `NormedField.ultraValuationSubring K = {x : K | ‖x‖ ≤ 1}`, its unique maximal ideal
   `NormedField.ultraMaximalIdeal K = {x | ‖x‖ < 1}`, the residue field
   `NormedField.UltraResidueField K`, and the value group density predicates
   `NormedField.IsDenseValueGroup K` and `NormedField.IsDiscreteValueGroup K`.
2. **Spherical completeness and Schikhof's local compactness theorem**: every locally compact
   normed field is spherically complete
   (`NormedField.sphericallyCompleteSpace_of_locallyCompactSpace`);
   every complete ultrametric normed field with discrete value group is spherically complete
   (`NormedField.sphericallyCompleteSpace_of_complete_isDiscreteValueGroup`); and a nontrivially
   normed ultrametric field `K` is locally compact if and only if `K` is complete, its residue field
   is finite, and its value group is discrete
   (`NormedField.locallyCompactSpace_iff_complete_finite_discrete`).
3. **Robert's spherical incompleteness theorem and `ℂ_[p]`**: any separable ultrametric normed
   group whose norm set is dense on a nontrivial interval `(r₁, r₂) ⊆ (0, ∞)` fails to be
   spherically complete (`IsUltrametricDist.not_sphericallyCompleteSpace_of_separable_dense_norm`).
   Applying this to `ℂ_[p]` yields `PadicComplex.not_sphericallyCompleteSpace` alongside dense norm
   image `PadicComplex.dense_norm_padicComplex` and ball-radius uniqueness
   `PadicComplex.unique_closedBall_radius`.

## Main declarations

* `NormedField.ultraValuationSubring`, `NormedField.ultraMaximalIdeal`,
  `NormedField.UltraResidueField`, `NormedField.valueGroupSet`,
  `NormedField.IsDenseValueGroup`, `NormedField.IsDiscreteValueGroup`.
* `NormedField.sphericallyCompleteSpace_of_locallyCompactSpace`,
  `NormedField.sphericallyCompleteSpace_of_complete_isDiscreteValueGroup`,
  `NormedField.locallyCompactSpace_iff_complete_finite_discrete`.
* `IsUltrametricDist.not_sphericallyCompleteSpace_of_separable_dense_norm`,
  `PadicComplex.dense_norm_padicComplex`, `PadicComplex.not_sphericallyCompleteSpace`,
  `PadicComplex.unique_closedBall_radius`.
-/

public section

open Filter Function Metric Set
open scoped Topology NNReal

namespace NormedField

/-! ### 1. Valuation Subring, Residue Field, and Value Group -/

/-- The closed unit ball `{x : K | ‖x‖ ≤ 1}` of an ultrametric normed field `K` as a subring. -/
def ultraValuationSubring (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, norm_mul] at ha hb ⊢
    exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq] at ha hb ⊢
    exact le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

@[simp]
theorem mem_ultraValuationSubring_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K} :
    x ∈ ultraValuationSubring K ↔ ‖x‖ ≤ 1 :=
  Iff.rfl

/-- The open unit ball `{x : ultraValuationSubring K | ‖(x : K)‖ < 1}` as an ideal of
`ultraValuationSubring K`. -/
def ultraMaximalIdeal (K : Type*) [NormedField K] [IsUltrametricDist K] :
    Ideal (ultraValuationSubring K) where
  carrier := {x : ultraValuationSubring K | ‖(x : K)‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [mem_ofPred_eq, Subring.coe_add] at ha hb ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at hx ⊢
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) c.2) hx

@[simp]
theorem mem_ultraMaximalIdeal_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : ultraValuationSubring K} :
    x ∈ ultraMaximalIdeal K ↔ ‖(x : K)‖ < 1 :=
  Iff.rfl

instance instIsMaximalUltraMaximalIdeal (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (ultraMaximalIdeal K).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨by simp [mem_ultraMaximalIdeal_iff], fun J x _ hxI hxJ ↦ ?_⟩
  rw [mem_ultraMaximalIdeal_iff, not_lt] at hxI
  have hnorm1 : ‖(x : K)‖ = 1 := le_antisymm x.2 hxI
  have hx_ne : (x : K) ≠ 0 := fun h0 ↦ by simp [h0] at hnorm1
  have hinv_le : ‖(x : K)⁻¹‖ ≤ 1 := by simp [norm_inv, hnorm1]
  have hmul : (⟨(x : K)⁻¹, hinv_le⟩ : ultraValuationSubring K) * x = 1 :=
    Subtype.ext (inv_mul_cancel₀ hx_ne)
  exact hmul ▸ J.mul_mem_left _ hxJ

/-- The residue field `ultraValuationSubring K ⧸ ultraMaximalIdeal K` of an ultrametric normed
field `K`. -/
abbrev UltraResidueField (K : Type*) [NormedField K] [IsUltrametricDist K] : Type _ :=
  ultraValuationSubring K ⧸ ultraMaximalIdeal K

/-- The multiplicative value group `{‖x‖ : x ∈ K \ {0}} ⊆ (0, ∞)` of a normed field `K`. -/
def valueGroupSet (K : Type*) [NormedField K] : Set ℝ :=
  {r : ℝ | ∃ x : K, x ≠ 0 ∧ ‖x‖ = r}

theorem mem_valueGroupSet_iff {K : Type*} [NormedField K] {r : ℝ} :
    r ∈ valueGroupSet K ↔ ∃ x : K, x ≠ 0 ∧ ‖x‖ = r :=
  Iff.rfl

/-- `K` has a dense value group if `valueGroupSet K` meets every open subinterval
`(a, b) ⊆ (0, ∞)`. -/
def IsDenseValueGroup (K : Type*) [NormedField K] : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ r ∈ valueGroupSet K, a < r ∧ r < b

/-- `K` has a discrete value group if its value group is not dense in `(0, ∞)`. -/
def IsDiscreteValueGroup (K : Type*) [NormedField K] : Prop :=
  ¬ IsDenseValueGroup K

/-! ### 2. Uniformizer Existence, Spherical Completeness, and Local Compactness -/

/-- Every nontrivially normed field with a discrete value group admits a uniformizer `ϖ` with
`0 < ‖ϖ‖ < 1` whose integer powers generate the entire multiplicative value group. -/
theorem exists_uniformizer_of_nontrivial_isDiscreteValueGroup
    {K : Type*} [NontriviallyNormedField K] (hdisc : IsDiscreteValueGroup K) :
    ∃ ϖ : K, ϖ ≠ 0 ∧ 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧
      ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n := by
  let S : Set ℝ := {r ∈ valueGroupSet K | r < 1}
  rcases NontriviallyNormedField.non_trivial (α := K) with ⟨x₀, hx₀⟩
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀; linarith
  have hinv_lt : ‖x₀⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hS_ne : S.Nonempty := ⟨‖x₀⁻¹‖, ⟨x₀⁻¹, inv_ne_zero hx₀_ne, rfl⟩, hinv_lt⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hr ↦ le_of_lt hr.2⟩
  let c : ℝ := sSup S
  have hc_pos : 0 < c := lt_of_lt_of_le (norm_pos_iff.mpr (inv_ne_zero hx₀_ne))
    (le_csSup hS_bdd ⟨⟨x₀⁻¹, inv_ne_zero hx₀_ne, rfl⟩, hinv_lt⟩)
  have hc_le1 : c ≤ 1 := csSup_le hS_ne fun _ hr ↦ le_of_lt hr.2
  have hc_lt1 : c < 1 := by
    refine lt_of_le_of_ne hc_le1 fun hc1 ↦ hdisc fun a b ha hab ↦ ?_
    have hratio : a / b < 1 := (div_lt_one (lt_trans ha hab)).mpr hab
    rw [← hc1] at hratio
    rcases (lt_csSup_iff hS_bdd hS_ne).mp hratio with ⟨ρ, ⟨⟨u, hu_ne, rfl⟩, hu_lt1⟩, hab_lt_u⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let γ : ℝ := ‖u⁻¹‖
    have hγ_gt1 : 1 < γ := by dsimp [γ]; rw [norm_inv]; exact (one_lt_inv₀ hu_pos).mpr hu_lt1
    have hlog_pos : 0 < Real.log γ := Real.log_pos hγ_gt1
    let n : ℤ := ⌊Real.log a / Real.log γ⌋ + 1
    have hn_gt : Real.log a / Real.log γ < (n : ℝ) := by
      simp [n]
    have hn_le : (n : ℝ) - 1 ≤ Real.log a / Real.log γ := by
      simpa [n] using Int.floor_le (Real.log a / Real.log γ)
    have ha_lt_pow : a < γ ^ n := by
      have hmul : Real.log a < (n : ℝ) * Real.log γ := (div_lt_iff₀ hlog_pos).mp hn_gt
      have hexp := Real.exp_strictMono hmul
      rw [Real.exp_log ha, mul_comm, ← Real.rpow_def_of_pos (by linarith)] at hexp
      simpa [Real.rpow_intCast] using hexp
    have hpow_le_a : γ ^ (n - 1) ≤ a := by
      have hmul : ((n : ℝ) - 1) * Real.log γ ≤ Real.log a := (le_div_iff₀ hlog_pos).mp hn_le
      have hexp := Real.exp_monotone hmul
      rw [Real.exp_log ha, mul_comm, ← Real.rpow_def_of_pos (by linarith),
        ← Int.cast_one, ← Int.cast_sub, Real.rpow_intCast] at hexp
      exact hexp
    have hpow_lt_b : γ ^ n < b := by
      have hsplit : γ ^ n = γ * γ ^ (n - 1) := by
        rw [← zpow_one_add₀ (by linarith), show 1 + (n - 1) = n by omega]
      have ha_lt_ub : a < ‖u‖ * b := (div_lt_iff₀ (lt_trans ha hab)).mp hab_lt_u
      have hγa : γ * a < b := by
        dsimp [γ]
        rw [norm_inv, inv_mul_lt_iff₀ hu_pos]
        exact ha_lt_ub
      have hγ_lt_ba : γ < b / a := (lt_div_iff₀ ha).mpr hγa
      calc
        γ ^ n = γ * γ ^ (n - 1) := hsplit
        _ ≤ γ * a := mul_le_mul_of_nonneg_left hpow_le_a (by linarith)
        _ < (b / a) * a := mul_lt_mul_of_pos_right hγ_lt_ba ha
        _ = b := div_mul_cancel₀ b (ne_of_gt ha)
    exact ⟨γ ^ n, ⟨(u⁻¹) ^ n, zpow_ne_zero n (inv_ne_zero hu_ne), by simp [γ]⟩,
      ha_lt_pow, hpow_lt_b⟩
  have hc_mem : c ∈ S := by
    by_contra hc_not
    have hc_sq : c ^ 2 < c := by nlinarith
    rcases (lt_csSup_iff hS_bdd hS_ne).mp hc_sq with ⟨r₁, hr₁S, hc2_lt_r₁⟩
    have hr₁_lt_c : r₁ < c := lt_of_le_of_ne (le_csSup hS_bdd hr₁S) fun heq ↦ hc_not (heq ▸ hr₁S)
    rcases (lt_csSup_iff hS_bdd hS_ne).mp hr₁_lt_c with ⟨r₂, hr₂S, hr₁_lt_r₂⟩
    have hr₂_lt_c : r₂ < c := lt_of_le_of_ne (le_csSup hS_bdd hr₂S) fun heq ↦ hc_not (heq ▸ hr₂S)
    rcases hr₁S.1 with ⟨u₁, hu₁, rfl⟩
    rcases hr₂S.1 with ⟨u₂, hu₂, rfl⟩
    have hu₂_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂
    have hquot_mem : ‖u₁ * u₂⁻¹‖ ∈ S := by
      refine ⟨⟨u₁ * u₂⁻¹, mul_ne_zero hu₁ (inv_ne_zero hu₂), rfl⟩, ?_⟩
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_lt_one hu₂_pos).mpr hr₁_lt_r₂
    have hquot_le_c : ‖u₁‖ / ‖u₂‖ ≤ c := by
      simpa [norm_mul, norm_inv, div_eq_mul_inv] using le_csSup hS_bdd hquot_mem
    have hle_mul : ‖u₁‖ ≤ c * ‖u₂‖ := (div_le_iff₀ hu₂_pos).mp hquot_le_c
    nlinarith
  rcases hc_mem.1 with ⟨ϖ, hϖ_ne, hϖ_eq⟩
  refine ⟨ϖ, hϖ_ne, hϖ_eq ▸ hc_pos, hϖ_eq ▸ hc_lt1, fun x hx ↦ ?_⟩
  rw [hϖ_eq]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcinv_gt1 : 1 < c⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt1
  have hlog_pos : 0 < Real.log c⁻¹ := Real.log_pos hcinv_gt1
  let m : ℤ := ⌊Real.log ‖x‖ / Real.log c⁻¹⌋
  refine ⟨-m, ?_⟩
  rw [zpow_neg, ← inv_zpow]
  have hm_le : (m : ℝ) ≤ Real.log ‖x‖ / Real.log c⁻¹ := Int.floor_le _
  have hm_lt : Real.log ‖x‖ / Real.log c⁻¹ < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow : (c⁻¹) ^ m ≤ ‖x‖ := by
    have hmul : (m : ℝ) * Real.log c⁻¹ ≤ Real.log ‖x‖ := (le_div_iff₀ hlog_pos).mp hm_le
    have hexp := Real.exp_monotone hmul
    rw [Real.exp_log hx_pos, mul_comm, ← Real.rpow_def_of_pos (by positivity)] at hexp
    simpa [Real.rpow_intCast] using hexp
  have hhigh : ‖x‖ < (c⁻¹) ^ (m + 1) := by
    have hmul : Real.log ‖x‖ < ((m : ℝ) + 1) * Real.log c⁻¹ := (div_lt_iff₀ hlog_pos).mp hm_lt
    have hexp := Real.exp_strictMono hmul
    rw [Real.exp_log hx_pos, mul_comm, ← Real.rpow_def_of_pos (by positivity),
      ← Int.cast_one, ← Int.cast_add, Real.rpow_intCast] at hexp
    exact hexp
  apply le_antisymm _ hlow
  by_contra hgt
  push Not at hgt
  have hmem_S : ‖x * ϖ ^ (m + 1)‖ ∈ S := by
    refine ⟨⟨x * ϖ ^ (m + 1), mul_ne_zero hx (zpow_ne_zero _ hϖ_ne), rfl⟩, ?_⟩
    rw [norm_mul, norm_zpow, hϖ_eq]
    have hpos_pow : 0 < c ^ (m + 1) := zpow_pos hc_pos (m + 1)
    have hinv_pow : (c⁻¹) ^ (m + 1) = (c ^ (m + 1))⁻¹ := inv_zpow c (m + 1)
    rw [hinv_pow] at hhigh
    calc
      ‖x‖ * c ^ (m + 1) < (c ^ (m + 1))⁻¹ * c ^ (m + 1) :=
        mul_lt_mul_of_pos_right hhigh hpos_pow
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos_pow)
  have hle_c : ‖x * ϖ ^ (m + 1)‖ ≤ c := le_csSup hS_bdd hmem_S
  rw [norm_mul, norm_zpow, hϖ_eq] at hle_c
  have hcm1 : c ^ (m + 1) = c ^ m * c := zpow_add_one₀ (ne_of_gt hc_pos) m
  have hcm_pos : 0 < c ^ m := zpow_pos hc_pos m
  have hxc : ‖x‖ * c ^ m ≤ 1 := by nlinarith
  have hinv_m : (c⁻¹) ^ m = (c ^ m)⁻¹ := inv_zpow c m
  rw [hinv_m] at hgt
  have : 1 < ‖x‖ * c ^ m := (inv_lt_iff_one_lt_mul₀ hcm_pos).mp hgt
  linarith

/-- Every locally compact normed field `K` (archimedean or non-archimedean, trivial or nontrivial)
is a `ProperSpace` when nontrivial and is always spherically complete. -/
theorem sphericallyCompleteSpace_of_locallyCompactSpace (K : Type*) [NormedField K]
    [LocallyCompactSpace K] : SphericallyCompleteSpace K := by
  by_cases htriv : ∀ x : K, x ≠ 0 → ‖x‖ = 1
  · rw [sphericallyCompleteSpace_iff_pos_closedBall]
    intro x r hr hant
    by_cases hall1 : ∀ n, 1 ≤ r n
    · refine ⟨0, mem_iInter.mpr fun n ↦ ?_⟩
      rw [mem_closedBall, dist_zero_left]
      by_cases hx : x n = 0
      · simp [hx, le_of_lt (hr n)]
      · linarith [htriv (x n) hx, hall1 n]
    · push Not at hall1
      rcases hall1 with ⟨N, hN⟩
      have hsing : closedBall (x N) (r N) = {x N} := by
        ext y
        simp only [mem_closedBall, mem_singleton_iff]
        constructor
        · intro hy
          by_contra hne
          rw [dist_eq_norm, htriv (y - x N) (sub_ne_zero.mpr hne)] at hy
          linarith
        · rintro rfl; simp [le_of_lt (hr N)]
      refine ⟨x N, mem_iInter.mpr fun n ↦ ?_⟩
      rcases le_total n N with hnN | hNn
      · exact hant hnN (mem_closedBall_self (le_of_lt (hr N)))
      · have hsub : closedBall (x n) (r n) ⊆ {x N} := hsing ▸ hant hNn
        have hxn : x n = x N :=
          mem_singleton_iff.mp (hsub (mem_closedBall_self (le_of_lt (hr n))))
        rw [← hxn]
        exact mem_closedBall_self (le_of_lt (hr n))
  · push Not at htriv
    rcases htriv with ⟨x₀, hx₀_ne, hx₀_n1⟩
    have hx1 : ∃ u : K, 1 < ‖u‖ := by
      rcases lt_or_gt_of_ne hx₀_n1 with hlt | hgt
      · exact ⟨x₀⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hx₀_ne)).mpr hlt⟩
      · exact ⟨x₀, hgt⟩
    have hproper : ProperSpace K := by
      refine ⟨fun x R ↦ ?_⟩
      by_cases hR : R ≤ 0
      · rcases lt_or_eq_of_le hR with hlt | rfl
        · rw [closedBall_eq_empty.mpr hlt]; exact isCompact_empty
        · rw [closedBall_zero]; exact isCompact_singleton
      push Not at hR
      rcases hx1 with ⟨u, hu1⟩
      let π : K := u⁻¹
      have hπ_pos : 0 < ‖π‖ := by rw [norm_inv]; exact inv_pos.mpr (by linarith)
      have hπ_lt1 : ‖π‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu1
      have hπ_ne : π ≠ 0 := norm_pos_iff.mp hπ_pos
      rcases exists_compact_mem_nhds (0 : K) with ⟨C, hC_comp, hC_nhds⟩
      rcases Metric.mem_nhds_iff.mp hC_nhds with ⟨δ, hδ_pos, hδ_sub⟩
      rcases exists_pow_lt_of_lt_one (div_pos hδ_pos hR) hπ_lt1 with ⟨k, hk⟩
      have hmul_lt : ‖π ^ k‖ * R < δ := by
        rw [norm_pow]
        exact (lt_div_iff₀ hR).mp hk
      have hsmall_comp : IsCompact (closedBall (0 : K) (‖π ^ k‖ * R)) :=
        hC_comp.of_isClosed_subset isClosed_closedBall
          ((closedBall_subset_ball hmul_lt).trans hδ_sub)
      let φ : K → K := fun z ↦ x + (π ^ k)⁻¹ * z
      have hφ_cont : Continuous φ :=
        continuous_const.add (continuous_const.mul continuous_id)
      have himg : φ '' closedBall (0 : K) (‖π ^ k‖ * R) = closedBall x R := by
        ext y
        simp only [mem_image, mem_closedBall, φ]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [dist_zero_right] at hz
          rw [dist_eq_norm, add_comm x, add_sub_cancel_right, norm_mul, norm_inv]
          have hpk_pos : 0 < ‖π ^ k‖ := norm_pos_iff.mpr (pow_ne_zero k hπ_ne)
          exact (inv_mul_le_iff₀ hpk_pos).mpr hz
        · intro hy
          rw [dist_eq_norm] at hy
          refine ⟨π ^ k * (y - x), ?_, ?_⟩
          · rw [dist_zero_right, norm_mul]
            exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
          · rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hπ_ne), one_mul, add_sub_cancel]
      rw [← himg]
      exact hsmall_comp.image hφ_cont
    exact @sphericallyCompleteSpace_of_properSpace K _ hproper

/-- *Schikhof's Discrete Value Group Spherical Completeness Theorem*: every complete ultrametric
normed field with a discrete value group is spherically complete. -/
theorem sphericallyCompleteSpace_of_complete_isDiscreteValueGroup (K : Type*) [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (hdisc : IsDiscreteValueGroup K) :
    SphericallyCompleteSpace K := by
  by_cases htriv : ∀ x : K, x ≠ 0 → ‖x‖ = 1
  · have : DiscreteTopology K := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have heq : ({x} : Set K) = ball x 1 := by
        ext y
        simp only [mem_singleton_iff, mem_ball, dist_eq_norm]
        exact ⟨by rintro rfl; simp, fun h ↦ by
          by_contra hne; rw [htriv (y - x) (sub_ne_zero.mpr hne)] at h; linarith⟩
      rw [heq]; exact isOpen_ball
    exact sphericallyCompleteSpace_of_locallyCompactSpace K
  · push Not at htriv
    rcases htriv with ⟨x₀, hx₀_ne, hx₀_n1⟩
    have hx1 : ∃ u : K, 1 < ‖u‖ := by
      rcases lt_or_gt_of_ne hx₀_n1 with hlt | hgt
      · exact ⟨x₀⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hx₀_ne)).mpr hlt⟩
      · exact ⟨x₀, hgt⟩
    let _ : NontriviallyNormedField K :=
      { toNormedField := inferInstance, non_trivial := hx1 }
    rcases exists_uniformizer_of_nontrivial_isDiscreteValueGroup hdisc with
      ⟨ϖ, hϖ_ne, hϖ_pos, hϖ_lt1, hval⟩
    rw [sphericallyCompleteSpace_iff_pos_closedBall]
    intro x r hr hant
    by_cases hstab : ∃ N, ∀ n ≥ N, closedBall (x n) (r n) = closedBall (x N) (r N)
    · rcases hstab with ⟨N, hN⟩
      refine ⟨x N, mem_iInter.mpr fun n ↦ ?_⟩
      rcases le_total n N with hnN | hNn
      · exact hant hnN (mem_closedBall_self (le_of_lt (hr N)))
      · rw [hN n hNn]; exact mem_closedBall_self (le_of_lt (hr N))
    · push Not at hstab
      let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ prev ↦ (hstab prev).choose) k
      have hidx_le : ∀ k, idx k ≤ idx (k + 1) := fun k ↦ (hstab (idx k)).choose_spec.1
      have hidx_ne : ∀ k, closedBall (x (idx (k + 1))) (r (idx (k + 1))) ≠
          closedBall (x (idx k)) (r (idx k)) := fun k ↦ (hstab (idx k)).choose_spec.2
      have hstrict : StrictMono idx :=
        strictMono_nat_of_lt_succ fun k ↦
          lt_of_le_of_ne (hidx_le k) fun heq ↦ hidx_ne k (by rw [heq])
      have hex_y : ∀ k, ∃ y, y ∈ closedBall (x (idx k)) (r (idx k)) ∧
          y ∉ closedBall (x (idx (k + 1))) (r (idx (k + 1))) := fun k ↦
        Set.not_subset.mp fun hsub ↦ hidx_ne k (Subset.antisymm (hant (hidx_le k)) hsub)
      choose y hy_in hy_out using hex_y
      have hy_ne : ∀ k, y k - x (idx (k + 1)) ≠ 0 := by
        intro k h0
        have hyx : y k = x (idx (k + 1)) := sub_eq_zero.mp h0
        exact hy_out k (hyx ▸ mem_closedBall_self (le_of_lt (hr (idx (k + 1)))))
      choose expOf hexpOf using fun k ↦ hval (y k - x (idx (k + 1))) (hy_ne k)
      have hrad_sand : ∀ k, r (idx (k + 1)) < ‖ϖ‖ ^ expOf k ∧ ‖ϖ‖ ^ expOf k ≤ r (idx k) := by
        intro k
        rw [← hexpOf k, ← dist_eq_norm]
        refine ⟨?_, ?_⟩
        · have hk := hy_out k
          rw [mem_closedBall, not_le] at hk; exact hk
        · have hc : x (idx (k + 1)) ∈ closedBall (x (idx k)) (r (idx k)) :=
            hant (hidx_le k) (mem_closedBall_self (le_of_lt (hr (idx (k + 1)))))
          rw [mem_closedBall] at hc
          exact le_trans (dist_triangle_max (y k) (x (idx k)) (x (idx (k + 1))))
            (max_le (mem_closedBall.mp (hy_in k)) (by rwa [dist_comm]))
      have hexp_strict : StrictMono expOf := by
        refine strictMono_nat_of_lt_succ fun k ↦ ?_
        have hlt_pow : ‖ϖ‖ ^ expOf (k + 1) < ‖ϖ‖ ^ expOf k :=
          lt_of_le_of_lt (hrad_sand (k + 1)).2 (hrad_sand k).1
        by_contra hnot
        push Not at hnot
        have hle_pow : ‖ϖ‖ ^ expOf k ≤ ‖ϖ‖ ^ expOf (k + 1) :=
          zpow_le_zpow_right_of_le_one₀ hϖ_pos (le_of_lt hϖ_lt1) hnot
        linarith
      have hexp_ge : ∀ k : ℕ, expOf 0 + (k : ℤ) ≤ expOf k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hstep : expOf k + 1 ≤ expOf (k + 1) := hexp_strict (Nat.lt_succ_self k)
          omega
      have hrad_tend : Tendsto (fun k ↦ r (idx (k + 1))) atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ le_of_lt (hr (idx (k + 1))))
          (fun k ↦ le_of_lt (hrad_sand k).1) ?_
        have hbound : ∀ k : ℕ, ‖ϖ‖ ^ expOf k ≤ ‖ϖ‖ ^ expOf 0 * ‖ϖ‖ ^ k := by
          intro k
          have hle := zpow_le_zpow_right_of_le_one₀ hϖ_pos (le_of_lt hϖ_lt1) (hexp_ge k)
          rwa [zpow_add₀ (ne_of_gt hϖ_pos), zpow_natCast] at hle
        refine squeeze_zero (fun k ↦ le_of_lt (zpow_pos hϖ_pos _)) hbound ?_
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hϖ_pos) hϖ_lt1).const_mul
          (‖ϖ‖ ^ expOf 0)
      have hcauchy : CauchySeq (fun k ↦ x (idx (k + 1))) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        rcases eventually_atTop.mp (hrad_tend.eventually (gt_mem_nhds hε)) with ⟨M, hM⟩
        refine ⟨M, fun m hm n hn ↦ ?_⟩
        have hm_in : x (idx (m + 1)) ∈ closedBall (x (idx (M + 1))) (r (idx (M + 1))) :=
          hant (hstrict.monotone (by omega : M + 1 ≤ m + 1))
            (mem_closedBall_self (le_of_lt (hr (idx (m + 1)))))
        have hn_in : x (idx (n + 1)) ∈ closedBall (x (idx (M + 1))) (r (idx (M + 1))) :=
          hant (hstrict.monotone (by omega : M + 1 ≤ n + 1))
            (mem_closedBall_self (le_of_lt (hr (idx (n + 1)))))
        have htri := dist_triangle_max (x (idx (m + 1))) (x (idx (M + 1))) (x (idx (n + 1)))
        rw [dist_comm (x (idx (M + 1)))] at htri
        exact lt_of_le_of_lt (le_trans htri (max_le (mem_closedBall.mp hm_in)
          (mem_closedBall.mp hn_in))) (hM M le_rfl)
      rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L, hL⟩
      refine ⟨L, mem_iInter.mpr fun n ↦ ?_⟩
      have hmem_ev : ∀ᶠ k in atTop, x (idx (k + 1)) ∈ closedBall (x n) (r n) := by
        refine eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩
        exact hant (le_trans (hstrict.id_le n) (hstrict.monotone (by omega : n ≤ k + 1)))
          (mem_closedBall_self (le_of_lt (hr (idx (k + 1)))))
      exact isClosed_closedBall.mem_of_tendsto hL hmem_ev

/-- *Schikhof's Local Compactness Theorem*: a nontrivially normed ultrametric field `K` is locally
compact if and only if it is metrically complete, its residue field is finite, and its value group
is discrete. -/
theorem locallyCompactSpace_iff_complete_finite_discrete (K : Type*)
    [NontriviallyNormedField K] [IsUltrametricDist K] :
    LocallyCompactSpace K ↔
      CompleteSpace K ∧ Finite (UltraResidueField K) ∧ IsDiscreteValueGroup K := by
  constructor
  · intro hloc
    have hsph : SphericallyCompleteSpace K := sphericallyCompleteSpace_of_locallyCompactSpace K
    have hcomp_sp : CompleteSpace K := @SphericallyCompleteSpace.completeSpace K _ hsph
    rcases NontriviallyNormedField.non_trivial (α := K) with ⟨u, hu1⟩
    let π : K := u⁻¹
    have hπ_pos : 0 < ‖π‖ := by rw [norm_inv]; exact inv_pos.mpr (by linarith)
    have hπ_lt1 : ‖π‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu1
    have hπ_ne : π ≠ 0 := norm_pos_iff.mp hπ_pos
    rcases exists_compact_mem_nhds (0 : K) with ⟨C, hC_comp, hC_nhds⟩
    rcases Metric.mem_nhds_iff.mp hC_nhds with ⟨δ, hδ_pos, hδ_sub⟩
    rcases exists_pow_lt_of_lt_one hδ_pos hπ_lt1 with ⟨k, hk⟩
    have hsmall : IsCompact (closedBall (0 : K) ‖π ^ k‖) :=
      hC_comp.of_isClosed_subset isClosed_closedBall
        ((closedBall_subset_ball (by rwa [norm_pow])).trans hδ_sub)
    have hunit_comp : IsCompact (closedBall (0 : K) 1) := by
      have himg : (fun z : K ↦ (π ^ k)⁻¹ * z) '' closedBall (0 : K) ‖π ^ k‖ =
          closedBall (0 : K) 1 := by
        ext y
        simp only [mem_image, mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [norm_mul, norm_inv]
          exact (inv_mul_le_one₀ (norm_pos_iff.mpr (pow_ne_zero k hπ_ne))).mpr hz
        · intro hy
          refine ⟨π ^ k * y, ?_, ?_⟩
          · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hy
          · rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hπ_ne), one_mul]
      rw [← himg]
      exact hsmall.image (continuous_const.mul continuous_id)
    have hfin_res : Finite (UltraResidueField K) := by
      have hcov : closedBall (0 : K) 1 ⊆ ⋃ x ∈ closedBall (0 : K) 1, ball x 1 :=
        fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self zero_lt_one⟩
      rcases hunit_comp.elim_finite_subcover_image (fun _ _ ↦ isOpen_ball) hcov with
        ⟨F, hFB, hF_fin, hF_cov⟩
      have : Finite F := hF_fin.to_subtype
      let qMap : F → UltraResidueField K := fun x ↦
        Ideal.Quotient.mk (ultraMaximalIdeal K)
          ⟨x.1, by simpa [mem_closedBall, dist_zero_right] using hFB x.2⟩
      have hsurj : Function.Surjective qMap := by
        intro r
        rcases Ideal.Quotient.mk_surjective r with ⟨⟨y, hy_le⟩, rfl⟩
        have hy_cb : y ∈ closedBall (0 : K) 1 := by
          simpa [mem_closedBall, dist_zero_right] using hy_le
        rcases mem_iUnion₂.mp (hF_cov hy_cb) with ⟨x, hxF, hy_ball⟩
        refine ⟨⟨x, hxF⟩, ?_⟩
        dsimp [qMap]
        rw [Ideal.Quotient.eq, mem_ultraMaximalIdeal_iff]
        rw [mem_ball, dist_eq_norm, ← neg_sub, norm_neg] at hy_ball
        simpa using hy_ball
      exact Finite.of_surjective qMap hsurj
    have hdisc : IsDiscreteValueGroup K := by
      intro hdense
      have hex_seq : ∀ n : ℕ, ∃ x : K,
          1 - 1 / ((n : ℝ) + 2) < ‖x‖ ∧ ‖x‖ < 1 - 1 / ((n : ℝ) + 3) := by
        intro n
        have ha : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
          have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have : 1 / ((n : ℝ) + 2) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hd
          linarith
        have hab : 1 - 1 / ((n : ℝ) + 2) < 1 - 1 / ((n : ℝ) + 3) := by
          have hd1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
            one_div_lt_one_div_of_lt hd1 (by linarith)
          linarith
        rcases hdense _ _ ha hab with ⟨r, ⟨x, _, rfl⟩, hr1, hr2⟩
        exact ⟨x, hr1, hr2⟩
      choose x hx1 hx2 using hex_seq
      have hx_mem : ∀ n : ℕ, x n ∈ closedBall (0 : K) 1 := by
        intro n
        rw [mem_closedBall, dist_zero_right]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
        linarith [hx2 n]
      have hx_strict : StrictMono (fun n : ℕ ↦ ‖x n‖) := by
        refine strictMono_nat_of_lt_succ fun n ↦ ?_
        have hstep : ((n + 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 3 := by push_cast; ring
        linarith [hx2 n, hstep ▸ hx1 (n + 1)]
      rcases hunit_comp.tendsto_subseq hx_mem with ⟨y, _, φ, hφ_mono, hφ_tend⟩
      have hy_ge : (1 / 2 : ℝ) ≤ ‖y‖ := by
        refine ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hφ_tend) ?_
        filter_upwards with k
        dsimp only [Function.comp_apply]
        have hd : (2 : ℝ) ≤ (φ k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]
        have : 1 / ((φ k : ℝ) + 2) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hd
        linarith [hx1 (φ k)]
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_ge; linarith
      have hev := IsUltrametricDist.eventually_norm_eq_of_tendsto_ne_zero hφ_tend hy_ne
      rcases eventually_atTop.mp hev with ⟨N, hN⟩
      have h1 := hN N le_rfl
      have h2 := hN (N + 1) (Nat.le_succ N)
      dsimp only [Function.comp_apply] at h1 h2
      have hlt : ‖x (φ N)‖ < ‖x (φ (N + 1))‖ := hx_strict (hφ_mono (Nat.lt_succ_self N))
      linarith
    exact ⟨hcomp_sp, hfin_res, hdisc⟩
  · rintro ⟨hcomp_sp, hfin_res, hdisc⟩
    classical
    have : CompleteSpace K := hcomp_sp
    have : Fintype (UltraResidueField K) := Fintype.ofFinite (UltraResidueField K)
    rcases exists_uniformizer_of_nontrivial_isDiscreteValueGroup hdisc with
      ⟨ϖ, hϖ_ne, hϖ_pos, hϖ_lt1, hval⟩
    choose rep hrep using fun r : UltraResidueField K ↦ Ideal.Quotient.mk_surjective r
    let R₀ : Finset K := Finset.univ.image fun r ↦ (rep r : K)
    have hR₀_le : ∀ b ∈ R₀, ‖b‖ ≤ 1 := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨r, _, rfl⟩
      exact (rep r).2
    have hstep_le : ∀ z : K, ‖z‖ < 1 → ‖z‖ ≤ ‖ϖ‖ := by
      intro z hz1
      by_cases hz0 : z = 0
      · simp [hz0, le_of_lt hϖ_pos]
      · rcases hval z hz0 with ⟨n, hn⟩
        rw [hn]
        have hn_pos : 1 ≤ n := by
          by_contra hle0
          push Not at hle0
          have : 1 ≤ ‖ϖ‖ ^ n := by
            have h0 : n ≤ 0 := by omega
            have := zpow_le_zpow_right_of_le_one₀ hϖ_pos (le_of_lt hϖ_lt1) h0
            simpa using this
          linarith
        simpa using zpow_le_zpow_right_of_le_one₀ hϖ_pos (le_of_lt hϖ_lt1) hn_pos
    have hcov_pow : ∀ n : ℕ, ∃ F : Finset K,
        (∀ a ∈ F, ‖a‖ ≤ 1) ∧
        closedBall (0 : K) 1 ⊆ ⋃ a ∈ F, closedBall a (‖ϖ‖ ^ n) := by
      intro n
      induction n with
      | zero =>
        refine ⟨{0}, by simp, fun x hx ↦ ?_⟩
        simpa using hx
      | succ n ih =>
        rcases ih with ⟨F, hF_le, hF_cov⟩
        let F' : Finset K := (F ×ˢ R₀).image fun p ↦ p.1 + ϖ ^ n * p.2
        refine ⟨F', ?_, ?_⟩
        · intro c hc
          rcases Finset.mem_image.mp hc with ⟨⟨a, b⟩, hab, rfl⟩
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          have h1 : ‖a‖ ≤ 1 := hF_le a ha
          have h2 : ‖ϖ ^ n * b‖ ≤ 1 := by
            rw [norm_mul, norm_pow]
            exact (mul_le_of_le_one_left (norm_nonneg b)
              (pow_le_one₀ (le_of_lt hϖ_pos) (le_of_lt hϖ_lt1))).trans (hR₀_le b hb)
          exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h1 h2)
        · intro x hx
          rcases mem_iUnion₂.mp (hF_cov hx) with ⟨a, haF, hxa⟩
          rw [mem_closedBall, dist_eq_norm] at hxa
          let w : K := (ϖ ^ n)⁻¹ * (x - a)
          have hw_le : ‖w‖ ≤ 1 := by
            dsimp [w]
            rw [norm_mul, norm_inv, norm_pow]
            exact (inv_mul_le_one₀ (pow_pos hϖ_pos n)).mpr hxa
          let r : UltraResidueField K := Ideal.Quotient.mk (ultraMaximalIdeal K) ⟨w, hw_le⟩
          let b : K := (rep r : K)
          have hb_mem : b ∈ R₀ := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
          have hw_sub_lt : ‖w - b‖ < 1 := by
            have heq_q : Ideal.Quotient.mk (ultraMaximalIdeal K) ⟨w, hw_le⟩ =
                Ideal.Quotient.mk (ultraMaximalIdeal K) (rep r) := (hrep r).symm
            rw [Ideal.Quotient.eq, mem_ultraMaximalIdeal_iff] at heq_q
            simpa using heq_q
          have hw_sub_le : ‖w - b‖ ≤ ‖ϖ‖ := hstep_le (w - b) hw_sub_lt
          have hmem_F' : a + ϖ ^ n * b ∈ F' :=
            Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨haF, hb_mem⟩, rfl⟩
          refine mem_iUnion₂.mpr ⟨a + ϖ ^ n * b, hmem_F', ?_⟩
          rw [mem_closedBall, dist_eq_norm]
          have hident : x - (a + ϖ ^ n * b) = ϖ ^ n * (w - b) := by
            dsimp [w]
            rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hϖ_ne), one_mul]
            ring
          rw [hident, norm_mul, norm_pow, pow_succ]
          exact mul_le_mul_of_nonneg_left hw_sub_le (pow_nonneg (le_of_lt hϖ_pos) n)
    have htb : TotallyBounded (closedBall (0 : K) 1) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      rcases exists_pow_lt_of_lt_one hε hϖ_lt1 with ⟨n, hn⟩
      rcases hcov_pow n with ⟨F, _, hF_cov⟩
      refine ⟨↑F, F.finite_toSet, hF_cov.trans fun x hx ↦ ?_⟩
      rcases mem_iUnion₂.mp hx with ⟨a, haF, hxa⟩
      exact mem_iUnion₂.mpr ⟨a, haF, closedBall_subset_ball hn hxa⟩
    have hunit_comp : IsCompact (closedBall (0 : K) 1) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb, isClosed_closedBall.isComplete⟩
    have : WeaklyLocallyCompactSpace K :=
      ⟨fun x ↦ ⟨(fun z ↦ x + z) '' closedBall (0 : K) 1,
        hunit_comp.image (continuous_const.add continuous_id),
        by
          rw [Metric.mem_nhds_iff]
          refine ⟨1, zero_lt_one, fun y hy ↦ ⟨y - x, ?_, add_sub_cancel x y⟩⟩
          rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
          exact le_of_lt (mem_ball.mp hy)⟩⟩
    exact WeaklyLocallyCompactSpace.locallyCompactSpace

end NormedField

/-! ### 3. Robert's Spherical Incompleteness Theorem and `ℂ_[p]` -/

namespace IsUltrametricDist

/-- *Robert's Spherical Incompleteness Theorem*: if `E` is a separable ultrametric normed group
whose set of norms meets every open subinterval of `(r₁, r₂)` (`0 < r₁ < r₂`), then `E` is not
spherically complete. -/
theorem not_sphericallyCompleteSpace_of_separable_dense_norm {E : Type*}
    [NormedAddCommGroup E] [IsUltrametricDist E] [TopologicalSpace.SeparableSpace E]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hdense : ∀ a b : ℝ, r₁ ≤ a → a < b → b ≤ r₂ → ∃ v : E, a < ‖v‖ ∧ ‖v‖ < b) :
    ¬ SphericallyCompleteSpace E := by
  intro hsph
  rcases TopologicalSpace.exists_countable_dense E with ⟨D, hD_cnt, hD_dense⟩
  by_cases hD_emp : D = ∅
  · subst hD_emp
    have : (univ : Set E) = ∅ := by simpa using hD_dense.closure_eq.symm
    exact absurd (mem_univ (0 : E)) (by simp [this])
  rcases Set.nonempty_iff_ne_empty.mpr hD_emp with ⟨d₀, hd₀⟩
  rcases hD_cnt.exists_eq_range ⟨d₀, hd₀⟩ with ⟨s, hs_eq⟩
  let rad : ℕ → ℝ := fun n ↦ r₁ + (r₂ - r₁) / (2 : ℝ) ^ (n + 1)
  have hrad_gt : ∀ n, r₁ < rad n := by
    intro n; dsimp [rad]
    have : 0 < (r₂ - r₁) / (2 : ℝ) ^ (n + 1) := div_pos (sub_pos.mpr hr₁₂) (by positivity)
    linarith
  have hrad_lt_prev : ∀ n, rad (n + 1) < rad n := by
    intro n; dsimp [rad]
    have hgap : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hlt_pow : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ (n + 2) := by
      rw [pow_succ (2 : ℝ) (n + 1)]
      linarith
    have hdiv : (r₂ - r₁) / (2 : ℝ) ^ (n + 2) < (r₂ - r₁) / (2 : ℝ) ^ (n + 1) :=
      div_lt_div_of_pos_left hgap hp1 hlt_pow
    linarith
  have hrad_le_r₂ : ∀ n, rad n ≤ r₂ := by
    intro n; dsimp [rad]
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have hdiv : (r₂ - r₁) / (2 : ℝ) ^ (n + 1) ≤ r₂ - r₁ := div_le_self (by linarith) hge
    linarith
  have hex_v : ∀ n : ℕ, ∃ v : E, rad (n + 1) < ‖v‖ ∧ ‖v‖ < rad n := fun n ↦
    hdense (rad (n + 1)) (rad n) (le_of_lt (hrad_gt (n + 1))) (hrad_lt_prev n) (hrad_le_r₂ n)
  choose v hv_gt hv_lt using hex_v
  let center : ℕ → E := fun n ↦
    Nat.rec 0 (fun k c ↦ by
      classical
      exact if s k ∈ closedBall c (rad (k + 1)) then c + v k else c) n
  have hant : Antitone (fun n ↦ closedBall (center n) (rad n)) := by
    refine antitone_nat_of_succ_le fun k z hz ↦ ?_
    dsimp [center] at hz ⊢
    split_ifs at hz with hsk
    · rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have hdecomp : z - center k = (z - (center k + v k)) + v k := by abel
      rw [hdecomp]
      exact le_trans (norm_add_le_max _ _) (max_le (le_trans hz (le_of_lt (hrad_lt_prev k)))
        (le_of_lt (hv_lt k)))
    · exact closedBall_subset_closedBall (le_of_lt (hrad_lt_prev k)) hz
  have havoid : ∀ k : ℕ, s k ∉ closedBall (center (k + 1)) (rad (k + 1)) := by
    intro k hmem
    dsimp [center] at hmem
    split_ifs at hmem with hsk
    · rw [mem_closedBall, dist_eq_norm] at hsk hmem
      have hv_eq : v k = (s k - center k) - (s k - (center k + v k)) := by abel
      have hle : ‖v k‖ ≤ rad (k + 1) := by
        rw [hv_eq, sub_eq_add_neg]
        exact le_trans (norm_add_le_max _ _) (max_le hsk (by rwa [norm_neg]))
      linarith [hv_gt k]
    · exact hsk hmem
  rcases hsph.nonempty_iInter_closedBall center rad
      (fun n ↦ le_of_lt (lt_trans hr₁ (hrad_gt n))) hant with ⟨z, hz⟩
  rcases Metric.mem_closure_iff.mp (hD_dense z) r₁ hr₁ with ⟨w, hwD, hzw⟩
  rw [hs_eq] at hwD
  rcases hwD with ⟨k, rfl⟩
  have hzk : z ∈ closedBall (center (k + 1)) (rad (k + 1)) := mem_iInter.mp hz (k + 1)
  have hsk_in : s k ∈ closedBall (center (k + 1)) (rad (k + 1)) := by
    rw [mem_closedBall] at hzk ⊢
    rw [dist_comm] at hzw
    exact le_trans (dist_triangle_max (s k) z (center (k + 1)))
      (max_le (le_trans (le_of_lt hzw) (le_of_lt (hrad_gt (k + 1)))) hzk)
  exact havoid k hsk_in

end IsUltrametricDist

namespace PadicComplex

private lemma exists_norm_eq_rpow_rat (p : ℕ) [Fact p.Prime] (m : ℤ) {k : ℕ} (hk : 0 < k) :
    ∃ w : ℂ_[p], w ≠ 0 ∧ ‖w‖ = (p : ℝ) ^ ((m : ℝ) / (k : ℝ)) := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let target : ℂ_[p] := (p : ℂ_[p]) ^ (-m)
  have htarget_ne : target ≠ 0 := zpow_ne_zero (-m) hp_ne
  have hdeg : (Polynomial.X ^ k - Polynomial.C target).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hk target]
    exact Nat.cast_ne_zero.mpr (ne_of_gt hk)
  rcases IsAlgClosed.exists_root (Polynomial.X ^ k - Polynomial.C target) hdeg with ⟨w, hw⟩
  have hwk : w ^ k = target := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hw
    exact hw
  have hw_ne : w ≠ 0 := fun h0 ↦ htarget_ne (by rw [← hwk, h0, zero_pow (ne_of_gt hk)])
  refine ⟨w, hw_ne, ?_⟩
  have hnorm_pow : ‖w‖ ^ k = (p : ℝ) ^ (m : ℝ) := by
    have h1 : ‖w ^ k‖ = ‖target‖ := congrArg Norm.norm hwk
    rw [norm_pow, show target = (p : ℂ_[p]) ^ (-m) from rfl, norm_zpow, PadicComplex.norm_p p,
      inv_zpow, ← zpow_neg, neg_neg, ← Real.rpow_intCast] at h1
    exact h1
  have hw_pos : 0 ≤ ‖w‖ := norm_nonneg w
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  calc
    ‖w‖ = (‖w‖ ^ k) ^ (1 / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos, mul_one_div_cancel hk_ne, Real.rpow_one]
    _ = ((p : ℝ) ^ (m : ℝ)) ^ (1 / (k : ℝ)) := by rw [hnorm_pow]
    _ = (p : ℝ) ^ ((m : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_mul (le_of_lt hp_pos), mul_one_div]

/-- The set of norms `{‖w‖ : w ∈ ℂ_[p]}` is dense in `(0, ∞)`. -/
theorem dense_norm_padicComplex (p : ℕ) [Fact p.Prime] :
    ∀ a b : ℝ, 0 < a → a < b → ∃ w : ℂ_[p], a < ‖w‖ ∧ ‖w‖ < b := by
  intro a b ha hab
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hlt_div : Real.log a / Real.log (p : ℝ) < Real.log b / Real.log (p : ℝ) :=
    div_lt_div_of_pos_right (Real.log_lt_log ha hab) hlog_pos
  rcases exists_rat_btwn hlt_div with ⟨q, hqa, hqb⟩
  have hk_pos : 0 < q.den := q.den_pos
  rcases exists_norm_eq_rpow_rat p q.num hk_pos with ⟨w, _, hw_norm⟩
  have hq_eq : (q.num : ℝ) / (q.den : ℝ) = (q : ℝ) := (Rat.cast_def q).symm
  rw [hq_eq] at hw_norm
  refine ⟨w, ?_, ?_⟩
  · rw [hw_norm]
    have hmul : Real.log a < (q : ℝ) * Real.log (p : ℝ) := (div_lt_iff₀ hlog_pos).mp hqa
    have hexp := Real.exp_strictMono hmul
    rwa [Real.exp_log ha, mul_comm, ← Real.rpow_def_of_pos hp_pos] at hexp
  · rw [hw_norm]
    have hmul : (q : ℝ) * Real.log (p : ℝ) < Real.log b := (lt_div_iff₀ hlog_pos).mp hqb
    have hexp := Real.exp_strictMono hmul
    rwa [Real.exp_log (lt_trans ha hab), mul_comm, ← Real.rpow_def_of_pos hp_pos] at hexp

/-- **`ℂ_[p]` is not spherically complete.** -/
theorem not_sphericallyCompleteSpace (p : ℕ) [Fact p.Prime] :
    ¬ Metric.SphericallyCompleteSpace ℂ_[p] :=
  IsUltrametricDist.not_sphericallyCompleteSpace_of_separable_dense_norm
    (r₁ := 1) (r₂ := 2) zero_lt_one one_lt_two
    (fun a b ha hab _ ↦ dense_norm_padicComplex p a b (lt_of_lt_of_le zero_lt_one ha) hab)

/-- Every positive-radius closed ball in `ℂ_[p]` has a unique positive radius:
`{r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r} = {r}`. -/
theorem unique_closedBall_radius (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) {r : ℝ} (hr : 0 < r) :
    {r' : ℝ | 0 < r' ∧ closedBall x r' = closedBall x r} = {r} :=
  IsUltrametricDist.unique_closedBall_radius_of_dense_norm (dense_norm_padicComplex p) x hr

end PadicComplex
