/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Enumerative.WeightedDegreeCount
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Discrete and Continuous Weighted Simplices, Packing Bounds, and Coordinate Sums

Geometric and enumerative theory of `d`-dimensional weighted simplices with linear coordinate
weights `1, 2, …, d` in `Combinatorics`: Lebesgue volume `W ^ d / (d!) ^ 2`, unit-cube and
Euclidean block-packing binomial bounds, non-asymptotic exponential shift ratios, and two-sided
coordinate-sum and total `ℓ₁`-sum bounds in terms of Mathlib's `(harmonic d : ℝ)`.

## Main declarations

- `Combinatorics.weightedSimplex`, `Combinatorics.mem_weightedSimplex`,
  `Combinatorics.realWeightedSimplex`, `Combinatorics.volume_realWeightedSimplex`,
  `Combinatorics.volume_realWeightedSimplex_le_card_weightedSimplex`,
  `Combinatorics.card_weightedSimplex_le_volume_realWeightedSimplex`.
- `Combinatorics.card_weightedSimplex_lower`, `Combinatorics.card_weightedSimplex_upper`,
  `Combinatorics.card_weightedSimplex_add_mul_le`.
- `Combinatorics.le_sum_weightedSimplex_coord`, `Combinatorics.sum_weightedSimplex_coord_le`,
  `Combinatorics.le_sum_weightedSimplex_sum`, `Combinatorics.sum_weightedSimplex_sum_le`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Combinatorics

/-! ### Discrete and continuous weighted simplices and volume packing -/

section VolumeAndPacking

/-- Discrete `d`-dimensional weighted simplex of integer tuples `b : Fin d → ℕ` satisfying
`∑ i, (i.1 + 1) * b i ≤ W`. -/
def weightedSimplex (d W : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (W + 1)).filter
    fun b ↦ ∑ i, (i.1 + 1) * b i ≤ W

/-- Definitional characterization of `Combinatorics.weightedSimplex`. -/
theorem weightedSimplex_def (d W : ℕ) :
    weightedSimplex d W =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (W + 1)).filter
        fun b ↦ ∑ i, (i.1 + 1) * b i ≤ W := by rw [weightedSimplex]

/-- Membership characterization for `Combinatorics.weightedSimplex`. -/
@[simp, grind =]
theorem mem_weightedSimplex {d W : ℕ} {b : Fin d → ℕ} :
    b ∈ weightedSimplex d W ↔ ∑ i, (i.1 + 1) * b i ≤ W := by
  rw [weightedSimplex_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have h1 : b i ≤ (i.1 + 1) * b i := Nat.le_mul_of_pos_left (b i) (Nat.succ_pos i.1)
  have h2 : (i.1 + 1) * b i ≤ ∑ j, (j.1 + 1) * b j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((j.1 + 1) * b j)) (Finset.mem_univ i)
  exact Nat.lt_succ_of_le (h1.trans (h2.trans h))

/-- Continuous `d`-dimensional weighted simplex of nonnegative vectors `b : Fin d → ℝ`
satisfying `∑ i, ((i.1 + 1 : ℕ) : ℝ) * b i ≤ W`. -/
def realWeightedSimplex (d : ℕ) (W : ℝ) : Set (Fin d → ℝ) :=
  {b : Fin d → ℝ | (∀ i, 0 ≤ b i) ∧ ∑ i, ((i.1 + 1 : ℕ) : ℝ) * b i ≤ W}

/-- Definitional characterization of `Combinatorics.realWeightedSimplex`. -/
theorem realWeightedSimplex_def (d : ℕ) (W : ℝ) :
    realWeightedSimplex d W =
      {b : Fin d → ℝ | (∀ i, 0 ≤ b i) ∧ ∑ i, ((i.1 + 1 : ℕ) : ℝ) * b i ≤ W} := by
  rw [realWeightedSimplex]

/-- Membership characterization for `Combinatorics.realWeightedSimplex`. -/
@[simp, grind =]
theorem mem_realWeightedSimplex {d : ℕ} {W : ℝ} {b : Fin d → ℝ} :
    b ∈ realWeightedSimplex d W ↔
      (∀ i, 0 ≤ b i) ∧ ∑ i, ((i.1 + 1 : ℕ) : ℝ) * b i ≤ W := by
  rw [realWeightedSimplex_def]; rfl

/-- The zero vector belongs to `weightedSimplex d W` for all `d` and `W`. -/
theorem zero_mem_weightedSimplex (d W : ℕ) : (0 : Fin d → ℕ) ∈ weightedSimplex d W := by simp

/-- Subadditivity of `Combinatorics.weightedSimplex`: if `b₁ ∈ weightedSimplex d W₁` and
`b₂ ∈ weightedSimplex d W₂`, then `b₁ + b₂ ∈ weightedSimplex d (W₁ + W₂)`. -/
theorem add_mem_weightedSimplex {d W₁ W₂ : ℕ} {b₁ b₂ : Fin d → ℕ}
    (h₁ : b₁ ∈ weightedSimplex d W₁) (h₂ : b₂ ∈ weightedSimplex d W₂) :
    b₁ + b₂ ∈ weightedSimplex d (W₁ + W₂) := by
  rw [mem_weightedSimplex] at h₁ h₂ ⊢
  simp only [Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
  exact Nat.add_le_add h₁ h₂

/-- Monotonicity of `Combinatorics.weightedSimplex` with respect to the weight bound `W`. -/
theorem weightedSimplex_mono {d W₁ W₂ : ℕ} (hW : W₁ ≤ W₂) :
    weightedSimplex d W₁ ⊆ weightedSimplex d W₂ := by
  intro b hb; rw [mem_weightedSimplex] at hb ⊢; exact hb.trans hW

private lemma sum_weightedSimplex_one {M : Type*} [AddCommMonoid M]
    (W : ℕ) (f : (Fin 1 → ℕ) → M) :
    (∑ b ∈ weightedSimplex 1 W, f b) = ∑ k ∈ Finset.range (W + 1), f (fun _ ↦ k) := by
  symm
  refine Finset.sum_bij (fun k _ _ ↦ k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ congrFun h 0)
    (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hk; rw [mem_weightedSimplex]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul]; exact Nat.lt_succ_iff.mp hk
  · rw [mem_weightedSimplex] at hb
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul] at hb
    exact ⟨b 0, Finset.mem_range.mpr (Nat.lt_succ_of_le hb), funext fun i ↦ by fin_cases i; rfl⟩

/-- In dimension `1`, `weightedSimplex 1 W` has exact cardinality `W + 1`. -/
@[simp]
theorem card_weightedSimplex_one (W : ℕ) : (weightedSimplex 1 W).card = W + 1 := by
  rw [Finset.card_eq_sum_ones, sum_weightedSimplex_one]; simp

private def unitSimplexSet (d : ℕ) (W : ℝ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ W}

private lemma measurableSet_unitSimplexSet (d : ℕ) (W : ℝ) :
    MeasurableSet (unitSimplexSet d W) := by
  have h1 : IsClosed {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
    have heq : {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} := by
      ext x; simp
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin d → ℝ | ∑ i, x i ≤ W} :=
    isClosed_le (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  exact (h1.inter h2).measurableSet

private lemma volume_unitSimplexSet :
    ∀ (d : ℕ) {W : ℝ}, 0 ≤ W →
      MeasureTheory.volume (unitSimplexSet d W) = ENNReal.ofReal (W ^ d / (d.factorial : ℝ))
  | 0, W, hW => by
    have huniv : unitSimplexSet 0 W = Set.univ := by ext x; simp [unitSimplexSet, hW]
    have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ : Fin 0 ↦ Set.univ := by
      ext x; simp
    rw [huniv, hpi, volume_pi_pi]; simp
  | d + 1, W, hW => by
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let S : Set (ℝ × (Fin d → ℝ)) :=
      {p : ℝ × (Fin d → ℝ) | p.1 ∈ Set.Icc 0 W ∧ p.2 ∈ unitSimplexSet d (W - p.1)}
    have hpre : unitSimplexSet (d + 1) W = e ⁻¹' S := by
      ext x
      simp only [unitSimplexSet, Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_Icc]
      have h1 : (e x).1 = x 0 := rfl
      have h2 : (e x).2 = Fin.tail x := rfl
      rw [h1, h2]
      constructor
      · rintro ⟨hx0, hsum⟩
        rw [Fin.sum_univ_succ] at hsum
        have htail_nonneg : ∀ i : Fin d, 0 ≤ Fin.tail x i := fun i ↦ hx0 i.succ
        have htail_sum : 0 ≤ ∑ i : Fin d, Fin.tail x i :=
          Finset.sum_nonneg fun i _ ↦ htail_nonneg i
        exact ⟨⟨hx0 0, le_trans (le_add_of_nonneg_right htail_sum) hsum⟩,
          ⟨htail_nonneg, le_sub_iff_add_le'.mpr hsum⟩⟩
      · rintro ⟨⟨hx0, _⟩, ⟨htail_nonneg, htail_sum⟩⟩
        refine ⟨fun i ↦ Fin.cases hx0 htail_nonneg i, ?_⟩
        rw [Fin.sum_univ_succ]; exact add_le_of_le_sub_left htail_sum
    have hS_meas : MeasurableSet S :=
      (e.measurableSet_preimage).mp (hpre ▸ measurableSet_unitSimplexSet (d + 1) W)
    rw [hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).measure_preimage
      hS_meas.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    have hcongr : (fun t : ℝ ↦ volume (Prod.mk t ⁻¹' S)) =
        (Set.Icc 0 W).indicator
          (fun t : ℝ ↦ ENNReal.ofReal ((W - t) ^ d / (d.factorial : ℝ))) := by
      ext t
      by_cases ht : t ∈ Set.Icc 0 W
      · have hslice : Prod.mk t ⁻¹' S = unitSimplexSet d (W - t) := by
          ext y; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]; exact and_iff_right ht
        rw [hslice, Set.indicator_of_mem ht, volume_unitSimplexSet d (sub_nonneg.mpr ht.2)]
      · have hslice : Prod.mk t ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ ht h.1
        rw [hslice, Set.indicator_of_notMem ht, measure_empty]
    rw [hcongr, lintegral_indicator measurableSet_Icc]
    let g : ℝ → ℝ := fun t ↦ (W - t) ^ d / (d.factorial : ℝ)
    have hg_int : IntegrableOn g (Set.Icc 0 W) :=
      ((continuous_const.sub continuous_id).pow d |>.div_const _).continuousOn.integrableOn_Icc
    have hg_nonneg : ∀ t ∈ Set.Icc 0 W, 0 ≤ g t := fun t ht ↦
      div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) d) (Nat.cast_nonneg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Icc hg_nonneg)]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW]
    calc ∫ t in (0 : ℝ)..W, (W - t) ^ d / (d.factorial : ℝ)
        = (∫ t in (0 : ℝ)..W, (W - t) ^ d) / (d.factorial : ℝ) :=
          intervalIntegral.integral_div _ _
      _ = (∫ u in (W - W)..(W - 0), u ^ d) / (d.factorial : ℝ) := by
          rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ d) W]
      _ = ((W ^ (d + 1) - 0 ^ (d + 1)) / ((d : ℝ) + 1)) / (d.factorial : ℝ) := by
          rw [sub_self, sub_zero, integral_pow]
      _ = W ^ (d + 1) / ((d + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            zero_pow (Nat.succ_ne_zero d), sub_zero]
          have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp

private lemma prod_fin_succ_eq_factorial :
    ∀ d : ℕ, (∏ i : Fin d, ((i.1 + 1 : ℕ) : ℝ)) = (d.factorial : ℝ)
  | 0 => by simp
  | d + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, prod_fin_succ_eq_factorial d, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]

/-- Continuous Lebesgue volume of `Combinatorics.realWeightedSimplex d W`:
for `0 ≤ W`, `MeasureTheory.volume (realWeightedSimplex d W) = ENNReal.ofReal (W ^ d / (d!) ^ 2)`.
-/
theorem volume_realWeightedSimplex (d : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    MeasureTheory.volume (realWeightedSimplex d W) =
      ENNReal.ofReal (W ^ d / ((d.factorial : ℝ) ^ 2)) := by
  let D : Fin d → ℝ := fun i ↦ ((i.1 + 1 : ℕ) : ℝ)
  let L : (Fin d → ℝ) →ₗ[ℝ] Fin d → ℝ := Matrix.toLin' (Matrix.diagonal D)
  have hdet : Matrix.det (Matrix.diagonal D) = (d.factorial : ℝ) := by
    rw [Matrix.det_diagonal]; exact prod_fin_succ_eq_factorial d
  have hdet_ne : Matrix.det (Matrix.diagonal D) ≠ 0 :=
    hdet ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hpre : realWeightedSimplex d W = L ⁻¹' (unitSimplexSet d W) := by
    ext b
    simp only [mem_realWeightedSimplex, Set.mem_preimage, unitSimplexSet, Set.mem_ofPred_eq]
    have hL : ∀ i : Fin d, L b i = ((i.1 + 1 : ℕ) : ℝ) * b i := fun i ↦ by
      simp [L, D, Matrix.mulVec_diagonal]
    simp_rw [hL]
    refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ))).symm
  have happly := congrArg (fun μ : Measure (Fin d → ℝ) ↦ μ (unitSimplexSet d W))
    (Real.smul_map_diagonal_volume_pi hdet_ne)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at happly
  have hmeasL : Measurable L := (LinearMap.continuous_on_pi L).measurable
  rw [Measure.map_apply hmeasL (measurableSet_unitSimplexSet d W),
    ← hpre, hdet, abs_of_nonneg (Nat.cast_nonneg _), volume_unitSimplexSet d hW] at happly
  have hfac_ne_zero : ENNReal.ofReal (d.factorial : ℝ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [← ENNReal.mul_right_inj hfac_ne_zero ENNReal.ofReal_ne_top, happly,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have hfac_r : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp

private def unitCube {d : ℕ} (b : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Ico (b i : ℝ) ((b i : ℝ) + 1)

private lemma volume_unitCube {d : ℕ} (b : Fin d → ℕ) :
    MeasureTheory.volume (unitCube b) = 1 := by
  rw [unitCube, volume_pi_pi]; simp

/-- Lower bound on `(weightedSimplex d W).card` via unit-cube packing:
`ENNReal.ofReal (W ^ d / (d!) ^ 2) ≤ (weightedSimplex d W).card`. -/
theorem volume_realWeightedSimplex_le_card_weightedSimplex (d W : ℕ) :
    ENNReal.ofReal (W ^ d / ((d.factorial : ℝ) ^ 2)) ≤ (weightedSimplex d W).card := by
  rw [← volume_realWeightedSimplex d (Nat.cast_nonneg W)]
  have hsub : realWeightedSimplex d (W : ℝ) ⊆ ⋃ b ∈ weightedSimplex d W, unitCube b := by
    intro x hx; rw [mem_realWeightedSimplex] at hx
    let b : Fin d → ℕ := fun i ↦ Nat.floor (x i)
    have hb_mem : b ∈ weightedSimplex d W := by
      rw [mem_weightedSimplex]
      have hle : ∑ i, ((i.1 + 1 : ℕ) : ℝ) * (b i : ℝ) ≤ (W : ℝ) := by
        refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hx.2
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (hx.1 i)) (Nat.cast_nonneg _)
      have hle_nat : ((∑ i, (i.1 + 1) * b i : ℕ) : ℝ) ≤ (W : ℝ) := by
        simpa [Nat.cast_sum, Nat.cast_mul] using hle
      exact Nat.cast_le.mp hle_nat
    exact Set.mem_iUnion₂.mpr ⟨b, hb_mem, fun i _ ↦ ⟨Nat.floor_le (hx.1 i),
      Nat.lt_floor_add_one (x i)⟩⟩
  calc volume (realWeightedSimplex d (W : ℝ))
      ≤ volume (⋃ b ∈ weightedSimplex d W, unitCube b) := measure_mono hsub
    _ ≤ ∑ b ∈ weightedSimplex d W, volume (unitCube b) := measure_biUnion_finset_le _ _
    _ = (weightedSimplex d W).card := by simp [volume_unitCube]

/-- Upper bound on `(weightedSimplex d W).card` via unit-cube packing:
`((weightedSimplex d W).card : ENNReal) ≤ ENNReal.ofReal (((W + d ^ 2 : ℕ) : ℝ) ^ d / (d!) ^ 2)`.
-/
theorem card_weightedSimplex_le_volume_realWeightedSimplex (d W : ℕ) :
    ((weightedSimplex d W).card : ENNReal) ≤
      ENNReal.ofReal (((W + d ^ 2 : ℕ) : ℝ) ^ d / ((d.factorial : ℝ) ^ 2)) := by
  rw [← volume_realWeightedSimplex d (Nat.cast_nonneg (W + d ^ 2))]
  have hdisj : PairwiseDisjoint (weightedSimplex d W : Set (Fin d → ℕ)) unitCube := by
    intro b₁ _ b₂ _ hne
    change Disjoint (unitCube b₁) (unitCube b₂)
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rcases Function.ne_iff.mp hne with ⟨i, hi⟩
    have h1 : (b₁ i : ℝ) ≤ x i ∧ x i < (b₁ i : ℝ) + 1 := hx₁ i (Set.mem_univ i)
    have h2 : (b₂ i : ℝ) ≤ x i ∧ x i < (b₂ i : ℝ) + 1 := hx₂ i (Set.mem_univ i)
    have hf1 : Nat.floor (x i) = b₁ i :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg (b₁ i)).trans h1.1)).mpr h1
    have hf2 : Nat.floor (x i) = b₂ i :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg (b₂ i)).trans h2.1)).mpr h2
    exact hi (hf1.symm.trans hf2)
  have hsub : (⋃ b ∈ weightedSimplex d W, unitCube b) ⊆
      realWeightedSimplex d ((W + d ^ 2 : ℕ) : ℝ) := by
    intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨b, hb, hxb⟩
    rw [mem_weightedSimplex] at hb; rw [mem_realWeightedSimplex]
    refine ⟨fun i ↦ (Nat.cast_nonneg (b i)).trans (hxb i (Set.mem_univ i)).1, ?_⟩
    have hsum_nat : ∑ i : Fin d, (i.1 + 1) * (b i + 1) ≤ W + d ^ 2 := by
      have hsplit : ∑ i : Fin d, (i.1 + 1) * (b i + 1) =
          (∑ i : Fin d, (i.1 + 1) * b i) + ∑ i : Fin d, (i.1 + 1) := by
        simp_rw [Nat.mul_add, mul_one, Finset.sum_add_distrib]
      have hweights : ∑ i : Fin d, (i.1 + 1) ≤ d ^ 2 := by
        simpa [sq] using Finset.sum_le_card_nsmul Finset.univ (fun i : Fin d ↦ i.1 + 1) d
          fun i _ ↦ i.2
      exact hsplit ▸ Nat.add_le_add hb hweights
    have hsum_real : ∑ i : Fin d, ((i.1 + 1 : ℕ) : ℝ) * ((b i : ℝ) + 1) ≤
        ((W + d ^ 2 : ℕ) : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hsum_nat
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hsum_real
    exact mul_le_mul_of_nonneg_left (hxb i (Set.mem_univ i)).2.le (Nat.cast_nonneg _)
  calc ((weightedSimplex d W).card : ENNReal)
      = ∑ b ∈ weightedSimplex d W, volume (unitCube b) := by simp [volume_unitCube]
    _ = volume (⋃ b ∈ weightedSimplex d W, unitCube b) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦
          measurableSet_Ico).symm
    _ ≤ volume (realWeightedSimplex d ((W + d ^ 2 : ℕ) : ℝ)) := measure_mono hsub

end VolumeAndPacking

/-! ### Discrete block-packing bounds and coordinate sums -/

section BlockPackingAndCoordSums

private def unweightedSimplex (d M : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (M + 1)).filter fun c ↦ ∑ i, c i ≤ M

@[simp]
private lemma mem_unweightedSimplex {d M : ℕ} {c : Fin d → ℕ} :
    c ∈ unweightedSimplex d M ↔ ∑ i, c i ≤ M := by
  rw [unweightedSimplex, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.lt_succ_of_le (hi.trans h)

private lemma sum_unweightedSimplex_succ (d M : ℕ) (f : (Fin (d + 1) → ℕ) → ℕ) :
    (∑ c ∈ unweightedSimplex (d + 1) M, f c) =
      ∑ x ∈ Finset.range (M + 1), ∑ c ∈ unweightedSimplex d (M - x), f (Fin.cons x c) := by
  let S : Finset (Σ _ : ℕ, Fin d → ℕ) :=
    (Finset.range (M + 1)).sigma fun x ↦ unweightedSimplex d (M - x)
  have hbij : (∑ c ∈ unweightedSimplex (d + 1) M, f c) = ∑ p ∈ S, f (Fin.cons p.1 p.2) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Finset.mem_sigma.mp hp with ⟨hx, hc⟩
      rw [Finset.mem_range] at hx; rw [mem_unweightedSimplex] at hc ⊢
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      exact Nat.add_le_of_le_sub' (Nat.lt_succ_iff.mp hx) hc
    · rcases p₁ with ⟨x₁, c₁⟩; rcases p₂ with ⟨x₂, c₂⟩
      dsimp only at h
      have hx : x₁ = x₂ := by simpa using congrFun h 0
      subst hx
      have hc : c₁ = c₂ := funext fun j ↦ by simpa using congrFun h j.succ
      rw [hc]
    · rw [mem_unweightedSimplex] at hc
      have h0 : c 0 ≤ ∑ i, c i :=
        Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
      refine ⟨⟨c 0, Fin.tail c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩,
        Fin.cons_self_tail c⟩
      · exact Nat.lt_succ_of_le (h0.trans hc)
      · rw [mem_unweightedSimplex]; rw [Fin.sum_univ_succ] at hc
        exact Nat.le_sub_of_add_le' hc
  rw [hbij, Finset.sum_sigma]

private lemma card_unweightedSimplex :
    ∀ d M : ℕ, (unweightedSimplex d M).card = (M + d).choose d
  | 0, M => by
    have huniv : unweightedSimplex 0 M = {fun _ ↦ 0} := by
      ext c; rw [mem_unweightedSimplex, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩
    rw [huniv, Finset.card_singleton]; simp
  | d + 1, M => by
    simp only [Finset.card_eq_sum_ones]
    rw [sum_unweightedSimplex_succ d M (fun _ ↦ 1)]
    have hcongr : (∑ x ∈ Finset.range (M + 1), ∑ _c ∈ unweightedSimplex d (M - x), 1) =
        ∑ x ∈ Finset.range (M + 1), (M - x + d).choose d :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.card_eq_sum_ones, card_unweightedSimplex d (M - x)]
    have hrefl := Finset.sum_range_reflect (fun y ↦ (y + d).choose d) (M + 1)
    simp only [Nat.succ_sub_one] at hrefl
    rw [hcongr, hrefl]; simpa [Nat.add_assoc] using Nat.sum_range_add_choose M d

private abbrev RemBox (d : ℕ) : Type := (i : Fin d) → Fin (i.1 + 1)

private lemma card_remBox : ∀ d : ℕ, Fintype.card (RemBox d) = d.factorial
  | 0 => by simp
  | d + 1 => by
    rw [Fintype.card_pi, Fin.prod_univ_castSucc]
    have hprev : (∏ i : Fin d, Fintype.card (Fin (i.castSucc.1 + 1))) = d.factorial := by
      simpa [Fintype.card_pi] using card_remBox d
    rw [hprev, Fintype.card_fin, Fin.val_last, Nat.factorial_succ, mul_comm]

private def packBlock (d : ℕ) (p : (Fin d → ℕ) × RemBox d) : Fin d → ℕ :=
  fun i ↦ (i.1 + 1) * p.1 i + (p.2 i).1

private def unpackBlock (d : ℕ) (c : Fin d → ℕ) : (Fin d → ℕ) × RemBox d :=
  (fun i ↦ c i / (i.1 + 1), fun i ↦ ⟨c i % (i.1 + 1), Nat.mod_lt _ (Nat.succ_pos i.1)⟩)

private lemma packBlock_unpackBlock (d : ℕ) (c : Fin d → ℕ) :
    packBlock d (unpackBlock d c) = c := funext fun i ↦ Nat.div_add_mod (c i) (i.1 + 1)

private lemma unpackBlock_packBlock (d : ℕ) (p : (Fin d → ℕ) × RemBox d) :
    unpackBlock d (packBlock d p) = p := by
  rcases p with ⟨b, r⟩
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.ext ?_)
  · dsimp only [unpackBlock, packBlock]
    rw [Nat.mul_add_div (Nat.succ_pos i.1), Nat.div_eq_of_lt (r i).2, add_zero]
  · dsimp only [unpackBlock, packBlock]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r i).2]

private lemma unpackBlock_injective (d : ℕ) : Function.Injective (unpackBlock d) :=
  Function.LeftInverse.injective (packBlock_unpackBlock d)

private lemma packBlock_injective (d : ℕ) : Function.Injective (packBlock d) :=
  Function.LeftInverse.injective (unpackBlock_packBlock d)

private lemma packBlock_mem_unweightedSimplex {d W : ℕ} {b : Fin d → ℕ}
    (hb : b ∈ weightedSimplex d W) (r : RemBox d) :
    packBlock d ⟨b, r⟩ ∈ unweightedSimplex d (W + d.choose 2) := by
  rw [mem_weightedSimplex] at hb; rw [mem_unweightedSimplex]
  simp only [packBlock, Finset.sum_add_distrib]
  have hr : ∑ i : Fin d, (r i).1 ≤ d.choose 2 := by
    calc ∑ i : Fin d, (r i).1
        ≤ ∑ i : Fin d, i.1 := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (r i).2
      _ = d.choose 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) d, Finset.sum_range_id, Nat.choose_two_right]
  exact Nat.add_le_add hb hr

private lemma unpackBlock_mem_product {d W : ℕ} {c : Fin d → ℕ}
    (hc : c ∈ unweightedSimplex d W) :
    unpackBlock d c ∈ weightedSimplex d W ×ˢ (Finset.univ : Finset (RemBox d)) := by
  rw [mem_unweightedSimplex] at hc
  refine Finset.mem_product.mpr ⟨mem_weightedSimplex.mpr ?_, Finset.mem_univ _⟩
  refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hc
  exact (Nat.div_add_mod (c i) (i.1 + 1)).symm ▸
    Nat.le_add_right ((i.1 + 1) * (c i / (i.1 + 1))) (c i % (i.1 + 1))

private lemma card_weightedSimplex_upper_sharp (d W : ℕ) :
    d.factorial * (weightedSimplex d W).card ≤ (W + d.choose 2 + d).choose d := by
  let S : Finset ((Fin d → ℕ) × RemBox d) :=
    weightedSimplex d W ×ˢ (Finset.univ : Finset (RemBox d))
  have hinj : Set.InjOn (packBlock d) (S : Set ((Fin d → ℕ) × RemBox d)) :=
    fun _ _ _ _ h ↦ packBlock_injective d h
  have hmaps : ∀ p ∈ S, packBlock d p ∈ unweightedSimplex d (W + d.choose 2) := by
    rintro ⟨b, r⟩ hp; exact packBlock_mem_unweightedSimplex (Finset.mem_product.mp hp).1 r
  have hle := Finset.card_le_card_of_injOn (packBlock d) hmaps hinj
  rwa [Finset.card_product, Finset.card_univ, card_remBox, mul_comm,
    card_unweightedSimplex] at hle

/-- Exact discrete block-packing lower bound on `(weightedSimplex d W).card`:
`(W + d).choose d ≤ d.factorial * (weightedSimplex d W).card`. -/
theorem card_weightedSimplex_lower (d W : ℕ) :
    (W + d).choose d ≤ d.factorial * (weightedSimplex d W).card := by
  have hinj : Set.InjOn (unpackBlock d) (unweightedSimplex d W : Set (Fin d → ℕ)) :=
    fun _ _ _ _ h ↦ unpackBlock_injective d h
  have hle := Finset.card_le_card_of_injOn (unpackBlock d)
    (fun _ hc ↦ unpackBlock_mem_product hc) hinj
  rwa [card_unweightedSimplex, Finset.card_product, Finset.card_univ, card_remBox, mul_comm] at hle

private lemma choose_two_add_self (d : ℕ) : d.choose 2 + d = d * (d + 1) / 2 := by
  rw [Nat.choose_two_right]
  rcases (Nat.even_mul_pred_self d).two_dvd with ⟨a, ha⟩
  rcases (Nat.even_mul_succ_self d).two_dvd with ⟨b, hb⟩
  rw [ha, hb, Nat.mul_div_right a (by omega), Nat.mul_div_right b (by omega)]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · omega
  · have hmul : d * (d - 1) + 2 * d = d * (d + 1) := by zify [hd]; ring
    omega

/-- Exact discrete block-packing upper bound on `(weightedSimplex d W).card`:
`d.factorial * (weightedSimplex d W).card ≤ (W + d * (d + 1) / 2).choose d`. -/
theorem card_weightedSimplex_upper (d W : ℕ) :
    d.factorial * (weightedSimplex d W).card ≤ (W + d * (d + 1) / 2).choose d := by
  have hsharp := card_weightedSimplex_upper_sharp d W
  rwa [Nat.add_assoc, choose_two_add_self] at hsharp

/-- Explicit non-asymptotic shift ratio bound for `Combinatorics.weightedSimplex`. -/
theorem card_weightedSimplex_add_mul_le (d W m : ℕ) :
    ((weightedSimplex d (W + m)).card : ℝ) ≤
      ((weightedSimplex d W).card : ℝ) *
        Real.exp (((d * m + d * d.choose 2 : ℕ) : ℝ) / (W + 1 : ℝ)) := by
  let K : ℕ := m + d.choose 2
  have hup : (d.factorial : ℝ) * ((weightedSimplex d (W + m)).card : ℝ) ≤
      ((W + K + d).choose d : ℝ) := by
    exact_mod_cast (by simpa [K, Nat.add_assoc] using card_weightedSimplex_upper_sharp d (W + m))
  have hlow : ((W + d).choose d : ℝ) ≤
      (d.factorial : ℝ) * ((weightedSimplex d W).card : ℝ) := by
    exact_mod_cast card_weightedSimplex_lower d W
  have hexp := Nat.mul_add d m (d.choose 2) ▸ choose_add_le_exp W d K
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos d) : (0 : ℝ) < d.factorial)
  have hchain := hup.trans (hexp.trans (mul_le_mul_of_nonneg_right hlow (Real.exp_pos _).le))
  linarith

private lemma sum_range_mul_sub_add_choose :
    ∀ M d : ℕ,
      (∑ x ∈ Finset.range (M + 1), x * (M - x + d).choose d) = (M + d + 1).choose (d + 2)
  | 0, d => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, zero_mul]
    exact (Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (d + 1))).symm
  | M + 1, d => by
    rw [Finset.sum_range_succ' (fun x ↦ x * (M + 1 - x + d).choose d) (M + 1), zero_mul, add_zero]
    have hcongr : (∑ x ∈ Finset.range (M + 1), (x + 1) * (M + 1 - (x + 1) + d).choose d) =
        ∑ x ∈ Finset.range (M + 1), (x * (M - x + d).choose d + (M - x + d).choose d) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Nat.succ_sub_succ_eq_sub, Nat.add_mul, one_mul]
    have hrefl := Finset.sum_range_reflect (fun y ↦ (y + d).choose d) (M + 1)
    simp only [Nat.succ_sub_one] at hrefl
    rw [hcongr, Finset.sum_add_distrib, sum_range_mul_sub_add_choose M d, hrefl,
      Nat.sum_range_add_choose M d, Nat.add_assoc M 1 d, Nat.add_comm 1 d, ← Nat.add_assoc M d 1,
      Nat.add_comm ((M + d + 1).choose (d + 2)), Nat.choose_succ_succ (M + d + 1) (d + 1)]

private lemma sum_unweightedSimplex_coord {d : ℕ} (hd : 1 ≤ d) (M : ℕ) (i : Fin d) :
    (∑ c ∈ unweightedSimplex d M, c i) = (M + d).choose (d + 1) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let σ : (Fin (d' + 1) → ℕ) ≃ (Fin (d' + 1) → ℕ) :=
    { toFun := fun c k ↦ c (Equiv.swap i 0 k), invFun := fun c k ↦ c (Equiv.swap i 0 k),
      left_inv := fun c ↦ funext fun k ↦ by simp, right_inv := fun c ↦ funext fun k ↦ by simp }
  have hsymm : (∑ c ∈ unweightedSimplex (d' + 1) M, c i) =
      ∑ c ∈ unweightedSimplex (d' + 1) M, c 0 := by
    refine Finset.sum_equiv σ (fun c ↦ ?_) (fun c _ ↦ by simp [σ])
    have hsum : (∑ k : Fin (d' + 1), c (Equiv.swap i 0 k)) = ∑ k : Fin (d' + 1), c k :=
      Equiv.sum_comp (Equiv.swap i 0) c
    simp only [mem_unweightedSimplex]; exact hsum.symm ▸ Iff.rfl
  rw [hsymm, sum_unweightedSimplex_succ d' M (fun c ↦ c 0)]
  simp only [Fin.cons_zero, Finset.sum_const, smul_eq_mul, card_unweightedSimplex]
  have hcomm : (∑ x ∈ Finset.range (M + 1), (M - x + d').choose d' * x) =
      ∑ x ∈ Finset.range (M + 1), x * (M - x + d').choose d' :=
    Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _
  rw [hcomm, sum_range_mul_sub_add_choose M d', Nat.add_assoc]

/-- Coordinate-sum lower bound on `Combinatorics.weightedSimplex d W`:
`W * (W + d).choose d ≤ d.factorial * (d + 1) * ((i.1 + 1) * ∑ b, b i + i.1 * card)`. -/
theorem le_sum_weightedSimplex_coord {d : ℕ} (hd : 1 ≤ d) (W : ℕ) (i : Fin d) :
    W * (W + d).choose d ≤
      d.factorial * (d + 1) *
        ((i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i + i.1 * (weightedSimplex d W).card) := by
  let S : Finset ((Fin d → ℕ) × RemBox d) :=
    weightedSimplex d W ×ˢ (Finset.univ : Finset (RemBox d))
  have hunpack_sum : (∑ c ∈ unweightedSimplex d W, c i) ≤
      d.factorial *
        ((i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i + i.1 * (weightedSimplex d W).card) := by
    have h1 : (∑ c ∈ unweightedSimplex d W, c i) =
        ∑ p ∈ (unweightedSimplex d W).image (unpackBlock d), packBlock d p i := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ unpackBlock_injective d h]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [packBlock_unpackBlock]
    have h2 : ∑ p ∈ (unweightedSimplex d W).image (unpackBlock d), packBlock d p i ≤
        ∑ p ∈ S, packBlock d p i := by
      refine Finset.sum_le_sum_of_subset fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩; exact unpackBlock_mem_product hc
    have h3 : ∑ p ∈ S, packBlock d p i ≤ ∑ p ∈ S, ((i.1 + 1) * p.1 i + i.1) :=
      Finset.sum_le_sum fun p _ ↦ Nat.add_le_add_left (Nat.le_of_lt_succ (p.2 i).2) _
    have h4 : ∑ p ∈ S, ((i.1 + 1) * p.1 i + i.1) =
        d.factorial *
          ((i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i + i.1 * (weightedSimplex d W).card) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, card_remBox, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    exact h1.trans_le (h2.trans (h3.trans_eq h4))
  have hmul := Nat.mul_le_mul_left (d + 1) hunpack_sum
  have hlhs : (d + 1) * ∑ c ∈ unweightedSimplex d W, c i = W * (W + d).choose d := by
    rw [sum_unweightedSimplex_coord hd W i]
    have hchoose := Nat.choose_succ_right_eq (W + d) d
    rw [Nat.add_sub_cancel_right] at hchoose; linarith
  have hrhs : (d + 1) * (d.factorial *
      ((i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i + i.1 * (weightedSimplex d W).card)) =
      d.factorial * (d + 1) *
        ((i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i + i.1 * (weightedSimplex d W).card) := by ring
  rwa [hlhs, hrhs] at hmul

/-- Coordinate-sum upper bound on `Combinatorics.weightedSimplex d W` for `1 ≤ d`. -/
theorem sum_weightedSimplex_coord_le {d : ℕ} (hd : 1 ≤ d) (W : ℕ) (i : Fin d) :
    d.factorial * (d + 1) * (i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i ≤
      (W + d * (d - 1) / 2) * (W + d * (d + 1) / 2).choose d := by
  let M : ℕ := W + d.choose 2
  let S : Finset ((Fin d → ℕ) × RemBox d) :=
    weightedSimplex d W ×ˢ (Finset.univ : Finset (RemBox d))
  have hpack_sum : d.factorial * (i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i ≤
      ∑ c ∈ unweightedSimplex d M, c i := by
    have h1 : d.factorial * (i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i =
        ∑ p ∈ S, (i.1 + 1) * p.1 i := by
      rw [Finset.sum_product, Finset.sum_comm]
      simp only [Finset.sum_const, Finset.card_univ, card_remBox, smul_eq_mul, ← Finset.mul_sum]
      ring
    have h2 : ∑ p ∈ S, (i.1 + 1) * p.1 i ≤ ∑ p ∈ S, packBlock d p i :=
      Finset.sum_le_sum fun p _ ↦ Nat.le_add_right _ _
    have h3 : ∑ p ∈ S, packBlock d p i = ∑ c ∈ S.image (packBlock d), c i :=
      (Finset.sum_image (f := fun c : Fin d → ℕ ↦ c i)
        fun _ _ _ _ h ↦ packBlock_injective d h).symm
    have h4 : ∑ c ∈ S.image (packBlock d), c i ≤ ∑ c ∈ unweightedSimplex d M, c i := by
      refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
      rcases Finset.mem_image.mp hc with ⟨⟨b, r⟩, hbr, rfl⟩
      exact packBlock_mem_unweightedSimplex (Finset.mem_product.mp hbr).1 r
    exact h1.trans_le (h2.trans (h3.trans_le h4))
  have hmul := Nat.mul_le_mul_left (d + 1) hpack_sum
  have hlhs : (d + 1) * (d.factorial * (i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i) =
      d.factorial * (d + 1) * (i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i := by ring
  have hrhs : (d + 1) * ∑ c ∈ unweightedSimplex d M, c i =
      (W + d * (d - 1) / 2) * (W + d * (d + 1) / 2).choose d := by
    rw [sum_unweightedSimplex_coord hd M i]
    have hchoose : (d + 1) * (M + d).choose (d + 1) = M * (M + d).choose d := by
      have h := Nat.choose_succ_right_eq (M + d) d; rw [Nat.add_sub_cancel_right] at h; linarith
    have hMd : M + d = W + d * (d + 1) / 2 := by
      dsimp only [M]; rw [Nat.add_assoc, choose_two_add_self]
    rw [hchoose, hMd]; dsimp only [M]; rw [Nat.choose_two_right]
  rwa [hlhs, hrhs] at hmul

private lemma cast_add_mul_pred_div_two {d : ℕ} (hd : 1 ≤ d) (W : ℕ) :
    ((W + d * (d - 1) / 2 : ℕ) : ℝ) = (W + d * (d - 1) / 2 : ℝ) := by
  have heven : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  rw [Nat.cast_add, Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hd]
  push_cast; rfl

/-- Total coordinate-sum lower bound on `Combinatorics.weightedSimplex d W` in terms of
`(harmonic d : ℝ)`. -/
theorem le_sum_weightedSimplex_sum (d W : ℕ) :
    ((W : ℝ) / (d + 1)) * (harmonic d : ℝ) * ((W + d).choose d : ℝ) / d.factorial -
        ((d : ℝ) - (harmonic d : ℝ)) * ((weightedSimplex d W).card : ℝ) ≤
      ∑ b ∈ weightedSimplex d W, ∑ i : Fin d, (b i : ℝ) := by
  rw [Finset.sum_comm]
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ((W : ℝ) / (d + 1)) * (((i.1 + 1 : ℕ) : ℝ))⁻¹ * ((W + d).choose d : ℝ) / d.factorial -
          (1 - (((i.1 + 1 : ℕ) : ℝ))⁻¹) * ((weightedSimplex d W).card : ℝ) ≤
        ∑ b ∈ weightedSimplex d W, (b i : ℝ) := by
    intro i _
    have hd : 1 ≤ d := by have := i.2; omega
    have hnat : ((W * (W + d).choose d : ℕ) : ℝ) ≤
        ((d.factorial * (d + 1) * ((i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i +
          i.1 * (weightedSimplex d W).card) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_sum_weightedSimplex_coord hd W i)
    push_cast at hnat
    have hpos : (0 : ℝ) < (d.factorial : ℝ) * ((d : ℝ) + 1) * ((i.1 : ℝ) + 1) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) (by positivity)) (by positivity)
    have hdiv : ((W : ℝ) * ((W + d).choose d : ℝ)) /
          ((d.factorial : ℝ) * ((d : ℝ) + 1) * ((i.1 : ℝ) + 1)) ≤
        ∑ b ∈ weightedSimplex d W, (b i : ℝ) +
          ((i.1 : ℝ) / ((i.1 : ℝ) + 1)) * ((weightedSimplex d W).card : ℝ) :=
      (div_le_div_of_nonneg_right hnat hpos.le).trans_eq (by field_simp)
    have hlhs : ((W : ℝ) / (d + 1)) * (((i.1 + 1 : ℕ) : ℝ))⁻¹ * ((W + d).choose d : ℝ) /
          d.factorial =
        ((W : ℝ) * ((W + d).choose d : ℝ)) /
          ((d.factorial : ℝ) * ((d : ℝ) + 1) * ((i.1 : ℝ) + 1)) := by push_cast; field_simp
    have hrem : (1 - (((i.1 + 1 : ℕ) : ℝ))⁻¹) = (i.1 : ℝ) / ((i.1 : ℝ) + 1) := by
      push_cast; field_simp; ring
    rw [hlhs, hrem]; linarith
  refine le_trans ?_ (Finset.sum_le_sum hcoord)
  rw [Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← harmonic_cast_eq_sum_fin]
  exact le_rfl

/-- Total coordinate-sum upper bound on `Combinatorics.weightedSimplex d W` in terms of
`(harmonic d : ℝ)` for `1 ≤ d`. -/
theorem sum_weightedSimplex_sum_le {d : ℕ} (hd : 1 ≤ d) (W : ℕ) :
    ∑ b ∈ weightedSimplex d W, ∑ i : Fin d, (b i : ℝ) ≤
      ((W + d * (d - 1) / 2 : ℝ) / (d + 1)) * (harmonic d : ℝ) *
        ((W + d * (d + 1) / 2).choose d : ℝ) / d.factorial := by
  rw [Finset.sum_comm]
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ∑ b ∈ weightedSimplex d W, (b i : ℝ) ≤
        ((W + d * (d - 1) / 2 : ℝ) / (d + 1)) * (((i.1 + 1 : ℕ) : ℝ))⁻¹ *
          ((W + d * (d + 1) / 2).choose d : ℝ) / d.factorial := by
    intro i _
    have hnat : ((d.factorial * (d + 1) * (i.1 + 1) * ∑ b ∈ weightedSimplex d W, b i : ℕ) : ℝ) ≤
        (((W + d * (d - 1) / 2) * (W + d * (d + 1) / 2).choose d : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_weightedSimplex_coord_le hd W i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      cast_add_mul_pred_div_two hd W] at hnat
    push_cast at hnat
    have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hi1_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hfac_pos]
    calc (∑ b ∈ weightedSimplex d W, (b i : ℝ)) * d.factorial
        = ((d.factorial : ℝ) * ((d : ℝ) + 1) * ((i.1 : ℝ) + 1) *
            ∑ b ∈ weightedSimplex d W, (b i : ℝ)) / (((d : ℝ) + 1) * ((i.1 : ℝ) + 1)) := by
          field_simp
      _ ≤ ((W + d * (d - 1) / 2 : ℝ) * ((W + d * (d + 1) / 2).choose d : ℝ)) /
            (((d : ℝ) + 1) * ((i.1 : ℝ) + 1)) :=
          div_le_div_of_nonneg_right hnat (mul_pos hd1_pos hi1_pos).le
      _ = ((W + d * (d - 1) / 2 : ℝ) / ((d : ℝ) + 1)) * (((i.1 + 1 : ℕ) : ℝ))⁻¹ *
            ((W + d * (d + 1) / 2).choose d : ℝ) := by push_cast; field_simp
  refine (Finset.sum_le_sum hcoord).trans_eq ?_
  simp_rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← harmonic_cast_eq_sum_fin]

end BlockPackingAndCoordSums

end Combinatorics
