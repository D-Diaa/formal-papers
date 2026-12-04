module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Two-Dimensional Dyadic Chaining on `[0, 1]²` for Shiga's Parabolic SPDE

This module provides (under standard Lean axioms) two-dimensional dyadic chaining estimates on
`unitInterval × unitInterval` (`dyadic_chaining_2d_tail`, `dyadic_chaining_2d_sup_lintegral`),
giving uniform continuity-modulus tails for `C([0, 1]², ℝ)` tightness and supremum `L^q`
moment bounds for global temperedness.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory.Shiga

/-! ### Section 3: Two-Dimensional Dyadic Chaining on `[0, 1]²` -/

section DyadicChaining

/-- Dyadic grid point `min 1 (i / 2^k)` in `unitInterval`. -/
def dyadicCoord (k i : ℕ) : I :=
  ⟨min 1 ((i : ℝ) / (2 : ℝ) ^ k),
    le_min zero_le_one (by positivity), min_le_left _ _⟩

@[simp] lemma dyadicCoord_zero (k : ℕ) : dyadicCoord k 0 = 0 := by
  apply Subtype.ext; change min (1 : ℝ) ((0 : ℕ) / (2 : ℝ) ^ k) = 0; simp

lemma dyadicCoord_coe_of_le {k i : ℕ} (hi : i ≤ 2 ^ k) :
    (dyadicCoord k i : ℝ) = (i : ℝ) / (2 : ℝ) ^ k := by
  change min 1 ((i : ℝ) / (2 : ℝ) ^ k) = (i : ℝ) / (2 : ℝ) ^ k
  refine min_eq_right ?_
  rw [div_le_one (by positivity)]
  exact_mod_cast hi

lemma dyadicCoord_succ_two_mul {k i : ℕ} (hi : i ≤ 2 ^ k) :
    dyadicCoord (k + 1) (2 * i) = dyadicCoord k i := by
  apply Subtype.ext
  have h2 : 2 * i ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [dyadicCoord_coe_of_le h2, dyadicCoord_coe_of_le hi, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

lemma dist_dyadicCoord_succ {k i : ℕ} (hi : i < 2 ^ k) :
    dist (dyadicCoord k i) (dyadicCoord k (i + 1)) = (2 : ℝ)⁻¹ ^ k := by
  rw [Subtype.dist_eq, Real.dist_eq, dyadicCoord_coe_of_le hi.le,
    dyadicCoord_coe_of_le (Nat.succ_le_of_lt hi)]
  have hdiff : (i : ℝ) / (2 : ℝ) ^ k - ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k = -((2 : ℝ)⁻¹ ^ k) := by
    push_cast; rw [inv_pow]; field_simp; ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]

/-- Dyadic floor index `⌊x * 2^k⌋₊` for `x ∈ [0, 1]`. -/
def dyadicFloorIdx (k : ℕ) (x : I) : ℕ := ⌊(x : ℝ) * (2 : ℝ) ^ k⌋₊

@[simp] lemma dyadicFloorIdx_zero (k : ℕ) : dyadicFloorIdx k 0 = 0 := by
  simp [dyadicFloorIdx]

lemma dyadicFloorIdx_le (k : ℕ) (x : I) : dyadicFloorIdx k x ≤ 2 ^ k := by
  unfold dyadicFloorIdx
  refine Nat.floor_le_of_le ?_
  calc (x : ℝ) * (2 : ℝ) ^ k ≤ 1 * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right x.2.2 (by positivity)
    _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast; rw [one_mul]

lemma dyadicFloorIdx_succ_cases (k : ℕ) (x : I) :
    dyadicFloorIdx (k + 1) x = 2 * dyadicFloorIdx k x ∨
      dyadicFloorIdx (k + 1) x = 2 * dyadicFloorIdx k x + 1 := by
  set i := dyadicFloorIdx k x
  have hnn : 0 ≤ (x : ℝ) * (2 : ℝ) ^ k := mul_nonneg x.2.1 (by positivity)
  have hlo : (i : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ k := Nat.floor_le hnn
  have hhi : (x : ℝ) * (2 : ℝ) ^ k < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo2 : ((2 * i : ℕ) : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]; linarith
  have hhi2 : (x : ℝ) * (2 : ℝ) ^ (k + 1) < ((2 * i + 2 : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; linarith
  have h1 : 2 * i ≤ dyadicFloorIdx (k + 1) x := Nat.le_floor hlo2
  have h2 : dyadicFloorIdx (k + 1) x < 2 * i + 2 :=
    (Nat.floor_lt (mul_nonneg x.2.1 (by positivity))).2 hhi2
  omega

lemma dyadicFloorIdx_close {k : ℕ} {x y : I} (h : dist x y ≤ (2 : ℝ)⁻¹ ^ k) :
    dyadicFloorIdx k x = dyadicFloorIdx k y ∨
      dyadicFloorIdx k x + 1 = dyadicFloorIdx k y ∨
      dyadicFloorIdx k y + 1 = dyadicFloorIdx k x := by
  have haux : ∀ a b : I, (a : ℝ) ≤ (b : ℝ) → (b : ℝ) - (a : ℝ) ≤ (2 : ℝ)⁻¹ ^ k →
      dyadicFloorIdx k a ≤ dyadicFloorIdx k b ∧ dyadicFloorIdx k b ≤ dyadicFloorIdx k a + 1 := by
    intro a b hab hba
    have h1 : dyadicFloorIdx k a ≤ dyadicFloorIdx k b :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
    have hlt : (a : ℝ) * (2 : ℝ) ^ k < (dyadicFloorIdx k a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : ((b : ℝ) - (a : ℝ)) * (2 : ℝ) ^ k ≤ 1 := by
      calc ((b : ℝ) - (a : ℝ)) * (2 : ℝ) ^ k ≤ (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hba (by positivity)
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    have hlt2 : (b : ℝ) * (2 : ℝ) ^ k < ((dyadicFloorIdx k a + 2 : ℕ) : ℝ) := by
      push_cast; linarith
    have h2 : dyadicFloorIdx k b < dyadicFloorIdx k a + 2 :=
      (Nat.floor_lt (mul_nonneg b.2.1 (by positivity))).2 hlt2
    exact ⟨h1, by omega⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_le] at h
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · obtain ⟨h1, h2⟩ := haux x y hxy (by linarith)
    omega
  · obtain ⟨h1, h2⟩ := haux y x hyx (by linarith)
    omega

/-- Dyadic floor projection on `[0, 1]²`. -/
def dyadicFloor (k : ℕ) (p : I × I) : I × I :=
  (dyadicCoord k (dyadicFloorIdx k p.1), dyadicCoord k (dyadicFloorIdx k p.2))

@[simp] lemma dyadicFloor_zero (k : ℕ) : dyadicFloor k (0, 0) = (0, 0) := by
  simp [dyadicFloor]

lemma dist_dyadicCoord_floor_le (k : ℕ) (x : I) :
    dist (dyadicCoord k (dyadicFloorIdx k x)) x ≤ (2 : ℝ)⁻¹ ^ k := by
  rw [Subtype.dist_eq, Real.dist_eq, dyadicCoord_coe_of_le (dyadicFloorIdx_le k x)]
  have hnn : 0 ≤ (x : ℝ) * (2 : ℝ) ^ k := mul_nonneg x.2.1 (by positivity)
  have hlo : (dyadicFloorIdx k x : ℝ) ≤ (x : ℝ) * (2 : ℝ) ^ k := Nat.floor_le hnn
  have hhi : (x : ℝ) * (2 : ℝ) ^ k < (dyadicFloorIdx k x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_le, inv_pow]
  constructor
  · rw [neg_le_sub_iff_le_add, div_eq_mul_inv]
    have := div_le_div_of_nonneg_right hhi.le h2pos.le
    rw [mul_div_cancel_right₀ _ h2pos.ne', add_div] at this
    linarith [show (dyadicFloorIdx k x : ℝ) * ((2 : ℝ) ^ k)⁻¹ =
      (dyadicFloorIdx k x : ℝ) / (2 : ℝ) ^ k from (div_eq_mul_inv _ _).symm,
      show ((2 : ℝ) ^ k)⁻¹ = 1 / (2 : ℝ) ^ k from one_div _ |>.symm]
  · have := div_le_div_of_nonneg_right hlo h2pos.le
    rw [mul_div_cancel_right₀ _ h2pos.ne'] at this
    linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ by positivity]

lemma tendsto_dyadicFloor (p : I × I) :
    Tendsto (fun k ↦ dyadicFloor k p) atTop (𝓝 p) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpow) ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  have hkε : (2 : ℝ)⁻¹ ^ k < ε := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨(dist_dyadicCoord_floor_le k p.1).trans_lt hkε,
    (dist_dyadicCoord_floor_le k p.2).trans_lt hkε⟩

/-- Maximum `edist` oscillation of `f : C([0, 1]², ℝ)` over all level-`k` dyadic grid edges. -/
def edgeOscE (f : C(I × I, ℝ)) (k : ℕ) : ℝ≥0∞ :=
  ((range (2 ^ k)).sup fun i ↦ (range (2 ^ k + 1)).sup fun j ↦
    edist (f (dyadicCoord k i, dyadicCoord k j))
      (f (dyadicCoord k (i + 1), dyadicCoord k j))) ⊔
  ((range (2 ^ k + 1)).sup fun i ↦ (range (2 ^ k)).sup fun j ↦
    edist (f (dyadicCoord k i, dyadicCoord k j))
      (f (dyadicCoord k i, dyadicCoord k (j + 1))))

@[simp] lemma edgeOscE_const (c : ℝ) (k : ℕ) :
    edgeOscE (ContinuousMap.const (I × I) c) k = 0 := by
  simp [edgeOscE]

lemma edist_horiz_le_edgeOscE (f : C(I × I, ℝ)) {k i j : ℕ} (hi : i < 2 ^ k) (hj : j ≤ 2 ^ k) :
    edist (f (dyadicCoord k i, dyadicCoord k j))
      (f (dyadicCoord k (i + 1), dyadicCoord k j)) ≤ edgeOscE f k := by
  refine le_trans ?_ le_sup_left
  refine le_trans ?_ (Finset.le_sup (f := fun i' ↦ (range (2 ^ k + 1)).sup fun j' ↦
    edist (f (dyadicCoord k i', dyadicCoord k j'))
      (f (dyadicCoord k (i' + 1), dyadicCoord k j'))) (Finset.mem_range.2 hi))
  exact Finset.le_sup (f := fun j' ↦ edist (f (dyadicCoord k i, dyadicCoord k j'))
    (f (dyadicCoord k (i + 1), dyadicCoord k j'))) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

lemma edist_vert_le_edgeOscE (f : C(I × I, ℝ)) {k i j : ℕ} (hi : i ≤ 2 ^ k) (hj : j < 2 ^ k) :
    edist (f (dyadicCoord k i, dyadicCoord k j))
      (f (dyadicCoord k i, dyadicCoord k (j + 1))) ≤ edgeOscE f k := by
  refine le_trans ?_ le_sup_right
  refine le_trans ?_ (Finset.le_sup (f := fun i' ↦ (range (2 ^ k)).sup fun j' ↦
    edist (f (dyadicCoord k i', dyadicCoord k j'))
      (f (dyadicCoord k i', dyadicCoord k (j' + 1))))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  exact Finset.le_sup (f := fun j' ↦ edist (f (dyadicCoord k i, dyadicCoord k j'))
    (f (dyadicCoord k i, dyadicCoord k (j' + 1)))) (Finset.mem_range.2 hj)

private lemma edist_grid_adj_le (f : C(I × I, ℝ)) {k i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ ≤ 2 ^ k) (hi₂ : i₂ ≤ 2 ^ k) (hj₁ : j₁ ≤ 2 ^ k) (hj₂ : j₂ ≤ 2 ^ k)
    (hi : i₁ = i₂ ∨ i₁ + 1 = i₂ ∨ i₂ + 1 = i₁) (hj : j₁ = j₂ ∨ j₁ + 1 = j₂ ∨ j₂ + 1 = j₁) :
    edist (f (dyadicCoord k i₁, dyadicCoord k j₁))
      (f (dyadicCoord k i₂, dyadicCoord k j₂)) ≤ 2 * edgeOscE f k := by
  have h1 : edist (f (dyadicCoord k i₁, dyadicCoord k j₁))
      (f (dyadicCoord k i₂, dyadicCoord k j₁)) ≤ edgeOscE f k := by
    rcases hi with rfl | rfl | rfl
    · simp
    · exact edist_horiz_le_edgeOscE f (by omega) hj₁
    · rw [edist_comm]; exact edist_horiz_le_edgeOscE f (by omega) hj₁
  have h2 : edist (f (dyadicCoord k i₂, dyadicCoord k j₁))
      (f (dyadicCoord k i₂, dyadicCoord k j₂)) ≤ edgeOscE f k := by
    rcases hj with rfl | rfl | rfl
    · simp
    · exact edist_vert_le_edgeOscE f hi₂ (by omega)
    · rw [edist_comm]; exact edist_vert_le_edgeOscE f hi₂ (by omega)
  calc edist (f (dyadicCoord k i₁, dyadicCoord k j₁))
        (f (dyadicCoord k i₂, dyadicCoord k j₂))
      ≤ edist (f (dyadicCoord k i₁, dyadicCoord k j₁))
          (f (dyadicCoord k i₂, dyadicCoord k j₁)) +
        edist (f (dyadicCoord k i₂, dyadicCoord k j₁))
          (f (dyadicCoord k i₂, dyadicCoord k j₂)) := edist_triangle _ _ _
    _ ≤ edgeOscE f k + edgeOscE f k := add_le_add h1 h2
    _ = 2 * edgeOscE f k := (two_mul _).symm

lemma edist_dyadicFloor_succ_le (f : C(I × I, ℝ)) (k : ℕ) (p : I × I) :
    edist (f (dyadicFloor (k + 1) p)) (f (dyadicFloor k p)) ≤ 2 * edgeOscE f (k + 1) := by
  unfold dyadicFloor
  have h1 := dyadicFloorIdx_le k p.1
  have h2 := dyadicFloorIdx_le k p.2
  rw [← dyadicCoord_succ_two_mul h1, ← dyadicCoord_succ_two_mul h2]
  have h2pow : 2 * dyadicFloorIdx k p.1 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
  have h2pow' : 2 * dyadicFloorIdx k p.2 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
  have hc1 := dyadicFloorIdx_succ_cases k p.1
  have hc2 := dyadicFloorIdx_succ_cases k p.2
  refine edist_grid_adj_le f (dyadicFloorIdx_le (k + 1) p.1) h2pow
    (dyadicFloorIdx_le (k + 1) p.2) h2pow' ?_ ?_
  · rcases hc1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases hc2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

lemma edist_sub_dyadicFloor_le (f : C(I × I, ℝ)) (m : ℕ) (p : I × I) :
    edist (f p) (f (dyadicFloor m p)) ≤ 2 * ∑' r : ℕ, edgeOscE f (m + 1 + r) := by
  have hfin : ∀ N : ℕ,
      edist (f (dyadicFloor (m + N) p)) (f (dyadicFloor m p)) ≤
        2 * ∑ r ∈ range N, edgeOscE f (m + 1 + r) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc edist (f (dyadicFloor (m + (N + 1)) p)) (f (dyadicFloor m p))
          ≤ edist (f (dyadicFloor (m + (N + 1)) p)) (f (dyadicFloor (m + N) p)) +
            edist (f (dyadicFloor (m + N) p)) (f (dyadicFloor m p)) := edist_triangle _ _ _
        _ ≤ 2 * edgeOscE f (m + N + 1) + 2 * ∑ r ∈ range N, edgeOscE f (m + 1 + r) :=
            add_le_add (by simpa [Nat.add_assoc] using edist_dyadicFloor_succ_le f (m + N) p) ih
        _ = 2 * ∑ r ∈ range N, edgeOscE f (m + 1 + r) + 2 * edgeOscE f (m + 1 + N) := by
            rw [add_comm, show m + N + 1 = m + 1 + N by omega]
  have htend : Tendsto (fun N : ℕ ↦ edist (f (dyadicFloor (m + N) p)) (f (dyadicFloor m p)))
      atTop (𝓝 (edist (f p) (f (dyadicFloor m p)))) := by
    have hadd : Tendsto (fun N : ℕ ↦ m + N) atTop atTop :=
      (tendsto_add_atTop_nat m).congr fun N ↦ add_comm N m
    have hfl : Tendsto (fun N : ℕ ↦ f (dyadicFloor (m + N) p)) atTop (𝓝 (f p)) :=
      (f.continuous.tendsto p).comp ((tendsto_dyadicFloor p).comp hadd)
    exact hfl.edist tendsto_const_nhds
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ (hfin N).trans ?_)
  gcongr
  exact sum_le_tsum (range N)

/-- Deterministic 2D dyadic chaining inequality: for every continuous `f : C([0, 1]², ℝ)` and
`p₁, p₂ ∈ [0, 1]²` with `dist p₁ p₂ ≤ 2⁻ᵐ`, `edist (f p₁) (f p₂) ≤ 4 ∑_{r=0}^∞ edgeOscE f (m+r)`. -/
theorem edist_le_four_tsum_edgeOscE (f : C(I × I, ℝ)) {m : ℕ} {p₁ p₂ : I × I}
    (h : dist p₁ p₂ ≤ (2 : ℝ)⁻¹ ^ m) :
    edist (f p₁) (f p₂) ≤ 4 * ∑' r : ℕ, edgeOscE f (m + r) := by
  rw [Prod.dist_eq, max_le_iff] at h
  have hfloor : edist (f (dyadicFloor m p₁)) (f (dyadicFloor m p₂)) ≤ 2 * edgeOscE f m :=
    edist_grid_adj_le f (dyadicFloorIdx_le m p₁.1) (dyadicFloorIdx_le m p₂.1)
      (dyadicFloorIdx_le m p₁.2) (dyadicFloorIdx_le m p₂.2)
      (dyadicFloorIdx_close h.1) (dyadicFloorIdx_close h.2)
  have htail : ∑' r : ℕ, edgeOscE f (m + r) =
      edgeOscE f m + ∑' r : ℕ, edgeOscE f (m + 1 + r) := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
    · cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ', add_comm, add_zero]
        refine le_iSup_of_le N (add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ ?_))
        rw [show m + (r + 1) = m + 1 + r by omega]
    · refine le_iSup_of_le (N + 1) ?_
      rw [Finset.sum_range_succ', add_zero, add_comm (∑ _ ∈ _, _)]
      exact add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ by
        rw [show m + 1 + r = m + (r + 1) by omega])
  set A := edgeOscE f m
  set B := ∑' r : ℕ, edgeOscE f (m + 1 + r)
  calc edist (f p₁) (f p₂)
      ≤ edist (f p₁) (f (dyadicFloor m p₁)) +
        (edist (f (dyadicFloor m p₁)) (f (dyadicFloor m p₂)) +
          edist (f (dyadicFloor m p₂)) (f p₂)) :=
        (edist_triangle _ (f (dyadicFloor m p₁)) _).trans
          (add_le_add le_rfl (edist_triangle _ (f (dyadicFloor m p₂)) _))
    _ ≤ 2 * B + (2 * A + 2 * B) := by
        refine add_le_add (edist_sub_dyadicFloor_le f m p₁)
          (add_le_add hfloor ?_)
        rw [edist_comm]; exact edist_sub_dyadicFloor_le f m p₂
    _ ≤ 4 * (A + B) := by
        have h2B : (2 : ℝ≥0∞) * B + (2 * A + 2 * B) = 2 * A + (2 * B + 2 * B) := by
          rw [add_left_comm]
        have h4B : (2 : ℝ≥0∞) * B + 2 * B = 4 * B := by
          rw [← add_mul]; norm_num
        have h2A : (2 : ℝ≥0∞) * A ≤ 4 * A := by
          have : (2 : ℝ≥0∞) ≤ 4 := by norm_num
          gcongr
        rw [h2B, h4B, mul_add]
        exact add_le_add h2A le_rfl
    _ = 4 * ∑' r : ℕ, edgeOscE f (m + r) := by rw [← htail]

/-- Countable Minkowski inequality in `L^q` (`q ≥ 1`) for `ℝ≥0∞`-valued `AEMeasurable` functions. -/
theorem lintegral_rpow_tsum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 1 ≤ q) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ k, AEMeasurable (f k) μ) :
    (∫⁻ ω, (∑' k, f k ω) ^ q ∂μ) ^ (1 / q) ≤
      ∑' k, (∫⁻ ω, (f k ω) ^ q ∂μ) ^ (1 / q) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hfin : ∀ N : ℕ,
      (∫⁻ ω, (∑ k ∈ range N, f k ω) ^ q ∂μ) ^ (1 / q) ≤
        ∑ k ∈ range N, (∫⁻ ω, (f k ω) ^ q ∂μ) ^ (1 / q) := by
    intro N
    induction N with
    | zero => simp [hqpos]
    | succ N ih =>
      have hsum_meas : AEMeasurable (fun ω ↦ ∑ k ∈ range N, f k ω) μ :=
        Finset.aemeasurable_fun_sum (range N) fun k _ ↦ hf k
      have hadd := ENNReal.lintegral_Lp_add_le hsum_meas (hf N) hq
      simp only [Finset.sum_range_succ, Pi.add_apply] at hadd ⊢
      exact hadd.trans (add_le_add ih le_rfl)
  have hmono : Monotone fun N : ℕ ↦ fun ω ↦ (∑ k ∈ range N, f k ω) ^ q := by
    intro m n hmn ω
    exact ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hqpos.le
  have hmeasN : ∀ N : ℕ, AEMeasurable (fun ω ↦ (∑ k ∈ range N, f k ω) ^ q) μ := fun N ↦
    (Finset.aemeasurable_fun_sum (range N) fun k _ ↦ hf k).pow_const q
  have htsum : (fun ω ↦ (∑' k, f k ω) ^ q) = fun ω ↦ ⨆ N : ℕ, (∑ k ∈ range N, f k ω) ^ q := by
    ext ω
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hqpos]
  rw [htsum, lintegral_iSup' hmeasN (ae_of_all μ fun ω m n hmn ↦ hmono hmn ω),
    ENNReal.iSup_rpow_of_pos (one_div_pos.2 hqpos)]
  refine iSup_le fun N ↦ (hfin N).trans (sum_le_tsum (range N))

private lemma finset_sup_rpow_le_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞)
    {q : ℝ} (hq : 0 < q) : (s.sup g) ^ q ≤ ∑ x ∈ s, (g x) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hmax : (g a ⊔ s.sup g) ^ q ≤ (g a) ^ q + (s.sup g) ^ q := by
      rcases le_total (g a) (s.sup g) with h | h
      · rw [sup_eq_right.2 h]; exact le_add_self
      · rw [sup_eq_left.2 h]; exact le_self_add
    exact hmax.trans (add_le_add le_rfl ih)

private lemma aemeasurable_edgeOscE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → C(I × I, ℝ)} (hX : ∀ p : I × I, AEMeasurable (fun ω ↦ X ω p) μ) (k : ℕ) :
    AEMeasurable (fun ω ↦ edgeOscE (X ω) k) μ := by
  have hsup : ∀ (s : Finset ℕ) (g : ℕ → Ω → ℝ≥0∞),
      (∀ i ∈ s, AEMeasurable (g i) μ) → AEMeasurable (fun ω ↦ s.sup fun i ↦ g i ω) μ := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have : (fun ω ↦ (insert a s).sup fun i ↦ g i ω) =
          fun ω ↦ g a ω ⊔ s.sup fun i ↦ g i ω := by ext ω; exact Finset.sup_insert
      rw [this]
      exact (hg a (Finset.mem_insert_self a s)).sup
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hed : ∀ p₁ p₂ : I × I, AEMeasurable (fun ω ↦ edist (X ω p₁) (X ω p₂)) μ := fun p₁ p₂ ↦
    continuous_edist.measurable.comp_aemeasurable ((hX p₁).prodMk (hX p₂))
  have h1 : AEMeasurable (fun ω ↦ (range (2 ^ k)).sup fun i ↦ (range (2 ^ k + 1)).sup fun j ↦
      edist (X ω (dyadicCoord k i, dyadicCoord k j))
        (X ω (dyadicCoord k (i + 1), dyadicCoord k j))) μ :=
    hsup _ _ fun i _ ↦ hsup _ _ fun j _ ↦ hed _ _
  have h2 : AEMeasurable (fun ω ↦ (range (2 ^ k + 1)).sup fun i ↦ (range (2 ^ k)).sup fun j ↦
      edist (X ω (dyadicCoord k i, dyadicCoord k j))
        (X ω (dyadicCoord k i, dyadicCoord k (j + 1)))) μ :=
    hsup _ _ fun i _ ↦ hsup _ _ fun j _ ↦ hed _ _
  exact h1.sup h2

/-- Quantitative 2D dyadic chaining `L^q` bound on the tail sum `4 ∑_{r=0}^∞ edgeOscE (X ω) (m+r)`
from an increment moment condition `∫⁻ edist(X p₁, X p₂)^q ≤ C · dist(p₁, p₂)^β` with `β > 2`. -/
theorem lintegral_rpow_four_tsum_edgeOscE_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → C(I × I, ℝ)} (hX : ∀ p : I × I, AEMeasurable (fun ω ↦ X ω p) μ)
    {q β C : ℝ} (hq : 1 ≤ q) (hβ : 2 < β) (hC : 0 ≤ C)
    (hinc : ∀ p₁ p₂ : I × I,
      ∫⁻ ω, edist (X ω p₁) (X ω p₂) ^ q ∂μ ≤
        ENNReal.ofReal C * ENNReal.ofReal (dist p₁ p₂) ^ β) (m : ℕ) :
    ∫⁻ ω, (4 * ∑' r : ℕ, edgeOscE (X ω) (m + r)) ^ q ∂μ ≤
      ENNReal.ofReal
        ((4 : ℝ) ^ q * (4 * C) / (1 - (2 : ℝ) ^ ((2 - β) / q)) ^ q *
          ((2 : ℝ) ^ (2 - β)) ^ m) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hβpos : 0 < β := by linarith
  -- Level-k bound
  have hlevel : ∀ k : ℕ,
      ∫⁻ ω, edgeOscE (X ω) k ^ q ∂μ ≤
        ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (2 - β)) ^ k) := by
    intro k
    have hpt : ∀ ω, edgeOscE (X ω) k ^ q ≤
        (∑ i ∈ range (2 ^ k), ∑ j ∈ range (2 ^ k + 1),
          edist (X ω (dyadicCoord k i, dyadicCoord k j))
            (X ω (dyadicCoord k (i + 1), dyadicCoord k j)) ^ q) +
        (∑ i ∈ range (2 ^ k + 1), ∑ j ∈ range (2 ^ k),
          edist (X ω (dyadicCoord k i, dyadicCoord k j))
            (X ω (dyadicCoord k i, dyadicCoord k (j + 1))) ^ q) := by
      intro ω
      unfold edgeOscE
      have hsup2 : ∀ a b : ℝ≥0∞, (a ⊔ b) ^ q ≤ a ^ q + b ^ q := fun a b ↦ by
        rcases le_total a b with h | h
        · rw [sup_eq_right.2 h]; exact le_add_self
        · rw [sup_eq_left.2 h]; exact le_self_add
      refine (hsup2 _ _).trans (add_le_add ?_ ?_)
      · refine (finset_sup_rpow_le_sum _ _ hqpos).trans ?_
        exact Finset.sum_le_sum fun i _ ↦ finset_sup_rpow_le_sum _ _ hqpos
      · refine (finset_sup_rpow_le_sum _ _ hqpos).trans ?_
        exact Finset.sum_le_sum fun i _ ↦ finset_sup_rpow_le_sum _ _ hqpos
    have hed : ∀ p₁ p₂ : I × I, AEMeasurable (fun ω ↦ edist (X ω p₁) (X ω p₂) ^ q) μ :=
      fun p₁ p₂ ↦
        (continuous_edist.measurable.comp_aemeasurable ((hX p₁).prodMk (hX p₂))).pow_const q
    have hsum1 : ∫⁻ ω, (∑ i ∈ range (2 ^ k), ∑ j ∈ range (2 ^ k + 1),
        edist (X ω (dyadicCoord k i, dyadicCoord k j))
          (X ω (dyadicCoord k (i + 1), dyadicCoord k j)) ^ q) ∂μ ≤
        ((2 ^ k : ℕ) * (2 ^ k + 1 : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ^ β) := by
      rw [lintegral_finsetSum' _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hed _ _]
      calc ∑ i ∈ range (2 ^ k), ∫⁻ ω, (∑ j ∈ range (2 ^ k + 1),
              edist (X ω (dyadicCoord k i, dyadicCoord k j))
                (X ω (dyadicCoord k (i + 1), dyadicCoord k j)) ^ q) ∂μ
          = ∑ i ∈ range (2 ^ k), ∑ j ∈ range (2 ^ k + 1), ∫⁻ ω,
              edist (X ω (dyadicCoord k i, dyadicCoord k j))
                (X ω (dyadicCoord k (i + 1), dyadicCoord k j)) ^ q ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ lintegral_finsetSum' _ fun j _ ↦ hed _ _
        _ ≤ ∑ _i ∈ range (2 ^ k), ∑ _j ∈ range (2 ^ k + 1),
              (ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ^ β) := by
            refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hdist : dist (dyadicCoord k i, dyadicCoord k j)
                (dyadicCoord k (i + 1), dyadicCoord k j) = (2 : ℝ)⁻¹ ^ k := by
              rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg),
                dist_dyadicCoord_succ (Finset.mem_range.1 hi)]
            simpa [hdist] using hinc (dyadicCoord k i, dyadicCoord k j)
              (dyadicCoord k (i + 1), dyadicCoord k j)
        _ = _ := by simp [mul_assoc]
    have hsum2 : ∫⁻ ω, (∑ i ∈ range (2 ^ k + 1), ∑ j ∈ range (2 ^ k),
        edist (X ω (dyadicCoord k i, dyadicCoord k j))
          (X ω (dyadicCoord k i, dyadicCoord k (j + 1))) ^ q) ∂μ ≤
        ((2 ^ k + 1 : ℕ) * (2 ^ k : ℕ) : ℝ≥0∞) *
          (ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ^ β) := by
      rw [lintegral_finsetSum' _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦ hed _ _]
      calc ∑ i ∈ range (2 ^ k + 1), ∫⁻ ω, (∑ j ∈ range (2 ^ k),
              edist (X ω (dyadicCoord k i, dyadicCoord k j))
                (X ω (dyadicCoord k i, dyadicCoord k (j + 1))) ^ q) ∂μ
          = ∑ i ∈ range (2 ^ k + 1), ∑ j ∈ range (2 ^ k), ∫⁻ ω,
              edist (X ω (dyadicCoord k i, dyadicCoord k j))
                (X ω (dyadicCoord k i, dyadicCoord k (j + 1))) ^ q ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ lintegral_finsetSum' _ fun j _ ↦ hed _ _
        _ ≤ ∑ _i ∈ range (2 ^ k + 1), ∑ _j ∈ range (2 ^ k),
              (ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ^ β) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
            have hdist : dist (dyadicCoord k i, dyadicCoord k j)
                (dyadicCoord k i, dyadicCoord k (j + 1)) = (2 : ℝ)⁻¹ ^ k := by
              rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg),
                dist_dyadicCoord_succ (Finset.mem_range.1 hj)]
            simpa [hdist] using hinc (dyadicCoord k i, dyadicCoord k j)
              (dyadicCoord k i, dyadicCoord k (j + 1))
        _ = _ := by simp [mul_assoc]
    have hcount : ((2 ^ k : ℕ) * (2 ^ k + 1 : ℕ) : ℝ≥0∞) +
        ((2 ^ k + 1 : ℕ) * (2 ^ k : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ (2 : ℝ)) ^ k) := by
      have hnat : (2 ^ k) * (2 ^ k + 1) + (2 ^ k + 1) * (2 ^ k) ≤ 4 * 4 ^ k := by
        have h1 : 2 ^ k + 1 ≤ 2 * 2 ^ k := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
        have h4 : (2 ^ k) * (2 ^ k) = 4 ^ k := by rw [← mul_pow]; norm_num
        nlinarith
      have hcast : ((2 ^ k : ℕ) * (2 ^ k + 1 : ℕ) : ℝ≥0∞) +
          ((2 ^ k + 1 : ℕ) * (2 ^ k : ℕ) : ℝ≥0∞) =
          (((2 ^ k) * (2 ^ k + 1) + (2 ^ k + 1) * (2 ^ k) : ℕ) : ℝ≥0∞) := by push_cast; rfl
      rw [hcast, ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hreal : (((2 ^ k) * (2 ^ k + 1) + (2 ^ k + 1) * (2 ^ k) : ℕ) : ℝ) ≤
          ((4 * 4 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      refine hreal.trans_eq ?_
      push_cast
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    calc ∫⁻ ω, edgeOscE (X ω) k ^ q ∂μ
        ≤ ∫⁻ ω, ((∑ i ∈ range (2 ^ k), ∑ j ∈ range (2 ^ k + 1),
            edist (X ω (dyadicCoord k i, dyadicCoord k j))
              (X ω (dyadicCoord k (i + 1), dyadicCoord k j)) ^ q) +
          (∑ i ∈ range (2 ^ k + 1), ∑ j ∈ range (2 ^ k),
            edist (X ω (dyadicCoord k i, dyadicCoord k j))
              (X ω (dyadicCoord k i, dyadicCoord k (j + 1))) ^ q)) ∂μ := lintegral_mono hpt
      _ = (∫⁻ ω, (∑ i ∈ range (2 ^ k), ∑ j ∈ range (2 ^ k + 1),
            edist (X ω (dyadicCoord k i, dyadicCoord k j))
              (X ω (dyadicCoord k (i + 1), dyadicCoord k j)) ^ q) ∂μ) +
          (∫⁻ ω, (∑ i ∈ range (2 ^ k + 1), ∑ j ∈ range (2 ^ k),
            edist (X ω (dyadicCoord k i, dyadicCoord k j))
              (X ω (dyadicCoord k i, dyadicCoord k (j + 1))) ^ q) ∂μ) :=
          lintegral_add_left'
            (Finset.aemeasurable_fun_sum _ fun i _ ↦
              Finset.aemeasurable_fun_sum _ fun j _ ↦ hed _ _) _
      _ ≤ (((2 ^ k : ℕ) * (2 ^ k + 1 : ℕ) : ℝ≥0∞) +
            ((2 ^ k + 1 : ℕ) * (2 ^ k : ℕ) : ℝ≥0∞)) *
            (ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) ^ β) := by
          rw [add_mul]; exact add_le_add hsum1 hsum2
      _ ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ (2 : ℝ)) ^ k) *
            (ENNReal.ofReal C * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ β)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hβpos.le]
          gcongr
      _ = ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (2 - β)) ^ k) := by
          rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : ((2 : ℝ)⁻¹ ^ k) ^ β = ((2 : ℝ) ^ (-β)) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            congr 1; ring
          rw [hpow, show 4 * ((2 : ℝ) ^ (2 : ℝ)) ^ k * (C * ((2 : ℝ) ^ (-β)) ^ k) =
            4 * C * (((2 : ℝ) ^ (2 : ℝ)) ^ k * ((2 : ℝ) ^ (-β)) ^ k) by ring, ← mul_pow,
            ← Real.rpow_add two_pos, sub_eq_add_neg]
  -- Apply countable Minkowski and sum the geometric series
  let r : ℝ := (2 : ℝ) ^ ((2 - β) / q)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) hqpos)
  have h1mr : 0 < 1 - r := sub_pos.2 hr_lt1
  have hmink := lintegral_rpow_tsum_le hq (f := fun j ω ↦ edgeOscE (X ω) (m + j))
    (fun j ↦ aemeasurable_edgeOscE hX (m + j))
  have hgeom : ∑' j : ℕ, (∫⁻ ω, edgeOscE (X ω) (m + j) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal ((4 * C) ^ (1 / q) * r ^ m / (1 - r)) := by
    have hterm : ∀ j : ℕ, (∫⁻ ω, edgeOscE (X ω) (m + j) ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal ((4 * C) ^ (1 / q) * r ^ m) * ENNReal.ofReal (r ^ j) := by
      intro j
      refine (ENNReal.rpow_le_rpow (hlevel (m + j)) (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow_r : ∀ n : ℕ, (((2 : ℝ) ^ (2 - β)) ^ n) ^ (1 / q) = r ^ n := fun n ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [Real.mul_rpow (by positivity) (by positivity), pow_add,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), hpow_r m, hpow_r j]
      ring
    calc ∑' j : ℕ, (∫⁻ ω, edgeOscE (X ω) (m + j) ^ q ∂μ) ^ (1 / q)
        ≤ ∑' j : ℕ, ENNReal.ofReal ((4 * C) ^ (1 / q) * r ^ m) * ENNReal.ofReal (r ^ j) :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal ((4 * C) ^ (1 / q) * r ^ m) * ∑' j : ℕ, ENNReal.ofReal (r ^ j) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((4 * C) ^ (1 / q) * r ^ m) * ENNReal.ofReal (1 - r)⁻¹ := by
          congr 1
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
            (summable_geometric_of_lt_one hr_pos.le hr_lt1),
            tsum_geometric_of_lt_one hr_pos.le hr_lt1]
      _ = ENNReal.ofReal ((4 * C) ^ (1 / q) * r ^ m / (1 - r)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
  have hpow_q := ENNReal.rpow_le_rpow (hmink.trans hgeom) hqpos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hqpos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hqpos.le] at hpow_q
  have h4pull : ∫⁻ ω, (4 * ∑' j : ℕ, edgeOscE (X ω) (m + j)) ^ q ∂μ =
      (4 : ℝ≥0∞) ^ q * ∫⁻ ω, (∑' j : ℕ, edgeOscE (X ω) (m + j)) ^ q ∂μ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hqpos.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hqpos.le (by simp)).ne
  rw [h4pull]
  calc (4 : ℝ≥0∞) ^ q * ∫⁻ ω, (∑' j : ℕ, edgeOscE (X ω) (m + j)) ^ q ∂μ
      ≤ ENNReal.ofReal ((4 : ℝ) ^ q) *
          ENNReal.ofReal (((4 * C) ^ (1 / q) * r ^ m / (1 - r)) ^ q) := by
        rw [show (4 : ℝ≥0∞) ^ q = ENNReal.ofReal ((4 : ℝ) ^ q) by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) hqpos.le]]
        gcongr
    _ = ENNReal.ofReal ((4 : ℝ) ^ q * (4 * C) / (1 - r) ^ q * ((2 : ℝ) ^ (2 - β)) ^ m) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow (by positivity) h1mr.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hqpos.ne', Real.rpow_one]
        have hrq : (r ^ m) ^ q = ((2 : ℝ) ^ (2 - β)) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          congr 1; field_simp [hqpos.ne']
        rw [hrq]; ring

/-- **Uniform 2D continuity-modulus tail bound** matching `TauCeti`'s tightness criterion
`isTightMeasureSet_of_map_eval_of_continuity_modulus`. -/
theorem dyadic_chaining_2d_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → C(I × I, ℝ)} (hX : ∀ p : I × I, AEMeasurable (fun ω ↦ X ω p) μ)
    {q β C : ℝ} (hq : 1 ≤ q) (hβ : 2 < β) (hC : 0 ≤ C)
    (hinc : ∀ p₁ p₂ : I × I,
      ∫⁻ ω, edist (X ω p₁) (X ω p₂) ^ q ∂μ ≤
        ENNReal.ofReal C * ENNReal.ofReal (dist p₁ p₂) ^ β)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    μ {ω | ∃ p₁ p₂ : I × I, dist p₁ p₂ < (2 : ℝ)⁻¹ ^ m ∧ η ≤ dist (X ω p₁) (X ω p₂)} ≤
      ENNReal.ofReal
        ((4 : ℝ) ^ q * (4 * C) / (η ^ q * (1 - (2 : ℝ) ^ ((2 - β) / q)) ^ q) *
          ((2 : ℝ) ^ (2 - β)) ^ m) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let S : Ω → ℝ≥0∞ := fun ω ↦ (4 * ∑' r : ℕ, edgeOscE (X ω) (m + r)) ^ q
  have hS_meas : AEMeasurable S μ :=
    ((AEMeasurable.tsum fun r ↦ aemeasurable_edgeOscE hX (m + r)).const_mul 4).pow_const q
  have hsub : {ω | ∃ p₁ p₂ : I × I, dist p₁ p₂ < (2 : ℝ)⁻¹ ^ m ∧ η ≤ dist (X ω p₁) (X ω p₂)} ⊆
      {ω | ENNReal.ofReal (η ^ q) ≤ S ω} := by
    rintro ω ⟨p₁, p₂, hdist, hosc⟩
    simp only [Set.mem_ofPred_eq, S]
    rw [← ENNReal.ofReal_rpow_of_pos hη]
    refine ENNReal.rpow_le_rpow ?_ hqpos.le
    calc ENNReal.ofReal η ≤ ENNReal.ofReal (dist (X ω p₁) (X ω p₂)) :=
          ENNReal.ofReal_le_ofReal hosc
      _ = edist (X ω p₁) (X ω p₂) := (edist_dist _ _).symm
      _ ≤ 4 * ∑' r : ℕ, edgeOscE (X ω) (m + r) :=
          edist_le_four_tsum_edgeOscE (X ω) hdist.le
  have hmarkov := mul_meas_ge_le_lintegral₀ hS_meas (ENNReal.ofReal (η ^ q))
  have hηq_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (η ^ q) := ENNReal.ofReal_pos.2 (by positivity)
  have hle : μ {ω | ENNReal.ofReal (η ^ q) ≤ S ω} ≤
      (ENNReal.ofReal (η ^ q))⁻¹ * ∫⁻ ω, S ω ∂μ := by
    calc μ {ω | ENNReal.ofReal (η ^ q) ≤ S ω}
        = (ENNReal.ofReal (η ^ q))⁻¹ *
            (ENNReal.ofReal (η ^ q) * μ {ω | ENNReal.ofReal (η ^ q) ≤ S ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hηq_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (η ^ q))⁻¹ * ∫⁻ ω, S ω ∂μ := by gcongr
  calc μ {ω | ∃ p₁ p₂ : I × I, dist p₁ p₂ < (2 : ℝ)⁻¹ ^ m ∧ η ≤ dist (X ω p₁) (X ω p₂)}
      ≤ μ {ω | ENNReal.ofReal (η ^ q) ≤ S ω} := measure_mono hsub
    _ ≤ (ENNReal.ofReal (η ^ q))⁻¹ * ∫⁻ ω, S ω ∂μ := hle
    _ ≤ (ENNReal.ofReal (η ^ q))⁻¹ * ENNReal.ofReal
          ((4 : ℝ) ^ q * (4 * C) / (1 - (2 : ℝ) ^ ((2 - β) / q)) ^ q *
            ((2 : ℝ) ^ (2 - β)) ^ m) := by
        have hb := lintegral_rpow_four_tsum_edgeOscE_le hX hq hβ hC hinc m
        gcongr
    _ = ENNReal.ofReal
          ((4 : ℝ) ^ q * (4 * C) / (η ^ q * (1 - (2 : ℝ) ^ ((2 - β) / q)) ^ q) *
            ((2 : ℝ) ^ (2 - β)) ^ m) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **2D chaining supremum `L^q` moment bound**: controls `∫⁻ (⨆ p ∈ [0,1]², |X(p)|)^q` by the
origin moment plus the increment moment constant. -/
theorem dyadic_chaining_2d_sup_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → C(I × I, ℝ)} (hX : ∀ p : I × I, AEMeasurable (fun ω ↦ X ω p) μ)
    {q β C : ℝ} (hq : 1 ≤ q) (hβ : 2 < β) (hC : 0 ≤ C)
    (hinc : ∀ p₁ p₂ : I × I,
      ∫⁻ ω, edist (X ω p₁) (X ω p₂) ^ q ∂μ ≤
        ENNReal.ofReal C * ENNReal.ofReal (dist p₁ p₂) ^ β) :
    ∫⁻ ω, (⨆ p : I × I, ENNReal.ofReal |X ω p|) ^ q ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ q) *
        ((∫⁻ ω, ENNReal.ofReal |X ω (0, 0)| ^ q ∂μ) +
          ENNReal.ofReal ((4 : ℝ) ^ q * (4 * C) / (1 - (2 : ℝ) ^ ((2 - β) / q)) ^ q)) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hdom : ∀ ω, (⨆ p : I × I, ENNReal.ofReal |X ω p|) ^ q ≤
      (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal |X ω (0, 0)| ^ q +
        (4 * ∑' r : ℕ, edgeOscE (X ω) r) ^ q) := by
    intro ω
    have hsup : (⨆ p : I × I, ENNReal.ofReal |X ω p|) ≤
        ENNReal.ofReal |X ω (0, 0)| + 4 * ∑' r : ℕ, edgeOscE (X ω) r := by
      refine iSup_le fun p ↦ ?_
      have hdist : dist p (0, 0) ≤ (2 : ℝ)⁻¹ ^ 0 := by
        rw [pow_zero, Prod.dist_eq, max_le_iff]
        constructor
        · rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg p.1.2.1]
          exact p.1.2.2
        · rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg p.2.2.1]
          exact p.2.2.2
      have htri : ENNReal.ofReal |X ω p| ≤
          ENNReal.ofReal |X ω (0, 0)| + edist (X ω p) (X ω (0, 0)) := by
        rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [abs_sub_abs_le_abs_sub (X ω p) (X ω (0, 0))]
      refine htri.trans (add_le_add le_rfl ?_)
      simpa using edist_le_four_tsum_edgeOscE (X ω) hdist
    calc (⨆ p : I × I, ENNReal.ofReal |X ω p|) ^ q
        ≤ (ENNReal.ofReal |X ω (0, 0)| + 4 * ∑' r : ℕ, edgeOscE (X ω) r) ^ q :=
          ENNReal.rpow_le_rpow hsup hqpos.le
      _ ≤ (2 * max (ENNReal.ofReal |X ω (0, 0)|) (4 * ∑' r : ℕ, edgeOscE (X ω) r)) ^ q := by
          refine ENNReal.rpow_le_rpow ?_ hqpos.le
          rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = (2 : ℝ≥0∞) ^ q * max (ENNReal.ofReal |X ω (0, 0)|)
            (4 * ∑' r : ℕ, edgeOscE (X ω) r) ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hqpos.le
      _ ≤ (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal |X ω (0, 0)| ^ q +
            (4 * ∑' r : ℕ, edgeOscE (X ω) r) ^ q) := by
          gcongr
          rcases le_total (ENNReal.ofReal |X ω (0, 0)|) (4 * ∑' r : ℕ, edgeOscE (X ω) r) with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add
  have hmeas0 : AEMeasurable (fun ω ↦ ENNReal.ofReal |X ω (0, 0)| ^ q) μ :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable)).comp_aemeasurable
      (hX (0, 0)) |>.pow_const q
  have h2eq : (2 : ℝ≥0∞) ^ q = ENNReal.ofReal ((2 : ℝ) ^ q) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hqpos.le]
  have htail0 := lintegral_rpow_four_tsum_edgeOscE_le hX hq hβ hC hinc 0
  simp only [zero_add, pow_zero, mul_one] at htail0
  calc ∫⁻ ω, (⨆ p : I × I, ENNReal.ofReal |X ω p|) ^ q ∂μ
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ q * (ENNReal.ofReal |X ω (0, 0)| ^ q +
          (4 * ∑' r : ℕ, edgeOscE (X ω) r) ^ q) ∂μ := lintegral_mono hdom
    _ = ENNReal.ofReal ((2 : ℝ) ^ q) *
          ((∫⁻ ω, ENNReal.ofReal |X ω (0, 0)| ^ q ∂μ) +
            ∫⁻ ω, (4 * ∑' r : ℕ, edgeOscE (X ω) r) ^ q ∂μ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hqpos.le (by simp)).ne,
          lintegral_add_left' hmeas0, h2eq]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
          ((∫⁻ ω, ENNReal.ofReal |X ω (0, 0)| ^ q ∂μ) +
            ENNReal.ofReal ((4 : ℝ) ^ q * (4 * C) / (1 - (2 : ℝ) ^ ((2 - β) / q)) ^ q)) := by
        gcongr

end DyadicChaining

end ProbabilityTheory.Shiga
