module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Tactic.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Srinivasan's Level-Set Dependent Pair-Rounding

This module defines Srinivasan's (2001) recursive level-set dependent pair-rounding distribution
`PaperLib.ProbabilityTheory.levelSetRoundPMF` on `Fin m → Bool` for `p : Fin m → ℝ` with
`p i ∈ [0, 1]`, proving support-level and probability-`1` sum preservation, exact coordinate
marginals, and separation from independent Bernoulli rounding.

## Main definitions

* `PaperLib.ProbabilityTheory.boolCoinPMF`: Boolean Bernoulli PMF with parameter `q ∈ [0, 1]`.
* `PaperLib.ProbabilityTheory.seeSawProb`, `PaperLib.ProbabilityTheory.seeSawWeight`,
  `PaperLib.ProbabilityTheory.seeSawVec`: one-step see-saw reduction parameters and reduced vector.
* `PaperLib.ProbabilityTheory.seeSawLiftPos`, `PaperLib.ProbabilityTheory.seeSawLiftNeg`:
  positive and negative coupling lifts `(Fin (m + 1) → Bool) → (Fin (m + 2) → Bool)`.
* `PaperLib.ProbabilityTheory.levelSetRoundPMF`: recursive level-set dependent pair-rounding PMF.

## Main results

* `PaperLib.ProbabilityTheory.integral_levelSetRoundPMF_succ_succ`: one-step expectation
  disintegration.
* `PaperLib.ProbabilityTheory.mem_Icc_floor_ceil_of_mem_support_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.card_filter_eq_of_mem_support_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.measureReal_card_filter_eq_one_of_sum_eq_levelSetRoundPMF`:
  support-level and probability-`1` sum preservation.
* `PaperLib.ProbabilityTheory.integral_ite_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.measureReal_true_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.measureReal_false_levelSetRoundPMF`,
  `PaperLib.ProbabilityTheory.integral_sum_mul_ite_levelSetRoundPMF`: exact coordinate marginals
  and weighted linear expectations.
* `PaperLib.ProbabilityTheory.exists_fin_two_levelSetRoundPMF_separation`: separation from
  independent Bernoulli rounding at `m = 2`.

## References

* A. Srinivasan, *Distributions on level-sets with applications to approximation algorithms*,
  Proceedings of the 42nd IEEE Symposium on Foundations of Computer Science (FOCS), 2001,
  pp. 588–597, doi:10.1109/SFCS.2001.959935.

## Tags

dependent rounding, level-set rounding, randomized rounding, probability mass function
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Boolean Bernoulli coin PMF -/

section BoolCoin

/-- Boolean Bernoulli probability mass function on `Bool` with success parameter `q ∈ [0, 1]`,
assigning `ENNReal.ofReal q` to `true` and `ENNReal.ofReal (1 - q)` to `false`. -/
noncomputable def boolCoinPMF (q : ℝ) (hq : q ∈ Set.Icc 0 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2), add_sub_cancel, ENNReal.ofReal_one])

/-- Evaluation formula for `boolCoinPMF`. -/
theorem boolCoinPMF_apply (q : ℝ) (hq : q ∈ Set.Icc 0 1) (b : Bool) :
    boolCoinPMF q hq b = if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := by rfl

/-- Expectation of `f : Bool → ℝ` under `(boolCoinPMF q hq).toMeasure`. -/
theorem integral_boolCoinPMF (q : ℝ) (hq : q ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    ∫ b, f b ∂(boolCoinPMF q hq).toMeasure = q * f true + (1 - q) * f false := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp [boolCoinPMF_apply, smul_eq_mul, ENNReal.toReal_ofReal hq.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]

private lemma integral_bind_bool {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (π : PMF Bool) (κ : Bool → PMF β) (f : β → ℝ) :
    ∫ b, f b ∂(π.bind κ).toMeasure =
      (π true).toReal * (∫ b, f b ∂(κ true).toMeasure) +
        (π false).toReal * (∫ b, f b ∂(κ false).toMeasure) := by
  let _ := Fintype.ofFinite β
  simp_rw [PMF.integral_eq_sum, smul_eq_mul]
  have hpoint (b : β) : ((π.bind κ) b).toReal * f b =
      (π true).toReal * ((κ true b).toReal * f b) +
        (π false).toReal * ((κ false b).toReal * f b) := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (ENNReal.mul_ne_top (π.apply_ne_top _) ((κ true).apply_ne_top _))
        (ENNReal.mul_ne_top (π.apply_ne_top _) ((κ false).apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]

end BoolCoin

/-! ### See-saw reduction parameters and coupling lifts -/

section SeeSaw

/-- One-step see-saw residual probability `ρ(a, b) = a + b` if `a + b ≤ 1`, and `a + b - 1` if
`1 < a + b`. -/
@[expose] noncomputable def seeSawProb (a b : ℝ) : ℝ :=
  if a + b ≤ 1 then a + b else a + b - 1

/-- Evaluation of `seeSawProb` when `a + b ≤ 1`. -/
theorem seeSawProb_of_add_le_one {a b : ℝ} (h : a + b ≤ 1) : seeSawProb a b = a + b := by
  rw [seeSawProb]; simp [h]

/-- Evaluation of `seeSawProb` when `1 < a + b`. -/
theorem seeSawProb_of_one_lt_add {a b : ℝ} (h : 1 < a + b) : seeSawProb a b = a + b - 1 := by
  rw [seeSawProb]; simp [not_le.mpr h]

/-- Whenever `a, b ∈ [0, 1]`, the see-saw residual probability `seeSawProb a b` lies in `[0, 1]`. -/
theorem seeSawProb_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    seeSawProb a b ∈ Set.Icc 0 1 := by
  rw [seeSawProb]; split_ifs with h
  · exact ⟨add_nonneg ha.1 hb.1, h⟩
  · exact ⟨by linarith, by linarith [ha.2, hb.2]⟩

/-- One-step see-saw mixing weight `α(a, b) ∈ [0, 1]` giving the probability of selecting the
positive coupling lift `seeSawLiftPos`. -/
@[expose] noncomputable def seeSawWeight (a b : ℝ) : ℝ :=
  if a + b ≤ 1 then if a + b = 0 then 0 else a / (a + b)
  else if a + b = 2 then 1 else (1 - b) / (2 - a - b)

/-- Evaluation of `seeSawWeight` in the low-sum regime `a + b ≤ 1` with `a + b ≠ 0`. -/
theorem seeSawWeight_of_add_le_one {a b : ℝ} (h : a + b ≤ 1) (h0 : a + b ≠ 0) :
    seeSawWeight a b = a / (a + b) := by
  rw [seeSawWeight]; simp [h, h0]

/-- Evaluation of `seeSawWeight` at the upper boundary `a + b = 2`. -/
theorem seeSawWeight_of_add_eq_two {a b : ℝ} (h : a + b = 2) :
    seeSawWeight a b = 1 := by
  rw [seeSawWeight]; simp [h]

/-- Evaluation of `seeSawWeight` in the high-sum regime `1 < a + b` with `a + b ≠ 2`. -/
theorem seeSawWeight_of_one_lt_add_of_ne_two {a b : ℝ} (h : 1 < a + b) (h2 : a + b ≠ 2) :
    seeSawWeight a b = (1 - b) / (2 - a - b) := by
  rw [seeSawWeight]; simp [not_le.mpr h, h2]

/-- Whenever `a, b ∈ [0, 1]`, the see-saw mixing weight `seeSawWeight a b` lies in `[0, 1]`. -/
theorem seeSawWeight_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    seeSawWeight a b ∈ Set.Icc 0 1 := by
  rw [seeSawWeight]; split_ifs with hle h0 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha.1 hb.1) (Ne.symm h0)
    exact ⟨div_nonneg ha.1 hpos.le, (div_le_one hpos).mpr (by linarith [hb.1])⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hden : 0 < 2 - a - b := by
      have : a + b < 2 := lt_of_le_of_ne (by linarith [ha.2, hb.2]) h2; linarith
    exact ⟨div_nonneg (sub_nonneg.mpr hb.2) hden.le, (div_le_one hden).mpr (by linarith [ha.2])⟩

/-- First coordinate marginal identity in the low-sum regime `a + b ≤ 1`:
`seeSawWeight a b * seeSawProb a b = a`. -/
theorem seeSawWeight_mul_seeSawProb_of_add_le_one {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (h : a + b ≤ 1) :
    seeSawWeight a b * seeSawProb a b = a := by
  rw [seeSawWeight, seeSawProb_of_add_le_one h]; simp only [h, ↓reduceIte]
  split_ifs with h0
  · linarith [ha.1, hb.1]
  · exact div_mul_cancel₀ a h0

/-- Second coordinate marginal identity in the low-sum regime `a + b ≤ 1`:
`(1 - seeSawWeight a b) * seeSawProb a b = b`. -/
theorem one_sub_seeSawWeight_mul_seeSawProb_of_add_le_one {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (h : a + b ≤ 1) :
    (1 - seeSawWeight a b) * seeSawProb a b = b := by
  have h1 := seeSawWeight_mul_seeSawProb_of_add_le_one ha hb h
  rw [seeSawProb_of_add_le_one h] at h1 ⊢; linarith

/-- First coordinate marginal identity in the high-sum regime `1 < a + b`:
`seeSawWeight a b + (1 - seeSawWeight a b) * seeSawProb a b = a`. -/
theorem seeSawWeight_add_mul_seeSawProb_of_one_lt_add {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (h : 1 < a + b) :
    seeSawWeight a b + (1 - seeSawWeight a b) * seeSawProb a b = a := by
  rw [seeSawWeight, seeSawProb_of_one_lt_add h]; simp only [not_le.mpr h, ↓reduceIte]
  split_ifs with h2
  · linarith [ha.2, hb.2]
  · have hden : 2 - a - b ≠ 0 := fun hzero ↦ h2 (by linarith)
    field_simp [hden]; ring

/-- Second coordinate marginal identity in the high-sum regime `1 < a + b`:
`seeSawWeight a b * seeSawProb a b + (1 - seeSawWeight a b) = b`. -/
theorem seeSawWeight_mul_seeSawProb_add_of_one_lt_add {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (h : 1 < a + b) :
    seeSawWeight a b * seeSawProb a b + (1 - seeSawWeight a b) = b := by
  have h1 := seeSawWeight_add_mul_seeSawProb_of_one_lt_add ha hb h
  rw [seeSawProb_of_one_lt_add h] at h1 ⊢; linarith

/-- Reduced `(m + 1)`-dimensional marginal vector obtained from `p : Fin (m + 2) → ℝ` by replacing
`(p 0, p 1)` with `seeSawProb (p 0) (p 1)` and preserving `(p 2, ..., p (m + 1))`. -/
@[expose] noncomputable def seeSawVec {m : ℕ} (p : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (seeSawProb (p 0) (p 1)) (fun k ↦ p k.succ.succ)

/-- Leading coordinate of `seeSawVec p`. -/
@[simp, grind =]
theorem seeSawVec_zero {m : ℕ} (p : Fin (m + 2) → ℝ) :
    seeSawVec p 0 = seeSawProb (p 0) (p 1) := rfl

/-- Tail coordinates of `seeSawVec p`. -/
@[simp, grind =]
theorem seeSawVec_succ {m : ℕ} (p : Fin (m + 2) → ℝ) (k : Fin m) :
    seeSawVec p k.succ = p k.succ.succ := rfl

/-- If every entry of `p : Fin (m + 2) → ℝ` lies in `[0, 1]`, so does every entry of
`seeSawVec p`. -/
theorem seeSawVec_mem_Icc {m : ℕ} {p : Fin (m + 2) → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ∀ j, seeSawVec p j ∈ Set.Icc 0 1 :=
  Fin.cases (seeSawProb_mem_Icc (hp 0) (hp 1)) (fun k ↦ hp k.succ.succ)

/-- Fractional sum invariance across one see-saw reduction step:
`∑ i, p i = (if 1 < p 0 + p 1 then 1 else 0) + ∑ j, seeSawVec p j`. -/
theorem sum_eq_add_sum_seeSawVec {m : ℕ} (p : Fin (m + 2) → ℝ) :
    ∑ i, p i = (if 1 < p 0 + p 1 then (1 : ℝ) else 0) + ∑ j, seeSawVec p j := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, seeSawVec_zero, seeSawVec_succ]
  by_cases h1 : 1 < p 0 + p 1
  · simp only [h1, ↓reduceIte, seeSawProb_of_one_lt_add h1]; ring
  · simp only [h1, ↓reduceIte, seeSawProb_of_add_le_one (le_of_not_gt h1)]; ring

/-- Positive coupling lift `(Fin (m + 1) → Bool) → (Fin (m + 2) → Bool)` placing `(true, z 0)` on
`(0, 1)` when `high = true` and `(z 0, false)` when `high = false`. -/
@[expose] def seeSawLiftPos {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) : Fin (m + 2) → Bool :=
  if high then Fin.cons true (Fin.cons (z 0) (fun k ↦ z k.succ))
  else Fin.cons (z 0) (Fin.cons false (fun k ↦ z k.succ))

/-- Negative coupling lift `(Fin (m + 1) → Bool) → (Fin (m + 2) → Bool)` placing `(z 0, true)` on
`(0, 1)` when `high = true` and `(false, z 0)` when `high = false`. -/
@[expose] def seeSawLiftNeg {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) : Fin (m + 2) → Bool :=
  if high then Fin.cons (z 0) (Fin.cons true (fun k ↦ z k.succ))
  else Fin.cons false (Fin.cons (z 0) (fun k ↦ z k.succ))

/-- Coordinate `0` of `seeSawLiftPos`. -/
@[simp, grind =]
theorem seeSawLiftPos_zero {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    seeSawLiftPos high z 0 = if high then true else z 0 := by cases high <;> rfl

/-- Coordinate `1` of `seeSawLiftPos`. -/
@[simp, grind =]
theorem seeSawLiftPos_one {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    seeSawLiftPos high z 1 = if high then z 0 else false := by cases high <;> rfl

/-- Tail coordinates of `seeSawLiftPos`. -/
@[simp, grind =]
theorem seeSawLiftPos_succ_succ {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) (k : Fin m) :
    seeSawLiftPos high z k.succ.succ = z k.succ := by cases high <;> rfl

/-- Coordinate `0` of `seeSawLiftNeg`. -/
@[simp, grind =]
theorem seeSawLiftNeg_zero {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    seeSawLiftNeg high z 0 = if high then z 0 else false := by cases high <;> rfl

/-- Coordinate `1` of `seeSawLiftNeg`. -/
@[simp, grind =]
theorem seeSawLiftNeg_one {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    seeSawLiftNeg high z 1 = if high then true else z 0 := by cases high <;> rfl

/-- Tail coordinates of `seeSawLiftNeg`. -/
@[simp, grind =]
theorem seeSawLiftNeg_succ_succ {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) (k : Fin m) :
    seeSawLiftNeg high z k.succ.succ = z k.succ := by cases high <;> rfl

/-- At coordinate `0`, `seeSawLiftNeg high z 0 ≤ seeSawLiftPos high z 0`. -/
theorem seeSawLiftNeg_zero_le_seeSawLiftPos_zero {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    seeSawLiftNeg high z 0 ≤ seeSawLiftPos high z 0 := by
  cases high <;> cases h0 : z 0 <;> simp [h0]

/-- At coordinate `1`, `seeSawLiftPos high z 1 ≤ seeSawLiftNeg high z 1`. -/
theorem seeSawLiftPos_one_le_seeSawLiftNeg_one {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    seeSawLiftPos high z 1 ≤ seeSawLiftNeg high z 1 := by
  cases high <;> cases h0 : z 0 <;> simp [h0]

/-- Hamming weight identity for `seeSawLiftPos`:
`|seeSawLiftPos high z| = (if high then 1 else 0) + |z|`. -/
theorem card_filter_seeSawLiftPos {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    (Finset.univ.filter fun i ↦ seeSawLiftPos high z i = true).card =
      (if high then 1 else 0) + (Finset.univ.filter fun j ↦ z j = true).card := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, seeSawLiftPos_zero, seeSawLiftPos_one, seeSawLiftPos_succ_succ]
  cases high <;> cases z 0 <;> simp

/-- Hamming weight identity for `seeSawLiftNeg`:
`|seeSawLiftNeg high z| = (if high then 1 else 0) + |z|`. -/
theorem card_filter_seeSawLiftNeg {m : ℕ} (high : Bool) (z : Fin (m + 1) → Bool) :
    (Finset.univ.filter fun i ↦ seeSawLiftNeg high z i = true).card =
      (if high then 1 else 0) + (Finset.univ.filter fun j ↦ z j = true).card := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, seeSawLiftNeg_zero, seeSawLiftNeg_one, seeSawLiftNeg_succ_succ]
  cases high <;> cases z 0 <;> simp [Nat.add_comm 0]

end SeeSaw

/-! ### Level-set dependent pair-rounding PMF and expectation disintegration -/

section LevelSetRound

/-- **Srinivasan's level-set dependent pair-rounding distribution** on `Fin m → Bool` for a
fractional marginal vector `p : Fin m → ℝ` with `∀ i, p i ∈ [0, 1]`, defined recursively by
left-to-right see-saw pair-rounding. -/
noncomputable def levelSetRoundPMF :
    {m : ℕ} → (p : Fin m → ℝ) → (∀ i, p i ∈ Set.Icc 0 1) → PMF (Fin m → Bool)
  | 0, _, _ => PMF.pure Fin.elim0
  | 1, p, hp => (boolCoinPMF (p 0) (hp 0)).map (fun x _ ↦ x)
  | _ + 2, p, hp =>
      let α := seeSawWeight (p 0) (p 1)
      let hα := seeSawWeight_mem_Icc (hp 0) (hp 1)
      let high := decide (1 < p 0 + p 1)
      let sub := levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)
      (boolCoinPMF α hα).bind fun s ↦
        sub.map (if s then seeSawLiftPos high else seeSawLiftNeg high)

/-- Unfolding equation of `levelSetRoundPMF` at dimension `m = 0`. -/
@[simp, grind =]
theorem levelSetRoundPMF_zero (p : Fin 0 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    levelSetRoundPMF p hp = PMF.pure Fin.elim0 := by rfl

/-- Unfolding equation of `levelSetRoundPMF` at dimension `m = 1`. -/
theorem levelSetRoundPMF_one (p : Fin 1 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    levelSetRoundPMF p hp = (boolCoinPMF (p 0) (hp 0)).map (fun x _ ↦ x) := by rfl

/-- Recursive unfolding equation of `levelSetRoundPMF` at dimension `m + 2`. -/
theorem levelSetRoundPMF_succ_succ {m : ℕ} (p : Fin (m + 2) → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    levelSetRoundPMF p hp =
      (boolCoinPMF (seeSawWeight (p 0) (p 1)) (seeSawWeight_mem_Icc (hp 0) (hp 1))).bind fun s ↦
        (levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).map
          (if s then seeSawLiftPos (decide (1 < p 0 + p 1))
            else seeSawLiftNeg (decide (1 < p 0 + p 1))) := by rfl

/-- Expectation formula for `levelSetRoundPMF` at dimension `m = 0`. -/
@[grind =]
theorem integral_levelSetRoundPMF_zero (p : Fin 0 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (f : (Fin 0 → Bool) → ℝ) :
    ∫ b, f b ∂(levelSetRoundPMF p hp).toMeasure = f Fin.elim0 := by
  rw [levelSetRoundPMF_zero, PMF.toMeasure_pure, integral_dirac]

/-- Expectation formula for `levelSetRoundPMF` at dimension `m = 1`. -/
theorem integral_levelSetRoundPMF_one (p : Fin 1 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (f : (Fin 1 → Bool) → ℝ) :
    ∫ b, f b ∂(levelSetRoundPMF p hp).toMeasure =
      p 0 * f (fun _ ↦ true) + (1 - p 0) * f (fun _ ↦ false) := by
  rw [levelSetRoundPMF_one, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_boolCoinPMF]

/-- **One-step expectation disintegration for `levelSetRoundPMF`**: at dimension `m + 2`, the
expectation of `f` decomposes as a convex combination with weight `seeSawWeight (p 0) (p 1)` of the
expectations of `f ∘ seeSawLiftPos` and `f ∘ seeSawLiftNeg` under the `(m + 1)`-dimensional
recursive distribution. -/
theorem integral_levelSetRoundPMF_succ_succ {m : ℕ} (p : Fin (m + 2) → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (f : (Fin (m + 2) → Bool) → ℝ) :
    ∫ b, f b ∂(levelSetRoundPMF p hp).toMeasure =
      seeSawWeight (p 0) (p 1) *
          (∫ z, f (seeSawLiftPos (decide (1 < p 0 + p 1)) z)
            ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure) +
        (1 - seeSawWeight (p 0) (p 1)) *
          (∫ z, f (seeSawLiftNeg (decide (1 < p 0 + p 1)) z)
            ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure) := by
  have hα := seeSawWeight_mem_Icc (hp 0) (hp 1)
  rw [levelSetRoundPMF_succ_succ, integral_bind_bool]
  simp only [boolCoinPMF_apply, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_ofReal hα.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Discrete real-measure representation for `levelSetRoundPMF`: the real probability of any
predicate `P` equals the expectation of its `{0, 1}`-indicator. -/
theorem measureReal_levelSetRoundPMF_eq_integral {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    (levelSetRoundPMF p hp).toMeasure.real {b | P b} =
      ∫ b, (if P b then (1 : ℝ) else 0) ∂(levelSetRoundPMF p hp).toMeasure := by
  have h_ind : (fun b : Fin m → Bool ↦ if P b then (1 : ℝ) else 0) =
      ({b | P b} : Set (Fin m → Bool)).indicator 1 := by
    ext b; by_cases hP : P b <;> simp [hP]
  rw [h_ind, integral_indicator_one MeasurableSet.of_discrete]

/-- Every configuration in the support of `levelSetRoundPMF` at dimension `m + 2` arises as either
`seeSawLiftPos` or `seeSawLiftNeg` of a configuration in the support of the `(m + 1)`-dimensional
reduced rounding distribution. -/
theorem mem_support_levelSetRoundPMF_succ_succ {m : ℕ} {p : Fin (m + 2) → ℝ}
    {hp : ∀ i, p i ∈ Set.Icc 0 1} {b : Fin (m + 2) → Bool}
    (hb : b ∈ (levelSetRoundPMF p hp).support) :
    ∃ z ∈ (levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).support,
      b = seeSawLiftPos (decide (1 < p 0 + p 1)) z ∨
        b = seeSawLiftNeg (decide (1 < p 0 + p 1)) z := by
  rw [levelSetRoundPMF_succ_succ, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨s, _, hbs⟩
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hbs
    rcases hbs with ⟨z, hz, rfl⟩; exact ⟨z, hz, Or.inr rfl⟩
  · simp only [↓reduceIte, PMF.mem_support_map_iff] at hbs
    rcases hbs with ⟨z, hz, rfl⟩; exact ⟨z, hz, Or.inl rfl⟩

end LevelSetRound

/-! ### Support-level and measure-1 sum preservation -/

section SumPreservation

/-- **Two-sided support sum preservation for `levelSetRoundPMF`**: every configuration
`b ∈ (levelSetRoundPMF p hp).support` satisfies
`⌊∑ i, p i⌋ ≤ ((Finset.univ.filter fun i ↦ b i = true).card : ℤ) ≤ ⌈∑ i, p i⌉`. -/
theorem mem_Icc_floor_ceil_of_mem_support_levelSetRoundPMF :
    ∀ {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {b : Fin m → Bool},
      b ∈ (levelSetRoundPMF p hp).support →
        ⌊∑ i, p i⌋ ≤ ((Finset.univ.filter fun i ↦ b i = true).card : ℤ) ∧
          ((Finset.univ.filter fun i ↦ b i = true).card : ℤ) ≤ ⌈∑ i, p i⌉
  | 0, _, _, _, _ => by simp
  | 1, p, hp, b, hb => by
      rw [levelSetRoundPMF_one, PMF.mem_support_map_iff] at hb
      rcases hb with ⟨x, hx, rfl⟩
      rw [PMF.mem_support_iff, boolCoinPMF_apply] at hx
      rw [Fin.sum_univ_one]
      cases x
      · have hpos : 0 < 1 - p 0 := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (by simpa using hx))
        have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ false = true).card = 0 := by simp
        rw [hcard, Nat.cast_zero, Int.floor_eq_zero_iff.mpr ⟨(hp 0).1, by linarith⟩]
        exact ⟨le_rfl, Int.ceil_nonneg (hp 0).1⟩
      · have hp_pos : 0 < p 0 := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (by simpa using hx))
        have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ true = true).card = 1 := by simp
        rw [hcard, Nat.cast_one]
        exact ⟨(Int.floor_mono (hp 0).2).trans (by norm_num),
          Int.le_ceil_iff.mpr (by norm_num; exact hp_pos)⟩
  | m + 2, p, hp, b, hb => by
      rcases mem_support_levelSetRoundPMF_succ_succ hb with ⟨z, hz, hlift⟩
      obtain ⟨hfl, hcl⟩ :=
        mem_Icc_floor_ceil_of_mem_support_levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp) hz
      have hcard_eq : (Finset.univ.filter fun i ↦ b i = true).card =
          (if decide (1 < p 0 + p 1) then 1 else 0) +
            (Finset.univ.filter fun j ↦ z j = true).card := by
        rcases hlift with rfl | rfl
        · exact card_filter_seeSawLiftPos _ z
        · exact card_filter_seeSawLiftNeg _ z
      rw [hcard_eq, sum_eq_add_sum_seeSawVec p]
      by_cases h1 : 1 < p 0 + p 1
      · simp only [h1, decide_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [add_comm (1 : ℝ), Int.floor_add_one, Int.ceil_add_one]
        exact ⟨by linarith, by linarith⟩
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ⟨hfl, hcl⟩

/-- Lower floor bound on Hamming weight for every `b ∈ (levelSetRoundPMF p hp).support`. -/
theorem floor_sum_le_card_of_mem_support_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {b : Fin m → Bool} (hb : b ∈ (levelSetRoundPMF p hp).support) :
    ⌊∑ i, p i⌋ ≤ ((Finset.univ.filter fun i ↦ b i = true).card : ℤ) :=
  (mem_Icc_floor_ceil_of_mem_support_levelSetRoundPMF p hp hb).1

/-- Upper ceiling bound on Hamming weight for every `b ∈ (levelSetRoundPMF p hp).support`. -/
theorem card_le_ceil_sum_of_mem_support_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {b : Fin m → Bool} (hb : b ∈ (levelSetRoundPMF p hp).support) :
    ((Finset.univ.filter fun i ↦ b i = true).card : ℤ) ≤ ⌈∑ i, p i⌉ :=
  (mem_Icc_floor_ceil_of_mem_support_levelSetRoundPMF p hp hb).2

/-- **Exact integer-sum preservation on support**: if `∑ i, p i = (k : ℝ)` for `k : ℕ`, then every
`b ∈ (levelSetRoundPMF p hp).support` has Hamming weight `k`. -/
theorem card_filter_eq_of_mem_support_levelSetRoundPMF {m k : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = (k : ℝ)) {b : Fin m → Bool}
    (hb : b ∈ (levelSetRoundPMF p hp).support) :
    (Finset.univ.filter fun i ↦ b i = true).card = k := by
  obtain ⟨hfl, hcl⟩ := mem_Icc_floor_ceil_of_mem_support_levelSetRoundPMF p hp hb
  rw [hsum] at hfl hcl
  simp only [Int.floor_natCast, Int.ceil_natCast] at hfl hcl
  omega

/-- Probability-`1` (`ℝ≥0∞`) integer-sum preservation under `(levelSetRoundPMF p hp).toMeasure`. -/
theorem measure_card_filter_eq_one_of_sum_eq_levelSetRoundPMF {m k : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = (k : ℝ)) :
    (levelSetRoundPMF p hp).toMeasure
      {b | (Finset.univ.filter fun i ↦ b i = true).card = k} = 1 :=
  (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).mpr fun _ hb ↦
    card_filter_eq_of_mem_support_levelSetRoundPMF hp hsum hb

/-- Almost-everywhere integer-sum preservation under `(levelSetRoundPMF p hp).toMeasure`. -/
theorem ae_card_filter_eq_of_sum_eq_levelSetRoundPMF {m k : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = (k : ℝ)) :
    ∀ᵐ b ∂(levelSetRoundPMF p hp).toMeasure,
      (Finset.univ.filter fun i ↦ b i = true).card = k :=
  ae_iff.mpr ((prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr
    (measure_card_filter_eq_one_of_sum_eq_levelSetRoundPMF hp hsum))

/-- Probability-`1` (`ℝ`) integer-sum preservation under `(levelSetRoundPMF p hp).toMeasure`. -/
theorem measureReal_card_filter_eq_one_of_sum_eq_levelSetRoundPMF {m k : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hsum : ∑ i, p i = (k : ℝ)) :
    (levelSetRoundPMF p hp).toMeasure.real
      {b | (Finset.univ.filter fun i ↦ b i = true).card = k} = 1 := by
  rw [measureReal_def, measure_card_filter_eq_one_of_sum_eq_levelSetRoundPMF hp hsum,
    ENNReal.toReal_one]

end SumPreservation

/-! ### Exact coordinate marginals and weighted linear expectations -/

section Marginals

/-- **Exact coordinate expectation**: for every `i : Fin m`, the indicator `if b i then 1 else 0`
has expectation `p i` under `(levelSetRoundPMF p hp).toMeasure`. -/
@[simp]
theorem integral_ite_levelSetRoundPMF :
    ∀ {m : ℕ} (p : Fin m → ℝ) (hp : ∀ j, p j ∈ Set.Icc 0 1) (i : Fin m),
      (∫ b, (if b i then (1 : ℝ) else 0) ∂(levelSetRoundPMF p hp).toMeasure) = p i
  | 0, _, _, i => Fin.elim0 i
  | 1, p, hp, i => by rw [Fin.eq_zero i, integral_levelSetRoundPMF_one]; simp
  | m + 2, p, hp, i => by
      rw [integral_levelSetRoundPMF_succ_succ]
      set q := seeSawProb (p 0) (p 1)
      have ih0 : ∫ z, (if z 0 then (1 : ℝ) else 0)
          ∂(levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp)).toMeasure = q := by
        simpa using integral_ite_levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp) 0
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
      · by_cases h1 : 1 < p 0 + p 1
        · simp only [seeSawLiftPos_zero, seeSawLiftNeg_zero, h1, decide_true, ↓reduceIte,
            integral_const, probReal_univ, smul_eq_mul, mul_one, ih0]
          simpa [q] using seeSawWeight_add_mul_seeSawProb_of_one_lt_add (hp 0) (hp 1) h1
        · simp only [seeSawLiftPos_zero, seeSawLiftNeg_zero, h1, decide_false, Bool.false_eq_true,
            ↓reduceIte, integral_zero, mul_zero, add_zero, ih0]
          exact seeSawWeight_mul_seeSawProb_of_add_le_one (hp 0) (hp 1) (le_of_not_gt h1)
      · change _ = p 1
        by_cases h1 : 1 < p 0 + p 1
        · simp only [Fin.succ_zero_eq_one, seeSawLiftPos_one, seeSawLiftNeg_one, h1, decide_true,
            ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one, ih0]
          simpa [q] using seeSawWeight_mul_seeSawProb_add_of_one_lt_add (hp 0) (hp 1) h1
        · simp only [Fin.succ_zero_eq_one, seeSawLiftPos_one, seeSawLiftNeg_one, h1, decide_false,
            Bool.false_eq_true, ↓reduceIte, integral_zero, mul_zero, zero_add, ih0]
          exact one_sub_seeSawWeight_mul_seeSawProb_of_add_le_one (hp 0) (hp 1) (le_of_not_gt h1)
      · simp only [seeSawLiftPos_succ_succ, seeSawLiftNeg_succ_succ]
        rw [integral_ite_levelSetRoundPMF (seeSawVec p) (seeSawVec_mem_Icc hp) k.succ,
          seeSawVec_succ]
        ring

/-- **Exact `true` coordinate marginal**: `(levelSetRoundPMF p hp).toMeasure.real {b | b i = true}
= p i`. -/
@[simp]
theorem measureReal_true_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (i : Fin m) :
    (levelSetRoundPMF p hp).toMeasure.real {b | b i = true} = p i := by
  rw [measureReal_levelSetRoundPMF_eq_integral]; simp

/-- **Exact `false` coordinate marginal**:
`(levelSetRoundPMF p hp).toMeasure.real {b | b i = false} = 1 - p i`. -/
@[simp]
theorem measureReal_false_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (i : Fin m) :
    (levelSetRoundPMF p hp).toMeasure.real {b | b i = false} = 1 - p i := by
  have hcompl : ({b : Fin m → Bool | b i = false} : Set (Fin m → Bool)) =
      {b : Fin m → Bool | b i = true}ᶜ := by ext b; cases b i <;> simp
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
    measureReal_true_levelSetRoundPMF]

/-- Linearity of expectation for weighted Boolean sums under `levelSetRoundPMF`. -/
theorem integral_sum_mul_ite_levelSetRoundPMF {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (w : Fin m → ℝ) :
    (∫ b, (∑ i, w i * if b i then (1 : ℝ) else 0) ∂(levelSetRoundPMF p hp).toMeasure) =
      ∑ i, w i * p i := by
  have h_each (i : Fin m) :
      (∑ b : Fin m → Bool, ((levelSetRoundPMF p hp) b).toReal *
        (w i * if b i then (1 : ℝ) else 0)) = w i * p i := by
    have hi := integral_ite_levelSetRoundPMF p hp i
    rw [PMF.integral_eq_sum] at hi; simp only [smul_eq_mul] at hi
    rw [← hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [PMF.integral_eq_sum]; simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ h_each i

end Marginals

/-! ### Low-dimensional separation from independent rounding -/

section Separation

/-- **Separation from independent Bernoulli rounding at `m = 2`, `k = 1`**: for `p = (1/2, 1/2)`,
`levelSetRoundPMF` preserves Hamming weight `1` with probability `1` and achieves exact marginals
`1/2`, while its joint co-occurrence probability `Pr[b 0 = true ∧ b 1 = true] = 0` is strictly
smaller than the independent product value `p 0 * p 1 = 1/4`. -/
theorem exists_fin_two_levelSetRoundPMF_separation :
    ∃ (p : Fin 2 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1),
      Nontrivial (Fin 2 → Bool) ∧
      (∀ i, (levelSetRoundPMF p hp).toMeasure.real {b | b i = true} = 1 / 2) ∧
      (levelSetRoundPMF p hp).toMeasure.real
        {b | (Finset.univ.filter fun i ↦ b i = true).card = 1} = 1 ∧
      (levelSetRoundPMF p hp).toMeasure.real {b | b 0 = true ∧ b 1 = true} = 0 ∧
      (levelSetRoundPMF p hp).toMeasure.real {b | b 0 = true ∧ b 1 = true} < p 0 * p 1 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : ∀ i, p i ∈ Set.Icc 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hsum : ∑ i, p i = ((1 : ℕ) : ℝ) := by rw [Fin.sum_univ_two]; norm_num [p]
  have hdisj : {b : Fin 2 → Bool | b 0 = true ∧ b 1 = true} ⊆
      {b : Fin 2 → Bool | (Finset.univ.filter fun i ↦ b i = true).card = 1}ᶜ := by
    rintro b ⟨hb0, hb1⟩ hcard
    simp only [Set.mem_ofPred_eq] at hcard
    have h2 : (Finset.univ.filter fun i : Fin 2 ↦ b i = true) = Finset.univ := by
      ext i; fin_cases i <;> simp [hb0, hb1]
    rw [h2, Finset.card_univ, Fintype.card_fin] at hcard; omega
  have hcompl0 : (levelSetRoundPMF p hp).toMeasure
      {b : Fin 2 → Bool | (Finset.univ.filter fun i ↦ b i = true).card = 1}ᶜ = 0 :=
    (prob_compl_eq_zero_iff MeasurableSet.of_discrete).mpr
      (measure_card_filter_eq_one_of_sum_eq_levelSetRoundPMF hp hsum)
  have hzero : (levelSetRoundPMF p hp).toMeasure.real {b | b 0 = true ∧ b 1 = true} = 0 := by
    rw [measureReal_def, measure_mono_null hdisj hcompl0, ENNReal.toReal_zero]
  refine ⟨p, hp, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    fun i ↦ measureReal_true_levelSetRoundPMF p hp i,
    measureReal_card_filter_eq_one_of_sum_eq_levelSetRoundPMF hp hsum, hzero, ?_⟩
  rw [hzero]; norm_num [p]

example :
    ∃ (p : Fin 3 → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1),
      Nontrivial (Fin 3 → Bool) ∧
      (∀ b ∈ (levelSetRoundPMF p hp).support,
        (Finset.univ.filter fun i ↦ b i = true).card = 1) ∧
      (levelSetRoundPMF p hp).toMeasure.real
        {b | (Finset.univ.filter fun i ↦ b i = true).card = 1} = 1 ∧
      ∀ i : Fin 3, (levelSetRoundPMF p hp).toMeasure.real {b | b i = true} = 1 / 3 := by
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hp : ∀ i, p i ∈ Set.Icc 0 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hsum : ∑ i, p i = ((1 : ℕ) : ℝ) := by rw [Fin.sum_univ_three]; norm_num [p]
  exact ⟨p, hp, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    fun _ hb ↦ card_filter_eq_of_mem_support_levelSetRoundPMF hp hsum hb,
    measureReal_card_filter_eq_one_of_sum_eq_levelSetRoundPMF hp hsum,
    fun i ↦ measureReal_true_levelSetRoundPMF p hp i⟩

end Separation

end PaperLib.ProbabilityTheory
