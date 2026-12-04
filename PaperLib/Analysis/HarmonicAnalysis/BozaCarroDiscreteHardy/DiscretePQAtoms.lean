/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.LatticeCubes
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities

/-!
# Discrete `(p, q, s)`-Atoms on `ℤ^n`

Foundational theory of discrete `(p, q, s)`-atoms on `ℤ^n` (`Fin n → ℤ`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Discrete `(p, q, s)`-atoms (`PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom`)**: support in a
  discrete
  cube `Q`, `ℓ^q` size bound `‖a‖_{ℓ^q} ≤ |Q|^{1/q - 1/p}` (`1 ≤ q ≤ ∞`), and discrete moment
  annihilation up to order `s` (in particular `s ≥ ⌊n (p⁻¹ - 1)⌋`), together with `(q, s)`
  monotonicity, `ℓ^r` embeddings (`0 < r ≤ q`, in particular `‖a‖_{ℓ^p} ≤ 1`), translation
  invariance, nonzero higher-order binomial finite-difference witnesses
  (`PaperLib.BozaCarroDiscreteHardy.exists_nonzero_isDiscretePQAtom`), and the point-mass non-atom
  witness
  (`PaperLib.BozaCarroDiscreteHardy.not_isDiscretePQAtom_single`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.isDiscretePQAtom_def`,
  `PaperLib.BozaCarroDiscreteHardy.isDiscretePQAtom_top_iff`,
  `PaperLib.BozaCarroDiscreteHardy.isDiscretePQAtom_zero`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom.smul_of_norm_le_one`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom.mono`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom.translate`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom.tsum_norm_rpow_le`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom.eLpNorm_p_le_one`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscretePQAtom.sum_norm_le_one`,
  `PaperLib.BozaCarroDiscreteHardy.exists_nonzero_isDiscretePQAtom`,
  `PaperLib.BozaCarroDiscreteHardy.not_isDiscretePQAtom_single`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace PaperLib.BozaCarroDiscreteHardy

section DiscretePQAtoms

/-- Discrete `(p, q, s)`-atom centered at a discrete cube `Q` on `ℤ^n` (`0 < p ≤ 1`,
`1 ≤ q ≤ ∞`, `s : ℕ`):
1. `IsDiscreteCube Q`,
2. `supp a ⊆ Q` (written `j ∉ Q → a j = 0`),
3. `ℓ^q` size condition `eLpNorm a q Measure.count ≤ |Q|^{1/q - 1/p}`,
4. Moment vanishing `∑ j ∈ Q, multiPow j β * a j = 0` for all `β` with `∑ l, β l ≤ s`. -/
structure IsDiscretePQAtom {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) : Prop where
  /-- The supporting set `Q` is a valid nonempty discrete cube. -/
  isDiscreteCube : IsDiscreteCube Q
  /-- The atom vanishes outside the discrete cube `Q`. -/
  eq_zero_of_notMem : ∀ j, j ∉ Q → a j = 0
  /-- The `ℓ^q` size bound `‖a‖_{ℓ^q} ≤ |Q|^{1/q - 1/p}`. -/
  eLpNorm_le :
    eLpNorm a q Measure.count ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹))
  /-- Moment vanishing `∑ j ∈ Q, j^β a(j) = 0` for all multi-indices of degree at most `s`. -/
  moment_eq_zero :
    ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * a j = 0

/-- Equivalence unfolding the fields of `IsDiscretePQAtom`. -/
theorem isDiscretePQAtom_def {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} :
    IsDiscretePQAtom p q s Q a ↔
      IsDiscreteCube Q ∧
      (∀ j, j ∉ Q → a j = 0) ∧
      eLpNorm a q Measure.count ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * a j = 0) :=
  ⟨fun h ↦ ⟨h.isDiscreteCube, h.eq_zero_of_notMem, h.eLpNorm_le, h.moment_eq_zero⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Characterization of discrete `(p, ∞, s)`-atoms via the pointwise uniform bound. -/
theorem isDiscretePQAtom_top_iff {n : ℕ} {p : ℝ} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} :
    IsDiscretePQAtom p ∞ s Q a ↔
      IsDiscreteCube Q ∧
      (∀ j, j ∉ Q → a j = 0) ∧
      (∀ j, ‖a j‖ ≤ (Q.card : ℝ) ^ (-p⁻¹)) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * a j = 0) := by
  rw [isDiscretePQAtom_def, eLpNorm_exponent_top (measurable_of_countable a).aestronglyMeasurable,
    eLpNormEssSup_eq_iSup (by simp), ENNReal.toReal_top, inv_zero, zero_sub]
  constructor
  · rintro ⟨hQ, hsupp, hnorm, hmom⟩
    refine ⟨hQ, hsupp, fun j ↦ ?_, hmom⟩
    have hj := (le_iSup (fun k : Fin n → ℤ ↦ ‖a k‖ₑ) j).trans hnorm
    rw [← ofReal_norm] at hj
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
    rwa [ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at htr
  · rintro ⟨hQ, hsupp, hnorm, hmom⟩
    refine ⟨hQ, hsupp, iSup_le fun j ↦ ?_, hmom⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm j)

/-- Pointwise `ℓ^∞` bound for a discrete `(p, ∞, s)`-atom. -/
theorem IsDiscretePQAtom.norm_le_card_top {n : ℕ} {p : ℝ} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p ∞ s Q a)
    (j : Fin n → ℤ) : ‖a j‖ ≤ (Q.card : ℝ) ^ (-p⁻¹) :=
  (isDiscretePQAtom_top_iff.mp ha).2.2.1 j

/-- The zero function is a discrete `(p, q, s)`-atom on any discrete cube `Q`. -/
theorem isDiscretePQAtom_zero {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    {Q : Finset (Fin n → ℤ)} (hQ : IsDiscreteCube Q) :
    IsDiscretePQAtom p q s Q (0 : (Fin n → ℤ) → ℂ) where
  isDiscreteCube := hQ
  eq_zero_of_notMem _ _ := rfl
  eLpNorm_le := by simp
  moment_eq_zero _ _ := by simp

/-- Scaling a discrete `(p, q, s)`-atom by `c` with `‖c‖ ≤ 1` preserves atomicity. -/
theorem IsDiscretePQAtom.smul_of_norm_le_one {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a)
    {c : ℂ} (hc : ‖c‖ ≤ 1) : IsDiscretePQAtom p q s Q (c • a) where
  isDiscreteCube := ha.isDiscreteCube
  eq_zero_of_notMem j hj := by simp [ha.eq_zero_of_notMem j hj]
  eLpNorm_le := by
    rw [eLpNorm_const_smul c a q Measure.count]
    have hcn : ‖c‖ₑ ≤ 1 := by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hc
    exact (mul_le_of_le_one_left bot_le hcn).trans ha.eLpNorm_le
  moment_eq_zero β hβ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
      ha.moment_eq_zero β hβ, mul_zero]

/-- Every discrete `(p, q, s)`-atom is summable on `ℤ^n`. -/
theorem IsDiscretePQAtom.summable {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    Summable a :=
  summable_of_ne_finset_zero ha.eq_zero_of_notMem

/-- A discrete `(p, q, s)`-atom annihilates every lattice polynomial of degree `d ≤ s`. -/
theorem IsDiscretePQAtom.sum_of_isPolyOfDeg_eq_zero {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a)
    {d : ℕ} (hd : d ≤ s) {P : (Fin n → ℤ) → ℂ} (hP : IsPolyOfDeg d P) :
    ∑ j ∈ Q, P j * a j = 0 := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp (polySubmodule_mono hd hP)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [ha.moment_eq_zero β (mem_polyIdxFinset.mp hβ), mul_zero]

/-- Every discrete `(p, q, s)`-atom has vanishing total sum over `Q`. -/
theorem IsDiscretePQAtom.sum_eq_zero {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    ∑ j ∈ Q, a j = 0 := by
  simpa using ha.moment_eq_zero 0 (by simp)

/-- Lattice translates of discrete `(p, q, s)`-atoms are discrete `(p, q, s)`-atoms. -/
theorem IsDiscretePQAtom.translate {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a)
    (v : Fin n → ℤ) :
    IsDiscretePQAtom p q s (Q.image (· + v)) (fun j ↦ a (j - v)) where
  isDiscreteCube := ha.isDiscreteCube.translate v
  eq_zero_of_notMem j hj := by
    apply ha.eq_zero_of_notMem
    intro hmem
    exact hj (Finset.mem_image.mpr ⟨j - v, hmem, sub_add_cancel j v⟩)
  eLpNorm_le := by
    have hcard : (Q.image (· + v)).card = Q.card :=
      Finset.card_image_of_injective Q (add_left_injective v)
    rw [hcard]
    by_cases hq0 : q = 0
    · subst hq0
      rw [eLpNorm_exponent_zero (measurable_of_countable _).aestronglyMeasurable]
      exact bot_le
    · by_cases hq_top : q = ∞
      · subst hq_top
        have heq : eLpNorm (fun j ↦ a (j - v)) ∞ Measure.count = eLpNorm a ∞ Measure.count := by
          rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
            eLpNormEssSup_eq_iSup (by simp),
            eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
            eLpNormEssSup_eq_iSup (by simp)]
          refine le_antisymm (iSup_le fun j ↦ le_iSup (fun k ↦ ‖a k‖ₑ) (j - v))
            (iSup_le fun j ↦ ?_)
          have h1 : ‖a j‖ₑ = ‖a ((j + v) - v)‖ₑ := by simp
          rw [h1]
          exact le_iSup (fun k ↦ ‖a (k - v)‖ₑ) (j + v)
        rw [heq]; exact ha.eLpNorm_le
      · have heq : eLpNorm (fun j ↦ a (j - v)) q Measure.count = eLpNorm a q Measure.count := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
            (measurable_of_countable _).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
            (measurable_of_countable _).aestronglyMeasurable]
          simp only [lintegral_count]
          congr 1
          exact (Equiv.subRight v).tsum_eq fun j ↦ ‖a j‖ₑ ^ q.toReal
        rw [heq]; exact ha.eLpNorm_le
  moment_eq_zero β hβ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    have hpoly : IsPolyOfDeg s (fun j : Fin n → ℤ ↦ multiPow (j + v) β) :=
      translate_mem_polySubmodule (multiPow_mem_polySubmodule hβ) v
    simpa using ha.sum_of_isPolyOfDeg_eq_zero le_rfl hpoly

/-- `ℓ^r` energy bound `∑' j, ‖a j‖ ^ r ≤ |Q|^{1 - r/p}` for `0 < r ≤ q`. -/
theorem IsDiscretePQAtom.tsum_norm_rpow_le {n : ℕ} {p r : ℝ} (hr₀ : 0 < r)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal r ≤ q) {s : ℕ} {Q : Finset (Fin n → ℤ)}
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    ∑' j : Fin n → ℤ, ‖a j‖ ^ r ≤ (Q.card : ℝ) ^ (1 - r / p) := by
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast ha.isDiscreteCube.card_pos
  have htsum_eq : (∑' j : Fin n → ℤ, ‖a j‖ ^ r) = ∑ j ∈ Q, ‖a j‖ ^ r :=
    tsum_eq_sum fun j hj ↦ by simp [ha.eq_zero_of_notMem j hj, Real.zero_rpow hr₀.ne']
  rw [htsum_eq]
  by_cases hq_top : q = ∞
  · subst hq_top
    have hnorm_le : ∀ j : Fin n → ℤ, ‖a j‖ ≤ (Q.card : ℝ) ^ (-p⁻¹) := fun j ↦ by
      have h1 := ha.eLpNorm_le
      rw [eLpNorm_exponent_top (measurable_of_countable a).aestronglyMeasurable,
        eLpNormEssSup_eq_iSup (by simp), ENNReal.toReal_top, inv_zero, zero_sub] at h1
      have hj_le := (le_iSup (fun k : Fin n → ℤ ↦ ‖a k‖ₑ) j).trans h1
      rw [← ofReal_norm] at hj_le
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hj_le
      rwa [ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hQ_pos.le _)] at htr
    calc
      ∑ j ∈ Q, ‖a j‖ ^ r ≤ ∑ _j ∈ Q, ((Q.card : ℝ) ^ (-p⁻¹)) ^ r :=
        Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hnorm_le j) hr₀.le
      _ = (Q.card : ℝ) * ((Q.card : ℝ) ^ (-p⁻¹)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Q.card : ℝ) ^ (1 - r / p) := by
          rw [← Real.rpow_mul hQ_pos.le]
          conv_lhs => arg 1; rw [← Real.rpow_one (Q.card : ℝ)]
          rw [← Real.rpow_add hQ_pos]
          congr 1; ring
  · have hq_ge : r ≤ q.toReal := by
      have htr := ENNReal.toReal_mono hq_top hq
      rwa [ENNReal.toReal_ofReal hr₀.le] at htr
    have hq_pos : 0 < q.toReal := hr₀.trans_le hq_ge
    have hq0 : q ≠ 0 := by intro h0; simp [h0] at hq_pos
    have heLp := ha.eLpNorm_le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (measurable_of_countable a).aestronglyMeasurable, lintegral_count,
      tsum_eq_sum (s := Q) fun j hj ↦ by
        simp [ha.eq_zero_of_notMem j hj, ENNReal.zero_rpow_of_pos hq_pos]] at heLp
    have hsum_q : (∑ j ∈ Q, ‖a j‖ ^ q.toReal) ^ (1 / q.toReal) ≤
        (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) := by
      have hof : (∑ j ∈ Q, ‖a j‖ₑ ^ q.toReal) ^ (1 / q.toReal) =
          ENNReal.ofReal ((∑ j ∈ Q, ‖a j‖ ^ q.toReal) ^ (1 / q.toReal)) := by
        symm
        rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) (one_div_nonneg.mpr hq_pos.le),
          ENNReal.ofReal_sum_of_nonneg (s := Q) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
      rw [hof] at heLp
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hQ_pos.le _)] at htr
    have hsum_qr : (∑ j ∈ Q, ‖a j‖ ^ q.toReal) ^ (r / q.toReal) ≤
        (Q.card : ℝ) ^ (r / q.toReal - r / p) := by
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _) hsum_q hr₀.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul hQ_pos.le, one_div_mul_eq_div] at hrp
      simpa [sub_mul, div_eq_mul_inv, mul_comm r] using hrp
    rcases eq_or_lt_of_le hq_ge with rfl | hlt
    · simpa [div_self hr₀.ne'] using hsum_qr
    · have hsr : 1 < q.toReal / r := (one_lt_div hr₀).mpr hlt
      have hconj := Real.HolderConjugate.conjExponent hsr
      let q' : ℝ := (q.toReal / r).conjExponent
      have hhol := Real.inner_le_Lp_mul_Lq Q (fun j ↦ ‖a j‖ ^ r) (fun _ ↦ (1 : ℝ)) hconj
      simp only [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_one, mul_one,
        Finset.sum_const, nsmul_eq_mul] at hhol
      have hpow_simp : ∀ j ∈ Q, (‖a j‖ ^ r) ^ (q.toReal / r) = ‖a j‖ ^ q.toReal := fun j _ ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr₀.ne']
      have h1_simp : 1 / q' = 1 - r / q.toReal := by
        have hinv := hconj.inv_add_inv_eq_one
        rw [← one_div, one_div_div, ← one_div] at hinv
        linarith
      calc
        ∑ j ∈ Q, ‖a j‖ ^ r
          ≤ (∑ j ∈ Q, (‖a j‖ ^ r) ^ (q.toReal / r)) ^ (1 / (q.toReal / r)) *
              (Q.card : ℝ) ^ (1 / q') := by
            simpa [q', Real.one_rpow] using hhol
        _ = (∑ j ∈ Q, ‖a j‖ ^ q.toReal) ^ (r / q.toReal) * (Q.card : ℝ) ^ (1 - r / q.toReal) := by
            rw [Finset.sum_congr rfl hpow_simp, one_div_div, h1_simp]
        _ ≤ (Q.card : ℝ) ^ (r / q.toReal - r / p) * (Q.card : ℝ) ^ (1 - r / q.toReal) :=
            mul_le_mul_of_nonneg_right hsum_qr (Real.rpow_nonneg hQ_pos.le _)
        _ = (Q.card : ℝ) ^ (1 - r / p) := by
            rw [← Real.rpow_add hQ_pos]
            congr 1; ring

/-- Monotonicity of discrete `(p, q, s)`-atoms as `q` and `s` decrease. -/
theorem IsDiscretePQAtom.mono {n : ℕ} {p : ℝ} {q₁ q₂ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ ≤ q₂)
    {s₁ s₂ : ℕ} (hs₁₂ : s₁ ≤ s₂) {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p q₂ s₂ Q a) : IsDiscretePQAtom p q₁ s₁ Q a where
  isDiscreteCube := ha.isDiscreteCube
  eq_zero_of_notMem := ha.eq_zero_of_notMem
  eLpNorm_le := by
    by_cases hq₁_top : q₁ = ∞
    · have hq₂_top : q₂ = ∞ := top_unique (hq₁_top ▸ hq₁₂)
      subst hq₁_top hq₂_top
      exact ha.eLpNorm_le
    · have hq₁_pos : 0 < q₁.toReal :=
        lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hq₁_top hq₁)
      have hq₁_ne0 : q₁ ≠ 0 := (lt_of_lt_of_le zero_lt_one hq₁).ne'
      have hle : ENNReal.ofReal q₁.toReal ≤ q₂ := by
        simpa [ENNReal.ofReal_toReal hq₁_top] using hq₁₂
      have hts := ha.tsum_norm_rpow_le hq₁_pos hle
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq₁_ne0 hq₁_top
        (measurable_of_countable a).aestronglyMeasurable, lintegral_count]
      have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast ha.isDiscreteCube.card_pos
      have heq : (∑' j : Fin n → ℤ, ‖a j‖ₑ ^ q₁.toReal) ^ (1 / q₁.toReal) =
          ENNReal.ofReal ((∑' j : Fin n → ℤ, ‖a j‖ ^ q₁.toReal) ^ (1 / q₁.toReal)) := by
        rw [tsum_eq_sum (s := Q) fun j hj ↦ by
            simp [ha.eq_zero_of_notMem j hj, ENNReal.zero_rpow_of_pos hq₁_pos],
          tsum_eq_sum (s := Q) fun j hj ↦ by
            simp [ha.eq_zero_of_notMem j hj, Real.zero_rpow hq₁_pos.ne']]
        symm
        rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
            Real.rpow_nonneg (norm_nonneg _) _) (one_div_nonneg.mpr hq₁_pos.le),
          ENNReal.ofReal_sum_of_nonneg (s := Q) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq₁_pos.le, ofReal_norm]
      rw [heq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrp := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hts (one_div_nonneg.mpr hq₁_pos.le)
      refine hrp.trans_eq ?_
      rw [← Real.rpow_mul hQ_pos.le]
      congr 1
      field_simp [hq₁_pos.ne']
  moment_eq_zero β hβ := ha.moment_eq_zero β (hβ.trans hs₁₂)

/-- Every discrete `(p, q, s)`-atom with `p ≤ q` has `ℓ^p` quasinorm at most `1`. -/
theorem IsDiscretePQAtom.eLpNorm_p_le_one {n : ℕ} {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞}
    (hq : ENNReal.ofReal p ≤ q) {s : ℕ} {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p q s Q a) :
    eLpNorm a (ENNReal.ofReal p) Measure.count ≤ 1 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
    ENNReal.ofReal_ne_top (measurable_of_countable a).aestronglyMeasurable, lintegral_count,
    ENNReal.toReal_ofReal hp₀.le]
  have hts := ha.tsum_norm_rpow_le hp₀ hq
  rw [div_self hp₀.ne', sub_self, Real.rpow_zero] at hts
  have heq : (∑' j : Fin n → ℤ, ‖a j‖ₑ ^ p) = ENNReal.ofReal (∑' j : Fin n → ℤ, ‖a j‖ ^ p) := by
    rw [tsum_eq_sum (s := Q) fun j hj ↦ by
        simp [ha.eq_zero_of_notMem j hj, ENNReal.zero_rpow_of_pos hp₀],
      tsum_eq_sum (s := Q) fun j hj ↦ by
        simp [ha.eq_zero_of_notMem j hj, Real.zero_rpow hp₀.ne'],
      ENNReal.ofReal_sum_of_nonneg (s := Q) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
  rw [heq]
  have hle1 : ENNReal.ofReal (∑' j : Fin n → ℤ, ‖a j‖ ^ p) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hts
  exact (ENNReal.rpow_le_rpow hle1 (one_div_nonneg.mpr hp₀.le)).trans_eq (ENNReal.one_rpow _)

/-- Every discrete `(p, q, s)`-atom with `0 < p ≤ 1 ≤ q` has `ℓ¹` norm at most `1`. -/
theorem IsDiscretePQAtom.sum_norm_le_one {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {Q : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p q s Q a) :
    ∑ j ∈ Q, ‖a j‖ ≤ 1 := by
  have hq1 : ENNReal.ofReal 1 ≤ q := by simpa using hq
  have hts := ha.tsum_norm_rpow_le zero_lt_one hq1
  rw [tsum_eq_sum (s := Q) fun j hj ↦ by simp [ha.eq_zero_of_notMem j hj]] at hts
  simp only [Real.rpow_one, one_div] at hts
  have hcard1 : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast ha.isDiscreteCube.card_pos
  have hexp : 1 - p⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hp₀).mpr hp₁)
  exact hts.trans (Real.rpow_le_one_of_one_le_of_nonpos hcard1 hexp)

/-! #### Nonzero Binomial Finite-Difference Atom Witnesses and Negative Non-Atom Witness -/

private lemma descFactorial_mul_factorial_sub (N d : ℕ) (h : d ≤ N) :
    Nat.descFactorial N d * Nat.factorial (N - d) = Nat.factorial N := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, show N - (d + 1) = N - d - 1 by omega]
    calc
      (N - d) * Nat.descFactorial N d * Nat.factorial (N - d - 1)
        = Nat.descFactorial N d * ((N - d) * Nat.factorial (N - d - 1)) := by ring
      _ = Nat.descFactorial N d * Nat.factorial (N - d) := by
          rw [Nat.mul_factorial_pred (Nat.sub_pos_of_lt h).ne']
      _ = Nat.factorial N := ih (Nat.le_of_succ_le h)

private lemma sum_alt_choose_falling (m d : ℕ) (hd : d < m) :
    ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * ∏ r ∈ Finset.range d, ((k : ℂ) - (r : ℂ)) = 0 := by
  have hfac : ∀ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℂ) * (∏ r ∈ Finset.range d, ((k : ℂ) - (r : ℂ))) =
        if d ≤ k then
          (∏ r ∈ Finset.range d, ((m : ℂ) - (r : ℂ))) * (Nat.choose (m - d) (k - d) : ℂ)
        else 0 := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hdk : d ≤ k
    · simp only [hdk, ↓reduceIte]
      have hnat : Nat.choose m k * Nat.descFactorial k d =
          Nat.descFactorial m d * Nat.choose (m - d) (k - d) := by
        have hch1 := Nat.choose_mul_factorial_mul_factorial hkm
        have h1 := descFactorial_mul_factorial_sub k d hdk
        have h2 := descFactorial_mul_factorial_sub m d (hdk.trans hkm)
        have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hkm d)
        rw [show m - d - (k - d) = m - k by omega] at h3
        have hmk : Nat.factorial (k - d) * Nat.factorial (m - k) ≠ 0 :=
          mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
        have hmul : Nat.choose m k * Nat.descFactorial k d *
            (Nat.factorial (k - d) * Nat.factorial (m - k)) =
            Nat.descFactorial m d * Nat.choose (m - d) (k - d) *
              (Nat.factorial (k - d) * Nat.factorial (m - k)) := by
          calc
            Nat.choose m k * Nat.descFactorial k d * (Nat.factorial (k - d) * Nat.factorial (m - k))
              = Nat.choose m k * (Nat.descFactorial k d * Nat.factorial (k - d)) *
                  Nat.factorial (m - k) := by ring
            _ = Nat.choose m k * Nat.factorial k * Nat.factorial (m - k) := by rw [h1]
            _ = Nat.factorial m := hch1
            _ = Nat.descFactorial m d * Nat.factorial (m - d) := h2.symm
            _ = Nat.descFactorial m d *
                  (Nat.choose (m - d) (k - d) * Nat.factorial (k - d) * Nat.factorial (m - k)) := by
                rw [h3]
            _ = Nat.descFactorial m d * Nat.choose (m - d) (k - d) *
                  (Nat.factorial (k - d) * Nat.factorial (m - k)) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hmk) hmul
      have hc : (Nat.choose m k : ℂ) * (Nat.descFactorial k d : ℂ) =
          (Nat.descFactorial m d : ℂ) * (Nat.choose (m - d) (k - d) : ℂ) := by exact_mod_cast hnat
      have hdesc : ∀ D N : ℕ, D ≤ N →
          (Nat.descFactorial N D : ℂ) = ∏ r ∈ Finset.range D, ((N : ℂ) - (r : ℂ)) := fun D ↦ by
        induction D with
        | zero => intro _ _; simp
        | succ t iht =>
          intro N hNd
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, iht N (by omega)]
          have hNt : ((N - t : ℕ) : ℂ) = (N : ℂ) - (t : ℂ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hNt, mul_comm]
      rw [← hdesc d k hdk, ← hdesc d m (hdk.trans hkm)]
      exact hc
    · simp only [hdk, ↓reduceIte]
      have hk_lt : k < d := lt_of_not_ge hdk
      have hprod0 : ∏ r ∈ Finset.range d, ((k : ℂ) - (r : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hk_lt) (by simp)
      rw [hprod0, mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * ∏ r ∈ Finset.range d, ((k : ℂ) - (r : ℂ))) =
        (-1 : ℂ) ^ d * (∏ r ∈ Finset.range d, ((m : ℂ) - (r : ℂ))) *
          ∑ j ∈ Finset.range (m - d + 1), (-1 : ℂ) ^ j * (Nat.choose (m - d) j : ℂ) := by
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * ∏ r ∈ Finset.range d, ((k : ℂ) - (r : ℂ)) =
          if d ≤ k then
            (-1 : ℂ) ^ d * (∏ r ∈ Finset.range d, ((m : ℂ) - (r : ℂ))) *
              ((-1 : ℂ) ^ (k - d) * (Nat.choose (m - d) (k - d) : ℂ))
          else 0 := fun k hk ↦ by
      rw [mul_assoc, hfac k hk]
      split_ifs with hdk
      · have hkpow : (-1 : ℂ) ^ k = (-1 : ℂ) ^ d * (-1 : ℂ) ^ (k - d) := by
          rw [← pow_add, Nat.add_sub_cancel' hdk]
        rw [hkpow]; ring
      · simp
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    have hbij :
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ d ≤ k),
            (-1 : ℂ) ^ d * (∏ r ∈ Finset.range d, ((m : ℂ) - (r : ℂ))) *
              ((-1 : ℂ) ^ (k - d) * (Nat.choose (m - d) (k - d) : ℂ))) =
          ∑ j ∈ Finset.range (m - d + 1),
            (-1 : ℂ) ^ d * (∏ r ∈ Finset.range d, ((m : ℂ) - (r : ℂ))) *
              ((-1 : ℂ) ^ j * (Nat.choose (m - d) j : ℂ)) := by
      refine Finset.sum_bij (fun k _ ↦ k - d) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun j hj ↦ ⟨j + d, ?_, by omega⟩) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · simp only [Finset.mem_filter] at hk₁ hk₂; omega
      · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    rw [hbij, ← Finset.mul_sum]
  rw [h1]
  have hbin : ∑ j ∈ Finset.range (m - d + 1), (-1 : ℂ) ^ j * (Nat.choose (m - d) j : ℂ) = 0 := by
    have hadd := add_pow (-1 : ℂ) (1 : ℂ) (m - d)
    have hpos : 0 < m - d := Nat.sub_pos_of_lt hd
    rw [neg_add_cancel, zero_pow hpos.ne'] at hadd
    calc
      ∑ j ∈ Finset.range (m - d + 1), (-1 : ℂ) ^ j * (Nat.choose (m - d) j : ℂ)
        = ∑ j ∈ Finset.range (m - d + 1),
            (-1 : ℂ) ^ j * (1 : ℂ) ^ (m - d - j) * (Nat.choose (m - d) j : ℂ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
      _ = 0 := hadd.symm
  rw [hbin, mul_zero]

private lemma sum_alt_choose_pow (m d : ℕ) (hd : d < m) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (k : ℂ) ^ d = 0 := by
  suffices h : ∀ t : ℕ, t < m →
      ∑ k ∈ Finset.range (m + 1), ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (k : ℂ) ^ t = 0 from
    h d hd
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro htm
    have hexp : ∃ c : ℕ → ℂ, ∀ k : ℕ,
        (k : ℂ) ^ t = (∏ r ∈ Finset.range t, ((k : ℂ) - (r : ℂ))) +
          ∑ r ∈ Finset.range t, c r * (k : ℂ) ^ r := by
      let prodP : Polynomial ℂ := ∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (r : ℂ))
      let q : Polynomial ℂ := Polynomial.X ^ t - prodP
      have hdeg_prod : prodP.natDegree = t := by
        dsimp only [prodP]
        rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ Polynomial.X_sub_C_ne_zero _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
          mul_one]
      have hmonic_prod : prodP.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hq_deg : q.natDegree < t ∨ q = 0 := by
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · right; simp [q, prodP]
        · by_cases hq0 : q = 0
          · right; exact hq0
          · left
            rw [Polynomial.natDegree_lt_iff_degree_lt hq0]
            have hdeg_eq : (Polynomial.X ^ t : Polynomial ℂ).degree = prodP.degree := by
              rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hmonic_prod.ne_zero,
                hdeg_prod]
            have hlt := Polynomial.degree_sub_lt_left hdeg_eq (Polynomial.monic_X_pow t).ne_zero
              (by rw [(Polynomial.monic_X_pow t).leadingCoeff, hmonic_prod.leadingCoeff])
            simpa [q, Polynomial.degree_X_pow] using hlt
      refine ⟨fun r ↦ q.coeff r, fun k ↦ ?_⟩
      have heval : q.eval (k : ℂ) = ∑ r ∈ Finset.range t, q.coeff r * (k : ℂ) ^ r := by
        rcases hq_deg with hlt | hq0
        · rw [Polynomial.eval_eq_sum_range]
          exact Finset.sum_subset (Finset.range_mono hlt) fun r hr hnot ↦ by
            rw [Finset.mem_range] at hr hnot
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < r)]
        · rw [hq0, Polynomial.eval_zero, Finset.sum_eq_zero fun r _ ↦ by simp]
      have hsub : (k : ℂ) ^ t = (∏ r ∈ Finset.range t, ((k : ℂ) - (r : ℂ))) + q.eval (k : ℂ) := by
        dsimp only [q, prodP]
        simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
      rw [hsub, heval]
    obtain ⟨c, hc⟩ := hexp
    simp_rw [hc, mul_add, Finset.sum_add_distrib, sum_alt_choose_falling m t htm, zero_add,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hterm : (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (c r * (k : ℂ) ^ r)) =
        c r * ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) * (k : ℂ) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hterm, iht r hr (hr.trans htm), mul_zero]

/-- Explicit nonzero discrete `(p, q, s)`-atom witness for every `n ≥ 1`, `0 < p ≤ 1`,
`1 ≤ q ≤ ∞`, and arbitrary moment order `s : ℕ`, built from the `(s + 1)`-th binomial forward
difference along the first coordinate axis. -/
theorem exists_nonzero_isDiscretePQAtom {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (_hp₀ : 0 < p) (_hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) :
    ∃ (Q : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ),
      a ≠ 0 ∧ IsDiscretePQAtom p q s Q a := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let L : ℕ := s + 2
  let Q : Finset (Fin n → ℤ) := discreteCube (0 : Fin n → ℤ) L
  have hQ_cube : IsDiscreteCube Q := isDiscreteCube_discreteCube 0 (by omega : 1 ≤ L)
  have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ_cube.card_pos
  let c : ℝ := (Q.card : ℝ) ^ (-p⁻¹) * ((2 : ℝ) ^ (s + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  let a : (Fin n → ℤ) → ℂ := fun j ↦
    if (0 ≤ j i0 ∧ j i0 ≤ (s + 1 : ℤ) ∧ ∀ l ≠ i0, j l = 0) then
      (c : ℂ) * (-1 : ℂ) ^ (j i0).toNat * (Nat.choose (s + 1) (j i0).toNat : ℂ)
    else 0
  have ha_pt : ∀ k : ℕ, k ≤ s + 1 →
      a (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) =
        (c : ℂ) * (-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ) := fun k hk ↦ by
    have hcond : 0 ≤ (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) i0 ∧
        (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) i0 ≤ (s + 1 : ℤ) ∧
        ∀ l ≠ i0, (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) l = 0 := by
      refine ⟨?_, ?_, fun l hl ↦ by rw [Pi.single_eq_of_ne hl]⟩
      · rw [Pi.single_eq_same]; exact Int.natCast_nonneg k
      · rw [Pi.single_eq_same]; exact_mod_cast hk
    dsimp only [a]
    split_ifs
    rw [Pi.single_eq_same, Int.toNat_natCast]
  have ha_ne : a ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : (Fin n → ℤ) → ℂ ↦ f 0) h0
    have hz : a 0 = (c : ℂ) := by
      simpa using ha_pt 0 (Nat.zero_le _)
    rw [hz, Pi.zero_apply, Complex.ofReal_eq_zero] at hval
    exact hc_pos.ne' hval
  have ha_supp : ∀ j, j ∉ Q → a j = 0 := by
    intro j hj
    dsimp only [a]
    split_ifs with hcond
    · exfalso
      apply hj
      rw [mem_discreteCube]
      intro l
      by_cases hl : l = i0
      · subst hl
        simp only [Pi.zero_apply, zero_add]
        exact ⟨hcond.1, by omega⟩
      · simp only [Pi.zero_apply, zero_add, hcond.2.2 l hl]
        exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < L)⟩
    · rfl
  let pts : Finset (Fin n → ℤ) :=
    (Finset.range (s + 2)).image (fun k : ℕ ↦ Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ))
  have hpts_sub : pts ⊆ Q := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [mem_discreteCube]
    intro l
    by_cases hl : l = i0
    · subst hl; simp only [Pi.zero_apply, zero_add, Pi.single_eq_same]
      exact ⟨Int.natCast_nonneg k, by exact_mod_cast hk⟩
    · simp only [Pi.zero_apply, zero_add, Pi.single_eq_of_ne hl]
      exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < L)⟩
  have hnot_pts : ∀ j, j ∉ pts → a j = 0 := by
    intro j hj
    dsimp only [a]
    split_ifs with hcond
    · exfalso
      apply hj
      refine Finset.mem_image.mpr ⟨(j i0).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      ext l
      by_cases hl : l = i0
      · subst hl; rw [Pi.single_eq_same, Int.toNat_of_nonneg hcond.1]
      · rw [Pi.single_eq_of_ne hl, hcond.2.2 l hl]
    · rfl
  have hinj : Function.Injective (fun k : ℕ ↦ Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) := by
    intro k₁ k₂ hk
    have h0 := congrArg (fun f : Fin n → ℤ ↦ f i0) hk
    simp only [Pi.single_eq_same] at h0
    exact Nat.cast_injective h0
  have ha_l1_sum : ∑ j ∈ Q, ‖a j‖ ≤ (Q.card : ℝ) ^ (-p⁻¹) := by
    have hout : ∀ j ∈ Q, j ∉ pts → ‖a j‖ = 0 := fun j _ hj ↦ by rw [hnot_pts j hj, norm_zero]
    rw [← Finset.sum_subset hpts_sub hout, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]
    have hsum_eq :
        ∑ k ∈ Finset.range (s + 2), ‖a (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ))‖ =
          c * ∑ k ∈ Finset.range (s + 2), (Nat.choose (s + 1) k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ha_pt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, norm_pow, norm_neg, norm_one,
        one_pow, mul_one, Complex.norm_natCast]
    have hsum_ch : ∑ k ∈ Finset.range (s + 2), (Nat.choose (s + 1) k : ℝ) = (2 : ℝ) ^ (s + 1) := by
      exact_mod_cast Nat.sum_range_choose (s + 1)
    rw [hsum_eq, hsum_ch]
    dsimp only [c]
    rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  refine ⟨Q, a, ha_ne, hQ_cube, ha_supp, ?_, ?_⟩
  · have hQ_ge1 : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ_cube.card_pos
    have hcard_exp : (Q.card : ℝ) ^ (-p⁻¹) ≤ (Q.card : ℝ) ^ (q.toReal⁻¹ - p⁻¹) := by
      refine Real.rpow_le_rpow_of_exponent_le hQ_ge1 ?_
      have hinv_nn : 0 ≤ q.toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      linarith
    have ha_l1_enorm : (∑' j : Fin n → ℤ, ‖a j‖ₑ) ≤ ENNReal.ofReal ((Q.card : ℝ) ^ (-p⁻¹)) := by
      rw [tsum_eq_sum (s := Q) fun j hj ↦ by simp [ha_supp j hj]]
      have hsum_en : (∑ j ∈ Q, ‖a j‖ₑ) = ENNReal.ofReal (∑ j ∈ Q, ‖a j‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        exact Finset.sum_congr rfl fun j _ ↦ (ofReal_norm (a j)).symm
      rw [hsum_en]
      exact ENNReal.ofReal_le_ofReal ha_l1_sum
    by_cases hq_top : q = ∞
    · subst hq_top
      rw [eLpNorm_exponent_top (measurable_of_countable a).aestronglyMeasurable,
        eLpNormEssSup_eq_iSup (by simp), ENNReal.toReal_top, inv_zero, zero_sub]
      refine iSup_le fun j ↦ ?_
      by_cases hj : j ∈ Q
      · have hj_le : ‖a j‖ ≤ ∑ i ∈ Q, ‖a i‖ :=
          Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun _ _ ↦ norm_nonneg _) hj
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hj_le.trans ha_l1_sum)
      · simp [ha_supp j hj]
    · have hq_ge1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
      have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
      have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (measurable_of_countable a).aestronglyMeasurable, lintegral_count]
      have hlq_le_l1 : (∑' j : Fin n → ℤ, ‖a j‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
          ∑' j : Fin n → ℤ, ‖a j‖ₑ := by
        simpa using ENNReal.Lq_le_Lp_tsum (fun j ↦ ‖a j‖ₑ) zero_lt_one hq_ge1
      exact hlq_le_l1.trans (ha_l1_enorm.trans (ENNReal.ofReal_le_ofReal hcard_exp))
  · intro β hβ
    have hout : ∀ j ∈ Q, j ∉ pts → multiPow j β * a j = 0 := fun j _ hj ↦ by
      rw [hnot_pts j hj, mul_zero]
    rw [← Finset.sum_subset hpts_sub hout, Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj h)]
    let constFac : ℂ := ∏ l ∈ Finset.univ.erase i0, (0 : ℂ) ^ β l
    have hterm : ∀ k ∈ Finset.range (s + 2),
        multiPow (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) β *
            a (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) =
          ((c : ℂ) * constFac) *
            (((-1 : ℂ) ^ k * (Nat.choose (s + 1) k : ℂ)) * (k : ℂ) ^ β i0) := fun k hk ↦ by
      rw [ha_pt k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have hmp : multiPow (Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ)) β =
          constFac * (k : ℂ) ^ β i0 := by
        rw [multiPow_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        have hrest :
            ∏ l ∈ Finset.univ.erase i0,
                ((Pi.single (M := fun _ : Fin n ↦ ℤ) i0 (k : ℤ) l : ℤ) : ℂ) ^ β l =
              constFac := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), Int.cast_zero]
        rw [hrest, Pi.single_eq_same, Int.cast_natCast, mul_comm]
      rw [hmp]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hβi0 : β i0 < s + 1 := by
      have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
      omega
    rw [sum_alt_choose_pow (s + 1) (β i0) hβi0, mul_zero]

/-- Negative witness for any dimension `n`: the Kronecker delta `δ₀` is not a discrete
`(p, q, s)`-atom for any cube `Q` or exponents `(p, q, s)`. -/
theorem not_isDiscretePQAtom_single {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (Q : Finset (Fin n → ℤ)) :
    ¬ IsDiscretePQAtom p q s Q (fun j : Fin n → ℤ ↦ if j = 0 then (1 : ℂ) else 0) := by
  intro ha
  by_cases h0 : (0 : Fin n → ℤ) ∈ Q
  · have hm := ha.moment_eq_zero 0 (by simp)
    simp only [multiPow_zero_exp, one_mul] at hm
    have hsum : (∑ j ∈ Q, if j = (0 : Fin n → ℤ) then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n → ℤ)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact False.elim (h h0)
    rw [hsum] at hm
    exact one_ne_zero hm
  · have he := ha.eq_zero_of_notMem 0 h0
    simp at he

end DiscretePQAtoms

end PaperLib.BozaCarroDiscreteHardy
