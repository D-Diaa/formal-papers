/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AlgorithmicRandomness.Supermartingale

import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Continuous Semimeasures, Computable Measures, and Levin's Universal Semimeasure

This module develops continuous semimeasures on binary Cantor space `ℕ → Bool`, lower-semicomputable
continuous semimeasures, computable probability measures on `ℕ → Bool`, and Levin's multiplicatively
universal lower-semicomputable continuous semimeasure `Computability.universalSemimeasure`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Building on `Computability.fairCoinMeasure`
(`PaperLib.Computability.AlgorithmicRandomness.Basic`) and
`Computability.optimalCESupermartingale`
(`PaperLib.Computability.AlgorithmicRandomness.Supermartingale`), we establish the exact
correspondence `d w = 2 ^ w.length * m w` between continuous semimeasures `m` and root-bounded
tree supermartingales `d`, and transport it to lower-semicomputable continuous semimeasures and
left-c.e. supermartingales.

## Main definitions

- `Computability.IsContinuousSemimeasure`: nonnegative sub-unit functions `List Bool → ℝ` satisfying
  `m (w ++ [false]) + m (w ++ [true]) ≤ m w`.
- `Computability.IsLowerSemicomputableSemimeasure`: continuous semimeasures with `REPred` strict
  rational lower cuts.
- `Computability.IsComputableProbMeasure`: Borel probability measures on `ℕ → Bool` admitting a
  uniformly computable binary rational approximation to cylinder masses `μ.real [w]`.
- `Computability.universalSemimeasure`: Levin's universal lower-semicomputable continuous
  semimeasure `w ↦ 2⁻¹ ^ w.length * optimalCESupermartingale w`.

## Main results

- `Computability.isContinuousSemimeasure_iff_isSupermartingale`,
  `Computability.IsContinuousSemimeasure.sum_stringsOfLength_le_one`,
  `Computability.IsContinuousSemimeasure.le_one`,
  `Computability.IsContinuousSemimeasure.anti_of_isPrefix`,
  `Computability.isContinuousSemimeasure_measureReal`: supermartingale correspondence, level-sum
  and unit bounds, prefix antitonicity, and realization from probability measures on `ℕ → Bool`.
- `Computability.isLowerSemicomputableSemimeasure_iff_isCESupermartingale`: equivalence between
  lower-semicomputable continuous semimeasures and root-bounded left-c.e. tree supermartingales.
- `Computability.IsComputableProbMeasure.isLowerSemicomputableSemimeasure`,
  `Computability.isComputableProbMeasure_fairCoinMeasure`,
  `Computability.isComputableProbMeasure_dirac_const`: computable probability measures induce
  lower-semicomputable continuous semimeasures, witnessed by `fairCoinMeasure` and constant Dirac
  point masses.
- `Computability.isContinuousSemimeasure_universalSemimeasure`,
  `Computability.isLowerSemicomputableSemimeasure_universalSemimeasure`,
  `Computability.universalSemimeasure_dominates`,
  `Computability.universalSemimeasure_dominates_computableProbMeasure`,
  `Computability.universalSemimeasure_pos`, `Computability.universalSemimeasure_le_one`: Levin's
  universal semimeasure is lower-semicomputable, strictly positive, bounded by `1`, and dominates
  every lower-semicomputable continuous semimeasure and computable probability measure.

## References

* M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed. (2019), Springer, Cham, Ch. 4 (§4.5), ISBN 978-3-030-11297-4 (presenting the continuous
  semimeasure framework of A. K. Zvonkin and L. A. Levin, 1970).

## Tags

algorithmic randomness, continuous semimeasure, computable measure, universal semimeasure
-/

public section

namespace Computability

section ContinuousSemimeasure

/-- A function `m : List Bool → ℝ` is a continuous semimeasure on binary Cantor space if it is
nonnegative, assigns at most `1` to the empty word `[]`, and satisfies the superadditivity
inequality `m (w ++ [false]) + m (w ++ [true]) ≤ m w` at every word `w`. -/
@[expose] def IsContinuousSemimeasure (m : List Bool → ℝ) : Prop :=
  (∀ w : List Bool, 0 ≤ m w) ∧ m [] ≤ 1 ∧
    ∀ w : List Bool, m (w ++ [false]) + m (w ++ [true]) ≤ m w

/-- Definitional unfolding of `Computability.IsContinuousSemimeasure`. -/
lemma isContinuousSemimeasure_def (m : List Bool → ℝ) :
    IsContinuousSemimeasure m =
      ((∀ w : List Bool, 0 ≤ m w) ∧ m [] ≤ 1 ∧
        ∀ w : List Bool, m (w ++ [false]) + m (w ++ [true]) ≤ m w) := rfl

/-- Logical characterization of `Computability.IsContinuousSemimeasure`. -/
lemma isContinuousSemimeasure_iff {m : List Bool → ℝ} :
    IsContinuousSemimeasure m ↔
      (∀ w : List Bool, 0 ≤ m w) ∧ m [] ≤ 1 ∧
        ∀ w : List Bool, m (w ++ [false]) + m (w ++ [true]) ≤ m w := Iff.rfl

/-- Every continuous semimeasure is pointwise nonnegative. -/
lemma IsContinuousSemimeasure.nonneg {m : List Bool → ℝ} (hm : IsContinuousSemimeasure m)
    (w : List Bool) : 0 ≤ m w := hm.1 w

/-- Every continuous semimeasure assigns at most `1` to the empty word. -/
lemma IsContinuousSemimeasure.nil_le_one {m : List Bool → ℝ} (hm : IsContinuousSemimeasure m) :
    m [] ≤ 1 := hm.2.1

/-- For a continuous semimeasure `m`, the sum of the two child values at `w` is at most `m w`. -/
lemma IsContinuousSemimeasure.children_add_le {m : List Bool → ℝ} (hm : IsContinuousSemimeasure m)
    (w : List Bool) : m (w ++ [false]) + m (w ++ [true]) ≤ m w := hm.2.2 w

/-- Appending a single bit cannot increase the value of a continuous semimeasure. -/
lemma IsContinuousSemimeasure.append_singleton_le {m : List Bool → ℝ}
    (hm : IsContinuousSemimeasure m) (w : List Bool) (b : Bool) : m (w ++ [b]) ≤ m w := by
  have hsum := hm.children_add_le w
  have hf := hm.nonneg (w ++ [false])
  have ht := hm.nonneg (w ++ [true])
  cases b <;> linarith

/-- A continuous semimeasure is antitone with respect to the prefix order on `List Bool`. -/
theorem IsContinuousSemimeasure.anti_of_isPrefix {m : List Bool → ℝ}
    (hm : IsContinuousSemimeasure m) {u v : List Bool} (huv : u <+: v) : m v ≤ m u := by
  have hstep : ∀ (r w : List Bool), m (w ++ r) ≤ m w := by
    intro r
    induction r with
    | nil => intro w; rw [List.append_nil]
    | cons b r ih =>
      intro w
      calc m (w ++ b :: r)
          = m ((w ++ [b]) ++ r) := by rw [List.append_assoc, List.singleton_append]
        _ ≤ m (w ++ [b]) := ih (w ++ [b])
        _ ≤ m w := hm.append_singleton_le w b
  rcases huv with ⟨r, rfl⟩
  exact hstep r u

/-- A function `m : List Bool → ℝ` is a continuous semimeasure if and only if
`w ↦ 2 ^ w.length * m w` is a tree supermartingale with initial value at most `1`. -/
theorem isContinuousSemimeasure_iff_isSupermartingale {m : List Bool → ℝ} :
    IsContinuousSemimeasure m ↔
      IsSupermartingale (fun w ↦ (2 : ℝ) ^ w.length * m w) ∧ m [] ≤ 1 := by
  rw [isContinuousSemimeasure_iff, isSupermartingale_iff]
  constructor
  · rintro ⟨hnn, hnil, hstep⟩
    refine ⟨⟨fun w ↦ mul_nonneg (by positivity) (hnn w), fun w ↦ ?_⟩, hnil⟩
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ w.length := by positivity
    have hlen (b : Bool) : (w ++ [b]).length = w.length + 1 := by simp
    rw [hlen false, hlen true, pow_succ]
    linarith [mul_le_mul_of_nonneg_left (hstep w) hpow]
  · rintro ⟨⟨hnn, hstep⟩, hnil⟩
    refine ⟨fun w ↦ nonneg_of_mul_nonneg_right (hnn w) (by positivity), hnil, fun w ↦ ?_⟩
    have hpow : (0 : ℝ) < (2 : ℝ) ^ w.length := by positivity
    have hlen (b : Bool) : (w ++ [b]).length = w.length + 1 := by simp
    have h1 := hstep w
    rw [hlen false, hlen true, pow_succ] at h1
    have h2 : (2 : ℝ) ^ w.length * (m (w ++ [false]) + m (w ++ [true])) ≤
        (2 : ℝ) ^ w.length * m w := by linarith
    exact le_of_mul_le_mul_left h2 hpow

/-- At every depth `n`, the sum of a continuous semimeasure over all length-`n` binary words is at
most `1`. -/
theorem IsContinuousSemimeasure.sum_stringsOfLength_le_one {m : List Bool → ℝ}
    (hm : IsContinuousSemimeasure m) (n : ℕ) : ∑ w ∈ stringsOfLength n, m w ≤ 1 := by
  have hd : IsSupermartingale (fun w ↦ (2 : ℝ) ^ w.length * m w) :=
    (isContinuousSemimeasure_iff_isSupermartingale.mp hm).1
  have hsum := hd.sum_stringsOfLength_le n
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlhs : ∑ w ∈ stringsOfLength n, (2 : ℝ) ^ w.length * m w =
      (2 : ℝ) ^ n * ∑ w ∈ stringsOfLength n, m w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [mem_stringsOfLength.mp hw]
  rw [hlhs, List.length_nil, pow_zero, one_mul] at hsum
  exact (le_of_mul_le_mul_left hsum hpow).trans hm.nil_le_one

/-- Every continuous semimeasure is bounded above by `1` on all binary words. -/
theorem IsContinuousSemimeasure.le_one {m : List Bool → ℝ} (hm : IsContinuousSemimeasure m)
    (w : List Bool) : m w ≤ 1 := by
  calc m w
      ≤ ∑ u ∈ stringsOfLength w.length, m u :=
        Finset.single_le_sum (fun u _ ↦ hm.nonneg u) (mem_stringsOfLength.mpr rfl)
    _ ≤ 1 := hm.sum_stringsOfLength_le_one w.length

/-- Every probability measure `μ` on binary Cantor space `ℕ → Bool` induces a continuous
semimeasure via `w ↦ μ.real (PiNat.wordCylinder w)`. -/
theorem isContinuousSemimeasure_measureReal (μ : MeasureTheory.Measure (ℕ → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] :
    IsContinuousSemimeasure (fun w ↦ μ.real (PiNat.wordCylinder w)) := by
  refine isContinuousSemimeasure_iff.mpr ⟨fun _ ↦ MeasureTheory.measureReal_nonneg, ?_, fun w ↦ ?_⟩
  · rw [PiNat.wordCylinder_nil, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
      ENNReal.toReal_one]
  · rw [wordCylinder_eq_union_children w,
      MeasureTheory.measureReal_union (disjoint_wordCylinder_children w)
        (PiNat.measurableSet_wordCylinder _)]

/-- Continuous semimeasures exist (witnessed by `fairCoinMeasure`). -/
theorem exists_isContinuousSemimeasure : ∃ m : List Bool → ℝ, IsContinuousSemimeasure m :=
  ⟨fun w ↦ fairCoinMeasure.real (PiNat.wordCylinder w),
    isContinuousSemimeasure_measureReal fairCoinMeasure⟩

/-- Not every function `List Bool → ℝ` is a continuous semimeasure. -/
theorem exists_not_isContinuousSemimeasure : ∃ m : List Bool → ℝ, ¬ IsContinuousSemimeasure m :=
  ⟨fun _ ↦ 2, fun hm ↦ by linarith [hm.nil_le_one]⟩

end ContinuousSemimeasure

section LowerSemicomputableSemimeasure

/-- A continuous semimeasure `m : List Bool → ℝ` is lower-semicomputable if the strict lower cut
`{(w, q) : List Bool × ℚ | (q : ℝ) < m w}` is recursively enumerable (`REPred`). -/
@[expose] def IsLowerSemicomputableSemimeasure (m : List Bool → ℝ) : Prop :=
  IsContinuousSemimeasure m ∧ REPred (fun p : List Bool × ℚ ↦ (p.2 : ℝ) < m p.1)

/-- Definitional unfolding of `Computability.IsLowerSemicomputableSemimeasure`. -/
lemma isLowerSemicomputableSemimeasure_def (m : List Bool → ℝ) :
    IsLowerSemicomputableSemimeasure m =
      (IsContinuousSemimeasure m ∧
        REPred (fun p : List Bool × ℚ ↦ (p.2 : ℝ) < m p.1)) := rfl

/-- Logical characterization of `Computability.IsLowerSemicomputableSemimeasure`. -/
lemma isLowerSemicomputableSemimeasure_iff {m : List Bool → ℝ} :
    IsLowerSemicomputableSemimeasure m ↔
      IsContinuousSemimeasure m ∧ REPred (fun p : List Bool × ℚ ↦ (p.2 : ℝ) < m p.1) := Iff.rfl

/-- Every lower-semicomputable continuous semimeasure is a continuous semimeasure. -/
lemma IsLowerSemicomputableSemimeasure.isContinuousSemimeasure {m : List Bool → ℝ}
    (hm : IsLowerSemicomputableSemimeasure m) : IsContinuousSemimeasure m := hm.1

/-- The strict rational lower cut of a lower-semicomputable continuous semimeasure is `REPred`. -/
lemma IsLowerSemicomputableSemimeasure.rePred_lt {m : List Bool → ℝ}
    (hm : IsLowerSemicomputableSemimeasure m) :
    REPred (fun p : List Bool × ℚ ↦ (p.2 : ℝ) < m p.1) := hm.2

/-- Every lower-semicomputable continuous semimeasure is left-c.e. (`Computability.IsLeftCE`). -/
lemma IsLowerSemicomputableSemimeasure.isLeftCE {m : List Bool → ℝ}
    (hm : IsLowerSemicomputableSemimeasure m) : IsLeftCE m := hm.2

private lemma isLeftCE_two_pow_mul_iff {m : List Bool → ℝ} :
    IsLeftCE (fun w : List Bool ↦ (2 : ℝ) ^ w.length * m w) ↔ IsLeftCE m := by
  have hscale (r : ℚ) :
      Computable (fun p : List Bool × ℚ ↦ (p.1, p.2 * r ^ p.1.length)) :=
    Computable.fst.pair
      (computable_rat_mul.comp Computable.snd
        (computable_rat_pow.comp (Computable.const r)
          (Primrec.list_length.to_comp.comp Computable.fst)))
  constructor
  · intro h
    have hcomp : REPred (fun p : List Bool × ℚ ↦
        ((p.2 * (2 : ℚ) ^ p.1.length : ℚ) : ℝ) < (2 : ℝ) ^ p.1.length * m p.1) :=
      Partrec.comp h (hscale 2)
    refine hcomp.of_eq fun p ↦ ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ p.1.length := by positivity
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, mul_comm (p.2 : ℝ)]
    exact mul_lt_mul_iff_right₀ hpos
  · intro h
    have hcomp : REPred (fun p : List Bool × ℚ ↦
        ((p.2 * (2 : ℚ)⁻¹ ^ p.1.length : ℚ) : ℝ) < m p.1) :=
      Partrec.comp h (hscale (2 : ℚ)⁻¹)
    refine hcomp.of_eq fun p ↦ ?_
    have hpos : (0 : ℝ) < (2 : ℝ) ^ p.1.length := by positivity
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, inv_pow,
      mul_inv_lt_iff₀ hpos, mul_comm]

/-- A function `m : List Bool → ℝ` is a lower-semicomputable continuous semimeasure if and only if
`w ↦ 2 ^ w.length * m w` is a left-c.e. supermartingale with initial value at most `1`. -/
theorem isLowerSemicomputableSemimeasure_iff_isCESupermartingale {m : List Bool → ℝ} :
    IsLowerSemicomputableSemimeasure m ↔
      IsCESupermartingale (fun w ↦ (2 : ℝ) ^ w.length * m w) ∧ m [] ≤ 1 := by
  rw [isLowerSemicomputableSemimeasure_iff, isContinuousSemimeasure_iff_isSupermartingale,
    isCESupermartingale_iff, ← isLeftCE_iff, ← isLeftCE_two_pow_mul_iff, and_right_comm]

end LowerSemicomputableSemimeasure

section ComputableProbMeasure

/-- A probability measure `μ` on binary Cantor space `ℕ → Bool` is computable if there is a
computable binary rational approximation `(k, w) ↦ q k w` approximating `μ.real [w]` within
`2⁻¹ ^ k` for all `k` and `w`. -/
@[expose] def IsComputableProbMeasure (μ : MeasureTheory.Measure (ℕ → Bool)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    ∃ q : ℕ → List Bool → ℚ, Computable₂ q ∧
      ∀ (k : ℕ) (w : List Bool), |μ.real (PiNat.wordCylinder w) - (q k w : ℝ)| ≤ (2 : ℝ)⁻¹ ^ k

/-- Definitional unfolding of `Computability.IsComputableProbMeasure`. -/
lemma isComputableProbMeasure_def (μ : MeasureTheory.Measure (ℕ → Bool)) :
    IsComputableProbMeasure μ =
      (MeasureTheory.IsProbabilityMeasure μ ∧
        ∃ q : ℕ → List Bool → ℚ, Computable₂ q ∧
          ∀ (k : ℕ) (w : List Bool),
            |μ.real (PiNat.wordCylinder w) - (q k w : ℝ)| ≤ (2 : ℝ)⁻¹ ^ k) := rfl

/-- Logical characterization of `Computability.IsComputableProbMeasure`. -/
lemma isComputableProbMeasure_iff {μ : MeasureTheory.Measure (ℕ → Bool)} :
    IsComputableProbMeasure μ ↔
      MeasureTheory.IsProbabilityMeasure μ ∧
        ∃ q : ℕ → List Bool → ℚ, Computable₂ q ∧
          ∀ (k : ℕ) (w : List Bool),
            |μ.real (PiNat.wordCylinder w) - (q k w : ℝ)| ≤ (2 : ℝ)⁻¹ ^ k := Iff.rfl

/-- Every computable probability measure induces a lower-semicomputable continuous semimeasure on
word cylinders. -/
theorem IsComputableProbMeasure.isLowerSemicomputableSemimeasure
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hμ : IsComputableProbMeasure μ) :
    IsLowerSemicomputableSemimeasure (fun w ↦ μ.real (PiNat.wordCylinder w)) := by
  obtain ⟨hprob, q, hq, happrox⟩ := hμ
  refine isLowerSemicomputableSemimeasure_iff.mpr
    ⟨isContinuousSemimeasure_measureReal μ, ?_⟩
  let P (p : List Bool × ℚ) (k : ℕ) : Prop := p.2 + (2 : ℚ)⁻¹ ^ k < q k p.1
  have hpred : ComputablePred (fun x : (List Bool × ℚ) × ℕ ↦ P x.1 x.2) := by
    obtain ⟨flt, hflt, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
    have hlhs : Computable (fun x : (List Bool × ℚ) × ℕ ↦ x.1.2 + (2 : ℚ)⁻¹ ^ x.2) :=
      computable_rat_add.comp (Computable.snd.comp Computable.fst)
        (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Computable.snd)
    have hrhs : Computable (fun x : (List Bool × ℚ) × ℕ ↦ q x.2 x.1.1) :=
      hq.comp Computable.snd (Computable.fst.comp Computable.fst)
    exact ComputablePred.computable_iff.mpr
      ⟨fun x ↦ flt (x.1.2 + (2 : ℚ)⁻¹ ^ x.2, q x.2 x.1.1),
        hflt.comp (hlhs.pair hrhs),
        funext fun x ↦ congr_fun heq (x.1.2 + (2 : ℚ)⁻¹ ^ x.2, q x.2 x.1.1)⟩
  refine (ComputablePred.rePred_exists (p := P) hpred).of_eq fun ⟨w, r⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hk' : (r : ℝ) + (2 : ℝ)⁻¹ ^ k < (q k w : ℝ) := by
      have hcast := Rat.cast_lt (K := ℝ).mpr hk
      push_cast at hcast
      exact hcast
    have habs := abs_le.mp (happrox k w)
    linarith
  · intro hlt
    have hε : 0 < (μ.real (PiNat.wordCylinder w) - (r : ℝ)) / 2 := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    have habs := abs_le.mp (happrox k w)
    refine ⟨k, ?_⟩
    have hreal : ((r + (2 : ℚ)⁻¹ ^ k : ℚ) : ℝ) < (q k w : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_lt.mp hreal

/-- The fair-coin product measure `Computability.fairCoinMeasure` is a computable probability
measure. -/
theorem isComputableProbMeasure_fairCoinMeasure : IsComputableProbMeasure fairCoinMeasure := by
  refine isComputableProbMeasure_iff.mpr
    ⟨instIsProbabilityMeasureFairCoinMeasure, fun _ w ↦ (2 : ℚ)⁻¹ ^ w.length, ?_, fun k w ↦ ?_⟩
  · exact Computable₂.mk <| (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.list_length.to_comp.comp Computable.snd)).of_eq fun _ ↦ rfl
  · rw [fairCoinMeasure_real_wordCylinder]
    push_cast
    rw [sub_self, abs_zero]
    positivity

private lemma mem_wordCylinder_const_iff (b : Bool) (w : List Bool) :
    (fun _ : ℕ ↦ b) ∈ PiNat.wordCylinder w ↔ w = List.replicate w.length b := by
  rw [PiNat.mem_wordCylinder_iff]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_replicate, (h i hi₁).symm]
  · intro hw i hi
    have hget := congr_arg (fun l : List Bool ↦ l[i]?) hw
    simp [hi] at hget
    exact hget.symm

private lemma dirac_const_real_wordCylinder (b : Bool) (w : List Bool) :
    (MeasureTheory.Measure.dirac (fun _ : ℕ ↦ b)).real (PiNat.wordCylinder w) =
      if w = List.replicate w.length b then 1 else 0 := by
  rw [MeasureTheory.measureReal_def,
    MeasureTheory.Measure.dirac_apply' _ (PiNat.measurableSet_wordCylinder w)]
  by_cases h : w = List.replicate w.length b
  · have hmem : (fun _ : ℕ ↦ b) ∈ PiNat.wordCylinder w := (mem_wordCylinder_const_iff b w).mpr h
    simp only [eq_true h, ite_true, Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]
  · have hmem : (fun _ : ℕ ↦ b) ∉ PiNat.wordCylinder w := fun hm ↦
      h ((mem_wordCylinder_const_iff b w).mp hm)
    simp only [eq_false h, ite_false, Set.indicator_of_notMem hmem, ENNReal.toReal_zero]

/-- For every bit `b : Bool`, the Dirac measure at the constant sequence `fun _ ↦ b` is a
computable probability measure. -/
theorem isComputableProbMeasure_dirac_const (b : Bool) :
    IsComputableProbMeasure (MeasureTheory.Measure.dirac (fun _ : ℕ ↦ b)) := by
  let q : ℕ → List Bool → ℚ := fun _ w ↦ if w = List.replicate w.length b then 1 else 0
  refine isComputableProbMeasure_iff.mpr
    ⟨MeasureTheory.Measure.dirac.isProbabilityMeasure, q, ?_, fun k w ↦ ?_⟩
  · have hdec : ComputablePred (fun p : ℕ × List Bool ↦ p.2 = List.replicate p.2.length b) :=
      (Primrec.eq.comp Primrec.snd
        (Primrec.list_replicate.comp (Primrec.list_length.comp Primrec.snd)
          (Primrec.const b))).computablePred
    exact Computable₂.mk <|
      (Computable.cond (computablePred_iff_computable_decide.mp hdec)
        (Computable.const (1 : ℚ)) (Computable.const (0 : ℚ))).of_eq fun p ↦ by
          by_cases h : p.2 = List.replicate p.2.length b
          · simp only [q, eq_true h, decide_true, Bool.cond_true, ite_true]
          · simp only [q, eq_false h, decide_false, Bool.cond_false, ite_false]
  · rw [dirac_const_real_wordCylinder]
    by_cases h : w = List.replicate w.length b
    · simp only [q, eq_true h, ite_true, Rat.cast_one, sub_self, abs_zero]
      positivity
    · simp only [q, eq_false h, ite_false, Rat.cast_zero, sub_self, abs_zero]
      positivity

/-- Lower-semicomputable continuous semimeasures exist. -/
theorem exists_isLowerSemicomputableSemimeasure :
    ∃ m : List Bool → ℝ, IsLowerSemicomputableSemimeasure m :=
  ⟨fun w ↦ fairCoinMeasure.real (PiNat.wordCylinder w),
    isComputableProbMeasure_fairCoinMeasure.isLowerSemicomputableSemimeasure⟩

/-- Computable probability measures on `ℕ → Bool` exist. -/
theorem exists_isComputableProbMeasure :
    ∃ μ : MeasureTheory.Measure (ℕ → Bool), IsComputableProbMeasure μ :=
  ⟨fairCoinMeasure, isComputableProbMeasure_fairCoinMeasure⟩

end ComputableProbMeasure

section UniversalSemimeasure

/-- Levin's universal lower-semicomputable continuous semimeasure on binary Cantor space,
obtained from Levin's optimal left-c.e. supermartingale via
`universalSemimeasure w = 2⁻¹ ^ w.length * optimalCESupermartingale w`. -/
@[expose] noncomputable def universalSemimeasure (w : List Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ w.length * optimalCESupermartingale w

/-- Definitional characterization of `Computability.universalSemimeasure`. -/
lemma universalSemimeasure_def (w : List Bool) :
    universalSemimeasure w = (2 : ℝ)⁻¹ ^ w.length * optimalCESupermartingale w := rfl

private lemma two_pow_mul_universalSemimeasure (w : List Bool) :
    (2 : ℝ) ^ w.length * universalSemimeasure w = optimalCESupermartingale w := by
  rw [universalSemimeasure_def, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
    one_mul]

/-- `Computability.universalSemimeasure` is a continuous semimeasure. -/
theorem isContinuousSemimeasure_universalSemimeasure :
    IsContinuousSemimeasure universalSemimeasure := by
  rw [isContinuousSemimeasure_iff_isSupermartingale]
  refine ⟨?_, ?_⟩
  · rw [show (fun w ↦ (2 : ℝ) ^ w.length * universalSemimeasure w) = optimalCESupermartingale
      from funext two_pow_mul_universalSemimeasure]
    exact isCESupermartingale_optimalCESupermartingale.isSupermartingale
  · rw [universalSemimeasure_def, List.length_nil, pow_zero, one_mul]
    exact optimalCESupermartingale_nil_le_one

/-- `Computability.universalSemimeasure` is a lower-semicomputable continuous semimeasure. -/
theorem isLowerSemicomputableSemimeasure_universalSemimeasure :
    IsLowerSemicomputableSemimeasure universalSemimeasure := by
  rw [isLowerSemicomputableSemimeasure_iff_isCESupermartingale]
  refine ⟨?_, isContinuousSemimeasure_universalSemimeasure.nil_le_one⟩
  rw [show (fun w ↦ (2 : ℝ) ^ w.length * universalSemimeasure w) = optimalCESupermartingale
    from funext two_pow_mul_universalSemimeasure]
  exact isCESupermartingale_optimalCESupermartingale

/-- **Levin's universal semimeasure domination theorem**: every lower-semicomputable continuous
semimeasure `m` is multiplicatively dominated by `Computability.universalSemimeasure`. -/
theorem universalSemimeasure_dominates {m : List Bool → ℝ}
    (hm : IsLowerSemicomputableSemimeasure m) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : List Bool, c * m w ≤ universalSemimeasure w := by
  have hd : IsCESupermartingale (fun w ↦ (2 : ℝ) ^ w.length * m w) :=
    (isLowerSemicomputableSemimeasure_iff_isCESupermartingale.mp hm).1
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_optimalCESupermartingale hd
  refine ⟨c, hc, fun w ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hle w) (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ w.length)
  have hcancel : (2 : ℝ)⁻¹ ^ w.length * (c * ((2 : ℝ) ^ w.length * m w)) = c * m w := by
    calc (2 : ℝ)⁻¹ ^ w.length * (c * ((2 : ℝ) ^ w.length * m w))
        = c * (((2 : ℝ)⁻¹ * 2) ^ w.length * m w) := by rw [mul_pow]; ring
      _ = c * m w := by rw [inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  rw [hcancel] at h1
  exact h1

/-- Every computable probability measure `μ` on `ℕ → Bool` is dominated by
`Computability.universalSemimeasure` up to a dyadic multiplicative factor `2 ^ (-C)`. -/
theorem universalSemimeasure_dominates_computableProbMeasure
    {μ : MeasureTheory.Measure (ℕ → Bool)} (hμ : IsComputableProbMeasure μ) :
    ∃ C : ℝ, ∀ w : List Bool,
      (2 : ℝ) ^ (-C) * μ.real (PiNat.wordCylinder w) ≤ universalSemimeasure w := by
  obtain ⟨c, hc, hle⟩ := universalSemimeasure_dominates hμ.isLowerSemicomputableSemimeasure
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨(N : ℝ), fun w ↦ ?_⟩
  have hpow : (2 : ℝ) ^ (-(N : ℝ)) = (2 : ℝ)⁻¹ ^ N := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  rw [hpow]
  exact (mul_le_mul_of_nonneg_right hN.le MeasureTheory.measureReal_nonneg).trans (hle w)

/-- `Computability.universalSemimeasure` is strictly positive on every finite binary word. -/
theorem universalSemimeasure_pos (w : List Bool) : 0 < universalSemimeasure w := by
  obtain ⟨c, hc, hle⟩ :=
    universalSemimeasure_dominates
      isComputableProbMeasure_fairCoinMeasure.isLowerSemicomputableSemimeasure
  have h := hle w
  rw [fairCoinMeasure_real_wordCylinder] at h
  exact lt_of_lt_of_le (mul_pos hc (by positivity)) h

/-- `Computability.universalSemimeasure` is bounded above by `1` on every finite binary word. -/
theorem universalSemimeasure_le_one (w : List Bool) : universalSemimeasure w ≤ 1 :=
  isContinuousSemimeasure_universalSemimeasure.le_one w

end UniversalSemimeasure

end Computability

end
