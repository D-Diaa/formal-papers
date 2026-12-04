/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.RandomizedOneWay
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy

import PaperLib.InformationTheory.Entropy.QaryEntropy

/-!
# Relative Hamming Distance, Entropy Ball-Volume Bounds, and Coordinate Agreement

This module develops relative Hamming distance, base-2 and $q$-ary entropy bounds for discrete
Hamming ball volumes at radius $1 - \varepsilon$, and exact Hamming-ball rearrangement and
decomposition inequalities for coordinate reconstruction scores in
`namespace PaperLib.InformationTheory.Coding`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.Coding.relHammingDist`: normalized Hamming distance
  `hammingDist x y / Fintype.card ι` on dependent product spaces `∀ i, β i` over finite index sets
  (taking the value `0` when `ι` is empty).

## Main results

* `PaperLib.InformationTheory.Coding.relHammingDist_nonneg`,
  `PaperLib.InformationTheory.Coding.relHammingDist_le_one`,
  `PaperLib.InformationTheory.Coding.relHammingDist_self`,
  `PaperLib.InformationTheory.Coding.relHammingDist_eq_zero_of_isEmpty`,
  `PaperLib.InformationTheory.Coding.relHammingDist_comm`,
  `PaperLib.InformationTheory.Coding.relHammingDist_triangle`,
  `PaperLib.InformationTheory.Coding.relHammingDist_eq_zero_iff`,
  `PaperLib.InformationTheory.Coding.relHammingDist_ne_zero_iff`,
  `PaperLib.InformationTheory.Coding.relHammingDist_pos_iff`: metric-like properties and
  definiteness for relative Hamming distance.
* `PaperLib.InformationTheory.Coding.reconstructScore_add_hammingDist`,
  `PaperLib.InformationTheory.Coding.relHammingDist_eq_one_sub_reconstructScore`,
  `PaperLib.InformationTheory.Coding.reconstructScore_div_eq_one_sub_relHammingDist`,
  `PaperLib.InformationTheory.Coding.reconstructScore_cast_eq_mul_one_sub_relHammingDist`:
  exact algebraic identities linking `relHammingDist` and `CommunicationComplexity.reconstructScore`
  on `Fin v → α`.
* `PaperLib.InformationTheory.Coding.hammingBallVolume_le_rpow_bits`,
  `PaperLib.InformationTheory.Coding.rpow_bits_div_le_hammingBallVolume`,
  `PaperLib.InformationTheory.Coding.hammingBallVolume_le_rpow_binaryEntropyBits`,
  `PaperLib.InformationTheory.Coding.rpow_binaryEntropyBits_div_le_hammingBallVolume`,
  `PaperLib.InformationTheory.Coding.qaryEntropyBase_one_sub_div_eq`,
  `PaperLib.InformationTheory.Coding.rpow_two_div_succ_le_hammingBallVolume_sub`,
  `PaperLib.InformationTheory.Coding.hammingBallVolume_sub_le_rpow_two`: base-2 and $q$-ary
  entropy ball-volume bounds and explicit two-sided bounds at radius $v - m$ in terms of
  $\varepsilon = m / v$.
* `PaperLib.InformationTheory.Coding.sum_reconstructScore_hammingBall`,
  `PaperLib.InformationTheory.Coding.sum_reconstructScore_le_of_card_ge_hammingBall`,
  `PaperLib.InformationTheory.Coding.sum_reconstructScore_le_hammingBall`,
  `PaperLib.InformationTheory.Coding.sum_reconstructScore_hammingBall_split`,
  `PaperLib.InformationTheory.Coding.exists_radius_hammingBallVolume_le_card`: closed-form sphere
  decomposition, Hamming-ball rearrangement and extremal optimality inequalities for coordinate
  agreement, two-radius ball decomposition, and discrete integer radius selection.

## References

* R. W. Hamming, *Error Detecting and Error Correcting Codes* (1950), The Bell System Technical
  Journal 29(2), 147–160, doi:10.1002/j.1538-7305.1950.tb00463.x.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Chapters 2 and 11, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), Cambridge University Press, Chapters 2 and 10, ISBN 978-0-521-19681-9.

## Tags

Hamming distance, relative Hamming distance, Hamming ball volume, q-ary entropy,
binary entropy, coordinate reconstruction, rearrangement inequality
-/

public section

open Finset Function
open CommunicationComplexity (reconstructScore reconstructScore_def reconstructScore_le)
open InformationTheory (qaryEntropyBase_eq_realBinaryEntropyBits qaryEntropyBase_one_sub_approx
  realBinaryEntropyBits realBinaryEntropyBits_one_sub)

namespace PaperLib.InformationTheory.Coding

/-! ### 1. Relative Hamming distance and coordinate reconstruction score -/

section RelHammingDist

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- Relative Hamming distance between two dependent tuples `x` and `y` over a finite index
type `ι`, defined as `hammingDist x y / Fintype.card ι` (taking `0` when `ι` is empty). -/
@[expose] noncomputable def relHammingDist (x y : ∀ i, β i) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `PaperLib.InformationTheory.Coding.relHammingDist`. -/
theorem relHammingDist_def (x y : ∀ i, β i) :
    relHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- Relative Hamming distance is always nonnegative. -/
theorem relHammingDist_nonneg (x y : ∀ i, β i) : 0 ≤ relHammingDist x y := by
  rw [relHammingDist_def]
  positivity

/-- Relative Hamming distance is always at most `1`. -/
theorem relHammingDist_le_one (x y : ∀ i, β i) : relHammingDist x y ≤ 1 := by
  rw [relHammingDist_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hammingDist_le_card_fintype) (Nat.cast_nonneg _)

/-- Relative Hamming distance from a tuple to itself is `0`. -/
@[simp] theorem relHammingDist_self (x : ∀ i, β i) : relHammingDist x x = 0 := by
  simp [relHammingDist_def]

/-- Over an empty index type, relative Hamming distance vanishes. -/
@[simp] theorem relHammingDist_eq_zero_of_isEmpty [IsEmpty ι] (x y : ∀ i, β i) :
    relHammingDist x y = 0 := by
  simp [relHammingDist_def]

/-- Symmetry of relative Hamming distance. -/
theorem relHammingDist_comm (x y : ∀ i, β i) : relHammingDist x y = relHammingDist y x := by
  rw [relHammingDist_def, relHammingDist_def, hammingDist_comm]

/-- Triangle inequality for relative Hamming distance. -/
theorem relHammingDist_triangle (x y z : ∀ i, β i) :
    relHammingDist x z ≤ relHammingDist x y + relHammingDist y z := by
  rw [relHammingDist_def, relHammingDist_def, relHammingDist_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (hammingDist_triangle x y z)

/-- Over a nonempty finite index set, `relHammingDist x y = 0` if and only if `x = y`. -/
@[simp] theorem relHammingDist_eq_zero_iff [Nonempty ι] {x y : ∀ i, β i} :
    relHammingDist x y = 0 ↔ x = y := by
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [relHammingDist_def, div_eq_zero_iff, Nat.cast_eq_zero, hammingDist_eq_zero]
  simp [hpos]

/-- Over a nonempty finite index set, `relHammingDist x y ≠ 0` if and only if `x ≠ y`. -/
theorem relHammingDist_ne_zero_iff [Nonempty ι] {x y : ∀ i, β i} :
    relHammingDist x y ≠ 0 ↔ x ≠ y :=
  relHammingDist_eq_zero_iff.not

/-- Over a nonempty finite index set, `0 < relHammingDist x y` if and only if `x ≠ y`. -/
@[simp] theorem relHammingDist_pos_iff [Nonempty ι] {x y : ∀ i, β i} :
    0 < relHammingDist x y ↔ x ≠ y := by
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  rw [relHammingDist_def, div_pos_iff_of_pos_right hpos, Nat.cast_pos, hammingDist_pos]

end RelHammingDist

section ReconstructScoreBridge

variable {α : Type*} [DecidableEq α] {v : ℕ}

/-- On `Fin v → α`, coordinate agreement score plus Hamming distance equals `v`. -/
theorem reconstructScore_add_hammingDist (z b : Fin v → α) :
    CommunicationComplexity.reconstructScore z b + hammingDist z b = v := by
  rw [reconstructScore_def]
  have hfilt : (Finset.univ.filter (fun i : Fin v ↦ ¬ (b i = z i))) =
      Finset.univ.filter (fun i : Fin v ↦ z i ≠ b i) := by
    ext i
    simp [ne_comm]
  have hcard : (Finset.univ.filter (fun i : Fin v ↦ b i = z i)).card +
      (Finset.univ.filter (fun i : Fin v ↦ ¬ (b i = z i))).card = v := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
        (p := fun i ↦ b i = z i))
  simpa [hammingDist, hfilt] using hcard

/-- Expressing `reconstructScore z b` as `v - hammingDist z b`. -/
theorem reconstructScore_eq_sub_hammingDist (z b : Fin v → α) :
    CommunicationComplexity.reconstructScore z b = v - hammingDist z b := by
  have h := reconstructScore_add_hammingDist z b
  omega

/-- Expressing `hammingDist z b` as `v - reconstructScore z b`. -/
theorem hammingDist_eq_sub_reconstructScore (z b : Fin v → α) :
    hammingDist z b = v - CommunicationComplexity.reconstructScore z b := by
  have h := reconstructScore_add_hammingDist z b
  omega

/-- Real-valued identity `(reconstructScore z b : ℝ) = (v : ℝ) - (hammingDist z b : ℝ)`. -/
theorem reconstructScore_cast_eq_sub_hammingDist (z b : Fin v → α) :
    (CommunicationComplexity.reconstructScore z b : ℝ) = (v : ℝ) - (hammingDist z b : ℝ) := by
  have h : (CommunicationComplexity.reconstructScore z b : ℝ) + (hammingDist z b : ℝ) =
      (v : ℝ) := by
    exact_mod_cast reconstructScore_add_hammingDist z b
  linarith

/-- For `0 < v`, relative Hamming distance on `Fin v → α` equals
`1 - (reconstructScore x y : ℝ) / v`. -/
theorem relHammingDist_eq_one_sub_reconstructScore (hv : 0 < v) (x y : Fin v → α) :
    relHammingDist x y = 1 - (CommunicationComplexity.reconstructScore x y : ℝ) / (v : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := by positivity
  rw [relHammingDist_def, Fintype.card_fin, reconstructScore_cast_eq_sub_hammingDist]
  field_simp [hv_ne]
  ring

/-- For `0 < v`, normalized coordinate agreement score equals `1 - relHammingDist x y`. -/
theorem reconstructScore_div_eq_one_sub_relHammingDist (hv : 0 < v) (x y : Fin v → α) :
    (CommunicationComplexity.reconstructScore x y : ℝ) / (v : ℝ) = 1 - relHammingDist x y := by
  rw [relHammingDist_eq_one_sub_reconstructScore hv]
  ring

/-- Real-valued coordinate agreement score in terms of `relHammingDist`. -/
theorem reconstructScore_cast_eq_mul_one_sub_relHammingDist (x y : Fin v → α) :
    (CommunicationComplexity.reconstructScore x y : ℝ) =
      (v : ℝ) * (1 - relHammingDist x y) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have h0 : CommunicationComplexity.reconstructScore x y = 0 :=
      Nat.le_zero.mp (reconstructScore_le x y)
    simp [h0]
  · have hv_ne : (v : ℝ) ≠ 0 := by positivity
    rw [relHammingDist_eq_one_sub_reconstructScore hv]
    field_simp [hv_ne]
    ring

end ReconstructScoreBridge

/-! ### 2. Base-2 and $q$-ary entropy bounds for Hamming ball volumes -/

section EntropyVolumeBounds

private lemma logb_two_natCast_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.logb 2 (q : ℝ) :=
  Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hq))

private lemma rpow_two_logb_two_natCast {q : ℕ} (hq : 2 ≤ q) :
    (2 : ℝ) ^ Real.logb 2 (q : ℝ) = (q : ℝ) :=
  Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

private lemma logb_two_sub_one_div_natCast {q : ℕ} (hq : 2 ≤ q) :
    Real.logb 2 (((q : ℝ) - 1) / (q : ℝ)) = Real.logb 2 ((q : ℝ) - 1) - Real.logb 2 (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq]
  exact Real.logb_div hq1_pos.ne' hq_pos.ne'

private lemma natCast_rpow_eq_rpow_two {q : ℕ} (hq : 2 ≤ q) (x : ℝ) :
    (q : ℝ) ^ x = (2 : ℝ) ^ (Real.logb 2 (q : ℝ) * x) := by
  conv_lhs => rw [← rpow_two_logb_two_natCast hq]
  rw [← Real.rpow_mul (by norm_num)]

private lemma natCast_rpow_mul_rpow_two {q : ℕ} (hq : 2 ≤ q) (v x : ℝ) :
    (q : ℝ) ^ v * (2 : ℝ) ^ x = (2 : ℝ) ^ (Real.logb 2 (q : ℝ) * v + x) := by
  rw [natCast_rpow_eq_rpow_two hq, ← Real.rpow_add (by norm_num)]

private lemma sub_natCast_div_eq_one_sub {v m : ℕ} (hm0 : 0 < m) (hmv : m ≤ v) :
    ((v - m : ℕ) : ℝ) / (v : ℝ) = 1 - (m : ℝ) / (v : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hm0 hmv).ne'
  rw [Nat.cast_sub hmv]
  field_simp [hv_ne]

private lemma mul_logb_two_mul_div_logb_two_eq {q : ℕ} (hq : 2 ≤ q) (v ε t : ℝ) :
    v * Real.logb 2 (q : ℝ) *
        (((1 - ε) * Real.logb 2 ((q : ℝ) - 1) + t) / Real.logb 2 (q : ℝ)) =
      Real.logb 2 (q : ℝ) * v +
        v * (t + (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / (q : ℝ)) - ε * Real.logb 2 (q : ℝ)) := by
  have hlogb_ne : Real.logb 2 (q : ℝ) ≠ 0 := (logb_two_natCast_pos hq).ne'
  rw [logb_two_sub_one_div_natCast hq]
  field_simp [hlogb_ne]
  ring

/-- Lower bound on the `q`-ary Hamming ball volume in terms of `Real.qaryEntropyBase`. -/
theorem div_succ_mul_qaryEntropyBase_le_hammingBallVolume {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : r ≤ n) :
    (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((r : ℝ) / n)) / (n + 1 : ℝ) ≤
      (TauCeti.hammingBallVolume q n r : ℝ) :=
  TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume hq hn hr

/-- Upper bound on the `q`-ary Hamming ball volume in terms of `Real.qaryEntropyBase`
when `r / n ≤ 1 - 1 / q`. -/
theorem hammingBallVolume_le_rpow_qaryEntropyBase {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : (r : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    (TauCeti.hammingBallVolume q n r : ℝ) ≤
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((r : ℝ) / n)) :=
  TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase hq hn hr

/-- Base-2 exponential identity `(q : ℝ) ^ (n * H_q(x)) = 2 ^ (n * log₂ q * H_q(x))`. -/
theorem rpow_qaryEntropyBase_eq_rpow_bits {q : ℕ} (hq : 2 ≤ q) (n x : ℝ) :
    (q : ℝ) ^ (n * Real.qaryEntropyBase q x) =
      (2 : ℝ) ^ (n * Real.logb 2 q * Real.qaryEntropyBase q x) := by
  rw [natCast_rpow_eq_rpow_two hq]
  ring_nf

/-- Upper bound on the `q`-ary Hamming ball volume as a base-2 exponential of normalized
`q`-ary entropy when `r / n ≤ 1 - 1 / q`. -/
theorem hammingBallVolume_le_rpow_bits {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : (r : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    (TauCeti.hammingBallVolume q n r : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 q * Real.qaryEntropyBase q ((r : ℝ) / n)) := by
  rw [← rpow_qaryEntropyBase_eq_rpow_bits hq]
  exact hammingBallVolume_le_rpow_qaryEntropyBase hq hn hr

/-- Lower bound on the `q`-ary Hamming ball volume as a base-2 exponential of normalized
`q`-ary entropy divided by `n + 1`. -/
theorem rpow_bits_div_le_hammingBallVolume {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (hr : r ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 q * Real.qaryEntropyBase q ((r : ℝ) / n)) / (n + 1 : ℝ) ≤
      (TauCeti.hammingBallVolume q n r : ℝ) := by
  rw [← rpow_qaryEntropyBase_eq_rpow_bits hq]
  exact div_succ_mul_qaryEntropyBase_le_hammingBallVolume hq hn hr

/-- Upper bound on the `q`-ary Hamming ball volume in terms of `realBinaryEntropyBits`
when `r / n ≤ 1 - 1 / q`. -/
theorem hammingBallVolume_le_rpow_binaryEntropyBits {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : (r : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    (TauCeti.hammingBallVolume q n r : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (((r : ℝ) / n) * Real.logb 2 ((q : ℝ) - 1) +
        realBinaryEntropyBits ((r : ℝ) / n))) := by
  have hlogb_ne : Real.logb 2 (q : ℝ) ≠ 0 := (logb_two_natCast_pos hq).ne'
  refine (hammingBallVolume_le_rpow_bits hq hn hr).trans_eq ?_
  rw [qaryEntropyBase_eq_realBinaryEntropyBits hq]
  congr 1
  field_simp [hlogb_ne]

/-- Lower bound on the `q`-ary Hamming ball volume in terms of `realBinaryEntropyBits`
divided by `n + 1`. -/
theorem rpow_binaryEntropyBits_div_le_hammingBallVolume {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : r ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * (((r : ℝ) / n) * Real.logb 2 ((q : ℝ) - 1) +
      realBinaryEntropyBits ((r : ℝ) / n))) / (n + 1 : ℝ) ≤
      (TauCeti.hammingBallVolume q n r : ℝ) := by
  have hlogb_ne : Real.logb 2 (q : ℝ) ≠ 0 := (logb_two_natCast_pos hq).ne'
  refine le_of_eq_of_le ?_ (rpow_bits_div_le_hammingBallVolume hq hn hr)
  rw [qaryEntropyBase_eq_realBinaryEntropyBits hq]
  congr 2
  field_simp [hlogb_ne]

/-- Exact base-2 exponential decomposition of `(q : ℝ) ^ (v * H_q((v - m) / v))` factoring out
`q ^ v`. -/
theorem qaryEntropyBase_one_sub_div_eq {q v m : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m) (hmv : m ≤ v) :
    let ε : ℝ := (m : ℝ) / v
    (q : ℝ) ^ ((v : ℝ) * Real.qaryEntropyBase q (((v - m : ℕ) : ℝ) / v)) =
      (q : ℝ) ^ (v : ℝ) *
        (2 : ℝ) ^ ((v : ℝ) * (realBinaryEntropyBits ε +
          (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / q) - ε * Real.logb 2 q)) := by
  intro ε
  have hlogb_ne : Real.logb 2 (q : ℝ) ≠ 0 := (logb_two_natCast_pos hq).ne'
  rw [sub_natCast_div_eq_one_sub hm0 hmv, rpow_qaryEntropyBase_eq_rpow_bits hq,
    qaryEntropyBase_eq_realBinaryEntropyBits hq, realBinaryEntropyBits_one_sub,
    natCast_rpow_mul_rpow_two hq]
  congr 1
  rw [logb_two_sub_one_div_natCast hq]
  field_simp [hlogb_ne]
  ring

/-- Exact base-2 exponential decomposition of `(q : ℝ) ^ (v * H_q((v - m) / v))` factoring out
`q ^ (v - m)`. -/
theorem rpow_qaryEntropyBase_one_sub_div_eq_sub_mul {q v m : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m)
    (hmv : m ≤ v) :
    let ε : ℝ := (m : ℝ) / v
    (q : ℝ) ^ ((v : ℝ) * Real.qaryEntropyBase q (((v - m : ℕ) : ℝ) / v)) =
      (q : ℝ) ^ ((v - m : ℕ) : ℝ) *
        (2 : ℝ) ^ ((v : ℝ) * (realBinaryEntropyBits ε +
          (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / q))) := by
  intro ε
  have hv_ne : (v : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hm0 hmv).ne'
  have hvm : ((v - m : ℕ) : ℝ) = (v : ℝ) - (m : ℝ) := by rw [Nat.cast_sub hmv]
  rw [qaryEntropyBase_one_sub_div_eq hq hm0 hmv, hvm, natCast_rpow_mul_rpow_two hq,
    natCast_rpow_mul_rpow_two hq]
  congr 1
  dsimp [ε]
  field_simp [hv_ne]
  ring

/-- Exact base-2 exponential identity for `(q : ℝ) ^ (v * H_q((v - m) / v))`. -/
theorem rpow_qaryEntropyBase_one_sub_div_eq_rpow_two {q v m : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m)
    (hmv : m ≤ v) :
    let ε : ℝ := (m : ℝ) / v
    (q : ℝ) ^ ((v : ℝ) * Real.qaryEntropyBase q (((v - m : ℕ) : ℝ) / v)) =
      (2 : ℝ) ^ ((v : ℝ) * (realBinaryEntropyBits ε +
        (1 - ε) * Real.logb 2 ((q : ℝ) - 1))) := by
  intro ε
  have hlogb_ne : Real.logb 2 (q : ℝ) ≠ 0 := (logb_two_natCast_pos hq).ne'
  rw [sub_natCast_div_eq_one_sub hm0 hmv, rpow_qaryEntropyBase_eq_rpow_bits hq,
    qaryEntropyBase_eq_realBinaryEntropyBits hq, realBinaryEntropyBits_one_sub]
  congr 1
  field_simp [hlogb_ne]
  ring

/-- Explicit lower bound on `TauCeti.hammingBallVolume q v (v - m)` for `2 ≤ q` and
`0 < m < v`. -/
theorem rpow_two_div_succ_le_hammingBallVolume_sub {q v m : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m)
    (hmv : m < v) :
    let ε : ℝ := (m : ℝ) / v
    (q : ℝ) ^ (v : ℝ) *
        (2 : ℝ) ^ ((v : ℝ) * (ε * Real.logb 2 ε⁻¹ +
          (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / q) - ε * Real.logb 2 q)) / (v + 1 : ℝ) ≤
      (TauCeti.hammingBallVolume q v (v - m) : ℝ) := by
  intro ε
  have hv_pos : 0 < v := lt_trans hm0 hmv
  have hv_real : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  have hε0 : 0 < ε := div_pos (by exact_mod_cast hm0) hv_real
  have hε1 : ε < 1 := (div_lt_one hv_real).mpr (by exact_mod_cast hmv)
  have hlogb_pos : 0 < Real.logb 2 (q : ℝ) := logb_two_natCast_pos hq
  -- Step 1: Bound the base-2 exponent from below via `qaryEntropyBase_one_sub_approx`.
  obtain ⟨h_approx, _⟩ := qaryEntropyBase_one_sub_approx hq hε0 hε1
  have hexp_le : Real.logb 2 (q : ℝ) * (v : ℝ) +
      (v : ℝ) * (ε * Real.logb 2 ε⁻¹ +
        (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / (q : ℝ)) - ε * Real.logb 2 (q : ℝ)) ≤
      (v : ℝ) * Real.logb 2 (q : ℝ) * Real.qaryEntropyBase q (1 - ε) := by
    have hmul := mul_le_mul_of_nonneg_left h_approx (mul_pos hv_real hlogb_pos).le
    have h1 := mul_logb_two_mul_div_logb_two_eq hq (v : ℝ) ε (ε * Real.logb 2 ε⁻¹)
    linarith
  -- Step 2: Exponentiate in base 2 and invoke the general lower entropy volume bound.
  have hrpow_le : (q : ℝ) ^ (v : ℝ) *
      (2 : ℝ) ^ ((v : ℝ) * (ε * Real.logb 2 ε⁻¹ +
        (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / (q : ℝ)) - ε * Real.logb 2 (q : ℝ))) ≤
      (q : ℝ) ^ ((v : ℝ) * Real.qaryEntropyBase q (((v - m : ℕ) : ℝ) / v)) := by
    rw [natCast_rpow_mul_rpow_two hq, sub_natCast_div_eq_one_sub hm0 hmv.le,
      rpow_qaryEntropyBase_eq_rpow_bits hq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  exact (div_le_div_of_nonneg_right hrpow_le (by positivity)).trans
    (div_succ_mul_qaryEntropyBase_le_hammingBallVolume hq hv_pos (Nat.sub_le v m))

/-- Explicit upper bound on `TauCeti.hammingBallVolume q v (v - m)` for `2 ≤ q`, `0 < m < v`,
and `v ≤ q * m` (so `(v - m) / v ≤ 1 - 1 / q`). -/
theorem hammingBallVolume_sub_le_rpow_two {q v m : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m) (hmv : m < v)
    (hvmq : v ≤ q * m) :
    let ε : ℝ := (m : ℝ) / v
    (TauCeti.hammingBallVolume q v (v - m) : ℝ) ≤
      (q : ℝ) ^ (v : ℝ) *
        (2 : ℝ) ^ ((v : ℝ) * (ε * (Real.logb 2 ε⁻¹ + 2 / Real.log 2) +
          (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / q) - ε * Real.logb 2 q)) := by
  intro ε
  have hv_pos : 0 < v := lt_trans hm0 hmv
  have hv_real : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
  have hε0 : 0 < ε := div_pos (by exact_mod_cast hm0) hv_real
  have hε1 : ε < 1 := (div_lt_one hv_real).mpr (by exact_mod_cast hmv)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hlogb_pos : 0 < Real.logb 2 (q : ℝ) := logb_two_natCast_pos hq
  -- Step 1: Verify the Gilbert--Varshamov radius condition `(v - m) / v ≤ 1 - 1 / q`.
  have hrad : (((v - m : ℕ) : ℝ) / (v : ℝ)) ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_natCast_div_eq_one_sub hm0 hmv.le]
    have hinv : 1 / (q : ℝ) ≤ ε := by
      rw [div_le_div_iff₀ hq_pos hv_real]
      exact_mod_cast (by simpa [mul_comm] using hvmq : 1 * v ≤ m * q)
    linarith
  -- Step 2: Upper-bound the base-2 exponent via `qaryEntropyBase_one_sub_approx` and exponentiate.
  obtain ⟨_, h_approx⟩ := qaryEntropyBase_one_sub_approx hq hε0 hε1
  have hexp_le : (v : ℝ) * Real.logb 2 (q : ℝ) * Real.qaryEntropyBase q (1 - ε) ≤
      Real.logb 2 (q : ℝ) * (v : ℝ) +
        (v : ℝ) * (ε * (Real.logb 2 ε⁻¹ + 2 / Real.log 2) +
          (1 - ε) * Real.logb 2 (((q : ℝ) - 1) / (q : ℝ)) - ε * Real.logb 2 (q : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h_approx (mul_pos hv_real hlogb_pos).le
    have h1 := mul_logb_two_mul_div_logb_two_eq hq (v : ℝ) ε
      (ε * (Real.logb 2 ε⁻¹ + 2 / Real.log 2))
    linarith
  refine (hammingBallVolume_le_rpow_qaryEntropyBase hq hv_pos hrad).trans ?_
  rw [sub_natCast_div_eq_one_sub hm0 hmv.le, rpow_qaryEntropyBase_eq_rpow_bits hq,
    natCast_rpow_mul_rpow_two hq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

end EntropyVolumeBounds

/-! ### 3. Hamming-ball coordinate-agreement extremal property -/

section AgreementExtremal

private lemma reconstructScore_le_of_notMem_hammingBall {α : Type*} [Fintype α] [DecidableEq α]
    {v : ℕ} {b z : Fin v → α} {r : ℕ} (hz : z ∉ TauCeti.hammingBall b r) :
    CommunicationComplexity.reconstructScore z b ≤ v - (r + 1) := by
  have hdist : r < hammingDist b z := by
    by_contra hle
    exact hz (TauCeti.mem_hammingBall.mpr (not_lt.mp hle))
  rw [reconstructScore_eq_sub_hammingDist, hammingDist_comm]
  omega

private lemma le_reconstructScore_of_mem_hammingBall {α : Type*} [Fintype α] [DecidableEq α]
    {v : ℕ} {b z : Fin v → α} {r : ℕ} (hz : z ∈ TauCeti.hammingBall b r) :
    v - r ≤ CommunicationComplexity.reconstructScore z b := by
  have hdist : hammingDist b z ≤ r := TauCeti.mem_hammingBall.mp hz
  rw [reconstructScore_eq_sub_hammingDist, hammingDist_comm]
  omega

/-- Exact sum of `CommunicationComplexity.reconstructScore z b` over all `z` in the Hamming ball
`TauCeti.hammingBall b r`. -/
theorem sum_reconstructScore_hammingBall {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (b : Fin v → α) (r : ℕ) :
    ∑ z ∈ TauCeti.hammingBall b r, CommunicationComplexity.reconstructScore z b =
      ∑ j ∈ Finset.range (r + 1),
        TauCeti.hammingSphereVolume (Fintype.card α) v j * (v - j) := by
  rw [TauCeti.hammingBall_eq_biUnion_hammingSphere]
  rw [Finset.sum_biUnion
    (fun i _ j _ hij ↦ TauCeti.pairwiseDisjoint_hammingSphere b (Set.univ : Set ℕ)
      trivial trivial hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∑ z ∈ TauCeti.hammingSphere b j, CommunicationComplexity.reconstructScore z b =
      ∑ _z ∈ TauCeti.hammingSphere b j, (v - j) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hdist : hammingDist b z = j := (TauCeti.mem_hammingSphere.mp hz)
    rw [reconstructScore_eq_sub_hammingDist, hammingDist_comm, hdist]
  rw [hcongr, Finset.sum_const, smul_eq_mul, TauCeti.card_hammingSphere, Fintype.card_fin]

/-- Natural-number Hamming-ball rearrangement inequality: for any `P : Finset (Fin v → α)` with
`(TauCeti.hammingBall b r).card ≤ P.card` and `r ≤ v`, the total reconstruction score over `P` is
bounded by that over `TauCeti.hammingBall b r` plus `(P.card - (TauCeti.hammingBall b r).card) *
(v - r)`. -/
theorem sum_reconstructScore_le_of_card_ge_hammingBall {α : Type*} [Fintype α] [DecidableEq α]
    {v : ℕ} (b : Fin v → α) (P : Finset (Fin v → α)) {r : ℕ} (hr : r ≤ v)
    (hcard : (TauCeti.hammingBall b r).card ≤ P.card) :
    ∑ z ∈ P, CommunicationComplexity.reconstructScore z b ≤
      ∑ z ∈ TauCeti.hammingBall b r, CommunicationComplexity.reconstructScore z b +
        (P.card - (TauCeti.hammingBall b r).card) * (v - r) := by
  set B : Finset (Fin v → α) := TauCeti.hammingBall b r
  -- Step 1: Decompose `P` and `B` around `P ∩ B` and relate the difference cardinalities.
  have hdisj1 : Disjoint (P \ B) (P ∩ B) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).2
  have hdisj2 : Disjoint (B \ P) (P ∩ B) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).1
  have hP_split : ∑ z ∈ P, CommunicationComplexity.reconstructScore z b =
      ∑ z ∈ P \ B, CommunicationComplexity.reconstructScore z b +
        ∑ z ∈ P ∩ B, CommunicationComplexity.reconstructScore z b := by
    rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
  have hB_split : ∑ z ∈ B, CommunicationComplexity.reconstructScore z b =
      ∑ z ∈ B \ P, CommunicationComplexity.reconstructScore z b +
        ∑ z ∈ P ∩ B, CommunicationComplexity.reconstructScore z b := by
    rw [← Finset.sum_union hdisj2, Finset.inter_comm, Finset.sdiff_union_inter]
  have hP_card : P.card = (P ∩ B).card + (P \ B).card := by
    have h := Finset.card_sdiff_add_card_inter P B
    omega
  have hB_card : B.card = (P ∩ B).card + (B \ P).card := by
    have h := Finset.card_sdiff_add_card_inter B P
    rw [Finset.inter_comm] at h
    omega
  have hsdiff_card : (B \ P).card ≤ (P \ B).card := by omega
  have hdiff_eq : (P \ B).card - (B \ P).card = P.card - B.card := by omega
  -- Step 2: Bound each term outside `B` above by `v - r` and each term inside `B` below by `v - r`.
  have h_out : ∑ z ∈ P \ B, CommunicationComplexity.reconstructScore z b ≤
      (P \ B).card * (v - r) := by
    refine (Finset.sum_le_sum fun z hz ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
    have hle := reconstructScore_le_of_notMem_hammingBall (Finset.mem_sdiff.mp hz).2
    omega
  have h_in : (B \ P).card * (v - r) ≤
      ∑ z ∈ B \ P, CommunicationComplexity.reconstructScore z b := by
    refine le_of_eq_of_le (by rw [Finset.sum_const, smul_eq_mul])
      (Finset.sum_le_sum fun z hz ↦ ?_)
    exact le_reconstructScore_of_mem_hammingBall (Finset.mem_sdiff.mp hz).1
  have h_excess : (P \ B).card * (v - r) =
      (B \ P).card * (v - r) + (P.card - B.card) * (v - r) := by
    rw [← hdiff_eq, ← Nat.add_mul, Nat.add_sub_of_le hsdiff_card]
  omega

/-- Real-valued Hamming-ball rearrangement inequality: for any `P : Finset (Fin v → α)` with
`(TauCeti.hammingBall b r).card ≤ P.card` and `r ≤ v`,
`∑ z ∈ P, (reconstructScore z b : ℝ) ≤ ∑ z ∈ TauCeti.hammingBall b r, (reconstructScore z b : ℝ)
+ ((P.card : ℝ) - (TauCeti.hammingBall b r).card) * (v - r : ℝ)`. -/
theorem sum_reconstructScore_le_of_card_ge_hammingBall_real {α : Type*} [Fintype α]
    [DecidableEq α] {v : ℕ} (b : Fin v → α) (P : Finset (Fin v → α)) {r : ℕ} (hr : r ≤ v)
    (hcard : (TauCeti.hammingBall b r).card ≤ P.card) :
    ∑ z ∈ P, (CommunicationComplexity.reconstructScore z b : ℝ) ≤
      ∑ z ∈ TauCeti.hammingBall b r, (CommunicationComplexity.reconstructScore z b : ℝ) +
        ((P.card : ℝ) - ((TauCeti.hammingBall b r).card : ℝ)) * ((v : ℝ) - (r : ℝ)) := by
  have hnat : (∑ z ∈ P, (CommunicationComplexity.reconstructScore z b : ℝ)) ≤
      (∑ z ∈ TauCeti.hammingBall b r, (CommunicationComplexity.reconstructScore z b : ℝ)) +
        (((P.card - (TauCeti.hammingBall b r).card : ℕ) : ℝ)) * (((v - r : ℕ) : ℝ)) := by
    exact_mod_cast sum_reconstructScore_le_of_card_ge_hammingBall b P hr hcard
  rwa [Nat.cast_sub hcard, Nat.cast_sub hr] at hnat

/-- Exact extremal property of the Hamming ball: among subsets `P` of the same cardinality as
`TauCeti.hammingBall b r` (`r ≤ v`), `TauCeti.hammingBall b r` maximizes the sum of
`reconstructScore z b`. -/
theorem sum_reconstructScore_le_hammingBall {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (b : Fin v → α) (P : Finset (Fin v → α)) {r : ℕ} (hr : r ≤ v)
    (hcard : P.card = (TauCeti.hammingBall b r).card) :
    ∑ z ∈ P, CommunicationComplexity.reconstructScore z b ≤
      ∑ z ∈ TauCeti.hammingBall b r, CommunicationComplexity.reconstructScore z b := by
  have h := sum_reconstructScore_le_of_card_ge_hammingBall b P hr hcard.ge
  simpa [hcard] using h

/-- Two-radius decomposition of the reconstruction score sum over `TauCeti.hammingBall b r`:
splitting at an inner radius `r' ≤ r` bounds the inner ball by `v` per element and the outer
annulus `TauCeti.hammingBall b r \ TauCeti.hammingBall b r'` by `v - (r' + 1)` per element. -/
theorem sum_reconstructScore_hammingBall_split {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (b : Fin v → α) {r' r : ℕ} (hr : r' ≤ r) :
    ∑ z ∈ TauCeti.hammingBall b r, CommunicationComplexity.reconstructScore z b ≤
      (TauCeti.hammingBall b r').card * v +
        ((TauCeti.hammingBall b r).card - (TauCeti.hammingBall b r').card) *
          (v - (r' + 1)) := by
  set B : Finset (Fin v → α) := TauCeti.hammingBall b r
  set B' : Finset (Fin v → α) := TauCeti.hammingBall b r'
  have hsub : B' ⊆ B := fun z hz ↦
    TauCeti.mem_hammingBall.mpr ((TauCeti.mem_hammingBall.mp hz).trans hr)
  have hdisj : Disjoint (B \ B') B' := Finset.disjoint_left.mpr fun z hz1 hz2 ↦
    (Finset.mem_sdiff.mp hz1).2 hz2
  have hsplit : ∑ z ∈ B, CommunicationComplexity.reconstructScore z b =
      ∑ z ∈ B \ B', CommunicationComplexity.reconstructScore z b +
        ∑ z ∈ B', CommunicationComplexity.reconstructScore z b := by
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_of_subset hsub]
  have h_inner : ∑ z ∈ B', CommunicationComplexity.reconstructScore z b ≤ B'.card * v := by
    refine (Finset.sum_le_sum fun z _ ↦ reconstructScore_le z b).trans_eq ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hcard_sdiff : (B \ B').card = B.card - B'.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have h_outer : ∑ z ∈ B \ B', CommunicationComplexity.reconstructScore z b ≤
      (B.card - B'.card) * (v - (r' + 1)) := by
    rw [← hcard_sdiff]
    refine (Finset.sum_le_sum fun z hz ↦
      reconstructScore_le_of_notMem_hammingBall (Finset.mem_sdiff.mp hz).2).trans_eq ?_
    rw [Finset.sum_const, smul_eq_mul]
  omega

/-- Real-valued two-radius decomposition of the reconstruction score sum over
`TauCeti.hammingBall b r` for `r' ≤ r` and `r' + 1 ≤ v`. -/
theorem sum_reconstructScore_hammingBall_split_real {α : Type*} [Fintype α] [DecidableEq α]
    {v : ℕ} (b : Fin v → α) {r' r : ℕ} (hr : r' ≤ r) (hr'v : r' + 1 ≤ v) :
    ∑ z ∈ TauCeti.hammingBall b r, (CommunicationComplexity.reconstructScore z b : ℝ) ≤
      ((TauCeti.hammingBall b r').card : ℝ) * (v : ℝ) +
        (((TauCeti.hammingBall b r).card : ℝ) - ((TauCeti.hammingBall b r').card : ℝ)) *
          ((v : ℝ) - (r' : ℝ) - 1) := by
  have hsub : TauCeti.hammingBall b r' ⊆ TauCeti.hammingBall b r := fun z hz ↦
    TauCeti.mem_hammingBall.mpr ((TauCeti.mem_hammingBall.mp hz).trans hr)
  have hcard_le : (TauCeti.hammingBall b r').card ≤ (TauCeti.hammingBall b r).card :=
    Finset.card_le_card hsub
  have hnat : (∑ z ∈ TauCeti.hammingBall b r,
      (CommunicationComplexity.reconstructScore z b : ℝ)) ≤
      ((TauCeti.hammingBall b r').card : ℝ) * (v : ℝ) +
        (((TauCeti.hammingBall b r).card - (TauCeti.hammingBall b r').card : ℕ) : ℝ) *
          (((v - (r' + 1) : ℕ) : ℝ)) := by
    exact_mod_cast sum_reconstructScore_hammingBall_split b hr
  rw [Nat.cast_sub hcard_le, Nat.cast_sub hr'v] at hnat
  simpa [Nat.cast_add, Nat.cast_one, sub_sub] using hnat

/-- Coarse two-radius bound on the reconstruction score sum over `TauCeti.hammingBall b r`:
`∑ z ∈ TauCeti.hammingBall b r, reconstructScore z b ≤
(TauCeti.hammingBall b r').card * v + (TauCeti.hammingBall b r).card * (v - (r' + 1))`. -/
theorem sum_reconstructScore_hammingBall_le_of_le {α : Type*} [Fintype α] [DecidableEq α] {v : ℕ}
    (b : Fin v → α) {r' r : ℕ} (hr : r' ≤ r) :
    ∑ z ∈ TauCeti.hammingBall b r, CommunicationComplexity.reconstructScore z b ≤
      (TauCeti.hammingBall b r').card * v +
        (TauCeti.hammingBall b r).card * (v - (r' + 1)) := by
  refine (sum_reconstructScore_hammingBall_split b hr).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _

/-- Discrete integer radius selection: for any nonempty subset `P : Finset (Fin v → α)`, there
exists an integer radius `r ≤ v` such that `hammingBallVolume (Fintype.card α) v r ≤ P.card` and
either `r = v` or `P.card < hammingBallVolume (Fintype.card α) v (r + 1)`. -/
theorem exists_radius_hammingBallVolume_le_card {α : Type*} [Fintype α] {v : ℕ}
    (P : Finset (Fin v → α)) (hP : P.Nonempty) :
    ∃ r ≤ v, TauCeti.hammingBallVolume (Fintype.card α) v r ≤ P.card ∧
      (r = v ∨ P.card < TauCeti.hammingBallVolume (Fintype.card α) v (r + 1)) := by
  classical
  let S : Finset ℕ := (Finset.range (v + 1)).filter
    (fun r ↦ TauCeti.hammingBallVolume (Fintype.card α) v r ≤ P.card)
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ v), ?_⟩
    rw [TauCeti.hammingBallVolume_zero_right]
    exact Finset.Nonempty.card_pos hP
  have hS : S.Nonempty := ⟨0, h0S⟩
  refine ⟨S.max' hS, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem hS)).1)
  · exact (Finset.mem_filter.mp (S.max'_mem hS)).2
  · by_cases hrv : S.max' hS = v
    · exact Or.inl hrv
    · right
      have hrv_lt : S.max' hS < v :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp
          (Finset.mem_filter.mp (S.max'_mem hS)).1)) hrv
      have hnot : S.max' hS + 1 ∉ S := fun hmem ↦
        Nat.not_succ_le_self (S.max' hS) (Finset.le_max' S _ hmem)
      rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
      exact not_le.mp (hnot (Nat.succ_lt_succ hrv_lt))

end AgreementExtremal

/-! ### 4. Concrete non-vacuity example -/

-- Non-vacuity check on `Fin 3 → Fin 2` exhibiting exact values of `relHammingDist`,
-- `CommunicationComplexity.reconstructScore`, `TauCeti.hammingBallVolume`, and the Hamming-ball
-- rearrangement bound `sum_reconstructScore_le_of_card_ge_hammingBall`.
example :
    ∃ (x y : Fin 3 → Fin 2) (P : Finset (Fin 3 → Fin 2)),
      relHammingDist x y = 1 / 3 ∧
      CommunicationComplexity.reconstructScore x y = 2 ∧
      TauCeti.hammingBallVolume 2 3 1 = 4 ∧
      (TauCeti.hammingBall x 1).card ≤ P.card ∧
      ∑ z ∈ P, CommunicationComplexity.reconstructScore z x ≤
        ∑ z ∈ TauCeti.hammingBall x 1, CommunicationComplexity.reconstructScore z x +
          (P.card - (TauCeti.hammingBall x 1).card) * (3 - 1) := by
  let x : Fin 3 → Fin 2 := ![0, 0, 0]
  let y : Fin 3 → Fin 2 := ![0, 1, 0]
  let P : Finset (Fin 3 → Fin 2) := insert ![1, 1, 0] (TauCeti.hammingBall x 1)
  refine ⟨x, y, P, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : hammingDist x y = 1 := by decide
    rw [relHammingDist_def, hd, Fintype.card_fin]
    norm_num
  · rw [reconstructScore_def]
    decide
  · rw [TauCeti.hammingBallVolume_def]
    decide
  · exact Finset.card_le_card (Finset.subset_insert _ _)
  · exact sum_reconstructScore_le_of_card_ge_hammingBall x P (by decide)
      (Finset.card_le_card (Finset.subset_insert _ _))

end PaperLib.InformationTheory.Coding
