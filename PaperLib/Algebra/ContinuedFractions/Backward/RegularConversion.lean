/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.ContinuedFractions.Backward.Convergence
public import PaperLib.NumberTheory.DiophantineApproximation.Jarnik

import PaperLib.Algebra.ContinuedFractions.Cylinders

/-!
# Dajani–Kraaikamp Conversion Between Regular and Backward Continued Fractions

Establishes the exact Möbius block correspondence and digit-run transformation between regular
continued fractions (RCF) and backward continued fractions (BCF) on `[0, 1)`, following Dajani and
Kraaikamp (2000):

1. **Block Möbius equivalence (`iterate_renyiBranch_two_comp_renyiBranch_add_two`)**: for all
   positive integers `a, c ≥ 1` and `t ≥ 0`,
   `(renyiBranch 2)^[a - 1] (renyiBranch (c + 2) t) = gaussBranch a (gaussBranch c t)`.
2. **Non-`2` BCF jump positions (`bcfJumpPos`) and run-length sequence (`bcfToRcfSeq`)**: for any
   sequence `b : ℕ → ℕ` with `b i ≥ 2` (`i ≥ 1`) and `b n ≥ 3` infinitely often, the strictly
   increasing enumeration `0 = n₀ < n₁ < n₂ < …` of `{n ≥ 1 | 3 ≤ b n}` defines the RCF digit
   sequence `a_{2k+1} = n_{k+1} - n_k` and `a_{2k+2} = b_{n_{k+1}} - 2`.
3. **Exact RCF ↔ BCF digit identity and Diophantine corollaries**:
   `bcfInfEval 1 b = infEvalInt 0 (bcfToRcfSeq b)`, yielding `cfDigit x = bcfToRcfSeq (bcfDigit x)`
   for every irrational `x ∈ [0, 1)`, bad approximability whenever `3 ≤ bcfDigit x n ≤ B` for all
   `n ≥ 1`, and `bcfDigit x n ∈ [2, M + 2]` whenever `x ∈ Real.rcfBoundedDigitsSet M`.

## Main definitions

- `PaperLib.GenContFract.bcfJumpPos`: strictly increasing enumeration of indices `n ≥ 1` where
  `3 ≤ b n`.
- `PaperLib.GenContFract.bcfToRcfSeq`: Dajani–Kraaikamp run-length RCF partial-quotient sequence
  associated to a BCF digit sequence.

## Main results

- `PaperLib.GenContFract.iterate_renyiBranch_two_comp_renyiBranch_add_two`: Möbius block identity
  equating `(ψ₂)^[a - 1] ∘ ψ_{c + 2}` with `gaussBranch a ∘ gaussBranch c`.
- `PaperLib.GenContFract.bcfJumpPos_strictMono`, `PaperLib.GenContFract.three_le_at_bcfJumpPos`,
  `PaperLib.GenContFract.eq_two_of_bcfJumpPos_lt`,
  `PaperLib.GenContFract.exists_bcfJumpPos_interval`,
  `PaperLib.GenContFract.bcfJumpPos_eq_of_three_le`: jump-position order and interval laws.
- `PaperLib.GenContFract.one_le_bcfToRcfSeq`,
  `PaperLib.GenContFract.bcfInfEval_one_eq_infEvalInt_bcfToRcfSeq`,
  `PaperLib.GenContFract.cfDigit_eq_bcfToRcfSeq`,
  `PaperLib.GenContFract.cfDigit_two_mul_add_one_eq_bcfJumpPos_sub`,
  `PaperLib.GenContFract.cfDigit_two_mul_add_two_eq_bcfDigit_sub_two`: Dajani–Kraaikamp RCF/BCF
  digit transformation.
- `PaperLib.GenContFract.hasBoundedPartialQuotients_of_three_le_bcfDigit`,
  `PaperLib.GenContFract.bcfDigit_mem_Icc_of_mem_rcfBoundedDigitsSet`: bounded-digit corollaries.

## References

- R. L. Adler and L. Flatto, *The backward continued fraction map and geodesic flow*,
  Ergodic Theory Dynam. Systems 4 (1984), 487–492. DOI: `10.1017/s0143385700002583`.
- K. Dajani and C. Kraaikamp, *The mother of all continued fractions*,
  Colloq. Math. 84/85 (2000), 109–123. DOI: `10.4064/cm-84/85-1-109-123`.
- K. Dajani and C. Kraaikamp, *Ergodic Theory of Numbers*, Carus Math. Monogr. 29, MAA/AMS, 2002.
  DOI: `10.5948/upo9781614440277`.
-/

public section

open Filter Function Set Topology

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Block Möbius Equivalence -/

section MobiusBlock

/-- **Möbius block identity**: for positive integers `a, c ≥ 1` and real `t ≥ 0`,
`(ψ₂)^[a - 1] (ψ_{c + 2} t) = gaussBranch a (gaussBranch c t)`. -/
theorem iterate_renyiBranch_two_comp_renyiBranch_add_two {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    (renyiBranch 2)^[a - 1] (renyiBranch ((c + 2 : ℕ) : ℝ) t) =
      gaussBranch (a : ℝ) (gaussBranch (c : ℝ) t) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) + t := by
    have : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
    linarith
  have : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_nonneg : 0 ≤ renyiBranch ((c + 2 : ℕ) : ℝ) t :=
    renyiBranch_nonneg_of_nonneg (by push_cast; linarith) ht
  rw [iterate_renyiBranch_two hu_nonneg (a - 1), renyiBranch_def, gaussBranch_def,
    gaussBranch_def, genGaussBranch_def, genGaussBranch_def]
  have ha_cast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  have hc2_cast : ((c + 2 : ℕ) : ℝ) = (c : ℝ) + 2 := by push_cast; ring
  rw [ha_cast, hc2_cast]
  have hd1 : t + ((c : ℝ) + 2) - 1 = (c : ℝ) + t + 1 := by ring
  rw [hd1]
  have hd2 : (c : ℝ) + t + 1 ≠ 0 := by linarith
  have hd3 : (a : ℝ) * ((c : ℝ) + t) + 1 ≠ 0 := by positivity
  have hd4 : (a : ℝ) + 1 / ((c : ℝ) + t) ≠ 0 := by positivity
  have hnum : 1 - 1 / ((c : ℝ) + t + 1) = ((c : ℝ) + t) / ((c : ℝ) + t + 1) := by
    field_simp [hd2]; ring
  have hden : ((a : ℝ) - 1) * (((c : ℝ) + t) / ((c : ℝ) + t + 1)) + 1 =
      ((a : ℝ) * ((c : ℝ) + t) + 1) / ((c : ℝ) + t + 1) := by
    field_simp [hd2]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hd2]
  field_simp [hc_pos.ne', hd3, hd4]

end MobiusBlock

/-! ### Non-`2` BCF Jump Positions and Run-Length RCF Sequence -/

section JumpPositions

private lemma exists_gt_three_le {b : ℕ → ℕ} (hfreq : ∃ᶠ n in atTop, 3 ≤ b n) (m : ℕ) :
    ∃ n : ℕ, m < n ∧ 3 ≤ b n := by
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, hge, hb⟩ := hfreq (m + 1)
  exact ⟨n, by omega, hb⟩

/-- Strictly increasing enumeration `0 = n₀ < n₁ < n₂ < …` of the positions `n ≥ 1` where
`3 ≤ b n`, defined via `Nat.find` when `3 ≤ b n` holds infinitely often (and `0` otherwise). -/
noncomputable def bcfJumpPos (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      by
        classical
        exact if h : ∃ᶠ n in atTop, 3 ≤ b n then
          Nat.find (exists_gt_three_le h (bcfJumpPos b k))
        else 0

@[simp, grind =] theorem bcfJumpPos_zero (b : ℕ → ℕ) : bcfJumpPos b 0 = 0 := by
  simp [bcfJumpPos]

section FrequentThree

variable {b : ℕ → ℕ} (hfreq : ∃ᶠ n in atTop, 3 ≤ b n)
include hfreq

private lemma bcfJumpPos_succ_spec (k : ℕ) :
    bcfJumpPos b k < bcfJumpPos b (k + 1) ∧ 3 ≤ b (bcfJumpPos b (k + 1)) ∧
      ∀ m < bcfJumpPos b (k + 1), ¬ (bcfJumpPos b k < m ∧ 3 ≤ b m) := by
  have heq : bcfJumpPos b (k + 1) = Nat.find (exists_gt_three_le hfreq (bcfJumpPos b k)) := by
    simp [bcfJumpPos, hfreq]
  rw [heq]
  exact ⟨(Nat.find_spec (exists_gt_three_le hfreq (bcfJumpPos b k))).1,
    (Nat.find_spec (exists_gt_three_le hfreq (bcfJumpPos b k))).2,
    fun m hm ↦ Nat.find_min (exists_gt_three_le hfreq (bcfJumpPos b k)) hm⟩

/-- Strict step growth `bcfJumpPos b k < bcfJumpPos b (k + 1)`. -/
theorem bcfJumpPos_lt_succ (k : ℕ) : bcfJumpPos b k < bcfJumpPos b (k + 1) :=
  (bcfJumpPos_succ_spec hfreq k).1

/-- `bcfJumpPos b` is strictly increasing on `ℕ`. -/
theorem bcfJumpPos_strictMono : StrictMono (bcfJumpPos b) :=
  strictMono_nat_of_lt_succ (bcfJumpPos_lt_succ hfreq)

/-- Positivity `1 ≤ bcfJumpPos b (k + 1)`. -/
theorem one_le_bcfJumpPos_succ (k : ℕ) : 1 ≤ bcfJumpPos b (k + 1) := by
  have := bcfJumpPos_lt_succ hfreq k; omega

/-- At every positive jump index `k + 1`, the digit satisfies `3 ≤ b (bcfJumpPos b (k + 1))`. -/
theorem three_le_at_bcfJumpPos (k : ℕ) : 3 ≤ b (bcfJumpPos b (k + 1)) :=
  (bcfJumpPos_succ_spec hfreq k).2.1

/-- Every intermediate index `m` strictly between `bcfJumpPos b k` and `bcfJumpPos b (k + 1)`
has digit `b m = 2` whenever `∀ i ≥ 1, 2 ≤ b i`. -/
theorem eq_two_of_bcfJumpPos_lt (hb : ∀ i, 1 ≤ i → 2 ≤ b i) {k m : ℕ}
    (hlo : bcfJumpPos b k < m) (hhi : m < bcfJumpPos b (k + 1)) : b m = 2 := by
  have hnot := (bcfJumpPos_succ_spec hfreq k).2.2 m hhi
  have hm2 : 2 ≤ b m := hb m (by omega)
  omega

/-- Every positive integer `m ≥ 1` lies in a unique half-open interval
`(bcfJumpPos b k, bcfJumpPos b (k + 1)]`. -/
theorem exists_bcfJumpPos_interval {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, bcfJumpPos b k < m ∧ m ≤ bcfJumpPos b (k + 1) := by
  have hex : ∃ j : ℕ, m ≤ bcfJumpPos b j :=
    ⟨m, (bcfJumpPos_strictMono hfreq).id_le m⟩
  let j := Nat.find hex
  have hj_ge : m ≤ bcfJumpPos b j := Nat.find_spec hex
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, bcfJumpPos_zero] at hj_ge
    omega
  obtain ⟨k, hjk⟩ := Nat.exists_eq_add_of_le' hj_pos
  refine ⟨k, ?_, by rwa [← hjk]⟩
  by_contra hle
  push Not at hle
  exact Nat.find_min hex (by omega : k < j) hle

/-- If `3 ≤ b i` for all `i ≥ 1`, then `bcfJumpPos b k = k` for all `k : ℕ`. -/
theorem bcfJumpPos_eq_of_three_le (hb3 : ∀ i, 1 ≤ i → 3 ≤ b i) (k : ℕ) :
    bcfJumpPos b k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgt := bcfJumpPos_lt_succ hfreq k
    rw [ih] at hgt
    have hnot : ¬ (k + 1 < bcfJumpPos b (k + 1)) := by
      intro hlt
      exact (bcfJumpPos_succ_spec hfreq k).2.2 (k + 1) hlt
        ⟨by rw [ih]; omega, hb3 (k + 1) (by omega)⟩
    omega

end FrequentThree

/-- Run-length RCF partial-quotient sequence `a(b)` associated to a BCF sequence `b : ℕ → ℕ`:
`a₀ = 0`, `a_{2k+1} = bcfJumpPos b (k + 1) - bcfJumpPos b k`, and
`a_{2k+2} = b (bcfJumpPos b (k + 1)) - 2`. -/
noncomputable def bcfToRcfSeq (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      if Even n then
        bcfJumpPos b (n / 2 + 1) - bcfJumpPos b (n / 2)
      else
        b (bcfJumpPos b (n / 2 + 1)) - 2

@[simp, grind =] theorem bcfToRcfSeq_zero (b : ℕ → ℕ) : bcfToRcfSeq b 0 = 0 := by
  simp [bcfToRcfSeq]

@[simp, grind =] theorem bcfToRcfSeq_two_mul_add_one (b : ℕ → ℕ) (k : ℕ) :
    bcfToRcfSeq b (2 * k + 1) = bcfJumpPos b (k + 1) - bcfJumpPos b k := by
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hdiv : (2 * k) / 2 = k := by omega
  simp [bcfToRcfSeq, hev, hdiv]

@[simp, grind =] theorem bcfToRcfSeq_two_mul_add_two (b : ℕ → ℕ) (k : ℕ) :
    bcfToRcfSeq b (2 * k + 2) = b (bcfJumpPos b (k + 1)) - 2 := by
  have hnot : ¬ Even (2 * k + 1) := by
    rintro ⟨r, hr⟩; omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [bcfToRcfSeq, hnot, hdiv]

/-- Every positive index of `bcfToRcfSeq b` is at least `1` when `3 ≤ b n` infinitely often. -/
theorem one_le_bcfToRcfSeq {b : ℕ → ℕ} (hfreq : ∃ᶠ n in atTop, 3 ≤ b n) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ bcfToRcfSeq b j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [bcfToRcfSeq_two_mul_add_one]
    have := bcfJumpPos_lt_succ hfreq k; omega
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, bcfToRcfSeq_two_mul_add_two]
    have := three_le_at_bcfJumpPos hfreq k; omega

end JumpPositions

/-! ### Exact Dajani–Kraaikamp Evaluation and Digit Identities -/

section DajaniKraaikamp

private lemma iterate_renyiBranch_two_eq_foldr (m : ℕ) (t : ℝ) :
    ((List.range m).map fun _ ↦ (2 : ℝ)).foldr renyiBranch t = (renyiBranch 2)^[m] t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append,
      List.foldr_cons, List.foldr_nil, ih]
    exact (Function.iterate_succ_apply (renyiBranch 2) m t).symm

private lemma bcfInfEval_one_jumpStep {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ i → 2 ≤ b i)
    (hfreq : ∃ᶠ n in atTop, 3 ≤ b n) (k : ℕ) :
    bcfInfEval 1 (fun i ↦ b (bcfJumpPos b k + i)) =
      gaussBranch (bcfToRcfSeq b (2 * k + 1) : ℝ)
        (gaussBranch (bcfToRcfSeq b (2 * k + 2) : ℝ)
          (bcfInfEval 1 (fun i ↦ b (bcfJumpPos b (k + 1) + i)))) := by
  have hm_lt : bcfJumpPos b k < bcfJumpPos b (k + 1) := bcfJumpPos_lt_succ hfreq k
  let d := bcfJumpPos b (k + 1) - bcfJumpPos b k
  let b' : ℕ → ℕ := fun i ↦ b (bcfJumpPos b k + i)
  have hb' : ∀ i, 1 ≤ i → 2 ≤ b' i := fun i hi ↦ hb (bcfJumpPos b k + i) (by omega)
  have htail_ge : ∀ i, 1 ≤ i → 2 ≤ b (bcfJumpPos b (k + 1) + i) :=
    fun i hi ↦ hb (bcfJumpPos b (k + 1) + i) (by omega)
  have heval := bcfInfEval_eq_bcfParamEval hb' 1 d
  rw [bcfParamEval_eq_foldr (fun j hj _ ↦ hb' j hj) 1
    (bcfInfEval_one_mem_Ico fun i hi ↦ hb' (d + i) (by omega)).1] at heval
  have hshift_eq : (fun i ↦ b' (d + i)) = (fun i ↦ b (bcfJumpPos b (k + 1) + i)) := by
    ext i; dsimp only [b', d]; congr 1; omega
  rw [hshift_eq] at heval
  have hlist : ((List.range d).map fun i ↦ (b' (i + 1) : ℝ)) =
      ((List.range (d - 1)).map fun _ ↦ (2 : ℝ)) ++ [(b (bcfJumpPos b (k + 1)) : ℝ)] := by
    have hd_succ : d = (d - 1) + 1 := by dsimp only [d]; omega
    conv_lhs => rw [hd_succ, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun i hi ↦ ?_
      have hi_lt : i < d - 1 := List.mem_range.mp hi
      have h2 := eq_two_of_bcfJumpPos_lt hfreq hb
        (show bcfJumpPos b k < bcfJumpPos b k + (i + 1) by omega)
        (show bcfJumpPos b k + (i + 1) < bcfJumpPos b (k + 1) by dsimp only [d] at hi_lt; omega)
      dsimp only [b']; rw [h2]; norm_num
    · dsimp only [b', d]
      rw [show bcfJumpPos b k + (bcfJumpPos b (k + 1) - bcfJumpPos b k - 1 + 1) =
        bcfJumpPos b (k + 1) by omega]
  rw [hlist, List.foldr_append, List.foldr_cons, List.foldr_nil,
    iterate_renyiBranch_two_eq_foldr, Int.cast_one, sub_self, zero_add] at heval
  have hbm' : b (bcfJumpPos b (k + 1)) = bcfToRcfSeq b (2 * k + 2) + 2 := by
    rw [bcfToRcfSeq_two_mul_add_two]
    have h3 := three_le_at_bcfJumpPos hfreq k
    omega
  rw [heval, hbm']
  have hd_eq : d = bcfToRcfSeq b (2 * k + 1) := (bcfToRcfSeq_two_mul_add_one b k).symm
  rw [hd_eq]
  exact iterate_renyiBranch_two_comp_renyiBranch_add_two
    (one_le_bcfToRcfSeq hfreq (by omega)) (one_le_bcfToRcfSeq hfreq (by omega))
    (bcfInfEval_one_mem_Ico htail_ge).1

private lemma bcfInfEval_one_eq_foldr_bcfToRcfSeq {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ i → 2 ≤ b i)
    (hfreq : ∃ᶠ n in atTop, 3 ≤ b n) (k : ℕ) :
    bcfInfEval 1 b =
      ((List.range (2 * k)).map fun i ↦ (bcfToRcfSeq b (i + 1) : ℝ)).foldr gaussBranch
        (bcfInfEval 1 (fun i ↦ b (bcfJumpPos b k + i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ((List.range (2 * (k + 1))).map fun i ↦ (bcfToRcfSeq b (i + 1) : ℝ)) =
        ((List.range (2 * k)).map fun i ↦ (bcfToRcfSeq b (i + 1) : ℝ)) ++
          [(bcfToRcfSeq b (2 * k + 1) : ℝ), (bcfToRcfSeq b (2 * k + 2) : ℝ)] := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ, List.range_succ,
        List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        List.append_assoc]
      rfl
    rw [ih, bcfInfEval_one_jumpStep hb hfreq k, hsplit, List.foldr_append, List.foldr_cons,
      List.foldr_cons, List.foldr_nil]

/-- **Dajani–Kraaikamp infinite evaluation identity**: for any BCF sequence `b : ℕ → ℕ` with
`2 ≤ b i` (`i ≥ 1`) and `3 ≤ b n` infinitely often,
`bcfInfEval 1 b = infEvalInt 0 (bcfToRcfSeq b)`. -/
theorem bcfInfEval_one_eq_infEvalInt_bcfToRcfSeq {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ i → 2 ≤ b i)
    (hfreq : ∃ᶠ n in atTop, 3 ≤ b n) :
    bcfInfEval 1 b = infEvalInt 0 (bcfToRcfSeq b) := by
  let a := bcfToRcfSeq b
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j := fun _ hj ↦ one_le_bcfToRcfSeq hfreq hj
  have hmem_all : bcfInfEval 1 b ∈ ⋂ k : ℕ, closedCylinder a (2 * k) := by
    refine mem_iInter.mpr fun k ↦ ?_
    have htail := bcfInfEval_one_mem_Ico (b := fun i ↦ b (bcfJumpPos b k + i))
      fun i hi ↦ hb (bcfJumpPos b k + i) (by omega)
    rw [closedCylinder_eq_image (fun j hj _ ↦ ha j hj),
      bcfInfEval_one_eq_foldr_bcfToRcfSeq hb hfreq k]
    refine ⟨bcfInfEval 1 (fun i ↦ b (bcfJumpPos b k + i)), ⟨htail.1, htail.2.le⟩, ?_⟩
    rw [cylinderParamEval_eq_foldr (fun j hj _ ↦ ha j hj) htail.1]
  have hsub : (⋂ n : ℕ, closedCylinder a n) ⊆ ⋂ k : ℕ, closedCylinder a (2 * k) :=
    iInter_mono' fun k ↦ ⟨2 * k, Subset.rfl⟩
  have htend : Tendsto (fun k : ℕ ↦ Metric.diam (closedCylinder a (2 * k))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun k ↦ ?_)
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have hbd1 : Metric.diam (closedCylinder a (2 * k)) ≤
        1 / ((cfDenSeq a (2 * k) : ℝ) * cfDenSeq a (2 * k)) := by
      simpa [sq] using diam_closedCylinder_le_one_div_sq (fun j hj _ ↦ ha j hj)
    have hq_ge : 2 * k ≤ cfDenSeq a (2 * k) :=
      le_cfDenSeq (a := a) (n := 2 * k) fun j hj _ ↦ ha j hj
    cases k with
    | zero => simp [Real.diam_Icc]
    | succ k =>
      have hk_pos : (0 : ℝ) < (k + 1 + 1 : ℕ) := by positivity
      have hge_succ : k + 1 + 1 ≤ cfDenSeq a (2 * (k + 1)) := by omega
      have hq_pos : (0 : ℝ) < cfDenSeq a (2 * (k + 1)) := by
        exact_mod_cast (by omega : 0 < cfDenSeq a (2 * (k + 1)))
      calc Metric.diam (closedCylinder a (2 * (k + 1)))
          ≤ 1 / ((cfDenSeq a (2 * (k + 1)) : ℝ) * cfDenSeq a (2 * (k + 1))) := hbd1
        _ ≤ 1 / ((cfDenSeq a (2 * (k + 1)) : ℝ) * 1) := by
            gcongr
            exact_mod_cast (by omega : 1 ≤ cfDenSeq a (2 * (k + 1)))
        _ = 1 / (cfDenSeq a (2 * (k + 1)) : ℝ) := by ring
        _ ≤ 1 / ((k + 1 + 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le hk_pos (by exact_mod_cast hge_succ)
  have h_even_sing : (⋂ k : ℕ, closedCylinder a (2 * k)) = {infEvalInt 0 a} := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      rw [mem_singleton_iff]
      refine dist_le_zero.mp (ge_of_tendsto' htend fun k ↦ ?_)
      exact Metric.dist_le_diam_of_mem (isCompact_closedCylinder _ _).isBounded
        (mem_iInter.mp hx k)
        (mem_iInter.mp
          (hsub (by rw [iInter_closedCylinder_eq_singleton ha]; exact mem_singleton _)) k)
    · rw [singleton_subset_iff]
      exact hsub (by rw [iInter_closedCylinder_eq_singleton ha]; exact mem_singleton _)
  rw [h_even_sing, mem_singleton_iff] at hmem_all
  exact hmem_all

/-- **Dajani–Kraaikamp digit sequence identity**: for every irrational `x ∈ [0, 1)`, the canonical
RCF partial quotients `cfDigit x` coincide with `bcfToRcfSeq (bcfDigit x)`. -/
theorem cfDigit_eq_bcfToRcfSeq {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hirr : Irrational x) :
    cfDigit x = bcfToRcfSeq (bcfDigit x) := by
  have hb : ∀ i, 1 ≤ i → 2 ≤ bcfDigit x i := fun _ hi ↦ two_le_bcfDigit x hi
  have hfreq : ∃ᶠ n in atTop, 3 ≤ bcfDigit x n :=
    (irrational_iff_frequently_three_le_bcfDigit x).mp hirr
  have ha : ∀ j, 1 ≤ j → 1 ≤ bcfToRcfSeq (bcfDigit x) j := fun _ hj ↦ one_le_bcfToRcfSeq hfreq hj
  have heq : x = infEvalInt 0 (bcfToRcfSeq (bcfDigit x)) :=
    (eq_bcfInfEval_one_bcfDigit hx).trans (bcfInfEval_one_eq_infEvalInt_bcfToRcfSeq hb hfreq)
  ext n
  cases n with
  | zero => simp
  | succ m =>
    conv_lhs => rw [heq]
    exact cfDigit_infEvalInt_zero ha (Nat.succ_pos m)

/-- Odd-indexed RCF partial quotients in terms of BCF jump positions:
`cfDigit x (2 * k + 1) = bcfJumpPos (bcfDigit x) (k + 1) - bcfJumpPos (bcfDigit x) k`. -/
theorem cfDigit_two_mul_add_one_eq_bcfJumpPos_sub {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    cfDigit x (2 * k + 1) =
      bcfJumpPos (bcfDigit x) (k + 1) - bcfJumpPos (bcfDigit x) k := by
  rw [cfDigit_eq_bcfToRcfSeq hx hirr, bcfToRcfSeq_two_mul_add_one]

/-- Even-indexed RCF partial quotients in terms of BCF digits at jump positions:
`cfDigit x (2 * k + 2) = bcfDigit x (bcfJumpPos (bcfDigit x) (k + 1)) - 2`. -/
theorem cfDigit_two_mul_add_two_eq_bcfDigit_sub_two {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) (k : ℕ) :
    cfDigit x (2 * k + 2) = bcfDigit x (bcfJumpPos (bcfDigit x) (k + 1)) - 2 := by
  rw [cfDigit_eq_bcfToRcfSeq hx hirr, bcfToRcfSeq_two_mul_add_two]

/-- Any irrational `x ∈ [0, 1)` whose BCF partial quotients satisfy `3 ≤ bcfDigit x n ≤ B` for all
`n ≥ 1` has bounded RCF partial quotients (and hence is badly approximable). -/
theorem hasBoundedPartialQuotients_of_three_le_bcfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hirr : Irrational x) {B : ℕ} (hb3 : ∀ n, 1 ≤ n → 3 ≤ bcfDigit x n)
    (hbB : ∀ n, 1 ≤ n → bcfDigit x n ≤ B) :
    x.HasBoundedPartialQuotients := by
  have hfreq : ∃ᶠ n in atTop, 3 ≤ bcfDigit x n :=
    (irrational_iff_frequently_three_le_bcfDigit x).mp hirr
  rw [Real.hasBoundedPartialQuotients_iff]
  refine ⟨hirr, max 1 (B - 2), fun k ↦ ?_⟩
  rw [Real.partialQuotient_eq_cfDigit_succ hx hirr k]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [cfDigit_two_mul_add_one_eq_bcfJumpPos_sub hx hirr m,
      bcfJumpPos_eq_of_three_le hfreq hb3 (m + 1), bcfJumpPos_eq_of_three_le hfreq hb3 m]
    have : m + 1 - m = 1 := by omega
    rw [this]; exact le_max_left 1 (B - 2)
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      cfDigit_two_mul_add_two_eq_bcfDigit_sub_two hx hirr m]
    have hle := hbB (bcfJumpPos (bcfDigit x) (m + 1)) (one_le_bcfJumpPos_succ hfreq m)
    exact (by omega : bcfDigit x (bcfJumpPos (bcfDigit x) (m + 1)) - 2 ≤ B - 2).trans
      (le_max_right 1 (B - 2))

/-- Every element `x` of the RCF bounded-digit Cantor set `Real.rcfBoundedDigitsSet M` has all
BCF partial quotients in `[2, M + 2]`. -/
theorem bcfDigit_mem_Icc_of_mem_rcfBoundedDigitsSet {M : ℕ} {x : ℝ}
    (hx : x ∈ Real.rcfBoundedDigitsSet M) {n : ℕ} (hn : 1 ≤ n) :
    bcfDigit x n ∈ Icc 2 (M + 2) := by
  rw [Real.mem_rcfBoundedDigitsSet_iff] at hx
  obtain ⟨hxIoo, hirr, hM⟩ := hx
  have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hxIoo.1.le, hxIoo.2⟩
  have hb : ∀ i, 1 ≤ i → 2 ≤ bcfDigit x i := fun _ hi ↦ two_le_bcfDigit x hi
  have hfreq : ∃ᶠ m in atTop, 3 ≤ bcfDigit x m :=
    (irrational_iff_frequently_three_le_bcfDigit x).mp hirr
  obtain ⟨k, hlo, hhi⟩ := exists_bcfJumpPos_interval hfreq hn
  refine ⟨two_le_bcfDigit x hn, ?_⟩
  rcases hhi.eq_or_lt with rfl | hlt
  · have hdig := cfDigit_two_mul_add_two_eq_bcfDigit_sub_two hxIco hirr k
    have h3 := three_le_at_bcfJumpPos hfreq k
    have hleM := hM (2 * k + 2) (by omega)
    omega
  · have h2 := eq_two_of_bcfJumpPos_lt hfreq hb hlo hlt
    omega

end DajaniKraaikamp

end PaperLib.GenContFract
