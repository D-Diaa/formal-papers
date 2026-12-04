module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lonely Runner Problem: Basic Definitions and Elementary Reductions

Foundational definitions, integer-scaling reductions, small-runner proofs (`k ≤ 2`), concrete
witnesses, and canonical open-conjecture formulations for the Lonely Runner Problem of Wills
(1967) and Cusick (1973):

1. **Suitable times and nearest-integer distance**: `PaperLib.Combinatorics.IsSuitableTime`
   requires a nonnegative time `t` such that every scaled speed `t * v i` has fractional part in
   `[1 / (k + 1), k / (k + 1)]`. Via `PaperLib.Combinatorics.distInt_eq_min_fract` and
   `PaperLib.Combinatorics.inv_succ_le_distInt_iff`,
   `PaperLib.Combinatorics.isSuitableTime_iff_distInt` equates this condition with
   `1 / (k + 1) ≤ Real.distInt (t * v i)` for all `k : ℕ` (including `k = 0`).
2. **Time-periodicity, reflection, and scaling reductions**: For natural-number speeds
   `n : Fin k → ℕ`, suitable times are invariant under integer shifts
   (`PaperLib.Combinatorics.isSuitableTime_natCast_add_nat`), reduction modulo `1`
   (`PaperLib.Combinatorics.isSuitableTime_natCast_fract`), and reflection `t ↦ 1 - t` on `[0, 1]`
   (`PaperLib.Combinatorics.isSuitableTime_natCast_one_sub_iff`), allowing restriction to
   `t ∈ [0, 1 / 2]`
   (`PaperLib.Combinatorics.isLonelyRunner_natCast_iff_exists_isSuitableTime_Icc_half`). For
   `PaperLib.Combinatorics.IsLonelyRunner`, positive scalar invariance
   (`PaperLib.Combinatorics.isLonelyRunner_smul_pos`,
   `PaperLib.Combinatorics.isLonelyRunner_smul_pos_iff`) yields gcd reduction
   (`PaperLib.Combinatorics.isLonelyRunner_natCast_div_gcd`).
3. **Small cases**: Unconditional proofs for `k = 0`, `k = 1` (`v 0 ≠ 0`), and `k = 2`
   (`0 < v 0`, `0 < v 1` for arbitrary positive real speeds).
4. **Canonical open conjectures**: `PaperLib.Combinatorics.LonelyRunnerConjecture`, the
   relative-velocity formulation `PaperLib.Combinatorics.LonelyRunnerDiffConjecture`, and the
   integer-speed specialization `PaperLib.Combinatorics.LonelyRunnerConjectureNat`, together with
   the unconditional equivalence
   `PaperLib.Combinatorics.lonelyRunnerConjecture_iff_lonelyRunnerDiffConjecture` and implication
   `PaperLib.Combinatorics.lonelyRunnerConjecture_imp_nat` under standard Lean axioms.

## Main definitions

- `PaperLib.Combinatorics.IsSuitableTime`: fractional-part suitability predicate for a time `t`.
- `PaperLib.Combinatorics.IsLonelyRunner`: lonely-runner predicate for a `k`-tuple of speeds.
- `PaperLib.Combinatorics.LonelyRunnerConjecture`,
  `PaperLib.Combinatorics.LonelyRunnerDiffConjecture`,
  `PaperLib.Combinatorics.LonelyRunnerConjectureNat`: canonical open conjecture formulations.

## Main results

- `PaperLib.Combinatorics.isSuitableTime_def`, `PaperLib.Combinatorics.isSuitableTime_iff`,
  `PaperLib.Combinatorics.distInt_eq_min_fract`, `PaperLib.Combinatorics.inv_succ_le_distInt_iff`,
  `PaperLib.Combinatorics.isSuitableTime_iff_distInt`: fractional-part and nearest-integer-distance
  characterizations of suitable times.
- `PaperLib.Combinatorics.isSuitableTime_natCast_add_nat`,
  `PaperLib.Combinatorics.isSuitableTime_natCast_fract`,
  `PaperLib.Combinatorics.isSuitableTime_natCast_one_sub_iff`: integer-shift, fractional-part, and
  reflection invariances for natural-number speeds.
- `PaperLib.Combinatorics.isLonelyRunner_def`, `PaperLib.Combinatorics.isLonelyRunner_iff`,
  `PaperLib.Combinatorics.isLonelyRunner_iff_exists_isSuitableTime`,
  `PaperLib.Combinatorics.isLonelyRunner_natCast_iff_exists_isSuitableTime_Icc_half`,
  `PaperLib.Combinatorics.isLonelyRunner_smul_pos`,
  `PaperLib.Combinatorics.isLonelyRunner_smul_pos_iff`,
  `PaperLib.Combinatorics.isLonelyRunner_abs`,
  `PaperLib.Combinatorics.isLonelyRunner_natCast_div_gcd`: scaling, `[0, 1 / 2]`, sign, and gcd
  reductions.
- `PaperLib.Combinatorics.isLonelyRunner_zero`, `PaperLib.Combinatorics.isLonelyRunner_one`,
  `PaperLib.Combinatorics.isLonelyRunner_two`: unconditional small cases (`k ≤ 2`).
- `PaperLib.Combinatorics.lonelyRunnerConjecture_def`,
  `PaperLib.Combinatorics.lonelyRunnerDiffConjecture_def`,
  `PaperLib.Combinatorics.lonelyRunnerConjectureNat_def`,
  `PaperLib.Combinatorics.lonelyRunnerConjecture_iff_lonelyRunnerDiffConjecture`,
  `PaperLib.Combinatorics.lonelyRunnerConjecture_imp_nat`: conjecture equivalences.

## References

- J. M. Wills, *Zwei Sätze über inhomogene diophantische Approximation von Irrationalzahlen*,
  Monatshefte für Mathematik 71 (1967), 263–269. DOI: `10.1007/bf01298332`.
- T. W. Cusick, *View-obstruction problems*, Aequationes Mathematicae 9 (1973), 165–170.
  DOI: `10.1007/bf01832623`.
- W. Bienia, L. Goddyn, P. Gvozdjak, A. Sebő, and M. Tarsi, *Flows, View Obstructions, and the
  Lonely Runner*, J. Combin. Theory Ser. B 72 (1998), 1–9. DOI: `10.1006/jctb.1997.1770`.
- J. Barajas and O. Serra, *The Lonely Runner with Seven Runners*, Electron. J. Combin. 15 (2008),
  R48. DOI: `10.37236/772`.

## Tags

lonely runner conjecture, view obstruction, Diophantine approximation, additive combinatorics
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Suitable times and nearest-integer distance -/

section SuitableTime

/-- A time `t : ℝ` is *suitable* for a `k`-tuple of speeds `v : Fin k → ℝ` if `0 ≤ t` and the
fractional part of `t * v i` lies in `[1 / (k + 1), k / (k + 1)]` for every `i : Fin k`. -/
def IsSuitableTime {k : ℕ} (v : Fin k → ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Int.fract (t * v i) ∧
    Int.fract (t * v i) ≤ (k : ℝ) / (k + 1)

/-- Definitional equality for `PaperLib.Combinatorics.IsSuitableTime`. -/
theorem isSuitableTime_def {k : ℕ} (v : Fin k → ℝ) (t : ℝ) :
    IsSuitableTime v t =
      (0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Int.fract (t * v i) ∧
        Int.fract (t * v i) ≤ (k : ℝ) / (k + 1)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsSuitableTime`. -/
theorem isSuitableTime_iff {k : ℕ} {v : Fin k → ℝ} {t : ℝ} :
    IsSuitableTime v t ↔
      0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Int.fract (t * v i) ∧
        Int.fract (t * v i) ≤ (k : ℝ) / (k + 1) := by
  exact Iff.rfl

/-- Expressing `Real.distInt x` as `min (Int.fract x) (1 - Int.fract x)`. -/
theorem distInt_eq_min_fract (x : ℝ) :
    Real.distInt x = min (Int.fract x) (1 - Int.fract x) := by
  rw [Real.distInt_def, abs_sub_round_eq_min]

/-- Characterization of `(k + 1)⁻¹ ≤ Real.distInt x` via fractional-part bounds on
`[1 / (k + 1), k / (k + 1)]`, valid for all `k : ℕ` including `k = 0`. -/
theorem inv_succ_le_distInt_iff (k : ℕ) (x : ℝ) :
    (1 : ℝ) / (k + 1) ≤ Real.distInt x ↔
      (1 : ℝ) / (k + 1) ≤ Int.fract x ∧ Int.fract x ≤ (k : ℝ) / (k + 1) := by
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsub : (1 : ℝ) - (1 : ℝ) / (k + 1) = (k : ℝ) / (k + 1) := by
    rw [one_sub_div hk_ne, add_sub_cancel_right]
  rw [distInt_eq_min_fract, le_min_iff, le_sub_comm, hsub]

/-- Characterization of `PaperLib.Combinatorics.IsSuitableTime` in terms of `Real.distInt`, valid
for all `k : ℕ` (including `k = 0`). -/
theorem isSuitableTime_iff_distInt {k : ℕ} {v : Fin k → ℝ} {t : ℝ} :
    IsSuitableTime v t ↔ 0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Real.distInt (t * v i) := by
  simp only [isSuitableTime_iff, inv_succ_le_distInt_iff]

/-- Adding a natural number `m : ℕ` preserves suitability of `t` for natural-number speeds
`n : Fin k → ℕ`. -/
theorem isSuitableTime_natCast_add_nat {k : ℕ} {n : Fin k → ℕ} {t : ℝ} (m : ℕ)
    (h : IsSuitableTime (fun i ↦ (n i : ℝ)) t) :
    IsSuitableTime (fun i ↦ (n i : ℝ)) (t + m) := by
  rw [isSuitableTime_iff_distInt] at h ⊢
  refine ⟨add_nonneg h.1 (Nat.cast_nonneg m), fun i ↦ ?_⟩
  have hmul : (t + (m : ℝ)) * (n i : ℝ) = t * (n i : ℝ) + ((m * n i : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul, Real.distInt_add_intCast]
  exact h.2 i

/-- Reducing `t` to its fractional part `Int.fract t` preserves suitability for natural-number
speeds `n : Fin k → ℕ`. -/
theorem isSuitableTime_natCast_fract {k : ℕ} {n : Fin k → ℕ} {t : ℝ}
    (h : IsSuitableTime (fun i ↦ (n i : ℝ)) t) :
    IsSuitableTime (fun i ↦ (n i : ℝ)) (Int.fract t) := by
  rw [isSuitableTime_iff_distInt] at h ⊢
  refine ⟨Int.fract_nonneg t, fun i ↦ ?_⟩
  have hmul : Int.fract t * (n i : ℝ) = t * (n i : ℝ) - ((⌊t⌋ * (n i : ℤ) : ℤ) : ℝ) := by
    rw [Int.fract, sub_mul]
    push_cast
    ring
  rw [hmul, Real.distInt_sub_intCast]
  exact h.2 i

/-- Reflection symmetry `t ↔ 1 - t` of `PaperLib.Combinatorics.IsSuitableTime` on `[0, 1]` for
natural-number speeds `n : Fin k → ℕ`. -/
theorem isSuitableTime_natCast_one_sub_iff {k : ℕ} {n : Fin k → ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsSuitableTime (fun i ↦ (n i : ℝ)) t ↔
      IsSuitableTime (fun i ↦ (n i : ℝ)) (1 - t) := by
  rw [isSuitableTime_iff_distInt, isSuitableTime_iff_distInt]
  have hdist : ∀ i : Fin k, Real.distInt ((1 - t) * (n i : ℝ)) = Real.distInt (t * (n i : ℝ)) := by
    intro i
    have hmul : (1 - t) * (n i : ℝ) = -(t * (n i : ℝ)) + ((n i : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hmul, Real.distInt_add_intCast, Real.distInt_neg]
  simp only [ht.1, sub_nonneg.mpr ht.2, true_and, hdist]

end SuitableTime

/-! ### 2. Lonely-runner predicate and elementary reductions -/

section LonelyRunner

/-- A `k`-tuple of speeds `v : Fin k → ℝ` satisfies the lonely-runner property if there exists a
nonnegative time `t` at which every runner has nearest-integer distance at least `1 / (k + 1)`. -/
def IsLonelyRunner {k : ℕ} (v : Fin k → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Real.distInt (t * v i)

/-- Definitional equality for `PaperLib.Combinatorics.IsLonelyRunner`. -/
theorem isLonelyRunner_def {k : ℕ} (v : Fin k → ℝ) :
    IsLonelyRunner v =
      (∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Real.distInt (t * v i)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsLonelyRunner`. -/
theorem isLonelyRunner_iff {k : ℕ} {v : Fin k → ℝ} :
    IsLonelyRunner v ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin k, (1 : ℝ) / (k + 1) ≤ Real.distInt (t * v i) := by
  exact Iff.rfl

/-- Equivalence between `PaperLib.Combinatorics.IsLonelyRunner v` and the existence of a suitable
time `t : ℝ`. -/
theorem isLonelyRunner_iff_exists_isSuitableTime {k : ℕ} {v : Fin k → ℝ} :
    IsLonelyRunner v ↔ ∃ t : ℝ, IsSuitableTime v t := by
  exact exists_congr fun _ ↦ isSuitableTime_iff_distInt.symm

/-- For natural-number speeds `n : Fin k → ℕ`, `PaperLib.Combinatorics.IsLonelyRunner` is
equivalent to the existence of a suitable time in `[0, 1 / 2]`. -/
theorem isLonelyRunner_natCast_iff_exists_isSuitableTime_Icc_half {k : ℕ} {n : Fin k → ℕ} :
    IsLonelyRunner (fun i ↦ (n i : ℝ)) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), IsSuitableTime (fun i ↦ (n i : ℝ)) t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := isLonelyRunner_iff_exists_isSuitableTime.mp h
    have hfrac : IsSuitableTime (fun i ↦ (n i : ℝ)) (Int.fract t) :=
      isSuitableTime_natCast_fract ht
    have h01 : Int.fract t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rcases le_total (Int.fract t) (1 / 2) with hle | hge
    · exact ⟨Int.fract t, ⟨h01.1, hle⟩, hfrac⟩
    · refine ⟨1 - Int.fract t, ⟨sub_nonneg.mpr h01.2, by linarith⟩, ?_⟩
      exact (isSuitableTime_natCast_one_sub_iff h01).mp hfrac
  · rintro ⟨t, _, ht⟩
    exact isLonelyRunner_iff_exists_isSuitableTime.mpr ⟨t, ht⟩

/-- Scaling speeds by a positive real `c > 0` preserves
`PaperLib.Combinatorics.IsLonelyRunner`. -/
theorem isLonelyRunner_smul_pos_iff {k : ℕ} {v : Fin k → ℝ} {c : ℝ} (hc : 0 < c) :
    IsLonelyRunner (c • v) ↔ IsLonelyRunner v := by
  have hdir : ∀ {w : Fin k → ℝ} {a : ℝ}, 0 < a → IsLonelyRunner w → IsLonelyRunner (a • w) := by
    intro w a ha ⟨t, ht, hw⟩
    refine ⟨t / a, div_nonneg ht ha.le, fun i ↦ ?_⟩
    have heq : t / a * (a • w) i = t * w i := by
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    rw [heq]
    exact hw i
  refine ⟨fun h ↦ ?_, fun h ↦ hdir hc h⟩
  have hinv : IsLonelyRunner (c⁻¹ • (c • v)) := hdir (inv_pos.mpr hc) h
  simpa [inv_smul_smul₀ hc.ne'] using hinv

/-- Forward scaling implication: if `0 < c` and `IsLonelyRunner v`, then
`IsLonelyRunner (c • v)`. -/
theorem isLonelyRunner_smul_pos {k : ℕ} {v : Fin k → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : IsLonelyRunner v) : IsLonelyRunner (c • v) :=
  (isLonelyRunner_smul_pos_iff hc).mpr hv

/-- Sign invariance of `PaperLib.Combinatorics.IsLonelyRunner`: replacing each speed by its
absolute value preserves `PaperLib.Combinatorics.IsLonelyRunner`. -/
@[simp]
theorem isLonelyRunner_abs {k : ℕ} (v : Fin k → ℝ) :
    IsLonelyRunner (fun i ↦ |v i|) ↔ IsLonelyRunner v := by
  have hdist : ∀ t (i : Fin k), Real.distInt (t * |v i|) = Real.distInt (t * v i) := by
    intro t i
    rcases abs_choice (v i) with hpos | hneg
    · rw [hpos]
    · rw [hneg, mul_neg, Real.distInt_neg]
  simp only [isLonelyRunner_iff, hdist]

/-- Greatest-common-divisor reduction: dividing natural-number speeds `n : Fin k → ℕ` by their
positive gcd `d = Finset.univ.gcd n` preserves `PaperLib.Combinatorics.IsLonelyRunner`. -/
theorem isLonelyRunner_natCast_div_gcd {k : ℕ} {n : Fin k → ℕ}
    (hd : 0 < Finset.univ.gcd n) :
    IsLonelyRunner (fun i ↦ ((n i / Finset.univ.gcd n : ℕ) : ℝ)) ↔
      IsLonelyRunner (fun i ↦ (n i : ℝ)) := by
  set d := Finset.univ.gcd n
  have hmul : (fun i : Fin k ↦ (n i : ℝ)) =
      (d : ℝ) • (fun i : Fin k ↦ ((n i / d : ℕ) : ℝ)) := by
    ext i
    have hdvd : d ∣ n i := Finset.gcd_dvd (Finset.mem_univ i)
    have hnat : d * (n i / d) = n i := Nat.mul_div_cancel' hdvd
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hnat.symm
  rw [hmul, isLonelyRunner_smul_pos_iff (Nat.cast_pos.mpr hd)]

end LonelyRunner

/-! ### 3. Small runner counts (`k = 0, 1, 2`) and concrete witnesses -/

section SmallCases

/-- Vacuous base case `k = 0`: every `0`-tuple satisfies
`PaperLib.Combinatorics.IsLonelyRunner`. -/
@[simp]
theorem isLonelyRunner_zero (v : Fin 0 → ℝ) : IsLonelyRunner v := by
  exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩

/-- Single-runner case `k = 1`: any nonzero speed `v 0 ≠ 0` satisfies
`PaperLib.Combinatorics.IsLonelyRunner`. -/
theorem isLonelyRunner_one {v : Fin 1 → ℝ} (hv : v 0 ≠ 0) : IsLonelyRunner v := by
  refine ⟨1 / (2 * |v 0|), by positivity, fun i ↦ ?_⟩
  rw [Fin.eq_zero i]
  have hdist : Real.distInt (1 / (2 * |v 0|) * v 0) = 1 / 2 := by
    rcases abs_choice (v 0) with hpos | hneg
    · have heq : 1 / (2 * |v 0|) * v 0 = 1 / 2 := by
        rw [hpos]
        field_simp
      rw [heq, Real.distInt_def, one_div, round_two_inv]
      norm_num
    · have heq : 1 / (2 * |v 0|) * v 0 = -(1 / 2) := by
        rw [hneg]
        field_simp
      rw [heq, Real.distInt_neg, Real.distInt_def, one_div, round_two_inv]
      norm_num
  rw [hdist]
  norm_num

private lemma one_third_le_distInt_of_mem {x : ℝ} {m : ℤ}
    (hl : (m : ℝ) + 1 / 3 ≤ x) (hu : x ≤ (m : ℝ) + 2 / 3) :
    (1 : ℝ) / 3 ≤ Real.distInt x := by
  have hx : x = (x - m) + m := by ring
  have hfract : Int.fract (x - m) = x - m :=
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hx, Real.distInt_add_intCast, distInt_eq_min_fract, hfract, le_min_iff]
  constructor <;> linarith

private lemma isLonelyRunner_two_aux {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ t : ℝ, 0 ≤ t ∧ (1 : ℝ) / 3 ≤ Real.distInt (t * a) ∧
      (1 : ℝ) / 3 ≤ Real.distInt (t * b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  by_cases hle : a ≤ 2 * b
  · refine ⟨2 / (3 * a), by positivity, ?_, ?_⟩
    · refine one_third_le_distInt_of_mem (m := 0) ?_ ?_
      · have : 2 / (3 * a) * a = 2 / 3 := by field_simp
        linarith
      · have : 2 / (3 * a) * a = 2 / 3 := by field_simp
        linarith
    · refine one_third_le_distInt_of_mem (m := 0) ?_ ?_
      · rw [Int.cast_zero, zero_add,
          show 2 / (3 * a) * b = (2 * b) / (3 * a) by ring, le_div_iff₀ (by positivity)]
        linarith
      · rw [Int.cast_zero, zero_add,
          show 2 / (3 * a) * b = (2 * b) / (3 * a) by ring, div_le_iff₀ (by positivity)]
        linarith
  · push Not at hle
    set L : ℝ := a / (3 * b)
    have hL : 2 / 3 < L := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    set m : ℤ := ⌊L + 1 / 3⌋
    have hm_le : (m : ℝ) ≤ L + 1 / 3 := Int.floor_le _
    have hlt_m : L + 1 / 3 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    set x : ℝ := max L ((m : ℝ) + 1 / 3)
    have hLx : L ≤ x := le_max_left _ _
    have hx2L : x ≤ 2 * L := max_le (by linarith) (by linarith)
    have hmx : (m : ℝ) + 1 / 3 ≤ x := le_max_right _ _
    have hxm : x ≤ (m : ℝ) + 2 / 3 := max_le (by linarith) (by linarith)
    refine ⟨x / a, div_nonneg (by linarith) ha.le, ?_, ?_⟩
    · rw [div_mul_cancel₀ x ha.ne']
      exact one_third_le_distInt_of_mem hmx hxm
    · refine one_third_le_distInt_of_mem (m := 0) ?_ ?_
      · rw [Int.cast_zero, zero_add]
        have hL_eq : L * (b / a) = 1 / 3 := by
          simp only [L]; field_simp
        calc (1 : ℝ) / 3 = L * (b / a) := hL_eq.symm
          _ ≤ x * (b / a) := mul_le_mul_of_nonneg_right hLx (by positivity)
          _ = x / a * b := by ring
      · rw [Int.cast_zero, zero_add]
        have h2L_eq : (2 * L) * (b / a) = 2 / 3 := by
          simp only [L]; field_simp
        calc x / a * b = x * (b / a) := by ring
          _ ≤ (2 * L) * (b / a) := mul_le_mul_of_nonneg_right hx2L (by positivity)
          _ = 2 / 3 := h2L_eq

/-- Two-runner case `k = 2`: every pair of positive real speeds `v : Fin 2 → ℝ` satisfies
`PaperLib.Combinatorics.IsLonelyRunner`. -/
theorem isLonelyRunner_two {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1) :
    IsLonelyRunner v := by
  rw [isLonelyRunner_iff]
  rcases le_total (v 1) (v 0) with h10 | h01
  · obtain ⟨t, ht, h0, h1⟩ := isLonelyRunner_two_aux hv1 h10
    refine ⟨t, ht, ?_⟩
    rw [Fin.forall_fin_two, show (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 by norm_num]
    exact ⟨h0, h1⟩
  · obtain ⟨t, ht, h1, h0⟩ := isLonelyRunner_two_aux hv0 h01
    refine ⟨t, ht, ?_⟩
    rw [Fin.forall_fin_two, show (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 by norm_num]
    exact ⟨h0, h1⟩

private theorem isSuitableTime_finTwo_two_one :
    IsSuitableTime (![2, 1] : Fin 2 → ℝ) (1 / 3) := by
  rw [isSuitableTime_iff, Fin.forall_fin_two,
    show (![2, 1] : Fin 2 → ℝ) 0 = 2 by simp, show (![2, 1] : Fin 2 → ℝ) 1 = 1 by simp]
  have hf2 : Int.fract ((1 / 3 : ℝ) * 2) = (1 / 3 : ℝ) * 2 :=
    Int.fract_eq_self.mpr (by norm_num)
  have hf1 : Int.fract ((1 / 3 : ℝ) * 1) = (1 / 3 : ℝ) * 1 :=
    Int.fract_eq_self.mpr (by norm_num)
  rw [hf2, hf1]
  norm_num

private theorem not_isSuitableTime_finTwo_three_one :
    ¬ IsSuitableTime (![3, 1] : Fin 2 → ℝ) (2 / 9) := by
  intro h
  have h1 := (isSuitableTime_iff.mp h).2 1
  rw [show (![3, 1] : Fin 2 → ℝ) 1 = 1 by simp] at h1
  have hf : Int.fract ((2 / 9 : ℝ) * 1) = (2 / 9 : ℝ) * 1 :=
    Int.fract_eq_self.mpr (by norm_num)
  rw [hf] at h1
  norm_num at h1

end SmallCases

/-! ### 4. Canonical open conjectures and equivalences -/

section Conjectures

/-- **Lonely Runner Conjecture** (open): for every `k : ℕ` and every `k`-tuple of positive real
speeds `v : Fin k → ℝ`, there exists `t ≥ 0` with `1 / (k + 1) ≤ Real.distInt (t * v i)` for all
`i : Fin k`. -/
def LonelyRunnerConjecture : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℝ), (∀ i, 0 < v i) → IsLonelyRunner v

/-- Definitional equality for `PaperLib.Combinatorics.LonelyRunnerConjecture`. -/
theorem lonelyRunnerConjecture_def :
    LonelyRunnerConjecture =
      (∀ (k : ℕ) (v : Fin k → ℝ), (∀ i, 0 < v i) → IsLonelyRunner v) := by
  rfl

/-- **Relative-velocity Lonely Runner Conjecture** (open): for `k + 1` runners with pairwise
distinct real speeds `v : Fin (k + 1) → ℝ`, every runner `i` becomes lonely at some time `t : ℝ`. -/
def LonelyRunnerDiffConjecture : Prop :=
  ∀ (k : ℕ) (v : Fin (k + 1) → ℝ), Function.Injective v →
    ∀ i : Fin (k + 1), ∃ t : ℝ, ∀ j : Fin (k + 1), j ≠ i →
      (1 : ℝ) / (k + 1) ≤ Real.distInt (t * (v j - v i))

/-- Definitional equality for `PaperLib.Combinatorics.LonelyRunnerDiffConjecture`. -/
theorem lonelyRunnerDiffConjecture_def :
    LonelyRunnerDiffConjecture =
      (∀ (k : ℕ) (v : Fin (k + 1) → ℝ), Function.Injective v →
        ∀ i : Fin (k + 1), ∃ t : ℝ, ∀ j : Fin (k + 1), j ≠ i →
          (1 : ℝ) / (k + 1) ≤ Real.distInt (t * (v j - v i))) := by
  rfl

/-- **Integer-speed Lonely Runner Conjecture** (open): restriction of
`PaperLib.Combinatorics.LonelyRunnerConjecture` to positive natural-number speeds
`n : Fin k → ℕ`. -/
def LonelyRunnerConjectureNat : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) → IsLonelyRunner (fun i ↦ (n i : ℝ))

/-- Definitional equality for `PaperLib.Combinatorics.LonelyRunnerConjectureNat`. -/
theorem lonelyRunnerConjectureNat_def :
    LonelyRunnerConjectureNat =
      (∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) → IsLonelyRunner (fun i ↦ (n i : ℝ))) := by
  rfl

/-- Equivalence between `PaperLib.Combinatorics.LonelyRunnerConjecture` and the relative-velocity
formulation `PaperLib.Combinatorics.LonelyRunnerDiffConjecture` (proved under standard Lean
axioms). -/
theorem lonelyRunnerConjecture_iff_lonelyRunnerDiffConjecture :
    LonelyRunnerConjecture ↔ LonelyRunnerDiffConjecture := by
  constructor
  · intro hLRC k v hv i
    let w : Fin k → ℝ := fun r ↦ |v (i.succAbove r) - v i|
    have hw_pos : ∀ r : Fin k, 0 < w r := fun r ↦
      abs_pos.mpr (sub_ne_zero.mpr (hv.ne (Fin.succAbove_ne i r)))
    obtain ⟨t, _, ht⟩ := hLRC k w hw_pos
    refine ⟨t, fun j hj ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
    have hr := ht r
    rcases abs_choice (v (i.succAbove r) - v i) with hpos | hneg
    · dsimp only [w] at hr
      rw [hpos] at hr
      exact hr
    · dsimp only [w] at hr
      rw [hneg, mul_neg, Real.distInt_neg] at hr
      exact hr
  · intro hDiff k v hv
    classical
    let S : Finset ℝ := Finset.univ.image v
    let m : ℕ := Fintype.card S
    let e : Fin m ≃ S := (Fintype.equivFin S).symm
    let u : Fin m → ℝ := fun r ↦ (e r).1
    have hu_inj : Function.Injective u := Subtype.coe_injective.comp e.injective
    have hu_pos : ∀ r : Fin m, 0 < u r := by
      intro r
      have hmem : (e r).1 ∈ S := (e r).2
      rw [Finset.mem_image] at hmem
      obtain ⟨i, _, hi⟩ := hmem
      dsimp only [u]
      rw [← hi]
      exact hv i
    let w : Fin (m + 1) → ℝ := Fin.cons 0 u
    have hw_inj : Function.Injective w := by
      intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ r' =>
          simp only [w, Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd hab.symm (hu_pos r').ne'
      | succ r =>
        induction b using Fin.cases with
        | zero =>
          simp only [w, Fin.cons_zero, Fin.cons_succ] at hab
          exact absurd hab (hu_pos r).ne'
        | succ r' =>
          simp only [w, Fin.cons_succ] at hab
          exact congrArg Fin.succ (hu_inj hab)
    obtain ⟨t₀, ht₀⟩ := hDiff m w hw_inj 0
    refine ⟨|t₀|, abs_nonneg t₀, fun i ↦ ?_⟩
    have hvi_mem : v i ∈ S := Finset.mem_image_of_mem v (Finset.mem_univ i)
    let r : Fin m := e.symm ⟨v i, hvi_mem⟩
    have hur : u r = v i := by simp [u, r]
    have hmk : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have hm_eq : m = S.card := Fintype.card_coe S
      have hle : m ≤ k := hm_eq ▸ (Finset.card_image_le).trans_eq (Finset.card_fin k)
      exact_mod_cast Nat.add_le_add_right hle 1
    have hinv_le : (1 : ℝ) / (k + 1) ≤ (1 : ℝ) / (m + 1) :=
      one_div_le_one_div_of_le (by positivity) hmk
    have hr_dist : (1 : ℝ) / (m + 1) ≤ Real.distInt (t₀ * u r) := by
      simpa [w] using ht₀ r.succ (Fin.succ_ne_zero r)
    have hdist_abs : Real.distInt (|t₀| * v i) = Real.distInt (t₀ * u r) := by
      rw [hur]
      rcases abs_choice t₀ with hpos | hneg
      · rw [hpos]
      · rw [hneg, neg_mul, Real.distInt_neg]
    rw [hdist_abs]
    exact hinv_le.trans hr_dist

/-- Specialization of `PaperLib.Combinatorics.LonelyRunnerConjecture` to positive natural-number
speeds `PaperLib.Combinatorics.LonelyRunnerConjectureNat`. -/
theorem lonelyRunnerConjecture_imp_nat :
    LonelyRunnerConjecture → LonelyRunnerConjectureNat := by
  exact fun h k n hn ↦ h k (fun i ↦ (n i : ℝ)) (fun i ↦ Nat.cast_pos.mpr (hn i))

end Conjectures

end PaperLib.Combinatorics
