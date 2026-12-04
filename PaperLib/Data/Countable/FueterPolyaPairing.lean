/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Nat.CantorPairing
public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.CalkinWilf
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Pairing

import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable Bijections: Calkin–Wilf, Stern–Brocot, Szudzik Pairing, and Fueter–Pólya Uniqueness

This module develops three interconnected parts of constructive countable bijection theory on
canonical `Nat`, `Rat`, `Real`, `Fin`, and `Equiv` carriers, proved under standard Lean axioms:

1. **Calkin–Wilf and Stern–Brocot enumerations of $\mathbb{Q}_{>0}$ and Moshe Newman's
   loopless recurrence**: defines Moshe Newman's map `newmanNext q = (2 * ⌊q⌋ + 1 - q)⁻¹`,
   establishing positivity on `ℚ_{>0}`, `calkinWilf_newmanRecurrence`, loop-free iteration
   `newmanNext^[n] 1 = PaperLib.Rat.calkinWilfSeqEquiv n`, distinctness
   `PaperLib.Rat.calkinWilfSeqEquiv ≠ PaperLib.Rat.sternBrocotSeqEquiv`, and the bundled
   characterization `calkinWilf_sternBrocot_posRatBijection` directly on
   `PaperLib.Rat.calkinWilfSeqEquiv`, `PaperLib.Rat.sternBrocotSeqEquiv`, `PaperLib.Nat.revBits`,
   and `PaperLib.Rat.sternBrocotLevel`.
2. **Szudzik's max-shell pairing and Cantor's diagonal polynomial**: proves directly on
   `Nat.pair`, `Nat.unpair`, `Nat.cantorPair`, and `Nat.cantorUnpair` the piecewise and diagonal
   identities (`szudzikPair_lt`, `szudzikPair_ge`, `szudzikPair_diag`), max-shell intervals
   `m ^ 2 ≤ Nat.pair x y < (m + 1) ^ 2`, integer square-root recovery, square-prefix equivalences
   (`szudzikPair_lt_sq_iff`, `szudzikUnpair_lt_iff`), finite square restrictions
   `szudzikSquareEquiv : Fin n × Fin n ≃ Fin (n ^ 2)`, shell bijections `szudzikShellEquiv`,
   max-shell order characterization and rigidity `eq_szudzikPair_of_bijective_of_shell_lt`, and
   initial-triangle restrictions `cantorTriangleEquiv` for `Nat.cantorPair`.
3. **Fueter–Pólya degree-2 uniqueness (real coefficients, asymptotic triangle density 1)**: proves
   `fueterPolya_quadraticPairing_uniqueness` without sign hypotheses on `a b c d e f : ℝ`,
   showing that any bijection `g : ℕ × ℕ ≃ ℕ` represented by a real quadratic polynomial with
   asymptotic initial-triangle density `1` is `Nat.cantorEquiv` or
   `(Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv`, with sharpness counterexamples.

## Main definitions

* `PaperLib.Data.Countable.newmanNext`: Moshe Newman's loopless rational successor map.
* `PaperLib.Data.Countable.szudzikSquareEquiv`:
  finite square restriction `Fin n × Fin n ≃ Fin (n ^ 2)`.
* `PaperLib.Data.Countable.szudzikShellEquiv`: max-shell bijection onto `[m ^ 2, (m + 1) ^ 2)`.
* `PaperLib.Data.Countable.cantorTriangleEquiv`: initial-triangle equivalence for `Nat.cantorPair`.
* `PaperLib.Data.Countable.IsQuadraticRealPolyOnNat`:
  real quadratic polynomial representation on `ℕ²`.
* `PaperLib.Data.Countable.triangleFinset`, `PaperLib.Data.Countable.IsTriangleDenseOne`: initial
  lattice triangles and asymptotic triangle density `1`.

## Main results

* `PaperLib.Data.Countable.calkinWilf_newmanRecurrence`,
  `PaperLib.Data.Countable.newmanNext_iterate_eq_calkinWilf`,
  `PaperLib.Data.Countable.calkinWilfSeqEquiv_ne_sternBrocotSeqEquiv`,
  `PaperLib.Data.Countable.calkinWilf_sternBrocot_posRatBijection`: Newman recurrence, loop-free
  iteration, and Calkin–Wilf / Stern–Brocot bridge.
* `PaperLib.Data.Countable.szudzikPair_shell_iff`,
  `PaperLib.Data.Countable.szudzikPair_lt_szudzikPair_iff`,
  `PaperLib.Data.Countable.eq_szudzikPair_of_bijective_of_shell_lt`: shell characterization and
  order-theoretic rigidity of Szudzik's pairing.
* `PaperLib.Data.Countable.isTriangleDenseOne_iff_sup_ratio`,
  `PaperLib.Data.Countable.fueterPolya_quadraticPairing_uniqueness`: supremum-ratio equivalence and
  Fueter–Pólya degree-2 uniqueness with arbitrary real coefficients.
* `PaperLib.Data.Countable.szudzikEquiv_not_isQuadraticRealPolyOnNat`,
  `PaperLib.Data.Countable.szudzikEquiv_not_isTriangleDenseOne`,
  `PaperLib.Data.Countable.cantorPair_add_one_quadratic_inj_dense_not_surj`: sharpness
  counterexample theorems.

## References

* N. Calkin and H. S. Wilf, *Recounting the Rationals* (2000), Amer. Math. Monthly **107**(4),
  360–363, doi:10.1080/00029890.2000.12005205.
* D. E. Knuth, C. P. Rupert, A. Smith, and R. Stong, *Recounting the Rationals, Continued:
  Problem 10906* (2003), Amer. Math. Monthly **110**(7), 642–643, doi:10.2307/3647762.
* B. Bates, M. Bunder, and K. Tognetti, *Linking the Calkin–Wilf and Stern–Brocot trees* (2010),
  European J. Combin. **31**(7), 1637–1661, doi:10.1016/j.ejc.2010.04.002.
* R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science* (1994), 2nd ed., Addison–Wesley, §4.5, ISBN 978-0-201-55802-9.
* R. Fueter and G. Pólya, *Rationale Abzählung der Gitterpunkte* (1923), Vierteljahrsschr.
  Naturforsch. Ges. Zürich **68**, 380–386.
* J. S. Lew and A. L. Rosenberg, *Polynomial indexing of integer lattice-points. I. General
  concepts and quadratic polynomials* (1978), J. Number Theory **10**(2), 192–214,
  doi:10.1016/0022-314X(78)90035-5.
* M. Szudzik, *An Elegant Pairing Function* (2006), Wolfram Science Conference, and *The
  Rosenberg–Strong Pairing Function* (2017), arXiv:1706.04129.

## Tags

countable bijection, Calkin–Wilf, Stern–Brocot, Szudzik pairing, Cantor pairing, Fueter–Pólya
-/

public section

namespace PaperLib.Data.Countable

open Function

/-! ### Part 1: Calkin–Wilf, Stern–Brocot, and Moshe Newman's Recurrence -/

/-- Moshe Newman's loopless rational successor map `x ↦ (2 * ⌊x⌋ + 1 - x)⁻¹`, generating the
Calkin–Wilf sequence on `ℚ_{>0}` by direct iteration from `1`. -/
def newmanNext (q : ℚ) : ℚ :=
  (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹

/-- Definitional formula for `newmanNext`. -/
theorem newmanNext_def (q : ℚ) : newmanNext q = (2 * (⌊q⌋ : ℚ) + 1 - q)⁻¹ := by
  rfl

/-- `newmanNext 1 = 1 / 2`. -/
@[simp, grind =]
theorem newmanNext_one : newmanNext 1 = 1 / 2 := by
  rw [newmanNext_def]
  norm_num

/-- `newmanNext (1 / 2) = 2`. -/
@[grind =]
theorem newmanNext_half : newmanNext (1 / 2) = 2 := by
  rw [newmanNext_def]
  norm_num [show ⌊(1 / 2 : ℚ)⌋ = 0 by norm_num]

/-- `newmanNext 2 = 1 / 3`. -/
@[simp, grind =]
theorem newmanNext_two : newmanNext 2 = 1 / 3 := by
  rw [newmanNext_def]
  norm_num

/-- Genuine negative evaluation `newmanNext (-1 / 2) = -2` with nonzero denominator `-1 / 2`,
witnessing why `0 < q` is required for positivity of `newmanNext q`. -/
@[grind =]
theorem newmanNext_neg_half : newmanNext (-1 / 2) = -2 := by
  rw [newmanNext_def]
  norm_num [show ⌊(-1 / 2 : ℚ)⌋ = -1 by norm_num]

/-- At `q = -1`, the denominator `2 * ⌊q⌋ + 1 - q` vanishes, locating a pole outside `ℚ_{>0}`. -/
theorem newmanNext_denom_neg_one : 2 * (⌊(-1 : ℚ)⌋ : ℚ) + 1 - (-1) = 0 := by norm_num

/-- Denominator positivity for `newmanNext` on positive rationals:
since `q - ⌊q⌋ < 1` and `0 ≤ ⌊q⌋`, we have `0 < 2 * ⌊q⌋ + 1 - q`. -/
theorem newmanNext_denom_pos {q : ℚ} (hq : 0 < q) : 0 < 2 * (⌊q⌋ : ℚ) + 1 - q := by
  have hfl : (0 : ℚ) ≤ (⌊q⌋ : ℚ) := by exact_mod_cast Int.floor_nonneg.mpr hq.le
  have hlt : q < (⌊q⌋ : ℚ) + 1 := Int.lt_floor_add_one q
  linarith

/-- Positivity of `newmanNext q` whenever `0 < q`. -/
theorem newmanNext_pos {q : ℚ} (hq : 0 < q) : 0 < newmanNext q := by
  rw [newmanNext_def]; exact inv_pos.mpr (newmanNext_denom_pos hq)

/-- Moshe Newman's loopless successor recurrence for `PaperLib.Rat.calkinWilfSeqEquiv`:
`q(n + 1) = (2 * ⌊q(n)⌋ + 1 - q(n))⁻¹`. -/
theorem calkinWilf_newmanRecurrence (n : ℕ) :
    (PaperLib.Rat.calkinWilfSeqEquiv (n + 1) : ℚ) =
      newmanNext (PaperLib.Rat.calkinWilfSeqEquiv n : ℚ) := by
  rw [PaperLib.Rat.calkinWilfSeqEquiv_apply, PaperLib.Rat.calkinWilfSeqEquiv_apply,
    newmanNext_def]
  exact PaperLib.Nat.calkinWilf_succ_eq_inv_floor_sub n

/-- Loop-free iterative generation of the Calkin–Wilf enumeration:
`newmanNext^[n] 1 = PaperLib.Rat.calkinWilfSeqEquiv n` for every `n : ℕ`. -/
theorem newmanNext_iterate_eq_calkinWilf (n : ℕ) :
    newmanNext^[n] (1 : ℚ) = (PaperLib.Rat.calkinWilfSeqEquiv n : ℚ) := by
  induction n with
  | zero => simp [PaperLib.Rat.calkinWilfSeqEquiv_apply, PaperLib.Nat.calkinWilf_zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← calkinWilf_newmanRecurrence n]

/-- Non-triviality witness showing `PaperLib.Rat.calkinWilfSeqEquiv` and
`PaperLib.Rat.sternBrocotSeqEquiv` are distinct bijections on level `2`
(`PaperLib.Nat.calkinWilf 4 = 3 / 2` while `PaperLib.Nat.sternBrocot 4 = 2 / 3`). -/
theorem calkinWilfSeqEquiv_ne_sternBrocotSeqEquiv :
    PaperLib.Rat.calkinWilfSeqEquiv ≠ PaperLib.Rat.sternBrocotSeqEquiv := by
  have hcw4 : (PaperLib.Rat.calkinWilfSeqEquiv 4 : ℚ) = 3 / 2 := by
    rw [PaperLib.Rat.calkinWilfSeqEquiv_apply, show (4 : ℕ) = 2 * 1 + 2 by rfl,
      PaperLib.Nat.calkinWilf_two_mul_add_two, PaperLib.Nat.calkinWilf_one]
    norm_num
  have hsb4 : (PaperLib.Rat.sternBrocotSeqEquiv 4 : ℚ) = 2 / 3 := by
    have hcw5 : PaperLib.Nat.calkinWilf 5 = 2 / 3 := by
      rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, PaperLib.Nat.calkinWilf_two_mul_add_one,
        PaperLib.Nat.calkinWilf_two]
      norm_num
    rw [PaperLib.Rat.sternBrocotSeqEquiv_apply, show (4 : ℕ) = 2 ^ 2 - 1 + 1 by rfl,
      PaperLib.Nat.sternBrocot_eq_calkinWilf_revBits 2 1 (by decide),
      show PaperLib.Nat.revBits 2 1 = 2 by decide]
    exact hcw5
  intro heq
  have h4eq :
      (PaperLib.Rat.calkinWilfSeqEquiv 4 : ℚ) = (PaperLib.Rat.sternBrocotSeqEquiv 4 : ℚ) := by
    rw [heq]
  rw [hcw4, hsb4] at h4eq
  norm_num at h4eq

/-- Bundled theorem packaging the Calkin–Wilf and Stern–Brocot bijections `ℕ ≃ {q : ℚ // 0 < q}`,
the Calkin–Wilf binary tree recurrences, Moshe Newman's recurrence and loop-free iteration, the
level-wise bit-reversal bijection `PaperLib.Nat.revBits k j` on `2 ^ k - 1 + j`, and strict
monotonicity of `PaperLib.Rat.sternBrocotLevel`. -/
theorem calkinWilf_sternBrocot_posRatBijection :
    Bijective PaperLib.Rat.calkinWilfSeqEquiv ∧
      Bijective PaperLib.Rat.sternBrocotSeqEquiv ∧
      ((PaperLib.Rat.calkinWilfSeqEquiv 0 : ℚ) = 1 ∧
        (∀ n : ℕ, (PaperLib.Rat.calkinWilfSeqEquiv (2 * n + 1) : ℚ) =
          (PaperLib.Rat.calkinWilfSeqEquiv n : ℚ) /
            ((PaperLib.Rat.calkinWilfSeqEquiv n : ℚ) + 1)) ∧
        (∀ n : ℕ, (PaperLib.Rat.calkinWilfSeqEquiv (2 * n + 2) : ℚ) =
          (PaperLib.Rat.calkinWilfSeqEquiv n : ℚ) + 1)) ∧
      ((∀ n : ℕ,
          (PaperLib.Rat.calkinWilfSeqEquiv (n + 1) : ℚ) =
            newmanNext (PaperLib.Rat.calkinWilfSeqEquiv n : ℚ)) ∧
        (∀ n : ℕ, newmanNext^[n] (1 : ℚ) = (PaperLib.Rat.calkinWilfSeqEquiv n : ℚ))) ∧
      ((∀ k : ℕ,
          Set.BijOn (PaperLib.Nat.revBits k) {j : ℕ | j < 2 ^ k} {j : ℕ | j < 2 ^ k}) ∧
        (∀ k j : ℕ, j < 2 ^ k →
          (PaperLib.Rat.calkinWilfSeqEquiv (2 ^ k - 1 + j) : ℚ) =
            (PaperLib.Rat.sternBrocotSeqEquiv (2 ^ k - 1 + PaperLib.Nat.revBits k j) : ℚ))) ∧
      (∀ k : ℕ, (PaperLib.Rat.sternBrocotLevel k).SortedLT) :=
  ⟨PaperLib.Rat.calkinWilfSeqEquiv.bijective, PaperLib.Rat.sternBrocotSeqEquiv.bijective,
    ⟨by
        simpa only [PaperLib.Rat.calkinWilfSeqEquiv_apply] using PaperLib.Nat.calkinWilf_zero,
      fun n ↦ by
        simpa only [PaperLib.Rat.calkinWilfSeqEquiv_apply] using
          PaperLib.Nat.calkinWilf_two_mul_add_one n,
      fun n ↦ by
        simpa only [PaperLib.Rat.calkinWilfSeqEquiv_apply] using
          PaperLib.Nat.calkinWilf_two_mul_add_two n⟩,
    ⟨calkinWilf_newmanRecurrence, newmanNext_iterate_eq_calkinWilf⟩,
    ⟨PaperLib.Nat.revBits_bijOn, fun k j hj ↦ by
      simpa only [PaperLib.Rat.calkinWilfSeqEquiv_apply, PaperLib.Rat.sternBrocotSeqEquiv_apply]
        using PaperLib.Nat.calkinWilf_eq_sternBrocot_revBits k j hj⟩,
    PaperLib.Rat.sortedLT_sternBrocotLevel⟩

/-! ### Part 2: Szudzik's Max-Shell Pairing and Cantor's Diagonal Polynomial -/

/-- Szudzik's pairing `Nat.pair x y` when `x < y`. -/
theorem szudzikPair_lt {x y : ℕ} (h : x < y) : Nat.pair x y = y ^ 2 + x := by
  rw [Nat.pair, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Nat.pow_two]

/-- Szudzik's pairing `Nat.pair x y` when `y ≤ x`. -/
theorem szudzikPair_ge {x y : ℕ} (h : y ≤ x) : Nat.pair x y = x ^ 2 + x + y := by
  rw [Nat.pair, ite_eq_right_iff.mpr (fun hl ↦ absurd hl (Nat.not_lt.mpr h)), Nat.pow_two]

/-- Szudzik's pairing `Nat.pair` on the main diagonal `(m, m)`. -/
theorem szudzikPair_diag (m : ℕ) : Nat.pair m m = m ^ 2 + 2 * m := by
  rw [szudzikPair_ge le_rfl]; ring

/-- Max-shell interval bounds for `Nat.pair x y`. -/
theorem szudzikPair_shell_bounds (x y : ℕ) :
    max x y ^ 2 ≤ Nat.pair x y ∧ Nat.pair x y < (max x y + 1) ^ 2 :=
  ⟨(Nat.le_add_right (max x y ^ 2) (min x y)).trans (Nat.max_sq_add_min_le_pair x y),
    Nat.pair_lt_max_add_one_sq x y⟩

/-- Max-shell characterization: `max x y = m ↔ m ^ 2 ≤ Nat.pair x y < (m + 1) ^ 2`. -/
theorem szudzikPair_shell_iff {x y m : ℕ} :
    max x y = m ↔ m ^ 2 ≤ Nat.pair x y ∧ Nat.pair x y < (m + 1) ^ 2 := by
  constructor
  · rintro rfl; exact szudzikPair_shell_bounds x y
  · rintro ⟨hle, hlt⟩
    obtain ⟨hk_le, hk_lt⟩ := szudzikPair_shell_bounds x y
    rcases lt_trichotomy (max x y) m with hltm | heqm | hgtm
    · have hsq : (max x y + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hltm 2; omega
    · exact heqm
    · have hsq : (m + 1) ^ 2 ≤ max x y ^ 2 := Nat.pow_le_pow_left hgtm 2; omega

/-- Integer square root of `Nat.pair x y` recovers `max x y`. -/
theorem sqrt_szudzikPair (x y : ℕ) : Nat.sqrt (Nat.pair x y) = max x y := by
  obtain ⟨hle, hlt⟩ := szudzikPair_shell_bounds x y
  refine le_antisymm ?_ (Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using hle))
  rw [← Nat.lt_succ_iff]
  exact Nat.sqrt_lt'.mpr (by simpa [Nat.pow_two] using hlt)

/-- Square prefix characterization for `Nat.pair`: `Nat.pair x y < n ^ 2 ↔ x < n ∧ y < n`. -/
theorem szudzikPair_lt_sq_iff {x y n : ℕ} : Nat.pair x y < n ^ 2 ↔ x < n ∧ y < n := by
  obtain ⟨hle, hlt⟩ := szudzikPair_shell_bounds x y
  constructor
  · intro h
    have hmax : max x y < n := by
      by_contra hle_n
      have hsq : n ^ 2 ≤ max x y ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle_n) 2
      omega
    exact max_lt_iff.mp hmax
  · intro ⟨hx, hy⟩
    have hsq : (max x y + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (max_lt_iff.mpr ⟨hx, hy⟩) 2
    omega

/-- Square prefix characterization for `Nat.unpair`. -/
theorem szudzikUnpair_lt_iff {z n : ℕ} :
    (Nat.unpair z).1 < n ∧ (Nat.unpair z).2 < n ↔ z < n ^ 2 := by
  rw [← szudzikPair_lt_sq_iff, Nat.pair_unpair]

/-- Restriction of `Nat.pairEquiv` to `Fin n × Fin n ≃ Fin (n ^ 2)`. -/
def szudzikSquareEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n ^ 2) where
  toFun p := ⟨Nat.pair p.1.1 p.2.1, szudzikPair_lt_sq_iff.mpr ⟨p.1.isLt, p.2.isLt⟩⟩
  invFun z :=
    let u := Nat.unpair z.1
    have hu : u.1 < n ∧ u.2 < n := szudzikUnpair_lt_iff.mpr z.isLt
    (⟨u.1, hu.1⟩, ⟨u.2, hu.2⟩)
  left_inv p := by ext <;> simp
  right_inv z := by ext; simp

/-- Underlying natural-number evaluation of `szudzikSquareEquiv n`. -/
@[simp, grind =]
theorem coe_szudzikSquareEquiv_apply (n : ℕ) (p : Fin n × Fin n) :
    (szudzikSquareEquiv n p : ℕ) = Nat.pair p.1.1 p.2.1 := by rfl

/-- Inverse coordinate evaluation of `(szudzikSquareEquiv n).symm`. -/
@[simp, grind =]
theorem coe_szudzikSquareEquiv_symm_apply (n : ℕ) (z : Fin (n ^ 2)) :
    (((szudzikSquareEquiv n).symm z).1.1, ((szudzikSquareEquiv n).symm z).2.1) =
      Nat.unpair z.1 := by rfl

/-- Shell bijection between `{p : ℕ × ℕ // max p.1 p.2 = m}` and
`Finset.Ico (m ^ 2) ((m + 1) ^ 2)`. -/
def szudzikShellEquiv (m : ℕ) :
    {p : ℕ × ℕ // max p.1 p.2 = m} ≃ {z : ℕ // z ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2)} where
  toFun p := ⟨Nat.pair p.1.1 p.1.2, Finset.mem_Ico.mpr (szudzikPair_shell_iff.mp p.2)⟩
  invFun z :=
    ⟨Nat.unpair z.1,
      szudzikPair_shell_iff.mpr (by
        simpa [Nat.pair_unpair] using Finset.mem_Ico.mp z.2)⟩
  left_inv p := Subtype.ext (Nat.unpair_pair p.1.1 p.1.2)
  right_inv z := Subtype.ext (Nat.pair_unpair z.1)

/-- Underlying natural-number evaluation of `szudzikShellEquiv m`. -/
@[simp, grind =]
theorem coe_szudzikShellEquiv_apply (m : ℕ) (p : {p : ℕ × ℕ // max p.1 p.2 = m}) :
    (szudzikShellEquiv m p : ℕ) = Nat.pair p.1.1 p.1.2 := by rfl

/-- Underlying pair evaluation of `(szudzikShellEquiv m).symm`. -/
@[simp, grind =]
theorem coe_szudzikShellEquiv_symm_apply (m : ℕ)
    (z : {z : ℕ // z ∈ Finset.Ico (m ^ 2) ((m + 1) ^ 2)}) :
    ((szudzikShellEquiv m).symm z : ℕ × ℕ) = Nat.unpair z.1 := by rfl

/-- Cardinality of the `m`-th Szudzik shell interval is `2 * m + 1`. -/
theorem card_szudzikShell_Ico (m : ℕ) :
    (Finset.Ico (m ^ 2) ((m + 1) ^ 2)).card = 2 * m + 1 := by
  rw [Nat.card_Ico]
  have hexp : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
  omega

/-- Order characterization of Szudzik's pairing `Nat.pair` by max-shell and intra-shell edge
traversal: top-edge pairs (`x < y`, increasing in `x`) precede right-edge/diagonal pairs (`y ≤ x`,
increasing in `y`). -/
theorem szudzikPair_lt_szudzikPair_iff {x₁ y₁ x₂ y₂ : ℕ} :
    Nat.pair x₁ y₁ < Nat.pair x₂ y₂ ↔
      max x₁ y₁ < max x₂ y₂ ∨
        (max x₁ y₁ = max x₂ y₂ ∧
          ((x₁ < y₁ ∧ x₂ < y₂ ∧ x₁ < x₂) ∨
           (x₁ < y₁ ∧ y₂ ≤ x₂) ∨
           (y₁ ≤ x₁ ∧ y₂ ≤ x₂ ∧ y₁ < y₂))) := by
  have hfwd :
      ∀ a₁ b₁ a₂ b₂ : ℕ,
        (max a₁ b₁ < max a₂ b₂ ∨
          (max a₁ b₁ = max a₂ b₂ ∧
            ((a₁ < b₁ ∧ a₂ < b₂ ∧ a₁ < a₂) ∨
             (a₁ < b₁ ∧ b₂ ≤ a₂) ∨
             (b₁ ≤ a₁ ∧ b₂ ≤ a₂ ∧ b₁ < b₂)))) →
        Nat.pair a₁ b₁ < Nat.pair a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ h
    rcases h with hshell | ⟨hshell, hcase⟩
    · obtain ⟨_, hlt1⟩ := szudzikPair_shell_bounds a₁ b₁
      obtain ⟨hle2, _⟩ := szudzikPair_shell_bounds a₂ b₂
      have hsq : (max a₁ b₁ + 1) ^ 2 ≤ max a₂ b₂ ^ 2 := Nat.pow_le_pow_left hshell 2
      omega
    · rcases hcase with ⟨h1, h2, ha⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hb⟩
      · have hy : b₁ = b₂ := by
          rw [max_eq_right h1.le, max_eq_right h2.le] at hshell; exact hshell
        rw [szudzikPair_lt h1, szudzikPair_lt h2, hy]; omega
      · have hy : b₁ = a₂ := by
          rw [max_eq_right h1.le, max_eq_left h2] at hshell; exact hshell
        rw [szudzikPair_lt h1, szudzikPair_ge h2, hy]; omega
      · have hx : a₁ = a₂ := by
          rw [max_eq_left h1, max_eq_left h2] at hshell; exact hshell
        rw [szudzikPair_ge h1, szudzikPair_ge h2, hx]; omega
  refine ⟨fun hlt ↦ ?_, hfwd x₁ y₁ x₂ y₂⟩
  rcases lt_trichotomy (max x₁ y₁) (max x₂ y₂) with hshell | hshell | hshell
  · exact Or.inl hshell
  · refine Or.inr ⟨hshell, ?_⟩
    rw [Nat.pair, Nat.pair] at hlt
    split_ifs at hlt with h1 h2 h2
    · have hy : y₁ = y₂ := by
        rw [max_eq_right h1.le, max_eq_right h2.le] at hshell
        exact hshell
      rw [hy] at hlt
      exact Or.inl ⟨h1, h2, by omega⟩
    · exact Or.inr (Or.inl ⟨h1, Nat.le_of_not_lt h2⟩)
    · have hxy : x₁ = y₂ := by
        rw [max_eq_left (Nat.le_of_not_lt h1), max_eq_right h2.le] at hshell
        exact hshell
      exfalso
      nlinarith
    · have hx : x₁ = x₂ := by
        rw [max_eq_left (Nat.le_of_not_lt h1), max_eq_left (Nat.le_of_not_lt h2)] at hshell
        exact hshell
      rw [hx] at hlt
      exact Or.inr (Or.inr ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2, by omega⟩)
  · exact absurd (hfwd x₂ y₂ x₁ y₁ (Or.inl hshell)) (lt_asymm hlt)

/-- Order-theoretic rigidity for Szudzik's pairing: any bijection `g : ℕ × ℕ → ℕ` strictly
monotone for the max-shell order equals `Function.uncurry Nat.pair`. -/
theorem eq_szudzikPair_of_bijective_of_shell_lt {g : ℕ × ℕ → ℕ}
    (hbij : Bijective g)
    (hmono : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (max x₁ y₁ < max x₂ y₂ ∨
        (max x₁ y₁ = max x₂ y₂ ∧
          ((x₁ < y₁ ∧ x₂ < y₂ ∧ x₁ < x₂) ∨
           (x₁ < y₁ ∧ y₂ ≤ x₂) ∨
           (y₁ ≤ x₁ ∧ y₂ ≤ x₂ ∧ y₁ < y₂)))) →
      g (x₁, y₁) < g (x₂, y₂)) :
    g = uncurry Nat.pair := by
  have hsu : Bijective Nat.unpair := Nat.pairEquiv.symm.bijective
  have hcomp_bij : Bijective (g ∘ Nat.unpair) := hbij.comp hsu
  have hcomp_mono : StrictMono (g ∘ Nat.unpair) := by
    intro z₁ z₂ hz
    rw [← Nat.pair_unpair z₁, ← Nat.pair_unpair z₂, szudzikPair_lt_szudzikPair_iff] at hz
    exact hmono _ _ _ _ hz
  have hid : g ∘ Nat.unpair = id :=
    (hcomp_mono.range_inj_of_wellFoundedLT strictMono_id).mp
      (hcomp_bij.surjective.range_eq.trans Set.range_id.symm)
  funext ⟨x, y⟩
  simpa only [Function.comp_apply, Nat.unpair_pair, uncurry, id_eq] using
    congrFun hid (Nat.pair x y)

/-- Helper identity relating `(N + 1).choose 2` and `N * (N + 1) / 2`. -/
private lemma choose_succ_two_eq_mul_div (N : ℕ) : (N + 1).choose 2 = N * (N + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Cantor's pairing maps the initial triangle `{x + y < N}` into `0 ..< N * (N + 1) / 2`. -/
theorem cantorPair_triangle_lt {x y N : ℕ} (h : x + y < N) :
    Nat.cantorPair x y < N * (N + 1) / 2 := by
  rw [← choose_succ_two_eq_mul_div]
  exact (Nat.cantorPair_lt_choose_add_two_two x y).trans_le (Nat.choose_le_choose 2 (by omega))

/-- Initial triangle restriction `{p : ℕ × ℕ // p.1 + p.2 < N} ≃ Fin (N * (N + 1) / 2)` for
Cantor's diagonal pairing. -/
def cantorTriangleEquiv (N : ℕ) : {p : ℕ × ℕ // p.1 + p.2 < N} ≃ Fin (N * (N + 1) / 2) where
  toFun p := ⟨Nat.cantorPair p.1.1 p.1.2, cantorPair_triangle_lt p.2⟩
  invFun z :=
    ⟨Nat.cantorUnpair z.1, by
      rw [Nat.cantorUnpair_fst_add_snd, ← Nat.lt_choose_succ_two_iff_cantorDiag_lt,
        choose_succ_two_eq_mul_div]
      exact z.isLt⟩
  left_inv p := Subtype.ext (Nat.cantorUnpair_cantorPair p.1.1 p.1.2)
  right_inv z := Fin.ext (Nat.cantorPair_cantorUnpair z.1)

/-- Underlying natural-number evaluation of `cantorTriangleEquiv N`. -/
@[simp, grind =]
theorem coe_cantorTriangleEquiv_apply (N : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 < N}) :
    (cantorTriangleEquiv N p : ℕ) = Nat.cantorPair p.1.1 p.1.2 := by
  rfl

/-- Underlying pair evaluation of `(cantorTriangleEquiv N).symm`. -/
@[simp, grind =]
theorem coe_cantorTriangleEquiv_symm_apply (N : ℕ) (z : Fin (N * (N + 1) / 2)) :
    ((cantorTriangleEquiv N).symm z : ℕ × ℕ) = Nat.cantorUnpair z.1 := by
  rfl

/-! ### Part 3: Fueter–Pólya Degree-2 Uniqueness -/

/-- Predicate asserting that `g : ℕ × ℕ → ℕ` agrees on `ℕ × ℕ` with the real quadratic polynomial
`a x² + b x y + c y² + d x + e y + f`. -/
def IsQuadraticRealPolyOnNat (a b c d e f : ℝ) (g : ℕ × ℕ → ℕ) : Prop :=
  ∀ x y : ℕ,
    (g (x, y) : ℝ) =
      a * (x : ℝ) ^ 2 + b * (x : ℝ) * (y : ℝ) + c * (y : ℝ) ^ 2 +
        d * (x : ℝ) + e * (y : ℝ) + f

/-- Expansion equivalence for `IsQuadraticRealPolyOnNat`. -/
theorem isQuadraticRealPolyOnNat_iff (a b c d e f : ℝ) (g : ℕ × ℕ → ℕ) :
    IsQuadraticRealPolyOnNat a b c d e f g ↔
      ∀ x y : ℕ,
        (g (x, y) : ℝ) =
          a * (x : ℝ) ^ 2 + b * (x : ℝ) * (y : ℝ) + c * (y : ℝ) ^ 2 +
            d * (x : ℝ) + e * (y : ℝ) + f :=
  Iff.rfl

/-- Swapping coordinates preserves `IsQuadraticRealPolyOnNat` while exchanging `(a, d)` with
`(c, e)`. -/
theorem isQuadraticRealPolyOnNat_comp_swap {a b c d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hg : IsQuadraticRealPolyOnNat a b c d e f g) :
    IsQuadraticRealPolyOnNat c b a e d f (g ∘ Prod.swap) := by
  intro x y
  dsimp [Prod.swap]
  rw [hg y x]
  ring

/-- `Nat.cantorEquiv` is represented by `(1/2)x² + xy + (1/2)y² + (1/2)x + (3/2)y`. -/
theorem cantorPair_isQuadraticRealPolyOnNat :
    IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) 0 Nat.cantorEquiv := by
  intro x y
  rw [Nat.cantorEquiv_apply]
  have h2 : (2 * Nat.cantorPair x y : ℝ) =
      ((x : ℝ) + y) * ((x : ℝ) + y + 1) + 2 * (y : ℝ) := by
    exact_mod_cast Nat.two_mul_cantorPair x y
  linarith

/-- Swapped Cantor pairing `(Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv` is represented by
`(1/2)x² + xy + (1/2)y² + (3/2)x + (1/2)y`. -/
theorem cantorPair_swap_isQuadraticRealPolyOnNat :
    IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) (3 / 2) (1 / 2) 0
      ((Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv) := by
  simpa [Function.comp_def] using
    isQuadraticRealPolyOnNat_comp_swap cantorPair_isQuadraticRealPolyOnNat

/-- Finite triangle `{p : ℕ × ℕ | p.1 + p.2 < N}` realized as a `Finset (ℕ × ℕ)`. -/
def triangleFinset (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 + p.2 < N

/-- Definitional unfolding of `triangleFinset`. -/
theorem triangleFinset_def (N : ℕ) :
    triangleFinset N = (Finset.range N ×ˢ Finset.range N).filter fun p ↦ p.1 + p.2 < N := by
  rfl

/-- Membership characterization for `triangleFinset N`. -/
@[simp, grind =]
theorem mem_triangleFinset {N : ℕ} {p : ℕ × ℕ} :
    p ∈ triangleFinset N ↔ p.1 + p.2 < N := by
  rw [triangleFinset_def]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega⟩, h⟩⟩

/-- Cardinality of `triangleFinset N` is `N * (N + 1) / 2`. -/
@[simp, grind =]
theorem card_triangleFinset (N : ℕ) : (triangleFinset N).card = N * (N + 1) / 2 := by
  symm
  rw [← Finset.card_range (N * (N + 1) / 2)]
  refine Finset.card_bij (fun z _ ↦ Nat.cantorUnpair z) ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_range] at hz
    rw [mem_triangleFinset, Nat.cantorUnpair_fst_add_snd,
      ← Nat.lt_choose_succ_two_iff_cantorDiag_lt, choose_succ_two_eq_mul_div]
    exact hz
  · intro z₁ _ z₂ _ h
    rw [← Nat.cantorEquiv_symm_apply z₁, ← Nat.cantorEquiv_symm_apply z₂] at h
    exact Nat.cantorEquiv.symm.injective h
  · intro p hp
    rw [mem_triangleFinset] at hp
    exact ⟨Nat.cantorPair p.1 p.2, Finset.mem_range.mpr (cantorPair_triangle_lt hp),
      Nat.cantorUnpair_cantorPair p.1 p.2⟩

/-- Every product `N * (N + 1)` of consecutive naturals is even. -/
private lemma two_dvd_mul_succ (N : ℕ) : 2 ∣ N * (N + 1) := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Lower bound `-(x.natAbs : ℤ) ≤ x` for integers. -/
private lemma neg_le_natAbs (x : ℤ) : -(x.natAbs : ℤ) ≤ x := by
  have h := (Int.le_natAbs : -x ≤ ((-x).natAbs : ℤ))
  rw [Int.natAbs_neg] at h
  omega

/-- Real cast identity for triangular numbers `((N * (N + 1) / 2 : ℕ) : ℝ) = N * (N + 1) / 2`. -/
private lemma cast_triangle_card_eq (N : ℕ) :
    ((N * (N + 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  have hcast : (2 : ℝ) * ((N * (N + 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (two_dvd_mul_succ N)
  linarith

/-- Asymptotic triangle density `1` upper-bound condition:
for every `ε > 0`, eventually `g (x, y) ≤ (1 + ε) * (N * (N + 1) / 2)` for all `x + y < N`. -/
def IsTriangleDenseOne (g : ℕ × ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ x y : ℕ, x + y < N → (g (x, y) : ℝ) ≤ (1 + ε) * ((N * (N + 1) / 2 : ℕ) : ℝ)

/-- Expansion equivalence for `IsTriangleDenseOne`. -/
theorem isTriangleDenseOne_iff (g : ℕ × ℕ → ℕ) :
    IsTriangleDenseOne g ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ x y : ℕ, x + y < N → (g (x, y) : ℝ) ≤ (1 + ε) * ((N * (N + 1) / 2 : ℕ) : ℝ) :=
  Iff.rfl

/-- Lower bound from injectivity on `triangleFinset N`:
`N * (N + 1) / 2 ≤ (triangleFinset N).sup g + 1`. -/
private lemma triangle_card_le_sup_add_one {g : ℕ × ℕ → ℕ} (hg : Injective g) (N : ℕ) :
    N * (N + 1) / 2 ≤ (triangleFinset N).sup g + 1 := by
  have hsub : Finset.image g (triangleFinset N) ⊆ Finset.range ((triangleFinset N).sup g + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
  calc
    N * (N + 1) / 2 = (triangleFinset N).card := (card_triangleFinset N).symm
    _ = (Finset.image g (triangleFinset N)).card :=
        (Finset.card_image_of_injective (triangleFinset N) hg).symm
    _ ≤ (Finset.range ((triangleFinset N).sup g + 1)).card := Finset.card_le_card hsub
    _ = (triangleFinset N).sup g + 1 := Finset.card_range _

/-- Equivalence between `IsTriangleDenseOne` and the asymptotic density limit
`(N * (N + 1) / 2) / (sup_{x + y < N} g (x, y) + 1) → 1` for injective `g : ℕ × ℕ → ℕ`. -/
theorem isTriangleDenseOne_iff_sup_ratio {g : ℕ × ℕ → ℕ} (hg : Injective g) :
    IsTriangleDenseOne g ↔
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |((N * (N + 1) / 2 : ℕ) : ℝ) / (((triangleFinset N).sup g + 1 : ℕ) : ℝ) - 1| < ε := by
  constructor
  · -- Step 1: deduce ratio convergence from the asymptotic upper bound on `triangleFinset N`.
    intro hdense ε hε
    obtain ⟨N₁, hN₁⟩ := hdense (ε / 2) (by linarith)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ (max M 2), fun N hN ↦ ?_⟩
    have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN_ge_M : M ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN_ge_2 : 2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hne : (triangleFinset N).Nonempty := ⟨(0, 0), mem_triangleFinset.mpr (by omega)⟩
    obtain ⟨p, hp, hpsup⟩ := Finset.exists_mem_eq_sup (triangleFinset N) hne g
    have hbound : (((triangleFinset N).sup g : ℕ) : ℝ) ≤
        (1 + ε / 2) * ((N * (N + 1) / 2 : ℕ) : ℝ) := by
      rw [hpsup]
      exact hN₁ N hN_ge_N₁ p.1 p.2 (mem_triangleFinset.mp hp)
    have htri_ge_N : N ≤ N * (N + 1) / 2 := by
      have hmul : 2 * N ≤ 2 * (N * (N + 1) / 2) := by
        rw [Nat.mul_div_cancel' (two_dvd_mul_succ N)]
        nlinarith
      omega
    have hone_lt : (1 : ℝ) < (ε / 2) * ((N * (N + 1) / 2 : ℕ) : ℝ) := by
      have hNT : (M : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hN_ge_M.trans htri_ge_N
      have hmul := mul_lt_mul_of_pos_left (hM.trans_le hNT) (by linarith : 0 < ε / 2)
      have hsimp : (ε / 2) * (2 / ε) = 1 := by field_simp
      linarith
    have hS_le : (((triangleFinset N).sup g + 1 : ℕ) : ℝ) ≤
        (1 + ε) * ((N * (N + 1) / 2 : ℕ) : ℝ) := by
      have hcast : (((triangleFinset N).sup g + 1 : ℕ) : ℝ) =
          (((triangleFinset N).sup g : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith
    have hT_le_S : ((N * (N + 1) / 2 : ℕ) : ℝ) ≤
        (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by
      exact_mod_cast triangle_card_le_sup_add_one hg N
    have hS_pos : (0 : ℝ) < (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    rw [abs_lt]
    constructor
    · have hdiv_lt : 1 / (1 + ε) ≤
          ((N * (N + 1) / 2 : ℕ) : ℝ) / (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hS_pos]
        calc
          1 / (1 + ε) * (((triangleFinset N).sup g + 1 : ℕ) : ℝ)
              ≤ 1 / (1 + ε) * ((1 + ε) * ((N * (N + 1) / 2 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hS_le (by positivity)
          _ = ((N * (N + 1) / 2 : ℕ) : ℝ) := by field_simp
      have hgap : 1 - ε < 1 / (1 + ε) := by
        rw [lt_div_iff₀ (by linarith : 0 < 1 + ε)]
        nlinarith [sq_pos_of_pos hε]
      linarith
    · have hdiv_le :
          ((N * (N + 1) / 2 : ℕ) : ℝ) / (((triangleFinset N).sup g + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hS_pos).mpr hT_le_S
      linarith
  · -- Step 2: recover the asymptotic upper bound from the ratio limit with `δ = ε / (1 + ε)`.
    intro hlim ε hε
    let δ : ℝ := ε / (1 + ε)
    obtain ⟨N₁, hN₁⟩ := hlim δ (div_pos hε (by linarith))
    refine ⟨N₁, fun N hN x y hxy ↦ ?_⟩
    have hratio := (abs_lt.mp (hN₁ N hN)).1
    have hS_pos : (0 : ℝ) < (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    have hlow_eq : 1 - δ = 1 / (1 + ε) := by
      dsimp [δ]
      field_simp
      ring
    have hlow : 1 / (1 + ε) <
        ((N * (N + 1) / 2 : ℕ) : ℝ) / (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by
      linarith
    rw [lt_div_iff₀ hS_pos] at hlow
    have hS_lt : (((triangleFinset N).sup g + 1 : ℕ) : ℝ) <
        (1 + ε) * ((N * (N + 1) / 2 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < 1 + ε := by linarith
      have hmul := mul_lt_mul_of_pos_left hlow hpos1
      have hsimp : (1 + ε) * (1 / (1 + ε) * (((triangleFinset N).sup g + 1 : ℕ) : ℝ)) =
          (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by field_simp
      linarith
    have hle_sup : (g (x, y) : ℝ) ≤ (((triangleFinset N).sup g + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.le_sup (mem_triangleFinset.mpr hxy)).trans (Nat.le_succ _)
    exact hle_sup.trans hS_lt.le

/-- `Nat.cantorEquiv` has asymptotic triangle density `1`. -/
theorem cantorPair_isTriangleDenseOne : IsTriangleDenseOne Nat.cantorEquiv := by
  intro ε hε
  refine ⟨0, fun N _ x y hxy ↦ ?_⟩
  have hle : (Nat.cantorEquiv (x, y) : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := by
    rw [Nat.cantorEquiv_apply]
    exact_mod_cast (cantorPair_triangle_lt hxy).le
  have hnn : (0 : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hnn]

/-- Swapped Cantor pairing `(Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv` has asymptotic triangle
density `1`. -/
theorem cantorPair_swap_isTriangleDenseOne :
    IsTriangleDenseOne ((Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv) := by
  intro ε hε
  refine ⟨0, fun N _ x y hxy ↦ ?_⟩
  have hle : (((Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv) (x, y) : ℝ) ≤
      ((N * (N + 1) / 2 : ℕ) : ℝ) := by
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Nat.cantorEquiv_apply]
    exact_mod_cast (cantorPair_triangle_lt (by omega : y + x < N)).le
  have hnn : (0 : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hnn]

/-- Swapping coordinates preserves `IsTriangleDenseOne`. -/
private lemma isTriangleDenseOne_comp_swap {g : ℕ × ℕ → ℕ} (hg : IsTriangleDenseOne g) :
    IsTriangleDenseOne (g ∘ Prod.swap) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hg ε hε
  exact ⟨N₀, fun N hN x y hxy ↦ hN₀ N hN y x (by omega)⟩

/-- Helper lemma extracting integer finite-difference relations for any `IsQuadraticRealPolyOnNat`.
Gives `f = g(0,0)`, `2a = A₂`, `2c = C₂`, `b = B`, `a + d = u₀`, `c + e = v₀`. -/
private lemma quad_coeff_integrality {a b c d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hpoly : IsQuadraticRealPolyOnNat a b c d e f g) :
    f = (g (0, 0) : ℝ) ∧
      2 * a = (((g (2, 0) : ℤ) - 2 * (g (1, 0) : ℤ) + (g (0, 0) : ℤ) : ℤ) : ℝ) ∧
      2 * c = (((g (0, 2) : ℤ) - 2 * (g (0, 1) : ℤ) + (g (0, 0) : ℤ) : ℤ) : ℝ) ∧
      b = (((g (1, 1) : ℤ) - (g (1, 0) : ℤ) - (g (0, 1) : ℤ) + (g (0, 0) : ℤ) : ℤ) : ℝ) ∧
      a + d = (((g (1, 0) : ℤ) - (g (0, 0) : ℤ) : ℤ) : ℝ) ∧
      c + e = (((g (0, 1) : ℤ) - (g (0, 0) : ℤ) : ℤ) : ℝ) := by
  have h00 := hpoly 0 0
  have h10 := hpoly 1 0
  have h20 := hpoly 2 0
  have h01 := hpoly 0 1
  have h02 := hpoly 0 2
  have h11 := hpoly 1 1
  norm_num at h00 h10 h20 h01 h02 h11
  refine ⟨h00.symm, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Nonnegativity of `a` (hence `0 ≤ A₂`) from `g(n, 0) ≥ 0` and `2a ∈ ℤ`. -/
private lemma quad_a_nonneg {a b c d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hpoly : IsQuadraticRealPolyOnNat a b c d e f g)
    (A₂ : ℤ) (hA₂ : 2 * a = (A₂ : ℝ)) : 0 ≤ A₂ := by
  by_contra hneg
  have h2a_le : 2 * a ≤ -1 := by
    rw [hA₂]
    exact_mod_cast (by omega : A₂ ≤ -1)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * d) (2 * f))
  have hMd : 2 * d < (M : ℝ) := (le_max_left _ _).trans_lt hM
  have hMf : 2 * f < (M : ℝ) := (le_max_right _ _).trans_lt hM
  let n : ℕ := 2 * M + 2
  have hg := hpoly n 0
  have hnn : (0 : ℝ) ≤ (g (n, 0) : ℝ) := Nat.cast_nonneg _
  have hquad : 2 * (g (n, 0) : ℝ) = (2 * a) * (n : ℝ) ^ 2 + (2 * d) * (n : ℝ) + 2 * f := by
    rw [hg]
    ring
  have hbound : (2 * a) * (n : ℝ) ^ 2 ≤ -(n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
  have hdn : (2 * d) * (n : ℝ) ≤ (M : ℝ) * (n : ℝ) := by nlinarith
  have hfn : 2 * f ≤ (M : ℝ) * (n : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hnsq : (n : ℝ) ^ 2 = 2 * (M : ℝ) * (n : ℝ) + 2 * (n : ℝ) := by
    dsimp [n]; push_cast; ring
  linarith [hnn, hquad, hbound, hdn, hfn, hnsq]

/-- Strict positivity `1 ≤ A₂` (so `1 / 2 ≤ a`) from injectivity of `g`. -/
private lemma quad_A₂_pos {a b c d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hinj : Injective g) (hpoly : IsQuadraticRealPolyOnNat a b c d e f g) :
    1 ≤ ((g (2, 0) : ℤ) - 2 * (g (1, 0) : ℤ) + (g (0, 0) : ℤ)) := by
  obtain ⟨hf, hA, hC, hB, hu, hv⟩ := quad_coeff_integrality hpoly
  set A₂ : ℤ := (g (2, 0) : ℤ) - 2 * (g (1, 0) : ℤ) + (g (0, 0) : ℤ)
  set C₂ : ℤ := (g (0, 2) : ℤ) - 2 * (g (0, 1) : ℤ) + (g (0, 0) : ℤ)
  set B : ℤ := (g (1, 1) : ℤ) - (g (1, 0) : ℤ) - (g (0, 1) : ℤ) + (g (0, 0) : ℤ)
  set u₀ : ℤ := (g (1, 0) : ℤ) - (g (0, 0) : ℤ)
  set v₀ : ℤ := (g (0, 1) : ℤ) - (g (0, 0) : ℤ)
  have hA_nn : 0 ≤ A₂ := quad_a_nonneg hpoly A₂ hA
  by_contra hnot
  have hA0 : A₂ = 0 := by omega
  have ha0 : a = 0 := by simp only [hA0, Int.cast_zero] at hA; linarith
  have hd_eq : d = (u₀ : ℝ) := by rw [ha0] at hu; linarith
  -- Step 1: rule out `u₀ ≤ 0` when `a = 0` so `d₀ = u₀.toNat ≥ 1`.
  have hu_ne : u₀ ≠ 0 := by
    intro hu0
    have h10 := hpoly 1 0
    rw [ha0, hd_eq, hu0, hf] at h10
    simp only [Int.cast_zero, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul,
      one_pow, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h10
    have hnat : g (1, 0) = g (0, 0) := by exact_mod_cast h10
    exact absurd (hinj hnat) (by decide)
  have hu_nn : 0 ≤ u₀ := by
    by_contra hu_neg
    have hule_r : (u₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : u₀ ≤ -1)
    let x : ℕ := g (0, 0) + 1
    have hgx := hpoly x 0
    rw [ha0, hd_eq, hf] at hgx
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hgx
    have hnonneg : (0 : ℝ) ≤ (g (x, 0) : ℝ) := Nat.cast_nonneg _
    have hx_r : (x : ℝ) = (g (0, 0) : ℝ) + 1 := by dsimp [x]; push_cast; ring
    nlinarith [hnonneg, hx_r, hule_r, hgx]
  -- Step 2: evaluate along `y = 2 * d₀` to get a linear family mod `d₀` and collide with `(m, 0)`.
  let d₀ : ℕ := u₀.toNat
  have hd₀_eq : (d₀ : ℤ) = u₀ := Int.toNat_of_nonneg hu_nn
  have hd₀_pos : 1 ≤ d₀ := by omega
  let M₀ : ℤ := 2 * C₂ * (d₀ : ℤ) + 2 * v₀ - C₂
  have h_eval_z : ∀ x : ℕ,
      (g (x, 2 * d₀) : ℤ) = (d₀ : ℤ) * ((2 * B + 1) * (x : ℤ) + M₀) + (g (0, 0) : ℤ) := by
    intro x
    have hgx := hpoly x (2 * d₀)
    have hc_eq : c = (C₂ : ℝ) / 2 := by linarith
    have he_eq : e = (v₀ : ℝ) - (C₂ : ℝ) / 2 := by linarith
    have hd_r : d = (d₀ : ℝ) := by rw [hd_eq, ← hd₀_eq]; push_cast; rfl
    rw [ha0, hB, hc_eq, hd_r, he_eq, hf] at hgx
    have hreal : ((g (x, 2 * d₀) : ℤ) : ℝ) =
        (((d₀ : ℤ) * ((2 * B + 1) * (x : ℤ) + M₀) + (g (0, 0) : ℤ) : ℤ) : ℝ) := by
      push_cast; rw [hgx]; dsimp [M₀]; push_cast; ring
    exact_mod_cast hreal
  have hB_nn : 0 ≤ B := by
    by_contra hB_neg
    have h2B1 : 2 * B + 1 ≤ -1 := by omega
    let x : ℕ := M₀.natAbs + g (0, 0) + 1
    have hgx := h_eval_z x
    have hnonneg : (0 : ℤ) ≤ (g (x, 2 * d₀) : ℤ) := Nat.cast_nonneg _
    have hM₀_le : M₀ ≤ (M₀.natAbs : ℤ) := Int.le_natAbs
    have hx_eq : (x : ℤ) = (M₀.natAbs : ℤ) + (g (0, 0) : ℤ) + 1 := by simp [x]
    have hstep1 : (2 * B + 1) * (x : ℤ) + M₀ ≤ -(g (0, 0) : ℤ) - 1 := by
      nlinarith [h2B1, hM₀_le, hx_eq]
    have hd₀_z : (1 : ℤ) ≤ (d₀ : ℤ) := by exact_mod_cast hd₀_pos
    have hstep2 : (d₀ : ℤ) * ((2 * B + 1) * (x : ℤ) + M₀) ≤ -(g (0, 0) : ℤ) - 1 := by
      nlinarith [hd₀_z, hstep1]
    linarith [hnonneg, hgx, hstep2]
  let x : ℕ := M₀.natAbs + 1
  have hM₀_abs : -(M₀.natAbs : ℤ) ≤ M₀ := neg_le_natAbs M₀
  have hm_int_pos : 1 ≤ (2 * B + 1) * (x : ℤ) + M₀ := by
    have hx_ge : (M₀.natAbs : ℤ) + 1 ≤ (x : ℤ) := by dsimp [x]; omega
    nlinarith [hM₀_abs, hx_ge]
  let m : ℕ := ((2 * B + 1) * (x : ℤ) + M₀).toNat
  have hm_eq : (m : ℤ) = (2 * B + 1) * (x : ℤ) + M₀ := Int.toNat_of_nonneg (by omega)
  have heq_r : (g (x, 2 * d₀) : ℝ) = (g (m, 0) : ℝ) := by
    have hz : ((g (x, 2 * d₀) : ℤ) : ℝ) = (g (m, 0) : ℝ) := by
      rw [hpoly m 0, ha0, hf, show (g (x, 2 * d₀) : ℤ) =
        (d₀ : ℤ) * ((2 * B + 1) * (x : ℤ) + M₀) + (g (0, 0) : ℤ) from h_eval_z x]
      have hd_r : d = (d₀ : ℝ) := by rw [hd_eq, ← hd₀_eq]; push_cast; rfl
      have hm_r : (m : ℝ) = ((2 * B + 1 : ℤ) : ℝ) * (x : ℝ) + (M₀ : ℝ) := by exact_mod_cast hm_eq
      rw [hd_r, hm_r]; push_cast; ring
    exact hz
  have hnat : g (x, 2 * d₀) = g (m, 0) := by exact_mod_cast heq_r
  have hy0 : 2 * d₀ = 0 := congrArg Prod.snd (hinj hnat)
  omega

/-- Upper bound `A₂ ≤ 1` from `IsTriangleDenseOne`. -/
private lemma quad_A₂_le_one {a b c d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hpoly : IsQuadraticRealPolyOnNat a b c d e f g) (hdense : IsTriangleDenseOne g) :
    ((g (2, 0) : ℤ) - 2 * (g (1, 0) : ℤ) + (g (0, 0) : ℤ)) ≤ 1 := by
  obtain ⟨_, hA, _, _, _, _⟩ := quad_coeff_integrality hpoly
  set A₂ : ℤ := (g (2, 0) : ℤ) - 2 * (g (1, 0) : ℤ) + (g (0, 0) : ℤ)
  by_contra hbig
  have ha_ge1 : 1 ≤ a := by
    have h2a : (2 : ℝ) ≤ 2 * a := by rw [hA]; exact_mod_cast (by omega : 2 ≤ A₂)
    linarith
  obtain ⟨N₀, hN₀⟩ := hdense (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (max (9 - 4 * d) (6 - 4 * f))
  have hM1 : 9 - 4 * d < (M : ℝ) := (le_max_left _ _).trans_lt hM
  have hM2 : 6 - 4 * f < (M : ℝ) := (le_max_right _ _).trans_lt hM
  let n : ℕ := max N₀ (2 * M + 2)
  have hdense_n := hN₀ (n + 1) (le_trans (le_max_left _ _) (Nat.le_succ _)) n 0 (by omega)
  rw [cast_triangle_card_eq (n + 1)] at hdense_n
  have hgn := hpoly n 0
  simp only [Nat.cast_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hgn
  have hgn_lb : (n : ℝ) ^ 2 + d * (n : ℝ) + f ≤ (g (n, 0) : ℝ) := by
    rw [hgn]; nlinarith [sq_nonneg (n : ℝ)]
  have h_upper : (1 + 1 / 2) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) =
      (3 / 4 : ℝ) * (n : ℝ) ^ 2 + (9 / 4 : ℝ) * (n : ℝ) + 3 / 2 := by push_cast; ring
  rw [h_upper] at hdense_n
  have hquad_le : (n : ℝ) ^ 2 ≤ (9 - 4 * d) * (n : ℝ) + (6 - 4 * f) := by linarith
  have hn_ge_M : 2 * (M : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast le_max_right N₀ (2 * M + 2)
  nlinarith [hquad_le, hM1, hM2, hn_ge_M, show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]

/-- Pinning `a = 1/2` and `c = 1/2` for any injective quadratic triangle-dense-1 pairing. -/
private lemma quad_a_c_eq_half {a b c d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hinj : Injective g) (hpoly : IsQuadraticRealPolyOnNat a b c d e f g)
    (hdense : IsTriangleDenseOne g) : a = 1 / 2 ∧ c = 1 / 2 := by
  obtain ⟨_, hA, _, _, _, _⟩ := quad_coeff_integrality hpoly
  have hA1 := quad_A₂_pos hinj hpoly
  have hA2 := quad_A₂_le_one hpoly hdense
  have ha : a = 1 / 2 := by
    have hAeq : ((g (2, 0) : ℤ) - 2 * (g (1, 0) : ℤ) + (g (0, 0) : ℤ)) = 1 := by omega
    rw [hAeq] at hA; push_cast at hA; linarith
  have hinj_swap : Injective (g ∘ Prod.swap) := hinj.comp (Equiv.prodComm ℕ ℕ).injective
  have hpoly_swap := isQuadraticRealPolyOnNat_comp_swap hpoly
  have hdense_swap := isTriangleDenseOne_comp_swap hdense
  obtain ⟨_, hC_swap, _, _, _, _⟩ := quad_coeff_integrality hpoly_swap
  have hC1 := quad_A₂_pos hinj_swap hpoly_swap
  have hC2 := quad_A₂_le_one hpoly_swap hdense_swap
  have hc : c = 1 / 2 := by
    have hCeq : (((g ∘ Prod.swap) (2, 0) : ℤ) - 2 * ((g ∘ Prod.swap) (1, 0) : ℤ) +
        ((g ∘ Prod.swap) (0, 0) : ℤ)) = 1 := by omega
    rw [hCeq] at hC_swap; push_cast at hC_swap; linarith
  exact ⟨ha, hc⟩

/-- Ruling out `B = 0` via a two-rectangle pigeonhole argument on `B₁ = [0, 7k) × [0, 7k)` and
`B₂ = [7k, 9k) × [0, 4k)` (`57k²` pairs mapping into `0 .. 50k²`). -/
private lemma quad_B_ne_zero {u v : ℤ} {f₀ : ℕ} {g : ℕ × ℕ → ℕ} (hinj : Injective g)
    (hg : ∀ x y : ℕ, 2 * (g (x, y) : ℤ) =
      ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (2 * u + 1) * (x : ℤ) + (2 * v + 1) * (y : ℤ) +
        2 * (f₀ : ℤ))) :
    False := by
  let k : ℕ := (2 * u + 1).natAbs * 9 + (2 * v + 1).natAbs * 7 + 2 * f₀ + 1
  have hk_pos : 1 ≤ k := by omega
  let B₁ : Finset (ℕ × ℕ) := Finset.Ico 0 (7 * k) ×ˢ Finset.Ico 0 (7 * k)
  let B₂ : Finset (ℕ × ℕ) := Finset.Ico (7 * k) (9 * k) ×ˢ Finset.Ico 0 (4 * k)
  -- Step 1: compute the cardinality `57 * k ^ 2` of the disjoint union `B₁ ∪ B₂`.
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product, Finset.mem_Ico] at hp1 hp2
    omega
  have hcard1 : B₁.card = 49 * k ^ 2 := by
    simp only [B₁, Finset.card_product, Nat.card_Ico, Nat.sub_zero]; ring
  have hcard2 : B₂.card = 8 * k ^ 2 := by
    simp only [B₂, Finset.card_product, Nat.card_Ico, Nat.sub_zero]
    rw [show 9 * k - 7 * k = 2 * k by omega]; ring
  have hcard_union : (B₁ ∪ B₂).card = 57 * k ^ 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; ring
  -- Step 2: show `g` maps `B₁ ∪ B₂` into `0 .. 50 * k ^ 2`, contradicting injectivity.
  have hmaps : Set.MapsTo g (↑(B₁ ∪ B₂) : Set (ℕ × ℕ))
      (↑(Finset.range (50 * k ^ 2 + 1)) : Set ℕ) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_union] at hp
    rw [Finset.mem_coe, Finset.mem_range]
    have hsq_bound : p.1 ^ 2 + p.2 ^ 2 ≤ 98 * k ^ 2 ∧ p.1 ≤ 9 * k ∧ p.2 ≤ 7 * k := by
      rcases hp with hp1 | hp2
      · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp1
        have hx : p.1 ≤ 7 * k := by omega
        have hy : p.2 ≤ 7 * k := by omega
        exact ⟨by nlinarith [hx, hy], by omega, by omega⟩
      · rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp2
        have hx : p.1 ≤ 9 * k := by omega
        have hy : p.2 ≤ 4 * k := by omega
        exact ⟨by nlinarith [hx, hy], by omega, by omega⟩
    obtain ⟨hxy_sq, hx_le, hy_le⟩ := hsq_bound
    have hlin_bound :
        (2 * u + 1) * (p.1 : ℤ) + (2 * v + 1) * (p.2 : ℤ) + 2 * (f₀ : ℤ) ≤ (k : ℤ) ^ 2 := by
      have hu_abs : 2 * u + 1 ≤ ((2 * u + 1).natAbs : ℤ) := Int.le_natAbs
      have hv_abs : 2 * v + 1 ≤ ((2 * v + 1).natAbs : ℤ) := Int.le_natAbs
      have hk_def : (k : ℤ) =
          ((2 * u + 1).natAbs : ℤ) * 9 + ((2 * v + 1).natAbs : ℤ) * 7 +
            2 * (f₀ : ℤ) + 1 := by simp [k]
      have hk_ge1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
      have hx_z : (p.1 : ℤ) ≤ 9 * (k : ℤ) := by exact_mod_cast hx_le
      have hy_z : (p.2 : ℤ) ≤ 7 * (k : ℤ) := by exact_mod_cast hy_le
      nlinarith [hu_abs, hv_abs, hk_def, hk_ge1, hx_z, hy_z]
    have hg_eq := hg p.1 p.2
    have hsq_z : (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2 ≤ 98 * (k : ℤ) ^ 2 := by exact_mod_cast hxy_sq
    have h2g_le : 2 * (g p : ℤ) ≤ 99 * (k : ℤ) ^ 2 := by
      change 2 * (g (p.1, p.2) : ℤ) ≤ 99 * (k : ℤ) ^ 2
      linarith [hg_eq, hsq_z, hlin_bound]
    have h2g_nat : 2 * g p ≤ 99 * k ^ 2 := by exact_mod_cast h2g_le
    omega
  have hlt_card : (Finset.range (50 * k ^ 2 + 1)).card < (B₁ ∪ B₂).card := by
    rw [Finset.card_range, hcard_union]; nlinarith
  obtain ⟨p₁, _, p₂, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  exact hne (hinj heq)

/-- Pinning `b = 1` once `a = 1 / 2` and `c = 1 / 2`. -/
private lemma quad_b_eq_one {b d e f : ℝ} {g : ℕ × ℕ → ℕ}
    (hinj : Injective g) (hpoly : IsQuadraticRealPolyOnNat (1 / 2) b (1 / 2) d e f g)
    (hdense : IsTriangleDenseOne g) : b = 1 := by
  obtain ⟨hf, _, _, hB, hu, hv⟩ := quad_coeff_integrality hpoly
  set B : ℤ := (g (1, 1) : ℤ) - (g (1, 0) : ℤ) - (g (0, 1) : ℤ) + (g (0, 0) : ℤ)
  set u₀ : ℤ := (g (1, 0) : ℤ) - (g (0, 0) : ℤ)
  set v₀ : ℤ := (g (0, 1) : ℤ) - (g (0, 0) : ℤ)
  let u : ℤ := u₀ - 1
  let v : ℤ := v₀ - 1
  let f₀ : ℕ := g (0, 0)
  have hd_eq : d = (u : ℝ) + 1 / 2 := by dsimp [u]; push_cast; linarith
  have he_eq : e = (v : ℝ) + 1 / 2 := by dsimp [v]; push_cast; linarith
  have h2g : ∀ x y : ℕ, 2 * (g (x, y) : ℤ) =
      (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 +
        (2 * u + 1) * (x : ℤ) + (2 * v + 1) * (y : ℤ) + 2 * (f₀ : ℤ) := by
    intro x y
    have hreal : (2 * (g (x, y) : ℤ) : ℝ) =
        (((x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 +
          (2 * u + 1) * (x : ℤ) + (2 * v + 1) * (y : ℤ) + 2 * (f₀ : ℤ) : ℤ) : ℝ) := by
      have hg := hpoly x y; rw [hB, hd_eq, he_eq, hf] at hg; push_cast; linarith
    exact_mod_cast hreal
  -- Step 1: nonnegativity on the diagonal `(m, m)` forces `-1 ≤ B`.
  have hB_ge : -1 ≤ B := by
    by_contra hlt
    have hBle : B ≤ -2 := by omega
    let m : ℕ := (u + v + 1).natAbs + f₀ + 1
    have hgm := h2g m m
    have hnonneg_m : (0 : ℤ) ≤ 2 * (g (m, m) : ℤ) := by positivity
    have hm_eq : (m : ℤ) = ((u + v + 1).natAbs : ℤ) + (f₀ : ℤ) + 1 := by simp [m]
    have hsum_m : (u + v + 1) * (m : ℤ) ≤ ((u + v + 1).natAbs : ℤ) * (m : ℤ) :=
      mul_le_mul_of_nonneg_right Int.le_natAbs (Nat.cast_nonneg m)
    have hquad_m : (2 + 2 * B) * (m : ℤ) ^ 2 ≤ -2 * (m : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (m : ℤ), hBle]
    have hcomb : 2 * (g (m, m) : ℤ) =
        (2 + 2 * B) * (m : ℤ) ^ 2 + 2 * (u + v + 1) * (m : ℤ) + 2 * (f₀ : ℤ) := by
      linarith [hgm]
    have hm_ge1 : (1 : ℤ) ≤ (m : ℤ) := by omega
    nlinarith [hnonneg_m, hcomb, hquad_m, hsum_m, hm_eq, hm_ge1]
  -- Step 2: rule out `B = -1` by constructing a collision `g (2 * D₀ * t, 0) = g (k, k)`.
  have hB_ne_neg1 : B ≠ -1 := by
    intro hB_eq
    have hdiag : ∀ k : ℕ, (g (k, k) : ℤ) = (u + v + 1) * (k : ℤ) + (f₀ : ℤ) := by
      intro k; have hk := h2g k k; rw [hB_eq] at hk; linarith
    let D : ℤ := u + v + 1
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hD' : u + v + 1 = 0 := hD0
      have h1 : (g (1, 1) : ℤ) = (g (0, 0) : ℤ) := by simp [hdiag 1, hdiag 0, hD']
      exact absurd (hinj (by exact_mod_cast h1)) (by decide)
    have hD_pos : 1 ≤ D := by
      by_contra hnot
      have hDle : D ≤ -1 := by omega
      have hg_neg := hdiag (f₀ + 1)
      have hnn : (0 : ℤ) ≤ (g (f₀ + 1, f₀ + 1) : ℤ) := Nat.cast_nonneg _
      have hf1 : ((f₀ + 1 : ℕ) : ℤ) = (f₀ : ℤ) + 1 := by push_cast; rfl
      change (g (f₀ + 1, f₀ + 1) : ℤ) = D * ((f₀ + 1 : ℕ) : ℤ) + (f₀ : ℤ) at hg_neg
      rw [hf1] at hg_neg
      nlinarith [hnn, hDle, hg_neg]
    let D₀ : ℕ := D.toNat
    have hD₀_eq : (D₀ : ℤ) = D := Int.toNat_of_nonneg (by omega)
    let t : ℕ := (2 * u + 1).natAbs + 1
    let k_int : ℤ := 2 * (D₀ : ℤ) * (t : ℤ) ^ 2 + (2 * u + 1) * (t : ℤ)
    have hk_int_pos : 1 ≤ k_int := by
      have hu_abs : -((2 * u + 1).natAbs : ℤ) ≤ 2 * u + 1 := neg_le_natAbs (2 * u + 1)
      have ht_ge : ((2 * u + 1).natAbs : ℤ) + 1 ≤ (t : ℤ) := by dsimp [t]; push_cast; omega
      have hD₀_z : (1 : ℤ) ≤ (D₀ : ℤ) := by omega
      have ht_z : (1 : ℤ) ≤ (t : ℤ) := by omega
      dsimp [k_int]
      nlinarith [hu_abs, ht_ge, hD₀_z, ht_z]
    let k : ℕ := k_int.toNat
    have hk_eq : (k : ℤ) = k_int := Int.toNat_of_nonneg (by omega)
    have hcollide : 2 * (g (2 * D₀ * t, 0) : ℤ) = 2 * (g (k, k) : ℤ) := by
      rw [h2g (2 * D₀ * t) 0]
      have hdk := hdiag k
      change (g (k, k) : ℤ) = D * (k : ℤ) + (f₀ : ℤ) at hdk
      rw [← hD₀_eq, hk_eq] at hdk; dsimp [k_int] at hdk; push_cast; linarith
    have hk0 : 0 = k := congrArg Prod.snd (hinj (by exact_mod_cast
      (by omega : (g (2 * D₀ * t, 0) : ℤ) = (g (k, k) : ℤ))))
    omega
  -- Step 3: rule out `B = 0` via the two-rectangle pigeonhole lemma `quad_B_ne_zero`.
  have hB_ne_zero : B ≠ 0 := by
    intro hB_eq
    refine quad_B_ne_zero (u := u) (v := v) (f₀ := f₀) hinj fun x y ↦ ?_
    have hxy := h2g x y; rw [hB_eq] at hxy; linarith
  -- Step 4: triangle density `1` on `(k, k) ∈ T_{2k+1}` forces `B ≤ 1`.
  have hB_le_one : B ≤ 1 := by
    by_contra hbig
    have hBge2 : 2 ≤ B := by omega
    obtain ⟨N₀, hN₀⟩ := hdense (1 / 4) (by norm_num)
    obtain ⟨M, hM⟩ := exists_nat_gt (max (15 - 4 * (u : ℝ) - 4 * (v : ℝ) - 4) (5 - 4 * (f₀ : ℝ)))
    have hM1 : 15 - 4 * (u : ℝ) - 4 * (v : ℝ) - 4 < (M : ℝ) := (le_max_left _ _).trans_lt hM
    have hM2 : 5 - 4 * (f₀ : ℝ) < (M : ℝ) := (le_max_right _ _).trans_lt hM
    let k : ℕ := max N₀ (4 * M + 4)
    have hdense_k := hN₀ (2 * k + 1) (by omega) k k (by omega)
    rw [cast_triangle_card_eq (2 * k + 1)] at hdense_k
    have hkk_r : (g (k, k) : ℝ) ≥
        3 * (k : ℝ) ^ 2 + ((u : ℝ) + (v : ℝ) + 1) * (k : ℝ) + (f₀ : ℝ) := by
      have hkk := h2g k k
      have hkk_z : 2 * (g (k, k) : ℤ) ≥
          6 * (k : ℤ) ^ 2 + 2 * (u + v + 1) * (k : ℤ) + 2 * (f₀ : ℤ) := by
        nlinarith [sq_nonneg (k : ℤ), hBge2, hkk]
      have hkk_real : (2 * (g (k, k) : ℤ) : ℝ) ≥
          ((6 * (k : ℤ) ^ 2 + 2 * (u + v + 1) * (k : ℤ) + 2 * (f₀ : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hkk_z
      push_cast at hkk_real; linarith
    have h_upper : (1 + 1 / 4) * (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 1) / 2) =
        (5 / 2 : ℝ) * (k : ℝ) ^ 2 + (15 / 4 : ℝ) * (k : ℝ) + 5 / 4 := by push_cast; ring
    rw [h_upper] at hdense_k
    have hk_ge_M : 4 * (M : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast le_max_right N₀ (4 * M + 4)
    have hquad_le : (2 : ℝ) * (k : ℝ) ^ 2 ≤
        (15 - 4 * (u : ℝ) - 4 * (v : ℝ) - 4) * (k : ℝ) + (5 - 4 * (f₀ : ℝ)) := by linarith
    nlinarith [hquad_le, hM1, hM2, hk_ge_M, show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hBeq : B = 1 := by omega
  rw [hB, hBeq]; norm_num

/-- Ordered branch (`u < v`) of the linear/constant-term determination after `a = c = 1 / 2`,
`b = 1`. -/
private lemma quad_ordered_branch {d e f : ℝ} {g : ℕ × ℕ ≃ ℕ}
    (hpoly : IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) d e f g)
    (u v : ℤ) (f₀ : ℕ) (hd : d = (u : ℝ) + 1 / 2) (he : e = (v : ℝ) + 1 / 2)
    (hf : f = (f₀ : ℝ)) (huv : u < v) :
    d = 1 / 2 ∧ e = 3 / 2 ∧ f = 0 ∧ g = Nat.cantorEquiv := by
  have h2g : ∀ x y : ℕ, 2 * (g (x, y) : ℤ) =
      ((x : ℤ) + y) * ((x : ℤ) + y + 1) + 2 * u * (x : ℤ) + 2 * v * (y : ℤ) + 2 * (f₀ : ℤ) := by
    intro x y
    have hg := hpoly x y; rw [hd, he, hf] at hg
    have hreal : (2 * (g (x, y) : ℤ) : ℝ) =
        ((((x : ℤ) + y) * ((x : ℤ) + y + 1) + 2 * u * (x : ℤ) + 2 * v * (y : ℤ) +
          2 * (f₀ : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  -- Step 1: injectivity prevents `u < 0` via the collision `g (-2 * u - 1, 0) = g (0, 0)`.
  have hu_nn : 0 ≤ u := by
    by_contra hu_neg
    let s : ℕ := (-2 * u - 1).toNat
    have hs_eq : (s : ℤ) = -2 * u - 1 := Int.toNat_of_nonneg (by omega)
    have hcollide : 2 * (g (s, 0) : ℤ) = 2 * (g (0, 0) : ℤ) := by
      rw [h2g s 0, h2g 0 0]; push_cast; rw [hs_eq]; ring
    have hs0 : s = 0 := congrArg Prod.fst (g.injective (by exact_mod_cast (by omega :
      (g (s, 0) : ℤ) = (g (0, 0) : ℤ))))
    omega
  let u' : ℕ := u.toNat
  let v' : ℕ := v.toNat
  have hu'_eq : (u' : ℤ) = u := Int.toNat_of_nonneg hu_nn
  have hv'_eq : (v' : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hv'_pos : 1 ≤ v' := by omega
  have h2g_nat : ∀ x y : ℕ, 2 * g (x, y) =
      (x + y) * (x + y + 1) + 2 * u' * x + 2 * v' * y + 2 * f₀ := by
    intro x y; have hz := h2g x y; rw [← hu'_eq, ← hv'_eq] at hz; exact_mod_cast hz
  -- Step 2: surjectivity onto `0`, `1`, and `2` forces `f₀ = 0`, `u' = 0`, and `v' = 1`.
  have hf₀_zero : f₀ = 0 := by
    obtain ⟨⟨x₀, y₀⟩, h0⟩ := g.surjective 0
    have hval := h2g_nat x₀ y₀; rw [h0] at hval; omega
  have hu'_zero : u' = 0 := by
    obtain ⟨⟨x₁, y₁⟩, h1⟩ := g.surjective 1
    have hval := h2g_nat x₁ y₁; rw [h1, hf₀_zero] at hval
    by_cases hy : y₁ = 0
    · subst hy
      have hx : 1 ≤ x₁ := by
        by_contra hx0
        have hx_zero : x₁ = 0 := by omega
        subst hx_zero; simp at hval
      have hprod : 2 ≤ x₁ * (x₁ + 1) := by nlinarith
      have hux : 2 * u' ≤ 2 * u' * x₁ := by nlinarith
      linarith
    · have hy1 : 1 ≤ y₁ := by omega
      have hsum : 2 ≤ (x₁ + y₁) * (x₁ + y₁ + 1) := by nlinarith
      have hvy : 2 ≤ 2 * v' * y₁ := by nlinarith [hv'_pos]
      have hux : 0 ≤ 2 * u' * x₁ := Nat.zero_le _
      linarith
  have hv'_one : v' = 1 := by
    obtain ⟨⟨x₂, y₂⟩, h2⟩ := g.surjective 2
    have hval := h2g_nat x₂ y₂; rw [h2, hf₀_zero, hu'_zero] at hval
    by_cases hy : y₂ = 0
    · subst hy
      have hx_le : x₂ < 2 := by
        by_contra hx2
        have hprod : 6 ≤ x₂ * (x₂ + 1) := by nlinarith [show 2 ≤ x₂ by omega]
        linarith
      interval_cases x₂ <;> simp at hval
    · have hy1 : 1 ≤ y₂ := by omega
      have hsum : 2 ≤ (x₂ + y₂) * (x₂ + y₂ + 1) := by nlinarith
      have hvy : 2 * v' ≤ 2 * v' * y₂ := by nlinarith
      linarith
  have hd_eq : d = 1 / 2 := by rw [hd, show u = 0 by omega]; norm_num
  have he_eq : e = 3 / 2 := by rw [he, show v = 1 by omega]; norm_num
  have hf_eq : f = 0 := by rw [hf, hf₀_zero]; norm_num
  refine ⟨hd_eq, he_eq, hf_eq, ?_⟩
  ext ⟨x, y⟩
  have hgxy : 2 * g (x, y) = (x + y) * (x + y + 1) + 2 * y := by
    have h := h2g_nat x y; rw [hu'_zero, hv'_one, hf₀_zero] at h; omega
  have hcan : 2 * Nat.cantorPair x y = (x + y) * (x + y + 1) + 2 * y :=
    Nat.two_mul_cantorPair x y
  simp only [Nat.cantorEquiv_apply]
  omega

/-- **Fueter–Pólya degree-2 uniqueness theorem (real coefficients, asymptotic density 1)**:
any bijection `g : ℕ × ℕ ≃ ℕ` represented on `ℕ × ℕ` by a real quadratic polynomial
`a x² + b x y + c y² + d x + e y + f` (with zero sign hypotheses on the coefficients) and
satisfying asymptotic initial-triangle density `1` (`IsTriangleDenseOne g`) must be either
`Nat.cantorEquiv` or `(Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv`. -/
theorem fueterPolya_quadraticPairing_uniqueness
    {a b c d e f : ℝ} (g : ℕ × ℕ ≃ ℕ)
    (hpoly : IsQuadraticRealPolyOnNat a b c d e f g)
    (hdense : IsTriangleDenseOne g) :
    (a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 1 / 2 ∧ e = 3 / 2 ∧ f = 0 ∧
        g = Nat.cantorEquiv) ∨
      (a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 3 / 2 ∧ e = 1 / 2 ∧ f = 0 ∧
        g = (Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv) := by
  obtain ⟨ha, hc⟩ := quad_a_c_eq_half g.injective hpoly hdense
  subst ha; subst hc
  have hb := quad_b_eq_one g.injective hpoly hdense
  subst hb
  obtain ⟨hf, _, _, _, hu, hv⟩ := quad_coeff_integrality hpoly
  let u : ℤ := ((g (1, 0) : ℤ) - (g (0, 0) : ℤ)) - 1
  let v : ℤ := ((g (0, 1) : ℤ) - (g (0, 0) : ℤ)) - 1
  let f₀ : ℕ := g (0, 0)
  have hd_eq : d = (u : ℝ) + 1 / 2 := by
    push_cast at hu; dsimp [u]; push_cast; linarith
  have he_eq : e = (v : ℝ) + 1 / 2 := by
    push_cast at hv; dsimp [v]; push_cast; linarith
  have huv_ne : u ≠ v := by
    intro huv
    have h10 := hpoly 1 0
    have h01 := hpoly 0 1
    rw [hd_eq, he_eq, hf, huv] at h10
    rw [hd_eq, he_eq, hf] at h01
    have hreal : (g (1, 0) : ℝ) = (g (0, 1) : ℝ) := by linarith
    exact absurd (g.injective (by exact_mod_cast hreal)) (by decide)
  rcases lt_or_gt_of_ne huv_ne with huv | hvu
  · obtain ⟨hd', he', hf', hg'⟩ := quad_ordered_branch hpoly u v f₀ hd_eq he_eq hf huv
    exact Or.inl ⟨rfl, rfl, rfl, hd', he', hf', hg'⟩
  · let g' : ℕ × ℕ ≃ ℕ := (Equiv.prodComm ℕ ℕ).trans g
    have hpoly' : IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) e d f g' := by
      simpa [g', Function.comp_def] using isQuadraticRealPolyOnNat_comp_swap hpoly
    obtain ⟨he', hd', hf', hg'⟩ := quad_ordered_branch hpoly' v u f₀ he_eq hd_eq hf hvu
    refine Or.inr ⟨rfl, rfl, rfl, hd', he', hf', ?_⟩
    ext ⟨x, y⟩
    simpa [g'] using congrArg (fun h : ℕ × ℕ ≃ ℕ ↦ h (y, x)) hg'

/-- Negative witness 1: Szudzik's pairing `Nat.pairEquiv` is NOT represented by any real quadratic
polynomial on `ℕ × ℕ` (second differences along `x` at `y = 0` and `y = 3` are `2 ≠ 0`). -/
theorem szudzikEquiv_not_isQuadraticRealPolyOnNat :
    ¬ ∃ a b c d e f : ℝ, IsQuadraticRealPolyOnNat a b c d e f Nat.pairEquiv := by
  rintro ⟨a, b, c, d, e, f, hpoly⟩
  have h00 := hpoly 0 0; have h10 := hpoly 1 0; have h20 := hpoly 2 0
  have h03 := hpoly 0 3; have h13 := hpoly 1 3; have h23 := hpoly 2 3
  rw [show Nat.pairEquiv (0, 0) = 0 by decide] at h00
  rw [show Nat.pairEquiv (1, 0) = 2 by decide] at h10
  rw [show Nat.pairEquiv (2, 0) = 6 by decide] at h20
  rw [show Nat.pairEquiv (0, 3) = 9 by decide] at h03
  rw [show Nat.pairEquiv (1, 3) = 10 by decide] at h13
  rw [show Nat.pairEquiv (2, 3) = 11 by decide] at h23
  push_cast at h00 h10 h20 h03 h13 h23
  linarith

/-- Negative witness 2a: Szudzik's pairing `Nat.pairEquiv` does NOT have initial-triangle
density `1` (its asymptotic triangle density is `1 / 2` because `pair (N - 1) 0 ≥ (N - 1)²`). -/
theorem szudzikEquiv_not_isTriangleDenseOne :
    ¬ IsTriangleDenseOne Nat.pairEquiv := by
  intro hdense
  obtain ⟨N₀, hN₀⟩ := hdense (1 / 4) (by norm_num)
  let N : ℕ := max N₀ 20
  have hbound := hN₀ N (le_max_left _ _) (N - 1) 0 (by omega)
  rw [cast_triangle_card_eq N] at hbound
  have hp : Nat.pairEquiv (N - 1, 0) = (N - 1) ^ 2 + (N - 1) := by
    simp only [Nat.pairEquiv_apply, Function.uncurry_apply_pair]
    rw [szudzikPair_ge (Nat.zero_le _)]
    ring
  rw [hp] at hbound
  have hcast : (((N - 1) ^ 2 + (N - 1) : ℕ) : ℝ) = ((N : ℝ) - 1) ^ 2 + ((N : ℝ) - 1) := by
    have h1 : 1 ≤ N := by omega
    zify [h1]
  rw [hcast] at hbound
  have hN_r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 20
  nlinarith [hN_r]

/-- Negative witness 2b: the shifted Cantor map `(x, y) ↦ cantorPair x y + 1` is quadratic,
injective, and triangle-dense-1, yet NOT surjective onto `ℕ` (omitting `0`). -/
theorem cantorPair_add_one_quadratic_inj_dense_not_surj :
    IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) 1
        (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) ∧
      Injective (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) ∧
      IsTriangleDenseOne (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) ∧
      ¬ Surjective (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    have h := cantorPair_isQuadraticRealPolyOnNat x y
    simp only [Nat.cantorEquiv_apply] at h
    push_cast
    linarith
  · intro p₁ p₂ h
    have h' := Nat.cantorPair_eq_cantorPair.mp (Nat.succ.inj h)
    exact Prod.ext h'.1 h'.2
  · intro ε hε
    refine ⟨0, fun N _ x y hxy ↦ ?_⟩
    have hle : ((Nat.cantorPair x y + 1 : ℕ) : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast cantorPair_triangle_lt hxy
    have hnn : (0 : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [hnn]
  · intro hsurj
    obtain ⟨p, hp⟩ := hsurj 0
    dsimp at hp
    omega

-- Joint non-vacuity and sharpness sanity check combining positive witnesses for `Nat.cantorEquiv`
-- and `(Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv` with negative counterexamples.
example :
    (∀ {a b c d e f : ℝ} (g : ℕ × ℕ ≃ ℕ),
        IsQuadraticRealPolyOnNat a b c d e f g → IsTriangleDenseOne g →
          (a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 1 / 2 ∧ e = 3 / 2 ∧ f = 0 ∧
            g = Nat.cantorEquiv) ∨
          (a = 1 / 2 ∧ b = 1 ∧ c = 1 / 2 ∧ d = 3 / 2 ∧ e = 1 / 2 ∧ f = 0 ∧
            g = (Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv)) ∧
      (IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) 0 Nat.cantorEquiv ∧
        IsTriangleDenseOne Nat.cantorEquiv) ∧
      (IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) (3 / 2) (1 / 2) 0
          ((Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv) ∧
        IsTriangleDenseOne ((Equiv.prodComm ℕ ℕ).trans Nat.cantorEquiv)) ∧
      (¬ ∃ a b c d e f : ℝ, IsQuadraticRealPolyOnNat a b c d e f Nat.pairEquiv) ∧
      (IsQuadraticRealPolyOnNat (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) 1
          (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) ∧
        Injective (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) ∧
        IsTriangleDenseOne (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1) ∧
        ¬ Surjective (fun p : ℕ × ℕ ↦ Nat.cantorPair p.1 p.2 + 1)) :=
  ⟨fun g hp hd ↦ fueterPolya_quadraticPairing_uniqueness g hp hd,
    ⟨cantorPair_isQuadraticRealPolyOnNat, cantorPair_isTriangleDenseOne⟩,
    ⟨cantorPair_swap_isQuadraticRealPolyOnNat, cantorPair_swap_isTriangleDenseOne⟩,
    szudzikEquiv_not_isQuadraticRealPolyOnNat,
    cantorPair_add_one_quadratic_inj_dense_not_surj⟩

end PaperLib.Data.Countable

end
