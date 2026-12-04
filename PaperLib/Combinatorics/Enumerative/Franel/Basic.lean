module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Enumerative.Franel.Binomial

/-!
# Franel Numbers, Three-Term Recurrences, and Strehl--Gould--Domb Identities

This module develops the arithmetic, creative-telescoping recurrences, and summation identities
for central-row binomial power sums (`PaperLib.Nat.centralBinomSqSum`, `PaperLib.Nat.franelNumber`,
`PaperLib.Nat.fourthFranelNumber`) and the Domb numbers (`PaperLib.Nat.dombNumber`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Central-row power sums and Domb numbers**: defines $\beta_n = \sum_{k=0}^n \binom{n}{k}^2$,
   $f_n = \sum_{k=0}^n \binom{n}{k}^3$, $\varphi_n = \sum_{k=0}^n \binom{n}{k}^4$, and
   $D_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{k} \binom{2(n - k)}{n - k}$, with `@[simp]`
   boundary evaluations and closed form / recurrence for $\beta_n$.
2. **Franel's 1894 and 1895 three-term recurrences**: proves
   $(n + 1)^2 f_{n + 1} = (7n^2 + 7n + 2) f_n + 8n^2 f_{n - 1}$ and
   $(n + 1)^3 \varphi_{n + 1} = 2(2n + 1)(3n^2 + 3n + 1) \varphi_n
   + 4n(4n - 1)(4n + 1) \varphi_{n - 1}$ via explicit integer-cleared polynomial creative
   telescoping certificates (`PaperLib.Nat.franelCertInt`, `PaperLib.Nat.fourthFranelCertInt`).
3. **MacMahon, Strehl, Gould, and Domb identities**: proves MacMahon's bivariate identity
   `PaperLib.Nat.sum_range_choose_cube_mul_pow` (and $x = y = 1$ corollary
   `PaperLib.Nat.franelNumber_eq_macmahon`), Strehl's first identity
   `PaperLib.Nat.franelNumber_eq_strehl`, Gould's identity `PaperLib.Nat.franelNumber_eq_gould`,
   the fourth-power Strehl identity `PaperLib.Nat.fourthFranelNumber_eq_strehl`, the
   two-parameter $(m, n)$ generalization `PaperLib.Nat.sum_range_min_fourth_franel_gen`, and
   Domb's alternating identity `PaperLib.Nat.dombNumber_cast_eq_alt_sum`.

## Main definitions

- `PaperLib.Nat.centralBinomSqSum`: squared-binomial row sum $\beta_n$.
- `PaperLib.Nat.franelNumber`: cubic Franel number $f_n$.
- `PaperLib.Nat.fourthFranelNumber`: fourth Franel number $\varphi_n$.
- `PaperLib.Nat.dombNumber`: Domb number $D_n$.
- `PaperLib.Nat.franelCertPoly`, `PaperLib.Nat.franelCertInt`: polynomial and integer-cleared WZ
  certificates for Franel's 1894 recurrence.
- `PaperLib.Nat.fourthFranelCertPoly`, `PaperLib.Nat.fourthFranelCertInt`: polynomial and
  integer-cleared WZ certificates for Franel's 1895 recurrence.

## Main results

- `PaperLib.Nat.centralBinomSqSum_def`, `PaperLib.Nat.centralBinomSqSum_zero`,
  `PaperLib.Nat.centralBinomSqSum_one`, `PaperLib.Nat.centralBinomSqSum_eq_centralBinom`,
  `PaperLib.Nat.succ_mul_centralBinomSqSum_succ`, `PaperLib.Nat.mul_centralBinomSqSum_eq`.
- `PaperLib.Nat.franelNumber_def`, `PaperLib.Nat.franelNumber_zero`,
  `PaperLib.Nat.franelNumber_one`, `PaperLib.Nat.franelCertInt_def`,
  `PaperLib.Nat.franelCertInt_telescope`, `PaperLib.Nat.franelNumber_recurrence`.
- `PaperLib.Nat.sum_range_choose_cube_mul_pow`, `PaperLib.Nat.franelNumber_eq_macmahon`,
  `PaperLib.Nat.franelNumber_eq_strehl`, `PaperLib.Nat.franelNumber_eq_gould`.
- `PaperLib.Nat.fourthFranelNumber_def`, `PaperLib.Nat.fourthFranelNumber_zero`,
  `PaperLib.Nat.fourthFranelNumber_one`, `PaperLib.Nat.fourthFranelCertInt_def`,
  `PaperLib.Nat.fourthFranelCertInt_telescope`, `PaperLib.Nat.fourthFranelNumber_recurrence`,
  `PaperLib.Nat.fourthFranelNumber_eq_strehl`, `PaperLib.Nat.sum_range_min_fourth_franel_gen`.
- `PaperLib.Nat.dombNumber_def`, `PaperLib.Nat.dombNumber_zero`, `PaperLib.Nat.dombNumber_one`,
  `PaperLib.Nat.dombNumber_intCast_eq_alt_sum`, `PaperLib.Nat.dombNumber_cast_eq_alt_sum`.

## References

* V. Strehl, *Binomial identities — combinatorial and algorithmic aspects*, Discrete Math.
  **136** (1994), 309–346, doi:10.1016/0012-365x(94)00118-3.
* D. Zeilberger, *The method of creative telescoping*, J. Symbolic Comput. **11** (1991),
  no. 3, 195–204, doi:10.1016/s0747-7171(08)80044-2.
* T. W. Cusick, *Recurrences for sums of powers of binomial coefficients*, J. Combin. Theory
  Ser. A **52** (1989), no. 1, 77–83, doi:10.1016/0097-3165(89)90063-0.
* M. A. Perlstadt, *Some recurrences for sums of powers of binomial coefficients*, J. Number
  Theory **27** (1987), no. 3, 304–309, doi:10.1016/0022-314x(87)90069-2.
* N. Calkin, *Factors of sums of powers of binomial coefficients*, Acta Arith. **86** (1998),
  no. 1, 17–26, doi:10.4064/aa-86-1-17-26.
* M. Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer, 1997,
  doi:10.1007/978-3-642-59101-3.
* J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers*, World
  Scientific, 2015, doi:10.1142/9821.
-/

public section

open Finset

namespace PaperLib.Nat

/-! ### 1. Central-Row Power Sums and Domb Numbers -/

/-- Squared-binomial row sum $\beta_n = \sum_{k=0}^n \binom{n}{k}^2$. -/
@[expose] def centralBinomSqSum (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ 2

/-- Definitional unfolding of `PaperLib.Nat.centralBinomSqSum`. -/
theorem centralBinomSqSum_def (n : ℕ) :
    centralBinomSqSum n = ∑ k ∈ range (n + 1), n.choose k ^ 2 := rfl

/-- Evaluation $\beta_0 = 1$. -/
@[simp, grind =]
theorem centralBinomSqSum_zero : centralBinomSqSum 0 = 1 := by
  decide

/-- Evaluation $\beta_1 = 2$. -/
@[simp, grind =]
theorem centralBinomSqSum_one : centralBinomSqSum 1 = 2 := by
  decide

/-- Cubic Franel number $f_n = \sum_{k=0}^n \binom{n}{k}^3$ (Franel, 1894). -/
@[expose] def franelNumber (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ 3

/-- Definitional unfolding of `PaperLib.Nat.franelNumber`. -/
theorem franelNumber_def (n : ℕ) :
    franelNumber n = ∑ k ∈ range (n + 1), n.choose k ^ 3 := rfl

/-- Evaluation $f_0 = 1$. -/
@[simp, grind =]
theorem franelNumber_zero : franelNumber 0 = 1 := by
  decide

/-- Evaluation $f_1 = 2$. -/
@[simp, grind =]
theorem franelNumber_one : franelNumber 1 = 2 := by
  decide

/-- Fourth Franel number $\varphi_n = \sum_{k=0}^n \binom{n}{k}^4$ (Franel, 1895). -/
@[expose] def fourthFranelNumber (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ 4

/-- Definitional unfolding of `PaperLib.Nat.fourthFranelNumber`. -/
theorem fourthFranelNumber_def (n : ℕ) :
    fourthFranelNumber n = ∑ k ∈ range (n + 1), n.choose k ^ 4 := rfl

/-- Evaluation $\varphi_0 = 1$. -/
@[simp, grind =]
theorem fourthFranelNumber_zero : fourthFranelNumber 0 = 1 := by
  decide

/-- Evaluation $\varphi_1 = 2$. -/
@[simp, grind =]
theorem fourthFranelNumber_one : fourthFranelNumber 1 = 2 := by
  decide

/-- Domb number $D_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{k} \binom{2(n - k)}{n - k}$. -/
@[expose] def dombNumber (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k)

/-- Definitional unfolding of `PaperLib.Nat.dombNumber`. -/
theorem dombNumber_def (n : ℕ) :
    dombNumber n =
      ∑ k ∈ range (n + 1),
        n.choose k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) := rfl

/-- Evaluation $D_0 = 1$. -/
@[simp, grind =]
theorem dombNumber_zero : dombNumber 0 = 1 := by
  decide

/-- Evaluation $D_1 = 4$. -/
@[simp, grind =]
theorem dombNumber_one : dombNumber 1 = 4 := by
  decide

/-- Vandermonde evaluation $\beta_n = \binom{2n}{n}$. -/
theorem centralBinomSqSum_eq_centralBinom (n : ℕ) :
    centralBinomSqSum n = (2 * n).choose n := by
  rw [centralBinomSqSum_def, two_mul, _root_.Nat.add_choose_eq n n n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ n.choose a * n.choose b)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← _root_.Nat.choose_symm hkn, sq]

/-- Step-up recurrence $(n + 1)\beta_{n + 1} = 2(2n + 1)\beta_n$ for all $n \in \mathbb{N}$. -/
theorem succ_mul_centralBinomSqSum_succ (n : ℕ) :
    (n + 1) * centralBinomSqSum (n + 1) = 2 * (2 * n + 1) * centralBinomSqSum n := by
  rw [centralBinomSqSum_eq_centralBinom, centralBinomSqSum_eq_centralBinom]
  simpa [_root_.Nat.centralBinom_eq_two_mul_choose] using _root_.Nat.succ_mul_centralBinom_succ n

/-- First-order recurrence $n \beta_n = 2(2n - 1)\beta_{n - 1}$ for $n \ge 1$. -/
theorem mul_centralBinomSqSum_eq {n : ℕ} (hn : 1 ≤ n) :
    n * centralBinomSqSum n = 2 * (2 * n - 1) * centralBinomSqSum (n - 1) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using succ_mul_centralBinomSqSum_succ m

/-! ### 2. Creative Telescoping Helpers and Franel's 1894 Recurrence -/

private lemma succ_mul_succ_choose (n m : ℕ) :
    (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
  rcases le_or_gt m n with hmn | hnm
  · rw [_root_.Nat.choose_succ_succ, mul_add, mul_comm (m + 1) (n.choose (m + 1)),
      _root_.Nat.choose_succ_right_eq, mul_comm (n.choose m) (n - m), ← add_mul,
      show m + 1 + (n - m) = n + 1 by omega]
  · simp [_root_.Nat.choose_eq_zero_of_lt hnm,
      _root_.Nat.choose_eq_zero_of_lt (_root_.Nat.succ_lt_succ hnm)]

private lemma cast_succ_mul_succ_choose_eq (n m : ℕ) :
    ((m + 1 : ℕ) : ℤ) * ((n + 1).choose (m + 1) : ℤ) =
      ((n + 1 : ℕ) : ℤ) * (n.choose m : ℤ) := by
  exact_mod_cast succ_mul_succ_choose n m

private lemma cast_succ_mul_choose_eq_int (n m : ℕ) :
    ((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ) =
      ((n : ℤ) - (m : ℤ)) * (n.choose m : ℤ) := by
  rcases le_or_gt (m + 1) n with hmn | hnm
  · have hnat := _root_.Nat.choose_succ_right_eq n m
    have hcast : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := by omega
    calc
      ((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ)
        = ((n.choose (m + 1) * (m + 1) : ℕ) : ℤ) := by push_cast; ring
      _ = ((n.choose m * (n - m) : ℕ) : ℤ) := by rw [hnat]
      _ = ((n : ℤ) - (m : ℤ)) * (n.choose m : ℤ) := by
          rw [_root_.Nat.cast_mul, hcast, mul_comm]
  · have hvan : n.choose (m + 1) = 0 := _root_.Nat.choose_eq_zero_of_lt hnm
    rcases eq_or_lt_of_le (_root_.Nat.lt_succ_iff.mp hnm) with rfl | hlt
    · simp
    · simp [hvan, _root_.Nat.choose_eq_zero_of_lt hlt]

private lemma cast_mul_succ_mul_pred_choose_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℤ) * ((m + 1 : ℕ) : ℤ) * ((n - 1).choose (m + 1) : ℤ) =
      ((n : ℤ) - (m : ℤ)) * ((n : ℤ) - (m : ℤ) - 1) * (n.choose m : ℤ) := by
  obtain ⟨d, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  simp only [_root_.Nat.add_sub_cancel]
  rw [mul_assoc, cast_succ_mul_choose_eq_int d m]
  rcases le_or_gt m d with hmd | hdm
  · have hsub : d + 1 - m = (d - m) + 1 := by omega
    have h1 : (d + 1) * d.choose m = (d + 1 - m) * (d + 1).choose m := by
      have hsym1 : d.choose m = d.choose (d - m) := (_root_.Nat.choose_symm hmd).symm
      have hsym2 : (d + 1).choose m = (d + 1).choose ((d - m) + 1) := by
        rw [← hsub, (_root_.Nat.choose_symm (by omega : m ≤ d + 1)).symm]
      rw [hsym1, hsym2, hsub]
      exact (succ_mul_succ_choose d (d - m)).symm
    have h1z : ((d + 1 : ℕ) : ℤ) * (d.choose m : ℤ) =
        (((d + 1 : ℕ) : ℤ) - (m : ℤ)) * ((d + 1).choose m : ℤ) := by
      have hc := congrArg (_root_.Nat.cast : ℕ → ℤ) h1
      simpa [_root_.Nat.cast_mul,
        show ((d + 1 - m : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) - (m : ℤ) by omega] using hc
    calc
      ((d + 1 : ℕ) : ℤ) * (((d : ℤ) - (m : ℤ)) * (d.choose m : ℤ))
        = ((d : ℤ) - (m : ℤ)) * (((d + 1 : ℕ) : ℤ) * (d.choose m : ℤ)) := by ring
      _ = ((d : ℤ) - (m : ℤ)) *
            ((((d + 1 : ℕ) : ℤ) - (m : ℤ)) * ((d + 1).choose m : ℤ)) := by rw [h1z]
      _ = (((d + 1 : ℕ) : ℤ) - (m : ℤ)) * (((d + 1 : ℕ) : ℤ) - (m : ℤ) - 1) *
            ((d + 1).choose m : ℤ) := by push_cast; ring
  · rcases eq_or_lt_of_le (_root_.Nat.succ_le_of_lt hdm) with rfl | hgt
    · simp
    · have hvan1 : d.choose m = 0 := _root_.Nat.choose_eq_zero_of_lt hdm
      have hvan2 : (d + 1).choose m = 0 := _root_.Nat.choose_eq_zero_of_lt hgt
      simp [hvan1, hvan2]

private lemma sum_range_sub_telescope {G : ℕ → ℤ} (N : ℕ) :
    ∑ k ∈ range N, (G (k + 1) - G k) = G N - G 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; ring

/-- Polynomial factor $P_f(n, k)$ for Franel's 1894 creative-telescoping certificate. -/
@[expose] def franelCertPoly (n k : ℤ) : ℤ :=
  4 * k ^ 3 - (18 * n + 12) * k ^ 2 + (27 * n ^ 2 + 39 * n + 12) * k -
    (14 * n ^ 3 + 32 * n ^ 2 + 22 * n + 4)

private lemma franelCertPoly_eq_neg_u (n k : ℤ) :
    franelCertPoly n k =
      -(n * (n + 1) ^ 2 + 3 * n * (n + 1) * (n + 1 - k) +
        6 * n * (n + 1 - k) ^ 2 + 4 * (n + 1 - k) ^ 3) := by
  unfold franelCertPoly
  ring

/-- Integer-cleared WZ/creative-telescoping certificate $G_f^{\mathbb{Z}}(n, k)$ for $f_n$:
equals `0` at $k = 0$ and $P_f(n, k)\binom{n}{k - 1}^3$ for $k \ge 1$. -/
@[expose] def franelCertInt (n k : ℕ) : ℤ :=
  if k = 0 then 0 else franelCertPoly (n : ℤ) (k : ℤ) * (n.choose (k - 1) : ℤ) ^ 3

/-- Definitional unfolding of `PaperLib.Nat.franelCertInt`. -/
theorem franelCertInt_def (n k : ℕ) :
    franelCertInt n k =
      if k = 0 then 0 else franelCertPoly (n : ℤ) (k : ℤ) * (n.choose (k - 1) : ℤ) ^ 3 := rfl

/-- Pointwise integer-cleared creative-telescoping relation for Franel's 1894 recurrence. -/
theorem franelCertInt_telescope {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℤ) *
        (((n + 1 : ℕ) : ℤ) ^ 2 * ((n + 1).choose k : ℤ) ^ 3 -
          (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * (n.choose k : ℤ) ^ 3 -
          8 * (n : ℤ) ^ 2 * ((n - 1).choose k : ℤ) ^ 3) =
      franelCertInt n (k + 1) - franelCertInt n k := by
  cases k with
  | zero =>
    simp only [franelCertInt_def, ↓reduceIte, _root_.Nat.add_eq_zero_iff, one_ne_zero, and_false,
      _root_.Nat.add_sub_cancel, _root_.Nat.choose_zero_right, _root_.Nat.cast_one, one_pow,
      mul_one, sub_zero]
    rw [franelCertPoly_eq_neg_u]
    push_cast
    ring
  | succ m =>
    have hk_ne : (((m + 1 : ℕ) : ℤ) ^ 3) ≠ 0 := pow_ne_zero 3 (by positivity)
    apply mul_left_cancel₀ hk_ne
    simp only [franelCertInt_def, _root_.Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      _root_.Nat.add_sub_cancel]
    have h1 := cast_succ_mul_succ_choose_eq n m
    have h2 := cast_succ_mul_choose_eq_int n m
    have h3 := cast_mul_succ_mul_pred_choose_eq hn m
    have hlhs :
        ((m + 1 : ℕ) : ℤ) ^ 3 *
            ((n : ℤ) *
              (((n + 1 : ℕ) : ℤ) ^ 2 * ((n + 1).choose (m + 1) : ℤ) ^ 3 -
                (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * (n.choose (m + 1) : ℤ) ^ 3 -
                8 * (n : ℤ) ^ 2 * ((n - 1).choose (m + 1) : ℤ) ^ 3)) =
          ((n : ℤ) * ((n + 1 : ℕ) : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) *
              ((n + 1).choose (m + 1) : ℤ)) ^ 3 -
            (n : ℤ) * (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) *
              (((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ)) ^ 3 -
            8 * ((n : ℤ) * ((m + 1 : ℕ) : ℤ) * ((n - 1).choose (m + 1) : ℤ)) ^ 3) := by
      ring
    have hrhs :
        ((m + 1 : ℕ) : ℤ) ^ 3 *
            (franelCertPoly (n : ℤ) ((m + 1 + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ) ^ 3 -
              franelCertPoly (n : ℤ) ((m + 1 : ℕ) : ℤ) * (n.choose m : ℤ) ^ 3) =
          franelCertPoly (n : ℤ) ((m + 1 + 1 : ℕ) : ℤ) *
              (((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ)) ^ 3 -
            ((m + 1 : ℕ) : ℤ) ^ 3 * franelCertPoly (n : ℤ) ((m + 1 : ℕ) : ℤ) *
              (n.choose m : ℤ) ^ 3 := by
      ring
    rw [hlhs, hrhs, h1, h2, h3, franelCertPoly_eq_neg_u, franelCertPoly_eq_neg_u]
    push_cast
    ring

/-- **Franel's 1894 three-term recurrence** for $f_n = \sum_{k=0}^n \binom{n}{k}^3$:
for all $n \in \mathbb{N}$,
$$(n + 1)^2 f_{n + 1} = (7n^2 + 7n + 2) f_n + 8n^2 f_{n - 1}.$$ -/
theorem franelNumber_recurrence (n : ℕ) :
    (n + 1) ^ 2 * franelNumber (n + 1) =
      (7 * n ^ 2 + 7 * n + 2) * franelNumber n + 8 * n ^ 2 * franelNumber (n - 1) := by
  rcases eq_zero_or_pos n with rfl | hn
  · decide
  · have hn_le : 1 ≤ n := hn
    have hsum :
        ∑ k ∈ range (n + 2),
            (n : ℤ) *
              (((n + 1 : ℕ) : ℤ) ^ 2 * ((n + 1).choose k : ℤ) ^ 3 -
                (7 * (n : ℤ) ^ 2 + 7 * (n : ℤ) + 2) * (n.choose k : ℤ) ^ 3 -
                8 * (n : ℤ) ^ 2 * ((n - 1).choose k : ℤ) ^ 3) = 0 := by
      calc
        ∑ k ∈ range (n + 2), _
          = ∑ k ∈ range (n + 2), (franelCertInt n (k + 1) - franelCertInt n k) :=
            sum_congr rfl fun k _ ↦ franelCertInt_telescope hn_le k
        _ = franelCertInt n (n + 2) - franelCertInt n 0 := sum_range_sub_telescope (n + 2)
        _ = 0 := by simp [franelCertInt_def]
    rw [← mul_sum] at hsum
    have hinner := (_root_.mul_eq_zero.mp hsum).resolve_left (_root_.Nat.cast_ne_zero.mpr hn.ne')
    have hs1 :
        ∑ k ∈ range (n + 2), (n.choose k : ℤ) ^ 3 = (franelNumber n : ℤ) := by
      rw [sum_range_succ, _root_.Nat.choose_succ_self n, _root_.Nat.cast_zero,
        zero_pow three_ne_zero, add_zero, franelNumber_def]
      push_cast; rfl
    have hs2 :
        ∑ k ∈ range (n + 2), ((n - 1).choose k : ℤ) ^ 3 = (franelNumber (n - 1) : ℤ) := by
      have hsub : range (n - 1 + 1) ⊆ range (n + 2) := range_mono (by omega)
      rw [← sum_subset hsub]
      · rw [franelNumber_def]; push_cast; rfl
      · intro k _ hnot
        rw [mem_range] at hnot
        simp [_root_.Nat.choose_eq_zero_of_lt (by omega : n - 1 < k)]
    have hs0 :
        ∑ k ∈ range (n + 2), ((n + 1).choose k : ℤ) ^ 3 = (franelNumber (n + 1) : ℤ) := by
      rw [franelNumber_def]; push_cast; rfl
    simp only [sum_sub_distrib, ← mul_sum, hs0, hs1, hs2] at hinner
    have heq :
        (((n + 1) ^ 2 * franelNumber (n + 1) : ℕ) : ℤ) =
          (((7 * n ^ 2 + 7 * n + 2) * franelNumber n +
            8 * n ^ 2 * franelNumber (n - 1) : ℕ) : ℤ) := by
      push_cast at hinner ⊢
      linarith
    exact Int.ofNat.inj heq

/-! ### 3. MacMahon, Strehl, and Gould Identities for $f_n$ -/

private lemma macmahon_coeff_eq (n m : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ range (min m (n - m) + 1),
        n.choose k * (n - k).choose k * (n + k).choose k * (n - 2 * k).choose (m - k) =
      n.choose m ^ 3 := by
  have hsub : range (min m (n - m) + 1) ⊆ range (m + 1) := range_mono (by omega)
  have hvan : ∀ k ∈ range (m + 1), k ∉ range (min m (n - m) + 1) →
      n.choose k * (n - k).choose k * (n + k).choose k * (n - 2 * k).choose (m - k) = 0 := by
    intro k hk hnot
    rw [mem_range] at hk hnot
    rcases lt_or_ge (n - k) k with hlt | hge
    · simp [_root_.Nat.choose_eq_zero_of_lt hlt]
    · have hlt2 : n - 2 * k < m - k := by omega
      simp [_root_.Nat.choose_eq_zero_of_lt hlt2]
  rw [sum_subset hsub hvan]
  have hterm : ∀ k ∈ range (m + 1),
      n.choose k * (n - k).choose k * (n + k).choose k * (n - 2 * k).choose (m - k) =
        n.choose m * (m.choose k * (n - m).choose k * (n + k).choose n) := by
    intro k hk
    have hkm : k ≤ m := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases le_or_gt k (n - m) with hknm | hgt
    · have habs1 : (n - k).choose k * (n - 2 * k).choose (m - k) =
          (n - k).choose (m - k) * (n - m).choose k := by
        have h := _root_.Nat.choose_mul (n := n - k) hknm
        have hs1 : (n - k).choose (n - m) = (n - k).choose (m - k) := by
          rw [← _root_.Nat.choose_symm (by omega : n - m ≤ n - k)]
          congr 1; omega
        have hs2 : (n - k - k).choose (n - m - k) = (n - 2 * k).choose (m - k) := by
          rw [show n - k - k = n - 2 * k by omega,
            ← _root_.Nat.choose_symm (by omega : n - m - k ≤ n - 2 * k)]
          congr 1; omega
        rw [hs1, hs2] at h
        exact h.symm
      have habs2 : n.choose k * (n - k).choose (m - k) = n.choose m * m.choose k :=
        (_root_.Nat.choose_mul hkm).symm
      have hsym3 : (n + k).choose k = (n + k).choose n :=
        _root_.Nat.choose_symm_of_eq_add (_root_.Nat.add_comm n k)
      calc
        n.choose k * (n - k).choose k * (n + k).choose k * (n - 2 * k).choose (m - k)
          = n.choose k * ((n - k).choose k * (n - 2 * k).choose (m - k)) *
              (n + k).choose k := by ring
        _ = (n.choose k * (n - k).choose (m - k)) * (n - m).choose k *
              (n + k).choose n := by rw [habs1, hsym3]; ring
        _ = n.choose m * (m.choose k * (n - m).choose k * (n + k).choose n) := by
            rw [habs2]; ring
    · have hv1 : (n - m).choose k = 0 := _root_.Nat.choose_eq_zero_of_lt hgt
      rcases lt_or_ge (n - k) k with hlt | hge
      · simp [_root_.Nat.choose_eq_zero_of_lt hlt, hv1]
      · simp [_root_.Nat.choose_eq_zero_of_lt (by omega : n - 2 * k < m - k), hv1]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hrefl :
      ∑ k ∈ range (m + 1), m.choose k * (n - m).choose k * (n + k).choose n =
        ∑ j ∈ range (m + 1),
          m.choose j * (n - m).choose (m - j) * (n + m - j).choose (m + (n - m)) := by
    rw [← sum_range_reflect
      (fun k ↦ m.choose k * (n - m).choose k * (n + k).choose n) (m + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := _root_.Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega, _root_.Nat.choose_symm hjm,
      show n + (m - j) = n + m - j by omega, show m + (n - m) = n by omega]
  rw [hrefl, PaperLib.Nat.riordan_identity m (n - m) n, _root_.Nat.choose_symm hmn]
  ring

/-- **MacMahon's bivariate identity** (1905) in any commutative semiring:
$$\sum_{k=0}^n \binom{n}{k}^3 x^k y^{n - k}
  = \sum_{k=0}^{\lfloor n/2 \rfloor}
    \binom{n}{k}\binom{n - k}{k}\binom{n + k}{k} (xy)^k (x + y)^{n - 2k}.$$ -/
theorem sum_range_choose_cube_mul_pow {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) ^ 3 * x ^ k * y ^ (n - k) =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose k : R) * ((n - k).choose k : R) * ((n + k).choose k : R) *
          (x * y) ^ k * (x + y) ^ (n - 2 * k) := by
  symm
  have hexp : ∀ k ∈ range (n / 2 + 1),
      (n.choose k : R) * ((n - k).choose k : R) * ((n + k).choose k : R) *
          (x * y) ^ k * (x + y) ^ (n - 2 * k) =
        ∑ j ∈ range (n - 2 * k + 1),
          ((n.choose k * (n - k).choose k * (n + k).choose k *
            (n - 2 * k).choose j : ℕ) : R) * x ^ (k + j) * y ^ (n - (k + j)) := by
    intro k hk
    have hk2 : 2 * k ≤ n := by
      have := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
      omega
    rw [add_pow x y (n - 2 * k), mul_sum, mul_pow]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - 2 * k := _root_.Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hy : k + (n - 2 * k - j) = n - (k + j) := by omega
    push_cast
    calc
      (n.choose k : R) * ((n - k).choose k : R) * ((n + k).choose k : R) *
          (x ^ k * y ^ k) * (x ^ j * y ^ (n - 2 * k - j) * ((n - 2 * k).choose j : R))
        = (n.choose k : R) * ((n - k).choose k : R) * ((n + k).choose k : R) *
            ((n - 2 * k).choose j : R) * (x ^ k * x ^ j) *
            (y ^ k * y ^ (n - 2 * k - j)) := by ring
      _ = (n.choose k : R) * ((n - k).choose k : R) * ((n + k).choose k : R) *
            ((n - 2 * k).choose j : R) * x ^ (k + j) * y ^ (n - (k + j)) := by
          rw [← pow_add, ← pow_add, hy]
  let term : (Σ _ : ℕ, ℕ) → R := fun p ↦
    ((n.choose p.1 * (n - p.1).choose p.1 * (n + p.1).choose p.1 *
      (n - 2 * p.1).choose p.2 : ℕ) : R) * x ^ (p.1 + p.2) * y ^ (n - (p.1 + p.2))
  let term2 : (Σ _ : ℕ, ℕ) → R := fun q ↦
    ((n.choose q.2 * (n - q.2).choose q.2 * (n + q.2).choose q.2 *
      (n - 2 * q.2).choose (q.1 - q.2) : ℕ) : R) * x ^ q.1 * y ^ (n - q.1)
  rw [sum_congr rfl hexp,
    ← sum_sigma (range (n / 2 + 1)) (fun k ↦ range (n - 2 * k + 1)) term]
  have hbij :
      ∑ p ∈ (range (n / 2 + 1)).sigma (fun k ↦ range (n - 2 * k + 1)), term p =
        ∑ q ∈ (range (n + 1)).sigma (fun m ↦ range (min m (n - m) + 1)), term2 q := by
    refine sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, j⟩ hp
      simp only [mem_sigma, mem_range] at hp ⊢
      omega
    · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
      dsimp at heq
      rw [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Sigma.mk.inj_iff.mpr ⟨heq.2, heq_of_eq (by omega)⟩
    · rintro ⟨m, k⟩ hq
      simp only [mem_sigma, mem_range] at hq
      refine ⟨⟨k, m - k⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range]; omega
      · dsimp
        exact Sigma.mk.inj_iff.mpr ⟨by omega, heq_of_eq rfl⟩
    · rintro ⟨k, j⟩ _
      dsimp [term, term2]
      rw [_root_.Nat.add_sub_cancel_left]
  rw [hbij, sum_sigma (range (n + 1)) (fun m ↦ range (min m (n - m) + 1)) term2]
  dsimp [term2]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [← sum_mul, ← sum_mul, ← _root_.Nat.cast_sum, macmahon_coeff_eq n m hmn,
    _root_.Nat.cast_pow]

/-- Univariate specialization ($x = y = 1$) of MacMahon's identity:
$$f_n = \sum_{k=0}^{\lfloor n/2 \rfloor}
  \binom{n}{k}\binom{n - k}{k}\binom{n + k}{k} 2^{n - 2k}.$$ -/
theorem franelNumber_eq_macmahon (n : ℕ) :
    franelNumber n =
      ∑ k ∈ range (n / 2 + 1),
        n.choose k * (n - k).choose k * (n + k).choose k * 2 ^ (n - 2 * k) := by
  have h := sum_range_choose_cube_mul_pow (1 : ℕ) (1 : ℕ) n
  simpa [franelNumber_def, one_add_one_eq_two] using h

/-- **Strehl's first identity** (1993):
$$f_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{n}.$$ -/
theorem franelNumber_eq_strehl (n : ℕ) :
    franelNumber n = ∑ k ∈ range (n + 1), n.choose k ^ 2 * (2 * k).choose n := by
  symm
  have hexp : ∀ k ∈ range (n + 1),
      n.choose k ^ 2 * (2 * k).choose n =
        ∑ i ∈ range (n + 1), n.choose k * n.choose k * k.choose i * k.choose (n - i) := by
    intro k _
    have hv := _root_.Nat.add_choose_eq k k n
    rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ k.choose a * k.choose b)] at hv
    rw [hv, mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  rw [sum_congr rfl hexp, sum_comm, franelNumber_def]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub : Icc i n ⊆ range (n + 1) := fun k hk ↦
    mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hk).2 (_root_.Nat.lt_succ_self n))
  have hvan : ∀ k ∈ range (n + 1), k ∉ Icc i n →
      n.choose k * n.choose k * k.choose i * k.choose (n - i) = 0 := by
    intro k hk hnot
    rw [mem_range] at hk
    rw [mem_Icc, not_and_or] at hnot
    rcases hnot with hlt | hgt
    · simp [_root_.Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
    · omega
  rw [← sum_subset hsub hvan, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  have hreindex :
      ∑ j ∈ range (n + 1 - i),
          n.choose (i + j) * n.choose (i + j) * (i + j).choose i * (i + j).choose (n - i) =
        n.choose i ^ 2 * ∑ j ∈ range (n - i + 1), (n - i).choose j * i.choose ((n - i) - j) := by
    rw [show n + 1 - i = n - i + 1 by omega, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - i := _root_.Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 : n.choose (i + j) * (i + j).choose i = n.choose i * (n - i).choose j := by
      simpa [_root_.Nat.add_sub_cancel_left] using
        _root_.Nat.choose_mul (n := n) (_root_.Nat.le_add_right i j)
    have h2 : n.choose (i + j) * (i + j).choose (n - i) = n.choose i * i.choose ((n - i) - j) := by
      rcases le_or_gt (n - i) (i + j) with hle | hgt
      · have h := _root_.Nat.choose_mul (n := n) hle
        rw [_root_.Nat.choose_symm hin, show n - (n - i) = i by omega,
          ← _root_.Nat.choose_symm (by omega : i + j - (n - i) ≤ i),
          show i - (i + j - (n - i)) = (n - i) - j by omega] at h
        exact h
      · simp [_root_.Nat.choose_eq_zero_of_lt hgt,
          _root_.Nat.choose_eq_zero_of_lt (by omega : i < (n - i) - j)]
    calc
      n.choose (i + j) * n.choose (i + j) * (i + j).choose i * (i + j).choose (n - i)
        = (n.choose (i + j) * (i + j).choose i) *
            (n.choose (i + j) * (i + j).choose (n - i)) := by ring
      _ = (n.choose i * (n - i).choose j) * (n.choose i * i.choose ((n - i) - j)) := by rw [h1, h2]
      _ = n.choose i ^ 2 * ((n - i).choose j * i.choose ((n - i) - j)) := by ring
  rw [hreindex]
  have hv := _root_.Nat.add_choose_eq (n - i) i (n - i)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (n - i).choose a * i.choose b)] at hv
  rw [← hv, _root_.Nat.sub_add_cancel hin, _root_.Nat.choose_symm hin]
  ring

/-- **Gould's identity**:
$$f_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k}\binom{2k}{k}\binom{2n - 2k}{n - k}.$$ -/
theorem franelNumber_eq_gould (n : ℕ) :
    franelNumber n =
      ∑ k ∈ range (n / 2 + 1),
        n.choose (2 * k) * (2 * k).choose k * (2 * n - 2 * k).choose (n - k) := by
  rw [franelNumber_eq_strehl,
    ← sum_range_reflect (fun k ↦ n.choose k ^ 2 * (2 * k).choose n) (n + 1)]
  have hrefl :
      ∑ k ∈ range (n + 1), n.choose (n + 1 - 1 - k) ^ 2 * (2 * (n + 1 - 1 - k)).choose n =
        ∑ k ∈ range (n + 1), n.choose k ^ 2 * (2 * n - 2 * k).choose n := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, _root_.Nat.choose_symm hkn,
      show 2 * (n - k) = 2 * n - 2 * k by omega]
  rw [hrefl]
  have hsub : range (n / 2 + 1) ⊆ range (n + 1) := range_mono (by omega)
  have hvan : ∀ k ∈ range (n + 1), k ∉ range (n / 2 + 1) →
      n.choose k ^ 2 * (2 * n - 2 * k).choose n = 0 := by
    intro k hk hnot
    rw [mem_range] at hk hnot
    simp [_root_.Nat.choose_eq_zero_of_lt (by omega : 2 * n - 2 * k < n)]
  rw [← sum_subset hsub hvan]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by
    have := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
    omega
  have habs1 : n.choose (2 * k) * (2 * k).choose k = n.choose k * (n - k).choose k := by
    simpa [show 2 * k - k = k by omega] using
      _root_.Nat.choose_mul (n := n) (_root_.Nat.le_mul_of_pos_left k two_pos)
  have habs2 : (2 * n - 2 * k).choose (n - k) * (n - k).choose k =
      (2 * n - 2 * k).choose n * n.choose k := by
    have hsym1 : (n - k).choose k = (n - k).choose (n - 2 * k) := by
      rw [← _root_.Nat.choose_symm (by omega : k ≤ n - k)]
      congr 1; omega
    have h := _root_.Nat.choose_mul (n := 2 * n - 2 * k) (by omega : n - 2 * k ≤ n - k)
    rw [show 2 * n - 2 * k - (n - 2 * k) = n by omega,
      show n - k - (n - 2 * k) = k by omega,
      _root_.Nat.choose_symm_of_eq_add (show 2 * n - 2 * k = (n - 2 * k) + n by omega)] at h
    rw [hsym1, h]
  calc
    n.choose k ^ 2 * (2 * n - 2 * k).choose n
      = n.choose k * ((2 * n - 2 * k).choose n * n.choose k) := by ring
    _ = (n.choose k * (n - k).choose k) * (2 * n - 2 * k).choose (n - k) := by rw [← habs2]; ring
    _ = n.choose (2 * k) * (2 * k).choose k * (2 * n - 2 * k).choose (n - k) := by rw [← habs1]

/-! ### 4. Franel's 1895 Three-Term Recurrence and Strehl--Domb Identities -/

/-- Degree-$5$ polynomial factor $P_\varphi(n, k)$ for Franel's 1895 creative-telescoping
certificate. -/
@[expose] def fourthFranelCertPoly (n k : ℤ) : ℤ :=
  (16 * n + 4) * k ^ 5 - (104 * n ^ 2 + 90 * n + 16) * k ^ 4 +
    (276 * n ^ 3 + 416 * n ^ 2 + 184 * n + 24) * k ^ 3 -
    (374 * n ^ 4 + 818 * n ^ 3 + 600 * n ^ 2 + 172 * n + 16) * k ^ 2 +
    (260 * n ^ 5 + 756 * n ^ 4 + 796 * n ^ 3 + 368 * n ^ 2 + 72 * n + 4) * k -
    (75 * n ^ 6 + 275 * n ^ 5 + 385 * n ^ 4 + 255 * n ^ 3 + 80 * n ^ 2 + 10 * n)

private lemma fourthFranelCertPoly_eq_neg_u (n k : ℤ) :
    fourthFranelCertPoly n k =
      -(n ^ 3 * (n + 1) ^ 3 + 4 * n ^ 3 * (n + 1) ^ 2 * (n + 1 - k) +
        10 * n ^ 3 * (n + 1) * (n + 1 - k) ^ 2 + 20 * n ^ 3 * (n + 1 - k) ^ 3 +
        2 * (4 * n + 1) * (3 * n - 2) * (n + 1 - k) ^ 4 +
        4 * (4 * n + 1) * (n + 1 - k) ^ 5) := by
  unfold fourthFranelCertPoly
  ring

/-- Integer-cleared WZ/creative-telescoping certificate $G_\varphi^{\mathbb{Z}}(n, k)$ for
$\varphi_n$: equals `0` at $k = 0$ and $P_\varphi(n, k)\binom{n}{k - 1}^4$ for $k \ge 1$. -/
@[expose] def fourthFranelCertInt (n k : ℕ) : ℤ :=
  if k = 0 then 0 else fourthFranelCertPoly (n : ℤ) (k : ℤ) * (n.choose (k - 1) : ℤ) ^ 4

/-- Definitional unfolding of `PaperLib.Nat.fourthFranelCertInt`. -/
theorem fourthFranelCertInt_def (n k : ℕ) :
    fourthFranelCertInt n k =
      if k = 0 then 0
      else fourthFranelCertPoly (n : ℤ) (k : ℤ) * (n.choose (k - 1) : ℤ) ^ 4 := rfl

/-- Pointwise integer-cleared creative-telescoping relation for Franel's 1895 recurrence. -/
theorem fourthFranelCertInt_telescope {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℤ) ^ 3 *
        (((n + 1 : ℕ) : ℤ) ^ 3 * ((n + 1).choose k : ℤ) ^ 4 -
          2 * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) * (n.choose k : ℤ) ^ 4 -
          4 * (n : ℤ) * (4 * (n : ℤ) - 1) * (4 * (n : ℤ) + 1) * ((n - 1).choose k : ℤ) ^ 4) =
      fourthFranelCertInt n (k + 1) - fourthFranelCertInt n k := by
  cases k with
  | zero =>
    simp only [fourthFranelCertInt_def, ↓reduceIte, _root_.Nat.add_eq_zero_iff, one_ne_zero,
      and_false, _root_.Nat.add_sub_cancel, _root_.Nat.choose_zero_right, _root_.Nat.cast_one,
      one_pow, mul_one, sub_zero]
    rw [fourthFranelCertPoly_eq_neg_u]
    push_cast
    ring
  | succ m =>
    have hk_ne : (((m + 1 : ℕ) : ℤ) ^ 4) ≠ 0 := pow_ne_zero 4 (by positivity)
    apply mul_left_cancel₀ hk_ne
    simp only [fourthFranelCertInt_def, _root_.Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, _root_.Nat.add_sub_cancel]
    have h1 := cast_succ_mul_succ_choose_eq n m
    have h2 := cast_succ_mul_choose_eq_int n m
    have h3 := cast_mul_succ_mul_pred_choose_eq hn m
    have hlhs :
        ((m + 1 : ℕ) : ℤ) ^ 4 *
            ((n : ℤ) ^ 3 *
              (((n + 1 : ℕ) : ℤ) ^ 3 * ((n + 1).choose (m + 1) : ℤ) ^ 4 -
                2 * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) *
                  (n.choose (m + 1) : ℤ) ^ 4 -
                4 * (n : ℤ) * (4 * (n : ℤ) - 1) * (4 * (n : ℤ) + 1) *
                  ((n - 1).choose (m + 1) : ℤ) ^ 4)) =
          ((n : ℤ) ^ 3 * ((n + 1 : ℕ) : ℤ) ^ 3 *
              (((m + 1 : ℕ) : ℤ) * ((n + 1).choose (m + 1) : ℤ)) ^ 4 -
            2 * (n : ℤ) ^ 3 * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) *
              (((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ)) ^ 4 -
            4 * (4 * (n : ℤ) - 1) * (4 * (n : ℤ) + 1) *
              ((n : ℤ) * ((m + 1 : ℕ) : ℤ) * ((n - 1).choose (m + 1) : ℤ)) ^ 4) := by
      ring
    have hrhs :
        ((m + 1 : ℕ) : ℤ) ^ 4 *
            (fourthFranelCertPoly (n : ℤ) ((m + 1 + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ) ^ 4 -
              fourthFranelCertPoly (n : ℤ) ((m + 1 : ℕ) : ℤ) * (n.choose m : ℤ) ^ 4) =
          fourthFranelCertPoly (n : ℤ) ((m + 1 + 1 : ℕ) : ℤ) *
              (((m + 1 : ℕ) : ℤ) * (n.choose (m + 1) : ℤ)) ^ 4 -
            ((m + 1 : ℕ) : ℤ) ^ 4 * fourthFranelCertPoly (n : ℤ) ((m + 1 : ℕ) : ℤ) *
              (n.choose m : ℤ) ^ 4 := by
      ring
    rw [hlhs, hrhs, h1, h2, h3, fourthFranelCertPoly_eq_neg_u, fourthFranelCertPoly_eq_neg_u]
    push_cast
    ring

/-- **Franel's 1895 three-term recurrence** for $\varphi_n = \sum_{k=0}^n \binom{n}{k}^4$:
for all $n \in \mathbb{N}$,
$$(n + 1)^3 \varphi_{n + 1}
  = 2(2n + 1)(3n^2 + 3n + 1) \varphi_n + 4n(4n - 1)(4n + 1) \varphi_{n - 1}.$$ -/
theorem fourthFranelNumber_recurrence (n : ℕ) :
    (n + 1) ^ 3 * fourthFranelNumber (n + 1) =
      2 * (2 * n + 1) * (3 * n ^ 2 + 3 * n + 1) * fourthFranelNumber n +
        4 * n * (4 * n - 1) * (4 * n + 1) * fourthFranelNumber (n - 1) := by
  rcases eq_zero_or_pos n with rfl | hn
  · decide
  · have hn_le : 1 ≤ n := hn
    have hsum :
        ∑ k ∈ range (n + 2),
            (n : ℤ) ^ 3 *
              (((n + 1 : ℕ) : ℤ) ^ 3 * ((n + 1).choose k : ℤ) ^ 4 -
                2 * (2 * (n : ℤ) + 1) * (3 * (n : ℤ) ^ 2 + 3 * (n : ℤ) + 1) *
                  (n.choose k : ℤ) ^ 4 -
                4 * (n : ℤ) * (4 * (n : ℤ) - 1) * (4 * (n : ℤ) + 1) *
                  ((n - 1).choose k : ℤ) ^ 4) = 0 := by
      calc
        ∑ k ∈ range (n + 2), _
          = ∑ k ∈ range (n + 2), (fourthFranelCertInt n (k + 1) - fourthFranelCertInt n k) :=
            sum_congr rfl fun k _ ↦ fourthFranelCertInt_telescope hn_le k
        _ = fourthFranelCertInt n (n + 2) - fourthFranelCertInt n 0 :=
            sum_range_sub_telescope (n + 2)
        _ = 0 := by simp [fourthFranelCertInt_def]
    rw [← mul_sum] at hsum
    have hinner := (_root_.mul_eq_zero.mp hsum).resolve_left
      (pow_ne_zero 3 (_root_.Nat.cast_ne_zero.mpr hn.ne'))
    have hs1 :
        ∑ k ∈ range (n + 2), (n.choose k : ℤ) ^ 4 = (fourthFranelNumber n : ℤ) := by
      rw [sum_range_succ, _root_.Nat.choose_succ_self n, _root_.Nat.cast_zero,
        zero_pow (by decide : 4 ≠ 0), add_zero, fourthFranelNumber_def]
      push_cast; rfl
    have hs2 :
        ∑ k ∈ range (n + 2), ((n - 1).choose k : ℤ) ^ 4 =
          (fourthFranelNumber (n - 1) : ℤ) := by
      have hsub : range (n - 1 + 1) ⊆ range (n + 2) := range_mono (by omega)
      rw [← sum_subset hsub]
      · rw [fourthFranelNumber_def]; push_cast; rfl
      · intro k _ hnot
        rw [mem_range] at hnot
        simp [_root_.Nat.choose_eq_zero_of_lt (by omega : n - 1 < k)]
    have hs0 :
        ∑ k ∈ range (n + 2), ((n + 1).choose k : ℤ) ^ 4 =
          (fourthFranelNumber (n + 1) : ℤ) := by
      rw [fourthFranelNumber_def]; push_cast; rfl
    simp only [sum_sub_distrib, ← mul_sum, hs0, hs1, hs2] at hinner
    have h4n : ((4 * n - 1 : ℕ) : ℤ) = 4 * (n : ℤ) - 1 := by omega
    have heq :
        (((n + 1) ^ 3 * fourthFranelNumber (n + 1) : ℕ) : ℤ) =
          ((2 * (2 * n + 1) * (3 * n ^ 2 + 3 * n + 1) * fourthFranelNumber n +
            4 * n * (4 * n - 1) * (4 * n + 1) * fourthFranelNumber (n - 1) : ℕ) : ℤ) := by
      push_cast [h4n] at hinner ⊢
      linarith
    exact Int.ofNat.inj heq

/-- **Strehl-type identity for fourth Franel numbers**:
$$\varphi_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{n}\binom{2n - k}{n}.$$ -/
theorem fourthFranelNumber_eq_strehl (n : ℕ) :
    fourthFranelNumber n =
      ∑ k ∈ range (n + 1), n.choose k ^ 2 * (2 * k).choose n * (2 * n - k).choose n := by
  have h := PaperLib.Ring.sum_range_choose_sq_mul_choose (n : ℤ) n
  have hlhs :
      ∑ k ∈ range (n + 1),
          (n.choose k : ℤ) ^ 2 * _root_.Ring.choose (n : ℤ) k *
            _root_.Ring.choose (n : ℤ) (n - k) =
        (fourthFranelNumber n : ℤ) := by
    rw [fourthFranelNumber_def, _root_.Nat.cast_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [_root_.Ring.choose_natCast, _root_.Ring.choose_natCast, _root_.Nat.choose_symm hkn]
    push_cast; ring
  have hrhs :
      ∑ k ∈ range (n + 1),
          _root_.Ring.choose (n : ℤ) (n - k) * _root_.Ring.choose ((n : ℤ) + (k : ℤ)) k *
            ((2 * (n - k)).choose n : ℤ) * (n.choose k : ℤ) =
        ∑ m ∈ range (n + 1),
          (n.choose m : ℤ) ^ 2 * ((2 * m).choose n : ℤ) * ((2 * n - m).choose n : ℤ) := by
    rw [← sum_range_reflect (fun m ↦
      (n.choose m : ℤ) ^ 2 * ((2 * m).choose n : ℤ) * ((2 * n - m).choose n : ℤ)) (n + 1)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
    have harg : (n : ℤ) + (k : ℤ) = ((n + k : ℕ) : ℤ) := by push_cast; rfl
    rw [show n + 1 - 1 - k = n - k by omega, _root_.Ring.choose_natCast, harg,
      _root_.Ring.choose_natCast, _root_.Nat.choose_symm hkn,
      show 2 * n - (n - k) = n + k by omega,
      _root_.Nat.choose_symm_of_eq_add (_root_.Nat.add_comm n k)]
    ring
  rw [hlhs, hrhs] at h
  exact Int.ofNat.inj (by simpa only [Int.ofNat_eq_natCast, _root_.Nat.cast_sum,
    _root_.Nat.cast_mul, _root_.Nat.cast_pow] using h)

/-- **Two-parameter $(m, n)$ Strehl-type identity**: for all $m, n \in \mathbb{N}$,
$$\sum_{k=0}^{\min(m - n, n)} \binom{m - n}{k}\binom{n}{n - k}\binom{2k}{n}\binom{m - k}{n - k}
  = \sum_{k=0}^{\min(m - n, n)} \binom{n}{k}^2 \binom{m - n}{k}\binom{m - n}{n - k}.$$ -/
theorem sum_range_min_fourth_franel_gen (m n : ℕ) :
    ∑ k ∈ range (min (m - n) n + 1),
        (m - n).choose k * n.choose (n - k) * (2 * k).choose n * (m - k).choose (n - k) =
      ∑ k ∈ range (min (m - n) n + 1),
        n.choose k ^ 2 * (m - n).choose k * (m - n).choose (n - k) := by
  rcases lt_or_ge m n with hlt | hnm
  · have hsub0 : m - n = 0 := _root_.Nat.sub_eq_zero_of_le hlt.le
    have hn1 : 0 < n := lt_of_le_of_lt (_root_.Nat.zero_le m) hlt
    simp [hsub0, _root_.Nat.choose_eq_zero_of_lt hn1]
  · have h := PaperLib.Ring.sum_range_choose_sq_mul_choose ((m - n : ℕ) : ℤ) n
    have hlhs :
        ∑ k ∈ range (n + 1),
            (n.choose k : ℤ) ^ 2 * _root_.Ring.choose ((m - n : ℕ) : ℤ) k *
              _root_.Ring.choose ((m - n : ℕ) : ℤ) (n - k) =
          ((∑ k ∈ range (min (m - n) n + 1),
            n.choose k ^ 2 * (m - n).choose k * (m - n).choose (n - k) : ℕ) : ℤ) := by
      have hsub : range (min (m - n) n + 1) ⊆ range (n + 1) := range_mono (by omega)
      have hvan : ∀ k ∈ range (n + 1), k ∉ range (min (m - n) n + 1) →
          n.choose k ^ 2 * (m - n).choose k * (m - n).choose (n - k) = 0 := by
        intro k hk hnot
        rw [mem_range] at hk hnot
        simp [_root_.Nat.choose_eq_zero_of_lt (by omega : m - n < k)]
      rw [sum_subset hsub hvan, _root_.Nat.cast_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [_root_.Ring.choose_natCast, _root_.Ring.choose_natCast]
      push_cast; ring
    have hrhs :
        ∑ k ∈ range (n + 1),
            _root_.Ring.choose ((m - n : ℕ) : ℤ) (n - k) *
              _root_.Ring.choose (((m - n : ℕ) : ℤ) + (k : ℤ)) k *
              ((2 * (n - k)).choose n : ℤ) * (n.choose k : ℤ) =
          ((∑ j ∈ range (min (m - n) n + 1),
            (m - n).choose j * n.choose (n - j) * (2 * j).choose n *
              (m - j).choose (n - j) : ℕ) : ℤ) := by
      have hsub : range (min (m - n) n + 1) ⊆ range (n + 1) := range_mono (by omega)
      have hvan : ∀ j ∈ range (n + 1), j ∉ range (min (m - n) n + 1) →
          (m - n).choose j * n.choose (n - j) * (2 * j).choose n *
            (m - j).choose (n - j) = 0 := by
        intro j hj hnot
        rw [mem_range] at hj hnot
        simp [_root_.Nat.choose_eq_zero_of_lt (by omega : m - n < j)]
      rw [sum_subset hsub hvan, ← sum_range_reflect (fun j ↦
        (m - n).choose j * n.choose (n - j) * (2 * j).choose n *
          (m - j).choose (n - j)) (n + 1), _root_.Nat.cast_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
      have harg : ((m - n : ℕ) : ℤ) + (k : ℤ) = ((m - (n - k) : ℕ) : ℤ) := by omega
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
        _root_.Ring.choose_natCast, harg, _root_.Ring.choose_natCast]
      push_cast; ring
    rw [hlhs, hrhs] at h
    exact Int.ofNat.inj h.symm

/-- **Domb's identity** over $\mathbb{Z}$:
$$D_n = \sum_{k=0}^n (-1)^k \binom{2k}{k}\binom{2(n - k)}{n - k}
  \binom{2(n - k)}{n}\binom{n}{k}.$$ -/
theorem dombNumber_intCast_eq_alt_sum (n : ℕ) :
    (dombNumber n : ℤ) =
      ∑ k ∈ range (n + 1),
        (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) *
          ((2 * (n - k)).choose n : ℤ) * (n.choose k : ℤ) := by
  rw [dombNumber_def, _root_.Nat.cast_sum]
  simpa only [_root_.Nat.cast_mul, _root_.Nat.cast_pow, mul_comm ((-1 : ℤ) ^ _), mul_assoc,
    mul_left_comm] using PaperLib.Int.sum_range_domb_alt n

/-- **Domb's identity** over any commutative ring $R$. -/
theorem dombNumber_cast_eq_alt_sum {R : Type*} [CommRing R] (n : ℕ) :
    (dombNumber n : R) =
      ∑ k ∈ range (n + 1),
        (-1 : R) ^ k * ((2 * k).choose k : R) * ((2 * (n - k)).choose (n - k) : R) *
          ((2 * (n - k)).choose n : R) * (n.choose k : R) := by
  have h := congrArg (Int.cast : ℤ → R) (dombNumber_intCast_eq_alt_sum n)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using h

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witnesses for $\beta_n$, $f_n$, $\varphi_n$, $D_n$, and Franel's recurrences. -/
private theorem franel_sequences_witnesses :
    centralBinomSqSum 3 = 20 ∧
      franelNumber 2 = 10 ∧
      franelNumber 3 = 56 ∧
      franelNumber 4 = 346 ∧
      fourthFranelNumber 2 = 18 ∧
      fourthFranelNumber 3 = 164 ∧
      fourthFranelNumber 4 = 1810 ∧
      dombNumber 2 = 28 ∧
      dombNumber 3 = 256 ∧
      (2 + 1) ^ 2 * franelNumber 3 = 504 ∧
      (2 + 1) ^ 3 * fourthFranelNumber 3 = 4428 := by
  decide

end PaperLib.Nat
