module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.NumberTheory.SumFourSquares

/-!
# Generalized Polygonal Numbers, Weighted Sums, and Guy's Lower Bound

This module develops the foundational theory of ordinary polygonal numbers $p_m(x)$ on $\mathbb{N}$
and generalized $m$-gonal numbers $p_m(x) = \frac{(m - 2)x^2 - (m - 4)x}{2}$ on $\mathbb{Z}$,
together with inverse-square bridges for $m \in \{3, 5, 6, 8\}$, the alternating integer
enumeration `PaperLib.Int.altIntSeq` and its monotonicity on $p_m$, weighted generalized polygonal
sums `PaperLib.Nat.weightedPolygonalSum`, two-tier repeated weight vectors
`PaperLib.Nat.repeatWeightVec`, representability and universality predicates
`PaperLib.Nat.IsPolygonalRepresented` and `PaperLib.Nat.IsPolygonalUniversal`, and Guy's lower
bound $m - 4 \le \sum_j a_j$ on the total weight of every universal $m$-gonal sum.

## Main declarations

- `PaperLib.Nat.polygonalNumber`, `PaperLib.Nat.polygonalNumber_def`,
  `PaperLib.Nat.polygonalNumber_zero`, `PaperLib.Nat.polygonalNumber_one`,
  `PaperLib.Nat.polygonalNumber_two`, `PaperLib.Nat.polygonalNumber_three_left`,
  `PaperLib.Nat.polygonalNumber_four_left`:
  ordinary $m$-gonal numbers on $\mathbb{N}$ and their evaluations at small arguments and sides.
- `PaperLib.Nat.genPolygonal`, `PaperLib.Nat.genPolygonal_def`,
  `PaperLib.Nat.two_mul_genPolygonal`, `PaperLib.Nat.coe_polygonalNumber`,
  `PaperLib.Nat.genPolygonal_nonneg`, `PaperLib.Nat.genPolygonal_zero`,
  `PaperLib.Nat.genPolygonal_one`, `PaperLib.Nat.genPolygonal_neg_one`,
  `PaperLib.Nat.genPolygonal_two`, `PaperLib.Nat.genPolygonal_neg_two`,
  `PaperLib.Nat.genPolygonal_three_arg`, `PaperLib.Nat.genPolygonal_neg_three`,
  `PaperLib.Nat.genPolygonal_four_arg`, `PaperLib.Nat.genPolygonal_neg_four`,
  `PaperLib.Nat.genPolygonal_five_arg`, `PaperLib.Nat.genPolygonal_neg_five`,
  `PaperLib.Nat.genPolygonal_six_arg`, `PaperLib.Nat.genPolygonal_neg_six`,
  `PaperLib.Nat.genPolygonal_seven`, `PaperLib.Nat.genPolygonal_neg_seven`,
  `PaperLib.Nat.genPolygonal_eight_arg`, `PaperLib.Nat.genPolygonal_three_eq`,
  `PaperLib.Nat.genPolygonal_four_eq`, `PaperLib.Nat.genPolygonal_five_eq`,
  `PaperLib.Nat.genPolygonal_six_eq`, `PaperLib.Nat.genPolygonal_eight_eq`:
  generalized $m$-gonal numbers on $\mathbb{Z}$, their nonnegativity for $m \ge 3$, evaluations at
  small integer arguments, and closed formulas for $m \in \{3, 4, 5, 6, 8\}$.
- `PaperLib.Nat.genPolygonal_eq_sub_two_mul_triangular`,
  `PaperLib.Nat.eight_mul_genPolygonal_three_add_one`,
  `PaperLib.Nat.exists_genPolygonal_three_eq_of_sq_eq`,
  `PaperLib.Nat.twenty_four_mul_genPolygonal_five_add_one`,
  `PaperLib.Nat.exists_genPolygonal_five_eq_of_sq_eq`, `PaperLib.Nat.genPolygonal_six_eq_three`,
  `PaperLib.Nat.exists_genPolygonal_six_eq_genPolygonal_three`,
  `PaperLib.Nat.exists_genPolygonal_three_eq_genPolygonal_six`,
  `PaperLib.Nat.three_mul_genPolygonal_eight_add_one`,
  `PaperLib.Nat.exists_genPolygonal_eight_eq_of_sq_eq`:
  triangular decomposition and inverse-square characterizations for generalized triangular,
  pentagonal, hexagonal, and octagonal numbers.
- `PaperLib.Int.altIntSeq`, `PaperLib.Int.altIntSeq_def`, `PaperLib.Int.altIntSeq_zero`,
  `PaperLib.Int.altIntSeq_one`, `PaperLib.Int.altIntSeq_two_mul`,
  `PaperLib.Int.altIntSeq_two_mul_add_one`, `PaperLib.Int.surjective_altIntSeq`,
  `PaperLib.Nat.monotone_genPolygonal_altIntSeq`,
  `PaperLib.Nat.strictMono_genPolygonal_altIntSeq`,
  `PaperLib.Nat.le_genPolygonal_of_altIntSeq_le`,
  `PaperLib.Nat.sub_three_le_genPolygonal_of_ne_zero_of_ne_one`,
  `PaperLib.Nat.le_genPolygonal_of_ne_mem`:
  the alternating enumeration $0, 1, -1, 2, -2, \dots$ of $\mathbb{Z}$ and monotonicity lower bounds
  for generalized $m$-gonal numbers.
- `PaperLib.Nat.weightedPolygonalSum`, `PaperLib.Nat.repeatWeightVec`,
  `PaperLib.Nat.IsPolygonalRepresented`, `PaperLib.Nat.IsPolygonalUniversal`,
  `PaperLib.Nat.exists_isPolygonalRepresented`, `PaperLib.Nat.exists_not_isPolygonalRepresented`,
  `PaperLib.Nat.exists_isPolygonalUniversal`, `PaperLib.Nat.exists_not_isPolygonalUniversal`,
  `PaperLib.Nat.sub_four_le_sum_of_isPolygonalUniversal`,
  `PaperLib.Nat.sub_four_le_sum_nat_of_isPolygonalUniversal`,
  `PaperLib.Nat.sub_four_le_of_isPolygonalUniversal_one`:
  weighted generalized polygonal sums, two-tier weight vectors, representability and universality
  predicates with non-vacuity and non-tautology witnesses, and Guy's weight-sum lower bound.

## References

* M. B. Nathanson, *Additive Number Theory*, Graduate Texts in Mathematics **164**, Springer,
  1996, `doi:10.1007/978-1-4757-3845-2`.
* R. K. Guy, *Every Number is Expressible as the Sum of How Many Polygonal Numbers?*, Amer. Math.
  Monthly **101** (1994), no. 2, 169–172, `doi:10.1080/00029890.1994.11996925`.
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004,
  `doi:10.1007/978-0-387-26677-0`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

section PolygonalNumbers

namespace PaperLib.Nat

/-- The $x$-th ordinary $m$-gonal number $(m - 2) \frac{x(x - 1)}{2} + x$ on $\mathbb{N}$. -/
@[expose] def polygonalNumber (m x : ℕ) : ℕ :=
  (m - 2) * (x * (x - 1) / 2) + x

/-- Defining formula for `PaperLib.Nat.polygonalNumber`. -/
theorem polygonalNumber_def (m x : ℕ) :
    polygonalNumber m x = (m - 2) * (x * (x - 1) / 2) + x := rfl

/-- The $0$-th ordinary $m$-gonal number is $0$. -/
@[simp, grind =]
theorem polygonalNumber_zero (m : ℕ) : polygonalNumber m 0 = 0 := by
  simp [polygonalNumber_def]

/-- The $1$-st ordinary $m$-gonal number is $1$. -/
@[simp, grind =]
theorem polygonalNumber_one (m : ℕ) : polygonalNumber m 1 = 1 := by
  simp [polygonalNumber_def]

/-- For $m \ge 2$, the $2$-nd ordinary $m$-gonal number is $m$. -/
theorem polygonalNumber_two {m : ℕ} (hm : 2 ≤ m) : polygonalNumber m 2 = m := by
  rw [polygonalNumber_def]
  omega

/-- The $x$-th ordinary triangular number equals $x(x + 1)/2$. -/
theorem polygonalNumber_three_left (x : ℕ) : polygonalNumber 3 x = x * (x + 1) / 2 := by
  rw [polygonalNumber_def]
  cases x with
  | zero => simp
  | succ k =>
    have hdiv : (k + 1) * (k + 1 + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
      have h2 : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [h2, _root_.Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    simpa [_root_.Nat.add_sub_cancel] using hdiv.symm

/-- The $x$-th ordinary square number equals $x^2$. -/
theorem polygonalNumber_four_left (x : ℕ) : polygonalNumber 4 x = x ^ 2 := by
  rw [polygonalNumber_def]
  have heven : 2 ∣ x * (x - 1) := by
    cases x with
    | zero => exact dvd_zero 2
    | succ k =>
      simpa [_root_.Nat.add_sub_cancel, mul_comm] using (_root_.Nat.even_mul_succ_self k).two_dvd
  have hmul : 2 * (x * (x - 1) / 2) = x * (x - 1) := _root_.Nat.mul_div_cancel' heven
  cases x with
  | zero => simp
  | succ k =>
    change 2 * ((k + 1) * (k + 1 - 1) / 2) + (k + 1) = (k + 1) ^ 2
    rw [hmul, _root_.Nat.add_sub_cancel]
    ring

/-- The $x$-th generalized $m$-gonal number
$p_m(x) = \frac{(m - 2)x^2 - (m - 4)x}{2}$ for $m \in \mathbb{N}$ and $x \in \mathbb{Z}$. -/
@[expose] def genPolygonal (m : ℕ) (x : ℤ) : ℤ :=
  (((m : ℤ) - 2) * x ^ 2 - ((m : ℤ) - 4) * x) / 2

/-- Defining formula for `PaperLib.Nat.genPolygonal`. -/
theorem genPolygonal_def (m : ℕ) (x : ℤ) :
    genPolygonal m x = (((m : ℤ) - 2) * x ^ 2 - ((m : ℤ) - 4) * x) / 2 := rfl

private lemma two_dvd_genPolygonal_num (m : ℕ) (x : ℤ) :
    2 ∣ (((m : ℤ) - 2) * x ^ 2 - ((m : ℤ) - 4) * x) := by
  have hx : 2 ∣ x * (x - 1) := by
    rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have heq : ((m : ℤ) - 2) * x ^ 2 - ((m : ℤ) - 4) * x =
      ((m : ℤ) - 2) * (x * (x - 1)) + 2 * x := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right 2 x)

/-- Twice the $x$-th generalized $m$-gonal number equals $(m - 2)x^2 - (m - 4)x$. -/
theorem two_mul_genPolygonal (m : ℕ) (x : ℤ) :
    2 * genPolygonal m x = ((m : ℤ) - 2) * x ^ 2 - ((m : ℤ) - 4) * x := by
  rw [genPolygonal_def, Int.mul_ediv_cancel' (two_dvd_genPolygonal_num m x)]

/-- For $m \ge 2$ and $x \in \mathbb{N}$, the ordinary $m$-gonal number agrees with the
generalized $m$-gonal number at $(x : \mathbb{Z})$. -/
theorem coe_polygonalNumber {m : ℕ} (hm : 2 ≤ m) (x : ℕ) :
    (polygonalNumber m x : ℤ) = genPolygonal m x := by
  have heven : 2 ∣ x * (x - 1) := by
    cases x with
    | zero => exact dvd_zero 2
    | succ k =>
      simpa [_root_.Nat.add_sub_cancel, mul_comm] using (_root_.Nat.even_mul_succ_self k).two_dvd
  have h2nat : 2 * polygonalNumber m x = (m - 2) * (x * (x - 1)) + 2 * x := by
    rw [polygonalNumber_def, mul_add, mul_left_comm, _root_.Nat.mul_div_cancel' heven]
  have h2int : 2 * (polygonalNumber m x : ℤ) = 2 * genPolygonal m x := by
    rw [two_mul_genPolygonal]
    have hcast : (2 * polygonalNumber m x : ℤ) = ((m - 2) * (x * (x - 1)) + 2 * x : ℕ) := by
      exact_mod_cast h2nat
    rw [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_mul,
      _root_.Nat.cast_sub hm] at hcast
    cases x with
    | zero =>
      simp only [_root_.Nat.cast_zero, mul_zero, sq, sub_zero] at hcast ⊢
      linarith
    | succ k =>
      have hsub : ((k + 1 - 1 : ℕ) : ℤ) = (k : ℤ) := by simp
      rw [hsub] at hcast
      push_cast at hcast ⊢
      linarith
  linarith

/-- Every generalized $m$-gonal number with $m \ge 3$ is nonnegative. -/
theorem genPolygonal_nonneg {m : ℕ} (hm : 3 ≤ m) (x : ℤ) : 0 ≤ genPolygonal m x := by
  have h2 := two_mul_genPolygonal m x
  have hfac : ((m : ℤ) - 2) * x ^ 2 - ((m : ℤ) - 4) * x =
      ((m : ℤ) - 3) * (x * (x - 1)) + x * (x + 1) := by ring
  rw [hfac] at h2
  have hxx1 : 0 ≤ x * (x - 1) := by
    rcases le_or_gt x 0 with hx | hx
    · nlinarith
    · nlinarith
  have hxx2 : 0 ≤ x * (x + 1) := by
    rcases lt_or_ge x 0 with hx | hx
    · nlinarith
    · nlinarith
  have hm3 : (0 : ℤ) ≤ (m : ℤ) - 3 := by omega
  have hprod : 0 ≤ ((m : ℤ) - 3) * (x * (x - 1)) := mul_nonneg hm3 hxx1
  linarith only [h2, hprod, hxx2]

/-- Evaluation $p_m(0) = 0$. -/
@[simp, grind =]
theorem genPolygonal_zero (m : ℕ) : genPolygonal m 0 = 0 := by
  have h := two_mul_genPolygonal m 0; linarith

/-- Evaluation $p_m(1) = 1$. -/
@[simp, grind =]
theorem genPolygonal_one (m : ℕ) : genPolygonal m 1 = 1 := by
  have h := two_mul_genPolygonal m 1; linarith

/-- Evaluation $p_m(-1) = m - 3$. -/
@[simp, grind =]
theorem genPolygonal_neg_one (m : ℕ) : genPolygonal m (-1) = (m : ℤ) - 3 := by
  have h := two_mul_genPolygonal m (-1); linarith

/-- Evaluation $p_m(2) = m$. -/
@[simp, grind =]
theorem genPolygonal_two (m : ℕ) : genPolygonal m 2 = (m : ℤ) := by
  have h := two_mul_genPolygonal m 2; linarith

/-- Evaluation $p_m(-2) = 3m - 8$. -/
theorem genPolygonal_neg_two (m : ℕ) : genPolygonal m (-2) = 3 * (m : ℤ) - 8 := by
  have h := two_mul_genPolygonal m (-2); linarith

/-- Evaluation $p_m(3) = 3m - 3$. -/
theorem genPolygonal_three_arg (m : ℕ) : genPolygonal m 3 = 3 * (m : ℤ) - 3 := by
  have h := two_mul_genPolygonal m 3; linarith

/-- Evaluation $p_m(-3) = 6m - 15$. -/
theorem genPolygonal_neg_three (m : ℕ) : genPolygonal m (-3) = 6 * (m : ℤ) - 15 := by
  have h := two_mul_genPolygonal m (-3); linarith

/-- Evaluation $p_m(4) = 6m - 8$. -/
theorem genPolygonal_four_arg (m : ℕ) : genPolygonal m 4 = 6 * (m : ℤ) - 8 := by
  have h := two_mul_genPolygonal m 4; linarith

/-- Evaluation $p_m(-4) = 10m - 24$. -/
theorem genPolygonal_neg_four (m : ℕ) : genPolygonal m (-4) = 10 * (m : ℤ) - 24 := by
  have h := two_mul_genPolygonal m (-4); linarith

/-- Evaluation $p_m(5) = 10m - 15$. -/
theorem genPolygonal_five_arg (m : ℕ) : genPolygonal m 5 = 10 * (m : ℤ) - 15 := by
  have h := two_mul_genPolygonal m 5; linarith

/-- Evaluation $p_m(-5) = 15m - 35$. -/
theorem genPolygonal_neg_five (m : ℕ) : genPolygonal m (-5) = 15 * (m : ℤ) - 35 := by
  have h := two_mul_genPolygonal m (-5); linarith

/-- Evaluation $p_m(6) = 15m - 24$. -/
theorem genPolygonal_six_arg (m : ℕ) : genPolygonal m 6 = 15 * (m : ℤ) - 24 := by
  have h := two_mul_genPolygonal m 6; linarith

/-- Evaluation $p_m(-6) = 21m - 48$. -/
theorem genPolygonal_neg_six (m : ℕ) : genPolygonal m (-6) = 21 * (m : ℤ) - 48 := by
  have h := two_mul_genPolygonal m (-6); linarith

/-- Evaluation $p_m(7) = 21m - 35$. -/
theorem genPolygonal_seven (m : ℕ) : genPolygonal m 7 = 21 * (m : ℤ) - 35 := by
  have h := two_mul_genPolygonal m 7; linarith

/-- Evaluation $p_m(-7) = 28m - 63$. -/
theorem genPolygonal_neg_seven (m : ℕ) : genPolygonal m (-7) = 28 * (m : ℤ) - 63 := by
  have h := two_mul_genPolygonal m (-7); linarith

/-- Evaluation $p_m(8) = 28m - 48$. -/
theorem genPolygonal_eight_arg (m : ℕ) : genPolygonal m 8 = 28 * (m : ℤ) - 48 := by
  have h := two_mul_genPolygonal m 8; linarith

/-- Closed form $p_3(x) = \frac{x(x + 1)}{2}$ for generalized triangular numbers. -/
theorem genPolygonal_three_eq (x : ℤ) : genPolygonal 3 x = x * (x + 1) / 2 := by
  rw [genPolygonal_def]
  congr 1
  push_cast
  ring

/-- Closed form $p_4(x) = x^2$ for generalized square numbers. -/
theorem genPolygonal_four_eq (x : ℤ) : genPolygonal 4 x = x ^ 2 := by
  have h := two_mul_genPolygonal 4 x
  push_cast at h
  linarith

/-- Closed form $p_5(x) = \frac{x(3x - 1)}{2}$ for generalized pentagonal numbers. -/
theorem genPolygonal_five_eq (x : ℤ) : genPolygonal 5 x = x * (3 * x - 1) / 2 := by
  rw [genPolygonal_def]
  congr 1
  push_cast
  ring

/-- Closed form $p_6(x) = x(2x - 1)$ for generalized hexagonal numbers. -/
theorem genPolygonal_six_eq (x : ℤ) : genPolygonal 6 x = x * (2 * x - 1) := by
  have h := two_mul_genPolygonal 6 x
  push_cast at h
  linarith

/-- Closed form $p_8(x) = x(3x - 2)$ for generalized octagonal numbers. -/
theorem genPolygonal_eight_eq (x : ℤ) : genPolygonal 8 x = x * (3 * x - 2) := by
  have h := two_mul_genPolygonal 8 x
  push_cast at h
  linarith

/-- Decomposition of any generalized $m$-gonal number in terms of generalized triangular numbers:
$p_m(x) = (m - 2) p_3(-x) + x$. -/
theorem genPolygonal_eq_sub_two_mul_triangular (m : ℕ) (x : ℤ) :
    genPolygonal m x = ((m : ℤ) - 2) * genPolygonal 3 (-x) + x := by
  have hm := two_mul_genPolygonal m x
  have h3 := two_mul_genPolygonal 3 (-x)
  push_cast at h3
  nlinarith

/-- Square completion identity $8 p_3(x) + 1 = (2x + 1)^2$ for generalized triangular numbers. -/
theorem eight_mul_genPolygonal_three_add_one (x : ℤ) :
    8 * genPolygonal 3 x + 1 = (2 * x + 1) ^ 2 := by
  have h3 := two_mul_genPolygonal 3 x
  push_cast at h3
  nlinarith

/-- If $u^2 = 8k + 1$ for $u, k \in \mathbb{Z}$, then $k$ is a generalized triangular number. -/
theorem exists_genPolygonal_three_eq_of_sq_eq {u k : ℤ} (hk : u ^ 2 = 8 * k + 1) :
    ∃ x : ℤ, genPolygonal 3 x = k := by
  have hodd : u % 2 = 1 := by
    have hmod : u ^ 2 % 2 = 1 := by omega
    rcases Int.emod_two_eq_zero_or_one u with hu | hu
    · have : u ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hu]; decide
      omega
    · exact hu
  refine ⟨(u - 1) / 2, ?_⟩
  have h2x : 2 * ((u - 1) / 2) + 1 = u := by omega
  have hsq := eight_mul_genPolygonal_three_add_one ((u - 1) / 2)
  rw [h2x, hk] at hsq
  linarith

/-- Square completion identity $24 p_5(x) + 1 = (6x - 1)^2$ for generalized pentagonal numbers. -/
theorem twenty_four_mul_genPolygonal_five_add_one (x : ℤ) :
    24 * genPolygonal 5 x + 1 = (6 * x - 1) ^ 2 := by
  have h5 := two_mul_genPolygonal 5 x
  push_cast at h5
  nlinarith

/-- If $u$ is odd, $3 \nmid u$, and $u^2 = 24k + 1$, then $k$ is a generalized pentagonal
number. -/
theorem exists_genPolygonal_five_eq_of_sq_eq {u k : ℤ} (hodd : Odd u) (hu3 : ¬ (3 : ℤ) ∣ u)
    (hk : u ^ 2 = 24 * k + 1) : ∃ x : ℤ, genPolygonal 5 x = k := by
  rcases hodd with ⟨t, rfl⟩
  have hmod3 : (2 * t + 1) % 3 = 1 ∨ (2 * t + 1) % 3 = 2 := by
    have hne : (2 * t + 1) % 3 ≠ 0 := by
      intro h0
      exact hu3 (Int.dvd_of_emod_eq_zero h0)
    omega
  rcases hmod3 with h1 | h2
  · refine ⟨-((2 * t + 1 - 1) / 6), ?_⟩
    have h6 : 6 * (-((2 * t + 1 - 1) / 6)) - 1 = -(2 * t + 1) := by omega
    have hsq := twenty_four_mul_genPolygonal_five_add_one (-((2 * t + 1 - 1) / 6))
    rw [h6] at hsq
    nlinarith
  · refine ⟨(2 * t + 1 + 1) / 6, ?_⟩
    have h6 : 6 * ((2 * t + 1 + 1) / 6) - 1 = 2 * t + 1 := by omega
    have hsq := twenty_four_mul_genPolygonal_five_add_one ((2 * t + 1 + 1) / 6)
    rw [h6] at hsq
    nlinarith

/-- Every generalized hexagonal number is a generalized triangular number:
$p_6(x) = p_3(2x - 1)$. -/
theorem genPolygonal_six_eq_three (x : ℤ) : genPolygonal 6 x = genPolygonal 3 (2 * x - 1) := by
  have h6 := two_mul_genPolygonal 6 x
  have h3 := two_mul_genPolygonal 3 (2 * x - 1)
  push_cast at h6 h3
  nlinarith

/-- Every generalized triangular number is a generalized hexagonal number. -/
theorem exists_genPolygonal_six_eq_genPolygonal_three (t : ℤ) :
    ∃ x : ℤ, genPolygonal 6 x = genPolygonal 3 t := by
  rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨-k, ?_⟩
    have h6 := two_mul_genPolygonal 6 (-k)
    have h3 := two_mul_genPolygonal 3 (k + k)
    push_cast at h6 h3
    nlinarith
  · refine ⟨k + 1, ?_⟩
    have h6 := two_mul_genPolygonal 6 (k + 1)
    have h3 := two_mul_genPolygonal 3 (2 * k + 1)
    push_cast at h6 h3
    nlinarith

/-- Every generalized hexagonal number is a generalized triangular number. -/
theorem exists_genPolygonal_three_eq_genPolygonal_six (x : ℤ) :
    ∃ t : ℤ, genPolygonal 3 t = genPolygonal 6 x :=
  ⟨2 * x - 1, (genPolygonal_six_eq_three x).symm⟩

/-- Square completion identity $3 p_8(x) + 1 = (3x - 1)^2$ for generalized octagonal numbers. -/
theorem three_mul_genPolygonal_eight_add_one (x : ℤ) :
    3 * genPolygonal 8 x + 1 = (3 * x - 1) ^ 2 := by
  have h8 := two_mul_genPolygonal 8 x
  push_cast at h8
  nlinarith

/-- If $3 \nmid u$ and $u^2 = 3k + 1$, then $k$ is a generalized octagonal number. -/
theorem exists_genPolygonal_eight_eq_of_sq_eq {u k : ℤ} (hu3 : ¬ (3 : ℤ) ∣ u)
    (hk : u ^ 2 = 3 * k + 1) : ∃ x : ℤ, genPolygonal 8 x = k := by
  have hmod3 : u % 3 = 1 ∨ u % 3 = 2 := by
    have hne : u % 3 ≠ 0 := fun h0 ↦ hu3 (Int.dvd_of_emod_eq_zero h0)
    omega
  rcases hmod3 with h1 | h2
  · refine ⟨-((u - 1) / 3), ?_⟩
    have h3 : 3 * (-((u - 1) / 3)) - 1 = -u := by omega
    have hsq := three_mul_genPolygonal_eight_add_one (-((u - 1) / 3))
    rw [h3] at hsq
    nlinarith
  · refine ⟨(u + 1) / 3, ?_⟩
    have h3 : 3 * ((u + 1) / 3) - 1 = u := by omega
    have hsq := three_mul_genPolygonal_eight_add_one ((u + 1) / 3)
    rw [h3] at hsq
    nlinarith

end PaperLib.Nat

end PolygonalNumbers

section AlternatingSequence

namespace PaperLib.Int

/-- The canonical alternating enumeration $0, 1, -1, 2, -2, \dots$ of $\mathbb{Z}$ indexed by
$\mathbb{N}$. -/
@[expose] def altIntSeq (k : ℕ) : ℤ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) else (((k + 1) / 2 : ℕ) : ℤ)

/-- Defining formula for `PaperLib.Int.altIntSeq`. -/
theorem altIntSeq_def (k : ℕ) :
    altIntSeq k = if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) else (((k + 1) / 2 : ℕ) : ℤ) := rfl

/-- Evaluation `PaperLib.Int.altIntSeq 0 = 0`. -/
@[simp, grind =]
theorem altIntSeq_zero : altIntSeq 0 = 0 := rfl

/-- Evaluation `PaperLib.Int.altIntSeq 1 = 1`. -/
@[simp, grind =]
theorem altIntSeq_one : altIntSeq 1 = 1 := rfl

/-- At even indices $2r$, `PaperLib.Int.altIntSeq (2 * r) = -r`. -/
@[simp, grind =]
theorem altIntSeq_two_mul (r : ℕ) : altIntSeq (2 * r) = -(r : ℤ) := by
  rw [altIntSeq_def]
  have hmod : (2 * r) % 2 = 0 := by omega
  have hdiv : (2 * r) / 2 = r := by omega
  simp [hmod, hdiv]

/-- At odd indices $2r + 1$, `PaperLib.Int.altIntSeq (2 * r + 1) = r + 1`. -/
@[simp, grind =]
theorem altIntSeq_two_mul_add_one (r : ℕ) : altIntSeq (2 * r + 1) = (r : ℤ) + 1 := by
  rw [altIntSeq_def]
  have hdiv : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  simp [hdiv]

/-- The alternating integer sequence `PaperLib.Int.altIntSeq` surjects onto $\mathbb{Z}$. -/
theorem surjective_altIntSeq : Function.Surjective altIntSeq := by
  intro x
  rcases le_or_gt x 0 with hx | hx
  · refine ⟨2 * (-x).toNat, ?_⟩
    rw [altIntSeq_two_mul, _root_.Int.toNat_of_nonneg (by omega)]
    omega
  · refine ⟨2 * (x - 1).toNat + 1, ?_⟩
    rw [altIntSeq_two_mul_add_one, _root_.Int.toNat_of_nonneg (by omega)]
    omega

end PaperLib.Int

namespace PaperLib.Nat

private lemma two_mul_genPolygonal_altIntSeq_even_step (m r : ℕ) :
    2 * (genPolygonal m (Int.altIntSeq (2 * r + 1)) -
      genPolygonal m (Int.altIntSeq (2 * r))) = 4 * (r : ℤ) + 2 := by
  rw [Int.altIntSeq_two_mul, Int.altIntSeq_two_mul_add_one, mul_sub,
    two_mul_genPolygonal, two_mul_genPolygonal]
  ring

private lemma two_mul_genPolygonal_altIntSeq_odd_step (m r : ℕ) :
    2 * (genPolygonal m (Int.altIntSeq (2 * r + 1 + 1)) -
      genPolygonal m (Int.altIntSeq (2 * r + 1))) =
      2 * ((r : ℤ) + 1) * ((m : ℤ) - 4) := by
  have hsucc : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
  rw [hsucc, Int.altIntSeq_two_mul, Int.altIntSeq_two_mul_add_one, mul_sub,
    two_mul_genPolygonal, two_mul_genPolygonal]
  push_cast
  ring

/-- For $m > 3$, the generalized $m$-gonal sequence $k \mapsto p_m(\mathrm{altIntSeq}(k))$ is
monotone nondecreasing. -/
theorem monotone_genPolygonal_altIntSeq {m : ℕ} (hm : 3 < m) :
    Monotone (fun k ↦ genPolygonal m (Int.altIntSeq k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases _root_.Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hk : r + r = 2 * r := by omega
    rw [hk]
    have hdiff := two_mul_genPolygonal_altIntSeq_even_step m r
    have hprod : 0 ≤ (2 * (r : ℤ) + 1) * ((m : ℤ) - 4) := by
      have hm4 : (0 : ℤ) ≤ (m : ℤ) - 4 := by omega
      positivity
    linarith only [hdiff, hprod]
  · have hdiff := two_mul_genPolygonal_altIntSeq_odd_step m r
    have hprod : 0 ≤ 2 * ((r : ℤ) + 1) * ((m : ℤ) - 4) := by
      have hm4 : (0 : ℤ) ≤ (m : ℤ) - 4 := by omega
      positivity
    linarith only [hdiff, hprod]

/-- For $m > 4$, the generalized $m$-gonal sequence $k \mapsto p_m(\mathrm{altIntSeq}(k))$ is
strictly increasing. -/
theorem strictMono_genPolygonal_altIntSeq {m : ℕ} (hm : 4 < m) :
    StrictMono (fun k ↦ genPolygonal m (Int.altIntSeq k)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases _root_.Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hk : r + r = 2 * r := by omega
    rw [hk]
    have hdiff := two_mul_genPolygonal_altIntSeq_even_step m r
    have hprod : 1 ≤ (2 * (r : ℤ) + 1) * ((m : ℤ) - 4) := by nlinarith
    linarith only [hdiff, hprod]
  · have hdiff := two_mul_genPolygonal_altIntSeq_odd_step m r
    have hprod : 2 ≤ 2 * ((r : ℤ) + 1) * ((m : ℤ) - 4) := by nlinarith
    linarith only [hdiff, hprod]

/-- For $m > 3$, if $x \in \mathbb{Z}$ omits the first $k_0$ values of `PaperLib.Int.altIntSeq`,
then $p_m(\mathrm{altIntSeq}(k_0)) \le p_m(x)$. -/
theorem le_genPolygonal_of_altIntSeq_le {m : ℕ} (hm : 3 < m) {k₀ : ℕ} {x : ℤ}
    (hx : ∀ j < k₀, x ≠ Int.altIntSeq j) :
    genPolygonal m (Int.altIntSeq k₀) ≤ genPolygonal m x := by
  rcases Int.surjective_altIntSeq x with ⟨k, rfl⟩
  have hle : k₀ ≤ k := by
    by_contra hlt
    exact hx k (_root_.Nat.lt_of_not_ge hlt) rfl
  exact monotone_genPolygonal_altIntSeq hm hle

/-- For $m \ge 4$ and $x \in \mathbb{Z} \setminus \{0, 1\}$, we have $m - 3 \le p_m(x)$. -/
theorem sub_three_le_genPolygonal_of_ne_zero_of_ne_one {m : ℕ} (hm : 4 ≤ m) {x : ℤ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) : (m : ℤ) - 3 ≤ genPolygonal m x := by
  have hstep := le_genPolygonal_of_altIntSeq_le (m := m) (by omega) (k₀ := 2) (x := x) fun j hj ↦ by
    interval_cases j
    · simpa using hx0
    · simpa using hx1
  simpa [show Int.altIntSeq 2 = -1 from Int.altIntSeq_two_mul 1] using hstep

/-- For $m > 3$ and $x \in \mathbb{Z} \setminus \{0, 1, -1\}$, we have $m \le p_m(x)$. -/
theorem le_genPolygonal_of_ne_mem {m : ℕ} (hm : 3 < m) {x : ℤ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxneg1 : x ≠ -1) : (m : ℤ) ≤ genPolygonal m x := by
  have hstep := le_genPolygonal_of_altIntSeq_le (m := m) hm (k₀ := 3) (x := x) fun j hj ↦ by
    interval_cases j
    · simpa using hx0
    · simpa using hx1
    · simpa [show Int.altIntSeq 2 = -1 from Int.altIntSeq_two_mul 1] using hxneg1
  simpa [show Int.altIntSeq 3 = 2 from Int.altIntSeq_two_mul_add_one 1] using hstep

end PaperLib.Nat

end AlternatingSequence

section WeightedPolygonalSums

namespace PaperLib.Nat

/-- Weighted sum $\sum_{j=0}^{\ell-1} a_j p_m(x_j)$ of generalized $m$-gonal numbers with
natural-number weights $a : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
@[expose] def weightedPolygonalSum (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) (x : Fin ℓ → ℤ) : ℤ :=
  ∑ j : Fin ℓ, (a j : ℤ) * genPolygonal m (x j)

/-- Defining formula for `PaperLib.Nat.weightedPolygonalSum`. -/
theorem weightedPolygonalSum_def (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) (x : Fin ℓ → ℤ) :
    weightedPolygonalSum m a x = ∑ j : Fin ℓ, (a j : ℤ) * genPolygonal m (x j) := rfl

/-- An unweighted generalized $m$-gonal sum simplifies to $\sum_j p_m(x_j)$. -/
@[simp, grind =]
theorem weightedPolygonalSum_one (m : ℕ) {ℓ : ℕ} (x : Fin ℓ → ℤ) :
    weightedPolygonalSum m (1 : Fin ℓ → ℕ) x = ∑ j : Fin ℓ, genPolygonal m (x j) := by
  simp [weightedPolygonalSum_def]

/-- Evaluating any weighted generalized $m$-gonal sum at $x = 0$ gives $0$. -/
@[simp, grind =]
theorem weightedPolygonalSum_zero (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    weightedPolygonalSum m a 0 = 0 := by
  simp [weightedPolygonalSum_def]

/-- Every weighted generalized $m$-gonal sum with $m \ge 3$ is nonnegative. -/
theorem weightedPolygonalSum_nonneg {m : ℕ} (hm : 3 ≤ m) {ℓ : ℕ} (a : Fin ℓ → ℕ)
    (x : Fin ℓ → ℤ) : 0 ≤ weightedPolygonalSum m a x := by
  rw [weightedPolygonalSum_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (_root_.Nat.cast_nonneg _) (genPolygonal_nonneg hm (x j))

/-- Zero-padding an argument vector from length $\ell_1$ to length $\ell \ge \ell_1$ preserves
any weighted polygonal sum whose first $\ell_1$ weights match. -/
theorem weightedPolygonalSum_eq_of_le (m : ℕ) {ℓ₁ ℓ : ℕ} (h : ℓ₁ ≤ ℓ)
    {a₁ : Fin ℓ₁ → ℕ} {a : Fin ℓ → ℕ} (ha : ∀ j : Fin ℓ₁, a (Fin.castLE h j) = a₁ j)
    (x : Fin ℓ₁ → ℤ) :
    weightedPolygonalSum m a (fun j : Fin ℓ ↦ if hj : j.val < ℓ₁ then x ⟨j.val, hj⟩ else 0) =
      weightedPolygonalSum m a₁ x := by
  obtain ⟨k, rfl⟩ := _root_.Nat.exists_eq_add_of_le h
  rw [weightedPolygonalSum_def, weightedPolygonalSum_def, Fin.sum_univ_add]
  have hright :
      ∑ j : Fin k, (a (Fin.natAdd ℓ₁ j) : ℤ) *
        genPolygonal m (if hj : (Fin.natAdd ℓ₁ j).val < ℓ₁ then x ⟨_, hj⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : Fin.castAdd k j = Fin.castLE h j := rfl
  simp [hcast, ha j]

/-- Additivity of `PaperLib.Nat.weightedPolygonalSum` under `Fin.addCases` concatenation of weight
and argument tuples. -/
theorem weightedPolygonalSum_addCases (m : ℕ) {ℓ₁ ℓ₂ : ℕ}
    (a₁ : Fin ℓ₁ → ℕ) (a₂ : Fin ℓ₂ → ℕ) (x₁ : Fin ℓ₁ → ℤ) (x₂ : Fin ℓ₂ → ℤ) :
    weightedPolygonalSum m
      (Fin.addCases (motive := fun _ ↦ ℕ) a₁ a₂)
      (Fin.addCases (motive := fun _ ↦ ℤ) x₁ x₂) =
      weightedPolygonalSum m a₁ x₁ + weightedPolygonalSum m a₂ x₂ := by
  rw [weightedPolygonalSum_def, weightedPolygonalSum_def, weightedPolygonalSum_def,
    Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- The two-tier weight vector on $\mathrm{Fin}\,\ell$ assigning weight $1$ to the first $\ell_1$
coordinates and weight $r$ to all remaining coordinates. -/
@[expose] def repeatWeightVec (r ℓ₁ ℓ : ℕ) (j : Fin ℓ) : ℕ :=
  if j.val < ℓ₁ then 1 else r

/-- Defining formula for `PaperLib.Nat.repeatWeightVec`. -/
theorem repeatWeightVec_def (r ℓ₁ ℓ : ℕ) (j : Fin ℓ) :
    repeatWeightVec r ℓ₁ ℓ j = if j.val < ℓ₁ then 1 else r := rfl

/-- On coordinates $j < \ell_1$, `PaperLib.Nat.repeatWeightVec r ℓ₁ ℓ` takes the value $1$. -/
@[simp, grind =]
theorem repeatWeightVec_apply_lt {r ℓ₁ ℓ : ℕ} {j : Fin ℓ} (hj : j.val < ℓ₁) :
    repeatWeightVec r ℓ₁ ℓ j = 1 := by
  simp [repeatWeightVec_def, hj]

/-- On coordinates $j \ge \ell_1$, `PaperLib.Nat.repeatWeightVec r ℓ₁ ℓ` takes the value $r$. -/
@[simp, grind =]
theorem repeatWeightVec_apply_ge {r ℓ₁ ℓ : ℕ} {j : Fin ℓ} (hj : ℓ₁ ≤ j.val) :
    repeatWeightVec r ℓ₁ ℓ j = r := by
  simp [repeatWeightVec_def, _root_.Nat.not_lt.mpr hj]

/-- When $\ell \le \ell_1$, `PaperLib.Nat.repeatWeightVec r ℓ₁ ℓ` equals the constant-$1$ weight
vector. -/
theorem repeatWeightVec_eq_one_of_le {r ℓ₁ ℓ : ℕ} (h : ℓ ≤ ℓ₁) :
    repeatWeightVec r ℓ₁ ℓ = 1 := by
  funext j
  exact repeatWeightVec_apply_lt (lt_of_lt_of_le j.isLt h)

/-- Splitting a `PaperLib.Nat.repeatWeightVec`-weighted sum of length $\ell_1 + \ell_2$ along
`Fin.addCases` yields the first unweighted sum plus $r$ times the second unweighted sum. -/
theorem weightedPolygonalSum_repeatWeightVec_add (m r ℓ₁ ℓ₂ : ℕ)
    (x₁ : Fin ℓ₁ → ℤ) (x₂ : Fin ℓ₂ → ℤ) :
    weightedPolygonalSum m (repeatWeightVec r ℓ₁ (ℓ₁ + ℓ₂))
      (Fin.addCases (motive := fun _ ↦ ℤ) x₁ x₂) =
      weightedPolygonalSum m (1 : Fin ℓ₁ → ℕ) x₁ +
        (r : ℤ) * weightedPolygonalSum m (1 : Fin ℓ₂ → ℕ) x₂ := by
  rw [weightedPolygonalSum_def, weightedPolygonalSum_one, weightedPolygonalSum_one,
    Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- An integer $n$ is represented by the weighted generalized $m$-gonal sum with weights $a$ if
$n = \sum_j a_j p_m(x_j)$ for some $x : \mathrm{Fin}\,\ell \to \mathbb{Z}$. -/
@[expose] def IsPolygonalRepresented (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) (n : ℤ) : Prop :=
  ∃ x : Fin ℓ → ℤ, weightedPolygonalSum m a x = n

/-- Defining formula for `PaperLib.Nat.IsPolygonalRepresented`. -/
theorem isPolygonalRepresented_def (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) (n : ℤ) :
    IsPolygonalRepresented m a n = ∃ x : Fin ℓ → ℤ, weightedPolygonalSum m a x = n := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsPolygonalRepresented`. -/
@[grind =]
theorem isPolygonalRepresented_iff (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) (n : ℤ) :
    IsPolygonalRepresented m a n ↔ ∃ x : Fin ℓ → ℤ, weightedPolygonalSum m a x = n := Iff.rfl

/-- Zero is represented by every weighted generalized $m$-gonal sum. -/
theorem isPolygonalRepresented_zero (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    IsPolygonalRepresented m a 0 :=
  ⟨0, weightedPolygonalSum_zero m a⟩

/-- Every integer represented by a weighted generalized $m$-gonal sum with $m \ge 3$ is
nonnegative. -/
theorem isPolygonalRepresented_nonneg {m : ℕ} (hm : 3 ≤ m) {ℓ : ℕ} {a : Fin ℓ → ℕ} {n : ℤ}
    (hn : IsPolygonalRepresented m a n) : 0 ≤ n := by
  rcases hn with ⟨x, rfl⟩
  exact weightedPolygonalSum_nonneg hm a x

/-- Representability by an unweighted sum of $\ell_1$ generalized $m$-gonal numbers implies
representability by $\ell \ge \ell_1$ unweighted generalized $m$-gonal numbers. -/
theorem isPolygonalRepresented_one_of_le {m ℓ₁ ℓ : ℕ} (h : ℓ₁ ≤ ℓ) {n : ℤ}
    (hn : IsPolygonalRepresented m (1 : Fin ℓ₁ → ℕ) n) :
    IsPolygonalRepresented m (1 : Fin ℓ → ℕ) n := by
  rcases hn with ⟨x, rfl⟩
  refine ⟨fun j : Fin ℓ ↦ if hj : j.val < ℓ₁ then x ⟨j.val, hj⟩ else 0, ?_⟩
  exact weightedPolygonalSum_eq_of_le m h (fun _ ↦ rfl) x

/-- Adding an unweighted $\ell_1$-sum representation of $n_1$ and an unweighted $\ell_2$-sum
representation of $n_2$ gives an unweighted $(\ell_1 + \ell_2)$-sum representation of
$n_1 + n_2$. -/
theorem isPolygonalRepresented_one_add {m ℓ₁ ℓ₂ : ℕ} {n₁ n₂ : ℤ}
    (h₁ : IsPolygonalRepresented m (1 : Fin ℓ₁ → ℕ) n₁)
    (h₂ : IsPolygonalRepresented m (1 : Fin ℓ₂ → ℕ) n₂) :
    IsPolygonalRepresented m (1 : Fin (ℓ₁ + ℓ₂) → ℕ) (n₁ + n₂) := by
  rcases h₁ with ⟨x₁, rfl⟩
  rcases h₂ with ⟨x₂, rfl⟩
  refine ⟨Fin.addCases (motive := fun _ ↦ ℤ) x₁ x₂, ?_⟩
  have hone : Fin.addCases (motive := fun _ ↦ ℕ) (1 : Fin ℓ₁ → ℕ) (1 : Fin ℓ₂ → ℕ) =
      (1 : Fin (ℓ₁ + ℓ₂) → ℕ) := by
    funext j
    cases j using Fin.addCases <;> simp
  rw [← hone, weightedPolygonalSum_addCases]

/-- Every single generalized $m$-gonal number $p_m(x)$ is represented by a $1$-term unweighted
sum. -/
theorem isPolygonalRepresented_one_self (m : ℕ) (x : ℤ) :
    IsPolygonalRepresented m (1 : Fin 1 → ℕ) (genPolygonal m x) := by
  refine ⟨fun _ ↦ x, ?_⟩
  simp [weightedPolygonalSum_one]

/-- Every multiple $k \cdot p_m(x)$ with $k \in \mathbb{N}$ is represented by an unweighted sum
of $k$ generalized $m$-gonal numbers. -/
theorem isPolygonalRepresented_one_mul_genPolygonal (m k : ℕ) (x : ℤ) :
    IsPolygonalRepresented m (1 : Fin k → ℕ) ((k : ℤ) * genPolygonal m x) := by
  refine ⟨fun _ ↦ x, ?_⟩
  simp [weightedPolygonalSum_one]

/-- Combining an unweighted $\ell_1$-sum representation of $n_1$ with an unweighted $\ell_2$-sum
representation of $n_2$ produces a `PaperLib.Nat.repeatWeightVec r ℓ₁ (ℓ₁ + ℓ₂)`-weighted
representation of $n_1 + r n_2$. -/
theorem isPolygonalRepresented_repeatWeightVec_add {m r ℓ₁ ℓ₂ : ℕ} {n₁ n₂ : ℤ}
    (h₁ : IsPolygonalRepresented m (1 : Fin ℓ₁ → ℕ) n₁)
    (h₂ : IsPolygonalRepresented m (1 : Fin ℓ₂ → ℕ) n₂) :
    IsPolygonalRepresented m (repeatWeightVec r ℓ₁ (ℓ₁ + ℓ₂)) (n₁ + (r : ℤ) * n₂) := by
  rcases h₁ with ⟨x₁, rfl⟩
  rcases h₂ with ⟨x₂, rfl⟩
  exact ⟨Fin.addCases (motive := fun _ ↦ ℤ) x₁ x₂,
    weightedPolygonalSum_repeatWeightVec_add m r ℓ₁ ℓ₂ x₁ x₂⟩

/-- Increasing the total length $\ell$ of a `PaperLib.Nat.repeatWeightVec r ℓ₁`-weighted sum
preserves representability. -/
theorem isPolygonalRepresented_repeatWeightVec_of_le {m r ℓ₁ ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') {n : ℤ}
    (hn : IsPolygonalRepresented m (repeatWeightVec r ℓ₁ ℓ) n) :
    IsPolygonalRepresented m (repeatWeightVec r ℓ₁ ℓ') n := by
  rcases hn with ⟨x, rfl⟩
  refine ⟨fun j : Fin ℓ' ↦ if hj : j.val < ℓ then x ⟨j.val, hj⟩ else 0, ?_⟩
  exact weightedPolygonalSum_eq_of_le m h (fun j ↦ by simp [repeatWeightVec_def]) x

/-- A weighted generalized $m$-gonal sum with weights $a : \mathrm{Fin}\,\ell \to \mathbb{N}$ is
universal if it represents every positive integer $n > 0$. -/
@[expose] def IsPolygonalUniversal (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → IsPolygonalRepresented m a (n : ℤ)

/-- Defining formula for `PaperLib.Nat.IsPolygonalUniversal`. -/
theorem isPolygonalUniversal_def (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    IsPolygonalUniversal m a = (∀ n : ℕ, 0 < n → IsPolygonalRepresented m a (n : ℤ)) := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsPolygonalUniversal`. -/
@[grind =]
theorem isPolygonalUniversal_iff (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    IsPolygonalUniversal m a ↔ ∀ n : ℕ, 0 < n → IsPolygonalRepresented m a (n : ℤ) := Iff.rfl

/-- Since $0$ is always represented, universality is equivalent to representing every natural
number $n \in \mathbb{N}$. -/
theorem isPolygonalUniversal_iff_forall_nat (m : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    IsPolygonalUniversal m a ↔ ∀ n : ℕ, IsPolygonalRepresented m a (n : ℤ) := by
  refine ⟨fun hu n ↦ ?_, fun h n _ ↦ h n⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact isPolygonalRepresented_zero m a
  · exact hu n (_root_.Nat.pos_of_ne_zero hn0)

/-- A universal weighted generalized $m$-gonal sum represents every positive natural number. -/
theorem IsPolygonalUniversal.represented {m ℓ : ℕ} {a : Fin ℓ → ℕ}
    (hu : IsPolygonalUniversal m a) {n : ℕ} (hn : 0 < n) :
    IsPolygonalRepresented m a (n : ℤ) :=
  hu n hn

/-- A universal weighted generalized $m$-gonal sum represents every natural number
$n \in \mathbb{N}$, including $0$. -/
theorem IsPolygonalUniversal.represented_nat {m ℓ : ℕ} {a : Fin ℓ → ℕ}
    (hu : IsPolygonalUniversal m a) (n : ℕ) :
    IsPolygonalRepresented m a (n : ℤ) :=
  (isPolygonalUniversal_iff_forall_nat m a).mp hu n

/-- Universality of unweighted generalized $m$-gonal sums is monotone in the number of summands. -/
theorem isPolygonalUniversal_one_of_le {m ℓ₁ ℓ : ℕ} (h : ℓ₁ ≤ ℓ)
    (hu : IsPolygonalUniversal m (1 : Fin ℓ₁ → ℕ)) :
    IsPolygonalUniversal m (1 : Fin ℓ → ℕ) :=
  fun n hn ↦ isPolygonalRepresented_one_of_le h (hu n hn)

/-- Universality of `PaperLib.Nat.repeatWeightVec r ℓ₁`-weighted sums is monotone in the total
length. -/
theorem isPolygonalUniversal_repeatWeightVec_of_le {m r ℓ₁ ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (hu : IsPolygonalUniversal m (repeatWeightVec r ℓ₁ ℓ)) :
    IsPolygonalUniversal m (repeatWeightVec r ℓ₁ ℓ') :=
  fun n hn ↦ isPolygonalRepresented_repeatWeightVec_of_le h (hu n hn)

/-- If $\ell_1 \le \ell$ and $\ell_1$ unweighted generalized $m$-gonal numbers are universal, then
`PaperLib.Nat.repeatWeightVec r ℓ₁ ℓ` is universal for every $r \in \mathbb{N}$. -/
theorem isPolygonalUniversal_repeatWeightVec_of_one {m r ℓ₁ ℓ : ℕ} (h : ℓ₁ ≤ ℓ)
    (hu : IsPolygonalUniversal m (1 : Fin ℓ₁ → ℕ)) :
    IsPolygonalUniversal m (repeatWeightVec r ℓ₁ ℓ) := by
  have hbase : IsPolygonalUniversal m (repeatWeightVec r ℓ₁ ℓ₁) := by
    rwa [repeatWeightVec_eq_one_of_le (le_refl ℓ₁)]
  exact isPolygonalUniversal_repeatWeightVec_of_le h hbase

private lemma not_isPolygonalRepresented_five_one_three :
    ¬ IsPolygonalRepresented 5 (1 : Fin 1 → ℕ) 3 := by
  rintro ⟨x, hx⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_one] at hx
  have h2 := two_mul_genPolygonal 5 (x 0)
  rw [hx] at h2
  push_cast at h2
  have hlt : -2 ≤ x 0 ∧ x 0 ≤ 2 := by
    constructor <;> by_contra h <;> nlinarith
  have hlo : -2 ≤ x 0 := hlt.1
  have hhi : x 0 ≤ 2 := hlt.2
  interval_cases x 0 <;> norm_num at h2

/-- Non-vacuity witness: there exists a represented integer for a weighted generalized polygonal
sum. -/
theorem exists_isPolygonalRepresented :
    ∃ (m ℓ : ℕ) (a : Fin ℓ → ℕ) (n : ℤ), IsPolygonalRepresented m a n :=
  ⟨5, 1, 1, 2, ⟨fun _ ↦ -1, by simp [weightedPolygonalSum_one]⟩⟩

/-- Non-tautology witness: $3$ is not a single generalized pentagonal number. -/
theorem exists_not_isPolygonalRepresented :
    ∃ (m ℓ : ℕ) (a : Fin ℓ → ℕ) (n : ℤ), ¬ IsPolygonalRepresented m a n :=
  ⟨5, 1, 1, 3, not_isPolygonalRepresented_five_one_three⟩

/-- Non-vacuity witness: by Lagrange's four-square theorem, four unweighted generalized $4$-gonal
numbers are universal. -/
theorem exists_isPolygonalUniversal :
    ∃ (m ℓ : ℕ) (a : Fin ℓ → ℕ), IsPolygonalUniversal m a := by
  refine ⟨4, 4, 1, fun n _ ↦ ?_⟩
  rcases _root_.Nat.sum_four_squares n with ⟨a, b, c, d, h⟩
  refine ⟨![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)], ?_⟩
  rw [weightedPolygonalSum_one, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    genPolygonal_four_eq]
  exact_mod_cast h

/-- Non-tautology witness: a single generalized pentagonal number is not universal (it omits
$3$). -/
theorem exists_not_isPolygonalUniversal :
    ∃ (m ℓ : ℕ) (a : Fin ℓ → ℕ), ¬ IsPolygonalUniversal m a :=
  ⟨5, 1, 1, fun hu ↦ not_isPolygonalRepresented_five_one_three (hu 3 (by decide))⟩

/-- **Guy's weight-sum lower bound (integer form)**: if a weighted generalized $m$-gonal sum
$\sum_{j=0}^{\ell-1} a_j p_m(x_j)$ is universal, then $m - 4 \le \sum_{j=0}^{\ell-1} a_j$ in
$\mathbb{Z}$ (unconditionally for every $m \in \mathbb{N}$). -/
theorem sub_four_le_sum_of_isPolygonalUniversal {m ℓ : ℕ} {a : Fin ℓ → ℕ}
    (hu : IsPolygonalUniversal m a) : (m : ℤ) - 4 ≤ ∑ j : Fin ℓ, (a j : ℤ) := by
  by_cases hm : m ≤ 4
  · have hnonneg : (0 : ℤ) ≤ ∑ j : Fin ℓ, (a j : ℤ) :=
      Finset.sum_nonneg fun j _ ↦ _root_.Nat.cast_nonneg (a j)
    omega
  · have _hm5 : 5 ≤ m := by omega
    rcases hu (m - 4) (by omega) with ⟨x, hx⟩
    rw [weightedPolygonalSum_def] at hx
    have hcast : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
    rw [hcast] at hx
    have hterm : ∀ j : Fin ℓ, (a j : ℤ) * genPolygonal m (x j) ≤ (a j : ℤ) := by
      intro j
      by_cases haj : a j = 0
      · simp [haj]
      · have hle_sum : (a j : ℤ) * genPolygonal m (x j) ≤ (m : ℤ) - 4 := by
          rw [← hx]
          exact Finset.single_le_sum
            (fun i _ ↦ mul_nonneg (_root_.Nat.cast_nonneg _) (genPolygonal_nonneg (by omega) (x i)))
            (Finset.mem_univ j)
        have hpx_le : genPolygonal m (x j) ≤ (m : ℤ) - 4 := by
          have haj1 : (1 : ℤ) ≤ (a j : ℤ) := by omega
          have hpx0 : 0 ≤ genPolygonal m (x j) := genPolygonal_nonneg (by omega) (x j)
          nlinarith only [hle_sum, haj1, hpx0]
        have hx01 : x j = 0 ∨ x j = 1 := by
          by_contra hne
          push Not at hne
          have hlb := sub_three_le_genPolygonal_of_ne_zero_of_ne_one (m := m) (by omega) hne.1 hne.2
          omega
        rcases hx01 with hx0 | hx1
        · rw [hx0, genPolygonal_zero, mul_zero]
          exact _root_.Nat.cast_nonneg (a j)
        · rw [hx1, genPolygonal_one, mul_one]
    calc
      (m : ℤ) - 4 = ∑ j : Fin ℓ, (a j : ℤ) * genPolygonal m (x j) := hx.symm
      _ ≤ ∑ j : Fin ℓ, (a j : ℤ) := Finset.sum_le_sum fun j _ ↦ hterm j

/-- **Guy's weight-sum lower bound (natural-number form)**: if a weighted generalized $m$-gonal
sum $\sum_{j=0}^{\ell-1} a_j p_m(x_j)$ is universal, then $m - 4 \le \sum_{j=0}^{\ell-1} a_j$. -/
theorem sub_four_le_sum_nat_of_isPolygonalUniversal {m ℓ : ℕ} {a : Fin ℓ → ℕ}
    (hu : IsPolygonalUniversal m a) : m - 4 ≤ ∑ j : Fin ℓ, a j := by
  have hint := sub_four_le_sum_of_isPolygonalUniversal hu
  have hsum : (∑ j : Fin ℓ, (a j : ℤ)) = ((∑ j : Fin ℓ, a j : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hsum] at hint
  omega

/-- **Guy's lower bound for unweighted sums**: if $\ell$ unweighted generalized $m$-gonal numbers
are universal, then $m - 4 \le \ell$. -/
theorem sub_four_le_of_isPolygonalUniversal_one {m ℓ : ℕ}
    (hu : IsPolygonalUniversal m (1 : Fin ℓ → ℕ)) : m - 4 ≤ ℓ := by
  simpa using sub_four_le_sum_nat_of_isPolygonalUniversal hu

end PaperLib.Nat

end WeightedPolygonalSums
