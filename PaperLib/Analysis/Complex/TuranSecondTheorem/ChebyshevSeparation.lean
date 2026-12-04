module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev Minimax Polynomials and Sós–Turán Modulus Separation

This module develops Chebyshev's monic polynomial minimax theorem on $[-1, 1]$ and on general
compact intervals $[a, b]$, together with the Sós–Turán separation-radius existence theorem,
prefix-cluster cutoff characterization, subproduct monotonicity bounds, low-degree concrete
witnesses ($n = 1, 2, 3$), and fixed-radius obstruction sharpness results underlying localized
complex power-sum inequalities.

Following P. Turán (1984), *On a New Method of Analysis and Its Applications*, Wiley-Interscience,
Chapters 7–8, and H. L. Montgomery (1994), *Ten Lectures on the Interface Between Analytic Number
Theory and Harmonic Analysis*, CBMS 84, AMS, Chapter 5:

1. **Chebyshev extremal nodes and $T_n$** (`TuranSecond.chebyshevExtremalNode`,
   `TuranSecond.chebyshevExtremalNode_mem_Icc`, `TuranSecond.chebyshevExtremalNode_strictAnti`,
   `TuranSecond.eval_chebyshev_T_extremalNode`, `TuranSecond.natDegree_chebyshev_T_real`,
   `TuranSecond.leadingCoeff_chebyshev_T_real`, `TuranSecond.monicChebyshevPoly`).
2. **Chebyshev's monic minimax theorem on $[-1, 1]$ and $[a, b]$**
   (`TuranSecond.chebyshevDiffPoly`, `TuranSecond.exists_extremalNode_le_abs_eval`,
   `TuranSecond.monic_minimax_unit_interval`, `TuranSecond.monic_minimax_Icc`,
   `TuranSecond.monic_inv_two_pow_smul_chebyshev_T`,
   `TuranSecond.natDegree_inv_two_pow_smul_chebyshev_T`,
   `TuranSecond.abs_eval_inv_two_pow_smul_chebyshev_T_le`, `TuranSecond.scaledExtremalNode`,
   `TuranSecond.scaledMonicChebyshevPoly`).
3. **Sós–Turán separation radius, prefix cluster cutoff, and subproduct monotonicity**
   (`TuranSecond.modulusNodalPoly`, `TuranSecond.sepClusterSize`,
   `TuranSecond.exists_separation_radius`, `TuranSecond.exists_pos_separation_radius`,
   `TuranSecond.exists_scaledNode_separation_radius`, `TuranSecond.sepClusterSize_bounds`,
   `TuranSecond.lt_sepClusterSize_iff`, `TuranSecond.sepClusterSize_le_iff`,
   `TuranSecond.r_le_one`, `TuranSecond.abs_sub_le_one_of_mem_unit`,
   `TuranSecond.abs_sub_radius_le_one`, `TuranSecond.prod_abs_sub_le_of_subset`,
   `TuranSecond.prod_abs_sub_le_subprod`).
4. **Low-degree witnesses ($n = 1, 2, 3$) and fixed-radius obstruction sharpness**
   (`TuranSecond.monicChebyshevPoly_two_eq`, `TuranSecond.monicChebyshevPoly_three_eq`,
   `TuranSecond.separation_witness_deg_one`, `TuranSecond.separation_witness_deg_two`,
   `TuranSecond.separation_witness_deg_three`,
   `TuranSecond.exists_antitone_moduli_hitting_fixed_radius`,
   `TuranSecond.exists_moduli_hitting_candidate_set`,
   `TuranSecond.monicChebyshevPoly_eq_prod_chebyshevZero`,
   `TuranSecond.exists_antitone_moduli_sharp_minimax`).

## References

* P. Turán, *On a New Method of Analysis and Its Applications*, Wiley-Interscience, New York,
  1984, Chapters 7–8.
* H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*, CBMS Regional Conference Series in Mathematics, Vol. 84, American Mathematical
  Society, Providence, RI, 1994, Chapter 5.
-/

@[expose] public section

open Polynomial Set

namespace TuranSecond

/-! ### 1. Chebyshev Extremal Nodes and First-Kind Chebyshev Polynomials -/

/-- The `q`-th Chebyshev extremal node $\cos(q \pi / n)$ (`\ref{def:chebyshev-extremal-node}`). -/
noncomputable def chebyshevExtremalNode (n q : ℕ) : ℝ :=
  Real.cos ((q : ℝ) * Real.pi / (n : ℝ))

/-- Definitional formula for `chebyshevExtremalNode` (`\ref{def:chebyshev-extremal-node}`). -/
theorem chebyshevExtremalNode_def (n q : ℕ) :
    chebyshevExtremalNode n q = Real.cos ((q : ℝ) * Real.pi / (n : ℝ)) := rfl

/-- At `q = 0`, `chebyshevExtremalNode n 0 = 1` (`\ref{def:chebyshev-extremal-node}`). -/
@[simp]
theorem chebyshevExtremalNode_zero_right (n : ℕ) : chebyshevExtremalNode n 0 = 1 := by
  simp [chebyshevExtremalNode]

/-- For `n = 0`, `chebyshevExtremalNode 0 q = 1` (`\ref{def:chebyshev-extremal-node}`). -/
@[simp]
theorem chebyshevExtremalNode_zero_left (q : ℕ) : chebyshevExtremalNode 0 q = 1 := by
  simp [chebyshevExtremalNode]

/-- Normalized monic Chebyshev polynomial $(2^{-1})^{n - 1} T_n(X)$
(`\ref{def:chebyshev-extremal-node}`). -/
noncomputable def monicChebyshevPoly (n : ℕ) : Polynomial ℝ :=
  (2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n

/-- Definitional formula for `monicChebyshevPoly` (`\ref{def:chebyshev-extremal-node}`). -/
theorem monicChebyshevPoly_def (n : ℕ) :
    monicChebyshevPoly n = (2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n := rfl

/-- At degree `0`, `monicChebyshevPoly 0 = 1` (`\ref{def:chebyshev-extremal-node}`). -/
@[simp]
theorem monicChebyshevPoly_zero : monicChebyshevPoly 0 = 1 := by
  simp [monicChebyshevPoly]

/-- At degree `1`, `monicChebyshevPoly 1 = Polynomial.X` (`\ref{def:chebyshev-extremal-node}`). -/
@[simp]
theorem monicChebyshevPoly_one : monicChebyshevPoly 1 = Polynomial.X := by
  simp [monicChebyshevPoly]

/-- Nonnegativity of `(q : ℝ) * Real.pi / (n : ℝ)` (`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_angle_nonneg (n q : ℕ) :
    0 ≤ (q : ℝ) * Real.pi / (n : ℝ) := by positivity

/-- Upper bound `(q : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi` for `0 < n` and `q ≤ n`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_angle_le_pi {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q ≤ n) :
    (q : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm Real.pi]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) Real.pi_pos.le

/-- At `q = n` for `0 < n`, `chebyshevExtremalNode n n = -1`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_self {n : ℕ} (hn : 0 < n) :
    chebyshevExtremalNode n n = -1 := by
  rw [chebyshevExtremalNode_def, mul_div_cancel_left₀ Real.pi (Nat.cast_ne_zero.mpr hn.ne'),
    Real.cos_pi]

/-- Reflection symmetry $x_{n, n - q} = -x_{n, q}$ for `0 < n` and `q ≤ n`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_sub {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q ≤ n) :
    chebyshevExtremalNode n (n - q) = -chebyshevExtremalNode n q := by
  rw [chebyshevExtremalNode_def, chebyshevExtremalNode_def, Nat.cast_sub hq, sub_mul, sub_div,
    mul_div_cancel_left₀ Real.pi (Nat.cast_ne_zero.mpr hn.ne'), Real.cos_pi_sub]

/-- Every Chebyshev extremal node `chebyshevExtremalNode n q` with `0 < n` and `q ≤ n` lies in
`Set.Icc (-1 : ℝ) 1` (`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_mem_Icc {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q ≤ n) :
    chebyshevExtremalNode n q ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [chebyshevExtremalNode_def]
  have h0 : 0 ≤ (q : ℝ) * Real.pi / (n : ℝ) := chebyshevExtremalNode_angle_nonneg n q
  have hpi : (q : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi := chebyshevExtremalNode_angle_le_pi hn hq
  have hanti := Real.strictAntiOn_cos.antitoneOn
  have hmem : (q : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi := ⟨h0, hpi⟩
  have hlo : -1 ≤ Real.cos ((q : ℝ) * Real.pi / (n : ℝ)) := by
    rw [← Real.cos_pi]
    exact hanti hmem ⟨Real.pi_pos.le, le_rfl⟩ hpi
  have hhi : Real.cos ((q : ℝ) * Real.pi / (n : ℝ)) ≤ 1 := by
    rw [← Real.cos_zero]
    exact hanti ⟨le_rfl, Real.pi_pos.le⟩ hmem h0
  exact ⟨hlo, hhi⟩

/-- Modulus bound `|chebyshevExtremalNode n q| ≤ 1` for `0 < n` and `q ≤ n`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem abs_chebyshevExtremalNode_le_one {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q ≤ n) :
    |chebyshevExtremalNode n q| ≤ 1 :=
  abs_le.mpr (chebyshevExtremalNode_mem_Icc hn hq)

/-- Strict decrease of `q ↦ chebyshevExtremalNode n q` for `0 ≤ q₁ < q₂ ≤ n` when `0 < n`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_strictAnti {n : ℕ} (hn : 0 < n) {q₁ q₂ : ℕ}
    (hq₂ : q₂ ≤ n) (hlt : q₁ < q₂) :
    chebyshevExtremalNode n q₂ < chebyshevExtremalNode n q₁ := by
  rw [chebyshevExtremalNode_def, chebyshevExtremalNode_def]
  have hmem₁ : (q₁ : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨chebyshevExtremalNode_angle_nonneg n q₁,
      chebyshevExtremalNode_angle_le_pi hn (le_trans hlt.le hq₂)⟩
  have hmem₂ : (q₂ : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨chebyshevExtremalNode_angle_nonneg n q₂, chebyshevExtremalNode_angle_le_pi hn hq₂⟩
  exact Real.strictAntiOn_cos hmem₁ hmem₂
    (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) Real.pi_pos) (Nat.cast_pos.mpr hn))

/-- Antitonicity of `chebyshevExtremalNode n` on `{0, …, n}`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_antitoneOn {n : ℕ} (hn : 0 < n) {q₁ q₂ : ℕ}
    (hq₂ : q₂ ≤ n) (hle : q₁ ≤ q₂) :
    chebyshevExtremalNode n q₂ ≤ chebyshevExtremalNode n q₁ := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · exact (chebyshevExtremalNode_strictAnti hn hq₂ hlt).le
  · exact le_rfl

/-- Injectivity of `chebyshevExtremalNode n` on `{0, …, n}`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem chebyshevExtremalNode_injOn {n : ℕ} (hn : 0 < n) {q₁ q₂ : ℕ} (hq₁ : q₁ ≤ n) (hq₂ : q₂ ≤ n)
    (heq : chebyshevExtremalNode n q₁ = chebyshevExtremalNode n q₂) : q₁ = q₂ := by
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact absurd heq (chebyshevExtremalNode_strictAnti hn hq₂ hlt).ne'
  · rfl
  · exact absurd heq (chebyshevExtremalNode_strictAnti hn hq₁ hgt).ne

/-- Every open nodal subinterval `(chebyshevExtremalNode n (q + 1), chebyshevExtremalNode n q)`
for `q + 1 ≤ n` lies in `[-1, 1]` (`\ref{lem:chebyshev-node-properties}`). -/
theorem Ioo_chebyshevExtremalNode_subset_Icc {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : q + 1 ≤ n) :
    Set.Ioo (chebyshevExtremalNode n (q + 1)) (chebyshevExtremalNode n q) ⊆
      Set.Icc (-1 : ℝ) 1 := fun _ hx =>
  ⟨le_trans (chebyshevExtremalNode_mem_Icc hn hq).1 hx.1.le,
    le_trans hx.2.le (chebyshevExtremalNode_mem_Icc hn (Nat.le_of_succ_le hq)).2⟩

/-- Pairwise disjointness of the open nodal intervals
`(chebyshevExtremalNode n (q + 1), chebyshevExtremalNode n q)` for `0 ≤ q < n`
(`\ref{lem:chebyshev-node-properties}`). -/
theorem disjoint_Ioo_chebyshevExtremalNode {n : ℕ} (hn : 0 < n) {q₁ q₂ : ℕ}
    (hq₁ : q₁ + 1 ≤ n) (hq₂ : q₂ + 1 ≤ n) (hne : q₁ ≠ q₂) :
    Disjoint
      (Set.Ioo (chebyshevExtremalNode n (q₁ + 1)) (chebyshevExtremalNode n q₁))
      (Set.Ioo (chebyshevExtremalNode n (q₂ + 1)) (chebyshevExtremalNode n q₂)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨hx₁, hx₂⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : q₁ + 1 ≤ q₂ := hlt
    have hle_node : chebyshevExtremalNode n q₂ ≤ chebyshevExtremalNode n (q₁ + 1) :=
      chebyshevExtremalNode_antitoneOn hn (Nat.le_of_succ_le hq₂) hstep
    linarith [hx₁.1, hx₂.2]
  · have hstep : q₂ + 1 ≤ q₁ := hgt
    have hle_node : chebyshevExtremalNode n q₁ ≤ chebyshevExtremalNode n (q₂ + 1) :=
      chebyshevExtremalNode_antitoneOn hn (Nat.le_of_succ_le hq₁) hstep
    linarith [hx₂.1, hx₁.2]

/-- Evaluating the first-kind Chebyshev polynomial `Polynomial.Chebyshev.T ℝ n` at the `q`-th
extremal node yields `(-1 : ℝ) ^ q` (`\ref{lem:chebyshev-poly-basic}`). -/
theorem eval_chebyshev_T_extremalNode {n : ℕ} (hn : 0 < n) (q : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval (chebyshevExtremalNode n q) = (-1 : ℝ) ^ q := by
  rw [chebyshevExtremalNode_def, Polynomial.Chebyshev.T_real_cos]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hangle : (n : ℤ) * ((q : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ) * Real.pi := by
    rw [Int.cast_natCast, mul_div_cancel₀ _ hn_ne]
  rw [hangle, Real.cos_nat_mul_pi]

/-- The degree of `Polynomial.Chebyshev.T ℝ n` over `ℝ` equals `n`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem natDegree_chebyshev_T_real (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).natDegree = n := by
  rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]

/-- For `0 < n`, twice the leading coefficient of `Polynomial.Chebyshev.T ℝ n` equals `2 ^ n`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem two_mul_leadingCoeff_chebyshev_T_real {n : ℕ} (hn : 0 < n) :
    2 * (Polynomial.Chebyshev.T ℝ n).leadingCoeff = (2 : ℝ) ^ n := by
  rw [Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast, ← pow_succ']
  exact congrArg ((2 : ℝ) ^ ·) (Nat.sub_add_cancel (Nat.one_le_of_lt hn))

/-- For `0 < n`, the leading coefficient of `Polynomial.Chebyshev.T ℝ n` equals `(2 : ℝ) ^ (n - 1)`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem leadingCoeff_chebyshev_T_real {n : ℕ} (hn : 0 < n) :
    (Polynomial.Chebyshev.T ℝ n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  have htwo : 2 * (Polynomial.Chebyshev.T ℝ n).leadingCoeff = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [two_mul_leadingCoeff_chebyshev_T_real hn, ← pow_succ']
    exact congrArg ((2 : ℝ) ^ ·) (Nat.sub_add_cancel (Nat.one_le_of_lt hn)).symm
  exact mul_left_cancel₀ two_ne_zero htwo

/-- On `[-1, 1]`, `Polynomial.Chebyshev.T ℝ n` takes values in `[-1, 1]`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem eval_chebyshev_T_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Polynomial.Chebyshev.T ℝ n).eval x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← Real.cos_arccos hx.1 hx.2, Polynomial.Chebyshev.T_real_cos]
  exact Real.cos_mem_Icc _

/-- Uniform bound `|(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1` for `x ∈ Set.Icc (-1 : ℝ) 1`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem abs_eval_chebyshev_T_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ n).eval x| ≤ 1 :=
  abs_le.mpr (eval_chebyshev_T_mem_Icc n hx)

/-- Pointwise evaluation formula for `TuranSecond.monicChebyshevPoly`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem eval_monicChebyshevPoly (n : ℕ) (x : ℝ) :
    (monicChebyshevPoly n).eval x =
      (1 / 2 : ℝ) ^ (n - 1) * (Polynomial.Chebyshev.T ℝ n).eval x := by
  rw [monicChebyshevPoly_def, Polynomial.eval_smul, smul_eq_mul, one_div]

/-- The degree of `monicChebyshevPoly n` equals `n` (`\ref{lem:chebyshev-poly-basic}`). -/
theorem natDegree_monicChebyshevPoly (n : ℕ) :
    (monicChebyshevPoly n).natDegree = n := by
  rw [monicChebyshevPoly_def, Polynomial.smul_eq_C_mul]
  have hpow_ne : (2 : ℝ)⁻¹ ^ (n - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero two_ne_zero)
  rw [Polynomial.natDegree_C_mul hpow_ne, natDegree_chebyshev_T_real]

/-- For every `n : ℕ`, `monicChebyshevPoly n` is monic (`\ref{lem:chebyshev-poly-basic}`). -/
theorem monic_monicChebyshevPoly (n : ℕ) : (monicChebyshevPoly n).Monic := by
  rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, natDegree_monicChebyshevPoly,
    monicChebyshevPoly_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hcoeff : (Polynomial.Chebyshev.T ℝ n).coeff (Polynomial.Chebyshev.T ℝ n).natDegree =
      (2 : ℝ) ^ (n - 1) := by
    rw [Polynomial.coeff_natDegree, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  rw [natDegree_chebyshev_T_real] at hcoeff
  rw [hcoeff, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]

/-- Uniform bound `|(monicChebyshevPoly n).eval x| ≤ (1 / 2) ^ (n - 1)` on `[-1, 1]`
(`\ref{lem:chebyshev-poly-basic}`). -/
theorem abs_eval_monicChebyshevPoly_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(monicChebyshevPoly n).eval x| ≤ (1 / 2 : ℝ) ^ (n - 1) := by
  rw [eval_monicChebyshevPoly, abs_mul]
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (n - 1) := by positivity
  rw [abs_of_nonneg hpow_nonneg]
  exact mul_le_of_le_one_right hpow_nonneg (abs_eval_chebyshev_T_le_one n hx)

/-- At every Chebyshev extremal node, `|(monicChebyshevPoly n).eval (chebyshevExtremalNode n q)|`
attains `(1 / 2) ^ (n - 1)` (`\ref{lem:chebyshev-poly-basic}`). -/
theorem abs_eval_monicChebyshevPoly_extremalNode {n : ℕ} (hn : 0 < n) (q : ℕ) :
    |(monicChebyshevPoly n).eval (chebyshevExtremalNode n q)| = (1 / 2 : ℝ) ^ (n - 1) := by
  rw [eval_monicChebyshevPoly, eval_chebyshev_T_extremalNode hn q, abs_mul, abs_neg_one_pow,
    mul_one]
  exact abs_of_nonneg (by positivity)

/-! ### 2. Chebyshev's Monic Polynomial Minimax Theorem on `[-1, 1]` and `[a, b]` -/

/-- Scaled Chebyshev comparison polynomial $Q(X) = 2^{n - 1} P(X) - T_n(X)$, chosen so the
degree-`n` term cancels whenever `P` is monic of degree `n` (`\ref{lem:chebyshev-ivt-roots}`). -/
noncomputable def chebyshevDiffPoly (n : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ) ^ (n - 1)) * P - Polynomial.Chebyshev.T ℝ n

/-- Definitional formula for `chebyshevDiffPoly` (`\ref{lem:chebyshev-ivt-roots}`). -/
theorem chebyshevDiffPoly_def (n : ℕ) (P : Polynomial ℝ) :
    chebyshevDiffPoly n P = Polynomial.C ((2 : ℝ) ^ (n - 1)) * P - Polynomial.Chebyshev.T ℝ n :=
  rfl

/-- Evaluation formula for `chebyshevDiffPoly` (`\ref{lem:chebyshev-ivt-roots}`). -/
theorem eval_chebyshevDiffPoly (n : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    (chebyshevDiffPoly n P).eval x =
      (2 : ℝ) ^ (n - 1) * P.eval x - (Polynomial.Chebyshev.T ℝ n).eval x := by
  simp [chebyshevDiffPoly]

/-- Helper lemma: subtracting two real polynomials of degree `n` with equal degree-`n` coefficients
yields `0` or a polynomial of `natDegree < n`. -/
private lemma sub_eq_zero_or_natDegree_lt {n : ℕ} {A B : Polynomial ℝ}
    (hdegA : A.natDegree ≤ n) (hdegB : B.natDegree ≤ n) (hcoeff : A.coeff n = B.coeff n) :
    A - B = 0 ∨ (A - B).natDegree < n := by
  by_cases hzero : A - B = 0
  · exact Or.inl hzero
  · right
    by_contra hnot_lt
    have hle : n ≤ (A - B).natDegree := Nat.le_of_not_lt hnot_lt
    have hcoeff0 : ∀ k : ℕ, n ≤ k → (A - B).coeff k = 0 := by
      intro k hk
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact sub_eq_zero.mpr hcoeff
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegA.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdegB.trans_lt hgt), sub_self]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hzero) (hcoeff0 _ hle)

/-- When `P` is monic of degree `n`, the scaled comparison polynomial `chebyshevDiffPoly n P` either
vanishes identically or has degree strictly less than `n` (`\ref{lem:chebyshev-ivt-roots}`). -/
theorem chebyshevDiffPoly_eq_zero_or_natDegree_lt {n : ℕ} (P : Polynomial ℝ)
    (hmon : P.Monic) (hdeg : P.natDegree = n) :
    chebyshevDiffPoly n P = 0 ∨ (chebyshevDiffPoly n P).natDegree < n := by
  rw [chebyshevDiffPoly_def]
  refine sub_eq_zero_or_natDegree_lt (Polynomial.natDegree_C_mul_le _ _ |>.trans hdeg.le)
    (natDegree_chebyshev_T_real n).le ?_
  have hP_c : P.coeff P.natDegree = 1 := Polynomial.coeff_natDegree.trans hmon.leadingCoeff
  rw [hdeg] at hP_c
  have hT_c : (Polynomial.Chebyshev.T ℝ n).coeff (Polynomial.Chebyshev.T ℝ n).natDegree =
      (2 : ℝ) ^ (n - 1) := by
    rw [Polynomial.coeff_natDegree, Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  rw [natDegree_chebyshev_T_real] at hT_c
  rw [Polynomial.coeff_C_mul, hP_c, hT_c, mul_one]

/-- If `|P.eval (chebyshevExtremalNode n q)| < (1 / 2) ^ (n - 1)`, then `chebyshevDiffPoly n P`
has strict sign `(-1) ^ (q + 1)` at `chebyshevExtremalNode n q`, expressed parity-uniformly as
`(-1) ^ q * (chebyshevDiffPoly n P).eval (chebyshevExtremalNode n q) < 0`
(`\ref{lem:chebyshev-ivt-roots}`). -/
theorem neg_one_pow_mul_eval_chebyshevDiffPoly_lt_zero {n : ℕ} (hn : 0 < n) (P : Polynomial ℝ)
    (q : ℕ) (hstrict : |P.eval (chebyshevExtremalNode n q)| < (1 / 2 : ℝ) ^ (n - 1)) :
    (-1 : ℝ) ^ q * (chebyshevDiffPoly n P).eval (chebyshevExtremalNode n q) < 0 := by
  rw [eval_chebyshevDiffPoly, eval_chebyshev_T_extremalNode hn q]
  have hpow_pos : 0 < (2 : ℝ) ^ (n - 1) := by positivity
  have hscaled_abs : |(2 : ℝ) ^ (n - 1) * P.eval (chebyshevExtremalNode n q)| < 1 := by
    rw [abs_mul, abs_of_pos hpow_pos]
    calc
      (2 : ℝ) ^ (n - 1) * |P.eval (chebyshevExtremalNode n q)|
          < (2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) ^ (n - 1) :=
            mul_lt_mul_of_pos_left hstrict hpow_pos
      _ = (2 * (1 / 2 : ℝ)) ^ (n - 1) := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  have hprod_abs :
      |(-1 : ℝ) ^ q * ((2 : ℝ) ^ (n - 1) * P.eval (chebyshevExtremalNode n q))| < 1 := by
    rwa [abs_mul, abs_neg_one_pow, one_mul]
  have hprod_lt_one :
      (-1 : ℝ) ^ q * ((2 : ℝ) ^ (n - 1) * P.eval (chebyshevExtremalNode n q)) < 1 :=
    (abs_lt.mp hprod_abs).2
  have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ q * ((2 : ℝ) ^ (n - 1) * P.eval (chebyshevExtremalNode n q) - (-1 : ℝ) ^ q)
        = (-1 : ℝ) ^ q * ((2 : ℝ) ^ (n - 1) * P.eval (chebyshevExtremalNode n q)) -
            (-1 : ℝ) ^ q * (-1 : ℝ) ^ q := mul_sub _ _ _
    _ = (-1 : ℝ) ^ q * ((2 : ℝ) ^ (n - 1) * P.eval (chebyshevExtremalNode n q)) - 1 := by
          rw [hsq]
    _ < 0 := sub_neg.mpr hprod_lt_one

/-- Strict sub-minimax values at consecutive Chebyshev extremal nodes `q` and `q + 1` force a root
of `chebyshevDiffPoly n P` inside the open interval
`(chebyshevExtremalNode n (q + 1), chebyshevExtremalNode n q)` (`\ref{lem:chebyshev-ivt-roots}`). -/
theorem exists_root_chebyshevDiffPoly_in_Ioo {n : ℕ} (hn : 0 < n) (P : Polynomial ℝ)
    {q : ℕ} (hq : q + 1 ≤ n)
    (hstrict_q : |P.eval (chebyshevExtremalNode n q)| < (1 / 2 : ℝ) ^ (n - 1))
    (hstrict_succ : |P.eval (chebyshevExtremalNode n (q + 1))| < (1 / 2 : ℝ) ^ (n - 1)) :
    ∃ r ∈ Set.Ioo (chebyshevExtremalNode n (q + 1)) (chebyshevExtremalNode n q),
      (chebyshevDiffPoly n P).eval r = 0 := by
  set a := chebyshevExtremalNode n (q + 1)
  set b := chebyshevExtremalNode n q
  set Q := chebyshevDiffPoly n P
  have hab : a < b := chebyshevExtremalNode_strictAnti hn hq (Nat.lt_succ_self q)
  have hsign_b : (-1 : ℝ) ^ q * Q.eval b < 0 :=
    neg_one_pow_mul_eval_chebyshevDiffPoly_lt_zero hn P q hstrict_q
  have hsign_a : (-1 : ℝ) ^ (q + 1) * Q.eval a < 0 :=
    neg_one_pow_mul_eval_chebyshevDiffPoly_lt_zero hn P (q + 1) hstrict_succ
  have hcont : ContinuousOn (fun x : ℝ => Q.eval x) (Set.Icc a b) :=
    Q.continuous.continuousOn
  rcases Nat.even_or_odd q with heven | hodd
  · have hpow_q : (-1 : ℝ) ^ q = 1 := heven.neg_one_pow
    have hpow_succ : (-1 : ℝ) ^ (q + 1) = -1 := by rw [pow_succ, hpow_q, one_mul]
    rw [hpow_q, one_mul] at hsign_b
    rw [hpow_succ, neg_one_mul, neg_lt_zero] at hsign_a
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hsign_b.le, hsign_a.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 (fun h => hsign_a.ne' (h ▸ hr_eq)),
      lt_of_le_of_ne hr_mem.2 (fun h => hsign_b.ne (h ▸ hr_eq))⟩, hr_eq⟩
  · have hpow_q : (-1 : ℝ) ^ q = -1 := hodd.neg_one_pow
    have hpow_succ : (-1 : ℝ) ^ (q + 1) = 1 := by
      rw [pow_succ, hpow_q]
      norm_num
    rw [hpow_q, neg_one_mul, neg_lt_zero] at hsign_b
    rw [hpow_succ, one_mul] at hsign_a
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hab.le hcont ⟨hsign_a.le, hsign_b.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr_mem.1 (fun h => hsign_a.ne (h ▸ hr_eq)),
      lt_of_le_of_ne hr_mem.2 (fun h => hsign_b.ne' (h ▸ hr_eq))⟩, hr_eq⟩

/-- Helper root-counting lemma: if a polynomial `Q : Polynomial ℝ` with `Q = 0 ∨ Q.natDegree < n`
vanishes at `n` strictly decreasing points `z : Fin n → ℝ`, then `Q = 0`. -/
private lemma eq_zero_of_strictAnti_roots {n : ℕ} {Q : Polynomial ℝ}
    (hdeg : Q = 0 ∨ Q.natDegree < n) {z : Fin n → ℝ} (hanti : StrictAnti z)
    (hroots : ∀ k : Fin n, Q.eval (z k) = 0) :
    Q = 0 := by
  rcases hdeg with hzero | hlt
  · exact hzero
  · by_contra hQ_ne
    have hinj : Function.Injective z := hanti.injective
    let S : Finset ℝ := Finset.univ.image z
    have hcard_S : S.card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hsub : S.val ≤ Q.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro x hx
      have hx_fin : x ∈ S := hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_fin
      exact (Polynomial.mem_roots hQ_ne).mpr (hroots k)
    have hcard_le : S.card ≤ Q.roots.card := Multiset.card_le_card hsub
    have hroots_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega

/-- **Discrete Chebyshev `(n + 1)`-Node Minimax Theorem**: for every monic real polynomial `P` of
degree `n > 0`, at least one of the `n + 1` Chebyshev extremal nodes `chebyshevExtremalNode n q`
(`0 ≤ q ≤ n`) satisfies `(1 / 2 : ℝ) ^ (n - 1) ≤ |P.eval (chebyshevExtremalNode n q)|`
(`\ref{thm:monic-minimax-unit}`). -/
theorem exists_extremalNode_le_abs_eval {n : ℕ} (hn : 0 < n) (P : Polynomial ℝ)
    (hmon : P.Monic) (hdeg : P.natDegree = n) :
    ∃ q : ℕ, q ≤ n ∧ (1 / 2 : ℝ) ^ (n - 1) ≤ |P.eval (chebyshevExtremalNode n q)| := by
  by_contra hcontra
  push Not at hcontra
  have hexists : ∀ k : Fin n,
      ∃ r ∈ Set.Ioo (chebyshevExtremalNode n ((k : ℕ) + 1)) (chebyshevExtremalNode n (k : ℕ)),
        (chebyshevDiffPoly n P).eval r = 0 := by
    intro k
    exact exists_root_chebyshevDiffPoly_in_Ioo hn P k.isLt
      (hcontra (k : ℕ) k.isLt.le) (hcontra ((k : ℕ) + 1) k.isLt)
  let z : Fin n → ℝ := fun k => Classical.choose (hexists k)
  have hz_spec : ∀ k : Fin n,
      z k ∈ Set.Ioo (chebyshevExtremalNode n ((k : ℕ) + 1)) (chebyshevExtremalNode n (k : ℕ)) ∧
        (chebyshevDiffPoly n P).eval (z k) = 0 :=
    fun k => Classical.choose_spec (hexists k)
  have hz_anti : StrictAnti z := by
    intro k₁ k₂ hklt
    have hstep : (k₁ : ℕ) + 1 ≤ (k₂ : ℕ) := hklt
    have hnode_le :
        chebyshevExtremalNode n (k₂ : ℕ) ≤ chebyshevExtremalNode n ((k₁ : ℕ) + 1) :=
      chebyshevExtremalNode_antitoneOn hn k₂.isLt.le hstep
    exact lt_of_lt_of_le (hz_spec k₂).1.2 (le_trans hnode_le (hz_spec k₁).1.1.le)
  have hQ_zero : chebyshevDiffPoly n P = 0 :=
    eq_zero_of_strictAnti_roots (chebyshevDiffPoly_eq_zero_or_natDegree_lt P hmon hdeg)
      hz_anti (fun k => (hz_spec k).2)
  have hsign0 : (-1 : ℝ) ^ 0 * (chebyshevDiffPoly n P).eval (chebyshevExtremalNode n 0) < 0 :=
    neg_one_pow_mul_eval_chebyshevDiffPoly_lt_zero hn P 0 (hcontra 0 (Nat.zero_le n))
  rw [hQ_zero, Polynomial.eval_zero, mul_zero] at hsign0
  exact lt_irrefl 0 hsign0

/-- **Chebyshev's Monic Minimax Theorem on `[-1, 1]`**: every monic real polynomial `P` of degree
`n > 0` attains modulus at least `(1 / 2 : ℝ) ^ (n - 1)` at some point `x ∈ Set.Icc (-1 : ℝ) 1`
(`\ref{thm:monic-minimax-unit}`). -/
theorem monic_minimax_unit_interval {n : ℕ} (hn : 0 < n) (P : Polynomial ℝ)
    (hmon : P.Monic) (hdeg : P.natDegree = n) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, (1 / 2 : ℝ) ^ (n - 1) ≤ |P.eval x| := by
  obtain ⟨q, hq, hbound⟩ := exists_extremalNode_le_abs_eval hn P hmon hdeg
  exact ⟨chebyshevExtremalNode n q, chebyshevExtremalNode_mem_Icc hn hq, hbound⟩

/-- Sharpness of `monic_minimax_unit_interval`: `(2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n`
is monic (`\ref{thm:monic-minimax-unit}`). -/
theorem monic_inv_two_pow_smul_chebyshev_T (n : ℕ) :
    ((2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n).Monic := monic_monicChebyshevPoly n

/-- Sharpness of `monic_minimax_unit_interval`: `(2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n`
has `natDegree` equal to `n` (`\ref{thm:monic-minimax-unit}`). -/
theorem natDegree_inv_two_pow_smul_chebyshev_T (n : ℕ) :
    ((2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n).natDegree = n :=
  natDegree_monicChebyshevPoly n

/-- Sharpness of `monic_minimax_unit_interval`: uniform bound `(1 / 2) ^ (n - 1)` on `[-1, 1]`
(`\ref{thm:monic-minimax-unit}`). -/
theorem abs_eval_inv_two_pow_smul_chebyshev_T_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |((2 : ℝ)⁻¹ ^ (n - 1) • Polynomial.Chebyshev.T ℝ n).eval x| ≤ (1 / 2 : ℝ) ^ (n - 1) :=
  abs_eval_monicChebyshevPoly_le n hx

/-! ### 3. Affine-Scaled Monic Minimax Theorem on `[a, b]` -/

/-- Affine-rescaled Chebyshev extremal node $((b - a) / 2) \cos(q \pi / n) + (a + b) / 2$ on
`[a, b]` (`\ref{thm:monic-minimax-icc}`). -/
noncomputable def scaledExtremalNode (n : ℕ) (a b : ℝ) (q : ℕ) : ℝ :=
  ((b - a) / 2) * chebyshevExtremalNode n q + (a + b) / 2

/-- Definitional formula for `scaledExtremalNode` (`\ref{thm:monic-minimax-icc}`). -/
theorem scaledExtremalNode_def (n : ℕ) (a b : ℝ) (q : ℕ) :
    scaledExtremalNode n a b q = ((b - a) / 2) * chebyshevExtremalNode n q + (a + b) / 2 := rfl

/-- At `q = 0`, `scaledExtremalNode n a b 0 = b` (`\ref{thm:monic-minimax-icc}`). -/
@[simp]
theorem scaledExtremalNode_zero_right (n : ℕ) (a b : ℝ) : scaledExtremalNode n a b 0 = b := by
  rw [scaledExtremalNode_def, chebyshevExtremalNode_zero_right]
  ring

/-- For `0 < n`, `a ≤ b`, and `q ≤ n`, `scaledExtremalNode n a b q ∈ Set.Icc a b`
(`\ref{thm:monic-minimax-icc}`). -/
theorem scaledExtremalNode_mem_Icc {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b)
    {q : ℕ} (hq : q ≤ n) :
    scaledExtremalNode n a b q ∈ Set.Icc a b := by
  rw [scaledExtremalNode_def]
  have hx := chebyshevExtremalNode_mem_Icc hn hq
  have hs : 0 ≤ (b - a) / 2 := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 hs],
    by linarith [mul_le_mul_of_nonneg_left hx.2 hs]⟩

/-- For `0 < n`, `a < b`, and `q₁ < q₂ ≤ n`, `scaledExtremalNode n a b` is strictly decreasing
(`\ref{thm:monic-minimax-icc}`). -/
theorem scaledExtremalNode_strictAnti {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a < b)
    {q₁ q₂ : ℕ} (hq₂ : q₂ ≤ n) (hlt : q₁ < q₂) :
    scaledExtremalNode n a b q₂ < scaledExtremalNode n a b q₁ := by
  rw [scaledExtremalNode_def, scaledExtremalNode_def]
  have hs : 0 < (b - a) / 2 := by linarith
  linarith [mul_lt_mul_of_pos_left (chebyshevExtremalNode_strictAnti hn hq₂ hlt) hs]

private lemma half_len_pow_mul_inv_two_pow {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    ((b - a) / 2) ^ n * (1 / 2 : ℝ) ^ (n - 1) = 2 * ((b - a) / 4) ^ n := by
  have hk : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hn)
  have hpow : ((b - a) / 2) ^ ((n - 1) + 1) = ((b - a) / 2) ^ (n - 1) * ((b - a) / 2) :=
    pow_succ _ _
  rw [hk] at hpow
  calc
    ((b - a) / 2) ^ n * (1 / 2 : ℝ) ^ (n - 1)
        = (((b - a) / 2) ^ (n - 1) * ((b - a) / 2)) * (1 / 2 : ℝ) ^ (n - 1) := by rw [hpow]
    _ = (((b - a) / 2) * (1 / 2 : ℝ)) ^ (n - 1) * ((b - a) / 2) := by
          rw [mul_pow]
          ring
    _ = 2 * (((b - a) / 4) ^ (n - 1) * ((b - a) / 4)) := by ring
    _ = 2 * ((b - a) / 4) ^ n := by rw [← pow_succ, hk]

private lemma monic_and_natDegree_affine_pullback {n : ℕ} {P : Polynomial ℝ}
    (hmon : P.Monic) (hdeg : P.natDegree = n) {s : ℝ} (hs : s ≠ 0) (m : ℝ) :
    ((s ^ n)⁻¹ • P.comp (Polynomial.C s * Polynomial.X + Polynomial.C m)).Monic ∧
      ((s ^ n)⁻¹ • P.comp (Polynomial.C s * Polynomial.X + Polynomial.C m)).natDegree = n := by
  set L : Polynomial ℝ := Polynomial.C s * Polynomial.X + Polynomial.C m
  have hL_deg : L.natDegree = 1 := by
    have hadd := Polynomial.natDegree_add_C (p := Polynomial.C s * Polynomial.X) (a := m)
    simpa [L] using hadd.trans (Polynomial.natDegree_C_mul_X s hs)
  have hL_lead : L.leadingCoeff = s := by
    rw [← Polynomial.coeff_natDegree, hL_deg]
    simp [L]
  have hcomp_deg : (P.comp L).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdeg, hL_deg, mul_one]
  have hcomp_lead : (P.comp L).leadingCoeff = s ^ n := by
    rw [Polynomial.leadingCoeff_comp (by omega : L.natDegree ≠ 0), hmon.leadingCoeff,
      hL_lead, hdeg, one_mul]
  have hsn_ne : (s ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hs)
  have hsmul_deg : ((s ^ n)⁻¹ • P.comp L).natDegree = n := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hsn_ne, hcomp_deg]
  have hcomp_coeff : (P.comp L).coeff (P.comp L).natDegree = s ^ n :=
    Polynomial.coeff_natDegree.trans hcomp_lead
  rw [hcomp_deg] at hcomp_coeff
  have hsmul_mon : ((s ^ n)⁻¹ • P.comp L).Monic := by
    rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, hsmul_deg,
      AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, hcomp_coeff]
    exact inv_mul_cancel₀ (pow_ne_zero n hs)
  exact ⟨hsmul_mon, hsmul_deg⟩

/-- **Discrete Affine-Scaled Chebyshev `(n + 1)`-Node Minimax Theorem**: for `0 < n`, `a ≤ b`,
and any monic polynomial `P : Polynomial ℝ` of degree `n`, at least one of the `n + 1` scaled
Chebyshev nodes `scaledExtremalNode n a b q` (`0 ≤ q ≤ n`) satisfies
`2 * ((b - a) / 4) ^ n ≤ |P.eval (scaledExtremalNode n a b q)|`
(`\ref{thm:monic-minimax-icc}`). -/
theorem exists_scaledExtremalNode_le_abs_eval {n : ℕ} (hn : 0 < n) (a b : ℝ) (hab : a ≤ b)
    (P : Polynomial ℝ) (hmon : P.Monic) (hdeg : P.natDegree = n) :
    ∃ q : ℕ, q ≤ n ∧ 2 * ((b - a) / 4) ^ n ≤ |P.eval (scaledExtremalNode n a b q)| := by
  rcases lt_or_eq_of_le hab with hab_lt | rfl
  · set s : ℝ := (b - a) / 2
    set m : ℝ := (a + b) / 2
    have hs_pos : 0 < s := by
      change 0 < (b - a) / 2
      linarith
    set R : Polynomial ℝ :=
      (s ^ n)⁻¹ • P.comp (Polynomial.C s * Polynomial.X + Polynomial.C m)
    obtain ⟨hR_mon, hR_deg⟩ :=
      monic_and_natDegree_affine_pullback hmon hdeg hs_pos.ne' m
    obtain ⟨q, hq, hbound⟩ := exists_extremalNode_le_abs_eval hn R hR_mon hR_deg
    refine ⟨q, hq, ?_⟩
    have hReval :
        R.eval (chebyshevExtremalNode n q) =
          (s ^ n)⁻¹ * P.eval (scaledExtremalNode n a b q) := by
      simp [R, scaledExtremalNode_def, s, m, Polynomial.eval_comp]
    have hsn_pos : 0 < s ^ n := pow_pos hs_pos n
    have habs_R :
        |R.eval (chebyshevExtremalNode n q)| =
          (s ^ n)⁻¹ * |P.eval (scaledExtremalNode n a b q)| := by
      rw [hReval, abs_mul, abs_of_pos (inv_pos.mpr hsn_pos)]
    rw [habs_R] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound hsn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hsn_pos.ne', one_mul] at hmul
    rwa [half_len_pow_mul_inv_two_pow hn a b] at hmul
  · refine ⟨0, Nat.zero_le n, ?_⟩
    have hzero : 2 * ((a - a) / 4 : ℝ) ^ n = 0 := by
      rw [sub_self, zero_div, zero_pow hn.ne', mul_zero]
    rw [hzero]
    exact abs_nonneg _

/-- **Affine-Scaled Monic Minimax Theorem on `[a, b]`**: for `0 < n`, `a ≤ b`, and any monic
real polynomial `P` of degree `n`, there exists `t ∈ Set.Icc a b` such that
`2 * ((b - a) / 4) ^ n ≤ |P.eval t|` (`\ref{thm:monic-minimax-icc}`). -/
theorem monic_minimax_Icc {n : ℕ} (hn : 0 < n) (a b : ℝ) (hab : a ≤ b)
    (P : Polynomial ℝ) (hmon : P.Monic) (hdeg : P.natDegree = n) :
    ∃ t ∈ Set.Icc a b, 2 * ((b - a) / 4) ^ n ≤ |P.eval t| := by
  obtain ⟨q, hq, hbound⟩ := exists_scaledExtremalNode_le_abs_eval hn a b hab P hmon hdeg
  exact ⟨scaledExtremalNode n a b q, scaledExtremalNode_mem_Icc hn hab hq, hbound⟩

/-- The affine-rescaled monic Chebyshev polynomial on `[a, b]` (for `a < b`), defined by pulling
`monicChebyshevPoly n` back from `[-1, 1]` along `t ↦ (2 / (b - a)) * (t - (a + b) / 2)`
(`\ref{thm:monic-minimax-icc}`). -/
noncomputable def scaledMonicChebyshevPoly (n : ℕ) (a b : ℝ) : Polynomial ℝ :=
  (((b - a) / 2) ^ n) •
    (monicChebyshevPoly n).comp
      (Polynomial.C (((b - a) / 2)⁻¹) * Polynomial.X +
        Polynomial.C (-((a + b) / 2) * ((b - a) / 2)⁻¹))

private lemma monic_and_natDegree_scaledMonicChebyshevPoly (n : ℕ) {a b : ℝ} (hab : a < b) :
    (scaledMonicChebyshevPoly n a b).Monic ∧
      (scaledMonicChebyshevPoly n a b).natDegree = n := by
  have hs_ne : (b - a) / 2 ≠ 0 := by linarith
  have hinv_inv : ((((b - a) / 2)⁻¹) ^ n)⁻¹ = ((b - a) / 2) ^ n := by rw [inv_pow, inv_inv]
  have hpull := monic_and_natDegree_affine_pullback (monic_monicChebyshevPoly n)
    (natDegree_monicChebyshevPoly n) (inv_ne_zero hs_ne) (-((a + b) / 2) * ((b - a) / 2)⁻¹)
  rwa [hinv_inv] at hpull

/-- For `a < b`, `scaledMonicChebyshevPoly n a b` is monic (`\ref{thm:monic-minimax-icc}`). -/
theorem monic_scaledMonicChebyshevPoly (n : ℕ) {a b : ℝ} (hab : a < b) :
    (scaledMonicChebyshevPoly n a b).Monic :=
  (monic_and_natDegree_scaledMonicChebyshevPoly n hab).1

/-- For `a < b`, `scaledMonicChebyshevPoly n a b` has degree `n` (`\ref{thm:monic-minimax-icc}`). -/
theorem natDegree_scaledMonicChebyshevPoly (n : ℕ) {a b : ℝ} (hab : a < b) :
    (scaledMonicChebyshevPoly n a b).natDegree = n :=
  (monic_and_natDegree_scaledMonicChebyshevPoly n hab).2

/-- Sharpness of `monic_minimax_Icc`: for `0 < n` and `a < b`, `scaledMonicChebyshevPoly n a b`
never exceeds `2 * ((b - a) / 4) ^ n` on `[a, b]` (`\ref{thm:monic-minimax-icc}`). -/
theorem abs_eval_scaledMonicChebyshevPoly_le {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |(scaledMonicChebyshevPoly n a b).eval t| ≤ 2 * ((b - a) / 4) ^ n := by
  set s : ℝ := (b - a) / 2
  set m : ℝ := (a + b) / 2
  have hs_pos : 0 < s := by linarith [show s = (b - a) / 2 from rfl]
  set u : ℝ := s⁻¹ * t + -m * s⁻¹
  have hu_eq : u = (t - m) / s := by
    rw [div_eq_mul_inv, sub_mul]
    ring
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [hu_eq, Set.mem_Icc, le_div_iff₀ hs_pos, div_le_iff₀ hs_pos]
    exact ⟨by linarith [ht.1, show s = (b - a) / 2 from rfl, show m = (a + b) / 2 from rfl],
      by linarith [ht.2, show s = (b - a) / 2 from rfl, show m = (a + b) / 2 from rfl]⟩
  have heval :
      (scaledMonicChebyshevPoly n a b).eval t = s ^ n * (monicChebyshevPoly n).eval u := by
    simp [scaledMonicChebyshevPoly, s, m, u, Polynomial.eval_comp]
  rw [heval, abs_mul, abs_of_pos (pow_pos hs_pos n)]
  have hunit := abs_eval_monicChebyshevPoly_le n hu_mem
  calc
    s ^ n * |(monicChebyshevPoly n).eval u|
        ≤ s ^ n * (1 / 2 : ℝ) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hunit (pow_nonneg hs_pos.le n)
    _ = 2 * ((b - a) / 4) ^ n := half_len_pow_mul_inv_two_pow hn a b

/-! ### 4. Modulus Nodal Polynomial and Sós–Turán Separation Radius -/

/-- Monic nodal polynomial $\prod_{j : \mathrm{Fin}\,n} (X - r_j)$ associated with `r : Fin n → ℝ`
(`\ref{def:sep-cluster-size}`). -/
noncomputable def modulusNodalPoly {n : ℕ} (r : Fin n → ℝ) : Polynomial ℝ :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (r j))

/-- Definitional formula for `modulusNodalPoly` (`\ref{def:sep-cluster-size}`). -/
theorem modulusNodalPoly_def {n : ℕ} (r : Fin n → ℝ) :
    modulusNodalPoly r = ∏ j : Fin n, (Polynomial.X - Polynomial.C (r j)) := rfl

/-- For `n = 0`, `modulusNodalPoly r = 1` (`\ref{def:sep-cluster-size}`). -/
@[simp]
theorem modulusNodalPoly_empty (r : Fin 0 → ℝ) : modulusNodalPoly r = 1 := by
  simp [modulusNodalPoly]

/-- Pointwise evaluation of `modulusNodalPoly r` (`\ref{def:sep-cluster-size}`). -/
theorem eval_modulusNodalPoly {n : ℕ} (r : Fin n → ℝ) (x : ℝ) :
    (modulusNodalPoly r).eval x = ∏ j : Fin n, (x - r j) := by
  rw [modulusNodalPoly_def, Polynomial.eval_prod]
  exact Finset.prod_congr rfl (fun j _ => by simp)

/-- Absolute value of `(modulusNodalPoly r).eval x` (`\ref{def:sep-cluster-size}`). -/
theorem abs_eval_modulusNodalPoly {n : ℕ} (r : Fin n → ℝ) (x : ℝ) :
    |(modulusNodalPoly r).eval x| = ∏ j : Fin n, |x - r j| := by
  rw [eval_modulusNodalPoly, Finset.abs_prod]

/-- Every `modulusNodalPoly r` is monic (`\ref{def:sep-cluster-size}`). -/
theorem monic_modulusNodalPoly {n : ℕ} (r : Fin n → ℝ) : (modulusNodalPoly r).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (r j))

/-- The degree of `modulusNodalPoly r` equals `n` (`\ref{def:sep-cluster-size}`). -/
theorem natDegree_modulusNodalPoly {n : ℕ} (r : Fin n → ℝ) :
    (modulusNodalPoly r).natDegree = n := by
  rw [modulusNodalPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (r j))]
  have hsum : ∑ j : Fin n, (Polynomial.X - Polynomial.C (r j)).natDegree = ∑ _j : Fin n, 1 :=
    Finset.sum_congr rfl (fun j _ => Polynomial.natDegree_X_sub_C (r j))
  rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]

/-- Number of indices `j : Fin n` with `ρ < r j` (`\ref{def:sep-cluster-size}`). -/
noncomputable def sepClusterSize {n : ℕ} (r : Fin n → ℝ) (ρ : ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => ρ < r j)).card

/-- Definitional formula for `sepClusterSize` (`\ref{def:sep-cluster-size}`). -/
theorem sepClusterSize_def {n : ℕ} (r : Fin n → ℝ) (ρ : ℝ) :
    sepClusterSize r ρ = (Finset.univ.filter (fun j : Fin n => ρ < r j)).card := rfl

/-- For `n = 0`, `sepClusterSize r ρ = 0` (`\ref{def:sep-cluster-size}`). -/
@[simp]
theorem sepClusterSize_empty (r : Fin 0 → ℝ) (ρ : ℝ) : sepClusterSize r ρ = 0 := by
  simp [sepClusterSize]

/-- Unconditional upper bound `sepClusterSize r ρ ≤ n` (`\ref{def:sep-cluster-size}`). -/
theorem sepClusterSize_le {n : ℕ} (r : Fin n → ℝ) (ρ : ℝ) : sepClusterSize r ρ ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- **Discrete Chebyshev-Grid Separation Radius**: for `0 < n`, `r ⟨0, hn⟩ = 1`, and `0 < Δ < 1`,
at least one of the `n` non-unit scaled Chebyshev extremal nodes
`scaledExtremalNode n (1 - Δ) 1 q` (`1 ≤ q ≤ n`) lies in `(0, 1) ∩ [1 - Δ, 1)`, avoids every
`r j`, and satisfies `2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - r j|`
(`\ref{thm:exists-separation-radius}`). -/
theorem exists_scaledNode_separation_radius {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr0 : r ⟨0, hn⟩ = 1) (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ n ∧
      0 < scaledExtremalNode n (1 - Δ) 1 q ∧
      1 - Δ ≤ scaledExtremalNode n (1 - Δ) 1 q ∧
      scaledExtremalNode n (1 - Δ) 1 q < 1 ∧
      (∀ j : Fin n, scaledExtremalNode n (1 - Δ) 1 q ≠ r j) ∧
      2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |scaledExtremalNode n (1 - Δ) 1 q - r j| := by
  have hab : 1 - Δ ≤ 1 := by linarith
  obtain ⟨q, hq, hbound⟩ :=
    exists_scaledExtremalNode_le_abs_eval hn (1 - Δ) 1 hab (modulusNodalPoly r)
      (monic_modulusNodalPoly r) (natDegree_modulusNodalPoly r)
  have hlen : (1 - (1 - Δ)) / 4 = Δ / 4 := by ring
  rw [hlen, abs_eval_modulusNodalPoly] at hbound
  set ρ := scaledExtremalNode n (1 - Δ) 1 q
  have hmem : ρ ∈ Set.Icc (1 - Δ) 1 := scaledExtremalNode_mem_Icc hn hab hq
  have hpos_lhs : 0 < 2 * (Δ / 4) ^ n := by positivity
  have hprod_pos : 0 < ∏ j : Fin n, |ρ - r j| := lt_of_lt_of_le hpos_lhs hbound
  have hne : ∀ j : Fin n, ρ ≠ r j := by
    intro j hj_eq
    have hprod_ne : ∏ i : Fin n, |ρ - r i| ≠ 0 := hprod_pos.ne'
    have hfac_ne : |ρ - r j| ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod_ne) j (Finset.mem_univ j)
    rw [hj_eq, sub_self, abs_zero] at hfac_ne
    exact hfac_ne rfl
  have hρ_ne_one : ρ ≠ 1 := by
    rw [← hr0]
    exact hne ⟨0, hn⟩
  have hq_pos : 1 ≤ q := by
    rcases eq_or_ne q 0 with hq0 | hq_ne
    · exfalso
      have hρ_eq_one : ρ = 1 := by
        change scaledExtremalNode n (1 - Δ) 1 q = 1
        rw [hq0, scaledExtremalNode_zero_right]
      exact hρ_ne_one hρ_eq_one
    · exact Nat.one_le_iff_ne_zero.mpr hq_ne
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (sub_pos.mpr hΔ1) hmem.1
  have hρ_lt_one : ρ < 1 := lt_of_le_of_ne hmem.2 hρ_ne_one
  exact ⟨q, hq_pos, hq, hρ_pos, hmem.1, hρ_lt_one, hne, hbound⟩

/-- **Positive Sós–Turán Separation Radius**: for `0 < n`, `r ⟨0, hn⟩ = 1`, and `0 < Δ < 1`,
there exists a strictly positive radius `ρ ∈ [1 - Δ, 1)` avoiding every `r j` such that
`2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - r j|` (`\ref{thm:exists-separation-radius}`). -/
theorem exists_pos_separation_radius {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr0 : r ⟨0, hn⟩ = 1) (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ 1 - Δ ≤ ρ ∧ ρ < 1 ∧ (∀ j : Fin n, ρ ≠ r j) ∧
      2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - r j| := by
  obtain ⟨q, _, _, hpos, hlo, hlt, hne, hprod⟩ :=
    exists_scaledNode_separation_radius hn r hr0 Δ hΔ0 hΔ1
  exact ⟨scaledExtremalNode n (1 - Δ) 1 q, hpos, hlo, hlt, hne, hprod⟩

/-- **Existence of the Sós–Turán Separation Radius**: for `0 < n`, `r : Fin n → ℝ` with
`r ⟨0, hn⟩ = 1`, and `0 < Δ < 1`, there exists `ρ : ℝ` with `1 - Δ ≤ ρ < 1`, `ρ ≠ r j` for all
`j : Fin n`, and `2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - r j|`
(`\ref{thm:exists-separation-radius}`). -/
theorem exists_separation_radius {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr0 : r ⟨0, hn⟩ = 1) (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ ρ : ℝ, 1 - Δ ≤ ρ ∧ ρ < 1 ∧ (∀ j : Fin n, ρ ≠ r j) ∧
      2 * (Δ / 4) ^ n ≤ ∏ j : Fin n, |ρ - r j| := by
  obtain ⟨ρ, _, hlo, hlt, hne, hprod⟩ :=
    exists_pos_separation_radius hn r hr0 Δ hΔ0 hΔ1
  exact ⟨ρ, hlo, hlt, hne, hprod⟩

/-! ### 5. Prefix Cluster Cutoff Characterization -/

/-- When `r : Fin n → ℝ` is antitone and normalized by `r ⟨0, hn⟩ = 1`, every modulus satisfies
`r j ≤ 1` (`\ref{thm:sep-cluster-cutoff}`). -/
theorem r_le_one {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ}
    (hr0 : r ⟨0, hn⟩ = 1) (hanti : Antitone r) (j : Fin n) : r j ≤ 1 := by
  rw [← hr0]
  exact hanti (Fin.mk_le_mk.mpr (Nat.zero_le j.1))

/-- When `r ⟨0, hn⟩ = 1` and `ρ < 1`, `1 ≤ sepClusterSize r ρ` (`\ref{thm:sep-cluster-cutoff}`). -/
theorem one_le_sepClusterSize {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} {ρ : ℝ}
    (hr0 : r ⟨0, hn⟩ = 1) (hρ : ρ < 1) : 1 ≤ sepClusterSize r ρ := by
  rw [sepClusterSize_def, Finset.one_le_card]
  exact ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0.symm ▸ hρ⟩⟩

/-- Bounds `1 ≤ sepClusterSize r ρ ∧ sepClusterSize r ρ ≤ n` when `r ⟨0, hn⟩ = 1` and `ρ < 1`
(`\ref{thm:sep-cluster-cutoff}`). -/
theorem sepClusterSize_bounds {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} {ρ : ℝ}
    (hr0 : r ⟨0, hn⟩ = 1) (hρ : ρ < 1) :
    1 ≤ sepClusterSize r ρ ∧ sepClusterSize r ρ ≤ n :=
  ⟨one_le_sepClusterSize hn hr0 hρ, sepClusterSize_le r ρ⟩

/-- **Prefix Cluster Cutoff Equivalence (Upper Cluster)**: for an antitone tuple `r : Fin n → ℝ`,
`(j : ℕ) < sepClusterSize r ρ` iff `ρ < r j` (`\ref{thm:sep-cluster-cutoff}`). -/
theorem lt_sepClusterSize_iff {n : ℕ} {r : Fin n → ℝ} {ρ : ℝ}
    (hanti : Antitone r) (j : Fin n) :
    (j : ℕ) < sepClusterSize r ρ ↔ ρ < r j := by
  constructor
  · intro hlt
    by_contra hnot_gt
    have hsub : Finset.univ.filter (fun i : Fin n => ρ < r i) ⊆ Finset.Iio j := by
      intro i hi
      have hlt_r : r j < r i := lt_of_le_of_lt (le_of_not_gt hnot_gt) (Finset.mem_filter.mp hi).2
      refine Finset.mem_Iio.mpr ?_
      by_contra hnot_lt
      exact (not_le_of_gt hlt_r) (hanti (le_of_not_gt hnot_lt))
    have hcard_le : sepClusterSize r ρ ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard_le
    exact (not_le_of_gt hlt) hcard_le
  · intro hgt
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin n => ρ < r i) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      exact lt_of_lt_of_le hgt (hanti (Finset.mem_Iic.mp hi))
    have hcard_le : (Finset.Iic j).card ≤ sepClusterSize r ρ := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard_le
    exact Nat.lt_of_succ_le hcard_le

/-- **Prefix Cluster Cutoff Equivalence (Lower Tail)**: for `Antitone r` and `∀ k, ρ ≠ r k`,
`sepClusterSize r ρ ≤ (j : ℕ)` iff `r j < ρ` (`\ref{thm:sep-cluster-cutoff}`). -/
theorem sepClusterSize_le_iff {n : ℕ} {r : Fin n → ℝ} {ρ : ℝ}
    (hanti : Antitone r) (hne : ∀ k : Fin n, ρ ≠ r k) (j : Fin n) :
    sepClusterSize r ρ ≤ (j : ℕ) ↔ r j < ρ := by
  rw [← not_lt, lt_sepClusterSize_iff hanti j, not_lt]
  exact ⟨fun hle => lt_of_le_of_ne hle (hne j).symm, le_of_lt⟩

/-- Identification of `{j | ρ < r j}` with `{j | (j : ℕ) < sepClusterSize r ρ}`
(`\ref{thm:sep-cluster-cutoff}`). -/
theorem filter_gt_eq_filter_lt_sepClusterSize {n : ℕ} {r : Fin n → ℝ} {ρ : ℝ}
    (hanti : Antitone r) :
    Finset.univ.filter (fun j : Fin n => ρ < r j) =
      Finset.univ.filter (fun j : Fin n => (j : ℕ) < sepClusterSize r ρ) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (lt_sepClusterSize_iff hanti j).symm

/-- Identification of `{j | r j < ρ}` with `{j | sepClusterSize r ρ ≤ (j : ℕ)}` when `ρ ≠ r k`
(`\ref{thm:sep-cluster-cutoff}`). -/
theorem filter_lt_eq_filter_sepClusterSize_le {n : ℕ} {r : Fin n → ℝ} {ρ : ℝ}
    (hanti : Antitone r) (hne : ∀ k : Fin n, ρ ≠ r k) :
    Finset.univ.filter (fun j : Fin n => r j < ρ) =
      Finset.univ.filter (fun j : Fin n => sepClusterSize r ρ ≤ (j : ℕ)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (sepClusterSize_le_iff hanti hne j).symm

/-! ### 6. Subproduct Monotonicity and Localized Cluster Separation -/

/-- Any `x, y ∈ [0, 1]` satisfy `|x - y| ≤ 1` (`\ref{prop:subproduct-monotonicity}`). -/
theorem abs_sub_le_one_of_mem_unit (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |x - y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- When `0 ≤ ρ ≤ 1` and `0 ≤ r j ≤ 1`, `|ρ - r j| ≤ 1` (`\ref{prop:subproduct-monotonicity}`). -/
theorem abs_sub_radius_le_one {n : ℕ} {r : Fin n → ℝ} (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1) (j : Fin n) : |ρ - r j| ≤ 1 :=
  abs_sub_le_one_of_mem_unit ρ (r j) hρ (hr j)

/-- Under `r ⟨0, hn⟩ = 1`, `Antitone r`, `0 ≤ r j`, and `ρ ∈ [0, 1]`, `|ρ - r j| ≤ 1`
(`\ref{prop:subproduct-monotonicity}`). -/
theorem abs_sub_radius_le_one_of_antitone {n : ℕ} (hn : 0 < n) {r : Fin n → ℝ} (ρ : ℝ)
    (hr0 : r ⟨0, hn⟩ = 1) (hanti : Antitone r) (hnn : ∀ j : Fin n, 0 ≤ r j)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (j : Fin n) : |ρ - r j| ≤ 1 :=
  abs_sub_le_one_of_mem_unit ρ (r j) hρ ⟨hnn j, r_le_one hn hr0 hanti j⟩

/-- **Subset Subproduct Monotonicity**: when `0 ≤ ρ ≤ 1` and `0 ≤ r j ≤ 1` for all `j : Fin n`,
`S₁ ⊆ S₂` implies `∏ j ∈ S₂, |ρ - r j| ≤ ∏ j ∈ S₁, |ρ - r j|`
(`\ref{prop:subproduct-monotonicity}`). -/
theorem prod_abs_sub_le_of_subset {n : ℕ} (r : Fin n → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1)
    {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    ∏ j ∈ S₂, |ρ - r j| ≤ ∏ j ∈ S₁, |ρ - r j| := by
  rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff]
  exact mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => abs_sub_radius_le_one ρ hρ hr j))

/-- **Subproduct Monotonicity from Full Product**: when `0 ≤ ρ ≤ 1` and `0 ≤ r j ≤ 1`, every
`S : Finset (Fin n)` satisfies `∏ j : Fin n, |ρ - r j| ≤ ∏ j ∈ S, |ρ - r j|`
(`\ref{prop:subproduct-monotonicity}`). -/
theorem prod_abs_sub_le_subprod {n : ℕ} (r : Fin n → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1) (S : Finset (Fin n)) :
    ∏ j : Fin n, |ρ - r j| ≤ ∏ j ∈ S, |ρ - r j| :=
  prod_abs_sub_le_of_subset r ρ hρ hr (Finset.subset_univ S)

/-- Antitone normalized variant of `prod_abs_sub_le_subprod`
(`\ref{prop:subproduct-monotonicity}`). -/
theorem prod_abs_sub_le_subprod_of_antitone {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (ρ : ℝ)
    (hr0 : r ⟨0, hn⟩ = 1) (hanti : Antitone r) (hnn : ∀ j : Fin n, 0 ≤ r j)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (S : Finset (Fin n)) :
    ∏ j : Fin n, |ρ - r j| ≤ ∏ j ∈ S, |ρ - r j| :=
  prod_abs_sub_le_subprod r ρ hρ (fun j => ⟨hnn j, r_le_one hn hr0 hanti j⟩) S

/-- **Sós–Turán Subproduct Separation Theorem**: under `0 < n`, `r ⟨0, hn⟩ = 1`, `Antitone r`,
`∀ j, 0 ≤ r j`, and `0 < Δ < 1`, there exists `ρ ∈ [1 - Δ, 1) ∩ (0, 1)` avoiding every `r j`
with `2 * (Δ / 4) ^ n ≤ ∏ j ∈ S, |ρ - r j|` for all `S : Finset (Fin n)`
(`\ref{prop:subproduct-monotonicity}`). -/
theorem exists_separation_radius_subprod {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr0 : r ⟨0, hn⟩ = 1) (hanti : Antitone r) (hnn : ∀ j : Fin n, 0 ≤ r j)
    (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ 1 - Δ ≤ ρ ∧ ρ < 1 ∧ (∀ j : Fin n, ρ ≠ r j) ∧
      ∀ S : Finset (Fin n), 2 * (Δ / 4) ^ n ≤ ∏ j ∈ S, |ρ - r j| := by
  obtain ⟨ρ, hpos, hlo, hlt, hne, hprod⟩ := exists_pos_separation_radius hn r hr0 Δ hΔ0 hΔ1
  exact ⟨ρ, hpos, hlo, hlt, hne, fun S => hprod.trans
    (prod_abs_sub_le_subprod_of_antitone hn r ρ hr0 hanti hnn ⟨hpos.le, hlt.le⟩ S)⟩

/-- Pointwise single-factor separation `2 * (Δ / 4) ^ n ≤ |ρ - r j|` when `ρ, r k ∈ [0, 1]`
(`\ref{prop:subproduct-monotonicity}`). -/
theorem two_mul_div_four_pow_le_abs_sub {n : ℕ} {r : Fin n → ℝ} {ρ Δ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hr : ∀ k : Fin n, 0 ≤ r k ∧ r k ≤ 1)
    (hprod : 2 * (Δ / 4) ^ n ≤ ∏ k : Fin n, |ρ - r k|) (j : Fin n) :
    2 * (Δ / 4) ^ n ≤ |ρ - r j| := by
  simpa using hprod.trans (prod_abs_sub_le_subprod r ρ hρ hr {j})

/-! ### 7. Concrete Witnesses ($n = 1, 2, 3$) and Fixed-Radius Sharpness -/

/-- Explicit degree-`2` normalized monic Chebyshev polynomial $X^2 - 1/2$
(`\ref{ex:low-degree-witnesses}`). -/
theorem monicChebyshevPoly_two_eq :
    monicChebyshevPoly 2 = Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := by
  apply Polynomial.funext
  intro x
  rw [eval_monicChebyshevPoly, show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]
  simp only [Nat.reduceSub, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C]
  ring

/-- Explicit degree-`3` normalized monic Chebyshev polynomial $X^3 - \frac{3}{4} X$
(`\ref{ex:low-degree-witnesses}`). -/
theorem monicChebyshevPoly_three_eq :
    monicChebyshevPoly 3 = Polynomial.X ^ 3 - Polynomial.C (3 / 4 : ℝ) * Polynomial.X := by
  apply Polynomial.funext
  intro x
  have hT3 : Polynomial.Chebyshev.T ℝ (3 : ℕ) = 2 * Polynomial.X * (2 * Polynomial.X ^ 2 - 1) -
      Polynomial.X := by
    have hrec := Polynomial.Chebyshev.T_add_two ℝ 1
    rw [show (1 + 2 : ℤ) = (3 : ℕ) from rfl, show (1 + 1 : ℤ) = 2 from rfl,
      Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] at hrec
    exact hrec
  rw [eval_monicChebyshevPoly, hT3]
  simp only [Nat.reduceSub, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
  ring

/-- Exact values `(1, 0, -1)` of `chebyshevExtremalNode 2` (`\ref{ex:low-degree-witnesses}`). -/
theorem chebyshevExtremalNode_two_values :
    chebyshevExtremalNode 2 0 = 1 ∧
      chebyshevExtremalNode 2 1 = 0 ∧
      chebyshevExtremalNode 2 2 = -1 := by
  refine ⟨chebyshevExtremalNode_zero_right 2, ?_, chebyshevExtremalNode_self (by omega)⟩
  have hangle : ((1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [chebyshevExtremalNode_def, hangle, Real.cos_pi_div_two]

/-- Exact values `(1, 1/2, -1/2, -1)` of `chebyshevExtremalNode 3`
(`\ref{ex:low-degree-witnesses}`). -/
theorem chebyshevExtremalNode_three_values :
    chebyshevExtremalNode 3 0 = 1 ∧
      chebyshevExtremalNode 3 1 = 1 / 2 ∧
      chebyshevExtremalNode 3 2 = -1 / 2 ∧
      chebyshevExtremalNode 3 3 = -1 := by
  have hn : 0 < 3 := by omega
  have h1 : chebyshevExtremalNode 3 1 = 1 / 2 := by
    have hangle : ((1 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 := by
      push_cast
      ring
    rw [chebyshevExtremalNode_def, hangle, Real.cos_pi_div_three]
  have h2 : chebyshevExtremalNode 3 2 = -1 / 2 := by
    have hsub := chebyshevExtremalNode_sub hn (q := 1) (by omega)
    linarith [hsub, h1]
  exact ⟨chebyshevExtremalNode_zero_right 3, h1, h2, chebyshevExtremalNode_self hn⟩

/-- Concrete degree-`1` separation witness: for `r = ![1]` and `Δ = 1 / 2`, the radius
`ρ = 3 / 4 ∈ [1 / 2, 1)` gives `sepClusterSize r ρ = 1` and `|ρ - 1| = 2 * (Δ / 4) ^ 1`
(`\ref{ex:low-degree-witnesses}`). -/
theorem separation_witness_deg_one :
    let r : Fin 1 → ℝ := ![1]
    let ρ : ℝ := 3 / 4
    let Δ : ℝ := 1 / 2
    1 - Δ ≤ ρ ∧ ρ < 1 ∧ sepClusterSize r ρ = 1 ∧
      ∏ j : Fin 1, |ρ - r j| = 2 * (Δ / 4) ^ 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hfilter :
        Finset.univ.filter (fun j : Fin 1 => (3 / 4 : ℝ) < (![1] : Fin 1 → ℝ) j) = {0} := by
      ext j
      fin_cases j
      norm_num [Finset.mem_filter]
    rw [sepClusterSize_def, hfilter, Finset.card_singleton]
  · rw [Fin.prod_univ_one]
    norm_num

/-- Concrete degree-`2` separation witness: for `r = ![1, 1 / 2]` and `Δ = 1 / 2`, the radius
`ρ = 3 / 4` gives `sepClusterSize r ρ = 1` and `∏ j : Fin 2, |ρ - r j| = 1 / 16 > 2 * (Δ / 4) ^ 2`
(`\ref{ex:low-degree-witnesses}`). -/
theorem separation_witness_deg_two :
    let r : Fin 2 → ℝ := ![1, 1 / 2]
    let ρ : ℝ := 3 / 4
    let Δ : ℝ := 1 / 2
    Antitone r ∧ sepClusterSize r ρ = 1 ∧
      2 * (Δ / 4) ^ 2 < ∏ j : Fin 2, |ρ - r j| := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i
    · fin_cases j
      · norm_num
      · norm_num
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num
  · have hfilter :
        Finset.univ.filter (fun j : Fin 2 => (3 / 4 : ℝ) < (![1, 1 / 2] : Fin 2 → ℝ) j) =
          {0} := by
      ext j
      fin_cases j
      · norm_num [Finset.mem_filter]
      · norm_num [Finset.mem_filter]
    rw [sepClusterSize_def, hfilter, Finset.card_singleton]
  · rw [Fin.prod_univ_two]
    norm_num

/-- Concrete degree-`3` separation witness: for `r = ![1, 4 / 5, 1 / 5]` and `Δ = 3 / 5`, the
radius `ρ = 1 / 2` gives `sepClusterSize r ρ = 2` and `∏ j : Fin 3, |ρ - r j| = 9 / 200` strictly
exceeding `2 * (Δ / 4) ^ 3 = 27 / 4000` (`\ref{ex:low-degree-witnesses}`). -/
theorem separation_witness_deg_three :
    let r : Fin 3 → ℝ := ![1, 4 / 5, 1 / 5]
    let ρ : ℝ := 1 / 2
    let Δ : ℝ := 3 / 5
    Antitone r ∧ sepClusterSize r ρ = 2 ∧
      2 * (Δ / 4) ^ 3 < ∏ j : Fin 3, |ρ - r j| := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i
    · fin_cases j
      · norm_num
      · norm_num
      · norm_num
    · fin_cases j
      · exact absurd hij (by decide)
      · norm_num
      · norm_num
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · norm_num
  · have hfilter :
        Finset.univ.filter
            (fun j : Fin 3 => (1 / 2 : ℝ) < (![1, 4 / 5, 1 / 5] : Fin 3 → ℝ) j) =
          {0, 1} := by
      ext j
      fin_cases j
      · norm_num [Finset.mem_filter]
      · norm_num [Finset.mem_filter]
      · norm_num [Finset.mem_filter]
    rw [sepClusterSize_def, hfilter]
    decide
  · rw [Fin.prod_univ_three]
    norm_num

/-- **Fixed-Radius Collision Obstruction**: for `2 ≤ n` and any single fixed candidate radius
`ρ ∈ [0, 1]`, there exists a normalized antitone modulus tuple `r : Fin n → ℝ` with
`r ⟨0, by omega⟩ = 1` and `∀ j, 0 ≤ r j ∧ r j ≤ 1` such that `∏ j : Fin n, |ρ - r j| = 0`,
demonstrating why `ρ` must depend on `r` (`\ref{prop:fixed-radius-obstruction}`). -/
theorem exists_antitone_moduli_hitting_fixed_radius {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ∃ r : Fin n → ℝ,
      r ⟨0, by omega⟩ = 1 ∧ Antitone r ∧ (∀ j : Fin n, 0 ≤ r j ∧ r j ≤ 1) ∧
        ∏ j : Fin n, |ρ - r j| = 0 := by
  let r : Fin n → ℝ := fun j => if (j : ℕ) = 0 then 1 else ρ
  refine ⟨r, by simp [r], ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [r]
    by_cases hi : (i : ℕ) = 0
    · by_cases hj : (j : ℕ) = 0
      · simp [hi, hj]
      · simp [hi, hj, hρ.2]
    · have hj : (j : ℕ) ≠ 0 := by
        have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
        omega
      simp [hi, hj]
  · intro j
    dsimp only [r]
    split_ifs with hj
    · norm_num
    · exact hρ
  · exact Finset.prod_eq_zero (i := ⟨1, hn⟩) (Finset.mem_univ _) (by simp [r])

/-- **Multi-Candidate Obstruction for `< n` Fixed Radii**: for `1 ≤ n` and any finite family of
`m < n` candidate radii `c : Fin m → ℝ`, there exists a normalized modulus tuple `r : Fin n → ℝ`
with `r ⟨0, hn⟩ = 1` such that `∏ j : Fin n, |c i - r j| = 0` for every candidate `i : Fin m`
simultaneously (`\ref{prop:fixed-radius-obstruction}`). -/
theorem exists_moduli_hitting_candidate_set {n m : ℕ} (hn : 0 < n) (hm : m < n)
    (c : Fin m → ℝ) :
    ∃ r : Fin n → ℝ, r ⟨0, hn⟩ = 1 ∧
      ∀ i : Fin m, ∏ j : Fin n, |c i - r j| = 0 := by
  let r : Fin n → ℝ := fun j =>
    if h0 : (j : ℕ) = 0 then 1
    else if hj : (j : ℕ) - 1 < m then c ⟨(j : ℕ) - 1, hj⟩
    else 1
  refine ⟨r, by simp [r], fun i => ?_⟩
  have hi_succ : (i : ℕ) + 1 < n := by omega
  refine Finset.prod_eq_zero (i := ⟨(i : ℕ) + 1, hi_succ⟩) (Finset.mem_univ _) ?_
  have hval : r ⟨(i : ℕ) + 1, hi_succ⟩ = c i := by simp [r, i.isLt]
  rw [hval, sub_self, abs_zero]

/-- The `k`-th root $\cos\bigl(\frac{(2k + 1)\pi}{2n}\bigr)$ of the first-kind Chebyshev
polynomial $T_n(X)$ (`\ref{prop:fixed-radius-obstruction}`). -/
noncomputable def chebyshevZero (n : ℕ) (k : Fin n) : ℝ :=
  Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))

private lemma chebyshevZero_angle_mem_Ioo {n : ℕ} (k : Fin n) :
    (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) ∈ Set.Ioo 0 Real.pi := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have hk_pos : 0 < n := Nat.zero_lt_of_lt k.isLt
    positivity
  have hk_cast : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.isLt
  have hlt2 : 2 * (k : ℝ) + 1 < 2 * (n : ℝ) := by linarith
  refine ⟨by positivity, (div_lt_iff₀ hn_pos).mpr ?_⟩
  rw [mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right hlt2 Real.pi_pos

private lemma chebyshevZero_mem_Ioo {n : ℕ} (k : Fin n) :
    chebyshevZero n k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hangle := chebyshevZero_angle_mem_Ioo k
  have hmem : (2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) ∈ Set.Icc 0 Real.pi :=
    ⟨hangle.1.le, hangle.2.le⟩
  refine ⟨?_, ?_⟩
  · calc
      (-1 : ℝ) = Real.cos Real.pi := Real.cos_pi.symm
      _ < chebyshevZero n k :=
        Real.strictAntiOn_cos hmem ⟨Real.pi_pos.le, le_rfl⟩ hangle.2
  · calc
      chebyshevZero n k < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hmem hangle.1
      _ = 1 := Real.cos_zero

private lemma chebyshevZero_strictAnti (n : ℕ) :
    StrictAnti (chebyshevZero n) := by
  intro k₁ k₂ hklt
  dsimp only [chebyshevZero]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have hk_pos : 0 < n := Nat.zero_lt_of_lt k₂.isLt
    positivity
  have ha₁ := chebyshevZero_angle_mem_Ioo k₁
  have ha₂ := chebyshevZero_angle_mem_Ioo k₂
  have hlt_cast : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hklt
  have hlt_num : (2 * (k₁ : ℝ) + 1) * Real.pi < (2 * (k₂ : ℝ) + 1) * Real.pi :=
    mul_lt_mul_of_pos_right (by linarith : 2 * (k₁ : ℝ) + 1 < 2 * (k₂ : ℝ) + 1) Real.pi_pos
  exact Real.strictAntiOn_cos ⟨ha₁.1.le, ha₁.2.le⟩ ⟨ha₂.1.le, ha₂.2.le⟩
    (div_lt_div_of_pos_right hlt_num hn_pos)

/-- Exact factorization of `monicChebyshevPoly n` over its `n` simple roots `chebyshevZero n` in
`(-1, 1)` (`\ref{prop:fixed-radius-obstruction}`). -/
theorem monicChebyshevPoly_eq_prod_chebyshevZero (n : ℕ) :
    monicChebyshevPoly n = modulusNodalPoly (chebyshevZero n) := by
  rcases eq_or_ne n 0 with rfl | hn_ne
  · simp [monicChebyshevPoly_zero]
  · set D : Polynomial ℝ := monicChebyshevPoly n - modulusNodalPoly (chebyshevZero n)
    have hD_deg : D = 0 ∨ D.natDegree < n := by
      refine sub_eq_zero_or_natDegree_lt (natDegree_monicChebyshevPoly n).le
        (natDegree_modulusNodalPoly (chebyshevZero n)).le ?_
      have h1 : (monicChebyshevPoly n).coeff (monicChebyshevPoly n).natDegree = 1 :=
        Polynomial.coeff_natDegree.trans (monic_monicChebyshevPoly n).leadingCoeff
      rw [natDegree_monicChebyshevPoly] at h1
      have h2 : (modulusNodalPoly (chebyshevZero n)).coeff
          (modulusNodalPoly (chebyshevZero n)).natDegree = 1 :=
        Polynomial.coeff_natDegree.trans (monic_modulusNodalPoly (chebyshevZero n)).leadingCoeff
      rw [natDegree_modulusNodalPoly] at h2
      rw [h1, h2]
    have hz_roots : ∀ k : Fin n, D.eval (chebyshevZero n k) = 0 := by
      intro k
      rw [Polynomial.eval_sub]
      have hT_zero : (monicChebyshevPoly n).eval (chebyshevZero n k) = 0 := by
        rw [eval_monicChebyshevPoly, chebyshevZero, Polynomial.Chebyshev.T_real_cos]
        have hn_ne_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
        have hangle :
            (n : ℤ) * ((2 * (k : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) =
              (k : ℝ) * Real.pi + Real.pi / 2 := by
          rw [Int.cast_natCast]
          field_simp [hn_ne_real]
        have hcos0 : Real.cos ((k : ℝ) * Real.pi + Real.pi / 2) = 0 := by
          rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
            Real.sin_nat_mul_pi (k : ℕ)]
          ring
        rw [hangle, hcos0, mul_zero]
      have hnodal_zero : (modulusNodalPoly (chebyshevZero n)).eval (chebyshevZero n k) = 0 := by
        rw [eval_modulusNodalPoly]
        exact Finset.prod_eq_zero (i := k) (Finset.mem_univ k) (sub_self _)
      rw [hT_zero, hnodal_zero, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_strictAnti_roots hD_deg (chebyshevZero_strictAnti n) hz_roots)

/-- **Sharpness of the Minimax Separation Constant `2 * (Δ / 4) ^ n` for Real Moduli**: for every
`0 < n` and `0 < Δ < 1`, rescaling the `n` Chebyshev zeros to `[1 - Δ, 1]` yields a strictly
decreasing tuple `c : Fin n → ℝ` inside `(1 - Δ, 1) ⊆ [0, 1]` such that
`∏ k : Fin n, |ρ - c k| ≤ 2 * (Δ / 4) ^ n` for *every* `ρ ∈ Set.Icc (1 - Δ) 1`
(`\ref{prop:fixed-radius-obstruction}`). -/
theorem exists_antitone_moduli_sharp_minimax {n : ℕ} (hn : 0 < n) (Δ : ℝ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ c : Fin n → ℝ,
      0 < 1 - Δ ∧ StrictAnti c ∧ (∀ k : Fin n, 1 - Δ < c k ∧ c k < 1) ∧
        ∀ ρ ∈ Set.Icc (1 - Δ) 1, ∏ k : Fin n, |ρ - c k| ≤ 2 * (Δ / 4) ^ n := by
  let c : Fin n → ℝ := fun k => (Δ / 2) * chebyshevZero n k + (2 - Δ) / 2
  have hΔ_half : 0 < Δ / 2 := by linarith
  refine ⟨c, sub_pos.mpr hΔ1, ?_, ?_, ?_⟩
  · intro k₁ k₂ hklt
    dsimp only [c]
    have hlt_cos := chebyshevZero_strictAnti n hklt
    linarith [mul_lt_mul_of_pos_left hlt_cos hΔ_half]
  · intro k
    dsimp only [c]
    have hz := chebyshevZero_mem_Ioo k
    have hlo := mul_lt_mul_of_pos_left hz.1 hΔ_half
    have hhi := mul_lt_mul_of_pos_left hz.2 hΔ_half
    exact ⟨by linarith, by linarith⟩
  · intro ρ hρ
    set u : ℝ := (ρ - (2 - Δ) / 2) / (Δ / 2)
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ hΔ_half, div_le_iff₀ hΔ_half]
      exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hfactor : ∀ k : Fin n, ρ - c k = (Δ / 2) * (u - chebyshevZero n k) := by
      intro k
      dsimp only [c, u]
      field_simp [hΔ_half.ne']
      ring
    have hprod_eq :
        ∏ k : Fin n, |ρ - c k| = (Δ / 2) ^ n * |(monicChebyshevPoly n).eval u| := by
      rw [monicChebyshevPoly_eq_prod_chebyshevZero n, abs_eval_modulusNodalPoly]
      have hlhs : ∏ k : Fin n, |ρ - c k| = ∏ k : Fin n, ((Δ / 2) * |u - chebyshevZero n k|) := by
        refine Finset.prod_congr rfl (fun k _ => ?_)
        rw [hfactor k, abs_mul, abs_of_pos hΔ_half]
      rw [hlhs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [hprod_eq]
    have hunit := abs_eval_monicChebyshevPoly_le n hu_mem
    have hscale : (Δ / 2) ^ n * (1 / 2 : ℝ) ^ (n - 1) = 2 * (Δ / 4) ^ n := by
      have hlen := half_len_pow_mul_inv_two_pow hn (1 - Δ) 1
      have hsub1 : (1 - (1 - Δ)) / 2 = Δ / 2 := by ring
      have hsub2 : (1 - (1 - Δ)) / 4 = Δ / 4 := by ring
      rwa [hsub1, hsub2] at hlen
    calc
      (Δ / 2) ^ n * |(monicChebyshevPoly n).eval u|
          ≤ (Δ / 2) ^ n * (1 / 2 : ℝ) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left hunit (pow_nonneg hΔ_half.le n)
      _ = 2 * (Δ / 4) ^ n := hscale

end TuranSecond
