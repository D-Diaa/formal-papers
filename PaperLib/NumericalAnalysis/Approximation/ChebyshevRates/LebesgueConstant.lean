module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Chebyshev–Lobatto Lagrange Basis and Lebesgue Constant Bounds

This module establishes the closed trigonometric formula for the Chebyshev–Lobatto (Clenshaw–Curtis)
Lagrange cardinal basis on `[-1, 1]`, proves explicit `O(log n)` upper and lower bounds on the
Lebesgue constant `Λ_n^{CC}`, deduces unbounded growth `‖clenshawCurtisProjector n‖ → ∞`, and
exhibits a Banach–Steinhaus continuous non-convergence witness.

## Main declarations

* `Polynomial.Chebyshev.mul_eval_basis_clenshawCurtisNode_cos`
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le`
* `Polynomial.Chebyshev.exists_lebesgueConstant_clenshawCurtisNode_le`
* `Polynomial.Chebyshev.exists_norm_clenshawCurtisProjector_le`
* `Polynomial.Chebyshev.log_le_lebesgueConstant_clenshawCurtisNode`
* `Polynomial.Chebyshev.tendsto_norm_clenshawCurtisProjector_atTop`
* `Polynomial.Chebyshev.exists_not_tendsto_clenshawCurtisProjector`
-/

public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

private noncomputable def lobattoWeight {n : ℕ} (j : Fin (n + 1)) : ℝ :=
  if j.1 = 0 ∨ j.1 = n then (1 / 2 : ℝ) else 1

private lemma lobattoWeight_pos {n : ℕ} (j : Fin (n + 1)) : 0 < lobattoWeight j := by
  unfold lobattoWeight; split_ifs <;> positivity

private lemma lobattoWeight_le_one {n : ℕ} (j : Fin (n + 1)) : lobattoWeight j ≤ 1 := by
  unfold lobattoWeight; split_ifs <;> norm_num

/-- Closed trigonometric identity for the Chebyshev–Lobatto Lagrange basis polynomials:
`(cos θ - x_j) * ℓ_j(cos θ) = -((-1)^j * c_j * sin(n * θ) * sin θ / n)`, where `c_0 = c_n = 1/2`
and `c_j = 1` for `0 < j < n`. -/
theorem mul_eval_basis_clenshawCurtisNode_cos {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) (θ : ℝ) :
    (Real.cos θ - clenshawCurtisNode n j) *
        (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ) =
      -((-1 : ℝ) ^ j.1 * (if j.1 = 0 ∨ j.1 = n then (1 / 2 : ℝ) else 1) *
        Real.sin ((n : ℝ) * θ) * Real.sin θ / (n : ℝ)) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  set P : ℝ[X] := (1 - Polynomial.X ^ 2) * U ℝ ((n : ℤ) - 1)
  have hP_cos : ∀ φ : ℝ, P.eval (Real.cos φ) = Real.sin ((n : ℝ) * φ) * Real.sin φ := fun φ ↦ by
    have hU := U_real_cos (θ := φ) (n := (n : ℤ) - 1)
    rw [show (((n : ℤ) - 1 : ℤ) + 1 : ℝ) * φ = (n : ℝ) * φ by push_cast; ring] at hU
    simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X,
      show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linear_combination -(Real.sin_sq_add_cos_sq φ)]
    linear_combination Real.sin φ * hU
  have hP_node : ∀ i : Fin (n + 1), P.eval (clenshawCurtisNode n i) = 0 := fun i ↦ by
    rw [clenshawCurtisNode_eq_cos, hP_cos,
      show (n : ℝ) * ((i : ℝ) * Real.pi / (n : ℝ)) = ((i.1 : ℤ) : ℝ) * Real.pi by
        push_cast; field_simp [hnR], Real.sin_int_mul_pi, zero_mul]
  set Q : ℝ[X] := P /ₘ (Polynomial.X - Polynomial.C (clenshawCurtisNode n j))
  have hPQ : (Polynomial.X - Polynomial.C (clenshawCurtisNode n j)) * Q = P :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (hP_node j)
  have hP_deg : P.natDegree ≤ n + 1 := Polynomial.natDegree_mul_le.trans <| by
    have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h2 : (U ℝ ((n : ℤ) - 1)).natDegree ≤ n - 1 := by
      rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, natDegree_U_natCast]
    omega
  have hQ_deg : Q.natDegree ≤ n := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hm := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (clenshawCurtisNode n j)) hQ0
      rw [hPQ, Polynomial.natDegree_X_sub_C] at hm; omega
  have hP_deriv_cos : ∀ φ : ℝ, -(P.derivative.eval (Real.cos φ)) * Real.sin φ =
      (n : ℝ) * Real.cos ((n : ℝ) * φ) * Real.sin φ +
        Real.sin ((n : ℝ) * φ) * Real.cos φ := fun φ ↦ by
    have hd1 := (P.hasDerivAt (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
    have hsn : HasDerivAt (fun s : ℝ ↦ Real.sin ((n : ℝ) * s))
        (Real.cos ((n : ℝ) * φ) * (n : ℝ)) φ :=
      (Real.hasDerivAt_sin _).comp φ (by simpa using (hasDerivAt_id φ).const_mul (n : ℝ))
    have hd2 : HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s) * Real.sin s)
        ((n : ℝ) * Real.cos ((n : ℝ) * φ) * Real.sin φ +
          Real.sin ((n : ℝ) * φ) * Real.cos φ) φ := by
      convert hsn.mul (Real.hasDerivAt_sin φ) using 1; ring
    linarith [(hd1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hP_cos s).symm)).unique hd2]
  have hdP : P.derivative = (-2 * Polynomial.X) * U ℝ ((n : ℤ) - 1) +
      (1 - Polynomial.X ^ 2) * (U ℝ ((n : ℤ) - 1)).derivative := by
    dsimp only [P]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat, Nat.add_one_sub_one, pow_one, zero_sub]; ring
  have hQ_val : Q.eval (clenshawCurtisNode n j) =
      -((-1 : ℝ) ^ j.1 * (n : ℝ) / lobattoWeight j) := by
    have hQP : Q.eval (clenshawCurtisNode n j) = P.derivative.eval (clenshawCurtisNode n j) := by
      rw [show P.derivative = Q + (Polynomial.X - Polynomial.C (clenshawCurtisNode n j)) *
        Q.derivative by rw [← hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]]; simp
    rw [hQP]
    by_cases hj0 : j.1 = 0
    · rw [show j = 0 from Fin.ext hj0, clenshawCurtisNode_zero, hdP]
      have hU1 : (U ℝ ((n : ℤ) - 1)).eval 1 = (n : ℝ) := by rw [U_eval_one]; push_cast; ring
      simp only [lobattoWeight, Fin.val_zero, true_or, ↓reduceIte, pow_zero, one_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hU1]; ring
    · by_cases hjn : j.1 = n
      · rw [show clenshawCurtisNode n j = -1 by
              rw [clenshawCurtisNode_def, hjn, node_eq_neg_one hn0], hdP]
        have hUn1 : (U ℝ ((n : ℤ) - 1)).eval (-1) = (-1 : ℝ) ^ (n - 1) * (n : ℝ) := by
          rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega, U_eval_neg_one,
            Int.cast_negOnePow, zpow_natCast]; push_cast [hn]; ring
        have hp : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
          ring
        simp only [lobattoWeight, hjn, or_true, ↓reduceIte, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_X,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, hUn1, hp]; ring
      · set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
        have hsin_pos : 0 < Real.sin θj := Real.sin_pos_of_pos_of_lt_pi
          (by have : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0); positivity)
          (by rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
              have : (j : ℝ) < (n : ℝ) :=
                Nat.cast_lt.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjn)
              nlinarith [Real.pi_pos])
        have hid := hP_deriv_cos θj
        rw [show (n : ℝ) * θj = ((j.1 : ℤ) : ℝ) * Real.pi by
              dsimp only [θj]; push_cast; field_simp [hnR],
          Real.sin_int_mul_pi, zero_mul, add_zero, Real.cos_int_mul_pi, zpow_natCast] at hid
        rw [clenshawCurtisNode_eq_cos, mul_right_cancel₀ hsin_pos.ne' (by linarith :
          P.derivative.eval (Real.cos θj) * Real.sin θj =
            -((-1 : ℝ) ^ j.1 * (n : ℝ)) * Real.sin θj),
          show lobattoWeight j = 1 by simp [lobattoWeight, hj0, hjn], div_one]
  set s : ℝ := -((-1 : ℝ) ^ j.1 * lobattoWeight j / (n : ℝ))
  have hQ_basis : s • Q = Lagrange.basis Finset.univ (clenshawCurtisNode n) j := by
    have hinj := (injective_clenshawCurtisNode n).injOn
      (s := (Finset.univ : Finset (Fin (n + 1))))
    have hd1 : (s • Q).degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_smul_le s Q).trans_lt
        (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
    have hd2 : (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).degree <
        ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
      rw [Lagrange.natDegree_basis hinj (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hd1 hd2 fun i _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ i), hQ_val]
      dsimp only [s]; field_simp [hnR, (lobattoWeight_pos i).ne']
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
      have hev := congr_arg (Polynomial.eval (clenshawCurtisNode n i)) hPQ
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hP_node i] at hev
      rw [(mul_eq_zero.mp hev).resolve_left
        (sub_ne_zero.mpr ((injective_clenshawCurtisNode n).ne hij)), mul_zero]
  have hevPQ := congr_arg (Polynomial.eval (Real.cos θ)) hPQ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    hP_cos] at hevPQ
  rw [← hQ_basis, Polynomial.eval_smul, smul_eq_mul,
    show (Real.cos θ - clenshawCurtisNode n j) * (s * Q.eval (Real.cos θ)) =
      s * ((Real.cos θ - clenshawCurtisNode n j) * Q.eval (Real.cos θ)) by ring, hevPQ]
  dsimp only [s, lobattoWeight]; ring

private lemma abs_eval_basis_clenshawCurtisNode_le_split {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1))
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hcos : Real.cos θ ≠ clenshawCurtisNode n j) :
    |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤
      |Real.sin ((n : ℝ) * θ)| /
          (2 * (n : ℝ) * |Real.sin ((θ - (j : ℝ) * Real.pi / (n : ℝ)) / 2)|) +
        |Real.sin ((n : ℝ) * θ)| /
          (2 * (n : ℝ) * |Real.sin ((θ + (j : ℝ) * Real.pi / (n : ℝ)) / 2)|) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
  have hid' : |Real.cos θ - clenshawCurtisNode n j| *
      |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| =
      lobattoWeight j * |Real.sin ((n : ℝ) * θ)| * Real.sin θ / (n : ℝ) := by
    have h0 := congr_arg abs (mul_eval_basis_clenshawCurtisNode_cos hn j θ)
    change |((Real.cos θ - clenshawCurtisNode n j) *
      (Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ))| =
      |-((-1 : ℝ) ^ j.1 * lobattoWeight j * Real.sin ((n : ℝ) * θ) * Real.sin θ / (n : ℝ))| at h0
    rwa [abs_mul, abs_neg, abs_div, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_pos (lobattoWeight_pos j), abs_of_pos hn_pos,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)] at h0
  have hcos_sub : |Real.cos θ - clenshawCurtisNode n j| =
      2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)| := by
    rw [clenshawCurtisNode_eq_cos, Real.cos_sub_cos]; simp only [θj, abs_mul, abs_neg, abs_two]
  have hs_prod : 0 < 2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)| := by
    rw [← hcos_sub]; exact abs_pos.mpr (sub_ne_zero.mpr hcos)
  have hs1 : 0 < |Real.sin ((θ + θj) / 2)| := by
    by_contra h; push Not at h
    rw [le_antisymm h (abs_nonneg _), mul_zero, zero_mul] at hs_prod; exact lt_irrefl 0 hs_prod
  have hs2 : 0 < |Real.sin ((θ - θj) / 2)| := by
    by_contra h; push Not at h
    rw [le_antisymm h (abs_nonneg _), mul_zero] at hs_prod; exact lt_irrefl 0 hs_prod
  have hsin_tri : Real.sin θ ≤ |Real.sin ((θ + θj) / 2)| + |Real.sin ((θ - θj) / 2)| := by
    conv_lhs => rw [show θ = (θ + θj) / 2 + (θ - θj) / 2 by ring, Real.sin_add]
    exact ((le_abs_self _).trans (abs_add_le _ _)).trans <| by
      rw [abs_mul, abs_mul]
      linarith [mul_le_of_le_one_right (abs_nonneg (Real.sin ((θ + θj) / 2)))
          (Real.abs_cos_le_one ((θ - θj) / 2)),
        mul_le_of_le_one_left (abs_nonneg (Real.sin ((θ - θj) / 2)))
          (Real.abs_cos_le_one ((θ + θj) / 2))]
  have hval : |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| =
      lobattoWeight j * |Real.sin ((n : ℝ) * θ)| * Real.sin θ /
        ((n : ℝ) * (2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)|)) := by
    rw [eq_div_iff (by positivity)]
    rw [hcos_sub] at hid'
    have hmul : 2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)| *
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| * (n : ℝ) =
        lobattoWeight j * |Real.sin ((n : ℝ) * θ)| * Real.sin θ := by
      rw [hid']; field_simp [hn_pos.ne']
    linarith
  rw [hval]
  have hw := lobattoWeight_le_one j
  have hsn_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  exact ((by gcongr : _ ≤ 1 * |Real.sin ((n : ℝ) * θ)| *
      (|Real.sin ((θ + θj) / 2)| + |Real.sin ((θ - θj) / 2)|) /
      ((n : ℝ) * (2 * |Real.sin ((θ + θj) / 2)| * |Real.sin ((θ - θj) / 2)|)))).trans_eq
    (by field_simp [hn_pos.ne', hs1.ne', hs2.ne'])

private lemma jordan_abs_sin_half_sub {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc 0 Real.pi) : |θ - φ| / Real.pi ≤ |Real.sin ((θ - φ) / 2)| := by
  have hhalf : |θ - φ| / 2 ≤ Real.pi / 2 := by
    have : |θ - φ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.1, hφ.2], by linarith [hθ.2, hφ.1]⟩
    linarith
  have hj := Real.mul_le_sin (x := |θ - φ| / 2) (by positivity) hhalf
  have habs : Real.sin (|θ - φ| / 2) = |Real.sin ((θ - φ) / 2)| := by
    rcases le_or_gt 0 (θ - φ) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by rw [abs_of_nonneg h0] at hhalf; linarith))]
    · rw [abs_of_neg h0, neg_div, Real.sin_neg, abs_of_nonpos (neg_nonneg.mp (by
        rw [← Real.sin_neg]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by rw [abs_of_neg h0] at hhalf; linarith)))]
  rw [← habs]; linarith [show 2 / Real.pi * (|θ - φ| / 2) = |θ - φ| / Real.pi by ring]

private lemma jordan_abs_sin_half_add {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hφ : φ ∈ Set.Icc 0 Real.pi) :
    min (θ + φ) (2 * Real.pi - (θ + φ)) / Real.pi ≤ |Real.sin ((θ + φ) / 2)| := by
  set u := (θ + φ) / 2
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    (by dsimp only [u]; linarith [hθ.1, hφ.1]) (by dsimp only [u]; linarith [hθ.2, hφ.2]))]
  rcases le_or_gt u (Real.pi / 2) with hu | hu
  · have hj := Real.mul_le_sin (by dsimp only [u]; linarith [hθ.1, hφ.1]) hu
    rw [min_eq_left (by dsimp only [u] at hu; linarith)]
    linarith [show 2 / Real.pi * u = (θ + φ) / Real.pi by dsimp only [u]; ring]
  · have hj := Real.mul_le_sin (x := Real.pi - u) (by dsimp only [u]; linarith [hθ.2, hφ.2])
      (by linarith)
    rw [Real.sin_pi_sub] at hj; rw [min_eq_right (by dsimp only [u] at hu; linarith)]
    linarith [show 2 / Real.pi * (Real.pi - u) = (2 * Real.pi - (θ + φ)) / Real.pi by
      dsimp only [u]; ring]

private lemma abs_eval_basis_clenshawCurtisNode_le_pi {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1))
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤ Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
  have hθj : θj ∈ Set.Icc 0 Real.pi := ⟨by positivity, (div_le_iff₀ hn_pos).mpr <| by
    have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    nlinarith [Real.pi_pos]⟩
  by_cases hcos : Real.cos θ = clenshawCurtisNode n j
  · rw [hcos, Lagrange.eval_basis_self (injective_clenshawCurtisNode n).injOn (Finset.mem_univ j),
      abs_one]; linarith [Real.two_le_pi]
  · refine (abs_eval_basis_clenshawCurtisNode_le_split hn j hθ hcos).trans ?_
    have hd_pos : 0 < |θ - θj| :=
      abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hcos (by rw [clenshawCurtisNode_eq_cos, h]))
    have hmin_pos : 0 < min (θ + θj) (2 * Real.pi - (θ + θj)) := lt_min
      (lt_of_lt_of_le hd_pos (abs_le.mpr ⟨by linarith [hθ.1, hθj.1], by linarith [hθ.1, hθj.1]⟩))
      (lt_of_lt_of_le hd_pos (abs_le.mpr ⟨by linarith [hθ.2, hθj.2], by linarith [hθ.2, hθj.2]⟩))
    have hs1 : 0 < |Real.sin ((θ - θj) / 2)| :=
      lt_of_lt_of_le (by positivity) (jordan_abs_sin_half_sub hθ hθj)
    have hs2 : 0 < |Real.sin ((θ + θj) / 2)| :=
      lt_of_lt_of_le (by positivity) (jordan_abs_sin_half_add hθ hθj)
    have hA : |Real.sin ((n : ℝ) * θ)| / (2 * (n : ℝ) * |Real.sin ((θ - θj) / 2)|) ≤
        Real.pi / 2 := by
      rw [show (n : ℝ) * θ = (n : ℝ) * (θ - θj) + ((j.1 : ℤ) : ℝ) * Real.pi by
            dsimp only [θj]; push_cast; field_simp [hn_pos.ne']; ring,
        Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        div_le_iff₀ (by positivity)]
      exact Real.abs_sin_le_abs.trans ((by
        rw [abs_mul, abs_of_pos hn_pos]; field_simp [Real.pi_ne_zero] :
          |(n : ℝ) * (θ - θj)| = Real.pi / 2 * (2 * (n : ℝ) * (|θ - θj| / Real.pi))).trans_le
        (by gcongr; exact jordan_abs_sin_half_sub hθ hθj))
    have hB : |Real.sin ((n : ℝ) * θ)| / (2 * (n : ℝ) * |Real.sin ((θ + θj) / 2)|) ≤
        Real.pi / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmin_bd : |Real.sin ((n : ℝ) * θ)| ≤
          (n : ℝ) * min (θ + θj) (2 * Real.pi - (θ + θj)) := by
        rw [mul_min_of_nonneg _ _ hn_pos.le, le_min_iff]
        refine ⟨Real.abs_sin_le_abs.trans (by
          rw [abs_mul, abs_of_pos hn_pos, abs_of_nonneg hθ.1]; gcongr; linarith [hθj.1]), ?_⟩
        rw [show |Real.sin ((n : ℝ) * θ)| = |Real.sin ((n : ℝ) * (Real.pi - θ))| by
          rw [show (n : ℝ) * (Real.pi - θ) = -((n : ℝ) * θ) + ((n : ℤ) : ℝ) * Real.pi by
                push_cast; ring,
            Real.sin_add_int_mul_pi, Real.sin_neg, abs_mul, abs_neg, abs_zpow, abs_neg,
            abs_one, one_zpow, one_mul]]
        exact Real.abs_sin_le_abs.trans (by
          rw [abs_mul, abs_of_pos hn_pos, abs_of_nonneg (by linarith [hθ.2])]
          exact mul_le_mul_of_nonneg_left (by linarith [hθj.2]) hn_pos.le)
      exact hmin_bd.trans ((by field_simp [Real.pi_ne_zero] :
        (n : ℝ) * min (θ + θj) (2 * Real.pi - (θ + θj)) =
          Real.pi / 2 * (2 * (n : ℝ) * (min (θ + θj) (2 * Real.pi - (θ + θj)) / Real.pi))
        ).trans_le (by gcongr; exact jordan_abs_sin_half_add hθ hθj))
    linarith

private lemma abs_eval_basis_clenshawCurtisNode_le_far {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1))
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hd : 0 < |θ - (j : ℝ) * Real.pi / (n : ℝ)|) :
    |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤
      Real.pi / (2 * (n : ℝ) * |θ - (j : ℝ) * Real.pi / (n : ℝ)|) +
        Real.pi / (2 * (n : ℝ) * min (θ + (j : ℝ) * Real.pi / (n : ℝ))
          (2 * Real.pi - (θ + (j : ℝ) * Real.pi / (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
  have hθj : θj ∈ Set.Icc 0 Real.pi := ⟨by positivity, (div_le_iff₀ hn_pos).mpr <| by
    have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    nlinarith [Real.pi_pos]⟩
  have hmin_pos : 0 < min (θ + θj) (2 * Real.pi - (θ + θj)) := lt_min
    (lt_of_lt_of_le hd (abs_le.mpr ⟨by linarith [hθ.1, hθj.1], by linarith [hθ.1, hθj.1]⟩))
    (lt_of_lt_of_le hd (abs_le.mpr ⟨by linarith [hθ.2, hθj.2], by linarith [hθ.2, hθj.2]⟩))
  have hcos : Real.cos θ ≠ clenshawCurtisNode n j := by
    rw [clenshawCurtisNode_eq_cos]; intro h
    rw [Real.injOn_cos hθ hθj h, sub_self, abs_zero] at hd; exact lt_irrefl 0 hd
  refine (abs_eval_basis_clenshawCurtisNode_le_split hn j hθ hcos).trans ?_
  have h1 : |Real.sin ((n : ℝ) * θ)| ≤ 1 := Real.abs_sin_le_one _
  have hj1 := jordan_abs_sin_half_sub hθ hθj
  have hj2 := jordan_abs_sin_half_add hθ hθj
  exact ((by gcongr : _ ≤ 1 / (2 * (n : ℝ) * (|θ - θj| / Real.pi)) +
      1 / (2 * (n : ℝ) * (min (θ + θj) (2 * Real.pi - (θ + θj)) / Real.pi)))).trans_eq
    (by field_simp [Real.pi_ne_zero, hn_pos.ne', hd.ne', hmin_pos.ne'])

/-- Explicit logarithmic upper bound on the Chebyshev–Lobatto Lebesgue constant:
for every $n \ge 1$, $\Lambda_n^{\mathrm{CC}} \le 2\pi + 6 + 3 \log n$. -/
theorem lebesgueConstant_clenshawCurtisNode_le {n : ℕ} (hn : 1 ≤ n) :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤ 2 * Real.pi + 6 + 3 * Real.log n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  set θ : ℝ := Real.arccos t.1
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : Real.cos θ = t.1 := Real.cos_arccos t.2.1 t.2.2
  simp_rw [← hcosθ]
  set α : ℝ := θ * (n : ℝ) / Real.pi
  set k : ℕ := min (Nat.floor α) (n - 1)
  have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn Nat.one_pos)
  have hθ_lo : (k : ℝ) * Real.pi / (n : ℝ) ≤ θ := by
    have hk_le : (k : ℝ) ≤ α := (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg hθ.1 hn_pos.le) Real.pi_pos.le))
    rw [le_div_iff₀ Real.pi_pos] at hk_le; rw [div_le_iff₀ hn_pos]; linarith
  have hθ_hi : θ ≤ ((k : ℝ) + 1) * Real.pi / (n : ℝ) := by
    by_cases hfl : Nat.floor α ≤ n - 1
    · have h1 : α < (k : ℝ) + 1 := by
        rw [show k = Nat.floor α from min_eq_left hfl]; exact Nat.lt_floor_add_one α
      rw [div_lt_iff₀ Real.pi_pos] at h1; rw [le_div_iff₀ hn_pos]; linarith
    · rw [show (k : ℝ) + 1 = (n : ℝ) by
        rw [show k = n - 1 from min_eq_right (by omega)]; push_cast [hn]; ring,
        mul_div_cancel_left₀ _ hn_pos.ne']
      exact hθ.2
  have hsum_inv_le : ∀ (S : Finset (Fin (n + 1))) (φ : Fin (n + 1) → ℕ),
      Set.InjOn φ S → (∀ j ∈ S, φ j ∈ Finset.Icc 1 (2 * n)) →
      ∑ j ∈ S, (1 : ℝ) / (2 * ((φ j : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) * (1 + Real.log (2 * n : ℕ)) := by
    intro S φ hinj hmem
    rw [show ∑ j ∈ S, (1 : ℝ) / (2 * ((φ j : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * ∑ j ∈ S, ((φ j : ℕ) : ℝ)⁻¹ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have himg : ∑ j ∈ S, ((φ j : ℕ) : ℝ)⁻¹ ≤ ∑ m ∈ Finset.Icc 1 (2 * n), (m : ℝ)⁻¹ := by
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ)⁻¹) (by simpa [Set.InjOn] using hinj)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩; exact hmem j hj
    have hharm := harmonic_le_one_add_log (2 * n)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
    simp only [Rat.cast_inv, Rat.cast_natCast] at hharm; linarith
  have hrefl_le : ∀ j : Fin (n + 1), 1 ≤ k + j.1 → k + 1 + j.1 < 2 * n →
      Real.pi / (2 * (n : ℝ) * min (θ + (j : ℝ) * Real.pi / (n : ℝ))
        (2 * Real.pi - (θ + (j : ℝ) * Real.pi / (n : ℝ)))) ≤
      1 / (2 * ((k + j.1 : ℕ) : ℝ)) + 1 / (2 * ((2 * n - (k + 1) - j.1 : ℕ) : ℝ)) := by
    intro j h1 h2
    have ha_pos : (0 : ℝ) < ((k + j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < ((2 * n - (k + 1) - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA : ((k + j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ θ + (j : ℝ) * Real.pi / (n : ℝ) := by
      rw [Nat.cast_add]; linarith [show ((k : ℝ) + (j : ℝ)) * Real.pi / (n : ℝ) =
        (k : ℝ) * Real.pi / (n : ℝ) + (j : ℝ) * Real.pi / (n : ℝ) by ring]
    have hB : ((2 * n - (k + 1) - j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤
        2 * Real.pi - (θ + (j : ℝ) * Real.pi / (n : ℝ)) := by
      have hsub : ((2 * n - (k + 1) - j.1 : ℕ) : ℝ) + ((k : ℝ) + 1) + (j : ℝ) = 2 * (n : ℝ) := by
        exact_mod_cast (show 2 * n - (k + 1) - j.1 + (k + 1) + j.1 = 2 * n by omega)
      rw [show ((2 * n - (k + 1) - j.1 : ℕ) : ℝ) = 2 * (n : ℝ) - ((k : ℝ) + 1) - (j : ℝ) by
        linarith]
      exact (show (2 * (n : ℝ) - ((k : ℝ) + 1) - (j : ℝ)) * Real.pi / (n : ℝ) =
        2 * Real.pi - (((k : ℝ) + 1) * Real.pi / (n : ℝ) + (j : ℝ) * Real.pi / (n : ℝ)) by
          field_simp [hn_pos.ne']; ring).trans_le (by linarith)
    rcases le_total (θ + (j : ℝ) * Real.pi / (n : ℝ))
        (2 * Real.pi - (θ + (j : ℝ) * Real.pi / (n : ℝ))) with hle | hle
    · rw [min_eq_left hle]
      have hs : Real.pi / (2 * (n : ℝ) * (θ + (j : ℝ) * Real.pi / (n : ℝ))) ≤
          1 / (2 * ((k + j.1 : ℕ) : ℝ)) :=
        (by gcongr : Real.pi / (2 * (n : ℝ) * (θ + (j : ℝ) * Real.pi / (n : ℝ))) ≤
          Real.pi / (2 * (n : ℝ) * (((k + j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))).trans_eq
          (by field_simp [Real.pi_ne_zero, hn_pos.ne', ha_pos.ne'])
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((2 * n - (k + 1) - j.1 : ℕ) : ℝ)) by positivity]
    · rw [min_eq_right hle]
      have hs : Real.pi / (2 * (n : ℝ) * (2 * Real.pi - (θ + (j : ℝ) * Real.pi / (n : ℝ)))) ≤
          1 / (2 * ((2 * n - (k + 1) - j.1 : ℕ) : ℝ)) :=
        (by gcongr : Real.pi / (2 * (n : ℝ) * (2 * Real.pi - (θ + (j : ℝ) * Real.pi / (n : ℝ)))) ≤
          Real.pi / (2 * (n : ℝ) * (((2 * n - (k + 1) - j.1 : ℕ) : ℝ) * Real.pi /
            (n : ℝ)))).trans_eq (by field_simp [Real.pi_ne_zero, hn_pos.ne', hb_pos.ne'])
      linarith [show (0 : ℝ) ≤ 1 / (2 * ((k + j.1 : ℕ) : ℝ)) by positivity]
  let Snear : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ j.1 = k ∨ j.1 = k + 1
  let Sleft : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ j.1 < k
  let Sright : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ k + 1 < j.1
  have hunion : (Finset.univ : Finset (Fin (n + 1))) = Snear ∪ (Sleft ∪ Sright) := by
    ext j; simp only [Snear, Sleft, Sright, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; omega
  have hd1 : Disjoint Snear (Sleft ∪ Sright) := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Snear, Sleft, Sright, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and] at h1 h2; omega
  have hd2 : Disjoint Sleft Sright := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Sleft, Sright, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hSnear : ∑ j ∈ Snear,
      |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤ 2 * Real.pi := by
    have hcard : Snear.card ≤ 2 :=
      (Finset.card_le_card (t := {⟨k, by omega⟩, ⟨k + 1, by omega⟩}) fun j hj ↦ by
        simp only [Snear, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hj.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))).trans
          Finset.card_le_two
    exact (Finset.sum_le_sum fun j _ ↦ abs_eval_basis_clenshawCurtisNode_le_pi hn j hθ).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hcard)
  have hSleft : ∑ j ∈ Sleft,
      |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤
      (3 / 2 : ℝ) * (1 + Real.log (2 * n : ℕ)) := by
    have hterm : ∀ j ∈ Sleft,
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤
        1 / (2 * ((k - j.1 : ℕ) : ℝ)) +
          (1 / (2 * ((k + j.1 : ℕ) : ℝ)) + 1 / (2 * ((2 * n - (k + 1) - j.1 : ℕ) : ℝ))) := by
      intro j hj
      simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hkj_pos : (0 : ℝ) < ((k - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_ge : ((k - j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤
          |θ - (j : ℝ) * Real.pi / (n : ℝ)| := by
        have hle : (j : ℝ) * Real.pi / (n : ℝ) ≤ θ :=
          (by gcongr : (j : ℝ) * Real.pi / (n : ℝ) ≤ (k : ℝ) * Real.pi / (n : ℝ)).trans hθ_lo
        rw [abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub hj.le]; linarith [show
          ((k : ℝ) - (j : ℝ)) * Real.pi / (n : ℝ) =
            (k : ℝ) * Real.pi / (n : ℝ) - (j : ℝ) * Real.pi / (n : ℝ) by ring]
      refine (abs_eval_basis_clenshawCurtisNode_le_far hn j hθ
        (lt_of_lt_of_le (by positivity) hdiff_ge)).trans
        (add_le_add ?_ (hrefl_le j (by omega) (by omega)))
      exact (by gcongr : _ ≤ Real.pi / (2 * (n : ℝ) * (((k - j.1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))
        ).trans_eq (by field_simp [Real.pi_ne_zero, hn_pos.ne', hkj_pos.ne'])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := hsum_inv_le Sleft (fun j ↦ k - j.1)
      (fun a ha b hb hab ↦ by
        simp only [Sleft, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by dsimp only at hab; omega))
      (fun j hj ↦ by
        simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Icc]; omega)
    have h2 := hsum_inv_le Sleft (fun j ↦ k + j.1)
      (fun a _ b _ hab ↦ Fin.ext (by dsimp only at hab; omega))
      (fun j hj ↦ by
        simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Icc]; omega)
    have h3 := hsum_inv_le Sleft (fun j ↦ 2 * n - (k + 1) - j.1)
      (fun a ha b hb hab ↦ by
        simp only [Sleft, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by dsimp only at hab; omega))
      (fun j hj ↦ by
        simp only [Sleft, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Icc]; omega)
    linarith
  have hSright : ∑ j ∈ Sright,
      |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤
      (3 / 2 : ℝ) * (1 + Real.log (2 * n : ℕ)) := by
    have hterm : ∀ j ∈ Sright,
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| ≤
        1 / (2 * ((j.1 - (k + 1) : ℕ) : ℝ)) +
          (1 / (2 * ((k + j.1 : ℕ) : ℝ)) + 1 / (2 * ((2 * n - (k + 1) - j.1 : ℕ) : ℝ))) := by
      intro j hj
      simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hjk_pos : (0 : ℝ) < ((j.1 - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_ge : ((j.1 - (k + 1) : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤
          |θ - (j : ℝ) * Real.pi / (n : ℝ)| := by
        have hle : θ ≤ (j : ℝ) * Real.pi / (n : ℝ) :=
          hθ_hi.trans (by gcongr; exact_mod_cast (show k + 1 ≤ j.1 by omega))
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, Nat.cast_sub (by omega), Nat.cast_add,
          Nat.cast_one]
        linarith [show ((j : ℝ) - ((k : ℝ) + 1)) * Real.pi / (n : ℝ) =
          (j : ℝ) * Real.pi / (n : ℝ) - ((k : ℝ) + 1) * Real.pi / (n : ℝ) by ring]
      refine (abs_eval_basis_clenshawCurtisNode_le_far hn j hθ
        (lt_of_lt_of_le (by positivity) hdiff_ge)).trans
        (add_le_add ?_ (hrefl_le j (by omega) (by omega)))
      exact (by gcongr : _ ≤ Real.pi / (2 * (n : ℝ) * (((j.1 - (k + 1) : ℕ) : ℝ) * Real.pi /
          (n : ℝ)))).trans_eq (by field_simp [Real.pi_ne_zero, hn_pos.ne', hjk_pos.ne'])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 := hsum_inv_le Sright (fun j ↦ j.1 - (k + 1))
      (fun a ha b hb hab ↦ by
        simp only [Sright, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by dsimp only at hab; omega))
      (fun j hj ↦ by
        simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := j.isLt; rw [Finset.mem_Icc]; omega)
    have h2 := hsum_inv_le Sright (fun j ↦ k + j.1)
      (fun a _ b _ hab ↦ Fin.ext (by dsimp only at hab; omega))
      (fun j hj ↦ by
        simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := j.isLt; rw [Finset.mem_Icc]; omega)
    have h3 := hsum_inv_le Sright (fun j ↦ 2 * n - (k + 1) - j.1)
      (fun a _ b _ hab ↦ by have := a.isLt; have := b.isLt; exact Fin.ext (by dsimp at hab; omega))
      (fun j hj ↦ by
        simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := j.isLt; rw [Finset.mem_Icc]; omega)
    linarith
  have hlog2 : Real.log ((2 * n : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hn_pos.ne']
    linarith [(Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])]
  have hsplit :
      ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| =
      (∑ j ∈ Snear, |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)|) +
        ((∑ j ∈ Sleft, |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)|) +
          ∑ j ∈ Sright,
            |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)|) := by
    rw [← Finset.sum_union hd2, ← Finset.sum_union hd1, ← hunion]
  linarith [hsplit, hSnear, hSleft, hSright]

/-- **Logarithmic upper bound on the Chebyshev–Lobatto Lebesgue constant**:
there exists $C > 0$ such that $\Lambda_n^{\mathrm{CC}} \le C (1 + \log n)$ for all $n \ge 1$. -/
theorem exists_lebesgueConstant_clenshawCurtisNode_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤ C * (1 + Real.log n) := by
  refine ⟨2 * Real.pi + 6, by positivity, fun n hn ↦ ?_⟩
  nlinarith [lebesgueConstant_clenshawCurtisNode_le hn,
    Real.log_nonneg (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ)), Real.pi_pos]

/-- **Logarithmic operator-norm bound for Clenshaw–Curtis interpolation**:
there exists $C > 0$ such that $\|L_n^{\mathrm{CC}}\| \le C (1 + \log n)$ for all $n \ge 1$. -/
theorem exists_norm_clenshawCurtisProjector_le :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ‖clenshawCurtisProjector n‖ ≤ C * (1 + Real.log n) := by
  obtain ⟨C, hC, hbd⟩ := exists_lebesgueConstant_clenshawCurtisNode_le
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  rw [clenshawCurtisProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (clenshawCurtisNode_mem_Icc n) (injective_clenshawCurtisNode n)]
  exact hbd n hn

/-- **Logarithmic lower bound on the Chebyshev–Lobatto Lebesgue constant**:
for every $n \ge 2$,
$\Lambda_n^{\mathrm{CC}} \ge \frac{1}{2\pi} \log(\lfloor n / 2 \rfloor + 1)$. -/
theorem log_le_lebesgueConstant_clenshawCurtisNode {n : ℕ} (hn : 2 ≤ n) :
    (1 / (2 * Real.pi)) * Real.log ((n / 2 + 1 : ℕ) : ℝ) ≤
      Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set k : ℕ := n / 2
  set θ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / (n : ℝ)
  have hθ_lo : Real.pi / 2 ≤ θ := by
    dsimp only [θ]; rw [div_le_div_iff₀ two_pos hn_pos]
    have : (n : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * k + 1 by omega)
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ 3 * Real.pi / 4 := by
    dsimp only [θ]; rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h2k : 2 * (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 * k + 1 ≤ n + 1 by omega)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith [Real.pi_pos]
  have hsin_nθ : |Real.sin ((n : ℝ) * θ)| = 1 := by
    rw [show (n : ℝ) * θ = Real.pi / 2 + ((k : ℤ) : ℝ) * Real.pi by
          dsimp only [θ]; push_cast; field_simp [hn_pos.ne']; ring,
      Real.sin_add_int_mul_pi, Real.sin_pi_div_two, abs_mul, abs_one, mul_one,
      abs_zpow, abs_neg, abs_one, one_zpow]
  have hsinθ_ge : (1 / 2 : ℝ) ≤ Real.sin θ := by
    have hj := Real.mul_le_sin (x := Real.pi - θ) (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.sin_pi_sub] at hj
    have hq := (show (1 / 2 : ℝ) = 2 / Real.pi * (Real.pi / 4) by field_simp [Real.pi_ne_zero]; ring
      ).trans_le (by gcongr; linarith : 2 / Real.pi * (Real.pi / 4) ≤ 2 / Real.pi * (Real.pi - θ))
    linarith
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hle_const : Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n) x₀ ≤
      Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) := by
    rw [Lagrange.lebesgueConstant_def]
    exact (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)) x₀)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 1 ≤ j.1 ∧ j.1 ≤ k
  have hterm : ∀ j ∈ S, (1 / (2 * Real.pi)) * ((k - j.1 + 1 : ℕ) : ℝ)⁻¹ ≤
      |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    set θj : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
    have hdiff_pos : 0 < θ - θj := by
      have hjk : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj.2
      rw [show θ - θj = ((k : ℝ) + 1 / 2 - (j : ℝ)) * Real.pi / (n : ℝ) by dsimp only [θ, θj]; ring]
      exact div_pos (mul_pos (by linarith) Real.pi_pos) hn_pos
    have hdiff_le : θ - θj ≤ ((k - j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      dsimp only [θ, θj]; rw [Nat.cast_add, Nat.cast_sub hj.2, Nat.cast_one]
      exact (show ((k : ℝ) + 1 / 2) * Real.pi / (n : ℝ) - (j : ℝ) * Real.pi / (n : ℝ) =
        ((k : ℝ) + 1 / 2 - (j : ℝ)) * Real.pi / (n : ℝ) by ring).trans_le (by gcongr; linarith)
    have hcos_ne : Real.cos θ - clenshawCurtisNode n j ≠ 0 := by
      rw [clenshawCurtisNode_eq_cos]
      exact sub_ne_zero.mpr (ne_of_lt (Real.strictAntiOn_cos ⟨by positivity,
        (div_le_iff₀ hn_pos).mpr <| by
          have : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)))
    have hdenom : |Real.cos θ - clenshawCurtisNode n j| ≤
        ((k - j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
      rw [clenshawCurtisNode_eq_cos, Real.cos_sub_cos]; simp only [abs_mul, abs_neg, abs_two]
      have h1 : |Real.sin ((θ + θj) / 2)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.sin ((θ - θj) / 2)| ≤ (θ - θj) / 2 :=
        Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith))
      exact ((by gcongr : _ ≤ 2 * 1 * ((θ - θj) / 2)).trans_eq (by ring)).trans hdiff_le
    have hid := congr_arg abs (mul_eval_basis_clenshawCurtisNode_cos hn1 j θ)
    have hlob : (if j.1 = 0 ∨ j.1 = n then (1 / 2 : ℝ) else 1) = 1 := by
      split_ifs with h
      · rcases h with h | h <;> omega
      · rfl
    rw [hlob, abs_mul, abs_neg, abs_div, abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_one, one_mul, hsin_nθ, one_mul, abs_of_pos hn_pos,
      abs_of_nonneg (show 0 ≤ Real.sin θ by linarith)] at hid
    have hdenom_pos : 0 < |Real.cos θ - clenshawCurtisNode n j| := abs_pos.mpr hcos_ne
    have hm_pos : (0 : ℝ) < ((k - j.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have heval : |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| =
        Real.sin θ / ((n : ℝ) * |Real.cos θ - clenshawCurtisNode n j|) := by
      rw [eq_div_iff (by positivity)]
      have : |Real.cos θ - clenshawCurtisNode n j| *
          |(Lagrange.basis Finset.univ (clenshawCurtisNode n) j).eval (Real.cos θ)| * (n : ℝ) =
          Real.sin θ := by rw [hid]; field_simp [hn_pos.ne']
      linarith
    rw [heval]
    exact (show (1 / (2 * Real.pi)) * ((k - j.1 + 1 : ℕ) : ℝ)⁻¹ =
      (1 / 2 : ℝ) / ((n : ℝ) * (((k - j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) by
        field_simp [Real.pi_ne_zero, hn_pos.ne', hm_pos.ne']).trans_le (by gcongr)
  have hharm := log_add_one_le_harmonic k
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
  simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
  have hbij : ∑ j ∈ S, ((k - j.1 + 1 : ℕ) : ℝ)⁻¹ = ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ :=
    Finset.sum_nbij (fun j : Fin (n + 1) ↦ k - j.1 + 1)
      (fun j hj ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Icc]; omega)
      (fun a ha b hb hab ↦ by
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by dsimp only at hab; omega))
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨⟨k + 1 - m, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun _ _ ↦ rfl)
  refine (mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add, Nat.cast_one] using hharm)
    (by positivity)).trans ?_
  rw [← hbij, Finset.mul_sum]
  exact ((Finset.sum_le_sum hterm).trans (by
    rw [Lagrange.lebesgueFunction_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _)
    ).trans hle_const

/-- **Unbounded growth of the Clenshaw–Curtis operator norm**:
$\|L_n^{\mathrm{CC}}\| \to +\infty$ as $n \to \infty$. -/
theorem tendsto_norm_clenshawCurtisProjector_atTop :
    Tendsto (fun n ↦ ‖clenshawCurtisProjector n‖) atTop atTop := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((n / 2 + 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const two_pos)
    filter_upwards with n
    rw [div_le_iff₀ two_pos]; exact_mod_cast (show n ≤ (n / 2 + 1) * 2 by omega)
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))
      (Real.tendsto_log_atTop.comp hhalf))
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [clenshawCurtisProjector_def, Lagrange.norm_nodalProjector_eq_lebesgueConstant
    (clenshawCurtisNode_mem_Icc n) (injective_clenshawCurtisNode n)]
  exact log_le_lebesgueConstant_clenshawCurtisNode hn

/-- **Divergence witness via Banach–Steinhaus**: there exists a continuous function
$v \in C([-1, 1], \mathbb{R})$ whose Chebyshev–Lobatto Lagrange interpolants
$L_n^{\mathrm{CC}} v$ do not converge uniformly to $v$. -/
theorem exists_not_tendsto_clenshawCurtisProjector :
    ∃ v : C(Set.Icc (-1 : ℝ) 1, ℝ),
      ¬ Tendsto (fun n ↦ clenshawCurtisProjector n v) atTop (𝓝 v) := by
  by_contra h; push Not at h
  have hbdd : ∀ v : C(Set.Icc (-1 : ℝ) 1, ℝ), ∃ C, ∀ n, ‖clenshawCurtisProjector n v‖ ≤ C := by
    intro v
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h v).norm 1 zero_lt_one
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n < N, ‖clenshawCurtisProjector n v‖ ≤ M := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · exact ⟨0, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
      · exact ⟨(Finset.range N).sup' ⟨0, Finset.mem_range.mpr hNpos⟩
            (fun n ↦ ‖clenshawCurtisProjector n v‖), fun n hn ↦
          Finset.le_sup' (fun k ↦ ‖clenshawCurtisProjector k v‖) (Finset.mem_range.mpr hn)⟩
    refine ⟨max M (‖v‖ + 1), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact (hM n hn).trans (le_max_left _ _)
    · have hdist := hN n (Nat.le_of_not_lt hn); rw [Real.dist_eq] at hdist
      exact (show ‖clenshawCurtisProjector n v‖ ≤ ‖v‖ + 1 by
        linarith [(abs_lt.mp hdist).2]).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop.mp tendsto_norm_clenshawCurtisProjector_atTop) (C + 1))
  linarith [hN N le_rfl, hC N]

end Polynomial.Chebyshev

end
