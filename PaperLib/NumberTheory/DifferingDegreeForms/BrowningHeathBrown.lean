module

public import PaperLib.NumberTheory.DifferingDegreeForms.Defs

import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.MultilinearForms
import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.SingularLocus
import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.WeylSubdivision
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Browning--Heath-Brown Minor-Arc Subdivision for Differing-Degree Forms

This module proves the two-dimensional exponential-sum subdivision lemma of T. D. Browning and
D. R. Heath-Brown (*Forms in many variables and differing degrees*, J. Eur. Math. Soc. 19 (2017),
no. 2, 357--394, Lemma 6.1) for pairs of homogeneous integer polynomials $(F, G)$ of differing
degrees $k > d \ge 2$ with $G$ nonsingular, together with an explicit diagonal base case,
hypothesis-sharpness counterexamples, and ergonomic specializations:

- **Explicit diagonal base case**
  (`CircleMethod.pairBoxExpSum_subdivision_diagonal_zero_left`): when $G$ is a nondegenerate
  diagonal form of degree $d \ge 2$ and $\alpha_1 = 0$ ($q = 1, a = 0$), the full
  Browning--Heath-Brown subdivision dichotomy follows directly from coordinate factorization,
  Dirichlet's rational approximation theorem, and the Montgomery--Weyl inequality.
- **Hypothesis-sharpness counterexamples**:
  1. `CircleMethod.not_pairExpSum_subdivision_singular_quad`: dropping nonsingularity of $G$ fails
     for the nonzero homogeneous quadratic $G(x) = x_0 x_1$ in $n = 5$ variables with
     $F = \sum x_i^3$ ($k = 3, d = 2, \kappa = 2$).
  2. `CircleMethod.not_pairExpSum_subdivision_degree_one`: dropping $d \ge 2$ fails at $d = 1$ even
     when $G(x_0) = x_0$ satisfies `IsNonsingularIntForm 1 G` ($n = 1, k = 2, \kappa = 3/4$).
- **Main Browning--Heath-Brown subdivision theorem**
  (`CircleMethod.browningHeathBrown_pairBoxExpSum_subdivision`) and **specializations**
  (`CircleMethod.pairExpSum_subdivision`, `CircleMethod.pairBoxExpSum_subdivision_of_const`,
  `CircleMethod.pairExpSum_subdivision_of_const`,
  `CircleMethod.pairBoxExpSum_subdivision_of_norm_nsmul_le`,
  `CircleMethod.pairExpSum_subdivision_of_norm_nsmul_le`).

## Main declarations

- `CircleMethod.pairBoxExpSum_subdivision_diagonal_zero_left`: explicit diagonal-$G$,
  $\alpha_1 = 0$ subdivision theorem.
- `CircleMethod.not_pairExpSum_subdivision_singular_quad`: singular-quadratic counterexample.
- `CircleMethod.not_pairExpSum_subdivision_degree_one`: linear-form ($d = 1$) counterexample.
- `CircleMethod.browningHeathBrown_pairBoxExpSum_subdivision`: Browning--Heath-Brown (2017),
  Lemma 6.1, proved via Weyl differencing, multidimensional Abel summation, symmetric-matrix
  geometry-of-numbers shrinking, and singular-locus counting.
- `CircleMethod.pairExpSum_subdivision`, `CircleMethod.pairBoxExpSum_subdivision_of_const`,
  `CircleMethod.pairExpSum_subdivision_of_const`,
  `CircleMethod.pairBoxExpSum_subdivision_of_norm_nsmul_le`,
  `CircleMethod.pairExpSum_subdivision_of_norm_nsmul_le`: symmetric-box, scaled-threshold, and
  unreduced major-arc corollaries.
-/

public section

open Finset Polynomial

namespace CircleMethod

/-! ### 1. Diagonal Base Case and Sharpness Counterexamples -/

private lemma norm_unitAddCircle_ge_of_mem_Icc {y : ℝ} (hy0 : 0 ≤ y) (hyhalf : y ≤ 1 / 2) :
    y ≤ ‖(y : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  let m : ℤ := round y
  change y ≤ |y - (m : ℝ)|
  rcases lt_trichotomy m 0 with hm | hm0 | hm
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [hm0]; simp [abs_of_nonneg hy0]
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma pairBoxExpSum_diagonal_zero_left_eq_prod {n d : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (b : Fin n → ℤ) (A B : Fin n → ℤ) (β : ℝ) :
    pairBoxExpSum F (MvPolynomial.diagonalIntForm n d b) A B (0, (β : UnitAddCircle)) =
      ∏ i : Fin n, ∑ m ∈ Icc (A i) (B i),
        CircleMethod.stdExp (β * (b i : ℝ) * (m : ℝ) ^ d) := by
  rw [pairBoxExpSum_def, intBoxFinset_def, Finset.prod_univ_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [smul_zero, zero_add, MvPolynomial.eval_diagonalIntForm, ← QuotientAddGroup.mk_zsmul,
    UnitAddCircle.stdExp_coe, zsmul_eq_mul]
  have hsum : ((∑ i : Fin n, b i * x i ^ d : ℤ) : ℝ) * β =
      ∑ i : Fin n, β * (b i : ℝ) * (x i : ℝ) ^ d := by
    push_cast
    rw [Finset.sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, stdExp_add, ih]

private lemma norm_sum_Icc_shifted_pow_le {d : ℕ} (hd : 2 ≤ d) {X η ε' : ℝ}
    (hX : 1 ≤ X) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε' : 0 < ε')
    {bi aI bI : ℤ} (hbi : bi ≠ 0) (haI : -X ≤ (aI : ℝ)) (hbI : (bI : ℝ) ≤ X)
    {β : ℝ} {q : ℕ} {p : ℤ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hap : |β * (bi : ℝ) - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hq_hi : (q : ℝ) ≤ X ^ ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * η))
    (hq_lo : X ^ (((d - 1 : ℕ) : ℝ) * η) < |(bi : ℝ)| * (q : ℝ)) :
    ‖∑ m ∈ Icc aI bI, CircleMethod.stdExp (β * (bi : ℝ) * (m : ℝ) ^ d)‖ ≤
      PaperLib.Polynomial.weylConst d ε' * (3 : ℝ) ^ (1 + ε') *
        (|(bi : ℝ)| + 2) ^ (1 / (2 : ℝ) ^ (d - 1)) *
        X ^ (1 - 1 / (2 : ℝ) ^ (d - 1) * η + ε') := by
  let K : ℕ := 2 ^ (d - 1)
  let δ : ℝ := 1 / (2 : ℝ) ^ (d - 1)
  have hδp : 0 < δ := by dsimp [δ]; positivity
  have hbi_pos : 0 < |(bi : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hbi)
  rcases lt_or_ge bI aI with hlt | hab
  · rw [Icc_eq_empty (by omega), sum_empty, norm_zero]
    have := PaperLib.Polynomial.weylConst_pos d ε'
    positivity
  · let N : ℕ := (bI - aI + 1).toNat
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hN_int : (N : ℤ) = bI - aI + 1 := Int.toNat_of_nonneg (by omega)
    have hN_le : (N : ℝ) ≤ 3 * X := by
      have h1 : (N : ℝ) = (bI : ℝ) - (aI : ℝ) + 1 := by exact_mod_cast hN_int
      linarith
    let Qp : ℝ[X] := (Polynomial.X + Polynomial.C (aI : ℝ)) ^ d
    have hmon : Qp.Monic := (Polynomial.monic_X_add_C (aI : ℝ)).pow d
    have hdeg_eq : Qp.natDegree = d := by
      dsimp [Qp]
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    let P : ℝ[X] := Polynomial.C (β * (bi : ℝ)) * Qp
    have hP_deg : P.natDegree ≤ d := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, hdeg_eq]
    have hP_coeff : P.coeff d = β * (bi : ℝ) := by
      dsimp [P]
      rw [Polynomial.coeff_C_mul, ← hdeg_eq, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]
    have hshift : (∑ m ∈ Icc aI bI, CircleMethod.stdExp (β * (bi : ℝ) * (m : ℝ) ^ d)) =
        ∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ)) := by
      refine sum_bij' (fun m _ ↦ m - aI) (fun j _ ↦ j + aI)
        (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ sub_add_cancel _ _)
        (fun _ _ ↦ add_sub_cancel_right _ _) (fun m _ ↦ ?_)
      · rw [mem_Icc] at hm; rw [mem_Ico]; omega
      · rw [mem_Ico] at hj; rw [mem_Icc]; omega
      · dsimp [P, Qp]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Int.cast_sub, sub_add_cancel]
    rw [hshift]
    have hweyl := PaperLib.Polynomial.norm_sum_stdExp_le_weylConst hd hN1 hP_deg hq hcop
      (by rwa [hP_coeff]) hε'
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hd_le_K : d ≤ K := by dsimp [K]; have := Nat.lt_two_pow_self (n := d - 1); omega
    have hK_pos : 1 ≤ K := Nat.one_le_two_pow
    have hK_cast : (K : ℝ) = (2 : ℝ) ^ (d - 1) := by dsimp [K]; push_cast; rfl
    have hKδ : (K : ℝ) * δ = 1 := by
      dsimp [δ]; rw [hK_cast]; exact mul_one_div_cancel (by positivity)
    have hq_inv : 1 / (q : ℝ) ≤ |(bi : ℝ)| * X ^ (-(((d - 1 : ℕ) : ℝ) * η)) := by
      rw [Real.rpow_neg (by linarith), div_le_iff₀ hqp]
      have hpos : 0 < X ^ (((d - 1 : ℕ) : ℝ) * η) := Real.rpow_pos_of_pos (by linarith) _
      rw [show |(bi : ℝ)| * (X ^ (((d - 1 : ℕ) : ℝ) * η))⁻¹ * (q : ℝ) =
        (|(bi : ℝ)| * (q : ℝ)) / X ^ (((d - 1 : ℕ) : ℝ) * η) by ring, one_le_div hpos]
      exact hq_lo.le
    have hη_le_dm1 : η ≤ ((d - 1 : ℕ) : ℝ) * η := by
      have h1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
      nlinarith
    have h1 : (N : ℝ) ^ K * (1 / (q : ℝ)) ≤
        (3 : ℝ) ^ K * |(bi : ℝ)| * X ^ ((K : ℝ) - η) := by
      calc
        (N : ℝ) ^ K * (1 / (q : ℝ)) ≤
            (3 * X) ^ K * (|(bi : ℝ)| * X ^ (-(((d - 1 : ℕ) : ℝ) * η))) :=
          mul_le_mul (pow_le_pow_left₀ hNp.le hN_le K) hq_inv (by positivity) (by positivity)
        _ = (3 : ℝ) ^ K * |(bi : ℝ)| * (X ^ (K : ℝ) * X ^ (-(((d - 1 : ℕ) : ℝ) * η))) := by
            rw [mul_pow, Real.rpow_natCast]; ring
        _ = (3 : ℝ) ^ K * |(bi : ℝ)| * X ^ ((K : ℝ) - ((d - 1 : ℕ) : ℝ) * η) := by
            rw [← Real.rpow_add (by linarith : 0 < X)]; ring_nf
        _ ≤ (3 : ℝ) ^ K * |(bi : ℝ)| * X ^ ((K : ℝ) - η) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
              (by positivity)
    have h2 : (N : ℝ) ^ K * (1 / (N : ℝ)) ≤ (3 : ℝ) ^ K * X ^ ((K : ℝ) - η) := by
      have hNpow : (N : ℝ) ^ K * (1 / (N : ℝ)) = (N : ℝ) ^ (K - 1) := by
        have : (N : ℝ) ^ K = (N : ℝ) ^ (K - 1) * (N : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hK_pos]
        rw [this]; field_simp
      rw [hNpow]
      calc
        (N : ℝ) ^ (K - 1) ≤ (3 * X) ^ (K - 1) := pow_le_pow_left₀ hNp.le hN_le (K - 1)
        _ = (3 : ℝ) ^ (K - 1) * X ^ (((K - 1 : ℕ) : ℝ)) := by rw [mul_pow, Real.rpow_natCast]
        _ ≤ (3 : ℝ) ^ K * X ^ ((K : ℝ) - η) := by
            refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1)) ?_
              (by positivity) (by positivity)
            refine Real.rpow_le_rpow_of_exponent_le hX ?_
            rw [Nat.cast_sub hK_pos, Nat.cast_one]
            linarith
    have h3 : (N : ℝ) ^ K * ((q : ℝ) / (N : ℝ) ^ d) ≤ (3 : ℝ) ^ K * X ^ ((K : ℝ) - η) := by
      have hNpow : (N : ℝ) ^ K * ((q : ℝ) / (N : ℝ) ^ d) = (N : ℝ) ^ (K - d) * (q : ℝ) := by
        have : (N : ℝ) ^ K = (N : ℝ) ^ (K - d) * (N : ℝ) ^ d := by
          rw [← pow_add, Nat.sub_add_cancel hd_le_K]
        rw [this]; field_simp
      rw [hNpow]
      calc
        (N : ℝ) ^ (K - d) * (q : ℝ) ≤
            (3 * X) ^ (K - d) * X ^ ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * η) :=
          mul_le_mul (pow_le_pow_left₀ hNp.le hN_le (K - d)) hq_hi hqp.le (by positivity)
        _ = (3 : ℝ) ^ (K - d) * (X ^ (((K - d : ℕ) : ℝ)) *
              X ^ ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * η)) := by
            rw [mul_pow, Real.rpow_natCast, mul_assoc]
        _ = (3 : ℝ) ^ (K - d) * X ^ ((K : ℝ) - ((d - 1 : ℕ) : ℝ) * η) := by
            rw [← Real.rpow_add (by linarith : 0 < X), Nat.cast_sub hd_le_K]
            congr 2; ring
        _ ≤ (3 : ℝ) ^ K * X ^ ((K : ℝ) - η) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le K d))
              (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity) (by positivity)
    have hsum_K : (N : ℝ) ^ K * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ≤
        (3 : ℝ) ^ K * (|(bi : ℝ)| + 2) * X ^ ((K : ℝ) - η) := by
      linarith [show (N : ℝ) ^ K * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) =
        (N : ℝ) ^ K * (1 / (q : ℝ)) + (N : ℝ) ^ K * (1 / (N : ℝ)) +
          (N : ℝ) ^ K * ((q : ℝ) / (N : ℝ) ^ d) by ring,
        show (3 : ℝ) ^ K * (|(bi : ℝ)| + 2) * X ^ ((K : ℝ) - η) =
          (3 : ℝ) ^ K * |(bi : ℝ)| * X ^ ((K : ℝ) - η) +
            (3 : ℝ) ^ K * X ^ ((K : ℝ) - η) + (3 : ℝ) ^ K * X ^ ((K : ℝ) - η) by ring]
    have hroot := Real.rpow_le_rpow (by positivity) hsum_K hδp.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (N : ℝ) K,
      ← Real.rpow_mul hNp.le, hKδ, Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) K,
      ← Real.rpow_mul (by positivity), hKδ, Real.rpow_one,
      ← Real.rpow_mul (by linarith : 0 ≤ X)] at hroot
    have hN_eps : (N : ℝ) ^ ε' ≤ (3 : ℝ) ^ ε' * X ^ ε' :=
      (Real.rpow_le_rpow hNp.le hN_le hε'.le).trans_eq
        (Real.mul_rpow (by positivity) (by linarith))
    have hN_split : (N : ℝ) ^ (1 + ε') = (N : ℝ) ^ ε' * (N : ℝ) := by
      rw [Real.rpow_add hNp, Real.rpow_one, mul_comm]
    refine hweyl.trans ?_
    rw [hN_split, mul_assoc (PaperLib.Polynomial.weylConst d ε'), mul_assoc ((N : ℝ) ^ ε')]
    have hprod_le : (N : ℝ) ^ ε' *
        ((N : ℝ) * (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ δ) ≤
        ((3 : ℝ) ^ ε' * X ^ ε') *
          (3 * (|(bi : ℝ)| + 2) ^ δ * X ^ (((K : ℝ) - η) * δ)) :=
      mul_le_mul hN_eps hroot (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left hprod_le
      (PaperLib.Polynomial.weylConst_pos d ε').le).trans_eq ?_
    have hexp_K : ((K : ℝ) - η) * δ = 1 - δ * η := by
      rw [sub_mul, hKδ]; ring
    have h3_add : (3 : ℝ) ^ ε' * 3 = (3 : ℝ) ^ (1 + ε') := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, mul_comm]
    calc
      PaperLib.Polynomial.weylConst d ε' * (((3 : ℝ) ^ ε' * X ^ ε') *
          (3 * (|(bi : ℝ)| + 2) ^ δ * X ^ (((K : ℝ) - η) * δ))) =
        PaperLib.Polynomial.weylConst d ε' * ((3 : ℝ) ^ ε' * 3) * (|(bi : ℝ)| + 2) ^ δ *
          (X ^ (((K : ℝ) - η) * δ) * X ^ ε') := by ring
      _ = PaperLib.Polynomial.weylConst d ε' * (3 : ℝ) ^ (1 + ε') * (|(bi : ℝ)| + 2) ^ δ *
            X ^ (1 - δ * η + ε') := by
          rw [h3_add, hexp_K, ← Real.rpow_add (by linarith : 0 < X)]

/-- **Diagonal base case of Browning--Heath-Brown subdivision**: for any nondegenerate diagonal
integer form `diagonalIntForm n d b` (`1 ≤ n`, `2 ≤ d`, `∀ i, b i ≠ 0`), any integer polynomial
`F`, and any `κ, ε > 0`, evaluating `pairBoxExpSum` at `(0, α₂)` satisfies the full three-way
subdivision dichotomy uniformly over all integer boxes in `[-X, X]^n`. The hypotheses `0 < κ` and
`θ ≤ 1` are retained to match the signature of `browningHeathBrown_pairBoxExpSum_subdivision`. -/
theorem pairBoxExpSum_subdivision_diagonal_zero_left
    {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    {b : Fin n → ℤ} (hb : ∀ i, b i ≠ 0) (F : MvPolynomial (Fin n) ℤ)
    {κ ε : ℝ} (_hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ (A B : Fin n → ℤ), (∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) →
      ∀ (α₂ : UnitAddCircle),
        ‖pairBoxExpSum F (MvPolynomial.diagonalIntForm n d b) A B (0, α₂)‖ ≤
          C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖r • α₂‖ ≤ X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  let ε' : ℝ := ε / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hε' : 0 < ε' := div_pos hε hn_pos
  let δ : ℝ := 1 / (2 : ℝ) ^ (d - 1)
  let C_fac : Fin n → ℝ := fun i ↦
    PaperLib.Polynomial.weylConst d ε' * (3 : ℝ) ^ (1 + ε') * (|(b i : ℝ)| + 2) ^ δ
  have hC_pos : ∀ i, 0 < C_fac i := fun i ↦ by
    dsimp [C_fac]
    have := PaperLib.Polynomial.weylConst_pos d ε'
    positivity
  refine ⟨∏ i : Fin n, C_fac i, Finset.prod_pos fun i _ ↦ hC_pos i,
    fun {X θ η} hX hθ0 _hθ1 hη0 hη1 A B hAB α₂ ↦ ?_⟩
  rcases le_or_gt (n : ℝ) ((2 : ℝ) ^ (d - 1) * κ) with hsmall | hlarge
  · exact .inr (.inr hsmall)
  by_cases hopt2 : ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
      ‖r • α₂‖ ≤ X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)
  · exact .inr (.inl hopt2)
  refine .inl ?_
  induction α₂ using QuotientAddGroup.induction_on with | H β =>
  rw [pairBoxExpSum_diagonal_zero_left_eq_prod, norm_prod]
  have hη_le1 : η ≤ 1 := by linarith
  have hcoord : ∀ i : Fin n,
      ‖∑ m ∈ Icc (A i) (B i), CircleMethod.stdExp (β * (b i : ℝ) * (m : ℝ) ^ d)‖ ≤
        C_fac i * X ^ (1 - δ * η + ε') := by
    intro i
    let Y : ℝ := X ^ ((d : ℝ) - ((d - 1 : ℕ) : ℝ) * η)
    have hexp_ge1 : 1 ≤ (d : ℝ) - ((d - 1 : ℕ) : ℝ) * η := by
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hY_ge1 : 1 ≤ Y := Real.one_le_rpow hX (by linarith)
    let Q : ℕ := ⌊Y⌋₊
    have hQ_pos : 0 < Q := Nat.floor_pos.mpr hY_ge1
    have hQ_le : (Q : ℝ) ≤ Y := Nat.floor_le (by positivity)
    have hY_lt : Y < (Q : ℝ) + 1 := Nat.lt_floor_add_one Y
    obtain ⟨q_rat, hq_approx, hq_den_le⟩ :=
      Real.exists_rat_abs_sub_le_and_den_le (β * (b i : ℝ)) hQ_pos
    let q : ℕ := q_rat.den
    let p : ℤ := q_rat.num
    have hq1 : 1 ≤ q := q_rat.pos
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hcop : Nat.Coprime p.natAbs q := q_rat.reduced
    have hrat_eq : (q_rat : ℝ) = (p : ℝ) / (q : ℝ) := by
      simpa [p, q] using (Rat.cast_def q_rat)
    have hap : |β * (b i : ℝ) - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
      rw [← hrat_eq]
      refine hq_approx.trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sq]
      have hden_R : (q : ℝ) ≤ (Q : ℝ) + 1 := by
        have : (q : ℝ) ≤ Q := by exact_mod_cast hq_den_le
        linarith
      exact mul_le_mul_of_nonneg_right hden_R hqp.le
    have hq_hi : (q : ℝ) ≤ Y := (by exact_mod_cast hq_den_le : (q : ℝ) ≤ Q).trans hQ_le
    let r : ℕ := (b i).natAbs * q
    have hr1 : 1 ≤ r := Nat.mul_pos (Int.natAbs_pos.mpr (hb i)) hq1
    have hr_norm : ‖r • (β : UnitAddCircle)‖ ≤
        X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ) := by
      have hsign : ‖r • (β : UnitAddCircle)‖ =
          ‖((q : ℝ) * (β * (b i : ℝ)) : UnitAddCircle)‖ := by
        have h1 : r • (β : UnitAddCircle) = (((r : ℝ) * β : ℝ) : UnitAddCircle) := by
          rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
        rw [h1, ← Real.distInt_eq_norm_unitAddCircle, ← Real.distInt_eq_norm_unitAddCircle]
        rcases le_or_gt 0 (b i) with hbi0 | hbi0
        · have habs : ((b i).natAbs : ℝ) = (b i : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hbi0)]
          congr 1; dsimp [r]; push_cast; rw [habs]; ring
        · have habs : ((b i).natAbs : ℝ) = -(b i : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hbi0)]
          rw [← Real.distInt_neg]
          congr 1; dsimp [r]; push_cast; rw [habs]; ring
      rw [hsign, ← Real.distInt_eq_norm_unitAddCircle]
      have hdist : Real.distInt ((q : ℝ) * (β * (b i : ℝ))) ≤ 1 / ((Q : ℝ) + 1) := by
        refine (Real.distInt_le_abs_sub_int _ p).trans ?_
        have hmul : |(q : ℝ) * (β * (b i : ℝ)) - (p : ℝ)| =
            (q : ℝ) * |β * (b i : ℝ) - (q_rat : ℝ)| := by
          calc
            |(q : ℝ) * (β * (b i : ℝ)) - (p : ℝ)| =
                |(q : ℝ) * (β * (b i : ℝ) - (q_rat : ℝ))| := by
              rw [hrat_eq]; congr 1; field_simp
            _ = (q : ℝ) * |β * (b i : ℝ) - (q_rat : ℝ)| := by
              rw [abs_mul, abs_of_pos hqp]
        rw [hmul]
        have := mul_le_mul_of_nonneg_left hq_approx hqp.le
        refine this.trans_eq ?_
        dsimp [q]
        field_simp
      have hY_inv : 1 / ((Q : ℝ) + 1) ≤ Y⁻¹ :=
        one_div_le_one_div_of_le (by positivity) hY_lt.le |>.trans_eq (one_div Y)
      have hY_exp : Y⁻¹ = X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η) := by
        dsimp [Y]
        rw [← Real.rpow_neg (by linarith : 0 ≤ X)]
        congr 1; ring
      refine (hdist.trans (hY_inv.trans_eq hY_exp)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have hr_gt : X ^ (((d - 1 : ℕ) : ℝ) * η) < (r : ℝ) := by
      by_contra! hr_le
      exact hopt2 ⟨r, hr1, hr_le, hr_norm⟩
    have hq_lo : X ^ (((d - 1 : ℕ) : ℝ) * η) < |(b i : ℝ)| * (q : ℝ) := by
      refine hr_gt.trans_eq ?_
      dsimp [r]
      rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    exact norm_sum_Icc_shifted_pow_le hd hX hη0 hη_le1 hε' (hb i) (hAB i).1 (hAB i).2
      hq1 hcop hap hq_hi hq_lo
  have hprod_le : (∏ i : Fin n,
        ‖∑ m ∈ Icc (A i) (B i), CircleMethod.stdExp (β * (b i : ℝ) * (m : ℝ) ^ d)‖) ≤
      (∏ i : Fin n, C_fac i) * X ^ ((n : ℝ) - (n : ℝ) * δ * η + ε) := by
    calc
      (∏ i : Fin n,
          ‖∑ m ∈ Icc (A i) (B i), CircleMethod.stdExp (β * (b i : ℝ) * (m : ℝ) ^ d)‖) ≤
          ∏ i : Fin n, (C_fac i * X ^ (1 - δ * η + ε')) := by
        gcongr with i
        exact hcoord i
      _ = (∏ i : Fin n, C_fac i) * X ^ ((n : ℝ) - (n : ℝ) * δ * η + ε) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast (X ^ (1 - δ * η + ε')) n, ← Real.rpow_mul (by linarith : 0 ≤ X)]
        congr 2
        dsimp [ε']
        field_simp
  refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun i _ ↦ (hC_pos i).le))
  refine Real.rpow_le_rpow_of_exponent_le hX ?_
  have hκ_lt : κ < (n : ℝ) * δ := by
    dsimp [δ]
    rw [mul_one_div]
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  nlinarith

private lemma sum_piFinset_const_succ {m : ℕ} (S : Finset ℤ) (Φ : (Fin (m + 1) → ℤ) → ℂ) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S), Φ x) =
      ∑ x₀ ∈ S, ∑ x' ∈ Fintype.piFinset (fun _ : Fin m ↦ S), Φ (Fin.cons x₀ x') := by
  rw [← sum_product']
  refine sum_bij' (fun x _ ↦ (x 0, Fin.tail x)) (fun p _ ↦ Fin.cons p.1 p.2)
    (fun x hx ↦ ?_) (fun p hp ↦ ?_) (fun x _ ↦ Fin.cons_self_tail x)
    (fun p _ ↦ by ext <;> simp) (fun x _ ↦ by rw [Fin.cons_self_tail])
  · rw [Fintype.mem_piFinset] at hx
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨hx 0, fun i ↦ hx i.succ⟩
  · rw [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    exact fun i ↦ Fin.cases hp.1 (fun j ↦ hp.2 j) i

private lemma sum_Icc_symm_stdExp_mul_div (N : ℕ) (x₀ : ℤ)
    (hx₀ : x₀ ∈ Icc (-(N : ℤ)) (N : ℤ)) :
    (∑ x₁ ∈ Icc (-(N : ℤ)) (N : ℤ),
        CircleMethod.stdExp ((x₀ : ℝ) * (x₁ : ℝ) / (2 * (N : ℝ) + 1))) =
      if x₀ = 0 then ((2 * N + 1 : ℕ) : ℂ) else 0 := by
  let M : ℕ := 2 * N + 1
  have hM_cast : (M : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [M]; push_cast; ring
  rw [← hM_cast]
  rcases eq_or_ne x₀ 0 with rfl | hx0_ne
  · simp only [↓reduceIte, Int.cast_zero, zero_mul, zero_div, stdExp_zero, sum_const,
      Int.card_Icc]
    have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = M := by dsimp [M]; omega
    rw [hcard, nsmul_one]
  · simp only [hx0_ne, ↓reduceIte]
    have hbij : (∑ x₁ ∈ Icc (-(N : ℤ)) (N : ℤ),
          CircleMethod.stdExp ((x₀ : ℝ) * (x₁ : ℝ) / (M : ℝ))) =
        CircleMethod.stdExp (-(x₀ : ℝ) * (N : ℝ) / (M : ℝ)) *
          ∑ j ∈ range M, (CircleMethod.stdExp ((x₀ : ℝ) / (M : ℝ))) ^ j := by
      rw [mul_sum]
      refine sum_bij' (fun x₁ _ ↦ (x₁ + (N : ℤ)).toNat) (fun j _ ↦ (j : ℤ) - (N : ℤ))
        (fun x₁ hx₁ ↦ ?_) (fun j hj ↦ ?_) (fun x₁ hx₁ ↦ ?_) (fun j _ ↦ by omega) (fun x₁ hx₁ ↦ ?_)
      · rw [mem_Icc] at hx₁; rw [mem_range]; dsimp [M]; omega
      · rw [mem_range] at hj; rw [mem_Icc]; dsimp [M] at hj; omega
      · rw [mem_Icc] at hx₁; omega
      · rw [mem_Icc] at hx₁
        have hj_cast : (((x₁ + (N : ℤ)).toNat : ℕ) : ℝ) = (x₁ : ℝ) + (N : ℝ) := by
          have : (((x₁ + (N : ℤ)).toNat : ℕ) : ℤ) = x₁ + (N : ℤ) :=
            Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add, hj_cast]
        congr 1; ring
    rw [hbij]
    let ζ : ℂ := CircleMethod.stdExp ((x₀ : ℝ) / (M : ℝ))
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]
      rw [← CircleMethod.stdExp_nat_mul]
      have hM0 : (M : ℝ) ≠ 0 := by dsimp [M]; positivity
      rw [mul_div_cancel₀ _ hM0, CircleMethod.stdExp_intCast]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [mem_Icc] at hx₀
      have habs : |(x₀ : ℝ) / (M : ℝ)| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by dsimp [M]; positivity : (0 : ℝ) < M),
          div_lt_div_iff₀ (by dsimp [M]; positivity) zero_lt_two]
        have hx_abs : |(x₀ : ℝ)| ≤ N :=
          abs_le.mpr ⟨by exact_mod_cast hx₀.1, by exact_mod_cast hx₀.2⟩
        linarith [hM_cast]
      have hpos : 0 < |(x₀ : ℝ) / (M : ℝ)| :=
        abs_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr hx0_ne) (by dsimp [M]; positivity))
      have hnorm0 : ‖(((x₀ : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)‖ = 0 := by
        rw [← Real.distInt_eq_norm_unitAddCircle, Real.distInt_eq_zero_iff]
        dsimp [ζ] at h1
        rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        refine ⟨m, ?_⟩
        have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hm' : (((x₀ : ℝ) / (M : ℝ) : ℝ) : ℂ) = (m : ℂ) :=
          mul_left_cancel₀ hI (by linear_combination hm)
        exact_mod_cast hm'
      rcases le_or_gt 0 ((x₀ : ℝ) / (M : ℝ)) with hnn | hneg
      · have := norm_unitAddCircle_ge_of_mem_Icc hnn (by linarith [abs_of_nonneg hnn])
        linarith [abs_of_nonneg hnn]
      · have hnn' : 0 ≤ -((x₀ : ℝ) / (M : ℝ)) := by linarith
        have := norm_unitAddCircle_ge_of_mem_Icc hnn' (by linarith [abs_of_neg hneg])
        rw [QuotientAddGroup.mk_neg, norm_neg] at this
        linarith [abs_of_neg hneg]
    have hgeom : (∑ j ∈ range M, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζM, sub_self]
    have hsum0 : (∑ j ∈ range M, ζ ^ j) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    change _ * (∑ j ∈ range M, ζ ^ j) = 0
    rw [hsum0, mul_zero]

/-- **Hypothesis-sharpness counterexample (singular `G`)**:
for `n = 5`, `k = 3`, `d = 2`, the nonsingular cubic `F = ∑ i, X i ^ 3`, and the nonzero
homogeneous singular quadratic `G = X 0 * X 1` (`¬ G.IsNonsingularIntForm 2`), the
Browning--Heath-Brown subdivision dichotomy fails at `κ = 2`, `θ = 1 / 8`, `η = 3 / 4`,
`ε = 1 / 4`, `q = 1`, `a = 0`, and `α.1 = 0`. -/
theorem not_pairExpSum_subdivision_singular_quad :
    let F : MvPolynomial (Fin 5) ℤ := MvPolynomial.diagonalIntForm 5 3 (fun _ ↦ 1)
    let G : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1
    F.IsHomogeneous 3 ∧ F.IsNonsingularIntForm 3 ∧
      G.IsHomogeneous 2 ∧ G ≠ 0 ∧ ¬ G.IsNonsingularIntForm 2 ∧
      ¬ (∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (α₂ : UnitAddCircle),
          ‖pairExpSum F G (N : ℝ) (0, α₂)‖ ≤
            C * (N : ℝ) ^ ((5 : ℝ) - 2 * (3 / 4 : ℝ) + (1 / 4 : ℝ)) ∨
            (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (N : ℝ) ^ (((2 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ)) ∧
              ‖r • α₂‖ ≤ (N : ℝ) ^ (-(2 : ℝ) + ((2 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) + (1 / 8 : ℝ))) ∨
            (5 : ℝ) ≤ (2 : ℝ) ^ (2 - 1) * 2) := by
  intro F G
  have hF_hom : F.IsHomogeneous 3 := MvPolynomial.isHomogeneous_diagonalIntForm 5 3 _
  have hF_ns : F.IsNonsingularIntForm 3 := MvPolynomial.isNonsingularIntForm_sum_pow 5 (by omega)
  have hG_hom : G.IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 5)).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 5))
  have hG_ne : G ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 1, 0, 0, 0]) h0
    simp [G] at hev
  have hG_sing : ¬ G.IsNonsingularIntForm 2 := by
    intro hns
    let v : Fin 5 → AlgebraicClosure ℚ := Pi.single (2 : Fin 5) 1
    have hv : v ≠ 0 := fun hv0 ↦
      (one_ne_zero : (1 : AlgebraicClosure ℚ) ≠ 0) (by simpa [v] using congrFun hv0 (2 : Fin 5))
    have hval : MvPolynomial.aeval v (G.map (Int.castRingHom ℚ)) = 0 := by
      simp [G, v]
    obtain ⟨j, hj⟩ :=
      hns.hasNonsingularCone_rat.exists_aeval_pderiv_ne_zero (AlgebraicClosure ℚ) v hv hval
    apply hj
    dsimp [G]
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.pderiv_mul]
    fin_cases j <;> simp [v]
  refine ⟨hF_hom, hF_ns, hG_hom, hG_ne, hG_sing, ?_⟩
  rintro ⟨C, hC, H⟩
  let N : ℕ := max (3 ^ 8) ((⌊C⌋₊ + 1) ^ 4)
  have hN1 : 1 ≤ N := le_trans (by norm_num) (le_max_left _ _)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_38 : (3 : ℝ) ^ 8 ≤ (N : ℝ) := by
    exact_mod_cast le_max_left (3 ^ 8) ((⌊C⌋₊ + 1) ^ 4)
  let β : ℝ := 1 / (2 * (N : ℝ) + 1)
  have hval_sum : pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle)) =
      ((2 * N + 1 : ℕ) : ℂ) ^ 4 := by
    have hfl : ⌊(N : ℝ)⌋ = (N : ℤ) := Int.floor_natCast N
    rw [pairExpSum_def, hfl, show ((0 : UnitAddCircle), (β : UnitAddCircle)) =
      (((0 : ℝ) : UnitAddCircle), (β : UnitAddCircle)) by simp, pairBoxExpSum_coe, intBoxFinset_def]
    simp_rw [sum_piFinset_const_succ (m := 4), sum_piFinset_const_succ (m := 3)]
    let S := Icc (-(N : ℤ)) (N : ℤ)
    have hcard_S : #S = 2 * N + 1 := by
      dsimp [S]; rw [Int.card_Icc]; omega
    have hinner : ∀ x₀ ∈ S, (∑ x₁ ∈ S, ∑ x'' ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S),
        CircleMethod.stdExp (0 * ↑(MvPolynomial.eval (Fin.cons x₀ (Fin.cons x₁ x'')) F) +
          β * ↑(MvPolynomial.eval (Fin.cons x₀ (Fin.cons x₁ x'')) G))) =
        (((2 * N + 1 : ℕ) : ℂ) ^ 3) *
          if x₀ = 0 then ((2 * N + 1 : ℕ) : ℂ) else 0 := by
      intro x₀ hx₀
      have hconst : ∀ x₁ ∈ S, (∑ x'' ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S),
          CircleMethod.stdExp (0 * ↑(MvPolynomial.eval (Fin.cons x₀ (Fin.cons x₁ x'')) F) +
            β * ↑(MvPolynomial.eval (Fin.cons x₀ (Fin.cons x₁ x'')) G))) =
          (((2 * N + 1 : ℕ) : ℂ) ^ 3) *
            CircleMethod.stdExp ((x₀ : ℝ) * (x₁ : ℝ) / (2 * (N : ℝ) + 1)) := by
        intro x₁ _
        have hev : ∀ x'' : Fin 3 → ℤ,
            0 * ↑(MvPolynomial.eval (Fin.cons x₀ (Fin.cons x₁ x'')) F) +
              β * ↑(MvPolynomial.eval (Fin.cons x₀ (Fin.cons x₁ x'')) G) =
            (x₀ : ℝ) * (x₁ : ℝ) / (2 * (N : ℝ) + 1) := fun x'' ↦ by
          simp only [G, MvPolynomial.eval_mul, MvPolynomial.eval_X, Fin.cons_zero, Fin.cons_one,
            zero_mul, zero_add, Int.cast_mul, β]
          ring
        simp_rw [hev, sum_const, Fintype.card_piFinset_const, hcard_S, nsmul_eq_mul, Nat.cast_pow]
      rw [sum_congr rfl hconst, ← mul_sum, sum_Icc_symm_stdExp_mul_div N x₀ hx₀]
    rw [sum_congr rfl hinner, ← mul_sum, sum_ite_eq' S 0]
    have h0S : (0 : ℤ) ∈ S := by dsimp [S]; rw [mem_Icc]; omega
    simp only [h0S, ↓reduceIte]
    ring
  have hnorm_sum : (N : ℝ) ^ 4 < ‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ := by
    rw [hval_sum, norm_pow, Complex.norm_natCast]
    have hlt : (N : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact pow_lt_pow_left₀ hlt hNp.le (by norm_num)
  rcases H N hN1 (β : UnitAddCircle) with h1 | ⟨r, hr1, hr_hi, hr_norm⟩ | h3
  · have hexp1 : (5 : ℝ) - 2 * (3 / 4 : ℝ) + (1 / 4 : ℝ) = 15 / 4 := by norm_num
    rw [hexp1] at h1
    have hC_lt : C < (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1_lt : C < (⌊C⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one C
      have h2_le : ((⌊C⌋₊ : ℝ) + 1) ^ 4 ≤ (N : ℝ) := by
        have : (⌊C⌋₊ + 1) ^ 4 ≤ N := le_max_right _ _
        exact_mod_cast this
      have hroot := Real.rpow_le_rpow (by positivity) h2_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast ((⌊C⌋₊ : ℝ) + 1) 4, ← Real.rpow_mul (by positivity)] at hroot
      norm_num at hroot
      linarith
    have hmul : C * (N : ℝ) ^ (15 / 4 : ℝ) < (N : ℝ) ^ 4 := by
      calc
        C * (N : ℝ) ^ (15 / 4 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (15 / 4 : ℝ) :=
          mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hNp _)
        _ = (N : ℝ) ^ ((1 / 4 : ℝ) + (15 / 4 : ℝ)) := (Real.rpow_add hNp _ _).symm
        _ = (N : ℝ) ^ 4 := by norm_num
    linarith
  · have hr_le_N : (r : ℝ) ≤ (N : ℝ) := by
      refine hr_hi.trans ?_
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
    have hrβ_half : (r : ℝ) * β ≤ 1 / 2 := by
      dsimp [β]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have hrβ_ge : 1 / (2 * (N : ℝ) + 1) ≤ ‖r • (β : UnitAddCircle)‖ := by
      have hsmul : r • (β : UnitAddCircle) = (((r : ℝ) * β : ℝ) : UnitAddCircle) := by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [hsmul]
      have h1 : 1 / (2 * (N : ℝ) + 1) ≤ (r : ℝ) * β := by
        dsimp [β]
        rw [mul_one_div]
        have hr1_R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        exact div_le_div_of_nonneg_right hr1_R (by positivity)
      exact h1.trans (norm_unitAddCircle_ge_of_mem_Icc (by dsimp [β]; positivity) hrβ_half)
    have hexp2 : -(2 : ℝ) + ((2 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) + (1 / 8 : ℝ) = -(9 / 8 : ℝ) := by
      norm_num
    rw [hexp2, Real.rpow_neg hNp.le, ← one_div] at hr_norm
    have hN18 : (3 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hN_38 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (3 : ℝ) 8, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    have hN98 : 2 * (N : ℝ) + 1 < (N : ℝ) ^ (9 / 8 : ℝ) := by
      have hsplit : (N : ℝ) ^ (9 / 8 : ℝ) = (N : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
        rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add hNp, Real.rpow_one]
      rw [hsplit]
      have hN2 : (2 : ℝ) ≤ N := by linarith [hN_38, show (2 : ℝ) ≤ (3 : ℝ) ^ 8 by norm_num]
      nlinarith
    have hlt_div : 1 / (N : ℝ) ^ (9 / 8 : ℝ) < 1 / (2 * (N : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hN98
    linarith
  · norm_num at h3

/-- **Hypothesis-sharpness counterexample (`d = 1`)**:
for `n = 1`, `k = 2`, `d = 1`, `F = X 0 ^ 2`, and the nonsingular linear form `G = X 0`
(`G.IsNonsingularIntForm 1`), the Browning--Heath-Brown subdivision dichotomy fails at `κ = 3 / 4`,
`θ = 1 / 4`, `η = 3 / 4`, `ε = 1 / 8`, `q = 1`, `a = 0`, and `α.1 = 0`, showing that the
degree assumption `2 ≤ d` is indispensable. -/
theorem not_pairExpSum_subdivision_degree_one :
    let F : MvPolynomial (Fin 1) ℤ := MvPolynomial.diagonalIntForm 1 2 (fun _ ↦ 1)
    let G : MvPolynomial (Fin 1) ℤ := MvPolynomial.diagonalIntForm 1 1 (fun _ ↦ 1)
    F.IsHomogeneous 2 ∧ G.IsNonsingularIntForm 1 ∧
      ¬ (∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (α₂ : UnitAddCircle),
          ‖pairExpSum F G (N : ℝ) (0, α₂)‖ ≤
            C * (N : ℝ) ^ ((1 : ℝ) - (3 / 4 : ℝ) * (3 / 4 : ℝ) + (1 / 8 : ℝ)) ∨
            (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (N : ℝ) ^ (((1 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ)) ∧
              ‖r • α₂‖ ≤ (N : ℝ) ^ (-(1 : ℝ) + ((1 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) + (1 / 4 : ℝ))) ∨
            (1 : ℝ) ≤ (2 : ℝ) ^ (1 - 1) * (3 / 4 : ℝ)) := by
  intro F G
  refine ⟨MvPolynomial.isHomogeneous_diagonalIntForm 1 2 _,
    MvPolynomial.isNonsingularIntForm_sum_pow 1 le_rfl, ?_⟩
  rintro ⟨C, hC, H⟩
  let K : ℕ := max 4 ((⌊C * Real.pi⌋₊ + 1) ^ 2)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hKp : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK4_R : (4 : ℝ) ≤ K := by exact_mod_cast hK4
  let N : ℕ := K ^ 8
  have hN1 : 1 ≤ N := Nat.one_le_pow 8 K (by omega)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_cast : (N : ℝ) = (K : ℝ) ^ 8 := by dsimp [N]; push_cast; rfl
  let M : ℕ := 2 * N + 1
  have hM_cast : (M : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [M]; push_cast; ring
  let β : ℝ := (2 * (K : ℝ) ^ 3 + 1) / (2 * (M : ℝ))
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_hi : β ≤ 1 / (K : ℝ) ^ 5 := by
    dsimp [β]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [hM_cast, hN_cast]
    have hK5_pos : (0 : ℝ) < (K : ℝ) ^ 5 := by positivity
    have hK5_le : (K : ℝ) ^ 5 ≤ (K : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
    linarith [show (2 * (K : ℝ) ^ 3 + 1) * (K : ℝ) ^ 5 = 2 * (K : ℝ) ^ 8 + (K : ℝ) ^ 5 by ring]
  have hβ_lo : 1 / (3 * (K : ℝ) ^ 5) < β := by
    dsimp [β]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [hM_cast, hN_cast]
    have hK8 : (1 : ℝ) < (K : ℝ) ^ 8 := one_lt_pow₀ (by linarith) (by omega)
    have hK5_pos : (0 : ℝ) < (K : ℝ) ^ 5 := by positivity
    linarith [show (2 * (K : ℝ) ^ 3 + 1) * (3 * (K : ℝ) ^ 5) =
      6 * (K : ℝ) ^ 8 + 3 * (K : ℝ) ^ 5 by ring]
  have hβ_half : β ≤ 1 / 2 := by
    have hK5 : (2 : ℝ) ≤ (K : ℝ) ^ 5 := by
      calc (2 : ℝ) ≤ 4 ^ 5 := by norm_num
        _ ≤ (K : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hK4_R 5
    exact hβ_hi.trans (one_div_le_one_div_of_le zero_lt_two hK5)
  have hsum_eq : pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle)) =
      CircleMethod.stdExp (-(N : ℝ) * β) *
        ∑ j ∈ range M, (CircleMethod.stdExp β) ^ j := by
    have hfl : ⌊(N : ℝ)⌋ = (N : ℤ) := Int.floor_natCast N
    rw [pairExpSum_def, hfl,
      pairBoxExpSum_diagonal_zero_left_eq_prod F (fun _ : Fin 1 ↦ (1 : ℤ)) _ _ β,
      Fin.prod_univ_one]
    rw [mul_sum]
    refine sum_bij' (fun m _ ↦ (m + (N : ℤ)).toNat) (fun j _ ↦ (j : ℤ) - (N : ℤ))
      (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ by omega) (fun m hm ↦ ?_)
    · rw [mem_Icc] at hm; rw [mem_range]; dsimp [M]; omega
    · rw [mem_range] at hj; rw [mem_Icc]; dsimp [M] at hj; omega
    · rw [mem_Icc] at hm; omega
    · rw [mem_Icc] at hm
      have hj_cast : (((m + (N : ℤ)).toNat : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) := by
        have : (((m + (N : ℤ)).toNat : ℕ) : ℤ) = m + (N : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add, hj_cast]
      congr 1; push_cast; ring
  have hnorm_prod : ‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ *
      ‖CircleMethod.stdExp β - 1‖ = 2 := by
    rw [hsum_eq, norm_mul, CircleMethod.norm_stdExp, one_mul, ← norm_mul, geom_sum_mul,
      ← CircleMethod.stdExp_nat_mul]
    have hMβ : (M : ℝ) * β = (1 / 2 : ℝ) + ((K ^ 3 : ℕ) : ℤ) := by
      dsimp [β]
      have hM0 : (M : ℝ) ≠ 0 := by dsimp [M]; positivity
      push_cast; field_simp; ring
    have hexp_half : CircleMethod.stdExp (1 / 2 : ℝ) = -1 := by
      rw [CircleMethod.stdExp_def,
        show (2 * (Real.pi : ℂ) * Complex.I * ↑(1 / 2 : ℝ)) = Real.pi * Complex.I by
          push_cast; ring,
        Complex.exp_pi_mul_I]
    rw [hMβ, CircleMethod.stdExp_add_intCast, hexp_half]
    norm_num
  have hlip : ‖CircleMethod.stdExp β - 1‖ ≤ 2 * Real.pi * β := by
    simpa [abs_of_pos hβ_pos] using CircleMethod.norm_stdExp_sub_stdExp_le β 0
  have hnorm_ge : (K : ℝ) ^ 5 / Real.pi ≤
      ‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ := by
    have h1 : 2 ≤ ‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ * (2 * Real.pi * β) := by
      linarith [mul_le_mul_of_nonneg_left hlip
        (norm_nonneg (pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))))]
    have h2 : 2 * Real.pi * β ≤ 2 * Real.pi * (1 / (K : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_left hβ_hi (by positivity)
    have h3 : 1 ≤ ‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ *
        (Real.pi / (K : ℝ) ^ 5) := by
      have := mul_le_mul_of_nonneg_left h2
        (norm_nonneg (pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))))
      linarith [show ‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ *
        (2 * Real.pi * (1 / (K : ℝ) ^ 5)) =
        2 * (‖pairExpSum F G (N : ℝ) (0, (β : UnitAddCircle))‖ *
          (Real.pi / (K : ℝ) ^ 5)) by ring]
    rw [div_le_iff₀ Real.pi_pos]
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 5)
    rw [one_mul] at h4
    refine h4.trans_eq ?_
    field_simp
  rcases H N hN1 (β : UnitAddCircle) with h1 | ⟨r, hr1, hr_hi, hr_norm⟩ | h3
  · have hexp1 : (1 : ℝ) - (3 / 4 : ℝ) * (3 / 4 : ℝ) + (1 / 8 : ℝ) = 9 / 16 := by norm_num
    have hNK_rpow : (N : ℝ) ^ (9 / 16 : ℝ) = (K : ℝ) ^ (9 / 2 : ℝ) := by
      rw [hN_cast, ← Real.rpow_natCast (K : ℝ) 8, ← Real.rpow_mul hKp.le]
      norm_num
    rw [hexp1, hNK_rpow] at h1
    have hCpi_lt : C * Real.pi < (K : ℝ) ^ (1 / 2 : ℝ) := by
      have hfl_lt : C * Real.pi < (⌊C * Real.pi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (C * Real.pi)
      have hsq_le : ((⌊C * Real.pi⌋₊ : ℝ) + 1) ^ 2 ≤ (K : ℝ) := by
        have : (⌊C * Real.pi⌋₊ + 1) ^ 2 ≤ K := le_max_right _ _
        exact_mod_cast this
      have hroot := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast ((⌊C * Real.pi⌋₊ : ℝ) + 1) 2,
        ← Real.rpow_mul (by positivity)] at hroot
      norm_num at hroot
      linarith
    have hC_lt : C < (K : ℝ) ^ (1 / 2 : ℝ) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr hCpi_lt
    have hstrict : C * (K : ℝ) ^ (9 / 2 : ℝ) < (K : ℝ) ^ 5 / Real.pi := by
      calc
        C * (K : ℝ) ^ (9 / 2 : ℝ) <
            ((K : ℝ) ^ (1 / 2 : ℝ) / Real.pi) * (K : ℝ) ^ (9 / 2 : ℝ) :=
          mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hKp _)
        _ = ((K : ℝ) ^ (1 / 2 : ℝ) * (K : ℝ) ^ (9 / 2 : ℝ)) / Real.pi := div_mul_eq_mul_div _ _ _
        _ = (K : ℝ) ^ ((1 / 2 : ℝ) + (9 / 2 : ℝ)) / Real.pi := by
            rw [← Real.rpow_add hKp]
        _ = (K : ℝ) ^ 5 / Real.pi := by norm_num
    linarith
  · have hr_eq1 : r = 1 := by
      have hr_le1 : (r : ℝ) ≤ 1 := by simpa using hr_hi
      have : r ≤ 1 := by exact_mod_cast hr_le1
      omega
    rw [hr_eq1, one_smul] at hr_norm
    have hexp2 : -(1 : ℝ) + ((1 - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) + (1 / 4 : ℝ) = -(3 / 4 : ℝ) := by
      norm_num
    have hNK_neg : (N : ℝ) ^ (-(3 / 4 : ℝ)) = 1 / (K : ℝ) ^ 6 := by
      rw [hN_cast, ← Real.rpow_natCast (K : ℝ) 8, ← Real.rpow_mul hKp.le,
        show ((8 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -(6 : ℝ) by norm_num,
        Real.rpow_neg hKp.le, show (K : ℝ) ^ (6 : ℝ) = (K : ℝ) ^ 6 by norm_num, one_div]
    rw [hexp2, hNK_neg] at hr_norm
    have hnorm_lo : β ≤ ‖(β : UnitAddCircle)‖ :=
      norm_unitAddCircle_ge_of_mem_Icc hβ_pos.le hβ_half
    have hK6 : 1 / (K : ℝ) ^ 6 < 1 / (3 * (K : ℝ) ^ 5) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have hK5_pos : 0 < (K : ℝ) ^ 5 := by positivity
      calc 3 * (K : ℝ) ^ 5 < K * (K : ℝ) ^ 5 := mul_lt_mul_of_pos_right (by linarith) hK5_pos
        _ = (K : ℝ) ^ 6 := by ring
    linarith
  · norm_num at h3

/-! ### 2. Main Browning--Heath-Brown Subdivision Theorem -/

/-- **Browning--Heath-Brown minor-arc subdivision lemma** (T. D. Browning and D. R. Heath-Brown,
*Forms in many variables and differing degrees*, J. Eur. Math. Soc. 19 (2017), no. 2, 357--394,
Lemma 6.1): let `1 ≤ n`, `2 ≤ d < k`, `F ∈ ℤ[X_0, …, X_{n-1}]` be homogeneous of degree `k`, and
`G ∈ ℤ[X_0, …, X_{n-1}]` be a nonsingular integer form of degree `d`. For any `κ, ε > 0`, there
exists `C > 0` such that for all `X ≥ 1`, `0 < θ ≤ 1`, `0 < η ≤ 1 - θ`, every integer box
`∏ i, [A i, B i] ⊆ [-X, X]^n`, every coprime rational `a / q` (`1 ≤ q ≤ X ^ θ`), and every
`α ∈ (ℝ / ℤ)^2` with `‖α.1 - a / q‖ ≤ q⁻¹ * X ^ (-k + θ)`, at least one of the following holds:
1. `‖pairBoxExpSum F G A B α‖ ≤ C * X ^ (n - κ * η + ε)`,
2. there exists `1 ≤ r ≤ X ^ ((d - 1) * η)` with `‖(q * r) • α.2‖ ≤ X ^ (-d + (d - 1) * η + θ)`, or
3. `n ≤ 2 ^ (d - 1) * κ`. -/
theorem browningHeathBrown_pairBoxExpSum_subdivision
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k)
    [hG : G.IsNonsingularIntForm d]
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ (A B : Fin n → ℤ), (∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) →
      ∀ {a : ℤ} {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ θ → Nat.Coprime a.natAbs q →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤
          (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) →
        ‖pairBoxExpSum F G A B α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖(q * r) • α.2‖ ≤ X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  by_cases hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ
  · exact ⟨1, zero_lt_one,
      fun {_ _ _} _ _ _ _ _ _ _ _ {_ _} _ _ _ _ _ ↦ Or.inr (Or.inr hn_le)⟩
  · have hn_gt : (2 : ℝ) ^ (d - 1) * κ < (n : ℝ) := lt_of_not_ge hn_le
    obtain ⟨C_G, hC_G_pos, hC_G⟩ :=
      PaperLib.NumberTheory.Analytic.DifferingDegreeForms.exists_polyMultilinearForm_bound
        (by omega : 1 ≤ d) hG.isHomogeneous
    obtain ⟨C_sing, _, hC_sing⟩ :=
      PaperLib.NumberTheory.Analytic.DifferingDegreeForms.exists_card_singularLocus_le
        hn hd (G := G)
    let M_G : ℝ := max 1 C_G
    have hM_G_ge1 : 1 ≤ M_G := le_max_left _ _
    have hM_G_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one hM_G_ge1
    let c₀ : ℝ := min (1 / 4) (M_G ^ (-(1 / ((d - 1 : ℕ) : ℝ))))
    have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM_G_pos _)
    have hc₀_le : c₀ ≤ 1 / 4 := min_le_left _ _
    have hC_G_c₀ : C_G * c₀ ^ (d - 1) ≤ 1 := by
      have hc₀_le_pow : c₀ ≤ M_G ^ (-(1 / ((d - 1 : ℕ) : ℝ))) := min_le_right _ _
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < d - 1 by omega)
      have hpow_le : c₀ ^ (d - 1) ≤ M_G⁻¹ := by
        calc c₀ ^ (d - 1) ≤ (M_G ^ (-(1 / ((d - 1 : ℕ) : ℝ)))) ^ (d - 1) :=
              pow_le_pow_left₀ hc₀_pos.le hc₀_le_pow _
          _ = M_G ^ ((-(1 / ((d - 1 : ℕ) : ℝ))) * ((d - 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hM_G_pos.le]
          _ = M_G ^ (-(1 : ℝ)) := by congr 1; field_simp [hd1_pos.ne']
          _ = M_G⁻¹ := Real.rpow_neg_one M_G
      calc C_G * c₀ ^ (d - 1) ≤ M_G * M_G⁻¹ :=
            mul_le_mul (le_max_right _ _) hpow_le (by positivity) hM_G_pos.le
        _ = 1 := mul_inv_cancel₀ hM_G_pos.ne'
    open PaperLib.NumberTheory.Analytic.DifferingDegreeForms in
    obtain ⟨C, hC_pos, hmain⟩ := exists_pairBoxExpSum_le_or_shrunkTorusFinset_ge
      hn hd hdk hF hG.isHomogeneous hκ hε hc₀_pos hc₀_le hn_gt C_sing
    refine ⟨C, hC_pos, fun {X θ η} hX hθ0 hθ1 hη0 hη1 A B hAB {a q} hq hqX _hcop α hα1 ↦ ?_⟩
    rcases hmain hX hθ0 hθ1 hη0 hη1 A B hAB hq hqX α hα1 with h1 | ⟨hH_ge1, hcard_gt⟩
    · exact Or.inl h1
    · refine Or.inr (Or.inl ?_)
      let H_tgt : ℝ := c₀ * X ^ η
      let δ_tgt : ℝ := X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)
      have hexists : ∃ h ∈ PaperLib.NumberTheory.Analytic.DifferingDegreeForms.shrunkTorusFinset
            G d q α.2 H_tgt δ_tgt,
          ∃ j : Fin n,
            PaperLib.NumberTheory.Analytic.DifferingDegreeForms.fwdDiffList
              (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsub :
            PaperLib.NumberTheory.Analytic.DifferingDegreeForms.shrunkTorusFinset
              G d q α.2 H_tgt δ_tgt ⊆
            PaperLib.NumberTheory.Analytic.DifferingDegreeForms.singularLocusFinset G d H_tgt := by
          intro h hh
          have hh' :=
            PaperLib.NumberTheory.Analytic.DifferingDegreeForms.mem_shrunkTorusFinset.mp hh
          rw [PaperLib.NumberTheory.Analytic.DifferingDegreeForms.mem_singularLocusFinset]
          exact ⟨hh'.1, hall h hh⟩
        have hcard_le :
            (#(PaperLib.NumberTheory.Analytic.DifferingDegreeForms.shrunkTorusFinset
              G d q α.2 H_tgt δ_tgt) : ℝ) ≤ C_sing * H_tgt ^ (n * (d - 2)) :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hC_sing H_tgt hH_ge1)
        exact not_lt_of_ge hcard_le hcard_gt
      rcases hexists with ⟨h, hh, j, hm_ne⟩
      let m : ℤ :=
        PaperLib.NumberTheory.Analytic.DifferingDegreeForms.fwdDiffList
          (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0
      let r : ℕ := m.natAbs
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm_ne)
      have hh' := PaperLib.NumberTheory.Analytic.DifferingDegreeForms.mem_shrunkTorusFinset.mp hh
      have hm_eq : m =
          PaperLib.NumberTheory.Analytic.DifferingDegreeForms.polyMultilinearForm G
            (Fin.snoc h (Pi.single j 1) ∘ finCongr (show d = (d - 1) + 1 by omega)) := by
        rw [PaperLib.NumberTheory.Analytic.DifferingDegreeForms.polyMultilinearForm_def,
          PaperLib.NumberTheory.Analytic.DifferingDegreeForms.list_ofFn_snoc_finCongr
            (by omega : 1 ≤ d)]
        rfl
      have hr_le : (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) := by
        have hr_abs : (r : ℝ) = |(m : ℝ)| := by
          dsimp [r]
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have hm_bd : |(m : ℝ)| ≤ C_G * H_tgt ^ (d - 1) := by
          rw [hm_eq]
          exact hC_G H_tgt h j (by linarith) fun i b ↦ (hh'.1 i b).le
        have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
        calc (r : ℝ) = |(m : ℝ)| := hr_abs
          _ ≤ C_G * H_tgt ^ (d - 1) := hm_bd
          _ = (C_G * c₀ ^ (d - 1)) * (X ^ η) ^ (d - 1) := by
              dsimp [H_tgt]; rw [mul_pow]; ring
          _ = (C_G * c₀ ^ (d - 1)) * X ^ (((d - 1 : ℕ) : ℝ) * η) := by
              rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul hXpos.le, mul_comm η]
          _ ≤ 1 * X ^ (((d - 1 : ℕ) : ℝ) * η) :=
              mul_le_mul_of_nonneg_right hC_G_c₀ (by positivity)
          _ = X ^ (((d - 1 : ℕ) : ℝ) * η) := one_mul _
      have hr_norm : ‖(q * r) • α.2‖ ≤ δ_tgt := by
        have htor := hh'.2 j
        have hnorm_eq : ‖(q * r) • α.2‖ = ‖((q : ℤ) * m) • α.2‖ := by
          rcases le_or_gt 0 m with hm0 | hm0
          · have hqm : (((q * r : ℕ) : ℤ)) = (q : ℤ) * m := by
              rw [Nat.cast_mul]; congr 1; exact Int.natAbs_of_nonneg hm0
            rw [← natCast_zsmul, hqm]
          · have hqm : (((q * r : ℕ) : ℤ)) = -((q : ℤ) * m) := by
              rw [Nat.cast_mul, ← mul_neg]; congr 1; exact Int.ofNat_natAbs_of_nonpos hm0.le
            rw [← natCast_zsmul, hqm, neg_zsmul, norm_neg]
        rw [hnorm_eq]
        exact htor.le
      exact ⟨r, hr1, hr_le, hr_norm⟩

/-! ### 3. Standard Specializations -/

/-- Symmetric-box specialization of `browningHeathBrown_pairBoxExpSum_subdivision` to
`pairExpSum F G X α` over `[-X, X]^n ∩ ℤ^n`. -/
theorem pairExpSum_subdivision
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k)
    [hG : G.IsNonsingularIntForm d]
    {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ {a : ℤ} {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ θ → Nat.Coprime a.natAbs q →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤
          (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) →
        ‖pairExpSum F G X α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖(q * r) • α.2‖ ≤ X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  obtain ⟨C, hC, H⟩ := browningHeathBrown_pairBoxExpSum_subdivision (G := G) hn hd hdk hF hκ hε
  refine ⟨C, hC, fun {X θ η} hX hθ0 hθ1 hη0 hη1 {a q} hq hqX hcop α hα ↦ ?_⟩
  have hAB : ∀ _ : Fin n, -X ≤ ((-⌊X⌋ : ℤ) : ℝ) ∧ ((⌊X⌋ : ℤ) : ℝ) ≤ X := fun _ ↦ by
    rw [Int.cast_neg]
    exact ⟨neg_le_neg (Int.floor_le X), Int.floor_le X⟩
  rw [pairExpSum_def]
  exact H hX hθ0 hθ1 hη0 hη1 (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋) hAB hq hqX hcop α hα

/-- Scaled-threshold strengthening of `browningHeathBrown_pairBoxExpSum_subdivision`: for any
prescribed constant `c > 0`, shifting `η` by `log(max 1 c⁻¹) / ((d - 1) * log X)` (and using the
trivial box cardinality bound when `X ^ ((d - 1) * η) ≤ max 1 c⁻¹`) strengthens the Diophantine
alternative to `‖(q * r) • α.2‖ ≤ c * X ^ (-d + (d - 1) * η + θ)`. -/
theorem pairBoxExpSum_subdivision_of_const
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k)
    [hG : G.IsNonsingularIntForm d]
    {c κ ε : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ (A B : Fin n → ℤ), (∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) →
      ∀ {a : ℤ} {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ θ → Nat.Coprime a.natAbs q →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤
          (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) →
        ‖pairBoxExpSum F G A B α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖(q * r) • α.2‖ ≤ c * X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  obtain ⟨C₀, hC₀, H⟩ := browningHeathBrown_pairBoxExpSum_subdivision (G := G) hn hd hdk hF hκ hε
  let M : ℝ := max 1 c⁻¹
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := zero_lt_one.trans_le hM1
  have hdm1_pos : (0 : ℝ) < (d - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  let K_M : ℝ := M ^ (κ / ((d - 1 : ℕ) : ℝ))
  have hKM_pos : 0 < K_M := Real.rpow_pos_of_pos hMp _
  let C : ℝ := max C₀ ((3 : ℝ) ^ n) * K_M
  refine ⟨C, mul_pos (lt_of_lt_of_le hC₀ (le_max_left _ _)) hKM_pos,
    fun {X θ η} hX hθ0 hθ1 hη0 hη1 A B hAB {a q} hq hqX hcop α hα ↦ ?_⟩
  have hXp : 0 < X := zero_lt_one.trans_le hX
  rcases le_or_gt (X ^ (((d - 1 : ℕ) : ℝ) * η)) M with hsmall | hlarge
  · refine .inl ?_
    have hcard : ‖pairBoxExpSum F G A B α‖ ≤ (3 : ℝ) ^ n * X ^ (n : ℝ) := by
      refine (norm_pairBoxExpSum_le_card F G A B α).trans ?_
      have h1 : (#(intBoxFinset n A B) : ℝ) ≤ ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) ^ n := by
        exact_mod_cast card_intBoxFinset_le hXp.le hAB
      have h2 : ((2 * ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * X := by
        push_cast
        have := Nat.floor_le hXp.le
        linarith
      exact h1.trans ((pow_le_pow_left₀ (by positivity) h2 n).trans_eq
        (by rw [mul_pow, Real.rpow_natCast]))
    have hX_κη : X ^ (κ * η) ≤ K_M := by
      have hr := Real.rpow_le_rpow (by positivity) hsmall
        (div_nonneg hκ.le hdm1_pos.le)
      rw [← Real.rpow_mul hXp.le,
        show ((d - 1 : ℕ) : ℝ) * η * (κ / ((d - 1 : ℕ) : ℝ)) = κ * η by
          field_simp] at hr
      exact hr
    have h1_le : 1 ≤ K_M * X ^ (-(κ * η)) := by
      rw [Real.rpow_neg hXp.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hXp _)]
      exact hX_κη
    calc
      ‖pairBoxExpSum F G A B α‖ ≤ (3 : ℝ) ^ n * X ^ (n : ℝ) * 1 := by
        rw [mul_one]; exact hcard
      _ ≤ (3 : ℝ) ^ n * X ^ (n : ℝ) * (K_M * X ^ (-(κ * η)) * X ^ ε) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact one_le_mul_of_one_le_of_one_le h1_le (Real.one_le_rpow hX hε.le)
      _ = ((3 : ℝ) ^ n * K_M) * (X ^ (n : ℝ) * X ^ (-(κ * η)) * X ^ ε) := by ring
      _ = ((3 : ℝ) ^ n * K_M) * X ^ ((n : ℝ) - κ * η + ε) := by
          rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]; ring_nf
      _ ≤ C * X ^ ((n : ℝ) - κ * η + ε) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hKM_pos.le) (by positivity)
  · have hX_gt1 : 1 < X := by
      by_contra! hle1
      have hX_eq1 : X = 1 := le_antisymm hle1 hX
      rw [hX_eq1, Real.one_rpow] at hlarge
      linarith
    have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hlogM_lt : Real.log M < ((d - 1 : ℕ) : ℝ) * η * Real.log X := by
      have hlt := Real.log_lt_log hMp hlarge
      rwa [Real.log_rpow hXp] at hlt
    let η' : ℝ := η - Real.log M / (((d - 1 : ℕ) : ℝ) * Real.log X)
    have hη'0 : 0 < η' := by
      dsimp [η']
      rw [sub_pos, div_lt_iff₀ (mul_pos hdm1_pos hlogX_pos)]
      linarith
    have hη'1 : η' ≤ 1 - θ := by
      dsimp [η']
      have : 0 ≤ Real.log M / (((d - 1 : ℕ) : ℝ) * Real.log X) := by positivity
      linarith
    have hX_dm1_η' : X ^ (((d - 1 : ℕ) : ℝ) * η') = M⁻¹ * X ^ (((d - 1 : ℕ) : ℝ) * η) := by
      have hM_rpow : X ^ (-(Real.log M / Real.log X)) = M⁻¹ := by
        rw [Real.rpow_def_of_pos hXp,
          show Real.log X * -(Real.log M / Real.log X) = -Real.log M by
            field_simp [hlogX_pos.ne'],
          Real.exp_neg, Real.exp_log hMp]
      have hexp_eq : ((d - 1 : ℕ) : ℝ) * η' =
          -(Real.log M / Real.log X) + ((d - 1 : ℕ) : ℝ) * η := by
        dsimp [η']
        field_simp [hdm1_pos.ne', hlogX_pos.ne']
        ring
      rw [hexp_eq, Real.rpow_add hXp, hM_rpow]
    have hX_κη' : X ^ (-(κ * η')) = K_M * X ^ (-(κ * η)) := by
      have hKM_rpow : X ^ (κ * Real.log M / (((d - 1 : ℕ) : ℝ) * Real.log X)) = K_M := by
        dsimp [K_M]
        rw [Real.rpow_def_of_pos hXp, Real.rpow_def_of_pos hMp]
        congr 1
        field_simp [hdm1_pos.ne', hlogX_pos.ne']
      have hexp_eq : -(κ * η') =
          κ * Real.log M / (((d - 1 : ℕ) : ℝ) * Real.log X) + -(κ * η) := by
        dsimp [η']
        field_simp [hdm1_pos.ne', hlogX_pos.ne']
        ring
      rw [hexp_eq, Real.rpow_add hXp, hKM_rpow]
    rcases H hX hθ0 hθ1 hη'0 hη'1 A B hAB hq hqX hcop α hα with
      h1 | ⟨r, hr1, hr_hi, hr_norm⟩ | h3
    · refine .inl (h1.trans ?_)
      have hrw : X ^ ((n : ℝ) - κ * η' + ε) = K_M * X ^ ((n : ℝ) - κ * η + ε) := by
        calc
          X ^ ((n : ℝ) - κ * η' + ε) = X ^ ((n : ℝ) + ε) * X ^ (-(κ * η')) := by
            rw [← Real.rpow_add hXp]; congr 1; ring
          _ = K_M * (X ^ ((n : ℝ) + ε) * X ^ (-(κ * η))) := by rw [hX_κη']; ring
          _ = K_M * X ^ ((n : ℝ) - κ * η + ε) := by
            rw [← Real.rpow_add hXp]; congr 2; ring
      rw [hrw, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hKM_pos.le) (by positivity)
    · refine .inr (.inl ⟨r, hr1, ?_, ?_⟩)
      · rw [hX_dm1_η'] at hr_hi
        have hMinv_le1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
        exact hr_hi.trans (mul_le_of_le_one_left (by positivity) hMinv_le1)
      · have hrw : X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η' + θ) =
            M⁻¹ * X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ) := by
          calc
            X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η' + θ) =
                X ^ (-(d : ℝ) + θ) * X ^ (((d - 1 : ℕ) : ℝ) * η') := by
              rw [← Real.rpow_add hXp]; congr 1; ring
            _ = M⁻¹ * (X ^ (-(d : ℝ) + θ) * X ^ (((d - 1 : ℕ) : ℝ) * η)) := by
              rw [hX_dm1_η']; ring
            _ = M⁻¹ * X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ) := by
              rw [← Real.rpow_add hXp]; congr 2; ring
        rw [hrw] at hr_norm
        have hMinv_lec : M⁻¹ ≤ c := by
          rw [inv_le_comm₀ hMp hc]
          exact le_max_right _ _
        exact hr_norm.trans (mul_le_mul_of_nonneg_right hMinv_lec (by positivity))
    · exact .inr (.inr h3)

/-- Symmetric-box scaled-threshold specialization of `pairBoxExpSum_subdivision_of_const`. -/
theorem pairExpSum_subdivision_of_const
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k)
    [hG : G.IsNonsingularIntForm d]
    {c κ ε : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ {a : ℤ} {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ θ → Nat.Coprime a.natAbs q →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤
          (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) →
        ‖pairExpSum F G X α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖(q * r) • α.2‖ ≤ c * X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  obtain ⟨C, hC, H⟩ := pairBoxExpSum_subdivision_of_const (G := G) hn hd hdk hF hc hκ hε
  refine ⟨C, hC, fun {X θ η} hX hθ0 hθ1 hη0 hη1 {a q} hq hqX hcop α hα ↦ ?_⟩
  have hAB : ∀ _ : Fin n, -X ≤ ((-⌊X⌋ : ℤ) : ℝ) ∧ ((⌊X⌋ : ℤ) : ℝ) ≤ X := fun _ ↦ by
    rw [Int.cast_neg]
    exact ⟨neg_le_neg (Int.floor_le X), Int.floor_le X⟩
  rw [pairExpSum_def]
  exact H hX hθ0 hθ1 hη0 hη1 (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋) hAB hq hqX hcop α hα

private lemma exists_coprime_reduced_of_norm_nsmul_le
    {α₁ : UnitAddCircle} {q₀ : ℕ} {B : ℝ} (hq₀ : 1 ≤ q₀)
    (hnorm : ‖q₀ • α₁‖ ≤ B) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ q₀ ∧ Nat.Coprime a.natAbs q ∧
      ‖q • α₁‖ ≤ B ∧
      ‖α₁ - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤ (q : ℝ)⁻¹ * B := by
  induction α₁ using QuotientAddGroup.induction_on with | H x =>
  have hsmul₀ : q₀ • (x : UnitAddCircle) = (((q₀ : ℝ) * x : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  let a₀ : ℤ := round ((q₀ : ℝ) * x)
  have ha₀ : |(q₀ : ℝ) * x - (a₀ : ℝ)| ≤ B := by
    rwa [hsmul₀, UnitAddCircle.norm_eq] at hnorm
  let g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq₀
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right a₀.natAbs q₀
  have hg_dvd_a : (g : ℤ) ∣ a₀ :=
    Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a₀.natAbs q₀))
      (Int.natAbs_dvd.mpr dvd_rfl)
  let q : ℕ := q₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hq0_eq : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have ha0_eq : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀ hg_dvd_q) hg_pos
  have hq_le : q ≤ q₀ := Nat.div_le_self q₀ g
  have ha_natAbs : a.natAbs = a₀.natAbs / g := by
    have : a₀.natAbs = a.natAbs * g := by
      rw [← ha0_eq, Int.natAbs_mul, Int.natAbs_natCast]
    rw [this, Nat.mul_div_cancel _ hg_pos]
  have hcop : Nat.Coprime a.natAbs q := by
    rw [ha_natAbs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hgp : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  have hqx_sub : |(q : ℝ) * x - (a : ℝ)| ≤ B := by
    have hrel : (q : ℝ) * x - (a : ℝ) = ((q₀ : ℝ) * x - (a₀ : ℝ)) / (g : ℝ) := by
      have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq0_eq.symm
      have haR : (a₀ : ℝ) = (a : ℝ) * (g : ℝ) := by exact_mod_cast ha0_eq.symm
      rw [hqR, haR]; field_simp
    rw [hrel, abs_div, abs_of_pos hgp]
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg_pos
    exact (div_le_self (abs_nonneg _) hg1).trans ha₀
  refine ⟨a, q, hq1, hq_le, hcop, ?_, ?_⟩
  · have hsmul : q • (x : UnitAddCircle) = (((q : ℝ) * x : ℝ) : UnitAddCircle) := by
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [hsmul, ← Real.distInt_eq_norm_unitAddCircle]
    exact (Real.distInt_le_abs_sub_int _ a).trans hqx_sub
  · rw [← QuotientAddGroup.mk_sub, ← Real.distInt_eq_norm_unitAddCircle]
    refine (Real.distInt_le_abs_sub_int _ 0).trans ?_
    rw [Int.cast_zero, sub_zero]
    have hmul : |x - (a : ℝ) / (q : ℝ)| = (q : ℝ)⁻¹ * |(q : ℝ) * x - (a : ℝ)| := by
      rw [← abs_of_pos (inv_pos.mpr hqp), ← abs_mul]
      congr 1; field_simp
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hqx_sub (inv_nonneg.mpr hqp.le)

/-- Unreduced-denominator Browning--Heath-Brown subdivision on integer boxes: given any `1 ≤ q₀`
with `(q₀ : ℝ) ≤ X ^ θ` and `‖q₀ • α.1‖ ≤ X ^ (-k + θ)` (without assuming coprimality), reducing to
lowest terms produces `1 ≤ q ≤ X ^ θ` and `1 ≤ r ≤ X ^ ((d - 1) * η)` satisfying both
`‖q • α.1‖ ≤ X ^ (-k + θ)` and `‖(q * r) • α.2‖ ≤ c * X ^ (-d + (d - 1) * η + θ)` whenever the
exponential-sum bound and variable-count bound fail. -/
theorem pairBoxExpSum_subdivision_of_norm_nsmul_le
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k)
    [hG : G.IsNonsingularIntForm d]
    {c κ ε : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ (A B : Fin n → ℤ), (∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) →
      ∀ {q₀ : ℕ}, 1 ≤ q₀ → (q₀ : ℝ) ≤ X ^ θ →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖q₀ • α.1‖ ≤ X ^ (-(k : ℝ) + θ) →
        ‖pairBoxExpSum F G A B α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ q r : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ θ ∧
            1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖q • α.1‖ ≤ X ^ (-(k : ℝ) + θ) ∧
            ‖(q * r) • α.2‖ ≤ c * X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  obtain ⟨C, hC, H⟩ := pairBoxExpSum_subdivision_of_const (G := G) hn hd hdk hF hc hκ hε
  refine ⟨C, hC, fun {X θ η} hX hθ0 hθ1 hη0 hη1 A B hAB {q₀} hq₀ hq₀X α hα₁ ↦ ?_⟩
  obtain ⟨a, q, hq1, hq_le, hcop, hq_norm, hq_div⟩ :=
    exists_coprime_reduced_of_norm_nsmul_le hq₀ hα₁
  have hqX : (q : ℝ) ≤ X ^ θ := (by exact_mod_cast hq_le : (q : ℝ) ≤ q₀).trans hq₀X
  rcases H hX hθ0 hθ1 hη0 hη1 A B hAB hq1 hqX hcop α hq_div with
    h1 | ⟨r, hr1, hr_hi, hr_norm⟩ | h3
  · exact .inl h1
  · exact .inr (.inl ⟨q, r, hq1, hqX, hr1, hr_hi, hq_norm, hr_norm⟩)
  · exact .inr (.inr h3)

/-- Symmetric-box specialization of `pairBoxExpSum_subdivision_of_norm_nsmul_le` for two-dimensional
major-arc pruning from one-dimensional `M(θ)` major arcs. -/
theorem pairExpSum_subdivision_of_norm_nsmul_le
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k)
    [hG : G.IsNonsingularIntForm d]
    {c κ ε : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ {q₀ : ℕ}, 1 ≤ q₀ → (q₀ : ℝ) ≤ X ^ θ →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖q₀ • α.1‖ ≤ X ^ (-(k : ℝ) + θ) →
        ‖pairExpSum F G X α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (∃ q r : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ X ^ θ ∧
            1 ≤ r ∧ (r : ℝ) ≤ X ^ (((d - 1 : ℕ) : ℝ) * η) ∧
            ‖q • α.1‖ ≤ X ^ (-(k : ℝ) + θ) ∧
            ‖(q * r) • α.2‖ ≤ c * X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)) ∨
          (n : ℝ) ≤ (2 : ℝ) ^ (d - 1) * κ := by
  obtain ⟨C, hC, H⟩ := pairBoxExpSum_subdivision_of_norm_nsmul_le (G := G) hn hd hdk hF hc hκ hε
  refine ⟨C, hC, fun {X θ η} hX hθ0 hθ1 hη0 hη1 {q₀} hq₀ hq₀X α hα₁ ↦ ?_⟩
  have hAB : ∀ _ : Fin n, -X ≤ ((-⌊X⌋ : ℤ) : ℝ) ∧ ((⌊X⌋ : ℤ) : ℝ) ≤ X := fun _ ↦ by
    rw [Int.cast_neg]
    exact ⟨neg_le_neg (Int.floor_le X), Int.floor_le X⟩
  rw [pairExpSum_def]
  exact H hX hθ0 hθ1 hη0 hη1 (fun _ ↦ -⌊X⌋) (fun _ ↦ ⌊X⌋) hAB hq₀ hq₀X α hα₁

end CircleMethod
