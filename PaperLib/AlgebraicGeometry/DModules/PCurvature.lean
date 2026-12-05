module

public import PaperLib.Algebra.CharP.Derivation
public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import Mathlib.Combinatorics.Enumerative.Stirling

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Derivation.Matrix

/-!
# Logarithmic Euler Powers and $p$-Curvature of Matrix Connections

This module develops the universal Weyl–Stirling Euler power identity, positive-characteristic
matrix connections $\nabla = D + B$ and their $p$-curvature endomorphisms, explicit matrix
formulas for $p$-curvature, and concrete `[Nontrivial]` witnesses and sharpness counterexamples:

1. **Stirling prime divisibility and universal Weyl–Stirling Euler identity**:
   - `Nat.Prime.stirlingSecond_one` and `Nat.Prime.dvd_stirlingSecond`: for any prime $p$ and
     $1 < k < p$, $p \mid S(p, k)$, while $S(p, 1) = 1$ and $S(p, p) = 1$
     (`Nat.stirlingSecond_self`).
   - `Ring.nabla_mul_pow_eq_of_weyl`, `Ring.mul_pow_eq_sum_stirlingSecond`, and
     `Ring.mul_pow_eq_sum_stirlingSecond_Icc`: for any associative semiring $A$ and elements
     $z, \nabla \in A$ satisfying $\nabla z = z \nabla + 1$,
     $(z \nabla)^n = \sum_{k=0}^n S(n, k) z^k \nabla^k$.
   - `Ring.exists_mul_pow_prime_sub_eq_nsmul` and `Ring.mul_pow_prime_sub_eq`: in any associative
     ring $A$, $(z \nabla)^p - z \nabla - z^p \nabla^p = p \cdot C$ for an explicit $C \in A$, and
     hence $(z \nabla)^p - z \nabla = z^p \nabla^p$ whenever `[CharP A p]`.
2. **Matrix connections $\nabla = D + B$ and $p$-curvature**:
   - `MatrixConnection.covDeriv`: for a derivation $D : \mathrm{Der}_{R_0}(R, R)$ and
     connection matrix $B \in M_\iota(R)$, defines $\nabla(v) = D(v) + B v$ as an
     $R_0$-linear endomorphism of $\iota \to R$, with Leibniz rule `MatrixConnection.covDeriv_smul`,
     Weyl commutator identity `MatrixConnection.covDeriv_comp_lsmul` (and
     `MatrixConnection.covDeriv_comp_mulLeft`), and prime Euler congruence
     `MatrixConnection.exists_euler_pow_prime_sub_eq_nsmul` /
     `MatrixConnection.euler_pow_prime_sub_eq`.
   - `MatrixConnection.pow_covDeriv_smul`, `MatrixConnection.pCurvature`,
     `MatrixConnection.pCurvature_smul`, `MatrixConnection.pCurvature_smul_of_iterate_eq_zero`, and
     `MatrixConnection.pCurvatureLinear`: iterated Leibniz formula, $p$-curvature operator
     $\nabla^p$, and $R$-linearity whenever $D^p = 0$.
   - `Polynomial.iterate_derivative_char_eq_zero`, `RatFunc.derivation_apply`,
     `RatFunc.iterate_deriv_char_eq_zero`, and `RatFunc.iterate_derivation_char_eq_zero`:
     vanishing of the $p$-th iterate for formal differentiation on $k[X]$ and $k(X)$ in
     characteristic $p$.
   - `MatrixConnection.iterMatrix`, `MatrixConnection.pCurvatureMatrix`,
     `MatrixConnection.pow_covDeriv_single`, `MatrixConnection.pCurvature_eq_mulVec`,
     `MatrixConnection.pCurvatureLinear_eq_mulVecLin`, `MatrixConnection.pCurvatureMatrix_two`, and
     `MatrixConnection.pCurvatureMatrix_three`: recursive matrix representation
     $\nabla^p(v) = M_p v$ when $D^p = 0$, together with explicit $p = 2$ ($B' + B^2$) and $p = 3$
     ($B'' + B' B + 2 B B' + B^3$) formulas.
3. **Concrete `[Nontrivial]` witnesses and sharpness counterexamples**:
   - `MatrixConnection.zmodThreeMatrixB`, `MatrixConnection.zmodThreeMatrixB_noncommute`,
     `MatrixConnection.zmodThree_euler_pow_three`, and
     `MatrixConnection.pCurvatureMatrix_zmodThreeMatrixB`: non-commuting $2 \times 2$ matrix
     connection over $(\mathbb{Z}/3\mathbb{Z})[X]$.
   - `MatrixConnection.not_linear_pCurvature_eulerDerivation_zmodTwo`: failure of $R$-linearity of
     $\nabla^2$ for the Euler derivation $X \frac{d}{dX}$ over $(\mathbb{Z}/2\mathbb{Z})[X]$ where
     $D^2 \neq 0$.
   - `MatrixConnection.noncommNilpotentM`, `MatrixConnection.noncommNilpotentM_commutator_ne_zero`,
     `MatrixConnection.map_exp_noncommNilpotentM_ne_mul`,
     `MatrixConnection.deriv_mul_exp_ne_exp_mul_deriv`, and
     `MatrixConnection.conj_euler_ne_twisted_euler_noncommNilpotentM`: explicit $2 \times 2$
     nilpotent matrix counterexample over $\mathbb{Q}[X]$ showing why non-commutation
     $[A, \int A] \neq 0$ breaks $\exp(-\int A) (z D)^n \exp(\int A) = (\nabla^L)^n$.

## Main declarations

- `Nat.Prime.stirlingSecond_one`, `Nat.Prime.dvd_stirlingSecond`
- `Ring.nabla_mul_pow_eq_of_weyl`, `Ring.mul_pow_eq_sum_stirlingSecond`,
  `Ring.mul_pow_eq_sum_stirlingSecond_Icc`, `Ring.exists_mul_pow_prime_sub_eq_nsmul`,
  `Ring.mul_pow_prime_sub_eq`
- `MatrixConnection.covDeriv`, `MatrixConnection.covDeriv_def`, `MatrixConnection.covDeriv_apply`,
  `MatrixConnection.covDeriv_smul`, `MatrixConnection.covDeriv_comp_lsmul`,
  `MatrixConnection.covDeriv_comp_mulLeft`, `MatrixConnection.exists_euler_pow_prime_sub_eq_nsmul`,
  `MatrixConnection.euler_pow_prime_sub_eq`, `MatrixConnection.pow_covDeriv_smul`,
  `MatrixConnection.pCurvature`, `MatrixConnection.pCurvature_def`,
  `MatrixConnection.pCurvature_apply`, `MatrixConnection.pCurvature_smul`,
  `MatrixConnection.pCurvature_smul_of_iterate_eq_zero`, `MatrixConnection.pCurvatureLinear`
- `Polynomial.iterate_derivative_char_eq_zero`,
  `RatFunc.derivation_apply`, `RatFunc.iterate_deriv_char_eq_zero`,
  `RatFunc.iterate_derivation_char_eq_zero`
- `MatrixConnection.iterMatrix`, `MatrixConnection.iterMatrix_zero`,
  `MatrixConnection.iterMatrix_succ`, `MatrixConnection.iterMatrix_one`,
  `MatrixConnection.iterMatrix_two`, `MatrixConnection.iterMatrix_three`,
  `MatrixConnection.pow_covDeriv_single`, `MatrixConnection.pCurvatureMatrix`,
  `MatrixConnection.pCurvatureMatrix_def`, `MatrixConnection.pCurvatureMatrix_two`,
  `MatrixConnection.pCurvatureMatrix_three`, `MatrixConnection.pCurvature_eq_mulVec`,
  `MatrixConnection.pCurvatureLinear_eq_mulVecLin`
- `MatrixConnection.zmodThreeMatrixB`, `MatrixConnection.zmodThreeMatrixB_noncommute`,
  `MatrixConnection.zmodThree_euler_pow_three`,
  `MatrixConnection.pCurvatureMatrix_zmodThreeMatrixB`,
  `MatrixConnection.pCurvatureMatrix_zmodThreeMatrixB_ne_zero`,
  `MatrixConnection.pCurvature_zmodThreeMatrixB_apply`,
  `MatrixConnection.not_linear_pCurvature_eulerDerivation_zmodTwo`,
  `MatrixConnection.noncommNilpotentM`, `MatrixConnection.noncommNilpotentM_sq`,
  `MatrixConnection.exp_noncommNilpotentM`, `MatrixConnection.exp_neg_noncommNilpotentM`,
  `MatrixConnection.noncommNilpotentM_commutator_ne_zero`,
  `MatrixConnection.map_exp_noncommNilpotentM_ne_mul`,
  `MatrixConnection.deriv_mul_exp_ne_exp_mul_deriv`,
  `MatrixConnection.conj_euler_ne_twisted_euler_noncommNilpotentM`
-/

@[expose] public section

open scoped Polynomial Matrix

/-! ### 1. Prime Divisibility of Stirling Numbers of the Second Kind -/

namespace Nat

/-- For any prime `p`, the Stirling number `Nat.stirlingSecond p 1` equals `1`. -/
theorem Prime.stirlingSecond_one {p : ℕ} (hp : p.Prime) : Nat.stirlingSecond p 1 = 1 := by
  rw [← Nat.sub_add_cancel hp.one_le]
  exact Nat.stirlingSecond_one_right (p - 1)

/-- For any prime `p` and integer `1 < k < p`, `p` divides `Nat.stirlingSecond p k`. -/
theorem Prime.dvd_stirlingSecond {p k : ℕ} (hp : p.Prime) (hk1 : 1 < k) (hkp : k < p) :
    p ∣ Nat.stirlingSecond p k := by
  have : Fact p.Prime := ⟨hp⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k p
    have htail :
        ∑ j ∈ Finset.Ico (k + 1) (p + 1), Nat.stirlingSecond p j * k.descFactorial j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.descFactorial_of_lt (Finset.mem_Ico.mp hj).1, mul_zero]
    have hsum : k ^ p = (∑ j ∈ Finset.range k, Nat.stirlingSecond p j * k.descFactorial j) +
        Nat.stirlingSecond p k * k.factorial := by
      have hle : k + 1 ≤ p + 1 := Nat.succ_le_succ hkp.le
      rw [hpow, ← Finset.sum_range_add_sum_Ico _ hle, htail, add_zero, Finset.sum_range_succ,
        Nat.descFactorial_self]
    have hmod := congrArg (fun m : ℕ ↦ (m : ZMod p)) hsum
    rw [Nat.cast_pow, ZMod.pow_card, Nat.cast_add, Nat.cast_sum] at hmod
    have hS0 : Nat.stirlingSecond p 0 = 0 := by
      rw [← Nat.sub_add_cancel hp.one_le, Nat.stirlingSecond_succ_zero]
    have hlow : (∑ j ∈ Finset.range k, ((Nat.stirlingSecond p j * k.descFactorial j : ℕ) :
        ZMod p)) = (k : ZMod p) := by
      rw [Finset.sum_eq_single 1]
      · simp only [hp.stirlingSecond_one, one_mul, Nat.descFactorial_one]
      · intro j hj hj1
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [hS0, zero_mul, Nat.cast_zero]
        · have hj_lt : j < k := Finset.mem_range.mp hj
          have hdvd : p ∣ Nat.stirlingSecond p j :=
            ih j hj_lt (by omega) (hj_lt.trans hkp)
          rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk1) hnot
    rw [hlow] at hmod
    have hmul_zero : ((Nat.stirlingSecond p k * k.factorial : ℕ) : ZMod p) = 0 :=
      add_left_cancel (a := (k : ZMod p)) (by rw [add_zero]; exact hmod.symm)
    have hdvd_mul : p ∣ Nat.stirlingSecond p k * k.factorial :=
      (ZMod.natCast_eq_zero_iff _ _).mp hmul_zero
    rcases hp.dvd_mul.mp hdvd_mul with hdvdS | hdvdf
    · exact hdvdS
    · exact absurd hdvdf (hp.dvd_factorial.not.mpr (not_le_of_gt hkp))

end Nat

/-! ### 2. Universal Weyl–Stirling Euler Power Identity -/

namespace Ring

section Semiring

variable {A : Type*} [Semiring A]

/-- In any associative semiring `A`, if `nabla * z = z * nabla + 1`, then
`nabla * z ^ k = z ^ k * nabla + (k : A) * z ^ (k - 1)` for all `k : ℕ`. -/
theorem nabla_mul_pow_eq_of_weyl {z nabla : A} (hcomm : nabla * z = z * nabla + 1) (k : ℕ) :
    nabla * z ^ k = z ^ k * nabla + (k : A) * z ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hmul : (n : A) * z ^ (n - 1) * z = (n : A) * z ^ n := by
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
    calc
      nabla * z ^ (n + 1) = (nabla * z ^ n) * z := by rw [pow_succ, mul_assoc]
      _ = (z ^ n * nabla + (n : A) * z ^ (n - 1)) * z := by rw [ih]
      _ = z ^ n * (nabla * z) + (n : A) * z ^ (n - 1) * z := by rw [add_mul, mul_assoc]
      _ = z ^ n * (z * nabla + 1) + (n : A) * z ^ n := by rw [hcomm, hmul]
      _ = z ^ (n + 1) * nabla + ((n + 1 : ℕ) : A) * z ^ n := by
          rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, add_assoc, Nat.cast_succ, add_mul,
            one_mul, add_comm (z ^ n)]

/-- **Universal Weyl–Stirling Euler power identity**: in any associative semiring `A`, if
`nabla * z = z * nabla + 1`, then
`(z * nabla) ^ n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • (z ^ k * nabla ^ k)`. -/
theorem mul_pow_eq_sum_stirlingSecond {z nabla : A} (hcomm : nabla * z = z * nabla + 1) (n : ℕ) :
    (z * nabla) ^ n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • (z ^ k * nabla ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (k : ℕ) : z * nabla * (z ^ k * nabla ^ k) =
        z ^ (k + 1) * nabla ^ (k + 1) + k • (z ^ k * nabla ^ k) := by
      have hzk : z * ((k : A) * z ^ (k - 1)) = k • z ^ k := by
        rcases k with _ | m
        · simp
        · rw [Nat.add_sub_cancel, ← mul_assoc, (Nat.cast_commute (m + 1) z).symm.eq, mul_assoc,
            ← pow_succ', ← nsmul_eq_mul]
      calc
        z * nabla * (z ^ k * nabla ^ k) = z * (nabla * z ^ k) * nabla ^ k := by
          simp only [mul_assoc]
        _ = z * (z ^ k * nabla + (k : A) * z ^ (k - 1)) * nabla ^ k := by
          rw [nabla_mul_pow_eq_of_weyl hcomm k]
        _ = (z * z ^ k) * (nabla * nabla ^ k) + (z * ((k : A) * z ^ (k - 1))) * nabla ^ k := by
          rw [mul_add, add_mul]; simp only [mul_assoc]
        _ = z ^ (k + 1) * nabla ^ (k + 1) + k • (z ^ k * nabla ^ k) := by
          rw [← pow_succ', ← pow_succ', hzk, smul_mul_assoc]
    rw [pow_succ', ih, Finset.mul_sum]
    simp_rw [mul_smul_comm, hstep, smul_add, Finset.sum_add_distrib, ← mul_smul]
    rw [Finset.sum_range_succ' (fun k ↦ Nat.stirlingSecond (n + 1) k • (z ^ k * nabla ^ k))
      (n + 1), Nat.stirlingSecond_succ_zero, zero_smul, add_zero]
    simp_rw [Nat.stirlingSecond_succ_succ, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_range_succ (fun k ↦ ((k + 1) * Nat.stirlingSecond n (k + 1)) •
      (z ^ (k + 1) * nabla ^ (k + 1))) n, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n),
      mul_zero, zero_smul, add_zero]
    rw [Finset.sum_range_succ' (fun k ↦ (Nat.stirlingSecond n k * k) • (z ^ k * nabla ^ k)) n,
      mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (k + 1)]

/-- `Finset.Icc 1 n` form of `Ring.mul_pow_eq_sum_stirlingSecond` for `1 ≤ n`. -/
theorem mul_pow_eq_sum_stirlingSecond_Icc {z nabla : A} (hcomm : nabla * z = z * nabla + 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (z * nabla) ^ n =
      ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k • (z ^ k * nabla ^ k) := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : Nat.stirlingSecond n 0 = 0 := by
    rw [← Nat.sub_add_cancel hn, Nat.stirlingSecond_succ_zero]
  rw [mul_pow_eq_sum_stirlingSecond hcomm n, hrange, Finset.sum_insert (by simp), hzero, zero_smul,
    zero_add]

end Semiring

section Ring

variable {A : Type*} [Ring A]

/-- **Characteristic-free prime Euler congruence**: in any associative ring `A`, if
`nabla * z = z * nabla + 1` and `p` is prime, then `(z * nabla) ^ p - z * nabla - z ^ p * nabla ^ p`
is divisible by `p` (equals `p • C` for an explicit `C : A`). -/
theorem exists_mul_pow_prime_sub_eq_nsmul {z nabla : A} (hcomm : nabla * z = z * nabla + 1)
    {p : ℕ} (hp : p.Prime) :
    ∃ C : A, (z * nabla) ^ p - z * nabla - z ^ p * nabla ^ p = p • C := by
  refine ⟨∑ k ∈ Finset.Ioo 1 p, (Nat.stirlingSecond p k / p) • (z ^ k * nabla ^ k), ?_⟩
  rw [mul_pow_eq_sum_stirlingSecond_Icc hcomm hp.one_le]
  have h1mem : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, hp.one_le⟩
  have hpmem : p ∈ (Finset.Icc 1 p).erase 1 :=
    Finset.mem_erase.mpr ⟨hp.one_lt.ne', Finset.mem_Icc.mpr ⟨hp.one_le, le_rfl⟩⟩
  rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ hpmem]
  simp only [hp.stirlingSecond_one, Nat.stirlingSecond_self, one_smul, pow_one]
  have hcong : ((Finset.Icc 1 p).erase 1).erase p = Finset.Ioo 1 p := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioo]
    omega
  rw [hcong, Finset.smul_sum]
  have hmid : ∑ k ∈ Finset.Ioo 1 p, Nat.stirlingSecond p k • (z ^ k * nabla ^ k) =
      ∑ k ∈ Finset.Ioo 1 p, p • ((Nat.stirlingSecond p k / p) • (z ^ k * nabla ^ k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Ioo.mp hk
    rw [← mul_smul, Nat.mul_div_cancel' (hp.dvd_stirlingSecond hk'.1 hk'.2)]
  rw [hmid]
  abel

/-- **Characteristic-`p` Euler–Frobenius identity**: in any associative ring `A` of prime
characteristic `p` (`[CharP A p]`), if `nabla * z = z * nabla + 1`, then
`(z * nabla) ^ p - z * nabla = z ^ p * nabla ^ p`. -/
theorem mul_pow_prime_sub_eq {z nabla : A} (hcomm : nabla * z = z * nabla + 1)
    {p : ℕ} (hp : p.Prime) [CharP A p] :
    (z * nabla) ^ p - z * nabla = z ^ p * nabla ^ p := by
  obtain ⟨C, hC⟩ := exists_mul_pow_prime_sub_eq_nsmul hcomm hp
  rw [← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul] at hC
  exact sub_eq_zero.mp hC

end Ring

end Ring

/-! ### 3. Vanishing of `p`-th Iterated Derivations on `k[X]` and `RatFunc k` -/

namespace Polynomial

/-- Over any commutative semiring `k` of prime characteristic `p`, `Polynomial.derivative^[p] f = 0`
for every polynomial `f : k[X]`. -/
theorem iterate_derivative_char_eq_zero {k : Type*} [CommSemiring k] {p : ℕ} (hp : p.Prime)
    [CharP k p] (f : k[X]) :
    Polynomial.derivative^[p] f = 0 := by
  let D : Module.End k k[X] := Polynomial.derivative
  rw [show Polynomial.derivative^[p] f = (D ^ p) f from (pow_apply_eq_iterate D p f).symm]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg, add_zero]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, pow_apply_eq_iterate]
    change a • Polynomial.derivative^[p] (Polynomial.X ^ n) = 0
    rw [Polynomial.iterate_derivative_X_pow_eq_smul, Nat.descFactorial_eq_factorial_mul_choose]
    have hdvd : p ∣ p.factorial * n.choose p :=
      dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos le_rfl) _
    rw [(CharP.cast_eq_zero_iff k p _).mpr hdvd, zero_smul, smul_zero]

end Polynomial

namespace RatFunc

/-- Evaluating the canonical derivation `RatFunc.derivation k` agrees with `RatFunc.deriv`. -/
@[simp, grind =]
theorem derivation_apply {k : Type*} [Field k] (f : RatFunc k) :
    RatFunc.derivation k f = RatFunc.deriv f := by
  rw [← RatFunc.num_div_denom f, RatFunc.derivation_div, RatFunc.derivation_algebraMap,
    RatFunc.derivation_algebraMap, RatFunc.deriv_div', RatFunc.deriv_algebraMap,
    RatFunc.deriv_algebraMap]

/-- Over any field `k` of prime characteristic `p`, `RatFunc.deriv^[p] f = 0` for every rational
function `f : RatFunc k`. -/
theorem iterate_deriv_char_eq_zero {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p]
    (f : RatFunc k) :
    RatFunc.deriv^[p] f = 0 := by
  let u : k[X] := f.num * f.denom ^ (p - 1)
  let v : RatFunc k := algebraMap k[X] (RatFunc k) f.denom
  have hv : v ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hf_eq : f = algebraMap k[X] (RatFunc k) u / v ^ p := by
    rw [map_mul, map_pow]
    change f = (algebraMap k[X] (RatFunc k) f.num * v ^ (p - 1)) / v ^ p
    rw [show v ^ p = v * v ^ (p - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, pow_succ']]
    rw [mul_div_mul_right _ _ (pow_ne_zero _ hv), RatFunc.num_div_denom]
  have hdvp : RatFunc.deriv (v ^ p) = 0 := by
    rw [RatFunc.deriv_pow, (CharP.cast_eq_zero_iff (RatFunc k) p p).mpr dvd_rfl, zero_mul,
      zero_mul]
  have hstep : ∀ (n : ℕ) (g : RatFunc k),
      RatFunc.deriv^[n] (g / v ^ p) = RatFunc.deriv^[n] g / v ^ p := by
    intro n g
    induction n generalizing g with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, RatFunc.deriv_div', hdvp,
        mul_zero, sub_zero, sq, mul_div_mul_right _ _ (pow_ne_zero p hv), ih]
  have halg : ∀ (n : ℕ) (q : k[X]),
      RatFunc.deriv^[n] (algebraMap k[X] (RatFunc k) q) =
        algebraMap k[X] (RatFunc k) (Polynomial.derivative^[n] q) := by
    intro n q
    induction n generalizing q with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, RatFunc.deriv_algebraMap, ih]
  rw [hf_eq, hstep p _, halg p u, Polynomial.iterate_derivative_char_eq_zero hp u, map_zero,
    zero_div]

/-- Over any field `k` of prime characteristic `p`, `(RatFunc.derivation k)^[p] f = 0` for every
`f : RatFunc k`. -/
theorem iterate_derivation_char_eq_zero {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p]
    (f : RatFunc k) :
    (RatFunc.derivation k)^[p] f = 0 := by
  have hfun : (RatFunc.derivation k : RatFunc k → RatFunc k) = RatFunc.deriv :=
    funext derivation_apply
  rw [hfun]
  exact iterate_deriv_char_eq_zero hp f

end RatFunc

/-! ### 4. Matrix Connections $\nabla = D + B$ and $p$-Curvature -/

namespace MatrixConnection

section CovDeriv

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable {ι : Type*} [Fintype ι]

/-- Covariant derivative `covDeriv D B : (ι → R) →ₗ[R₀] (ι → R)` of the matrix connection
`∇ = D + B`, sending `v` to `fun i ↦ D (v i) + (B *ᵥ v) i`. -/
def covDeriv (D : Derivation R₀ R R) (B : Matrix ι ι R) : (ι → R) →ₗ[R₀] (ι → R) where
  toFun v i := D (v i) + (B *ᵥ v) i
  map_add' u v := by
    ext i
    simp only [Pi.add_apply, map_add, Matrix.mulVec_add]
    ring
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, Derivation.map_smul, RingHom.id_apply, smul_add]
    congr 1
    rw [← IsScalarTower.algebraMap_smul R c v, Matrix.mulVec_smul, Pi.smul_apply,
      IsScalarTower.algebraMap_smul]

/-- Definitional unfolding of `MatrixConnection.covDeriv`. -/
theorem covDeriv_def (D : Derivation R₀ R R) (B : Matrix ι ι R) (v : ι → R) :
    covDeriv D B v = fun i ↦ D (v i) + (B *ᵥ v) i :=
  rfl

/-- Entrywise evaluation of `MatrixConnection.covDeriv`. -/
@[simp, grind =]
theorem covDeriv_apply (D : Derivation R₀ R R) (B : Matrix ι ι R) (v : ι → R) (i : ι) :
    covDeriv D B v i = D (v i) + (B *ᵥ v) i :=
  rfl

/-- **Leibniz rule** for a matrix connection: `covDeriv D B (f • v) = D f • v + f • covDeriv D B v`
for all `f : R` and `v : ι → R`. -/
theorem covDeriv_smul (D : Derivation R₀ R R) (B : Matrix ι ι R) (f : R) (v : ι → R) :
    covDeriv D B (f • v) = D f • v + f • covDeriv D B v := by
  ext i
  simp only [covDeriv_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz,
    Matrix.mulVec_smul]
  ring

/-- **Weyl commutator identity** for a matrix connection: if `D z = 1`, then
`covDeriv D B ∘ₗ Algebra.lsmul R₀ R₀ (ι → R) z = Algebra.lsmul R₀ R₀ (ι → R) z ∘ₗ covDeriv D B +
LinearMap.id`. -/
theorem covDeriv_comp_lsmul (D : Derivation R₀ R R) (B : Matrix ι ι R) {z : R} (hz : D z = 1) :
    covDeriv D B ∘ₗ Algebra.lsmul R₀ R₀ (ι → R) z =
      Algebra.lsmul R₀ R₀ (ι → R) z ∘ₗ covDeriv D B + LinearMap.id := by
  ext v i
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, LinearMap.add_apply, LinearMap.id_apply,
    covDeriv_smul, hz, one_smul, Pi.add_apply]
  abel

/-- `LinearMap.mulLeft` form of the Weyl commutator identity for `covDeriv D B` when `D z = 1`. -/
theorem covDeriv_comp_mulLeft (D : Derivation R₀ R R) (B : Matrix ι ι R) {z : R} (hz : D z = 1) :
    covDeriv D B ∘ₗ LinearMap.mulLeft R₀ (algebraMap R (ι → R) z) =
      LinearMap.mulLeft R₀ (algebraMap R (ι → R) z) ∘ₗ covDeriv D B + LinearMap.id := by
  have heq : LinearMap.mulLeft R₀ (algebraMap R (ι → R) z) = Algebra.lsmul R₀ R₀ (ι → R) z := by
    ext v i
    rfl
  rw [heq]
  exact covDeriv_comp_lsmul D B hz

/-- **Characteristic-free logarithmic Euler prime congruence** for a matrix connection: if `D z = 1`
and `p` is prime, then `(z_op * covDeriv D B) ^ p - z_op * covDeriv D B - z_op ^ p *
(covDeriv D B) ^ p = p • C` in `Module.End R₀ (ι → R)`. -/
theorem exists_euler_pow_prime_sub_eq_nsmul (D : Derivation R₀ R R) (B : Matrix ι ι R) {z : R}
    (hz : D z = 1) {p : ℕ} (hp : p.Prime) :
    ∃ C : Module.End R₀ (ι → R),
      (Algebra.lsmul R₀ R₀ (ι → R) z * covDeriv D B) ^ p -
          Algebra.lsmul R₀ R₀ (ι → R) z * covDeriv D B -
          Algebra.lsmul R₀ R₀ (ι → R) (z ^ p) * (covDeriv D B) ^ p =
        p • C := by
  have hcomm : covDeriv D B * Algebra.lsmul R₀ R₀ (ι → R) z =
      Algebra.lsmul R₀ R₀ (ι → R) z * covDeriv D B + 1 :=
    covDeriv_comp_lsmul D B hz
  simpa only [← map_pow] using Ring.exists_mul_pow_prime_sub_eq_nsmul hcomm hp

/-- **Characteristic-`p` logarithmic Euler–Frobenius identity** for a matrix connection: when
`[CharP R p]` with `p` prime and `D z = 1`,
`(z_op * covDeriv D B) ^ p - z_op * covDeriv D B = z_op ^ p * (covDeriv D B) ^ p`. -/
theorem euler_pow_prime_sub_eq (D : Derivation R₀ R R) (B : Matrix ι ι R) {z : R} (hz : D z = 1)
    {p : ℕ} (hp : p.Prime) [CharP R p] :
    (Algebra.lsmul R₀ R₀ (ι → R) z * covDeriv D B) ^ p -
        Algebra.lsmul R₀ R₀ (ι → R) z * covDeriv D B =
      Algebra.lsmul R₀ R₀ (ι → R) (z ^ p) * (covDeriv D B) ^ p := by
  obtain ⟨C, hC⟩ := exists_euler_pow_prime_sub_eq_nsmul D B hz hp
  have hzero : p • C = 0 := by
    ext v i
    change p • C v i = 0
    rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]
  rw [hzero] at hC
  exact sub_eq_zero.mp hC

/-- **Iterated Leibniz formula** for `covDeriv D B`:
`(covDeriv D B ^ n) (f • v) = ∑ k ∈ Finset.range (n + 1), n.choose k • ((D^[k] f) •
(covDeriv D B ^ (n - k)) v)`. -/
theorem pow_covDeriv_smul (D : Derivation R₀ R R) (B : Matrix ι ι R) (n : ℕ) (f : R)
    (v : ι → R) :
    (covDeriv D B ^ n) (f • v) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((D^[k] f) • (covDeriv D B ^ (n - k)) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp_rw [map_nsmul, covDeriv_smul, nsmul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun k ↦ n.choose k •
      ((D^[k] f) • covDeriv D B ((covDeriv D B ^ (n - k)) v))) n, Nat.choose_zero_right,
      one_smul, Function.iterate_zero_apply, Nat.sub_zero, ← mul_apply_eq_comp, ← pow_succ']
    rw [Finset.sum_range_succ' (fun k ↦ (n + 1).choose k •
      ((D^[k] f) • (covDeriv D B ^ (n + 1 - k)) v)) (n + 1), Nat.choose_zero_right, one_smul,
      Function.iterate_zero_apply, Nat.sub_zero]
    simp_rw [Nat.choose_succ_succ, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k ↦ n.choose (k + 1) •
      ((D^[k + 1] f) • (covDeriv D B ^ (n + 1 - (k + 1))) v)) n, Nat.choose_eq_zero_of_lt
      (Nat.lt_succ_self n), zero_smul, add_zero]
    rw [← add_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Function.iterate_succ_apply', Nat.succ_sub_succ]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) + 1 = n + 1 - (k + 1) := by omega
      rw [← mul_apply_eq_comp, ← pow_succ', hsub]

/-- The `$p$-curvature operator` `pCurvature D B p := (covDeriv D B) ^ p` of the matrix connection
`∇ = D + B`. -/
def pCurvature (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) : (ι → R) →ₗ[R₀] (ι → R) :=
  covDeriv D B ^ p

/-- Definitional unfolding of `MatrixConnection.pCurvature`. -/
theorem pCurvature_def (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) :
    pCurvature D B p = covDeriv D B ^ p :=
  rfl

/-- Evaluation of `MatrixConnection.pCurvature` as `(covDeriv D B ^ p) v`. -/
@[simp, grind =]
theorem pCurvature_apply (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) (v : ι → R) :
    pCurvature D B p v = (covDeriv D B ^ p) v :=
  rfl

/-- In prime characteristic `p` (`[CharP R p]`), `(covDeriv D B ^ p) (f • v) =
f • (covDeriv D B ^ p) v + (D^[p] f) • v`. -/
theorem pCurvature_smul (D : Derivation R₀ R R) (B : Matrix ι ι R) {p : ℕ} (hp : p.Prime)
    [CharP R p] (f : R) (v : ι → R) :
    pCurvature D B p (f • v) = f • pCurvature D B p v + (D^[p] f) • v := by
  rw [pCurvature_apply, pow_covDeriv_smul]
  have h0 : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
  have hp_mem : p ∈ (Finset.range (p + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hp.ne_zero, Finset.mem_range.mpr (Nat.lt_succ_self p)⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hp_mem]
  simp only [Nat.choose_zero_right, one_smul, Function.iterate_zero_apply, Nat.sub_zero,
    Nat.choose_self, Nat.sub_self, pow_zero, one_apply_eq_self]
  have hmid : ∑ k ∈ ((Finset.range (p + 1)).erase 0).erase p,
      p.choose k • ((D^[k] f) • (covDeriv D B ^ (p - k)) v) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hk
    have hk0 : k ≠ 0 := hk.2.1
    have hkp : k < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk.2.2) hk.1
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self hk0 hkp
    rw [← Nat.cast_smul_eq_nsmul R, (CharP.cast_eq_zero_iff R p _).mpr hdvd, zero_smul]
  rw [hmid, add_zero]
  rfl

/-- When `[CharP R p]` with `p` prime and `∀ f : R, D^[p] f = 0`, `pCurvature D B p` is
`R`-linear. -/
theorem pCurvature_smul_of_iterate_eq_zero (D : Derivation R₀ R R) (B : Matrix ι ι R) {p : ℕ}
    (hp : p.Prime) [CharP R p] (hD : ∀ f : R, D^[p] f = 0) (f : R) (v : ι → R) :
    pCurvature D B p (f • v) = f • pCurvature D B p v := by
  rw [pCurvature_smul D B hp f v, hD f, zero_smul, add_zero]

/-- Bundled `R`-linear endomorphism `(ι → R) →ₗ[R] (ι → R)` for `pCurvature D B p` when
`[CharP R p]`, `p` is prime, and `∀ f : R, D^[p] f = 0`. -/
def pCurvatureLinear (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) (hp : p.Prime)
    [CharP R p] (hD : ∀ f : R, D^[p] f = 0) : (ι → R) →ₗ[R] (ι → R) where
  toFun := pCurvature D B p
  map_add' := map_add (pCurvature D B p)
  map_smul' f v := by
    rw [RingHom.id_apply, pCurvature_smul_of_iterate_eq_zero D B hp hD f v]

/-- Definitional evaluation of `MatrixConnection.pCurvatureLinear`. -/
@[simp, grind =]
theorem pCurvatureLinear_apply (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) (hp : p.Prime)
    [CharP R p] (hD : ∀ f : R, D^[p] f = 0) (v : ι → R) :
    pCurvatureLinear D B p hp hD v = pCurvature D B p v :=
  rfl

end CovDeriv

section MatrixRepresentation

variable {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive matrix sequence `iterMatrix D B k` with `iterMatrix D B 0 = 1` and
`iterMatrix D B (k + 1) = (iterMatrix D B k).map D + B * iterMatrix D B k`. -/
def iterMatrix (D : Derivation R₀ R R) (B : Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | k + 1 => (iterMatrix D B k).map D + B * iterMatrix D B k

/-- Base case `iterMatrix D B 0 = 1`. -/
@[simp, grind =]
theorem iterMatrix_zero (D : Derivation R₀ R R) (B : Matrix ι ι R) :
    iterMatrix D B 0 = 1 :=
  rfl

/-- Recursive step `iterMatrix D B (k + 1) = (iterMatrix D B k).map D + B * iterMatrix D B k`. -/
@[grind =]
theorem iterMatrix_succ (D : Derivation R₀ R R) (B : Matrix ι ι R) (k : ℕ) :
    iterMatrix D B (k + 1) = (iterMatrix D B k).map D + B * iterMatrix D B k :=
  rfl

/-- Explicit formula `iterMatrix D B 1 = B`. -/
@[simp, grind =]
theorem iterMatrix_one (D : Derivation R₀ R R) (B : Matrix ι ι R) :
    iterMatrix D B 1 = B := by
  rw [iterMatrix_succ, iterMatrix_zero, Matrix.mul_one]
  have h1 : (1 : Matrix ι ι R).map D = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h1, zero_add]

/-- Explicit `p = 2` formula `iterMatrix D B 2 = B.map D + B ^ 2`. -/
theorem iterMatrix_two (D : Derivation R₀ R R) (B : Matrix ι ι R) :
    iterMatrix D B 2 = B.map D + B ^ 2 := by
  rw [iterMatrix_succ, iterMatrix_one, sq]

/-- Explicit `p = 3` formula
`iterMatrix D B 3 = (B.map D).map D + B.map D * B + 2 * (B * B.map D) + B ^ 3`. -/
theorem iterMatrix_three (D : Derivation R₀ R R) (B : Matrix ι ι R) :
    iterMatrix D B 3 = (B.map D).map D + B.map D * B + 2 * (B * B.map D) + B ^ 3 := by
  rw [iterMatrix_succ, iterMatrix_two]
  have hadd : (B.map D + B ^ 2).map D = (B.map D).map D + (B ^ 2).map D := by
    ext i j
    simp [map_add]
  have hsq : (B ^ 2).map D = B.map D * B + B * B.map D := by
    rw [sq, Derivation.map_matrix_mul D B B]
  have hmul : B * (B.map D + B ^ 2) = B * B.map D + B ^ 3 := by
    rw [mul_add, ← pow_succ']
  rw [hadd, hsq, hmul, two_mul]
  abel

/-- Action of `(covDeriv D B) ^ n` on a constant standard basis vector `Pi.single j 1` is given
by `iterMatrix D B n *ᵥ Pi.single j 1`. -/
theorem pow_covDeriv_single (D : Derivation R₀ R R) (B : Matrix ι ι R) (n : ℕ) (j : ι) :
    (covDeriv D B ^ n) (Pi.single j (1 : R)) = iterMatrix D B n *ᵥ Pi.single j 1 := by
  induction n with
  | zero => simp only [pow_zero, one_apply_eq_self, iterMatrix_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, iterMatrix_succ, Matrix.add_mulVec]
    ext i
    rw [covDeriv_apply, Matrix.mulVec_mulVec, Pi.add_apply]
    congr 1
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.map_apply]

/-- The `$p$-curvature matrix` `pCurvatureMatrix D B p := iterMatrix D B p` representing
`pCurvature D B p` when `D^[p] = 0`. -/
def pCurvatureMatrix (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) : Matrix ι ι R :=
  iterMatrix D B p

/-- Definitional unfolding of `MatrixConnection.pCurvatureMatrix`. -/
theorem pCurvatureMatrix_def (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ) :
    pCurvatureMatrix D B p = iterMatrix D B p :=
  rfl

/-- Explicit `p = 2` formula for `pCurvatureMatrix D B 2`: `B.map D + B ^ 2`. -/
theorem pCurvatureMatrix_two (D : Derivation R₀ R R) (B : Matrix ι ι R) :
    pCurvatureMatrix D B 2 = B.map D + B ^ 2 :=
  iterMatrix_two D B

/-- Explicit `p = 3` formula for `pCurvatureMatrix D B 3`:
`(B.map D).map D + B.map D * B + 2 * (B * B.map D) + B ^ 3`. -/
theorem pCurvatureMatrix_three (D : Derivation R₀ R R) (B : Matrix ι ι R) :
    pCurvatureMatrix D B 3 = (B.map D).map D + B.map D * B + 2 * (B * B.map D) + B ^ 3 :=
  iterMatrix_three D B

/-- In prime characteristic `p` (`[CharP R p]`), if `∀ f : R, D^[p] f = 0`, then
`pCurvature D B p v = pCurvatureMatrix D B p *ᵥ v` for every vector `v : ι → R`. -/
theorem pCurvature_eq_mulVec (D : Derivation R₀ R R) (B : Matrix ι ι R) {p : ℕ} (hp : p.Prime)
    [CharP R p] (hD : ∀ f : R, D^[p] f = 0) (v : ι → R) :
    pCurvature D B p v = pCurvatureMatrix D B p *ᵥ v := by
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : R) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  have hsum : (∑ j : ι, pCurvature D B p (v j • Pi.single j (1 : R))) =
      ∑ j : ι, pCurvatureMatrix D B p *ᵥ (v j • Pi.single j (1 : R)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pCurvature_smul_of_iterate_eq_zero D B hp hD, pCurvature_apply, pow_covDeriv_single,
      ← Matrix.mulVec_smul, pCurvatureMatrix_def]
  rw [hsum, ← Matrix.mulVec_sum, ← hv]

/-- In prime characteristic `p` (`[CharP R p]`), if `∀ f : R, D^[p] f = 0`, then
`pCurvatureLinear D B p hp hD = Matrix.mulVecLin (pCurvatureMatrix D B p)`. -/
theorem pCurvatureLinear_eq_mulVecLin (D : Derivation R₀ R R) (B : Matrix ι ι R) (p : ℕ)
    (hp : p.Prime) [CharP R p] (hD : ∀ f : R, D^[p] f = 0) :
    pCurvatureLinear D B p hp hD = Matrix.mulVecLin (pCurvatureMatrix D B p) := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [pCurvatureLinear_apply, pCurvature_eq_mulVec D B hp hD v, Matrix.mulVecLin_apply]

end MatrixRepresentation

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
  · exact ⟨h00, h01⟩
  · exact ⟨h10, h11⟩

/-- Concrete non-commuting `2 × 2` connection matrix over `(ZMod 3)[X]`, given by
`[[0, X], [1, 0]]`. -/
noncomputable def zmodThreeMatrixB : Matrix (Fin 2) (Fin 2) (ZMod 3)[X] :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then Polynomial.X else if i = 1 ∧ j = 0 then 1 else 0

@[simp] private lemma zmodThreeMatrixB_00 : zmodThreeMatrixB 0 0 = 0 := by simp [zmodThreeMatrixB]

@[simp] private lemma zmodThreeMatrixB_01 : zmodThreeMatrixB 0 1 = Polynomial.X := by
  simp [zmodThreeMatrixB]

@[simp] private lemma zmodThreeMatrixB_10 : zmodThreeMatrixB 1 0 = 1 := by simp [zmodThreeMatrixB]

@[simp] private lemma zmodThreeMatrixB_11 : zmodThreeMatrixB 1 1 = 0 := by simp [zmodThreeMatrixB]

/-- `zmodThreeMatrixB` does not commute with its coordinate derivative `zmodThreeMatrixB.map D`. -/
theorem zmodThreeMatrixB_noncommute :
    let D : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X] := Polynomial.derivative'
    zmodThreeMatrixB * zmodThreeMatrixB.map D ≠ zmodThreeMatrixB.map D * zmodThreeMatrixB := by
  intro D h
  have h00 := congrFun (congrFun h 0) 0
  simp only [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, zmodThreeMatrixB_00,
    zmodThreeMatrixB_01, zmodThreeMatrixB_10, Polynomial.derivative'_apply, Polynomial.derivative_X,
    Polynomial.derivative_one, Polynomial.derivative_zero, mul_zero, add_zero, one_mul] at h00
  rw [zero_add] at h00
  exact zero_ne_one h00

/-- Concrete `(ZMod 3)[X]` verification of `(z_op * covDeriv)^3 - z_op * covDeriv =
z_op^3 * covDeriv^3` on the non-commuting connection `zmodThreeMatrixB`. -/
theorem zmodThree_euler_pow_three :
    let D : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X] := Polynomial.derivative'
    let zOp :=
      Algebra.lsmul (ZMod 3) (ZMod 3) (Fin 2 → (ZMod 3)[X]) (Polynomial.X : (ZMod 3)[X])
    (zOp * covDeriv D zmodThreeMatrixB) ^ 3 - zOp * covDeriv D zmodThreeMatrixB =
      Algebra.lsmul (ZMod 3) (ZMod 3) (Fin 2 → (ZMod 3)[X]) ((Polynomial.X : (ZMod 3)[X]) ^ 3) *
        (covDeriv D zmodThreeMatrixB) ^ 3 :=
  euler_pow_prime_sub_eq
    (Polynomial.derivative' : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X])
    zmodThreeMatrixB (z := (Polynomial.X : (ZMod 3)[X])) (by simp) Nat.prime_three

/-- Explicit `3`-curvature matrix of `zmodThreeMatrixB` over `(ZMod 3)[X]`:
`[[1, X ^ 2], [X, 2]]`. -/
theorem pCurvatureMatrix_zmodThreeMatrixB :
    let D : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X] := Polynomial.derivative'
    pCurvatureMatrix D zmodThreeMatrixB 3 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1
      else if i = 0 ∧ j = 1 then Polynomial.X ^ 2
      else if i = 1 ∧ j = 0 then Polynomial.X
      else 2 := by
  intro D
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [pCurvatureMatrix_three, pow_succ, sq, two_mul]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Fin.sum_univ_two, zmodThreeMatrixB_00, zmodThreeMatrixB_01, zmodThreeMatrixB_10,
      zmodThreeMatrixB_11, Polynomial.derivative'_apply, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_zero]
     simp only [h01, h10, and_self, and_true, and_false, ↓reduceIte]
     ring)

/-- The `3`-curvature matrix of `zmodThreeMatrixB` is nonzero. -/
theorem pCurvatureMatrix_zmodThreeMatrixB_ne_zero :
    let D : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X] := Polynomial.derivative'
    pCurvatureMatrix D zmodThreeMatrixB 3 ≠ 0 := by
  intro D h
  have h00 := congrFun (congrFun h 0) 0
  rw [pCurvatureMatrix_zmodThreeMatrixB] at h00
  simp only [Matrix.of_apply, Matrix.zero_apply, and_self, ↓reduceIte] at h00
  exact one_ne_zero h00

/-- Evaluating `pCurvature D zmodThreeMatrixB 3` on any vector `v` agrees with left multiplication
by `pCurvatureMatrix D zmodThreeMatrixB 3`. -/
theorem pCurvature_zmodThreeMatrixB_apply (v : Fin 2 → (ZMod 3)[X]) :
    let D : Derivation (ZMod 3) (ZMod 3)[X] (ZMod 3)[X] := Polynomial.derivative'
    pCurvature D zmodThreeMatrixB 3 v = pCurvatureMatrix D zmodThreeMatrixB 3 *ᵥ v :=
  pCurvature_eq_mulVec Polynomial.derivative' zmodThreeMatrixB Nat.prime_three
    (Polynomial.iterate_derivative_char_eq_zero Nat.prime_three) v

/-- **Sharpness of `D^[p] = 0`**: for the Euler derivation `D = X * d/dX` on `(ZMod 2)[X]`
(where `D^[2] = D ≠ 0`), `pCurvature D B 2` fails to be `(ZMod 2)[X]`-linear for every `2 × 2`
matrix `B`. -/
theorem not_linear_pCurvature_eulerDerivation_zmodTwo
    (B : Matrix (Fin 2) (Fin 2) (ZMod 2)[X]) :
    ¬ ∀ (f : (ZMod 2)[X]) (v : Fin 2 → (ZMod 2)[X]),
      pCurvature (Polynomial.eulerDerivation (ZMod 2)) B 2 (f • v) =
        f • pCurvature (Polynomial.eulerDerivation (ZMod 2)) B 2 v := by
  intro hlin
  have h1 := hlin Polynomial.X (Pi.single 0 (1 : (ZMod 2)[X]))
  rw [pCurvature_smul (Polynomial.eulerDerivation (ZMod 2)) B Nat.prime_two] at h1
  have hpow2 : (Polynomial.eulerDerivation (ZMod 2) : (ZMod 2)[X] → (ZMod 2)[X])^[2]
      Polynomial.X = Polynomial.X := by
    rw [← Derivation.powExpChar_apply _ 2, Polynomial.powExpChar_eulerDerivation_zmod 2,
      Polynomial.eulerDerivation_apply, Polynomial.derivative_X, mul_one]
  have hdiff : ((Polynomial.eulerDerivation (ZMod 2) : (ZMod 2)[X] → (ZMod 2)[X])^[2]
      Polynomial.X) • Pi.single (0 : Fin 2) (1 : (ZMod 2)[X]) = 0 :=
    add_left_cancel
      (a := (Polynomial.X : (ZMod 2)[X]) • pCurvature (Polynomial.eulerDerivation (ZMod 2)) B 2
        (Pi.single 0 (1 : (ZMod 2)[X])))
      (by rw [add_zero]; exact h1)
  rw [hpow2] at hdiff
  have h0 := congrFun hdiff 0
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h0
  exact Polynomial.X_ne_zero h0

/-- Explicit nilpotent `2 × 2` matrix `M = [[X^2, -X^3], [X, -X^2]]` over `ℚ[X]`, witnessing the
failure of `exp(-∫ A) (z D)^n exp(∫ A) = (∇^L)^n` when `[A, ∫ A] ≠ 0`. -/
noncomputable def noncommNilpotentM : Matrix (Fin 2) (Fin 2) ℚ[X] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Polynomial.X ^ 2
    else if i = 0 ∧ j = 1 then -Polynomial.X ^ 3
    else if i = 1 ∧ j = 0 then Polynomial.X
    else -Polynomial.X ^ 2

@[simp]
private lemma noncommNilpotentM_00 : noncommNilpotentM 0 0 = Polynomial.X ^ 2 := by
  simp [noncommNilpotentM]

@[simp]
private lemma noncommNilpotentM_01 : noncommNilpotentM 0 1 = -Polynomial.X ^ 3 := by
  simp [noncommNilpotentM]

@[simp]
private lemma noncommNilpotentM_10 : noncommNilpotentM 1 0 = Polynomial.X := by
  simp [noncommNilpotentM]

@[simp]
private lemma noncommNilpotentM_11 : noncommNilpotentM 1 1 = -Polynomial.X ^ 2 := by
  simp [noncommNilpotentM]

/-- `noncommNilpotentM ^ 2 = 0`. -/
theorem noncommNilpotentM_sq : noncommNilpotentM ^ 2 = 0 := by
  rw [sq]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
      noncommNilpotentM_00, noncommNilpotentM_01, noncommNilpotentM_10, noncommNilpotentM_11]
     ring)

/-- Exact evaluation `IsNilpotent.exp noncommNilpotentM = 1 + noncommNilpotentM`. -/
theorem exp_noncommNilpotentM :
    IsNilpotent.exp noncommNilpotentM = 1 + noncommNilpotentM := by
  rw [IsNilpotent.exp_eq_sum noncommNilpotentM_sq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_smul]

/-- Exact evaluation `IsNilpotent.exp (-noncommNilpotentM) = 1 - noncommNilpotentM`. -/
theorem exp_neg_noncommNilpotentM :
    IsNilpotent.exp (-noncommNilpotentM) = 1 - noncommNilpotentM := by
  have hsq : (-noncommNilpotentM) ^ 2 = 0 := by
    rw [neg_sq]
    exact noncommNilpotentM_sq
  rw [IsNilpotent.exp_eq_sum hsq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_smul, sub_eq_add_neg]

/-- With `A := X • noncommNilpotentM.map D` (so `M = ∫ (A / X)`), `A` and `noncommNilpotentM`
do not commute. -/
theorem noncommNilpotentM_commutator_ne_zero :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    let A := (Polynomial.X : ℚ[X]) • noncommNilpotentM.map D
    A * noncommNilpotentM ≠ noncommNilpotentM * A := by
  intro D A h
  have h10 := congrFun (congrFun h 1) 0
  simp only [A, D, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, Fin.sum_univ_two,
    smul_eq_mul, Polynomial.derivative'_apply, noncommNilpotentM_00, noncommNilpotentM_10,
    noncommNilpotentM_11, Polynomial.derivative_X_pow, Polynomial.derivative_neg,
    Polynomial.derivative_X, Nat.cast_ofNat, Nat.succ_sub_one, pow_one] at h10
  have hev := congrArg (Polynomial.eval 1) h10
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_X] at hev
  norm_num at hev

/-- `D(exp noncommNilpotentM) ≠ noncommNilpotentM.map D * exp noncommNilpotentM`. -/
theorem map_exp_noncommNilpotentM_ne_mul :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    (IsNilpotent.exp noncommNilpotentM).map D ≠
      noncommNilpotentM.map D * IsNilpotent.exp noncommNilpotentM := by
  intro D h
  rw [exp_noncommNilpotentM] at h
  have h10 := congrFun (congrFun h 1) 0
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [D, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_two, h10_ne, ↓reduceIte, Polynomial.derivative'_apply, noncommNilpotentM_00,
    noncommNilpotentM_10, noncommNilpotentM_11, Polynomial.derivative_add,
    Polynomial.derivative_X_pow, Polynomial.derivative_neg, Polynomial.derivative_X,
    Nat.cast_ofNat, Nat.succ_sub_one, pow_one] at h10
  have hev := congrArg (Polynomial.eval 1) h10
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hev
  norm_num at hev

/-- `noncommNilpotentM.map D * exp noncommNilpotentM ≠ exp noncommNilpotentM *
noncommNilpotentM.map D`. -/
theorem deriv_mul_exp_ne_exp_mul_deriv :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    noncommNilpotentM.map D * IsNilpotent.exp noncommNilpotentM ≠
      IsNilpotent.exp noncommNilpotentM * noncommNilpotentM.map D := by
  intro D h
  rw [exp_noncommNilpotentM] at h
  have h10 := congrFun (congrFun h 1) 0
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  simp only [D, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.map_apply,
    Fin.sum_univ_two, h10_ne, ↓reduceIte, Polynomial.derivative'_apply, noncommNilpotentM_00,
    noncommNilpotentM_10, noncommNilpotentM_11, Polynomial.derivative_X_pow,
    Polynomial.derivative_neg, Polynomial.derivative_X, Nat.cast_ofNat, Nat.succ_sub_one,
    pow_one] at h10
  have hev := congrArg (Polynomial.eval 1) h10
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hev
  norm_num at hev

/-- Failure of `exp(-∫ A) (z D)^n exp(∫ A) = (∇^L)^n` at `n = 1` when `[A, ∫ A] ≠ 0`:
conjugating `z D` by `exp(noncommNilpotentM)` does not equal `z D + z • noncommNilpotentM.map D`.
-/
theorem conj_euler_ne_twisted_euler_noncommNilpotentM :
    let D : Derivation ℚ ℚ[X] ℚ[X] := Polynomial.derivative'
    let zOp := Algebra.lsmul ℚ ℚ (Fin 2 → ℚ[X]) (Polynomial.X : ℚ[X])
    let expM := (Matrix.mulVecLin (IsNilpotent.exp noncommNilpotentM)).restrictScalars ℚ
    let expNegM := (Matrix.mulVecLin (IsNilpotent.exp (-noncommNilpotentM))).restrictScalars ℚ
    expNegM ∘ₗ (zOp * covDeriv D (0 : Matrix (Fin 2) (Fin 2) ℚ[X])) ∘ₗ expM ≠
      zOp * covDeriv D (noncommNilpotentM.map D) := by
  intro D zOp expM expNegM h
  let e0 : Fin 2 → ℚ[X] := Pi.single 0 1
  have hv := congrFun (LinearMap.congr_fun h e0) 1
  have hexp0 : expM e0 0 = 1 + Polynomial.X ^ 2 := by
    simp [expM, e0, exp_noncommNilpotentM]
  have hexp1 : expM e0 1 = Polynomial.X := by
    simp [expM, e0, exp_noncommNilpotentM]
  have hz0 : (zOp * covDeriv D (0 : Matrix (Fin 2) (Fin 2) ℚ[X])) (expM e0) 0 =
      2 * Polynomial.X ^ 2 := by
    simp only [zOp, mul_apply_eq_comp, Algebra.lsmul_coe, covDeriv_apply,
      Matrix.zero_mulVec, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul, hexp0, D,
      Polynomial.derivative'_apply, Polynomial.derivative_add, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Nat.cast_ofNat, Nat.succ_sub_one, pow_one, zero_add,
      map_ofNat]
    ring
  have hz1 : (zOp * covDeriv D (0 : Matrix (Fin 2) (Fin 2) ℚ[X])) (expM e0) 1 = Polynomial.X := by
    simp only [zOp, mul_apply_eq_comp, Algebra.lsmul_coe, covDeriv_apply,
      Matrix.zero_mulVec, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul, hexp1, D,
      Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one]
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have hlhs : (expNegM ∘ₗ (zOp * covDeriv D (0 : Matrix (Fin 2) (Fin 2) ℚ[X])) ∘ₗ expM) e0 1 =
      Polynomial.X - Polynomial.X ^ 3 := by
    simp only [expNegM, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Matrix.mulVecLin_apply, exp_neg_noncommNilpotentM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, h10_ne, ↓reduceIte,
      noncommNilpotentM_10, noncommNilpotentM_11, hz0, hz1]
    ring
  have hrhs : (zOp * covDeriv D (noncommNilpotentM.map D)) e0 1 = Polynomial.X := by
    simp only [zOp, mul_apply_eq_comp, Algebra.lsmul_coe, covDeriv_apply,
      Pi.smul_apply, smul_eq_mul, e0, Pi.single_eq_of_ne h10_ne, D,
      Polynomial.derivative'_apply, Polynomial.derivative_zero, zero_add,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, noncommNilpotentM_10,
      Polynomial.derivative_X, mul_one]
  rw [hlhs, hrhs] at hv
  have hev := congrArg (Polynomial.eval 1) hv
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X] at hev
  norm_num at hev

end Witnesses

end MatrixConnection
