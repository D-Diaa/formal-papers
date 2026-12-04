module

public import PaperLib.NumberTheory.MultipleZeta.RacinetLieBridge

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Eulerian Idempotent and Finite-Dimensional Weight Grading on `FormalMZVZeroAlgebra`

Assuming universal closure of $\mathsf{DM}_0$ under the Ihara product
`hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries)`, this module constructs the
first Eulerian idempotent on the connected graded Hopf algebra `FormalMZVZeroAlgebra`
$= \mathcal{Z}^f / (\zeta^f(2))$:

1. **Truncated logarithm and exponential polynomial identities** (`expPoly_comp_logPoly_coeff`,
   `logPoly_add_mul_coeff`): derivative proofs in `Polynomial ℚ` and `Polynomial (Polynomial ℚ)`
   showing $\exp_n(\log_n(X)) \equiv 1 + X \pmod{X^{n+1}}$ and
   $\log_n(X + Y + XY) \equiv \log_n(X) + \log_n(Y) \pmod{\deg > n}$.
2. **Eulerian idempotent** (`eulerianIdemp`):
   $e_1 = \log^*(\mathrm{id}) = \sum_{k \ge 1} \frac{(-1)^{k-1}}{k} I^{*k}$, proved to preserve
   weight (`eulerianIdemp_mem_weight`), act as a derivation at `goncharovCounit`
   (`eulerianIdemp_mul`), and satisfy $\exp^*(e_1) = \mathrm{id}$ (`exp_eulerianIdemp_eq_id`).
3. **Weightwise finite-dimensionality** (`finite_formalMZVZeroWeight`): every weight slice
   `formalMZVZeroWeight n` is finite-dimensional over $\mathbb{Q}$.

## Main declarations

- `PaperLib.MultipleZeta.eulerianIdemp`
- `PaperLib.MultipleZeta.eulerianIdemp_mem_weight`
- `PaperLib.MultipleZeta.eulerianIdemp_mul`
- `PaperLib.MultipleZeta.exp_eulerianIdemp_eq_id`
- `PaperLib.MultipleZeta.finite_formalMZVZeroWeight`

## References

- C. Reutenauer, *Free Lie Algebras*, London Math. Soc. Monogr. (N.S.) **7**, Oxford University
  Press, 1993, ISBN `0-19-853679-8`, §3.2 (first Eulerian idempotent).
- F. Patras, *La décomposition en poids des algèbres de Hopf*, Ann. Inst. Fourier (Grenoble)
  **43** (1993), 1067–1087, DOI: `10.5802/aif.1366`.
- G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ.
  Math. IHÉS **95** (2002), 185–231, DOI: `10.1007/s102400200004`, §3.2.
-/

public section

open MultipleZeta
open scoped DirectSum TensorProduct

namespace PaperLib.MultipleZeta

/-! ### Section 1: Truncated Logarithm and Exponential Polynomial Identities -/

section PolyLogExp

private noncomputable def logPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 n, Polynomial.C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * Polynomial.X ^ k

private noncomputable def expPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k

private lemma eval_zero_logPoly (n : ℕ) : (logPoly n).eval 0 = 0 := by
  change Polynomial.evalRingHom (0 : ℚ) (logPoly n) = 0
  rw [logPoly, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  simp [zero_pow hk0]

private lemma eval_zero_expPoly (n : ℕ) : (expPoly n).eval 0 = 1 := by
  change Polynomial.evalRingHom (0 : ℚ) (expPoly n) = 1
  rw [expPoly, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [zero_pow hk0]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

private lemma coeff_logPoly (n k : ℕ) :
    (logPoly n).coeff k = if 1 ≤ k ∧ k ≤ n then ((-1 : ℚ) ^ (k - 1)) / (k : ℚ) else 0 := by
  change Polynomial.lcoeff ℚ k (logPoly n) = _
  rw [logPoly, map_sum]
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk
      change (Polynomial.C (((-1 : ℚ) ^ (j - 1)) / (j : ℚ)) * Polynomial.X ^ j).coeff k = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
    · intro h
      exact absurd (Finset.mem_Icc.mpr hk) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_Icc.mp hj)
    change (Polynomial.C (((-1 : ℚ) ^ (j - 1)) / (j : ℚ)) * Polynomial.X ^ j).coeff k = 0
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjk]

private lemma coeff_expPoly (n k : ℕ) :
    (expPoly n).coeff k = if k ≤ n then (k.factorial : ℚ)⁻¹ else 0 := by
  change Polynomial.lcoeff ℚ k (expPoly n) = _
  rw [expPoly, map_sum]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk
      change (Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j).coeff k = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hk (Nat.lt_succ_iff.mp (h ▸ Finset.mem_range.mp hj))
    change (Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j).coeff k = 0
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjk]

private lemma coeff_neg_X_pow {R : Type*} [CommRing R] (n m : ℕ) :
    ((-Polynomial.X : Polynomial R) ^ n).coeff m = if m = n then (-1 : R) ^ n else 0 := by
  rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow,
    Polynomial.coeff_C_mul_X_pow]

private lemma derivative_logPoly_mul (n : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (logPoly n) = 1 - (-Polynomial.X) ^ n := by
  ext m
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_derivative, coeff_neg_X_pow]
  cases m with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, add_zero, Nat.zero_add, Nat.cast_zero, zero_add, mul_one,
      ite_eq_left rfl, coeff_logPoly]
    cases n with
    | zero => simp
    | succ k => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, coeff_logPoly, coeff_logPoly]
    have h1 : (k + 1 + 1 : ℚ) ≠ 0 := by positivity
    have h2 : (k + 1 : ℚ) ≠ 0 := by positivity
    by_cases hkn : k + 1 < n
    · have hle1 : k + 1 + 1 ≤ n := hkn
      have hle2 : k + 1 ≤ n := Nat.le_of_lt hkn
      have hne : k + 1 ≠ n := Nat.ne_of_lt hkn
      simp only [Nat.succ_ne_zero, ite_false, hle1, hle2, hne, Nat.one_le_iff_ne_zero,
        ne_eq, not_false_eq_true, and_self, ite_true, Nat.add_sub_cancel, zero_sub]
      push_cast
      rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2, pow_succ]
      ring
    · by_cases hkeq : k + 1 = n
      · subst hkeq
        have hgt : ¬ (k + 1 + 1 ≤ k + 1) := by omega
        simp only [Nat.succ_ne_zero, ite_false, hgt, and_false, zero_mul, zero_add,
          Nat.one_le_iff_ne_zero, ne_eq, not_false_eq_true, le_refl, and_self, ite_true,
          Nat.add_sub_cancel, zero_sub]
        push_cast
        rw [div_mul_cancel₀ _ h2, pow_succ]
        ring
      · have hgt1 : ¬ (k + 1 + 1 ≤ n) := by omega
        have hgt2 : ¬ (k + 1 ≤ n) := by omega
        simp [hgt1, hgt2, hkeq]

private lemma derivative_expPoly (n : ℕ) :
    Polynomial.derivative (expPoly n) =
      expPoly n - Polynomial.C ((n.factorial : ℚ)⁻¹) * Polynomial.X ^ n := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_sub, coeff_expPoly, coeff_expPoly,
    Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < n
  · have hm1 : m + 1 ≤ n := hm
    have hm2 : m ≤ n := Nat.le_of_lt hm
    have hne : m ≠ n := Nat.ne_of_lt hm
    simp only [hm1, hm2, hne, ite_true, ite_false, sub_zero, Nat.factorial_succ, Nat.cast_mul,
      mul_inv]
    have hpos : (m + 1 : ℚ) ≠ 0 := by positivity
    push_cast
    rw [mul_comm (m + 1 : ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ hpos, mul_one]
  · by_cases hmeq : m = n
    · subst hmeq
      have hgt : ¬ (m + 1 ≤ m) := by omega
      simp [hgt]
    · have hgt1 : ¬ (m + 1 ≤ n) := by omega
      have hgt2 : ¬ (m ≤ n) := by omega
      simp [hgt1, hgt2, hmeq]

private lemma coeff_pow_eq_zero_of_coeff_zero_eq_zero {R : Type*} [CommRing R]
    {p : Polynomial R} (hp0 : p.coeff 0 = 0) :
    ∀ k m, m < k → (p ^ k).coeff m = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, m, h => by
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, hp0, mul_zero]
    · have hlt : x.1 < k := by omega
      rw [coeff_pow_eq_zero_of_coeff_zero_eq_zero hp0 k x.1 hlt, zero_mul]

private lemma coeff_one_add_X_mul_derivative {R : Type*} [CommRing R]
    (p : Polynomial R) (m : ℕ) :
    ((1 + Polynomial.X) * Polynomial.derivative p).coeff m =
      ((m + 1 : ℕ) : R) * p.coeff (m + 1) + (m : R) * p.coeff m := by
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative]
  cases m with
  | zero =>
    simp [mul_comm]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma expPoly_comp_logPoly_coeff (n : ℕ) :
    ∀ m ≤ n, ((expPoly n).comp (logPoly n)).coeff m =
      (1 + Polynomial.X : Polynomial ℚ).coeff m := by
  set Q := (expPoly n).comp (logPoly n)
  have hQ0 : Q.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, eval_zero_logPoly,
      eval_zero_expPoly]
  have hrec : ∀ m < n, ((m + 1 : ℕ) : ℚ) * Q.coeff (m + 1) + (m : ℚ) * Q.coeff m =
      Q.coeff m := fun m hm ↦ by
    have hderiv : (1 + Polynomial.X) * Polynomial.derivative Q =
        (Q - Polynomial.C ((n.factorial : ℚ)⁻¹) * (logPoly n) ^ n) *
          (1 - (-Polynomial.X) ^ n) := by
      have h1 : Polynomial.derivative Q =
          Polynomial.derivative (logPoly n) *
            (Polynomial.derivative (expPoly n)).comp (logPoly n) :=
        Polynomial.derivative_comp _ _
      rw [h1, derivative_expPoly, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_pow_comp, ← mul_assoc, derivative_logPoly_mul, mul_comm]
    rw [← coeff_one_add_X_mul_derivative Q m, hderiv]
    have hlog0 : (logPoly n).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_logPoly]
    have hmul1 : ((Q - Polynomial.C ((n.factorial : ℚ)⁻¹) * (logPoly n) ^ n) *
        (-Polynomial.X) ^ n).coeff m = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hx
      have hne : x.2 ≠ n := by omega
      rw [coeff_neg_X_pow, ite_eq_right hne, mul_zero]
    rw [mul_sub, mul_one, Polynomial.coeff_sub, hmul1, sub_zero, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero_eq_zero hlog0 n m hm, mul_zero,
      sub_zero]
  intro m hm
  induction m with
  | zero => simp [hQ0]
  | succ k ih =>
    have hlt : k < n := hm
    have hr := hrec k hlt
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero, hQ0] at hr
      rw [hr, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp
    | succ j =>
      have hj : Q.coeff (j + 1) = (1 + Polynomial.X : Polynomial ℚ).coeff (j + 1) :=
        ih (Nat.le_of_lt hlt)
      have hne : ((j + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      cases j with
      | zero =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
          Nat.one_ne_zero, ite_false, ite_true, zero_add] at hj
        simp only [Nat.zero_add, hj, Nat.cast_one, one_mul] at hr
        have h2 : Q.coeff 2 = 0 := by
          have : (2 : ℚ) * Q.coeff 2 = 0 := by
            have hr' : (2 : ℚ) * Q.coeff 2 + 1 = 1 := by norm_num at hr ⊢; exact hr
            linarith
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        rw [h2, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        simp
      | succ l =>
        have hlj : Q.coeff (l + 2) = 0 := by
          rw [hj, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
          simp
        rw [hlj, mul_zero, add_zero] at hr
        have hnext : Q.coeff (l + 2 + 1) = 0 := (mul_eq_zero.mp hr).resolve_left hne
        rw [hnext, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        simp

private lemma coeff_coeff_pow_T_add_S_add_ST (n : ℕ) :
    let T : Polynomial (Polynomial ℚ) := Polynomial.X
    let S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
    ∀ i j, i + j < n → (((T + S + S * T) ^ n).coeff i).coeff j = 0 := by
  dsimp only
  induction n with
  | zero => intro i j h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro i j hij
    set T : Polynomial (Polynomial ℚ) := Polynomial.X
    set S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
    set A : Polynomial (Polynomial ℚ) := (T + S + S * T) ^ n
    have hsplit : (T + S + S * T) ^ (n + 1) = A * T + A * S + A * S * T := by
      rw [pow_succ]; ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add]
    have hAT : ((A * T).coeff i).coeff j = 0 := by
      cases i with
      | zero => simp [T]
      | succ i' =>
        rw [Polynomial.coeff_mul_X]
        exact ih i' j (by omega)
    have hAS : ((A * S).coeff i).coeff j = 0 := by
      rw [Polynomial.coeff_mul_C]
      cases j with
      | zero => simp
      | succ j' =>
        rw [Polynomial.coeff_mul_X]
        exact ih i j' (by omega)
    have hAST : ((A * S * T).coeff i).coeff j = 0 := by
      cases i with
      | zero => simp [T]
      | succ i' =>
        rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        cases j with
        | zero => simp
        | succ j' =>
          rw [Polynomial.coeff_mul_X]
          exact ih i' j' (by omega)
    rw [hAT, hAS, hAST, add_zero, add_zero]

private lemma logPoly_add_mul_coeff (n : ℕ) :
    let L : Polynomial (Polynomial ℚ) := (logPoly n).map Polynomial.C
    let T : Polynomial (Polynomial ℚ) := Polynomial.X
    let S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
    let F : Polynomial (Polynomial ℚ) := L.comp (T + S + S * T) - L - Polynomial.C (logPoly n)
    ∀ i j, i + j ≤ n → (F.coeff i).coeff j = 0 := by
  dsimp only
  set L : Polynomial (Polynomial ℚ) := (logPoly n).map Polynomial.C
  set T : Polynomial (Polynomial ℚ) := Polynomial.X
  set S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  set F : Polynomial (Polynomial ℚ) := L.comp (T + S + S * T) - L - Polynomial.C (logPoly n)
  have hderivL : (1 + T) * Polynomial.derivative L = 1 - (-T) ^ n := by
    have hmap := congrArg (Polynomial.map Polynomial.C) (derivative_logPoly_mul n)
    simpa [L, T, Polynomial.derivative_map] using hmap
  have hderivF : (1 + T) * Polynomial.derivative F = (-T) ^ n - (-(T + S + S * T)) ^ n := by
    have h1 : Polynomial.derivative F =
        (1 + S) * (Polynomial.derivative L).comp (T + S + S * T) - Polynomial.derivative L := by
      have hZ : Polynomial.derivative (T + S + S * T) = 1 + S := by
        simp [T, S]
      simp only [F, Polynomial.derivative_sub, Polynomial.derivative_comp, hZ,
        Polynomial.derivative_C, sub_zero]
    have hprod : (1 + T) * (1 + S) = 1 + (T + S + S * T) := by ring
    have hcomp := congrArg (fun p ↦ p.comp (T + S + S * T)) hderivL
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.neg_comp, T, Polynomial.X_comp] at hcomp
    calc (1 + T) * Polynomial.derivative F
        = (1 + T) * ((1 + S) * (Polynomial.derivative L).comp (T + S + S * T)) -
            (1 + T) * Polynomial.derivative L := by rw [h1, mul_sub]
      _ = ((1 + T) * (1 + S)) * (Polynomial.derivative L).comp (T + S + S * T) -
            (1 + T) * Polynomial.derivative L := by ring
      _ = (1 - (-(T + S + S * T)) ^ n) - (1 - (-T) ^ n) := by rw [hprod, hcomp, hderivL]
      _ = (-T) ^ n - (-(T + S + S * T)) ^ n := by ring
  have hF0 : F.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hL_eval : ∀ q : Polynomial ℚ, L.eval q = (logPoly n).comp q := fun q ↦ by
      rw [Polynomial.eval_map, Polynomial.comp]
    simp only [F, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, T, S, mul_zero, zero_add,
      add_zero, hL_eval, Polynomial.comp_X]
    have hL0 : (logPoly n).comp 0 = 0 := by
      rw [← Polynomial.C_0, Polynomial.comp_C, eval_zero_logPoly, map_zero]
    rw [hL0, sub_zero, sub_self]
  intro i
  induction i with
  | zero =>
    intro j _
    rw [hF0, Polynomial.coeff_zero]
  | succ i ih =>
    intro j hij
    have hlt : i + j < n := by omega
    have hmul_nat : ∀ (k : ℕ) (q : Polynomial ℚ), (((k : Polynomial ℚ) * q).coeff j) =
        (k : ℚ) * q.coeff j := fun k q ↦ by
      rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
    have hrhs : ((((-T) ^ n - (-(T + S + S * T)) ^ n).coeff i).coeff j) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_neg_X_pow,
        ite_eq_right (by omega : i ≠ n), Polynomial.coeff_zero, zero_sub, neg_pow]
      have hneg1 : ((-1 : Polynomial (Polynomial ℚ)) ^ n) =
          Polynomial.C (Polynomial.C ((-1 : ℚ) ^ n)) := by simp
      rw [hneg1, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        coeff_coeff_pow_T_add_S_add_ST n i j hlt, mul_zero, neg_zero]
    have hih : (F.coeff i).coeff j = 0 := ih j (by omega)
    have hzero : ((i + 1 : ℕ) : ℚ) * (F.coeff (i + 1)).coeff j = 0 := by
      have hcast : ((i + 1 : ℕ) : Polynomial ℚ) * F.coeff (i + 1) +
          (i : Polynomial ℚ) * F.coeff i = ((-T) ^ n - (-(T + S + S * T)) ^ n).coeff i := by
        have := congrArg (fun p : Polynomial (Polynomial ℚ) ↦ p.coeff i) hderivF
        rwa [coeff_one_add_X_mul_derivative F i] at this
      have hcj := congrArg (fun q : Polynomial ℚ ↦ q.coeff j) hcast
      rw [Polynomial.coeff_add, hmul_nat, hmul_nat, hih, mul_zero, add_zero, hrhs] at hcj
      exact hcj
    exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

end PolyLogExp

/-! ### Section 2: Eulerian Idempotent on `FormalMZVZeroAlgebra` -/

section EulerianIdempotent

variable (hmul : IsInDMZero (iharaMul univLeftSeries univRightSeries))

private noncomputable def augProj : FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra :=
  LinearMap.id - formalMZVZeroWeightProj 0

private lemma augProj_of_weight_zero {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight 0) : augProj x = 0 := by
  change x - formalMZVZeroWeightProj 0 x = 0
  rw [formalMZVZeroWeightProj_of_mem_same hx, sub_self]

private lemma augProj_of_weight_pos {n : ℕ} (hn : n ≠ 0) {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight n) : augProj x = x := by
  change x - formalMZVZeroWeightProj 0 x = x
  rw [formalMZVZeroWeightProj_of_mem_ne hn hx, sub_zero]

private lemma augProj_mem_weight {n : ℕ} {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight n) : augProj x ∈ formalMZVZeroWeight n := by
  by_cases hn : n = 0
  · subst hn; rw [augProj_of_weight_zero hx]; exact Submodule.zero_mem _
  · rw [augProj_of_weight_pos hn hx]; exact hx

private noncomputable def augConvPow (k : ℕ) :
    FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra :=
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  ((WithConv.toConv augProj) ^ k).ofConv

private lemma augConvPow_zero (x : FormalMZVZeroAlgebra) :
    augConvPow hmul 0 x = algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  change (1 : WithConv (FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra)) x = _
  rw [LinearMap.convOne_apply]
  rfl

private lemma augConvPow_succ (k : ℕ) (x : FormalMZVZeroAlgebra) :
    augConvPow hmul (k + 1) x =
      (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
        TensorProduct.map (augConvPow hmul k) augProj) (goncharovComulOfClosed hmul x) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  change ((WithConv.toConv augProj) ^ k * WithConv.toConv augProj) x = _
  rw [LinearMap.convMul_apply]
  rfl

private lemma augConvPow_succ' (k : ℕ) (x : FormalMZVZeroAlgebra) :
    augConvPow hmul (k + 1) x =
      (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
        TensorProduct.map augProj (augConvPow hmul k)) (goncharovComulOfClosed hmul x) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  change ((WithConv.toConv augProj) ^ (k + 1)) x = _
  rw [pow_succ', LinearMap.convMul_apply]
  rfl

private lemma augConvPow_add (i j : ℕ) (x : FormalMZVZeroAlgebra) :
    augConvPow hmul (i + j) x =
      (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
        TensorProduct.map (augConvPow hmul i) (augConvPow hmul j))
        (goncharovComulOfClosed hmul x) := by
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  change ((WithConv.toConv augProj) ^ (i + j)) x = _
  rw [pow_add, LinearMap.convMul_apply]
  rfl

private lemma augConvPow_mem_weight (k : ℕ) :
    ∀ {m : ℕ} {x : FormalMZVZeroAlgebra},
      x ∈ formalMZVZeroWeight m → augConvPow hmul k x ∈ formalMZVZeroWeight m := by
  induction k with
  | zero =>
    intro m x hx
    rw [augConvPow_zero]
    by_cases hm : m = 0
    · subst hm
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ SetLike.GradedOne.one_mem
    · rw [goncharovCounit_eq_zero_of_mem_weight_pos hm hx, map_zero]
      exact Submodule.zero_mem _
  | succ k ih =>
    intro m x hx
    rw [augConvPow_succ]
    have hle : formalMZVZeroTensorWeight m ≤
        (formalMZVZeroWeight m).comap (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map (augConvPow hmul k) augProj) := by
      rw [formalMZVZeroTensorWeight_le_iff]
      intro p hp a ha b hb
      change augConvPow hmul k a * augProj b ∈ formalMZVZeroWeight m
      have hmul_mem := SetLike.mul_mem_graded (ih ha) (augProj_mem_weight hb)
      rwa [Finset.mem_antidiagonal.mp hp] at hmul_mem
    exact hle (goncharovComulOfClosed_mem_tensorWeight hmul hx)

private lemma augConvPow_eq_zero_of_lt :
    ∀ k m {x : FormalMZVZeroAlgebra},
      m < k → x ∈ formalMZVZeroWeight m → augConvPow hmul k x = 0 := by
  intro k
  induction k with
  | zero => intro m _ h _; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro m x hm hx
    rw [augConvPow_succ]
    have hsplit : goncharovComulOfClosed hmul x =
        x ⊗ₜ[ℚ] 1 + (goncharovComulOfClosed hmul x - x ⊗ₜ[ℚ] 1) := by abel
    rw [hsplit, map_add]
    have h1 : (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
        TensorProduct.map (augConvPow hmul k) augProj) (x ⊗ₜ[ℚ] 1) = 0 := by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
      rw [augProj_of_weight_zero SetLike.GradedOne.one_mem, mul_zero]
    have h2 : (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
        TensorProduct.map (augConvPow hmul k) augProj)
        (goncharovComulOfClosed hmul x - x ⊗ₜ[ℚ] 1) = 0 := by
      have hker : Submodule.map₂ (TensorProduct.mk ℚ _ _) (formalMZVZeroWeightLt m) ⊤ ≤
          LinearMap.ker (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
            TensorProduct.map (augConvPow hmul k) augProj) := by
        rw [Submodule.map₂_le]
        intro a ha b _
        change augConvPow hmul k a * augProj b = 0
        have ha0 : augConvPow hmul k a = 0 := by
          have hle : formalMZVZeroWeightLt m ≤ LinearMap.ker (augConvPow hmul k) := by
            rw [formalMZVZeroWeightLt_le_iff]
            intro j hj z hz
            exact ih j (by omega) hz
          exact hle ha
        rw [ha0, zero_mul]
      exact hker (goncharovComulOfClosed_sub_tmul_one_mem hmul hx)
    rw [h1, h2, add_zero]

private noncomputable def evalPairL (P : Polynomial (Polynomial ℚ)) :
    FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra :=
  P.sum fun i q ↦ q.sum fun j c ↦
    c • (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
      TensorProduct.map (augConvPow hmul i) (augConvPow hmul j))

private lemma evalPairL_tmul (P : Polynomial (Polynomial ℚ)) (a b : FormalMZVZeroAlgebra) :
    evalPairL hmul P (a ⊗ₜ[ℚ] b) =
      P.sum fun i q ↦ q.sum fun j c ↦ c • (augConvPow hmul i a * augConvPow hmul j b) := by
  simp only [evalPairL, Polynomial.sum, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]

private lemma evalPairL_add (P Q : Polynomial (Polynomial ℚ)) :
    evalPairL hmul (P + Q) = evalPairL hmul P + evalPairL hmul Q := by
  refine TensorProduct.ext' fun a b ↦ ?_
  simp only [evalPairL_tmul, LinearMap.add_apply]
  have hinner : ∀ (i : ℕ) (q₁ q₂ : Polynomial ℚ),
      ((q₁ + q₂).sum fun j c ↦ c • (augConvPow hmul i a * augConvPow hmul j b)) =
        (q₁.sum fun j c ↦ c • (augConvPow hmul i a * augConvPow hmul j b)) +
        (q₂.sum fun j c ↦ c • (augConvPow hmul i a * augConvPow hmul j b)) := by
    intro i q₁ q₂
    simp only [Polynomial.sum_def]
    classical
    have h0 : ∑ j ∈ (q₁ + q₂).support,
        (q₁ + q₂).coeff j • (augConvPow hmul i a * augConvPow hmul j b) =
        ∑ j ∈ q₁.support ∪ q₂.support,
        (q₁ + q₂).coeff j • (augConvPow hmul i a * augConvPow hmul j b) :=
      Finset.sum_subset Polynomial.support_add fun j _ hj ↦ by
        rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
    have h1 : ∑ j ∈ q₁.support,
        q₁.coeff j • (augConvPow hmul i a * augConvPow hmul j b) =
        ∑ j ∈ q₁.support ∪ q₂.support,
        q₁.coeff j • (augConvPow hmul i a * augConvPow hmul j b) :=
      Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
        rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
    have h2 : ∑ j ∈ q₂.support,
        q₂.coeff j • (augConvPow hmul i a * augConvPow hmul j b) =
        ∑ j ∈ q₁.support ∪ q₂.support,
        q₂.coeff j • (augConvPow hmul i a * augConvPow hmul j b) :=
      Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
        rw [Polynomial.notMem_support_iff.mp hj, zero_smul]
    rw [h0, h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_add, add_smul]
  simp only [Polynomial.sum_def]
  classical
  have h0 : ∑ i ∈ (P + Q).support,
      ∑ j ∈ ((P + Q).coeff i).support,
        ((P + Q).coeff i).coeff j • (augConvPow hmul i a * augConvPow hmul j b) =
      ∑ i ∈ P.support ∪ Q.support,
      ∑ j ∈ ((P + Q).coeff i).support,
        ((P + Q).coeff i).coeff j • (augConvPow hmul i a * augConvPow hmul j b) :=
    Finset.sum_subset Polynomial.support_add fun i _ hi ↦ by
      rw [Polynomial.notMem_support_iff.mp hi]; simp
  have h1 : ∑ i ∈ P.support,
      ∑ j ∈ (P.coeff i).support,
        (P.coeff i).coeff j • (augConvPow hmul i a * augConvPow hmul j b) =
      ∑ i ∈ P.support ∪ Q.support,
      ∑ j ∈ (P.coeff i).support,
        (P.coeff i).coeff j • (augConvPow hmul i a * augConvPow hmul j b) :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      rw [Polynomial.notMem_support_iff.mp hi]; simp
  have h2 : ∑ i ∈ Q.support,
      ∑ j ∈ (Q.coeff i).support,
        (Q.coeff i).coeff j • (augConvPow hmul i a * augConvPow hmul j b) =
      ∑ i ∈ P.support ∪ Q.support,
      ∑ j ∈ (Q.coeff i).support,
        (Q.coeff i).coeff j • (augConvPow hmul i a * augConvPow hmul j b) :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
      rw [Polynomial.notMem_support_iff.mp hi]; simp
  rw [h0, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_add]
  simpa [Polynomial.sum_def] using hinner i (P.coeff i) (Q.coeff i)

private lemma evalPairL_sub (P Q : Polynomial (Polynomial ℚ)) :
    evalPairL hmul (P - Q) = evalPairL hmul P - evalPairL hmul Q := by
  have h := evalPairL_add hmul (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma evalPairL_C_monomial (i j : ℕ) (c : ℚ) (a b : FormalMZVZeroAlgebra) :
    evalPairL hmul (Polynomial.monomial i (Polynomial.monomial j c)) (a ⊗ₜ[ℚ] b) =
      c • (augConvPow hmul i a * augConvPow hmul j b) := by
  by_cases hc : c = 0
  · subst hc
    simp [evalPairL_tmul, Polynomial.sum_def]
  · have hne : Polynomial.monomial j c ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℚ ↦ p.coeff j) h0
      simp [hc] at this
    simp [evalPairL_tmul, Polynomial.sum_def, Polynomial.support_monomial, hc, hne]

private lemma evalPairL_mul_apply (P Q : Polynomial (Polynomial ℚ)) (a b : FormalMZVZeroAlgebra) :
    evalPairL hmul (P * Q) (a ⊗ₜ[ℚ] b) =
      (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
        TensorProduct.map (evalPairL hmul P) (evalPairL hmul Q))
        ((TensorProduct.tensorTensorTensorComm ℚ _ _ _ _)
          (goncharovComulOfClosed hmul a ⊗ₜ[ℚ] goncharovComulOfClosed hmul b)) := by
  have hmon : ∀ (i₁ j₁ i₂ j₂ : ℕ) (c₁ c₂ : ℚ),
      evalPairL hmul
          (Polynomial.monomial i₁ (Polynomial.monomial j₁ c₁) *
            Polynomial.monomial i₂ (Polynomial.monomial j₂ c₂)) (a ⊗ₜ[ℚ] b) =
        (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map
            (evalPairL hmul (Polynomial.monomial i₁ (Polynomial.monomial j₁ c₁)))
            (evalPairL hmul (Polynomial.monomial i₂ (Polynomial.monomial j₂ c₂))))
          ((TensorProduct.tensorTensorTensorComm ℚ _ _ _ _)
            (goncharovComulOfClosed hmul a ⊗ₜ[ℚ] goncharovComulOfClosed hmul b)) := by
    intro i₁ j₁ i₂ j₂ c₁ c₂
    rw [Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, evalPairL_C_monomial]
    have hfac : (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map
            (evalPairL hmul (Polynomial.monomial i₁ (Polynomial.monomial j₁ c₁)))
            (evalPairL hmul (Polynomial.monomial i₂ (Polynomial.monomial j₂ c₂)))) ∘ₗ
          (TensorProduct.tensorTensorTensorComm ℚ _ _ _ _).toLinearMap =
        (c₁ * c₂) • ((LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map
            (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
              TensorProduct.map (augConvPow hmul i₁) (augConvPow hmul i₂))
            (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
              TensorProduct.map (augConvPow hmul j₁) (augConvPow hmul j₂)))) := by
      refine TensorProduct.ext' fun x y ↦ ?_
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ => simp only [TensorProduct.add_tmul, map_add, hx₁, hx₂]
      | tmul a₁ a₂ =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add, hy₁, hy₂]
        | tmul b₁ b₂ =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            LinearMap.mul'_apply, evalPairL_C_monomial, LinearMap.smul_apply, smul_mul_smul_comm]
          congr 1
          ring
    have hcalc := LinearMap.congr_fun hfac
      (goncharovComulOfClosed hmul a ⊗ₜ[ℚ] goncharovComulOfClosed hmul b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply] at hcalc
    rw [LinearMap.comp_apply, hcalc]
    simp only [← LinearMap.comp_apply, ← augConvPow_add]
  have hP : ∀ (Q' : Polynomial (Polynomial ℚ)),
      (∀ (i₁ j₁ : ℕ) (c₁ : ℚ),
        evalPairL hmul (Polynomial.monomial i₁ (Polynomial.monomial j₁ c₁) * Q') (a ⊗ₜ[ℚ] b) =
        (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map
            (evalPairL hmul (Polynomial.monomial i₁ (Polynomial.monomial j₁ c₁)))
            (evalPairL hmul Q'))
          ((TensorProduct.tensorTensorTensorComm ℚ _ _ _ _)
            (goncharovComulOfClosed hmul a ⊗ₜ[ℚ] goncharovComulOfClosed hmul b))) →
      evalPairL hmul (P * Q') (a ⊗ₜ[ℚ] b) =
        (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map (evalPairL hmul P) (evalPairL hmul Q'))
          ((TensorProduct.tensorTensorTensorComm ℚ _ _ _ _)
            (goncharovComulOfClosed hmul a ⊗ₜ[ℚ] goncharovComulOfClosed hmul b)) := by
    intro Q' hbase
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, evalPairL_add, evalPairL_add, LinearMap.add_apply, hp₁, hp₂,
        TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.add_apply]
    | monomial i₁ q₁ =>
      induction q₁ using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ =>
        rw [map_add (Polynomial.monomial i₁), add_mul, evalPairL_add, evalPairL_add,
          LinearMap.add_apply, hr₁, hr₂, TensorProduct.map_add_left, LinearMap.comp_add,
          LinearMap.add_apply]
      | monomial j₁ c₁ => exact hbase i₁ j₁ c₁
  refine hP Q fun i₁ j₁ c₁ ↦ ?_
  induction Q using Polynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ =>
    rw [mul_add, evalPairL_add, evalPairL_add, LinearMap.add_apply, hq₁, hq₂,
      TensorProduct.map_add_right, LinearMap.comp_add, LinearMap.add_apply]
  | monomial i₂ r₂ =>
    induction r₂ using Polynomial.induction_on' with
    | add s₁ s₂ hs₁ hs₂ =>
      rw [map_add (Polynomial.monomial i₂), mul_add, evalPairL_add, evalPairL_add,
        LinearMap.add_apply, hs₁, hs₂, TensorProduct.map_add_right, LinearMap.comp_add,
        LinearMap.add_apply]
    | monomial j₂ c₂ => exact hmon i₁ j₁ i₂ j₂ c₁ c₂

private lemma augConvPow_mul_eq_evalPairL (k : ℕ) (a b : FormalMZVZeroAlgebra) :
    let T : Polynomial (Polynomial ℚ) := Polynomial.X
    let S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
    augConvPow hmul k (a * b) = evalPairL hmul ((T + S + S * T) ^ k) (a ⊗ₜ[ℚ] b) := by
  dsimp only
  set T : Polynomial (Polynomial ℚ) := Polynomial.X
  set S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  have h1 : ∀ x y : FormalMZVZeroAlgebra,
      augProj (x * y) = evalPairL hmul (T + S + S * T) (x ⊗ₜ[ℚ] y) := fun x y ↦ by
    have hT : T = Polynomial.monomial 1 (Polynomial.monomial 0 (1 : ℚ)) := by
      simp [T, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hS : S = Polynomial.monomial 0 (Polynomial.monomial 1 (1 : ℚ)) := by
      simp [S, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hST : S * T = Polynomial.monomial 1 (Polynomial.monomial 1 (1 : ℚ)) := by
      rw [hS, hT, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]; simp
    rw [evalPairL_add, evalPairL_add, LinearMap.add_apply, LinearMap.add_apply,
      hST, hT, hS, evalPairL_C_monomial, evalPairL_C_monomial, evalPairL_C_monomial,
      one_smul, one_smul, one_smul]
    have hpow1 : ∀ z, augConvPow hmul 1 z = augProj z := fun z ↦ by
      let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
      change (WithConv.toConv augProj ^ 1) z = augProj z
      rw [pow_one]
    rw [hpow1, hpow1, augConvPow_zero, augConvPow_zero]
    change (x * y) - formalMZVZeroWeightProj 0 (x * y) =
      (x - formalMZVZeroWeightProj 0 x) * algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit y) +
      algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) * (y - formalMZVZeroWeightProj 0 y) +
      (x - formalMZVZeroWeightProj 0 x) * (y - formalMZVZeroWeightProj 0 y)
    rw [formalMZVZeroWeightProj_zero, formalMZVZeroWeightProj_zero, formalMZVZeroWeightProj_zero,
      map_mul, map_mul]
    ring
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, augConvPow_zero, map_mul, map_mul]
    have h1p : (1 : Polynomial (Polynomial ℚ)) =
        Polynomial.monomial 0 (Polynomial.monomial 0 (1 : ℚ)) := by simp
    rw [h1p, evalPairL_C_monomial, one_smul, augConvPow_zero, augConvPow_zero]
  | succ k ih =>
    rw [augConvPow_succ', map_mul, pow_succ', evalPairL_mul_apply]
    have hcomm : ∀ (z₁ z₂ : FormalMZVZeroAlgebra ⊗[ℚ] FormalMZVZeroAlgebra),
        (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map augProj (augConvPow hmul k)) (z₁ * z₂) =
        (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
          TensorProduct.map (evalPairL hmul (T + S + S * T))
            (evalPairL hmul ((T + S + S * T) ^ k)))
          ((TensorProduct.tensorTensorTensorComm ℚ _ _ _ _) (z₁ ⊗ₜ[ℚ] z₂)) := by
      intro z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | add u₁ u₂ hu₁ hu₂ =>
        rw [add_mul, map_add, TensorProduct.add_tmul, map_add, map_add, hu₁, hu₂]
      | tmul x₁ x₂ =>
        induction z₂ using TensorProduct.inductionOn with
        | add v₁ v₂ hv₁ hv₂ =>
          rw [mul_add, map_add, TensorProduct.tmul_add, map_add, map_add, hv₁, hv₂]
        | tmul y₁ y₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
            TensorProduct.map_tmul, LinearMap.mul'_apply,
            TensorProduct.tensorTensorTensorComm_tmul, h1, ih]
    exact hcomm (goncharovComulOfClosed hmul a) (goncharovComulOfClosed hmul b)

private noncomputable def eulerianTrunc (n : ℕ) :
    FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra :=
  ∑ k ∈ Finset.Icc 1 n, (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) • augConvPow hmul k

private lemma eulerianTrunc_mem_weight (n m : ℕ) {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight m) :
    eulerianTrunc hmul n x ∈ formalMZVZeroWeight m := by
  simp only [eulerianTrunc, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (augConvPow_mem_weight hmul k hx)

private lemma eulerianTrunc_eq_of_le {m n₁ n₂ : ℕ} (h1 : m ≤ n₁) (h2 : m ≤ n₂)
    {x : FormalMZVZeroAlgebra} (hx : x ∈ formalMZVZeroWeight m) :
    eulerianTrunc hmul n₁ x = eulerianTrunc hmul n₂ x := by
  have hEq : ∀ n, m ≤ n → eulerianTrunc hmul n x = eulerianTrunc hmul m x := fun n hmn ↦ by
    simp only [eulerianTrunc, LinearMap.sum_apply, LinearMap.smul_apply]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun k hk hnot ↦ ?_
    have hgt : m < k := by
      have hk1 := (Finset.mem_Icc.mp hk).1
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_not_lt hle⟩)
    rw [augConvPow_eq_zero_of_lt hmul k m hgt hx, smul_zero]
  rw [hEq n₁ h1, hEq n₂ h2]

/-- The first Eulerian idempotent $e_1 = \log^*(\mathrm{id})$ on `FormalMZVZeroAlgebra`. -/
noncomputable def eulerianIdemp :
    FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra :=
  (DirectSum.toModule ℚ ℕ FormalMZVZeroAlgebra fun m ↦
    (eulerianTrunc hmul m).comp (formalMZVZeroWeight m).subtype).comp
      (DirectSum.decomposeLinearEquiv formalMZVZeroWeight).toLinearMap

private lemma eulerianIdemp_eq_trunc {m n : ℕ} (hmn : m ≤ n) {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight m) :
    eulerianIdemp hmul x = eulerianTrunc hmul n x := by
  have hdecomp : DirectSum.decomposeLinearEquiv formalMZVZeroWeight x =
      DirectSum.lof ℚ ℕ (fun k ↦ ↥(formalMZVZeroWeight k)) m ⟨x, hx⟩ := by
    change DirectSum.decompose formalMZVZeroWeight x = DirectSum.of _ m ⟨x, hx⟩
    exact DirectSum.decompose_of_mem formalMZVZeroWeight hx
  rw [eulerianIdemp, LinearMap.comp_apply, LinearEquiv.coe_coe, hdecomp,
    DirectSum.toModule_lof (R := ℚ) (M := fun k ↦ ↥(formalMZVZeroWeight k))]
  exact eulerianTrunc_eq_of_le hmul le_rfl hmn hx

/-- `eulerianIdemp` preserves each weight piece `formalMZVZeroWeight m`. -/
theorem eulerianIdemp_mem_weight {m : ℕ} {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight m) :
    eulerianIdemp hmul x ∈ formalMZVZeroWeight m := by
  rw [eulerianIdemp_eq_trunc hmul le_rfl hx]
  exact eulerianTrunc_mem_weight hmul m m hx

/-- `eulerianIdemp` is a derivation at `goncharovCounit`. -/
theorem eulerianIdemp_mul (a b : FormalMZVZeroAlgebra) :
    eulerianIdemp hmul (a * b) =
      eulerianIdemp hmul a * algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit b) +
        algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit a) * eulerianIdemp hmul b := by
  have hhom : ∀ {p q : ℕ} {x y : FormalMZVZeroAlgebra},
      x ∈ formalMZVZeroWeight p → y ∈ formalMZVZeroWeight q →
      eulerianIdemp hmul (x * y) =
        eulerianIdemp hmul x * algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit y) +
          algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) * eulerianIdemp hmul y := by
    intro p q x y hx hy
    set n := p + q
    have hxy : x * y ∈ formalMZVZeroWeight n := SetLike.mul_mem_graded hx hy
    rw [eulerianIdemp_eq_trunc hmul le_rfl hxy,
      eulerianIdemp_eq_trunc hmul (Nat.le_add_right p q) hx,
      eulerianIdemp_eq_trunc hmul (Nat.le_add_left q p) hy]
    set L : Polynomial (Polynomial ℚ) := (logPoly n).map Polynomial.C
    set T : Polynomial (Polynomial ℚ) := Polynomial.X
    set S : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
    set F : Polynomial (Polynomial ℚ) := L.comp (T + S + S * T) - L - Polynomial.C (logPoly n)
    have hsum_eval : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (Polynomial ℚ)),
        evalPairL hmul (∑ k ∈ s, f k) (x ⊗ₜ[ℚ] y) =
          ∑ k ∈ s, evalPairL hmul (f k) (x ⊗ₜ[ℚ] y) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [evalPairL_tmul]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, evalPairL_add, LinearMap.add_apply, ih]
    have hC_smul : ∀ (c : ℚ) (P : Polynomial (Polynomial ℚ)),
        evalPairL hmul (Polynomial.C (Polynomial.C c) * P) (x ⊗ₜ[ℚ] y) =
          c • evalPairL hmul P (x ⊗ₜ[ℚ] y) := fun c P ↦ by
      rw [evalPairL_tmul, evalPairL_tmul]
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [mul_add, ← evalPairL_tmul, ← evalPairL_tmul, evalPairL_add, evalPairL_add,
          LinearMap.add_apply, LinearMap.add_apply, smul_add, evalPairL_tmul, evalPairL_tmul,
          hp₁, hp₂, ← evalPairL_tmul, ← evalPairL_tmul]
      | monomial i q =>
        induction q using Polynomial.induction_on' with
        | add r₁ r₂ hr₁ hr₂ =>
          rw [map_add (Polynomial.monomial i), mul_add, ← evalPairL_tmul, ← evalPairL_tmul,
            evalPairL_add, evalPairL_add, LinearMap.add_apply, LinearMap.add_apply, smul_add,
            evalPairL_tmul, evalPairL_tmul, hr₁, hr₂, ← evalPairL_tmul, ← evalPairL_tmul]
        | monomial j d =>
          have hCC : Polynomial.C (Polynomial.C c) =
              Polynomial.monomial 0 (Polynomial.monomial 0 c) := by simp
          rw [hCC, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, zero_add,
            zero_add, ← evalPairL_tmul, ← evalPairL_tmul, evalPairL_C_monomial,
            evalPairL_C_monomial, mul_smul]
    have hLcomp : evalPairL hmul (L.comp (T + S + S * T)) (x ⊗ₜ[ℚ] y) =
        eulerianTrunc hmul n (x * y) := by
      have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (Polynomial ℚ)),
          (∑ k ∈ s, f k).comp (T + S + S * T) = ∑ k ∈ s, (f k).comp (T + S + S * T) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]
      have hLdef : L.comp (T + S + S * T) =
          ∑ k ∈ Finset.Icc 1 n,
            Polynomial.C (Polynomial.C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ))) *
              (T + S + S * T) ^ k := by
        simp only [L, logPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X]
        rw [hsum_comp]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      rw [hLdef, hsum_eval]
      simp only [eulerianTrunc, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hC_smul, augConvPow_mul_eq_evalPairL]
    have hLself : evalPairL hmul L (x ⊗ₜ[ℚ] y) =
        eulerianTrunc hmul n x * algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit y) := by
      have hLdef : L = ∑ k ∈ Finset.Icc 1 n,
          Polynomial.monomial k (Polynomial.monomial 0 (((-1 : ℚ) ^ (k - 1)) / (k : ℚ))) := by
        simp only [L, logPoly, Polynomial.map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_zero_left]
      rw [hLdef, hsum_eval]
      simp only [eulerianTrunc, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evalPairL_C_monomial, augConvPow_zero, smul_mul_assoc]
    have hCL : evalPairL hmul (Polynomial.C (logPoly n)) (x ⊗ₜ[ℚ] y) =
        algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) * eulerianTrunc hmul n y := by
      have hCLdef : Polynomial.C (logPoly n) = ∑ k ∈ Finset.Icc 1 n,
          Polynomial.monomial 0 (Polynomial.monomial k (((-1 : ℚ) ^ (k - 1)) / (k : ℚ))) := by
        simp only [logPoly, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_zero_left]
      rw [hCLdef, hsum_eval]
      simp only [eulerianTrunc, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evalPairL_C_monomial, augConvPow_zero, mul_smul_comm]
    have hFzero : evalPairL hmul F (x ⊗ₜ[ℚ] y) = 0 := by
      rw [evalPairL_tmul, Polynomial.sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i + j ≤ n
      · rw [logPoly_add_mul_coeff n i j hij, zero_smul]
      · have hgt : p < i ∨ q < j := by omega
        rcases hgt with hpi | hqj
        · rw [augConvPow_eq_zero_of_lt hmul i p hpi hx, zero_mul, smul_zero]
        · rw [augConvPow_eq_zero_of_lt hmul j q hqj hy, mul_zero, smul_zero]
    have hsub : eulerianTrunc hmul n (x * y) -
        eulerianTrunc hmul n x * algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit y) -
        algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) * eulerianTrunc hmul n y = 0 := by
      rw [← hLcomp, ← hLself, ← hCL, ← LinearMap.sub_apply, ← evalPairL_sub, ← LinearMap.sub_apply,
        ← evalPairL_sub]
      exact hFzero
    exact sub_eq_zero.mp (by rw [sub_sub] at hsub; exact hsub)
  have hb_step : ∀ {p : ℕ} {x : FormalMZVZeroAlgebra}, x ∈ formalMZVZeroWeight p →
      eulerianIdemp hmul (x * b) =
        eulerianIdemp hmul x * algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit b) +
          algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) * eulerianIdemp hmul b := by
    intro p x hx
    have hle : (⊤ : Submodule ℚ FormalMZVZeroAlgebra) ≤
        LinearMap.eqLocus
          ((eulerianIdemp hmul).comp (LinearMap.mulLeft ℚ x))
          ((LinearMap.mulLeft ℚ (eulerianIdemp hmul x)).comp
              ((Algebra.linearMap ℚ FormalMZVZeroAlgebra).comp goncharovCounit.toLinearMap) +
            (LinearMap.mulLeft ℚ (algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x))).comp
              (eulerianIdemp hmul)) := by
      rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top formalMZVZeroWeight).mp
        (DirectSum.Decomposition.isInternal formalMZVZeroWeight)).2, iSup_le_iff]
      intro q y hy
      exact hhom hx hy
    exact hle Submodule.mem_top
  have ha_step : (⊤ : Submodule ℚ FormalMZVZeroAlgebra) ≤
      LinearMap.eqLocus
        ((eulerianIdemp hmul).comp (LinearMap.mulRight ℚ b))
        ((LinearMap.mulRight ℚ (algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit b))).comp
            (eulerianIdemp hmul) +
          (LinearMap.mulRight ℚ (eulerianIdemp hmul b)).comp
            ((Algebra.linearMap ℚ FormalMZVZeroAlgebra).comp goncharovCounit.toLinearMap)) := by
    rw [← ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top formalMZVZeroWeight).mp
      (DirectSum.Decomposition.isInternal formalMZVZeroWeight)).2, iSup_le_iff]
    intro p x hx
    exact hb_step hx
  exact ha_step Submodule.mem_top

private lemma convPow_eulerianIdemp_eq_trunc (n k : ℕ) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    ∀ {m : ℕ} {x : FormalMZVZeroAlgebra}, m ≤ n → x ∈ formalMZVZeroWeight m →
      (((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv x =
        ((WithConv.toConv (eulerianTrunc hmul n)) ^ k).ofConv x) ∧
      ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv x ∈ formalMZVZeroWeight m := by
  dsimp only
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  induction k with
  | zero =>
    intro m x _ hx
    refine ⟨rfl, ?_⟩
    change augConvPow hmul 0 x ∈ formalMZVZeroWeight m
    exact augConvPow_mem_weight hmul 0 hx
  | succ k ih =>
    intro m x hmn hx
    have hstep : ∀ (f g : FormalMZVZeroAlgebra →ₗ[ℚ] FormalMZVZeroAlgebra),
        ((WithConv.toConv f * WithConv.toConv g).ofConv x) =
          (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ TensorProduct.map f g)
            (goncharovComulOfClosed hmul x) := fun f g ↦ by
      change (WithConv.toConv f * WithConv.toConv g) x = _
      rw [LinearMap.convMul_apply]; rfl
    rw [pow_succ, pow_succ, hstep, hstep]
    constructor
    · have hle : formalMZVZeroTensorWeight m ≤
          LinearMap.eqLocus
            (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
              TensorProduct.map ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv
                (eulerianIdemp hmul))
            (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
              TensorProduct.map ((WithConv.toConv (eulerianTrunc hmul n)) ^ k).ofConv
                (eulerianTrunc hmul n)) := by
        rw [formalMZVZeroTensorWeight_le_iff]
        intro p hp a ha b hb
        have hp_eq := Finset.mem_antidiagonal.mp hp
        change ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv a * eulerianIdemp hmul b =
          ((WithConv.toConv (eulerianTrunc hmul n)) ^ k).ofConv a * eulerianTrunc hmul n b
        rw [(ih (by omega) ha).1, eulerianIdemp_eq_trunc hmul (n := n) (by omega) hb]
      exact hle (goncharovComulOfClosed_mem_tensorWeight hmul hx)
    · have hle : formalMZVZeroTensorWeight m ≤
          (formalMZVZeroWeight m).comap
            (LinearMap.mul' ℚ FormalMZVZeroAlgebra ∘ₗ
              TensorProduct.map ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv
                (eulerianIdemp hmul)) := by
        rw [formalMZVZeroTensorWeight_le_iff]
        intro p hp a ha b hb
        have hp_eq := Finset.mem_antidiagonal.mp hp
        change ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv a * eulerianIdemp hmul b ∈
          formalMZVZeroWeight m
        have hmem := SetLike.mul_mem_graded (ih (by omega) ha).2 (eulerianIdemp_mem_weight hmul hb)
        rwa [hp_eq] at hmem
      exact hle (goncharovComulOfClosed_mem_tensorWeight hmul hx)

/-- Convolution exponential of `eulerianIdemp` recovers the identity on weights $\le n$. -/
theorem exp_eulerianIdemp_eq_id {n m : ℕ} (hmn : m ≤ n) {x : FormalMZVZeroAlgebra}
    (hx : x ∈ formalMZVZeroWeight m) :
    let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
    ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℚ)⁻¹) • ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv x = x := by
  dsimp only
  let _ : Coalgebra ℚ FormalMZVZeroAlgebra := goncharovCoalgebraOfClosed hmul
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℚ)⁻¹) • ((WithConv.toConv (eulerianIdemp hmul)) ^ k).ofConv x =
      (Polynomial.aeval (WithConv.toConv augProj) ((expPoly n).comp (logPoly n))).ofConv x := by
    have htrunc : WithConv.toConv (eulerianTrunc hmul n) =
        Polynomial.aeval (WithConv.toConv augProj) (logPoly n) := by
      apply WithConv.ofConv_injective
      simp only [eulerianTrunc, logPoly, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        map_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        WithConv.ofConv_sum, WithConv.ofConv_smul]
      rfl
    rw [Polynomial.aeval_comp, ← htrunc]
    have hexp : Polynomial.aeval (WithConv.toConv (eulerianTrunc hmul n)) (expPoly n) =
        ∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℚ)⁻¹) • (WithConv.toConv (eulerianTrunc hmul n)) ^ k := by
      simp only [expPoly, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hexp]
    simp only [WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(convPow_eulerianIdemp_eq_trunc hmul n k hmn hx).1]
  rw [hsum, Polynomial.aeval_eq_sum_range, WithConv.ofConv_sum, LinearMap.sum_apply]
  have hterm : ∀ k ∈ Finset.range (((expPoly n).comp (logPoly n)).natDegree + 1),
      (WithConv.ofConv (((expPoly n).comp (logPoly n)).coeff k •
        WithConv.toConv augProj ^ k)) x =
      ((1 + Polynomial.X : Polynomial ℚ).coeff k) • augConvPow hmul k x := fun k _ ↦ by
    change (((expPoly n).comp (logPoly n)).coeff k) • augConvPow hmul k x = _
    by_cases hkn : k ≤ n
    · rw [expPoly_comp_logPoly_coeff n k hkn]
    · have hgt : m < k := by omega
      rw [augConvPow_eq_zero_of_lt hmul k m hgt hx, smul_zero, smul_zero]
  rw [Finset.sum_congr rfl hterm]
  have h1X_0 : (1 + Polynomial.X : Polynomial ℚ).coeff 0 = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; simp
  have h1X_1 : (1 + Polynomial.X : Polynomial ℚ).coeff 1 = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]; simp
  have hdeg : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1),
      ((1 + Polynomial.X : Polynomial ℚ).coeff k) • augConvPow hmul k x) =
      if N = 0 then augConvPow hmul 0 x else augConvPow hmul 0 x + augConvPow hmul 1 x := fun N ↦ by
    cases N with
    | zero => simp
    | succ N =>
      rw [ite_eq_right (Nat.succ_ne_zero N)]
      rw [Finset.sum_eq_add 0 1 (by norm_num)]
      · rw [h1X_0, h1X_1, one_smul, one_smul]
      · intro k _ ⟨hk0, hk1⟩
        have h0 : (1 + Polynomial.X : Polynomial ℚ).coeff k = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
            ite_eq_right hk0, ite_eq_right (Ne.symm hk1), add_zero]
        rw [h0, zero_smul]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  rw [hdeg]
  have h01 : augConvPow hmul 0 x + augConvPow hmul 1 x = x := by
    have hpow1 : augConvPow hmul 1 x = augProj x := by
      change (WithConv.toConv augProj ^ 1) x = augProj x
      rw [pow_one]
    rw [augConvPow_zero, hpow1]
    change algebraMap ℚ FormalMZVZeroAlgebra (goncharovCounit x) +
      (x - formalMZVZeroWeightProj 0 x) = x
    rw [formalMZVZeroWeightProj_zero]
    abel
  split_ifs with hN
  · by_cases hm0 : m = 0
    · subst hm0
      rw [augConvPow_zero, ← formalMZVZeroWeightProj_zero, formalMZVZeroWeightProj_of_mem_same hx]
    · have hpos : 1 ≤ ((expPoly n).comp (logPoly n)).natDegree := by
        have hcoeff1 : ((expPoly n).comp (logPoly n)).coeff 1 = 1 := by
          rw [expPoly_comp_logPoly_coeff n 1 (by omega), h1X_1]
        exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff1]; norm_num)
      omega
  · exact h01

end EulerianIdempotent

/-! ### Section 3: Weightwise Finite-Dimensionality -/

section WeightFiniteness

/-- Every weight piece `formalMZVZeroWeight n` is finite-dimensional over `ℚ`. -/
theorem finite_formalMZVZeroWeight (n : ℕ) :
    Module.Finite ℚ (formalMZVZeroWeight n) := by
  have hspan : formalMZVZeroWeight n ≤
      Submodule.span ℚ
        (Set.range fun w : wordsOfLength n ↦
          formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w.1))) := by
    intro x hx
    rcases mem_formalMZVZeroWeight_iff.mp hx with ⟨y, hy, rfl⟩
    rcases mem_formalMZVWeight_iff.mp hy with ⟨s, hs, rfl⟩
    rw [ShuffleAlgebra.eq_sum_support s, map_sum, map_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hlen : w.length = n := hs w hw
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨w, mem_wordsOfLength.mpr hlen⟩, rfl⟩)
  let S : Submodule ℚ FormalMZVZeroAlgebra :=
    Submodule.span ℚ
      (Set.range fun w : wordsOfLength n ↦
        formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w.1)))
  have hfinS : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  exact Module.Finite.of_injective (Submodule.inclusion hspan) (Submodule.inclusion_injective hspan)

end WeightFiniteness

end PaperLib.MultipleZeta
