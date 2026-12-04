module

public import Mathlib.Algebra.Polynomial.Bivariate
public import PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.AdditiveToricDeriv

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import PaperLib.NumberTheory.DiophantineApproximation.LaurentInterpolationDet
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Single-Point and Multi-Point $\mathbb{G}_a \times \mathbb{G}_m$ Zero Estimates

This module proves the characteristic-$0$ single-point Tijdeman multiplicity bound and the
multi-point Tijdeman--Loher--Masser $\mathbb{G}_a \times \mathbb{G}_m$ zero estimate for
bivariate polynomials $P \in K[X][Y]$ with respect to `bivarBakerDeriv` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `tijdeman_single_point_multiplicity_lt`: single-point multiplicity bound $T < (L + 1)(M + 1)$
  for `bivarBakerDeriv β` at any point $(x_0, y_0)$ with $y_0 \ne 0$.
- `tijdeman_single_point_multiplicity_le`: $T \le (L + 1)(M + 1) - 1$.
- `gaGm_bivar_zero_estimate`: multi-point $\mathbb{G}_a \times \mathbb{G}_m$ zero estimate
  $S \cdot T < 12 (L + 1)(M + 1)$ whenever $\gamma^k \ne 1$ for $1 \le k < S$.

## References

- P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355--383.
- R. Tijdeman, *An auxiliary result in the theory of transcendental numbers*, J. Number Theory 5
  (1973), 80--94.
- D. Loher and D. W. Masser, *Uniformly counting points of bounded height*, Acta Arith. 111
  (2004), 277--297.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open scoped Polynomial

/-! ### Part 1: Single-Point Tijdeman Multiplicity Bound -/

section SinglePointTijdeman

variable {K : Type*} [Field K]

private noncomputable def expSeries (c : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ c ^ n * (n.factorial : K)⁻¹

private lemma coeff_expSeries (c : K) (n : ℕ) :
    PowerSeries.coeff n (expSeries c) = c ^ n * (n.factorial : K)⁻¹ :=
  PowerSeries.coeff_mk n _

private lemma constantCoeff_expSeries (c : K) : PowerSeries.constantCoeff (expSeries c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [coeff_expSeries]

private lemma order_expSeries (c : K) : (expSeries c).order = 0 :=
  PowerSeries.order_zero_of_isUnit
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_expSeries]; exact isUnit_one))

private noncomputable def polyToPS {R : Type*} [CommRing R] : R[X] →+* PowerSeries R :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

private lemma coeff_polyToPS {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    PowerSeries.coeff n (polyToPS p) = p.coeff n := by
  refine Polynomial.induction_on' p (fun a b ha hb ↦ by simp [map_add, ha, hb]) fun m a ↦ ?_
  rw [polyToPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    PowerSeries.coeff_C_mul_X_pow]
  by_cases h : n = m <;> simp [h]

private lemma constantCoeff_polyToPS {R : Type*} [CommRing R] (p : R[X]) :
    PowerSeries.constantCoeff (polyToPS p) = p.eval 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_polyToPS, Polynomial.coeff_zero_eq_eval_zero]

private lemma derivative_polyToPS {R : Type*} [CommRing R] (p : R[X]) :
    PowerSeries.derivative (polyToPS p) = polyToPS p.derivative := by
  ext n; rw [PowerSeries.coeff_derivative, coeff_polyToPS, coeff_polyToPS,
    Polynomial.coeff_derivative]

private lemma derivative_expSeries [CharZero K] (c : K) :
    PowerSeries.derivative (expSeries c) = PowerSeries.C c * expSeries c := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_expSeries, PowerSeries.coeff_C_mul, coeff_expSeries,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ', Nat.cast_add, Nat.cast_one]
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn]

private lemma expSeries_mul [CharZero K] (a b : K) : expSeries a * expSeries b =
    expSeries (a + b) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_expSeries]
  have hbin : ∑ x ∈ Finset.antidiagonal n,
      (a ^ x.1 * (x.1.factorial : K)⁻¹) * (b ^ x.2 * (x.2.factorial : K)⁻¹) =
      (n.factorial : K)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        a ^ k * b ^ (n - k) * (n.choose k : K) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (a ^ i * (i.factorial : K)⁻¹) * (b ^ j * (j.factorial : K)⁻¹)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
        (n.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hk0, hnk0, hn0]; rw [← hch]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ by rw [coeff_expSeries, coeff_expSeries], hbin,
    add_pow a b n]; ring

private lemma expSeries_pow [CharZero K] (β : K) (j : ℕ) :
    expSeries β ^ j = expSeries ((j : K) * β) := by
  induction j with
  | zero =>
    ext n; simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_expSeries, zero_pow_eq]
    cases n <;> simp [PowerSeries.coeff_one]
  | succ j ih => rw [pow_succ, ih, expSeries_mul, Nat.cast_succ, add_mul, one_mul]

private noncomputable def bivarTaylorAt01 (β : K) : Polynomial K[X] →+* PowerSeries K :=
  Polynomial.eval₂RingHom polyToPS (expSeries β)

private lemma derivative_bivarTaylorAt01 [CharZero K] (β : K) (P : Polynomial K[X]) :
    PowerSeries.derivative (bivarTaylorAt01 β P) = bivarTaylorAt01 β (bivarBakerDeriv β P) := by
  refine Polynomial.induction_on' P (fun A B hA hB ↦ by
    rw [map_add, map_add, Derivation.map_add, map_add, hA, hB]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  have hCa : bivarTaylorAt01 β (Polynomial.C a) = polyToPS a := by
    rw [bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hX : bivarTaylorAt01 β Polynomial.X = expSeries β := by
    rw [bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hbC : bivarBakerDeriv β (Polynomial.C a) = Polynomial.C a.derivative := by
    ext j; rw [coeff_bivarBakerDeriv, Polynomial.coeff_C, Polynomial.coeff_C]; cases j <;> simp
  have hpow : bivarBakerDeriv β ((Polynomial.X : Polynomial K[X]) ^ m) =
      Polynomial.C (Polynomial.C ((m : K) * β)) * Polynomial.X ^ m := by
    ext j; rw [coeff_bivarBakerDeriv, Polynomial.coeff_C_mul]; simp only [Polynomial.coeff_X_pow]
    by_cases hj : j = m <;> simp [hj]
  have hCmβ : bivarTaylorAt01 β (Polynomial.C (Polynomial.C ((m : K) * β))) =
      PowerSeries.C ((m : K) * β) := by
    rw [bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, polyToPS,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hCa' : bivarTaylorAt01 β (Polynomial.C a.derivative) = polyToPS a.derivative := by
    rw [bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  calc PowerSeries.derivative (bivarTaylorAt01 β (Polynomial.C a * Polynomial.X ^ m))
      = PowerSeries.derivative (polyToPS a * expSeries β ^ m) := by
          rw [map_mul, map_pow, hCa, hX]
    _ = polyToPS a * (PowerSeries.C ((m : K) * β) * expSeries β ^ m) +
          expSeries β ^ m * polyToPS a.derivative := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, expSeries_pow, derivative_expSeries,
            ← expSeries_pow, derivative_polyToPS]
    _ = bivarTaylorAt01 β (Polynomial.C a * (Polynomial.C (Polynomial.C ((m : K) * β)) *
          Polynomial.X ^ m) + Polynomial.X ^ m * Polynomial.C a.derivative) := by
          simp only [map_add, map_mul, map_pow, hCa, hX, hCa']
          congr 1
          rw [← map_mul (bivarTaylorAt01 β), ← Polynomial.C_mul, ← Polynomial.C_mul, hCmβ,
            ← map_mul PowerSeries.C]
    _ = bivarTaylorAt01 β (bivarBakerDeriv β (Polynomial.C a * Polynomial.X ^ m)) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hbC, hpow]

private lemma constantCoeff_bivarTaylorAt01 (β : K) (P : Polynomial K[X]) :
    PowerSeries.constantCoeff (bivarTaylorAt01 β P) = P.evalEval 0 1 := by
  refine Polynomial.induction_on' P (fun A B hA hB ↦ by
    rw [map_add, map_add, Polynomial.evalEval_add, hA, hB]) fun m a ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
    Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow, Polynomial.evalEval_X,
    one_pow, mul_one, bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, constantCoeff_polyToPS, constantCoeff_expSeries, one_pow, mul_one]

private lemma constantCoeff_iterate_derivative (f : PowerSeries K) (t : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative^[t]) f) =
      PowerSeries.coeff t f * (t.factorial : K) := by
  induction t generalizing f with
  | zero => rw [Function.iterate_zero_apply, ← PowerSeries.coeff_zero_eq_constantCoeff]; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (PowerSeries.derivative f), PowerSeries.coeff_derivative,
      Nat.factorial_succ]
    push_cast; ring

private lemma coeff_bivarTaylorAt01_mul_factorial [CharZero K] (β : K) (P : Polynomial K[X])
    (t : ℕ) : PowerSeries.coeff t (bivarTaylorAt01 β P) * (t.factorial : K) =
      ((bivarBakerDeriv β)^[t] P).evalEval 0 1 := by
  rw [← constantCoeff_iterate_derivative]
  have hit : (PowerSeries.derivative^[t]) (bivarTaylorAt01 β P) =
      bivarTaylorAt01 β ((bivarBakerDeriv β)^[t] P) := by
    induction t generalizing P with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_bivarTaylorAt01, ih]
  rw [hit, constantCoeff_bivarTaylorAt01]

private noncomputable def psDiffOp (c : K) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.derivative f - PowerSeries.C c * f

private lemma psDiffOp_iterate_sum {ι : Type*} (s : Finset ι) (c : K) (k : ℕ)
    (F : ι → PowerSeries K) :
    (psDiffOp c)^[k] (∑ i ∈ s, F i) = ∑ i ∈ s, (psDiffOp c)^[k] (F i) := by
  classical
  have hadd (f g : PowerSeries K) : psDiffOp c (f + g) = psDiffOp c f + psDiffOp c g := by
    simp only [psDiffOp, map_add, mul_add]; ring
  have hkadd (m : ℕ) (f g : PowerSeries K) :
      (psDiffOp c)^[m] (f + g) = (psDiffOp c)^[m] f + (psDiffOp c)^[m] g := by
    induction m generalizing f g with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        hadd, ihm]
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, psDiffOp, map_zero, mul_zero, sub_zero, ih]
  | @insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, hkadd, ih]

private lemma le_order_iterate_psDiffOp (c : K) {f : PowerSeries K} (k m : ℕ)
    (hf : ((k + m : ℕ) : ℕ∞) ≤ f.order) : (m : ℕ∞) ≤ ((psDiffOp c)^[k] f).order := by
  induction k generalizing f m with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply]; refine ih m ?_
    rw [PowerSeries.le_order_iff] at hf ⊢; intro i hi
    have hi' : i < k + m := by exact_mod_cast hi
    rw [psDiffOp, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
      hf (i + 1) (by exact_mod_cast (by omega : i + 1 < k + 1 + m)),
      hf i (by exact_mod_cast (by omega : i < k + 1 + m))]
    simp

private noncomputable def shiftDeriv (lam : K) (p : K[X]) : K[X] :=
  p.derivative + Polynomial.C lam * p

private lemma psDiffOp_polyToPS_mul_expSeries [CharZero K] (c d : K) (p : K[X]) :
    psDiffOp c (polyToPS p * expSeries d) = polyToPS (shiftDeriv (d - c) p) * expSeries d := by
  rw [psDiffOp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_polyToPS,
    derivative_expSeries, shiftDeriv, map_add, map_mul]
  have hC : polyToPS (Polynomial.C (d - c)) = PowerSeries.C (d - c) := by
    rw [polyToPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  rw [hC, map_sub PowerSeries.C]; ring

private lemma iterate_psDiffOp_shiftDeriv [CharZero K] (c d : K) (k : ℕ) (p : K[X]) :
    (psDiffOp c)^[k] (polyToPS p * expSeries d) =
      polyToPS ((shiftDeriv (d - c))^[k] p) * expSeries d := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, psDiffOp_polyToPS_mul_expSeries, ih,
      Function.iterate_succ_apply]

private lemma natDegree_shiftDeriv_le (lam : K) (p : K[X]) :
    (shiftDeriv lam p).natDegree ≤ p.natDegree := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_C_mul_le lam p))
  by_cases hp0 : p.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, Polynomial.derivative_C,
    Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · exact (Polynomial.natDegree_derivative_lt hp0).le

private lemma shiftDeriv_eq_zero_imp {lam : K} (hlam : lam ≠ 0) {p : K[X]}
    (hp : shiftDeriv lam p = 0) : p = 0 := by
  by_contra hp0
  exact hlam (neg_eq_zero.mp (derivative_eq_C_mul_self_imp hp0 (by
    rw [Polynomial.C_neg, neg_mul]; exact eq_neg_of_add_eq_zero_left hp)))

private lemma iterate_derivative_eq_zero_of_lt {k : ℕ} {q : K[X]} (hq : q.natDegree < k) :
    (Polynomial.derivative^[k]) q = 0 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hq0 : q.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, Polynomial.derivative_C]
      clear hq hq0 ih
      induction k with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ihk]
    · exact ih (by have := Polynomial.natDegree_derivative_lt hq0; omega)

private lemma exp_poly_powerSeries_indep [CharZero K] (L M : ℕ) (c : Fin (M + 1) → K)
    (hc : Function.Injective c) (B : Fin (M + 1) → K[X]) (hB : ∀ j, (B j).natDegree ≤ L)
    (hord : (((L + 1) * (M + 1) : ℕ) : ℕ∞) ≤
      (∑ j : Fin (M + 1), polyToPS (B j) * expSeries (c j)).order) :
    ∀ j, B j = 0 := by
  induction M with
  | zero =>
    intro j; rw [Fin.eq_zero j]
    rw [Fin.sum_univ_one, PowerSeries.order_mul, order_expSeries, add_zero,
      PowerSeries.le_order_iff] at hord
    ext i
    by_cases hi : i ≤ L
    · simpa [coeff_polyToPS] using hord i (by exact_mod_cast (by omega : i < (L + 1) * (0 + 1)))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hB 0; omega), Polynomial.coeff_zero]
  | succ M ih =>
    set c_last := c (Fin.last (M + 1))
    have hdiff_ord : (((L + 1) * (M + 1) : ℕ) : ℕ∞) ≤
        ((psDiffOp c_last)^[L + 1] (∑ j : Fin (M + 2), polyToPS (B j) * expSeries (c j))).order :=
      le_order_iterate_psDiffOp c_last (L + 1) ((L + 1) * (M + 1)) (by
        have heq : (L + 1) + (L + 1) * (M + 1) = (L + 1) * (M + 2) := by ring
        rwa [heq])
    rw [psDiffOp_iterate_sum, Fin.sum_univ_castSucc] at hdiff_ord
    have hlast0 : (psDiffOp c_last)^[L + 1]
        (polyToPS (B (Fin.last (M + 1))) * expSeries c_last) = 0 := by
      rw [iterate_psDiffOp_shiftDeriv, sub_self]
      have hsh : ((shiftDeriv (0 : K))^[L + 1] (B (Fin.last (M + 1)))) =
          (Polynomial.derivative^[L + 1] (B (Fin.last (M + 1)))) := by
        congr 1; ext q; simp [shiftDeriv]
      rw [hsh, iterate_derivative_eq_zero_of_lt (by have := hB (Fin.last (M + 1)); omega),
        map_zero, zero_mul]
    rw [hlast0, add_zero] at hdiff_ord
    simp_rw [iterate_psDiffOp_shiftDeriv] at hdiff_ord
    have hB'_deg (i : Fin (M + 1)) :
        ((shiftDeriv (c i.castSucc - c_last))^[L + 1] (B i.castSucc)).natDegree ≤ L := by
      have hit_deg (k : ℕ) (q : K[X]) :
          ((shiftDeriv (c i.castSucc - c_last))^[k] q).natDegree ≤ q.natDegree := by
        induction k generalizing q with
        | zero => exact le_rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply]; exact (ihk _).trans (natDegree_shiftDeriv_le _ _)
      exact (hit_deg (L + 1) (B i.castSucc)).trans (hB i.castSucc)
    have hB'0 := ih (fun i ↦ c i.castSucc) (fun _ _ h ↦ Fin.castSucc_injective _ (hc h))
      (fun i ↦ (shiftDeriv (c i.castSucc - c_last))^[L + 1] (B i.castSucc))
      hB'_deg hdiff_ord
    have hcast0 (i : Fin (M + 1)) : B i.castSucc = 0 := by
      have hne : c i.castSucc - c_last ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ Fin.castSucc_ne_last i (hc heq)
      have hinj (k : ℕ) (q : K[X]) : (shiftDeriv (c i.castSucc - c_last))^[k] q = 0 → q = 0 := by
        induction k generalizing q with
        | zero => exact id
        | succ k ihk =>
          intro h0; rw [Function.iterate_succ_apply] at h0
          exact shiftDeriv_eq_zero_imp hne (ihk _ h0)
      exact hinj (L + 1) (B i.castSucc) (hB'0 i)
    intro j
    refine Fin.lastCases ?_ hcast0 j
    rw [Fin.sum_univ_castSucc] at hord
    have hzero : ∑ i : Fin (M + 1), polyToPS (B i.castSucc) * expSeries (c i.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hcast0 i, map_zero, zero_mul]
    rw [hzero, zero_add, PowerSeries.order_mul, order_expSeries, add_zero,
      PowerSeries.le_order_iff] at hord
    ext i
    by_cases hi : i ≤ L
    · simpa [coeff_polyToPS] using hord i
        (by exact_mod_cast (by nlinarith : i < (L + 1) * (M + 2)))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hB (Fin.last (M + 1)); omega),
        Polynomial.coeff_zero]

private lemma bivarTaylorAt01_eq_sum [CharZero K] (β : K) (P : Polynomial K[X]) {M : ℕ}
    (hPy : P.natDegree ≤ M) :
    bivarTaylorAt01 β P =
      ∑ j : Fin (M + 1), polyToPS (P.coeff j) * expSeries ((j : K) * β) := by
  have hP : P = ∑ j : Fin (M + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (P.coeff j) * Polynomial.X ^ j) (M + 1)]
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' P (M + 1) (Nat.lt_succ_of_le hPy)
  conv_lhs => rw [hP, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, expSeries_pow]

/-- **Single-point Tijdeman multiplicity bound**: over a field of characteristic $0$, if
$\beta \ne 0$, $P \in K[X][Y]$ is nonzero with $\deg_X(P) \le L$ and $\deg_Y(P) \le M$, and
`((bivarBakerDeriv β)^[t] P).evalEval x₀ y₀ = 0` for all $0 \le t < T$ with $y_0 \ne 0$, then
$T < (L + 1)(M + 1)$. -/
theorem tijdeman_single_point_multiplicity_lt [CharZero K] {β : K} (hβ : β ≠ 0) {L M T : ℕ}
    {P : Polynomial K[X]} (hP : P ≠ 0) (hPx : ∀ j, (P.coeff j).natDegree ≤ L)
    (hPy : P.natDegree ≤ M) {x₀ y₀ : K} (hy₀ : y₀ ≠ 0)
    (hvan : ∀ t < T, ((bivarBakerDeriv β)^[t] P).evalEval x₀ y₀ = 0) :
    T < (L + 1) * (M + 1) := by
  by_contra hge
  push Not at hge
  let u₀ : Kˣ := Units.mk0 y₀ hy₀
  let P' := bivarTranslate x₀ u₀ P
  have hP' : P' ≠ 0 := fun h0 ↦ hP ((bivarTranslate x₀ u₀).injective (by simpa [P'] using h0))
  have hP'x : ∀ j, (P'.coeff j).natDegree ≤ L := fun j ↦ by
    rw [coeff_bivarTranslate]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hPx j
  have hP'y : P'.natDegree ≤ M := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_bivarTranslate, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPy hj),
      Polynomial.zero_comp, mul_zero]
  have hvan' : ∀ t < (L + 1) * (M + 1), ((bivarBakerDeriv β)^[t] P').evalEval 0 1 = 0 := by
    intro t ht
    rw [iterate_bivarBakerDeriv_bivarTranslate, evalEval_bivarTranslate, zero_add, mul_one]
    exact hvan t (lt_of_lt_of_le ht hge)
  have hord : (((L + 1) * (M + 1) : ℕ) : ℕ∞) ≤ (bivarTaylorAt01 β P').order := by
    rw [PowerSeries.le_order_iff]
    intro t ht
    have hmul := coeff_bivarTaylorAt01_mul_factorial β P' t
    rw [hvan' t (by exact_mod_cast ht)] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))
  rw [bivarTaylorAt01_eq_sum β P' hP'y] at hord
  have hc_inj : Function.Injective (fun j : Fin (M + 1) ↦ (j : K) * β) := by
    intro a b hab; exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hβ hab))
  have hzero := exp_poly_powerSeries_indep L M (fun j : Fin (M + 1) ↦ (j : K) * β) hc_inj
    (fun j ↦ P'.coeff j) (fun j ↦ hP'x j) hord
  apply hP'
  ext j i
  by_cases hj : j ≤ M
  · rw [hzero ⟨j, Nat.lt_succ_of_le hj⟩]; simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP'y (lt_of_not_ge hj))]; simp

/-- Corollary of `tijdeman_single_point_multiplicity_lt`: $T \le (L + 1)(M + 1) - 1$. -/
theorem tijdeman_single_point_multiplicity_le [CharZero K] {β : K} (hβ : β ≠ 0) {L M T : ℕ}
    {P : Polynomial K[X]} (hP : P ≠ 0) (hPx : ∀ j, (P.coeff j).natDegree ≤ L)
    (hPy : P.natDegree ≤ M) {x₀ y₀ : K} (hy₀ : y₀ ≠ 0)
    (hvan : ∀ t < T, ((bivarBakerDeriv β)^[t] P).evalEval x₀ y₀ = 0) :
    T ≤ (L + 1) * (M + 1) - 1 :=
  Nat.le_sub_one_of_lt (tijdeman_single_point_multiplicity_lt hβ hP hPx hPy hy₀ hvan)

end SinglePointTijdeman

/-! ### Part 2: Multi-Point $\mathbb{G}_a \times \mathbb{G}_m$ Zero Estimate -/

section MultiPointZeroEstimate

variable {K : Type*} [Field K]

private lemma bivarTaylorAt01_translate_ne_zero [CharZero K] {β : K} (hβ : β ≠ 0)
    {Q : Polynomial K[X]} (hQ : Q ≠ 0) (x₀ : K) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀) Q) ≠ 0 := by
  intro h0
  set L := (Polynomial.Bivariate.swap Q).natDegree
  have hQx : ∀ j, (Q.coeff j).natDegree ≤ L := (swap_natDegree_le_iff Q L).mp le_rfl
  have hvan : ∀ t < (L + 1) * (Q.natDegree + 1),
      ((bivarBakerDeriv β)^[t] Q).evalEval x₀ y₀ = 0 := by
    intro t _
    have ht := coeff_bivarTaylorAt01_mul_factorial β
      (bivarTranslate x₀ (Units.mk0 y₀ hy₀) Q) t
    rw [h0, map_zero, zero_mul, iterate_bivarBakerDeriv_bivarTranslate,
      evalEval_bivarTranslate] at ht
    simpa [Units.val_mk0] using ht.symm
  exact absurd (tijdeman_single_point_multiplicity_lt hβ hQ hQx le_rfl hy₀ hvan) (by omega)

private noncomputable def bivarMultAt (β x₀ y₀ : K) (hy₀ : y₀ ≠ 0)
    (Q : Polynomial K[X]) : ℕ :=
  (bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀) Q)).order.toNat

private lemma bivarTaylorAt01_translate_order_ne_top [CharZero K] {β : K} (hβ : β ≠ 0)
    {Q : Polynomial K[X]} (hQ : Q ≠ 0) (x₀ : K) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    (bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀) Q)).order ≠ ⊤ :=
  PowerSeries.order_eq_top.not.mpr (bivarTaylorAt01_translate_ne_zero hβ hQ x₀ hy₀)

private lemma bivarMultAt_mul [CharZero K] {β : K} (hβ : β ≠ 0) {A B : Polynomial K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (x₀ : K) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    bivarMultAt β x₀ y₀ hy₀ (A * B) =
      bivarMultAt β x₀ y₀ hy₀ A + bivarMultAt β x₀ y₀ hy₀ B := by
  simp only [bivarMultAt, map_mul, PowerSeries.order_mul]
  exact ENat.toNat_add (bivarTaylorAt01_translate_order_ne_top hβ hA x₀ hy₀)
    (bivarTaylorAt01_translate_order_ne_top hβ hB x₀ hy₀)

private lemma bivarMultAt_unit (β x₀ y₀ : K) (hy₀ : y₀ ≠ 0) (u : (Polynomial K[X])ˣ) :
    bivarMultAt β x₀ y₀ hy₀ (u : Polynomial K[X]) = 0 := by
  have hu : IsUnit (bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀)
      (u : Polynomial K[X]))) :=
    RingHom.isUnit_map _ ((bivarTranslate x₀ (Units.mk0 y₀ hy₀)).toRingHom.isUnit_map u.isUnit)
  rw [bivarMultAt, PowerSeries.order_zero_of_isUnit hu, ENat.toNat_zero]

private lemma bivarMultAt_prod [CharZero K] {β : K} (hβ : β ≠ 0)
    (g : Multiset (Polynomial K[X])) (hg : (0 : Polynomial K[X]) ∉ g)
    (x₀ : K) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    bivarMultAt β x₀ y₀ hy₀ g.prod = (g.map (bivarMultAt β x₀ y₀ hy₀)).sum := by
  induction g using Multiset.induction with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
    exact bivarMultAt_unit β x₀ y₀ hy₀ 1
  | @cons q f ih =>
    have hq0 : q ≠ 0 := fun h ↦ hg (by simp [h])
    have hf0 : f.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ hg (Multiset.mem_cons_of_mem h)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      bivarMultAt_mul hβ hq0 hf0, ih fun h ↦ hg (Multiset.mem_cons_of_mem h)]

private lemma bivarMultAt_factors [CharZero K] {β : K} (hβ : β ≠ 0) {P : Polynomial K[X]}
    (hP : P ≠ 0) (x₀ : K) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    bivarMultAt β x₀ y₀ hy₀ P =
      ((UniqueFactorizationMonoid.factors P).map (bivarMultAt β x₀ y₀ hy₀)).sum := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
  have h0 : (0 : Polynomial K[X]) ∉ UniqueFactorizationMonoid.factors P := fun h ↦
    (UniqueFactorizationMonoid.irreducible_of_factor _ h).ne_zero rfl
  conv_lhs => rw [← hu]
  rw [bivarMultAt_mul hβ (Multiset.prod_ne_zero h0) u.ne_zero, bivarMultAt_unit, add_zero]
  exact bivarMultAt_prod hβ _ h0 x₀ hy₀

private lemma le_bivarMultAt_iff [CharZero K] {β : K} (hβ : β ≠ 0) {P : Polynomial K[X]}
    (hP : P ≠ 0) (x₀ : K) {y₀ : K} (hy₀ : y₀ ≠ 0) (T : ℕ) :
    T ≤ bivarMultAt β x₀ y₀ hy₀ P ↔
      ∀ t < T, ((bivarBakerDeriv β)^[t] P).evalEval x₀ y₀ = 0 := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (bivarTaylorAt01_translate_order_ne_top hβ hP x₀ hy₀)
  have hord : bivarMultAt β x₀ y₀ hy₀ P = k := by simp [bivarMultAt, ← hk]
  rw [hord]
  have hcoe : T ≤ k ↔ (T : ℕ∞) ≤ (bivarTaylorAt01 β
      (bivarTranslate x₀ (Units.mk0 y₀ hy₀) P)).order := by
    rw [← hk]; exact Nat.cast_le.symm
  rw [hcoe, PowerSeries.le_order_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have hmul := coeff_bivarTaylorAt01_mul_factorial β
      (bivarTranslate x₀ (Units.mk0 y₀ hy₀) P) t
    rw [h t (by exact_mod_cast ht), zero_mul, iterate_bivarBakerDeriv_bivarTranslate,
      evalEval_bivarTranslate] at hmul
    simpa [Units.val_mk0] using hmul.symm
  · have hmul := coeff_bivarTaylorAt01_mul_factorial β
      (bivarTranslate x₀ (Units.mk0 y₀ hy₀) P) t
    rw [iterate_bivarBakerDeriv_bivarTranslate, evalEval_bivarTranslate, zero_add] at hmul
    have h0 : ((bivarBakerDeriv β)^[t] P).evalEval x₀ y₀ = 0 := h t (by exact_mod_cast ht)
    simp only [Units.val_mk0, mul_one] at hmul
    rw [h0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))

private lemma pow_dvd_bivarTaylorAt01_translate (β x₀ y₀ : K) (hy₀ : y₀ ≠ 0)
    (Q : Polynomial K[X]) :
    PowerSeries.X ^ (bivarMultAt β x₀ y₀ hy₀ Q) ∣
      bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀) Q) := by
  rw [PowerSeries.X_pow_dvd_iff]; intro m hm
  refine PowerSeries.coeff_of_lt_order m ?_
  have hm' : (m : ℕ∞) < ((bivarMultAt β x₀ y₀ hy₀ Q : ℕ) : ℕ∞) := Nat.cast_lt.mpr hm
  exact lt_of_lt_of_le hm' (by
    change ((bivarTaylorAt01 β _).order.toNat : ℕ∞) ≤ _; exact ENat.natCast_toNat_le_self _)

private lemma pow_sub_one_dvd_bivarTaylorAt01_deriv [CharZero K] (β x₀ y₀ : K) (hy₀ : y₀ ≠ 0)
    (Q : Polynomial K[X]) :
    PowerSeries.X ^ (bivarMultAt β x₀ y₀ hy₀ Q - 1) ∣
      bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀) (bivarBakerDeriv β Q)) := by
  rw [← bivarBakerDeriv_bivarTranslate, ← derivative_bivarTaylorAt01, PowerSeries.X_pow_dvd_iff]
  intro m _
  rw [PowerSeries.coeff_derivative]
  have h1 : m + 1 < bivarMultAt β x₀ y₀ hy₀ Q := by omega
  have hpow := (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_bivarTaylorAt01_translate β x₀ y₀ hy₀ Q))
    (m + 1) h1
  rw [hpow, zero_mul]

private lemma isCoprime_map_ratFunc {A B : Polynomial K[X]} (hA : A ≠ 0) (hAB : IsRelPrime A B) :
    IsCoprime (A.map (algebraMap K[X] (RatFunc K))) (B.map (algebraMap K[X] (RatFunc K))) := by
  classical
  set φ := algebraMap K[X] (RatFunc K); set Af := A.map φ; set Bf := B.map φ
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  set G := EuclideanDomain.gcd Af Bf; obtain ⟨u, hu⟩ : IsUnit G := by
    by_contra hnu; set nG := IsLocalization.integerNormalization (nonZeroDivisors K[X]) G
    obtain ⟨b, hbM, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) G
    have hb : φ b ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hbM (hφ (by simpa using h0))
    have hdG : nG.primPart.map φ ∣ G := ⟨Polynomial.C ((φ b)⁻¹ * φ nG.content), by
      have h1 := congrArg (Polynomial.map φ) (Polynomial.eq_C_content_mul_primPart nG).symm
      rw [Polynomial.map_mul, Polynomial.map_C] at h1
      have hcg : Polynomial.C (φ nG.content) * nG.primPart.map φ = Polynomial.C (φ b) * G := by
        simpa [nG, φ, Algebra.smul_def, Polynomial.algebraMap_eq] using h1.trans hmap
      have hm := congrArg (Polynomial.C (φ b)⁻¹ * ·) hcg
      simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb, Polynomial.C_1,
        one_mul] at hm
      rw [← hm]; ring⟩
    exact hnu (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (fun h0 ↦
      (Polynomial.map_ne_zero_iff hφ).mpr hA (zero_dvd_iff.mp
        (h0 ▸ EuclideanDomain.gcd_dvd_left Af Bf)))
      (hAB ((Polynomial.isPrimitive_primPart nG).dvd_of_fraction_map_dvd_fraction_map
        (hdG.trans (EuclideanDomain.gcd_dvd_left Af Bf)))
        ((Polynomial.isPrimitive_primPart nG).dvd_of_fraction_map_dvd_fraction_map
          (hdG.trans (EuclideanDomain.gcd_dvd_right Af Bf)))))
  exact ⟨EuclideanDomain.gcdA Af Bf * ↑u⁻¹, EuclideanDomain.gcdB Af Bf * ↑u⁻¹, by
    rw [show EuclideanDomain.gcdA Af Bf * ↑u⁻¹ * Af + EuclideanDomain.gcdB Af Bf * ↑u⁻¹ * Bf =
      (Af * EuclideanDomain.gcdA Af Bf + Bf * EuclideanDomain.gcdB Af Bf) * ↑u⁻¹ by ring,
      ← hu.trans (EuclideanDomain.gcd_eq_gcd_ab Af Bf), Units.mul_inv]⟩

private lemma resultant_bivarBakerDeriv_ne_zero [CharZero K] {β : K} (hβ : β ≠ 0)
    {Q : Polynomial K[X]} (hQ : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X) :
    Q.resultant (bivarBakerDeriv β Q) Q.natDegree (bivarBakerDeriv β Q).natDegree ≠ 0 := by
  intro h0
  set φ := algebraMap K[X] (RatFunc K)
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hne : (Q.map φ).resultant ((bivarBakerDeriv β Q).map φ)
      Q.natDegree (bivarBakerDeriv β Q).natDegree ≠ 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ Q,
      ← Polynomial.natDegree_map_eq_of_injective hφ (bivarBakerDeriv β Q)]
    exact Polynomial.resultant_ne_zero _ _
      (isCoprime_map_ratFunc hQ.ne_zero (isRelPrime_bivarBakerDeriv_of_irreducible hβ hQ hQY))
  exact hne (by rw [Polynomial.resultant_map_map, h0, map_zero])

private lemma natDegree_resultant_bivarBakerDeriv_le (β : K) {Q : Polynomial K[X]}
    {dX : ℕ} (hQx : ∀ j, (Q.coeff j).natDegree ≤ dX) :
    (Q.resultant (bivarBakerDeriv β Q) Q.natDegree
      (bivarBakerDeriv β Q).natDegree).natDegree ≤ 2 * dX * Q.natDegree := by
  classical
  set m := Q.natDegree; set D := bivarBakerDeriv β Q; set n := D.natDegree
  have hn_le : n ≤ m := bivarBakerDeriv_natDegree_le β Q
  have hent (i j : Fin (m + n)) : (Q.sylvester D m n i j).natDegree ≤ dX := by
    by_cases hj : (j : ℕ) < m
    · rw [Polynomial.sylvester_apply_of_lt Q D i j hj]; split_ifs
      · exact (natDegree_coeff_bivarBakerDeriv_le β Q _).trans (hQx _)
      · simp
    · rw [Polynomial.sylvester_apply_of_le Q D i j (not_lt.mp hj)]; split_ifs
      · exact hQx _
      · simp
  refine le_trans ?_ (Nat.mul_le_mul_left dX (show m + n ≤ 2 * m by omega) |>.trans_eq
    (by ring))
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsign : ((Equiv.Perm.sign σ : ℤˣ) •
      ∏ i : Fin (m + n), Q.sylvester D m n (σ i) i).natDegree =
      (∏ i : Fin (m + n), Q.sylvester D m n (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [hsign]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ ↦ hent (σ i) i).trans_eq (by simp [mul_comm])

private lemma bivarMultAt_sub_one_le_rootMultiplicity [CharZero K] {β : K} (hβ : β ≠ 0)
    {Q : Polynomial K[X]} (hQ : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X)
    (hQy : 1 ≤ Q.natDegree) (x₀ y₀ : K) (hy₀ : y₀ ≠ 0) :
    bivarMultAt β x₀ y₀ hy₀ Q - 1 ≤
      (Q.resultant (bivarBakerDeriv β Q) Q.natDegree
        (bivarBakerDeriv β Q).natDegree).rootMultiplicity x₀ := by
  set R := Q.resultant (bivarBakerDeriv β Q) Q.natDegree (bivarBakerDeriv β Q).natDegree
  have hR0 : R ≠ 0 := resultant_bivarBakerDeriv_ne_zero hβ hQ hQY
  set φ : K[X] →+* PowerSeries K :=
    polyToPS.comp (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C x₀))
  have hφ_ev (A : Polynomial K[X]) :
      bivarTaylorAt01 β (bivarTranslate x₀ (Units.mk0 y₀ hy₀) A) =
        (A.map φ).eval (PowerSeries.C y₀ * expSeries β) := by
    refine Polynomial.induction_on' A (fun p q hp hq ↦ by simp [map_add, hp, hq]) fun m a ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      bivarTranslate_C, bivarTranslate_X, bivarTaylorAt01, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    congr 1
    simp [polyToPS]
  set m := Q.natDegree; set D := bivarBakerDeriv β Q; set n := D.natDegree
  have hmn : 0 < m + n := Nat.add_pos_left hQy n
  set Q₁ := Q.map φ; set D₁ := D.map φ
  have hQ₁ : Q₁.natDegree ≤ m := Polynomial.natDegree_map_le
  have hD₁ : D₁.natDegree ≤ n := Polynomial.natDegree_map_le
  set M := Q₁.sylvester D₁ m n
  have hdet : φ R = M.det := by
    rw [show M = Q₁.sylvester D₁ m n from rfl]; exact (Polynomial.resultant_map_map Q D m n φ).symm
  let i₀ : Fin (m + n) := ⟨0, hmn⟩
  let bDom := ((Polynomial.degreeLT.basis (PowerSeries K) m).prod
    (Polynomial.degreeLT.basis (PowerSeries K) n)).reindex finSumFinEquiv
  let bCod := Polynomial.degreeLT.basis (PowerSeries K) (m + n)
  let pq := bDom.repr.symm (Finsupp.equivFunOnFinite.symm (M.adjugate.mulVec (Pi.single i₀ 1)))
  have hbez : Q₁ * pq.2.1 + D₁ * pq.1.1 = Polynomial.C M.det := by
    have hrepr : bCod.repr (Q₁.sylvesterMap D₁ hQ₁ hD₁ pq) =
        bCod.repr ⟨Polynomial.C M.det, Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt
          Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hmn))⟩ := by
      have hmul := LinearMap.toMatrix_mulVec_repr bDom bCod (Q₁.sylvesterMap D₁ hQ₁ hD₁) pq
      rw [Polynomial.toMatrix_sylvesterMap'] at hmul
      have hfun : ⇑(bCod.repr (Q₁.sylvesterMap D₁ hQ₁ hD₁ pq)) =
          ⇑(bCod.repr ⟨Polynomial.C M.det, Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt
            Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hmn))⟩) := by
        refine funext fun i ↦ ?_
        rw [← congrFun hmul i, show Q₁.sylvester D₁ m n = M from rfl]
        dsimp only [pq]
        rw [bDom.repr.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm,
          Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul, Polynomial.degreeLT.basis_repr, Polynomial.coeff_C,
          Pi.single_apply]
        by_cases hi0 : (i : ℕ) = 0
        · have : i = i₀ := Fin.ext hi0; subst this; simp [i₀]
        · have : i ≠ i₀ := fun h ↦ hi0 (congrArg Fin.val h); simp [hi0, this]
      exact DFunLike.coe_injective hfun
    exact congrArg Subtype.val (bCod.repr.injective hrepr)
  have hdvd_R : PowerSeries.X ^ (bivarMultAt β x₀ y₀ hy₀ Q - 1) ∣ φ R := by
    have hev := congrArg (Polynomial.eval (PowerSeries.C y₀ * expSeries β)) hbez
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ← hdet] at hev
    rw [← hφ_ev Q, ← hφ_ev D] at hev
    rw [← hev]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _))
      (pow_dvd_bivarTaylorAt01_translate β x₀ y₀ hy₀ Q)) _)
      (dvd_mul_of_dvd_left (pow_sub_one_dvd_bivarTaylorAt01_deriv β x₀ y₀ hy₀ Q) _)
  obtain ⟨R₁, hR₁⟩ := Polynomial.pow_rootMultiplicity_dvd R x₀
  have hR₁_ev : R₁.eval x₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨R₂, hR₂⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hexp : R = (Polynomial.X - Polynomial.C x₀) ^ (R.rootMultiplicity x₀ + 1) * R₂ := by
      rw [pow_succ]
      calc R = (Polynomial.X - Polynomial.C x₀) ^ R.rootMultiplicity x₀ * R₁ := hR₁
        _ = (Polynomial.X - Polynomial.C x₀) ^ R.rootMultiplicity x₀ *
            ((Polynomial.X - Polynomial.C x₀) * R₂) := by rw [hR₂]
        _ = _ := by ring
    exact (Polynomial.rootMultiplicity_le_iff hR0 x₀ (R.rootMultiplicity x₀)).mp le_rfl ⟨R₂, hexp⟩
  have hφ_sub : φ (Polynomial.X - Polynomial.C x₀) = PowerSeries.X := by
    rw [RingHom.comp_apply, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C, add_sub_cancel_right, polyToPS, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
  have hφ_R₁_unit : IsUnit (φ R₁) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.comp_apply, constantCoeff_polyToPS,
      Polynomial.coe_eval₂RingHom, show Polynomial.eval₂ Polynomial.C (Polynomial.X +
      Polynomial.C x₀) R₁ = R₁.comp (Polynomial.X + Polynomial.C x₀) from rfl,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    exact isUnit_iff_ne_zero.mpr hR₁_ev
  rw [hR₁, map_mul, map_pow, hφ_sub] at hdvd_R
  have hdvd_pow : PowerSeries.X ^ (bivarMultAt β x₀ y₀ hy₀ Q - 1) ∣
      PowerSeries.X ^ R.rootMultiplicity x₀ := hφ_R₁_unit.dvd_mul_right.mp hdvd_R
  by_contra hgt; push Not at hgt
  have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hdvd_pow) (R.rootMultiplicity x₀) hgt
  simp at hcoeff

private lemma order_eval_expSeries_le_rootMultiplicity {β : K} (hβ : β ≠ 0)
    {q : K[X]} (hq : q ≠ 0) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    (q.eval₂ PowerSeries.C (PowerSeries.C y₀ * expSeries β)).order ≤
      (q.rootMultiplicity y₀ : ℕ∞) := by
  classical
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | ind d ih =>
    by_cases hroot : q.eval y₀ = 0
    · obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hq₁0 : q₁ ≠ 0 := fun h0 ↦ hq (by simp [hq₁, h0])
      have hdeg1 : q₁.natDegree < d := by
        rw [← hd, hq₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero y₀) hq₁0,
          Polynomial.natDegree_X_sub_C]; omega
      have hfac : q.eval₂ PowerSeries.C (PowerSeries.C y₀ * expSeries β) =
          (PowerSeries.C y₀ * (expSeries β - 1)) *
            q₁.eval₂ PowerSeries.C (PowerSeries.C y₀ * expSeries β) := by
        rw [hq₁, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C]; ring
      have hlin_ord : (PowerSeries.C y₀ * (expSeries β - 1)).order = 1 := by
        rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
        refine ⟨?_, fun i hi ↦ ?_⟩
        · simp [coeff_expSeries, hy₀, hβ]
        · obtain rfl : i = 0 := by omega
          simp [constantCoeff_expSeries]
      have hrm : q.rootMultiplicity y₀ = 1 + q₁.rootMultiplicity y₀ := by
        conv_lhs => rw [hq₁]
        rw [Polynomial.rootMultiplicity_mul (by rw [← hq₁]; exact hq),
          Polynomial.rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hfac, PowerSeries.order_mul, hlin_ord, hrm, Nat.cast_add, Nat.cast_one]
      exact add_le_add le_rfl (ih q₁.natDegree hdeg1 hq₁0 rfl)
    · have hu : IsUnit (q.eval₂ PowerSeries.C (PowerSeries.C y₀ * expSeries β)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]
        have hev : PowerSeries.constantCoeff
            (q.eval₂ PowerSeries.C (PowerSeries.C y₀ * expSeries β)) = q.eval y₀ := by
          refine Polynomial.induction_on' q (fun a b ha hb ↦ by simp [map_add, ha, hb])
            fun m a ↦ ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow, PowerSeries.constantCoeff_C,
            map_mul, PowerSeries.constantCoeff_C, constantCoeff_expSeries, mul_one,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hev]; exact isUnit_iff_ne_zero.mpr hroot
      rw [PowerSeries.order_zero_of_isUnit hu]; exact bot_le

private lemma sum_rootMultiplicity_le_natDegree (R : K[X]) {S : ℕ}
    (f : ℕ → K) (hf : ∀ i < S, ∀ j < S, f i = f j → i = j) :
    ∑ s ∈ Finset.range S, R.rootMultiplicity (f s) ≤ R.natDegree := by
  classical
  have hcount : ∀ m : Multiset K, ∀ A : Finset K, ∑ a ∈ A, m.count a ≤ m.card := by
    intro m A
    induction m using Multiset.induction with
    | empty => simp
    | @cons x m ihm =>
      rw [Multiset.card_cons]
      have hsum : ∑ a ∈ A, (x ::ₘ m).count a =
          (∑ a ∈ A, if x = a then 1 else 0) + ∑ a ∈ A, m.count a := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Multiset.count_cons]
          by_cases h : x = a
          · simp [h, add_comm]
          · simp [h, Ne.symm h]
      have h1 : ∑ a ∈ A, (if x = a then 1 else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq]
        by_cases hx : x ∈ A <;> simp [hx]
      rw [hsum]
      linarith [h1, ihm]
  have himg : ∑ s ∈ Finset.range S, R.rootMultiplicity (f s) =
      ∑ a ∈ (Finset.range S).image f, R.roots.count a := by
    rw [Finset.sum_image (fun x hx y hy hxy ↦
      hf x (Finset.mem_range.mp hx) y (Finset.mem_range.mp hy) hxy)]
    exact Finset.sum_congr rfl fun s _ ↦ (Polynomial.count_roots R).symm
  rw [himg]
  exact (hcount R.roots _).trans (Polynomial.card_roots' R)

private lemma bonferroni_card_sum {ι : Type*} [DecidableEq ι] (R : ℕ) (A : ℕ → Finset ι) :
    ∑ r ∈ Finset.range R, (A r).card ≤ ((Finset.range R).biUnion A).card +
      ∑ r₁ ∈ Finset.range R, ∑ r₂ ∈ Finset.range r₁, (A r₁ ∩ A r₂).card := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert,
      Finset.union_comm]
    have hcard := Finset.card_union_add_card_inter ((Finset.range R).biUnion A) (A R)
    have hinter : ((Finset.range R).biUnion A ∩ A R).card ≤
        ∑ r₂ ∈ Finset.range R, (A R ∩ A r₂).card := by
      rw [Finset.biUnion_inter]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r₂ _ ↦ ?_)
      rw [Finset.inter_comm]
    omega

private lemma multiset_map_sum_eq_sum_list {α β : Type*} [AddCommMonoid β]
    (f : Multiset α) (g : α → β) :
    (f.map g).sum = ∑ i : Fin f.toList.length, g f.toList[i] := by
  have hL : ∀ l : List α, (l.map g).sum = ∑ i : Fin l.length, g l[i] := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      exact (Fin.sum_univ_succ fun i : Fin (a :: l).length ↦ g (a :: l)[i]).symm
  calc (f.map g).sum = ((f.toList : Multiset α).map g).sum := by rw [Multiset.coe_toList]
    _ = (f.toList.map g).sum := by rw [Multiset.map_coe, Multiset.sum_coe]
    _ = _ := hL f.toList

private lemma bivarMultAt_case_dvd_X [CharZero K] {β : K} (hβ : β ≠ 0) {γ : Kˣ} {S : ℕ}
    {Q : Polynomial K[X]} (hQirr : Irreducible Q) (hQY : Q ∣ Polynomial.X) :
    ∑ s ∈ Finset.range S,
      bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Q = 0 := by
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  obtain ⟨V, hV⟩ := hQY
  have hV0 : V ≠ 0 := fun h ↦ Polynomial.X_ne_zero (by rw [hV, h, mul_zero])
  have hX0 : bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Polynomial.X = 0 := by
    rw [← Nat.lt_one_iff, ← not_le, le_bivarMultAt_iff hβ Polynomial.X_ne_zero]
    push Not; refine ⟨0, Nat.zero_lt_one, ?_⟩
    simp only [Function.iterate_zero_apply, Polynomial.evalEval_X]
    exact pow_ne_zero s γ.ne_zero
  rw [hV, bivarMultAt_mul hβ hQirr.ne_zero hV0] at hX0; omega

private lemma bivarMultAt_case_degX_zero [CharZero K] {β : K} (hβ : β ≠ 0) {γ : Kˣ} {S : ℕ}
    (hγ : ∀ k : ℕ, 1 ≤ k → k < S → (γ : K) ^ k ≠ 1)
    {Q : Polynomial K[X]} (hQirr : Irreducible Q)
    (hdX0 : (Polynomial.Bivariate.swap Q).natDegree = 0) :
    ∑ s ∈ Finset.range S,
      bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Q ≤ Q.natDegree := by
  classical
  set dY := Q.natDegree
  have hQx : ∀ j, (Q.coeff j).natDegree ≤ 0 := (swap_natDegree_le_iff Q 0).mp hdX0.le
  set q : K[X] := ∑ j ∈ Finset.range (dY + 1), Polynomial.C ((Q.coeff j).coeff 0) * Polynomial.X ^ j
  have hQq : Q = q.map Polynomial.C := by
    ext j i
    rw [Polynomial.coeff_map, Polynomial.coeff_C]
    by_cases hi : i = 0
    · subst hi
      rw [show q.coeff j = ∑ k ∈ Finset.range (dY + 1),
          (Polynomial.C ((Q.coeff k).coeff 0) * Polynomial.X ^ k).coeff j from by
        dsimp [q]; rw [← Polynomial.lcoeff_apply, map_sum]; rfl]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j < dY + 1
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
          (fun h ↦ absurd (Finset.mem_range.mpr hj) h)]
        simp
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          have hkj : j ≠ k := by have := Finset.mem_range.mp hk; omega
          simp [hkj]]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : dY < j), Polynomial.coeff_zero]
        simp
    · simp only [hi, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hQx j) (Nat.pos_of_ne_zero hi))
  have hq0 : q ≠ 0 := fun h ↦ hQirr.ne_zero (by simp [hQq, h])
  have hqd : q.natDegree = dY := by
    rw [← Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective (p := q), ← hQq]
  have hm_le (s : ℕ) : bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Q ≤
      q.rootMultiplicity ((γ : K) ^ s) := by
    have hev : bivarTaylorAt01 β (bivarTranslate (s : K) (γ ^ s) Q) =
        q.eval₂ PowerSeries.C (PowerSeries.C ((γ : K) ^ s) * expSeries β) := by
      rw [hQq]
      refine Polynomial.induction_on' q (fun a b ha hb ↦ by
        simp only [Polynomial.map_add, map_add, Polynomial.eval₂_add, ha, hb]) fun m a ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, bivarTranslate_C,
        bivarTranslate_X, Polynomial.C_comp, map_mul]
      congr 1
      · rw [bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, polyToPS,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      · rw [map_pow, map_mul, bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, polyToPS, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        simp only [Units.val_pow_eq_pow_val]
    have hord := order_eval_expSeries_le_rootMultiplicity hβ hq0 (pow_ne_zero s γ.ne_zero)
    have hU : Units.mk0 ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) = γ ^ s := Units.ext rfl
    rw [← hev] at hord
    have hne := bivarTaylorAt01_translate_order_ne_top hβ hQirr.ne_zero (s : K)
      (pow_ne_zero s γ.ne_zero)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [hU] at hk
    rw [bivarMultAt, hU, ← hk, ENat.toNat_natCast]
    rw [← hk, Nat.cast_le] at hord; exact hord
  have hγ_inj : ∀ i < S, ∀ j < S, (γ : K) ^ i = (γ : K) ^ j → i = j := by
    intro i hi j hj hij
    by_contra hne
    wlog hlt : i < j
    · exact this hβ hγ hQirr hdX0 hQx hQq hq0 hqd hm_le j hj i hi hij.symm
        (Ne.symm hne) (by omega)
    have hpow1 : (γ : K) ^ (j - i) = 1 := mul_right_cancel₀ (pow_ne_zero i γ.ne_zero) (by
      rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, hij])
    exact hγ (j - i) (by omega) (by omega) hpow1
  exact (Finset.sum_le_sum fun s _ ↦ hm_le s).trans
    ((sum_rootMultiplicity_le_natDegree q (fun s ↦ (γ : K) ^ s) hγ_inj).trans_eq hqd)

private lemma bivarMultAt_case_degY_zero [CharZero K] {β : K} {γ : Kˣ} {S : ℕ}
    {Q : Polynomial K[X]} (hQirr : Irreducible Q) (hdY0 : Q.natDegree = 0) :
    ∑ s ∈ Finset.range S,
      bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Q ≤
      (Polynomial.Bivariate.swap Q).natDegree := by
  obtain ⟨q, hQq⟩ : ∃ q : K[X], Q = Polynomial.C q :=
    ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdY0⟩
  have hq0 : q ≠ 0 := fun h ↦ hQirr.ne_zero (by simp [hQq, h])
  have hqd : q.natDegree = (Polynomial.Bivariate.swap Q).natDegree := by
    have hsw : Polynomial.Bivariate.swap (Polynomial.C q) = q.map Polynomial.C := by
      ext i j; rw [coeff_swap_coeff, Polynomial.coeff_map, Polynomial.coeff_C]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Polynomial.coeff_C]
    rw [hQq, hsw, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
  have hm_le (s : ℕ) : bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Q ≤
      q.rootMultiplicity (s : K) := by
    have hdvd := pow_dvd_bivarTaylorAt01_translate β (s : K) ((γ : K) ^ s)
      (pow_ne_zero s γ.ne_zero) Q
    have htr : bivarTaylorAt01 β (bivarTranslate (s : K)
        (Units.mk0 ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero)) Q) =
        polyToPS (q.comp (Polynomial.X + Polynomial.C (s : K))) := by
      rw [hQq, bivarTranslate_C, bivarTaylorAt01, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [htr] at hdvd
    obtain ⟨r₁, hr₁⟩ := Polynomial.pow_rootMultiplicity_dvd q (s : K)
    have hr₁_ev : r₁.eval (s : K) ≠ 0 := fun h0 ↦ by
      obtain ⟨r₂, hr₂⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hexp : q = (Polynomial.X - Polynomial.C (s : K)) ^ (q.rootMultiplicity (s : K) + 1) *
          r₂ := by
        rw [pow_succ]
        calc q = (Polynomial.X - Polynomial.C (s : K)) ^ q.rootMultiplicity (s : K) * r₁ := hr₁
          _ = (Polynomial.X - Polynomial.C (s : K)) ^ q.rootMultiplicity (s : K) *
              ((Polynomial.X - Polynomial.C (s : K)) * r₂) := by rw [hr₂]
          _ = _ := by ring
      exact (Polynomial.rootMultiplicity_le_iff hq0 (s : K) (q.rootMultiplicity (s : K))).mp le_rfl
        ⟨r₂, hexp⟩
    have hcomp_eq : q.comp (Polynomial.X + Polynomial.C (s : K)) =
        Polynomial.X ^ q.rootMultiplicity (s : K) * r₁.comp (Polynomial.X +
          Polynomial.C (s : K)) := by
      conv_lhs => rw [hr₁]
      simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
    rw [hcomp_eq, map_mul, map_pow, show polyToPS Polynomial.X = PowerSeries.X from
      Polynomial.eval₂_X _ _] at hdvd
    have hu : IsUnit (polyToPS (r₁.comp (Polynomial.X + Polynomial.C (s : K)))) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_polyToPS, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact isUnit_iff_ne_zero.mpr hr₁_ev
    have hdvd_pow := hu.dvd_mul_right.mp hdvd
    by_contra hgt; push Not at hgt
    simpa using (PowerSeries.X_pow_dvd_iff.mp hdvd_pow) (q.rootMultiplicity (s : K)) hgt
  exact (Finset.sum_le_sum fun s _ ↦ hm_le s).trans
    ((sum_rootMultiplicity_le_natDegree q (fun s ↦ (s : K))
      (fun i _ j _ h ↦ Nat.cast_injective h)).trans_eq hqd)

private lemma bivarMultAt_case_pos [CharZero K] {β : K} (hβ : β ≠ 0) {γ : Kˣ} {S : ℕ}
    {Q : Polynomial K[X]} (hQirr : Irreducible Q) (hQY : ¬ Q ∣ Polynomial.X)
    (hdX1 : 1 ≤ (Polynomial.Bivariate.swap Q).natDegree) (hdY1 : 1 ≤ Q.natDegree) :
    (∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
        (pow_ne_zero s γ.ne_zero) Q : ℝ) ≤
      2 * ((Polynomial.Bivariate.swap Q).natDegree : ℝ) * (Q.natDegree : ℝ) +
        2 * Real.sqrt (2 * (S : ℝ) * ((Polynomial.Bivariate.swap Q).natDegree : ℝ) *
          (Q.natDegree : ℝ)) := by
  classical
  set dX := (Polynomial.Bivariate.swap Q).natDegree; set dY := Q.natDegree
  have hQx : ∀ j, (Q.coeff j).natDegree ≤ dX := (swap_natDegree_le_iff Q dX).mp le_rfl
  let mfn : ℕ → ℕ := fun s ↦ bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) Q
  have hexcess : ∑ s ∈ Finset.range S, (mfn s - 1) ≤ 2 * dX * dY := by
    refine (Finset.sum_le_sum fun (s : ℕ) _ ↦
      bivarMultAt_sub_one_le_rootMultiplicity hβ hQirr hQY hdY1 (s : K) ((γ : K) ^ s)
        (pow_ne_zero s γ.ne_zero)).trans ?_
    exact (sum_rootMultiplicity_le_natDegree _ (fun s ↦ (s : K))
      (fun i _ j _ h ↦ Nat.cast_injective h)).trans (natDegree_resultant_bivarBakerDeriv_le β hQx)
  set F := (Finset.range S).filter (fun s ↦ 1 ≤ mfn s)
  have hdecomp : ∑ s ∈ Finset.range S, mfn s ≤ F.card + 2 * dX * dY := by
    have h1 : ∑ s ∈ Finset.range S, mfn s ≤
        ∑ s ∈ Finset.range S, ((if 1 ≤ mfn s then 1 else 0) + (mfn s - 1)) :=
      Finset.sum_le_sum fun s _ ↦ by
        by_cases h : 1 ≤ mfn s
        · simp [h]
        · simp [h]; omega
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at h1
    change ∑ s ∈ Finset.range S, mfn s ≤ F.card + ∑ x ∈ Finset.range S, (mfn x - 1) at h1
    exact h1.trans (Nat.add_le_add_left hexcess F.card)
  have hB_real : (F.card : ℝ) ≤ 2 * Real.sqrt (2 * (S : ℝ) * dX * dY) := by
    by_cases hS_small : S < 2 * dX * dY
    · have hBS : F.card ≤ S := (Finset.card_filter_le _ _).trans (by simp)
      have h1 : (F.card : ℝ) ≤ S := by exact_mod_cast hBS
      have h2 : (S : ℝ) < 2 * dX * dY := by exact_mod_cast hS_small
      have hsq : (S : ℝ) ^ 2 ≤ 2 * (S : ℝ) * dX * dY := by nlinarith
      have hrt : (S : ℝ) ≤ Real.sqrt (2 * (S : ℝ) * dX * dY) := Real.le_sqrt_of_sq_le hsq
      linarith
    · set D := 2 * dX * dY
      have hD2 : 2 ≤ D := by dsimp [D]; nlinarith
      have _hDS : D ≤ S := not_lt.mp hS_small
      set R := Nat.sqrt (S / D) + 1
      have hR1 : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
      have hRS : R ≤ S := by
        have hdiv : S / D ≤ S / 2 := Nat.div_le_div_left hD2 (by positivity)
        have hsq : Nat.sqrt (S / D) ≤ S / D := Nat.sqrt_le_self _
        omega
      set U := Finset.range (S - R + 1)
      let A : ℕ → Finset ℕ := fun r ↦ U.filter (fun s ↦ 1 ≤ mfn (s + r))
      have hAr_bound : ∀ r ∈ Finset.range R, F.card ≤ (A r).card + (R - 1) := by
        intro r hr
        have hr' : r < R := Finset.mem_range.mp hr
        have hsub : (U.image (· + r)).filter (fun s ↦ 1 ≤ mfn s) ⊆ (A r).image (· + r) := by
          intro x hx
          obtain ⟨hxU, hxm⟩ := Finset.mem_filter.mp hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxU
          exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hxm⟩, rfl⟩
        have himg_card : ((A r).image (· + r)).card = (A r).card :=
          Finset.card_image_of_injective _ (fun a b h ↦ by omega)
        have hF_split : F.card ≤ (F ∩ U.image (· + r)).card +
            (Finset.range S \ U.image (· + r)).card := by
          have hsub1 : F ⊆ (F ∩ U.image (· + r)) ∪ (Finset.range S \ U.image (· + r)) := by
            intro x hx
            by_cases hxu : x ∈ U.image (· + r)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxu⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1, hxu⟩)
          exact (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have hF_inter : (F ∩ U.image (· + r)).card ≤ (A r).card := by
          rw [← himg_card]
          refine Finset.card_le_card (fun x hx ↦ hsub ?_)
          obtain ⟨hxF, hxU⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_filter.mpr ⟨hxU, (Finset.mem_filter.mp hxF).2⟩
        have hU_sub : U.image (· + r) ⊆ Finset.range S := by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega)
        have hU_card : (U.image (· + r)).card = S - R + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
        have hsdiff : (Finset.range S \ U.image (· + r)).card = R - 1 := by
          rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_range, hU_card]; omega
        omega
      have hirr_tr (r : ℕ) : Irreducible (bivarTranslate (r : K) (γ ^ r) Q) :=
        (MulEquiv.irreducible_iff ((bivarTranslate (r : K) (γ ^ r)).toRingEquiv.toMulEquiv)).mpr
          hQirr
      have hpair : ∀ r₁ ∈ Finset.range R, ∀ r₂ ∈ Finset.range r₁,
          (A r₁ ∩ A r₂).card ≤ D := by
        intro r₁ _hr₁ r₂ hr₂
        have hr₂₁ : r₂ < r₁ := Finset.mem_range.mp hr₂
        set Q₁ := bivarTranslate (r₁ : K) (γ ^ r₁) Q
        set Q₂ := bivarTranslate (r₂ : K) (γ ^ r₂) Q
        have hQ₁_irr := hirr_tr r₁
        have hQ₂_irr := hirr_tr r₂
        have hrel : IsRelPrime Q₁ Q₂ := hQ₁_irr.isRelPrime_iff_not_dvd.mpr fun hdiv ↦
          not_associated_bivarTranslate_of_natDegree_swap_pos hdX1 (Ne.symm hr₂₁.ne)
            (hQ₁_irr.associated_of_dvd hQ₂_irr hdiv)
        have hQtr_x (r : ℕ) : ∀ j, ((bivarTranslate (r : K) (γ ^ r) Q).coeff j).natDegree ≤ dX :=
          fun j ↦ by
            rw [coeff_bivarTranslate]
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hQx j
        have hQtr_y (r : ℕ) : (bivarTranslate (r : K) (γ ^ r) Q).natDegree ≤ dY :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
            rw [coeff_bivarTranslate, Polynomial.coeff_eq_zero_of_natDegree_lt hj,
              Polynomial.zero_comp, mul_zero]
        set Z := (A r₁ ∩ A r₂).image fun s : ℕ ↦ ((s : K), (γ : K) ^ s)
        have hZ_card : Z.card = (A r₁ ∩ A r₂).card :=
          Finset.card_image_of_injective _ fun a b hab ↦
            Nat.cast_injective (Prod.mk.inj hab).1
        have hZ_sub : ∀ p ∈ Z, Q₁.evalEval p.1 p.2 = 0 ∧ Q₂.evalEval p.1 p.2 = 0 := by
          intro p hp
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hs₁, hs₂⟩ := Finset.mem_inter.mp hs
          have hm1 := (Finset.mem_filter.mp hs₁).2
          have hm2 := (Finset.mem_filter.mp hs₂).2
          have hev1 : ((bivarBakerDeriv β)^[0] Q).evalEval ((s + r₁ : ℕ) : K)
              ((γ : K) ^ (s + r₁)) = 0 :=
            (le_bivarMultAt_iff hβ hQirr.ne_zero ((s + r₁ : ℕ) : K)
              (pow_ne_zero _ γ.ne_zero) 1).mp hm1 0 Nat.zero_lt_one
          have hev2 : ((bivarBakerDeriv β)^[0] Q).evalEval ((s + r₂ : ℕ) : K)
              ((γ : K) ^ (s + r₂)) = 0 :=
            (le_bivarMultAt_iff hβ hQirr.ne_zero ((s + r₂ : ℕ) : K)
              (pow_ne_zero _ γ.ne_zero) 1).mp hm2 0 Nat.zero_lt_one
          simp only [Function.iterate_zero_apply, Nat.cast_add, pow_add] at hev1 hev2
          refine ⟨?_, ?_⟩
          · rw [show Q₁.evalEval (s : K) ((γ : K) ^ s) =
              Q.evalEval ((s : K) + r₁) ((γ : K) ^ r₁ * (γ : K) ^ s) from
              evalEval_bivarTranslate _ _ _ _ _, mul_comm ((γ : K) ^ r₁)]; exact hev1
          · rw [show Q₂.evalEval (s : K) ((γ : K) ^ s) =
              Q.evalEval ((s : K) + r₂) ((γ : K) ^ r₂ * (γ : K) ^ s) from
              evalEval_bivarTranslate _ _ _ _ _, mul_comm ((γ : K) ^ r₂)]; exact hev2
        rw [← hZ_card]
        exact PaperLib.NumberField.BakerThueMahler.card_common_zeros_le_two_mul_bideg
          hQ₁_irr.ne_zero hQ₂_irr.ne_zero hrel (hQtr_x r₁) (hQtr_x r₂) (hQtr_y r₁) (hQtr_y r₂)
          Z hZ_sub
      have hbonf := bonferroni_card_sum R A
      have hunion : ((Finset.range R).biUnion A).card ≤ S - R + 1 :=
        (Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ ↦
          Finset.filter_subset _ _)).trans (by simp [U])
      have hsum_pairs : ∑ r₁ ∈ Finset.range R, ∑ r₂ ∈ Finset.range r₁,
          (A r₁ ∩ A r₂).card ≤ ∑ r₁ ∈ Finset.range R, r₁ * D :=
        Finset.sum_le_sum fun r₁ hr₁ ↦ (Finset.sum_le_sum fun r₂ hr₂ ↦
          hpair r₁ hr₁ r₂ hr₂).trans (by simp)
      have htri : 2 * ∑ r₁ ∈ Finset.range R, r₁ = R * (R - 1) := by
        clear hsum_pairs hbonf hAr_bound
        induction R with
        | zero => simp
        | succ R ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          cases R
          · simp
          · simp; ring
      have hsum_Ar : R * F.card ≤ ∑ r ∈ Finset.range R, (A r).card + R * (R - 1) := by
        calc R * F.card = ∑ _r ∈ Finset.range R, F.card := by simp
          _ ≤ ∑ r ∈ Finset.range R, ((A r).card + (R - 1)) := Finset.sum_le_sum hAr_bound
          _ = _ := by rw [Finset.sum_add_distrib]; simp
      have h2B : 2 * (R * F.card) ≤ 2 * (S - R + 1) + R * (R - 1) * D + 2 * (R * (R - 1)) := by
        have hsp : 2 * ∑ r₁ ∈ Finset.range R, r₁ * D = R * (R - 1) * D := by
          rw [← Finset.sum_mul, ← mul_assoc, htri]
        nlinarith
      have hRB_nat : R * F.card ≤ S + R * (R - 1) * D := by
        have h1 : 2 * (S - R + 1) ≤ 2 * S := by omega
        have h2 : 2 * (R * (R - 1)) ≤ R * (R - 1) * D := by
          simpa [mul_comm, mul_assoc] using Nat.mul_le_mul_left (R * (R - 1)) hD2
        omega
      have hR_upper : (R - 1) ^ 2 * D ≤ S := by
        rw [show R - 1 = Nat.sqrt (S / D) from rfl, sq]
        exact (Nat.mul_le_mul_right D (Nat.sqrt_le (S / D))).trans (Nat.div_mul_le_self S D)
      have hR_lower : S ≤ R ^ 2 * D := by
        have hlt := Nat.lt_succ_sqrt (S / D)
        have hdiv : S < (S / D + 1) * D := by
          have := Nat.div_add_mod S D
          have := Nat.mod_lt S (by omega : 0 < D)
          nlinarith
        have hsq : S / D + 1 ≤ R * R := by simpa [R] using hlt
        exact le_of_lt (lt_of_lt_of_le hdiv (by rw [sq]; exact Nat.mul_le_mul_right D hsq))
      have hR_real : 0 < (R : ℝ) := by positivity
      have hRB_real : (R : ℝ) * F.card ≤ S + R * ((R : ℝ) - 1) * D := by
        have h1 : (R : ℝ) * F.card ≤ S + (R * (R - 1) * D : ℕ) := by exact_mod_cast hRB_nat
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hR1, Nat.cast_one] at h1
      have hB_div : (F.card : ℝ) ≤ (S : ℝ) / R + ((R : ℝ) - 1) * D := by
        rw [← le_div_iff₀' hR_real] at hRB_real
        calc (F.card : ℝ) ≤ ((S : ℝ) + R * ((R : ℝ) - 1) * D) / R := hRB_real
          _ = (S : ℝ) / R + ((R : ℝ) - 1) * D := by field_simp [hR_real.ne']
      have h1 : ((S : ℝ) / R) ^ 2 ≤ (S : ℝ) * D := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hR_real)]
        have hR_low_r : (S : ℝ) ≤ (R : ℝ) ^ 2 * D := by exact_mod_cast hR_lower
        calc (S : ℝ) ^ 2 = S * S := sq _
          _ ≤ (S : ℝ) * ((R : ℝ) ^ 2 * D) := mul_le_mul_of_nonneg_left hR_low_r (by positivity)
          _ = (S : ℝ) * D * (R : ℝ) ^ 2 := by ring
      have h2 : (((R : ℝ) - 1) * D) ^ 2 ≤ (S : ℝ) * D := by
        have hR_up_r : ((R : ℝ) - 1) ^ 2 * D ≤ (S : ℝ) := by
          have hsub_r : (((R - 1) ^ 2 * D : ℕ) : ℝ) ≤ S := by exact_mod_cast hR_upper
          push_cast [Nat.cast_sub hR1] at hsub_r
          exact hsub_r
        calc (((R : ℝ) - 1) * D) ^ 2 = ((R : ℝ) - 1) ^ 2 * D * D := by ring
          _ ≤ (S : ℝ) * D := mul_le_mul_of_nonneg_right hR_up_r (by positivity)
      have hrt1 : (S : ℝ) / R ≤ Real.sqrt ((S : ℝ) * D) := Real.le_sqrt_of_sq_le h1
      have hrt2 : ((R : ℝ) - 1) * D ≤ Real.sqrt ((S : ℝ) * D) := Real.le_sqrt_of_sq_le h2
      have hSD_eq : (S : ℝ) * D = 2 * (S : ℝ) * dX * dY := by dsimp [D]; push_cast; ring
      rw [hSD_eq] at hrt1 hrt2
      linarith
  have hm_real : (∑ s ∈ Finset.range S, mfn s : ℝ) ≤ F.card + 2 * dX * dY := by
    exact_mod_cast hdecomp
  have hgoal : (∑ s ∈ Finset.range S, mfn s : ℝ) ≤
      2 * (dX : ℝ) * dY + 2 * Real.sqrt (2 * (S : ℝ) * dX * dY) := by linarith
  simpa [mfn, dX, dY] using hgoal

private lemma real_bivar_sum_bound {n : ℕ} (L M S T : ℕ) (hT : 1 ≤ T)
    (a b m : Fin n → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : ∑ i, a i ≤ L) (hb : ∑ i, b i ≤ M)
    (hm : ∀ i, m i ≤ a i + b i + 2 * a i * b i + 2 * Real.sqrt (2 * (S : ℝ) * a i * b i))
    (hST : (S * T : ℝ) ≤ ∑ i, m i) :
    (S * T : ℝ) < 12 * ((L : ℝ) + 1) * ((M : ℝ) + 1) := by
  have hCS : ∑ i : Fin n, Real.sqrt (a i * b i) ≤ Real.sqrt ((L : ℝ) * M) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (b i))
    have hprod_eq : ∑ i : Fin n, Real.sqrt (a i) * Real.sqrt (b i) =
        ∑ i : Fin n, Real.sqrt (a i * b i) :=
      Finset.sum_congr rfl fun i _ ↦ (Real.sqrt_mul (ha0 i) (b i)).symm
    rw [hprod_eq] at hsq
    have hx : ∑ i : Fin n, Real.sqrt (a i) ^ 2 ≤ L := by
      simpa [Real.sq_sqrt (ha0 _)] using ha
    have hy : ∑ i : Fin n, Real.sqrt (b i) ^ 2 ≤ M := by
      simpa [Real.sq_sqrt (hb0 _)] using hb
    exact hsq.trans (mul_le_mul hx hy (by positivity) (by positivity))
  have hD_prod : ∑ i : Fin n, a i * b i ≤ (L : ℝ) * M := by
    have h1 : ∑ i : Fin n, a i * b i ≤ (∑ i : Fin n, a i) * ∑ j : Fin n, b j := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hb0 j) hi) (ha0 i)
    exact h1.trans (mul_le_mul ha hb (Finset.sum_nonneg fun j _ ↦ hb0 j) (by positivity))
  have hsqrt_split (i : Fin n) :
      2 * Real.sqrt (2 * (S : ℝ) * a i * b i) =
        2 * Real.sqrt (2 * (S : ℝ)) * Real.sqrt (a i * b i) := by
    rw [show 2 * (S : ℝ) * a i * b i = (2 * (S : ℝ)) * (a i * b i) by ring,
      Real.sqrt_mul (mul_nonneg zero_le_two (Nat.cast_nonneg S)), mul_assoc]
  have hsum_m : ∑ i : Fin n, m i ≤
      (L : ℝ) + M + 2 * (L : ℝ) * M + 2 * Real.sqrt (2 * (S : ℝ) * (L : ℝ) * M) := by
    refine (Finset.sum_le_sum fun i _ ↦ hm i).trans ?_
    have hexp : ∑ i : Fin n, (a i + b i + 2 * a i * b i +
        2 * Real.sqrt (2 * (S : ℝ) * a i * b i)) =
        ∑ i, a i + ∑ i, b i + 2 * ∑ i, a i * b i +
          2 * Real.sqrt (2 * (S : ℝ)) * ∑ i, Real.sqrt (a i * b i) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · congr 1; simp_rw [Finset.mul_sum, mul_assoc]
      · simp_rw [hsqrt_split, Finset.mul_sum]
    rw [hexp]
    have hrt : 2 * Real.sqrt (2 * (S : ℝ)) * Real.sqrt ((L : ℝ) * M) =
        2 * Real.sqrt (2 * (S : ℝ) * (L : ℝ) * M) := by
      rw [show 2 * (S : ℝ) * (L : ℝ) * M = (2 * (S : ℝ)) * ((L : ℝ) * M) by ring,
        Real.sqrt_mul (mul_nonneg zero_le_two (Nat.cast_nonneg S)), mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hCS (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (2 * S))]
  set X : ℝ := ((L : ℝ) + 1) * ((M : ℝ) + 1)
  set W : ℝ := (S : ℝ) * T
  have hX1 : 1 ≤ X := by nlinarith [show (0 : ℝ) ≤ L from by positivity,
    show (0 : ℝ) ≤ M from by positivity]
  have hS_le_W : (S : ℝ) ≤ W := by
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith [show (0 : ℝ) ≤ S from by positivity]
  have hW_le : W ≤ 2 * X + 2 * Real.sqrt (2 * W * X) := by
    have _h1 : (L : ℝ) + M + 2 * (L : ℝ) * M ≤ 2 * X := by dsimp [X]; nlinarith
    have h2 : Real.sqrt (2 * (S : ℝ) * (L : ℝ) * M) ≤ Real.sqrt (2 * W * X) :=
      Real.sqrt_le_sqrt (by
        have _hLM : (L : ℝ) * M ≤ X := by dsimp [X]; nlinarith
        nlinarith [show (0 : ℝ) ≤ S from by positivity, show (0 : ℝ) ≤ L * M from by positivity])
    linarith
  by_contra hge; push Not at hge
  have hsq : (W - 2 * X) ^ 2 ≤ 8 * W * X := by
    have h0 : 0 ≤ W - 2 * X := by linarith
    have h1 : (W - 2 * X) ^ 2 ≤ (2 * Real.sqrt (2 * W * X)) ^ 2 :=
      pow_le_pow_left₀ h0 (by linarith) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    linarith
  nlinarith

/-- **Multi-point $\mathbb{G}_a \times \mathbb{G}_m$ zero estimate (Tijdeman--Loher--Masser)**:
over a field $K$ of characteristic $0$, let $\beta \ne 0$, $\gamma \in K^\times$ satisfy
$\gamma^k \ne 1$ for $1 \le k < S$, and $P \in K[X][Y]$ be a nonzero bivariate polynomial with
$\deg_X(P) \le L$ and $\deg_Y(P) \le M$. If
`((bivarBakerDeriv β)^[t] P).evalEval (s : K) ((γ : K) ^ s) = 0` for all $s < S$ and
$t < T$, then $S \cdot T < 12 (L + 1)(M + 1)$. -/
theorem gaGm_bivar_zero_estimate [CharZero K] {β : K} (hβ : β ≠ 0) {γ : Kˣ} {L M S T : ℕ}
    (hγ : ∀ k : ℕ, 1 ≤ k → k < S → (γ : K) ^ k ≠ 1)
    {P : Polynomial K[X]} (hP : P ≠ 0) (hPx : ∀ j, (P.coeff j).natDegree ≤ L)
    (hPy : P.natDegree ≤ M)
    (hvan : ∀ s < S, ∀ t < T, ((bivarBakerDeriv β)^[t] P).evalEval (s : K) ((γ : K) ^ s) = 0) :
    S * T < 12 * (L + 1) * (M + 1) := by
  classical
  rcases eq_or_ne S 0 with rfl | _hS0
  · rw [zero_mul]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos L)) (Nat.succ_pos M)
  rcases eq_or_ne T 0 with rfl | hT0
  · rw [mul_zero]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos L)) (Nat.succ_pos M)
  set f := UniqueFactorizationMonoid.factors P
  have h0_mem : (0 : Polynomial K[X]) ∉ f := fun h ↦
    (UniqueFactorizationMonoid.irreducible_of_factor _ h).ne_zero rfl
  have hsum_mult : S * T ≤ ∑ i : Fin f.toList.length,
      ∑ s ∈ Finset.range S,
        bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) f.toList[i] := by
    have hpt (s : ℕ) (hs : s < S) :
        T ≤ bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) P :=
      (le_bivarMultAt_iff hβ hP (s : K) (pow_ne_zero s γ.ne_zero) T).mpr (hvan s hs)
    calc S * T = ∑ _s ∈ Finset.range S, T := by simp
      _ ≤ ∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
            (pow_ne_zero s γ.ne_zero) P := Finset.sum_le_sum fun s hs ↦
              hpt s (Finset.mem_range.mp hs)
      _ = ∑ s ∈ Finset.range S, ∑ i : Fin f.toList.length,
            bivarMultAt β (s : K) ((γ : K) ^ s) (pow_ne_zero s γ.ne_zero) f.toList[i] := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [bivarMultAt_factors hβ hP, multiset_map_sum_eq_sum_list]
      _ = _ := Finset.sum_comm
  have hdegY_sum : ∑ i : Fin f.toList.length, f.toList[i].natDegree ≤ M := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
    have hprod_deg : ∀ g : Multiset (Polynomial K[X]), (0 ∉ g) →
        g.prod.natDegree = (g.map Polynomial.natDegree).sum := by
      intro g hg
      induction g using Multiset.induction with
      | empty => simp
      | @cons q g ih =>
        have hq0 : q ≠ 0 := fun h ↦ hg (by simp [h])
        have hg0 : g.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ hg (Multiset.mem_cons_of_mem h)
        rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          Polynomial.natDegree_mul hq0 hg0, ih fun h ↦ hg (Multiset.mem_cons_of_mem h)]
    have hu_deg : (u : Polynomial K[X]).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [← hu, Polynomial.natDegree_mul (Multiset.prod_ne_zero h0_mem) u.ne_zero, hu_deg, add_zero,
      hprod_deg f h0_mem, multiset_map_sum_eq_sum_list] at hPy
    exact hPy
  have hdegX_sum : ∑ i : Fin f.toList.length,
      (Polynomial.Bivariate.swap f.toList[i]).natDegree ≤ L := by
    have hLx : (Polynomial.Bivariate.swap P).natDegree ≤ L := (swap_natDegree_le_iff P L).mpr hPx
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hP
    have hsw_ne : ∀ A : Polynomial K[X], A ≠ 0 → Polynomial.Bivariate.swap A ≠ 0 := fun A hA h ↦
      hA ((Polynomial.Bivariate.swap (R := K)).injective (h.trans (map_zero _).symm))
    have hprod_deg : ∀ g : Multiset (Polynomial K[X]), (0 ∉ g) →
        (Polynomial.Bivariate.swap g.prod).natDegree =
          (g.map fun Q ↦ (Polynomial.Bivariate.swap Q).natDegree).sum := by
      intro g hg
      induction g using Multiset.induction with
      | empty => simp
      | @cons q g ih =>
        have hq0 : q ≠ 0 := fun h ↦ hg (by simp [h])
        have hg0 : g.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦ hg (Multiset.mem_cons_of_mem h)
        rw [Multiset.prod_cons, map_mul, Multiset.map_cons, Multiset.sum_cons,
          Polynomial.natDegree_mul (hsw_ne q hq0) (hsw_ne g.prod hg0),
          ih fun h ↦ hg (Multiset.mem_cons_of_mem h)]
    have hu_deg : (Polynomial.Bivariate.swap (u : Polynomial K[X])).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit
        ((Polynomial.Bivariate.swap (R := K)).toRingHom.isUnit_map u.isUnit)
    rw [← hu, map_mul, Polynomial.natDegree_mul (hsw_ne _ (Multiset.prod_ne_zero h0_mem))
      (hsw_ne _ u.ne_zero), hu_deg, add_zero, hprod_deg f h0_mem,
      multiset_map_sum_eq_sum_list] at hLx
    exact hLx
  have hQ_bound (idx : Fin f.toList.length) :
      (∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
        (pow_ne_zero s γ.ne_zero) f.toList[idx] : ℝ) ≤
        ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) +
          (f.toList[idx].natDegree : ℝ) +
          2 * ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) *
            (f.toList[idx].natDegree : ℝ) +
          2 * Real.sqrt (2 * (S : ℝ) * ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) *
            (f.toList[idx].natDegree : ℝ)) := by
    have hQirr : Irreducible f.toList[idx] := UniqueFactorizationMonoid.irreducible_of_factor _
      (Multiset.mem_toList.mp (List.getElem_mem idx.isLt))
    by_cases hQY : f.toList[idx] ∣ Polynomial.X
    · have h0 : (∑ s ∈ Finset.range S, (bivarMultAt β (s : K) ((γ : K) ^ s)
          (pow_ne_zero s γ.ne_zero) f.toList[idx] : ℝ)) = 0 := by
        rw [← Nat.cast_sum, bivarMultAt_case_dvd_X hβ hQirr hQY (γ := γ) (S := S), Nat.cast_zero]
      rw [h0]; positivity
    · by_cases hdX0 : (Polynomial.Bivariate.swap f.toList[idx]).natDegree = 0
      · have h1 : (∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
            (pow_ne_zero s γ.ne_zero) f.toList[idx] : ℝ) ≤ (f.toList[idx].natDegree : ℝ) := by
          exact_mod_cast bivarMultAt_case_degX_zero hβ hγ hQirr hdX0
        linarith [show (0 : ℝ) ≤ ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) +
          2 * ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) *
            (f.toList[idx].natDegree : ℝ) +
          2 * Real.sqrt (2 * (S : ℝ) * ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) *
            (f.toList[idx].natDegree : ℝ)) by positivity]
      · by_cases hdY0 : f.toList[idx].natDegree = 0
        · have h1 : (∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
              (pow_ne_zero s γ.ne_zero) f.toList[idx] : ℝ) ≤
              ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) := by
            exact_mod_cast bivarMultAt_case_degY_zero hQirr hdY0
          linarith [show (0 : ℝ) ≤ (f.toList[idx].natDegree : ℝ) +
            2 * ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) *
              (f.toList[idx].natDegree : ℝ) +
            2 * Real.sqrt (2 * (S : ℝ) * ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) *
              (f.toList[idx].natDegree : ℝ)) by positivity]
        · have h1 := bivarMultAt_case_pos hβ (γ := γ) (S := S) hQirr hQY
            (Nat.pos_of_ne_zero hdX0) (Nat.pos_of_ne_zero hdY0)
          linarith [show (0 : ℝ) ≤ ((Polynomial.Bivariate.swap f.toList[idx]).natDegree : ℝ) +
            (f.toList[idx].natDegree : ℝ) by positivity]
  have hreal := real_bivar_sum_bound L M S T (Nat.pos_of_ne_zero hT0)
    (fun i ↦ ((Polynomial.Bivariate.swap f.toList[i]).natDegree : ℝ))
    (fun i ↦ (f.toList[i].natDegree : ℝ))
    (fun i ↦ (∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
      (pow_ne_zero s γ.ne_zero) f.toList[i] : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)
    (by exact_mod_cast hdegX_sum) (by exact_mod_cast hdegY_sum) hQ_bound
    (by
      have h1 : ((S * T : ℕ) : ℝ) ≤ ∑ i : Fin f.toList.length,
          ((∑ s ∈ Finset.range S, bivarMultAt β (s : K) ((γ : K) ^ s)
            (pow_ne_zero s γ.ne_zero) f.toList[i] : ℕ) : ℝ) := by exact_mod_cast hsum_mult
      simpa only [Nat.cast_sum, Nat.cast_mul] using h1)
  exact_mod_cast hreal

end MultiPointZeroEstimate

section Examples

/- Non-vacuity witnesses for `bakerDeriv`, `tijdeman_single_point_multiplicity_lt`,
and `gaGm_bivar_zero_estimate` over `ℚ`. -/

example :
    bakerDeriv ![2, 3] (MvPolynomial.X 0 * MvPolynomial.X (Fin.succ 0) :
        MvPolynomial (Fin 3) ℚ) =
      MvPolynomial.X (Fin.succ 0) + 2 * MvPolynomial.X 0 * MvPolynomial.X (Fin.succ 0) := by
  rw [Derivation.leibniz, bakerDeriv_X_zero, bakerDeriv_X_succ, smul_eq_mul, smul_eq_mul,
    show (![2, 3] : Fin 2 → ℚ) 0 = 2 from rfl,
    show (MvPolynomial.C (2 : ℚ) : MvPolynomial (Fin 3) ℚ) = 2 from map_ofNat _ 2]
  ring

example : (1 : ℕ) < (0 + 1) * (1 + 1) :=
  tijdeman_single_point_multiplicity_lt (K := ℚ) (β := 1) one_ne_zero (L := 0) (M := 1) (T := 1)
    (P := Polynomial.X - Polynomial.C 1) (Polynomial.X_sub_C_ne_zero 1)
    (fun j ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> simp)
    (by rw [Polynomial.natDegree_X_sub_C])
    (x₀ := (0 : ℚ)) (y₀ := (1 : ℚ)) one_ne_zero fun t ht ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      simp

example : 2 * 1 < 12 * (0 + 1) * (2 + 1) :=
  gaGm_bivar_zero_estimate (K := ℚ) (β := 1) one_ne_zero
    (γ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩) (L := 0) (M := 2) (S := 2) (T := 1)
    (fun k hk1 hk2 ↦ by
      obtain rfl : k = 1 := by omega
      change (2 : ℚ) ^ 1 ≠ 1
      norm_num)
    (P := (Polynomial.X - Polynomial.C (Polynomial.C 1)) *
      (Polynomial.X - Polynomial.C (Polynomial.C 2)))
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
    (fun j ↦ by
      rw [Polynomial.coeff_mul]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _ ↦ ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_X,
        Polynomial.coeff_C, Polynomial.coeff_C]
      split_ifs <;> simp)
    (by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C])
    fun s hs t ht ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp

end Examples

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
