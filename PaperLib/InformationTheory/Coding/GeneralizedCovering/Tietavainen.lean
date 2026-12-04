module

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.RingTheory.Binomial
public import TauCeti.InformationTheory.Coding.Krawtchouk

import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Real Krawtchouk Polynomials and Tietäväinen's Dual-Distance Covering Bound

This module develops real binomial coefficients, real $q$-ary Krawtchouk polynomials
$K_k(X; n, q) \in \mathbb{R}[X]$, their minimal real roots $x(k, n; q)$, coset Krawtchouk moment
vanishing, polynomial coset quadrature, and Tietäväinen's dual-distance upper bound on the
covering radius of a linear code on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Real binomial coefficients, real Krawtchouk polynomials, and minimal roots**:
   `Ring.choose_real_eq_prod_div_factorial`, `CodingTheory.realKrawtchoukPoly`, evaluation bridge
   `CodingTheory.realKrawtchoukPoly_eval_natCast` to `TauCeti.krawtchouk`, and
   `CodingTheory.krawtchoukMinRoot`.
2. **Degree, discrete orthogonality, and root localization in `(0, n)`**:
   `CodingTheory.coeff_realKrawtchoukPoly_self`, `CodingTheory.natDegree_realKrawtchoukPoly`,
   `CodingTheory.degree_realKrawtchoukPoly`, `CodingTheory.leadingCoeff_realKrawtchoukPoly`,
   discrete orthogonality `CodingTheory.sum_choose_mul_eval_realKrawtchoukPoly_mul`, finiteness
   and nonemptiness of real roots, attainment at `CodingTheory.krawtchoukMinRoot`, and strict
   `(0, n)` bounds.
3. **Explicit linear ($k = 1$) and quadratic ($k = 2$) Krawtchouk roots**:
   `CodingTheory.realKrawtchoukPoly_one_eval`, `CodingTheory.krawtchoukMinRoot_one_eq`,
   `CodingTheory.realKrawtchoukPoly_two_eval`, `CodingTheory.krawtchoukMinRoot_two_eq`, and
   `CodingTheory.krawtchoukMinRoot_two_le`.
4. **Coset Krawtchouk moment vanishing and polynomial quadrature**:
   `CodingTheory.sum_krawtchouk_hammingDist_eq_zero`,
   `CodingTheory.sum_eval_realKrawtchoukPoly_hammingDist_eq_zero`, and
   `CodingTheory.sum_eval_hammingDist_div_card_eq`.
5. **Tietäväinen's dual-distance covering bound and concrete witnesses**:
   even/general bound `CodingTheory.coveringRadius_le_krawtchoukMinRoot_of_two_mul_le_dual` (and
   `CodingTheory.coveringRadius_le_krawtchoukMinRoot_of_dual_eq_two_mul`), shortened odd bound
   `CodingTheory.coveringRadius_le_krawtchoukMinRoot_sub_one_of_two_mul_add_one_le_dual` (with
   `2 * u + 1` and `2 * v - 1` specializations), non-vacuity witness
   `CodingTheory.tietavainen_witness_extendedBinaryHammingCode_three`, and sharpness witness
   `CodingTheory.tietavainen_sharpness_binaryHammingCode_three`.

## Main declarations

* `Ring.choose_real_eq_prod_div_factorial`.
* `CodingTheory.realKrawtchoukPoly`, `CodingTheory.realKrawtchoukPoly_def`,
  `CodingTheory.realKrawtchoukPoly_zero`, `CodingTheory.realKrawtchoukPoly_eval`,
  `CodingTheory.realKrawtchoukPoly_eval_natCast`, `CodingTheory.krawtchoukMinRoot`,
  `CodingTheory.krawtchoukMinRoot_def`.
* `CodingTheory.coeff_realKrawtchoukPoly_self`, `CodingTheory.natDegree_realKrawtchoukPoly`,
  `CodingTheory.degree_realKrawtchoukPoly`, `CodingTheory.realKrawtchoukPoly_ne_zero`,
  `CodingTheory.leadingCoeff_realKrawtchoukPoly`,
  `CodingTheory.sum_choose_mul_eval_realKrawtchoukPoly_mul`,
  `CodingTheory.mem_Ioo_of_realKrawtchoukPoly_eval_eq_zero`,
  `CodingTheory.finite_setOf_realKrawtchoukPoly_eval_eq_zero`,
  `CodingTheory.bddBelow_setOf_realKrawtchoukPoly_eval_eq_zero`,
  `CodingTheory.nonempty_setOf_realKrawtchoukPoly_eval_eq_zero`,
  `CodingTheory.realKrawtchoukPoly_eval_krawtchoukMinRoot`,
  `CodingTheory.krawtchoukMinRoot_le_of_eval_eq_zero`,
  `CodingTheory.krawtchoukMinRoot_pos`, `CodingTheory.krawtchoukMinRoot_lt_natCast`.
* `CodingTheory.realKrawtchoukPoly_one_eval`, `CodingTheory.krawtchoukMinRoot_one_eq`,
  `CodingTheory.realKrawtchoukPoly_two_eval`, `CodingTheory.krawtchoukMinRoot_two_eq`,
  `CodingTheory.krawtchoukMinRoot_two_le`.
* `CodingTheory.sum_krawtchouk_hammingDist_eq_zero`,
  `CodingTheory.sum_eval_realKrawtchoukPoly_hammingDist_eq_zero`,
  `CodingTheory.sum_eval_hammingDist_div_card_eq`.
* `CodingTheory.coveringRadius_le_krawtchoukMinRoot_of_two_mul_le_dual`,
  `CodingTheory.coveringRadius_le_krawtchoukMinRoot_of_dual_eq_two_mul`,
  `CodingTheory.coveringRadius_le_krawtchoukMinRoot_sub_one_of_two_mul_add_one_le_dual`,
  `CodingTheory.coveringRadius_le_krawtchoukMinRoot_sub_one_of_dual_eq_two_mul_add_one`,
  `CodingTheory.coveringRadius_le_krawtchoukMinRoot_sub_one_of_dual_eq_two_mul_sub_one`.
* `CodingTheory.tietavainen_witness_extendedBinaryHammingCode_three`,
  `CodingTheory.tietavainen_sharpness_binaryHammingCode_three`.
-/

@[expose] public section

open Finset Polynomial

namespace Ring

private lemma descPochhammer_smeval_real_eq_prod (x : ℝ) (j : ℕ) :
    (descPochhammer ℤ j).smeval x = ∏ m ∈ Finset.range j, (x - m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

/-- Falling-factorial formula for the real binomial coefficient
$\binom{x}{j} = \frac{\prod_{m = 0}^{j - 1} (x - m)}{j!}$. -/
theorem choose_real_eq_prod_div_factorial (x : ℝ) (j : ℕ) :
    Ring.choose x j = (∏ m ∈ Finset.range j, (x - m)) / j.factorial := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x j
  rw [descPochhammer_smeval_real_eq_prod, nsmul_eq_mul] at h
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  exact eq_div_of_mul_eq hfac (by linarith)

end Ring

namespace CodingTheory

open TauCeti

/-! ### 1. Real Krawtchouk Polynomials and Minimal Roots -/

section RealKrawtchoukDefs

/-- The real $q$-ary Krawtchouk polynomial $K_k(X; n, q) \in \mathbb{R}[X]$ of degree $k$,
ambient length $n$, and alphabet parameter $q$, defined via falling-factorial binomial polynomials
`Ring.choose`. Note the argument order `(q n k)` matching `TauCeti.krawtchouk`. -/
noncomputable def realKrawtchoukPoly (q n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j)) *
      Ring.choose Polynomial.X j *
      Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)

/-- Definitional expansion of `CodingTheory.realKrawtchoukPoly`. -/
theorem realKrawtchoukPoly_def (q n k : ℕ) :
    realKrawtchoukPoly q n k =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j)) *
          Ring.choose Polynomial.X j *
          Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j) :=
  rfl

/-- At degree `k = 0`, `realKrawtchoukPoly q n 0` is the constant polynomial `1`. -/
@[simp]
theorem realKrawtchoukPoly_zero (q n : ℕ) : realKrawtchoukPoly q n 0 = 1 := by
  simp [realKrawtchoukPoly_def]

private lemma eval_finsetSum {ι' : Type*} (s : Finset ι') (f : ι' → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise evaluation of `realKrawtchoukPoly q n k` at `x : ℝ` in terms of real binomial
coefficients `Ring.choose`. -/
theorem realKrawtchoukPoly_eval (q n k : ℕ) (x : ℝ) :
    (realKrawtchoukPoly q n k).eval x =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j) *
          Ring.choose x j * Ring.choose ((n : ℝ) - x) (k - j) := by
  rw [realKrawtchoukPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hevalX : (Ring.choose (Polynomial.X : Polynomial ℝ) j).eval x = Ring.choose x j := by
    simpa using Ring.map_choose (Polynomial.evalRingHom x) (Polynomial.X : Polynomial ℝ) j
  have hevalSub :
      (Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)).eval x =
        Ring.choose ((n : ℝ) - x) (k - j) := by
    have h := Ring.map_choose (Polynomial.evalRingHom x)
      (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)
    rwa [Polynomial.coe_evalRingHom, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X] at h
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hevalX, hevalSub]

/-- Evaluating `realKrawtchoukPoly q n k` at a natural number `i ≤ n` recovers the integer
Krawtchouk value `TauCeti.krawtchouk q n k i` cast to `ℝ`. -/
@[simp]
theorem realKrawtchoukPoly_eval_natCast (q : ℕ) {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    (realKrawtchoukPoly q n k).eval (i : ℝ) = (krawtchouk q n k i : ℝ) := by
  rw [realKrawtchoukPoly_eval, krawtchouk_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (n : ℝ) - (i : ℝ) = ((n - i : ℕ) : ℝ) := (Nat.cast_sub hi).symm
  rw [hsub, Ring.choose_natCast, Ring.choose_natCast]
  push_cast
  ring

/-- The minimal real root $x(k, n; q) = \inf\{x \in \mathbb{R} : K_k(x; n, q) = 0\}$ of
`realKrawtchoukPoly q n k`. Note that the argument order `(q n k)` matches `TauCeti.krawtchouk`
and `CodingTheory.realKrawtchoukPoly` (corresponding to $x(k, n; q)$ in coding-theory notation). -/
noncomputable def krawtchoukMinRoot (q n k : ℕ) : ℝ :=
  sInf {x : ℝ | (realKrawtchoukPoly q n k).eval x = 0}

/-- Definitional expansion of `CodingTheory.krawtchoukMinRoot`. -/
theorem krawtchoukMinRoot_def (q n k : ℕ) :
    krawtchoukMinRoot q n k = sInf {x : ℝ | (realKrawtchoukPoly q n k).eval x = 0} :=
  rfl

end RealKrawtchoukDefs

/-! ### 2. Degree, Discrete Orthogonality, and Root Localization -/

section DegreeAndOrthogonality

private lemma factorial_smul_ringChoose_X_real (m : ℕ) :
    (m.factorial : ℝ) • Ring.choose (Polynomial.X : Polynomial ℝ) m = descPochhammer ℝ m := by
  rw [Nat.cast_smul_eq_nsmul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    ← Polynomial.eval₂_smulOneHom_eq_smeval, RingHom.eq_intCast' RingHom.smulOneHom]
  have hX : (Polynomial.X : Polynomial ℝ) =
      (Polynomial.mapRingHom (Int.castRingHom ℝ)) Polynomial.X := by simp
  rw [hX, Polynomial.eval₂_intCastRingHom_X]
  simp [descPochhammer_map]

private lemma ringChoose_X_eq_C_inv_mul_descPochhammer (m : ℕ) :
    Ring.choose (Polynomial.X : Polynomial ℝ) m =
      Polynomial.C ((m.factorial : ℝ)⁻¹) * descPochhammer ℝ m := by
  have h := factorial_smul_ringChoose_X_real m
  rw [Polynomial.smul_eq_C_mul] at h
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  calc
    Ring.choose (Polynomial.X : Polynomial ℝ) m =
        Polynomial.C ((m.factorial : ℝ)⁻¹) *
          (Polynomial.C (m.factorial : ℝ) * Ring.choose (Polynomial.X : Polynomial ℝ) m) := by
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hfac, Polynomial.C_1, one_mul]
    _ = Polynomial.C ((m.factorial : ℝ)⁻¹) * descPochhammer ℝ m := by rw [h]

private lemma natDegree_ringChoose_X_real (m : ℕ) :
    (Ring.choose (Polynomial.X : Polynomial ℝ) m).natDegree = m := by
  have hfac : (m.factorial : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [ringChoose_X_eq_C_inv_mul_descPochhammer, Polynomial.natDegree_C_mul hfac,
    descPochhammer_natDegree ℝ m]

private lemma coeff_ringChoose_X_self (m : ℕ) :
    (Ring.choose (Polynomial.X : Polynomial ℝ) m).coeff m = (m.factorial : ℝ)⁻¹ := by
  rw [ringChoose_X_eq_C_inv_mul_descPochhammer, Polynomial.coeff_C_mul]
  have hl : (descPochhammer ℝ m).coeff m = 1 := by
    have hm := (monic_descPochhammer ℝ m).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPochhammer_natDegree ℝ m] at hm
  rw [hl, mul_one]

private lemma ringChoose_C_sub_X_eq_comp (n m : ℕ) :
    Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) m =
      (Ring.choose (Polynomial.X : Polynomial ℝ) m).comp (Polynomial.C (n : ℝ) - Polynomial.X) := by
  let φ : Polynomial ℝ →ₐ[ℝ] Polynomial ℝ := Polynomial.aeval (Polynomial.C (n : ℝ) - Polynomial.X)
  have h := Ring.map_choose φ (Polynomial.X : Polynomial ℝ) m
  rw [Polynomial.aeval_X] at h
  exact h.symm

private lemma natDegree_C_sub_X (n : ℕ) :
    (Polynomial.C (n : ℝ) - Polynomial.X).natDegree = 1 := by
  have heq : Polynomial.C (n : ℝ) - Polynomial.X = -(Polynomial.X - Polynomial.C (n : ℝ)) := by
    ring
  rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

private lemma leadingCoeff_C_sub_X (n : ℕ) :
    (Polynomial.C (n : ℝ) - Polynomial.X).leadingCoeff = -1 := by
  have heq : Polynomial.C (n : ℝ) - Polynomial.X = -(Polynomial.X - Polynomial.C (n : ℝ)) := by
    ring
  rw [heq, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]

private lemma natDegree_ringChoose_C_sub_X (n m : ℕ) :
    (Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) m).natDegree = m := by
  rw [ringChoose_C_sub_X_eq_comp, Polynomial.natDegree_comp, natDegree_ringChoose_X_real,
    natDegree_C_sub_X, mul_one]

private lemma coeff_ringChoose_C_sub_X_self (n m : ℕ) :
    (Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) m).coeff m =
      (-1 : ℝ) ^ m * (m.factorial : ℝ)⁻¹ := by
  have hlead :
      (Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) m).leadingCoeff =
        (-1 : ℝ) ^ m * (m.factorial : ℝ)⁻¹ := by
    rw [ringChoose_C_sub_X_eq_comp,
      Polynomial.leadingCoeff_comp (by rw [natDegree_C_sub_X]; exact one_ne_zero),
      leadingCoeff_C_sub_X, ← Polynomial.coeff_natDegree, natDegree_ringChoose_X_real,
      coeff_ringChoose_X_self, mul_comm]
  rwa [← Polynomial.coeff_natDegree, natDegree_ringChoose_C_sub_X] at hlead

private lemma natDegree_realKrawtchoukPoly_le (q n k : ℕ) :
    (realKrawtchoukPoly q n k).natDegree ≤ k := by
  rw [realKrawtchoukPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine Polynomial.natDegree_mul_le.trans ?_
  refine (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl).trans ?_
  rw [Polynomial.natDegree_C, zero_add, natDegree_ringChoose_X_real,
    natDegree_ringChoose_C_sub_X]
  omega

/-- The coefficient of $X^k$ in `realKrawtchoukPoly q n k` is $(-q)^k / k!$. -/
theorem coeff_realKrawtchoukPoly_self (q n k : ℕ) :
    (realKrawtchoukPoly q n k).coeff k = (-(q : ℝ)) ^ k / k.factorial := by
  rw [realKrawtchoukPoly_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (Polynomial.C ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j)) *
        Ring.choose Polynomial.X j *
        Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)).coeff k =
      ((-1 : ℝ) ^ k / k.factorial) *
        ((k.choose j : ℝ) * 1 ^ j * ((q : ℝ) - 1) ^ (k - j)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have hprod :
        (Ring.choose (Polynomial.X : Polynomial ℝ) j *
          Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)).coeff k =
        (j.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ)⁻¹) := by
      have hd1 : (Ring.choose (Polynomial.X : Polynomial ℝ) j).natDegree = j :=
        natDegree_ringChoose_X_real j
      have hd2 : (Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)).natDegree = k - j :=
        natDegree_ringChoose_C_sub_X n (k - j)
      have hk_eq : k = (Ring.choose (Polynomial.X : Polynomial ℝ) j).natDegree +
          (Ring.choose (Polynomial.C (n : ℝ) - Polynomial.X) (k - j)).natDegree := by
        rw [hd1, hd2]
        omega
      nth_rw 2 [hk_eq]
      rw [Polynomial.coeff_mul_degree_add_degree, ← Polynomial.coeff_natDegree,
        ← Polynomial.coeff_natDegree, hd1, hd2, coeff_ringChoose_X_self,
        coeff_ringChoose_C_sub_X_self]
    rw [hprod]
    have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hkjm : ((k - j).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    have hinv : (j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹ =
        (k.choose j : ℝ) / (k.factorial : ℝ) := by
      rw [eq_div_iff hkf]
      calc
        (j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹ * (k.factorial : ℝ)
            = (j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹ *
                ((k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by
              rw [hchoose]
        _ = ((j.factorial : ℝ)⁻¹ * (j.factorial : ℝ)) *
              (((k - j).factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)) * (k.choose j : ℝ) := by ring
        _ = (k.choose j : ℝ) := by rw [inv_mul_cancel₀ hjf, inv_mul_cancel₀ hkjm]; ring
    calc
      (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j) *
          ((j.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ)⁻¹))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) *
              ((j.factorial : ℝ)⁻¹ * ((k - j).factorial : ℝ)⁻¹) *
              ((q : ℝ) - 1) ^ (k - j) := by ring
      _ = (-1 : ℝ) ^ k * ((k.choose j : ℝ) / (k.factorial : ℝ)) *
            ((q : ℝ) - 1) ^ (k - j) := by rw [hsign, hinv]
      _ = ((-1 : ℝ) ^ k / k.factorial) *
            ((k.choose j : ℝ) * 1 ^ j * ((q : ℝ) - 1) ^ (k - j)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom :
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 1 ^ j * ((q : ℝ) - 1) ^ (k - j) =
        (q : ℝ) ^ k := by
    have h := add_pow (1 : ℝ) ((q : ℝ) - 1) k
    have h1 : (1 : ℝ) + ((q : ℝ) - 1) = (q : ℝ) := by ring
    rw [h1] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hbinom, neg_eq_neg_one_mul, mul_pow]
  ring

/-- For `1 ≤ q`, `realKrawtchoukPoly q n k` has exact `natDegree` equal to `k`. -/
@[simp]
theorem natDegree_realKrawtchoukPoly {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    (realKrawtchoukPoly q n k).natDegree = k := by
  refine le_antisymm (natDegree_realKrawtchoukPoly_le q n k) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_realKrawtchoukPoly_self]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq0)) hkf

/-- For `1 ≤ q`, `realKrawtchoukPoly q n k` is nonzero. -/
theorem realKrawtchoukPoly_ne_zero {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    realKrawtchoukPoly q n k ≠ 0 := by
  intro h0
  have hc := coeff_realKrawtchoukPoly_self q n k
  rw [h0, Polynomial.coeff_zero] at hc
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq0)) hkf hc.symm

/-- For `1 ≤ q`, `realKrawtchoukPoly q n k` has exact polynomial `degree` equal to `k`. -/
@[simp]
theorem degree_realKrawtchoukPoly {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    (realKrawtchoukPoly q n k).degree = k := by
  rw [Polynomial.degree_eq_natDegree (realKrawtchoukPoly_ne_zero hq n k),
    natDegree_realKrawtchoukPoly hq n k]

/-- For `1 ≤ q`, the leading coefficient of `realKrawtchoukPoly q n k` is $(-q)^k / k!$. -/
@[simp]
theorem leadingCoeff_realKrawtchoukPoly {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    (realKrawtchoukPoly q n k).leadingCoeff = (-(q : ℝ)) ^ k / k.factorial := by
  rw [Polynomial.leadingCoeff, natDegree_realKrawtchoukPoly hq, coeff_realKrawtchoukPoly_self]

private lemma coeff_krawtchouk_generating_real (q n w i : ℕ) :
    (((1 + Polynomial.C ((q : ℝ) - 1) * Polynomial.X) ^ (n - i) *
      (1 - Polynomial.X) ^ i : Polynomial ℝ).coeff w) =
      (krawtchouk q n w i : ℝ) := by
  have h := congrArg (Int.castRingHom ℝ) (coeff_krawtchouk_generating q n w i)
  rw [← Polynomial.coeff_map (Int.castRingHom ℝ)] at h
  simpa [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub] using h

/-- **Discrete orthogonality of real Krawtchouk polynomials**:
$\sum_{i = 0}^n \binom{n}{i} (q - 1)^i K_j(i; n, q)\, K_k(i; n, q) =
\delta_{j, k}\, q^n \binom{n}{k} (q - 1)^k$. -/
theorem sum_choose_mul_eval_realKrawtchoukPoly_mul (q n j k : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
        (realKrawtchoukPoly q n j).eval (i : ℝ) *
        (realKrawtchoukPoly q n k).eval (i : ℝ) =
      if j = k then (q : ℝ) ^ n * (n.choose k : ℝ) * ((q : ℝ) - 1) ^ k else 0 := by
  let r : ℝ := (q : ℝ) - 1
  let G : ℕ → Polynomial ℝ := fun i ↦
    (1 + Polynomial.C r * Polynomial.X) ^ (n - i) * (1 - Polynomial.X) ^ i
  let Y : Polynomial (Polynomial ℝ) := Polynomial.X
  let Z : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X
  let A : Polynomial (Polynomial ℝ) :=
    (1 + Polynomial.C (Polynomial.C r) * Y) * (1 + Polynomial.C (Polynomial.C r) * Z)
  let B : Polynomial (Polynomial ℝ) :=
    Polynomial.C (Polynomial.C r) * (1 - Y) * (1 - Z)
  have hAB : B + A =
      Polynomial.C (Polynomial.C (q : ℝ)) *
        (Polynomial.C 1 + Polynomial.C (Polynomial.C r * Polynomial.X) * Y) := by
    have hCq : Polynomial.C (Polynomial.C (q : ℝ)) =
        (Polynomial.C (Polynomial.C r) + 1 : Polynomial (Polynomial ℝ)) := by
      have hr1 : (q : ℝ) = r + 1 := by dsimp [r]; ring
      rw [hr1, Polynomial.C_add, Polynomial.C_add, Polynomial.C_1, Polynomial.C_1]
    have hCZ : Polynomial.C (Polynomial.C r * Polynomial.X) =
        Polynomial.C (Polynomial.C r) * Z := by
      rw [Polynomial.C_mul]
    rw [hCq, hCZ, Polynomial.C_1]
    dsimp [A, B]
    ring
  have hGi_Y : ∀ i, (G i).map Polynomial.C =
      (1 + Polynomial.C (Polynomial.C r) * Y) ^ (n - i) * (1 - Y) ^ i := fun i ↦ by
    simp [G, Y, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub]
  have hGi_Z : ∀ i, Polynomial.C (G i) =
      (1 + Polynomial.C (Polynomial.C r) * Z) ^ (n - i) * (1 - Z) ^ i := fun i ↦ by
    simp [G, Z]
  have hbiv :
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (Polynomial.C ((n.choose i : ℝ) * r ^ i) * G i) * (G i).map Polynomial.C =
      (B + A) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.C_mul, hGi_Z, hGi_Y]
    have hCr : Polynomial.C (Polynomial.C ((n.choose i : ℝ) * r ^ i)) =
        (n.choose i : Polynomial (Polynomial ℝ)) * (Polynomial.C (Polynomial.C r)) ^ i := by
      rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_pow]
      simp
    rw [hCr]
    simp only [A, B, mul_pow]
    ring
  have hlhs_coeff :
      ((∑ i ∈ Finset.range (n + 1),
        Polynomial.C (Polynomial.C ((n.choose i : ℝ) * r ^ i) * G i) *
          (G i).map Polynomial.C).coeff j).coeff k =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
          (realKrawtchoukPoly q n j).eval (i : ℝ) *
          (realKrawtchoukPoly q n k).eval (i : ℝ) := by
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm _ (Polynomial.C ((G i).coeff j)),
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul]
    have hGj : (G i).coeff j = (realKrawtchoukPoly q n j).eval (i : ℝ) := by
      rw [realKrawtchoukPoly_eval_natCast q hi_le j]
      exact coeff_krawtchouk_generating_real q n j i
    have hGk : (G i).coeff k = (realKrawtchoukPoly q n k).eval (i : ℝ) := by
      rw [realKrawtchoukPoly_eval_natCast q hi_le k]
      exact coeff_krawtchouk_generating_real q n k i
    rw [hGj, hGk]
    dsimp [r]
    ring
  have hrhs_coeff :
      (((B + A) ^ n).coeff j).coeff k =
        if j = k then (q : ℝ) ^ n * (n.choose k : ℝ) * ((q : ℝ) - 1) ^ k else 0 := by
    rw [hAB, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, coeff_C_add_C_mul_X_pow]
    simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow]
    rw [show (n.choose j : Polynomial ℝ) = Polynomial.C (n.choose j : ℝ) by simp,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk
      dsimp [r]
      simp [mul_assoc]
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  rw [← hlhs_coeff, hbiv, hrhs_coeff]

private lemma realKrawtchoukPoly_eval_pos_of_nonpos {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n)
    {x : ℝ} (hx : x ≤ 0) :
    0 < (realKrawtchoukPoly q n k).eval x := by
  rw [realKrawtchoukPoly_eval]
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
    linarith
  have hterm_nonneg : ∀ j ∈ Finset.range (k + 1),
      0 ≤ (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j) *
        Ring.choose x j * Ring.choose ((n : ℝ) - x) (k - j) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : 0 ≤ (-1 : ℝ) ^ j * Ring.choose x j := by
      rw [Ring.choose_real_eq_prod_div_factorial, ← mul_div_assoc]
      have hprod : (-1 : ℝ) ^ j * ∏ m ∈ Finset.range j, (x - m) =
          ∏ m ∈ Finset.range j, ((m : ℝ) - x) := by
        nth_rw 1 [← Finset.card_range j]
        rw [← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun m _ ↦ by ring
      rw [hprod]
      exact div_nonneg (Finset.prod_nonneg fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
        (Nat.cast_nonneg _)
    have h2 : 0 ≤ Ring.choose ((n : ℝ) - x) (k - j) := by
      rw [Ring.choose_real_eq_prod_div_factorial]
      refine div_nonneg (Finset.prod_nonneg fun m hm ↦ ?_) (Nat.cast_nonneg _)
      have hmlt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) (by omega)
      have hmn : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmlt
      linarith
    calc
      0 ≤ ((-1 : ℝ) ^ j * Ring.choose x j) * ((q : ℝ) - 1) ^ (k - j) *
            Ring.choose ((n : ℝ) - x) (k - j) :=
        mul_nonneg (mul_nonneg h1 (pow_nonneg hq1.le _)) h2
      _ = (-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j) *
            Ring.choose x j * Ring.choose ((n : ℝ) - x) (k - j) := by ring
  have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have h0_pos : 0 < (-1 : ℝ) ^ 0 * ((q : ℝ) - 1) ^ (k - 0) *
      Ring.choose x 0 * Ring.choose ((n : ℝ) - x) (k - 0) := by
    simp only [pow_zero, Nat.sub_zero, one_mul, Ring.choose_zero_right, mul_one]
    rw [Ring.choose_real_eq_prod_div_factorial]
    refine mul_pos (pow_pos hq1 k) (div_pos (Finset.prod_pos fun m hm ↦ ?_) ?_)
    · have hmlt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hkn
      have hmn : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmlt
      linarith
    · exact Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact Finset.sum_pos' hterm_nonneg ⟨0, h0_mem, h0_pos⟩

private lemma neg_one_pow_mul_realKrawtchoukPoly_eval_pos_of_le {q n k : ℕ} (hq : 2 ≤ q)
    (hkn : k ≤ n) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    0 < (-1 : ℝ) ^ k * (realKrawtchoukPoly q n k).eval x := by
  rw [realKrawtchoukPoly_eval, Finset.mul_sum]
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
    linarith
  have hterm_nonneg : ∀ j ∈ Finset.range (k + 1),
      0 ≤ (-1 : ℝ) ^ k * ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j) *
        Ring.choose x j * Ring.choose ((n : ℝ) - x) (k - j)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (k - j) := by
      calc
        (-1 : ℝ) ^ k * (-1 : ℝ) ^ j
            = (-1 : ℝ) ^ (k - j + j) * (-1 : ℝ) ^ j := by rw [Nat.sub_add_cancel hjk]
        _ = (-1 : ℝ) ^ (k - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by rw [pow_add, mul_assoc]
        _ = (-1 : ℝ) ^ (k - j) := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    have h1 : 0 ≤ Ring.choose x j := by
      rw [Ring.choose_real_eq_prod_div_factorial]
      refine div_nonneg (Finset.prod_nonneg fun m hm ↦ ?_) (Nat.cast_nonneg _)
      have hmlt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) (hjk.trans hkn)
      have hmn : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmlt
      linarith
    have h2 : 0 ≤ (-1 : ℝ) ^ (k - j) * Ring.choose ((n : ℝ) - x) (k - j) := by
      rw [Ring.choose_real_eq_prod_div_factorial, ← mul_div_assoc]
      have hprod : (-1 : ℝ) ^ (k - j) * ∏ m ∈ Finset.range (k - j), ((n : ℝ) - x - m) =
          ∏ m ∈ Finset.range (k - j), (x - (n : ℝ) + m) := by
        nth_rw 1 [← Finset.card_range (k - j)]
        rw [← Finset.prod_const (-1 : ℝ), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun m _ ↦ by ring
      rw [hprod]
      exact div_nonneg (Finset.prod_nonneg fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
        (Nat.cast_nonneg _)
    calc
      0 ≤ ((q : ℝ) - 1) ^ (k - j) * Ring.choose x j *
            ((-1 : ℝ) ^ (k - j) * Ring.choose ((n : ℝ) - x) (k - j)) :=
        mul_nonneg (mul_nonneg (pow_nonneg hq1.le _) h1) h2
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ j) * ((q : ℝ) - 1) ^ (k - j) *
            Ring.choose x j * Ring.choose ((n : ℝ) - x) (k - j) := by rw [hsign]; ring
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ j * ((q : ℝ) - 1) ^ (k - j) *
            Ring.choose x j * Ring.choose ((n : ℝ) - x) (k - j)) := by ring
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hk_pos : 0 < (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ((q : ℝ) - 1) ^ (k - k) *
      Ring.choose x k * Ring.choose ((n : ℝ) - x) (k - k)) := by
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hchoose_pos : 0 < Ring.choose x k := by
      rw [Ring.choose_real_eq_prod_div_factorial]
      refine div_pos (Finset.prod_pos fun m hm ↦ ?_) (Nat.cast_pos.mpr (Nat.factorial_pos k))
      have hmlt : m < n := lt_of_lt_of_le (Finset.mem_range.mp hm) hkn
      have hmn : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmlt
      linarith
    calc
      0 < Ring.choose x k := hchoose_pos
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * 1 * Ring.choose x k * 1 := by rw [hsign]; ring
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * ((q : ℝ) - 1) ^ (k - k) *
            Ring.choose x k * Ring.choose ((n : ℝ) - x) (k - k)) := by
        simp [mul_assoc]
  exact Finset.sum_pos' hterm_nonneg ⟨k, hk_mem, hk_pos⟩

/-- Every real root of `realKrawtchoukPoly q n k` (for `2 ≤ q` and `k ≤ n`) lies strictly in
the open interval `(0, n)`. -/
theorem mem_Ioo_of_realKrawtchoukPoly_eval_eq_zero {q n k : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n)
    {x : ℝ} (hx : (realKrawtchoukPoly q n k).eval x = 0) :
    x ∈ Set.Ioo (0 : ℝ) (n : ℝ) := by
  refine ⟨lt_of_not_ge fun hx0 ↦ ?_, lt_of_not_ge fun hxn ↦ ?_⟩
  · exact (realKrawtchoukPoly_eval_pos_of_nonpos hq hkn hx0).ne' hx
  · have hpos := neg_one_pow_mul_realKrawtchoukPoly_eval_pos_of_le hq hkn hxn
    rw [hx, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- For `1 ≤ q`, the real root set `{x : ℝ | (realKrawtchoukPoly q n k).eval x = 0}` is finite. -/
theorem finite_setOf_realKrawtchoukPoly_eval_eq_zero {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    {x : ℝ | (realKrawtchoukPoly q n k).eval x = 0}.Finite := by
  have hsub : {x : ℝ | (realKrawtchoukPoly q n k).eval x = 0} ⊆
      ((realKrawtchoukPoly q n k).roots.toFinset : Set ℝ) := fun x hx ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (realKrawtchoukPoly_ne_zero hq n k)]
    exact hx
  exact (Finset.finite_toSet _).subset hsub

/-- For `1 ≤ q`, the real root set `{x : ℝ | (realKrawtchoukPoly q n k).eval x = 0}` is bounded
below. -/
theorem bddBelow_setOf_realKrawtchoukPoly_eval_eq_zero {q : ℕ} (hq : 1 ≤ q) (n k : ℕ) :
    BddBelow {x : ℝ | (realKrawtchoukPoly q n k).eval x = 0} :=
  (finite_setOf_realKrawtchoukPoly_eval_eq_zero hq n k).bddBelow

/-- For `2 ≤ q` and `1 ≤ k ≤ n`, `realKrawtchoukPoly q n k` has at least one real root. -/
theorem nonempty_setOf_realKrawtchoukPoly_eval_eq_zero {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    {x : ℝ | (realKrawtchoukPoly q n k).eval x = 0}.Nonempty := by
  have horth := sum_choose_mul_eval_realKrawtchoukPoly_mul q n 0 k
  have h0k : 0 ≠ k := by omega
  simp only [realKrawtchoukPoly_zero, Polynomial.eval_one, mul_one, h0k, ↓reduceIte] at horth
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
    linarith
  have hex_neg : ∃ i ∈ Finset.range (n + 1), (realKrawtchoukPoly q n k).eval (i : ℝ) < 0 := by
    by_contra! hall
    have hpos : 0 < ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i * (realKrawtchoukPoly q n k).eval (i : ℝ) := by
      refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
      · exact mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq1.le i)) (hall i hi)
      · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.cast_zero]
        exact realKrawtchoukPoly_eval_pos_of_nonpos hq hkn le_rfl
    exact hpos.ne' horth
  obtain ⟨i₀, _, hi₀_neg⟩ := hex_neg
  have h0_pos : 0 < (realKrawtchoukPoly q n k).eval 0 :=
    realKrawtchoukPoly_eval_pos_of_nonpos hq hkn le_rfl
  have hivt := intermediate_value_Icc' (Nat.cast_nonneg i₀)
    (realKrawtchoukPoly q n k).continuous.continuousOn
  obtain ⟨x₀, _, hx₀⟩ := hivt ⟨hi₀_neg.le, h0_pos.le⟩
  exact ⟨x₀, hx₀⟩

/-- For `2 ≤ q` and `1 ≤ k ≤ n`, `krawtchoukMinRoot q n k` is a root of
`realKrawtchoukPoly q n k`. -/
@[simp]
theorem realKrawtchoukPoly_eval_krawtchoukMinRoot {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (realKrawtchoukPoly q n k).eval (krawtchoukMinRoot q n k) = 0 := by
  have hq1 : 1 ≤ q := by omega
  have hfin := finite_setOf_realKrawtchoukPoly_eval_eq_zero hq1 n k
  have hne := nonempty_setOf_realKrawtchoukPoly_eval_eq_zero hq hk hkn
  rw [krawtchoukMinRoot_def]
  exact hfin.isClosed.csInf_mem hne hfin.bddBelow

/-- For `1 ≤ q`, every real root `x` of `realKrawtchoukPoly q n k` is bounded below by
`krawtchoukMinRoot q n k`. -/
theorem krawtchoukMinRoot_le_of_eval_eq_zero {q : ℕ} (hq : 1 ≤ q) {n k : ℕ} {x : ℝ}
    (hx : (realKrawtchoukPoly q n k).eval x = 0) :
    krawtchoukMinRoot q n k ≤ x :=
  csInf_le (bddBelow_setOf_realKrawtchoukPoly_eval_eq_zero hq n k) hx

/-- For `2 ≤ q` and `1 ≤ k ≤ n`, the minimal real root satisfies `0 < krawtchoukMinRoot q n k`. -/
theorem krawtchoukMinRoot_pos {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < krawtchoukMinRoot q n k :=
  (mem_Ioo_of_realKrawtchoukPoly_eval_eq_zero hq hkn
    (realKrawtchoukPoly_eval_krawtchoukMinRoot hq hk hkn)).1

/-- For `2 ≤ q` and `1 ≤ k ≤ n`, the minimal real root satisfies
`krawtchoukMinRoot q n k < n`. -/
theorem krawtchoukMinRoot_lt_natCast {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkn : k ≤ n) :
    krawtchoukMinRoot q n k < (n : ℝ) :=
  (mem_Ioo_of_realKrawtchoukPoly_eval_eq_zero hq hkn
    (realKrawtchoukPoly_eval_krawtchoukMinRoot hq hk hkn)).2

end DegreeAndOrthogonality

/-! ### 3. Explicit Linear ($k = 1$) and Quadratic ($k = 2$) Roots -/

section ExplicitRoots

/-- Explicit linear formula for `realKrawtchoukPoly q n 1`:
$K_1(x; n, q) = (q - 1) n - q x$. -/
theorem realKrawtchoukPoly_one_eval (q n : ℕ) (x : ℝ) :
    (realKrawtchoukPoly q n 1).eval x = ((q : ℝ) - 1) * n - q * x := by
  rw [realKrawtchoukPoly_eval]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_real_eq_prod_div_factorial, Finset.prod_range_succ,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, sub_zero, div_one]
  ring

/-- For `1 ≤ q`, the unique real root of `realKrawtchoukPoly q n 1` is
$x(1, n; q) = (1 - 1 / q) n$. -/
theorem krawtchoukMinRoot_one_eq {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    krawtchoukMinRoot q n 1 = (1 - 1 / (q : ℝ)) * n := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hset : {x : ℝ | (realKrawtchoukPoly q n 1).eval x = 0} = {(1 - 1 / (q : ℝ)) * n} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_singleton_iff, realKrawtchoukPoly_one_eval]
    constructor
    · intro h
      have hqx : (q : ℝ) * x = ((q : ℝ) - 1) * n := by linarith
      calc
        x = ((q : ℝ) * x) / q := by field_simp
        _ = ((q : ℝ) - 1) * n / q := by rw [hqx]
        _ = (1 - 1 / (q : ℝ)) * n := by field_simp
    · rintro rfl
      field_simp
      ring
  rw [krawtchoukMinRoot_def, hset, csInf_singleton]

/-- Explicit quadratic formula for `realKrawtchoukPoly q n 2`:
$K_2(x; n, q) = \frac{1}{2}(q^2 x^2 - q(2 q n - q - 2 n + 2) x + (q - 1)^2 n(n - 1))$. -/
theorem realKrawtchoukPoly_two_eval (q n : ℕ) (x : ℝ) :
    (realKrawtchoukPoly q n 2).eval x =
      1 / 2 * ((q : ℝ) ^ 2 * x ^ 2 -
        (q : ℝ) * (2 * q * n - q - 2 * n + 2) * x +
        ((q : ℝ) - 1) ^ 2 * n * (n - 1)) := by
  rw [realKrawtchoukPoly_eval]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Ring.choose_real_eq_prod_div_factorial, Finset.prod_range_succ]
  norm_num
  ring

/-- For `2 ≤ q` and every `n : ℕ`, the minimal root of `realKrawtchoukPoly q n 2` is given
explicitly by
$x(2, n; q) = (1 - \frac{1}{q}) n - \frac{1}{2} + \frac{1}{q} -
\frac{\sqrt{4(q - 1) n + (q - 2)^2}}{2 q}$. -/
theorem krawtchoukMinRoot_two_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    krawtchoukMinRoot q n 2 =
      (1 - 1 / (q : ℝ)) * n - 1 / 2 + 1 / (q : ℝ) -
        Real.sqrt (4 * ((q : ℝ) - 1) * n + ((q : ℝ) - 2) ^ 2) / (2 * q) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : ℝ := 4 * ((q : ℝ) - 1) * n + ((q : ℝ) - 2) ^ 2
  have hD_nonneg : 0 ≤ D := by
    have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [D]
    nlinarith [sq_nonneg ((q : ℝ) - 2)]
  let M : ℝ := (1 - 1 / (q : ℝ)) * n - 1 / 2 + 1 / (q : ℝ)
  let S : ℝ := Real.sqrt D / (2 * q)
  let r₁ : ℝ := M - S
  let r₂ : ℝ := M + S
  have hfac : ∀ x : ℝ,
      (realKrawtchoukPoly q n 2).eval x = 1 / 2 * (q : ℝ) ^ 2 * (x - r₁) * (x - r₂) := fun x ↦ by
    have hprod : (x - r₁) * (x - r₂) = (x - M) ^ 2 - S ^ 2 := by dsimp [r₁, r₂]; ring
    have hS2 : S ^ 2 = D / (4 * (q : ℝ) ^ 2) := by
      dsimp [S]
      rw [div_pow, Real.sq_sqrt hD_nonneg]
      ring
    rw [mul_assoc (1 / 2 * (q : ℝ) ^ 2), hprod, hS2, realKrawtchoukPoly_two_eval]
    dsimp [M, D]
    field_simp
    ring
  have hset : {x : ℝ | (realKrawtchoukPoly q n 2).eval x = 0} = {r₁, r₂} := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, hfac]
    have hc_ne : (1 / 2 : ℝ) * (q : ℝ) ^ 2 ≠ 0 := by positivity
    rw [mul_assoc (1 / 2 * (q : ℝ) ^ 2), mul_eq_zero, or_iff_right hc_ne, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
  have hr_le : r₁ ≤ r₂ := by
    have hdiv : 0 ≤ S := div_nonneg (Real.sqrt_nonneg D) (by positivity)
    dsimp [r₁, r₂]
    linarith
  have hmin : sInf ({r₁, r₂} : Set ℝ) = r₁ := by
    rw [csInf_pair, inf_eq_left]
    exact hr_le
  rw [krawtchoukMinRoot_def, hset, hmin]

/-- Upper bound $x(2, n; q) \le (1 - \frac{1}{q}) n - \frac{\sqrt{(q - 1) n}}{q}$ for `2 ≤ q`
and every `n : ℕ`. -/
theorem krawtchoukMinRoot_two_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    krawtchoukMinRoot q n 2 ≤
      (1 - 1 / (q : ℝ)) * n - Real.sqrt (((q : ℝ) - 1) * n) / q := by
  rw [krawtchoukMinRoot_two_eq hq n]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
  have hsqrt_le : 2 * Real.sqrt (((q : ℝ) - 1) * n) ≤
      Real.sqrt (4 * ((q : ℝ) - 1) * n + ((q : ℝ) - 2) ^ 2) := by
    have h4 : (2 : ℝ) * Real.sqrt (((q : ℝ) - 1) * n) =
        Real.sqrt (4 * ((q : ℝ) - 1) * n) := by
      have hmul : (4 : ℝ) * ((q : ℝ) - 1) * n = 2 ^ 2 * (((q : ℝ) - 1) * n) := by ring
      rw [hmul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (((q : ℝ) - 1) * n),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((q : ℝ) - 2)])
  have hmid : -1 / 2 + 1 / (q : ℝ) ≤ 0 := by
    have h1 : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  have hdiv : Real.sqrt (((q : ℝ) - 1) * n) / q ≤
      Real.sqrt (4 * ((q : ℝ) - 1) * n + ((q : ℝ) - 2) ^ 2) / (2 * q) := by
    rw [div_le_div_iff₀ hq_pos (by positivity)]
    nlinarith
  linarith

end ExplicitRoots

/-! ### 4. Coset Krawtchouk Moment Vanishing and Polynomial Quadrature -/

section CosetMomentsAndQuadrature

private lemma exists_sum_C_mul_realKrawtchoukPoly_of_degree_lt {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) :
    ∀ P : Polynomial ℝ, P.degree < (m : WithBot ℕ) →
      ∃ α : ℕ → ℝ, P = ∑ j ∈ Finset.range m, Polynomial.C (α j) * realKrawtchoukPoly q n j := by
  induction m with
  | zero =>
    intro P hP
    have hP0 : P = 0 := by
      by_contra hne
      exact not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hne) hP
    exact ⟨fun _ ↦ 0, by simp [hP0]⟩
  | succ m ih =>
    intro P hP
    let Km := realKrawtchoukPoly q n m
    have hKm_coeff : Km.coeff m ≠ 0 := by
      rw [← natDegree_realKrawtchoukPoly hq n m, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr (realKrawtchoukPoly_ne_zero hq n m)
    let c : ℝ := P.coeff m / Km.coeff m
    let Q : Polynomial ℝ := P - Polynomial.C c * Km
    have hQ_deg : Q.degree < (m : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · simp [Q, c, div_mul_cancel₀ _ hKm_coeff]
      · have hr1 : (m + 1 : WithBot ℕ) ≤ (r : WithBot ℕ) :=
          Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
        have hPr : P.coeff r = 0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP hr1)
        have hKmr : Km.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_realKrawtchoukPoly hq n m]; exact hlt)
        simp [Q, hPr, hKmr]
    obtain ⟨α', hα'⟩ := ih Q hQ_deg
    refine ⟨fun j ↦ if j = m then c else α' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range m,
        Polynomial.C (if j = m then c else α' j) * realKrawtchoukPoly q n j = Q := by
      rw [hα']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≠ m := (Finset.mem_range.mp hj).ne
      simp [hjm]
    rw [hsum]
    simp [Q, Km]

private lemma sum_choose_mul_eval_realKrawtchoukPoly_mul_of_degree_lt {q : ℕ} (hq : 1 ≤ q)
    (n u : ℕ) {Q : Polynomial ℝ} (hQ : Q.degree < (u : WithBot ℕ)) :
    ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
        (realKrawtchoukPoly q n u).eval (i : ℝ) * Q.eval (i : ℝ) = 0 := by
  obtain ⟨α, rfl⟩ := exists_sum_C_mul_realKrawtchoukPoly_of_degree_lt hq n u Q hQ
  have hexpand : ∀ i : ℕ,
      (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
        (realKrawtchoukPoly q n u).eval (i : ℝ) *
        (∑ j ∈ Finset.range u, Polynomial.C (α j) * realKrawtchoukPoly q n j).eval (i : ℝ) =
      ∑ j ∈ Finset.range u, α j *
        ((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
          (realKrawtchoukPoly q n u).eval (i : ℝ) *
          (realKrawtchoukPoly q n j).eval (i : ℝ)) := fun i ↦ by
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← Finset.mul_sum, sum_choose_mul_eval_realKrawtchoukPoly_mul]
  have hju : u ≠ j := (Finset.mem_range.mp hj).ne'
  simp [hju]

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Integer coset Krawtchouk moment vanishing**: for any linear code `C : LinearCode F ι`, word
`y : ι → F`, and integer `1 ≤ j < (C.euclideanDual : Set (ι → F)).hammingMinDist`, the sum of
`krawtchouk |F| |ι| j (hammingDist y c)` over `c : C` vanishes. -/
theorem sum_krawtchouk_hammingDist_eq_zero (C : LinearCode F ι) [Fintype C] (y : ι → F) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    ∑ c : C, krawtchouk (Fintype.card F) (Fintype.card ι) j (hammingDist y (c : ι → F)) = 0 := by
  classical
  let pchar := AddChar.FiniteField.primitiveChar F ℚ
    (by simpa [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite F).symm)
  let S := CyclotomicField pchar.n ℚ
  let ψ : AddChar F S := pchar.char
  have hψ : ψ.IsPrimitive := pchar.prim
  have hchar_kraw : ∀ z : ι → F,
      ((krawtchouk (Fintype.card F) (Fintype.card ι) j (hammingNorm z) : ℤ) : S) =
        ∑ x ∈ Finset.univ.filter (fun x : ι → F ↦ hammingNorm x = j), ψ (z ⬝ᵥ x) := by
    intro z
    have hmw := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial S)])
      (Submodule.sum_addChar_dotProduct_smul_weightMonomial hψ z)
    simp only [map_sum, map_smul, map_mul, map_pow, map_add, map_sub, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, map_natCast, map_one] at hmw
    have hcoeff := congrArg (fun p : Polynomial S ↦ p.coeff j) hmw
    have hrhs :
        (((1 + ((Fintype.card F : Polynomial S) - 1) * Polynomial.X) ^
          (Fintype.card ι - hammingNorm z) *
          (1 - Polynomial.X) ^ hammingNorm z).coeff j) =
        ((krawtchouk (Fintype.card F) (Fintype.card ι) j (hammingNorm z) : ℤ) : S) := by
      have hmap := congrArg (Int.castRingHom S)
        (coeff_krawtchouk_generating (Fintype.card F) (Fintype.card ι) j (hammingNorm z))
      rw [← Polynomial.coeff_map (Int.castRingHom S)] at hmap
      simpa [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]
        using hmap
    rw [hrhs, Polynomial.finsetSum_coeff] at hcoeff
    rw [← hcoeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul]
    by_cases hxj : hammingNorm x = j
    · subst hxj
      simp
    · have hne : j ≠ hammingNorm x := Ne.symm hxj
      simp [hxj, hne]
  apply Int.cast_injective (α := S)
  rw [Int.cast_zero, Int.cast_sum]
  have hterm : ∀ c : C,
      ((krawtchouk (Fintype.card F) (Fintype.card ι) j (hammingDist y (c : ι → F)) : ℤ) : S) =
        ∑ x ∈ Finset.univ.filter (fun x : ι → F ↦ hammingNorm x = j),
          ψ (y ⬝ᵥ x) * ψ ((c : ι → F) ⬝ᵥ (-x)) := fun c ↦ by
    rw [hammingDist_eq_hammingNorm_sub, hchar_kraw (y - (c : ι → F))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdot : (y - (c : ι → F)) ⬝ᵥ x = y ⬝ᵥ x + (c : ι → F) ⬝ᵥ (-x) := by
      rw [sub_dotProduct, dotProduct_neg, sub_eq_add_neg]
    rw [hdot, ψ.map_add_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [← Finset.mul_sum, Submodule.sum_addChar_dotProduct hψ (-x)]
  have hnotMem : -x ∉ C.euclideanDual := by
    intro hmem
    have hnorm : hammingNorm (-x) = j := by
      rw [hammingNorm_neg]
      exact (Finset.mem_filter.mp hx).2
    have hne : -x ≠ 0 := by
      intro h0
      rw [h0, hammingNorm_zero] at hnorm
      omega
    have hle := Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hmem hne
    omega
  simp [hnotMem]

/-- **Coset Krawtchouk moment vanishing**: for any linear code `C : LinearCode F ι`, word
`y : ι → F`, and `1 ≤ j < (C.euclideanDual : Set (ι → F)).hammingMinDist`,
$\sum_{c \in C} K_j(d_{\mathrm{H}}(y, c); |I|, |F|) = 0$. -/
theorem sum_eval_realKrawtchoukPoly_hammingDist_eq_zero (C : LinearCode F ι) [Fintype C]
    (y : ι → F) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    ∑ c : C, (realKrawtchoukPoly (Fintype.card F) (Fintype.card ι) j).eval
      (hammingDist y (c : ι → F) : ℝ) = 0 := by
  have heval : ∀ c : C,
      (realKrawtchoukPoly (Fintype.card F) (Fintype.card ι) j).eval
        (hammingDist y (c : ι → F) : ℝ) =
      (krawtchouk (Fintype.card F) (Fintype.card ι) j (hammingDist y (c : ι → F)) : ℝ) :=
    fun c ↦ realKrawtchoukPoly_eval_natCast (Fintype.card F) hammingDist_le_card_fintype j
  simp_rw [heval, ← Int.cast_sum, sum_krawtchouk_hammingDist_eq_zero C y hj1 hj, Int.cast_zero]

/-- **Coset polynomial quadrature**: for every polynomial `P : Polynomial ℝ` of degree strictly
less than the dual minimum distance `(C.euclideanDual : Set (ι → F)).hammingMinDist`, the coset
average of `P(d_H(y, c))` equals the ambient binomial average of `P`. -/
theorem sum_eval_hammingDist_div_card_eq (C : LinearCode F ι) [Fintype C] (y : ι → F)
    (P : Polynomial ℝ)
    (hP : P.degree < ((C.euclideanDual : Set (ι → F)).hammingMinDist : WithBot ℕ)) :
    (∑ c : C, P.eval (hammingDist y (c : ι → F) : ℝ)) / Fintype.card C =
      (Fintype.card F : ℝ)⁻¹ ^ Fintype.card ι *
        ∑ i ∈ Finset.range (Fintype.card ι + 1),
          ((Fintype.card ι).choose i : ℝ) * ((Fintype.card F : ℝ) - 1) ^ i * P.eval (i : ℝ) := by
  let q := Fintype.card F
  let n := Fintype.card ι
  let d' := (C.euclideanDual : Set (ι → F)).hammingMinDist
  have hq : 1 ≤ q := Fintype.card_pos
  obtain ⟨α, rfl⟩ := exists_sum_C_mul_realKrawtchoukPoly_of_degree_lt hq n d' P hP
  have hC_pos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨0, C.zero_mem⟩⟩
  have hC_ne : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlhs :
      (∑ c : C,
        (∑ j ∈ Finset.range d', Polynomial.C (α j) * realKrawtchoukPoly q n j).eval
          (hammingDist y (c : ι → F) : ℝ)) / Fintype.card C =
      ∑ j ∈ Finset.range d',
        α j * ((∑ c : C, (realKrawtchoukPoly q n j).eval (hammingDist y (c : ι → F) : ℝ)) /
          Fintype.card C) := by
    have heval : ∀ c : C,
        (∑ j ∈ Finset.range d', Polynomial.C (α j) * realKrawtchoukPoly q n j).eval
          (hammingDist y (c : ι → F) : ℝ) =
        ∑ j ∈ Finset.range d',
          α j * (realKrawtchoukPoly q n j).eval (hammingDist y (c : ι → F) : ℝ) := fun c ↦ by
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
    simp_rw [heval]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  have hrhs :
      (q : ℝ)⁻¹ ^ n *
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
            (∑ j ∈ Finset.range d', Polynomial.C (α j) * realKrawtchoukPoly q n j).eval (i : ℝ) =
      ∑ j ∈ Finset.range d',
        α j * ((q : ℝ)⁻¹ ^ n *
          ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
              (realKrawtchoukPoly q n j).eval (i : ℝ)) := by
    have hinner : ∀ i : ℕ,
        (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
          (∑ j ∈ Finset.range d', Polynomial.C (α j) * realKrawtchoukPoly q n j).eval (i : ℝ) =
        ∑ j ∈ Finset.range d',
          α j * ((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
            (realKrawtchoukPoly q n j).eval (i : ℝ)) := fun i ↦ by
      rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd' : j < d' := Finset.mem_range.mp hj
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [realKrawtchoukPoly_zero, Polynomial.eval_one, mul_one]
    have hsum1 : (∑ _c : C, (1 : ℝ)) / Fintype.card C = 1 := by
      simp [hC_ne]
    have hsum2 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i =
        (q : ℝ) ^ n := by
      have h := add_pow ((q : ℝ) - 1) 1 n
      have h1 : ((q : ℝ) - 1) + 1 = (q : ℝ) := by ring
      rw [h1] at h
      rw [h]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, hsum2, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hq_ne)]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    rw [sum_eval_realKrawtchoukPoly_hammingDist_eq_zero C y hj1 hjd', zero_div]
    have horth := sum_choose_mul_eval_realKrawtchoukPoly_mul q n 0 j
    simp only [realKrawtchoukPoly_zero, Polynomial.eval_one, mul_one, hj0.symm, ↓reduceIte]
      at horth
    simp [horth]

end CosetMomentsAndQuadrature

/-! ### 5. Tietäväinen's Dual-Distance Covering Bound -/

section TietavainenBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Tietäväinen's dual-distance covering bound (even / general `2 * u ≤ d'` form)**: for any
linear code `C : LinearCode F ι` with `1 ≤ u` and
`2 * u ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist`,
`coveringRadius C ≤ krawtchoukMinRoot |F| |ι| u`. -/
theorem coveringRadius_le_krawtchoukMinRoot_of_two_mul_le_dual (C : LinearCode F ι) {u : ℕ}
    (hu : 1 ≤ u) (hd : 2 * u ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    (coveringRadius (C : Set (ι → F)) : ℝ) ≤
      krawtchoukMinRoot (Fintype.card F) (Fintype.card ι) u := by
  let _ : Fintype C := Fintype.ofFinite C
  let q := Fintype.card F
  let n := Fintype.card ι
  let d' := (C.euclideanDual : Set (ι → F)).hammingMinDist
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hd'_le : d' ≤ n := Set.hammingMinDist_le_card
  have hun : u ≤ n := by omega
  let ξ := krawtchoukMinRoot q n u
  have hξ_root : Polynomial.IsRoot (realKrawtchoukPoly q n u) ξ :=
    realKrawtchoukPoly_eval_krawtchoukMinRoot hq hu hun
  have hξ_pos : 0 < ξ := krawtchoukMinRoot_pos hq hu hun
  obtain ⟨Q, hQ_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hξ_root
  have hKu_ne : realKrawtchoukPoly q n u ≠ 0 := realKrawtchoukPoly_ne_zero hq1 n u
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hKu_ne (by simp [hQ_fac, h0])
  have hQ_natDeg : Q.natDegree = u - 1 := by
    have hdeg := congrArg Polynomial.natDegree hQ_fac
    rw [natDegree_realKrawtchoukPoly hq1 n u,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ξ) hQ_ne,
      Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hQ_deg_lt_u : Q.degree < (u : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQ_ne, hQ_natDeg]
    exact Nat.cast_lt.mpr (by omega)
  let m₀ : ℕ := Nat.floor ξ
  have hm₀_le : (m₀ : ℝ) ≤ ξ := Nat.floor_le hξ_pos.le
  have hlt_m₀ : ξ < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one ξ
  let ε : ℝ := ((m₀ : ℝ) + 1 - ξ) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let Pε : Polynomial ℝ := (Polynomial.C (ξ + ε) - Polynomial.X) * Q ^ 2
  have hPε_eq : Pε = -(realKrawtchoukPoly q n u * Q) + Polynomial.C ε * Q ^ 2 := by
    rw [hQ_fac]
    dsimp [Pε]
    have hlin : Polynomial.C (ξ + ε) - Polynomial.X =
        -(Polynomial.X - Polynomial.C ξ) + Polynomial.C ε := by
      rw [Polynomial.C_add]
      ring
    rw [hlin]
    ring
  have hPε_deg : Pε.degree < (d' : WithBot ℕ) := by
    have hnd : Pε.natDegree ≤ 2 * u - 1 := by
      dsimp [Pε]
      refine Polynomial.natDegree_mul_le.trans ?_
      have hlin : (Polynomial.C (ξ + ε) - Polynomial.X).natDegree ≤ 1 := by
        have h1 : Polynomial.C (ξ + ε) - Polynomial.X =
            -(Polynomial.X - Polynomial.C (ξ + ε)) := by ring
        rw [h1, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
      have hsq : (Q ^ 2).natDegree ≤ 2 * (u - 1) :=
        Polynomial.natDegree_pow_le.trans (by rw [hQ_natDeg])
      omega
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact Nat.cast_lt.mpr (by omega)
  have hQ_sum_pos : 0 < ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i * (Q.eval (i : ℝ)) ^ 2 := by
    by_contra! hle
    have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
      linarith
    have hall_zero : ∀ i ∈ Finset.range (n + 1), Q.eval (i : ℝ) = 0 := by
      intro i hi
      have hnonneg : ∀ j ∈ Finset.range (n + 1),
          0 ≤ (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j * (Q.eval (j : ℝ)) ^ 2 := fun j _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_sub_pos.le j)) (sq_nonneg _)
      have hsum0 : ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * ((q : ℝ) - 1) ^ j * (Q.eval (j : ℝ)) ^ 2 = 0 :=
        le_antisymm hle (Finset.sum_nonneg hnonneg)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hw_pos : 0 < (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i :=
        mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi_le)) (pow_pos hq_sub_pos i)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hw_pos.ne')
    let S : Finset ℝ := (Finset.range (n + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
    have hsub : S.val ≤ Q.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro x hx
      have hx' : x ∈ S := hx
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at hx'
      obtain ⟨i, hi, rfl⟩ := hx'
      exact (Polynomial.mem_roots hQ_ne).mpr (hall_zero i hi)
    have hcard : n + 1 ≤ Q.natDegree := by
      calc
        n + 1 = S.card := by simp [S]
        _ ≤ Multiset.card Q.roots := Multiset.card_le_card hsub
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  have hcov : coveringRadius (C : Set (ι → F)) ≤ m₀ := by
    rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]
    intro y
    have hquad := sum_eval_hammingDist_div_card_eq C y Pε hPε_deg
    have horth_Q := sum_choose_mul_eval_realKrawtchoukPoly_mul_of_degree_lt hq1 n u hQ_deg_lt_u
    have hrhs_split :
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i * Pε.eval (i : ℝ) =
        ε * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i * (Q.eval (i : ℝ)) ^ 2 := by
      have hterm : ∀ i : ℕ,
          (n.choose i : ℝ) * ((q : ℝ) - 1) ^ i * Pε.eval (i : ℝ) =
            -((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i *
                (realKrawtchoukPoly q n u).eval (i : ℝ) * Q.eval (i : ℝ)) +
              ε * ((n.choose i : ℝ) * ((q : ℝ) - 1) ^ i * (Q.eval (i : ℝ)) ^ 2) := fun i ↦ by
        rw [hPε_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, horth_Q, neg_zero, zero_add,
        ← Finset.mul_sum]
    rw [hrhs_split] at hquad
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have havg_pos : 0 < (∑ c : C, Pε.eval (hammingDist y (c : ι → F) : ℝ)) / Fintype.card C := by
      rw [hquad]
      positivity
    have hC_pos : (0 : ℝ) < Fintype.card C :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, C.zero_mem⟩⟩)
    have hsum_pos : 0 < ∑ c : C, Pε.eval (hammingDist y (c : ι → F) : ℝ) :=
      (div_pos_iff_of_pos_right hC_pos).mp havg_pos
    by_contra! hfar
    have hsum_nonpos : ∑ c : C, Pε.eval (hammingDist y (c : ι → F) : ℝ) ≤ 0 := by
      refine Finset.sum_nonpos fun c _ ↦ ?_
      have hc_out : y ∉ hammingBall (c : ι → F) m₀ := hfar (c : ι → F) c.2
      rw [mem_hammingBall, hammingDist_comm, not_le] at hc_out
      have hm_ge : (m₀ : ℝ) + 1 ≤ (hammingDist y (c : ι → F) : ℝ) := by exact_mod_cast hc_out
      dsimp [Pε]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
      have hlin_neg : ξ + ε - (hammingDist y (c : ι → F) : ℝ) < 0 := by
        dsimp [ε]
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hlin_neg.le (sq_nonneg _)
    exact not_lt_of_ge hsum_nonpos hsum_pos
  exact (Nat.cast_le.mpr hcov).trans hm₀_le

/-- Exact even dual-distance specialization of Tietäväinen's bound: if
`(C.euclideanDual : Set (ι → F)).hammingMinDist = 2 * u` with `1 ≤ u`, then
`coveringRadius C ≤ krawtchoukMinRoot |F| |ι| u`. -/
theorem coveringRadius_le_krawtchoukMinRoot_of_dual_eq_two_mul (C : LinearCode F ι) {u : ℕ}
    (hu : 1 ≤ u) (hd : (C.euclideanDual : Set (ι → F)).hammingMinDist = 2 * u) :
    (coveringRadius (C : Set (ι → F)) : ℝ) ≤
      krawtchoukMinRoot (Fintype.card F) (Fintype.card ι) u :=
  coveringRadius_le_krawtchoukMinRoot_of_two_mul_le_dual C hu hd.ge

private lemma coveringRadius_le_coveringRadius_shortenAt [DecidableEq ι] (C : LinearCode F ι)
    (i₀ : ι) (hex : ∃ x ∈ C, x i₀ ≠ 0) :
    coveringRadius (C : Set (ι → F)) ≤
      coveringRadius (shortenAt C i₀ : Set (({i₀}ᶜ : Set ι) → F)) := by
  obtain ⟨x₀, hx₀C, hx₀_ne⟩ := hex
  let r := coveringRadius (shortenAt C i₀ : Set (({i₀}ᶜ : Set ι) → F))
  have hr_cov := (coveringRadius_le_iff ⟨0, (shortenAt C i₀).zero_mem⟩).mp (le_refl r)
  rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]
  intro y
  let c₀ : ι → F := (y i₀ / x₀ i₀) • x₀
  have hc₀C : c₀ ∈ C := C.smul_mem _ hx₀C
  have hc₀_at : c₀ i₀ = y i₀ := by simp [c₀, div_mul_cancel₀ _ hx₀_ne]
  let y' : ({i₀}ᶜ : Set ι) → F := fun j ↦ (y - c₀) j.1
  obtain ⟨c', hc'S, hy'_ball⟩ := hr_cov y'
  obtain ⟨z, hzC, hzi₀, hzj⟩ := mem_shortenAt.mp hc'S
  refine ⟨c₀ + z, C.add_mem hc₀C hzC, mem_hammingBall.mpr ?_⟩
  have hdist_eq : hammingDist (c₀ + z) y = hammingDist c' y' := by
    rw [hammingDist, hammingDist]
    refine Finset.card_bij
      (fun j hj ↦ ⟨j, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        rintro rfl
        exact (Finset.mem_filter.mp hj).2 (by simp [hc₀_at, hzi₀])⟩)
      (fun j hj ↦ by
        have hne := (Finset.mem_filter.mp hj).2
        simp only [Pi.add_apply] at hne
        have hj_compl : j ∈ ({i₀}ᶜ : Set ι) := by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          rintro rfl
          exact hne (by simp [hc₀_at, hzi₀])
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hzj ⟨j, hj_compl⟩]
        intro heq
        apply hne
        change z j = y j - c₀ j at heq
        rw [heq, add_sub_cancel])
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hne := (Finset.mem_filter.mp hj).2
        rw [← hzj j] at hne
        dsimp [y'] at hne
        simp only [Pi.add_apply]
        intro heq
        exact hne (eq_sub_of_add_eq' heq)⟩, Subtype.ext rfl⟩)
  rw [hdist_eq]
  exact mem_hammingBall.mp hy'_ball

/-- **Tietäväinen's dual-distance covering bound (shortened odd `2 * u + 1 ≤ d'` form)**: if
`1 ≤ u` and `2 * u + 1 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist`, then
`coveringRadius C ≤ krawtchoukMinRoot |F| (|ι| - 1) u`. -/
theorem coveringRadius_le_krawtchoukMinRoot_sub_one_of_two_mul_add_one_le_dual
    (C : LinearCode F ι) {u : ℕ} (hu : 1 ≤ u)
    (hd : 2 * u + 1 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    (coveringRadius (C : Set (ι → F)) : ℝ) ≤
      krawtchoukMinRoot (Fintype.card F) (Fintype.card ι - 1) u := by
  classical
  have hd_le_n : (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ Fintype.card ι :=
    Set.hammingMinDist_le_card
  have hn_pos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hn_pos
  have hex : ∃ x ∈ C, x i₀ ≠ 0 := by
    by_contra! hall
    have hmem : (Pi.single i₀ (1 : F) : ι → F) ∈ C.euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro x hx
      rw [dotProduct, Fintype.sum_eq_single i₀]
      · simp [hall x hx]
      · intro j hj; simp [hj]
    have hne : (Pi.single i₀ (1 : F) : ι → F) ≠ 0 :=
      fun h0 ↦ (one_ne_zero (α := F)) (by simpa using congrFun h0 i₀)
    have hnorm : hammingNorm (Pi.single i₀ (1 : F) : ι → F) ≤ 1 := by
      rw [hammingNorm]
      refine (Finset.card_le_card (t := {i₀}) fun j hj ↦ ?_).trans (by simp)
      by_contra hji
      simp [Finset.mem_singleton.not.mp hji] at hj
    have hle := (Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hmem hne).trans hnorm
    omega
  have hcov_le := coveringRadius_le_coveringRadius_shortenAt C i₀ hex
  have hpunc := hammingMinDist_le_hammingMinDist_punctureAt_add_one C.euclideanDual i₀
  have hdual_short : 2 * u ≤
      ((shortenAt C i₀).euclideanDual : Set (({i₀}ᶜ : Set ι) → F)).hammingMinDist := by
    rw [euclideanDual_shortenAt]
    omega
  have hbound := coveringRadius_le_krawtchoukMinRoot_of_two_mul_le_dual (shortenAt C i₀) hu
    hdual_short
  have hcard : Fintype.card ({i₀}ᶜ : Set ι) = Fintype.card ι - 1 := by
    rw [Fintype.card_compl_set]
    simp
  rw [hcard] at hbound
  exact (Nat.cast_le.mpr hcov_le).trans hbound

/-- Exact `d' = 2 * u + 1` specialization of Tietäväinen's shortened covering bound (`1 ≤ u`). -/
theorem coveringRadius_le_krawtchoukMinRoot_sub_one_of_dual_eq_two_mul_add_one
    (C : LinearCode F ι) {u : ℕ} (hu : 1 ≤ u)
    (hd : (C.euclideanDual : Set (ι → F)).hammingMinDist = 2 * u + 1) :
    (coveringRadius (C : Set (ι → F)) : ℝ) ≤
      krawtchoukMinRoot (Fintype.card F) (Fintype.card ι - 1) u :=
  coveringRadius_le_krawtchoukMinRoot_sub_one_of_two_mul_add_one_le_dual C hu hd.ge

/-- Exact `d' = 2 * v - 1` specialization (`2 ≤ v`) of Tietäväinen's shortened covering bound,
yielding `coveringRadius C ≤ krawtchoukMinRoot |F| (|ι| - 1) (v - 1)`. -/
theorem coveringRadius_le_krawtchoukMinRoot_sub_one_of_dual_eq_two_mul_sub_one
    (C : LinearCode F ι) {v : ℕ} (hv : 2 ≤ v)
    (hd : (C.euclideanDual : Set (ι → F)).hammingMinDist = 2 * v - 1) :
    (coveringRadius (C : Set (ι → F)) : ℝ) ≤
      krawtchoukMinRoot (Fintype.card F) (Fintype.card ι - 1) (v - 1) := by
  have hd' : (C.euclideanDual : Set (ι → F)).hammingMinDist = 2 * (v - 1) + 1 := by omega
  exact coveringRadius_le_krawtchoukMinRoot_sub_one_of_dual_eq_two_mul_add_one C (by omega) hd'

end TietavainenBound

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma euclideanDual_extendedBinaryHammingCode_three :
    (extendedBinaryHammingCode 3).euclideanDual = extendedBinaryHammingCode 3 := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · intro u hu
    rw [mem_euclideanDual_extendedBinaryHammingCode_iff] at hu
    obtain ⟨a, c, rfl⟩ := hu
    rw [mem_extendedBinaryHammingCode_iff]
    revert a c
    decide
  · have hsum := Submodule.finrank_add_finrank_euclideanDual (extendedBinaryHammingCode 3)
    rw [finrank_extendedBinaryHammingCode 3] at hsum
    have hcard : Fintype.card (Fin 3 → ZMod 2) = 8 := by simp [ZMod.card]
    rw [hcard] at hsum
    rw [finrank_extendedBinaryHammingCode 3]
    omega

/-- **Non-vacuity witness on `(extendedBinaryHammingCode 3).euclideanDual`**: the `[8, 4, 4]_2`
code $C = (\mathcal{H}_3^*)^\perp$ has dual minimum distance `d' = 4 = 2 * 2` and exact covering
radius `2 ≤ krawtchoukMinRoot 2 8 2`. -/
theorem tietavainen_witness_extendedBinaryHammingCode_three :
    (((extendedBinaryHammingCode 3).euclideanDual).euclideanDual :
        Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 ∧
      coveringRadius ((extendedBinaryHammingCode 3).euclideanDual :
        Set ((Fin 3 → ZMod 2) → ZMod 2)) = 2 ∧
      (coveringRadius ((extendedBinaryHammingCode 3).euclideanDual :
        Set ((Fin 3 → ZMod 2) → ZMod 2)) : ℝ) ≤ krawtchoukMinRoot 2 8 2 := by
  have hcov : coveringRadius ((extendedBinaryHammingCode 3).euclideanDual :
      Set ((Fin 3 → ZMod 2) → ZMod 2)) = 2 := by
    rw [euclideanDual_extendedBinaryHammingCode_three]
    exact coveringRadius_extendedBinaryHammingCode (by decide)
  have hd : (((extendedBinaryHammingCode 3).euclideanDual).euclideanDual :
      Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
    rw [Submodule.euclideanDual_euclideanDual]
    exact hammingMinDist_extendedBinaryHammingCode (by decide)
  have hbound := coveringRadius_le_krawtchoukMinRoot_of_dual_eq_two_mul
    (extendedBinaryHammingCode 3).euclideanDual (u := 2) (by decide) hd
  have hcards : Fintype.card (ZMod 2) = 2 ∧ Fintype.card (Fin 3 → ZMod 2) = 8 := by
    simp [ZMod.card]
  rw [hcards.1, hcards.2] at hbound
  exact ⟨hd, hcov, hbound⟩

/-- **Sharpness witness on `(binaryHammingCode 3).euclideanDual`**: the `[7, 3, 4]_2` binary
Simplex code $C = \mathcal{H}_3^\perp$ has odd dual minimum distance `d' = 3 = 2 * 1 + 1` and
attains equality `coveringRadius C = 3 = krawtchoukMinRoot 2 6 1`, while
`krawtchoukMinRoot 2 6 2 < 3`, demonstrating that `u = 1` (i.e. `v - 1` for `d' = 2 * v - 1`) is
sharp for odd dual distances. -/
theorem tietavainen_sharpness_binaryHammingCode_three :
    (((binaryHammingCode 3).euclideanDual).euclideanDual :
        Set (NonzeroBitVec 3 → ZMod 2)).hammingMinDist = 3 ∧
      coveringRadius ((binaryHammingCode 3).euclideanDual :
        Set (NonzeroBitVec 3 → ZMod 2)) = 3 ∧
      krawtchoukMinRoot 2 6 1 = 3 ∧
      (coveringRadius ((binaryHammingCode 3).euclideanDual :
        Set (NonzeroBitVec 3 → ZMod 2)) : ℝ) ≤ krawtchoukMinRoot 2 6 1 ∧
      krawtchoukMinRoot 2 6 2 < 3 := by
  let S3 := (binaryHammingCode 3).euclideanDual
  have hd : (S3.euclideanDual : Set (NonzeroBitVec 3 → ZMod 2)).hammingMinDist = 3 := by
    rw [Submodule.euclideanDual_euclideanDual]
    exact hammingMinDist_binaryHammingCode (by decide)
  have hroot1 : krawtchoukMinRoot 2 6 1 = 3 := by
    rw [krawtchoukMinRoot_one_eq (by decide) 6]
    norm_num
  have hroot2 : krawtchoukMinRoot 2 6 2 < 3 := by
    rw [krawtchoukMinRoot_two_eq (by decide) 6]
    have hpos : 0 < Real.sqrt (4 * ((2 : ℝ) - 1) * 6 + ((2 : ℝ) - 2) ^ 2) / (2 * 2) :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    have hlead : (1 - 1 / (2 : ℝ)) * (6 : ℝ) - 1 / 2 + 1 / (2 : ℝ) = 3 := by norm_num
    push_cast at hpos hlead ⊢
    linarith
  have hbound := coveringRadius_le_krawtchoukMinRoot_sub_one_of_dual_eq_two_mul_add_one S3
    (u := 1) (by decide) hd
  simp only [ZMod.card, card_nonzeroBitVec] at hbound
  norm_num at hbound
  have hcov_le : coveringRadius (S3 : Set (NonzeroBitVec 3 → ZMod 2)) ≤ 3 := by
    rw [hroot1] at hbound
    exact_mod_cast hbound
  have hcov_ge : 3 ≤ coveringRadius (S3 : Set (NonzeroBitVec 3 → ZMod 2)) := by
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) :=
      Fintype.ofEquiv _ (nonzeroBitVecEquivProj 3)
    have hS3_eq : S3 =
        reindex (simplexCode (ZMod 2) (Fin 3 → ZMod 2)) (nonzeroBitVecEquivProj 3) := by
      dsimp [S3]
      rw [binaryHammingCode_eq_reindex_projectiveHammingCode 3, euclideanDual_reindex,
        euclideanDual_projectiveHammingCode]
    let y : NonzeroBitVec 3 → ZMod 2 := Function.const (NonzeroBitVec 3) 1
    have hy_const : y = Function.const (NonzeroBitVec 3) (1 : ZMod 2) := rfl
    have hy_norm : hammingNorm y = 7 := by
      rw [hy_const, hammingNorm_const]
      simp [card_nonzeroBitVec]
    have hy_inf : 3 ≤ hammingDistInf y (S3 : Set (NonzeroBitVec 3 → ZMod 2)) := by
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y ⟨0, S3.zero_mem⟩
      rw [← hdist]
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [hammingDist_zero_right, hy_norm]
        decide
      · have hc' : c ∈ reindex (simplexCode (ZMod 2) (Fin 3 → ZMod 2))
            (nonzeroBitVecEquivProj 3) := hS3_eq ▸ hc
        obtain ⟨w, hw, hwc⟩ := mem_reindex.mp hc'
        have hc_eq : c = w ∘ nonzeroBitVecEquivProj 3 := funext fun v ↦ (hwc v).symm
        have hw0 : w ≠ 0 := fun h0 ↦ hc0 (by simp [hc_eq, h0])
        have hc_norm : hammingNorm c = 4 := by
          rw [hc_eq, Equiv.hammingNorm_comp, hammingNorm_eq_of_mem_simplexCode hw hw0, ZMod.card,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          decide
        have htri : hammingNorm y ≤ hammingDist y c + hammingNorm c := by
          have h := hammingNorm_add_le (y - c) c
          rwa [sub_add_cancel, ← hammingDist_eq_hammingNorm_sub] at h
        omega
    exact hy_inf.trans (hammingDistInf_le_coveringRadius ⟨0, S3.zero_mem⟩ y)
  have hcov : coveringRadius (S3 : Set (NonzeroBitVec 3 → ZMod 2)) = 3 :=
    le_antisymm hcov_le hcov_ge
  exact ⟨hd, hcov, hroot1, by rw [hcov, hroot1]; norm_num, hroot2⟩

end Witnesses

end CodingTheory
