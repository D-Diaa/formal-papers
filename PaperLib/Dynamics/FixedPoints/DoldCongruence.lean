module

public import PaperLib.Dynamics.FixedPoints.FixedPointIndex
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Binomial

/-!
# Hyperbolic Fixed-Point Signs, Dold Congruences, and Logarithmic Recurrences

This module formalizes real diagonal hyperbolic eigenvalue tuples and their local fixed-point index
parity under iteration (`Dynamics.diagCoordMap`, `Dynamics.IsHyperbolicEigenvalues`,
`Dynamics.hyperbolicIndexSign`, `Dynamics.hyperbolicIterateIndexSign`), arithmetic Dold congruences
and unique integer Dold exponents via Möbius inversion (`Dynamics.moebiusDivisorSum`,
`Dynamics.divisorLinearSum`, `Dynamics.doldExponentInt`, `Dynamics.doldExponent`,
`Dynamics.IsDoldCongruent`, `Dynamics.dold_congruence_tfae`), topological fixed-point index
additivity and Dold congruence closure along isolated periodic orbits
(`Dynamics.cyclicOrbitIterateSeq`,
`Dynamics.IsFixedPointIndex.apply_iterate_mul_eq_cyclicOrbitIterateSeq`,
`Dynamics.isDoldCongruent_cyclicOrbitIterateSeq`), signed negative binomial / multichoose
identities (`Ring.succ_mul_multichoose`, `BinomialRing.neg_one_pow_mul_choose_neg`), and formal
logarithmic-derivative recurrences (`Ring.log_recurrence_iff_eq_multichoose`,
`Dynamics.succ_mul_symProdIndex_eq_sum_iff_iterateIndex_succ_eq_sub_sum`).

## Main declarations

- `Dynamics.diagCoordMap`, `Dynamics.IsHyperbolicEigenvalues`, `Dynamics.sigmaMinus`,
  `Dynamics.sigmaPlus`, `Dynamics.hyperbolicIndexSign`, `Dynamics.hyperbolicIterateIndexSign`,
  `Dynamics.hyperbolicIndexSign_pow_eq_hyperbolicIterateIndexSign`.
- `Dynamics.moebiusDivisorSum`, `Dynamics.divisorLinearSum`, `Dynamics.doldExponentInt`,
  `Dynamics.doldExponent`, `Dynamics.IsDoldCongruent`,
  `Dynamics.isDoldCongruent_iff_existsUnique_doldExponents`, `Dynamics.dold_congruence_tfae`.
- `Dynamics.hyperbolicDoldExponents`, `Dynamics.constDoldExponents`,
  `Dynamics.cyclicOrbitIterateSeq`, `Dynamics.cyclicOrbitDoldExponents`,
  `Dynamics.IsFixedPointIndex.apply_iterate_mul_eq_cyclicOrbitIterateSeq`,
  `Dynamics.isDoldCongruent_cyclicOrbitIterateSeq`.
- `Ring.succ_mul_multichoose`, `Ring.neg_one_pow_mul_choose_neg_eq_multichoose`,
  `BinomialRing.neg_one_pow_mul_choose_neg`, `Ring.succ_mul_multichoose_eq_sum`,
  `Ring.eq_multichoose_of_log_recurrence`, `Ring.log_recurrence_iff_eq_multichoose`,
  `Dynamics.succ_mul_symProdIndex_eq_sum_iff_iterateIndex_succ_eq_sub_sum`.
-/

@[expose] public section

namespace Dynamics

open Function Set Filter Topology

section HyperbolicIndexAndDoldCongruences

/-- Diagonal coordinate map $L_c(x)_j = c_j x_j$ on $\mathbb{R}^d$ for `c : Fin d → ℝ`. -/
def diagCoordMap {d : ℕ} (c : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ := fun j ↦ c j * x j

/-- Definitional equality for `Dynamics.diagCoordMap`. -/
theorem diagCoordMap_def {d : ℕ} (c : Fin d → ℝ) :
    diagCoordMap c = fun x j ↦ c j * x j := rfl

/-- Coordinate evaluation of `Dynamics.diagCoordMap`. -/
@[simp, grind =]
theorem diagCoordMap_apply {d : ℕ} (c : Fin d → ℝ) (x : Fin d → ℝ) (j : Fin d) :
    diagCoordMap c x j = c j * x j := rfl

/-- Evaluating the $k$-th iterate of `diagCoordMap c` at coordinate $j$ gives $c_j^k x_j$. -/
theorem iterate_diagCoordMap_apply {d : ℕ} (c : Fin d → ℝ) (k : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    (diagCoordMap c)^[k] x j = (c j) ^ k * x j := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, diagCoordMap_apply, pow_succ, mul_assoc]

/-- The $k$-th iterate of `diagCoordMap c` equals `diagCoordMap (c ^ k)`. -/
@[simp, grind =]
theorem iterate_diagCoordMap {d : ℕ} (c : Fin d → ℝ) (k : ℕ) :
    (diagCoordMap c)^[k] = diagCoordMap (c ^ k) := by
  ext x j; exact iterate_diagCoordMap_apply c k x j

/-- Hyperbolicity predicate for real diagonal eigenvalues $c$: $|c_j| \neq 1$ for all $j$. -/
def IsHyperbolicEigenvalues {d : ℕ} (c : Fin d → ℝ) : Prop := ∀ j : Fin d, |c j| ≠ 1

/-- Definitional equality for `Dynamics.IsHyperbolicEigenvalues`. -/
theorem isHyperbolicEigenvalues_def {d : ℕ} (c : Fin d → ℝ) :
    IsHyperbolicEigenvalues c = (∀ j : Fin d, |c j| ≠ 1) := rfl

/-- Characterization of `Dynamics.IsHyperbolicEigenvalues`. -/
@[simp, grind =]
theorem isHyperbolicEigenvalues_iff {d : ℕ} (c : Fin d → ℝ) :
    IsHyperbolicEigenvalues c ↔ ∀ j : Fin d, |c j| ≠ 1 := Iff.rfl

/-- If `c : Fin d → ℝ` is hyperbolic and $k > 0$, then $c^k$ is hyperbolic. -/
theorem IsHyperbolicEigenvalues.pow {d : ℕ} {c : Fin d → ℝ} (hc : IsHyperbolicEigenvalues c)
    {k : ℕ} (hk : 0 < k) : IsHyperbolicEigenvalues (c ^ k) := by
  intro j; rw [Pi.pow_apply, abs_pow]
  rcases lt_or_gt_of_ne (hc j) with hlt | hgt
  · exact (pow_lt_one₀ (abs_nonneg (c j)) hlt hk.ne').ne
  · exact (one_lt_pow₀ hgt hk.ne').ne'

/-- If `c : Fin d → ℝ` is hyperbolic, $0$ is the unique fixed point of `diagCoordMap c`. -/
theorem IsHyperbolicEigenvalues.fixedPoints_diagCoordMap {d : ℕ} {c : Fin d → ℝ}
    (hc : IsHyperbolicEigenvalues c) : fixedPoints (diagCoordMap c) = {0} := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt, funext_iff, diagCoordMap_apply, Pi.zero_apply,
    mem_singleton_iff]
  refine ⟨fun hx j ↦ ?_, fun hx j ↦ by simp [hx j]⟩
  rcases mul_eq_zero.mp (by linarith [hx j] : (c j - 1) * x j = 0) with hcj | hxj
  · exfalso; apply hc j; simp [sub_eq_zero.mp hcj]
  · exact hxj

/-- Negative-spectrum parity $\sigma^-(c)$ (`Bool`), `true` iff $\#\{i \mid c_i < -1\}$ is odd. -/
noncomputable def sigmaMinus {d : ℕ} (c : Fin d → ℝ) : Bool :=
  decide (Odd {i : Fin d | c i < -1}.ncard)

/-- Definitional equality for `Dynamics.sigmaMinus`. -/
theorem sigmaMinus_def {d : ℕ} (c : Fin d → ℝ) :
    sigmaMinus c = decide (Odd {i : Fin d | c i < -1}.ncard) := rfl

/-- Boolean characterization of `Dynamics.sigmaMinus`. -/
@[simp, grind =]
theorem sigmaMinus_eq_true_iff {d : ℕ} (c : Fin d → ℝ) :
    sigmaMinus c = true ↔ Odd {i : Fin d | c i < -1}.ncard := decide_eq_true_iff

/-- Positive-spectrum parity $\sigma^+(c)$ (`Bool`), `true` iff $\#\{i \mid 1 < c_i\}$ is odd. -/
noncomputable def sigmaPlus {d : ℕ} (c : Fin d → ℝ) : Bool :=
  decide (Odd {i : Fin d | 1 < c i}.ncard)

/-- Definitional equality for `Dynamics.sigmaPlus`. -/
theorem sigmaPlus_def {d : ℕ} (c : Fin d → ℝ) :
    sigmaPlus c = decide (Odd {i : Fin d | 1 < c i}.ncard) := rfl

/-- Boolean characterization of `Dynamics.sigmaPlus`. -/
@[simp, grind =]
theorem sigmaPlus_eq_true_iff {d : ℕ} (c : Fin d → ℝ) :
    sigmaPlus c = true ↔ Odd {i : Fin d | 1 < c i}.ncard := decide_eq_true_iff

/-- For odd $k$ and real $x$, $x^k < -1$ holds if and only if $x < -1$. -/
theorem odd_pow_lt_neg_one_iff {x : ℝ} {k : ℕ} (hk : Odd k) : x ^ k < -1 ↔ x < -1 := by
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hk
  refine ⟨?_, fun hx ↦ by
    have hpow : 1 < (-x) ^ k := one_lt_pow₀ (by linarith) hk0
    rw [hk.neg_pow] at hpow; linarith⟩
  contrapose!; intro hx; rcases le_or_gt 0 x with hx0 | hx0
  · exact le_trans (by norm_num) (pow_nonneg hx0 k)
  · have hpow : (-x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [hk.neg_pow] at hpow; linarith

/-- For odd $k$ and real $x$, $1 < x^k$ holds if and only if $1 < x$. -/
theorem odd_one_lt_pow_iff {x : ℝ} {k : ℕ} (hk : Odd k) : 1 < x ^ k ↔ 1 < x := by
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hk
  refine ⟨?_, fun hx ↦ one_lt_pow₀ hx hk0⟩
  contrapose!; intro hx; rcases le_or_gt x 0 with hx0 | hx0
  · exact le_trans ((Odd.pow_nonpos_iff hk).mpr hx0) (by norm_num)
  · exact pow_le_one₀ hx0.le hx

/-- For nonzero even $k$ and real $x$, $1 < x^k$ holds if and only if $x < -1$ or $1 < x$. -/
theorem even_one_lt_pow_iff {x : ℝ} {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    1 < x ^ k ↔ x < -1 ∨ 1 < x := by
  have habs : x ^ k = |x| ^ k := (hk.pow_abs x).symm
  have hpow : 1 < |x| ^ k ↔ 1 < |x| :=
    ⟨by contrapose!; exact pow_le_one₀ (abs_nonneg x), fun hx ↦ one_lt_pow₀ hx hk0⟩
  rw [habs, hpow, lt_abs, lt_neg, or_comm]

/-- Raising $c$ to an odd power preserves `sigmaMinus`. -/
theorem sigmaMinus_pow_of_odd {d : ℕ} (c : Fin d → ℝ) {k : ℕ} (hk : Odd k) :
    sigmaMinus (c ^ k) = sigmaMinus c := by
  simp only [sigmaMinus_def, Pi.pow_apply, odd_pow_lt_neg_one_iff hk]

/-- Raising $c$ to an odd power preserves `sigmaPlus`. -/
theorem sigmaPlus_pow_of_odd {d : ℕ} (c : Fin d → ℝ) {k : ℕ} (hk : Odd k) :
    sigmaPlus (c ^ k) = sigmaPlus c := by
  simp only [sigmaPlus_def, Pi.pow_apply, odd_one_lt_pow_iff hk]

/-- Raising $c$ to an even power makes `sigmaMinus` equal `false`. -/
theorem sigmaMinus_pow_of_even {d : ℕ} (c : Fin d → ℝ) {k : ℕ} (hk : Even k) :
    sigmaMinus (c ^ k) = false := by
  have hempty : {j : Fin d | (c ^ k) j < -1} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have : 0 ≤ c j ^ k := hk.pow_nonneg (c j)
      linarith [show c j ^ k < -1 from hj]
  rw [sigmaMinus_def, hempty, ncard_empty]
  decide

/-- For nonzero even $k$, `sigmaPlus (c ^ k)` equals `Bool.xor (sigmaMinus c) (sigmaPlus c)`. -/
theorem sigmaPlus_pow_of_even {d : ℕ} (c : Fin d → ℝ) {k : ℕ} (hk : Even k) (hk0 : k ≠ 0) :
    sigmaPlus (c ^ k) = Bool.xor (sigmaMinus c) (sigmaPlus c) := by
  let A : Set (Fin d) := {j | c j < -1}
  let B : Set (Fin d) := {j | 1 < c j}
  have hdisj : Disjoint A B := disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [show c _ < -1 from h1, show 1 < c _ from h2]
  have hunion : {j : Fin d | 1 < (c ^ k) j} = A ∪ B := by
    ext j; simp [A, B, Pi.pow_apply, even_one_lt_pow_iff hk hk0]
  have hcard : {j : Fin d | 1 < (c ^ k) j}.ncard = A.ncard + B.ncard := by
    rw [hunion, ncard_union_eq hdisj]
  rw [sigmaPlus_def, sigmaMinus_def, sigmaPlus_def, hcard]
  change decide (Odd (A.ncard + B.ncard)) = Bool.xor (decide (Odd A.ncard)) (decide (Odd B.ncard))
  rcases Nat.even_or_odd A.ncard with hA | hA <;> rcases Nat.even_or_odd B.ncard with hB | hB
  · rw [decide_eq_false (Nat.not_odd_iff_even.mpr hA),
      decide_eq_false (Nat.not_odd_iff_even.mpr hB),
      decide_eq_false (Nat.not_odd_iff_even.mpr (hA.add hB))]; rfl
  · rw [decide_eq_false (Nat.not_odd_iff_even.mpr hA),
      decide_eq_true hB, decide_eq_true (hA.add_odd hB)]; rfl
  · rw [decide_eq_true hA, decide_eq_false (Nat.not_odd_iff_even.mpr hB),
      decide_eq_true (hA.add_even hB)]; rfl
  · rw [decide_eq_true hA, decide_eq_true hB,
      decide_eq_false (Nat.not_odd_iff_even.mpr (hA.add_odd hB))]; rfl

/-- Local fixed-point index sign $(-1)^{\sigma^+(c)} \in \{-1, 1\}$ of hyperbolic eigenvalues $c$.
-/
noncomputable def hyperbolicIndexSign {d : ℕ} (c : Fin d → ℝ) : ℤ := if sigmaPlus c then -1 else 1

/-- Pointwise evaluation of `Dynamics.hyperbolicIndexSign`. -/
@[simp, grind =]
theorem hyperbolicIndexSign_apply {d : ℕ} (c : Fin d → ℝ) :
    hyperbolicIndexSign c = if sigmaPlus c then -1 else 1 := rfl

/-- Parity formula for the $k$-th iterate index of a hyperbolic fixed point: $(-1)^{\sigma^+(c)}$
for odd $k$ and $(-1)^{\sigma^-(c) \oplus \sigma^+(c)}$ for even $k$. -/
noncomputable def hyperbolicIterateIndexSign {d : ℕ} (c : Fin d → ℝ) (k : ℕ) : ℤ :=
  if Odd k then (if sigmaPlus c then -1 else 1)
  else (if Bool.xor (sigmaMinus c) (sigmaPlus c) then -1 else 1)

/-- Definitional equality for `Dynamics.hyperbolicIterateIndexSign`. -/
theorem hyperbolicIterateIndexSign_def {d : ℕ} (c : Fin d → ℝ) :
    hyperbolicIterateIndexSign c = fun k ↦
      if Odd k then (if sigmaPlus c then -1 else 1)
      else (if Bool.xor (sigmaMinus c) (sigmaPlus c) then -1 else 1) := rfl

/-- Pointwise evaluation of `Dynamics.hyperbolicIterateIndexSign`. -/
@[grind =]
theorem hyperbolicIterateIndexSign_apply {d : ℕ} (c : Fin d → ℝ) (k : ℕ) :
    hyperbolicIterateIndexSign c k =
      if Odd k then (if sigmaPlus c then -1 else 1)
      else (if Bool.xor (sigmaMinus c) (sigmaPlus c) then -1 else 1) := rfl

/-- For $k \ge 1$, `hyperbolicIndexSign (c ^ k)` equals `hyperbolicIterateIndexSign c k`. -/
theorem hyperbolicIndexSign_pow_eq_hyperbolicIterateIndexSign {d : ℕ} (c : Fin d → ℝ)
    {k : ℕ} (hk : 0 < k) : hyperbolicIndexSign (c ^ k) = hyperbolicIterateIndexSign c k := by
  rw [hyperbolicIndexSign_apply, hyperbolicIterateIndexSign_apply]
  rcases Nat.even_or_odd k with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven), sigmaPlus_pow_of_even c heven hk.ne']
  · rw [ite_eq_left hodd, sigmaPlus_pow_of_odd c hodd]

/-- Integer Möbius divisor sum $\sum_{d \mid n} \mu(n/d) i_d$ via `n.divisorsAntidiagonal`. -/
def moebiusDivisorSum (i : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * i x.2

/-- Definitional equality for `Dynamics.moebiusDivisorSum`. -/
theorem moebiusDivisorSum_def (i : ℕ → ℤ) :
    moebiusDivisorSum i = fun n ↦
      ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * i x.2 := rfl

/-- Pointwise evaluation of `Dynamics.moebiusDivisorSum`. -/
@[grind =]
theorem moebiusDivisorSum_apply (i : ℕ → ℤ) (n : ℕ) :
    moebiusDivisorSum i n =
      ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * i x.2 := rfl

/-- Evaluation of `Dynamics.moebiusDivisorSum` at $0$. -/
@[simp, grind =]
theorem moebiusDivisorSum_zero (i : ℕ → ℤ) : moebiusDivisorSum i 0 = 0 := by
  simp [moebiusDivisorSum_apply]

/-- Evaluation of `Dynamics.moebiusDivisorSum` at $1$. -/
@[simp, grind =]
theorem moebiusDivisorSum_one (i : ℕ → ℤ) : moebiusDivisorSum i 1 = i 1 := by
  simp [moebiusDivisorSum_apply]

/-- Rewriting `moebiusDivisorSum i n` as $\sum_{d \mid n} \mu(n / d) i_d$ over `n.divisors`. -/
theorem moebiusDivisorSum_eq_sum_divisors (i : ℕ → ℤ) (n : ℕ) :
    moebiusDivisorSum i n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * i d := by
  rw [moebiusDivisorSum_apply,
    ← Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ ArithmeticFunction.moebius x * i y)]

/-- Möbius inversion identity: for $n > 0$, `∑ d ∈ n.divisors, moebiusDivisorSum i d = i n`. -/
theorem sum_divisors_moebiusDivisorSum (i : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, moebiusDivisorSum i d = i n :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := moebiusDivisorSum i) (g := i)).mpr
    (fun _ _ ↦ rfl) n hn

/-- The weighted divisor linear sum $\sum_{d \mid n} d \cdot a_d$. -/
def divisorLinearSum (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) * a d

/-- Definitional equality for `Dynamics.divisorLinearSum`. -/
theorem divisorLinearSum_def (a : ℕ → ℤ) :
    divisorLinearSum a = fun (n : ℕ) ↦ ∑ d ∈ n.divisors, (d : ℤ) * a d := rfl

/-- Pointwise evaluation of `Dynamics.divisorLinearSum`. -/
@[grind =]
theorem divisorLinearSum_apply (a : ℕ → ℤ) (n : ℕ) :
    divisorLinearSum a n = ∑ d ∈ n.divisors, (d : ℤ) * a d := rfl

/-- Evaluation of `Dynamics.divisorLinearSum` at $0$. -/
@[simp, grind =]
theorem divisorLinearSum_zero (a : ℕ → ℤ) : divisorLinearSum a 0 = 0 := by
  simp [divisorLinearSum_apply]

/-- Evaluation of `Dynamics.divisorLinearSum` at $1$. -/
@[simp, grind =]
theorem divisorLinearSum_one (a : ℕ → ℤ) : divisorLinearSum a 1 = a 1 := by
  simp [divisorLinearSum_apply]

/-- Integer Dold exponent sequence $a_n = \lfloor M_i(n) / n \rfloor$ (with $a_0 = 0$). -/
def doldExponentInt (i : ℕ → ℤ) (n : ℕ) : ℤ := if n = 0 then 0 else moebiusDivisorSum i n / ↑n

/-- Definitional equality for `Dynamics.doldExponentInt`. -/
theorem doldExponentInt_def (i : ℕ → ℤ) :
    doldExponentInt i = fun n ↦ if n = 0 then 0 else moebiusDivisorSum i n / ↑n := rfl

/-- Pointwise evaluation of `Dynamics.doldExponentInt`. -/
@[grind =]
theorem doldExponentInt_apply (i : ℕ → ℤ) (n : ℕ) :
    doldExponentInt i n = if n = 0 then 0 else moebiusDivisorSum i n / ↑n := rfl

/-- Evaluation of `Dynamics.doldExponentInt` at $0$. -/
@[simp, grind =]
theorem doldExponentInt_zero (i : ℕ → ℤ) : doldExponentInt i 0 = 0 := rfl

/-- Evaluation of `Dynamics.doldExponentInt` at a nonzero index $n$. -/
@[simp, grind =]
theorem doldExponentInt_of_ne_zero (i : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    doldExponentInt i n = moebiusDivisorSum i n / ↑n := by simp [doldExponentInt_apply, hn]

/-- Rational Möbius-inverted Dold exponent $a_n = \frac{1}{n} \sum_{d \mid n} \mu(n/d) i_d \in
\mathbb{Q}$ for $n \ge 1$ (and $0$ at $n = 0$). -/
noncomputable def doldExponent (i : ℕ → ℤ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else (moebiusDivisorSum i n : ℚ) / ↑n

/-- Definitional equality for `Dynamics.doldExponent`. -/
theorem doldExponent_def (i : ℕ → ℤ) :
    doldExponent i = fun n ↦ if n = 0 then 0 else (moebiusDivisorSum i n : ℚ) / ↑n := rfl

/-- Pointwise evaluation of `Dynamics.doldExponent`. -/
@[grind =]
theorem doldExponent_apply (i : ℕ → ℤ) (n : ℕ) :
    doldExponent i n = if n = 0 then 0 else (moebiusDivisorSum i n : ℚ) / ↑n := rfl

/-- Evaluation of `Dynamics.doldExponent` at $0$. -/
@[simp, grind =]
theorem doldExponent_zero (i : ℕ → ℤ) : doldExponent i 0 = 0 := rfl

/-- Evaluation of `Dynamics.doldExponent` at a nonzero index $n$. -/
@[simp, grind =]
theorem doldExponent_eq_moebiusDivisorSum_div (i : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    doldExponent i n = (moebiusDivisorSum i n : ℚ) / ↑n := by simp [doldExponent_apply, hn]

/-- Rational divisor-sum identity for `doldExponent`: for every $n \ge 1$,
`∑ k ∈ n.divisors, (k : ℚ) * doldExponent i k = (i n : ℚ)`. -/
theorem sum_divisors_mul_doldExponent (i : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ n.divisors, (k : ℚ) * doldExponent i k = (i n : ℚ) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hcongr : ∑ k ∈ n.divisors, (k : ℚ) * doldExponent i k =
      ∑ k ∈ n.divisors, (moebiusDivisorSum i k : ℚ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 hn_pos).ne'
      rw [doldExponent_eq_moebiusDivisorSum_div i hk0,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk0)]
  rw [hcongr, ← Int.cast_sum, sum_divisors_moebiusDivisorSum i hn_pos]

/-- For $n \ge 1$, `doldExponent i n` is an integer cast iff $n$ divides `moebiusDivisorSum i n`. -/
theorem doldExponent_mem_range_intCast_iff_dvd_moebiusDivisorSum (i : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    doldExponent i n ∈ Set.range (Int.cast : ℤ → ℚ) ↔ (n : ℤ) ∣ moebiusDivisorSum i n := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hn_cast : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [doldExponent_eq_moebiusDivisorSum_div i hn0]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · have hmul : (moebiusDivisorSum i n : ℚ) = ((n : ℤ) * a : ℤ) := by
      push_cast; rw [ha, mul_div_cancel₀ _ hn_cast]
    exact_mod_cast hmul
  · rw [ha]; push_cast; rw [mul_div_cancel_left₀ _ hn_cast]

/-- Uniqueness of the Dold exponents up to order $N$: if $a : \mathbb{N} \to \mathbb{Z}$ satisfies
$i_m = \sum_{k \mid m} k a_k$ for all $1 \le m \le N$, then `(a n : ℚ) = doldExponent i n` for all
$1 \le n \le N$. -/
theorem eq_doldExponent_of_sum_divisors_mul_eq {i a : ℕ → ℤ} {N : ℕ}
    (ha : ∀ m, 1 ≤ m → m ≤ N → i m = ∑ k ∈ m.divisors, (k : ℤ) * a k)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) : (a n : ℚ) = doldExponent i n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    have hn_cast : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have h1 := sum_divisors_mul_doldExponent i hn1
    have h2 : (i n : ℚ) = ∑ k ∈ n.divisors, (k : ℚ) * (a k : ℚ) := by exact_mod_cast ha n hn1 hnN
    rw [h2] at h1
    have hsplit1 := Finset.add_sum_erase n.divisors
      (fun k ↦ (k : ℚ) * doldExponent i k) (Nat.mem_divisors_self n hn0)
    have hsplit2 := Finset.add_sum_erase n.divisors
      (fun k ↦ (k : ℚ) * (a k : ℚ)) (Nat.mem_divisors_self n hn0)
    have herase : ∑ k ∈ n.divisors.erase n, (k : ℚ) * doldExponent i k =
        ∑ k ∈ n.divisors.erase n, (k : ℚ) * (a k : ℚ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_div : k ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hk).2).1
        have hk_le : k ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hk_div
        rw [ih k (lt_of_le_of_ne hk_le (Finset.mem_erase.mp hk).1)
          (Nat.pos_of_dvd_of_pos hk_div (Nat.pos_of_ne_zero hn0)) (hk_le.trans hnN)]
    rw [← hsplit1, ← hsplit2, herase] at h1; exact mul_left_cancel₀ hn_cast (by linarith)

/-- Dold congruence predicate: $n \mid \sum_{d \mid n} \mu(n/d) i_d$ for every $n \ge 1$. -/
def IsDoldCongruent (i : ℕ → ℤ) : Prop := ∀ n : ℕ, 0 < n → (n : ℤ) ∣ moebiusDivisorSum i n

/-- Definitional equality for `Dynamics.IsDoldCongruent`. -/
theorem isDoldCongruent_def (i : ℕ → ℤ) :
    IsDoldCongruent i = (∀ n : ℕ, 0 < n → (n : ℤ) ∣ moebiusDivisorSum i n) := rfl

/-- Characterization of `Dynamics.IsDoldCongruent`. -/
@[simp, grind =]
theorem isDoldCongruent_iff (i : ℕ → ℤ) :
    IsDoldCongruent i ↔ ∀ n : ℕ, 0 < n → (n : ℤ) ∣ moebiusDivisorSum i n := Iff.rfl

/-- Möbius inversion recovers $n \cdot a(n)$ from `divisorLinearSum a` for every $n > 0$. -/
theorem moebiusDivisorSum_divisorLinearSum (a : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    moebiusDivisorSum (divisorLinearSum a) n = (n : ℤ) * a n :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d ↦ (d : ℤ) * a d) (g := divisorLinearSum a)).mp (fun _ _ ↦ rfl) n hn

/-- If `i` satisfies `IsDoldCongruent`, `divisorLinearSum (doldExponentInt i) n` equals `i n`. -/
theorem divisorLinearSum_doldExponentInt {i : ℕ → ℤ} (hi : IsDoldCongruent i)
    {n : ℕ} (hn : 0 < n) : divisorLinearSum (doldExponentInt i) n = i n := by
  let F : ℕ → ℤ := fun d ↦ (d : ℤ) * doldExponentInt i d
  have hmoeb : ∀ m : ℕ, m > 0 →
      ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * i x.2 = F m := fun m hm ↦ by
    dsimp [F]; rw [doldExponentInt_of_ne_zero i hm.ne']; exact (Int.mul_ediv_cancel' (hi m hm)).symm
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := F) (g := i)).mpr hmoeb n hn

/-- Two integer sequences normalized at $0$ with equal `divisorLinearSum` for $n > 0$ are equal. -/
theorem divisorLinearSum_injective {a₁ a₂ : ℕ → ℤ} (ha₁ : a₁ 0 = 0) (ha₂ : a₂ 0 = 0)
    (h : ∀ n > 0, divisorLinearSum a₁ n = divisorLinearSum a₂ n) : a₁ = a₂ := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · exact ha₁.trans ha₂.symm
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hmoeb : moebiusDivisorSum (divisorLinearSum a₁) n =
        moebiusDivisorSum (divisorLinearSum a₂) n :=
      Finset.sum_congr rfl fun x hx ↦
        by rw [h x.2 (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx))]
    rw [moebiusDivisorSum_divisorLinearSum a₁ hn_pos,
      moebiusDivisorSum_divisorLinearSum a₂ hn_pos] at hmoeb
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hmoeb

/-- An integer sequence $i : \mathbb{N} \to \mathbb{Z}$ satisfies Dold's congruences if and only if
there exists a unique $a : \mathbb{N} \to \mathbb{Z}$ with $a(0) = 0$ and
$i(n) = \sum_{d \mid n} d \cdot a(d)$ for all $n \ge 1$. -/
theorem isDoldCongruent_iff_existsUnique_doldExponents (i : ℕ → ℤ) :
    IsDoldCongruent i ↔ ∃! a : ℕ → ℤ, a 0 = 0 ∧ ∀ n > 0, divisorLinearSum a n = i n := by
  refine ⟨fun hi ↦ ⟨doldExponentInt i, ⟨rfl, fun n hn ↦ divisorLinearSum_doldExponentInt hi hn⟩,
    fun a ⟨ha0, han⟩ ↦ divisorLinearSum_injective ha0 rfl fun n hn ↦ by
      rw [han n hn, divisorLinearSum_doldExponentInt hi hn]⟩, ?_⟩
  rintro ⟨a, ⟨_, han⟩, _⟩ n hn
  have hmoeb : moebiusDivisorSum i n = moebiusDivisorSum (divisorLinearSum a) n :=
    Finset.sum_congr rfl fun x hx ↦
      by rw [han x.2 (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx))]
  rw [hmoeb, moebiusDivisorSum_divisorLinearSum a hn]
  exact dvd_mul_right (n : ℤ) (a n)

/-- Bundled `List.TFAE` equivalence of the three Dold congruence characterizations for an integer
sequence $i : \mathbb{N} \to \mathbb{Z}$. -/
theorem dold_congruence_tfae (i : ℕ → ℤ) :
    List.TFAE [
      IsDoldCongruent i,
      ∀ n : ℕ, 1 ≤ n → doldExponent i n ∈ Set.range (Int.cast : ℤ → ℚ),
      ∃! a : ℕ → ℤ, a 0 = 0 ∧ ∀ n > 0, divisorLinearSum a n = i n] := by
  tfae_have 1 ↔ 2 :=
    forall₂_congr fun n hn ↦ (doldExponent_mem_range_intCast_iff_dvd_moebiusDivisorSum i hn).symm
  tfae_have 1 ↔ 3 := isDoldCongruent_iff_existsUnique_doldExponents i
  tfae_finish

/-- Explicit Dold exponents for a hyperbolic fixed point with eigenvalues $c$. -/
noncomputable def hyperbolicDoldExponents {d : ℕ} (c : Fin d → ℝ) (k : ℕ) : ℤ :=
  if k = 1 then hyperbolicIterateIndexSign c 1
  else if k = 2 then (hyperbolicIterateIndexSign c 2 - hyperbolicIterateIndexSign c 1) / 2
  else 0

/-- Definitional equality for `Dynamics.hyperbolicDoldExponents`. -/
theorem hyperbolicDoldExponents_def {d : ℕ} (c : Fin d → ℝ) :
    hyperbolicDoldExponents c = fun k ↦
      if k = 1 then hyperbolicIterateIndexSign c 1
      else if k = 2 then (hyperbolicIterateIndexSign c 2 - hyperbolicIterateIndexSign c 1) / 2
      else 0 := rfl

/-- Pointwise evaluation of `Dynamics.hyperbolicDoldExponents`. -/
@[grind =]
theorem hyperbolicDoldExponents_apply {d : ℕ} (c : Fin d → ℝ) (k : ℕ) :
    hyperbolicDoldExponents c k =
      if k = 1 then hyperbolicIterateIndexSign c 1
      else if k = 2 then (hyperbolicIterateIndexSign c 2 - hyperbolicIterateIndexSign c 1) / 2
      else 0 := rfl

/-- Evaluation of `Dynamics.hyperbolicDoldExponents` at $0$. -/
@[simp, grind =]
theorem hyperbolicDoldExponents_zero {d : ℕ} (c : Fin d → ℝ) :
    hyperbolicDoldExponents c 0 = 0 := rfl

/-- Evaluation of `Dynamics.hyperbolicDoldExponents` at $1$. -/
@[simp, grind =]
theorem hyperbolicDoldExponents_one {d : ℕ} (c : Fin d → ℝ) :
    hyperbolicDoldExponents c 1 = hyperbolicIterateIndexSign c 1 := rfl

/-- Evaluation of `Dynamics.hyperbolicDoldExponents` at $2$. -/
@[simp, grind =]
theorem hyperbolicDoldExponents_two {d : ℕ} (c : Fin d → ℝ) :
    hyperbolicDoldExponents c 2 =
      (hyperbolicIterateIndexSign c 2 - hyperbolicIterateIndexSign c 1) / 2 := rfl

/-- Twice the integer quotient of the hyperbolic sign difference by $2$ recovers the difference. -/
theorem two_mul_hyperbolicDoldExponents_two {d : ℕ} (c : Fin d → ℝ) :
    2 * ((hyperbolicIterateIndexSign c 2 - hyperbolicIterateIndexSign c 1) / 2) =
      hyperbolicIterateIndexSign c 2 - hyperbolicIterateIndexSign c 1 := by
  have h1 : Odd 1 := by decide
  have h2 : ¬ Odd 2 := by decide
  simp only [hyperbolicIterateIndexSign_apply, ite_eq_left h1, ite_eq_right h2]
  cases sigmaMinus c <;> cases sigmaPlus c <;> decide

/-- For $n > 0$, `divisorLinearSum (hyperbolicDoldExponents c) n` recovers the iterate sign. -/
theorem divisorLinearSum_hyperbolicDoldExponents {d : ℕ} (c : Fin d → ℝ) {n : ℕ} (hn : 0 < n) :
    divisorLinearSum (hyperbolicDoldExponents c) n = hyperbolicIterateIndexSign c n := by
  rw [divisorLinearSum_apply]
  let a₁ := hyperbolicIterateIndexSign c 1
  let a₂ := (hyperbolicIterateIndexSign c 2 - a₁) / 2
  have hfun : ∀ k ∈ n.divisors, (k : ℤ) * hyperbolicDoldExponents c k =
      (if k = 1 then a₁ else 0) + (if k = 2 then 2 * a₂ else 0) := fun k _ ↦ by
    rw [hyperbolicDoldExponents_apply]
    by_cases hk1 : k = 1
    · subst hk1; simp [a₁]
    · by_cases hk2 : k = 2 <;> simp [hk1, hk2, a₁, a₂]
  rw [Finset.sum_congr rfl hfun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩)]
  have h2_not_odd : ¬ Odd 2 := by decide
  rcases Nat.even_or_odd n with heven | hodd
  · rw [ite_eq_left (Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp heven, hn.ne'⟩),
      two_mul_hyperbolicDoldExponents_two]
    simp [a₁, hyperbolicIterateIndexSign_apply, ite_eq_right h2_not_odd,
      ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
  · have h2_not_mem : 2 ∉ n.divisors := fun hm ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.mem_divisors.mp hm).1)
    rw [ite_eq_right h2_not_mem, add_zero]
    simp [a₁, hyperbolicIterateIndexSign_apply, ite_eq_left hodd]

/-- Every hyperbolic fixed-point iterate index sequence satisfies Dold's congruences. -/
theorem isDoldCongruent_hyperbolicIterateIndexSign {d : ℕ} (c : Fin d → ℝ) :
    IsDoldCongruent (hyperbolicIterateIndexSign c) := by
  rw [isDoldCongruent_iff_existsUnique_doldExponents]
  refine ⟨hyperbolicDoldExponents c,
    ⟨hyperbolicDoldExponents_zero c, fun n hn ↦ divisorLinearSum_hyperbolicDoldExponents c hn⟩,
    fun a ⟨ha0, han⟩ ↦ divisorLinearSum_injective ha0 (hyperbolicDoldExponents_zero c) fun n hn ↦ by
      rw [han n hn, divisorLinearSum_hyperbolicDoldExponents c hn]⟩

/-- Dold exponent sequence for a constant iterate index sequence $i_n = c$. -/
def constDoldExponents (c : ℤ) (k : ℕ) : ℤ := if k = 1 then c else 0

/-- Definitional equality for `Dynamics.constDoldExponents`. -/
theorem constDoldExponents_def (c : ℤ) : constDoldExponents c = fun k ↦ if k = 1 then c else 0 :=
  rfl

/-- Pointwise evaluation of `Dynamics.constDoldExponents`. -/
@[grind =]
theorem constDoldExponents_apply (c : ℤ) (k : ℕ) :
    constDoldExponents c k = if k = 1 then c else 0 := rfl

/-- Evaluation of `Dynamics.constDoldExponents` at $0$. -/
@[simp, grind =]
theorem constDoldExponents_zero (c : ℤ) : constDoldExponents c 0 = 0 := rfl

/-- Evaluation of `Dynamics.constDoldExponents` at $1$. -/
@[simp, grind =]
theorem constDoldExponents_one (c : ℤ) : constDoldExponents c 1 = c := rfl

/-- For every $n > 0$, `divisorLinearSum (constDoldExponents c) n` equals $c$. -/
theorem divisorLinearSum_constDoldExponents (c : ℤ) {n : ℕ} (hn : 0 < n) :
    divisorLinearSum (constDoldExponents c) n = c := by
  rw [divisorLinearSum_apply]
  have hfun : ∀ d ∈ n.divisors, (d : ℤ) * constDoldExponents c d = if d = 1 then c else 0 :=
    fun d _ ↦ by rw [constDoldExponents_apply]; split_ifs with hd <;> simp [hd]
  rw [Finset.sum_congr rfl hfun, Finset.sum_ite_eq']; simp [Nat.mem_divisors, hn.ne']

/-- Every constant integer sequence $n \mapsto c$ satisfies Dold's congruences. -/
theorem isDoldCongruent_const (c : ℤ) : IsDoldCongruent (fun _ ↦ c) := by
  rw [isDoldCongruent_iff_existsUnique_doldExponents]
  refine ⟨constDoldExponents c,
    ⟨constDoldExponents_zero c, fun n hn ↦ divisorLinearSum_constDoldExponents c hn⟩,
    fun a ⟨ha0, han⟩ ↦ divisorLinearSum_injective ha0 (constDoldExponents_zero c) fun n hn ↦ by
      rw [han n hn, divisorLinearSum_constDoldExponents c hn]⟩

/-- Cyclic periodic-orbit index sequence $i_{\mathrm{orb}}(k, b; n) = k \cdot b(n / k)$ when
$k \mid n$ and $0$ otherwise. -/
def cyclicOrbitIterateSeq (k : ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ := if k ∣ n then ↑k * b (n / k) else 0

/-- Definitional equality for `Dynamics.cyclicOrbitIterateSeq`. -/
theorem cyclicOrbitIterateSeq_def (k : ℕ) (b : ℕ → ℤ) :
    cyclicOrbitIterateSeq k b = fun n ↦ if k ∣ n then ↑k * b (n / k) else 0 := rfl

/-- Pointwise evaluation of `Dynamics.cyclicOrbitIterateSeq`. -/
@[grind =]
theorem cyclicOrbitIterateSeq_apply (k : ℕ) (b : ℕ → ℤ) (n : ℕ) :
    cyclicOrbitIterateSeq k b n = if k ∣ n then ↑k * b (n / k) else 0 := rfl

/-- Evaluation of `Dynamics.cyclicOrbitIterateSeq` at an index not divisible by $k$. -/
@[simp, grind =]
theorem cyclicOrbitIterateSeq_of_not_dvd {k n : ℕ} (b : ℕ → ℤ) (h : ¬ k ∣ n) :
    cyclicOrbitIterateSeq k b n = 0 := ite_eq_right h

/-- Evaluation of `Dynamics.cyclicOrbitIterateSeq` at a multiple $m \cdot k$ with $k > 0$. -/
@[simp, grind =]
theorem cyclicOrbitIterateSeq_mul {k : ℕ} (hk : 0 < k) (b : ℕ → ℤ) (m : ℕ) :
    cyclicOrbitIterateSeq k b (m * k) = ↑k * b m := by
  simp [cyclicOrbitIterateSeq_apply, Nat.mul_div_left m hk]

/-- When $k \nmid n$ and $f^{[n]}$ has no fixed points in $U$, `idx (f^[n]) U` vanishes and agrees
with `cyclicOrbitIterateSeq k b n`. -/
theorem IsFixedPointIndex.apply_iterate_eq_cyclicOrbitIterateSeq_of_not_dvd
    {X : Type*} [TopologicalSpace X] {idx : (X → X) → Set X → ℤ} (hidx : IsFixedPointIndex idx)
    {f : X → X} {U : Set X} {k n : ℕ} (b : ℕ → ℤ) (hndvd : ¬ k ∣ n)
    (hadm : IsIterateAdmissiblePair 1 (f^[n]) U) (hdisj : fixedPoints (f^[n]) ∩ U = ∅) :
    idx (f^[n]) U = cyclicOrbitIterateSeq k b n := by
  rw [hidx.apply_eq_zero_of_disjoint hadm hdisj, cyclicOrbitIterateSeq_of_not_dvd b hndvd]

/-- Topological periodic-orbit index additivity: for $k \ge 1$ and pairwise disjoint open
neighborhoods $V_0, \dots, V_{k-1} \subseteq U$ covering $\mathrm{Fix}(f^{[m k]}) \cap U$ with
`idx (f^[m * k]) (V j) = b m`, `idx (f^[m * k]) U = cyclicOrbitIterateSeq k b (m * k)`. -/
theorem IsFixedPointIndex.apply_iterate_mul_eq_cyclicOrbitIterateSeq
    {X : Type*} [TopologicalSpace X] {idx : (X → X) → Set X → ℤ} (hidx : IsFixedPointIndex idx)
    {f : X → X} {U : Set X} {k m : ℕ} (hk : 0 < k) (b : ℕ → ℤ) {V : Fin k → Set X}
    (hadm : IsIterateAdmissiblePair 1 (f^[m * k]) U)
    (hopen : ∀ j : Fin k, IsOpen (V j)) (hsub : ∀ j : Fin k, V j ⊆ U)
    (hdisj : Pairwise (Disjoint on V)) (hcov : fixedPoints (f^[m * k]) ∩ U ⊆ ⋃ j : Fin k, V j)
    (hbranch : ∀ j : Fin k, idx (f^[m * k]) (V j) = b m) :
    idx (f^[m * k]) U = cyclicOrbitIterateSeq k b (m * k) := by
  have hcov' : fixedPoints (f^[m * k]) ∩ U ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin k)), V j := by
    simpa using hcov
  rw [hidx.apply_eq_sum Finset.univ hadm (fun j _ ↦ hopen j) (fun j _ ↦ hsub j)
    (fun i _ j _ hij ↦ hdisj hij) hcov', cyclicOrbitIterateSeq_mul hk]
  simp [hbranch]

/-- Canonical `fixedPointIndex` specialization of periodic-orbit vanishing when $k \nmid n$. -/
theorem fixedPointIndex_iterate_eq_cyclicOrbitIterateSeq_of_not_dvd
    {X : Type*} [TopologicalSpace X] [FixedPointIndexTheory X] {f : X → X} {U : Set X} {k n : ℕ}
    (b : ℕ → ℤ) (hndvd : ¬ k ∣ n) (hadm : IsIterateAdmissiblePair 1 (f^[n]) U)
    (hdisj : fixedPoints (f^[n]) ∩ U = ∅) :
    fixedPointIndex (f^[n]) U = cyclicOrbitIterateSeq k b n :=
  (instIsFixedPointIndex (X := X)).apply_iterate_eq_cyclicOrbitIterateSeq_of_not_dvd
    b hndvd hadm hdisj

/-- Canonical `fixedPointIndex` specialization of $k$-periodic orbit additivity. -/
theorem fixedPointIndex_iterate_mul_eq_cyclicOrbitIterateSeq
    {X : Type*} [TopologicalSpace X] [FixedPointIndexTheory X] {f : X → X} {U : Set X} {k m : ℕ}
    (hk : 0 < k) (b : ℕ → ℤ) {V : Fin k → Set X} (hadm : IsIterateAdmissiblePair 1 (f^[m * k]) U)
    (hopen : ∀ j : Fin k, IsOpen (V j)) (hsub : ∀ j : Fin k, V j ⊆ U)
    (hdisj : Pairwise (Disjoint on V)) (hcov : fixedPoints (f^[m * k]) ∩ U ⊆ ⋃ j : Fin k, V j)
    (hbranch : ∀ j : Fin k, fixedPointIndex (f^[m * k]) (V j) = b m) :
    fixedPointIndex (f^[m * k]) U = cyclicOrbitIterateSeq k b (m * k) :=
  (instIsFixedPointIndex (X := X)).apply_iterate_mul_eq_cyclicOrbitIterateSeq
    hk b hadm hopen hsub hdisj hcov hbranch

/-- Stretched Dold exponent sequence $a_{\mathrm{orb}}(k, a; d) = a(d / k)$ when $k \mid d$ and $0$
otherwise. -/
def cyclicOrbitDoldExponents (k : ℕ) (a : ℕ → ℤ) (d : ℕ) : ℤ := if k ∣ d then a (d / k) else 0

/-- Definitional equality for `Dynamics.cyclicOrbitDoldExponents`. -/
theorem cyclicOrbitDoldExponents_def (k : ℕ) (a : ℕ → ℤ) :
    cyclicOrbitDoldExponents k a = fun d ↦ if k ∣ d then a (d / k) else 0 := rfl

/-- Pointwise evaluation of `Dynamics.cyclicOrbitDoldExponents`. -/
@[grind =]
theorem cyclicOrbitDoldExponents_apply (k : ℕ) (a : ℕ → ℤ) (d : ℕ) :
    cyclicOrbitDoldExponents k a d = if k ∣ d then a (d / k) else 0 := rfl

/-- Evaluation of `Dynamics.cyclicOrbitDoldExponents` at $0$ when `a 0 = 0`. -/
@[simp, grind =]
theorem cyclicOrbitDoldExponents_zero (k : ℕ) {a : ℕ → ℤ} (ha0 : a 0 = 0) :
    cyclicOrbitDoldExponents k a 0 = 0 := by simp [cyclicOrbitDoldExponents_apply, ha0]

/-- Divisor-sum scaling identity for `cyclicOrbitDoldExponents` when $k > 0$ and $n > 0$. -/
theorem divisorLinearSum_cyclicOrbitDoldExponents {k : ℕ} (hk : 0 < k) (a : ℕ → ℤ) {n : ℕ}
    (hn : 0 < n) :
    divisorLinearSum (cyclicOrbitDoldExponents k a) n =
      cyclicOrbitIterateSeq k (divisorLinearSum a) n := by
  rw [divisorLinearSum_apply, cyclicOrbitIterateSeq_apply]
  by_cases hkn : k ∣ n
  · rw [ite_eq_left hkn, divisorLinearSum_apply, Finset.mul_sum]
    have hrewrite :
        ∑ d ∈ n.divisors, (d : ℤ) * cyclicOrbitDoldExponents k a d =
          ∑ d ∈ n.divisors with k ∣ d, (d : ℤ) * a (d / k) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [cyclicOrbitDoldExponents_apply]; split_ifs <;> simp
    rw [hrewrite]
    refine Finset.sum_nbij' (fun d ↦ d / k) (fun e ↦ k * e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_div, e, rfl⟩
      rcases hkn with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left e hk, Nat.mul_div_cancel_left m hk, Nat.mem_divisors]
      exact ⟨(mul_dvd_mul_iff_left hk.ne').mp (Nat.mem_divisors.mp hd_div).1,
        fun hm0 ↦ hn.ne' (by simp [hm0])⟩
    · intro e he
      rcases hkn with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hk, Nat.mem_divisors] at he
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left k he.1, hn.ne'⟩, dvd_mul_right k e⟩
    · intro d hd; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    · intro e _; exact Nat.mul_div_cancel_left e hk
    · intro d hd
      have hkd : k * (d / k) = d := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      calc (d : ℤ) * a (d / k) = (((k * (d / k) : ℕ) : ℤ)) * a (d / k) := by rw [hkd]
        _ = (k : ℤ) * ((d / k : ℤ) * a (d / k)) := by push_cast; ring
  · rw [ite_eq_right hkn]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hnot : ¬ k ∣ d := fun hkd ↦ hkn (hkd.trans (Nat.mem_divisors.mp hd).1)
    simp [cyclicOrbitDoldExponents_apply, hnot]

/-- Periodic-orbit closure of Dold congruences: if $k \ge 1$ and $b$ satisfies `IsDoldCongruent`,
then `cyclicOrbitIterateSeq k b` satisfies `IsDoldCongruent`. -/
theorem isDoldCongruent_cyclicOrbitIterateSeq {k : ℕ} (hk : 0 < k) {b : ℕ → ℤ}
    (hb : IsDoldCongruent b) : IsDoldCongruent (cyclicOrbitIterateSeq k b) := by
  rw [isDoldCongruent_iff_existsUnique_doldExponents]
  have ha0 : cyclicOrbitDoldExponents k (doldExponentInt b) 0 = 0 :=
    cyclicOrbitDoldExponents_zero k (doldExponentInt_zero b)
  have hsum : ∀ n > 0, divisorLinearSum (cyclicOrbitDoldExponents k (doldExponentInt b)) n =
      cyclicOrbitIterateSeq k b n := fun n hn ↦ by
    rw [divisorLinearSum_cyclicOrbitDoldExponents hk (doldExponentInt b) hn,
      cyclicOrbitIterateSeq_apply, cyclicOrbitIterateSeq_apply]
    by_cases hkn : k ∣ n
    · have hq_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkn) hk
      rw [ite_eq_left hkn, ite_eq_left hkn, divisorLinearSum_doldExponentInt hb hq_pos]
    · simp [hkn]
  exact ⟨cyclicOrbitDoldExponents k (doldExponentInt b), ⟨ha0, hsum⟩,
    fun a ⟨ha0', han⟩ ↦ divisorLinearSum_injective ha0' ha0 fun n hn ↦ by rw [han n hn, hsum n hn]⟩

end HyperbolicIndexAndDoldCongruences

section BinomialAndLogarithmicRecurrences

open Ring

variable {R : Type*} [CommRing R]

/-- Multiplicative recurrence for `Ring.multichoose` in any commutative binomial ring:
$(n + 1) \cdot \mathrm{multichoose}(r, n + 1) = (r + n) \cdot \mathrm{multichoose}(r, n)$. -/
theorem _root_.Ring.succ_mul_multichoose [BinomialRing R] (r : R) (n : ℕ) :
    ((n : R) + 1) * multichoose r (n + 1) = (r + (n : R)) * multichoose r n := by
  have := BinomialRing.toHasUniqueDiv (R := R)
  rw [← nsmul_right_inj (Nat.factorial_ne_zero n)]
  have h1 : n.factorial • (((n : R) + 1) * multichoose r (n + 1)) =
      (n + 1).factorial • multichoose r (n + 1) := by
    rw [Nat.factorial_succ, mul_smul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ]; ring
  rw [h1, factorial_nsmul_multichoose_eq_ascPochhammer, ascPochhammer_succ_right,
    Polynomial.smeval_mul, ← factorial_nsmul_multichoose_eq_ascPochhammer]
  simp only [Polynomial.smeval_add, Polynomial.smeval_X, ← Polynomial.C_eq_natCast,
    Polynomial.smeval_C, pow_one, pow_zero, nsmul_eq_mul, Nat.cast_id]
  ring

/-- Upper-negation identity for `Ring.choose` in a commutative binomial ring:
$(-1)^n \binom{-r}{n} = \mathrm{multichoose}(r, n)$. -/
theorem _root_.Ring.neg_one_pow_mul_choose_neg_eq_multichoose [BinomialRing R] (r : R) (n : ℕ) :
    (-1 : R) ^ n * choose (-r) n = multichoose r n := by
  rw [choose_neg', Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Upper-negation identity for `Ring.choose` in a commutative binomial ring:
$(-1)^n \binom{-r}{n} = \binom{r + n - 1}{n}$. -/
theorem _root_.BinomialRing.neg_one_pow_mul_choose_neg [BinomialRing R] (r : R) (n : ℕ) :
    (-1 : R) ^ n * choose (-r) n = choose (r + (n : R) - 1) n := by
  rw [_root_.Ring.neg_one_pow_mul_choose_neg_eq_multichoose, multichoose_eq]

/-- Pointwise equivalence of the two logarithmic-derivative recurrence equations (with $s_0 = 1$):
$(n + 1) s_{n+1} = \sum_{j=0}^n s_{n-j} i_{j+1}$ iff
$i_{n+1} = (n + 1) s_{n+1} - \sum_{j=0}^{n-1} s_{n-j} i_{j+1}$. -/
theorem succ_mul_symProdIndex_eq_sum_iff_iterateIndex_succ_eq_sub_sum
    (s i : ℕ → R) (hs0 : s 0 = 1) (n : ℕ) :
    ((n : R) + 1) * s (n + 1) = ∑ j ∈ Finset.range (n + 1), s (n - j) * i (j + 1) ↔
      i (n + 1) = ((n : R) + 1) * s (n + 1) - ∑ j ∈ Finset.range n, s (n - j) * i (j + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, hs0, one_mul, eq_sub_iff_add_eq', eq_comm]

/-- Global equivalence of the two logarithmic-derivative recurrence families (with $s_0 = 1$). -/
theorem forall_succ_mul_symProdIndex_iff_forall_iterateIndex_succ (s i : ℕ → R) (hs0 : s 0 = 1) :
    (∀ n : ℕ, ((n : R) + 1) * s (n + 1) = ∑ j ∈ Finset.range (n + 1), s (n - j) * i (j + 1)) ↔
      (∀ n : ℕ, i (n + 1) =
        ((n : R) + 1) * s (n + 1) - ∑ j ∈ Finset.range n, s (n - j) * i (j + 1)) :=
  forall_congr' (succ_mul_symProdIndex_eq_sum_iff_iterateIndex_succ_eq_sub_sum s i hs0)

/-- Constant-$r$ logarithmic-derivative convolution identity for `Ring.multichoose` in a
commutative binomial ring: $(n + 1) \cdot \mathrm{multichoose}(r, n + 1) =
\sum_{j=0}^n \mathrm{multichoose}(r, n - j) \cdot r$. -/
theorem _root_.Ring.succ_mul_multichoose_eq_sum [BinomialRing R] (r : R) (n : ℕ) :
    ((n : R) + 1) * multichoose r (n + 1) =
      ∑ j ∈ Finset.range (n + 1), multichoose r (n - j) * r := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [← ih, _root_.Ring.succ_mul_multichoose r (m + 1)]; push_cast; ring

/-- Uniqueness of `Ring.multichoose` from the constant-$r$ logarithmic-derivative recurrence in a
commutative binomial ring. -/
theorem _root_.Ring.eq_multichoose_of_log_recurrence [BinomialRing R] {s : ℕ → R} {r : R}
    (hs0 : s 0 = 1)
    (hrec : ∀ n : ℕ, ((n : R) + 1) * s (n + 1) = ∑ j ∈ Finset.range (n + 1), s (n - j) * r)
    (n : ℕ) : s n = multichoose r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hs0]
    | succ m =>
      have := BinomialRing.toHasUniqueDiv (R := R)
      rw [← nsmul_right_inj (Nat.succ_ne_zero m), nsmul_eq_mul, nsmul_eq_mul, Nat.cast_succ,
        hrec m, _root_.Ring.succ_mul_multichoose_eq_sum r m]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih (m - j) (Nat.lt_succ_of_le (Nat.sub_le m j))]

/-- Exact equivalence between the constant-$r$ logarithmic-derivative recurrence (with $s_0 = 1$)
and `Ring.multichoose r` in any commutative binomial ring. -/
theorem _root_.Ring.log_recurrence_iff_eq_multichoose [BinomialRing R] (s : ℕ → R) (r : R) :
    (s 0 = 1 ∧ ∀ n : ℕ, ((n : R) + 1) * s (n + 1) = ∑ j ∈ Finset.range (n + 1), s (n - j) * r) ↔
      ∀ n : ℕ, s n = multichoose r n := by
  refine ⟨fun ⟨hs0, hrec⟩ n ↦ _root_.Ring.eq_multichoose_of_log_recurrence hs0 hrec n, fun h ↦ ?_⟩
  refine ⟨by simp [h 0], fun n ↦ ?_⟩
  simpa only [← h] using _root_.Ring.succ_mul_multichoose_eq_sum r n

end BinomialAndLogarithmicRecurrences

section DoldCongruenceWitnesses

/-- Satisfiability witness: $c = (-2, 2)$ on $\mathbb{R}^2$ (`Fin 2 → ℝ`) is hyperbolic. -/
theorem isHyperbolicEigenvalues_neg_two_two : IsHyperbolicEigenvalues (![-2, 2] : Fin 2 → ℝ) := by
  intro j; fin_cases j <;> simp

/-- Non-tautology witness: $c' = (1, 2)$ on $\mathbb{R}^2$ (`Fin 2 → ℝ`) is not hyperbolic. -/
theorem not_isHyperbolicEigenvalues_one_two : ¬ IsHyperbolicEigenvalues (![1, 2] : Fin 2 → ℝ) := by
  intro h; have h0 := h 0; simp at h0

/-- Satisfiability witness: `hyperbolicIterateIndexSign (![-2, 2])` satisfies `IsDoldCongruent`. -/
theorem isDoldCongruent_neg_two_two :
    IsDoldCongruent (hyperbolicIterateIndexSign (![-2, 2] : Fin 2 → ℝ)) :=
  isDoldCongruent_hyperbolicIterateIndexSign (![-2, 2] : Fin 2 → ℝ)

/-- Non-tautology witness: $n \mapsto 1$ if $n = 2$ else $0$ violates Dold's congruence at $n = 2$.
-/
theorem not_isDoldCongruent_zero_one_seq :
    ¬ IsDoldCongruent (fun n : ℕ ↦ if n = 2 then (1 : ℤ) else 0) := by
  intro h; have h2 := h 2 (by decide)
  have hanti : (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)} := by decide
  have hsum : moebiusDivisorSum (fun n : ℕ ↦ if n = 2 then (1 : ℤ) else 0) 2 = 1 := by
    simp [moebiusDivisorSum_apply, hanti]
  rw [hsum] at h2; omega

end DoldCongruenceWitnesses

end Dynamics
