module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gessel's $q$-Exponential Formula and Eulerian Generating Series

Over a commutative ring $R$ with $q \in R$, an Eulerian ($q$-exponential) generating series of
$(a_n)_{n \ge 0}$ is $\sum_{n \ge 0} a_n X^n / [n]_q!$, with division totalized via `Ring.inverse`.
When all positive $q$-integers $[m]_q$ ($m \ge 1$) are units in $R$, the formal Jackson
$q$-derivative $D_q(\sum a_n X^n) = \sum [n + 1]_q a_{n + 1} X^n$ acts as the left shift on
Eulerian generating series, multiplication yields $q$-binomial convolution, and Gessel's symbolic
divided $q$-powers $f^{[k]}$ produce a $q$-composition $h[f]$ satisfying
$D_q(e_q[f]) = D_q(f) \cdot e_q[f]$.

Over any complete normed field $K$ (such as $\mathbb{R}$ or $\mathbb{C}$) with
$\lVert q \rVert < 1$, iterating $(1 - q) X D_q(g) = g - g(q X)$ yields a telescoping infinite
product in `PowerSeries.WithPiTopology`, solving linear homogeneous $q$-difference equations
$D_q(g) = H g$ and establishing Gessel's $q$-exponential infinite product formula and Euler's
$q$-exponential product.

## Main declarations

- `QAnalogue.qEgf`, `QAnalogue.qExp`, `QAnalogue.qDerivSeries`: Eulerian generating series,
  $q$-exponential series, and formal Jackson $q$-derivative on $R\llbracket X \rrbracket$, with
  $q = 1$ specializations, difference equations, and twisted $q$-Leibniz rules.
- `QAnalogue.qEgf_injective`, `QAnalogue.qEgf_inj`, `QAnalogue.qDerivSeries_qEgf`,
  `QAnalogue.qDerivSeries_qExp`, `QAnalogue.qEgf_mul_qEgf`,
  `QAnalogue.qDerivSeries_qEgf_eq_mul_iff`, `QAnalogue.eq_of_qDerivSeries_eq_mul`:
  injectivity, $q$-binomial Cauchy product, linear homogeneous $q$-ODE equivalence, and uniqueness.
- `QAnalogue.qAntiderivSeries`, `QAnalogue.qSymPow`, `QAnalogue.qComp`: formal $q$-antiderivative,
  symbolic divided $q$-powers $f^{[k]}$ ($X^k \mid f^{[k]}$), and $q$-composition $h[f]$.
- `QAnalogue.qDerivSeries_qComp_qExp`, `QAnalogue.eq_qComp_qExp_iff_qDerivSeries`,
  `QAnalogue.eq_qComp_qExp_iff`: Gessel's exponential composition differential equation and
  $q$-binomial recurrence equivalence.
- `QAnalogue.one_sub_mul_eq_rescale`, `QAnalogue.prod_range_one_sub_mul_eq_rescale_pow`,
  `QAnalogue.multipliable_one_add_pow_smul_X_mul`,
  `QAnalogue.multipliable_ringInverse_one_add_pow_smul_X_mul`,
  `QAnalogue.eq_C_constantCoeff_mul_tprod_ringInverse_of_qDerivSeries_eq`,
  `QAnalogue.hasProd_ringInverse_qExpFactor_of_qDerivSeries_eq`,
  `QAnalogue.qComp_qExp_eq_tprod_ringInverse`, `QAnalogue.qComp_qExp_eq_inv_tprod`:
  telescoping rescale identities, unconditional product convergence in `PowerSeries.WithPiTopology`
  for $\lVert q \rVert < 1$, and Gessel's $q$-exponential formula.
- `QAnalogue.qExp_eq_tprod_ringInverse`, `QAnalogue.qExp_zero_mul_one_sub_X`,
  `QAnalogue.qExp_half_eq_tprod_ringInverse`, `QAnalogue.qInt_neg_one_two`,
  `QAnalogue.not_isUnit_qInt_neg_one_two`, `QAnalogue.qDerivSeries_neg_one_qExp_ne_qExp`:
  Euler's $q$-exponential product, witnesses at $q = 0, 1/2$, and sharpness at $q = -1$.

## Formalization notes

None.
-/

@[expose] public section

namespace QAnalogue

open PowerSeries

/-! ### 1. Eulerian Generating Series, $q$-Exponential, and Jackson $q$-Derivative -/

section BasicSeries

variable {R : Type*} [CommRing R]

private lemma ringInverse_natCast_factorial (S : Type*) [CommRing S] [Algebra ℚ S] (n : ℕ) :
    Ring.inverse ((n.factorial : ℕ) : S) = algebraMap ℚ S (1 / (n.factorial : ℚ)) := by
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul : ((n.factorial : ℕ) : S) * algebraMap ℚ S (1 / (n.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ S), ← map_mul, mul_one_div_cancel hne, map_one]
  have h1 := (Ring.eq_mul_inverse_iff_mul_eq (algebraMap ℚ S (1 / (n.factorial : ℚ))) 1
    ((n.factorial : ℕ) : S) (IsUnit.of_mul_eq_one _ hmul)).2 (by rw [mul_comm, hmul])
  simpa using h1.symm

private lemma map_ringInverse_of_isUnit {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {x : A} (hx : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  obtain ⟨u, rfl⟩ := hx
  rw [Ring.inverse_unit]
  change ((Units.map φ.toMonoidHom u⁻¹ : Bˣ) : B) =
    Ring.inverse ((Units.map φ.toMonoidHom u : Bˣ) : B)
  rw [map_inv, Ring.inverse_unit]

/-- Eulerian ($q$-exponential) generating series $\sum_{n \ge 0} a_n X^n / [n]_q!$ of `a : ℕ → R`
over a commutative ring `R`, with division by $[n]_q!$ totalized via `Ring.inverse`. -/
noncomputable def qEgf (q : R) (a : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ a n * Ring.inverse (qFactorial q n)

/-- Definitional unfolding of `QAnalogue.qEgf`. -/
lemma qEgf_def (q : R) (a : ℕ → R) :
    qEgf q a = PowerSeries.mk fun n ↦ a n * Ring.inverse (qFactorial q n) := rfl

/-- Coefficient extraction for `QAnalogue.qEgf`:
$[X^n]\,\mathrm{qEgf}_q(a) = a_n \cdot \mathrm{Ring.inverse}([n]_q!)$. -/
@[simp, grind =] lemma coeff_qEgf (q : R) (a : ℕ → R) (n : ℕ) :
    coeff n (qEgf q a) = a n * Ring.inverse (qFactorial q n) := coeff_mk n _

/-- Constant term of `QAnalogue.qEgf`: $\mathrm{qEgf}_q(a)(0) = a_0$. -/
@[simp, grind =] lemma constantCoeff_qEgf (q : R) (a : ℕ → R) :
    constantCoeff (qEgf q a) = a 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qEgf, qFactorial_zero, Ring.inverse_one, mul_one]

/-- The Eulerian generating series of `0` is `0`. -/
@[simp] lemma qEgf_zero (q : R) : qEgf q (0 : ℕ → R) = 0 := by ext n; simp

/-- Additivity of `QAnalogue.qEgf` in the sequence. -/
lemma qEgf_add (q : R) (a b : ℕ → R) : qEgf q (a + b) = qEgf q a + qEgf q b := by
  ext n; simp [add_mul]

/-- Subtractivity of `QAnalogue.qEgf` in the sequence. -/
lemma qEgf_sub (q : R) (a b : ℕ → R) : qEgf q (a - b) = qEgf q a - qEgf q b := by
  ext n; simp [sub_mul]

/-- Negation preservation of `QAnalogue.qEgf`. -/
lemma qEgf_neg (q : R) (a : ℕ → R) : qEgf q (-a) = -qEgf q a := by ext n; simp

/-- Scalar linearity of `QAnalogue.qEgf`. -/
lemma qEgf_smul (q c : R) (a : ℕ → R) : qEgf q (c • a) = c • qEgf q a := by
  ext n; simp [mul_assoc]

/-- Left multiplication by `C c` on `QAnalogue.qEgf`. -/
lemma C_mul_qEgf (q c : R) (a : ℕ → R) : C c * qEgf q a = qEgf q (fun n ↦ c * a n) := by
  ext n; simp [mul_assoc]

/-- Classical $q = 1$ specialization of `QAnalogue.qEgf` over a commutative $\mathbb{Q}$-algebra
`S`. -/
lemma qEgf_one {S : Type*} [CommRing S] [Algebra ℚ S] (a : ℕ → S) :
    qEgf (1 : S) a = PowerSeries.mk fun n ↦ a n * algebraMap ℚ S (1 / (n.factorial : ℚ)) := by
  ext n; rw [coeff_qEgf, qFactorial_one_left, ringInverse_natCast_factorial, coeff_mk]

/-- Ring homomorphisms commute with `QAnalogue.qEgf` when all $[m]_q$ ($1 \le m$) are units. -/
lemma map_qEgf {S : Type*} [CommRing S] (φ : R →+* S) {q : R}
    (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (a : ℕ → R) :
    PowerSeries.map φ (qEgf q a) = qEgf (φ q) (φ ∘ a) := by
  have hfac : ∀ n : ℕ, IsUnit (qFactorial q n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [qFactorial_succ]; exact ih.mul (hq (n + 1) (Nat.succ_pos n))
  ext n; rw [coeff_map, coeff_qEgf, coeff_qEgf, map_mul, Function.comp_apply,
    map_ringInverse_of_isUnit φ (hfac n), map_qFactorial]

/-- Formal $q$-exponential series
$e_q(X) = \sum_{n \ge 0} X^n / [n]_q! \in R\llbracket X \rrbracket$. -/
noncomputable def qExp (q : R) : R⟦X⟧ := qEgf q (fun _ ↦ 1)

/-- Definitional unfolding of `QAnalogue.qExp`. -/
lemma qExp_def (q : R) : qExp q = qEgf q (fun _ ↦ 1) := rfl

/-- Coefficient extraction for `QAnalogue.qExp`: $[X^n]\,e_q(X) = \mathrm{Ring.inverse}([n]_q!)$. -/
@[simp, grind =] lemma coeff_qExp (q : R) (n : ℕ) :
    coeff n (qExp q) = Ring.inverse (qFactorial q n) := by rw [qExp_def, coeff_qEgf, one_mul]

/-- Constant term of `QAnalogue.qExp`: $e_q(0) = 1$. -/
@[simp, grind =] lemma constantCoeff_qExp (q : R) : constantCoeff (qExp q) = 1 :=
  constantCoeff_qEgf q _

/-- Every $q$-exponential series $e_q(X)$ is a unit in $R\llbracket X \rrbracket$. -/
lemma isUnit_qExp (q : R) : IsUnit (qExp q) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qExp]; exact isUnit_one)

/-- Classical $q = 1$ specialization of `QAnalogue.qExp` over a $\mathbb{Q}$-algebra `S`:
$e_1(X) = \exp(X)$. -/
lemma qExp_one (S : Type*) [CommRing S] [Algebra ℚ S] : qExp (1 : S) = PowerSeries.exp S := by
  ext n; rw [coeff_qExp, qFactorial_one_left, ringInverse_natCast_factorial, coeff_exp]

/-- Ring homomorphisms preserve `QAnalogue.qExp` when all positive $[m]_q$ are units. -/
lemma map_qExp {S : Type*} [CommRing S] (φ : R →+* S) {q : R}
    (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) :
    PowerSeries.map φ (qExp q) = qExp (φ q) := by
  simpa only [qExp_def, Function.comp_def, map_one] using map_qEgf φ hq (fun _ ↦ 1)

/-- Formal Jackson $q$-derivative $D_q(f) = \sum_{n \ge 0} [n + 1]_q\,([X^{n + 1}] f)\, X^n$
on $R\llbracket X \rrbracket$ over a commutative ring `R`. -/
noncomputable def qDerivSeries (q : R) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (n + 1) f * qInt q (n + 1)

/-- Definitional unfolding of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_def (q : R) (f : R⟦X⟧) :
    qDerivSeries q f = PowerSeries.mk fun n ↦ coeff (n + 1) f * qInt q (n + 1) := rfl

/-- Coefficient formula: $[X^n]\,D_q(f) = ([X^{n + 1}] f) \cdot [n + 1]_q$. -/
@[simp, grind =] lemma coeff_qDerivSeries (q : R) (f : R⟦X⟧) (n : ℕ) :
    coeff n (qDerivSeries q f) = coeff (n + 1) f * qInt q (n + 1) := coeff_mk n _

/-- The formal Jackson $q$-derivative of `0` is `0`. -/
@[simp] lemma qDerivSeries_zero (q : R) : qDerivSeries q (0 : R⟦X⟧) = 0 := by ext n; simp

/-- Every constant power series has zero Jackson $q$-derivative. -/
@[simp] lemma qDerivSeries_C (q c : R) : qDerivSeries q (C c) = 0 := by ext n; simp

/-- The formal Jackson $q$-derivative of `1` is `0`. -/
@[simp] lemma qDerivSeries_const_one (q : R) : qDerivSeries q (1 : R⟦X⟧) = 0 := by
  simpa using qDerivSeries_C q (1 : R)

/-- The formal Jackson $q$-derivative of `X` is `1`. -/
@[simp] lemma qDerivSeries_X (q : R) : qDerivSeries q (X : R⟦X⟧) = 1 := by
  ext n; cases n with
  | zero => simp
  | succ m => simp [coeff_X]

/-- Power rule on monomials: $D_q(X^k) = [k]_q X^{k - 1}$. -/
lemma qDerivSeries_X_pow (q : R) (k : ℕ) :
    qDerivSeries q (X ^ k : R⟦X⟧) = C (qInt q k) * X ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    ext n; simp only [coeff_qDerivSeries, coeff_X_pow, Nat.succ.injEq, coeff_C_mul,
      Nat.add_sub_cancel]
    split_ifs with h
    · rw [h]; simp
    · simp

/-- Additivity of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_add (q : R) (f g : R⟦X⟧) :
    qDerivSeries q (f + g) = qDerivSeries q f + qDerivSeries q g := by ext n; simp [add_mul]

/-- Subtractivity of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_sub (q : R) (f g : R⟦X⟧) :
    qDerivSeries q (f - g) = qDerivSeries q f - qDerivSeries q g := by ext n; simp [sub_mul]

/-- Negation preservation of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_neg (q : R) (f : R⟦X⟧) : qDerivSeries q (-f) = -qDerivSeries q f := by
  ext n; simp

/-- Scalar linearity of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_smul (q c : R) (f : R⟦X⟧) :
    qDerivSeries q (c • f) = c • qDerivSeries q f := by ext n; simp [mul_assoc]

/-- Left $C(c)$-linearity of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_C_mul (q c : R) (f : R⟦X⟧) :
    qDerivSeries q (C c * f) = C c * qDerivSeries q f := by ext n; simp [mul_assoc]

/-- Finite-sum linearity of `QAnalogue.qDerivSeries`. -/
lemma qDerivSeries_sum {ι : Type*} (s : Finset ι) (q : R) (f : ι → R⟦X⟧) :
    qDerivSeries q (∑ i ∈ s, f i) = ∑ i ∈ s, qDerivSeries q (f i) := by
  ext n; simp [Finset.sum_mul]

/-- Rescaling commutation: $D_q(f(c X)) = c \cdot (D_q f)(c X)$. -/
lemma qDerivSeries_rescale (q c : R) (f : R⟦X⟧) :
    qDerivSeries q (PowerSeries.rescale c f) = c • PowerSeries.rescale c (qDerivSeries q f) := by
  ext n; simp only [coeff_qDerivSeries, coeff_rescale, coeff_smul, smul_eq_mul, pow_succ']; ring

/-- Classical $q = 1$ specialization of `QAnalogue.qDerivSeries` to `PowerSeries.derivative`. -/
lemma qDerivSeries_one (f : R⟦X⟧) : qDerivSeries (1 : R) f = PowerSeries.derivative f := by
  ext n; rw [coeff_qDerivSeries, qInt_one_left, coeff_derivative, Nat.cast_succ]

/-- Characteristic-free difference equation $(q - 1) X D_q(f) = f(q X) - f(X)$. -/
theorem C_sub_one_mul_X_mul_qDerivSeries (q : R) (f : R⟦X⟧) :
    C (q - 1) * X * qDerivSeries q f = PowerSeries.rescale q f - f := by
  ext n; cases n with
  | zero =>
    rw [mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, map_sub, coeff_rescale, pow_zero,
      one_mul, sub_self]
  | succ m =>
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_qDerivSeries, map_sub, coeff_rescale]
    calc
      (q - 1) * (coeff (m + 1) f * qInt q (m + 1))
        = coeff (m + 1) f * (qInt q (m + 1) * (q - 1)) := by ring
      _ = coeff (m + 1) f * (q ^ (m + 1) - 1) := by rw [qInt_mul_sub_one]
      _ = q ^ (m + 1) * coeff (m + 1) f - coeff (m + 1) f := by ring

/-- Characteristic-free difference equation $(1 - q) X D_q(f) = f(X) - f(q X)$. -/
theorem C_one_sub_mul_X_mul_qDerivSeries (q : R) (f : R⟦X⟧) :
    C (1 - q) * X * qDerivSeries q f = f - PowerSeries.rescale q f := by
  have h := congrArg Neg.neg (C_sub_one_mul_X_mul_qDerivSeries q f)
  simpa only [← neg_mul, ← map_neg, neg_sub] using h

private lemma sum_antidiagonal_succ_mul_qInt_left (q : R) (f g : R⟦X⟧) (n : ℕ) :
    (∑ ij ∈ Finset.antidiagonal (n + 1), coeff ij.1 f * coeff ij.2 g * qInt q ij.1) =
      coeff n (qDerivSeries q f * g) := by
  rw [coeff_mul]
  let F : ℕ × ℕ → R := fun ij ↦ coeff ij.1 f * coeff ij.2 g * qInt q ij.1
  have h0 : ∑ ij ∈ Finset.antidiagonal (n + 1), F ij =
      ∑ ij ∈ (Finset.antidiagonal (n + 1)).filter (fun ij ↦ ij.1 ≠ 0), F ij := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
    simp only [Finset.mem_filter, hij, true_and, ne_eq, not_not] at hnot; simp [F, hnot]
  rw [show (∑ ij ∈ Finset.antidiagonal (n + 1), coeff ij.1 f * coeff ij.2 g * qInt q ij.1) =
    ∑ ij ∈ Finset.antidiagonal (n + 1), F ij from rfl, h0]
  refine Finset.sum_bij (fun ij _ ↦ (ij.1 - 1, ij.2)) (fun ij hij ↦ ?_) ?_ ?_ ?_
  · simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij ⊢; omega
  · intro ij₁ hij₁ ij₂ hij₂ h
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij₁ hij₂
    obtain ⟨h1, h2⟩ := Prod.mk.inj h; ext <;> omega
  · intro kl hkl; rw [Finset.mem_antidiagonal] at hkl
    refine ⟨(kl.1 + 1, kl.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, ne_eq, Nat.succ_ne_zero,
      not_false_eq_true, and_true]; omega
  · intro ij hij; simp only [Finset.mem_filter] at hij
    rw [coeff_qDerivSeries, Nat.sub_add_cancel (Nat.pos_of_ne_zero hij.2)]; simp only [F]; ring

/-- Twisted $q$-Leibniz rule: $D_q(f g) = D_q(f) g + f(q X) D_q(g)$. -/
theorem qDerivSeries_mul (q : R) (f g : R⟦X⟧) :
    qDerivSeries q (f * g) = qDerivSeries q f * g + PowerSeries.rescale q f * qDerivSeries q g := by
  ext n; rw [coeff_qDerivSeries, coeff_mul, Finset.sum_mul, map_add]
  have h1 : (∑ ij ∈ Finset.antidiagonal (n + 1), coeff ij.1 f * coeff ij.2 g * qInt q (n + 1)) =
      (∑ ij ∈ Finset.antidiagonal (n + 1), coeff ij.1 f * coeff ij.2 g * qInt q ij.1) +
      (∑ ij ∈ Finset.antidiagonal (n + 1),
        coeff ij.1 f * coeff ij.2 g * (q ^ ij.1 * qInt q ij.2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [← Finset.mem_antidiagonal.mp hij, qInt_add, mul_add]
  have h2 : (∑ ij ∈ Finset.antidiagonal (n + 1),
        coeff ij.1 f * coeff ij.2 g * (q ^ ij.1 * qInt q ij.2)) =
      ∑ ij ∈ Finset.antidiagonal (n + 1),
        coeff ij.1 g * coeff ij.2 (PowerSeries.rescale q f) * qInt q ij.1 := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [coeff_rescale, Prod.fst_swap, Prod.snd_swap]; ring
  rw [h1, h2, sum_antidiagonal_succ_mul_qInt_left, sum_antidiagonal_succ_mul_qInt_left,
    mul_comm (qDerivSeries q g) (PowerSeries.rescale q f)]

/-- Dual twisted $q$-Leibniz rule: $D_q(f g) = f D_q(g) + D_q(f) g(q X)$. -/
theorem qDerivSeries_mul' (q : R) (f g : R⟦X⟧) :
    qDerivSeries q (f * g) = f * qDerivSeries q g + qDerivSeries q f * PowerSeries.rescale q g := by
  rw [mul_comm f g, qDerivSeries_mul, mul_comm (qDerivSeries q g) f,
    mul_comm (PowerSeries.rescale q g) (qDerivSeries q f), add_comm]

end BasicSeries

/-! ### 2. Regularity, $q$-Binomial Cauchy Product, and Linear Homogeneous $q$-ODEs -/

section RegularityAndCauchy

variable {R : Type*} [CommRing R]

/-- Invertibility of all positive $[m]_q$ ($1 \le m$) implies invertibility of all $[n]_q!$. -/
lemma isUnit_qFactorial_of_isUnit_qInt {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m))
    (n : ℕ) : IsUnit (qFactorial q n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ]; exact ih.mul (hq (n + 1) (Nat.succ_pos n))

/-- Over a field `K`, nonvanishing of positive $[m]_q$ ($1 \le m$) gives `IsUnit (qInt q m)`. -/
lemma forall_isUnit_qInt_of_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m) :=
  fun m hm ↦ (hq m hm).isUnit

/-- Over a field `K`, nonvanishing of positive $[m]_q$ gives `IsUnit (qFactorial q n)`. -/
lemma forall_isUnit_qFactorial_of_qInt_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 ≤ m → qInt q m ≠ 0) (n : ℕ) : IsUnit (qFactorial q n) :=
  isUnit_qFactorial_of_isUnit_qInt (forall_isUnit_qInt_of_ne_zero hq) n

/-- Over a normed field `K` with $\lVert q \rVert < 1$, $[m]_q \ne 0$ for all $1 \le m$. -/
lemma qInt_ne_zero_of_norm_lt_one {K : Type*} [NormedField K] {q : K} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) : qInt q m ≠ 0 := by
  intro h0
  have hmul := one_sub_mul_qInt q m; rw [h0, mul_zero] at hmul
  have hqm : q ^ m = 1 := (sub_eq_zero.mp hmul.symm).symm
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [hqm, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Over a normed field `K` with $\lVert q \rVert < 1$, every positive $[m]_q$ is a unit. -/
lemma isUnit_qInt_of_norm_lt_one {K : Type*} [NormedField K] {q : K} (hq : ‖q‖ < 1)
    (m : ℕ) (hm : 1 ≤ m) : IsUnit (qInt q m) := (qInt_ne_zero_of_norm_lt_one hq hm).isUnit

/-- Over a normed field `K` with $\lVert q \rVert < 1$, every $[n]_q!$ is a unit. -/
lemma isUnit_qFactorial_of_norm_lt_one {K : Type*} [NormedField K] {q : K} (hq : ‖q‖ < 1)
    (n : ℕ) : IsUnit (qFactorial q n) :=
  isUnit_qFactorial_of_isUnit_qInt (isUnit_qInt_of_norm_lt_one hq) n

/-- Over any commutative $\mathbb{Q}$-algebra `S`, every positive $[m]_1 = m$ is a unit. -/
lemma isUnit_qInt_one_of_algebra_rat {S : Type*} [CommRing S] [Algebra ℚ S]
    (m : ℕ) (hm : 1 ≤ m) : IsUnit (qInt (1 : S) m) := by
  rw [qInt_one_left]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact IsUnit.of_mul_eq_one (algebraMap ℚ S (1 / (m : ℚ)))
    (by rw [← map_natCast (algebraMap ℚ S), ← map_mul, mul_one_div_cancel hm0, map_one])

/-- Injectivity of `QAnalogue.qEgf q` when all positive $[m]_q$ ($1 \le m$) are units in `R`. -/
theorem qEgf_injective {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) :
    Function.Injective (qEgf q) := by
  intro a b hab; ext n
  have hn := congrArg (coeff n) hab; rw [coeff_qEgf, coeff_qEgf] at hn
  exact (isUnit_qFactorial_of_isUnit_qInt hq n).ringInverse.mul_right_cancel hn

/-- Equality criterion `qEgf q a = qEgf q b ↔ a = b` under invertibility of positive $[m]_q$. -/
theorem qEgf_inj {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (a b : ℕ → R) :
    qEgf q a = qEgf q b ↔ a = b := (qEgf_injective hq).eq_iff

/-- Recovery of any series $g$ as $\mathrm{qEgf}_q(n \mapsto [X^n] g \cdot [n]_q!)$. -/
lemma qEgf_coeff_mul_qFactorial {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (g : R⟦X⟧) :
    qEgf q (fun n ↦ coeff n g * qFactorial q n) = g := by
  ext n; rw [coeff_qEgf, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_qFactorial_of_isUnit_qInt hq n), mul_one]

/-- Shift property: $D_q(\mathrm{qEgf}_q(a)) = \mathrm{qEgf}_q(n \mapsto a_{n + 1})$. -/
theorem qDerivSeries_qEgf {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (a : ℕ → R) :
    qDerivSeries q (qEgf q a) = qEgf q (fun n ↦ a (n + 1)) := by
  ext n; rw [coeff_qDerivSeries, coeff_qEgf, coeff_qEgf, qFactorial_succ,
    Ring.inverse_mul (Or.inl (isUnit_qFactorial_of_isUnit_qInt hq n)),
    mul_assoc (a (n + 1)), mul_assoc, mul_comm (Ring.inverse (qFactorial q n)),
    ← mul_assoc (Ring.inverse (qInt q (n + 1))),
    Ring.inverse_mul_cancel _ (hq (n + 1) (Nat.succ_pos n)), one_mul]

/-- Fundamental $q$-ODE of the $q$-exponential series: $D_q(e_q(X)) = e_q(X)$. -/
theorem qDerivSeries_qExp {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) :
    qDerivSeries q (qExp q) = qExp q := qDerivSeries_qEgf hq (fun _ ↦ 1)

/-- Rescaled $q$-exponential ODE: $D_q(e_q(c X)) = c\,e_q(c X)$. -/
theorem qDerivSeries_rescale_qExp {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (c : R) :
    qDerivSeries q (PowerSeries.rescale c (qExp q)) = C c * PowerSeries.rescale c (qExp q) := by
  rw [qDerivSeries_rescale, qDerivSeries_qExp hq, smul_eq_C_mul]

/-- **$q$-Binomial Cauchy product**:
$\mathrm{qEgf}_q(a) \cdot \mathrm{qEgf}_q(b) =
\mathrm{qEgf}_q\bigl(n \mapsto \sum_{k = 0}^n \binom{n}{k}_q a_k b_{n - k}\bigr)$. -/
theorem qEgf_mul_qEgf {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (a b : ℕ → R) :
    qEgf q a * qEgf q b =
      qEgf q (fun n ↦ ∑ k ∈ Finset.range (n + 1), qBinom q n k * a k * b (n - k)) := by
  ext n; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ coeff x (qEgf q a) * coeff y (qEgf q b)) n, coeff_qEgf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_qEgf, coeff_qEgf]
  have hfn := isUnit_qFactorial_of_isUnit_qInt hq n
  have hfk := isUnit_qFactorial_of_isUnit_qInt hq k
  have hfnk := isUnit_qFactorial_of_isUnit_qInt hq (n - k)
  refine (hfk.mul (hfnk.mul hfn)).mul_right_cancel ?_
  calc
    (a k * Ring.inverse (qFactorial q k)) * (b (n - k) * Ring.inverse (qFactorial q (n - k))) *
        (qFactorial q k * (qFactorial q (n - k) * qFactorial q n))
      = a k * (Ring.inverse (qFactorial q k) * qFactorial q k) *
          (b (n - k) * (Ring.inverse (qFactorial q (n - k)) * qFactorial q (n - k))) *
          qFactorial q n := by ring
    _ = a k * b (n - k) * (qBinom q n k * qFactorial q k * qFactorial q (n - k)) := by
        rw [Ring.inverse_mul_cancel _ hfk, Ring.inverse_mul_cancel _ hfnk, mul_one, mul_one,
          qBinom_mul_qFactorial_mul_qFactorial q hkn]
    _ = qBinom q n k * a k * b (n - k) * (Ring.inverse (qFactorial q n) * qFactorial q n) *
          (qFactorial q k * qFactorial q (n - k)) := by
        rw [Ring.inverse_mul_cancel _ hfn]; ring
    _ = qBinom q n k * a k * b (n - k) * Ring.inverse (qFactorial q n) *
          (qFactorial q k * (qFactorial q (n - k) * qFactorial q n)) := by ring

/-- Linear homogeneous $q$-ODE recurrence equivalence:
$D_q(\mathrm{qEgf}_q(a)) = \mathrm{qEgf}_q(h) \cdot \mathrm{qEgf}_q(a)$ iff
$a_{n + 1} = \sum_{k = 0}^n \binom{n}{k}_q h_k a_{n - k}$ for all $n \in \mathbb{N}$. -/
theorem qDerivSeries_qEgf_eq_mul_iff {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m))
    (h a : ℕ → R) :
    qDerivSeries q (qEgf q a) = qEgf q h * qEgf q a ↔
      ∀ n : ℕ, a (n + 1) = ∑ k ∈ Finset.range (n + 1), qBinom q n k * h k * a (n - k) := by
  rw [qDerivSeries_qEgf hq, qEgf_mul_qEgf hq, qEgf_inj hq, funext_iff]

/-- Uniqueness for linear homogeneous $q$-difference equations $D_q(g) = H g$. -/
theorem eq_of_qDerivSeries_eq_mul {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m))
    {H g₁ g₂ : R⟦X⟧} (hg₁ : qDerivSeries q g₁ = H * g₁) (hg₂ : qDerivSeries q g₂ = H * g₂)
    (hc : constantCoeff g₁ = constantCoeff g₂) : g₁ = g₂ := by
  suffices hzero : ∀ n : ℕ, coeff n (g₁ - g₂) = 0 from ext fun n ↦ sub_eq_zero.mp (hzero n)
  have hdiff : qDerivSeries q (g₁ - g₂) = H * (g₁ - g₂) := by
    rw [qDerivSeries_sub, hg₁, hg₂, mul_sub]
  intro n; induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, map_sub, hc, sub_self]
    | succ k =>
      refine (hq (k + 1) (Nat.succ_pos k)).mul_right_cancel ?_
      rw [zero_mul, ← coeff_qDerivSeries, hdiff, coeff_mul]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      rw [ih ij.2 (by omega), mul_zero]

end RegularityAndCauchy

/-! ### 3. Gessel's Symbolic $q$-Powers and $q$-Composition -/

section GesselQComp

variable {R : Type*} [CommRing R]

/-- Formal Jackson $q$-antiderivative $\int_q f = \sum_{n \ge 1} ([X^{n - 1}] f) X^n / [n]_q$,
totalized via `Ring.inverse`. -/
noncomputable def qAntiderivSeries (q : R) (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else coeff (n - 1) f * Ring.inverse (qInt q n)

/-- Definitional unfolding of `QAnalogue.qAntiderivSeries`. -/
lemma qAntiderivSeries_def (q : R) (f : R⟦X⟧) :
    qAntiderivSeries q f = PowerSeries.mk fun n ↦
      if n = 0 then 0 else coeff (n - 1) f * Ring.inverse (qInt q n) := rfl

/-- Zero-th coefficient of `QAnalogue.qAntiderivSeries` vanishes. -/
@[simp, grind =] lemma coeff_qAntiderivSeries_zero (q : R) (f : R⟦X⟧) :
    coeff 0 (qAntiderivSeries q f) = 0 := by rw [qAntiderivSeries_def, coeff_mk, ite_eq_left rfl]

/-- Constant term of `QAnalogue.qAntiderivSeries` vanishes. -/
@[simp, grind =] lemma constantCoeff_qAntiderivSeries (q : R) (f : R⟦X⟧) :
    constantCoeff (qAntiderivSeries q f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qAntiderivSeries_zero]

/-- Positive-degree coefficient of `QAnalogue.qAntiderivSeries`. -/
@[simp, grind =] lemma coeff_qAntiderivSeries_succ (q : R) (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (qAntiderivSeries q f) = coeff n f * Ring.inverse (qInt q (n + 1)) := by
  rw [qAntiderivSeries_def, coeff_mk, ite_eq_right n.succ_ne_zero, Nat.add_sub_cancel]

/-- Additivity of `QAnalogue.qAntiderivSeries`. -/
lemma qAntiderivSeries_add (q : R) (f g : R⟦X⟧) :
    qAntiderivSeries q (f + g) = qAntiderivSeries q f + qAntiderivSeries q g := by
  ext n; cases n <;> simp [add_mul]

/-- Every formal $q$-antiderivative is divisible by `X`. -/
lemma X_dvd_qAntiderivSeries (q : R) (f : R⟦X⟧) : X ∣ qAntiderivSeries q f :=
  X_dvd_iff.mpr (constantCoeff_qAntiderivSeries q f)

/-- Divisibility preservation: $X^k \mid f \implies X^{k + 1} \mid \int_q f$. -/
lemma X_pow_succ_dvd_qAntiderivSeries (q : R) {k : ℕ} {f : R⟦X⟧} (hf : X ^ k ∣ f) :
    X ^ (k + 1) ∣ qAntiderivSeries q f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro n hn; cases n with
  | zero => simp
  | succ m => rw [coeff_qAntiderivSeries_succ, hf m (Nat.succ_lt_succ_iff.mp hn), zero_mul]

/-- Right-inverse identity $D_q(\int_q f) = f$ under invertibility of positive $[m]_q$. -/
lemma qDerivSeries_qAntiderivSeries {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m))
    (f : R⟦X⟧) : qDerivSeries q (qAntiderivSeries q f) = f := by
  ext n; rw [coeff_qDerivSeries, coeff_qAntiderivSeries_succ, mul_assoc,
    Ring.inverse_mul_cancel _ (hq (n + 1) (Nat.succ_pos n)), mul_one]

/-- Left-inverse identity $\int_q(D_q f) = f - f(0)$ under invertibility of positive $[m]_q$. -/
lemma qAntiderivSeries_qDerivSeries {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m))
    (f : R⟦X⟧) : qAntiderivSeries q (qDerivSeries q f) = f - C (constantCoeff f) := by
  ext n; cases n with
  | zero => simp
  | succ n =>
    rw [coeff_qAntiderivSeries_succ, coeff_qDerivSeries, mul_assoc,
      Ring.mul_inverse_cancel _ (hq (n + 1) (Nat.succ_pos n)), mul_one, map_sub, coeff_succ_C,
      sub_zero]

/-- Gessel's symbolic divided $q$-powers $f^{[k]}$ in $R\llbracket X \rrbracket$, defined by
$f^{[0]} = 1$ and $f^{[k + 1]} = \int_q (D_q(f) \cdot f^{[k]})$. -/
noncomputable def qSymPow (q : R) (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 1
  | k + 1 => qAntiderivSeries q (qDerivSeries q f * qSymPow q f k)

/-- Base case $f^{[0]} = 1$ of `QAnalogue.qSymPow`. -/
@[simp, grind =] lemma qSymPow_zero (q : R) (f : R⟦X⟧) : qSymPow q f 0 = 1 := rfl

/-- Step recurrence $f^{[k + 1]} = \int_q (D_q(f) \cdot f^{[k]})$ of `QAnalogue.qSymPow`. -/
@[grind =] lemma qSymPow_succ (q : R) (f : R⟦X⟧) (k : ℕ) :
    qSymPow q f (k + 1) = qAntiderivSeries q (qDerivSeries q f * qSymPow q f k) := rfl

/-- Universal order bound over any commutative ring `R`: $X^k \mid f^{[k]}$ for all $k$. -/
theorem X_pow_dvd_qSymPow (q : R) (f : R⟦X⟧) (k : ℕ) : X ^ k ∣ qSymPow q f k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qSymPow_succ]; exact X_pow_succ_dvd_qAntiderivSeries q (dvd_mul_of_dvd_right ih _)

/-- Lower-degree coefficient vanishing $[X^n] f^{[k]} = 0$ for $n < k$. -/
lemma coeff_qSymPow_of_lt (q : R) (f : R⟦X⟧) {n k : ℕ} (hnk : n < k) :
    coeff n (qSymPow q f k) = 0 := X_pow_dvd_iff.mp (X_pow_dvd_qSymPow q f k) n hnk

/-- Constant term vanishing $(f^{[k + 1]})(0) = 0$. -/
@[simp] lemma constantCoeff_qSymPow_succ (q : R) (f : R⟦X⟧) (k : ℕ) :
    constantCoeff (qSymPow q f (k + 1)) = 0 := constantCoeff_qAntiderivSeries q _

/-- Differential step $D_q(f^{[k + 1]}) = D_q(f) \cdot f^{[k]}$ when positive $[m]_q$ are units. -/
lemma qDerivSeries_qSymPow_succ {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (f : R⟦X⟧)
    (k : ℕ) : qDerivSeries q (qSymPow q f (k + 1)) = qDerivSeries q f * qSymPow q f k := by
  rw [qSymPow_succ, qDerivSeries_qAntiderivSeries hq]

/-- Degree-one symbolic $q$-power $f^{[1]} = f - f(0)$ when positive $[m]_q$ are units. -/
lemma qSymPow_one_eq_sub {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (f : R⟦X⟧) :
    qSymPow q f 1 = f - C (constantCoeff f) := by
  rw [qSymPow_succ, qSymPow_zero, mul_one, qAntiderivSeries_qDerivSeries hq]

/-- Degree-one symbolic $q$-power $f^{[1]} = f$ when $f(0) = 0$ and positive $[m]_q$ are units. -/
lemma qSymPow_one {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) {f : R⟦X⟧}
    (hf : constantCoeff f = 0) : qSymPow q f 1 = f := by
  rw [qSymPow_one_eq_sub hq, hf, map_zero, sub_zero]

/-- Symbolic divided $q$-powers of $X$: $X^{[k]} = \mathrm{Ring.inverse}([k]_q!) \cdot X^k$. -/
theorem qSymPow_X {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (k : ℕ) :
    qSymPow q (X : R⟦X⟧) k = C (Ring.inverse (qFactorial q k)) * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qSymPow_succ, ih, qDerivSeries_X, one_mul]; ext n; cases n with
    | zero => simp
    | succ m =>
      rw [coeff_qAntiderivSeries_succ, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
      by_cases h : m = k
      · subst h
        simp [qFactorial_succ, Ring.inverse_mul (Or.inl (isUnit_qFactorial_of_isUnit_qInt hq m)),
          mul_comm]
      · simp [h]

/-- Classical $q = 1$ specialization of `QAnalogue.qSymPow` over a commutative $\mathbb{Q}$-algebra
`S`: if $f(0) = 0$, then $f^{[k]} = \frac{1}{k!} f^k$. -/
theorem qSymPow_one_param {S : Type*} [CommRing S] [Algebra ℚ S] {f : S⟦X⟧}
    (hf : constantCoeff f = 0) (k : ℕ) :
    qSymPow (1 : S) f k = C (Ring.inverse (k.factorial : S)) * f ^ k := by
  have h1 : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt (1 : S) m) := isUnit_qInt_one_of_algebra_rat
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qSymPow_succ, ih, qDerivSeries_one]
    have hk1_u : IsUnit ((k + 1 : ℕ) : S) := by
      simpa [qInt_one_left] using h1 (k + 1) (Nat.succ_pos k)
    have hinv : Ring.inverse ((k + 1 : ℕ) : S) * Ring.inverse ((k.factorial : ℕ) : S) =
        Ring.inverse (((k + 1).factorial : ℕ) : S) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Ring.inverse_mul (Or.inl hk1_u), mul_comm]
    have hderiv : PowerSeries.derivative (C (Ring.inverse (((k + 1).factorial : ℕ) : S)) *
        f ^ (k + 1)) = PowerSeries.derivative f * (C (Ring.inverse ((k.factorial : ℕ) : S)) *
          f ^ k) := by
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, derivative_pow,
        Nat.add_sub_cancel, ← hinv, map_mul]
      have hc : C ((k + 1 : ℕ) : S) * C (Ring.inverse ((k + 1 : ℕ) : S)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hk1_u, map_one]
      have hcast : (((k + 1 : ℕ) : S⟦X⟧)) = C ((k + 1 : ℕ) : S) := by simp
      calc
        C (Ring.inverse ((k + 1 : ℕ) : S)) * C (Ring.inverse ((k.factorial : ℕ) : S)) *
            (((k + 1 : ℕ) : S⟦X⟧) * f ^ k * PowerSeries.derivative f)
          = C (Ring.inverse ((k.factorial : ℕ) : S)) *
              (C ((k + 1 : ℕ) : S) * C (Ring.inverse ((k + 1 : ℕ) : S))) *
              f ^ k * PowerSeries.derivative f := by rw [hcast]; ring
        _ = PowerSeries.derivative f * (C (Ring.inverse ((k.factorial : ℕ) : S)) * f ^ k) := by
            rw [hc, mul_one]; ring
    rw [← hderiv, ← qDerivSeries_one, qAntiderivSeries_qDerivSeries h1]; simp [hf]

/-- Gessel's $q$-composition $h[f(X)]$ in $R\llbracket X \rrbracket$:
$[X^n]\,h[f] = \sum_{k = 0}^n ([X^k] h) [k]_q!\, ([X^n] f^{[k]})$. -/
noncomputable def qComp (q : R) (h f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (coeff k h * qFactorial q k) * coeff n (qSymPow q f k)

/-- Definitional unfolding of `QAnalogue.qComp`. -/
lemma qComp_def (q : R) (h f : R⟦X⟧) :
    qComp q h f = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), (coeff k h * qFactorial q k) * coeff n (qSymPow q f k) := rfl

/-- Coefficient extraction formula for `QAnalogue.qComp`. -/
@[grind =] lemma coeff_qComp (q : R) (h f : R⟦X⟧) (n : ℕ) :
    coeff n (qComp q h f) =
      ∑ k ∈ Finset.range (n + 1), (coeff k h * qFactorial q k) * coeff n (qSymPow q f k) :=
  coeff_mk n _

/-- Constant term preservation under $q$-composition: $(h[f])(0) = h(0)$. -/
@[simp, grind =] lemma constantCoeff_qComp (q : R) (h f : R⟦X⟧) :
    constantCoeff (qComp q h f) = constantCoeff h := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qComp, Finset.sum_range_one]; simp

/-- Left-zero evaluation `qComp q 0 f = 0`. -/
@[simp] lemma qComp_zero_left (q : R) (f : R⟦X⟧) : qComp q 0 f = 0 := by
  ext n; simp [coeff_qComp]

/-- Left-constant evaluation `qComp q (C c) f = C c`. -/
@[simp] lemma qComp_C_left (q c : R) (f : R⟦X⟧) : qComp q (C c) f = C c := by
  ext n; rw [coeff_qComp, Finset.sum_range_succ']
  have hrest : ∀ k ∈ Finset.range n,
      (coeff (k + 1) (C c) * qFactorial q (k + 1)) * coeff n (qSymPow q f (k + 1)) = 0 :=
    fun k _ ↦ by rw [coeff_succ_C, zero_mul, zero_mul]
  rw [Finset.sum_eq_zero hrest, zero_add]; cases n <;> simp

/-- Left-one evaluation `qComp q 1 f = 1`. -/
@[simp] lemma qComp_one_left (q : R) (f : R⟦X⟧) : qComp q 1 f = 1 := by
  simpa only [map_one] using qComp_C_left q (1 : R) f

/-- Left additivity of `QAnalogue.qComp`. -/
lemma qComp_add_left (q : R) (h₁ h₂ f : R⟦X⟧) :
    qComp q (h₁ + h₂) f = qComp q h₁ f + qComp q h₂ f := by
  ext n; simp only [coeff_qComp, map_add, add_mul, Finset.sum_add_distrib]

/-- Left scalar linearity of `QAnalogue.qComp`. -/
lemma qComp_smul_left (q c : R) (h f : R⟦X⟧) :
    qComp q (c • h) f = c • qComp q h f := by
  ext n; simp only [coeff_qComp, coeff_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right-identity law $h[X] = h$ when all positive $[m]_q$ are units. -/
theorem qComp_X {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (h : R⟦X⟧) :
    qComp q h X = h := by
  ext n; rw [coeff_qComp]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (coeff k h * qFactorial q k) * coeff n (qSymPow q (X : R⟦X⟧) k) =
        if k = n then coeff n h else 0 := fun k _ ↦ by
    rw [qSymPow_X hq k, coeff_C_mul, coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn
      simp [mul_assoc, Ring.mul_inverse_cancel _ (isUnit_qFactorial_of_isUnit_qInt hq k)]
    · simp [hkn, Ne.symm hkn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

/-- Left-identity law $X[f] = f - f(0)$ when positive $[m]_q$ are units. -/
lemma qComp_X_left {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (f : R⟦X⟧) :
    qComp q X f = f - C (constantCoeff f) := by
  ext n; rw [coeff_qComp]; cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp [qSymPow_one_eq_sub hq]
    · intro k _ hk; rw [coeff_X, ite_eq_right hk, zero_mul, zero_mul]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Classical $q = 1$ specialization over a $\mathbb{Q}$-algebra `S`: if $f(0) = 0$, then
$h[f] = \mathrm{subst}(f, h)$. -/
theorem qComp_one_param {S : Type*} [CommRing S] [Algebra ℚ S] (h : S⟦X⟧) {f : S⟦X⟧}
    (hf : constantCoeff f = 0) : qComp (1 : S) h f = PowerSeries.subst f h := by
  have h1 : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt (1 : S) m) := isUnit_qInt_one_of_algebra_rat
  have hsub : HasSubst f := .of_constantCoeff_zero' hf
  ext n; rw [coeff_qComp, coeff_subst' hsub]
  have hfac := isUnit_qFactorial_of_isUnit_qInt h1
  have hterm : ∀ k : ℕ, (coeff k h * qFactorial (1 : S) k) * coeff n (qSymPow (1 : S) f k) =
      coeff k h • coeff n (f ^ k) := fun k ↦ by
    rw [qSymPow_one_param hf k, coeff_C_mul, qFactorial_one_left, smul_eq_mul]
    have hinv : ((k.factorial : ℕ) : S) * Ring.inverse ((k.factorial : ℕ) : S) = 1 :=
      Ring.mul_inverse_cancel _ (by simpa [qFactorial_one_left] using hfac k)
    calc
      (coeff k h * (k.factorial : S)) * (Ring.inverse (k.factorial : S) * coeff n (f ^ k))
        = coeff k h * ((k.factorial : S) * Ring.inverse (k.factorial : S)) * coeff n (f ^ k) := by
            ring
      _ = coeff k h * coeff n (f ^ k) := by rw [hinv, mul_one]
  have hzero : ∀ d : ℕ, d ∉ Finset.range (n + 1) → coeff d h • coeff n (f ^ d) = 0 := by
    intro d hd; rw [Finset.mem_range, not_lt] at hd
    rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) d) n hd, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (fun d hd ↦ by by_contra hnot; exact hd (hzero d hnot))]
  exact Finset.sum_congr rfl fun k _ ↦ hterm k

/-- Coefficient expansion $[X^n]\,e_q[f] = \sum_{k = 0}^n [X^n] f^{[k]}$. -/
lemma coeff_qComp_qExp {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (f : R⟦X⟧) (n : ℕ) :
    coeff n (qComp q (qExp q) f) = ∑ k ∈ Finset.range (n + 1), coeff n (qSymPow q f k) := by
  rw [coeff_qComp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_qExp, Ring.inverse_mul_cancel _ (isUnit_qFactorial_of_isUnit_qInt hq k), one_mul]

/-- Constant term of $e_q[f]$: $e_q[f](0) = 1$. -/
@[grind =] lemma constantCoeff_qComp_qExp (q : R) (f : R⟦X⟧) :
    constantCoeff (qComp q (qExp q) f) = 1 := by
  rw [constantCoeff_qComp, constantCoeff_qExp]

/-- **Gessel's $q$-exponential composition differential equation**:
$D_q(e_q[f]) = D_q(f) \cdot e_q[f]$ when all positive $[m]_q$ are units. -/
theorem qDerivSeries_qComp_qExp {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (f : R⟦X⟧) :
    qDerivSeries q (qComp q (qExp q) f) = qDerivSeries q f * qComp q (qExp q) f := by
  ext n; rw [coeff_qDerivSeries, coeff_qComp_qExp hq, Finset.sum_mul, Finset.sum_range_succ']
  have hzero : coeff (n + 1) (qSymPow q f 0) * qInt q (n + 1) = 0 := by
    rw [qSymPow_zero, coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_mul]
  rw [hzero, add_zero]
  have hterm : ∀ k : ℕ, coeff (n + 1) (qSymPow q f (k + 1)) * qInt q (n + 1) =
      coeff n (qDerivSeries q f * qSymPow q f k) := fun k ↦ by
    rw [← coeff_qDerivSeries, qDerivSeries_qSymPow_succ hq]
  simp_rw [hterm, coeff_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_le : ij.2 ≤ n := (Finset.mem_antidiagonal.mp hij).symm ▸ Nat.le_add_left ij.2 ij.1
  rw [← Finset.mul_sum, coeff_qComp_qExp hq]; congr 1; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hij_le)) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot; exact coeff_qSymPow_of_lt q f (by omega)

/-- Characterization of $e_q[f]$ by $g(0) = 1$ and $D_q(g) = D_q(f) \cdot g$. -/
theorem eq_qComp_qExp_iff_qDerivSeries {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m))
    (f g : R⟦X⟧) :
    g = qComp q (qExp q) f ↔ constantCoeff g = 1 ∧ qDerivSeries q g = qDerivSeries q f * g :=
  ⟨fun h ↦ h ▸ ⟨constantCoeff_qComp_qExp q f, qDerivSeries_qComp_qExp hq f⟩,
   fun ⟨hc, hd⟩ ↦ eq_of_qDerivSeries_eq_mul hq hd (qDerivSeries_qComp_qExp hq f)
     (hc.trans (constantCoeff_qComp_qExp q f).symm)⟩

/-- **Gessel's $q$-exponential recurrence theorem**:
$\mathrm{qEgf}_q(a) = e_q[\mathrm{qEgf}_q(b)]$ iff $a_0 = 1$ and
$a_{n + 1} = \sum_{k = 0}^n \binom{n}{k}_q b_{k + 1} a_{n - k}$ for all $n \in \mathbb{N}$. -/
theorem eq_qComp_qExp_iff {q : R} (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) (a b : ℕ → R) :
    qEgf q a = qComp q (qExp q) (qEgf q b) ↔
      a 0 = 1 ∧
        ∀ n : ℕ, a (n + 1) = ∑ k ∈ Finset.range (n + 1), qBinom q n k * b (k + 1) * a (n - k) := by
  rw [eq_qComp_qExp_iff_qDerivSeries hq, constantCoeff_qEgf, qDerivSeries_qEgf hq b,
    qDerivSeries_qEgf_eq_mul_iff hq]

end GesselQComp

/-! ### 4. Telescoping Rescale Products and Gessel's Infinite Product Formula -/

section FiniteTelescoping

variable {R : Type*} [CommRing R]

@[simp] private lemma rescale_C (r a : R) : PowerSeries.rescale r (C a) = C a := by
  ext n; cases n <;> simp [coeff_rescale]

/-- Unit verification for $1 - (1 - q) q^j X H(q^j X) \in R\llbracket X \rrbracket$. -/
lemma isUnit_one_sub_C_mul_X_mul_rescale (q : R) (j : ℕ) (H : R⟦X⟧) :
    IsUnit (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H) := by
  rw [isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_mul, constantCoeff_X, mul_zero,
    zero_mul, sub_zero]
  exact isUnit_one

/-- Single-step algebraic telescoping: $D_q(g) = H g \implies (1 - (1 - q) X H) g = g(q X)$. -/
theorem one_sub_mul_eq_rescale {q : R} {g H : R⟦X⟧} (hode : qDerivSeries q g = H * g) :
    (1 - C (1 - q) * X * H) * g = PowerSeries.rescale q g := by
  have hdiff := C_one_sub_mul_X_mul_qDerivSeries q g; rw [hode] at hdiff
  calc
    (1 - C (1 - q) * X * H) * g = g - C (1 - q) * X * (H * g) := by ring
    _ = g - (g - PowerSeries.rescale q g) := by rw [hdiff]
    _ = PowerSeries.rescale q g := sub_sub_cancel g _

/-- Finite $M$-step telescoping rescale product: if $D_q(g) = H g$, then
$\bigl(\prod_{j = 0}^{M - 1} (1 - (1 - q) q^j X H(q^j X))\bigr) g = g(q^M X)$. -/
theorem prod_range_one_sub_mul_eq_rescale_pow {q : R} {g H : R⟦X⟧}
    (hode : qDerivSeries q g = H * g) (M : ℕ) :
    (∏ j ∈ Finset.range M, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) * g =
      PowerSeries.rescale (q ^ M) g := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep :
        (1 - C ((1 - q) * q ^ M) * X * PowerSeries.rescale (q ^ M) H) *
            PowerSeries.rescale (q ^ M) g =
          PowerSeries.rescale (q ^ (M + 1)) g := by
      have happ := congrArg (PowerSeries.rescale (q ^ M)) (one_sub_mul_eq_rescale hode)
      simp only [map_mul, map_sub, map_one, rescale_C, rescale_X, rescale_rescale,
        ← pow_succ'] at happ
      convert happ using 2; simp only [map_mul, map_sub, map_one]; ring
    rw [Finset.prod_range_succ, mul_assoc, mul_left_comm _ _ g, ih, hstep]

/-- Inverted finite $M$-step telescoping rescale identity:
$g = \prod_{j < M} \mathrm{Ring.inverse}(1 - (1 - q) q^j X H(q^j X)) \cdot g(q^M X)$. -/
theorem eq_prod_range_ringInverse_mul_rescale_pow {q : R} {g H : R⟦X⟧}
    (hode : qDerivSeries q g = H * g) (M : ℕ) :
    g =
      (∏ j ∈ Finset.range M,
          Ring.inverse (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) *
        PowerSeries.rescale (q ^ M) g := by
  let u : ℕ → R⟦X⟧ := fun j ↦ 1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H
  have hmul : (∏ j ∈ Finset.range M, Ring.inverse (u j)) * (∏ j ∈ Finset.range M, u j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦
      Ring.inverse_mul_cancel _ (isUnit_one_sub_C_mul_X_mul_rescale q j H)
  calc
    g = ((∏ j ∈ Finset.range M, Ring.inverse (u j)) * (∏ j ∈ Finset.range M, u j)) * g := by
        rw [hmul, one_mul]
    _ = (∏ j ∈ Finset.range M, Ring.inverse (u j)) * PowerSeries.rescale (q ^ M) g := by
        rw [mul_assoc, prod_range_one_sub_mul_eq_rescale_pow hode M]

end FiniteTelescoping

section InfiniteProductConvergence

open scoped PowerSeries.WithPiTopology

private noncomputable def truncL1Norm {K : Type*} [NormedField K] (n : ℕ) (f : K⟦X⟧) : ℝ :=
  ∑ d ∈ Finset.range (n + 1), ‖coeff d f‖

private lemma truncL1Norm_nonneg {K : Type*} [NormedField K] (n : ℕ) (f : K⟦X⟧) :
    0 ≤ truncL1Norm n f := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_coeff_le_truncL1Norm {K : Type*} [NormedField K] {d n : ℕ} (hdn : d ≤ n)
    (f : K⟦X⟧) : ‖coeff d f‖ ≤ truncL1Norm n f :=
  Finset.single_le_sum (fun m _ ↦ norm_nonneg (coeff m f)) (Finset.mem_range.mpr (by omega))

private lemma truncL1Norm_one {K : Type*} [NormedField K] (n : ℕ) :
    truncL1Norm n (1 : K⟦X⟧) = 1 := by
  rw [truncL1Norm, Finset.sum_eq_single 0] <;> simp +contextual

private lemma truncL1Norm_add_le {K : Type*} [NormedField K] (n : ℕ) (f g : K⟦X⟧) :
    truncL1Norm n (f + g) ≤ truncL1Norm n f + truncL1Norm n g := by
  simp only [truncL1Norm, ← Finset.sum_add_distrib, map_add]
  exact Finset.sum_le_sum fun d _ ↦ norm_add_le _ _

private lemma truncL1Norm_sum_le {K ι : Type*} [NormedField K] (n : ℕ) (s : Finset ι)
    (f : ι → K⟦X⟧) : truncL1Norm n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, truncL1Norm n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncL1Norm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (truncL1Norm_add_le n _ _).trans (add_le_add le_rfl ih)

private lemma truncL1Norm_mul_le {K : Type*} [NormedField K] (n : ℕ) (f g : K⟦X⟧) :
    truncL1Norm n (f * g) ≤ truncL1Norm n f * truncL1Norm n g := by
  let F : ℕ × ℕ → ℝ := fun p ↦ ‖coeff p.1 f‖ * ‖coeff p.2 g‖
  have h1 : truncL1Norm n (f * g) ≤
      ∑ d ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal d, F p :=
    Finset.sum_le_sum fun d _ ↦ by
      rw [coeff_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (norm_mul _ _).le)
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
    intro d₁ _ d₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_antidiagonal.mp hp₁).symm.trans (Finset.mem_antidiagonal.mp hp₂))
  have hsub : (Finset.range (n + 1)).biUnion Finset.antidiagonal ⊆
      Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro p hp; obtain ⟨d, hd, hpd⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_range] at hd; have := Finset.mem_antidiagonal.mp hpd
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  calc
    truncL1Norm n (f * g)
      ≤ ∑ d ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal d, F p := h1
    _ = ∑ p ∈ (Finset.range (n + 1)).biUnion Finset.antidiagonal, F p :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = truncL1Norm n f * truncL1Norm n g := by
        rw [Finset.sum_product]; simp only [F]; rw [truncL1Norm, truncL1Norm, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

private lemma truncL1Norm_pow_le {K : Type*} [NormedField K] (n : ℕ) (f : K⟦X⟧) (m : ℕ) :
    truncL1Norm n (f ^ m) ≤ (truncL1Norm n f) ^ m := by
  induction m with
  | zero => simp [truncL1Norm_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (truncL1Norm_mul_le n (f ^ m) f).trans
      (mul_le_mul_of_nonneg_right ih (truncL1Norm_nonneg n f))

private lemma truncL1Norm_prod_one_add_le {K : Type*} [NormedField K] (n : ℕ) (w : ℕ → K⟦X⟧)
    (s : Finset ℕ) :
    truncL1Norm n (∏ j ∈ s, ((1 : K⟦X⟧) + w j)) ≤ ∏ j ∈ s, (1 + truncL1Norm n (w j)) := by
  induction s using Finset.cons_induction with
  | empty => simp [truncL1Norm_one]
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha1 : truncL1Norm n ((1 : K⟦X⟧) + w a) ≤ 1 + truncL1Norm n (w a) :=
      (truncL1Norm_add_le n 1 (w a)).trans_eq (by rw [truncL1Norm_one])
    exact (truncL1Norm_mul_le n _ _).trans (mul_le_mul ha1 ih (truncL1Norm_nonneg n _)
      (by linarith [truncL1Norm_nonneg n (w a)]))

private lemma truncL1Norm_prod_one_add_sub_one_le {K : Type*} [NormedField K] (n : ℕ)
    (w : ℕ → K⟦X⟧) (t : Finset ℕ) :
    truncL1Norm n ((∏ j ∈ t, ((1 : K⟦X⟧) + w j)) - 1) ≤
      (∏ j ∈ t, (1 + truncL1Norm n (w j))) - 1 := by
  induction t using Finset.cons_induction with
  | empty => simp [truncL1Norm]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      show (1 + w a) * (∏ j ∈ s, ((1 : K⟦X⟧) + w j)) - 1 =
        (1 + w a) * ((∏ j ∈ s, ((1 : K⟦X⟧) + w j)) - 1) + w a by ring]
    have ha1 : truncL1Norm n ((1 : K⟦X⟧) + w a) ≤ 1 + truncL1Norm n (w a) :=
      (truncL1Norm_add_le n 1 (w a)).trans_eq (by rw [truncL1Norm_one])
    calc
      truncL1Norm n ((1 + w a) * ((∏ j ∈ s, ((1 : K⟦X⟧) + w j)) - 1) + w a)
        ≤ truncL1Norm n ((1 + w a) * ((∏ j ∈ s, ((1 : K⟦X⟧) + w j)) - 1)) +
            truncL1Norm n (w a) := truncL1Norm_add_le n _ _
      _ ≤ (1 + truncL1Norm n (w a)) * ((∏ j ∈ s, (1 + truncL1Norm n (w j))) - 1) +
            truncL1Norm n (w a) :=
          add_le_add ((truncL1Norm_mul_le n _ _).trans
            (mul_le_mul ha1 ih (truncL1Norm_nonneg n _)
              (by linarith [truncL1Norm_nonneg n (w a)]))) le_rfl
      _ = (1 + truncL1Norm n (w a)) * (∏ j ∈ s, (1 + truncL1Norm n (w j))) - 1 := by ring

private lemma prod_one_add_le_exp_tsum {α : ℕ → ℝ} (hα0 : ∀ j, 0 ≤ α j) (hα : Summable α)
    (s : Finset ℕ) : (∏ j ∈ s, (1 + α j)) ≤ Real.exp (∑' j, α j) := by
  calc
    (∏ j ∈ s, (1 + α j)) ≤ ∏ j ∈ s, Real.exp (α j) :=
      Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hα0 j])
        (fun j _ ↦ by linarith [Real.add_one_le_exp (α j)])
    _ = Real.exp (∑ j ∈ s, α j) := (Real.exp_sum s α).symm
    _ ≤ Real.exp (∑' j, α j) := Real.exp_le_exp.mpr (hα.sum_le_tsum s fun j _ ↦ hα0 j)

private lemma prod_one_add_sub_one_le_sum_mul_exp {α : ℕ → ℝ} (hα0 : ∀ j, 0 ≤ α j)
    (hα : Summable α) (t : Finset ℕ) :
    (∏ j ∈ t, (1 + α j)) - 1 ≤ (∑ j ∈ t, α j) * Real.exp (∑' j, α j) := by
  have hx0 : 0 ≤ ∑ j ∈ t, α j := Finset.sum_nonneg fun j _ ↦ hα0 j
  have h1x : 1 - (∑ j ∈ t, α j) ≤ Real.exp (-(∑ j ∈ t, α j)) := by
    linarith [Real.add_one_le_exp (-(∑ j ∈ t, α j))]
  rw [Real.exp_neg] at h1x
  have hpos : 0 < Real.exp (∑ j ∈ t, α j) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h1x hpos.le; rw [inv_mul_cancel₀ hpos.ne'] at hmul
  have hprod : (∏ j ∈ t, (1 + α j)) ≤ Real.exp (∑ j ∈ t, α j) := by
    calc
      (∏ j ∈ t, (1 + α j)) ≤ ∏ j ∈ t, Real.exp (α j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hα0 j])
          (fun j _ ↦ by linarith [Real.add_one_le_exp (α j)])
      _ = Real.exp (∑ j ∈ t, α j) := (Real.exp_sum t α).symm
  have hexp_le : Real.exp (∑ j ∈ t, α j) ≤ Real.exp (∑' j, α j) :=
    Real.exp_le_exp.mpr (hα.sum_le_tsum t fun j _ ↦ hα0 j)
  calc
    (∏ j ∈ t, (1 + α j)) - 1 ≤ Real.exp (∑ j ∈ t, α j) - 1 := sub_le_sub_right hprod 1
    _ ≤ (∑ j ∈ t, α j) * Real.exp (∑ j ∈ t, α j) := by linarith
    _ ≤ (∑ j ∈ t, α j) * Real.exp (∑' j, α j) := mul_le_mul_of_nonneg_left hexp_le hx0

private lemma multipliable_one_add_of_summable_truncL1Norm {K : Type*} [NormedField K]
    [CompleteSpace K] {w : ℕ → K⟦X⟧} (hw : ∀ n : ℕ, Summable (fun j ↦ truncL1Norm n (w j))) :
    Multipliable (fun j : ℕ ↦ (1 : K⟦X⟧) + w j) := by
  have hcoeff : ∀ n : ℕ, ∃ c : K,
      Filter.Tendsto (fun s : Finset ℕ ↦ coeff n (∏ j ∈ s, ((1 : K⟦X⟧) + w j)))
        Filter.atTop (nhds c) := by
    intro n; refine cauchySeq_tendsto_of_complete ?_; rw [Metric.cauchySeq_iff']
    intro ε hε
    let α : ℕ → ℝ := fun j ↦ truncL1Norm n (w j)
    let S : ℝ := ∑' j, α j
    let δ : ℝ := ε / (Real.exp S * Real.exp S + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp (hw n) δ hδ
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hprod_eq : (∏ j ∈ s, ((1 : K⟦X⟧) + w j)) - ∏ j ∈ s₀, ((1 : K⟦X⟧) + w j) =
        (∏ j ∈ s₀, ((1 : K⟦X⟧) + w j)) * ((∏ j ∈ s \ s₀, ((1 : K⟦X⟧) + w j)) - 1) := by
      rw [← Finset.prod_sdiff (show s₀ ⊆ s from hs)]; ring
    have hsum_t : ∑ j ∈ s \ s₀, α j < δ :=
      (Real.le_norm_self _).trans_lt (hs₀ (s \ s₀) Finset.sdiff_disjoint)
    have h1 := (truncL1Norm_prod_one_add_le n w s₀).trans
      (prod_one_add_le_exp_tsum (fun j ↦ truncL1Norm_nonneg n (w j)) (hw n) s₀)
    have h2 := (truncL1Norm_prod_one_add_sub_one_le n w (s \ s₀)).trans
      (prod_one_add_sub_one_le_sum_mul_exp (fun j ↦ truncL1Norm_nonneg n (w j)) (hw n) (s \ s₀))
    rw [dist_eq_norm, ← map_sub, hprod_eq]
    calc
      ‖coeff n ((∏ j ∈ s₀, ((1 : K⟦X⟧) + w j)) * ((∏ j ∈ s \ s₀, ((1 : K⟦X⟧) + w j)) - 1))‖
        ≤ truncL1Norm n ((∏ j ∈ s₀, ((1 : K⟦X⟧) + w j)) *
            ((∏ j ∈ s \ s₀, ((1 : K⟦X⟧) + w j)) - 1)) := norm_coeff_le_truncL1Norm le_rfl _
      _ ≤ truncL1Norm n (∏ j ∈ s₀, ((1 : K⟦X⟧) + w j)) *
            truncL1Norm n ((∏ j ∈ s \ s₀, ((1 : K⟦X⟧) + w j)) - 1) := truncL1Norm_mul_le n _ _
      _ ≤ Real.exp S * ((∑ j ∈ s \ s₀, α j) * Real.exp S) :=
          mul_le_mul h1 h2 (truncL1Norm_nonneg n _) (Real.exp_pos S).le
      _ = (Real.exp S * Real.exp S) * (∑ j ∈ s \ s₀, α j) := by ring
      _ ≤ (Real.exp S * Real.exp S) * δ := mul_le_mul_of_nonneg_left hsum_t.le (by positivity)
      _ < (Real.exp S * Real.exp S + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ ε (by positivity)
  choose c hc using hcoeff
  refine ⟨PowerSeries.mk c, ?_⟩
  rw [HasProd, SummationFilter.unconditional_filter, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n; simpa only [coeff_mk] using hc n

private lemma summable_truncL1Norm_ringInverse_sub_one {K : Type*} [NormedField K]
    {w : ℕ → K⟦X⟧} (hw0 : ∀ j : ℕ, constantCoeff (w j) = 0)
    (hw : ∀ n : ℕ, Summable (fun j ↦ truncL1Norm n (w j))) (n : ℕ) :
    Summable (fun j ↦ truncL1Norm n (Ring.inverse ((1 : K⟦X⟧) + w j) - 1)) := by
  have hev : ∀ᶠ j : ℕ in Filter.atTop, truncL1Norm n (w j) ≤ 1 :=
    ((tendsto_order.mp (hw n).tendsto_atTop_zero).2 1 one_pos).mono fun _ h ↦ h.le
  refine Summable.of_norm_bounded_eventually_nat ((hw n).mul_left (n : ℝ)) ?_
  filter_upwards [hev] with j hj
  rw [Real.norm_of_nonneg (truncL1Norm_nonneg n _)]
  let G : K⟦X⟧ := ∑ m ∈ Finset.range (n + 1), (-w j) ^ m
  have hgeom : ((1 : K⟦X⟧) + w j) * G = 1 - (-w j) ^ (n + 1) := by
    have hs := geom_sum_mul_neg (-w j) (n + 1); rw [sub_neg_eq_add] at hs; rw [mul_comm, ← hs]
  have hunit : IsUnit ((1 : K⟦X⟧) + w j) := by
    rw [isUnit_iff_constantCoeff, map_add, map_one, hw0 j, add_zero]; exact isUnit_one
  have hmul_inv : ((1 : K⟦X⟧) + w j) * (Ring.inverse ((1 : K⟦X⟧) + w j) - G) =
      (-w j) ^ (n + 1) := by rw [mul_sub, Ring.mul_inverse_cancel _ hunit, hgeom, sub_sub_cancel]
  have hdvd_diff : X ^ (n + 1) ∣ Ring.inverse ((1 : K⟦X⟧) + w j) - G := by
    have hdvd_rhs : X ^ (n + 1) ∣ (-w j) ^ (n + 1) :=
      pow_dvd_pow_of_dvd (dvd_neg.mpr (X_dvd_iff.mpr (hw0 j))) (n + 1)
    rw [← hmul_inv] at hdvd_rhs; exact hunit.dvd_mul_left.mp hdvd_rhs
  have hcoeff_eq : ∀ d < n + 1, coeff d (Ring.inverse ((1 : K⟦X⟧) + w j) - 1) =
      coeff d (∑ m ∈ Finset.Ico 1 (n + 1), (-w j) ^ m) := fun d hd ↦ by
    have h1 := X_pow_dvd_iff.mp hdvd_diff d hd; rw [map_sub, sub_eq_zero] at h1
    have hG : G - 1 = ∑ m ∈ Finset.Ico 1 (n + 1), (-w j) ^ m := by
      dsimp only [G]
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), pow_zero,
        add_sub_cancel_left]
    rw [map_sub, h1, ← map_sub, hG]
  have hnorm_eq : truncL1Norm n (Ring.inverse ((1 : K⟦X⟧) + w j) - 1) =
      truncL1Norm n (∑ m ∈ Finset.Ico 1 (n + 1), (-w j) ^ m) :=
    Finset.sum_congr rfl fun d hd ↦ by rw [hcoeff_eq d (Finset.mem_range.mp hd)]
  rw [hnorm_eq]
  calc
    truncL1Norm n (∑ m ∈ Finset.Ico 1 (n + 1), (-w j) ^ m)
      ≤ ∑ m ∈ Finset.Ico 1 (n + 1), truncL1Norm n ((-w j) ^ m) := truncL1Norm_sum_le n _ _
    _ ≤ ∑ m ∈ Finset.Ico 1 (n + 1), (truncL1Norm n (w j)) ^ m :=
        Finset.sum_le_sum fun m _ ↦
          (truncL1Norm_pow_le n (-w j) m).trans_eq (by simp [truncL1Norm])
    _ ≤ ∑ _m ∈ Finset.Ico 1 (n + 1), truncL1Norm n (w j) :=
        Finset.sum_le_sum fun m hm ↦
          pow_le_of_le_one (truncL1Norm_nonneg n (w j)) hj (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)
    _ = (n : ℝ) * truncL1Norm n (w j) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]

private lemma summable_truncL1Norm_pow_smul_X_mul {K : Type*} [NormedField K] {q : K}
    (hq : ‖q‖ < 1) (A : ℕ → K⟦X⟧)
    (hA : ∀ d : ℕ, ∃ M ≥ (0 : ℝ), ∀ j : ℕ, ‖coeff d (A j)‖ ≤ M) (n : ℕ) :
    Summable (fun j : ℕ ↦ truncL1Norm n (q ^ j • (X * A j))) := by
  choose M _ hM using hA
  let B : ℝ := ∑ d ∈ Finset.range n, M d
  refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right B).of_nonneg_of_le
    (fun j ↦ truncL1Norm_nonneg n _) fun j ↦ ?_
  have hnorm : truncL1Norm n (q ^ j • (X * A j)) = ‖q‖ ^ j * truncL1Norm n (X * A j) := by
    simp only [truncL1Norm, coeff_smul, smul_eq_mul, norm_mul, norm_pow, Finset.mul_sum]
  have hXA : truncL1Norm n (X * A j) ≤ B := by
    rw [truncL1Norm, Finset.sum_range_succ', coeff_zero_X_mul, norm_zero, add_zero]
    exact Finset.sum_le_sum fun d _ ↦ by rw [coeff_succ_X_mul]; exact hM d j
  rw [hnorm]; exact mul_le_mul_of_nonneg_left hXA (pow_nonneg (norm_nonneg q) j)

/-- Over a complete normed field `K` with $\lVert q \rVert < 1$, if $A_j$ has bounded degreewise
norms, then $\prod_{j \ge 0} (1 + q^j X A_j)$ converges unconditionally in
`PowerSeries.WithPiTopology`. -/
theorem multipliable_one_add_pow_smul_X_mul {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) (A : ℕ → K⟦X⟧)
    (hA : ∀ d : ℕ, ∃ M ≥ (0 : ℝ), ∀ j : ℕ, ‖coeff d (A j)‖ ≤ M) :
    Multipliable (fun j : ℕ ↦ (1 : K⟦X⟧) + q ^ j • (X * A j)) :=
  multipliable_one_add_of_summable_truncL1Norm (summable_truncL1Norm_pow_smul_X_mul hq A hA)

/-- Over a complete normed field `K` with $\lVert q \rVert < 1$, if $A_j$ has bounded degreewise
norms, then $\prod_{j \ge 0} \mathrm{Ring.inverse}(1 + q^j X A_j)$ converges unconditionally in
`PowerSeries.WithPiTopology`. -/
theorem multipliable_ringInverse_one_add_pow_smul_X_mul {K : Type*} [NormedField K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) (A : ℕ → K⟦X⟧)
    (hA : ∀ d : ℕ, ∃ M ≥ (0 : ℝ), ∀ j : ℕ, ‖coeff d (A j)‖ ≤ M) :
    Multipliable (fun j : ℕ ↦ Ring.inverse ((1 : K⟦X⟧) + q ^ j • (X * A j))) := by
  have hm := multipliable_one_add_of_summable_truncL1Norm
    (fun n ↦ summable_truncL1Norm_ringInverse_sub_one (fun j ↦ by simp)
      (summable_truncL1Norm_pow_smul_X_mul hq A hA) n)
  simpa only [add_sub_cancel] using hm

private lemma ringInverse_eq_inv_of_constantCoeff_eq_one {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : constantCoeff φ = 1) : Ring.inverse φ = φ⁻¹ := by
  have hu : IsUnit φ := isUnit_iff_constantCoeff.mpr (by rw [hφ]; exact isUnit_one)
  have h1 := (Ring.eq_mul_inverse_iff_mul_eq φ⁻¹ 1 φ hu).2
    (by rw [mul_comm, PowerSeries.mul_inv_cancel φ (by simp [hφ])])
  simpa using h1.symm

/-- Over a complete normed field `K` with $\lVert q \rVert < 1$, if $A_j$ has bounded degreewise
norms, then $\prod_{j \ge 0} (1 + q^j X A_j)^{-1}$ converges unconditionally in
`PowerSeries.WithPiTopology`. -/
theorem multipliable_inv_one_add_pow_smul_X_mul {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) (A : ℕ → K⟦X⟧)
    (hA : ∀ d : ℕ, ∃ M ≥ (0 : ℝ), ∀ j : ℕ, ‖coeff d (A j)‖ ≤ M) :
    Multipliable (fun j : ℕ ↦ ((1 : K⟦X⟧) + q ^ j • (X * A j))⁻¹) :=
  (multipliable_ringInverse_one_add_pow_smul_X_mul hq A hA).congr fun _ ↦
    ringInverse_eq_inv_of_constantCoeff_eq_one (by simp)

private lemma qExpFactor_eq_one_add {K : Type*} [NormedField K] (q : K) (H : K⟦X⟧) (j : ℕ) :
    1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H =
      1 + q ^ j • (X * (-C (1 - q) * PowerSeries.rescale (q ^ j) H)) := by
  rw [smul_eq_C_mul, map_mul]; ring

private lemma qExpFactor_bound {K : Type*} [NormedField K] {q : K} (hq : ‖q‖ < 1) (H : K⟦X⟧)
    (d : ℕ) : ∃ M ≥ (0 : ℝ), ∀ j : ℕ,
      ‖coeff d (-C (1 - q) * PowerSeries.rescale (q ^ j) H)‖ ≤ M := by
  refine ⟨‖1 - q‖ * ‖coeff d H‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun j ↦ ?_⟩
  rw [neg_mul, map_neg, norm_neg, coeff_C_mul, coeff_rescale, norm_mul, norm_mul, norm_pow,
    norm_pow]
  have hqd : (‖q‖ ^ j) ^ d ≤ 1 := pow_le_one₀ (pow_nonneg (norm_nonneg q) j)
    (pow_le_one₀ (norm_nonneg q) hq.le)
  calc
    ‖1 - q‖ * ((‖q‖ ^ j) ^ d * ‖coeff d H‖) = ‖1 - q‖ * ‖coeff d H‖ * (‖q‖ ^ j) ^ d := by ring
    _ ≤ ‖1 - q‖ * ‖coeff d H‖ * 1 :=
        mul_le_mul_of_nonneg_left hqd (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖1 - q‖ * ‖coeff d H‖ := mul_one _

private lemma tendsto_rescale_pow_atTop {K : Type*} [NormedField K] {q : K} (hq : ‖q‖ < 1)
    (g : K⟦X⟧) :
    Filter.Tendsto (fun M : ℕ ↦ PowerSeries.rescale (q ^ M) g) Filter.atTop
      (nhds (C (constantCoeff g))) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]; intro d; cases d with
  | zero => simp [coeff_rescale]
  | succ m =>
    have hpow : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
    have h0 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpow).mul_const (coeff (m + 1) g)
    have hfun : (fun M : ℕ ↦ (q ^ M) ^ (m + 1) * coeff (m + 1) g) =
        fun M : ℕ ↦ (q ^ (m + 1)) ^ M * coeff (m + 1) g :=
      funext fun M ↦ by rw [← pow_mul, mul_comm M (m + 1), pow_mul]
    simpa only [coeff_rescale, coeff_succ_C, hfun, zero_mul] using h0

/-- Unconditional convergence of $\prod_{j \ge 0} (1 - (1 - q) q^j X H(q^j X))$. -/
theorem multipliable_qExpFactor {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) (H : K⟦X⟧) :
    Multipliable (fun j : ℕ ↦ 1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H) := by
  simpa only [← qExpFactor_eq_one_add] using
    multipliable_one_add_pow_smul_X_mul hq (fun j ↦ -C (1 - q) * PowerSeries.rescale (q ^ j) H)
      (qExpFactor_bound hq H)

/-- Unconditional convergence of
$\prod_{j \ge 0} \mathrm{Ring.inverse}(1 - (1 - q) q^j X H(q^j X))$. -/
theorem multipliable_ringInverse_qExpFactor {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) (H : K⟦X⟧) :
    Multipliable (fun j : ℕ ↦
      Ring.inverse (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) := by
  simpa only [← qExpFactor_eq_one_add] using
    multipliable_ringInverse_one_add_pow_smul_X_mul hq
      (fun j ↦ -C (1 - q) * PowerSeries.rescale (q ^ j) H) (qExpFactor_bound hq H)

/-- Product-cancellation identity:
$g \cdot \prod_{j = 0}^{\infty} (1 - (1 - q) q^j X H(q^j X)) = C(g(0))$. -/
theorem mul_tprod_qExpFactor_eq_C_constantCoeff {K : Type*} [NormedField K] [CompleteSpace K]
    {q : K} (hq : ‖q‖ < 1) {g H : K⟦X⟧} (hode : qDerivSeries q g = H * g) :
    g * (∏' j : ℕ, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) =
      C (constantCoeff g) := by
  have hm := multipliable_qExpFactor hq H
  have hlim1 := hm.tendsto_prod_tprod_nat.mul_const g
  have hlim2 : Filter.Tendsto (fun M : ℕ ↦
      (∏ j ∈ Finset.range M, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) * g)
      Filter.atTop (nhds (C (constantCoeff g))) := by
    simpa only [prod_range_one_sub_mul_eq_rescale_pow hode] using tendsto_rescale_pow_atTop hq g
  rw [mul_comm]; exact tendsto_nhds_unique hlim1 hlim2

/-- Infinite-product representation of any solution of $D_q(g) = H g$ for $\lVert q \rVert < 1$:
$g = C(g(0)) \cdot \prod_{j = 0}^{\infty} \mathrm{Ring.inverse}(1 - (1 - q) q^j X H(q^j X))$. -/
theorem eq_C_constantCoeff_mul_tprod_ringInverse_of_qDerivSeries_eq {K : Type*} [NormedField K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) {g H : K⟦X⟧} (hode : qDerivSeries q g = H * g) :
    g = C (constantCoeff g) * ∏' j : ℕ,
      Ring.inverse (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H) := by
  have hlim1 := (multipliable_ringInverse_qExpFactor hq H).tendsto_prod_tprod_nat.mul
    (tendsto_rescale_pow_atTop hq g)
  have hlim2 : Filter.Tendsto (fun M : ℕ ↦
      (∏ j ∈ Finset.range M, Ring.inverse
        (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) *
      PowerSeries.rescale (q ^ M) g) Filter.atTop (nhds g) := by
    simp only [← eq_prod_range_ringInverse_mul_rescale_pow hode]; exact tendsto_const_nhds
  rw [mul_comm (C (constantCoeff g))]; exact tendsto_nhds_unique hlim2 hlim1

/-- Field-inverse infinite-product representation of any solution of $D_q(g) = H g$ for
$\lVert q \rVert < 1$:
$g = C(g(0)) \cdot \bigl(\prod_{j = 0}^{\infty} (1 - (1 - q) q^j X H(q^j X))\bigr)^{-1}$. -/
theorem eq_C_constantCoeff_mul_inv_tprod_of_qDerivSeries_eq {K : Type*} [NormedField K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) {g H : K⟦X⟧} (hode : qDerivSeries q g = H * g) :
    g = C (constantCoeff g) *
      (∏' j : ℕ, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H))⁻¹ := by
  let P : K⟦X⟧ := ∏' j : ℕ, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)
  let Q : K⟦X⟧ :=
    ∏' j : ℕ, Ring.inverse (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)
  have hPQ : P * Q = 1 := by
    have hmul := (multipliable_qExpFactor hq H).hasProd.mul
      (multipliable_ringInverse_qExpFactor hq H).hasProd
    have h1 : (fun j : ℕ ↦
        (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H) *
          Ring.inverse (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) =
        fun _ ↦ 1 :=
      funext fun j ↦ Ring.mul_inverse_cancel _ (isUnit_one_sub_C_mul_X_mul_rescale q j H)
    rw [h1] at hmul; exact hmul.unique hasProd_one
  have hccP : constantCoeff P ≠ 0 := by
    have hmP := (multipliable_qExpFactor hq H).hasProd.map constantCoeff
      (WithPiTopology.continuous_constantCoeff K)
    have h1 : (constantCoeff ∘ fun j : ℕ ↦
        1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H) = fun _ ↦ 1 := by
      funext j; simp
    rw [h1] at hmP; rw [hmP.unique hasProd_one]; exact one_ne_zero
  have hQinv : Q = P⁻¹ := (PowerSeries.eq_inv_iff_mul_eq_one hccP).mpr (by rw [mul_comm, hPQ])
  rw [← hQinv]; exact eq_C_constantCoeff_mul_tprod_ringInverse_of_qDerivSeries_eq hq hode

/-- Unconditional `HasProd` factorization for $\mathrm{Ring.inverse}(g)$ when $g(0) = 1$ and
$D_q(g) = H g$. -/
theorem hasProd_qExpFactor_ringInverse_of_qDerivSeries_eq {K : Type*} [NormedField K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) {g H : K⟦X⟧} (hode : qDerivSeries q g = H * g)
    (hc : constantCoeff g = 1) :
    HasProd (fun j : ℕ ↦ 1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)
      (Ring.inverse g) := by
  have hm := multipliable_qExpFactor hq H
  have hmul := mul_tprod_qExpFactor_eq_C_constantCoeff hq hode; rw [hc, map_one] at hmul
  have hu : IsUnit g := isUnit_iff_constantCoeff.mpr (by rw [hc]; exact isUnit_one)
  have heq : (∏' j : ℕ, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) =
      Ring.inverse g := hu.mul_left_cancel (by rw [hmul, Ring.mul_inverse_cancel _ hu])
  rw [← heq]; exact hm.hasProd

/-- Unconditional `HasProd` factorization for any normalized solution ($g(0) = 1$) of
$D_q(g) = H g$. -/
theorem hasProd_ringInverse_qExpFactor_of_qDerivSeries_eq {K : Type*} [NormedField K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) {g H : K⟦X⟧} (hode : qDerivSeries q g = H * g)
    (hc : constantCoeff g = 1) :
    HasProd
      (fun j : ℕ ↦ Ring.inverse (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H))
      g := by
  have hm := multipliable_ringInverse_qExpFactor hq H
  have heq := eq_C_constantCoeff_mul_tprod_ringInverse_of_qDerivSeries_eq hq hode
  rw [hc, map_one, one_mul] at heq; rw [heq]; exact hm.hasProd

/-- Product-cancellation identity for normalized solutions ($g(0) = 1$) of $D_q(g) = H g$. -/
theorem mul_tprod_qExpFactor_eq_one_of_qDerivSeries_eq {K : Type*} [NormedField K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) {g H : K⟦X⟧} (hode : qDerivSeries q g = H * g)
    (hc : constantCoeff g = 1) :
    g * (∏' j : ℕ, (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) H)) = 1 := by
  simpa [hc] using mul_tprod_qExpFactor_eq_C_constantCoeff hq hode

/-- **Gessel's $q$-exponential formula (`HasProd` inverse form)** for $\lVert q \rVert < 1$. -/
theorem hasProd_qExpFactor_qComp_qExp {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) (f : K⟦X⟧) :
    HasProd
      (fun j : ℕ ↦ 1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) (qDerivSeries q f))
      (Ring.inverse (qComp q (qExp q) f)) :=
  hasProd_qExpFactor_ringInverse_of_qDerivSeries_eq hq
    (qDerivSeries_qComp_qExp (isUnit_qInt_of_norm_lt_one hq) f) (constantCoeff_qComp_qExp q f)

/-- **Gessel's $q$-exponential formula (`HasProd` form)** for $\lVert q \rVert < 1$. -/
theorem hasProd_ringInverse_qComp_qExp {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) (f : K⟦X⟧) :
    HasProd (fun j : ℕ ↦ Ring.inverse
      (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) (qDerivSeries q f)))
      (qComp q (qExp q) f) :=
  hasProd_ringInverse_qExpFactor_of_qDerivSeries_eq hq
    (qDerivSeries_qComp_qExp (isUnit_qInt_of_norm_lt_one hq) f) (constantCoeff_qComp_qExp q f)

/-- **Gessel's $q$-exponential formula (`tprod` via `Ring.inverse`)**:
$e_q[f] = \prod_{j = 0}^{\infty} \mathrm{Ring.inverse}(1 - (1 - q) q^j X (D_q f)(q^j X))$. -/
theorem qComp_qExp_eq_tprod_ringInverse {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) (f : K⟦X⟧) :
    qComp q (qExp q) f = ∏' j : ℕ, Ring.inverse
      (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) (qDerivSeries q f)) :=
  (hasProd_ringInverse_qComp_qExp hq f).tprod_eq.symm

/-- **Gessel's $q$-exponential formula (field-inverse form)**:
$e_q[f] = \bigl(\prod_{j = 0}^{\infty} (1 - (1 - q) q^j X (D_q f)(q^j X))\bigr)^{-1}$. -/
theorem qComp_qExp_eq_inv_tprod {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) (f : K⟦X⟧) :
    qComp q (qExp q) f = (∏' j : ℕ,
      (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) (qDerivSeries q f)))⁻¹ := by
  simpa only [constantCoeff_qComp_qExp, map_one, one_mul] using
    eq_C_constantCoeff_mul_inv_tprod_of_qDerivSeries_eq hq
      (qDerivSeries_qComp_qExp (isUnit_qInt_of_norm_lt_one hq) f)

/-- Cancellation form of Gessel's $q$-exponential formula:
$e_q[f] \cdot \prod_{j = 0}^{\infty} (1 - (1 - q) q^j X (D_q f)(q^j X)) = 1$. -/
theorem qComp_qExp_mul_tprod_eq_one {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) (f : K⟦X⟧) :
    qComp q (qExp q) f * (∏' j : ℕ,
        (1 - C ((1 - q) * q ^ j) * X * PowerSeries.rescale (q ^ j) (qDerivSeries q f))) = 1 :=
  mul_tprod_qExpFactor_eq_one_of_qDerivSeries_eq hq
    (qDerivSeries_qComp_qExp (isUnit_qInt_of_norm_lt_one hq) f) (constantCoeff_qComp_qExp q f)

end InfiniteProductConvergence

/-! ### 5. Euler's $q$-Exponential Product, Concrete Witnesses, and Sharpness -/

section WitnessesAndSharpness

open scoped PowerSeries.WithPiTopology

/-- Specialization $e_q[X] = e_q(X)$ when all positive $q$-integers $[m]_q$ are units. -/
theorem qComp_qExp_X {R : Type*} [CommRing R] {q : R}
    (hq : ∀ m : ℕ, 1 ≤ m → IsUnit (qInt q m)) : qComp q (qExp q) X = qExp q :=
  qComp_X hq (qExp q)

/-- **Euler's $q$-exponential infinite product (`HasProd` reciprocal form)**:
$\prod_{j \ge 0} (1 - (1 - q) q^j X) = \mathrm{Ring.inverse}(e_q(X))$ for $\lVert q \rVert < 1$. -/
theorem hasProd_euler_qExp_inv {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ (1 : K⟦X⟧) - C ((1 - q) * q ^ j) * X) (Ring.inverse (qExp q)) := by
  simpa only [qDerivSeries_X, map_one, mul_one, qComp_qExp_X (isUnit_qInt_of_norm_lt_one hq)]
    using hasProd_qExpFactor_qComp_qExp hq (X : K⟦X⟧)

/-- **Euler's $q$-exponential infinite product (`HasProd` form)**:
$\prod_{j \ge 0} \mathrm{Ring.inverse}(1 - (1 - q) q^j X) = e_q(X)$ for $\lVert q \rVert < 1$. -/
theorem hasProd_ringInverse_euler_qExp {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ Ring.inverse ((1 : K⟦X⟧) - C ((1 - q) * q ^ j) * X)) (qExp q) := by
  simpa only [qDerivSeries_X, map_one, mul_one, qComp_qExp_X (isUnit_qInt_of_norm_lt_one hq)]
    using hasProd_ringInverse_qComp_qExp hq (X : K⟦X⟧)

/-- **Euler's $q$-exponential infinite product (`tprod` form)**:
$e_q(X) = \prod_{j = 0}^{\infty} \mathrm{Ring.inverse}(1 - (1 - q) q^j X)$. -/
theorem qExp_eq_tprod_ringInverse {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) :
    qExp q = ∏' j : ℕ, Ring.inverse ((1 : K⟦X⟧) - C ((1 - q) * q ^ j) * X) :=
  (hasProd_ringInverse_euler_qExp hq).tprod_eq.symm

/-- Cancellation form of Euler's $q$-exponential product:
$e_q(X) \cdot \prod_{j = 0}^{\infty} (1 - (1 - q) q^j X) = 1$ for $\lVert q \rVert < 1$. -/
theorem qExp_mul_tprod_eq_one {K : Type*} [NormedField K] [CompleteSpace K] {q : K}
    (hq : ‖q‖ < 1) :
    qExp q * (∏' j : ℕ, ((1 : K⟦X⟧) - C ((1 - q) * q ^ j) * X)) = 1 := by
  simpa only [qDerivSeries_X, map_one, mul_one, qComp_qExp_X (isUnit_qInt_of_norm_lt_one hq)]
    using qComp_qExp_mul_tprod_eq_one hq (X : K⟦X⟧)

/-- Concrete specialization at $q = 0$ over any commutative ring `R`: $e_0(X) (1 - X) = 1$. -/
theorem qExp_zero_mul_one_sub_X (R : Type*) [CommRing R] : qExp (0 : R) * (1 - X) = 1 := by
  have hfac : ∀ n : ℕ, qFactorial (0 : R) n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [qFactorial_succ, ih, qInt_succ', zero_mul, add_zero, mul_one]
  ext n; rw [mul_sub, mul_one, map_sub, coeff_qExp, hfac, Ring.inverse_one]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_mul_X, coeff_qExp, hfac, Ring.inverse_one, sub_self, coeff_one,
      ite_eq_right (Nat.succ_ne_zero m)]

/-- Concrete real witness at $q = 1 / 2$:
$e_{1/2}(X) = \prod_{j = 0}^{\infty} \mathrm{Ring.inverse}(1 - (1/2)^{j + 1} X)$. -/
theorem qExp_half_eq_tprod_ringInverse :
    qExp (1 / 2 : ℝ) =
      ∏' j : ℕ, Ring.inverse ((1 : ℝ⟦X⟧) - C ((1 / 2 : ℝ) ^ (j + 1)) * X) := by
  refine (qExp_eq_tprod_ringInverse (q := (1 / 2 : ℝ)) (by norm_num)).trans (tprod_congr fun j ↦ ?_)
  rw [show (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ (j + 1) by rw [pow_succ']; norm_num]

/-- Sharpness witness at $q = -1$: $[2]_{-1} = 0$ in $\mathbb{Z}$. -/
theorem qInt_neg_one_two : qInt (-1 : ℤ) 2 = 0 := by decide

/-- Sharpness witness at $q = -1$ in $\mathbb{R}$: $[2]_{-1}$ is not a unit, showing the
regularity hypothesis `∀ m ≥ 1, IsUnit (qInt q m)` and strict contraction `‖q‖ < 1` are sharp. -/
theorem not_isUnit_qInt_neg_one_two : ¬ IsUnit (qInt (-1 : ℝ) 2) := by
  have h : qInt (-1 : ℝ) 2 = 0 := by rw [qInt_succ, qInt_one_right]; norm_num
  rw [h]; exact not_isUnit_zero

/-- Sharpness witness for the $q$-exponential ODE at $q = -1$: because $[2]_{-1} = 0$ is not a
unit, $D_{-1}(e_{-1}(X)) \neq e_{-1}(X)$. -/
theorem qDerivSeries_neg_one_qExp_ne_qExp :
    qDerivSeries (-1 : ℝ) (qExp (-1 : ℝ)) ≠ qExp (-1 : ℝ) := by
  intro heq
  have h1 := congrArg (coeff 1) heq
  rw [coeff_qDerivSeries, coeff_qExp, coeff_qExp, qFactorial_one_right, Ring.inverse_one] at h1
  have h2 : qInt (-1 : ℝ) 2 = 0 := by rw [qInt_succ, qInt_one_right]; norm_num
  rw [h2, mul_zero] at h1; exact zero_ne_one h1

end WitnessesAndSharpness

end QAnalogue
