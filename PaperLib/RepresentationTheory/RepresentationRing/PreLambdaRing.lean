module

public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Pre-λ-Rings, Formal λ-Series, and Adams Operations

This module develops the universal formal-power-series calculus of pre-$\lambda$-rings and Adams
operations over arbitrary commutative rings:

1. **Pre-$\lambda$-rings and exponential $\lambda$-series**: `PreLambdaRing` equips a commutative
   ring $R$ with operations $\lambda^n : R \to R$ satisfying $\lambda^0(x) = 1$,
   $\lambda^1(x) = x$, and $\lambda^n(x + y) = \sum_{i + j = n} \lambda^i(x)\lambda^j(y)$. The
   total and signed generating series `lambdaSeries` ($\lambda_t(x)$) and `signedLambdaSeries`
   ($\tilde{\lambda}_t(x)$) have constant term $1$ and lift to explicit units `lambdaUnits` and
   `signedLambdaUnits` in $R[[t]]^\times$, defining the additive-to-multiplicative homomorphism
   `lambdaUnitsAddHom`.
2. **Adams power-sum series and Newton recurrence**: the logarithmic derivative
   $\Psi_t(x) = -t \bigl(\frac{d}{dt}\tilde{\lambda}_t(x)\bigr)\tilde{\lambda}_t(x)^{-1}$
   (`adamsSeries`) defines additive Adams operations $\psi^n : R \to R$ (`adamsOp`,
   `adamsAddHom`) via `PowerSeries.derivative.leibniz`, satisfying Newton's recurrence
   `sum_signed_lambda_mul_adamsOp`, explicit recurrences `adamsOp_succ_eq` and
   `adamsOp_eq_of_pos`, low-degree formulas ($\psi^1, \psi^2, \psi^3$), the line-element power
   formula `adamsOp_eq_pow_of_lambda_eq_zero`, and ring-homomorphism naturality
   `map_adamsOp_of_map_lambda`.
3. **Adams $\lambda$-rings and separation witness**: `IsAdamsLambdaRing` axiomatizes unitality,
   multiplicativity, and composition of $\psi^n$ ($n \ge 1$), packaging each $\psi^n$ into a ring
   endomorphism `adamsRingHom : R →+* R`, and `QuadLambdaInt` ($\lambda_t^{\mathrm{quad}}(m) =
   (1 + t + t^2)^m \in \mathbb{Z}[[t]]^\times$) separates `PreLambdaRing` from
   `IsAdamsLambdaRing` on a nontrivial commutative ring ($\psi^2(1) = -1 \ne 1$).

## Main declarations

- `PreLambdaRing`, `PreLambdaRing.lambdaSeries`, `PreLambdaRing.signedLambdaSeries`,
  `PreLambdaRing.lambdaUnits`, `PreLambdaRing.signedLambdaUnits`,
  `PreLambdaRing.lambdaUnitsAddHom`
- `PreLambdaRing.adamsSeries`, `PreLambdaRing.adamsOp`, `PreLambdaRing.adamsAddHom`,
  `PreLambdaRing.sum_signed_lambda_mul_adamsOp`, `PreLambdaRing.adamsOp_succ_eq`,
  `PreLambdaRing.adamsOp_eq_pow_of_lambda_eq_zero`, `PreLambdaRing.map_adamsOp_of_map_lambda`
- `IsAdamsLambdaRing`, `isAdamsLambdaRing_iff`, `PreLambdaRing.adamsRingHom`, `QuadLambdaInt`,
  `QuadLambdaInt.adamsOp_two_one`, `QuadLambdaInt.not_isAdamsLambdaRing`
-/

public section

/-! ### Pre-λ-Rings, Formal λ-Series, and Adams Operations -/

/-- A pre-$\lambda$-ring structure on a commutative ring $R$ consists of operations
$\lambda^n : R \to R$ ($n \in \mathbb{N}$) satisfying $\lambda^0(x) = 1$, $\lambda^1(x) = x$, and
$\lambda^n(x + y) = \sum_{i + j = n} \lambda^i(x)\lambda^j(y)$. -/
@[ext]
class PreLambdaRing (R : Type*) [CommRing R] where
  /-- The $n$-th $\lambda$-operation $\lambda^n : R \to R$. -/
  lambda : ℕ → R → R
  /-- Degree-zero normalization $\lambda^0(x) = 1$. -/
  lambda_zero : ∀ x : R, lambda 0 x = 1
  /-- Degree-one normalization $\lambda^1(x) = x$. -/
  lambda_one : ∀ x : R, lambda 1 x = x
  /-- Exponential Cauchy addition law
  $\lambda^n(x + y) = \sum_{i + j = n} \lambda^i(x)\lambda^j(y)$. -/
  lambda_add : ∀ (n : ℕ) (x y : R),
    lambda n (x + y) = ∑ p ∈ Finset.antidiagonal n, lambda p.1 x * lambda p.2 y

attribute [simp, grind =] PreLambdaRing.lambda_zero PreLambdaRing.lambda_one

namespace PreLambdaRing

section Calculus

variable {R : Type*} [CommRing R] [PreLambdaRing R]

/-- The total $\lambda$-series $\lambda_t(x) = \sum_{n = 0}^\infty \lambda^n(x) t^n \in R[[t]]$. -/
def lambdaSeries (x : R) : PowerSeries R := PowerSeries.mk fun n ↦ lambda n x

/-- Definitional unfolding of `PreLambdaRing.lambdaSeries`. -/
theorem lambdaSeries_def (x : R) : lambdaSeries x = PowerSeries.mk fun n ↦ lambda n x := (rfl)

/-- The $n$-th coefficient of $\lambda_t(x)$ is $\lambda^n(x)$. -/
@[simp, grind =]
theorem coeff_lambdaSeries (n : ℕ) (x : R) :
    PowerSeries.coeff n (lambdaSeries x) = lambda n x := PowerSeries.coeff_mk n _

/-- Constant term of $\lambda_t(x)$ is $1$. -/
@[simp, grind =]
theorem constantCoeff_lambdaSeries (x : R) : PowerSeries.constantCoeff (lambdaSeries x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lambdaSeries, lambda_zero]

/-- Exponential series law $\lambda_t(x + y) = \lambda_t(x)\lambda_t(y)$ in $R[[t]]$. -/
@[simp, grind =]
theorem lambdaSeries_add (x y : R) : lambdaSeries (x + y) = lambdaSeries x * lambdaSeries y := by
  ext n; simp [PowerSeries.coeff_mul, lambda_add]

/-- Every total $\lambda$-series $\lambda_t(x)$ has constant term $1$ and is a unit in $R[[t]]$. -/
theorem isUnit_lambdaSeries (x : R) : IsUnit (lambdaSeries x) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Normalization $\lambda_t(0) = 1$ in $R[[t]]$. -/
@[simp, grind =]
theorem lambdaSeries_zero : lambdaSeries (0 : R) = 1 := by
  refine (isUnit_lambdaSeries (0 : R)).mul_right_inj.mp ?_
  rw [← lambdaSeries_add, zero_add, mul_one]

/-- Vanishing $\lambda^n(0) = 0$ for every integer $n \ge 1$. -/
@[simp, grind =]
theorem lambda_zero_right {n : ℕ} (hn : 1 ≤ n) : lambda n (0 : R) = 0 := by
  rw [← coeff_lambdaSeries, lambdaSeries_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]

/-- The signed $\lambda$-series
$\tilde{\lambda}_t(x) = \sum_{n = 0}^\infty (-1)^n \lambda^n(x) t^n \in R[[t]]$. -/
def signedLambdaSeries (x : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n * lambda n x

/-- Definitional unfolding of `PreLambdaRing.signedLambdaSeries`. -/
theorem signedLambdaSeries_def (x : R) :
    signedLambdaSeries x = PowerSeries.mk fun n ↦ (-1 : R) ^ n * lambda n x := (rfl)

/-- The $n$-th coefficient of $\tilde{\lambda}_t(x)$ is $(-1)^n \lambda^n(x)$. -/
@[simp, grind =]
theorem coeff_signedLambdaSeries (n : ℕ) (x : R) :
    PowerSeries.coeff n (signedLambdaSeries x) = (-1 : R) ^ n * lambda n x :=
  PowerSeries.coeff_mk n _

/-- Constant term of $\tilde{\lambda}_t(x)$ is $1$. -/
@[simp, grind =]
theorem constantCoeff_signedLambdaSeries (x : R) :
    PowerSeries.constantCoeff (signedLambdaSeries x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_signedLambdaSeries, pow_zero,
    lambda_zero, mul_one]

/-- Exponential series law $\tilde{\lambda}_t(x + y) = \tilde{\lambda}_t(x)\tilde{\lambda}_t(y)$
in $R[[t]]$. -/
@[simp, grind =]
theorem signedLambdaSeries_add (x y : R) :
    signedLambdaSeries (x + y) = signedLambdaSeries x * signedLambdaSeries y := by
  ext n
  rw [coeff_signedLambdaSeries, PowerSeries.coeff_mul, lambda_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [coeff_signedLambdaSeries, coeff_signedLambdaSeries, ← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

/-- Every signed $\lambda$-series $\tilde{\lambda}_t(x)$ is a unit in $R[[t]]$. -/
theorem isUnit_signedLambdaSeries (x : R) : IsUnit (signedLambdaSeries x) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Normalization $\tilde{\lambda}_t(0) = 1$ in $R[[t]]$. -/
@[simp, grind =]
theorem signedLambdaSeries_zero : signedLambdaSeries (0 : R) = 1 := by
  refine (isUnit_signedLambdaSeries (0 : R)).mul_right_inj.mp ?_
  rw [← signedLambdaSeries_add, zero_add, mul_one]

/-- The total $\lambda$-series $\lambda_t(x)$ bundled as an explicit unit in $R[[t]]^\times$. -/
noncomputable def lambdaUnits (x : R) : (PowerSeries R)ˣ where
  val := lambdaSeries x
  inv := lambdaSeries (-x)
  val_inv := by rw [← lambdaSeries_add, add_neg_cancel, lambdaSeries_zero]
  inv_val := by rw [← lambdaSeries_add, neg_add_cancel, lambdaSeries_zero]

/-- Underlying power series of `PreLambdaRing.lambdaUnits x` is `lambdaSeries x`. -/
@[simp, grind =]
theorem val_lambdaUnits (x : R) : (lambdaUnits x : PowerSeries R) = lambdaSeries x := (rfl)

/-- Unit normalization `lambdaUnits 0 = 1`. -/
@[simp, grind =]
theorem lambdaUnits_zero : lambdaUnits (0 : R) = 1 := Units.ext lambdaSeries_zero

/-- Multiplicative addition law `lambdaUnits (x + y) = lambdaUnits x * lambdaUnits y`. -/
@[simp, grind =]
theorem lambdaUnits_add (x y : R) : lambdaUnits (x + y) = lambdaUnits x * lambdaUnits y :=
  Units.ext (lambdaSeries_add x y)

/-- Inversion law `lambdaUnits (-x) = (lambdaUnits x)⁻¹`. -/
@[simp, grind =]
theorem lambdaUnits_neg (x : R) : lambdaUnits (-x) = (lambdaUnits x)⁻¹ := Units.ext rfl

/-- Inversion formula $\lambda_t(-x) = \lambda_t(x)^{-1}$ in $R[[t]]$. -/
theorem lambdaSeries_neg (x : R) : lambdaSeries (-x) = Units.val (lambdaUnits x)⁻¹ := (rfl)

variable (R) in
/-- The exponential homomorphism $(R, +) \to R[[t]]^\times$ sending $x \mapsto \lambda_t(x)$. -/
noncomputable def lambdaUnitsAddHom : R →+ Additive (PowerSeries R)ˣ where
  toFun x := Additive.ofMul (lambdaUnits x)
  map_zero' := by simp [← ofMul_one]
  map_add' x y := by simp [← ofMul_mul]

/-- Evaluation of `PreLambdaRing.lambdaUnitsAddHom R` at `x`. -/
@[simp, grind =]
theorem lambdaUnitsAddHom_apply (x : R) :
    lambdaUnitsAddHom R x = Additive.ofMul (lambdaUnits x) := (rfl)

/-- The signed $\lambda$-series $\tilde{\lambda}_t(x)$ bundled as an explicit unit in
$R[[t]]^\times$. -/
noncomputable def signedLambdaUnits (x : R) : (PowerSeries R)ˣ where
  val := signedLambdaSeries x
  inv := signedLambdaSeries (-x)
  val_inv := by rw [← signedLambdaSeries_add, add_neg_cancel, signedLambdaSeries_zero]
  inv_val := by rw [← signedLambdaSeries_add, neg_add_cancel, signedLambdaSeries_zero]

/-- Underlying power series of `PreLambdaRing.signedLambdaUnits x` is `signedLambdaSeries x`. -/
@[simp, grind =]
theorem val_signedLambdaUnits (x : R) :
    (signedLambdaUnits x : PowerSeries R) = signedLambdaSeries x := (rfl)

/-- Unit normalization `signedLambdaUnits 0 = 1`. -/
@[simp, grind =]
theorem signedLambdaUnits_zero : signedLambdaUnits (0 : R) = 1 := Units.ext signedLambdaSeries_zero

/-- Multiplicative addition law `signedLambdaUnits (x + y) = signedLambdaUnits x *
signedLambdaUnits y`. -/
@[simp, grind =]
theorem signedLambdaUnits_add (x y : R) :
    signedLambdaUnits (x + y) = signedLambdaUnits x * signedLambdaUnits y :=
  Units.ext (signedLambdaSeries_add x y)

/-- Inversion law `signedLambdaUnits (-x) = (signedLambdaUnits x)⁻¹`. -/
@[simp, grind =]
theorem signedLambdaUnits_neg (x : R) :
    signedLambdaUnits (-x) = (signedLambdaUnits x)⁻¹ := Units.ext rfl

/-- Inversion formula $\tilde{\lambda}_t(-x) = \tilde{\lambda}_t(x)^{-1}$ in $R[[t]]$. -/
theorem signedLambdaSeries_neg (x : R) :
    signedLambdaSeries (-x) = Units.val (signedLambdaUnits x)⁻¹ := (rfl)

/-- The Adams power-sum generating series
$\Psi_t(x) = -t \bigl(\frac{d}{dt}\tilde{\lambda}_t(x)\bigr)\tilde{\lambda}_t(x)^{-1}$. -/
noncomputable def adamsSeries (x : R) : PowerSeries R :=
  -PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) *
    Units.val (signedLambdaUnits x)⁻¹

/-- Definitional unfolding of `PreLambdaRing.adamsSeries`. -/
theorem adamsSeries_def (x : R) :
    adamsSeries x = -PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) *
      Units.val (signedLambdaUnits x)⁻¹ := (rfl)

/-- Logarithmic-derivative identity
$\tilde{\lambda}_t(x)\Psi_t(x) = -t \frac{d}{dt}\tilde{\lambda}_t(x)$ in $R[[t]]$. -/
theorem signedLambdaSeries_mul_adamsSeries (x : R) :
    signedLambdaSeries x * adamsSeries x =
      -PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) := by
  have hinv : signedLambdaSeries x * Units.val (signedLambdaUnits x)⁻¹ = 1 :=
    (signedLambdaUnits x).val_inv
  calc
    signedLambdaSeries x * adamsSeries x
        = -PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) *
            (signedLambdaSeries x * Units.val (signedLambdaUnits x)⁻¹) := by
          rw [adamsSeries_def]; ring
    _ = -PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) := by rw [hinv, mul_one]

/-- Additivity $\Psi_t(x + y) = \Psi_t(x) + \Psi_t(y)$ via `PowerSeries.derivative.leibniz`. -/
@[simp, grind =]
theorem adamsSeries_add (x y : R) : adamsSeries (x + y) = adamsSeries x + adamsSeries y := by
  have hx : signedLambdaSeries x * Units.val (signedLambdaUnits x)⁻¹ = 1 :=
    (signedLambdaUnits x).val_inv
  have hy : signedLambdaSeries y * Units.val (signedLambdaUnits y)⁻¹ = 1 :=
    (signedLambdaUnits y).val_inv
  rw [adamsSeries_def, adamsSeries_def, adamsSeries_def, signedLambdaSeries_add,
    signedLambdaUnits_add, mul_inv_rev, Units.val_mul, PowerSeries.derivative.leibniz,
    smul_eq_mul, smul_eq_mul]
  linear_combination
    (-PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) *
      Units.val (signedLambdaUnits x)⁻¹) * hy +
    (-PowerSeries.X * PowerSeries.derivative (signedLambdaSeries y) *
      Units.val (signedLambdaUnits y)⁻¹) * hx

/-- Vanishing $\Psi_t(0) = 0$ in $R[[t]]$. -/
@[simp, grind =]
theorem adamsSeries_zero : adamsSeries (0 : R) = 0 := by
  have h := adamsSeries_add (0 : R) 0; rw [zero_add] at h; exact add_eq_left.mp h.symm

/-- Negation law $\Psi_t(-x) = -\Psi_t(x)$ in $R[[t]]$. -/
@[simp, grind =]
theorem adamsSeries_neg (x : R) : adamsSeries (-x) = -adamsSeries x :=
  eq_neg_of_add_eq_zero_left (by rw [← adamsSeries_add, neg_add_cancel, adamsSeries_zero])

/-- The $n$-th Adams operation $\psi^n(x) = [t^n]\Psi_t(x)$ on a pre-$\lambda$-ring $R$. -/
noncomputable def adamsOp (n : ℕ) (x : R) : R := PowerSeries.coeff n (adamsSeries x)

/-- Definitional unfolding of `PreLambdaRing.adamsOp`. -/
theorem adamsOp_def (n : ℕ) (x : R) : adamsOp n x = PowerSeries.coeff n (adamsSeries x) := (rfl)

/-- The $n$-th coefficient of $\Psi_t(x)$ is $\psi^n(x)$. -/
@[simp, grind =]
theorem coeff_adamsSeries (n : ℕ) (x : R) : PowerSeries.coeff n (adamsSeries x) = adamsOp n x :=
  (rfl)

/-- Degree-zero vanishing $\psi^0(x) = 0$ for every $x \in R$. -/
@[simp, grind =]
theorem adamsOp_zero (x : R) : adamsOp 0 x = 0 := by
  have h : adamsSeries x = PowerSeries.X *
      (-PowerSeries.derivative (signedLambdaSeries x) * Units.val (signedLambdaUnits x)⁻¹) := by
    rw [adamsSeries_def]; ring
  rw [adamsOp_def, h, PowerSeries.coeff_zero_X_mul]

/-- The $n$-th Adams operation $\psi^n : R \to+ R$ bundled as an additive group homomorphism. -/
noncomputable def adamsAddHom (n : ℕ) : R →+ R where
  toFun := adamsOp n
  map_zero' := by rw [adamsOp_def, adamsSeries_zero, map_zero]
  map_add' x y := by
    rw [adamsOp_def, adamsSeries_add, map_add, coeff_adamsSeries, coeff_adamsSeries]

/-- Coercion of `PreLambdaRing.adamsAddHom n` as a function equals `adamsOp n`. -/
theorem adamsAddHom_def (n : ℕ) : (adamsAddHom n : R → R) = adamsOp n := (rfl)

/-- Evaluation of `PreLambdaRing.adamsAddHom n` at `x`. -/
@[simp, grind =]
theorem adamsAddHom_apply (n : ℕ) (x : R) : adamsAddHom n x = adamsOp n x := (rfl)

/-- Additivity $\psi^n(x + y) = \psi^n(x) + \psi^n(y)$ of Adams operations. -/
@[simp, grind =]
theorem adamsOp_add (n : ℕ) (x y : R) : adamsOp n (x + y) = adamsOp n x + adamsOp n y :=
  (adamsAddHom n).map_add x y

/-- Vanishing $\psi^n(0) = 0$ at $0 \in R$. -/
@[simp, grind =]
theorem adamsOp_zero_right (n : ℕ) : adamsOp n (0 : R) = 0 := (adamsAddHom n).map_zero

/-- Negation law $\psi^n(-x) = -\psi^n(x)$ for Adams operations. -/
@[simp, grind =]
theorem adamsOp_neg (n : ℕ) (x : R) : adamsOp n (-x) = -adamsOp n x := (adamsAddHom n).map_neg x

/-- Subtraction law $\psi^n(x - y) = \psi^n(x) - \psi^n(y)$ for Adams operations. -/
theorem adamsOp_sub (n : ℕ) (x y : R) : adamsOp n (x - y) = adamsOp n x - adamsOp n y :=
  (adamsAddHom n).map_sub x y

/-- Finite-sum additivity of Adams operations. -/
theorem adamsOp_sum {ι : Type*} (s : Finset ι) (f : ι → R) (n : ℕ) :
    adamsOp n (∑ i ∈ s, f i) = ∑ i ∈ s, adamsOp n (f i) :=
  map_sum (adamsAddHom n) f s

/-- Newton recurrence for Adams operations: for $r \ge 1$ and $c_k(x) = (-1)^k \lambda^k(x)$,
$\sum_{j = 0}^{r - 1} c_{r - 1 - j}(x) \psi^{j + 1}(x) = -r c_r(x)$. -/
theorem sum_signed_lambda_mul_adamsOp {r : ℕ} (hr : 1 ≤ r) (x : R) :
    ∑ j ∈ Finset.range r, ((-1 : R) ^ (r - 1 - j) * lambda (r - 1 - j) x) * adamsOp (j + 1) x =
      -(r : R) * ((-1 : R) ^ r * lambda r x) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hmul := congrArg (PowerSeries.coeff (m + 1)) (signedLambdaSeries_mul_adamsSeries x)
  have hrhs : PowerSeries.coeff (m + 1)
      (-PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x)) =
      -((m + 1 : ℕ) : R) * ((-1 : R) ^ (m + 1) * lambda (m + 1) x) := by
    have hX : -PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) =
        -(PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x)) := by ring
    rw [hX, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      coeff_signedLambdaSeries, Nat.cast_add, Nat.cast_one]
    ring
  rw [hrhs, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap] at hmul
  dsimp only [Prod.swap] at hmul
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff l (signedLambdaSeries x) * PowerSeries.coeff k (adamsSeries x))
      (m + 1),
    Finset.sum_range_succ'] at hmul
  simpa [coeff_signedLambdaSeries, Nat.succ_sub_succ_eq_sub] using hmul

/-- Explicit recursive formula isolating $\psi^{m + 1}(x)$ from $\lambda^1(x), \dots,
\lambda^{m + 1}(x)$ and $\psi^1(x), \dots, \psi^m(x)$. -/
theorem adamsOp_succ_eq (m : ℕ) (x : R) :
    adamsOp (m + 1) x = (-1 : R) ^ m * ((m + 1 : ℕ) : R) * lambda (m + 1) x -
      ∑ j ∈ Finset.range m, (-1 : R) ^ (m - j) * lambda (m - j) x * adamsOp (j + 1) x := by
  have h := sum_signed_lambda_mul_adamsOp (r := m + 1) (by omega) x
  simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, lambda_zero,
    one_mul] at h
  have hsign : -((m + 1 : ℕ) : R) * ((-1 : R) ^ (m + 1) * lambda (m + 1) x) =
      (-1 : R) ^ m * ((m + 1 : ℕ) : R) * lambda (m + 1) x := by rw [pow_succ]; ring
  rw [hsign] at h; linear_combination h

/-- Explicit Newton recurrence indexed by $1 \le i \le r - 1$ for $r \ge 1$. -/
theorem adamsOp_eq_of_pos {r : ℕ} (hr : 1 ≤ r) (x : R) :
    adamsOp r x = (-1 : R) ^ (r - 1) * (r : R) * lambda r x -
      ∑ i ∈ Finset.Ico 1 r, (-1 : R) ^ i * lambda i x * adamsOp (r - i) x := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [adamsOp_succ_eq, Nat.add_sub_cancel]; congr 1
  refine Finset.sum_bij (fun j _ ↦ m - j)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega,
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun i hi ↦ ⟨m - i, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
      by have := Finset.mem_Ico.mp hi; omega⟩)
    (fun j hj ↦ by
      have := Finset.mem_range.mp hj; rw [show m + 1 - (m - j) = j + 1 by omega])

/-- First Adams operation formula $\psi^1(x) = x$. -/
@[simp, grind =]
theorem adamsOp_one (x : R) : adamsOp 1 x = x := by simpa using adamsOp_succ_eq 0 x

/-- Second Adams operation formula $\psi^2(x) = x^2 - 2\lambda^2(x)$. -/
theorem adamsOp_two (x : R) : adamsOp 2 x = x ^ 2 - 2 * lambda 2 x := by
  rw [adamsOp_succ_eq 1 x]
  simp only [Finset.sum_range_one, Nat.sub_zero, pow_one, lambda_one, zero_add, adamsOp_one]; ring

/-- Third Adams operation formula $\psi^3(x) = x^3 - 3 x \lambda^2(x) + 3 \lambda^3(x)$. -/
theorem adamsOp_three (x : R) :
    adamsOp 3 x = x ^ 3 - 3 * x * lambda 2 x + 3 * lambda 3 x := by
  rw [adamsOp_succ_eq 2 x, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, zero_add, adamsOp_one, Nat.reduceSub, pow_one, lambda_one]
  rw [adamsOp_two]; ring

/-- Line-element formula: if $\lambda^k(x) = 0$ for every $k \ge 2$, then $\psi^n(x) = x^n$ for
every $n \ge 1$. -/
theorem adamsOp_eq_pow_of_lambda_eq_zero {x : R} (hx : ∀ k, 2 ≤ k → lambda k x = 0)
    {n : ℕ} (hn : 1 ≤ n) : adamsOp n x = x ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [adamsOp_succ_eq (m + 1) x, hx (m + 2) (by omega), mul_zero, zero_sub,
      Finset.sum_range_succ]
    have hvanish : ∑ j ∈ Finset.range m,
        (-1 : R) ^ (m + 1 - j) * lambda (m + 1 - j) x * adamsOp (j + 1) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hx (m + 1 - j) (by have := Finset.mem_range.mp hj; omega), mul_zero, zero_mul]
    rw [hvanish, zero_add, show m + 1 - m = 1 by omega, pow_one, lambda_one, ih (by omega),
      pow_succ']; ring

/-- Any ring homomorphism between pre-$\lambda$-rings that commutes with all $\lambda^n$ also
commutes with all Adams operations $\psi^n$. -/
theorem map_adamsOp_of_map_lambda {S : Type*} [CommRing S] [PreLambdaRing S] (f : R →+* S)
    (hf : ∀ (n : ℕ) (x : R), f (lambda n x) = lambda n (f x)) (n : ℕ) (x : R) :
    f (adamsOp n x) = adamsOp n (f x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [adamsOp_succ_eq, adamsOp_succ_eq, map_sub, map_sum]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hf]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [ih (j + 1) (by have := Finset.mem_range.mp hj; omega)]

end Calculus

end PreLambdaRing

/-- A pre-$\lambda$-ring $R$ is an Adams $\lambda$-ring if $\psi^n(1) = 1$,
$\psi^n(x y) = \psi^n(x)\psi^n(y)$, and $\psi^m(\psi^n(x)) = \psi^{m n}(x)$ for all $m, n \ge 1$. -/
class IsAdamsLambdaRing (R : Type*) [CommRing R] [PreLambdaRing R] : Prop where
  /-- Unitality $\psi^n(1) = 1$ for every $n \ge 1$. -/
  adamsOp_one_right : ∀ {n : ℕ}, 1 ≤ n → PreLambdaRing.adamsOp n (1 : R) = 1
  /-- Multiplicativity $\psi^n(x y) = \psi^n(x)\psi^n(y)$ for every $n \ge 1$. -/
  adamsOp_mul : ∀ {n : ℕ}, 1 ≤ n → ∀ x y : R,
    PreLambdaRing.adamsOp n (x * y) = PreLambdaRing.adamsOp n x * PreLambdaRing.adamsOp n y
  /-- Composition law $\psi^m(\psi^n(x)) = \psi^{m n}(x)$ for all $m, n \ge 1$. -/
  adamsOp_comp : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ x : R,
    PreLambdaRing.adamsOp m (PreLambdaRing.adamsOp n x) = PreLambdaRing.adamsOp (m * n) x

/-- Characterization of `IsAdamsLambdaRing R` by unitality, multiplicativity, and composition of
positive-index Adams operations. -/
theorem isAdamsLambdaRing_iff (R : Type*) [CommRing R] [PreLambdaRing R] :
    IsAdamsLambdaRing R ↔
      (∀ {n : ℕ}, 1 ≤ n → PreLambdaRing.adamsOp n (1 : R) = 1) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ x y : R,
        PreLambdaRing.adamsOp n (x * y) = PreLambdaRing.adamsOp n x * PreLambdaRing.adamsOp n y) ∧
      (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ x : R,
        PreLambdaRing.adamsOp m (PreLambdaRing.adamsOp n x) = PreLambdaRing.adamsOp (m * n) x) :=
  ⟨fun h ↦ ⟨h.adamsOp_one_right, h.adamsOp_mul, h.adamsOp_comp⟩,
    fun ⟨h1, hmul, hcomp⟩ ↦ ⟨h1, hmul, hcomp⟩⟩

namespace PreLambdaRing

section AdamsLambdaRing

variable {R : Type*} [CommRing R] [PreLambdaRing R] [IsAdamsLambdaRing R]

/-- Unitality $\psi^n(1) = 1$ in an Adams $\lambda$-ring for $n \ge 1$. -/
@[simp, grind =]
theorem adamsOp_one_right {n : ℕ} (hn : 1 ≤ n) : adamsOp n (1 : R) = 1 :=
  IsAdamsLambdaRing.adamsOp_one_right hn

/-- Multiplicativity $\psi^n(x y) = \psi^n(x)\psi^n(y)$ in an Adams $\lambda$-ring for $n \ge 1$.
-/
@[simp, grind =]
theorem adamsOp_mul {n : ℕ} (hn : 1 ≤ n) (x y : R) :
    adamsOp n (x * y) = adamsOp n x * adamsOp n y := IsAdamsLambdaRing.adamsOp_mul hn x y

/-- Composition law $\psi^m(\psi^n(x)) = \psi^{m n}(x)$ in an Adams $\lambda$-ring for
$m, n \ge 1$. -/
@[simp, grind =]
theorem adamsOp_comp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (x : R) :
    adamsOp m (adamsOp n x) = adamsOp (m * n) x := IsAdamsLambdaRing.adamsOp_comp hm hn x

/-- In an Adams $\lambda$-ring, each $\psi^n$ ($n \ge 1$) is a ring endomorphism $R \to+* R$. -/
noncomputable def adamsRingHom {n : ℕ} (hn : 1 ≤ n) : R →+* R where
  toFun := adamsOp n
  map_one' := adamsOp_one_right hn
  map_mul' := adamsOp_mul hn
  map_zero' := adamsOp_zero_right n
  map_add' := adamsOp_add n

/-- Coercion of `PreLambdaRing.adamsRingHom hn` as a function equals `adamsOp n`. -/
theorem adamsRingHom_def {n : ℕ} (hn : 1 ≤ n) : (adamsRingHom hn : R → R) = adamsOp n := (rfl)

/-- Evaluation of `PreLambdaRing.adamsRingHom hn` at `x`. -/
@[simp, grind =]
theorem adamsRingHom_apply {n : ℕ} (hn : 1 ≤ n) (x : R) : adamsRingHom hn x = adamsOp n x := (rfl)

/-- Power law $\psi^n(x^k) = \psi^n(x)^k$ in an Adams $\lambda$-ring for $n \ge 1$. -/
@[simp, grind =]
theorem adamsOp_pow {n : ℕ} (hn : 1 ≤ n) (x : R) (k : ℕ) :
    adamsOp n (x ^ k) = adamsOp n x ^ k := (adamsRingHom hn).map_pow x k

/-- Identity law `adamsRingHom le_rfl = RingHom.id R`. -/
@[simp, grind =]
theorem adamsRingHom_one : adamsRingHom (R := R) le_rfl = RingHom.id R := by ext x; simp

/-- Composition of bundled Adams ring endomorphisms multiplies indices. -/
theorem adamsRingHom_comp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (adamsRingHom (R := R) hm).comp (adamsRingHom hn) = adamsRingHom (Nat.mul_pos hm hn) := by
  ext x; simp [adamsOp_comp hm hn]

end AdamsLambdaRing

end PreLambdaRing

/-! ### Separating Witness: `QuadLambdaInt` -/

/-- Type copy of $\mathbb{Z}$ equipped with $\lambda_t^{\mathrm{quad}}(m) = (1 + t + t^2)^m$,
separating `PreLambdaRing` from `IsAdamsLambdaRing`. -/
@[expose] def QuadLambdaInt : Type := ℤ

namespace QuadLambdaInt

/-- Canonical ring structure on `QuadLambdaInt` transported from $\mathbb{Z}$. -/
instance instCommRing : CommRing QuadLambdaInt := inferInstanceAs (CommRing ℤ)

/-- `QuadLambdaInt` is a nontrivial commutative ring. -/
instance instNontrivial : Nontrivial QuadLambdaInt := inferInstanceAs (Nontrivial ℤ)

/-- Canonical ring isomorphism identifying `QuadLambdaInt` with $\mathbb{Z}$. -/
@[expose] def toInt : QuadLambdaInt ≃+* ℤ := RingEquiv.refl ℤ

/-- Reverse ring isomorphism `toInt.symm` sends `m : ℤ` to `(m : QuadLambdaInt)`. -/
theorem toInt_symm_apply_intCast (m : ℤ) : toInt.symm m = (m : QuadLambdaInt) := (rfl)

/-- Forward ring isomorphism `toInt` sends `(m : QuadLambdaInt)` to `m : ℤ`. -/
@[simp, grind =]
theorem toInt_intCast (m : ℤ) : toInt (m : QuadLambdaInt) = m := (rfl)

/-- Generating quadratic polynomial $1 + t + t^2$ in $\mathbb{Z}[[t]]$. -/
noncomputable def quadSeries : PowerSeries ℤ := 1 + PowerSeries.X + PowerSeries.X ^ 2

private lemma constantCoeff_quadSeries : PowerSeries.constantCoeff quadSeries = 1 := by
  simp [quadSeries]

/-- The quadratic series $1 + t + t^2$ bundled as a unit of $\mathbb{Z}[[t]]^\times$. -/
noncomputable def quadUnit : (PowerSeries ℤ)ˣ where
  val := quadSeries
  inv := PowerSeries.invOfUnit quadSeries 1
  val_inv := PowerSeries.mul_invOfUnit quadSeries 1 constantCoeff_quadSeries
  inv_val := PowerSeries.invOfUnit_mul quadSeries 1 constantCoeff_quadSeries

private lemma constantCoeff_quadUnit_zpow (m : ℤ) :
    PowerSeries.constantCoeff ((quadUnit ^ m : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  let φ : (PowerSeries ℤ)ˣ →* ℤˣ := Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom
  have h1 : φ quadUnit = 1 := Units.ext constantCoeff_quadSeries
  have hm : φ (quadUnit ^ m) = 1 := by rw [map_zpow, h1, one_zpow]
  exact congrArg Units.val hm

private lemma coeff_one_mul_of_constantCoeff_eq_one {f g : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff 1 (f * g) = PowerSeries.coeff 1 f + PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, add_comm]

private lemma coeff_one_quadUnit_npow (n : ℕ) :
    PowerSeries.coeff 1 ((quadUnit ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow :
        PowerSeries.constantCoeff ((quadUnit ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
      rw [← zpow_natCast]; exact constantCoeff_quadUnit_zpow n
    have hval : (quadUnit : PowerSeries ℤ) = quadSeries := rfl
    rw [pow_succ, Units.val_mul, hval,
      coeff_one_mul_of_constantCoeff_eq_one hpow constantCoeff_quadSeries, ih]
    have hq1 : PowerSeries.coeff 1 quadSeries = 1 := by simp [quadSeries, PowerSeries.coeff_X_pow]
    rw [hq1, Nat.cast_add, Nat.cast_one]

private lemma coeff_one_quadUnit_zpow (m : ℤ) :
    PowerSeries.coeff 1 ((quadUnit ^ m : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = m := by
  cases m with
  | ofNat n => simpa using coeff_one_quadUnit_npow n
  | negSucc n =>
    have hpow : PowerSeries.constantCoeff
        ((quadUnit ^ (n + 1 : ℕ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
      rw [← zpow_natCast]; exact constantCoeff_quadUnit_zpow (n + 1 : ℕ)
    have hmul : ((quadUnit ^ (n + 1 : ℕ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        ((quadUnit ^ Int.negSucc n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
      rw [← Units.val_mul, ← zpow_natCast, ← zpow_add,
        show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Units.val_one]
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [coeff_one_mul_of_constantCoeff_eq_one hpow (constantCoeff_quadUnit_zpow (Int.negSucc n)),
      coeff_one_quadUnit_npow, PowerSeries.coeff_one, ite_eq_right (by omega)] at hc
    omega

/-- Pre-$\lambda$-ring structure on `QuadLambdaInt` with $\lambda_t^{\mathrm{quad}}(m) =
(1 + t + t^2)^m$. -/
noncomputable instance instPreLambdaRing : PreLambdaRing QuadLambdaInt where
  lambda n x := toInt.symm
    (PowerSeries.coeff n ((quadUnit ^ toInt x : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
  lambda_zero x := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_quadUnit_zpow]
    exact map_one toInt.symm
  lambda_one x := by rw [coeff_one_quadUnit_zpow, RingEquiv.symm_apply_apply]
  lambda_add n x y := by
    rw [map_add, zpow_add, Units.val_mul, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ map_mul toInt.symm _ _

/-- On `QuadLambdaInt`, $\psi^2(1) = 1^2 - 2\lambda^2(1) = -1$. -/
theorem adamsOp_two_one : PreLambdaRing.adamsOp 2 (1 : QuadLambdaInt) = -1 := by
  have hl2 : PreLambdaRing.lambda 2 (1 : QuadLambdaInt) = 1 := by
    change toInt.symm (PowerSeries.coeff 2
      ((quadUnit ^ toInt 1 : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = 1
    rw [map_one, zpow_one]
    have hq2 : PowerSeries.coeff 2 quadSeries = 1 := by
      simp [quadSeries, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    exact (congrArg toInt.symm hq2).trans (map_one toInt.symm)
  rw [PreLambdaRing.adamsOp_two, hl2]; ring

/-- `QuadLambdaInt` is not an Adams $\lambda$-ring because $\psi^2(1) = -1 \neq 1$. -/
theorem not_isAdamsLambdaRing : ¬ IsAdamsLambdaRing QuadLambdaInt := by
  intro h
  have h1 : PreLambdaRing.adamsOp 2 (1 : QuadLambdaInt) = 1 :=
    @IsAdamsLambdaRing.adamsOp_one_right _ _ _ h 2 (by omega)
  rw [adamsOp_two_one] at h1
  have hint : (-1 : ℤ) = 1 := by simpa using congrArg toInt h1
  omega

end QuadLambdaInt
