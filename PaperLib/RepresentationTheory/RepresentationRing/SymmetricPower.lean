module

public import PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Symmetric-Power Operations, Exponential Adams Series, and Schur Projectors

Building on `PaperLib.RepresentationTheory.RepresentationRing.PreLambdaRing` and symmetric-group
character orthogonality, this module develops:

1. **Symmetric-power operations**: over a commutative pre-$\lambda$-ring $R$,
   $S^n(x) = (-1)^n \lambda^n(-x)$ (`PreLambdaRing.symOp`) assemble into
   $\sigma_t(x) = \tilde{\lambda}_t(-x) = \tilde{\lambda}_t(x)^{-1}$ (`PreLambdaRing.symSeries`,
   `PreLambdaRing.symUnits`), satisfying $\sigma_t(x + y) = \sigma_t(x)\sigma_t(y)$,
   $\sigma_t(x)\tilde{\lambda}_t(x) = 1$, $t \frac{d}{dt}\sigma_t(x) = \sigma_t(x)\Psi_t(x)$,
   Newton's recurrence for $S^n$, low-degree formulas, and ring-homomorphism naturality.
2. **Exponential Adams identity**: over a $\mathbb{Q}$-algebra pre-$\lambda$-ring $R$,
   $L_t(x) = \sum_{n = 1}^\infty \frac{1}{n}\psi^n(x) t^n$ (`PreLambdaRing.adamsLogSeries`)
   satisfies $t \frac{d}{dt} L_t(x) = \Psi_t(x)$ (`PreLambdaRing.derivative_adamsLogSeries`) and
   $\sigma_t(x) = \exp(L_t(x))$ (`PreLambdaRing.symSeries_eq_subst_exp`).
3. **Cycle-product Adams operations and Schur projectors**: for $\sigma \in S_n$,
   $\psi_\sigma(x) = \prod_{k \in \mathrm{parts}(\sigma)} \psi^k(x)$
   (`PreLambdaRing.adamsCycleProd`) is a class function with $\psi_1(x) = x^n$ and
   $\psi_\sigma(x) = \psi^n(x)$ on $n$-cycles ($n \ge 1$). Over a $\mathbb{Q}$-algebra,
   $S^\alpha(x) = \frac{1}{n!} \sum_{\sigma \in S_n} \chi^\alpha(\sigma) \psi_\sigma(x)$
   (`PreLambdaRing.schurProjector`) satisfies and is uniquely characterized by
   $\sum_{\alpha \vdash n} \chi^\alpha(\sigma) S^\alpha(x) = \psi_\sigma(x)$, evaluating at
   $n = 0, 1, 2$ to $1$, $x$, $S^2(x)$, and $\lambda^2(x)$.
4. **Concrete examples**: `QuadLambdaInt` shows $S^2 \neq \lambda^2$ in general, and
   `PreLambdaRing.BinomialRat` supplies a $\mathbb{Q}$-algebra pre-$\lambda$-ring with
   $\lambda_t(q) = (1 + t)^q$, distinguishing $S^{(2)}$ from $S^{(1,1)}$ and demonstrating the
   $n \ge 1$ hypothesis in `PreLambdaRing.adamsCycleProd_indiscrete`.

## Main declarations

- `PreLambdaRing.symOp`, `PreLambdaRing.symSeries`, `PreLambdaRing.symUnits`,
  `PreLambdaRing.symOp_add`, `PreLambdaRing.symSeries_add`,
  `PreLambdaRing.symSeries_mul_signedLambdaSeries`, `PreLambdaRing.symSeries_mul_adamsSeries`,
  `PreLambdaRing.sum_symOp_mul_adamsOp`, `PreLambdaRing.map_symOp_of_map_lambda`
- `PreLambdaRing.adamsLogSeries`, `PreLambdaRing.derivative_adamsLogSeries`,
  `PreLambdaRing.symSeries_eq_subst_exp`, `PreLambdaRing.signedLambdaSeries_eq_subst_exp`
- `PreLambdaRing.adamsCycleProd`, `PreLambdaRing.adamsCycleProd_eq_of_isConj`,
  `PreLambdaRing.adamsCycleProd_one`, `PreLambdaRing.adamsCycleProd_indiscrete`,
  `PreLambdaRing.map_adamsCycleProd_of_map_lambda`
- `PreLambdaRing.schurProjector`, `PreLambdaRing.sum_spechtChar_mul_schurProjector`,
  `PreLambdaRing.eq_schurProjector_of_sum_spechtChar_eq`,
  `PreLambdaRing.sum_spechtChar_eq_adamsCycleProd_iff`,
  `PreLambdaRing.existsUnique_sum_spechtChar_eq_adamsCycleProd`,
  `PreLambdaRing.schurProjector_zero`, `PreLambdaRing.schurProjector_one`,
  `PreLambdaRing.schurProjector_indiscrete_two`, `PreLambdaRing.schurProjector_ones_two`
- `PreLambdaRing.BinomialRat`, `PreLambdaRing.symOp_two_ne_lambda_two_quadLambdaInt`
-/

@[expose] public section

namespace PreLambdaRing

open scoped Nat

/-! ### Symmetric-Power Operations and Generating Series -/

section SymmetricPowers

variable {R : Type*} [CommRing R] [PreLambdaRing R]

/-- The $n$-th symmetric-power operation $S^n(x) = (-1)^n \lambda^n(-x)$. -/
def symOp (n : ℕ) (x : R) : R := (-1 : R) ^ n * lambda n (-x)

/-- Definitional unfolding of `PreLambdaRing.symOp`. -/
theorem symOp_def (n : ℕ) (x : R) : symOp n x = (-1 : R) ^ n * lambda n (-x) := (rfl)

/-- The symmetric-power generating series $\sigma_t(x) = \tilde{\lambda}_t(-x) \in R[[t]]$. -/
def symSeries (x : R) : PowerSeries R := signedLambdaSeries (-x)

/-- Definitional unfolding of `PreLambdaRing.symSeries`. -/
theorem symSeries_def (x : R) : symSeries x = signedLambdaSeries (-x) := (rfl)

/-- The symmetric-power generating series $\sigma_t(x)$ bundled as a unit in $R[[t]]^\times$. -/
noncomputable def symUnits (x : R) : (PowerSeries R)ˣ := signedLambdaUnits (-x)

/-- Definitional unfolding of `PreLambdaRing.symUnits`. -/
theorem symUnits_def (x : R) : symUnits x = signedLambdaUnits (-x) := (rfl)

@[simp, grind =] theorem val_symUnits (x : R) :
    (symUnits x : PowerSeries R) = symSeries x := val_signedLambdaUnits (-x)

@[simp, grind =] theorem coeff_symSeries (n : ℕ) (x : R) :
    PowerSeries.coeff n (symSeries x) = symOp n x := coeff_signedLambdaSeries n (-x)

@[simp, grind =] theorem constantCoeff_symSeries (x : R) :
    PowerSeries.constantCoeff (symSeries x) = 1 := constantCoeff_signedLambdaSeries (-x)

@[simp, grind =] theorem symOp_zero (x : R) : symOp 0 x = 1 := by
  rw [symOp_def, pow_zero, lambda_zero, one_mul]

@[simp, grind =] theorem symOp_one (x : R) : symOp 1 x = x := by
  rw [symOp_def, pow_one, lambda_one]; ring

/-- Multiplicative addition law $\sigma_t(x + y) = \sigma_t(x)\sigma_t(y)$ in $R[[t]]$. -/
@[simp, grind =] theorem symSeries_add (x y : R) :
    symSeries (x + y) = symSeries x * symSeries y := by
  rw [symSeries_def, symSeries_def, symSeries_def, neg_add, signedLambdaSeries_add]

/-- Cauchy addition law $S^n(x + y) = \sum_{i + j = n} S^i(x) S^j(y)$. -/
theorem symOp_add (n : ℕ) (x y : R) :
    symOp n (x + y) = ∑ p ∈ Finset.antidiagonal n, symOp p.1 x * symOp p.2 y := by
  rw [← coeff_symSeries, symSeries_add, PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [coeff_symSeries, coeff_symSeries]

/-- Every symmetric-power generating series $\sigma_t(x)$ is a unit in $R[[t]]$. -/
theorem isUnit_symSeries (x : R) : IsUnit (symSeries x) := isUnit_signedLambdaSeries (-x)

@[simp, grind =] theorem symSeries_zero : symSeries (0 : R) = 1 := by
  rw [symSeries_def, neg_zero, signedLambdaSeries_zero]

@[simp, grind =] theorem symOp_zero_right {n : ℕ} (hn : 1 ≤ n) : symOp n (0 : R) = 0 := by
  rw [← coeff_symSeries, symSeries_zero, PowerSeries.coeff_one, ite_eq_right (by omega)]

@[simp, grind =] theorem symSeries_neg (x : R) : symSeries (-x) = signedLambdaSeries x := by
  rw [symSeries_def, neg_neg]

/-- Evaluation at negation $S^n(-x) = (-1)^n \lambda^n(x)$. -/
theorem symOp_neg (n : ℕ) (x : R) : symOp n (-x) = (-1 : R) ^ n * lambda n x := by
  rw [symOp_def, neg_neg]

/-- Fundamental inverse relation $\sigma_t(x) \tilde{\lambda}_t(x) = 1$ in $R[[t]]$. -/
theorem symSeries_mul_signedLambdaSeries (x : R) : symSeries x * signedLambdaSeries x = 1 := by
  rw [symSeries_def, ← signedLambdaSeries_add, neg_add_cancel, signedLambdaSeries_zero]

@[simp, grind =] theorem symUnits_zero : symUnits (0 : R) = 1 := by
  rw [symUnits_def, neg_zero, signedLambdaUnits_zero]

@[simp, grind =] theorem symUnits_add (x y : R) : symUnits (x + y) = symUnits x * symUnits y := by
  rw [symUnits_def, symUnits_def, symUnits_def, neg_add, signedLambdaUnits_add]

@[simp, grind =] theorem symUnits_neg (x : R) : symUnits (-x) = signedLambdaUnits x := by
  rw [symUnits_def, neg_neg]

/-- Unit inversion relation `symUnits x = (signedLambdaUnits x)⁻¹`. -/
theorem symUnits_eq_inv_signedLambdaUnits (x : R) : symUnits x = (signedLambdaUnits x)⁻¹ := by
  rw [symUnits_def, signedLambdaUnits_neg]

/-- Degree-two symmetric power formula $S^2(x) = x^2 - \lambda^2(x)$. -/
theorem symOp_two (x : R) : symOp 2 x = x ^ 2 - lambda 2 x := by
  have h := congrArg (PowerSeries.coeff 2) (symSeries_mul_signedLambdaSeries x)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (symSeries x) * PowerSeries.coeff j (signedLambdaSeries x)) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_one,
    ite_eq_right (by omega)] at h
  simp only [Nat.reduceSub, coeff_symSeries, coeff_signedLambdaSeries, symOp_zero, symOp_one,
    pow_zero, pow_one, lambda_zero, lambda_one] at h
  linear_combination h

/-- Relation $2 S^2(x) = x^2 + \psi^2(x)$ linking $S^2$ and $\psi^2$. -/
theorem two_mul_symOp_two (x : R) : 2 * symOp 2 x = x ^ 2 + adamsOp 2 x := by
  rw [symOp_two, adamsOp_two]; ring

/-- Logarithmic-derivative identity $t \frac{d}{dt}\sigma_t(x) = \sigma_t(x)\Psi_t(x)$ in
$R[[t]]$. -/
theorem symSeries_mul_adamsSeries (x : R) :
    PowerSeries.X * PowerSeries.derivative (symSeries x) = symSeries x * adamsSeries x := by
  have h := signedLambdaSeries_mul_adamsSeries (-x)
  rw [adamsSeries_neg] at h
  rw [symSeries_def]; linear_combination h

/-- Newton recurrence for symmetric powers: for $r \ge 1$,
$\sum_{j = 0}^{r - 1} S^{r - 1 - j}(x) \psi^{j + 1}(x) = r S^r(x)$. -/
theorem sum_symOp_mul_adamsOp {r : ℕ} (hr : 1 ≤ r) (x : R) :
    ∑ j ∈ Finset.range r, symOp (r - 1 - j) x * adamsOp (j + 1) x = (r : R) * symOp r x := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hmul := congrArg (PowerSeries.coeff (m + 1)) (symSeries_mul_adamsSeries x)
  have hlhs : PowerSeries.coeff (m + 1) (PowerSeries.X * PowerSeries.derivative (symSeries x)) =
      ((m + 1 : ℕ) : R) * symOp (m + 1) x := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_symSeries,
      Nat.cast_add, Nat.cast_one]; ring
  rw [hlhs, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap] at hmul
  dsimp only [Prod.swap] at hmul
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff l (symSeries x) * PowerSeries.coeff k (adamsSeries x)) (m + 1),
    Finset.sum_range_succ'] at hmul
  simpa [coeff_symSeries, Nat.succ_sub_succ_eq_sub] using hmul.symm

/-- Naturality of `symOp` under ring homomorphisms commuting with all $\lambda^n$. -/
theorem map_symOp_of_map_lambda {S : Type*} [CommRing S] [PreLambdaRing S] (f : R →+* S)
    (hf : ∀ (n : ℕ) (x : R), f (lambda n x) = lambda n (f x)) (n : ℕ) (x : R) :
    f (symOp n x) = symOp n (f x) := by
  rw [symOp_def, symOp_def, map_mul, map_pow, map_neg, map_one, hf, map_neg]

/-- Naturality of `symSeries` under ring homomorphisms commuting with all $\lambda^n$. -/
theorem map_symSeries_of_map_lambda {S : Type*} [CommRing S] [PreLambdaRing S] (f : R →+* S)
    (hf : ∀ (n : ℕ) (x : R), f (lambda n x) = lambda n (f x)) (x : R) :
    PowerSeries.map f (symSeries x) = symSeries (f x) := by
  ext n; rw [PowerSeries.coeff_map, coeff_symSeries, coeff_symSeries, map_symOp_of_map_lambda f hf]

end SymmetricPowers

/-! ### Exponential Adams Identity -/

section ExponentialAdams

variable {R : Type*} [CommRing R] [PreLambdaRing R] [Algebra ℚ R]

/-- The logarithmic Adams series $L_t(x) = \sum_{n = 1}^\infty \frac{1}{n} \psi^n(x) t^n \in
R[[t]]$, with the $n = 0$ coefficient explicitly guarded as $0$. -/
noncomputable def adamsLogSeries (x : R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ * adamsOp n x

/-- Definitional unfolding of `PreLambdaRing.adamsLogSeries`. -/
theorem adamsLogSeries_def (x : R) :
    adamsLogSeries x = PowerSeries.mk fun n ↦
      if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ * adamsOp n x := (rfl)

@[simp, grind =] theorem coeff_adamsLogSeries (n : ℕ) (x : R) :
    PowerSeries.coeff n (adamsLogSeries x) =
      if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ * adamsOp n x := PowerSeries.coeff_mk n _

/-- Positive-degree coefficient formula for `PreLambdaRing.adamsLogSeries`. -/
theorem coeff_adamsLogSeries_succ (n : ℕ) (x : R) :
    PowerSeries.coeff (n + 1) (adamsLogSeries x) =
      algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * adamsOp (n + 1) x := by
  rw [coeff_adamsLogSeries, ite_eq_right (Nat.succ_ne_zero n)]

@[simp, grind =] theorem constantCoeff_adamsLogSeries (x : R) :
    PowerSeries.constantCoeff (adamsLogSeries x) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_adamsLogSeries, ite_eq_left rfl]

/-- Every `adamsLogSeries x` has zero constant term and hence admits power-series substitution. -/
theorem hasSubst_adamsLogSeries (x : R) : PowerSeries.HasSubst (adamsLogSeries x) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_adamsLogSeries x)

@[simp, grind =] theorem adamsLogSeries_add (x y : R) :
    adamsLogSeries (x + y) = adamsLogSeries x + adamsLogSeries y := by
  ext n; rw [map_add, coeff_adamsLogSeries, coeff_adamsLogSeries, coeff_adamsLogSeries]
  split_ifs <;> simp [adamsOp_add, mul_add]

@[simp, grind =] theorem adamsLogSeries_zero : adamsLogSeries (0 : R) = 0 := by
  ext n; rw [coeff_adamsLogSeries, map_zero]
  split_ifs <;> simp [adamsOp_zero_right]

@[simp, grind =] theorem adamsLogSeries_neg (x : R) : adamsLogSeries (-x) = -adamsLogSeries x :=
  eq_neg_of_add_eq_zero_left (by rw [← adamsLogSeries_add, neg_add_cancel, adamsLogSeries_zero])

omit [PreLambdaRing R] in
private lemma inv_natCast_mul_natCast {n : ℕ} (hn : n ≠ 0) :
    algebraMap ℚ R (n : ℚ)⁻¹ * (n : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), map_one]

/-- Differential relation $t \frac{d}{dt} L_t(x) = \Psi_t(x)$ in $R[[t]]$. -/
theorem derivative_adamsLogSeries (x : R) :
    PowerSeries.X * PowerSeries.derivative (adamsLogSeries x) = adamsSeries x := by
  ext n
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_X_mul, coeff_adamsSeries, adamsOp_zero]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_adamsLogSeries_succ,
      coeff_adamsSeries, ← Nat.cast_add_one]
    linear_combination (adamsOp (m + 1) x) * inv_natCast_mul_natCast (R := R) (Nat.succ_ne_zero m)

/-- Differential equation $\frac{d}{dt}\tilde{\lambda}_t(x) = -\tilde{\lambda}_t(x)
\frac{d}{dt} L_t(x)$ in $R[[t]]$. -/
theorem derivative_signedLambdaSeries (x : R) :
    PowerSeries.derivative (signedLambdaSeries x) =
      -signedLambdaSeries x * PowerSeries.derivative (adamsLogSeries x) := by
  have h := signedLambdaSeries_mul_adamsSeries x
  rw [← derivative_adamsLogSeries x] at h
  have hX : PowerSeries.X * PowerSeries.derivative (signedLambdaSeries x) =
      PowerSeries.X * (-signedLambdaSeries x * PowerSeries.derivative (adamsLogSeries x)) := by
    linear_combination h
  ext n; simpa [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX

/-- Differential equation $\frac{d}{dt}\sigma_t(x) = \sigma_t(x) \frac{d}{dt} L_t(x)$. -/
theorem derivative_symSeries (x : R) :
    PowerSeries.derivative (symSeries x) =
      symSeries x * PowerSeries.derivative (adamsLogSeries x) := by
  have h := derivative_signedLambdaSeries (-x)
  rw [← symSeries_def, adamsLogSeries_neg, map_neg] at h
  rw [h]; ring

omit [PreLambdaRing R] in
private lemma eq_C_of_derivative_eq_zero {P : PowerSeries R}
    (hd : PowerSeries.derivative P = 0) : P = PowerSeries.C (PowerSeries.constantCoeff P) := by
  ext n
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_C]
  · have h : PowerSeries.coeff (m + 1) P * ((m + 1 : ℕ) : R) = 0 := by
      simpa [PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one] using
        congrArg (PowerSeries.coeff m) hd
    have hz : PowerSeries.coeff (m + 1) P = 0 := by
      linear_combination algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ * h -
        PowerSeries.coeff (m + 1) P * inv_natCast_mul_natCast (R := R) (Nat.succ_ne_zero m)
    rw [hz, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m)]

/-- Exponential Adams identity: over any $\mathbb{Q}$-algebra pre-$\lambda$-ring $R$,
$\sigma_t(x) = \exp\bigl(\sum_{n = 1}^\infty \frac{1}{n}\psi^n(x) t^n\bigr)$ in $R[[t]]$. -/
theorem symSeries_eq_subst_exp (x : R) :
    symSeries x = PowerSeries.subst (adamsLogSeries x) (PowerSeries.exp R) := by
  let E : PowerSeries R := PowerSeries.subst (adamsLogSeries x) (PowerSeries.exp R)
  have hE_deriv : PowerSeries.derivative E = E * PowerSeries.derivative (adamsLogSeries x) := by
    rw [PowerSeries.derivative_subst (hasSubst_adamsLogSeries x), PowerSeries.derivative_exp]
  have hE_const : PowerSeries.constantCoeff E = 1 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by rw [← PowerSeries.constantCoeff_eq, constantCoeff_adamsLogSeries]),
      PowerSeries.constantCoeff_exp, map_one]
  have hprod_deriv : PowerSeries.derivative (signedLambdaSeries x * E) = 0 := by
    rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_signedLambdaSeries x, hE_deriv]; ring
  have hprod_eq : signedLambdaSeries x * E = 1 := by
    have hc := eq_C_of_derivative_eq_zero hprod_deriv
    rw [map_mul, constantCoeff_signedLambdaSeries, hE_const, mul_one, map_one] at hc
    exact hc
  linear_combination -symSeries x * hprod_eq + E * symSeries_mul_signedLambdaSeries x

/-- Signed exponential Adams identity:
$\tilde{\lambda}_t(x) = \exp\bigl(-\sum_{n = 1}^\infty \frac{1}{n}\psi^n(x) t^n\bigr)$. -/
theorem signedLambdaSeries_eq_subst_exp (x : R) :
    signedLambdaSeries x = PowerSeries.subst (-adamsLogSeries x) (PowerSeries.exp R) := by
  rw [← symSeries_neg, symSeries_eq_subst_exp (-x), adamsLogSeries_neg]

/-- Naturality of `adamsLogSeries` under ring homomorphisms commuting with all $\lambda^n$. -/
theorem map_adamsLogSeries_of_map_lambda {S : Type*} [CommRing S] [PreLambdaRing S]
    [Algebra ℚ S] (f : R →+* S)
    (hf : ∀ (n : ℕ) (x : R), f (lambda n x) = lambda n (f x)) (x : R) :
    PowerSeries.map f (adamsLogSeries x) = adamsLogSeries (f x) := by
  ext n; rw [PowerSeries.coeff_map, coeff_adamsLogSeries, coeff_adamsLogSeries]
  split_ifs <;> simp [f.map_rat_algebraMap, map_adamsOp_of_map_lambda f hf]

end ExponentialAdams

/-! ### Cycle-Product Adams Operations -/

section CycleProduct

variable {R : Type*} [CommRing R] [PreLambdaRing R]

/-- The cycle-product Adams operation $\psi_\sigma(x) = \prod_{k \in \mathrm{parts}(\sigma)}
\psi^k(x)$ attached to a permutation $\sigma \in S_n$. -/
noncomputable def adamsCycleProd {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : R) : R :=
  (σ.partition.parts.map fun k ↦ adamsOp k x).prod

/-- Definitional unfolding of `PreLambdaRing.adamsCycleProd`. -/
theorem adamsCycleProd_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : R) :
    adamsCycleProd σ x = (σ.partition.parts.map fun k ↦ adamsOp k x).prod := (rfl)

/-- `adamsCycleProd` depends only on the cycle-length multiset `σ.partition.parts`. -/
theorem adamsCycleProd_eq_of_parts_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition.parts = τ.partition.parts) (x : R) :
    adamsCycleProd σ x = adamsCycleProd τ x := by rw [adamsCycleProd_def, adamsCycleProd_def, h]

/-- Conjugate permutations yield the same cycle-product Adams value. -/
theorem adamsCycleProd_eq_of_isConj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : IsConj σ τ) (x : R) :
    adamsCycleProd σ x = adamsCycleProd τ x := by
  rw [adamsCycleProd_def, adamsCycleProd_def, Equiv.Perm.partition_eq_of_isConj.mp h]

@[simp, grind =] theorem adamsCycleProd_conj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : R) :
    adamsCycleProd (τ * σ * τ⁻¹) x = adamsCycleProd σ x :=
  (adamsCycleProd_eq_of_isConj (isConj_iff.mpr ⟨τ, rfl⟩) x).symm

/-- At the identity permutation $1 \in S_n$, $\psi_1(x) = x^n$. -/
@[simp, grind =] theorem adamsCycleProd_one (n : ℕ) (x : R) :
    adamsCycleProd (1 : Equiv.Perm (Fin n)) x = x ^ n := by
  rw [adamsCycleProd_def, Equiv.Perm.parts_partition]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

@[simp, grind =] theorem adamsCycleProd_zero_dim (σ : Equiv.Perm (Fin 0)) (x : R) :
    adamsCycleProd σ x = 1 := by rw [Subsingleton.elim σ 1, adamsCycleProd_one, pow_zero]

/-- On a permutation whose partition is `(n)` with $n \ge 1$, $\psi_\sigma(x) = \psi^n(x)$. -/
theorem adamsCycleProd_indiscrete {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ.partition.parts = (Nat.Partition.indiscrete n).parts) (x : R) :
    adamsCycleProd σ x = adamsOp n x := by
  rw [adamsCycleProd_def, hσ, Nat.Partition.indiscrete_parts (by omega),
    Multiset.map_singleton, Multiset.prod_singleton]

@[simp, grind =] theorem adamsCycleProd_swap_fin_two (x : R) :
    adamsCycleProd (Equiv.swap (0 : Fin 2) 1) x = adamsOp 2 x := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hct : (Equiv.swap (0 : Fin 2) 1).cycleType = {2} :=
    Equiv.Perm.isSwap_iff_cycleType.mp ⟨0, 1, hne, rfl⟩
  have hparts : (Equiv.swap (0 : Fin 2) 1).partition.parts = {2} := by
    rw [Equiv.Perm.parts_partition, hct, Equiv.Perm.card_support_swap hne, Fintype.card_fin]; simp
  rw [adamsCycleProd_def, hparts, Multiset.map_singleton, Multiset.prod_singleton]

@[simp, grind =] theorem adamsCycleProd_zero_right {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    adamsCycleProd σ (0 : R) = 0 := by
  rw [adamsCycleProd_def]
  have hsum : σ.partition.parts.sum = n := by simpa [Fintype.card_fin] using σ.partition.parts_sum
  have hne : σ.partition.parts ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hsum; omega
  obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨k, hk, adamsOp_zero_right k⟩)

/-- Naturality of `adamsCycleProd` under a ring homomorphism commuting with Adams operations. -/
theorem map_adamsCycleProd_of_map_adamsOp {S : Type*} [CommRing S] [PreLambdaRing S] (f : R →+* S)
    {x : R} (hf : ∀ k : ℕ, f (adamsOp k x) = adamsOp k (f x)) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : f (adamsCycleProd σ x) = adamsCycleProd σ (f x) := by
  rw [adamsCycleProd_def, adamsCycleProd_def, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ hf k)

/-- Naturality of `adamsCycleProd` under a ring homomorphism commuting with all $\lambda^k$. -/
theorem map_adamsCycleProd_of_map_lambda {S : Type*} [CommRing S] [PreLambdaRing S] (f : R →+* S)
    (hf : ∀ (k : ℕ) (y : R), f (lambda k y) = lambda k (f y)) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : R) : f (adamsCycleProd σ x) = adamsCycleProd σ (f x) :=
  map_adamsCycleProd_of_map_adamsOp f (fun k ↦ map_adamsOp_of_map_lambda f hf k x) σ

end CycleProduct

section CycleProductAdams

variable {R : Type*} [CommRing R] [PreLambdaRing R] [IsAdamsLambdaRing R]

@[simp, grind =] theorem adamsCycleProd_one_right {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    adamsCycleProd σ (1 : R) = 1 := by
  rw [adamsCycleProd_def]
  exact Multiset.prod_eq_one fun _ ha ↦ by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp ha
    exact adamsOp_one_right (σ.partition.parts_pos hk)

@[simp, grind =] theorem adamsCycleProd_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : R) :
    adamsCycleProd σ (x * y) = adamsCycleProd σ x * adamsCycleProd σ y := by
  rw [adamsCycleProd_def, adamsCycleProd_def, adamsCycleProd_def,
    Multiset.map_congr rfl fun k hk ↦ adamsOp_mul (σ.partition.parts_pos hk) x y]
  induction σ.partition.parts using Multiset.induction_on with
  | empty => simp
  | cons k s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; ring

end CycleProductAdams

/-! ### Schur Projector Formula and Inversion -/

section SchurProjector

variable {R : Type*} [CommRing R] [PreLambdaRing R] [Algebra ℚ R]

/-- The Schur projector $S^\alpha(x) = \frac{1}{n!} \sum_{\sigma \in S_n}
\chi^\alpha(\sigma) \psi_\sigma(x)$ indexed by a partition $\alpha \vdash n$. -/
noncomputable def schurProjector {n : ℕ} (α : n.Partition) (x : R) : R :=
  algebraMap ℚ R (n ! : ℚ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), (TauCeti.spechtChar α σ : R) * adamsCycleProd σ x

/-- Definitional unfolding of `PreLambdaRing.schurProjector`. -/
theorem schurProjector_def {n : ℕ} (α : n.Partition) (x : R) :
    schurProjector α x =
      algebraMap ℚ R (n ! : ℚ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), (TauCeti.spechtChar α σ : R) * adamsCycleProd σ x := (rfl)

/-- Naturality of `schurProjector` under ring homomorphisms commuting with all $\lambda^k$. -/
theorem map_schurProjector_of_map_lambda {S : Type*} [CommRing S] [PreLambdaRing S]
    [Algebra ℚ S] (f : R →+* S)
    (hf : ∀ (k : ℕ) (y : R), f (lambda k y) = lambda k (f y)) {n : ℕ}
    (α : n.Partition) (x : R) : f (schurProjector α x) = schurProjector α (f x) := by
  rw [schurProjector_def, schurProjector_def, map_mul, f.map_rat_algebraMap, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ by
    rw [map_mul, map_intCast, map_adamsCycleProd_of_map_lambda f hf σ x])

/-- Specht-character expansion of cycle-product Adams operations: for every $\sigma \in S_n$,
$\sum_{\alpha \vdash n} \chi^\alpha(\sigma) S^\alpha(x) = \psi_\sigma(x)$. -/
theorem sum_spechtChar_mul_schurProjector {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : R) :
    ∑ α : n.Partition, (TauCeti.spechtChar α σ : R) * schurProjector α x =
      adamsCycleProd σ x := by
  classical
  have hcard :
      ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ IsConj σ τ)).card : R) *
        (TauCeti.zPart σ.partition : R) = (n ! : R) := by
    have h := TauCeti.card_isConj_mul_zPart σ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hnat : (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ IsConj σ τ)).card *
        TauCeti.zPart σ.partition = n ! := h.trans (by rw [Fintype.card_fin])
    rw [← Nat.cast_mul, hnat]
  calc
    ∑ α : n.Partition, (TauCeti.spechtChar α σ : R) * schurProjector α x
        = algebraMap ℚ R (n ! : ℚ)⁻¹ * ∑ α : n.Partition, ∑ τ : Equiv.Perm (Fin n),
            (TauCeti.spechtChar α σ : R) * ((TauCeti.spechtChar α τ : R) * adamsCycleProd τ x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [schurProjector_def, ← mul_assoc, mul_comm (TauCeti.spechtChar α σ : R),
            mul_assoc, Finset.mul_sum]
    _ = algebraMap ℚ R (n ! : ℚ)⁻¹ * ∑ τ : Equiv.Perm (Fin n),
          (∑ α : n.Partition, (TauCeti.spechtChar α σ : R) * (TauCeti.spechtChar α τ : R)) *
            adamsCycleProd τ x := by
          congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ = algebraMap ℚ R (n ! : ℚ)⁻¹ * ∑ τ : Equiv.Perm (Fin n),
          (if IsConj σ τ then (TauCeti.zPart σ.partition : R) else 0) * adamsCycleProd τ x := by
          congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
          have hcol := congrArg (Int.cast : ℤ → R) (TauCeti.sum_spechtChar_mul_spechtChar σ τ)
          push_cast at hcol; rw [hcol]
    _ = algebraMap ℚ R (n ! : ℚ)⁻¹ *
          ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ IsConj σ τ),
            (TauCeti.zPart σ.partition : R) * adamsCycleProd σ x := by
          congr 1; simp_rw [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun τ hτ ↦ by
            rw [adamsCycleProd_eq_of_isConj (Finset.mem_filter.mp hτ).2.symm]
    _ = (algebraMap ℚ R (n ! : ℚ)⁻¹ * (n ! : R)) * adamsCycleProd σ x := by
          rw [Finset.sum_const, nsmul_eq_mul]
          linear_combination (algebraMap ℚ R (n ! : ℚ)⁻¹ * adamsCycleProd σ x) * hcard
    _ = adamsCycleProd σ x := by
          rw [inv_natCast_mul_natCast (Nat.factorial_ne_zero n), one_mul]

/-- Row orthogonality of Specht characters summed over $S_n$:
$\sum_{\sigma \in S_n} \chi^\alpha(\sigma) \chi^\beta(\sigma) = \delta_{\alpha,\beta} \, n!$. -/
theorem sum_spechtChar_mul_spechtChar_perm {n : ℕ} (α β : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), TauCeti.spechtChar α σ * TauCeti.spechtChar β σ =
      if α = β then (n ! : ℤ) else 0 := by
  classical
  let f : Equiv.Perm (Fin n) → n.Partition :=
    fun σ ↦ (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk σ)
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset n.Partition))
    (fun _ _ ↦ Finset.mem_univ _) (g := f)]
  have hrow : ∀ ν : n.Partition,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ f σ = ν),
          TauCeti.spechtChar α σ * TauCeti.spechtChar β σ =
        ((n ! / TauCeti.zPart ν : ℕ) : ℤ) * TauCeti.symmetricCharacterTable n α ν *
          TauCeti.symmetricCharacterTable n β ν := fun ν ↦ by
    have hcongr : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ f σ = ν),
        TauCeti.spechtChar α σ * TauCeti.spechtChar β σ =
          TauCeti.symmetricCharacterTable n α ν * TauCeti.symmetricCharacterTable n β ν := by
      intro σ hσ
      rw [TauCeti.spechtChar_eq_value α σ, TauCeti.spechtChar_eq_value β σ,
        TauCeti.symmetricCharacterTable_apply, TauCeti.symmetricCharacterTable_apply]
      exact congrArg₂ (· * ·) (congrArg (TauCeti.spechtCharValue α) (Finset.mem_filter.mp hσ).2)
        (congrArg (TauCeti.spechtCharValue β) (Finset.mem_filter.mp hσ).2)
    have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ f σ = ν)).card =
        n ! / TauCeti.zPart ν := by
      have h1 := TauCeti.card_carrier_partitionEquivConjClasses ν
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
      rw [← h1]; congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f,
        ConjClasses.mem_carrier_iff_mk_eq, Equiv.symm_apply_eq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]
  rw [Finset.sum_congr rfl fun ν _ ↦ hrow ν]
  exact TauCeti.symmetricCharacterTable_row_orthogonality α β

/-- Integral character-inversion formula over any commutative ring $R$ (requiring no
$\mathbb{Q}$-algebra structure): if $\sum_{\beta \vdash n} \chi^\beta(\sigma) S(\beta) =
\psi_\sigma(x)$ for every $\sigma \in S_n$, then
$n! \cdot S(\alpha) = \sum_{\sigma \in S_n} \chi^\alpha(\sigma) \psi_\sigma(x)$ in $R$. -/
theorem factorial_mul_of_sum_spechtChar_eq {A : Type*} [CommRing A] [PreLambdaRing A] {n : ℕ}
    {x : A} {S : n.Partition → A}
    (hS : ∀ σ : Equiv.Perm (Fin n),
      ∑ α : n.Partition, (TauCeti.spechtChar α σ : A) * S α = adamsCycleProd σ x)
    (α : n.Partition) :
    (n ! : A) * S α =
      ∑ σ : Equiv.Perm (Fin n), (TauCeti.spechtChar α σ : A) * adamsCycleProd σ x := by
  classical
  calc
    (n ! : A) * S α
        = ∑ β : n.Partition, (if α = β then (n ! : A) else 0) * S β := by
          simp_rw [ite_mul, zero_mul]; simp
    _ = ∑ β : n.Partition,
          (∑ σ : Equiv.Perm (Fin n),
            (TauCeti.spechtChar α σ : A) * (TauCeti.spechtChar β σ : A)) * S β := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          have hrow := congrArg (Int.cast : ℤ → A) (sum_spechtChar_mul_spechtChar_perm α β)
          push_cast at hrow; rw [hrow]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ β : n.Partition,
          (TauCeti.spechtChar α σ : A) * ((TauCeti.spechtChar β σ : A) * S β) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), (TauCeti.spechtChar α σ : A) * adamsCycleProd σ x := by
          exact Finset.sum_congr rfl fun σ _ ↦ by rw [← Finset.mul_sum, hS σ]

/-- Inversion and uniqueness of the Schur projector: any family $S : \mathrm{Partition}(n) \to R$
solving $\sum_{\alpha \vdash n} \chi^\alpha(\sigma) S(\alpha) = \psi_\sigma(x)$ for every
$\sigma \in S_n$ equals $S^\alpha(x)$. -/
theorem eq_schurProjector_of_sum_spechtChar_eq {n : ℕ} {x : R} {S : n.Partition → R}
    (hS : ∀ σ : Equiv.Perm (Fin n),
      ∑ α : n.Partition, (TauCeti.spechtChar α σ : R) * S α = adamsCycleProd σ x)
    (α : n.Partition) : S α = schurProjector α x := by
  rw [schurProjector_def, ← factorial_mul_of_sum_spechtChar_eq hS α, ← mul_assoc,
    inv_natCast_mul_natCast (Nat.factorial_ne_zero n), one_mul]

/-- Characterization of `schurProjector` by the character-expansion system. -/
theorem sum_spechtChar_eq_adamsCycleProd_iff {n : ℕ} {x : R} {S : n.Partition → R} :
    (∀ σ : Equiv.Perm (Fin n),
      ∑ α : n.Partition, (TauCeti.spechtChar α σ : R) * S α = adamsCycleProd σ x) ↔
      S = fun α ↦ schurProjector α x :=
  ⟨fun h ↦ funext (eq_schurProjector_of_sum_spechtChar_eq h),
    fun h σ ↦ h ▸ sum_spechtChar_mul_schurProjector σ x⟩

/-- Existence and uniqueness of the solution to the character-expansion system. -/
theorem existsUnique_sum_spechtChar_eq_adamsCycleProd {n : ℕ} (x : R) :
    ∃! S : n.Partition → R, ∀ σ : Equiv.Perm (Fin n),
      ∑ α : n.Partition, (TauCeti.spechtChar α σ : R) * S α = adamsCycleProd σ x :=
  ⟨fun α ↦ schurProjector α x, fun σ ↦ sum_spechtChar_mul_schurProjector σ x,
    fun _ h ↦ sum_spechtChar_eq_adamsCycleProd_iff.mp h⟩

/-- At the one-row partition `(n)`, `schurProjector` averages `adamsCycleProd` over $S_n$. -/
theorem schurProjector_indiscrete_eq_sum {n : ℕ} (x : R) :
    schurProjector (Nat.Partition.indiscrete n) x =
      algebraMap ℚ R (n ! : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), adamsCycleProd σ x := by
  rw [schurProjector_def]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ by
    rw [TauCeti.spechtChar_indiscrete, Int.cast_one, one_mul])

/-- At the one-column partition `(1ⁿ)`, `schurProjector` is the signed average over $S_n$. -/
theorem schurProjector_ones_eq_sum {n : ℕ} (x : R) :
    schurProjector (TauCeti.Nat.Partition.ones n) x =
      algebraMap ℚ R (n ! : ℚ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * adamsCycleProd σ x := by
  rw [schurProjector_def]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ ↦ by rw [TauCeti.spechtChar_ones])

@[simp, grind =] theorem schurProjector_zero_right {n : ℕ} (hn : 1 ≤ n) (α : n.Partition) :
    schurProjector α (0 : R) = 0 := by
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      (TauCeti.spechtChar α σ : R) * adamsCycleProd σ (0 : R) = 0 :=
    Finset.sum_eq_zero fun σ _ ↦ by rw [adamsCycleProd_zero_right hn σ, mul_zero]
  rw [schurProjector_def, hsum, mul_zero]

/-- Degree-zero evaluation: for the unique partition $\alpha \vdash 0$, $S^\alpha(x) = 1$. -/
@[simp, grind =] theorem schurProjector_zero (α : (0 : ℕ).Partition) (x : R) :
    schurProjector α x = 1 := by
  rw [Subsingleton.elim α (Nat.Partition.indiscrete 0), schurProjector_indiscrete_eq_sum,
    Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.sum_singleton, adamsCycleProd_one, pow_zero]

/-- Degree-one evaluation: for the unique partition $\alpha \vdash 1$, $S^\alpha(x) = x$. -/
@[simp, grind =] theorem schurProjector_one (α : (1 : ℕ).Partition) (x : R) :
    schurProjector α x = x := by
  have hα : α = Nat.Partition.indiscrete 1 := by
    apply Nat.Partition.ext
    have hsum := α.parts_sum
    have hne : α.parts ≠ 0 := by intro h0; rw [h0, Multiset.sum_zero] at hsum; omega
    obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hk
    rw [hs, Multiset.sum_cons] at hsum; have hkpos := α.parts_pos hk
    have hs0 : s = 0 := by
      by_contra hne'; obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne'
      have := α.parts_pos (hs ▸ Multiset.mem_cons_of_mem hm); have := Multiset.le_sum_of_mem hm
      omega
    rw [hs, show k = 1 by omega, hs0, Nat.Partition.indiscrete_parts one_ne_zero]; rfl
  rw [hα, schurProjector_indiscrete_eq_sum, Nat.factorial_one, Nat.cast_one, inv_one, map_one,
    one_mul]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.sum_singleton, adamsCycleProd_one, pow_one]

private lemma univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by decide

/-- Degree-two symmetric projector formula: $S^{(2)}(x) = S^2(x)$. -/
@[simp, grind =] theorem schurProjector_indiscrete_two (x : R) :
    schurProjector (Nat.Partition.indiscrete 2) x = symOp 2 x := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [schurProjector_indiscrete_eq_sum, univ_perm_fin_two, Finset.sum_pair hne,
    adamsCycleProd_one, adamsCycleProd_swap_fin_two, ← two_mul_symOp_two,
    show (2 : R) * symOp 2 x = ((2 ! : ℕ) : R) * symOp 2 x by norm_num,
    ← mul_assoc, inv_natCast_mul_natCast (Nat.factorial_ne_zero 2), one_mul]

/-- Degree-two alternating projector formula: $S^{(1,1)}(x) = \lambda^2(x)$. -/
@[simp, grind =] theorem schurProjector_ones_two (x : R) :
    schurProjector (TauCeti.Nat.Partition.ones 2) x = lambda 2 x := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [schurProjector_ones_eq_sum, univ_perm_fin_two, Finset.sum_pair hne,
    Equiv.Perm.sign_one, Equiv.Perm.sign_swap h01, Units.val_one, Units.val_neg, Units.val_one,
    Int.cast_one, Int.cast_neg, Int.cast_one, one_mul, neg_one_mul, adamsCycleProd_one,
    adamsCycleProd_swap_fin_two]
  have hdiff : x ^ 2 + -adamsOp 2 x = ((2 ! : ℕ) : R) * lambda 2 x := by
    rw [adamsOp_two, Nat.factorial_two, Nat.cast_ofNat]; ring
  rw [hdiff, ← mul_assoc, inv_natCast_mul_natCast (Nat.factorial_ne_zero 2), one_mul]

end SchurProjector

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- On `QuadLambdaInt`, $S^2(1) = 1^2 - \lambda^2(1) = 0$. -/
theorem symOp_two_quadLambdaInt_one : symOp 2 (1 : QuadLambdaInt) = 0 := by
  have hl2 : lambda 2 (1 : QuadLambdaInt) = 1 := by
    have h := QuadLambdaInt.adamsOp_two_one
    rw [adamsOp_two, one_pow] at h
    have hint : (1 : ℤ) - 2 * QuadLambdaInt.toInt (lambda 2 (1 : QuadLambdaInt)) = -1 := by
      simpa [map_sub, map_mul, map_one, map_ofNat] using congrArg QuadLambdaInt.toInt h
    exact QuadLambdaInt.toInt.injective (by simpa using (by omega :
      QuadLambdaInt.toInt (lambda 2 (1 : QuadLambdaInt)) = 1))
  rw [symOp_two, one_pow, hl2, sub_self]

/-- On the nontrivial pre-$\lambda$-ring `QuadLambdaInt`, $S^2(1) \neq \lambda^2(1)$. -/
theorem symOp_two_ne_lambda_two_quadLambdaInt :
    symOp 2 (1 : QuadLambdaInt) ≠ lambda 2 (1 : QuadLambdaInt) := by
  intro heq
  have hl2 : lambda 2 (1 : QuadLambdaInt) = 1 := by
    have h := symOp_two (1 : QuadLambdaInt)
    rw [symOp_two_quadLambdaInt_one, one_pow] at h
    linear_combination h
  rw [symOp_two_quadLambdaInt_one, hl2] at heq
  exact zero_ne_one heq

/-- Type copy of $\mathbb{Q}$ with the binomial pre-$\lambda$-ring structure
$\lambda_t(q) = (1 + t)^q = \exp(q \log(1 + t))$. -/
def BinomialRat : Type := ℚ

namespace BinomialRat

/-- Canonical commutative ring structure on `BinomialRat` transported from $\mathbb{Q}$. -/
instance instCommRing : CommRing BinomialRat := inferInstanceAs (CommRing ℚ)

/-- `BinomialRat` is a nontrivial commutative ring. -/
instance instNontrivial : Nontrivial BinomialRat := inferInstanceAs (Nontrivial ℚ)

/-- Canonical $\mathbb{Q}$-algebra structure on `BinomialRat` transported from $\mathbb{Q}$. -/
instance instAlgebraRat : Algebra ℚ BinomialRat := inferInstanceAs (Algebra ℚ ℚ)

/-- Canonical ring isomorphism identifying `BinomialRat` with $\mathbb{Q}$. -/
def toRat : BinomialRat ≃+* ℚ := RingEquiv.refl ℚ

/-- Definitional unfolding of `BinomialRat.toRat`. -/
theorem toRat_def : toRat = RingEquiv.refl ℚ := (rfl)

@[simp, grind =] theorem toRat_algebraMap (q : ℚ) : toRat (algebraMap ℚ BinomialRat q) = q := (rfl)

/-- Binomial generating series $(1 + t)^q = \exp(q \log(1 + t)) \in \mathbb{Q}[[t]]$. -/
noncomputable def binomSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (PowerSeries.log ℚ) (PowerSeries.rescale q (PowerSeries.exp ℚ))

/-- Definitional unfolding of `BinomialRat.binomSeries`. -/
theorem binomSeries_def (q : ℚ) :
    binomSeries q =
      PowerSeries.subst (PowerSeries.log ℚ) (PowerSeries.rescale q (PowerSeries.exp ℚ)) := (rfl)

private lemma coeff_zero_binomSeries (q : ℚ) : PowerSeries.coeff 0 (binomSeries q) = 1 := by
  rw [binomSeries_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by rw [← PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_log]),
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_exp, map_one]

private lemma coeff_one_binomSeries (q : ℚ) : PowerSeries.coeff 1 (binomSeries q) = q := by
  have hd : PowerSeries.coeff 1 (binomSeries q) =
      PowerSeries.constantCoeff (PowerSeries.derivative (binomSeries q)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]; simp
  rw [hd, binomSeries_def, PowerSeries.derivative_subst PowerSeries.HasSubst.log, map_mul]
  have h1 : PowerSeries.constantCoeff (PowerSeries.derivative (PowerSeries.log ℚ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      PowerSeries.coeff_log]; norm_num
  have h2 : PowerSeries.constantCoeff (PowerSeries.subst (PowerSeries.log ℚ)
      (PowerSeries.derivative (PowerSeries.rescale q (PowerSeries.exp ℚ)))) = q := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by rw [← PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_log]),
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]; norm_num
  rw [h1, h2, mul_one]

/-- Pre-$\lambda$-ring structure on `BinomialRat` with $\lambda_t(q) = (1 + t)^q$. -/
noncomputable instance instPreLambdaRing : PreLambdaRing BinomialRat where
  lambda n x := toRat.symm (PowerSeries.coeff n (binomSeries (toRat x)))
  lambda_zero x := by rw [coeff_zero_binomSeries]; exact map_one toRat.symm
  lambda_one x := by rw [coeff_one_binomSeries, RingEquiv.symm_apply_apply]
  lambda_add n x y := by
    have hmul : binomSeries (toRat (x + y)) = binomSeries (toRat x) * binomSeries (toRat y) := by
      rw [map_add, binomSeries_def, binomSeries_def, binomSeries_def,
        ← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.subst_mul PowerSeries.HasSubst.log]
    rw [hmul, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ map_mul toRat.symm _ _

/-- At $x = 1 \in \mathrm{BinomialRat}$, $\lambda_t(1) = 1 + t$. -/
theorem lambdaSeries_one : lambdaSeries (1 : BinomialRat) = 1 + PowerSeries.X := by
  ext n
  rw [coeff_lambdaSeries]
  have h1 : binomSeries (toRat (1 : BinomialRat)) = 1 + PowerSeries.X := by
    rw [map_one, binomSeries_def, PowerSeries.rescale_one, RingHom.id_apply,
      PowerSeries.subst_exp_log]
  change toRat.symm.toRingHom (PowerSeries.coeff n (binomSeries (toRat (1 : BinomialRat)))) = _
  rw [h1, ← PowerSeries.coeff_map, map_add, map_one, PowerSeries.map_X]

/-- At $x = 1 \in \mathrm{BinomialRat}$, $\lambda^k(1) = 0$ for all $k \ge 2$. -/
theorem lambda_one_eq_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) : lambda k (1 : BinomialRat) = 0 := by
  rw [← coeff_lambdaSeries, lambdaSeries_one, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- On `BinomialRat`, $S^2(1) = 1$. -/
theorem symOp_two_one : symOp 2 (1 : BinomialRat) = 1 := by
  rw [symOp_two, lambda_one_eq_zero_of_two_le le_rfl, one_pow, sub_zero]

/-- On `BinomialRat`, $S^{(2)}(1) = 1$. -/
theorem schurProjector_indiscrete_two_one :
    schurProjector (Nat.Partition.indiscrete 2) (1 : BinomialRat) = 1 := by
  rw [schurProjector_indiscrete_two, symOp_two_one]

/-- On `BinomialRat`, $S^{(1,1)}(1) = 0$. -/
theorem schurProjector_ones_two_one :
    schurProjector (TauCeti.Nat.Partition.ones 2) (1 : BinomialRat) = 0 := by
  rw [schurProjector_ones_two, lambda_one_eq_zero_of_two_le le_rfl]

/-- Positive witness: `schurProjector (Nat.Partition.indiscrete 2) 1 ≠ 0` on `BinomialRat`. -/
theorem schurProjector_indiscrete_two_one_ne_zero :
    schurProjector (Nat.Partition.indiscrete 2) (1 : BinomialRat) ≠ 0 := by
  rw [schurProjector_indiscrete_two_one]; exact one_ne_zero

/-- Separation witness: symmetric and alternating Schur projectors at $n = 2$ disagree at $1$. -/
theorem schurProjector_indiscrete_two_ne_ones_two :
    schurProjector (Nat.Partition.indiscrete 2) (1 : BinomialRat) ≠
      schurProjector (TauCeti.Nat.Partition.ones 2) (1 : BinomialRat) := by
  rw [schurProjector_indiscrete_two_one, schurProjector_ones_two_one]; exact one_ne_zero

/-- Sharpness witness for `adamsCycleProd_indiscrete`: at $n = 0$, $\psi_1(1) \neq \psi^0(1)$. -/
theorem adamsCycleProd_zero_dim_ne_adamsOp_zero :
    adamsCycleProd (1 : Equiv.Perm (Fin 0)) (1 : BinomialRat) ≠ adamsOp 0 (1 : BinomialRat) := by
  rw [adamsCycleProd_one, pow_zero, adamsOp_zero]; exact one_ne_zero

end BinomialRat

end Witnesses

end PreLambdaRing
