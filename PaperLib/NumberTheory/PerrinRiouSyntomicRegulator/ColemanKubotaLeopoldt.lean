module

public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.AmiceIwasawaAlgebra
public import PaperLib.NumberTheory.PerrinRiouSyntomicRegulator.KerPsiTwists
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Coleman Logarithmic Regulator, Mazur Cyclotomic Reciprocity, and Gauss-Sum Twists

This module develops the Coleman logarithmic regulator and Coates–Wiles homomorphisms, proves
self-contained Bernoulli / Kubota–Leopoldt $p$-adic $L$-value reciprocity on Mazur's cyclotomic
unit $g_c(X) = ((1 + X)^c - 1)/X$, and establishes the finite-character Gauss-sum twist theorem
and general-modulus Gauss-sum inversion:

* **Coleman logarithmic regulator and Coates–Wiles homomorphisms**: for formal power series
  $g \in \mathbb{Q}_p\llbracket X \rrbracket$ with $g(0) \neq 0$, the Coleman logarithm
  `colemanLogSeries g` $= \log(g / g(0))$, the Coates–Wiles homomorphisms
  $\delta_k(g) = \partial^k(\log(g/g(0)))|_{X=0}$ (`coatesWilesHom`), and the Frobenius-corrected
  operator `colemanBigLog p g` $= (1 - p^{-1}\varphi)\log(g/g(0))$ are multiplicative homomorphisms
  whose evaluation at $X = 0$ introduces the Euler factor $(1 - p^{k-1})$.
* **Mazur cyclotomic unit and Bernoulli / Kubota–Leopoldt reciprocity**: for any unit
  $c \in \mathbb{Z}_p^\times$, the integral power series
  `mazurCyclotomicUnit c` $= ((1 + X)^c - 1)/X \in \mathbb{Z}_p\llbracket X \rrbracket^\times$
  satisfies under logarithmic coordinates
  $t \frac{d}{dt}\Phi_{\exp}(\log(g_c/c)) = B'(c t) - B'(t)$, yielding $\delta_1(g_c) = (c-1)/2$,
  $\delta_k(g_c) = (c^k - 1) B_k / k$ for all $k \ge 2$,
  $(\partial \widetilde{\log}(g_c))(0) = 0$, and
  $(\partial^k \widetilde{\log}(g_c))(0) = (1 - p^{k-1})(c^k - 1) B_k / k$ for all $k \ge 2$.
* **Finite-character Gauss-sum twist and inversion**: for any primitive $N$-th root of unity
  $\zeta$ in a commutative ring $L$ and Dirichlet character $\eta \bmod N$, the Gauss-twisted root
  sum (`gaussTwistSum`) satisfies the exact Dirac/binomial moment identity with factor
  $\tau(\eta^{-1}, \psi_\zeta)$, together with general-modulus Gauss-sum inversion
  $\tau(\chi, e)\tau(\chi^{-1}, e^{-1}) = N$ for primitive characters over any integral domain $L$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* R. Coleman (1979), *Division values in local fields*, Invent. Math. 53, 91–116.
* J. Coates and A. Wiles (1977), *On the conjecture of Birch and Swinnerton-Dyer*,
  Invent. Math. 39, 223–251.
* B. Perrin-Riou (1994), *Théorie d'Iwasawa des représentations $p$-adiques sur un corps local*,
  Invent. Math. 115, 81–161.
* P. Colmez (1998), *Théorie d'Iwasawa des représentations de de Rham d'un corps local*,
  Ann. of Math. (2) 148, 485–571.
-/

public section

noncomputable section

open scoped PowerSeries Polynomial
open PowerSeries

namespace SyntomicRegulator

/-! ### Coleman logarithmic regulator and Coates–Wiles homomorphisms -/

section ColemanRegulator

/-- The formal Coleman logarithm $\log(g(X) / g(0)) \in \mathbb{Q}_p\llbracket X \rrbracket$. -/
def colemanLogSeries {p : ℕ} [Fact p.Prime] (g : ℚ_[p]⟦X⟧) : ℚ_[p]⟦X⟧ :=
  (PowerSeries.log ℚ_[p]).subst (PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g - 1)

theorem colemanLogSeries_def {p : ℕ} [Fact p.Prime] (g : ℚ_[p]⟦X⟧) :
    colemanLogSeries g =
      (PowerSeries.log ℚ_[p]).subst (PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g - 1) := by
  rfl

theorem colemanLogSeries_eq_logOf {p : ℕ} [Fact p.Prime] (g : ℚ_[p]⟦X⟧) :
    colemanLogSeries g = PowerSeries.logOf (PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g) := by
  rw [colemanLogSeries_def, PowerSeries.logOf_eq]

@[simp]
theorem constantCoeff_colemanLogSeries {p : ℕ} [Fact p.Prime] {g : ℚ_[p]⟦X⟧}
    (hg : PowerSeries.constantCoeff g ≠ 0) :
    PowerSeries.constantCoeff (colemanLogSeries g) = 0 := by
  rw [colemanLogSeries_eq_logOf]
  exact PowerSeries.constantCoeff_logOf (by simp [hg])

/-- Cyclotomic logarithmic derivative identity: for any $g \in \mathbb{Q}_p\llbracket X \rrbracket$
with $g(0) \neq 0$, $g \cdot \partial(\log(g / g(0))) = \partial g$. -/
theorem mahlerDerivation_colemanLogSeries {p : ℕ} [Fact p.Prime] {g : ℚ_[p]⟦X⟧}
    (hg : PowerSeries.constantCoeff g ≠ 0) :
    g * PowerSeries.mahlerDerivation ℚ_[p] (colemanLogSeries g) =
      PowerSeries.mahlerDerivation ℚ_[p] g := by
  set g₀ : ℚ_[p]⟦X⟧ := PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g
  have hg₀ : PowerSeries.constantCoeff g₀ = 1 := by simp [g₀, hg]
  have hlog : d⁄dX (PowerSeries.logOf g₀) * g₀ = d⁄dX g₀ := by
    rw [← PowerSeries.logDeriv_def]
    exact PowerSeries.logDeriv_mul g₀ hg₀
  have hderiv_g₀ : d⁄dX g₀ = PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * d⁄dX g := by
    simp [g₀]
  rw [colemanLogSeries_eq_logOf, PowerSeries.mahlerDerivation_apply,
    PowerSeries.mahlerDerivation_apply]
  have hmul : PowerSeries.C (PowerSeries.constantCoeff g) * (d⁄dX (PowerSeries.logOf g₀) * g₀) =
      PowerSeries.C (PowerSeries.constantCoeff g) * d⁄dX g₀ :=
    congrArg (PowerSeries.C (PowerSeries.constantCoeff g) * ·) hlog
  have hCg : PowerSeries.C (PowerSeries.constantCoeff g) *
      PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have hL : PowerSeries.C (PowerSeries.constantCoeff g) * (d⁄dX (PowerSeries.logOf g₀) * g₀) =
      g * d⁄dX (PowerSeries.logOf g₀) := by
    change PowerSeries.C (PowerSeries.constantCoeff g) *
      (d⁄dX (PowerSeries.logOf g₀) * (PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g)) = _
    calc
      PowerSeries.C (PowerSeries.constantCoeff g) *
          (d⁄dX (PowerSeries.logOf g₀) * (PowerSeries.C (PowerSeries.constantCoeff g)⁻¹ * g))
          = (PowerSeries.C (PowerSeries.constantCoeff g) *
              PowerSeries.C (PowerSeries.constantCoeff g)⁻¹) * (g * d⁄dX (PowerSeries.logOf g₀)) :=
            by ring
      _ = g * d⁄dX (PowerSeries.logOf g₀) := by rw [hCg, one_mul]
  have hR : PowerSeries.C (PowerSeries.constantCoeff g) * d⁄dX g₀ = d⁄dX g := by
    rw [hderiv_g₀, ← mul_assoc, hCg, one_mul]
  rw [hL, hR] at hmul
  calc
    g * ((1 + PowerSeries.X) * d⁄dX (PowerSeries.logOf g₀))
        = (1 + PowerSeries.X) * (g * d⁄dX (PowerSeries.logOf g₀)) := by ring
    _ = (1 + PowerSeries.X) * d⁄dX g := by rw [hmul]

/-- Multiplicativity of the Coleman logarithm:
$\log((g_1 g_2)/(g_1(0) g_2(0))) = \log(g_1/g_1(0)) + \log(g_2/g_2(0))$. -/
theorem colemanLogSeries_mul {p : ℕ} [Fact p.Prime] {g₁ g₂ : ℚ_[p]⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ ≠ 0) (hg₂ : PowerSeries.constantCoeff g₂ ≠ 0) :
    colemanLogSeries (g₁ * g₂) = colemanLogSeries g₁ + colemanLogSeries g₂ := by
  rw [colemanLogSeries_eq_logOf, colemanLogSeries_eq_logOf, colemanLogSeries_eq_logOf]
  have hprod : PowerSeries.C (PowerSeries.constantCoeff (g₁ * g₂))⁻¹ * (g₁ * g₂) =
      (PowerSeries.C (PowerSeries.constantCoeff g₁)⁻¹ * g₁) *
        (PowerSeries.C (PowerSeries.constantCoeff g₂)⁻¹ * g₂) := by
    rw [map_mul, mul_inv, map_mul]; ring
  rw [hprod]
  exact PowerSeries.logOf_mul (by simp [hg₁]) (by simp [hg₂])

/-- The $k$-th Coates–Wiles homomorphism $\delta_k(g) = (\partial^k \log(g/g(0)))(0)$. -/
def coatesWilesHom (p : ℕ) [Fact p.Prime] (k : ℕ) (g : ℚ_[p]⟦X⟧) : ℚ_[p] :=
  PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation ℚ_[p])^[k] (colemanLogSeries g))

theorem coatesWilesHom_def (p : ℕ) [Fact p.Prime] (k : ℕ) (g : ℚ_[p]⟦X⟧) :
    coatesWilesHom p k g =
      PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation ℚ_[p])^[k] (colemanLogSeries g)) := by rfl

@[simp]
theorem coatesWilesHom_zero (p : ℕ) [Fact p.Prime] {g : ℚ_[p]⟦X⟧}
    (hg : PowerSeries.constantCoeff g ≠ 0) :
    coatesWilesHom p 0 g = 0 := by
  simp [coatesWilesHom_def, constantCoeff_colemanLogSeries hg]

private theorem iterate_mahlerDerivation_add {R : Type*} [CommRing R] (k : ℕ) (f₁ f₂ : R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[k] (f₁ + f₂) =
      (PowerSeries.mahlerDerivation R)^[k] f₁ + (PowerSeries.mahlerDerivation R)^[k] f₂ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private theorem iterate_mahlerDerivation_sub {R : Type*} [CommRing R] (k : ℕ) (f₁ f₂ : R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[k] (f₁ - f₂) =
      (PowerSeries.mahlerDerivation R)^[k] f₁ - (PowerSeries.mahlerDerivation R)^[k] f₂ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private theorem iterate_mahlerDerivation_smul {R : Type*} [CommRing R] (k : ℕ) (c : R)
    (f : R⟦X⟧) :
    (PowerSeries.mahlerDerivation R)^[k] (c • f) =
      c • (PowerSeries.mahlerDerivation R)^[k] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, (PowerSeries.mahlerDerivation R).map_smul,
      Function.iterate_succ_apply']

/-- Group-homomorphism law for Coates–Wiles homomorphisms:
$\delta_k(g_1 g_2) = \delta_k(g_1) + \delta_k(g_2)$. -/
theorem coatesWilesHom_mul (p : ℕ) [Fact p.Prime] (k : ℕ) {g₁ g₂ : ℚ_[p]⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ ≠ 0) (hg₂ : PowerSeries.constantCoeff g₂ ≠ 0) :
    coatesWilesHom p k (g₁ * g₂) = coatesWilesHom p k g₁ + coatesWilesHom p k g₂ := by
  rw [coatesWilesHom_def, colemanLogSeries_mul hg₁ hg₂, iterate_mahlerDerivation_add, map_add]
  rfl

/-- The Frobenius-corrected Coleman regulator operator
$\widetilde{\log}(g) = (1 - p^{-1}\varphi)\log(g / g(0)) \in \mathbb{Q}_p\llbracket X \rrbracket$.
-/
def colemanBigLog (p : ℕ) [Fact p.Prime] (g : ℚ_[p]⟦X⟧) : ℚ_[p]⟦X⟧ :=
  colemanLogSeries g - (p : ℚ_[p])⁻¹ • frobSeries p ℚ_[p] (colemanLogSeries g)

theorem colemanBigLog_def (p : ℕ) [Fact p.Prime] (g : ℚ_[p]⟦X⟧) :
    colemanBigLog p g =
      colemanLogSeries g - (p : ℚ_[p])⁻¹ • frobSeries p ℚ_[p] (colemanLogSeries g) := by rfl

/-- Evaluation of $\partial^k((1 - p^{-1}\varphi)\log(g/g(0)))$ at $X = 0$ introduces the Euler
factor $(1 - p^{k - 1})$ multiplying the Coates–Wiles homomorphism $\delta_k(g)$. -/
theorem constantCoeff_iterate_mahlerDerivation_colemanBigLog (p : ℕ) [Fact p.Prime] (k : ℕ)
    (g : ℚ_[p]⟦X⟧) :
    PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation ℚ_[p])^[k] (colemanBigLog p g)) =
      (1 - (p : ℚ_[p]) ^ (k : ℤ) * (p : ℚ_[p])⁻¹) * coatesWilesHom p k g := by
  rw [colemanBigLog_def, iterate_mahlerDerivation_sub, iterate_mahlerDerivation_smul,
    iterate_mahlerDerivation_frobSeries, smul_smul, map_sub, PowerSeries.constantCoeff_smul,
    constantCoeff_frobSeries, coatesWilesHom_def, smul_eq_mul, zpow_natCast]
  ring

theorem constantCoeff_iterate_mahlerDerivation_colemanBigLog_of_pos (p : ℕ) [hp : Fact p.Prime]
    {k : ℕ} (hk : 1 ≤ k) (g : ℚ_[p]⟦X⟧) :
    PowerSeries.constantCoeff ((PowerSeries.mahlerDerivation ℚ_[p])^[k] (colemanBigLog p g)) =
      (1 - (p : ℚ_[p]) ^ (k - 1)) * coatesWilesHom p k g := by
  rw [constantCoeff_iterate_mahlerDerivation_colemanBigLog]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Nat.add_sub_cancel, zpow_natCast, pow_succ, mul_assoc, mul_inv_cancel₀ hpne, mul_one]

/-! ### Mazur cyclotomic unit and Bernoulli / Kubota–Leopoldt reciprocity -/

section MazurCyclotomicReciprocity

variable {p : ℕ} [hp : Fact p.Prime]

/-- Mazur's cyclotomic unit power series $g_c(X) = ((1 + X)^c - 1) / X = \sum_{n \ge 0}
\binom{c}{n + 1} X^n \in \mathbb{Z}_p\llbracket X \rrbracket$ for $c \in \mathbb{Z}_p^\times$. -/
def mazurCyclotomicUnit (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1)

@[simp]
theorem coeff_mazurCyclotomicUnit (c : ℤ_[p]ˣ) (n : ℕ) :
    PowerSeries.coeff n (mazurCyclotomicUnit c) = Ring.choose (c : ℤ_[p]) (n + 1) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_mazurCyclotomicUnit (c : ℤ_[p]ˣ) :
    PowerSeries.constantCoeff (mazurCyclotomicUnit c) = (c : ℤ_[p]) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mazurCyclotomicUnit, zero_add,
    Ring.choose_one_right]

/-- Defining polynomial identity $X \cdot g_c(X) = (1 + X)^c - 1$ for Mazur's cyclotomic unit. -/
theorem mul_X_mazurCyclotomicUnit (c : ℤ_[p]ˣ) :
    PowerSeries.X * mazurCyclotomicUnit c =
      PowerSeries.binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.binomialSeries]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mazurCyclotomicUnit, map_sub,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), sub_zero]
    simp [PowerSeries.binomialSeries]

/-- Mazur's cyclotomic unit $g_c(X)$ is a unit in $\mathbb{Z}_p\llbracket X \rrbracket$. -/
theorem isUnit_mazurCyclotomicUnit (c : ℤ_[p]ˣ) : IsUnit (mazurCyclotomicUnit c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mazurCyclotomicUnit]
  exact c.isUnit

private theorem map_binomialSeries_padicInt (c : ℤ_[p]) :
    PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (PowerSeries.binomialSeries ℤ_[p] c) =
      PowerSeries.binomialSeries ℚ_[p] (c : ℚ_[p]) := by
  ext n
  rw [PowerSeries.coeff_map]
  simp only [PowerSeries.binomialSeries, PowerSeries.coeff_mk, smul_eq_mul, mul_one]
  exact Ring.map_choose (algebraMap ℤ_[p] ℚ_[p]) c n

private theorem expCoordEquiv_X {A : Type*} [CommRing A] [Algebra ℚ A] :
    expCoordEquiv A PowerSeries.X = PowerSeries.exp A - 1 := by
  have h := expCoordEquiv_one_add_X (A := A)
  rw [map_add, map_one] at h
  exact eq_sub_of_add_eq' h

private theorem coeff_iterate_derivative {A : Type*} [CommRing A] (k : ℕ) (f : A⟦X⟧) :
    ∀ n : ℕ, PowerSeries.coeff n ((d⁄dX)^[k] f) =
      ((n + k).descFactorial k : A) * PowerSeries.coeff (n + k) f := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (n + 1)]
    have hdesc : (n + (k + 1)).descFactorial (k + 1) =
        (n + 1) * (n + 1 + k).descFactorial k := by
      have h1 : n + (k + 1) = n + 1 + k := by omega
      rw [h1, Nat.descFactorial_succ]
      have h2 : n + 1 + k - k = n + 1 := by omega
      rw [h2, mul_comm]
    have hadd : n + 1 + k = n + (k + 1) := by omega
    rw [hdesc, Nat.cast_mul, hadd, Nat.cast_add, Nat.cast_one]
    ring

private theorem constantCoeff_iterate_derivative {A : Type*} [CommRing A] (k : ℕ) (f : A⟦X⟧) :
    PowerSeries.constantCoeff ((d⁄dX)^[k] f) = (k.factorial : A) * PowerSeries.coeff k f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self]

private theorem coeff_bernoulli'PowerSeries_padic (n : ℕ) :
    PowerSeries.coeff n (bernoulli'PowerSeries ℚ_[p]) =
      ((bernoulli' n : ℚ_[p]) / (n.factorial : ℚ_[p])) := by
  simp only [bernoulli'PowerSeries, PowerSeries.coeff_mk]
  rw [map_div₀, map_natCast, eq_ratCast]

/-- Logarithmic-coordinate differential identity for Mazur's cyclotomic unit:
$t \frac{d}{dt}\Phi_{\exp}(\log(g_c / c)) = B'(c t) - B'(t)$, where
$B'(t) = \frac{t e^t}{e^t - 1} = \sum_{n \ge 0} \frac{B'_n}{n!} t^n$. -/
theorem X_mul_derivative_expCoordEquiv_colemanLogSeries_mazurCyclotomicUnit (c : ℤ_[p]ˣ) :
    PowerSeries.X *
        d⁄dX (expCoordEquiv ℚ_[p]
          (colemanLogSeries (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
            (mazurCyclotomicUnit c)))) =
      PowerSeries.rescale ((c : ℤ_[p]) : ℚ_[p]) (bernoulli'PowerSeries ℚ_[p]) -
        bernoulli'PowerSeries ℚ_[p] := by
  set cQ : ℚ_[p] := ((c : ℤ_[p]) : ℚ_[p])
  set g : ℚ_[p]⟦X⟧ := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)
  set H : ℚ_[p]⟦X⟧ := expCoordEquiv ℚ_[p] g
  set L : ℚ_[p]⟦X⟧ := expCoordEquiv ℚ_[p] (colemanLogSeries g)
  set E : ℚ_[p]⟦X⟧ := PowerSeries.exp ℚ_[p]
  set Ec : ℚ_[p]⟦X⟧ := PowerSeries.rescale cQ E
  set B' : ℚ_[p]⟦X⟧ := bernoulli'PowerSeries ℚ_[p]
  set B'c : ℚ_[p]⟦X⟧ := PowerSeries.rescale cQ B'
  have hcQ : cQ ≠ 0 := PadicInt.coe_ne_zero.mpr c.ne_zero
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_mazurCyclotomicUnit]
    exact hcQ
  have hXg : PowerSeries.X * g = PowerSeries.binomialSeries ℚ_[p] cQ - 1 := by
    have h := congrArg (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) (mul_X_mazurCyclotomicUnit c)
    rw [map_mul, PowerSeries.map_X, map_sub, map_one, map_binomialSeries_padicInt] at h
    exact h
  have hbin : expCoordEquiv ℚ_[p] (PowerSeries.binomialSeries ℚ_[p] cQ) = Ec := by
    rw [expCoordEquiv_apply, binomialSeries_subst_exp_sub_one]
  have hEH : (E - 1) * H = Ec - 1 := by
    have h := congrArg (expCoordEquiv ℚ_[p]) hXg
    rw [map_mul, expCoordEquiv_X, map_sub, map_one, hbin] at h
    exact h
  have hHL : H * d⁄dX L = d⁄dX H := by
    have h := congrArg (expCoordEquiv ℚ_[p]) (mahlerDerivation_colemanLogSeries hg0)
    rw [map_mul, expCoordEquiv_mahlerDerivation, expCoordEquiv_mahlerDerivation] at h
    exact h
  have hdEH : E * H + (E - 1) * d⁄dX H = PowerSeries.C cQ * Ec := by
    have h := congrArg d⁄dX hEH
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, sub_zero,
      PowerSeries.derivative_exp, map_sub, Derivation.map_one_eq_zero, sub_zero,
      PowerSeries.derivative_rescale, PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul] at h
    simpa [mul_comm, add_comm] using h
  have hB' : B' * (E - 1) = PowerSeries.X * E := bernoulli'PowerSeries_mul_exp_sub_one ℚ_[p]
  have hB'c : B'c * (Ec - 1) = PowerSeries.C cQ * PowerSeries.X * Ec := by
    have h := congrArg (PowerSeries.rescale cQ) hB'
    rw [map_mul, map_sub, map_one, map_mul, PowerSeries.rescale_X] at h
    exact h
  have hmul : (Ec - 1) * (PowerSeries.X * d⁄dX L) = (Ec - 1) * (B'c - B') := by
    have h1 : (Ec - 1) * d⁄dX L = (E - 1) * d⁄dX H := by
      rw [← hEH, mul_assoc, hHL]
    have h2 : (E - 1) * d⁄dX H = PowerSeries.C cQ * Ec - E * H :=
      eq_sub_of_add_eq' hdEH
    calc
      (Ec - 1) * (PowerSeries.X * d⁄dX L)
          = PowerSeries.X * ((Ec - 1) * d⁄dX L) := by ring
      _ = PowerSeries.X * (PowerSeries.C cQ * Ec - E * H) := by rw [h1, h2]
      _ = (PowerSeries.C cQ * PowerSeries.X * Ec) - (PowerSeries.X * E) * H := by ring
      _ = B'c * (Ec - 1) - (B' * (E - 1)) * H := by rw [hB'c, hB']
      _ = B'c * (Ec - 1) - B' * ((E - 1) * H) := by ring
      _ = B'c * (Ec - 1) - B' * (Ec - 1) := by rw [hEH]
      _ = (Ec - 1) * (B'c - B') := by ring
  have hEc_ne : Ec - 1 ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp only [Ec, E, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, map_zero, sub_zero, Nat.factorial_one,
      Nat.cast_one, div_one, map_one, pow_one, mul_one] at h1
    exact hcQ h1
  exact mul_left_cancel₀ hEc_ne hmul

private theorem coatesWilesHom_mazurCyclotomicUnit_pos (c : ℤ_[p]ˣ) {k : ℕ} (hk : 1 ≤ k) :
    coatesWilesHom p k (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)) =
      (((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (bernoulli' k : ℚ_[p]) / (k : ℚ_[p]) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  set g : ℚ_[p]⟦X⟧ := PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)
  set L : ℚ_[p]⟦X⟧ := expCoordEquiv ℚ_[p] (colemanLogSeries g)
  set cQ : ℚ_[p] := ((c : ℤ_[p]) : ℚ_[p])
  have hCW : coatesWilesHom p (m + 1) g =
      (((m + 1).factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff (m + 1) L := by
    rw [coatesWilesHom_def, ← constantCoeff_expCoordEquiv,
      expCoordEquiv_iterate_mahlerDerivation, constantCoeff_iterate_derivative]
  have hX : ((m + 1 : ℕ) : ℚ_[p]) * PowerSeries.coeff (m + 1) L =
      cQ ^ (m + 1) * ((bernoulli' (m + 1) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p])) -
        (bernoulli' (m + 1) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p]) := by
    have h0 := congrArg (PowerSeries.coeff (m + 1))
      (X_mul_derivative_expCoordEquiv_colemanLogSeries_mazurCyclotomicUnit c)
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub,
      PowerSeries.coeff_rescale, coeff_bernoulli'PowerSeries_padic] at h0
    rw [Nat.cast_add, Nat.cast_one, mul_comm]
    exact h0
  have hLHS : (((m + 1).factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff (m + 1) L =
      ((m.factorial : ℕ) : ℚ_[p]) * (((m + 1 : ℕ) : ℚ_[p]) * PowerSeries.coeff (m + 1) L) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  have hm_ne : ((m + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [hCW, hLHS, hX]
  have hfact_div : ((m.factorial : ℕ) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p]) =
      ((m + 1 : ℕ) : ℚ_[p])⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hmf_ne : ((m.factorial : ℕ) : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm_ne, hmf_ne]
  calc
    ((m.factorial : ℕ) : ℚ_[p]) *
        (cQ ^ (m + 1) * ((bernoulli' (m + 1) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p])) -
          (bernoulli' (m + 1) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p]))
        = (cQ ^ (m + 1) - 1) * (bernoulli' (m + 1) : ℚ_[p]) *
            (((m.factorial : ℕ) : ℚ_[p]) / (((m + 1).factorial : ℕ) : ℚ_[p])) := by ring
    _ = (cQ ^ (m + 1) - 1) * (bernoulli' (m + 1) : ℚ_[p]) * ((m + 1 : ℕ) : ℚ_[p])⁻¹ := by
          rw [hfact_div]
    _ = (cQ ^ (m + 1) - 1) * (bernoulli' (m + 1) : ℚ_[p]) / ((m + 1 : ℕ) : ℚ_[p]) := by
          rw [div_eq_mul_inv]

/-- First Coates–Wiles value of Mazur's cyclotomic unit: $\delta_1(g_c) = (c - 1)/2$. -/
theorem coatesWilesHom_one_mazurCyclotomicUnit (c : ℤ_[p]ˣ) :
    coatesWilesHom p 1 (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)) =
      (((c : ℤ_[p]) : ℚ_[p]) - 1) / 2 := by
  rw [coatesWilesHom_mazurCyclotomicUnit_pos c le_rfl, bernoulli'_one]
  push_cast
  ring

/-- Higher Coates–Wiles values of Mazur's cyclotomic unit: for every $k \ge 2$,
$\delta_k(g_c) = (c^k - 1) B_k / k$. -/
theorem coatesWilesHom_mazurCyclotomicUnit (c : ℤ_[p]ˣ) {k : ℕ} (hk : 2 ≤ k) :
    coatesWilesHom p k (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)) =
      (((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (bernoulli k : ℚ_[p]) / k := by
  rw [coatesWilesHom_mazurCyclotomicUnit_pos c (by omega),
    ← bernoulli_eq_bernoulli'_of_ne_one (by omega : k ≠ 1)]

/-- Kubota–Leopoldt $p$-adic $L$-value reciprocity on Mazur's cyclotomic unit: for every
$c \in \mathbb{Z}_p^\times$ and $k \ge 2$,
$(\partial^k \widetilde{\log}(g_c))(0) = (1 - p^{k-1})(c^k - 1) B_k / k$. -/
theorem colemanBigLog_mazurCyclotomicUnit_value (c : ℤ_[p]ˣ) {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation ℚ_[p])^[k]
          (colemanBigLog p
            (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)))) =
      (1 - (p : ℚ_[p]) ^ (k - 1)) * (((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) *
        (bernoulli k : ℚ_[p]) / k := by
  rw [constantCoeff_iterate_mahlerDerivation_colemanBigLog_of_pos p (by omega),
    coatesWilesHom_mazurCyclotomicUnit c hk]
  ring

/-- Vanishing of the first Frobenius-corrected Coleman derivative on Mazur's cyclotomic unit:
$(\partial \widetilde{\log}(g_c))(0) = 0$ for every $c \in \mathbb{Z}_p^\times$. -/
theorem colemanBigLog_mazurCyclotomicUnit_one (c : ℤ_[p]ˣ) :
    PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation ℚ_[p])^[1]
          (colemanBigLog p
            (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)))) = 0 := by
  rw [constantCoeff_iterate_mahlerDerivation_colemanBigLog_of_pos p le_rfl]
  simp

/-- Concrete $k = 2$ specialization of Kubota–Leopoldt reciprocity ($B_2 = 1/6$):
$(\partial^2 \widetilde{\log}(g_c))(0) = (1 - p)(c^2 - 1) / 12$. -/
theorem colemanBigLog_mazurCyclotomicUnit_two (c : ℤ_[p]ˣ) :
    PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation ℚ_[p])^[2]
          (colemanBigLog p
            (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)))) =
      (1 - (p : ℚ_[p])) * (((c : ℤ_[p]) : ℚ_[p]) ^ 2 - 1) / 12 := by
  rw [colemanBigLog_mazurCyclotomicUnit_value c le_rfl, bernoulli_two]
  push_cast
  ring

end MazurCyclotomicReciprocity

/-- Non-vacuity witness for Kubota–Leopoldt reciprocity at $k = 2$: for every prime $p$, the unit
$c = 1 + p \in \mathbb{Z}_p^\times$ yields
$(\partial^2 \widetilde{\log}(g_{1+p}))(0) = (1 - p)((1 + p)^2 - 1)/12 \neq 0$ in $\mathbb{Q}_p$.
-/
theorem colemanBigLog_mazurCyclotomicUnit_two_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ c : ℤ_[p]ˣ, (c : ℤ_[p]) = 1 + (p : ℤ_[p]) ∧
      PowerSeries.constantCoeff
          ((PowerSeries.mahlerDerivation ℚ_[p])^[2]
            (colemanBigLog p
              (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)))) =
        (1 - (p : ℚ_[p])) * ((1 + (p : ℚ_[p])) ^ 2 - 1) / 12 ∧
      PowerSeries.constantCoeff
          ((PowerSeries.mahlerDerivation ℚ_[p])^[2]
            (colemanBigLog p
              (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)))) ≠ 0 := by
  rcases kerPsiTwists_dirac_witness p with ⟨c, hc_int, -⟩
  have hc_val : ((c : ℤ_[p]) : ℚ_[p]) = 1 + (p : ℚ_[p]) := by
    rw [hc_int]; push_cast; rfl
  have heq : PowerSeries.constantCoeff
        ((PowerSeries.mahlerDerivation ℚ_[p])^[2]
          (colemanBigLog p
            (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurCyclotomicUnit c)))) =
      (1 - (p : ℚ_[p])) * ((1 + (p : ℚ_[p])) ^ 2 - 1) / 12 := by
    rw [colemanBigLog_mazurCyclotomicUnit_two c, hc_val]
  refine ⟨c, hc_int, heq, ?_⟩
  rw [heq]
  have hp1 : (1 : ℚ_[p]) - (p : ℚ_[p]) ≠ 0 := by
    intro h
    have hp_eq : (p : ℚ_[p]) = 1 := (sub_eq_zero.mp h).symm
    have : p = 1 := by exact_mod_cast hp_eq
    exact hp.out.ne_one this
  have hfac : (1 + (p : ℚ_[p])) ^ 2 - 1 ≠ 0 := by
    have hrew : (1 + (p : ℚ_[p])) ^ 2 - 1 = (p : ℚ_[p]) * ((p : ℚ_[p]) + 2) := by ring
    rw [hrew]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero) ?_
    have h2 : ((p + 2 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add] using h2
  exact div_ne_zero (mul_ne_zero hp1 hfac) (by norm_num)

end ColemanRegulator

/-! ### Finite-character Gauss-sum twist theorem and general-modulus inversion -/

section GaussSumTwist

/-- Additive character $\psi_\zeta : \mathbb{Z}/N\mathbb{Z} \to L$ sending $a \mapsto \zeta^a$
attached to a primitive $N$-th root of unity $\zeta \in L$. -/
def rootAddChar {L : Type*} [CommRing L] {N : ℕ} [NeZero N] (ζ : L)
    (hζ : IsPrimitiveRoot ζ N) : AddChar (ZMod N) L :=
  AddChar.zmodChar N hζ.pow_eq_one

@[simp]
theorem rootAddChar_apply {L : Type*} [CommRing L] {N : ℕ} [NeZero N] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (a : ZMod N) :
    rootAddChar ζ hζ a = ζ ^ a.val :=
  AddChar.zmodChar_apply hζ.pow_eq_one a

theorem rootAddChar_natCast {L : Type*} [CommRing L] {N : ℕ} [NeZero N] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (a : ℕ) :
    rootAddChar ζ hζ (a : ZMod N) = ζ ^ a :=
  AddChar.zmodChar_apply' hζ.pow_eq_one a

theorem rootAddChar_isPrimitive {L : Type*} [CommRing L] {N : ℕ} [NeZero N] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) :
    (rootAddChar ζ hζ).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root N hζ

/-- Gauss-twisted root sum $\sum_{a \in \mathbb{Z}/N\mathbb{Z}} \eta^{-1}(a)\,f(a)$ for a Dirichlet
character $\eta \bmod N$. -/
def gaussTwistSum {L : Type*} [CommRing L] (N : ℕ) [NeZero N] (η : DirichletCharacter L N)
    (f : ZMod N → L) : L :=
  ∑ a : ZMod N, η⁻¹ a * f a

theorem gaussTwistSum_def {L : Type*} [CommRing L] (N : ℕ) [NeZero N] (η : DirichletCharacter L N)
    (f : ZMod N → L) :
    gaussTwistSum N η f = ∑ a : ZMod N, η⁻¹ a * f a := by rfl

theorem gaussTwistSum_add {L : Type*} [CommRing L] (N : ℕ) [NeZero N] (η : DirichletCharacter L N)
    (f g : ZMod N → L) :
    gaussTwistSum N η (fun a ↦ f a + g a) = gaussTwistSum N η f + gaussTwistSum N η g := by
  simp only [gaussTwistSum_def, mul_add, Finset.sum_add_distrib]

theorem gaussTwistSum_sum {L : Type*} [CommRing L] {ι : Type*} (N : ℕ) [NeZero N]
    (η : DirichletCharacter L N) (s : Finset ι) (f : ι → ZMod N → L) :
    gaussTwistSum N η (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, gaussTwistSum N η (f i) := by
  simp only [gaussTwistSum_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact Dirac/binomial Gauss-sum twist identity: for any unit
$u \in (\mathbb{Z}/N\mathbb{Z})^\times$ and $c \in L$,
$\sum_{a \in \mathbb{Z}/N\mathbb{Z}} \eta^{-1}(a)\,c\,\zeta^{a u} =
\tau(\eta^{-1}, \psi_\zeta) \cdot c\,\eta(u)$. -/
theorem gaussTwistSum_pow_root {L : Type*} [CommRing L] {N : ℕ} [NeZero N] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (η : DirichletCharacter L N) (u : (ZMod N)ˣ) (c : L) :
    gaussTwistSum N η (fun a ↦ c * ζ ^ ((a * (u : ZMod N)).val)) =
      gaussSum η⁻¹ (rootAddChar ζ hζ) * (c * η u) := by
  have h1 : gaussTwistSum N η (fun a ↦ c * ζ ^ ((a * (u : ZMod N)).val)) =
      c * gaussSum η⁻¹ ((rootAddChar ζ hζ).mulShift (u : ZMod N)) := by
    rw [gaussTwistSum_def, gaussSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [AddChar.mulShift_apply, mul_comm (u : ZMod N) a, rootAddChar_apply]
    ring
  rw [h1, gaussSum_mulShift_eq, inv_inv]
  ring

/-- For a primitive Dirichlet character $\eta \bmod N$ over an integral domain $L$, the Gauss-sum
twist identity holds for every residue $u \in \mathbb{Z}/N\mathbb{Z}$ (unit or non-unit). -/
theorem gaussTwistSum_pow_root_of_isPrimitive {L : Type*} [CommRing L] [IsDomain L]
    {N : ℕ} [NeZero N] {ζ : L} (hζ : IsPrimitiveRoot ζ N) {η : DirichletCharacter L N}
    (hη : η.IsPrimitive) (u : ZMod N) (c : L) :
    gaussTwistSum N η (fun a ↦ c * ζ ^ ((a * u).val)) =
      gaussSum η⁻¹ (rootAddChar ζ hζ) * (c * η u) := by
  have h1 : gaussTwistSum N η (fun a ↦ c * ζ ^ ((a * u).val)) =
      c * gaussSum η⁻¹ ((rootAddChar ζ hζ).mulShift u) := by
    rw [gaussTwistSum_def, gaussSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [AddChar.mulShift_apply, mul_comm u a, rootAddChar_apply]
    ring
  rw [h1, gaussSum_mulShift_of_isPrimitive (rootAddChar ζ hζ) hη.inv u, inv_inv]
  ring

/-- The polynomial cyclotomic differential operator $\partial_{\mathrm{poly}}(P) = (1 + X) P'(X)$
on $L[X]$. -/
def polyMahlerDeriv (L : Type*) [CommRing L] : L[X] →ₗ[L] L[X] where
  toFun P := (1 + Polynomial.X) * Polynomial.derivative P
  map_add' P Q := by rw [map_add, mul_add]
  map_smul' c P := by rw [map_smul, mul_smul_comm, RingHom.id_apply]

theorem polyMahlerDeriv_apply {L : Type*} [CommRing L] (P : L[X]) :
    polyMahlerDeriv L P = (1 + Polynomial.X) * Polynomial.derivative P := by rfl

theorem coe_polyMahlerDeriv {L : Type*} [CommRing L] (P : L[X]) :
    ((polyMahlerDeriv L P : L[X]) : L⟦X⟧) = PowerSeries.mahlerDerivation L (P : L⟦X⟧) := by
  rw [polyMahlerDeriv_apply, PowerSeries.mahlerDerivation_apply]
  have hmul : (((1 + Polynomial.X) * Polynomial.derivative P : L[X]) : L⟦X⟧) =
      (1 + PowerSeries.X) * ((Polynomial.derivative P : L[X]) : L⟦X⟧) := by
    simp
  rw [hmul]
  congr 1
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_derivative, PowerSeries.coeff_derivative,
    Polynomial.coeff_coe]

theorem coe_iterate_polyMahlerDeriv {L : Type*} [CommRing L] (k : ℕ) (P : L[X]) :
    (((polyMahlerDeriv L)^[k] P : L[X]) : L⟦X⟧) =
      (PowerSeries.mahlerDerivation L)^[k] (P : L⟦X⟧) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_polyMahlerDeriv, ih]

theorem polyMahlerDeriv_one_add_X_pow {L : Type*} [CommRing L] (m : ℕ) :
    polyMahlerDeriv L ((1 + Polynomial.X : L[X]) ^ m) =
      Polynomial.C (m : L) * (1 + Polynomial.X : L[X]) ^ m := by
  rw [polyMahlerDeriv_apply, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one]
  cases m with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, Polynomial.C_eq_natCast, pow_succ']
    ring

theorem iterate_polyMahlerDeriv_one_add_X_pow {L : Type*} [CommRing L] (k m : ℕ) :
    (polyMahlerDeriv L)^[k] ((1 + Polynomial.X : L[X]) ^ m) =
      Polynomial.C ((m : L) ^ k) * (1 + Polynomial.X : L[X]) ^ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Polynomial.smul_eq_C_mul,
      (polyMahlerDeriv L).map_smul, polyMahlerDeriv_one_add_X_pow, Polynomial.smul_eq_C_mul,
      ← mul_assoc, ← map_mul, pow_succ]

private theorem iterate_polyMahlerDeriv_sum {L : Type*} [CommRing L] {ι : Type*} (k : ℕ)
    (s : Finset ι) (f : ι → L[X]) :
    (polyMahlerDeriv L)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (polyMahlerDeriv L)^[k] (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.iterate_succ_apply']

private theorem iterate_polyMahlerDeriv_C_mul {L : Type*} [CommRing L] (k : ℕ) (c : L)
    (P : L[X]) :
    (polyMahlerDeriv L)^[k] (Polynomial.C c * P) =
      Polynomial.C c * (polyMahlerDeriv L)^[k] P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Polynomial.smul_eq_C_mul,
      (polyMahlerDeriv L).map_smul, Polynomial.smul_eq_C_mul, Function.iterate_succ_apply']

private theorem root_pow_mul_eq {L : Type*} [CommRing L] {N : ℕ} [NeZero N] {ζ : L}
    (hζ : IsPrimitiveRoot ζ N) (a : ZMod N) (m : ℕ) :
    (ζ ^ a.val) ^ m = ζ ^ ((a * (m : ZMod N)).val) := by
  rw [← rootAddChar_apply hζ, ← rootAddChar_apply hζ]
  have h1 : (rootAddChar ζ hζ a) ^ m = rootAddChar ζ hζ (m • a) := by
    rw [AddChar.map_nsmul_eq_pow]
  rw [h1, nsmul_eq_mul, mul_comm]

private theorem eval_finset_sum_poly {L : Type*} [CommRing L] {ι : Type*} (s : Finset ι)
    (f : ι → L[X]) (x : L) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- Dirichlet-character twisted moment identity for finitely supported unit measures
$\sum_{i \in s} c_i \delta_{m_i}$: evaluating the Gauss-twisted root sum of $\partial^k P$ at
$\zeta^a - 1$ equals $\tau(\eta^{-1}, \psi_\zeta) \sum_{i \in s} c_i m_i^k \eta(m_i)$. -/
theorem gaussTwistSum_finset_measure {L : Type*} [CommRing L] {ι : Type*} {N : ℕ} [NeZero N]
    {ζ : L} (hζ : IsPrimitiveRoot ζ N) (η : DirichletCharacter L N)
    (s : Finset ι) (c : ι → L) (m : ι → ℕ)
    (hm : ∀ i ∈ s, IsUnit (m i : ZMod N)) (k : ℕ) :
    gaussTwistSum N η
        (fun a ↦
          ((polyMahlerDeriv L)^[k]
            (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
            (ζ ^ a.val - 1)) =
      gaussSum η⁻¹ (rootAddChar ζ hζ) * ∑ i ∈ s, c i * (m i : L) ^ k * η (m i : ZMod N) := by
  have heval : ∀ a : ZMod N,
      ((polyMahlerDeriv L)^[k]
          (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
          (ζ ^ a.val - 1) =
        ∑ i ∈ s, (c i * (m i : L) ^ k) * ζ ^ ((a * (m i : ZMod N)).val) := by
    intro a
    rw [iterate_polyMahlerDeriv_sum, eval_finset_sum_poly]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iterate_polyMahlerDeriv_C_mul, iterate_polyMahlerDeriv_one_add_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      add_sub_cancel, root_pow_mul_eq hζ a (m i), mul_assoc]
  simp_rw [heval]
  rw [gaussTwistSum_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hu := (hm i hi).unit_spec
  have htw := gaussTwistSum_pow_root hζ η (hm i hi).unit (c i * (m i : L) ^ k)
  rw [hu] at htw
  rw [htw]

/-- Variant of the Dirichlet-character twisted moment identity for primitive characters $\eta$ over
an integral domain $L$, without requiring $m_i$ to be coprime to $N$. -/
theorem gaussTwistSum_finset_measure_of_isPrimitive {L : Type*} [CommRing L] [IsDomain L]
    {ι : Type*} {N : ℕ} [NeZero N] {ζ : L} (hζ : IsPrimitiveRoot ζ N)
    {η : DirichletCharacter L N} (hη : η.IsPrimitive)
    (s : Finset ι) (c : ι → L) (m : ι → ℕ) (k : ℕ) :
    gaussTwistSum N η
        (fun a ↦
          ((polyMahlerDeriv L)^[k]
            (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
            (ζ ^ a.val - 1)) =
      gaussSum η⁻¹ (rootAddChar ζ hζ) * ∑ i ∈ s, c i * (m i : L) ^ k * η (m i : ZMod N) := by
  have heval : ∀ a : ZMod N,
      ((polyMahlerDeriv L)^[k]
          (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
          (ζ ^ a.val - 1) =
        ∑ i ∈ s, (c i * (m i : L) ^ k) * ζ ^ ((a * (m i : ZMod N)).val) := by
    intro a
    rw [iterate_polyMahlerDeriv_sum, eval_finset_sum_poly]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iterate_polyMahlerDeriv_C_mul, iterate_polyMahlerDeriv_one_add_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      add_sub_cancel, root_pow_mul_eq hζ a (m i), mul_assoc]
  simp_rw [heval]
  rw [gaussTwistSum_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaussTwistSum_pow_root_of_isPrimitive hζ hη (m i : ZMod N) (c i * (m i : L) ^ k)]

/-- General-modulus Gauss-sum inversion identity: for any primitive Dirichlet character
$\chi \bmod N$ and primitive additive character $e$ on $\mathbb{Z}/N\mathbb{Z}$ over an integral
domain $L$, $\tau(\chi, e)\,\tau(\chi^{-1}, e^{-1}) = N$. -/
theorem gaussSum_mul_gaussSum_inv_of_isPrimitive {L : Type*} [CommRing L] [IsDomain L]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter L N} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod N) L} (he : e.IsPrimitive) :
    gaussSum χ e * gaussSum χ⁻¹ e⁻¹ = (N : L) := by
  have h1 : gaussSum χ e * gaussSum χ⁻¹ e⁻¹ =
      ∑ x : ZMod N, gaussSum χ (e.mulShift x) * e⁻¹ x := by
    rw [show gaussSum χ⁻¹ e⁻¹ = ∑ x : ZMod N, χ⁻¹ x * e⁻¹ x from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [gaussSum_mulShift_of_isPrimitive e hχ x]
    ring
  rw [h1]
  have h2 : ∑ x : ZMod N, gaussSum χ (e.mulShift x) * e⁻¹ x =
      ∑ a : ZMod N, χ a * ∑ x : ZMod N, e (x * (a - 1)) := by
    simp only [gaussSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddChar.mulShift_apply, AddChar.inv_apply, mul_assoc]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h2]
  have h3 : ∀ a : ZMod N,
      ∑ x : ZMod N, e (x * (a - 1)) = if a = 1 then (N : L) else 0 := by
    intro a
    rw [AddChar.sum_mulShift (a - 1) he, ZMod.card]
    simp [sub_eq_zero]
  simp_rw [h3, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (1 : ZMod N)]
  simp

/-- Gauss-sum reciprocity factor with the same additive character:
$\tau(\chi, e)\,\tau(\chi^{-1}, e) = \chi(-1) \cdot N$. -/
theorem gaussSum_mul_gaussSum_inv_same_addChar {L : Type*} [CommRing L] [IsDomain L]
    {N : ℕ} [NeZero N] {χ : DirichletCharacter L N} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod N) L} (he : e.IsPrimitive) :
    gaussSum χ e * gaussSum χ⁻¹ e = χ (-1) * (N : L) := by
  have hsq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hinv_mul : χ⁻¹ (-1 : ZMod N) * χ (-1 : ZMod N) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  have hinv_neg : χ⁻¹ (-1 : ZMod N) = χ (-1 : ZMod N) := by
    calc
      χ⁻¹ (-1 : ZMod N) = (χ⁻¹ (-1 : ZMod N) * χ (-1 : ZMod N)) * χ (-1 : ZMod N) := by
        rw [mul_assoc, hsq, mul_one]
      _ = χ (-1 : ZMod N) := by rw [hinv_mul, one_mul]
  have hinv : gaussSum χ⁻¹ e⁻¹ = χ (-1) * gaussSum χ⁻¹ e := by
    rw [gaussSum_inv_right, hinv_neg]
  have h := gaussSum_mul_gaussSum_inv_of_isPrimitive hχ he
  rw [hinv] at h
  calc
    gaussSum χ e * gaussSum χ⁻¹ e
        = (χ (-1) * χ (-1)) * (gaussSum χ e * gaussSum χ⁻¹ e) := by rw [hsq, one_mul]
    _ = χ (-1) * (gaussSum χ e * (χ (-1) * gaussSum χ⁻¹ e)) := by ring
    _ = χ (-1) * (N : L) := by rw [h]

/-- Nonvanishing of primitive Gauss sums whenever $N \neq 0$ in $L$. -/
theorem gaussSum_ne_zero_of_isPrimitive {L : Type*} [CommRing L] [IsDomain L]
    {N : ℕ} [NeZero N] (hN : (N : L) ≠ 0) {χ : DirichletCharacter L N} (hχ : χ.IsPrimitive)
    {e : AddChar (ZMod N) L} (he : e.IsPrimitive) :
    gaussSum χ e ≠ 0 := by
  intro h0
  have h := gaussSum_mul_gaussSum_inv_of_isPrimitive hχ he
  rw [h0, zero_mul] at h
  exact hN h.symm

/-- Cancellation of the Gauss sum over a field $L$ with $(N : L) \neq 0$: dividing the twisted root
sum by $\tau(\eta^{-1}, \psi_\zeta)$ (equivalently multiplying by
$\frac{\eta(-1)}{N}\tau(\eta, \psi_\zeta)$) recovers the twisted moment. -/
theorem gaussTwistSum_finset_measure_div_gaussSum {L : Type*} [Field L] {ι : Type*}
    {N : ℕ} [NeZero N] (hN : (N : L) ≠ 0) {ζ : L} (hζ : IsPrimitiveRoot ζ N)
    {η : DirichletCharacter L N} (hη : η.IsPrimitive)
    (s : Finset ι) (c : ι → L) (m : ι → ℕ) (k : ℕ) :
    (gaussSum η⁻¹ (rootAddChar ζ hζ))⁻¹ *
        gaussTwistSum N η
          (fun a ↦
            ((polyMahlerDeriv L)^[k]
              (∑ i ∈ s, Polynomial.C (c i) * (1 + Polynomial.X : L[X]) ^ (m i))).eval
              (ζ ^ a.val - 1)) =
      ∑ i ∈ s, c i * (m i : L) ^ k * η (m i : ZMod N) := by
  have hne : gaussSum η⁻¹ (rootAddChar ζ hζ) ≠ 0 :=
    gaussSum_ne_zero_of_isPrimitive hN hη.inv (rootAddChar_isPrimitive hζ)
  rw [gaussTwistSum_finset_measure_of_isPrimitive hζ hη, inv_mul_cancel_left₀ hne]

/-- Explicit nontrivial Gauss-sum witness mod $3$ over $\mathbb{C}$: for the primitive quadratic
Dirichlet character $\eta \bmod 3$ and $\zeta_3 = e^{2\pi i / 3}$, $\tau(\eta, \psi_{\zeta_3})^2
= -3$, $\tau(\eta, \psi_{\zeta_3}) \neq 0$, and the Gauss-sum twist at $-1 \in
(\mathbb{Z}/3)^\times$
flips the sign. -/
theorem gaussSum_mod_three_witness :
    ∃ (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3) (η : DirichletCharacter ℂ 3),
      η.IsPrimitive ∧
      gaussSum η (rootAddChar ζ hζ) ≠ 0 ∧
      gaussSum η (rootAddChar ζ hζ) ^ 2 = -3 ∧
      gaussTwistSum 3 η (fun a ↦ ζ ^ ((a * ((-1 : (ZMod 3)ˣ) : ZMod 3)).val)) =
        -gaussSum η (rootAddChar ζ hζ) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hne3 : (-1 : (ZMod 3)ˣ) ≠ 1 := by decide
  let uHom : (ZMod 3)ˣ →* ℂˣ :=
    { toFun := fun u ↦ if u = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro u v
        have hcases : ∀ w : (ZMod 3)ˣ, w = 1 ∨ w = -1 := by decide
        rcases hcases u with rfl | rfl <;> rcases hcases v with rfl | rfl <;>
          simp [hne3] }
  let η : DirichletCharacter ℂ 3 := MulChar.ofUnitHom uHom
  have hη_neg1 : η (-1 : ZMod 3) = -1 := by
    have hneg : ((-1 : (ZMod 3)ˣ) : ZMod 3) = (-1 : ZMod 3) := rfl
    rw [← hneg]
    change (MulChar.equivToUnitHom.symm uHom) ↑(-1 : (ZMod 3)ˣ) = -1
    rw [MulChar.equivToUnitHom_symm_coe]
    simp [uHom, hne3]
  have hη_inv : η⁻¹ = η := by
    ext x
    have hcases : ∀ w : (ZMod 3)ˣ, w = 1 ∨ w = -1 := by decide
    rcases hcases x with rfl | rfl
    · simp
    · have hmul : η⁻¹ ((-1 : (ZMod 3)ˣ) : ZMod 3) * η ((-1 : (ZMod 3)ˣ) : ZMod 3) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe]
      change η⁻¹ (-1 : ZMod 3) = η (-1 : ZMod 3)
      have hmul' : η⁻¹ (-1 : ZMod 3) * (-1 : ℂ) = 1 := by
        simpa [hη_neg1] using hmul
      rw [hη_neg1]
      linear_combination -hmul'
  have hη_ne1 : η ≠ 1 := by
    intro h1
    have hval := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ (-1 : ZMod 3)) h1
    rw [hη_neg1] at hval
    have hone : (1 : DirichletCharacter ℂ 3) (-1 : ZMod 3) = 1 := by
      have hneg : ((-1 : (ZMod 3)ˣ) : ZMod 3) = (-1 : ZMod 3) := rfl
      rw [← hneg, MulChar.one_apply_coe]
    rw [hone] at hval
    norm_num at hval
  have hη_prim : η.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : η.conductor ∣ 3 := η.conductor_dvd_level
    have hne1 : η.conductor ≠ 1 := by
      intro hc1
      exact hη_ne1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  have hsq : gaussSum η (rootAddChar ζ hζ) ^ 2 = -3 := by
    have hprod := gaussSum_mul_gaussSum_inv_same_addChar hη_prim (rootAddChar_isPrimitive hζ)
    rw [hη_inv, ← pow_two, hη_neg1] at hprod
    simpa using hprod
  have hne0 : gaussSum η (rootAddChar ζ hζ) ≠ 0 :=
    gaussSum_ne_zero_of_isPrimitive (by norm_num) hη_prim (rootAddChar_isPrimitive hζ)
  have htw : gaussTwistSum 3 η (fun a ↦ ζ ^ ((a * ((-1 : (ZMod 3)ˣ) : ZMod 3)).val)) =
      -gaussSum η (rootAddChar ζ hζ) := by
    have h := gaussTwistSum_pow_root hζ η (-1 : (ZMod 3)ˣ) (1 : ℂ)
    simp only [one_mul] at h
    rw [h, hη_inv]
    have hneg : η ((-1 : (ZMod 3)ˣ) : ZMod 3) = -1 := hη_neg1
    rw [hneg, mul_neg_one]
  exact ⟨ζ, hζ, η, hη_prim, hne0, hsq, htw⟩

end GaussSumTwist

end SyntomicRegulator
