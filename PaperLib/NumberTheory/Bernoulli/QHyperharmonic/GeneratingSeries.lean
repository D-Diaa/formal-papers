module

public import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Basic

/-!
# Generating Series for Hyperharmonic and $q$-Hyperharmonic Numbers

Formal power series generating functions for $q$-hyperharmonic numbers $H_n^{(r)}(q)$
(Mansour--Shattuck) and classical hyperharmonic numbers $H_n^{(r)}$ (Conway--Guy and Knuth),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.QAnalogue.qLogNegSeries`: the formal $q$-logarithm series
  $-\log_q(1 - X) = \sum_{m = 1}^\infty \frac{X^m}{[m]_q}$ over a field `K`.
* `PaperLib.QAnalogue.qHyperharmonicSeries`: the generating series
  $\sum_{n = 0}^\infty H_n^{(r)}(q) X^n \in K[\![X]\!]$.
* `PaperLib.Harmonic.hyperharmonicSeries`: the classical generating series
  $\sum_{n = 0}^\infty H_n^{(r)} X^n \in \mathbb{Q}[\![X]\!]$.

## Main results

* `PaperLib.QAnalogue.qLogNegSeries_def`, `PaperLib.QAnalogue.coeff_qLogNegSeries`,
  `PaperLib.QAnalogue.coeff_qLogNegSeries_zero`, `PaperLib.QAnalogue.coeff_qLogNegSeries_succ`,
  `PaperLib.QAnalogue.map_qLogNegSeries`: coefficient and homomorphism API for
  `PaperLib.QAnalogue.qLogNegSeries`.
* `PaperLib.QAnalogue.qHyperharmonicSeries_def`,
  `PaperLib.QAnalogue.coeff_qHyperharmonicSeries`, `PaperLib.QAnalogue.map_qHyperharmonicSeries`:
  coefficient and homomorphism API for `PaperLib.QAnalogue.qHyperharmonicSeries`.
* `PaperLib.QAnalogue.qHyperharmonicSeries_mul_qPochhammer`: Mansour--Shattuck generating function
  identity
  $\bigl(\sum_{n = 0}^\infty H_n^{(r)}(q) X^n\bigr) \prod_{j = 0}^{r - 1} (1 - q^j X)
  = q^{-1} \bigl(-\log_q(1 - q^r X)\bigr)$ in $K[\![X]\!]$.
* `PaperLib.Harmonic.hyperharmonicSeries_def`, `PaperLib.Harmonic.coeff_hyperharmonicSeries`,
  `PaperLib.Harmonic.hyperharmonicSeries_mul_one_sub_pow`,
  `PaperLib.Harmonic.knuth_hyperharmonicSeries`: classical generating series and Knuth's shifted
  hyperharmonic generating identity over $\mathbb{Q}$.

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  `doi:10.1007/978-1-4612-4072-3`.
* T. Mansour and M. Shattuck, *A q-analog of the hyperharmonic numbers*, Afrika Matematika (2012),
  `doi:10.1007/s13370-012-0106-6`.
* I. Mező and A. Dil, *Hyperharmonic series involving Hurwitz zeta function*, Journal of Number
  Theory (2009), `doi:10.1016/j.jnt.2009.08.005`.
* V. Kac and P. Cheung, *Quantum Calculus*, Springer, 2002, `doi:10.1007/978-1-4613-0071-7`.
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511526251`.
-/

public section

namespace PaperLib.QAnalogue

section PowerSeries

open _root_.QAnalogue (qInt map_qInt)

variable {K L : Type*} [Field K] [Field L]

/-- The formal $q$-logarithm power series
$-\log_q(1 - X) = \sum_{m = 1}^\infty \frac{X^m}{[m]_q} \in K[\![X]\!]$ over a field `K`. -/
@[expose] noncomputable def qLogNegSeries (q : K) : PowerSeries K :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else (qInt q m)⁻¹

/-- Explicit power-series definition of `PaperLib.QAnalogue.qLogNegSeries`. -/
theorem qLogNegSeries_def (q : K) :
    qLogNegSeries q = PowerSeries.mk fun m ↦ if m = 0 then 0 else (qInt q m)⁻¹ :=
  rfl

/-- Coefficient extraction formula for `PaperLib.QAnalogue.qLogNegSeries`. -/
theorem coeff_qLogNegSeries (q : K) (m : ℕ) :
    PowerSeries.coeff m (qLogNegSeries q) = if m = 0 then 0 else (qInt q m)⁻¹ :=
  PowerSeries.coeff_mk m _

/-- Constant coefficient of `PaperLib.QAnalogue.qLogNegSeries`. -/
@[simp, grind =]
theorem coeff_qLogNegSeries_zero (q : K) : PowerSeries.coeff 0 (qLogNegSeries q) = 0 := by
  rw [coeff_qLogNegSeries]; rfl

/-- Positive-degree coefficient $[X^{m + 1}](-\log_q(1 - X)) = [m + 1]_q^{-1}$. -/
@[simp, grind =]
theorem coeff_qLogNegSeries_succ (q : K) (m : ℕ) :
    PowerSeries.coeff (m + 1) (qLogNegSeries q) = (qInt q (m + 1))⁻¹ := by
  rw [coeff_qLogNegSeries]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))

/-- Every field homomorphism commutes with `PowerSeries.map` on
`PaperLib.QAnalogue.qLogNegSeries`. -/
theorem map_qLogNegSeries (f : K →+* L) (q : K) :
    PowerSeries.map f (qLogNegSeries q) = qLogNegSeries (f q) := by
  ext m
  cases m with
  | zero => simp
  | succ m => simp [map_qInt]

/-- The formal generating series $\sum_{n = 0}^\infty H_n^{(r)}(q) X^n \in K[\![X]\!]$ of the
$r$-th order $q$-hyperharmonic numbers. -/
@[expose] noncomputable def qHyperharmonicSeries (q : K) (r : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n ↦ qHyperharmonic q r n

/-- Explicit power-series definition of `PaperLib.QAnalogue.qHyperharmonicSeries`. -/
theorem qHyperharmonicSeries_def (q : K) (r : ℕ) :
    qHyperharmonicSeries q r = PowerSeries.mk fun n ↦ qHyperharmonic q r n :=
  rfl

/-- Coefficient extraction $[X^n] \sum_{k = 0}^\infty H_k^{(r)}(q) X^k = H_n^{(r)}(q)$. -/
@[simp, grind =]
theorem coeff_qHyperharmonicSeries (q : K) (r n : ℕ) :
    PowerSeries.coeff n (qHyperharmonicSeries q r) = qHyperharmonic q r n :=
  PowerSeries.coeff_mk n _

/-- Every field homomorphism commutes with `PowerSeries.map` on
`PaperLib.QAnalogue.qHyperharmonicSeries`. -/
theorem map_qHyperharmonicSeries (f : K →+* L) (q : K) (r : ℕ) :
    PowerSeries.map f (qHyperharmonicSeries q r) = qHyperharmonicSeries (f q) r := by
  ext n
  simp [map_qHyperharmonic]

private lemma rescale_C (q a : K) :
    PowerSeries.rescale q (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_rescale]

private lemma qHyperharmonicSeries_succ_mul_one_sub_X (q : K) (r : ℕ) :
    qHyperharmonicSeries q (r + 1) * (1 - PowerSeries.X) =
      PowerSeries.rescale q (qHyperharmonicSeries q r) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_qHyperharmonicSeries,
      qHyperharmonic_zero_right, PowerSeries.coeff_rescale, coeff_qHyperharmonicSeries,
      qHyperharmonic_zero_right, mul_zero]
  | succ n =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, coeff_qHyperharmonicSeries,
      coeff_qHyperharmonicSeries, qHyperharmonic_succ_right, add_sub_cancel_left,
      PowerSeries.coeff_rescale, coeff_qHyperharmonicSeries]

private lemma prod_one_sub_C_pow_mul_X_succ (q : K) (r : ℕ) :
    (∏ j ∈ Finset.range (r + 1), (1 - PowerSeries.C (q ^ j) * PowerSeries.X)) =
      (1 - PowerSeries.X) *
        PowerSeries.rescale q
          (∏ j ∈ Finset.range r, (1 - PowerSeries.C (q ^ j) * PowerSeries.X)) := by
  rw [Finset.prod_range_succ', pow_zero, map_one, one_mul, mul_comm _ (1 - PowerSeries.X)]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_sub, map_one, map_mul, rescale_C, PowerSeries.rescale_X, ← mul_assoc, ← map_mul,
    ← pow_succ]

/-- Generating-series identity of Mansour--Shattuck: for every order $r \in \mathbb{N}$ and every
$q \in K$,
$\bigl(\sum_{n = 0}^\infty H_n^{(r)}(q) X^n\bigr) \prod_{j = 0}^{r - 1} (1 - q^j X)
= q^{-1} \bigl(-\log_q(1 - q^r X)\bigr)$ in $K[\![X]\!]$. -/
theorem qHyperharmonicSeries_mul_qPochhammer (q : K) (r : ℕ) :
    qHyperharmonicSeries q r *
        (∏ j ∈ Finset.range r, (1 - PowerSeries.C (q ^ j) * PowerSeries.X)) =
      PowerSeries.C q⁻¹ * (PowerSeries.rescale (q ^ r) (qLogNegSeries q)) := by
  induction r with
  | zero =>
    ext n
    rw [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, PowerSeries.rescale_one,
      RingHom.id_apply]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_qHyperharmonicSeries, qHyperharmonic_zero_left,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        PowerSeries.coeff_C_mul, coeff_qLogNegSeries_succ, mul_inv, mul_comm]
  | succ r ih =>
    rw [prod_one_sub_C_pow_mul_X_succ, ← mul_assoc, qHyperharmonicSeries_succ_mul_one_sub_X,
      ← map_mul, ih, map_mul, rescale_C, PowerSeries.rescale_rescale, ← pow_succ]

end PowerSeries

end PaperLib.QAnalogue

/-! ### Classical Hyperharmonic and Knuth Generating Series over $\mathbb{Q}$ -/

namespace PaperLib.Harmonic

/-- The formal generating series $\sum_{n = 0}^\infty H_n^{(r)} X^n \in \mathbb{Q}[\![X]\!]$ of
the $r$-th order classical hyperharmonic numbers. -/
@[expose] noncomputable def hyperharmonicSeries (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ hyperharmonic r n

/-- Explicit power-series definition of `PaperLib.Harmonic.hyperharmonicSeries`. -/
theorem hyperharmonicSeries_def (r : ℕ) :
    hyperharmonicSeries r = PowerSeries.mk fun n ↦ hyperharmonic r n :=
  rfl

/-- Coefficient extraction $[X^n] \sum_{k = 0}^\infty H_k^{(r)} X^k = H_n^{(r)}$. -/
@[simp, grind =]
theorem coeff_hyperharmonicSeries (r n : ℕ) :
    PowerSeries.coeff n (hyperharmonicSeries r) = hyperharmonic r n :=
  PowerSeries.coeff_mk n _

/-- Classical generating-series identity for hyperharmonic numbers over $\mathbb{Q}$:
$\bigl(\sum_{n = 0}^\infty H_n^{(r)} X^n\bigr) (1 - X)^r = -\log_1(1 - X)$. -/
theorem hyperharmonicSeries_mul_one_sub_pow (r : ℕ) :
    hyperharmonicSeries r * (1 - PowerSeries.X) ^ r =
      PaperLib.QAnalogue.qLogNegSeries (1 : ℚ) := by
  have hser : hyperharmonicSeries r = PaperLib.QAnalogue.qHyperharmonicSeries (1 : ℚ) r := by
    ext n
    rw [coeff_hyperharmonicSeries, PaperLib.QAnalogue.coeff_qHyperharmonicSeries,
      PaperLib.QAnalogue.qHyperharmonic_one_param, Rat.cast_id]
  have hprod :
      (∏ j ∈ Finset.range r, (1 - PowerSeries.C ((1 : ℚ) ^ j) * PowerSeries.X)) =
        (1 - PowerSeries.X) ^ r := by
    simp [Finset.prod_const, Finset.card_range]
  have hq := PaperLib.QAnalogue.qHyperharmonicSeries_mul_qPochhammer (1 : ℚ) r
  rwa [← hser, hprod, inv_one, map_one, one_mul, one_pow, PowerSeries.rescale_one,
    RingHom.id_apply] at hq

/-- Knuth's shifted generating-series identity for hyperharmonic numbers over $\mathbb{Q}$: for
$r \ge 1$,
$\bigl(\sum_{k = 0}^\infty \binom{k + r - 1}{r - 1} (H_{k + r - 1} - H_{r - 1}) X^k\bigr)
(1 - X)^r = -\log_1(1 - X)$. -/
theorem knuth_hyperharmonicSeries {r : ℕ} (hr : 1 ≤ r) :
    (PowerSeries.mk fun k ↦
        ((k + r - 1).choose (r - 1) : ℚ) * (harmonic (k + r - 1) - harmonic (r - 1))) *
        (1 - PowerSeries.X) ^ r =
      PaperLib.QAnalogue.qLogNegSeries (1 : ℚ) := by
  have hmk :
      (PowerSeries.mk fun k ↦
          ((k + r - 1).choose (r - 1) : ℚ) * (harmonic (k + r - 1) - harmonic (r - 1))) =
        hyperharmonicSeries r := by
    ext k
    rw [PowerSeries.coeff_mk, coeff_hyperharmonicSeries,
      hyperharmonic_eq_choose_mul_sub_harmonic hr k]
  rw [hmk, hyperharmonicSeries_mul_one_sub_pow]

end PaperLib.Harmonic
