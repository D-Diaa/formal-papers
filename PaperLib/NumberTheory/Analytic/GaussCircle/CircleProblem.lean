module

public import PaperLib.NumberTheory.Analytic.GaussCircle.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss Circle Remainder, Error Exponents, and the Gauss Circle Conjecture

Defines the normalized Gauss circle remainder $\Delta_C(x) = N_C(x) - \pi x$ (counting Gaussian
integers of norm at most $x$), links $\Delta_C(x)$ to `PaperLib.GaussianInt.gaussCircleCount` and
Jacobi's $\chi_4$ divisor-sum formula, establishes the unconditional $O(\sqrt{x})$ remainder bound
and exponent $1/2$, and formalizes the general circle-problem remainder exponent predicate
`PaperLib.GaussianInt.HasCircleErrorExponent` together with the canonical
`PaperLib.GaussianInt.GaussCircleConjecture` ($\theta = 1/4$).

## Main declarations

- `PaperLib.GaussianInt.gaussCircleError`, `PaperLib.GaussianInt.gaussCircleError_def`,
  `PaperLib.GaussianInt.gaussCircleError_of_nonneg`,
  `PaperLib.GaussianInt.gaussCircleError_of_neg`,
  `PaperLib.GaussianInt.gaussCircleError_zero`: normalized Gauss circle remainder $\Delta_C(x)$.
- `PaperLib.GaussianInt.gaussCircleCount_sqrt_eq_pi_add_error`,
  `PaperLib.GaussianInt.gaussCircleCountNat_eq_pi_add_error`,
  `PaperLib.GaussianInt.gaussCircleCountNat_sub_one_div_four`: exact decompositions of lattice-point
  counts and quartered nonzero lattice-point counts in terms of $\Delta_C$.
- `PaperLib.GaussianInt.abs_gaussCircleError_le`,
  `PaperLib.GaussianInt.isBigO_gaussCircleError_sqrt`: explicit $O(\sqrt{x})$ remainder bound for
  $\Delta_C(x)$.
- `PaperLib.GaussianInt.HasCircleErrorExponent`,
  `PaperLib.GaussianInt.hasCircleErrorExponent_def`,
  `PaperLib.GaussianInt.hasCircleErrorExponent_iff`,
  `PaperLib.GaussianInt.HasCircleErrorExponent.mono`,
  `PaperLib.GaussianInt.hasCircleErrorExponent_half`,
  `PaperLib.GaussianInt.HasCircleErrorExponent.sub_half`: circle remainder exponent hierarchy and
  dyadic difference stability.
- `PaperLib.GaussianInt.GaussCircleConjecture`,
  `PaperLib.GaussianInt.gaussCircleConjecture_def`,
  `PaperLib.GaussianInt.gaussCircleConjecture_iff`,
  `PaperLib.GaussianInt.GaussCircleConjecture.hasCircleErrorExponent`: canonical Gauss circle
  conjecture $\Delta_C(x) = O_\varepsilon(x^{1/4 + \varepsilon})$.

## References

- G. H. Hardy, *The Average Order of the Arithmetical Functions $P(x)$ and $\Delta(x)$*,
  Proc. London Math. Soc. **s2-15** (1917), no. 1, 192–213. DOI `10.1112/plms/s2-15.1.192`.
- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, Oxford, 2008. DOI `10.1093/oso/9780199219858.001.0001`.
- E. Grosswald, *Representations of Integers as Sums of Squares*, Springer, New York, 1985.
  DOI `10.1007/978-1-4613-8566-0`.
- M. N. Huxley, *Exponential Sums and Lattice Points III*, Proc. London Math. Soc. **87** (2003),
  no. 3, 591–609. DOI `10.1112/s0024611503014485`.
-/

public section

namespace PaperLib.GaussianInt

open Filter _root_.GaussianInt
open scoped Asymptotics

/-! ### 1. Normalized Gauss Circle Remainder $\Delta_C(x)$ -/

/-- Normalized Gauss circle remainder $\Delta_C(x) = \#\{z \in \mathbb{Z}[i] \mid \mathrm{Nm}(z)
\le x\} - \pi x$ for $x \ge 0$, extended by $0$ for $x < 0$. -/
noncomputable def gaussCircleError (x : ℝ) : ℝ :=
  if 0 ≤ x then ((normBallFinset x).card : ℝ) - Real.pi * x else 0

/-- Definitional unfolding of `PaperLib.GaussianInt.gaussCircleError`. -/
theorem gaussCircleError_def (x : ℝ) :
    gaussCircleError x = if 0 ≤ x then ((normBallFinset x).card : ℝ) - Real.pi * x else 0 := by rfl

/-- Evaluation of `PaperLib.GaussianInt.gaussCircleError` for $x \ge 0$. -/
@[simp, grind =]
theorem gaussCircleError_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    gaussCircleError x = ((normBallFinset x).card : ℝ) - Real.pi * x := by
  rw [gaussCircleError_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Evaluation of `PaperLib.GaussianInt.gaussCircleError` for $x < 0$. -/
@[simp, grind =]
theorem gaussCircleError_of_neg {x : ℝ} (hx : x < 0) : gaussCircleError x = 0 := by
  rw [gaussCircleError_def, ite_eq_right_iff]
  intro h
  linarith

/-- At $x = 0$, the closed disc contains only the origin, so $\Delta_C(0) = 1$. -/
theorem gaussCircleError_zero : gaussCircleError 0 = 1 := by
  have h0 : (gaussCircleCount 0 : ℝ) = ((normBallFinset 0).card : ℝ) := by
    have h := gaussCircleCount_of_nonneg (le_refl (0 : ℝ))
    rw [zero_pow two_ne_zero] at h
    exact congrArg (Nat.cast : ℕ → ℝ) h
  rw [gaussCircleError_of_nonneg le_rfl, ← h0, gaussCircleCount_zero]
  simp

/-- Decomposition $N(\sqrt{x}) = \pi x + \Delta_C(x)$ for $x \ge 0$. -/
theorem gaussCircleCount_sqrt_eq_pi_add_error {x : ℝ} (hx : 0 ≤ x) :
    (gaussCircleCount (Real.sqrt x) : ℝ) = Real.pi * x + gaussCircleError x := by
  rw [gaussCircleCount_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx,
    gaussCircleError_of_nonneg hx]
  ring

/-- Integer-cutoff decomposition $N_C(N) = \pi N + \Delta_C(N)$ for all $N \in \mathbb{N}$. -/
theorem gaussCircleCountNat_eq_pi_add_error (N : ℕ) :
    (gaussCircleCountNat N : ℝ) = Real.pi * (N : ℝ) + gaussCircleError (N : ℝ) := by
  rw [← gaussCircleCount_sqrt N, gaussCircleCount_sqrt_eq_pi_add_error (Nat.cast_nonneg N)]

/-- Quartered nonzero lattice-point identity
$(N_C(N) - 1) / 4 = (\pi / 4) N + \Delta_C(N) / 4 - 1 / 4$. -/
theorem gaussCircleCountNat_sub_one_div_four (N : ℕ) :
    ((gaussCircleCountNat N : ℝ) - 1) / 4 =
      Real.pi / 4 * (N : ℝ) + gaussCircleError (N : ℝ) / 4 - 1 / 4 := by
  rw [gaussCircleCountNat_eq_pi_add_error N]
  ring

/-! ### 2. Unconditional $O(\sqrt{x})$ Bound and Circle Remainder Exponents -/

/-- Explicit Gauss lattice-tiling bound $|\Delta_C(x)| \le 2\pi\sqrt{2}\sqrt{x} + 2\pi$ for all
$x \ge 0$. -/
theorem abs_gaussCircleError_le {x : ℝ} (hx : 0 ≤ x) :
    |gaussCircleError x| ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt x + 2 * Real.pi := by
  have h := abs_gaussCircleCount_sub_pi_mul_sq_le (Real.sqrt_nonneg x)
  rw [gaussCircleCount_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx,
    ← gaussCircleError_of_nonneg hx] at h
  exact h

/-- Unconditional big-$O$ bound $\Delta_C(x) = O(\sqrt{x})$ as $x \to \infty$. -/
theorem isBigO_gaussCircleError_sqrt : gaussCircleError =O[atTop] Real.sqrt := by
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi * Real.sqrt 2 + 2 * Real.pi) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg x)]
  calc
    |gaussCircleError x| ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt x + 2 * Real.pi :=
      abs_gaussCircleError_le hx0
    _ ≤ 2 * Real.pi * Real.sqrt 2 * Real.sqrt x + 2 * Real.pi * Real.sqrt x := by
      nlinarith [Real.pi_pos]
    _ = (2 * Real.pi * Real.sqrt 2 + 2 * Real.pi) * Real.sqrt x := by ring

/-- Predicate asserting that the Gauss circle remainder satisfies
$\Delta_C(x) = O_\varepsilon(x^{\theta + \varepsilon})$ as $x \to \infty$ for every
$\varepsilon > 0$. -/
def HasCircleErrorExponent (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → gaussCircleError =O[atTop] fun x ↦ x ^ (θ + ε)

/-- Definitional unfolding of `PaperLib.GaussianInt.HasCircleErrorExponent`. -/
theorem hasCircleErrorExponent_def (θ : ℝ) :
    HasCircleErrorExponent θ =
      (∀ ε : ℝ, 0 < ε → gaussCircleError =O[atTop] fun x ↦ x ^ (θ + ε)) := by rfl

/-- Equivalent big-$O$ characterization of `PaperLib.GaussianInt.HasCircleErrorExponent`. -/
@[grind =]
theorem hasCircleErrorExponent_iff {θ : ℝ} :
    HasCircleErrorExponent θ ↔
      ∀ ε : ℝ, 0 < ε → gaussCircleError =O[atTop] fun x ↦ x ^ (θ + ε) := by rfl

/-- Monotonicity of admissible Gauss circle remainder exponents. -/
theorem HasCircleErrorExponent.mono {θ₁ θ₂ : ℝ} (h : HasCircleErrorExponent θ₁) (hle : θ₁ ≤ θ₂) :
    HasCircleErrorExponent θ₂ := by
  rw [hasCircleErrorExponent_iff] at h ⊢
  intro ε hε
  refine (h ε hε).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Gauss's elementary tiling bound establishes `HasCircleErrorExponent (1 / 2)` unconditionally. -/
theorem hasCircleErrorExponent_half : HasCircleErrorExponent (1 / 2) := by
  rw [hasCircleErrorExponent_iff]
  intro ε hε
  refine isBigO_gaussCircleError_sqrt.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [one_mul, Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Stability of `HasCircleErrorExponent θ` under the dyadic difference
$\Delta_C(x) - \Delta_C(x / 2)$. -/
theorem HasCircleErrorExponent.sub_half {θ : ℝ} (h : HasCircleErrorExponent θ) {ε : ℝ}
    (hε : 0 < ε) :
    (fun x : ℝ ↦ gaussCircleError x - gaussCircleError (x / 2)) =O[atTop]
      fun x ↦ x ^ (θ + ε) := by
  have h1 : gaussCircleError =O[atTop] fun x ↦ x ^ (θ + ε) := h ε hε
  have h2 : (fun x : ℝ ↦ gaussCircleError (x / 2)) =O[atTop] fun x ↦ (x / 2) ^ (θ + ε) :=
    h1.comp_tendsto (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have h3 : (fun x : ℝ ↦ (x / 2) ^ (θ + ε)) =O[atTop] fun x ↦ x ^ (θ + ε) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (-(θ + ε))) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    rw [Real.div_rpow hx0 zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]
  exact h1.sub (h2.trans h3)

/-- **Gauss's Circle Conjecture**: the lattice-point remainder of the closed disc satisfies
$\Delta_C(x) = O_\varepsilon(x^{1/4 + \varepsilon})$ as $x \to \infty$ for every
$\varepsilon > 0$. -/
def GaussCircleConjecture : Prop :=
  HasCircleErrorExponent (1 / 4)

/-- Definitional unfolding of `PaperLib.GaussianInt.GaussCircleConjecture`. -/
theorem gaussCircleConjecture_def : GaussCircleConjecture = HasCircleErrorExponent (1 / 4) := by
  rfl

/-- Equivalent big-$O$ characterization of `PaperLib.GaussianInt.GaussCircleConjecture`. -/
@[grind =]
theorem gaussCircleConjecture_iff :
    GaussCircleConjecture ↔
      ∀ ε : ℝ, 0 < ε → gaussCircleError =O[atTop] fun x ↦ x ^ ((1 / 4 : ℝ) + ε) := by
  rw [gaussCircleConjecture_def, hasCircleErrorExponent_iff]

/-- Under `GaussCircleConjecture`, every exponent $\theta \ge 1/4$ is an admissible circle
remainder exponent. -/
theorem GaussCircleConjecture.hasCircleErrorExponent (h : GaussCircleConjecture) {θ : ℝ}
    (hθ : 1 / 4 ≤ θ) : HasCircleErrorExponent θ := by
  rw [gaussCircleConjecture_def] at h
  exact h.mono hθ

end PaperLib.GaussianInt
