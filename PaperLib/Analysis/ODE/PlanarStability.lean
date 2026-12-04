module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Planar Routh–Hurwitz Stability, Dulac Divergence, and Coupled Bernoulli Convergence

This module develops stability criteria and asymptotic convergence theorems for planar and
coupled scalar ordinary differential systems on canonical `Mathlib` and `TauCeti` carriers:

1. **Two-dimensional Routh–Hurwitz criterion**: the planar characteristic-root predicate
   `ODE.IsPlanarCharRoot`, conjugation invariance, identification with the complexified `2 × 2`
   characteristic polynomial `(M.map Complex.ofReal).charpoly`, the full `iff` Routh–Hurwitz
   characterization `ODE.forall_re_neg_of_quadratic_iff` (`0 < p ∧ 0 < q`), the planar matrix
   criterion `ODE.forall_re_neg_of_charpoly_finTwo_iff` (`M.trace < 0 ∧ 0 < M.det`), and the
   positive real eigenvalue saddle criterion `ODE.exists_pos_of_isPlanarCharRoot_of_det_neg`
   for negative determinant.
2. **Planar divergence and Dulac multiplier calculus**: `ODE.planarDivergence`, the guarded
   derivative evaluation `ODE.planarDivergence_eq_add`, the Dulac inverse-multiplier derivative
   identity `ODE.hasDerivAt_inv_mul_of_hasDerivAt`, and divergence formulas under scalar and
   reciprocal Dulac multipliers `ODE.planarDivergence_mul_eq` and
   `ODE.planarDivergence_inv_mul_eq`.
3. **Exponentially damped conservation and coupled Bernoulli global convergence**: the explicit
   exponential decay bound `ODE.abs_le_abs_zero_mul_exp_of_exp_damped_ode`, global convergence
   `ODE.tendsto_zero_of_exp_damped_ode` via `TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`,
   and global convergence to equilibrium `ODE.tendsto_equilibrium_of_coupled_bernoulli_ode` for
   coupled non-autonomous Bernoulli equations `I' = k * I * (I_star - I - c)` via reciprocal
   linearization and `TauCeti` integrating-factor comparisons.
4. **`[Nontrivial]` stability and sharpness witnesses**: stable spiral, negative-det saddle,
   zero-trace center, and positive-trace unstable `2 × 2` matrices on `Matrix (Fin 2) (Fin 2) ℝ`,
   planar divergence sign witnesses, and explicit positive and counterexample trajectories on `ℝ`
   verifying sharpness of the hypotheses in `ODE.tendsto_zero_of_exp_damped_ode` and
   `ODE.tendsto_equilibrium_of_coupled_bernoulli_ode`.

## Main declarations

* `ODE.IsPlanarCharRoot`, `ODE.isPlanarCharRoot_def`, `ODE.isPlanarCharRoot_iff`,
  `ODE.isPlanarCharRoot_conj`, `ODE.isPlanarCharRoot_iff_charpoly`,
  `ODE.forall_re_neg_of_quadratic_iff`, `ODE.forall_re_neg_of_isPlanarCharRoot_iff`,
  `ODE.forall_re_neg_of_charpoly_finTwo_iff`, `ODE.exists_pos_of_isPlanarCharRoot_of_det_neg`.
* `ODE.planarDivergence`, `ODE.planarDivergence_def`, `ODE.planarDivergence_eq_add`,
  `ODE.hasDerivAt_inv_mul_of_hasDerivAt`, `ODE.planarDivergence_mul_eq`,
  `ODE.planarDivergence_inv_mul_eq`.
* `ODE.abs_le_abs_zero_mul_exp_of_exp_damped_ode`, `ODE.tendsto_zero_of_exp_damped_ode`,
  `ODE.tendsto_equilibrium_of_coupled_bernoulli_ode`.
* `ODE.exists_isPlanarCharRoot_re_neg_and_not`, `ODE.planarDivergence_sign_witness`,
  `ODE.exists_exp_damped_ode_witness_and_counterexample`,
  `ODE.exists_coupled_bernoulli_ode_witness_and_counterexamples`.
-/

@[expose] public section

open Filter Matrix Polynomial Set
open scoped Topology

namespace ODE

/-! ### 1. Two-Dimensional Routh–Hurwitz Stability Criterion -/

section RouthHurwitz

/-- `μ : ℂ` is a **planar characteristic root** of the `2 × 2` real matrix with entries
`[[a, b], [c, d]]` if `μ ^ 2 - (a + d) * μ + (a * d - b * c) = 0`. -/
def IsPlanarCharRoot (a b c d : ℝ) (μ : ℂ) : Prop :=
  μ ^ 2 - ((a + d : ℝ) : ℂ) * μ + ((a * d - b * c : ℝ) : ℂ) = 0

/-- Explicit defining equation for `ODE.IsPlanarCharRoot`. -/
theorem isPlanarCharRoot_def (a b c d : ℝ) (μ : ℂ) :
    IsPlanarCharRoot a b c d μ =
      (μ ^ 2 - ((a + d : ℝ) : ℂ) * μ + ((a * d - b * c : ℝ) : ℂ) = 0) := by rfl

/-- Equational characterization of `ODE.IsPlanarCharRoot`. -/
@[simp, grind =]
theorem isPlanarCharRoot_iff {a b c d : ℝ} {μ : ℂ} :
    IsPlanarCharRoot a b c d μ ↔
      μ ^ 2 - ((a + d : ℝ) : ℂ) * μ + ((a * d - b * c : ℝ) : ℂ) = 0 := by rfl

/-- Complex conjugation preserves `ODE.IsPlanarCharRoot` since the matrix entries are real. -/
theorem isPlanarCharRoot_conj {a b c d : ℝ} {μ : ℂ} :
    IsPlanarCharRoot a b c d (starRingEnd ℂ μ) ↔ IsPlanarCharRoot a b c d μ := by
  simp only [isPlanarCharRoot_iff]
  have h :
      starRingEnd ℂ μ ^ 2 - ((a + d : ℝ) : ℂ) * starRingEnd ℂ μ +
          ((a * d - b * c : ℝ) : ℂ) =
        starRingEnd ℂ (μ ^ 2 - ((a + d : ℝ) : ℂ) * μ + ((a * d - b * c : ℝ) : ℂ)) := by
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal]
  rw [h, map_eq_zero]

/-- A complex number `μ` is a root of the characteristic polynomial of `M.map Complex.ofReal`
if and only if `ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) μ`. -/
theorem isPlanarCharRoot_iff_charpoly (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) μ := by
  rw [Matrix.charpoly_fin_two, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_X,
    eval_C, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.map_apply, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    isPlanarCharRoot_iff]

/-- **Quadratic Routh–Hurwitz criterion**: every complex root `μ` of `μ ^ 2 + p * μ + q = 0`
(with `p, q : ℝ`) has strictly negative real part if and only if `0 < p` and `0 < q`. -/
theorem forall_re_neg_of_quadratic_iff (p q : ℝ) :
    (∀ μ : ℂ, μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 → μ.re < 0) ↔ 0 < p ∧ 0 < q := by
  constructor
  · intro h
    by_cases hdisc : p ^ 2 - 4 * q < 0
    · set y : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
      have hy : y ^ 2 = q - p ^ 2 / 4 := by
        dsimp [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      set μ : ℂ := ⟨-p / 2, y⟩
      have hμ : μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 := by
        apply Complex.ext
        · simp only [μ, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re, zero_mul, sub_zero]
          linarith [hy]
        · simp only [μ, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im, zero_mul, add_zero]
          ring
      have hre : μ.re < 0 := h μ hμ
      have hp : 0 < p := by dsimp [μ] at hre; linarith
      have hq : 0 < q := by nlinarith [sq_nonneg p]
      exact ⟨hp, hq⟩
    · have hnn : 0 ≤ p ^ 2 - 4 * q := not_lt.mp hdisc
      set s : ℝ := Real.sqrt (p ^ 2 - 4 * q)
      have hs : s ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hnn
      have hroot : ∀ r : ℝ, r ^ 2 + p * r + q = 0 →
          ((r : ℂ) ^ 2 + (p : ℂ) * (r : ℂ) + (q : ℂ) = 0) := fun _ hr ↦ by exact_mod_cast hr
      have hr₁ : ((-p + s) / 2) ^ 2 + p * ((-p + s) / 2) + q = 0 := by
        linear_combination (1 / 4 : ℝ) * hs
      have hr₂ : ((-p - s) / 2) ^ 2 + p * ((-p - s) / 2) + q = 0 := by
        linear_combination (1 / 4 : ℝ) * hs
      have h₁ : (-p + s) / 2 < 0 := by simpa using h ((-p + s) / 2 : ℝ) (hroot _ hr₁)
      have h₂ : (-p - s) / 2 < 0 := by simpa using h ((-p - s) / 2 : ℝ) (hroot _ hr₂)
      have hp : 0 < p := by linarith
      have hprod : 0 < ((-p + s) / 2) * ((-p - s) / 2) := mul_pos_of_neg_of_neg h₁ h₂
      have hq : q = ((-p + s) / 2) * ((-p - s) / 2) := by
        linear_combination (1 / 4 : ℝ) * hs
      exact ⟨hp, hq.symm ▸ hprod⟩
  · rintro ⟨hp, hq⟩ μ hμ
    have hre : μ.re ^ 2 - μ.im ^ 2 + p * μ.re + q = 0 := by
      simpa [sq, Complex.add_re, Complex.mul_re] using congrArg Complex.re hμ
    have him : (2 * μ.re + p) * μ.im = 0 := by
      have h0 := congrArg Complex.im hμ
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, zero_mul, add_zero] at h0
      linarith
    rcases mul_eq_zero.mp him with hlin | him0
    · linarith
    · rw [him0] at hre; nlinarith [sq_nonneg μ.re]

/-- **Planar Routh–Hurwitz criterion (entry form)**: all roots of `ODE.IsPlanarCharRoot a b c d`
have strictly negative real part if and only if `a + d < 0` and `0 < a * d - b * c`. -/
theorem forall_re_neg_of_isPlanarCharRoot_iff (a b c d : ℝ) :
    (∀ μ : ℂ, IsPlanarCharRoot a b c d μ → μ.re < 0) ↔
      a + d < 0 ∧ 0 < a * d - b * c := by
  have h := forall_re_neg_of_quadratic_iff (-(a + d)) (a * d - b * c)
  have hcast :
      (∀ μ : ℂ, μ ^ 2 + ((-(a + d) : ℝ) : ℂ) * μ + ((a * d - b * c : ℝ) : ℂ) = 0 → μ.re < 0) ↔
        (∀ μ : ℂ, IsPlanarCharRoot a b c d μ → μ.re < 0) := by
    simp only [isPlanarCharRoot_iff, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [hcast] at h
  simpa only [neg_pos] using h

/-- **Planar Routh–Hurwitz criterion (matrix form)**: all eigenvalues of a `2 × 2` real matrix `M`
have strictly negative real part if and only if `M.trace < 0` and `0 < M.det`. -/
theorem forall_re_neg_of_charpoly_finTwo_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ↔
      M.trace < 0 ∧ 0 < M.det := by
  simp_rw [isPlanarCharRoot_iff_charpoly, forall_re_neg_of_isPlanarCharRoot_iff,
    Matrix.trace_fin_two, Matrix.det_fin_two]

/-- **Saddle instability criterion**: if the determinant `a * d - b * c` is strictly negative, then
there exists a strictly positive real characteristic root `μ > 0`. -/
theorem exists_pos_of_isPlanarCharRoot_of_det_neg {a b c d : ℝ}
    (hdet : a * d - b * c < 0) :
    ∃ μ : ℝ, 0 < μ ∧ IsPlanarCharRoot a b c d μ := by
  have hnn : 0 ≤ (a + d) ^ 2 - 4 * (a * d - b * c) := by nlinarith [sq_nonneg (a + d)]
  set s : ℝ := Real.sqrt ((a + d) ^ 2 - 4 * (a * d - b * c))
  have hs : s ^ 2 = (a + d) ^ 2 - 4 * (a * d - b * c) := Real.sq_sqrt hnn
  have hs_gt : |a + d| < s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hneg_le : -(a + d) ≤ |a + d| := neg_le_abs (a + d)
  refine ⟨(a + d + s) / 2, by linarith, ?_⟩
  rw [isPlanarCharRoot_iff]
  have hr : ((a + d + s) / 2) ^ 2 - (a + d) * ((a + d + s) / 2) + (a * d - b * c) = 0 := by
    linear_combination (1 / 4 : ℝ) * hs
  exact_mod_cast hr

end RouthHurwitz

/-! ### 2. Planar Divergence and Dulac Multiplier Calculus -/

section PlanarDivergence

/-- The **planar divergence** `∂ₓ f + ∂ᵧ g` of a planar vector field `(f, g) : ℝ × ℝ → ℝ × ℝ`
at `(x, y)`, evaluated via slice `deriv`s. -/
noncomputable def planarDivergence (f g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ f s y) x + deriv (fun t ↦ g x t) y

/-- Explicit defining formula for `ODE.planarDivergence`. -/
theorem planarDivergence_def (f g : ℝ → ℝ → ℝ) (x y : ℝ) :
    planarDivergence f g x y = deriv (fun s ↦ f s y) x + deriv (fun t ↦ g x t) y := by rfl

/-- Guarded evaluation of `ODE.planarDivergence` when both partial derivatives exist via
`HasDerivAt`, ensuring `deriv` never returns its non-differentiable junk value. -/
theorem planarDivergence_eq_add {f g : ℝ → ℝ → ℝ} {x y df dg : ℝ}
    (hf : HasDerivAt (fun s ↦ f s y) df x) (hg : HasDerivAt (fun t ↦ g x t) dg y) :
    planarDivergence f g x y = df + dg := by
  rw [planarDivergence_def, hf.deriv, hg.deriv]

/-- **Dulac reciprocal-multiplier derivative helper**: if `u` and `f` have derivatives `u'` and
`f'` at `t` with `u t ≠ 0`, then `s ↦ (u s)⁻¹ * f s` has derivative
`(f' * u t - f t * u') / u t ^ 2` at `t`. -/
theorem hasDerivAt_inv_mul_of_hasDerivAt
    {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] {u f : 𝕜 → 𝕜'} {t : 𝕜} {u' f' : 𝕜'}
    (hu : HasDerivAt u u' t) (hf : HasDerivAt f f' t) (hu0 : u t ≠ 0) :
    HasDerivAt (fun s ↦ (u s)⁻¹ * f s) ((f' * u t - f t * u') / u t ^ 2) t := by
  simpa only [inv_mul_eq_div] using hf.fun_div hu hu0

/-- **Planar Dulac multiplier identity**: under partial differentiability of `B`, `f`, and `g` at
`(x, y)`, the divergence of `(B * f, B * g)` equals
`B(x, y) * (fx + gy) + Bx * f(x, y) + By * g(x, y)`. -/
theorem planarDivergence_mul_eq {B f g : ℝ → ℝ → ℝ} {x y Bx By fx gy : ℝ}
    (hBx : HasDerivAt (fun s ↦ B s y) Bx x) (hBy : HasDerivAt (fun t ↦ B x t) By y)
    (hfx : HasDerivAt (fun s ↦ f s y) fx x) (hgy : HasDerivAt (fun t ↦ g x t) gy y) :
    planarDivergence (fun s t ↦ B s t * f s t) (fun s t ↦ B s t * g s t) x y =
      B x y * (fx + gy) + (Bx * f x y + By * g x y) := by
  rw [planarDivergence_eq_add (f := fun s t ↦ B s t * f s t) (g := fun s t ↦ B s t * g s t)
    (hBx.fun_mul hfx) (hBy.fun_mul hgy)]
  ring

/-- **Planar Dulac reciprocal-multiplier identity**: if `u(x, y) ≠ 0` and `u, f, g` have
partial derivatives at `(x, y)`, then the divergence of `(u⁻¹ * f, u⁻¹ * g)` equals
`((fx + gy) * u(x, y) - (f(x, y) * ux + g(x, y) * uy)) / u(x, y) ^ 2`. -/
theorem planarDivergence_inv_mul_eq {u f g : ℝ → ℝ → ℝ} {x y ux uy fx gy : ℝ}
    (hux : HasDerivAt (fun s ↦ u s y) ux x) (huy : HasDerivAt (fun t ↦ u x t) uy y)
    (hu0 : u x y ≠ 0)
    (hfx : HasDerivAt (fun s ↦ f s y) fx x) (hgy : HasDerivAt (fun t ↦ g x t) gy y) :
    planarDivergence (fun s t ↦ (u s t)⁻¹ * f s t) (fun s t ↦ (u s t)⁻¹ * g s t) x y =
      ((fx + gy) * u x y - (f x y * ux + g x y * uy)) / u x y ^ 2 := by
  rw [planarDivergence_eq_add (f := fun s t ↦ (u s t)⁻¹ * f s t)
    (g := fun s t ↦ (u s t)⁻¹ * g s t) (hasDerivAt_inv_mul_of_hasDerivAt hux hfx hu0)
    (hasDerivAt_inv_mul_of_hasDerivAt huy hgy hu0)]
  ring

end PlanarDivergence

/-! ### 3. Exponentially Damped Conservation & Coupled Bernoulli Global Convergence -/

section ExponentialAndBernoulli

/-- **Exponential decay bound for damped conservation**: if `0 ≤ ν`, `0 ≤ β`, `I` is continuous
and nonnegative on `Ici 0`, and `R` satisfies `R'(t) = -(d + ν * β * I t) * R t` within `Ici 0`
for all `t ≥ 0`, then `|R t| ≤ |R 0| * Real.exp (-d * t)` for every `t ≥ 0`. -/
theorem abs_le_abs_zero_mul_exp_of_exp_damped_ode
    {d ν β : ℝ} {I R : ℝ → ℝ}
    (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hI_cont : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ t ≥ 0, 0 ≤ I t)
    (hR : ∀ t ≥ 0, HasDerivWithinAt R (-(d + ν * β * I t) * R t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |R t| ≤ |R 0| * Real.exp (-d * t) := by
  let g : ℝ → ℝ := fun s ↦ -(d + ν * β * I s)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuousOn_const.add (continuousOn_const.mul hI_cont)).neg
  have hsol : R t = Real.exp (∫ s in 0..t, g s) * R 0 := by
    simpa only [smul_eq_mul] using TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      ordConnected_Ici hg_cont (fun u hu ↦ hR u hu) self_mem_Ici ht
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hint_le : ∫ s in 0..t, g s ≤ -d * t := by
    calc
      ∫ s in 0..t, g s ≤ ∫ _ in 0..t, -d := by
        refine intervalIntegral.integral_mono_on ht hint_g intervalIntegrable_const ?_
        intro s hs
        have hmul : 0 ≤ ν * β * I s := mul_nonneg (mul_nonneg hν hβ) (hI_nonneg s hs.1)
        dsimp [g]; linarith
      _ = -d * t := by simp [mul_comm]
  rw [hsol, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (abs_nonneg _)

/-- **Exponentially damped conservation convergence**: if `0 < d`, `0 ≤ ν`, `0 ≤ β`, `I` is
continuous and nonnegative on `Ici 0`, and `R` satisfies `R'(t) = -(d + ν * β * I t) * R t`
within `Ici 0` for all `t ≥ 0`, then `Tendsto R atTop (𝓝 0)`. -/
theorem tendsto_zero_of_exp_damped_ode
    {d ν β : ℝ} {I R : ℝ → ℝ}
    (hd : 0 < d) (hν : 0 ≤ ν) (hβ : 0 ≤ β)
    (hI_cont : ContinuousOn I (Ici 0))
    (hI_nonneg : ∀ t ≥ 0, 0 ≤ I t)
    (hR : ∀ t ≥ 0, HasDerivWithinAt R (-(d + ν * β * I t) * R t) (Ici 0) t) :
    Tendsto R atTop (𝓝 0) := by
  have hbound : ∀ᶠ t in atTop, |R t| ≤ |R 0| * Real.exp (-d * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact abs_le_abs_zero_mul_exp_of_exp_damped_ode hν hβ hI_cont hI_nonneg hR ht
  have hlim_exp : Tendsto (fun t : ℝ ↦ |R 0| * Real.exp (-d * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(d * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
    simpa only [mul_zero, neg_mul] using tendsto_const_nhds.mul hexp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbound)

/-- **Global equilibrium convergence for coupled Bernoulli ODEs**: let `k > 0`, `I_star > 0`, and
suppose `I, c : ℝ → ℝ` satisfy `ContinuousOn c (Ici 0)`, `Tendsto c atTop (𝓝 0)`, `0 < I t`
for all `t ≥ 0`, and `HasDerivWithinAt I (k * I t * (I_star - I t - c t)) (Ici 0) t` for all
`t ≥ 0`. Then `Tendsto I atTop (𝓝 I_star)`. -/
theorem tendsto_equilibrium_of_coupled_bernoulli_ode
    {k I_star : ℝ} {I c : ℝ → ℝ}
    (hk : 0 < k) (hI_star : 0 < I_star)
    (hc_cont : ContinuousOn c (Ici 0))
    (hc_tendsto : Tendsto c atTop (𝓝 0))
    (hI_pos : ∀ t ≥ 0, 0 < I t)
    (hI : ∀ t ≥ 0, HasDerivWithinAt I (k * I t * (I_star - I t - c t)) (Ici 0) t) :
    Tendsto I atTop (𝓝 I_star) := by
  let z : ℝ → ℝ := fun t ↦ (I t)⁻¹
  let q : ℝ → ℝ := fun t ↦ k * (I_star - c t)
  have hq_cont : ContinuousOn q (Ici 0) :=
    continuousOn_const.mul (continuousOn_const.sub hc_cont)
  have hz_cont : ContinuousOn z (Ici 0) :=
    fun t ht ↦ ((hI t ht).continuousWithinAt.inv₀ (hI_pos t ht).ne')
  have hz_deriv : ∀ t ≥ 0, HasDerivWithinAt z (k - q t * z t) (Ici 0) t := fun t ht ↦ by
    have hIt : I t ≠ 0 := (hI_pos t ht).ne'
    refine ((hI t ht).inv hIt).congr_deriv ?_
    dsimp [q, z]; field_simp [hIt]; ring
  have hz_tendsto : Tendsto z atTop (𝓝 I_star⁻¹) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨ε₀, hε₀, hinv_ball⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_inv₀ hI_star.ne') (δ / 2) (half_pos hδ)
    set ε : ℝ := min (I_star / 2) (ε₀ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hI_star) (half_pos hε₀)
    have hε_lt_star : ε < I_star := (min_le_left _ _).trans_lt (half_lt_self hI_star)
    have hε_lt_eps0 : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
    have hup_close : |(I_star - ε)⁻¹ - I_star⁻¹| < δ / 2 :=
      hinv_ball (x := I_star - ε) (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_eps0)
    have hlo_close : |(I_star + ε)⁻¹ - I_star⁻¹| < δ / 2 :=
      hinv_ball (x := I_star + ε) (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_lt_eps0)
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hc_tendsto ε hε_pos
    set T : ℝ := max T₀ 0
    have hT_nonneg : 0 ≤ T := le_max_right _ _
    have hc_bound : ∀ s ≥ T, |c s| ≤ ε := fun s hs ↦ by
      simpa [Real.dist_eq] using (hT₀ s ((le_max_left T₀ 0).trans hs)).le
    let fUp : ℝ → ℝ := fun s ↦ z s - (I_star - ε)⁻¹
    let fLo : ℝ → ℝ := fun s ↦ z s - (I_star + ε)⁻¹
    set α : ℝ := k * (I_star - ε)
    have hα_pos : 0 < α := mul_pos hk (sub_pos.mpr hε_lt_star)
    set M : ℝ := max |fUp T| |fLo T|
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hM_exp : Tendsto (fun t ↦ M * Real.exp (-α * (t - T))) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -(α * (t - T))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hα_pos)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * (t - T))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hM_exp (δ / 2) (half_pos hδ)
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left T T₁).trans ht
    have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
    have hsub_Ici : Icc T t ⊆ Ici 0 := fun s hs ↦ hT_nonneg.trans hs.1
    have hq_cont_Ioo : ContinuousOn q (Ioo T t) :=
      hq_cont.mono (Ioo_subset_Icc_self.trans hsub_Ici)
    have hq_int : IntervalIntegrable q MeasureTheory.volume T t :=
      (hq_cont.mono hsub_Ici).intervalIntegrable_of_Icc htT
    have hz_Ioo : ∀ s ∈ Ioo T t, HasDerivAt z (k - q s * z s) s := fun s hs ↦
      (hz_deriv s (hT_nonneg.trans_lt hs.1).le).hasDerivAt
        (Ici_mem_nhds (hT_nonneg.trans_lt hs.1))
    have hfUp_le : fUp t ≤ fUp T * Real.exp (-(∫ s in T..t, q s)) := by
      have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul htT
        ((hz_cont.mono hsub_Ici).fun_sub continuousOn_const) hq_cont_Ioo.neg hq_int.neg
        (fun s hs ↦ (hz_Ioo s hs).sub_const _)
        (f' := fun s ↦ k - q s * z s) (q := fun s ↦ -q s) fun s hs ↦ by
          have hcs : c s ≤ ε := (le_abs_self (c s)).trans (hc_bound s hs.1.le)
          have hstar_eps : 0 < I_star - ε := sub_pos.mpr hε_lt_star
          have hdiff : (k - q s * z s) - (-q s) * fUp s = k * (c s - ε) / (I_star - ε) := by
            dsimp [fUp, q]; field_simp [hstar_eps.ne']; ring
          have hle0 : k * (c s - ε) / (I_star - ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr hcs)) hstar_eps.le
          linarith
      simpa only [intervalIntegral.integral_neg] using hcmp
    have hfLo_ge : fLo T * Real.exp (-(∫ s in T..t, q s)) ≤ fLo t := by
      refine TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg htT
        ((hz_cont.mono hsub_Ici).fun_sub continuousOn_const) hq_cont_Ioo hq_int
        (fun s hs ↦ (hz_Ioo s hs).sub_const _)
        (f' := fun s ↦ k - q s * z s) (q := q) fun s hs ↦ ?_
      have hcs : -ε ≤ c s := neg_le_of_abs_le (hc_bound s hs.1.le)
      have hstar_eps : 0 < I_star + ε := by linarith
      have hdiff : (k - q s * z s) + q s * fLo s = k * (ε + c s) / (I_star + ε) := by
        dsimp [fLo, q]; field_simp [hstar_eps.ne']; ring
      rw [hdiff]
      exact div_nonneg (mul_nonneg hk.le (by linarith)) hstar_eps.le
    have hint_q : α * (t - T) ≤ ∫ s in T..t, q s := by
      have hmono := intervalIntegral.integral_mono_on htT intervalIntegrable_const hq_int
        (f := fun _ ↦ α) fun s hs ↦ by
          have hcs : c s ≤ ε := (le_abs_self (c s)).trans (hc_bound s hs.1)
          dsimp only [α, q]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left hcs I_star) hk.le
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    have hexp_le : Real.exp (-(∫ s in T..t, q s)) ≤ Real.exp (-α * (t - T)) :=
      (neg_mul α (t - T)).symm ▸ Real.exp_le_exp.mpr (neg_le_neg hint_q)
    have hM_small : M * Real.exp (-α * (t - T)) < δ / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hM_nonneg,
        abs_of_pos (Real.exp_pos _)] using hT₁ t htT₁
    have hexp_pos : 0 < Real.exp (-(∫ s in T..t, q s)) := Real.exp_pos _
    have hfUp_bound : fUp t < δ / 2 := calc
      fUp t ≤ fUp T * Real.exp (-(∫ s in T..t, q s)) := hfUp_le
      _ ≤ |fUp T| * Real.exp (-(∫ s in T..t, q s)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hexp_pos.le
      _ ≤ M * Real.exp (-α * (t - T)) :=
        mul_le_mul (le_max_left _ _) hexp_le hexp_pos.le hM_nonneg
      _ < δ / 2 := hM_small
    have hfLo_bound : -(δ / 2) < fLo t := by
      have h1 : |fLo T| * Real.exp (-(∫ s in T..t, q s)) ≤ M * Real.exp (-α * (t - T)) :=
        mul_le_mul (le_max_right _ _) hexp_le hexp_pos.le hM_nonneg
      have h2 : -(|fLo T| * Real.exp (-(∫ s in T..t, q s))) ≤
          fLo T * Real.exp (-(∫ s in T..t, q s)) := by
        simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le (fLo T)) hexp_pos.le
      linarith
    have hup_eq : z t - I_star⁻¹ = fUp t + ((I_star - ε)⁻¹ - I_star⁻¹) := by dsimp [fUp]; ring
    have hlo_eq : z t - I_star⁻¹ = fLo t + ((I_star + ε)⁻¹ - I_star⁻¹) := by dsimp [fLo]; ring
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(abs_lt.mp hlo_close).1], by linarith [(abs_lt.mp hup_close).2]⟩
  have hinv_tendsto : Tendsto (fun t ↦ (z t)⁻¹) atTop (𝓝 (I_star⁻¹)⁻¹) :=
    (continuousAt_inv₀ (inv_ne_zero hI_star.ne')).tendsto.comp hz_tendsto
  simpa [z, inv_inv] using hinv_tendsto

end ExponentialAndBernoulli

/-! ### 4. Positive & Negative Stability and Convergence Witnesses -/

section Witnesses

/-- `[Nontrivial]` stability and instability witnesses for `2 × 2` real matrices and
`ODE.IsPlanarCharRoot`: (1) a Hurwitz-stable spiral matrix with eigenvalues `-1 ± 2i`,
(2) a negative-determinant saddle matrix with negative trace and a positive real root,
(3) a traceless center with root `i` showing strict `trace < 0` sharpness, and
(4) a positive-trace unstable spiral matrix with positive determinant. -/
theorem exists_isPlanarCharRoot_re_neg_and_not :
    (∃ M₁ : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ μ : ℂ, (M₁.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0) ∧
      (M₁.map Complex.ofReal).charpoly.eval (-1 + 2 * Complex.I) = 0) ∧
    (∃ M₂ : Matrix (Fin 2) (Fin 2) ℝ,
      M₂.trace < 0 ∧ M₂.det < 0 ∧
      (∃ μ : ℝ, 0 < μ ∧ IsPlanarCharRoot (M₂ 0 0) (M₂ 0 1) (M₂ 1 0) (M₂ 1 1) μ) ∧
      ¬ (∀ μ : ℂ, (M₂.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0)) ∧
    (∃ M₃ : Matrix (Fin 2) (Fin 2) ℝ,
      M₃.trace = 0 ∧ 0 < M₃.det ∧ IsPlanarCharRoot (M₃ 0 0) (M₃ 0 1) (M₃ 1 0) (M₃ 1 1) Complex.I ∧
      ¬ (∀ μ : ℂ, (M₃.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0)) ∧
    (∃ M₄ : Matrix (Fin 2) (Fin 2) ℝ,
      0 < M₄.trace ∧ 0 < M₄.det ∧
      ¬ (∀ μ : ℂ, (M₄.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0)) := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -1 else 2) else (if j = 0 then -2 else -1)
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -2) else 0
  let M₃ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)
  let M₄ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then -2 else 1)
  refine ⟨⟨M₁, ?_, ?_⟩, ⟨M₂, ?_, ?_, ?_, ?_⟩, ⟨M₃, ?_, ?_, ?_, ?_⟩, ⟨M₄, ?_, ?_, ?_⟩⟩
  · rw [forall_re_neg_of_charpoly_finTwo_iff]
    norm_num [M₁, Matrix.trace_fin_two, Matrix.det_fin_two]
  · rw [isPlanarCharRoot_iff_charpoly, isPlanarCharRoot_iff]
    simp only [M₁, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · norm_num [M₂, Matrix.trace_fin_two]
  · norm_num [M₂, Matrix.det_fin_two]
  · exact exists_pos_of_isPlanarCharRoot_of_det_neg (by norm_num [M₂])
  · rw [forall_re_neg_of_charpoly_finTwo_iff]; norm_num [M₂, Matrix.det_fin_two]
  · norm_num [M₃, Matrix.trace_fin_two]
  · norm_num [M₃, Matrix.det_fin_two]
  · rw [isPlanarCharRoot_iff]
    simp only [M₃, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num [Complex.I_sq]
  · rw [forall_re_neg_of_charpoly_finTwo_iff]; norm_num [M₃, Matrix.trace_fin_two]
  · norm_num [M₄, Matrix.trace_fin_two]
  · norm_num [M₄, Matrix.det_fin_two]
  · rw [forall_re_neg_of_charpoly_finTwo_iff]; norm_num [M₄, Matrix.trace_fin_two]

/-- Positive and negative sign separation witnesses for `ODE.planarDivergence` and its Dulac
reciprocal-multiplier identity. -/
theorem planarDivergence_sign_witness (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    planarDivergence (fun s _ ↦ -s) (fun _ t ↦ -2 * t) x y = -3 ∧
    planarDivergence (fun s _ ↦ s) (fun _ t ↦ t) x y = 2 ∧
    planarDivergence (fun s t ↦ (s * t)⁻¹ * s) (fun s t ↦ (s * t)⁻¹ * t) x y = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hdy : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) y :=
      ((hasDerivAt_const y (-2 : ℝ)).mul (hasDerivAt_id y)).congr_deriv (by ring)
    rw [planarDivergence_eq_add (f := fun s _ ↦ -s) (g := fun _ t ↦ -2 * t)
      (hasDerivAt_id x).neg hdy]
    norm_num
  · rw [planarDivergence_eq_add (f := fun s _ ↦ s) (g := fun _ t ↦ t)
      (hasDerivAt_id x) (hasDerivAt_id y)]
    norm_num
  · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have hux : HasDerivAt (fun s ↦ s * y) y x := by simpa using (hasDerivAt_id x).mul_const y
    have huy : HasDerivAt (fun t ↦ x * t) x y := by simpa using (hasDerivAt_id y).const_mul x
    refine (planarDivergence_inv_mul_eq hux huy hxy (hasDerivAt_id x) (hasDerivAt_id y)).trans ?_
    field_simp [hxy]; ring

/-- Explicit positive decay witness and `d = 0` sharpness counterexample for
`ODE.tendsto_zero_of_exp_damped_ode`. -/
theorem exists_exp_damped_ode_witness_and_counterexample :
    (∃ (d ν β : ℝ) (I R : ℝ → ℝ),
      0 < d ∧ 0 ≤ ν ∧ 0 ≤ β ∧ ContinuousOn I (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ I t) ∧
      (∀ t ≥ 0, HasDerivWithinAt R (-(d + ν * β * I t) * R t) (Ici 0) t) ∧
      Tendsto R atTop (𝓝 0) ∧ (∀ t ≥ 0, |R t| ≤ |R 0| * Real.exp (-d * t))) ∧
    (∃ (d ν β : ℝ) (I R : ℝ → ℝ),
      0 ≤ d ∧ 0 ≤ ν ∧ 0 ≤ β ∧ ContinuousOn I (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ I t) ∧
      (∀ t ≥ 0, HasDerivWithinAt R (-(d + ν * β * I t) * R t) (Ici 0) t) ∧
      ¬ Tendsto R atTop (𝓝 0)) := by
  have hR_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ Real.exp (-2 * s))
        (-(1 + 1 * 1 * (1 : ℝ)) * Real.exp (-2 * t)) (Ici 0) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t :=
      ((hasDerivAt_const t (-2 : ℝ)).mul (hasDerivAt_id t)).congr_deriv (by ring)
    exact hlin.exp.hasDerivWithinAt.congr_deriv (by ring)
  refine ⟨⟨1, 1, 1, fun _ ↦ 1, fun t ↦ Real.exp (-2 * t),
      zero_lt_one, zero_le_one, zero_le_one, continuousOn_const, fun _ _ ↦ zero_le_one,
      hR_deriv, ?_, ?_⟩,
    ⟨0, 0, 0, fun _ ↦ 1, fun _ ↦ 1,
      le_rfl, le_rfl, le_rfl, continuousOn_const, fun _ _ ↦ zero_le_one, ?_, ?_⟩⟩
  · exact tendsto_zero_of_exp_damped_ode zero_lt_one zero_le_one zero_le_one
      continuousOn_const (fun _ _ ↦ zero_le_one) hR_deriv
  · intro t ht
    exact abs_le_abs_zero_mul_exp_of_exp_damped_ode zero_le_one zero_le_one
      continuousOn_const (fun _ _ ↦ zero_le_one) hR_deriv ht
  · intro t _
    simpa only [add_zero, zero_mul, neg_zero] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)
  · intro h
    have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h01

/-- Explicit coupled non-autonomous Bernoulli convergence witness `(I(t) = 1 + (t + 1)⁻¹,
c(t) = -(t + 2)⁻¹)` together with counterexamples when `c ↛ 0` or positivity fails (`I ≡ 0`). -/
theorem exists_coupled_bernoulli_ode_witness_and_counterexamples :
    (∃ (k I_star : ℝ) (I c : ℝ → ℝ),
      0 < k ∧ 0 < I_star ∧ ContinuousOn c (Ici 0) ∧ Tendsto c atTop (𝓝 0) ∧
      (∀ t ≥ 0, c t ≠ 0) ∧ (∀ t ≥ 0, 0 < I t) ∧
      (∀ t ≥ 0, HasDerivWithinAt I (k * I t * (I_star - I t - c t)) (Ici 0) t) ∧
      Tendsto I atTop (𝓝 I_star)) ∧
    (∃ (k I_star : ℝ) (I c : ℝ → ℝ),
      0 < k ∧ 0 < I_star ∧ ContinuousOn c (Ici 0) ∧ (∀ t ≥ 0, 0 < I t) ∧
      (∀ t ≥ 0, HasDerivWithinAt I (k * I t * (I_star - I t - c t)) (Ici 0) t) ∧
      ¬ Tendsto I atTop (𝓝 I_star)) ∧
    (∃ (k I_star : ℝ) (I c : ℝ → ℝ),
      0 < k ∧ 0 < I_star ∧ ContinuousOn c (Ici 0) ∧ Tendsto c atTop (𝓝 0) ∧
      (∀ t ≥ 0, 0 ≤ I t) ∧
      (∀ t ≥ 0, HasDerivWithinAt I (k * I t * (I_star - I t - c t)) (Ici 0) t) ∧
      ¬ Tendsto I atTop (𝓝 I_star)) := by
  let I₁ : ℝ → ℝ := fun t ↦ 1 + (t + 1)⁻¹
  let c₁ : ℝ → ℝ := fun t ↦ -(t + 2)⁻¹
  have hc₁_cont : ContinuousOn c₁ (Ici 0) := fun t (ht : 0 ≤ t) ↦
    ((continuousWithinAt_id.add continuousWithinAt_const).inv₀
      (by change t + 2 ≠ 0; linarith)).neg
  have hc₁_lim : Tendsto c₁ atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ (t + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id)
    simpa only [c₁, neg_zero] using hlim.neg
  have hI₁_deriv : ∀ t ≥ 0, HasDerivWithinAt I₁ (1 * I₁ t * (1 - I₁ t - c₁ t)) (Ici 0) t := by
    intro t (ht : 0 ≤ t)
    have ht1 : t + 1 ≠ 0 := by linarith
    have ht2 : t + 2 ≠ 0 := by linarith
    have hd : HasDerivAt I₁ (-1 / (t + 1) ^ 2) t := by
      simpa [I₁] using (((hasDerivAt_id t).add_const (1 : ℝ)).inv ht1).const_add (1 : ℝ)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp [I₁, c₁]; field_simp [ht1, ht2]; ring
  refine ⟨⟨1, 1, I₁, c₁, zero_lt_one, zero_lt_one, hc₁_cont, hc₁_lim,
      fun t (ht : 0 ≤ t) ↦ neg_ne_zero.mpr (inv_ne_zero (by linarith)),
      fun t (ht : 0 ≤ t) ↦ by positivity, hI₁_deriv, ?_⟩,
    ⟨1, 1, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, zero_lt_one, zero_lt_one, continuousOn_const,
      fun _ _ ↦ by norm_num, fun t _ ↦ ?_, ?_⟩,
    ⟨1, 1, fun _ ↦ 0, fun _ ↦ 0, zero_lt_one, zero_lt_one, continuousOn_const, tendsto_const_nhds,
      fun _ _ ↦ le_rfl, fun t _ ↦ ?_, ?_⟩⟩
  · exact tendsto_equilibrium_of_coupled_bernoulli_ode zero_lt_one zero_lt_one hc₁_cont hc₁_lim
      (fun t (ht : 0 ≤ t) ↦ by positivity) hI₁_deriv
  · exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 / 2 : ℝ)).congr_deriv (by norm_num)
  · intro h; have hEq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at hEq
  · exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)).congr_deriv (by norm_num)
  · intro h; have hEq : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h; norm_num at hEq

end Witnesses

end ODE

end
