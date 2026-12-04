module

public import PaperLib.NumberTheory.BernoulliPolynomial.DoubleBernoulli
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Mellin Continuation and Double Dirichlet Series of the Two-Dimensional Barnes Zeta Function

This module defines the two-dimensional Barnes zeta function
$\zeta_{B2}(s, \gamma \mid \alpha, \beta)$ across $\mathbb{C}$ via Mellin splitting and
arbitrary-order Taylor subtraction of `Real.barnesGeneratingKernel`, and establishes its
truncation-order independence, Mellin integral representation, double Dirichlet series on
$\mathrm{Re}(s) > 2$, and period symmetry under standard Lean axioms:
* `BarnesZeta.barnesTaylorCoeff`, `BarnesZeta.barnesResolvedPole`, `BarnesZeta.barnesRemainder`,
  `BarnesZeta.barnesZetaAux`, and `BarnesZeta.barnesZeta2` define the Taylor coefficients
  $c_n(\gamma \mid \alpha, \beta)$, the entire resolved reciprocal-Gamma factors
  $E_m(s) = \Gamma(s + m + 1)^{-1} \prod_{j=0}^{m-1} (s + j)$, the Taylor remainder on $\mathbb{R}$,
  the order-$(M + 2)$ Mellin continuation expression
  $\mathcal{Z}_{M+2}(s; \gamma \mid \alpha, \beta)$, and the canonical two-dimensional Barnes zeta
  function $\zeta_{B2}(s, \gamma \mid \alpha, \beta)$ (guarded to `0` outside
  $\gamma, \alpha, \beta > 0$);
* absolute integrability of the $(0, 1]$ and $(1, \infty)$ Mellin integrals on
  $\mathrm{Re}(s) > -M$, stepwise and general truncation-order independence
  `BarnesZeta.barnesZeta2_eq_barnesZetaAux`;
* full Mellin integral representations `BarnesZeta.barnesZeta2_eq_mellin_of_two_lt_re` and
  `BarnesZeta.barnesZeta2_eq_integral_exp_of_two_lt_re`, unconditional summability and `HasSum`
  evaluation of the double Dirichlet series on $\mathrm{Re}(s) > 2$, and global period symmetry
  `BarnesZeta.barnesZeta2_swap`.

## Main declarations

* `BarnesZeta.barnesTaylorCoeff`, `BarnesZeta.barnesTaylorCoeff_def`,
  `BarnesZeta.barnesTaylorCoeff_zero`, `BarnesZeta.barnesTaylorCoeff_one`,
  `BarnesZeta.barnesTaylorCoeff_swap`: complex Taylor coefficients of the Barnes generating kernel.
* `BarnesZeta.barnesResolvedPole`, `BarnesZeta.barnesResolvedPole_def`,
  `BarnesZeta.barnesResolvedPole_zero`, `BarnesZeta.differentiable_barnesResolvedPole`: entire
  resolved reciprocal-Gamma factors.
* `BarnesZeta.barnesRemainder`, `BarnesZeta.barnesRemainder_def`,
  `BarnesZeta.continuous_barnesRemainder`, `BarnesZeta.barnesZetaAux`,
  `BarnesZeta.barnesZetaAux_def`, `BarnesZeta.barnesZetaAux_eq_barnesRemainder`,
  `BarnesZeta.barnesZeta2`, `BarnesZeta.barnesZeta2_def`, `BarnesZeta.barnesZeta2_of_not_pos`,
  `BarnesZeta.barnesZeta2_of_pos`: two-dimensional Barnes zeta continuation and domain guards.
* `BarnesZeta.integrableOn_barnesZetaAux_Ioc`, `BarnesZeta.integrableOn_barnesRemainder_Ioc`,
  `BarnesZeta.integrableOn_barnesZetaAux_Ioi`, `BarnesZeta.barnesZetaAux_succ_eq`,
  `BarnesZeta.barnesZeta2_eq_barnesZetaAux`: absolute integrability and truncation-order
  independence.
* `BarnesZeta.integrableOn_barnesMellin_Ioi`, `BarnesZeta.barnesZeta2_eq_mellin_of_two_lt_re`,
  `BarnesZeta.barnesZeta2_eq_integral_exp_of_two_lt_re`, `BarnesZeta.summable_barnesDirichlet`,
  `BarnesZeta.hasSum_barnesDirichlet`, `BarnesZeta.barnesZeta2_eq_tsum_of_two_lt_re`,
  `BarnesZeta.barnesZeta2_eq_iterated_tsum_of_two_lt_re`, `BarnesZeta.barnesZeta2_swap`: Mellin
  transform, double Dirichlet series on $\mathrm{Re}(s) > 2$, and period symmetry.
-/

public section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Nat Topology

namespace BarnesZeta

/-! ### Definitions and basic algebraic properties -/

/-- The $n$-th Taylor coefficient
$c_n(\gamma \mid \alpha, \beta) = (-1)^n B_n^{(2)}(\gamma \mid \alpha, \beta) / (\alpha\beta\, n!)$
of the Barnes generating kernel at $t = 0$, coerced to $\mathbb{C}$. -/
noncomputable def barnesTaylorCoeff (n : ℕ) (γ α β : ℝ) : ℂ :=
  (((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ)) : ℝ) : ℂ)

/-- Definitional unfolding of `BarnesZeta.barnesTaylorCoeff`. -/
theorem barnesTaylorCoeff_def (n : ℕ) (γ α β : ℝ) :
    barnesTaylorCoeff n γ α β =
      (((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ)) : ℝ) : ℂ) := by
  rfl

/-- Closed form $c_0(\gamma \mid \alpha, \beta) = 1 / (\alpha\beta)$. -/
@[simp, grind =]
theorem barnesTaylorCoeff_zero (γ α β : ℝ) :
    barnesTaylorCoeff 0 γ α β = 1 / ((α : ℂ) * (β : ℂ)) := by
  rw [barnesTaylorCoeff_def, Real.doubleBernoulli_zero]; norm_num

/-- Closed form $c_1(\gamma \mid \alpha, \beta) = (\alpha + \beta - 2\gamma) / (2\alpha\beta)$. -/
theorem barnesTaylorCoeff_one (γ α β : ℝ) :
    barnesTaylorCoeff 1 γ α β = ((α + β - 2 * γ : ℝ) : ℂ) / (2 * (α : ℂ) * (β : ℂ)) := by
  rw [barnesTaylorCoeff_def, Real.doubleBernoulli_one]
  have hreal : (-1 : ℝ) ^ 1 * (γ - (α + β) / 2) / (α * β * ((1 : ℕ).factorial : ℝ)) =
      (α + β - 2 * γ) / (2 * α * β) := by
    rw [pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
      show (-1 : ℝ) * (γ - (α + β) / 2) = (α + β - 2 * γ) / 2 by ring, div_div]
    congr 1; ring
  rw [hreal]; push_cast; rfl

/-- Period symmetry of `BarnesZeta.barnesTaylorCoeff` in $(\alpha, \beta)$. -/
theorem barnesTaylorCoeff_swap (n : ℕ) (γ α β : ℝ) :
    barnesTaylorCoeff n γ β α = barnesTaylorCoeff n γ α β := by
  rw [barnesTaylorCoeff_def, barnesTaylorCoeff_def, Real.doubleBernoulli_swap n γ α β, mul_comm β α]

/-- The entire resolved reciprocal-Gamma factor
$E_m(s) = \Gamma(s + m + 1)^{-1} \prod_{j=0}^{m-1} (s + j)$ resolving the apparent pole of
$(\Gamma(s)(s + m))^{-1}$ at $s = -m$. -/
noncomputable def barnesResolvedPole (m : ℕ) (s : ℂ) : ℂ :=
  (Complex.Gamma (s + (m : ℂ) + 1))⁻¹ * ∏ j ∈ Finset.range m, (s + (j : ℂ))

/-- Definitional unfolding of `BarnesZeta.barnesResolvedPole`. -/
theorem barnesResolvedPole_def (m : ℕ) (s : ℂ) :
    barnesResolvedPole m s =
      (Complex.Gamma (s + (m : ℂ) + 1))⁻¹ * ∏ j ∈ Finset.range m, (s + (j : ℂ)) := by
  rfl

/-- At $m = 0$, `BarnesZeta.barnesResolvedPole 0 s` equals `(Complex.Gamma (s + 1))⁻¹`. -/
@[simp, grind =]
theorem barnesResolvedPole_zero (s : ℂ) :
    barnesResolvedPole 0 s = (Complex.Gamma (s + 1))⁻¹ := by
  simp [barnesResolvedPole_def]

/-- For every $m \in \mathbb{N}$, `BarnesZeta.barnesResolvedPole m` is entire on $\mathbb{C}$. -/
@[fun_prop]
theorem differentiable_barnesResolvedPole (m : ℕ) :
    Differentiable ℂ (barnesResolvedPole m) := by
  rw [funext (barnesResolvedPole_def m)]
  refine (Complex.differentiable_one_div_Gamma.comp
    ((differentiable_id.add_const (m : ℂ)).add_const 1)).mul ?_
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact differentiable_const 1
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (differentiable_id.add_const (k : ℂ))

private lemma inv_Gamma_eq_barnesResolvedPole_mul (M : ℕ) (s : ℂ) :
    (Complex.Gamma s)⁻¹ = barnesResolvedPole M s * (s + (M : ℂ)) := by
  have hrec : ∀ m : ℕ, (Complex.Gamma s)⁻¹ =
      (Complex.Gamma (s + (m : ℂ)))⁻¹ * ∏ j ∈ Finset.range m, (s + (j : ℂ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + (k : ℂ)),
        Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
      ring
  have hM := hrec (M + 1)
  rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc] at hM
  rw [hM, barnesResolvedPole_def]; ring

/-- The order-$(M + 2)$ Taylor remainder of `Real.barnesGeneratingKernel` at $t = 0$. -/
noncomputable def barnesRemainder (M : ℕ) (γ α β t : ℝ) : ℝ :=
  Real.barnesGeneratingKernel γ α β t -
    ∑ n ∈ Finset.range (M + 2),
      ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ))) * t ^ n

/-- Definitional unfolding of `BarnesZeta.barnesRemainder`. -/
theorem barnesRemainder_def (M : ℕ) (γ α β t : ℝ) :
    barnesRemainder M γ α β t =
      Real.barnesGeneratingKernel γ α β t -
        ∑ n ∈ Finset.range (M + 2),
          ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ))) *
            t ^ n := by
  rfl

/-- Continuity of `t ↦ BarnesZeta.barnesRemainder M γ α β t` on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_barnesRemainder (M : ℕ) (γ α β : ℝ) :
    Continuous (barnesRemainder M γ α β) := by
  rw [funext (barnesRemainder_def M γ α β)]
  exact (Real.continuous_barnesGeneratingKernel γ α β).sub (by fun_prop)

/-- The order-$(M + 2)$ Mellin continuation expression
$\mathcal{Z}_{M+2}(s; \gamma \mid \alpha, \beta)$ for the two-dimensional Barnes zeta function,
valid on the half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > -M\}$. -/
noncomputable def barnesZetaAux (M : ℕ) (s : ℂ) (γ α β : ℝ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ((∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) *
        (((Real.barnesGeneratingKernel γ α β t -
          ∑ n ∈ Finset.range (M + 2),
            ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ))) *
              t ^ n : ℝ) : ℂ))) +
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 3) *
        ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)) +
    barnesTaylorCoeff 0 γ α β / (Complex.Gamma s * (s - 2)) +
    barnesTaylorCoeff 1 γ α β / (Complex.Gamma s * (s - 1)) +
    ∑ m ∈ Finset.range M, barnesTaylorCoeff (m + 2) γ α β * barnesResolvedPole m s

/-- Definitional unfolding of `BarnesZeta.barnesZetaAux`. -/
theorem barnesZetaAux_def (M : ℕ) (s : ℂ) (γ α β : ℝ) :
    barnesZetaAux M s γ α β =
      (Complex.Gamma s)⁻¹ *
        ((∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) *
            (((Real.barnesGeneratingKernel γ α β t -
              ∑ n ∈ Finset.range (M + 2),
                ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ))) *
                  t ^ n : ℝ) : ℂ))) +
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 3) *
            ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)) +
        barnesTaylorCoeff 0 γ α β / (Complex.Gamma s * (s - 2)) +
        barnesTaylorCoeff 1 γ α β / (Complex.Gamma s * (s - 1)) +
        ∑ m ∈ Finset.range M, barnesTaylorCoeff (m + 2) γ α β * barnesResolvedPole m s := by
  rfl

/-- Representation of `BarnesZeta.barnesZetaAux` with the $(0, 1]$ integrand written via
`BarnesZeta.barnesRemainder`. -/
theorem barnesZetaAux_eq_barnesRemainder (M : ℕ) (s : ℂ) (γ α β : ℝ) :
    barnesZetaAux M s γ α β =
      (Complex.Gamma s)⁻¹ *
        ((∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ)) +
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 3) *
            ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)) +
        barnesTaylorCoeff 0 γ α β / (Complex.Gamma s * (s - 2)) +
        barnesTaylorCoeff 1 γ α β / (Complex.Gamma s * (s - 1)) +
        ∑ m ∈ Finset.range M, barnesTaylorCoeff (m + 2) γ α β * barnesResolvedPole m s := by
  rfl

/-- The meromorphically continued two-dimensional Barnes zeta function
$\zeta_{B2}(s, \gamma \mid \alpha, \beta)$ for $s \in \mathbb{C}$ and $\gamma, \alpha, \beta \in
\mathbb{R}$, defined via `BarnesZeta.barnesZetaAux` at order
$M(s) = \lceil \max(0, 1 - \mathrm{Re}(s)) \rceil$ when $\gamma > 0$, $\alpha > 0$, and $\beta > 0$,
and guarded to `0` otherwise. -/
noncomputable def barnesZeta2 (s : ℂ) (γ α β : ℝ) : ℂ :=
  if 0 < γ ∧ 0 < α ∧ 0 < β then
    barnesZetaAux (Nat.ceil (max (0 : ℝ) (1 - s.re))) s γ α β
  else 0

/-- Definitional unfolding of `BarnesZeta.barnesZeta2`. -/
theorem barnesZeta2_def (s : ℂ) (γ α β : ℝ) :
    barnesZeta2 s γ α β =
      if 0 < γ ∧ 0 < α ∧ 0 < β then
        barnesZetaAux (Nat.ceil (max (0 : ℝ) (1 - s.re))) s γ α β
      else 0 := by
  rfl

/-- Domain guard: `BarnesZeta.barnesZeta2 s γ α β = 0` whenever `¬(0 < γ ∧ 0 < α ∧ 0 < β)`. -/
@[simp, grind =]
theorem barnesZeta2_of_not_pos (s : ℂ) {γ α β : ℝ} (h : ¬(0 < γ ∧ 0 < α ∧ 0 < β)) :
    barnesZeta2 s γ α β = 0 := by
  rw [barnesZeta2_def, ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

/-- Unfolding of `BarnesZeta.barnesZeta2` for positive shift and periods `0 < γ`, `0 < α`,
`0 < β`. -/
theorem barnesZeta2_of_pos (s : ℂ) {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 s γ α β = barnesZetaAux (Nat.ceil (max (0 : ℝ) (1 - s.re))) s γ α β := by
  rw [barnesZeta2_def, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hα, hβ⟩).elim]

/-! ### Integrability and truncation-order independence -/

private lemma continuousOn_cpow_of_subset_Ioi {S : Set ℝ} (hS : S ⊆ Ioi 0) (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ w) S := fun _ ht ↦
  ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (hS ht))).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma integrableOn_rpow_Ioc_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-γ * t)) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1)) (Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent ha
  rw [← mul_zero γ, ← integrableOn_Ioi_comp_mul_left_iff _ _ hγ] at h1
  refine IntegrableOn.congr_fun (h1.const_mul (γ ^ (1 - a))) (fun t (ht : 0 < t) ↦ ?_)
    measurableSet_Ioi
  rw [Real.mul_rpow hγ.le ht.le, show -(γ * t) = -γ * t by ring]
  have hγpow : γ ^ (1 - a) * γ ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hγ, show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero]
  linear_combination (t ^ (a - 1) * Real.exp (-γ * t)) * hγpow

/-- Absolute integrability of the $(0, 1]$ Mellin remainder integral with integrand written via
`BarnesZeta.barnesRemainder` for $\mathrm{Re}(s) > -M$ and $\alpha, \beta > 0$. -/
theorem integrableOn_barnesRemainder_Ioc (M : ℕ) {s : ℂ} (hs : -(M : ℝ) < s.re) (γ : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ))
      (Ioc (0 : ℝ) 1) := by
  obtain ⟨C, _, hC⟩ := Real.exists_abs_barnesGeneratingKernel_sub_sum_le γ hα hβ (M + 2)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((continuousOn_cpow_of_subset_Ioi Ioc_subset_Ioi_self (s - 3)).mul
      (Complex.continuous_ofReal.comp
        (continuous_barnesRemainder M γ α β)).continuousOn).aestronglyMeasurable measurableSet_Ioc
  refine ((integrableOn_rpow_Ioc_one (p := s.re + (M : ℝ) - 1) (by linarith)).const_mul C).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_real, Real.norm_eq_abs,
    show (s - 3).re = s.re - 3 by simp]
  calc t ^ (s.re - 3) * |barnesRemainder M γ α β t|
      ≤ t ^ (s.re - 3) * (C * t ^ (M + 2)) :=
        mul_le_mul_of_nonneg_left (hC t (Ioc_subset_Icc_self ht)) (Real.rpow_nonneg ht.1.le _)
    _ = C * (t ^ (s.re - 3) * t ^ ((M + 2 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]; ring
    _ = C * t ^ (s.re + (M : ℝ) - 1) := by
        rw [← Real.rpow_add ht.1]; congr 2; push_cast; ring

/-- Absolute integrability of the Taylor-subtracted $(0, 1]$ Mellin integral in
`BarnesZeta.barnesZetaAux M` for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > -M$ and positive
periods $\alpha, \beta > 0$. -/
theorem integrableOn_barnesZetaAux_Ioc (M : ℕ) {s : ℂ} (hs : -(M : ℝ) < s.re) (γ : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) *
        (((Real.barnesGeneratingKernel γ α β t -
          ∑ n ∈ Finset.range (M + 2),
            ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ))) *
              t ^ n : ℝ) : ℂ)))
      (Ioc (0 : ℝ) 1) := by
  exact integrableOn_barnesRemainder_Ioc M hs γ hα hβ

/-- Absolute integrability of the $(1, \infty)$ Mellin tail integral in `BarnesZeta.barnesZetaAux`
for all $s \in \mathbb{C}$ and positive parameters $\gamma, \alpha, \beta > 0$. -/
theorem integrableOn_barnesZetaAux_Ioi (s : ℂ) {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hβ : 0 < β) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ))
      (Ioi (1 : ℝ)) := by
  let σ : ℝ := max 1 s.re
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left 1 s.re)
  have h1α : 0 < 1 - Real.exp (-α) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -α < 0)]
  have h1β : 0 < 1 - Real.exp (-β) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -β < 0)]
  let K₀ : ℝ := ((1 - Real.exp (-α)) * (1 - Real.exp (-β)))⁻¹
  have hK₀ : 0 ≤ K₀ := inv_nonneg.mpr (mul_pos h1α h1β).le
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ))
      (volume.restrict (Ioi (1 : ℝ))) :=
    ((continuousOn_cpow_of_subset_Ioi (Ioi_subset_Ioi zero_le_one) (s - 3)).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_barnesGeneratingKernel γ α β)).continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  refine (((integrableOn_rpow_mul_exp_neg_mul_Ioi hσ hγ).mono_set
    (Ioi_subset_Ioi zero_le_one)).const_mul K₀).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hpos := (Real.barnesGeneratingKernel_pos γ hα hβ t).le
  have hle := Real.barnesGeneratingKernel_le_of_one_le γ hα hβ ht.le
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos, show (s - 3).re = s.re - 3 by simp]
  have htpow : t ^ (s.re - 3) * t ^ 2 = t ^ (s.re - 1) := by
    rw [show (t ^ 2 : ℝ) = t ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast], ← Real.rpow_add ht0]
    congr 1; push_cast; ring
  calc t ^ (s.re - 3) * Real.barnesGeneratingKernel γ α β t
      ≤ t ^ (s.re - 3) * (t ^ 2 * Real.exp (-γ * t) * K₀) :=
        mul_le_mul_of_nonneg_left (by rwa [div_eq_mul_inv] at hle) (Real.rpow_nonneg ht0.le _)
    _ = K₀ * (t ^ (s.re - 1) * Real.exp (-γ * t)) := by
        linear_combination K₀ * Real.exp (-γ * t) * htpow
    _ ≤ K₀ * (t ^ (σ - 1) * Real.exp (-γ * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith [le_max_right 1 s.re]))
          (Real.exp_pos _).le) hK₀

private lemma integral_Ioc_cpow_one {w : ℂ} (hw : -1 < w.re) :
    (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ w) = 1 / (w + 1) := by
  have hw1 : w + 1 ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h; simp only [add_re, one_re, zero_re] at hre; linarith
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hw),
    ofReal_one, ofReal_zero, one_cpow, zero_cpow hw1, sub_zero]

private lemma integrableOn_cpow_Ioc_one {w : ℂ} (hw : -1 < w.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ w) (Ioc (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' hw)

private lemma cpow_sub_three_mul_nat_pow {t : ℝ} (ht : 0 < t) (s : ℂ) (n : ℕ) :
    (t : ℂ) ^ (s - 3) * ((t ^ n : ℝ) : ℂ) = (t : ℂ) ^ (s + (n : ℂ) - 3) := by
  rw [ofReal_pow, ← cpow_natCast (t : ℂ) n, ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
  congr 1; ring

/-- Stepwise truncation invariance $\mathcal{Z}_{M+3}(s) = \mathcal{Z}_{M+2}(s)$ on the half-plane
$\mathrm{Re}(s) > -M$ for shift $\gamma \in \mathbb{R}$ and positive periods $\alpha, \beta > 0$. -/
theorem barnesZetaAux_succ_eq (M : ℕ) {s : ℂ} (hs : -(M : ℝ) < s.re)
    (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    barnesZetaAux (M + 1) s γ α β = barnesZetaAux M s γ α β := by
  have hsM_re : -1 < (s + (M : ℂ) - 1).re := by simp; linarith
  have hsM_ne : s + (M : ℂ) ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re h; simp only [add_re, natCast_re, zero_re] at hre; linarith
  have hintM : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ))
      (Ioc (0 : ℝ) 1) := integrableOn_barnesRemainder_Ioc M hs γ hα hβ
  have hint_term : IntegrableOn
      (fun t : ℝ ↦ barnesTaylorCoeff (M + 2) γ α β * (t : ℂ) ^ (s + (M : ℂ) - 1))
      (Ioc (0 : ℝ) 1) := (integrableOn_cpow_Ioc_one hsM_re).const_mul _
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder (M + 1) γ α β t : ℂ))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ) -
        barnesTaylorCoeff (M + 2) γ α β * (t : ℂ) ^ (s + (M : ℂ) - 1)) (Ioc (0 : ℝ) 1) := by
    intro t ht
    dsimp only [barnesRemainder]
    rw [show M + 1 + 2 = (M + 2) + 1 by omega, Finset.sum_range_succ, sub_add_eq_sub_sub,
      ofReal_sub, mul_sub, ofReal_mul, ← barnesTaylorCoeff_def]
    congr 1
    rw [← mul_assoc, mul_comm ((t : ℂ) ^ (s - 3)), mul_assoc,
      cpow_sub_three_mul_nat_pow ht.1 s (M + 2),
      show s + ((M + 2 : ℕ) : ℂ) - 3 = s + (M : ℂ) - 1 by push_cast; ring]
  have hint_eq :
      (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) * (barnesRemainder (M + 1) γ α β t : ℂ)) =
        (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 3) * (barnesRemainder M γ α β t : ℂ)) -
          barnesTaylorCoeff (M + 2) γ α β / (s + (M : ℂ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_sub hintM hint_term,
      MeasureTheory.integral_const_mul, integral_Ioc_cpow_one hsM_re,
      show s + (M : ℂ) - 1 + 1 = s + (M : ℂ) by ring, mul_one_div]
  have hpole : (Complex.Gamma s)⁻¹ * (barnesTaylorCoeff (M + 2) γ α β / (s + (M : ℂ))) =
      barnesTaylorCoeff (M + 2) γ α β * barnesResolvedPole M s := by
    rw [inv_Gamma_eq_barnesResolvedPole_mul M s]; field_simp [hsM_ne]
  rw [barnesZetaAux_eq_barnesRemainder (M + 1), barnesZetaAux_eq_barnesRemainder M,
    hint_eq, Finset.sum_range_succ]
  linear_combination -hpole

private lemma barnesZetaAux_eq_of_le {M M' : ℕ} (h : M ≤ M') {s : ℂ} (hs : -(M : ℝ) < s.re)
    (γ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    barnesZetaAux M' s γ α β = barnesZetaAux M s γ α β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, barnesZetaAux_succ_eq (M + k) (by push_cast; linarith) γ hα hβ, ih]

/-- Truncation-order independence: for $\gamma, \alpha, \beta > 0$ and every truncation parameter
$M \in \mathbb{N}$ with $\mathrm{Re}(s) > -M$, `BarnesZeta.barnesZeta2 s γ α β` equals
`BarnesZeta.barnesZetaAux M s γ α β`. -/
theorem barnesZeta2_eq_barnesZetaAux (M : ℕ) {s : ℂ} (hs : -(M : ℝ) < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 s γ α β = barnesZetaAux M s γ α β := by
  set M₀ : ℕ := Nat.ceil (max (0 : ℝ) (1 - s.re))
  have hM₀_re : -(M₀ : ℝ) < s.re := by
    linarith [(le_max_right 0 (1 - s.re)).trans (Nat.le_ceil _)]
  rw [barnesZeta2_of_pos s hγ hα hβ,
    ← barnesZetaAux_eq_of_le (le_max_right M M₀) hM₀_re γ hα hβ,
    barnesZetaAux_eq_of_le (le_max_left M M₀) hs γ hα hβ]

/-! ### Mellin representation and double Dirichlet series on $\mathrm{Re}(s) > 2$ -/

private lemma barnesRemainder_zero_eqOn (s : ℂ) (γ α β : ℝ) :
    EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder 0 γ α β t : ℂ))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ) -
        barnesTaylorCoeff 0 γ α β * (t : ℂ) ^ (s - 3) -
        barnesTaylorCoeff 1 γ α β * (t : ℂ) ^ (s - 2)) (Ioc (0 : ℝ) 1) := by
  intro t ht
  have hp := cpow_sub_three_mul_nat_pow ht.1 s 1
  simp only [pow_one, Nat.cast_one, show s + 1 - 3 = s - 2 by ring] at hp
  dsimp only [barnesRemainder]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ofReal_sub, ofReal_add, ofReal_mul, ofReal_mul, ← barnesTaylorCoeff_def,
    ← barnesTaylorCoeff_def]
  simp only [pow_zero, ofReal_one, mul_one, pow_one]
  linear_combination -barnesTaylorCoeff 1 γ α β * hp

/-- Absolute integrability of the full Mellin kernel $t^{s-3}\Phi(t; \gamma \mid \alpha, \beta)$
on $(0, \infty)$ when $\mathrm{Re}(s) > 2$ and $\gamma, \alpha, \beta > 0$. -/
theorem integrableOn_barnesMellin_Ioi {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := by
  have hs0 : -((0 : ℕ) : ℝ) < s.re := by simp; linarith
  have hint_rem : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * (barnesRemainder 0 γ α β t : ℂ))
      (Ioc (0 : ℝ) 1) := integrableOn_barnesRemainder_Ioc 0 hs0 γ hα hβ
  have hc0 := (integrableOn_cpow_Ioc_one (w := s - 3) (by simp; linarith)).const_mul
    (barnesTaylorCoeff 0 γ α β)
  have hc1 := (integrableOn_cpow_Ioc_one (w := s - 2) (by simp; linarith)).const_mul
    (barnesTaylorCoeff 1 γ α β)
  have hint_Ioc : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ))
      (Ioc (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun ((hint_rem.add hc0).add hc1) (fun t ht ↦ ?_) measurableSet_Ioc
    have heq := barnesRemainder_zero_eqOn s γ α β ht
    simp only [Pi.add_apply] at heq ⊢; linear_combination heq
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint_Ioc.union (integrableOn_barnesZetaAux_Ioi s hγ hα hβ)

/-- Mellin integral representation
$\zeta_{B2}(s, \gamma \mid \alpha, \beta) = \Gamma(s)^{-1} \int_0^{\infty} t^{s-3}
\Phi(t; \gamma \mid \alpha, \beta)\,dt$ on $\mathrm{Re}(s) > 2$. -/
theorem barnesZeta2_eq_mellin_of_two_lt_re {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 s γ α β =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ) := by
  have hs0 : -((0 : ℕ) : ℝ) < s.re := by simp; linarith
  rw [barnesZeta2_eq_barnesZetaAux 0 hs0 hγ hα hβ, barnesZetaAux_eq_barnesRemainder]
  simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  have hint_Ioc := (integrableOn_barnesMellin_Ioi hs hγ hα hβ).mono_set
    (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hint_Ioi := integrableOn_barnesZetaAux_Ioi s hγ hα hβ
  have hc0 : IntegrableOn (fun t : ℝ ↦ barnesTaylorCoeff 0 γ α β * (t : ℂ) ^ (s - 3))
      (Ioc (0 : ℝ) 1) := (integrableOn_cpow_Ioc_one (w := s - 3) (by simp; linarith)).const_mul _
  have hc1 : IntegrableOn (fun t : ℝ ↦ barnesTaylorCoeff 1 γ α β * (t : ℂ) ^ (s - 2))
      (Ioc (0 : ℝ) 1) := (integrableOn_cpow_Ioc_one (w := s - 2) (by simp; linarith)).const_mul _
  have hdiff0 : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ) -
        barnesTaylorCoeff 0 γ α β * (t : ℂ) ^ (s - 3)) (Ioc (0 : ℝ) 1) := hint_Ioc.sub hc0
  rw [setIntegral_congr_fun measurableSet_Ioc (barnesRemainder_zero_eqOn s γ α β),
    integral_sub hdiff0 hc1, integral_sub hint_Ioc hc0,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioc_cpow_one (by simp; linarith : -1 < (s - 3).re),
    integral_Ioc_cpow_one (by simp; linarith : -1 < (s - 2).re),
    show s - 3 + 1 = s - 2 by ring, show s - 2 + 1 = s - 1 by ring]
  have hunion :
      (∫ t in Ioc (0 : ℝ) 1,
          (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)) +
        (∫ t in Ioi (1 : ℝ),
          (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ)) =
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 3) * ((Real.barnesGeneratingKernel γ α β t : ℝ) : ℂ) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi,
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [div_eq_mul_inv (barnesTaylorCoeff 0 γ α β), mul_inv (Complex.Gamma s),
    div_eq_mul_inv (barnesTaylorCoeff 1 γ α β), mul_inv (Complex.Gamma s)]
  simp only [one_div]
  linear_combination (Complex.Gamma s)⁻¹ * hunion

/-- Explicit exponential Mellin integral representation
$\zeta_{B2}(s, \gamma \mid \alpha, \beta) = \Gamma(s)^{-1} \int_0^{\infty}
\frac{t^{s-1} e^{-\gamma t}}{(1 - e^{-\alpha t})(1 - e^{-\beta t})}\,dt$ on $\mathrm{Re}(s) > 2$. -/
theorem barnesZeta2_eq_integral_exp_of_two_lt_re {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 s γ α β =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * (Real.exp (-γ * t) : ℂ) /
            ((1 - (Real.exp (-α * t) : ℂ)) * (1 - (Real.exp (-β * t) : ℂ))) := by
  rw [barnesZeta2_eq_mellin_of_two_lt_re hs hγ hα hβ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hp := cpow_sub_three_mul_nat_pow ht s 2
  simp only [ofReal_pow, Nat.cast_ofNat, show s + 2 - 3 = s - 1 by ring] at hp
  rw [Real.barnesGeneratingKernel_of_ne_zero γ hα hβ ht.ne']
  push_cast
  rw [mul_div_assoc', ← mul_assoc, hp]

private lemma summable_inv_linear_rpow {σ γ α β : ℝ} (hσ : 2 < σ)
    (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    Summable (fun p : ℕ × ℕ ↦ ‖(1 : ℂ)‖ / (γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β) ^ σ) := by
  let δ : ℝ := min γ (min α β)
  have hδ : 0 < δ := lt_min hγ (lt_min hα hβ)
  have h1d : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ (σ / 2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < σ / 2))
  have hprod : Summable (fun p : ℕ × ℕ ↦ δ ^ (-σ) *
      ((1 / ((p.1 + 1 : ℕ) : ℝ) ^ (σ / 2)) * (1 / ((p.2 + 1 : ℕ) : ℝ) ^ (σ / 2)))) :=
    (h1d.mul_of_nonneg h1d (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (δ ^ (-σ))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
  rw [norm_one]
  set x : ℝ := (p.1 : ℝ); set y : ℝ := (p.2 : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg p.1; have hy : 0 ≤ y := Nat.cast_nonneg p.2
  have hlin : δ * (1 + x + y) ≤ γ + x * α + y * β := by
    have := min_le_left γ (min α β)
    have := (min_le_right γ (min α β)).trans (min_le_left α β)
    have := (min_le_right γ (min α β)).trans (min_le_right α β)
    nlinarith
  have hrpow1 : ((x + 1) * (y + 1)) ^ (σ / 2) ≤ (1 + x + y) ^ σ := by
    calc ((x + 1) * (y + 1)) ^ (σ / 2)
        ≤ ((1 + x + y) ^ 2) ^ (σ / 2) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = (1 + x + y) ^ σ := by
          rw [← Real.rpow_natCast (1 + x + y) 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
  have hrpow2 : δ ^ σ * ((x + 1) ^ (σ / 2) * (y + 1) ^ (σ / 2)) ≤ (γ + x * α + y * β) ^ σ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    calc δ ^ σ * ((x + 1) * (y + 1)) ^ (σ / 2)
        ≤ δ ^ σ * (1 + x + y) ^ σ := mul_le_mul_of_nonneg_left hrpow1 (by positivity)
      _ = (δ * (1 + x + y)) ^ σ := (Real.mul_rpow hδ.le (by positivity)).symm
      _ ≤ (γ + x * α + y * β) ^ σ := Real.rpow_le_rpow (by positivity) hlin (by positivity)
  have hrhs : δ ^ (-σ) * ((1 / ((p.1 + 1 : ℕ) : ℝ) ^ (σ / 2)) *
      (1 / ((p.2 + 1 : ℕ) : ℝ) ^ (σ / 2))) =
      1 / (δ ^ σ * ((x + 1) ^ (σ / 2) * (y + 1) ^ (σ / 2))) := by
    rw [Real.rpow_neg hδ.le]; push_cast [x, y]; field_simp
  rw [hrhs]
  exact one_div_le_one_div_of_le (by positivity) hrpow2

/-- Unconditional summability of the double Barnes Dirichlet series
$\bigl((\gamma + m\alpha + n\beta)^{-s}\bigr)_{(m,n) \in \mathbb{N}^2}$ on $\mathrm{Re}(s) > 2$
for positive parameters $\gamma, \alpha, \beta > 0$. -/
theorem summable_barnesDirichlet {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    Summable (fun p : ℕ × ℕ ↦ 1 / ((γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β : ℝ) : ℂ) ^ s) := by
  refine Summable.of_norm_bounded (summable_inv_linear_rpow hs hγ hα hβ) fun p ↦ ?_
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos (by positivity)]

/-- Unconditional `HasSum` evaluation of the double Barnes Dirichlet series to
`BarnesZeta.barnesZeta2` on $\mathrm{Re}(s) > 2$ for $\gamma, \alpha, \beta > 0$. -/
theorem hasSum_barnesDirichlet {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    HasSum (fun p : ℕ × ℕ ↦ 1 / ((γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β : ℝ) : ℂ) ^ s)
      (barnesZeta2 s γ α β) := by
  let p : ℕ × ℕ → ℝ := fun q ↦ γ + (q.1 : ℝ) * α + (q.2 : ℝ) * β
  let F : ℝ → ℂ := fun t ↦
    ((Real.exp (-γ * t) / ((1 - Real.exp (-α * t)) * (1 - Real.exp (-β * t))) : ℝ) : ℂ)
  have hF_sum : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun q : ℕ × ℕ ↦ (1 : ℂ) * (Real.exp (-p q * t) : ℂ)) (F t) := by
    intro t (ht : 0 < t)
    have hgα := hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith : -α * t < 0))
    have hgβ := hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith : -β * t < 0))
    have hprodR := hgα.mul hgβ (hgα.summable.mul_of_nonneg hgβ.summable
      (fun _ ↦ by positivity) (fun _ ↦ by positivity))
    have hreal : HasSum (fun q : ℕ × ℕ ↦ Real.exp (-p q * t))
        (Real.exp (-γ * t) / ((1 - Real.exp (-α * t)) * (1 - Real.exp (-β * t)))) := by
      have hm : HasSum (fun q : ℕ × ℕ ↦ Real.exp (-p q * t))
          (Real.exp (-γ * t) * ((1 - Real.exp (-α * t))⁻¹ * (1 - Real.exp (-β * t))⁻¹)) :=
        (hprodR.mul_left (Real.exp (-γ * t))).congr_fun fun q ↦ by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; dsimp only [p]; ring
      rwa [← mul_inv, ← div_eq_mul_inv] at hm
    simpa only [one_mul, ofRealCLM_apply] using Complex.ofRealCLM.hasSum hreal
  have hm := hasSum_mellin (a := fun _ : ℕ × ℕ ↦ (1 : ℂ)) (p := p) (F := F) (s := s)
    (fun q ↦ Or.inr (by dsimp only [p]; positivity)) (by linarith) hF_sum
    (summable_inv_linear_rpow hs hγ hα hβ)
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hm' : HasSum (fun q : ℕ × ℕ ↦ 1 / ((p q : ℝ) : ℂ) ^ s)
      ((Complex.Gamma s)⁻¹ * mellin F s) :=
    (hm.mul_left (Complex.Gamma s)⁻¹).congr_fun fun q ↦ by
      rw [mul_one, mul_div_assoc', inv_mul_cancel₀ hΓ]
  have heq : (Complex.Gamma s)⁻¹ * mellin F s = barnesZeta2 s γ α β := by
    rw [barnesZeta2_eq_integral_exp_of_two_lt_re hs hγ hα hβ, mellin]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]; rw [smul_eq_mul]; push_cast; ring
  rwa [heq] at hm'

/-- Double `tsum` Dirichlet series representation of `BarnesZeta.barnesZeta2` on
$\mathbb{N} \times \mathbb{N}$ for $\mathrm{Re}(s) > 2$ and $\gamma, \alpha, \beta > 0$. -/
theorem barnesZeta2_eq_tsum_of_two_lt_re {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 s γ α β =
      ∑' p : ℕ × ℕ, 1 / ((γ + (p.1 : ℝ) * α + (p.2 : ℝ) * β : ℝ) : ℂ) ^ s :=
  (hasSum_barnesDirichlet hs hγ hα hβ).tsum_eq.symm

/-- Iterated double Dirichlet series representation
$\zeta_{B2}(s, \gamma \mid \alpha, \beta) = \sum_{m=0}^{\infty} \sum_{n=0}^{\infty}
(\gamma + m\alpha + n\beta)^{-s}$ on $\mathrm{Re}(s) > 2$ for $\gamma, \alpha, \beta > 0$. -/
theorem barnesZeta2_eq_iterated_tsum_of_two_lt_re {s : ℂ} (hs : 2 < s.re)
    {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 < β) :
    barnesZeta2 s γ α β =
      ∑' m : ℕ, ∑' n : ℕ, 1 / ((γ + (m : ℝ) * α + (n : ℝ) * β : ℝ) : ℂ) ^ s := by
  rw [barnesZeta2_eq_tsum_of_two_lt_re hs hγ hα hβ,
    (summable_barnesDirichlet hs hγ hα hβ).tsum_prod]

/-- Period symmetry $\zeta_{B2}(s, \gamma \mid \beta, \alpha) =
\zeta_{B2}(s, \gamma \mid \alpha, \beta)$ for all $s \in \mathbb{C}$ and
$\gamma, \alpha, \beta \in \mathbb{R}$. -/
theorem barnesZeta2_swap (s : ℂ) (γ α β : ℝ) :
    barnesZeta2 s γ β α = barnesZeta2 s γ α β := by
  have haux : ∀ M : ℕ, barnesZetaAux M s γ β α = barnesZetaAux M s γ α β := fun M ↦ by
    rw [barnesZetaAux_def, barnesZetaAux_def]
    have hrem : ∀ t : ℝ,
        Real.barnesGeneratingKernel γ β α t -
          ∑ n ∈ Finset.range (M + 2),
            ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ β α / (β * α * (n.factorial : ℝ))) * t ^ n =
        Real.barnesGeneratingKernel γ α β t -
          ∑ n ∈ Finset.range (M + 2),
            ((-1 : ℝ) ^ n * Real.doubleBernoulli n γ α β / (α * β * (n.factorial : ℝ))) * t ^ n :=
      fun t ↦ by
        rw [Real.barnesGeneratingKernel_swap γ α β t]
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Real.doubleBernoulli_swap n γ α β, mul_comm β α]
    simp_rw [hrem, Real.barnesGeneratingKernel_swap γ α β, barnesTaylorCoeff_swap _ γ α β]
  by_cases h : 0 < γ ∧ 0 < α ∧ 0 < β
  · rw [barnesZeta2_of_pos s h.1 h.2.2 h.2.1, barnesZeta2_of_pos s h.1 h.2.1 h.2.2, haux]
  · have h' : ¬(0 < γ ∧ 0 < β ∧ 0 < α) := fun hba ↦ h ⟨hba.1, hba.2.2, hba.2.1⟩
    rw [barnesZeta2_of_not_pos s h', barnesZeta2_of_not_pos s h]

end BarnesZeta
