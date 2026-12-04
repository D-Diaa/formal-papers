module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Generalized Euler Equations: Formal Obstructions and Analytic Difference Classification

Formal and analytic theory of the generalized Euler differential equation `X² y' + y = g` at the
irregular rank-`1` singularity `x = 0`:

1. **Formal Euler operator and closed-form formal solution**: `ODE.eulerFormalOp` (`y ↦ X² y' + y`)
   on `R⟦X⟧`, injectivity over any field (`ODE.eulerFormalOp_injective`), and over any field of
   characteristic zero the explicit inverse `C (constantCoeff g) + ODE.eulerFormalSol g`
   (`ODE.eulerFormalOp_eq_iff`).
2. **Obstruction invariant and convergent-germ dichotomy**: for `g : ℂ⟦X⟧` with `0 < g.radius`,
   the alternating factorial series `ODE.eulerObstruction g` converges
   (`ODE.summable_eulerObstruction`) and governs convergence of `ODE.eulerFormalSol g`:
   `0 < (ODE.eulerFormalSol g).radius ↔ ODE.eulerObstruction g = 0`
   (`ODE.radius_eulerFormalSol_pos_iff`), yielding an analytic germ `PowerSeries.evalAt` at `0`
   when the obstruction vanishes
   (`ODE.analyticAt_evalAt_eulerFormalSol_of_eulerObstruction_eq_zero`), together with concrete
   divergent (`g = X`) and convergent (`g = X + X²`) witnesses.
3. **Analytic generalized Euler solutions and difference classification**:
   `ODE.IsGeneralizedEulerSolOn` over nontrivially normed fields, homogeneous solutions
   `C * exp (z⁻¹)` on `{0}ᶜ` over `ℂ` and `ℝ`, and difference classification on connected open
   complex domains `U ⊆ ℂ \ {0}` and real order-connected intervals `J ⊆ ℝ \ {0}`.

## Main definitions

* `ODE.eulerFormalOp`: formal generalized Euler differential operator `y ↦ X² y' + y` on `R⟦X⟧`,
  with `ODE.eulerFormalOp_def`, `ODE.coeff_eulerFormalOp`, `ODE.constantCoeff_eulerFormalOp`.
* `ODE.eulerFormalSol`: closed-form formal solution of `X² y' + y = g` with vanishing constant term,
  with `ODE.eulerFormalSol_def`, `ODE.coeff_zero_eulerFormalSol`, `ODE.coeff_succ_eulerFormalSol`,
  `ODE.coeff_succ_eulerFormalSol_X`.
* `ODE.eulerObstruction`: alternating factorial obstruction series `∑' k, (-1)^k g_{k+1} / k!` on
  `ℂ⟦X⟧`, with `ODE.eulerObstruction_def`, `ODE.eulerObstruction_zero`, `ODE.eulerObstruction_X`,
  `ODE.eulerObstruction_X_add_X_sq`.
* `ODE.IsGeneralizedEulerSolOn`: analytic generalized Euler solution predicate `x² y' + y = g(x)`
  on `S ⊆ 𝕜` via `HasDerivWithinAt`, with `ODE.isGeneralizedEulerSolOn_def`,
  `ODE.isGeneralizedEulerSolOn_iff`, `ODE.IsGeneralizedEulerSolOn.mono`,
  `ODE.IsGeneralizedEulerSolOn.congr`, `ODE.IsGeneralizedEulerSolOn.zero`,
  `ODE.IsGeneralizedEulerSolOn.add`, `ODE.IsGeneralizedEulerSolOn.neg`,
  `ODE.IsGeneralizedEulerSolOn.sub`, `ODE.IsGeneralizedEulerSolOn.smul`.

## Main results

* `ODE.eulerFormalOp_injective`, `ODE.eulerFormalOp_C_add_eulerFormalSol`,
  `ODE.eulerFormalOp_eulerFormalSol_eq`, `ODE.eulerFormalOp_eq_iff`,
  `ODE.eulerFormalSol_X_add_X_sq`: formal injectivity over any field and explicit
  characteristic-zero inversion of `X² y' + y = g`.
* `ODE.summable_eulerObstruction`,
  `ODE.radius_eulerFormalSol_eq_zero_of_eulerObstruction_ne_zero`,
  `ODE.le_radius_eulerFormalSol_of_eulerObstruction_eq_zero`, `ODE.radius_eulerFormalSol_pos_iff`,
  `ODE.analyticAt_evalAt_eulerFormalSol_of_eulerObstruction_eq_zero`: summability of the Euler
  obstruction invariant and convergent-germ radius dichotomy `0 < radius ↔ obstruction = 0`.
* `ODE.isGeneralizedEulerSolOn_const_mul_exp_inv_complex`,
  `ODE.isGeneralizedEulerSolOn_const_mul_exp_inv_real`,
  `ODE.sub_eq_const_mul_exp_inv_of_isGeneralizedEulerSolOn_complex`,
  `ODE.sub_eq_const_mul_exp_inv_of_isGeneralizedEulerSolOn_real`: homogeneous exponential solutions
  and complex/real difference classification modulo `C * exp (z⁻¹)`.
* `ODE.exists_isGeneralizedEulerSolOn`, `ODE.exists_not_isGeneralizedEulerSolOn`,
  `ODE.exists_convergent_and_divergent_eulerFormalSol`: domain-authentic non-vacuity and
  convergent/divergent dichotomy witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal PowerSeries

namespace ODE

/-! ### 1. Formal Generalized Euler Operator -/

section FormalOp

variable {R : Type*} [CommRing R]

/-- The formal generalized Euler differential operator `y ↦ X² y' + y` on `R⟦X⟧`. -/
noncomputable def eulerFormalOp (y : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.X ^ 2 * PowerSeries.derivative y + y

/-- Unfolded formula for `ODE.eulerFormalOp`. -/
theorem eulerFormalOp_def (y : R⟦X⟧) :
    eulerFormalOp y = PowerSeries.X ^ 2 * PowerSeries.derivative y + y := by rfl

/-- Coefficient recurrence formula for `ODE.eulerFormalOp`. -/
@[simp, grind =]
theorem coeff_eulerFormalOp (y : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (eulerFormalOp y) =
      (if 2 ≤ n then PowerSeries.coeff (n - 1) y * ((n - 1 : ℕ) : R) else 0) +
        PowerSeries.coeff n y := by
  rw [eulerFormalOp_def, map_add, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [Nat.add_sub_cancel, PowerSeries.coeff_derivative]
    simp [show m + 2 - 1 = m + 1 by omega]
  · rw [zero_add]

/-- The formal generalized Euler operator preserves the constant coefficient. -/
@[simp]
theorem constantCoeff_eulerFormalOp (y : R⟦X⟧) :
    PowerSeries.constantCoeff (eulerFormalOp y) = PowerSeries.constantCoeff y := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_eulerFormalOp]
  simp

end FormalOp

/-! ### 2. Formal Euler Solution and Characteristic-Zero Inversion -/

section FormalSol

variable {K : Type*} [Field K]

/-- Closed-form formal solution of `X² y' + y = g` with vanishing constant term. -/
noncomputable def eulerFormalSol (g : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun m ↦ match m with
    | 0 => 0
    | n + 1 => (-1 : K) ^ n * (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : K) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : K)

/-- Defining formula for `ODE.eulerFormalSol`. -/
theorem eulerFormalSol_def (g : K⟦X⟧) :
    eulerFormalSol g = PowerSeries.mk fun m ↦ match m with
      | 0 => 0
      | n + 1 => (-1 : K) ^ n * (n.factorial : K) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : K) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : K) := by rfl

/-- Constant coefficient of `ODE.eulerFormalSol g` vanishes. -/
@[simp, grind =]
theorem coeff_zero_eulerFormalSol (g : K⟦X⟧) :
    PowerSeries.coeff 0 (eulerFormalSol g) = 0 := by
  rw [eulerFormalSol_def, PowerSeries.coeff_mk]

/-- Explicit coefficient formula for `ODE.eulerFormalSol g` at index `n + 1`. -/
@[simp, grind =]
theorem coeff_succ_eulerFormalSol (g : K⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (eulerFormalSol g) =
      (-1 : K) ^ n * (n.factorial : K) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : K) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : K) := by
  rw [eulerFormalSol_def, PowerSeries.coeff_mk]

/-- Classical divergent Euler series coefficients:
`coeff (n + 1) (eulerFormalSol X) = (-1)^n * n!` over any field. -/
theorem coeff_succ_eulerFormalSol_X (n : ℕ) :
    PowerSeries.coeff (n + 1) (eulerFormalSol (PowerSeries.X : K⟦X⟧)) =
      (-1 : K) ^ n * (n.factorial : K) := by
  rw [coeff_succ_eulerFormalSol, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_X]
  · intro k _ hk
    simp [PowerSeries.coeff_X, hk]
  · simp

/-- Explicit polynomial witness: `ODE.eulerFormalSol (X + X²) = X` over any field. -/
@[simp]
theorem eulerFormalSol_X_add_X_sq :
    eulerFormalSol (PowerSeries.X + PowerSeries.X ^ 2 : K⟦X⟧) = PowerSeries.X := by
  ext m
  rcases m with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · simp only [coeff_succ_eulerFormalSol, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    have hz : (∑ k ∈ Finset.range n, (-1 : K) ^ (k + 2) *
        ((if k + 2 + 1 = 1 then (1 : K) else 0) +
          (if k + 2 + 1 = 2 then (1 : K) else 0)) /
        ((k + 2).factorial : K)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [show k + 2 + 1 ≠ 2 by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hz, zero_add]
    norm_num

/-- Injectivity of `ODE.eulerFormalOp` over any field. -/
theorem eulerFormalOp_injective : Function.Injective (eulerFormalOp : K⟦X⟧ → K⟦X⟧) := by
  intro y₁ y₂ h
  suffices ∀ m, PowerSeries.coeff m y₁ = PowerSeries.coeff m y₂ by ext m; exact this m
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := congrArg (PowerSeries.coeff m) h
    rcases m with _ | _ | k
    · simpa using hm
    · simpa using hm
    · simp only [coeff_eulerFormalOp, Nat.le_add_left, ↓reduceIte,
        Nat.add_sub_cancel_right] at hm
      rw [ih (k + 1) (by omega)] at hm
      exact add_left_cancel hm

variable [CharZero K]

/-- For every `g : K⟦X⟧`, `C (constantCoeff g) + eulerFormalSol g` solves `X² y' + y = g`. -/
theorem eulerFormalOp_C_add_eulerFormalSol (g : K⟦X⟧) :
    eulerFormalOp (PowerSeries.C (PowerSeries.constantCoeff g) + eulerFormalSol g) = g := by
  ext m
  rcases m with _ | _ | n
  · simp [← PowerSeries.coeff_zero_eq_constantCoeff]
  · simp
  · simp only [coeff_eulerFormalOp, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel_right,
      map_add, PowerSeries.coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_add,
      coeff_succ_eulerFormalSol]
    have hfac : ((n + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hstep : ((n + 1).factorial : K) = (n + 1 : K) * (n.factorial : K) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hsq : (-1 : K) ^ (n + 1) * (-1 : K) ^ (n + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h1 : (-1 : K) ^ (n + 1) * ((n + 1).factorial : K) *
        ((-1 : K) ^ (n + 1) * PowerSeries.coeff (n + 2) g / ((n + 1).factorial : K)) =
        PowerSeries.coeff (n + 2) g := by
      field_simp [hfac]
      linear_combination PowerSeries.coeff (n + 2) g * hsq
    have hrec : (-1 : K) ^ (n + 1) * ((n + 1).factorial : K) *
        (∑ k ∈ Finset.range (n + 2),
          (-1 : K) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : K)) =
        -((n + 1 : K) * ((-1 : K) ^ n * (n.factorial : K) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : K) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : K))) +
          PowerSeries.coeff (n + 2) g := by
      rw [Finset.sum_range_succ, mul_add, h1, pow_succ, hstep]
      ring
    rw [hrec]
    push_cast
    ring

/-- If `constantCoeff g = 0`, then `ODE.eulerFormalSol g` solves `X² y' + y = g`. -/
theorem eulerFormalOp_eulerFormalSol_eq {g : K⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    eulerFormalOp (eulerFormalSol g) = g := by
  simpa [hg] using eulerFormalOp_C_add_eulerFormalSol g

/-- Uniqueness characterization of formal solutions of `X² y' + y = g` over characteristic zero. -/
theorem eulerFormalOp_eq_iff {y g : K⟦X⟧} :
    eulerFormalOp y = g ↔ y = PowerSeries.C (PowerSeries.constantCoeff g) + eulerFormalSol g :=
  ⟨fun h ↦ eulerFormalOp_injective (h.trans (eulerFormalOp_C_add_eulerFormalSol g).symm),
    fun h ↦ h ▸ eulerFormalOp_C_add_eulerFormalSol g⟩

end FormalSol

/-! ### 3. Euler Obstruction Invariant and Convergent-Germ Dichotomy -/

section Obstruction

/-- The formal-to-analytic Euler obstruction invariant `∑' k, (-1)^k g_{k+1} / k!`. -/
noncomputable def eulerObstruction (g : ℂ⟦X⟧) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : ℂ)

/-- Unfolding formula for `ODE.eulerObstruction`. -/
theorem eulerObstruction_def (g : ℂ⟦X⟧) :
    eulerObstruction g =
      ∑' k : ℕ, (-1 : ℂ) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : ℂ) := by rfl

/-- The Euler obstruction of the zero power series vanishes. -/
@[simp]
theorem eulerObstruction_zero : eulerObstruction 0 = 0 := by
  simp [eulerObstruction_def]

/-- The Euler obstruction of `PowerSeries.X` is `1`. -/
@[simp]
theorem eulerObstruction_X : eulerObstruction PowerSeries.X = 1 := by
  rw [eulerObstruction_def, tsum_eq_single 0]
  · simp [PowerSeries.coeff_X]
  · intro k hk
    simp [PowerSeries.coeff_X, hk]

/-- The Euler obstruction of `PowerSeries.X + PowerSeries.X ^ 2` vanishes. -/
@[simp]
theorem eulerObstruction_X_add_X_sq :
    eulerObstruction (PowerSeries.X + PowerSeries.X ^ 2) = 0 := by
  rw [eulerObstruction_def, tsum_eq_sum (s := {0, 1})]
  · simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, show k + 1 ≠ 2 by omega, hk.1]

private lemma exists_bound_of_lt_radius {g : ℂ⟦X⟧} {r : ℝ≥0} (hr0 : 0 < r)
    (hr : (r : ℝ≥0∞) < g.radius) :
    ∃ C ≥ 0, ∀ k : ℕ, ‖PowerSeries.coeff k g‖ ≤ C * (r : ℝ)⁻¹ ^ k := by
  have hnorm : ‖(r : ℝ)‖ₑ < g.radius := by
    simpa [Real.eNorm_eq_ofReal (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal] using hr
  obtain ⟨C, hC0, hC⟩ :=
    (PowerSeries.isRestricted_of_lt_radius hnorm).exists_nonneg_norm_coeff_mul_pow_le
  have hrpos : (0 : ℝ) < r := hr0
  refine ⟨C, hC0, fun k ↦ ?_⟩
  calc ‖PowerSeries.coeff k g‖ = (‖PowerSeries.coeff k g‖ * |(r : ℝ)| ^ k) * (r : ℝ)⁻¹ ^ k := by
        rw [abs_of_pos hrpos, mul_assoc, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, mul_one]
    _ ≤ C * (r : ℝ)⁻¹ ^ k := by gcongr; exact hC k

/-- Summability of the alternating factorial series defining `ODE.eulerObstruction g` for any
convergent germ `g : ℂ⟦X⟧` (`0 < g.radius`). -/
theorem summable_eulerObstruction {g : ℂ⟦X⟧} (hg : 0 < g.radius) :
    Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : ℂ) := by
  obtain ⟨r, hr0, hrg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_lt_radius (ENNReal.coe_pos.mp hr0) hrg
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (r : ℝ)⁻¹).mul_left (C * (r : ℝ)⁻¹)) fun k ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  calc ‖PowerSeries.coeff (k + 1) g‖ / (k.factorial : ℝ)
      ≤ (C * (r : ℝ)⁻¹ ^ (k + 1)) / (k.factorial : ℝ) := by gcongr; exact hC (k + 1)
    _ = (C * (r : ℝ)⁻¹) * ((r : ℝ)⁻¹ ^ k / (k.factorial : ℝ)) := by rw [pow_succ]; ring

/-- If `ODE.eulerObstruction g ≠ 0` (`0 < g.radius`), then `(ODE.eulerFormalSol g).radius = 0`. -/
theorem radius_eulerFormalSol_eq_zero_of_eulerObstruction_ne_zero {g : ℂ⟦X⟧}
    (hg : 0 < g.radius) (hobs : eulerObstruction g ≠ 0) : (eulerFormalSol g).radius = 0 := by
  by_contra hne
  obtain ⟨ρ, hρ0, hρ⟩ := PowerSeries.radius_pos_iff.mp (pos_iff_ne_zero.mpr hne)
  obtain ⟨B, hB0, hB⟩ := hρ.exists_nonneg_norm_coeff_mul_pow_le
  let a (k : ℕ) : ℂ := (-1 : ℂ) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : ℂ)
  have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 (eulerObstruction g)) :=
    (summable_eulerObstruction hg).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hbound (n : ℕ) :
      ‖∑ k ∈ Finset.range (n + 1), a k‖ ≤ (B / ρ) * ((ρ⁻¹) ^ n / (n.factorial : ℝ)) := by
    have hc := hB (n + 1)
    rw [coeff_succ_eulerFormalSol, abs_of_pos hρ0, norm_mul, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Complex.norm_natCast] at hc
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hρp : (0 : ℝ) < ρ ^ (n + 1) := pow_pos hρ0 _
    calc ‖∑ k ∈ Finset.range (n + 1), a k‖
        = ((n.factorial : ℝ) * ‖∑ k ∈ Finset.range (n + 1), a k‖ * ρ ^ (n + 1)) /
            (ρ ^ (n + 1) * (n.factorial : ℝ)) := by field_simp [hfac.ne', hρp.ne']
      _ ≤ B / (ρ ^ (n + 1) * (n.factorial : ℝ)) := by gcongr
      _ = (B / ρ) * ((ρ⁻¹) ^ n / (n.factorial : ℝ)) := by
        rw [pow_succ, inv_pow]; field_simp [hρ0.ne', hfac.ne']
  exact hobs <| tendsto_nhds_unique hlim <| squeeze_zero_norm hbound <| by
    simpa using (Real.summable_pow_div_factorial ρ⁻¹).tendsto_atTop_zero.const_mul (B / ρ)

/-- If `ODE.eulerObstruction g = 0` (`0 < g.radius`), then
`g.radius ≤ (ODE.eulerFormalSol g).radius`. -/
theorem le_radius_eulerFormalSol_of_eulerObstruction_eq_zero {g : ℂ⟦X⟧} (hg : 0 < g.radius)
    (hobs : eulerObstruction g = 0) : g.radius ≤ (eulerFormalSol g).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hrpos : 0 < r := pos_iff_ne_zero.mpr hr0
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_lt_radius hrpos hr
  let R : ℝ := (r : ℝ)⁻¹
  let a (k : ℕ) : ℂ := (-1 : ℂ) ^ k * PowerSeries.coeff (k + 1) g / (k.factorial : ℂ)
  have hsum_a : Summable a := summable_eulerObstruction hg
  refine PowerSeries.le_radius_of_bound (C * R ^ 2 * Real.exp R * (r : ℝ)) fun m ↦ ?_
  cases m with
  | zero => rw [coeff_zero_eulerFormalSol, norm_zero, zero_mul]; positivity
  | succ n =>
    have hsplit := hsum_a.sum_add_tsum_nat_add (n + 1)
    rw [show ∑' k, a k = 0 from by simpa [a, eulerObstruction_def] using hobs] at hsplit
    have hsh : Summable fun m ↦ ‖a (m + (n + 1))‖ :=
      (summable_nat_add_iff (n + 1)).mpr hsum_a.norm
    have hterm (m : ℕ) : (n.factorial : ℝ) * ‖a (m + (n + 1))‖ ≤
        (C * R ^ 2 * R ^ n) * (R ^ m / (m.factorial : ℝ)) := by
      have hdiv :
          (n.factorial : ℝ) / ((m + (n + 1)).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]
        exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add n m)).trans (Nat.factorial_le (by omega))
      have hna :
          ‖a (m + (n + 1))‖ ≤ C * R ^ (m + n + 2) / ((m + (n + 1)).factorial : ℝ) := by
        simp only [a, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        gcongr
        simpa only [add_assoc] using hC (m + (n + 1) + 1)
      calc (n.factorial : ℝ) * ‖a (m + (n + 1))‖
          ≤ (n.factorial : ℝ) *
              (C * R ^ (m + n + 2) / ((m + (n + 1)).factorial : ℝ)) := by gcongr
        _ = (C * R ^ (m + n + 2)) *
              ((n.factorial : ℝ) / ((m + (n + 1)).factorial : ℝ)) := by ring
        _ ≤ (C * R ^ (m + n + 2)) * (1 / (m.factorial : ℝ)) := by gcongr
        _ = (C * R ^ 2 * R ^ n) * (R ^ m / (m.factorial : ℝ)) := by rw [pow_add, pow_add]; ring
    have hcle : ‖PowerSeries.coeff (n + 1) (eulerFormalSol g)‖ ≤
        C * R ^ 2 * Real.exp R * R ^ n := by
      rw [coeff_succ_eulerFormalSol, eq_neg_of_add_eq_zero_left hsplit, norm_mul, norm_mul,
        norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, norm_neg]
      calc (n.factorial : ℝ) * ‖∑' m, a (m + (n + 1))‖
          ≤ (n.factorial : ℝ) * ∑' m, ‖a (m + (n + 1))‖ := by
            gcongr; exact norm_tsum_le_tsum_norm hsh
        _ = ∑' m, (n.factorial : ℝ) * ‖a (m + (n + 1))‖ := tsum_mul_left.symm
        _ ≤ ∑' m, (C * R ^ 2 * R ^ n) * (R ^ m / (m.factorial : ℝ)) :=
            (hsh.mul_left _).tsum_le_tsum hterm ((Real.summable_pow_div_factorial R).mul_left _)
        _ = C * R ^ 2 * Real.exp R * R ^ n := by
            rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring
    have hrr : R ^ n * (r : ℝ) ^ (n + 1) = (r : ℝ) := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hr0),
        one_pow, one_mul]
    calc ‖PowerSeries.coeff (n + 1) (eulerFormalSol g)‖ * (r : ℝ) ^ (n + 1)
        ≤ (C * R ^ 2 * Real.exp R * R ^ n) * (r : ℝ) ^ (n + 1) := by gcongr
      _ = C * R ^ 2 * Real.exp R * (r : ℝ) := by rw [mul_assoc (C * R ^ 2 * Real.exp R), hrr]

/-- **Convergent-germ obstruction dichotomy**: for `0 < g.radius`,
`0 < (ODE.eulerFormalSol g).radius ↔ ODE.eulerObstruction g = 0`. -/
theorem radius_eulerFormalSol_pos_iff {g : ℂ⟦X⟧} (hg : 0 < g.radius) :
    0 < (eulerFormalSol g).radius ↔ eulerObstruction g = 0 :=
  ⟨fun hp ↦ by_contra fun hn ↦
      hp.ne' (radius_eulerFormalSol_eq_zero_of_eulerObstruction_ne_zero hg hn),
    fun ho ↦ hg.trans_le (le_radius_eulerFormalSol_of_eulerObstruction_eq_zero hg ho)⟩

/-- For `0 < g.radius` and `ODE.eulerObstruction g = 0`, `PowerSeries.evalAt (eulerFormalSol g)` is
analytic at `0`. -/
theorem analyticAt_evalAt_eulerFormalSol_of_eulerObstruction_eq_zero {g : ℂ⟦X⟧}
    (hg : 0 < g.radius) (hobs : eulerObstruction g = 0) :
    AnalyticAt ℂ (fun z : ℂ ↦ PowerSeries.evalAt (eulerFormalSol g) z) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n (eulerFormalSol g)
  have hp_rad : 0 < p.radius := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ (eulerFormalSol g)]
    exact hg.trans_le (le_radius_eulerFormalSol_of_eulerObstruction_eq_zero hg hobs)
  exact (p.hasFPowerSeriesOnBall hp_rad).analyticAt.congr <| Filter.Eventually.of_forall fun z ↦
    (PowerSeries.evalAt_eq_ofScalarsSum (E := ℂ) (eulerFormalSol g) z).symm

end Obstruction

/-! ### 4. Analytic Generalized Euler Solutions and Difference Classification -/

section GeneralizedAnalytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- `y : 𝕜 → 𝕜` solves `x² y' + y = g(x)` on `S ⊆ 𝕜` via `HasDerivWithinAt`. -/
def IsGeneralizedEulerSolOn (g y : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, ∃ y', HasDerivWithinAt y y' S x ∧ x ^ 2 * y' + y x = g x

/-- Unfolded formula for `ODE.IsGeneralizedEulerSolOn`. -/
theorem isGeneralizedEulerSolOn_def (g y : 𝕜 → 𝕜) (S : Set 𝕜) :
    IsGeneralizedEulerSolOn g y S =
      (∀ x ∈ S, ∃ y', HasDerivWithinAt y y' S x ∧ x ^ 2 * y' + y x = g x) := by rfl

/-- Characterization of `ODE.IsGeneralizedEulerSolOn` as a pointwise derivative identity. -/
@[grind =]
theorem isGeneralizedEulerSolOn_iff {g y : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsGeneralizedEulerSolOn g y S ↔
      ∀ x ∈ S, ∃ y', HasDerivWithinAt y y' S x ∧ x ^ 2 * y' + y x = g x := by rfl

/-- Subset monotonicity for `ODE.IsGeneralizedEulerSolOn`. -/
theorem IsGeneralizedEulerSolOn.mono {g y : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hy : IsGeneralizedEulerSolOn g y T) (hST : S ⊆ T) : IsGeneralizedEulerSolOn g y S :=
  fun x hx ↦ let ⟨y', hdy, heq⟩ := hy x (hST hx); ⟨y', hdy.mono hST, heq⟩

/-- Congruence of `ODE.IsGeneralizedEulerSolOn` under pointwise equality on `S`. -/
theorem IsGeneralizedEulerSolOn.congr {g₁ g₂ y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsGeneralizedEulerSolOn g₁ y₁ S) (hg : Set.EqOn g₁ g₂ S)
    (hyeq : Set.EqOn y₁ y₂ S) : IsGeneralizedEulerSolOn g₂ y₂ S := fun x hx ↦
  let ⟨y', hdy, heq⟩ := hy x hx
  ⟨y', hdy.congr hyeq.symm (hyeq hx).symm, by rw [← hyeq hx, ← hg hx, heq]⟩

/-- The zero function solves the homogeneous generalized Euler equation on any subset `S`. -/
theorem IsGeneralizedEulerSolOn.zero (S : Set 𝕜) :
    IsGeneralizedEulerSolOn (0 : 𝕜 → 𝕜) (0 : 𝕜 → 𝕜) S := fun x _ ↦
  ⟨0, hasDerivWithinAt_const x S (0 : 𝕜), by simp⟩

/-- Sum of two generalized Euler solutions on `S`. -/
theorem IsGeneralizedEulerSolOn.add {g₁ g₂ y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy₁ : IsGeneralizedEulerSolOn g₁ y₁ S) (hy₂ : IsGeneralizedEulerSolOn g₂ y₂ S) :
    IsGeneralizedEulerSolOn (g₁ + g₂) (y₁ + y₂) S := fun x hx ↦ by
  obtain ⟨y₁', hdy₁, heq₁⟩ := hy₁ x hx
  obtain ⟨y₂', hdy₂, heq₂⟩ := hy₂ x hx
  refine ⟨y₁' + y₂', hdy₁.add hdy₂, ?_⟩
  simp only [Pi.add_apply]
  linear_combination heq₁ + heq₂

/-- Negation of a generalized Euler solution on `S`. -/
theorem IsGeneralizedEulerSolOn.neg {g y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsGeneralizedEulerSolOn g y S) :
    IsGeneralizedEulerSolOn (-g) (-y) S := fun x hx ↦ by
  obtain ⟨y', hdy, heq⟩ := hy x hx
  refine ⟨-y', hdy.neg, ?_⟩
  simp only [Pi.neg_apply]
  linear_combination -heq

/-- Difference of two generalized Euler solutions on `S`. -/
theorem IsGeneralizedEulerSolOn.sub {g₁ g₂ y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy₁ : IsGeneralizedEulerSolOn g₁ y₁ S) (hy₂ : IsGeneralizedEulerSolOn g₂ y₂ S) :
    IsGeneralizedEulerSolOn (g₁ - g₂) (y₁ - y₂) S := fun x hx ↦ by
  obtain ⟨y₁', hdy₁, heq₁⟩ := hy₁ x hx
  obtain ⟨y₂', hdy₂, heq₂⟩ := hy₂ x hx
  refine ⟨y₁' - y₂', hdy₁.sub hdy₂, ?_⟩
  simp only [Pi.sub_apply]
  linear_combination heq₁ - heq₂

/-- Scalar multiple of a generalized Euler solution on `S`. -/
theorem IsGeneralizedEulerSolOn.smul {g y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsGeneralizedEulerSolOn g y S) (c : 𝕜) :
    IsGeneralizedEulerSolOn (c • g) (c • y) S := fun x hx ↦ by
  obtain ⟨y', hdy, heq⟩ := hy x hx
  refine ⟨c * y', hdy.const_smul c, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * heq

private lemma hasDerivWithinAt_sub_euler {g y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy₁ : IsGeneralizedEulerSolOn g y₁ S) (hy₂ : IsGeneralizedEulerSolOn g y₂ S)
    {x : 𝕜} (hx : x ∈ S) (hx0 : x ≠ 0) :
    HasDerivWithinAt (fun t ↦ y₁ t - y₂ t) (-(x ^ 2)⁻¹ * (y₁ x - y₂ x)) S x := by
  obtain ⟨y₁', hdy₁, heq₁⟩ := hy₁ x hx
  obtain ⟨y₂', hdy₂, heq₂⟩ := hy₂ x hx
  refine (hdy₁.sub hdy₂).congr_deriv ?_
  field_simp [pow_ne_zero 2 hx0]
  linear_combination heq₁ - heq₂

end GeneralizedAnalytic

/-- On `{0}ᶜ ⊆ ℂ`, `z ↦ C * exp (z⁻¹)` solves `z² y' + y = 0`. -/
theorem isGeneralizedEulerSolOn_const_mul_exp_inv_complex (C : ℂ) :
    IsGeneralizedEulerSolOn (0 : ℂ → ℂ) (fun z ↦ C * Complex.exp z⁻¹) {0}ᶜ := fun z hz ↦
  ⟨_, ((hasDerivAt_inv hz).cexp.const_mul C).hasDerivWithinAt,
    by have hz0 : z ≠ 0 := hz; simp only [Pi.zero_apply]; field_simp [hz0]; ring⟩

/-- On `{0}ᶜ ⊆ ℝ`, `x ↦ C * exp (x⁻¹)` solves `x² y' + y = 0`. -/
theorem isGeneralizedEulerSolOn_const_mul_exp_inv_real (C : ℝ) :
    IsGeneralizedEulerSolOn (0 : ℝ → ℝ) (fun x ↦ C * Real.exp x⁻¹) {0}ᶜ := fun x hx ↦
  ⟨_, ((hasDerivAt_inv hx).exp.const_mul C).hasDerivWithinAt,
    by have hx0 : x ≠ 0 := hx; simp only [Pi.zero_apply]; field_simp [hx0]; ring⟩

/-- Difference classification on connected open complex domains `U ⊆ ℂ \ {0}`. -/
theorem sub_eq_const_mul_exp_inv_of_isGeneralizedEulerSolOn_complex {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hU0 : (0 : ℂ) ∉ U) {g y₁ y₂ : ℂ → ℂ}
    (hy₁ : IsGeneralizedEulerSolOn g y₁ U) (hy₂ : IsGeneralizedEulerSolOn g y₂ U) :
    ∃ C : ℂ, ∀ z ∈ U, y₁ z - y₂ z = C * Complex.exp z⁻¹ := by
  let q (z : ℂ) : ℂ := (y₁ z - y₂ z) * Complex.exp (-z⁻¹)
  have hq : ∀ z ∈ U, HasDerivAt q 0 z := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ hU0 (h ▸ hz)
    have hd := (hasDerivWithinAt_sub_euler hy₁ hy₂ hz hz0).hasDerivAt (hUo.mem_nhds hz)
    have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w⁻¹))
        (Complex.exp (-z⁻¹) * (z ^ 2)⁻¹) z := by
      simpa using (hasDerivAt_inv hz0).neg.cexp
    refine (hd.mul he).congr_deriv ?_
    field_simp [hz0]
    ring
  obtain ⟨C, hC⟩ := hUo.exists_is_const_of_fderiv_eq_zero hUc
    (fun z hz ↦ (hq z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by simp [(hq z hz).hasFDerivAt.fderiv])
  exact ⟨C, fun z hz ↦ by
    calc y₁ z - y₂ z = q z * Complex.exp z⁻¹ := by
          simp only [q, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = C * Complex.exp z⁻¹ := by rw [hC z hz]⟩

/-- Difference classification on real order-connected intervals `J ⊆ ℝ \ {0}`. -/
theorem sub_eq_const_mul_exp_inv_of_isGeneralizedEulerSolOn_real {J : Set ℝ}
    (hJ : J.OrdConnected) (hJ0 : (0 : ℝ) ∉ J) {g y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsGeneralizedEulerSolOn g y₁ J) (hy₂ : IsGeneralizedEulerSolOn g y₂ J) :
    ∃ C : ℝ, ∀ x ∈ J, y₁ x - y₂ x = C * Real.exp x⁻¹ := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  have hg_cont : ContinuousOn (fun x : ℝ ↦ -(x ^ 2)⁻¹) J :=
    (continuousOn_id.pow 2 |>.inv₀ fun x hx ↦ pow_ne_zero 2 fun h ↦ hJ0 (h ▸ hx)).neg
  have hd : ∀ x ∈ J, HasDerivWithinAt (fun t ↦ y₁ t - y₂ t)
      ((-(x ^ 2)⁻¹) • (y₁ x - y₂ x)) J x := fun x hx ↦ by
    simpa only [smul_eq_mul] using hasDerivWithinAt_sub_euler hy₁ hy₂ hx (fun h ↦ hJ0 (h ▸ hx))
  refine ⟨Real.exp (-x₀⁻¹) * (y₁ x₀ - y₂ x₀), fun x hx ↦ ?_⟩
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJ hg_cont hd hx₀ hx
  have hint : ∫ u in x₀..x, -(u ^ 2)⁻¹ = x⁻¹ - x₀⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ u⁻¹)
      (fun u hu ↦ hasDerivAt_inv fun h ↦ hJ0 (hJ.uIcc_subset hx₀ hx (h ▸ hu)))
      (hg_cont.mono (hJ.uIcc_subset hx₀ hx)).intervalIntegrable
  rw [smul_eq_mul, hint] at hsol
  rw [hsol, mul_assoc, mul_comm (y₁ x₀ - y₂ x₀), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### 5. Nontrivial Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness: `id` solves `x² y' + y = x + x²` everywhere on `ℝ`. -/
theorem exists_isGeneralizedEulerSolOn :
    ∃ (g y : ℝ → ℝ), IsGeneralizedEulerSolOn g y Set.univ :=
  ⟨fun x ↦ x + x ^ 2, id,
    fun x _ ↦ ⟨1, (hasDerivAt_id x).hasDerivWithinAt, by simp only [id_eq]; ring⟩⟩

/-- Negative witness: `id` does not solve `x² y' + y = 0` everywhere on `ℝ`. -/
theorem exists_not_isGeneralizedEulerSolOn :
    ∃ (g y : ℝ → ℝ), ¬ IsGeneralizedEulerSolOn g y Set.univ := by
  refine ⟨0, id, fun h ↦ ?_⟩
  obtain ⟨y', hdy, heq⟩ := h 1 (Set.mem_univ 1)
  have hy'1 : y' = 1 := (hasDerivWithinAt_univ.mp hdy).unique (hasDerivAt_id 1)
  rw [hy'1] at heq
  norm_num at heq

/-- Positive and negative witnesses for `ODE.eulerObstruction` and the radius dichotomy. -/
theorem exists_convergent_and_divergent_eulerFormalSol :
    (eulerObstruction (PowerSeries.X + PowerSeries.X ^ 2) = 0 ∧
      (eulerFormalSol (PowerSeries.X + PowerSeries.X ^ 2 : ℂ⟦X⟧)).radius = ⊤) ∧
    (eulerObstruction PowerSeries.X = 1 ∧
      (eulerFormalSol (PowerSeries.X : ℂ⟦X⟧)).radius = 0) := by
  refine ⟨⟨eulerObstruction_X_add_X_sq, by rw [eulerFormalSol_X_add_X_sq]; simp⟩,
    ⟨eulerObstruction_X, ?_⟩⟩
  have hrad : (0 : ℝ≥0∞) < (PowerSeries.X : ℂ⟦X⟧).radius := by
    have hX : (PowerSeries.X : ℂ⟦X⟧).radius = ⊤ := by simp
    rw [hX]
    exact ENNReal.zero_lt_top
  exact radius_eulerFormalSol_eq_zero_of_eulerObstruction_ne_zero hrad (by simp)

end Witnesses

end ODE

end
