module

public import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Complex Simple-Pole Decomposition and Coefficient Transfer on Open Discs

Reusable complex-analytic bridge connecting `DifferentiableOn ℂ · (Metric.ball 0 R)` and
`TauCeti.taylorSeries · 0` to `PowerSeries.OnOpenDisc` and asymptotic coefficient transfer across
finitely many simple poles:

1. **Taylor-series bridge on `Metric.ball 0 R`**:
   `Complex.coeff_taylorSeries_eq_iteratedDeriv_div`, `Complex.taylorSeries_deriv_zero`,
   `Complex.taylorSeries_onOpenDisc_of_differentiableOn`,
   `Complex.taylorSeries_div_mul_taylorSeries`, `Complex.eq_taylorSeries_div_of_mul_eq`, and
   `Complex.taylorSeries_const_div_one_sub_mul`.
2. **Factorial derivative scaling & real-to-complex asymptotic transfer**:
   `PowerSeries.factorial_mul_coeff_eq_factorial_pred_mul_coeff_derivative`,
   `Asymptotics.isEquivalent_ofReal_iff`.
3. **Multipole simple-zero subtraction & pole transfer**:
   `Complex.exists_holomorphic_sub_sum_simplePoles`,
   `Complex.isEquivalent_coeff_taylorSeries_div_of_simpleZero`,
   `Complex.isEquivalent_coeff_taylorSeries_div_even_of_two_opposite_simpleZeros`,
   `Complex.isEquivalent_coeff_taylorSeries_div_odd_of_two_opposite_simpleZeros`.
4. **Non-vacuity witnesses**: single-pole rational transfer (`(1 - z) / (1 - 2 * z)`) and symmetric
   two-pole transfer (`1 / (1 - 4 * z ^ 2)`), proved under standard Lean axioms.

## Main declarations

- `Complex.coeff_taylorSeries_eq_iteratedDeriv_div`
- `Complex.taylorSeries_deriv_zero`
- `Complex.taylorSeries_onOpenDisc_of_differentiableOn`
- `Complex.taylorSeries_div_mul_taylorSeries`
- `Complex.eq_taylorSeries_div_of_mul_eq`
- `Complex.taylorSeries_const_div_one_sub_mul`
- `PowerSeries.factorial_mul_coeff_eq_factorial_pred_mul_coeff_derivative`
- `Asymptotics.isEquivalent_ofReal_iff`
- `Complex.exists_holomorphic_sub_sum_simplePoles`
- `Complex.isEquivalent_coeff_taylorSeries_div_of_simpleZero`
- `Complex.isEquivalent_coeff_taylorSeries_div_even_of_two_opposite_simpleZeros`
- `Complex.isEquivalent_coeff_taylorSeries_div_odd_of_two_opposite_simpleZeros`
- `Complex.exists_single_pole_transfer_witness`
- `Complex.exists_two_opposite_pole_transfer_witness`
-/

public section

open Filter Asymptotics
open scoped Nat Topology Asymptotics PowerSeries

/-! ### 1. Taylor Series Calculus on Complex Open Discs -/

namespace Complex

/-- For a function `f : ℂ → ℂ` analytic at `0`, the `n`-th coefficient of
`TauCeti.taylorSeries f 0` equals `iteratedDeriv n f 0 / n!`. -/
theorem coeff_taylorSeries_eq_iteratedDeriv_div {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries f 0) = iteratedDeriv n f 0 / (n ! : ℂ) := by
  obtain ⟨p, r, hp⟩ := hf
  have hsmul : (n ! : ℂ) * p.coeff n = iteratedDeriv n f 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.coeff, ← nsmul_eq_mul]
    exact hp.factorial_smul (1 : ℂ) n
  rw [hp.hasFPowerSeriesAt.coeff_taylorSeries n]
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    (by rw [mul_comm]; exact hsmul)

/-- For a function `f : ℂ → ℂ` analytic at `0`, `TauCeti.taylorSeries (deriv f) 0` equals the
formal derivative `d⁄dX (TauCeti.taylorSeries f 0)`. -/
theorem taylorSeries_deriv_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    TauCeti.taylorSeries (deriv f) 0 = PowerSeries.derivative (TauCeti.taylorSeries f 0) := by
  ext n
  rw [coeff_taylorSeries_eq_iteratedDeriv_div hf.deriv n, PowerSeries.coeff_derivative,
    coeff_taylorSeries_eq_iteratedDeriv_div hf (n + 1), ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

/-- Any complex-differentiable function on `Metric.ball 0 R` has its Taylor series at `0` on the
open disc of radius `R`. -/
theorem taylorSeries_onOpenDisc_of_differentiableOn {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) : (TauCeti.taylorSeries f 0).OnOpenDisc R := by
  by_cases hR : R ≤ 0
  · exact PowerSeries.onOpenDisc_of_nonpos hR _
  have hR_pos : 0 < R := lt_of_not_ge hR
  have hf0 : AnalyticAt ℂ f 0 :=
    (hf.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR_pos)
  refine PowerSeries.onOpenDisc_iff.mpr fun r hr hrR ↦ ?_
  rw [PowerSeries.isRestricted_iff']
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrR
  have hsum := (Complex.hasSum_taylorSeries_on_ball hf hmem).summable.tendsto_atTop_zero
  have htend : Tendsto (fun n : ℕ ↦ ‖(n ! : ℂ)⁻¹ • (r : ℂ) ^ n • iteratedDeriv n f 0‖)
      atTop (𝓝 0) := by
    simpa only [sub_zero, norm_zero] using hsum.norm
  refine htend.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [coeff_taylorSeries_eq_iteratedDeriv_div hf0 n, smul_eq_mul, smul_eq_mul,
    norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr.le, norm_div, Complex.norm_natCast]
  ring

/-- For functions `P, Q : ℂ → ℂ` analytic at `0` with `Q 0 ≠ 0`,
`taylorSeries (P / Q) 0 * taylorSeries Q 0 = taylorSeries P 0`. -/
theorem taylorSeries_div_mul_taylorSeries {P Q : ℂ → ℂ} (hP : AnalyticAt ℂ P 0)
    (hQ : AnalyticAt ℂ Q 0) (hQ0 : Q 0 ≠ 0) :
    TauCeti.taylorSeries (fun z ↦ P z / Q z) 0 * TauCeti.taylorSeries Q 0 =
      TauCeti.taylorSeries P 0 := by
  have hev_ne : ∀ᶠ z in 𝓝 (0 : ℂ), Q z ≠ 0 := hQ.continuousAt.eventually_ne hQ0
  have hev_eq : ((fun z ↦ P z / Q z) * Q) =ᶠ[𝓝 0] P :=
    hev_ne.mono fun z hz ↦ div_mul_cancel₀ (P z) hz
  have hdiv : AnalyticAt ℂ (fun z ↦ P z / Q z) 0 := hP.div hQ hQ0
  rw [← TauCeti.taylorSeries_mul hdiv hQ]
  exact TauCeti.taylorSeries_congr hev_eq

/-- If `F : ℂ⟦X⟧` satisfies `F * taylorSeries Q 0 = taylorSeries P 0` with `P, Q` analytic at `0`
and `Q 0 ≠ 0`, then `F = taylorSeries (fun z ↦ P z / Q z) 0`. -/
theorem eq_taylorSeries_div_of_mul_eq {F : ℂ⟦X⟧} {P Q : ℂ → ℂ} (hP : AnalyticAt ℂ P 0)
    (hQ : AnalyticAt ℂ Q 0) (hQ0 : Q 0 ≠ 0)
    (hmul : F * TauCeti.taylorSeries Q 0 = TauCeti.taylorSeries P 0) :
    F = TauCeti.taylorSeries (fun z ↦ P z / Q z) 0 := by
  have hcc : PowerSeries.constantCoeff (TauCeti.taylorSeries Q 0) = Q 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_taylorSeries_eq_iteratedDeriv_div hQ 0]
    simp
  have hunit : IsUnit (TauCeti.taylorSeries Q 0) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ Ne.isUnit hQ0)
  exact hunit.mul_left_inj.mp (hmul.trans (taylorSeries_div_mul_taylorSeries hP hQ hQ0).symm)

private lemma taylorSeries_sub_mul_zero (a : ℂ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ 1 - a * z) 0 = 1 - PowerSeries.C a * PowerSeries.X := by
  have hfun : (fun z : ℂ ↦ 1 - a * z) =
      (fun _ ↦ (1 : ℂ)) + (fun _ ↦ -a) * (fun z : ℂ ↦ z - 0) := by
    ext z; simp; ring
  rw [hfun, TauCeti.taylorSeries_add analyticAt_const
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)),
    TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const]
  simp [sub_eq_add_neg]

/-- Exact geometric Taylor series of `z ↦ c / (1 - a * z)` around `0`. -/
theorem taylorSeries_const_div_one_sub_mul (c a : ℂ) :
    TauCeti.taylorSeries (fun z : ℂ ↦ c / (1 - a * z)) 0 = PowerSeries.mk fun n ↦ c * a ^ n := by
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ 1 - a * z) 0 := by fun_prop
  have hmul : (PowerSeries.mk fun n ↦ c * a ^ n) * TauCeti.taylorSeries (fun z ↦ 1 - a * z) 0 =
      TauCeti.taylorSeries (fun _ : ℂ ↦ c) 0 := by
    rw [taylorSeries_sub_mul_zero a, TauCeti.taylorSeries_const]
    ext n
    rcases n with _ | n
    · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, ← mul_assoc,
        mul_right_comm _ (PowerSeries.C a) PowerSeries.X, PowerSeries.coeff_mul_C,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_C,
        ite_eq_right (Nat.succ_ne_zero n), pow_succ]
      ring
  exact (eq_taylorSeries_div_of_mul_eq analyticAt_const hden (by simp) hmul).symm

end Complex

/-! ### 2. Factorial Derivative Scaling and Real-to-Complex Asymptotic Equivalence -/

namespace PowerSeries

/-- Over any commutative semiring `R`,
`n! * coeff n F = (n - 1)! * coeff (n - 1) (d⁄dX F)` for every `1 ≤ n`. -/
theorem factorial_mul_coeff_eq_factorial_pred_mul_coeff_derivative {R : Type*} [CommSemiring R]
    (F : R⟦X⟧) {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : R) * coeff n F =
      ((n - 1).factorial : R) * coeff (n - 1) (derivative F) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  ring

end PowerSeries

namespace Asymptotics

/-- Real asymptotic equivalence `u ~[l] v` holds if and only if its complexification
`(fun i ↦ (u i : ℂ)) ~[l] (fun i ↦ (v i : ℂ))` holds. -/
theorem isEquivalent_ofReal_iff {α : Type*} {l : Filter α} {u v : α → ℝ} :
    ((fun i ↦ (u i : ℂ)) ~[l] fun i ↦ (v i : ℂ)) ↔ u ~[l] v := by
  simp only [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  refine forall₂_congr fun c _ ↦ eventually_congr (Eventually.of_forall fun i ↦ ?_)
  simp only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]

end Asymptotics

/-! ### 3. Multipole Simple-Zero Decomposition and Pole Transfer -/

namespace Complex

private lemma deriv_simpleZeroQuotient_of_ne {Q : ℂ → ℂ} {R : ℝ} {ρ : ℂ}
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R)
    (hρ : ρ ≠ 0) (hQρ : Q ρ = 0) {r : ℂ} (hr_ball : r ∈ Metric.ball 0 R) (hrρ : r ≠ ρ)
    (hQr : Q r = 0) :
    deriv (simpleZeroQuotient Q ρ) r = deriv Q r / (1 - r / ρ) := by
  have hQ₁ := differentiableOn_simpleZeroQuotient hQ hρ_ball hρ hQρ
  have hd_lin : HasDerivAt (fun z : ℂ ↦ 1 - z / ρ) (-ρ⁻¹) r := by
    have h := (hasDerivAt_const r (1 : ℂ)).sub ((hasDerivAt_id r).div_const ρ)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv (by ring)
    simp
  have hdQ₁ : HasDerivAt (simpleZeroQuotient Q ρ) (deriv (simpleZeroQuotient Q ρ) r) r :=
    (hQ₁.differentiableAt (Metric.isOpen_ball.mem_nhds hr_ball)).hasDerivAt
  have hdQ : HasDerivAt Q (deriv Q r) r :=
    (hQ.differentiableAt (Metric.isOpen_ball.mem_nhds hr_ball)).hasDerivAt
  have hprod := hd_lin.mul hdQ₁
  have heq : ((fun z : ℂ ↦ 1 - z / ρ) * simpleZeroQuotient Q ρ) = Q :=
    funext fun z ↦ one_sub_div_mul_simpleZeroQuotient hρ hQρ
  rw [heq] at hprod
  have hQ₁r : simpleZeroQuotient Q ρ r = 0 := by
    rw [simpleZeroQuotient_of_ne hrρ, hQr, zero_div]
  have heq_deriv := hprod.unique hdQ
  rw [hQ₁r, mul_zero, zero_add] at heq_deriv
  have hsub_ne : 1 - r / ρ ≠ 0 := fun h0 ↦ hrρ ((div_eq_one_iff_eq hρ).mp (sub_eq_zero.mp h0).symm)
  exact eq_div_of_mul_eq hsub_ne (by rw [mul_comm, heq_deriv])

private lemma exists_holomorphic_sub_sum_simplePoles_aux :
    ∀ (s : Finset ℂ) {P Q : ℂ → ℂ} {R : ℝ},
      0 < R →
      DifferentiableOn ℂ P (Metric.ball 0 R) →
      DifferentiableOn ℂ Q (Metric.ball 0 R) →
      (∀ ρ ∈ s, ρ ∈ Metric.ball 0 R ∧ ρ ≠ 0 ∧ Q ρ = 0 ∧ deriv Q ρ ≠ 0) →
      (∀ z ∈ Metric.ball 0 R, Q z = 0 → z ∈ s) →
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧
        ∀ z ∈ Metric.ball 0 R, z ∉ s →
          P z / Q z = H z + ∑ ρ ∈ s, (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro P Q R _ hP hQ _ hzeros
    refine ⟨fun z ↦ P z / Q z, hP.div hQ fun z hz hQz ↦ ?_, fun z _ _ ↦ by simp⟩
    exact absurd (hzeros z hz hQz) (by simp)
  | insert ρ s' hρ_notMem ih =>
    intro P Q R hR hP hQ hs hzeros
    obtain ⟨hρ_ball, hρ0, hQρ, hQ'ρ⟩ := hs ρ (Finset.mem_insert_self ρ s')
    let c : ℂ := -P ρ / (ρ * deriv Q ρ)
    let Q₁ : ℂ → ℂ := simpleZeroQuotient Q ρ
    let N : ℂ → ℂ := fun w ↦ P w - c * Q₁ w
    let P₁ : ℂ → ℂ := simpleZeroQuotient N ρ
    have hQ₁_diff : DifferentiableOn ℂ Q₁ (Metric.ball 0 R) :=
      differentiableOn_simpleZeroQuotient hQ hρ_ball hρ0 hQρ
    have hNρ : N ρ = 0 := by
      simp only [N, Q₁, simpleZeroQuotient_self, c]
      field_simp [hρ0, hQ'ρ]
      ring
    have hP₁_diff : DifferentiableOn ℂ P₁ (Metric.ball 0 R) :=
      differentiableOn_simpleZeroQuotient (hP.sub (hQ₁_diff.const_mul c)) hρ_ball hρ0 hNρ
    have hzeros₁ : ∀ z ∈ Metric.ball 0 R, Q₁ z = 0 → z ∈ s' := by
      intro z hz hQ₁z
      by_cases hzp : z = ρ
      · subst hzp
        simp only [Q₁, simpleZeroQuotient_self] at hQ₁z
        exact absurd hQ₁z (mul_ne_zero (neg_ne_zero.mpr hρ0) hQ'ρ)
      · dsimp only [Q₁] at hQ₁z
        rw [simpleZeroQuotient_of_ne hzp, div_eq_zero_iff] at hQ₁z
        rcases hQ₁z with hQz | hsub
        · exact (Finset.mem_insert.mp (hzeros z hz hQz)).resolve_left hzp
        · exact absurd ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp hsub).symm) hzp
    have hs₁ : ∀ r ∈ s', r ∈ Metric.ball 0 R ∧ r ≠ 0 ∧ Q₁ r = 0 ∧ deriv Q₁ r ≠ 0 := by
      intro r hr
      have hr_ins := hs r (Finset.mem_insert_of_mem hr)
      have hrρ : r ≠ ρ := fun h ↦ hρ_notMem (h ▸ hr)
      have hsub_ne : 1 - r / ρ ≠ 0 :=
        fun h0 ↦ hrρ ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h0).symm)
      refine ⟨hr_ins.1, hr_ins.2.1, ?_, ?_⟩
      · dsimp only [Q₁]
        rw [simpleZeroQuotient_of_ne hrρ, hr_ins.2.2.1, zero_div]
      · rw [deriv_simpleZeroQuotient_of_ne hQ hρ_ball hρ0 hQρ hr_ins.1 hrρ hr_ins.2.2.1]
        exact div_ne_zero hr_ins.2.2.2 hsub_ne
    obtain ⟨H, hH_diff, hH_eq⟩ := ih hR hP₁_diff hQ₁_diff hs₁ hzeros₁
    refine ⟨H, hH_diff, fun z hz hz_notMem ↦ ?_⟩
    have hzρ : z ≠ ρ := fun h ↦ hz_notMem (h ▸ Finset.mem_insert_self ρ s')
    have hzs' : z ∉ s' := fun h ↦ hz_notMem (Finset.mem_insert_of_mem h)
    have hQ₁z : Q₁ z ≠ 0 := fun h0 ↦ hzs' (hzeros₁ z hz h0)
    have hsub_ne : 1 - z / ρ ≠ 0 :=
      fun h0 ↦ hzρ ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h0).symm)
    have hsplit : P z / Q z = P₁ z / Q₁ z + c / (1 - z / ρ) := by
      have hQ_eq : Q z = (1 - z / ρ) * Q₁ z := (one_sub_div_mul_simpleZeroQuotient hρ0 hQρ).symm
      have hP₁_eq : P₁ z = (P z - c * Q₁ z) / (1 - z / ρ) := simpleZeroQuotient_of_ne hzρ
      rw [hQ_eq, hP₁_eq]
      field_simp [hsub_ne, hQ₁z]
      ring
    have hres_eq : ∀ r ∈ s', (-P₁ r / (r * deriv Q₁ r)) / (1 - z / r) =
        (-P r / (r * deriv Q r)) / (1 - z / r) := by
      intro r hr
      have hr_ins := hs r (Finset.mem_insert_of_mem hr)
      have hrρ : r ≠ ρ := fun h ↦ hρ_notMem (h ▸ hr)
      have hsubr_ne : 1 - r / ρ ≠ 0 :=
        fun h0 ↦ hrρ ((div_eq_one_iff_eq hρ0).mp (sub_eq_zero.mp h0).symm)
      have hQ₁r : Q₁ r = 0 := by
        dsimp only [Q₁]
        rw [simpleZeroQuotient_of_ne hrρ, hr_ins.2.2.1, zero_div]
      have hP₁r : P₁ r = P r / (1 - r / ρ) := by
        simp only [P₁, simpleZeroQuotient_of_ne hrρ, N, hQ₁r, mul_zero, sub_zero]
      have hdQ₁r : deriv Q₁ r = deriv Q r / (1 - r / ρ) :=
        deriv_simpleZeroQuotient_of_ne hQ hρ_ball hρ0 hQρ hr_ins.1 hrρ hr_ins.2.2.1
      congr 1
      rw [hP₁r, hdQ₁r]
      field_simp [hsubr_ne, hr_ins.2.1, hr_ins.2.2.2]
    rw [hsplit, hH_eq z hz hzs', Finset.sum_insert hρ_notMem,
      Finset.sum_congr rfl hres_eq, add_assoc]
    congr 1
    rw [add_comm]

private lemma taylorSeries_finset_sum_simplePoles (s : Finset ℂ) (f : ℂ → ℂ → ℂ)
    (hf : ∀ ρ ∈ s, AnalyticAt ℂ (f ρ) 0) :
    TauCeti.taylorSeries (fun z ↦ ∑ ρ ∈ s, f ρ z) 0 =
      ∑ ρ ∈ s, TauCeti.taylorSeries (f ρ) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ρ s' hρ ih =>
    have hfρ : AnalyticAt ℂ (f ρ) 0 := hf ρ (Finset.mem_insert_self ρ s')
    have hfs' : AnalyticAt ℂ (fun z ↦ ∑ r ∈ s', f r z) 0 :=
      Finset.analyticAt_fun_sum s' fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    simp_rw [Finset.sum_insert hρ]
    change TauCeti.taylorSeries (f ρ + fun z ↦ ∑ r ∈ s', f r z) 0 = _
    rw [TauCeti.taylorSeries_add hfρ hfs', ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)]

/-- **Finite simple-pole decomposition on a complex open disc.** If `P, Q : ℂ → ℂ` are holomorphic
on `Metric.ball 0 R` (`0 < R`), and all zeros of `Q` in `Metric.ball 0 R` belong to a finite set
`s` of nonzero simple zeros of `Q`, then `P / Q` splits as a holomorphic remainder `H` on
`Metric.ball 0 R` plus the finite sum of simple-pole principal parts at `ρ ∈ s`, with exact
power-series coefficient formula and `OnOpenDisc R` control of `taylorSeries H 0`. -/
theorem exists_holomorphic_sub_sum_simplePoles {P Q : ℂ → ℂ} {R : ℝ} (s : Finset ℂ)
    (hR : 0 < R) (hP : DifferentiableOn ℂ P (Metric.ball 0 R))
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hs : ∀ ρ ∈ s, ρ ∈ Metric.ball 0 R ∧ ρ ≠ 0 ∧ Q ρ = 0 ∧ deriv Q ρ ≠ 0)
    (hzeros : ∀ z ∈ Metric.ball 0 R, Q z = 0 → z ∈ s) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball 0 R, z ∉ s →
        P z / Q z = H z + ∑ ρ ∈ s, (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ)) ∧
      (∀ n : ℕ, PowerSeries.coeff n (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0) =
        (∑ ρ ∈ s, (-P ρ / (ρ * deriv Q ρ)) * (ρ ^ n)⁻¹) +
          PowerSeries.coeff n (TauCeti.taylorSeries H 0)) ∧
      (TauCeti.taylorSeries H 0).OnOpenDisc R := by
  obtain ⟨H, hH_diff, hH_eq⟩ := exists_holomorphic_sub_sum_simplePoles_aux s hR hP hQ hs hzeros
  have h0_notMem : (0 : ℂ) ∉ (s : Set ℂ) := fun h0 ↦ (hs 0 h0).2.1 rfl
  have hopen : IsOpen (Metric.ball (0 : ℂ) R \ (s : Set ℂ)) :=
    Metric.isOpen_ball.sdiff s.finite_toSet.isClosed
  have hev : (fun z ↦ P z / Q z) =ᶠ[𝓝 0]
      (fun z ↦ H z + ∑ ρ ∈ s, (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ)) := by
    filter_upwards [hopen.mem_nhds ⟨Metric.mem_ball_self hR, h0_notMem⟩] with z hz
    exact hH_eq z hz.1 hz.2
  have hH0 : AnalyticAt ℂ H 0 :=
    (hH_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hR)
  have hterm : ∀ ρ ∈ s, AnalyticAt ℂ (fun z ↦ (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ)) 0 :=
    fun ρ _ ↦ analyticAt_const.div (by fun_prop) (by simp)
  have hsum_analytic : AnalyticAt ℂ
      (fun z ↦ ∑ ρ ∈ s, (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ)) 0 :=
    Finset.analyticAt_fun_sum s hterm
  have htaylor : TauCeti.taylorSeries (fun z ↦ P z / Q z) 0 =
      TauCeti.taylorSeries H 0 +
        ∑ ρ ∈ s, PowerSeries.mk fun n ↦ (-P ρ / (ρ * deriv Q ρ)) * (ρ ^ n)⁻¹ := by
    rw [TauCeti.taylorSeries_congr hev]
    change TauCeti.taylorSeries
      (H + fun z ↦ ∑ ρ ∈ s, (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ)) 0 = _
    rw [TauCeti.taylorSeries_add hH0 hsum_analytic, taylorSeries_finset_sum_simplePoles s _ hterm]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hinv : (fun z : ℂ ↦ (-P ρ / (ρ * deriv Q ρ)) / (1 - z / ρ)) =
        fun z : ℂ ↦ (-P ρ / (ρ * deriv Q ρ)) / (1 - ρ⁻¹ * z) := by
      ext z; simp [div_eq_inv_mul]
    have hpow : (fun n : ℕ ↦ (-P ρ / (ρ * deriv Q ρ)) * (ρ ^ n)⁻¹) =
        fun n : ℕ ↦ (-P ρ / (ρ * deriv Q ρ)) * (ρ⁻¹) ^ n := by
      ext n; rw [inv_pow]
    rw [hinv, hpow]
    exact taylorSeries_const_div_one_sub_mul _ _
  refine ⟨H, hH_diff, hH_eq, fun n ↦ ?_,
    taylorSeries_onOpenDisc_of_differentiableOn hH_diff⟩
  rw [htaylor, map_add, map_sum]
  simp_rw [PowerSeries.coeff_mk]
  rw [add_comm]

/-- **Single simple-pole asymptotic coefficient transfer.** If `P, Q : ℂ → ℂ` are holomorphic on
`Metric.ball 0 R` and `ρ ∈ Metric.ball 0 R \ {0}` is the unique zero of `Q` on `Metric.ball 0 R`
with `Q' ρ ≠ 0` and `P ρ ≠ 0`, then `[z^n] (P / Q) ~ (-P ρ / (ρ * Q' ρ)) * ρ⁻ⁿ`. -/
theorem isEquivalent_coeff_taylorSeries_div_of_simpleZero {P Q : ℂ → ℂ} {R : ℝ} {ρ : ℂ}
    (hP : DifferentiableOn ℂ P (Metric.ball 0 R)) (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R))
    (hρ_ball : ρ ∈ Metric.ball 0 R) (hρ0 : ρ ≠ 0) (hQρ : Q ρ = 0) (hQ'ρ : deriv Q ρ ≠ 0)
    (hPρ : P ρ ≠ 0) (huniq : ∀ z ∈ Metric.ball 0 R, Q z = 0 → z = ρ) :
    (fun n : ℕ ↦ PowerSeries.coeff n (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0)) ~[atTop]
      (fun n : ℕ ↦ (-P ρ / (ρ * deriv Q ρ)) * (ρ ^ n)⁻¹) := by
  have hR : 0 < R := (norm_nonneg ρ).trans_lt (by simpa using hρ_ball)
  obtain ⟨H, _, _, hcoeff, hH_disc⟩ := exists_holomorphic_sub_sum_simplePoles {ρ} hR hP hQ
    (fun r hr ↦ by rw [Finset.mem_singleton.mp hr]; exact ⟨hρ_ball, hρ0, hQρ, hQ'ρ⟩)
    (fun z hz hQz ↦ Finset.mem_singleton.mpr (huniq z hz hQz))
  have hc : -P ρ / (ρ * deriv Q ρ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hPρ) (mul_ne_zero hρ0 hQ'ρ)
  have hRnorm : ‖ρ‖ < R := by simpa using hρ_ball
  have ha : ∀ n : ℕ, PowerSeries.coeff n (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0) =
      (-P ρ / (ρ * deriv Q ρ)) * ((n + 0).choose 0 : ℂ) * (ρ ^ n)⁻¹ +
        PowerSeries.coeff n (TauCeti.taylorSeries H 0) := fun n ↦ by
    simpa using hcoeff n
  simpa using PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_complex 0 hc hρ0
    hH_disc hRnorm ha

private lemma isEquivalent_of_eq_mul_inv_pow_add_coeff {a : ℕ → ℂ} {h : ℂ⟦X⟧} {R : ℝ}
    {c ρ : ℂ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (hh : h.OnOpenDisc R) (hR : ‖ρ‖ < R)
    (ha : ∀ n : ℕ, a n = c * (ρ ^ n)⁻¹ + PowerSeries.coeff n h) :
    a ~[atTop] (fun n : ℕ ↦ c * (ρ ^ n)⁻¹) := by
  simpa using PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_complex 0 hc hρ hh hR
    fun n ↦ by simpa using ha n

/-- **Two-pole even-index asymptotic coefficient transfer.** Suppose `P, Q` are holomorphic on
`Metric.ball 0 R`, `{ρ, -ρ}` are the only zeros of `Q` in `Metric.ball 0 R`, both simple (`ρ ≠ 0`),
and their simple-pole weights satisfy `c(-ρ) = c(ρ) ≠ 0` where `c(w) = -P w / (w * Q' w)`.
Then along even indices `2 * m`, `[z^(2*m)] (P / Q) ~ (2 * c(ρ)) * ρ^(-(2*m))`. -/
theorem isEquivalent_coeff_taylorSeries_div_even_of_two_opposite_simpleZeros {P Q : ℂ → ℂ}
    {R : ℝ} {ρ : ℂ} (hP : DifferentiableOn ℂ P (Metric.ball 0 R))
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R) (hρ0 : ρ ≠ 0)
    (hQ_pos : Q ρ = 0) (hQ'_pos : deriv Q ρ ≠ 0) (hQ_neg : Q (-ρ) = 0)
    (hQ'_neg : deriv Q (-ρ) ≠ 0) (hP_pos : P ρ ≠ 0)
    (hres_eq : -P (-ρ) / ((-ρ) * deriv Q (-ρ)) = -P ρ / (ρ * deriv Q ρ))
    (hzeros : ∀ z ∈ Metric.ball 0 R, Q z = 0 → z = ρ ∨ z = -ρ) :
    (fun m : ℕ ↦ PowerSeries.coeff (2 * m) (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0)) ~[atTop]
      (fun m : ℕ ↦ (2 * (-P ρ / (ρ * deriv Q ρ))) * (ρ ^ (2 * m))⁻¹) := by
  have hR : 0 < R := (norm_nonneg ρ).trans_lt (by simpa using hρ_ball)
  have hneg_ball : -ρ ∈ Metric.ball 0 R := by simpa using hρ_ball
  have hne : ρ ≠ -ρ := fun h ↦ hρ0 (by
    have h2 : (2 : ℂ) * ρ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num))
  obtain ⟨H, _, _, hcoeff, hH_disc⟩ := exists_holomorphic_sub_sum_simplePoles {ρ, -ρ} hR hP hQ
    (fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact ⟨hρ_ball, hρ0, hQ_pos, hQ'_pos⟩
      · rw [Finset.mem_singleton.mp hr']
        exact ⟨hneg_ball, neg_ne_zero.mpr hρ0, hQ_neg, hQ'_neg⟩)
    (fun z hz hQz ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hzeros z hz hQz)
  let c : ℂ := -P ρ / (ρ * deriv Q ρ)
  have hc2 : 2 * c ≠ 0 := mul_ne_zero (by norm_num)
    (div_ne_zero (neg_ne_zero.mpr hP_pos) (mul_ne_zero hρ0 hQ'_pos))
  have hRnorm : ‖ρ‖ < R := by simpa using hρ_ball
  let a : ℕ → ℂ := fun n ↦
    (2 * c) * (ρ ^ n)⁻¹ + PowerSeries.coeff n (TauCeti.taylorSeries H 0)
  have ha_eq : a ~[atTop] (fun n ↦ (2 * c) * (ρ ^ n)⁻¹) :=
    isEquivalent_of_eq_mul_inv_pow_add_coeff hc2 hρ0 hH_disc hRnorm fun _ ↦ rfl
  have htend : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hcomp := ha_eq.comp_tendsto htend
  refine hcomp.congr_left (Eventually.of_forall fun m ↦ ?_)
  simp only [Function.comp_apply]
  have heven : (-ρ) ^ (2 * m) = ρ ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hcoeff (2 * m), Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hres_eq, heven]
  dsimp only [a, c]
  ring

/-- **Two-pole odd-index asymptotic coefficient transfer.** Suppose `P, Q` are holomorphic on
`Metric.ball 0 R`, `{ρ, -ρ}` are the only zeros of `Q` in `Metric.ball 0 R`, both simple (`ρ ≠ 0`),
and their simple-pole weights satisfy `c(-ρ) = -c(ρ)` with `c(ρ) ≠ 0` where
`c(w) = -P w / (w * Q' w)`. Then along odd indices `2 * m + 1`,
`[z^(2*m+1)] (P / Q) ~ (2 * c(ρ)) * ρ^(-(2*m+1))`. -/
theorem isEquivalent_coeff_taylorSeries_div_odd_of_two_opposite_simpleZeros {P Q : ℂ → ℂ}
    {R : ℝ} {ρ : ℂ} (hP : DifferentiableOn ℂ P (Metric.ball 0 R))
    (hQ : DifferentiableOn ℂ Q (Metric.ball 0 R)) (hρ_ball : ρ ∈ Metric.ball 0 R) (hρ0 : ρ ≠ 0)
    (hQ_pos : Q ρ = 0) (hQ'_pos : deriv Q ρ ≠ 0) (hQ_neg : Q (-ρ) = 0)
    (hQ'_neg : deriv Q (-ρ) ≠ 0) (hP_pos : P ρ ≠ 0)
    (hres_neg : -P (-ρ) / ((-ρ) * deriv Q (-ρ)) = -(-P ρ / (ρ * deriv Q ρ)))
    (hzeros : ∀ z ∈ Metric.ball 0 R, Q z = 0 → z = ρ ∨ z = -ρ) :
    (fun m : ℕ ↦ PowerSeries.coeff (2 * m + 1)
        (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0)) ~[atTop]
      (fun m : ℕ ↦ (2 * (-P ρ / (ρ * deriv Q ρ))) * (ρ ^ (2 * m + 1))⁻¹) := by
  have hR : 0 < R := (norm_nonneg ρ).trans_lt (by simpa using hρ_ball)
  have hneg_ball : -ρ ∈ Metric.ball 0 R := by simpa using hρ_ball
  have hne : ρ ≠ -ρ := fun h ↦ hρ0 (by
    have h2 : (2 : ℂ) * ρ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num))
  obtain ⟨H, _, _, hcoeff, hH_disc⟩ := exists_holomorphic_sub_sum_simplePoles {ρ, -ρ} hR hP hQ
    (fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact ⟨hρ_ball, hρ0, hQ_pos, hQ'_pos⟩
      · rw [Finset.mem_singleton.mp hr']
        exact ⟨hneg_ball, neg_ne_zero.mpr hρ0, hQ_neg, hQ'_neg⟩)
    (fun z hz hQz ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hzeros z hz hQz)
  let c : ℂ := -P ρ / (ρ * deriv Q ρ)
  have hc2 : 2 * c ≠ 0 := mul_ne_zero (by norm_num)
    (div_ne_zero (neg_ne_zero.mpr hP_pos) (mul_ne_zero hρ0 hQ'_pos))
  have hRnorm : ‖ρ‖ < R := by simpa using hρ_ball
  let a : ℕ → ℂ := fun n ↦
    (2 * c) * (ρ ^ n)⁻¹ + PowerSeries.coeff n (TauCeti.taylorSeries H 0)
  have ha_eq : a ~[atTop] (fun n : ℕ ↦ (2 * c) * (ρ ^ n)⁻¹) :=
    isEquivalent_of_eq_mul_inv_pow_add_coeff hc2 hρ0 hH_disc hRnorm fun _ ↦ rfl
  have htend : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have hcomp := ha_eq.comp_tendsto htend
  refine hcomp.congr_left (Eventually.of_forall fun m ↦ ?_)
  simp only [Function.comp_apply]
  have hodd : (-ρ) ^ (2 * m + 1) = -(ρ ^ (2 * m + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
    ring
  rw [hcoeff (2 * m + 1), Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hres_neg, hodd,
    inv_neg]
  dsimp only [a, c]
  ring

/-! ### 4. Non-Vacuity Witnesses -/

/-- Single-pole non-vacuity witness: `(1 - z) / (1 - 2 * z)` has simple pole at `ρ = 1 / 2` with
coefficient asymptotic `[z^n] (1 - z) / (1 - 2 * z) ~ (1 / 2) * 2 ^ n`. -/
theorem exists_single_pole_transfer_witness :
    ∃ (P Q : ℂ → ℂ) (ρ : ℂ) (R : ℝ),
      DifferentiableOn ℂ P (Metric.ball 0 R) ∧
      DifferentiableOn ℂ Q (Metric.ball 0 R) ∧
      ρ ∈ Metric.ball 0 R ∧ ρ ≠ 0 ∧ Q ρ = 0 ∧ deriv Q ρ ≠ 0 ∧ P ρ ≠ 0 ∧
      (∀ z ∈ Metric.ball 0 R, Q z = 0 → z = ρ) ∧
      ((fun n : ℕ ↦ PowerSeries.coeff n (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0)) ~[atTop]
        (fun n : ℕ ↦ (1 / 2 : ℂ) * (2 : ℂ) ^ n)) := by
  let P : ℂ → ℂ := fun z ↦ 1 - z
  let Q : ℂ → ℂ := fun z ↦ 1 - 2 * z
  have hP : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    (differentiable_const (1 : ℂ)).sub differentiable_id |>.differentiableOn
  have hQ : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    (differentiable_const (1 : ℂ)).sub ((differentiable_const (2 : ℂ)).mul differentiable_id)
      |>.differentiableOn
  have hderiv : deriv Q (1 / 2 : ℂ) = -2 := by
    have hd : HasDerivAt Q (-2 : ℂ) (1 / 2 : ℂ) := by
      have hp := (hasDerivAt_const (1 / 2 : ℂ) (1 : ℂ)).sub
        ((hasDerivAt_id (1 / 2 : ℂ)).const_mul (2 : ℂ))
      exact (hp.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ rfl)).congr_deriv (by ring)
    exact hd.deriv
  have heq := isEquivalent_coeff_taylorSeries_div_of_simpleZero hP hQ
    (by norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)
    (by norm_num [Q]) (by rw [hderiv]; norm_num) (by norm_num [P])
    fun z _ hz ↦ by
      have hz' : 1 - 2 * z = 0 := hz
      linear_combination -hz' / 2
  refine ⟨P, Q, 1 / 2, 1, hP, hQ, by norm_num, by norm_num, by norm_num [Q],
    by rw [hderiv]; norm_num, by norm_num [P],
    (fun z _ hz ↦ by have hz' : 1 - 2 * z = 0 := hz; linear_combination -hz' / 2), ?_⟩
  refine heq.congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hderiv, one_div, inv_pow, inv_inv]
  simp only [P]
  ring

/-- Two-opposite-pole non-vacuity witness: `1 / (1 - 4 * z ^ 2)` has simple poles at `± 1 / 2` in
`Metric.ball 0 1` with `[z^(2*m)] 1 / (1 - 4 * z ^ 2) ~ 4 ^ m`. -/
theorem exists_two_opposite_pole_transfer_witness :
    ∃ (P Q : ℂ → ℂ) (ρ : ℂ) (R : ℝ),
      DifferentiableOn ℂ P (Metric.ball 0 R) ∧
      DifferentiableOn ℂ Q (Metric.ball 0 R) ∧
      ρ ∈ Metric.ball 0 R ∧ ρ ≠ 0 ∧ Q ρ = 0 ∧ deriv Q ρ ≠ 0 ∧
      Q (-ρ) = 0 ∧ deriv Q (-ρ) ≠ 0 ∧ P ρ ≠ 0 ∧
      ((fun m : ℕ ↦ PowerSeries.coeff (2 * m) (TauCeti.taylorSeries (fun z ↦ P z / Q z) 0)) ~[atTop]
        (fun m : ℕ ↦ (4 : ℂ) ^ m)) := by
  let P : ℂ → ℂ := fun _ ↦ 1
  let Q : ℂ → ℂ := fun z ↦ 1 - 4 * z ^ 2
  have hP : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    (differentiable_const (1 : ℂ)).differentiableOn
  have hQ : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    (differentiable_const (1 : ℂ)).sub
      ((differentiable_const (4 : ℂ)).mul (differentiable_id.pow 2)) |>.differentiableOn
  have hd_fun : ∀ z : ℂ, deriv Q z = -8 * z := fun z ↦ by
    have hd : HasDerivAt Q (-8 * z) z := by
      have hp : HasDerivAt (fun w : ℂ ↦ 1 - 4 * w ^ 2) (0 - 4 * (2 * z ^ 1)) z :=
        (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_pow 2 z).const_mul (4 : ℂ))
      convert hp using 1
      ring
    exact hd.deriv
  have hd_pos : deriv Q (1 / 2) = -4 := by rw [hd_fun]; norm_num
  have hd_neg : deriv Q (-(1 / 2)) = 4 := by rw [hd_fun]; norm_num
  have hres : -P (-(1 / 2)) / (-(1 / 2) * deriv Q (-(1 / 2))) =
      -P (1 / 2) / ((1 / 2) * deriv Q (1 / 2)) := by
    rw [hd_pos, hd_neg]; simp only [P]; norm_num
  have heq := isEquivalent_coeff_taylorSeries_div_even_of_two_opposite_simpleZeros hP hQ
    (by norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1) (by norm_num : (1 / 2 : ℂ) ≠ 0)
    (by norm_num [Q]) (by rw [hd_pos]; norm_num) (by norm_num [Q])
    (by rw [hd_neg]; norm_num) (by norm_num [P]) hres
    fun z _ hz ↦ by
      have hz' : 1 - 4 * z ^ 2 = 0 := hz
      have hfac : (1 - 2 * z) * (1 + 2 * z) = 0 := by linear_combination hz'
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linear_combination -h1 / 2
      · right; linear_combination h2 / 2
  refine ⟨P, Q, 1 / 2, 1, hP, hQ, by norm_num, by norm_num, by norm_num [Q],
    by rw [hd_pos]; norm_num, by norm_num [Q], by rw [hd_neg]; norm_num, by norm_num [P], ?_⟩
  refine heq.congr_right (Eventually.of_forall fun m ↦ ?_)
  rw [hd_pos]
  simp only [P]
  have hpow : ((1 / 2 : ℂ) ^ (2 * m))⁻¹ = (4 : ℂ) ^ m := by
    rw [one_div, inv_pow, inv_inv, pow_mul]
    norm_num
  rw [hpow]
  ring

end Complex
