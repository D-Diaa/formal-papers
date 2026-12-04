module

public import PaperLib.NumericalAnalysis.TimeIntegration.Nystrom.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.SelectiveQuenching

/-!
# Coupled RKN Convergence and Explicit Runge–Kutta Order Barriers

Coupled variable-step convergence for explicit Runge–Kutta–Nyström (RKN) rollouts on `E × E`,
linear-autonomous and scalar-ODE impossibility of 3-stage explicit 4th-order Runge–Kutta schemes,
Butcher's 1965 algebraic barrier proving that no 5-stage explicit Runge–Kutta tableau achieves
autonomous order 5 (alongside a canonical 6-stage explicit 5th-order witness), and the resulting
stage-efficiency separation between explicit RKN and explicit RK integrators.

## Main declarations

- `NystromTableau.explicitRollout_eq_varStepRollout`,
  `NystromTableau.norm_explicitRollout_sub_le_exp`: identification of
  `NystromTableau.explicitRollout` with `NumericalAnalysis.varStepRollout` and coupled `E × E`
  variable-step Grönwall global error bound in terms of `gronwallEnvelope`.
- `ButcherTableau.not_isLinearAutonomousOrder_succ_of_isExplicit`,
  `ButcherTableau.not_isLinearAutonomousOrder_four_of_isExplicit`,
  `ButcherTableau.not_isLinearAutonomousOrder_four_of_isExplicit_of_le`,
  `ButcherTableau.explicitStep_id_three_stage_eq_cubic`,
  `ButcherTableau.not_rk4_o_h4_three_stage`,
  `ButcherTableau.not_rk4_local_error_bound_three_stage`: impossibility of explicit
  order-4 Runge–Kutta methods in ≤ 3 stages both on linear autonomous systems and on the scalar
  exponential test problem `y' = y`.
- `ButcherTableau.stageRowSum`, `ButcherTableau.IsAutonomousOrderFive`,
  `ButcherTableau.not_isAutonomousOrderFive_of_isExplicit`,
  `ButcherTableau.not_isAutonomousOrderFive_of_isExplicit_of_le`,
  `ButcherTableau.butcherRK5Tableau`,
  `ButcherTableau.butcherRK5Tableau_isExplicit`,
  `ButcherTableau.butcherRK5Tableau_isNodeConsistent`,
  `ButcherTableau.butcherRK5Tableau_isAutonomousOrderFive`,
  `ButcherTableau.exists_isAutonomousOrderFive_and_not_five_stage`: all 17 Butcher tree order-5
  conditions, Butcher's 1965 impossibility theorem for 5-stage explicit Runge–Kutta methods, and
  sharpness via Butcher's 6-stage explicit 5th-order tableau.
- `NumericalAnalysis.exists_explicit_rkn_vs_rk_stage_efficiency`: bundled stage-efficiency
  separation showing that 3-stage explicit RKN reaches order 4 while 3-stage explicit RK cannot,
  and 4-stage explicit RKN reaches order 5 while 5-stage explicit RK cannot.
-/

@[expose] public section

/-! ### Coupled Variable-Step RKN Global Convergence -/

namespace NystromTableau

section CoupledRolloutAlgebraic

variable {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- `NystromTableau.explicitRollout` coincides identically with `NumericalAnalysis.varStepRollout`
for the coupled step propagator `T.explicitStep f` on `E × E`. -/
theorem explicitRollout_eq_varStepRollout (T : NystromTableau m) (f : ℝ → E → E)
    (xs : ℕ → ℝ) (s₀ : E × E) (n : ℕ) :
    T.explicitRollout f xs s₀ n = NumericalAnalysis.varStepRollout (T.explicitStep f) xs s₀ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [explicitRollout_succ, NumericalAnalysis.varStepRollout_succ, ih]

end CoupledRolloutAlgebraic

section CoupledRolloutConvergence

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coupled `E × E` variable-step discrete Grönwall global convergence theorem for explicit
Runge–Kutta–Nyström rollouts: under uniform `L`-Lipschitz `f t`, nonnegative mesh increments
`0 ≤ xs (k + 1) - xs k ≤ hmax`, and coupled order-`(p + 1)` local truncation errors along a
position-velocity reference curve `s : ℝ → E × E`, the rollout error obeys the exponential
`gronwallEnvelope` bound. -/
theorem norm_explicitRollout_sub_le_exp (T : NystromTableau m) {f : ℝ → E → E}
    {s : ℝ → E × E} {xs : ℕ → ℝ} {L hmax C_loc : ℝ} {p n : ℕ} (s₀ : E × E)
    (hL : 0 ≤ L) (hC : 0 ≤ C_loc)
    (hh_nonneg : ∀ k < n, 0 ≤ xs (k + 1) - xs k)
    (hh_le : ∀ k < n, xs (k + 1) - xs k ≤ hmax)
    (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hloc : ∀ k < n,
      ‖T.explicitStep f (xs k) (xs (k + 1) - xs k) (s (xs k)) - s (xs (k + 1))‖ ≤
        C_loc * (xs (k + 1) - xs k) ^ (p + 1)) :
    let Λ : ℝ :=
      1 + (hmax * T.posWeightNorm + T.velWeightNorm) * L *
        (1 + hmax * T.nodeRadius) * (1 + hmax ^ 2 * T.rowSumNorm * L) ^ (m - 1)
    ‖T.explicitRollout f xs s₀ n - s (xs n)‖ ≤
      Real.exp (Λ * (xs n - xs 0)) * ‖s₀ - s (xs 0)‖ +
        C_loc * hmax ^ p * gronwallEnvelope Λ (xs n - xs 0) := by
  intro Λ
  rw [T.explicitRollout_eq_varStepRollout]
  cases n with
  | zero => simp [gronwallEnvelope_zero_right]
  | succ k =>
    have hhmax : 0 ≤ hmax := (hh_nonneg 0 (Nat.succ_pos k)).trans (hh_le 0 (Nat.succ_pos k))
    have hpos_nn := T.posWeightNorm_nonneg
    have hvel_nn := T.velWeightNorm_nonneg
    have hrad_nn := T.nodeRadius_nonneg
    have hrow_nn := T.rowSumNorm_nonneg
    have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
    refine NumericalAnalysis.norm_varStepRollout_sub_le_exp s₀ hh_nonneg hh_le hΛ hC
      (fun j hj u v ↦ ?_) hloc
    have hj_nn : 0 ≤ xs (j + 1) - xs j := hh_nonneg j hj
    have hj_abs : |xs (j + 1) - xs j| ≤ hmax := by rw [abs_of_nonneg hj_nn]; exact hh_le j hj
    have hstep := T.norm_explicitStep_sub_le hL hj_abs hf (xs j) u v
    rwa [abs_of_nonneg hj_nn] at hstep

end CoupledRolloutConvergence

end NystromTableau

/-! ### Explicit 3-Stage Order-4 Runge–Kutta Impossibility -/

namespace ButcherTableau

section ThreeStageBarrier

/-- No explicit `s`-stage Butcher tableau satisfies the linear-autonomous order-`(s + 1)`
condition, because every stage `i : Fin s` has `i.1 < s`, forcing `T.iterStageCoeff i s = 0`. -/
theorem not_isLinearAutonomousOrder_succ_of_isExplicit {s : ℕ} (T : ButcherTableau s)
    (hT : T.IsExplicit) : ¬ T.IsLinearAutonomousOrder (s + 1) := by
  intro hord
  have hs := (isLinearAutonomousOrder_iff.mp hord) s (Finset.mem_range.mpr (Nat.lt_succ_self s))
  have hzero : (∑ i : Fin s, T.weights i * T.iterStageCoeff i s) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [T.iterStageCoeff_eq_zero_of_lt hT i.2, mul_zero]
  rw [hzero] at hs
  have hpos : (0 : ℝ) < 1 / (((s + 1).factorial : ℕ) : ℝ) := by positivity
  linarith

/-- No explicit 3-stage Butcher tableau satisfies the linear-autonomous order-4 condition. -/
theorem not_isLinearAutonomousOrder_four_of_isExplicit (T : ButcherTableau 3)
    (hT : T.IsExplicit) : ¬ T.IsLinearAutonomousOrder 4 :=
  T.not_isLinearAutonomousOrder_succ_of_isExplicit hT

/-- No explicit Butcher tableau with at most `3` stages satisfies the linear-autonomous order-4
condition. -/
theorem not_isLinearAutonomousOrder_four_of_isExplicit_of_le {s : ℕ} (hs : s ≤ 3)
    (T : ButcherTableau s) (hT : T.IsExplicit) : ¬ T.IsLinearAutonomousOrder 4 := fun hord ↦
  T.not_isLinearAutonomousOrder_succ_of_isExplicit hT (hord.mono (by omega))

/-- On the scalar test ODE `y' = y` (`id : ℝ → ℝ`) starting at `y(0) = 1`, any explicit 3-stage
Runge–Kutta step `T.explicitStep id h 1` is a polynomial in `h` of degree at most `3`. -/
theorem explicitStep_id_three_stage_eq_cubic (T : ButcherTableau 3) (hT : T.IsExplicit) :
    ∃ a₀ a₁ a₂ a₃ : ℝ, ∀ h : ℝ,
      T.explicitStep (id : ℝ → ℝ) h 1 = a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 := by
  let c : ℕ → ℝ := fun l ↦ ∑ i : Fin 3, T.weights i * T.iterStageCoeff i l
  refine ⟨1, c 0, c 1, c 2, fun h ↦ ?_⟩
  have hlin := T.explicitStep_linearMap hT (LinearMap.id : Module.End ℝ ℝ) h (1 : ℝ)
  have hid_fun : (fun y : ℝ ↦ (LinearMap.id : Module.End ℝ ℝ) y) = id := rfl
  have hpow : ∀ k : ℕ, ((LinearMap.id : Module.End ℝ ℝ) ^ k) (1 : ℝ) = 1 := fun k ↦ by
    rw [show (LinearMap.id : Module.End ℝ ℝ) = 1 from rfl, one_pow, one_apply_eq_self]
  rw [hid_fun] at hlin
  rw [hlin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [c, hpow, smul_eq_mul, mul_one]
  ring

private lemma eq_zero_of_abs_le_mul {a M δ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hbound : ∀ h ∈ Set.Ioc 0 δ, |a| ≤ M * h) : a = 0 := by
  by_contra ha
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hM1 : 0 < M + 1 := by linarith
  let h : ℝ := min δ (|a| / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min hδ (by positivity)
  have h1 := hbound h ⟨hh_pos, min_le_left _ _⟩
  have h2 : M * h ≤ |a| / 2 := calc
    M * h ≤ (M + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    _ ≤ (M + 1) * (|a| / (2 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM1.le
    _ = |a| / 2 := by field_simp
  linarith

private lemma eq_zero_of_poly3_bound {a b c d M δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M)
    (hbound : ∀ h ∈ Set.Ioc 0 δ, |a + b * h + c * h ^ 2 + d * h ^ 3| ≤ M * h) : a = 0 := by
  refine eq_zero_of_abs_le_mul hδ (M := M + |b| + |c| + |d|) (by positivity) fun h hh ↦ ?_
  have hh_pos : 0 < h := hh.1
  have hh_le1 : h ≤ 1 := hh.2.trans hδ1
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hh3 : h ^ 3 ≤ h := by nlinarith
  have hsplit : a = (a + b * h + c * h ^ 2 + d * h ^ 3) - (b * h + c * h ^ 2 + d * h ^ 3) := by
    ring
  have htri : |a| ≤ |a + b * h + c * h ^ 2 + d * h ^ 3| + |b * h + c * h ^ 2 + d * h ^ 3| := by
    conv_lhs => rw [hsplit]
    exact abs_sub (a + b * h + c * h ^ 2 + d * h ^ 3) (b * h + c * h ^ 2 + d * h ^ 3)
  have h1 : |b * h + c * h ^ 2 + d * h ^ 3| ≤ |b| * h + |c| * h ^ 2 + |d| * h ^ 3 := by
    have h1' := (abs_add_le (b * h + c * h ^ 2) (d * h ^ 3)).trans
      (add_le_add (abs_add_le (b * h) (c * h ^ 2)) le_rfl)
    simp only [abs_mul, abs_pow, abs_of_pos hh_pos] at h1'
    exact h1'
  calc
    |a| ≤ M * h + (|b| * h + |c| * h ^ 2 + |d| * h ^ 3) :=
          htri.trans (add_le_add (hbound h hh) h1)
    _ ≤ M * h + (|b| * h + |c| * h + |d| * h) :=
          add_le_add le_rfl (add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hh2 (abs_nonneg c)))
            (mul_le_mul_of_nonneg_left hh3 (abs_nonneg d)))
    _ = (M + |b| + |c| + |d|) * h := by ring

private lemma poly_div_bound {f : ℝ → ℝ} {M δ : ℝ} {k : ℕ}
    (hf : ∀ h ∈ Set.Ioc 0 δ, |h * f h| ≤ M * h ^ (k + 1)) :
    ∀ h ∈ Set.Ioc 0 δ, |f h| ≤ M * h ^ k := fun h hh ↦ by
  have h1 := hf h hh
  rw [abs_mul, abs_of_pos hh.1, pow_succ'] at h1
  nlinarith [hh.1]

private lemma pow_le_self_of_Ioc {h δ : ℝ} (hδ : δ ≤ 1) (hh : h ∈ Set.Ioc 0 δ) :
    h ^ 2 ≤ h ∧ h ^ 3 ≤ h ∧ h ^ 4 ≤ h := by
  have h1 : h ≤ 1 := hh.2.trans hδ
  have h2 : h ^ 2 ≤ h := by nlinarith [hh.1]
  have h3 : h ^ 3 ≤ h := by nlinarith [hh.1]
  exact ⟨h2, h3, by nlinarith [hh.1]⟩

private lemma not_cubic_approx_exp_quartic (a₀ a₁ a₂ a₃ : ℝ) {h₀ : ℝ} (ε : ℝ) (hh₀ : 0 < h₀)
    (hε : ε < 1 / 24) :
    ¬ ∀ h ∈ Set.Ioc 0 h₀,
      |a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 - Real.exp h| ≤ ε * h ^ 4 := by
  intro happrox
  let δ : ℝ := min h₀ 1
  have hδ_pos : 0 < δ := lt_min hh₀ zero_lt_one
  have hδ_le_h₀ : δ ≤ h₀ := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hε_nn : 0 ≤ ε := by
    have h0 := (abs_nonneg _).trans (happrox δ ⟨hδ_pos, hδ_le_h₀⟩)
    have hδ4 : 0 < δ ^ 4 := pow_pos hδ_pos 4
    nlinarith
  let d₀ : ℝ := 1 - a₀
  let d₁ : ℝ := 1 - a₁
  let d₂ : ℝ := 1 / 2 - a₂
  let d₃ : ℝ := 1 / 6 - a₃
  let M₀ : ℝ := ε + 5 / 96
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; linarith
  have hq : ∀ h ∈ Set.Ioc 0 δ, |d₀ + d₁ * h + d₂ * h ^ 2 + d₃ * h ^ 3| ≤ M₀ * h ^ 4 := by
    intro h hh
    have hh_pos : 0 < h := hh.1
    have hh_abs : |h| ≤ 1 := by rw [abs_of_pos hh_pos]; exact hh.2.trans hδ_le_one
    have hexp := Real.exp_bound hh_abs (n := 4) (by omega)
    rw [abs_of_pos hh_pos] at hexp
    have hsum4 :
        (∑ m ∈ Finset.range 4, h ^ m / (m.factorial : ℝ)) = 1 + h + h ^ 2 / 2 + h ^ 3 / 6 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      norm_num
    have hnum : ((4 : ℕ).succ : ℝ) / (((4 : ℕ).factorial : ℝ) * ((4 : ℕ) : ℝ)) = 5 / 96 := by
      norm_num
    rw [hsum4, hnum, abs_sub_comm] at hexp
    have hap := happrox h ⟨hh_pos, hh.2.trans hδ_le_h₀⟩
    have hid :
        d₀ + d₁ * h + d₂ * h ^ 2 + d₃ * h ^ 3 =
          (1 + h + h ^ 2 / 2 + h ^ 3 / 6 - Real.exp h) -
            (a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 - Real.exp h) := by
      dsimp only [d₀, d₁, d₂, d₃]; ring
    have htri : |d₀ + d₁ * h + d₂ * h ^ 2 + d₃ * h ^ 3| ≤
        |1 + h + h ^ 2 / 2 + h ^ 3 / 6 - Real.exp h| +
          |a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 - Real.exp h| := by
      rw [hid]; exact abs_sub _ _
    exact htri.trans ((add_le_add hexp hap).trans_eq (by dsimp only [M₀]; ring))
  have hd0 : d₀ = 0 :=
    eq_zero_of_poly3_bound hδ_pos hδ_le_one hM₀_nn fun h hh ↦
      (hq h hh).trans (mul_le_mul_of_nonneg_left (pow_le_self_of_Ioc hδ_le_one hh).2.2 hM₀_nn)
  have hq1 : ∀ h ∈ Set.Ioc 0 δ, |d₁ + d₂ * h + d₃ * h ^ 2| ≤ M₀ * h ^ 3 :=
    poly_div_bound (f := fun h ↦ d₁ + d₂ * h + d₃ * h ^ 2) (k := 3) fun h hh ↦ by
      simpa [show h * (d₁ + d₂ * h + d₃ * h ^ 2) = d₀ + d₁ * h + d₂ * h ^ 2 + d₃ * h ^ 3 by
        rw [hd0]; ring] using hq h hh
  have hd1 : d₁ = 0 :=
    eq_zero_of_poly3_bound (d := 0) hδ_pos hδ_le_one hM₀_nn fun h hh ↦ by
      simpa using (hq1 h hh).trans
        (mul_le_mul_of_nonneg_left (pow_le_self_of_Ioc hδ_le_one hh).2.1 hM₀_nn)
  have hq2 : ∀ h ∈ Set.Ioc 0 δ, |d₂ + d₃ * h| ≤ M₀ * h ^ 2 :=
    poly_div_bound (f := fun h ↦ d₂ + d₃ * h) (k := 2) fun h hh ↦ by
      simpa [show h * (d₂ + d₃ * h) = d₁ + d₂ * h + d₃ * h ^ 2 by rw [hd1]; ring] using hq1 h hh
  have hd2 : d₂ = 0 :=
    eq_zero_of_poly3_bound (c := 0) (d := 0) hδ_pos hδ_le_one hM₀_nn fun h hh ↦ by
      simpa using (hq2 h hh).trans
        (mul_le_mul_of_nonneg_left (pow_le_self_of_Ioc hδ_le_one hh).1 hM₀_nn)
  have hq3 : ∀ h ∈ Set.Ioc 0 δ, |d₃| ≤ M₀ * h := by
    have hq3' := poly_div_bound (f := fun _ ↦ d₃) (k := 1) fun h hh ↦ by
      simpa [show h * d₃ = d₂ + d₃ * h by rw [hd2]; ring] using hq2 h hh
    simpa using hq3'
  have hd3 : d₃ = 0 := eq_zero_of_abs_le_mul hδ_pos hM₀_nn hq3
  have ha0 : a₀ = 1 := by dsimp only [d₀] at hd0; linarith
  have ha1 : a₁ = 1 := by dsimp only [d₁] at hd1; linarith
  have ha2 : a₂ = 1 / 2 := by dsimp only [d₂] at hd2; linarith
  have ha3 : a₃ = 1 / 6 := by dsimp only [d₃] at hd3; linarith
  have hlower := Real.sum_le_exp_of_nonneg hδ_pos.le 5
  have hsum5 :
      (∑ i ∈ Finset.range 5, δ ^ i / (i.factorial : ℝ)) =
        1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum5] at hlower
  have hbound := happrox δ ⟨hδ_pos, hδ_le_h₀⟩
  rw [ha0, ha1, ha2, ha3] at hbound
  have hdiff : δ ^ 4 / 24 ≤ |1 + 1 * δ + (1 / 2) * δ ^ 2 + (1 / 6) * δ ^ 3 - Real.exp δ| := by
    have hle : δ ^ 4 / 24 ≤ Real.exp δ - (1 + 1 * δ + (1 / 2) * δ ^ 2 + (1 / 6) * δ ^ 3) := by
      linarith
    exact hle.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hδ4 : 0 < δ ^ 4 := pow_pos hδ_pos 4
  nlinarith

/-- Concrete scalar ODE local-error barrier: on `y' = y` (`id : ℝ → ℝ`) with `y(0) = 1`, no
explicit 3-stage Runge–Kutta method achieves `o(h ^ 4)` local truncation error as `h → 0⁺`. -/
theorem not_rk4_o_h4_three_stage (T : ButcherTableau 3) (hT : T.IsExplicit) :
    ¬ ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Set.Ioc 0 δ,
      |T.explicitStep (id : ℝ → ℝ) h 1 - Real.exp h| ≤ ε * h ^ 4 := by
  intro hlittleo
  obtain ⟨a₀, a₁, a₂, a₃, hpoly⟩ := T.explicitStep_id_three_stage_eq_cubic hT
  obtain ⟨δ, hδ_pos, hbound⟩ := hlittleo (1 / 48) (by norm_num)
  refine not_cubic_approx_exp_quartic a₀ a₁ a₂ a₃ (1 / 48) hδ_pos (by norm_num) fun h hh ↦ ?_
  simpa [hpoly h] using hbound h hh

/-- Concrete scalar ODE `O(h ^ 5)` local-error barrier: for any `h₀ > 0` and any `C : ℝ`, no
explicit 3-stage Runge–Kutta method satisfies `|T.explicitStep id h 1 - Real.exp h| ≤ C * |h| ^ 5`
throughout `[0, h₀]`. -/
theorem not_rk4_local_error_bound_three_stage (T : ButcherTableau 3) (hT : T.IsExplicit)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (C : ℝ) :
    ¬ ∀ h ∈ Set.Icc 0 h₀,
      |T.explicitStep (id : ℝ → ℝ) h 1 - Real.exp h| ≤ C * |h| ^ 5 := by
  intro hbigO
  refine T.not_rk4_o_h4_three_stage hT fun ε hε ↦ ?_
  let δ : ℝ := min h₀ (ε / (|C| + 1))
  have hδ_pos : 0 < δ := lt_min hh₀ (by positivity)
  refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  have hbound := hbigO h ⟨hh.1.le, hh.2.trans (min_le_left _ _)⟩
  rw [abs_of_pos hh.1] at hbound
  have hC1 : 0 < |C| + 1 := by positivity
  have hCh : C * h ≤ ε := calc
    C * h ≤ |C| * h := mul_le_mul_of_nonneg_right (le_abs_self C) hh.1.le
    _ ≤ (|C| + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh.1.le
    _ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
      mul_le_mul_of_nonneg_left (hh.2.trans (min_le_right _ _)) hC1.le
    _ = ε := by field_simp
  have hpow : C * h ^ 5 = (C * h) * h ^ 4 := by ring
  rw [hpow] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right hCh (pow_nonneg hh.1.le 4))

end ThreeStageBarrier

/-! ### Butcher's 1965 5-Stage Order-5 Impossibility Theorem -/

section ButcherFiveStageBarrier

variable {s : ℕ}

/-- Stage row sum `d_i = ∑_j a_{ij}` of a Butcher tableau `T`. -/
def stageRowSum (T : ButcherTableau s) (i : Fin s) : ℝ := ∑ j : Fin s, T.matrix i j

/-- Definitional unfolding of `ButcherTableau.stageRowSum`. -/
lemma stageRowSum_def (T : ButcherTableau s) :
    T.stageRowSum = fun i ↦ ∑ j : Fin s, T.matrix i j := rfl

/-- Evaluation formula for `ButcherTableau.stageRowSum`. -/
@[simp, grind =] lemma stageRowSum_apply (T : ButcherTableau s) (i : Fin s) :
    T.stageRowSum i = ∑ j : Fin s, T.matrix i j := rfl

/-- For an explicit Butcher tableau with `s ≠ 0`, the initial stage row sum vanishes. -/
theorem stageRowSum_zero_of_isExplicit [NeZero s] {T : ButcherTableau s}
    (hT : T.IsExplicit) : T.stageRowSum 0 = 0 := by
  rw [stageRowSum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ (isExplicit_iff.mp hT) 0 j (Fin.zero_le j)

/-- Classical 17 Butcher tree order conditions up to order 5 for an autonomous ODE `y' = f(y)`,
expressed in terms of `b = T.weights`, `A = T.matrix`, and `d = T.stageRowSum`. -/
def IsAutonomousOrderFive (T : ButcherTableau s) : Prop :=
  (∑ i : Fin s, T.weights i) = 1 ∧ (∑ i : Fin s, T.weights i * T.stageRowSum i) = 1 / 2 ∧
  (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 2) = 1 / 3 ∧
  (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j) = 1 / 6 ∧
  (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 3) = 1 / 4 ∧
  (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j) =
    1 / 8 ∧
  (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j ^ 2) = 1 / 12 ∧
  (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k) = 1 / 24 ∧
  (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 4) = 1 / 5 ∧
  (∑ i : Fin s, ∑ j : Fin s,
    T.weights i * T.stageRowSum i ^ 2 * T.matrix i j * T.stageRowSum j) = 1 / 10 ∧
  (∑ i : Fin s, ∑ j : Fin s,
    T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j ^ 2) = 1 / 15 ∧
  (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    T.weights i * T.stageRowSum i * T.matrix i j * T.matrix j k * T.stageRowSum k) = 1 / 30 ∧
  (∑ i : Fin s, T.weights i * (∑ j : Fin s, T.matrix i j * T.stageRowSum j) ^ 2) = 1 / 20 ∧
  (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j ^ 3) = 1 / 20 ∧
  (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    T.weights i * T.matrix i j * T.stageRowSum j * T.matrix j k * T.stageRowSum k) = 1 / 40 ∧
  (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
    T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k ^ 2) = 1 / 60 ∧
  (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
    T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l) = 1 / 120

/-- Definitional equality unfolding `IsAutonomousOrderFive`. -/
lemma isAutonomousOrderFive_def (T : ButcherTableau s) :
    T.IsAutonomousOrderFive =
      ((∑ i : Fin s, T.weights i) = 1 ∧ (∑ i : Fin s, T.weights i * T.stageRowSum i) = 1 / 2 ∧
      (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j) = 1 / 6 ∧
      (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k) = 1 / 24 ∧
      (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 4) = 1 / 5 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.stageRowSum i ^ 2 * T.matrix i j * T.stageRowSum j) = 1 / 10 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j ^ 2) = 1 / 15 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.stageRowSum i * T.matrix i j * T.matrix j k * T.stageRowSum k) = 1 / 30 ∧
      (∑ i : Fin s, T.weights i * (∑ j : Fin s, T.matrix i j * T.stageRowSum j) ^ 2) = 1 / 20 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j ^ 3) = 1 / 20 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.stageRowSum j * T.matrix j k * T.stageRowSum k) = 1 / 40 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k ^ 2) = 1 / 60 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l) = 1 / 120) :=
  rfl

/-- Characterization of `IsAutonomousOrderFive` by all 17 classical Butcher tree equations up to
order 5. -/
@[simp, grind =] lemma isAutonomousOrderFive_iff {T : ButcherTableau s} :
    T.IsAutonomousOrderFive ↔
      (∑ i : Fin s, T.weights i) = 1 ∧ (∑ i : Fin s, T.weights i * T.stageRowSum i) = 1 / 2 ∧
      (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j) = 1 / 6 ∧
      (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k) = 1 / 24 ∧
      (∑ i : Fin s, T.weights i * T.stageRowSum i ^ 4) = 1 / 5 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.stageRowSum i ^ 2 * T.matrix i j * T.stageRowSum j) = 1 / 10 ∧
      (∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j ^ 2) = 1 / 15 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.stageRowSum i * T.matrix i j * T.matrix j k * T.stageRowSum k) = 1 / 30 ∧
      (∑ i : Fin s, T.weights i * (∑ j : Fin s, T.matrix i j * T.stageRowSum j) ^ 2) = 1 / 20 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.stageRowSum j ^ 3) = 1 / 20 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.stageRowSum j * T.matrix j k * T.stageRowSum k) = 1 / 40 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k ^ 2) = 1 / 60 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l) = 1 / 120 :=
  Iff.rfl

private lemma matrix_eq_zero_of_not_lt {T : ButcherTableau 5} (hT : T.IsExplicit)
    {i j : Fin 5} (hij : ¬ j.1 < i.1) : T.matrix i j = 0 :=
  (isExplicit_iff.mp hT) i j (Fin.le_def.mpr (Nat.le_of_not_lt hij))

private lemma tall_chain_eq_zero_of_ne {T : ButcherTableau 5} (hT : T.IsExplicit)
    {i j k l : Fin 5} (hne : i ≠ 4 ∨ j ≠ 3 ∨ k ≠ 2 ∨ l ≠ 1) :
    T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l = 0 := by
  by_cases hij : j.1 < i.1
  · by_cases hjk : k.1 < j.1
    · by_cases hkl : l.1 < k.1
      · by_cases hl0 : l.1 = 0
        · have hlz : l = 0 := Fin.ext hl0
          rw [hlz, stageRowSum_zero_of_isExplicit hT, mul_zero]
        · exfalso; rcases hne with h | h | h | h <;> apply h <;> ext <;> omega
      · rw [matrix_eq_zero_of_not_lt hT hkl]; ring
    · rw [matrix_eq_zero_of_not_lt hT hjk]; ring
  · rw [matrix_eq_zero_of_not_lt hT hij]; ring

private lemma sum_weighted_z_eq_zero (c : Fin 5 → ℝ) (A : Matrix (Fin 5) (Fin 5) ℝ)
    (d : Fin 5 → ℝ) {r : ℝ}
    (h1 : ∑ m : Fin 5, ∑ k : Fin 5, c m * A m k * d k = r)
    (h2 : ∑ m : Fin 5, c m * d m ^ 2 = 2 * r) :
    ∑ m : Fin 5, c m * ((∑ k : Fin 5, A m k * d k) - d m ^ 2 / 2) = 0 := by
  have hsplit :
      (∑ m : Fin 5, c m * ((∑ k : Fin 5, A m k * d k) - d m ^ 2 / 2)) =
        (∑ m : Fin 5, ∑ k : Fin 5, c m * A m k * d k) - (∑ m : Fin 5, c m * d m ^ 2) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)
  rw [hsplit, h1, h2]; ring

private lemma sum_five_pair_eq {f g : Fin 5 → ℝ} (hg0 : g 0 = 0) (hf3 : f 3 = 0) (hf4 : f 4 = 0) :
    f 1 * g 1 + f 2 * g 2 = ∑ m : Fin 5, f m * g m := by
  rw [Fin.sum_univ_five, hg0, mul_zero, zero_add, hf3, hf4, zero_mul, zero_mul, add_zero,
    add_zero]

private noncomputable def quarticIntegral (x y z : ℝ) : ℝ :=
  1 / 5 - (x + y + z) / 4 + (x * y + y * z + z * x) / 3 - x * y * z / 2

private lemma quartic_moment_eval {b d : Fin 5 → ℝ}
    (hq1 : ∑ i : Fin 5, b i * d i = 1 / 2) (hq2 : ∑ i : Fin 5, b i * d i ^ 2 = 1 / 3)
    (hq3 : ∑ i : Fin 5, b i * d i ^ 3 = 1 / 4) (hq4 : ∑ i : Fin 5, b i * d i ^ 4 = 1 / 5)
    (x y z : ℝ) :
    (∑ i : Fin 5, b i * (d i * (d i - x) * (d i - y) * (d i - z))) = quarticIntegral x y z := by
  have hexp :
      (∑ i : Fin 5, b i * (d i * (d i - x) * (d i - y) * (d i - z))) =
        (∑ i : Fin 5, b i * d i ^ 4) - (x + y + z) * (∑ i : Fin 5, b i * d i ^ 3) +
          (x * y + y * z + z * x) * (∑ i : Fin 5, b i * d i ^ 2) -
          (x * y * z) * (∑ i : Fin 5, b i * d i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, hq1, hq2, hq3, hq4, quarticIntegral]; ring

private noncomputable def stageDefect5 (T : ButcherTableau 5) (j : Fin 5) : ℝ :=
  (∑ k : Fin 5, T.matrix j k * T.stageRowSum k) - T.stageRowSum j ^ 2 / 2

private noncomputable def uWeight5 (T : ButcherTableau 5) (m : Fin 5) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, T.weights i * T.matrix i j * T.matrix j m

private noncomputable def wWeight5 (T : ButcherTableau 5) (m : Fin 5) : ℝ :=
  ∑ i : Fin 5, T.weights i * (T.stageRowSum i - T.stageRowSum 4) * T.matrix i m

private lemma stageDefect5_zero_and_one_ne {T : ButcherTableau 5} (hT : T.IsExplicit)
    (h5_9 : ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l = 1 / 120) :
    stageDefect5 T 0 = 0 ∧ stageDefect5 T 1 ≠ 0 := by
  have hd0 : T.stageRowSum 0 = 0 := stageRowSum_zero_of_isExplicit hT
  have htall :
      T.weights 4 * T.matrix 4 3 * T.matrix 3 2 * T.matrix 2 1 * T.stageRowSum 1 = 1 / 120 := by
    rw [← h5_9]; symm
    refine Finset.sum_eq_single 4 (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
          tall_chain_eq_zero_of_ne hT (Or.inl hi)) (fun hm ↦ absurd (Finset.mem_univ _) hm) |>.trans
      (Finset.sum_eq_single 3 (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦
          Finset.sum_eq_zero fun l _ ↦ tall_chain_eq_zero_of_ne hT (Or.inr (Or.inl hj)))
        (fun hm ↦ absurd (Finset.mem_univ _) hm) |>.trans
      (Finset.sum_eq_single 2 (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦
          tall_chain_eq_zero_of_ne hT (Or.inr (Or.inr (Or.inl hk))))
        (fun hm ↦ absurd (Finset.mem_univ _) hm) |>.trans
      (Finset.sum_eq_single 1 (fun l _ hl ↦
          tall_chain_eq_zero_of_ne hT (Or.inr (Or.inr (Or.inr hl))))
        (fun hm ↦ absurd (Finset.mem_univ _) hm))))
  have hd1_ne : T.stageRowSum 1 ≠ 0 := fun h ↦ by rw [h, mul_zero] at htall; norm_num at htall
  refine ⟨?_, ?_⟩
  · dsimp only [stageDefect5]; rw [hd0]
    have h0 : (∑ k : Fin 5, T.matrix 0 k * T.stageRowSum k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [matrix_eq_zero_of_not_lt hT (by omega), zero_mul]
    rw [h0]; ring
  · have hsum1 : (∑ k : Fin 5, T.matrix 1 k * T.stageRowSum k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
      · have hk_eq : k = 0 := Fin.ext hk0
        rw [hk_eq, hd0, mul_zero]
      · rw [matrix_eq_zero_of_not_lt hT (by omega), zero_mul]
    have hz1 : stageDefect5 T 1 = - T.stageRowSum 1 ^ 2 / 2 := by
      dsimp only [stageDefect5]; rw [hsum1]; ring
    rw [hz1]; exact fun h ↦ hd1_ne (sq_eq_zero_iff.mp (by linarith))

private lemma uWeight5_eqs {T : ButcherTableau 5} (hT : T.IsExplicit)
    (hz0 : stageDefect5 T 0 = 0)
    (h4_4 : ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k = 1 / 24)
    (h5_8 : ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k ^ 2 = 1 / 60)
    (h5_9 : ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l = 1 / 120) :
    uWeight5 T 1 * T.stageRowSum 1 + uWeight5 T 2 * T.stageRowSum 2 = 1 / 24 ∧
      uWeight5 T 1 * T.stageRowSum 1 ^ 2 + uWeight5 T 2 * T.stageRowSum 2 ^ 2 = 1 / 60 ∧
      uWeight5 T 1 * stageDefect5 T 1 + uWeight5 T 2 * stageDefect5 T 2 = 0 := by
  have hd0 : T.stageRowSum 0 = 0 := stageRowSum_zero_of_isExplicit hT
  have hu3 : uWeight5 T 3 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : j.1 < i.1
    · have hj3 : ¬ (3 : Fin 5).1 < j.1 := by change ¬ 3 < j.1; have := i.2; omega
      rw [matrix_eq_zero_of_not_lt hT hj3, mul_zero]
    · rw [matrix_eq_zero_of_not_lt hT hij]; ring
  have hu4 : uWeight5 T 4 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hj4 : ¬ (4 : Fin 5).1 < j.1 := by change ¬ 4 < j.1; have := j.2; omega
      rw [matrix_eq_zero_of_not_lt hT hj4, mul_zero]
  have hsum1 : ∑ m : Fin 5, uWeight5 T m * T.stageRowSum m = 1 / 24 := by
    simp_rw [uWeight5, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm) h4_4
  have hsum2 : ∑ m : Fin 5, uWeight5 T m * T.stageRowSum m ^ 2 = 1 / 60 := by
    simp_rw [uWeight5, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm) h5_8
  refine ⟨(sum_five_pair_eq hd0 hu3 hu4).trans hsum1,
    (sum_five_pair_eq (f := uWeight5 T) (g := fun m ↦ T.stageRowSum m ^ 2)
      (by rw [hd0, zero_pow (by omega)]) hu3 hu4).trans hsum2, ?_⟩
  refine (sum_five_pair_eq hz0 hu3 hu4).trans ?_
  refine sum_weighted_z_eq_zero (uWeight5 T) T.matrix T.stageRowSum (r := 1 / 120) ?_
    (by linarith [hsum2])
  calc (∑ m : Fin 5, ∑ k : Fin 5, uWeight5 T m * T.matrix m k * T.stageRowSum k)
      = ∑ m : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
          T.weights i * T.matrix i j * T.matrix j m * T.matrix m k * T.stageRowSum k := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [uWeight5, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ m : Fin 5, ∑ k : Fin 5,
          T.weights i * T.matrix i j * T.matrix j m * T.matrix m k * T.stageRowSum k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = 1 / 120 := h5_9

private lemma sum_wWeight5_mul (T : ButcherTableau 5) (g : Fin 5 → ℝ) :
    (∑ m : Fin 5, wWeight5 T m * g m) =
      (∑ i : Fin 5, ∑ m : Fin 5, T.weights i * T.stageRowSum i * T.matrix i m * g m) -
        T.stageRowSum 4 * ∑ i : Fin 5, ∑ m : Fin 5, T.weights i * T.matrix i m * g m := by
  simp_rw [wWeight5, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum_row_mat_z_eq_zero (T : ButcherTableau 5) (c : Fin 5 → ℝ) {r : ℝ}
    (hA2 : ∑ i : Fin 5, ∑ m : Fin 5, ∑ k : Fin 5,
      c i * T.matrix i m * T.matrix m k * T.stageRowSum k = r)
    (hAd2 : ∑ i : Fin 5, ∑ m : Fin 5, c i * T.matrix i m * T.stageRowSum m ^ 2 = 2 * r) :
    (∑ i : Fin 5, ∑ m : Fin 5, c i * T.matrix i m * stageDefect5 T m) = 0 := by
  have hcomm : (∑ i : Fin 5, ∑ m : Fin 5, c i * T.matrix i m * stageDefect5 T m) =
      ∑ m : Fin 5, (∑ i : Fin 5, c i * T.matrix i m) * stageDefect5 T m := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hcomm]
  refine sum_weighted_z_eq_zero (fun m ↦ ∑ i : Fin 5, c i * T.matrix i m)
    T.matrix T.stageRowSum (r := r) ?_ ?_
  · calc (∑ m : Fin 5, ∑ k : Fin 5,
        (∑ i : Fin 5, c i * T.matrix i m) * T.matrix m k * T.stageRowSum k)
        = ∑ m : Fin 5, ∑ i : Fin 5, ∑ k : Fin 5,
            c i * T.matrix i m * T.matrix m k * T.stageRowSum k := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = r := by rw [Finset.sum_comm]; exact hA2
  · calc (∑ m : Fin 5, (∑ i : Fin 5, c i * T.matrix i m) * T.stageRowSum m ^ 2)
        = ∑ i : Fin 5, ∑ m : Fin 5, c i * T.matrix i m * T.stageRowSum m ^ 2 := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = 2 * r := hAd2

private lemma wWeight5_eqs {T : ButcherTableau 5} (hT : T.IsExplicit)
    (hz0 : stageDefect5 T 0 = 0)
    (h3_2 : ∑ i : Fin 5, ∑ j : Fin 5, T.weights i * T.matrix i j * T.stageRowSum j = 1 / 6)
    (h4_2 : ∑ i : Fin 5, ∑ j : Fin 5,
      T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j = 1 / 8)
    (h4_3 : ∑ i : Fin 5, ∑ j : Fin 5, T.weights i * T.matrix i j * T.stageRowSum j ^ 2 = 1 / 12)
    (h4_4 : ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      T.weights i * T.matrix i j * T.matrix j k * T.stageRowSum k = 1 / 24)
    (h5_3 : ∑ i : Fin 5, ∑ j : Fin 5,
      T.weights i * T.stageRowSum i * T.matrix i j * T.stageRowSum j ^ 2 = 1 / 15)
    (h5_4 : ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      T.weights i * T.stageRowSum i * T.matrix i j * T.matrix j k * T.stageRowSum k = 1 / 30) :
    wWeight5 T 1 * T.stageRowSum 1 + wWeight5 T 2 * T.stageRowSum 2 =
        1 / 8 - T.stageRowSum 4 / 6 ∧
      wWeight5 T 1 * T.stageRowSum 1 ^ 2 + wWeight5 T 2 * T.stageRowSum 2 ^ 2 =
        1 / 15 - T.stageRowSum 4 / 12 ∧
      wWeight5 T 1 * stageDefect5 T 1 + wWeight5 T 2 * stageDefect5 T 2 = 0 := by
  have hd0 : T.stageRowSum 0 = 0 := stageRowSum_zero_of_isExplicit hT
  have hw3 : wWeight5 T 3 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi4 : i = 4
    · rw [hi4, sub_self, mul_zero, zero_mul]
    · have hi3 : ¬ (3 : Fin 5).1 < i.1 := by
        have hne4 : i.1 ≠ 4 := fun h ↦ hi4 (Fin.ext h)
        change ¬ 3 < i.1; have := i.2; omega
      rw [matrix_eq_zero_of_not_lt hT hi3, mul_zero]
  have hw4 : wWeight5 T 4 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi4 : ¬ (4 : Fin 5).1 < i.1 := by change ¬ 4 < i.1; have := i.2; omega
      rw [matrix_eq_zero_of_not_lt hT hi4, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine (sum_five_pair_eq hd0 hw3 hw4).trans ?_
    rw [sum_wWeight5_mul, h4_2, h3_2]; ring
  · refine (sum_five_pair_eq (f := wWeight5 T) (g := fun m ↦ T.stageRowSum m ^ 2)
      (by rw [hd0, zero_pow (by omega)]) hw3 hw4).trans ?_
    rw [sum_wWeight5_mul, h5_3, h4_3]; ring
  · refine (sum_five_pair_eq hz0 hw3 hw4).trans ?_
    have h1 := sum_row_mat_z_eq_zero T (fun i ↦ T.weights i * T.stageRowSum i) (r := 1 / 30)
      h5_4 (by rw [h5_3]; norm_num)
    have h2 := sum_row_mat_z_eq_zero T T.weights (r := 1 / 24) h4_4 (by rw [h4_3]; norm_num)
    rw [sum_wWeight5_mul, h1, h2, mul_zero, sub_zero]

private lemma butcher5_d3_eq_one_aux {b d z u : Fin 5 → ℝ} (hd0 : d 0 = 0) (hd4 : d 4 = 1)
    (hz0 : z 0 = 0) (hz1_ne : z 1 ≠ 0)
    (hq1 : ∑ i : Fin 5, b i * d i = 1 / 2) (hq2 : ∑ i : Fin 5, b i * d i ^ 2 = 1 / 3)
    (hq3 : ∑ i : Fin 5, b i * d i ^ 3 = 1 / 4) (hq4 : ∑ i : Fin 5, b i * d i ^ 4 = 1 / 5)
    (hbz0 : ∑ i : Fin 5, b i * z i = 0) (hbz1 : ∑ i : Fin 5, (b i * d i) * z i = 0)
    (hbz2 : ∑ i : Fin 5, (b i * d i ^ 2) * z i = 0)
    (hud1 : u 1 * d 1 + u 2 * d 2 = 1 / 24) (hud2 : u 1 * d 1 ^ 2 + u 2 * d 2 ^ 2 = 1 / 60)
    (huz : u 1 * z 1 + u 2 * z 2 = 0) : d 3 = 1 := by
  have hbz_pair : b 1 * (d 1 - d 3) * (d 1 - 1) * z 1 +
      b 2 * (d 2 - d 3) * (d 2 - 1) * z 2 = 0 := by
    have hsum : ∑ i : Fin 5, b i * (d i - d 3) * (d i - 1) * z i = 0 := by
      have hsplit : (∑ i : Fin 5, b i * (d i - d 3) * (d i - 1) * z i) =
          (∑ i : Fin 5, (b i * d i ^ 2) * z i) - (d 3 + 1) * (∑ i : Fin 5, (b i * d i) * z i) +
            d 3 * (∑ i : Fin 5, b i * z i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit, hbz2, hbz1, hbz0]; ring
    rw [Fin.sum_univ_five, hz0, hd4] at hsum; linarith
  have hu_b_eq : u 1 * (b 2 * (d 2 - d 3) * (d 2 - 1)) =
      u 2 * (b 1 * (d 1 - d 3) * (d 1 - 1)) := by
    have hmul : (u 1 * (b 2 * (d 2 - d 3) * (d 2 - 1)) -
        u 2 * (b 1 * (d 1 - d 3) * (d 1 - 1))) * z 1 = 0 := by
      calc
        (u 1 * (b 2 * (d 2 - d 3) * (d 2 - 1)) - u 2 * (b 1 * (d 1 - d 3) * (d 1 - 1))) * z 1
            = b 2 * (d 2 - d 3) * (d 2 - 1) * (u 1 * z 1 + u 2 * z 2) -
                u 2 * (b 1 * (d 1 - d 3) * (d 1 - 1) * z 1 +
                  b 2 * (d 2 - d 3) * (d 2 - 1) * z 2) := by ring
        _ = 0 := by rw [huz, hbz_pair]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz1_ne)
  have hI1 : b 1 * d 1 * (d 1 - d 2) * (d 1 - d 3) * (d 1 - 1) = quarticIntegral (d 2) (d 3) 1 := by
    rw [← quartic_moment_eval hq1 hq2 hq3 hq4 (d 2) (d 3) 1, Fin.sum_univ_five, hd0, hd4]; ring
  have hI2 : b 2 * d 2 * (d 2 - d 1) * (d 2 - d 3) * (d 2 - 1) = quarticIntegral (d 1) (d 3) 1 := by
    rw [← quartic_moment_eval hq1 hq2 hq3 hq4 (d 1) (d 3) 1, Fin.sum_univ_five, hd0, hd4]; ring
  have hI_u : (u 1 * d 1) * quarticIntegral (d 1) (d 3) 1 +
      (u 2 * d 2) * quarticIntegral (d 2) (d 3) 1 = 0 := by
    calc (u 1 * d 1) * quarticIntegral (d 1) (d 3) 1 +
          (u 2 * d 2) * quarticIntegral (d 2) (d 3) 1
        = (u 1 * d 1) * (b 2 * d 2 * (d 2 - d 1) * (d 2 - d 3) * (d 2 - 1)) +
            (u 2 * d 2) * (b 1 * d 1 * (d 1 - d 2) * (d 1 - d 3) * (d 1 - 1)) := by rw [hI1, hI2]
      _ = d 1 * d 2 * (d 2 - d 1) *
            (u 1 * (b 2 * (d 2 - d 3) * (d 2 - 1)) - u 2 * (b 1 * (d 1 - d 3) * (d 1 - 1))) := by
          ring
      _ = 0 := by rw [hu_b_eq, sub_self, mul_zero]
  have hd12_or_hd3 : d 1 = d 2 ∨ d 3 = 1 := by
    have hu1 : 120 * (u 1 * d 1) * (d 2 - d 1) = 5 * d 2 - 2 := by
      calc 120 * (u 1 * d 1) * (d 2 - d 1)
          = 120 * (d 2 * (u 1 * d 1 + u 2 * d 2) - (u 1 * d 1 ^ 2 + u 2 * d 2 ^ 2)) := by ring
        _ = 5 * d 2 - 2 := by rw [hud1, hud2]; ring
    have hu2 : 120 * (u 2 * d 2) * (d 2 - d 1) = 2 - 5 * d 1 := by
      calc 120 * (u 2 * d 2) * (d 2 - d 1)
          = 120 * ((u 1 * d 1 ^ 2 + u 2 * d 2 ^ 2) - d 1 * (u 1 * d 1 + u 2 * d 2)) := by ring
        _ = 2 - 5 * d 1 := by rw [hud1, hud2]; ring
    have hcomb : 12 * ((5 * d 2 - 2) * quarticIntegral (d 1) (d 3) 1 -
        (5 * d 1 - 2) * quarticIntegral (d 2) (d 3) 1) = 0 := by
      calc 12 * ((5 * d 2 - 2) * quarticIntegral (d 1) (d 3) 1 -
            (5 * d 1 - 2) * quarticIntegral (d 2) (d 3) 1)
          = 12 * (120 * (d 2 - d 1) * ((u 1 * d 1) * quarticIntegral (d 1) (d 3) 1 +
              (u 2 * d 2) * quarticIntegral (d 2) (d 3) 1)) := by
            rw [show (5 * d 2 - 2) * quarticIntegral (d 1) (d 3) 1 -
              (5 * d 1 - 2) * quarticIntegral (d 2) (d 3) 1 =
              (5 * d 2 - 2) * quarticIntegral (d 1) (d 3) 1 +
              (2 - 5 * d 1) * quarticIntegral (d 2) (d 3) 1 by ring, ← hu1, ← hu2]; ring
        _ = 0 := by rw [hI_u, mul_zero, mul_zero]
    have hid : 12 * ((5 * d 2 - 2) * quarticIntegral (d 1) (d 3) 1 -
        (5 * d 1 - 2) * quarticIntegral (d 2) (d 3) 1) = (d 1 - d 2) * (1 - d 3) := by
      dsimp only [quarticIntegral]; ring
    rcases mul_eq_zero.mp (by linarith : (d 1 - d 2) * (1 - d 3) = 0) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h).symm
  rcases hd12_or_hd3 with hd12 | hd3
  · have hd1_val : d 1 = 2 / 5 := by
      have hlin : (5 * d 1 - 2) / 120 = 0 := calc
        (5 * d 1 - 2) / 120 = d 1 * (1 / 24) - 1 / 60 := by ring
        _ = d 1 * (u 1 * d 1 + u 2 * d 2) - (u 1 * d 1 ^ 2 + u 2 * d 2 ^ 2) := by rw [hud1, hud2]
        _ = 0 := by rw [← hd12]; ring
      linarith
    have hd2_val : d 2 = 2 / 5 := hd12.symm.trans hd1_val
    have hqzero : quarticIntegral (2 / 5) (d 3) 1 = 0 := by
      rw [← quartic_moment_eval hq1 hq2 hq3 hq4 (2 / 5) (d 3) 1, Fin.sum_univ_five,
        hd0, hd1_val, hd2_val, hd4]
      ring
    have hqeval : quarticIntegral (2 / 5) (d 3) 1 = (d 3 - 1) / 60 := by
      dsimp only [quarticIntegral]; ring
    linarith
  · exact hd3

/-- **Butcher's 1965 Order-5 Barrier**: no 5-stage explicit Butcher tableau satisfies all 17
classical autonomous order-5 Butcher conditions. -/
theorem not_isAutonomousOrderFive_of_isExplicit (T : ButcherTableau 5) (hT : T.IsExplicit) :
    ¬ T.IsAutonomousOrderFive := by
  intro h5
  rcases h5 with ⟨_, hq1, hq2, h3_2, hq3, h4_2, h4_3, h4_4, hq4, h5_2, h5_3, h5_4, _, _, _, h5_8,
    h5_9⟩
  have hd0 : T.stageRowSum 0 = 0 := stageRowSum_zero_of_isExplicit hT
  obtain ⟨hz0, hz1_ne⟩ := stageDefect5_zero_and_one_ne hT h5_9
  obtain ⟨hud1, hud2, huz⟩ := uWeight5_eqs hT hz0 h4_4 h5_8 h5_9
  obtain ⟨hwd1, hwd2, hwz⟩ := wWeight5_eqs hT hz0 h3_2 h4_2 h4_3 h4_4 h5_3 h5_4
  have huw : uWeight5 T 2 * wWeight5 T 1 = uWeight5 T 1 * wWeight5 T 2 := by
    have hmul : (uWeight5 T 2 * wWeight5 T 1 - uWeight5 T 1 * wWeight5 T 2) *
        stageDefect5 T 1 = 0 := by
      calc (uWeight5 T 2 * wWeight5 T 1 - uWeight5 T 1 * wWeight5 T 2) * stageDefect5 T 1
          = uWeight5 T 2 * (wWeight5 T 1 * stageDefect5 T 1 + wWeight5 T 2 * stageDefect5 T 2) -
              wWeight5 T 2 *
                (uWeight5 T 1 * stageDefect5 T 1 + uWeight5 T 2 * stageDefect5 T 2) := by ring
        _ = 0 := by rw [hwz, huz]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz1_ne)
  have hd4 : T.stageRowSum 4 = 1 := by
    have hcross : (wWeight5 T 1 * T.stageRowSum 1 + wWeight5 T 2 * T.stageRowSum 2) *
          (uWeight5 T 1 * T.stageRowSum 1 ^ 2 + uWeight5 T 2 * T.stageRowSum 2 ^ 2) -
        (wWeight5 T 1 * T.stageRowSum 1 ^ 2 + wWeight5 T 2 * T.stageRowSum 2 ^ 2) *
          (uWeight5 T 1 * T.stageRowSum 1 + uWeight5 T 2 * T.stageRowSum 2) = 0 := by
      calc (wWeight5 T 1 * T.stageRowSum 1 + wWeight5 T 2 * T.stageRowSum 2) *
            (uWeight5 T 1 * T.stageRowSum 1 ^ 2 + uWeight5 T 2 * T.stageRowSum 2 ^ 2) -
          (wWeight5 T 1 * T.stageRowSum 1 ^ 2 + wWeight5 T 2 * T.stageRowSum 2 ^ 2) *
            (uWeight5 T 1 * T.stageRowSum 1 + uWeight5 T 2 * T.stageRowSum 2)
          = (uWeight5 T 2 * wWeight5 T 1 - uWeight5 T 1 * wWeight5 T 2) *
              T.stageRowSum 1 * T.stageRowSum 2 * (T.stageRowSum 2 - T.stageRowSum 1) := by ring
        _ = 0 := by rw [huw]; ring
    rw [hwd1, hud2, hwd2, hud1] at hcross; linarith
  have hbz0 : ∑ i : Fin 5, T.weights i * stageDefect5 T i = 0 :=
    sum_weighted_z_eq_zero T.weights T.matrix T.stageRowSum (r := 1 / 6) h3_2
      (by rw [hq2]; norm_num)
  have hbz1 : ∑ i : Fin 5, (T.weights i * T.stageRowSum i) * stageDefect5 T i = 0 :=
    sum_weighted_z_eq_zero (fun i ↦ T.weights i * T.stageRowSum i) T.matrix T.stageRowSum
      (r := 1 / 8) h4_2 (by
        rw [show (∑ m : Fin 5, T.weights m * T.stageRowSum m * T.stageRowSum m ^ 2) =
          ∑ m : Fin 5, T.weights m * T.stageRowSum m ^ 3 from
          Finset.sum_congr rfl fun _ _ ↦ by ring, hq3]; norm_num)
  have hbz2 : ∑ i : Fin 5, (T.weights i * T.stageRowSum i ^ 2) * stageDefect5 T i = 0 :=
    sum_weighted_z_eq_zero (fun i ↦ T.weights i * T.stageRowSum i ^ 2) T.matrix T.stageRowSum
      (r := 1 / 10) h5_2 (by
        rw [show (∑ m : Fin 5, T.weights m * T.stageRowSum m ^ 2 * T.stageRowSum m ^ 2) =
          ∑ m : Fin 5, T.weights m * T.stageRowSum m ^ 4 from
          Finset.sum_congr rfl fun _ _ ↦ by ring, hq4]; norm_num)
  have hd3 : T.stageRowSum 3 = 1 :=
    butcher5_d3_eq_one_aux hd0 hd4 hz0 hz1_ne hq1 hq2 hq3 hq4 hbz0 hbz1 hbz2 hud1 hud2 huz
  have hw2 : wWeight5 T 2 = 0 := by
    dsimp only [wWeight5]; rw [Fin.sum_univ_five]
    rw [matrix_eq_zero_of_not_lt hT (show ¬ (2 : Fin 5).1 < (0 : Fin 5).1 by decide),
      matrix_eq_zero_of_not_lt hT (show ¬ (2 : Fin 5).1 < (1 : Fin 5).1 by decide),
      matrix_eq_zero_of_not_lt hT (show ¬ (2 : Fin 5).1 < (2 : Fin 5).1 by decide), hd3, hd4]
    norm_num
  have hw1 : wWeight5 T 1 = 0 := by
    rw [hw2, zero_mul, add_zero] at hwz
    exact (mul_eq_zero.mp hwz).resolve_right hz1_ne
  rw [hw1, hw2, zero_mul, zero_mul, add_zero, hd4] at hwd1
  norm_num at hwd1

private noncomputable def padFiveTableau {s : ℕ} (T : ButcherTableau s) : ButcherTableau 5 where
  matrix := Matrix.of fun i j ↦
    if hi : i.1 < s then if hj : j.1 < s then T.matrix ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
  weights := fun i ↦ if hi : i.1 < s then T.weights ⟨i.1, hi⟩ else 0
  nodes := fun i ↦ if hi : i.1 < s then T.nodes ⟨i.1, hi⟩ else 0

private lemma sum_ite_fin5 {s : ℕ} (hs : s ≤ 5) (f : Fin s → ℝ) :
    (∑ i : Fin 5, if hi : i.1 < s then f ⟨i.1, hi⟩ else 0) = ∑ i : Fin s, f i := by
  have heq : (∑ i : Fin 5, if hi : i.1 < s then f ⟨i.1, hi⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.1 < s),
        if hi : i.1 < s then f ⟨i.1, hi⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp_all
  rw [heq]
  symm
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hs i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i j _ _ h ↦ Fin.ext (Fin.val_eq_of_eq (Fin.castLE_injective hs h)))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by simp)

private lemma sum_fin5_ext_zero {s : ℕ} (hs : s ≤ 5) (g : Fin 5 → ℝ)
    (hg : ∀ i : Fin 5, ¬ i.1 < s → g i = 0) :
    (∑ i : Fin 5, g i) = ∑ i : Fin s, g (Fin.castLE hs i) := by
  rw [← sum_ite_fin5 hs (fun i : Fin s ↦ g (Fin.castLE hs i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 < s
  · simp [hi]
  · simp [hi, hg i hi]

private lemma padFiveTableau_weights_castLE {s : ℕ} (hs : s ≤ 5) (T : ButcherTableau s)
    (i : Fin s) : (padFiveTableau T).weights (Fin.castLE hs i) = T.weights i := by
  simp [padFiveTableau, i.2]

private lemma padFiveTableau_matrix_castLE {s : ℕ} (hs : s ≤ 5) (T : ButcherTableau s)
    (i j : Fin s) :
    (padFiveTableau T).matrix (Fin.castLE hs i) (Fin.castLE hs j) = T.matrix i j := by
  simp [padFiveTableau, i.2, j.2]

private lemma padFiveTableau_stageRowSum_castLE {s : ℕ} (hs : s ≤ 5) (T : ButcherTableau s)
    (i : Fin s) :
    (padFiveTableau T).stageRowSum (Fin.castLE hs i) = T.stageRowSum i := by
  rw [stageRowSum_apply, sum_fin5_ext_zero hs]
  · simp_rw [padFiveTableau_matrix_castLE hs]; rfl
  · intro j hj; simp [padFiveTableau, hj]

private lemma padFiveTableau_isExplicit {s : ℕ} (T : ButcherTableau s) (hT : T.IsExplicit) :
    (padFiveTableau T).IsExplicit := by
  intro i j hij
  by_cases hi : i.1 < s
  · by_cases hj : j.1 < s
    · simpa [padFiveTableau, hi, hj] using (isExplicit_iff.mp hT) ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · simp [padFiveTableau, hi, hj]
  · simp [padFiveTableau, hi]

private lemma padFiveTableau_isAutonomousOrderFive {s : ℕ} (hs : s ≤ 5) (T : ButcherTableau s)
    (hord : T.IsAutonomousOrderFive) : (padFiveTableau T).IsAutonomousOrderFive := by
  have hPw : ∀ i, ¬ i.1 < s → (padFiveTableau T).weights i = 0 := fun i hi ↦ by
    simp [padFiveTableau, hi]
  have hPm : ∀ i j, ¬ j.1 < s → (padFiveTableau T).matrix i j = 0 := fun i j hj ↦ by
    by_cases hi : i.1 < s <;> simp [padFiveTableau, hi, hj]
  have hw_c : ∀ i, (padFiveTableau T).weights (Fin.castLE hs i) = T.weights i :=
    padFiveTableau_weights_castLE hs T
  have hm_c : ∀ i j, (padFiveTableau T).matrix (Fin.castLE hs i) (Fin.castLE hs j) =
      T.matrix i j :=
    padFiveTableau_matrix_castLE hs T
  have hd_c : ∀ i, (padFiveTableau T).stageRowSum (Fin.castLE hs i) = T.stageRowSum i :=
    padFiveTableau_stageRowSum_castLE hs T
  have hsum1 : ∀ f : Fin 5 → ℝ,
      (∑ i : Fin 5, (padFiveTableau T).weights i * f i) =
      ∑ i : Fin s, T.weights i * f (Fin.castLE hs i) := fun f ↦ by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ by rw [hPw i hi, zero_mul]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_c]
  have hsum2 : ∀ f : Fin 5 → Fin 5 → ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, (padFiveTableau T).weights i *
        (padFiveTableau T).matrix i j * f i j) =
      ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * T.matrix i j * f (Fin.castLE hs i) (Fin.castLE hs j) := fun f ↦ by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hPw i hi, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun j hj ↦ by rw [hPm _ j hj, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_c, hm_c]
  have hsum2' : ∀ g : Fin 5 → ℝ, ∀ f : Fin 5 → Fin 5 → ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, (padFiveTableau T).weights i * g i *
        (padFiveTableau T).matrix i j * f i j) =
      ∑ i : Fin s, ∑ j : Fin s,
        T.weights i * g (Fin.castLE hs i) * T.matrix i j *
          f (Fin.castLE hs i) (Fin.castLE hs j) := fun g f ↦ by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hPw i hi, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun j hj ↦ by rw [hPm _ j hj, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_c, hm_c]
  have hsum3 : ∀ f : Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (padFiveTableau T).weights i * (padFiveTableau T).matrix i j *
          (padFiveTableau T).matrix j k * f i j k) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k *
          f (Fin.castLE hs i) (Fin.castLE hs j) (Fin.castLE hs k) := fun f ↦ by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ by rw [hPw i hi, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hPm _ j hj, mul_zero, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun k hk ↦ by rw [hPm _ k hk, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_c, hm_c, hm_c]
  have hsum3' : ∀ g : Fin 5 → ℝ, ∀ f : Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (padFiveTableau T).weights i * g i * (padFiveTableau T).matrix i j *
          (padFiveTableau T).matrix j k * f i j k) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * g (Fin.castLE hs i) * T.matrix i j * T.matrix j k *
          f (Fin.castLE hs i) (Fin.castLE hs j) (Fin.castLE hs k) := fun g f ↦ by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ by rw [hPw i hi, zero_mul, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hPm _ j hj, mul_zero, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun k hk ↦ by rw [hPm _ k hk, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_c, hm_c, hm_c]
  have hsum3'' : ∀ f : Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        (padFiveTableau T).weights i * (padFiveTableau T).matrix i j *
          (padFiveTableau T).stageRowSum j * (padFiveTableau T).matrix j k * f i j k) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.stageRowSum j * T.matrix j k *
          f (Fin.castLE hs i) (Fin.castLE hs j) (Fin.castLE hs k) := fun f ↦ by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ by rw [hPw i hi, zero_mul, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun j hj ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [hPm _ j hj, mul_zero, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun k hk ↦ by rw [hPm _ k hk, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_c, hm_c, hd_c, hm_c]
  have hsum4 : (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5,
      (padFiveTableau T).weights i * (padFiveTableau T).matrix i j *
        (padFiveTableau T).matrix j k * (padFiveTableau T).matrix k l *
        (padFiveTableau T).stageRowSum l) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.stageRowSum l := by
    rw [sum_fin5_ext_zero hs _ fun i hi ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
        rw [hPw i hi, zero_mul, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun j hj ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun l _ ↦ by rw [hPm _ j hj, mul_zero, zero_mul, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [hPm _ k hk, mul_zero, zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_fin5_ext_zero hs _ fun l hl ↦ by rw [hPm _ l hl, mul_zero, zero_mul]]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hw_c, hm_c, hm_c, hm_c, hd_c]
  rcases isAutonomousOrderFive_iff.mp hord with
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩
  rw [isAutonomousOrderFive_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_fin5_ext_zero hs _ hPw]
    exact (Finset.sum_congr rfl fun i _ ↦ hw_c i).trans e1
  · exact ((hsum1 _).trans (Finset.sum_congr rfl fun i _ ↦ by rw [hd_c i])).trans e2
  · exact ((hsum1 _).trans (Finset.sum_congr rfl fun i _ ↦ by rw [hd_c i])).trans e3
  · exact ((hsum2 _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hd_c j])).trans e4
  · exact ((hsum1 _).trans (Finset.sum_congr rfl fun i _ ↦ by rw [hd_c i])).trans e5
  · exact ((hsum2' _ _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hd_c i, hd_c j])).trans e6
  · exact ((hsum2 _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hd_c j])).trans e7
  · exact ((hsum3 _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hd_c k])).trans e8
  · exact ((hsum1 _).trans (Finset.sum_congr rfl fun i _ ↦ by rw [hd_c i])).trans e9
  · exact ((hsum2' _ _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hd_c i, hd_c j])).trans e10
  · exact ((hsum2' _ _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hd_c i, hd_c j])).trans e11
  · exact ((hsum3' _ _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hd_c i, hd_c k])).trans e12
  · rw [hsum1]
    have hinner : ∀ i : Fin s,
        (∑ j : Fin 5, (padFiveTableau T).matrix (Fin.castLE hs i) j *
          (padFiveTableau T).stageRowSum j) =
          ∑ j : Fin s, T.matrix i j * T.stageRowSum j := fun i ↦ by
      rw [sum_fin5_ext_zero hs _ fun j hj ↦ by rw [hPm _ j hj, zero_mul]]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hm_c, hd_c]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [hinner i]).trans e13
  · exact ((hsum2 _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hd_c j])).trans e14
  · exact ((hsum3'' _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hd_c k])).trans e15
  · exact ((hsum3 _).trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hd_c k])).trans e16
  · exact hsum4.trans e17

/-- **Butcher's 1965 Order-5 Barrier (Stage-Bounded Form)**: no explicit Butcher tableau with at
most `5` stages satisfies all 17 classical autonomous order-5 Butcher conditions. -/
theorem not_isAutonomousOrderFive_of_isExplicit_of_le {s : ℕ} (hs : s ≤ 5)
    (T : ButcherTableau s) (hT : T.IsExplicit) : ¬ T.IsAutonomousOrderFive := fun hord ↦
  not_isAutonomousOrderFive_of_isExplicit (padFiveTableau T) (padFiveTableau_isExplicit T hT)
    (padFiveTableau_isAutonomousOrderFive hs T hord)

/-- Classical Butcher (1964) 6-stage explicit 5th-order Runge–Kutta tableau with nodes
`(0, 1/4, 1/4, 1/2, 3/4, 1)` and Boole quadrature weights `(7/90, 0, 16/45, 2/15, 16/45, 7/90)`,
showing sharpness of the 5-stage order-5 barrier (`not_isAutonomousOrderFive_of_isExplicit`). -/
noncomputable def butcherRK5Tableau : ButcherTableau 6 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 1, 0 => 1 / 4 | 2, 0 => 1 / 8 | 2, 1 => 1 / 8 | 3, 1 => -1 / 2 | 3, 2 => 1
    | 4, 0 => 3 / 16 | 4, 3 => 9 / 16
    | 5, 0 => -3 / 7 | 5, 1 => 2 / 7 | 5, 2 => 12 / 7 | 5, 3 => -12 / 7 | 5, 4 => 8 / 7
    | _, _ => 0
  weights := ![7 / 90, 0, 16 / 45, 2 / 15, 16 / 45, 7 / 90]
  nodes := ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1]

/-- Definitional unfolding of `butcherRK5Tableau`. -/
lemma butcherRK5Tableau_def : butcherRK5Tableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
      | 1, 0 => 1 / 4 | 2, 0 => 1 / 8 | 2, 1 => 1 / 8 | 3, 1 => -1 / 2 | 3, 2 => 1
      | 4, 0 => 3 / 16 | 4, 3 => 9 / 16
      | 5, 0 => -3 / 7 | 5, 1 => 2 / 7 | 5, 2 => 12 / 7 | 5, 3 => -12 / 7 | 5, 4 => 8 / 7
      | _, _ => 0,
      ![7 / 90, 0, 16 / 45, 2 / 15, 16 / 45, 7 / 90], ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1]⟩ := rfl

/-- Matrix entry evaluation formula for `butcherRK5Tableau`. -/
@[simp, grind =] lemma butcherRK5Tableau_matrix_apply (i j : Fin 6) :
    butcherRK5Tableau.matrix i j = match i.1, j.1 with
      | 1, 0 => 1 / 4 | 2, 0 => 1 / 8 | 2, 1 => 1 / 8 | 3, 1 => -1 / 2 | 3, 2 => 1
      | 4, 0 => 3 / 16 | 4, 3 => 9 / 16
      | 5, 0 => -3 / 7 | 5, 1 => 2 / 7 | 5, 2 => 12 / 7 | 5, 3 => -12 / 7 | 5, 4 => 8 / 7
      | _, _ => 0 := rfl

/-- Quadrature weight evaluation formula for `butcherRK5Tableau`. -/
@[simp, grind =] lemma butcherRK5Tableau_weights_apply (i : Fin 6) :
    butcherRK5Tableau.weights i = ![7 / 90, 0, 16 / 45, 2 / 15, 16 / 45, 7 / 90] i := rfl

/-- Stage node evaluation formula for `butcherRK5Tableau`. -/
@[simp, grind =] lemma butcherRK5Tableau_nodes_apply (i : Fin 6) :
    butcherRK5Tableau.nodes i = ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1] i := rfl

/-- Butcher's 6-stage RK5 tableau `butcherRK5Tableau` is explicit. -/
theorem butcherRK5Tableau_isExplicit : butcherRK5Tableau.IsExplicit := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Butcher's 6-stage RK5 tableau `butcherRK5Tableau` is node-consistent (`d = c`). -/
theorem butcherRK5Tableau_isNodeConsistent : butcherRK5Tableau.IsNodeConsistent := by
  rw [isNodeConsistent_iff]; intro i; rw [Fin.sum_univ_six]
  fin_cases i <;> norm_num [Fin.isValue, butcherRK5Tableau_matrix_apply,
    butcherRK5Tableau_nodes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma butcherRK5Tableau_stageRowSum (i : Fin 6) :
    butcherRK5Tableau.stageRowSum i = ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1] i := by
  rw [stageRowSum_apply, ← butcherRK5Tableau_isNodeConsistent i]; rfl

private lemma butcherRK5_mul_vec_of (g : Fin 6 → ℝ) {v0 v1 v2 v3 v4 v5 : ℝ}
    (h0 : (0 : ℝ) = v0) (h1 : (1 / 4 : ℝ) * g 0 = v1)
    (h2 : (1 / 8 : ℝ) * g 0 + (1 / 8 : ℝ) * g 1 = v2)
    (h3 : (-1 / 2 : ℝ) * g 1 + g 2 = v3) (h4 : (3 / 16 : ℝ) * g 0 + (9 / 16 : ℝ) * g 3 = v4)
    (h5 : (-3 / 7 : ℝ) * g 0 + (2 / 7 : ℝ) * g 1 + (12 / 7 : ℝ) * g 2 +
      (-12 / 7 : ℝ) * g 3 + (8 / 7 : ℝ) * g 4 = v5) (i : Fin 6) :
    (∑ j : Fin 6, butcherRK5Tableau.matrix i j * g j) = ![v0, v1, v2, v3, v4, v5] i := by
  rw [Fin.sum_univ_six]
  fin_cases i <;> norm_num [Fin.isValue, butcherRK5Tableau_matrix_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> linarith

/-- Butcher's 6-stage RK5 tableau `butcherRK5Tableau` satisfies all 17 autonomous order-5
Butcher tree conditions. -/
theorem butcherRK5Tableau_isAutonomousOrderFive : butcherRK5Tableau.IsAutonomousOrderFive := by
  have hd := butcherRK5Tableau_stageRowSum
  have hAd : ∀ i : Fin 6,
      (∑ j : Fin 6, butcherRK5Tableau.matrix i j * butcherRK5Tableau.stageRowSum j) =
        ![0, 0, 1 / 32, 1 / 8, 9 / 32, 1 / 2] i := by
    simp_rw [hd]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hAd2 : ∀ i : Fin 6,
      (∑ j : Fin 6, butcherRK5Tableau.matrix i j * butcherRK5Tableau.stageRowSum j ^ 2) =
        ![0, 0, 1 / 128, 1 / 32, 9 / 64, 19 / 56] i := by
    simp_rw [hd]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hAd3 : ∀ i : Fin 6,
      (∑ j : Fin 6, butcherRK5Tableau.matrix i j * butcherRK5Tableau.stageRowSum j ^ 3) =
        ![0, 0, 1 / 512, 1 / 128, 9 / 128, 67 / 224] i := by
    simp_rw [hd]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA2d : ∀ i : Fin 6, (∑ j : Fin 6, butcherRK5Tableau.matrix i j *
      ∑ k : Fin 6, butcherRK5Tableau.matrix j k * butcherRK5Tableau.stageRowSum k) =
        ![0, 0, 0, 1 / 32, 9 / 128, 9 / 56] i := by
    simp_rw [hAd]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA2d2 : ∀ i : Fin 6, (∑ j : Fin 6, butcherRK5Tableau.matrix i j *
      ∑ k : Fin 6, butcherRK5Tableau.matrix j k * butcherRK5Tableau.stageRowSum k ^ 2) =
        ![0, 0, 0, 1 / 128, 9 / 512, 27 / 224] i := by
    simp_rw [hAd2]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hAdAd : ∀ i : Fin 6, (∑ j : Fin 6, butcherRK5Tableau.matrix i j *
      (butcherRK5Tableau.stageRowSum j *
        ∑ k : Fin 6, butcherRK5Tableau.matrix j k * butcherRK5Tableau.stageRowSum k)) =
        ![0, 0, 0, 1 / 128, 9 / 256, 33 / 224] i := by
    simp_rw [hAd, hd]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hA3d : ∀ i : Fin 6, (∑ j : Fin 6, butcherRK5Tableau.matrix i j *
      ∑ k : Fin 6, butcherRK5Tableau.matrix j k *
        ∑ l : Fin 6, butcherRK5Tableau.matrix k l * butcherRK5Tableau.stageRowSum l) =
        ![0, 0, 0, 0, 9 / 512, 3 / 112] i := by
    simp_rw [hA2d]; exact butcherRK5_mul_vec_of _ rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  rw [isAutonomousOrderFive_iff]
  have h15 : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      butcherRK5Tableau.weights i * butcherRK5Tableau.matrix i j *
        butcherRK5Tableau.stageRowSum j * butcherRK5Tableau.matrix j k *
        butcherRK5Tableau.stageRowSum k) =
      ∑ i : Fin 6, butcherRK5Tableau.weights i * ∑ j : Fin 6, butcherRK5Tableau.matrix i j *
        (butcherRK5Tableau.stageRowSum j *
          ∑ k : Fin 6, butcherRK5Tableau.matrix j k * butcherRK5Tableau.stageRowSum k) := by
    symm; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_six]; norm_num
  · simp_rw [hd, Fin.sum_univ_six]; norm_num
  · simp_rw [hd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hAd, Fin.sum_univ_six]; norm_num
  · simp_rw [hd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hAd, hd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hAd2, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hA2d, Fin.sum_univ_six]; norm_num
  · simp_rw [hd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hAd, hd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hAd2, hd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hA2d, hd, Fin.sum_univ_six]; norm_num
  · simp_rw [hAd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hAd3, Fin.sum_univ_six]; norm_num
  · rw [h15]; simp_rw [hAdAd, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hA2d2, Fin.sum_univ_six]; norm_num
  · simp_rw [mul_assoc, ← Finset.mul_sum, hA3d, Fin.sum_univ_six]; norm_num

/-- Sharpness witness for Butcher's 1965 order-5 barrier: 6-stage explicit Runge–Kutta methods
can achieve autonomous order 5, whereas no 5-stage explicit Runge–Kutta method can. -/
theorem exists_isAutonomousOrderFive_and_not_five_stage :
    (∃ T : ButcherTableau 6, T.IsExplicit ∧ T.IsAutonomousOrderFive) ∧
      (∀ T : ButcherTableau 5, T.IsExplicit → ¬ T.IsAutonomousOrderFive) :=
  ⟨⟨butcherRK5Tableau, butcherRK5Tableau_isExplicit, butcherRK5Tableau_isAutonomousOrderFive⟩,
    not_isAutonomousOrderFive_of_isExplicit⟩

end ButcherFiveStageBarrier

end ButcherTableau

/-! ### RKN vs RK Stage-Efficiency Separation -/

namespace NumericalAnalysis

section StageEfficiencySeparation

/-- Explicit Runge–Kutta–Nyström methods strictly surpass explicit Runge–Kutta methods in
stage efficiency at orders 4 and 5:
- Order 4 is achieved by the 3-stage explicit position-consistent RKN tableau `nystromFourTableau`,
  whereas no 3-stage explicit RK tableau achieves linear-autonomous order 4.
- Order 5 is achieved by the 4-stage explicit position-consistent RKN tableau `nystromFiveTableau`,
  whereas no 5-stage explicit RK tableau achieves autonomous order 5. -/
theorem exists_explicit_rkn_vs_rk_stage_efficiency :
    (∃ T : NystromTableau 3, T.IsExplicit ∧ T.IsPosConsistent ∧ T.IsOrderFour) ∧
      (∀ T : ButcherTableau 3, T.IsExplicit → ¬ T.IsLinearAutonomousOrder 4) ∧
      (∃ T : NystromTableau 4, T.IsExplicit ∧ T.IsPosConsistent ∧ T.IsOrderFive) ∧
      (∀ T : ButcherTableau 5, T.IsExplicit → ¬ T.IsAutonomousOrderFive) :=
  ⟨⟨nystromFourTableau, nystromFourTableau_isExplicit, nystromFourTableau_isPosConsistent,
      nystromFourTableau_isOrderFour⟩,
    ButcherTableau.not_isLinearAutonomousOrder_four_of_isExplicit,
    ⟨nystromFiveTableau, nystromFiveTableau_isExplicit, nystromFiveTableau_isPosConsistent,
      nystromFiveTableau_isOrderFive⟩,
    ButcherTableau.not_isAutonomousOrderFive_of_isExplicit⟩

end StageEfficiencySeparation

end NumericalAnalysis
