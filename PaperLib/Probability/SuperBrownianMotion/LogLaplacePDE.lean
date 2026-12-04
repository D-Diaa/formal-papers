module

public import PaperLib.Probability.SuperBrownianMotion.BrownianSemigroup

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mild Log-Laplace Semilinear Heat Equation for Critical Super-Brownian Motion

This module develops global well-posedness, comparison, $L^\infty$-stability, exact constant
solutions, and universal extinction-rate upper bounds for the critical binary-branching
log-Laplace mild equation on $[0, \infty) \times \mathbb{R}^d$:
$$u(t, x) + \int_0^t P_{t - s}\bigl(u(s, \cdot)^2\bigr)(x)\,\mathrm{d}s = (P_t \phi)(x),$$
where $(P_t)_{t \ge 0}$ is `ProbabilityTheory.sbmHeatSemigroup` with generator $\frac{1}{2}\Delta$.

## Main declarations

* `ProbabilityTheory.IsMildLogLaplaceSolOn`, `ProbabilityTheory.isMildLogLaplaceSolOn_def`,
  `ProbabilityTheory.isMildLogLaplaceSolOn_iff`, `ProbabilityTheory.IsMildLogLaplaceSol`,
  `ProbabilityTheory.isMildLogLaplaceSol_def`, `ProbabilityTheory.isMildLogLaplaceSol_iff`,
  `ProbabilityTheory.IsMildLogLaplaceSol.on`.
* `ProbabilityTheory.logLaplaceShiftedDuhamel`, `ProbabilityTheory.logLaplaceShiftedDuhamel_def`,
  `ProbabilityTheory.logLaplaceShiftedDuhamel_apply`,
  `ProbabilityTheory.logLaplaceShiftedDuhamel_zero`,
  `ProbabilityTheory.isMildLogLaplaceSolOn_iff_shiftedDuhamel`.
* `ProbabilityTheory.eq_of_isMildLogLaplaceSolOn`,
  `ProbabilityTheory.le_of_isMildLogLaplaceSolOn_le`,
  `ProbabilityTheory.exists_mildLogLaplaceSol`,
  `ProbabilityTheory.logLaplaceSol`, `ProbabilityTheory.logLaplaceSol_def`,
  `ProbabilityTheory.isMildLogLaplaceSol_logLaplaceSol`,
  `ProbabilityTheory.logLaplaceSol_unique_on`, `ProbabilityTheory.logLaplaceSol_unique`.
* `ProbabilityTheory.logLaplaceSol_nonneg`, `ProbabilityTheory.logLaplaceSol_eq`,
  `ProbabilityTheory.logLaplaceSol_zero`, `ProbabilityTheory.logLaplaceSol_le`,
  `ProbabilityTheory.logLaplaceSol_le_of_le`,
  `ProbabilityTheory.abs_logLaplaceSol_sub_le_sbmHeatSemigroup`,
  `ProbabilityTheory.logLaplaceSol_const`, `ProbabilityTheory.logLaplaceSol_le_div`,
  `ProbabilityTheory.logLaplaceSol_lt_inv`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval NNReal

/-! ### 1. Private Integration and Gronwall Helpers -/

section Helpers

private lemma exp_weighted_sup_le {α : Type*} [Nonempty α] {φ : ℝ → α → ℝ}
    {T M lam c A : ℝ} (hT : 0 ≤ T) (hlam : 0 < lam) (hc : c < 1)
    (hnn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ φ t x) (hbdd : ∀ t ∈ Icc 0 T, ∀ x, φ t x ≤ M)
    (hstep : ∀ D : ℝ, 0 ≤ D → (∀ s ∈ Icc 0 T, ∀ y, φ s y ≤ D * Real.exp (lam * s)) →
      ∀ t ∈ Icc 0 T, ∀ x, Real.exp (-lam * t) * φ t x ≤ A + c * D) :
    ∀ t ∈ Icc 0 T, ∀ x, Real.exp (-lam * t) * φ t x ≤ A / (1 - c) := by
  set S : Set ℝ := {r | ∃ t ∈ Icc 0 T, ∃ x : α, r = Real.exp (-lam * t) * φ t x}
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hSne : S.Nonempty := ⟨_, 0, ⟨le_rfl, hT⟩, x₀, rfl⟩
  have hSbdd : BddAbove S := ⟨max M 0, by
    rintro _ ⟨t, ht, x, rfl⟩
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
      ((hbdd t ht x).trans (le_max_left _ _)) (hnn t ht x) zero_le_one).trans_eq (one_mul _)⟩
  set D : ℝ := sSup S
  have hD_nn : 0 ≤ D := (mul_nonneg (Real.exp_pos _).le (hnn 0 ⟨le_rfl, hT⟩ x₀)).trans
    (le_csSup hSbdd ⟨0, ⟨le_rfl, hT⟩, x₀, rfl⟩)
  have hD_bd : ∀ s ∈ Icc 0 T, ∀ y, φ s y ≤ D * Real.exp (lam * s) := fun s hs y ↦ by
    have h1 : Real.exp (-lam * s) * φ s y ≤ D := le_csSup hSbdd ⟨s, hs, y, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * s)).le
    have h3 : Real.exp (lam * s) * Real.exp (-lam * s) = 1 := by rw [← Real.exp_add]; simp
    rwa [← mul_assoc, h3, one_mul, mul_comm] at h2
  have hD_le : D ≤ A + c * D := csSup_le hSne fun _ ⟨t, ht, x, hr⟩ ↦ hr ▸ hstep D hD_nn hD_bd t ht x
  exact fun t ht x ↦ (le_csSup hSbdd ⟨t, ht, x, rfl⟩).trans
    (by rw [le_div_iff₀ (sub_pos.mpr hc)]; linarith)

private lemma integral_exp_shifted (c r t : ℝ) :
    ∫ s in r..t, c * Real.exp (-c * (t - s)) = 1 - Real.exp (-c * (t - r)) := by
  have hd : ∀ s ∈ uIcc r t,
      HasDerivAt (fun τ ↦ Real.exp (-c * (t - τ))) (c * Real.exp (-c * (t - s))) s :=
    fun s _ ↦ by simpa [mul_comm] using (show HasDerivAt (fun τ ↦ -c * (t - τ)) c s by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul (-c)).exp
  simpa [sub_self, mul_zero, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable r t)

private lemma integral_exp_pos_mul (lam t : ℝ) (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (lam * s) = (Real.exp (lam * t) - 1) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (lam * τ) / lam) (Real.exp (lam * s)) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul lam).exp.div_const lam).congr_deriv (by simp [hlam])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)]
  simp [sub_div]

private lemma stronglyMeasurable_intervalIntegral_piecewise {d : ℕ}
    {h : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦
      h q.1.1 q.2 q.1.2)) :
    StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ r in (0 : ℝ)..p.1, h p.1 r p.2) := by
  have hm_pos : MeasurableSet {q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ | 0 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hm_neg : MeasurableSet {q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ 0} :=
    (measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hpos : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ r : ℝ, if 0 < r ∧ r ≤ p.1 then h p.1 r p.2 else 0) :=
    (hh.piecewise hm_pos (stronglyMeasurable_const : StronglyMeasurable
      (fun _ : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ (0 : ℝ)))).integral_prod_right'
  have hneg : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      -(∫ r : ℝ, if p.1 < r ∧ r ≤ 0 then h p.1 r p.2 else 0)) :=
    ((hh.piecewise hm_neg (stronglyMeasurable_const : StronglyMeasurable
      (fun _ : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ (0 : ℝ)))).integral_prod_right').neg
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ r in (0 : ℝ)..p.1, h p.1 r p.2) =
      (Ici 0 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))).piecewise
        (fun p ↦ ∫ r : ℝ, if 0 < r ∧ r ≤ p.1 then h p.1 r p.2 else 0)
        (fun p ↦ -(∫ r : ℝ, if p.1 < r ∧ r ≤ 0 then h p.1 r p.2 else 0)) := by
    ext p
    by_cases hp : 0 ≤ p.1
    · simp only [Set.piecewise, mem_prod, mem_Ici, mem_univ, and_true, hp, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hp, ← integral_indicator measurableSet_Ioc]
      congr 1 with r
      by_cases hr1 : 0 < r <;> by_cases hr2 : r ≤ p.1 <;> simp [mem_Ioc, hr1, hr2]
    · simp only [Set.piecewise, mem_prod, mem_Ici, mem_univ, and_true, hp, ↓reduceIte]
      rw [intervalIntegral.integral_of_ge (le_of_not_ge hp), ← integral_indicator measurableSet_Ioc]
      congr 2 with r
      by_cases hr1 : p.1 < r <;> by_cases hr2 : r ≤ 0 <;> simp [mem_Ioc, hr1, hr2]
  rw [heq]
  exact hpos.piecewise (measurableSet_Ici.prod MeasurableSet.univ) hneg

private lemma integral_mul_integral_triangle {a b M : ℝ} (hab : a ≤ b) {w φ : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hφ_m : Measurable φ) (hφ_b : ∀ r ∈ Ioc a b, |φ r| ≤ M) :
    ∫ s in a..b, w s * ∫ r in a..s, φ r = ∫ r in a..b, (∫ s in r..b, w s) * φ r := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  set μab : Measure ℝ := volume.restrict (Ioc a b)
  set ψ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then w p.1 * φ p.2 else 0
  have hw_ae : AEStronglyMeasurable w μab :=
    (hw.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hprod_ae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1 * φ p.2) (μab.prod μab) :=
    (hw_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hφ_m.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hψ_ae : AEStronglyMeasurable ψ (μab.prod μab) :=
    (hprod_ae.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (ae_of_all _ fun p ↦ by by_cases h : p.2 ≤ p.1 <;> simp [ψ, h])
  have hψ_int : Integrable ψ (μab.prod μab) := by
    refine (integrable_const (max B 0 * max M 0)).mono' hψ_ae ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ ?_
    simp only [ψ, Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul ((hB p.1 ⟨hp.1.1.le, hp.1.2⟩).trans (le_max_left _ _))
        ((hφ_b p.2 hp.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]; positivity
  have hL : ∫ p : ℝ × ℝ, ψ p ∂(μab.prod μab) = ∫ s in a..b, w s * ∫ r in a..s, φ r := by
    rw [integral_prod ψ hψ_int, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset : Ioc a b ∩ Iic s = Ioc a s := by rw [Ioc_inter_Iic, min_eq_right hs.2]
    change ∫ r in Ioc a b, (if r ≤ s then w s * φ r else 0) = _
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul, ← hset,
      ← setIntegral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by by_cases h : r ≤ s <;> simp [h]
  have hR : ∫ p : ℝ × ℝ, ψ p ∂(μab.prod μab) = ∫ r in a..b, (∫ s in r..b, w s) * φ r := by
    rw [integral_prod_symm ψ hψ_int, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hset : Ioc a b ∩ Ici r = Icc r b := Set.ext fun s ↦
      ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩⟩
    change ∫ s in Ioc a b, (if r ≤ s then w s * φ r else 0) = _
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hr.2]
    nth_rw 2 [← integral_Icc_eq_integral_Ioc]
    rw [← hset, ← setIntegral_indicator measurableSet_Ici]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by by_cases h : r ≤ s <;> simp [h]
  rw [← hL, hR]

end Helpers

/-! ### 2. Mild Log-Laplace Equation and Shifted Duhamel Operator -/

section MildEquation

/-- Finite-horizon mild solution of the critical binary-branching log-Laplace equation
$\partial_t u = \frac{1}{2}\Delta u - u^2$ on $[0, T] \times \mathbb{R}^d$ with initial datum
$\phi$. -/
def IsMildLogLaplaceSolOn {d : ℕ} (T : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
    (∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ x,
      u t x + ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
        sbmHeatSemigroup t ϕ x

/-- Definitional formula for `ProbabilityTheory.IsMildLogLaplaceSolOn`. -/
lemma isMildLogLaplaceSolOn_def {d : ℕ} (T : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMildLogLaplaceSolOn T ϕ u =
      (Measurable (Function.uncurry u) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
        (∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x,
          u t x + ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
            sbmHeatSemigroup t ϕ x) := rfl

/-- Characterization of `ProbabilityTheory.IsMildLogLaplaceSolOn`. -/
lemma isMildLogLaplaceSolOn_iff {d : ℕ} {T : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMildLogLaplaceSolOn T ϕ u ↔
      Measurable (Function.uncurry u) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
        (∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x,
          u t x + ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
            sbmHeatSemigroup t ϕ x := Iff.rfl

/-- Global mild solution of the critical binary-branching log-Laplace equation
$\partial_t u = \frac{1}{2}\Delta u - u^2$ on $[0, \infty) \times \mathbb{R}^d$ with initial
datum $\phi$. -/
def IsMildLogLaplaceSol {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable (Function.uncurry u) ∧ (∀ t ≥ 0, ∀ x, 0 ≤ u t x) ∧
    (∀ T ≥ 0, ∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
    ∀ t ≥ 0, ∀ x,
      u t x + ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
        sbmHeatSemigroup t ϕ x

/-- Definitional formula for `ProbabilityTheory.IsMildLogLaplaceSol`. -/
lemma isMildLogLaplaceSol_def {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMildLogLaplaceSol ϕ u =
      (Measurable (Function.uncurry u) ∧ (∀ t ≥ 0, ∀ x, 0 ≤ u t x) ∧
        (∀ T ≥ 0, ∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
        ∀ t ≥ 0, ∀ x,
          u t x + ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
            sbmHeatSemigroup t ϕ x) := rfl

/-- Characterization of `ProbabilityTheory.IsMildLogLaplaceSol`. -/
lemma isMildLogLaplaceSol_iff {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsMildLogLaplaceSol ϕ u ↔
      Measurable (Function.uncurry u) ∧ (∀ t ≥ 0, ∀ x, 0 ≤ u t x) ∧
        (∀ T ≥ 0, ∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
        ∀ t ≥ 0, ∀ x,
          u t x + ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
            sbmHeatSemigroup t ϕ x := Iff.rfl

/-- Restricting a global mild log-Laplace solution to a finite horizon $[0, T]$. -/
lemma IsMildLogLaplaceSol.on {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsMildLogLaplaceSol ϕ u) (T : ℝ) :
    IsMildLogLaplaceSolOn T ϕ u := by
  refine ⟨hu.1, fun t ht x ↦ hu.2.1 t ht.1 x, ?_, fun t ht x ↦ hu.2.2.2 t ht.1 x⟩
  rcases le_or_gt 0 T with hT | hT
  · exact hu.2.2.1 T hT
  · exact ⟨0, fun t ht ↦ False.elim (not_le_of_gt hT (ht.1.trans ht.2))⟩

/-- The $\alpha$-shifted Duhamel operator $\mathcal{T}_{\alpha, \phi}$ for the critical
log-Laplace equation $\partial_t u = \frac{1}{2}\Delta u - u^2$. -/
def logLaplaceShiftedDuhamel {d : ℕ} (α : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-α * t) * sbmHeatSemigroup t ϕ x +
    ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
      sbmHeatSemigroup (t - s) (fun y ↦ α * v s y - v s y ^ 2) x

/-- Function-level definitional formula for `ProbabilityTheory.logLaplaceShiftedDuhamel`. -/
lemma logLaplaceShiftedDuhamel_def {d : ℕ} (α : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    logLaplaceShiftedDuhamel α ϕ v t = fun x ↦
      Real.exp (-α * t) * sbmHeatSemigroup t ϕ x +
        ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
          sbmHeatSemigroup (t - s) (fun y ↦ α * v s y - v s y ^ 2) x := rfl

/-- Pointwise definitional formula for `ProbabilityTheory.logLaplaceShiftedDuhamel`. -/
lemma logLaplaceShiftedDuhamel_apply {d : ℕ} (α : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceShiftedDuhamel α ϕ v t x =
      Real.exp (-α * t) * sbmHeatSemigroup t ϕ x +
        ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
          sbmHeatSemigroup (t - s) (fun y ↦ α * v s y - v s y ^ 2) x := rfl

/-- At $t = 0$, `logLaplaceShiftedDuhamel` evaluates to $\phi(x)$. -/
@[simp, grind =]
lemma logLaplaceShiftedDuhamel_zero {d : ℕ} (α : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceShiftedDuhamel α ϕ v 0 x = ϕ x := by
  simp [logLaplaceShiftedDuhamel_apply]

private lemma logLaplaceShiftedDuhamel_sub_eq_defect {d : ℕ} {α T M K : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hu_m : Measurable (Function.uncurry u)) (hu_nn : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u t x)
    (hu_b : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ K) :
    let D : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      (u t x + ∫ r in (0 : ℝ)..t, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x) -
        sbmHeatSemigroup t ϕ x
    Measurable (Function.uncurry D) ∧
      (∀ t ∈ Icc 0 T, ∀ x, |D t x| ≤ max K 0 + max T 0 * max K 0 ^ 2 + max M 0) ∧
      ∀ t ∈ Icc 0 T, ∀ x, logLaplaceShiftedDuhamel α ϕ u t x - u t x =
        (∫ s in (0 : ℝ)..t, α * Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s) (D s) x) -
          D t x := by
  intro D
  have hϕ_abs : ∀ y, |ϕ y| ≤ max M 0 := fun y ↦
    (abs_of_nonneg (hϕ_nn y)).trans_le ((hϕ_b y).trans (le_max_left _ _))
  have hu_abs : ∀ s ∈ Icc 0 T, ∀ y, |u s y| ≤ max K 0 := fun s hs y ↦
    (abs_of_nonneg (hu_nn s hs y)).trans_le ((hu_b s hs y).trans (le_max_left _ _))
  have husq_m : Measurable (Function.uncurry fun r y ↦ u r y ^ 2) := hu_m.pow_const 2
  have husq_b : ∀ s ∈ Icc 0 T, ∀ y, |u s y ^ 2| ≤ max K 0 ^ 2 := fun s hs y ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_abs s hs y) 2
  have hI_sm : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ r in (0 : ℝ)..p.1, sbmHeatSemigroup (p.1 - r) (fun z ↦ u r z ^ 2) p.2) :=
    stronglyMeasurable_intervalIntegral_piecewise (h := fun t r x ↦
      sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x)
      (stronglyMeasurable_sbmHeatSemigroup_comp husq_m
        (measurable_fst.fst.sub measurable_snd) measurable_snd measurable_fst.snd)
  have hP_sm : StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      sbmHeatSemigroup p.1 ϕ p.2) :=
    stronglyMeasurable_sbmHeatSemigroup_comp (g := fun (_ : ℝ) y ↦ ϕ y)
      (σ := fun _ ↦ (0 : ℝ)) (hϕ_m.comp measurable_snd) measurable_fst
      (measurable_const (a := (0 : ℝ))) measurable_snd
  have hI_b : ∀ t ∈ Icc 0 T, ∀ x,
      |∫ r in (0 : ℝ)..t, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x| ≤
        max T 0 * max K 0 ^ 2 := fun t ht x ↦ by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := max K 0 ^ 2) (f := fun r ↦ sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x)
      fun r hr ↦ by
        rw [uIoc_of_le ht.1] at hr; rw [Real.norm_eq_abs]
        exact abs_sbmHeatSemigroup_le (f := fun z ↦ u r z ^ 2)
          (husq_b r ⟨hr.1.le, hr.2.trans ht.2⟩) _ x
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1, mul_comm (max K 0 ^ 2) t] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (ht.2.trans (le_max_left _ _)) (sq_nonneg _))
  refine ⟨(hu_m.add hI_sm.measurable).sub hP_sm.measurable, fun t ht x ↦ (abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hu_abs t ht x) (hI_b t ht x)))
      (abs_sbmHeatSemigroup_le hϕ_abs t x)), fun t ht x ↦ ?_⟩
  have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-α * (t - s))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hP_D_eq : ∀ s ∈ Icc 0 t, sbmHeatSemigroup (t - s) (D s) x =
      sbmHeatSemigroup (t - s) (u s) x +
        (∫ r in (0 : ℝ)..s, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x) -
        sbmHeatSemigroup t ϕ x := fun s hs ↦ by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hIs_m := hI_sm.measurable.comp (measurable_prodMk_left (x := s))
    have hPs_m := hP_sm.measurable.comp (measurable_prodMk_left (x := s))
    have hus_m := hu_m.comp (measurable_prodMk_left (x := s))
    have hDs : D s = fun y ↦ (u s y + ∫ r in (0 : ℝ)..s,
        sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) - sbmHeatSemigroup s ϕ y := rfl
    rw [hDs,
      sbmHeatSemigroup_sub_fun (f := fun y ↦ u s y + ∫ r in (0 : ℝ)..s,
        sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) (g := sbmHeatSemigroup s ϕ)
        (hus_m.add hIs_m)
        ⟨max K 0 + max T 0 * max K 0 ^ 2, fun y ↦ (abs_add_le _ _).trans
          (add_le_add (hu_abs s hsT y) (hI_b s hsT y))⟩
        hPs_m ⟨max M 0, abs_sbmHeatSemigroup_le hϕ_abs s⟩,
      sbmHeatSemigroup_add_fun (f := u s) (g := fun y ↦ ∫ r in (0 : ℝ)..s,
        sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) hus_m ⟨max K 0, hu_abs s hsT⟩ hIs_m
        ⟨max T 0 * max K 0 ^ 2, hI_b s hsT⟩,
      sbmHeatSemigroup_integral_sbmHeatSemigroup hs.1 (sub_nonneg.mpr hs.2) husq_m
        (fun r hr y ↦ husq_b r ⟨hr.1, hr.2.trans hsT.2⟩ y) x,
      sbmHeatSemigroup_semigroup (sub_nonneg.mpr hs.2) hs.1 hϕ_m ⟨max M 0, hϕ_abs⟩ x]
    simp_rw [show ∀ r : ℝ, t - s + (s - r) = t - r from fun _ ↦ by ring, sub_add_cancel t s]
  have h1_int : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) *
      sbmHeatSemigroup (t - s) (fun y ↦ α * u s y) x) volume 0 t :=
    (intervalIntegrable_sbmHeatSemigroup (hu_m.const_mul α) (fun s hs y ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu_abs s hs y) (abs_nonneg α))
      ht x).continuousOn_mul he_cont.continuousOn
  have h2_int : IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) *
      sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x) volume 0 t :=
    (intervalIntegrable_sbmHeatSemigroup husq_m husq_b ht x).continuousOn_mul he_cont.continuousOn
  have hi_tri : IntervalIntegrable (fun s ↦ α * Real.exp (-α * (t - s)) *
      ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x) volume 0 t :=
    ((continuous_const.mul he_cont).continuousOn.mul
      (intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_sbmHeatSemigroup husq_m husq_b ht x) left_mem_uIcc)).intervalIntegrable
  have hi_phi : IntervalIntegrable (fun s ↦ α * Real.exp (-α * (t - s)) *
      sbmHeatSemigroup t ϕ x) volume 0 t :=
    ((continuous_const.mul he_cont).mul continuous_const).intervalIntegrable 0 t
  have hcongr : ∫ s in (0 : ℝ)..t, α * Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s) (D s) x =
      ∫ s in (0 : ℝ)..t,
        ((Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s) (fun y ↦ α * u s y) x +
          α * Real.exp (-α * (t - s)) *
            ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x) -
          α * Real.exp (-α * (t - s)) * sbmHeatSemigroup t ϕ x) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; rw [hP_D_eq s hs, sbmHeatSemigroup_smul α (u s) (t - s) x]; ring
  have htri : ∫ s in (0 : ℝ)..t, α * Real.exp (-α * (t - s)) *
      ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x =
      (∫ r in (0 : ℝ)..t, sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x) -
        ∫ r in (0 : ℝ)..t, Real.exp (-α * (t - r)) *
          sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x := by
    rw [integral_mul_integral_triangle (w := fun s ↦ α * Real.exp (-α * (t - s)))
      (φ := fun r ↦ sbmHeatSemigroup (t - r) (fun z ↦ u r z ^ 2) x)
      ht.1 (continuous_const.mul he_cont).continuousOn
      (stronglyMeasurable_sbmHeatSemigroup_comp husq_m (measurable_const.sub measurable_id)
        measurable_id measurable_const).measurable
      (fun r hr ↦ abs_sbmHeatSemigroup_le (husq_b r ⟨hr.1.le, hr.2.trans ht.2⟩) _ x),
      ← intervalIntegral.integral_sub
        (intervalIntegrable_sbmHeatSemigroup husq_m husq_b ht x) h2_int]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.1] at hr; rw [integral_exp_shifted α r t]; ring
  have hphi : ∫ s in (0 : ℝ)..t, α * Real.exp (-α * (t - s)) * sbmHeatSemigroup t ϕ x =
      (1 - Real.exp (-α * t)) * sbmHeatSemigroup t ϕ x := by
    rw [intervalIntegral.integral_mul_const, integral_exp_shifted, sub_zero]
  have hrhs_diff : (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        sbmHeatSemigroup (t - s) (fun y ↦ α * u s y) x) -
      (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x) =
      ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        sbmHeatSemigroup (t - s) (fun y ↦ α * u s y - u s y ^ 2) x := by
    rw [← intervalIntegral.integral_sub h1_int h2_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [← mul_sub, sbmHeatSemigroup_sub_fun (f := fun y ↦ α * u s y) (g := fun y ↦ u s y ^ 2)
      ((hu_m.comp (measurable_prodMk_left (x := s))).const_mul α)
      ⟨|α| * max K 0, fun y ↦ by rw [abs_mul]; gcongr; exact hu_abs s hsT y⟩
      (husq_m.comp (measurable_prodMk_left (x := s))) ⟨max K 0 ^ 2, husq_b s hsT⟩ (t - s) x]
  rw [hcongr, intervalIntegral.integral_sub (h1_int.add hi_tri) hi_phi,
    intervalIntegral.integral_add h1_int hi_tri, htri, hphi, logLaplaceShiftedDuhamel_apply]
  dsimp only [D] at *; linarith [hrhs_diff]

/-- **Shifted Duhamel equivalence**: on $[0, T]$, a bounded measurable function $u \ge 0$ is a
mild log-Laplace solution iff it is a fixed point of `logLaplaceShiftedDuhamel α ϕ`. -/
theorem isMildLogLaplaceSolOn_iff_shiftedDuhamel {d : ℕ} {α T M : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 < α) (hT : 0 ≤ T)
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M) :
    IsMildLogLaplaceSolOn T ϕ u ↔
      Measurable (Function.uncurry u) ∧ (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u t x) ∧
      (∃ K, ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ K) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = logLaplaceShiftedDuhamel α ϕ u t x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hu_m, hu_nn, ⟨K, hu_b⟩, hu_eq⟩
    refine ⟨hu_m, hu_nn, ⟨K, hu_b⟩, fun t ht x ↦ ?_⟩
    have hdef := logLaplaceShiftedDuhamel_sub_eq_defect (α := α) hϕ_m hϕ_nn hϕ_b hu_m hu_nn hu_b
    have hD0 : ∀ s ∈ Icc 0 T, ∀ y, (u s y +
        ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) -
        sbmHeatSemigroup s ϕ y = 0 := fun s hs y ↦ sub_eq_zero.mpr (hu_eq s hs y)
    have hI0 : ∫ s in (0 : ℝ)..t, α * Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s)
        (fun y ↦ (u s y + ∫ r in (0 : ℝ)..s,
          sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) - sbmHeatSemigroup s ϕ y) x = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le ht.1] at hs
      have hsf : (fun y ↦ (u s y + ∫ r in (0 : ℝ)..s,
          sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) - sbmHeatSemigroup s ϕ y) =
          fun _ ↦ 0 := funext fun y ↦ hD0 s ⟨hs.1, hs.2.trans ht.2⟩ y
      rw [hsf, sbmHeatSemigroup_const, mul_zero]
    linarith [hdef.2.2 t ht x, hD0 t ht x, hI0]
  · rintro ⟨hu_m, hu_nn, ⟨K, hu_b⟩, hu_sh⟩
    refine ⟨hu_m, hu_nn, ⟨K, hu_b⟩, fun t ht x ↦ ?_⟩
    obtain ⟨_, hD_b, hdef⟩ :=
      logLaplaceShiftedDuhamel_sub_eq_defect (α := α) hϕ_m hϕ_nn hϕ_b hu_m hu_nn hu_b
    set D : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦
      (u s y + ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) y) -
        sbmHeatSemigroup s ϕ y
    have hres := exp_weighted_sup_le (φ := fun s y ↦ |D s y|)
      (M := max K 0 + max T 0 * max K 0 ^ 2 + max M 0)
      (lam := 2 * α) (c := 1 / 2) (A := 0) hT (by positivity) (by norm_num)
      (fun _ _ _ ↦ abs_nonneg _) hD_b fun Dsup hDsup_nn hDsup_bd s hs y ↦ by
        have hDeq : D s y = ∫ r in (0 : ℝ)..s, α * Real.exp (-α * (s - r)) *
            sbmHeatSemigroup (s - r) (D r) y := by linarith [hdef s hs y, hu_sh s hs y]
        have hi_rhs : IntervalIntegrable (fun r ↦ α * Dsup * Real.exp (2 * α * r)) volume 0 s :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 s
        have hnorm : |D s y| ≤ ∫ r in (0 : ℝ)..s, α * Dsup * Real.exp (2 * α * r) := by
          rw [hDeq, ← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr ↦ ?_)
            hi_rhs
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
          calc α * Real.exp (-α * (s - r)) * |sbmHeatSemigroup (s - r) (D r) y|
              ≤ α * 1 * (Dsup * Real.exp (2 * α * r)) := mul_le_mul
                (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hr.2])) hα.le)
                (abs_sbmHeatSemigroup_le (hDsup_bd r ⟨hr.1.le, hr.2.trans hs.2⟩) (s - r) y)
                (abs_nonneg _) (mul_nonneg hα.le zero_le_one)
            _ = α * Dsup * Real.exp (2 * α * r) := by ring
        have heval : ∫ r in (0 : ℝ)..s, α * Dsup * Real.exp (2 * α * r) =
            (1 / 2) * Dsup * (Real.exp (2 * α * s) - 1) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_pos_mul (2 * α) s (by positivity)]
          field_simp [hα.ne']
        have hc : Real.exp (-(2 * α) * s) * Real.exp (2 * α * s) = 1 := by rw [← Real.exp_add]; simp
        have hle1 : |D s y| ≤ (1 / 2) * Dsup * Real.exp (2 * α * s) := by
          linarith [hnorm, heval, show (0 : ℝ) ≤ (1 / 2) * Dsup by positivity]
        refine (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le).trans_eq ?_
        rw [show Real.exp (-(2 * α) * s) * ((1 / 2) * Dsup * Real.exp (2 * α * s)) =
          (1 / 2) * Dsup * (Real.exp (-(2 * α) * s) * Real.exp (2 * α * s)) by ring,
          hc, mul_one, zero_add]
    have hDz : |D t x| ≤ 0 := by
      have h0 := hres t ht x; rw [zero_div] at h0
      exact nonpos_of_mul_nonpos_right h0 (Real.exp_pos _)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hDz)

end MildEquation

/-! ### 3. Global Well-Posedness, Comparison, Stability, and Exact Bounds -/

section WellPosedness

/-- Uniqueness of finite-horizon mild log-Laplace solutions on $[0, T]$. -/
theorem eq_of_isMildLogLaplaceSolOn {d : ℕ} {T : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : IsMildLogLaplaceSolOn T ϕ u₁) (hu₂ : IsMildLogLaplaceSolOn T ϕ u₂) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u₁ t x = u₂ t x := by
  intro t₀ ht₀ x₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  obtain ⟨K₁, hK₁⟩ := hu₁.2.2.1; obtain ⟨K₂, hK₂⟩ := hu₂.2.2.1
  set K : ℝ := max (max K₁ K₂) 0
  have hK : 0 ≤ K := le_max_right _ _
  have hu_b : ∀ s ∈ Icc 0 T, ∀ y, |u₁ s y| ≤ K ∧ |u₂ s y| ≤ K := fun s hs y ↦
    ⟨(abs_of_nonneg (hu₁.2.1 s hs y)).trans_le ((hK₁ s hs y).trans
      ((le_max_left _ _).trans (le_max_left _ _))),
     (abs_of_nonneg (hu₂.2.1 s hs y)).trans_le ((hK₂ s hs y).trans
      ((le_max_right _ _).trans (le_max_left _ _)))⟩
  set lam : ℝ := 2 * K + 1
  have hres := exp_weighted_sup_le (φ := fun t x ↦ |u₁ t x - u₂ t x|) (M := 2 * K)
    (lam := lam) (c := (2 * K) / lam) (A := 0) hT (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (fun _ _ _ ↦ abs_nonneg _)
    (fun t ht x ↦ ((abs_sub _ _).trans (add_le_add (hu_b t ht x).1 (hu_b t ht x).2)).trans_eq
      (by ring))
    fun D hD_nn hD_bd t ht x ↦ by
      have husq_m : ∀ (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
          Measurable (Function.uncurry u) → Measurable (Function.uncurry fun r y ↦ u r y ^ 2) :=
        fun _ hm ↦ hm.pow_const 2
      have husq_b : ∀ s ∈ Icc 0 T, ∀ y, |u₁ s y ^ 2| ≤ K ^ 2 ∧ |u₂ s y ^ 2| ≤ K ^ 2 :=
        fun s hs y ↦ ⟨by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_b s hs y).1 2,
          by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_b s hs y).2 2⟩
      have hi₁ := intervalIntegrable_sbmHeatSemigroup (husq_m u₁ hu₁.1)
        (fun s hs y ↦ (husq_b s hs y).1) ht x
      have hi₂ := intervalIntegrable_sbmHeatSemigroup (husq_m u₂ hu₂.1)
        (fun s hs y ↦ (husq_b s hs y).2) ht x
      have hdiff : u₁ t x - u₂ t x = -(∫ s in (0 : ℝ)..t,
          sbmHeatSemigroup (t - s) (fun y ↦ u₁ s y ^ 2) x -
            sbmHeatSemigroup (t - s) (fun y ↦ u₂ s y ^ 2) x) := by
        rw [intervalIntegral.integral_sub hi₁ hi₂]; linarith [hu₁.2.2.2 t ht x, hu₂.2.2.2 t ht x]
      have hi_rhs : IntervalIntegrable (fun s ↦ 2 * K * D * Real.exp (lam * s)) volume 0 t :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 t
      have hnorm : |u₁ t x - u₂ t x| ≤ ∫ s in (0 : ℝ)..t, 2 * K * D * Real.exp (lam * s) := by
        rw [hdiff, abs_neg, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs ↦ ?_) hi_rhs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [Real.norm_eq_abs]
        refine (abs_sbmHeatSemigroup_sub_le (f := fun y ↦ u₁ s y ^ 2) (g := fun y ↦ u₂ s y ^ 2)
          ((husq_m u₁ hu₁.1).comp (measurable_prodMk_left (x := s)))
          (fun y ↦ (husq_b s hsT y).1) ((husq_m u₂ hu₂.1).comp (measurable_prodMk_left (x := s)))
          (fun y ↦ (husq_b s hsT y).2) (t - s) x).trans ?_
        have hdiff_m : Measurable (fun y ↦ |u₁ s y ^ 2 - u₂ s y ^ 2|) :=
          continuous_abs.measurable.comp
            (((husq_m u₁ hu₁.1).comp (measurable_prodMk_left (x := s))).sub
              ((husq_m u₂ hu₂.1).comp (measurable_prodMk_left (x := s))))
        have hdiff_b : ∀ y, |u₁ s y ^ 2 - u₂ s y ^ 2| ≤ 2 * K * D * Real.exp (lam * s) := fun y ↦ by
          rw [show u₁ s y ^ 2 - u₂ s y ^ 2 = (u₁ s y + u₂ s y) * (u₁ s y - u₂ s y) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (hu₁.2.1 s hsT y) (hu₂.2.1 s hsT y))]
          calc (u₁ s y + u₂ s y) * |u₁ s y - u₂ s y|
              ≤ 2 * K * (D * Real.exp (lam * s)) := mul_le_mul
                (by linarith [hu_b s hsT y, abs_of_nonneg (hu₁.2.1 s hsT y),
                  abs_of_nonneg (hu₂.2.1 s hsT y)]) (hD_bd s hsT y) (abs_nonneg _) (by positivity)
            _ = 2 * K * D * Real.exp (lam * s) := by ring
        exact (sbmHeatSemigroup_mono hdiff_m
          ⟨2 * K * D * Real.exp (lam * s), fun y ↦ by rw [abs_abs]; exact hdiff_b y⟩
          measurable_const
          ⟨2 * K * D * Real.exp (lam * s), fun _ ↦ (abs_of_nonneg (by positivity)).le⟩
          hdiff_b (t - s) x).trans_eq (sbmHeatSemigroup_const _ (t - s) x)
      have heval : ∫ s in (0 : ℝ)..t, 2 * K * D * Real.exp (lam * s) =
          (2 * K / lam) * D * (Real.exp (lam * t) - 1) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_pos_mul lam t (by positivity)]; ring
      have hc : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by rw [← Real.exp_add]; simp
      have hle1 : |u₁ t x - u₂ t x| ≤ (2 * K / lam) * D * Real.exp (lam * t) := by
        have h0 : 0 ≤ (2 * K / lam) * D := by positivity
        linarith [hnorm, heval]
      refine (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le).trans_eq ?_
      rw [show Real.exp (-lam * t) * ((2 * K / lam) * D * Real.exp (lam * t)) =
        (2 * K / lam) * D * (Real.exp (-lam * t) * Real.exp (lam * t)) by ring, hc, mul_one,
        zero_add]
  have h0 := hres t₀ ht₀ x₀; rw [zero_div] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h0 (Real.exp_pos _)))

private def picardSeq {d : ℕ} (T α : ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, _, _ => 0
  | n + 1, t, x => if t ∈ Icc 0 T then logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ n) t x else 0

private lemma picardSeq_prop {d : ℕ} {T α M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hT : 0 ≤ T) (hα : 0 < α) (h2M : 2 * M ≤ α)
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M) :
    (∀ n : ℕ, Measurable (Function.uncurry (picardSeq T α ϕ n)) ∧
      ∀ t x, 0 ≤ picardSeq T α ϕ n t x ∧ picardSeq T α ϕ n t x ≤ M) ∧
    (∀ n t x, picardSeq T α ϕ n t x ≤ picardSeq T α ϕ (n + 1) t x) := by
  have hM : 0 ≤ M := (hϕ_nn 0).trans (hϕ_b 0)
  have hϕ_abs : ∀ y, |ϕ y| ≤ M := fun y ↦ (abs_of_nonneg (hϕ_nn y)).trans_le (hϕ_b y)
  have hq : ∀ z : ℝ, 0 ≤ z → z ≤ M → 0 ≤ α * z - z ^ 2 ∧ α * z - z ^ 2 ≤ α * M - M ^ 2 :=
    fun z hz0 hzM ↦ ⟨by nlinarith, by
      have : (α * M - M ^ 2) - (α * z - z ^ 2) = (α - (M + z)) * (M - z) := by ring
      linarith [mul_nonneg (by linarith : 0 ≤ α - (M + z)) (by linarith : 0 ≤ M - z)]⟩
  have hprop : ∀ n : ℕ, Measurable (Function.uncurry (picardSeq T α ϕ n)) ∧
      ∀ t x, 0 ≤ picardSeq T α ϕ n t x ∧ picardSeq T α ϕ n t x ≤ M := fun n ↦ by
    induction n with
    | zero => exact ⟨measurable_const, fun _ _ ↦ ⟨le_rfl, hM⟩⟩
    | succ n ih =>
      have hg_m : Measurable (Function.uncurry fun s y ↦
          α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) :=
        (ih.1.const_mul α).sub (ih.1.pow_const 2)
      have hI_sm := stronglyMeasurable_intervalIntegral_piecewise
        (h := fun t s x ↦ Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s)
          (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) x)
        (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.fst.sub continuous_snd))).stronglyMeasurable).mul
          (stronglyMeasurable_sbmHeatSemigroup_comp hg_m
            (measurable_fst.fst.sub measurable_snd) measurable_snd measurable_fst.snd))
      have hPhi_m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ n) p.1 p.2) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).mul
          (stronglyMeasurable_sbmHeatSemigroup_comp (g := fun (_ : ℝ) y ↦ ϕ y)
            (σ := fun _ ↦ (0 : ℝ)) (hϕ_m.comp measurable_snd) measurable_fst
            (measurable_const (a := (0 : ℝ))) measurable_snd).measurable).add
          hI_sm.measurable
      have hm_eq : Function.uncurry (picardSeq T α ϕ (n + 1)) =
          (Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))).piecewise
            (fun p ↦ logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ n) p.1 p.2) (fun _ ↦ 0) := by
        ext ⟨t, x⟩
        by_cases ht : t ∈ Icc 0 T
        · simp only [Function.uncurry_apply_pair, picardSeq, Set.piecewise, Set.mem_prod,
            Set.mem_univ, and_true, ht, ↓reduceIte]
        · simp only [Function.uncurry_apply_pair, picardSeq, Set.piecewise, Set.mem_prod,
            Set.mem_univ, and_true, ht, ↓reduceIte]
      refine ⟨hm_eq ▸ hPhi_m.piecewise (measurableSet_Icc.prod MeasurableSet.univ) measurable_const,
        fun t x ↦ ?_⟩
      change (if t ∈ Icc 0 T then logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ n) t x else 0) ∈
        Icc 0 M
      by_cases ht : t ∈ Icc 0 T
      · simp only [ht, ↓reduceIte, mem_Icc, logLaplaceShiftedDuhamel_apply]
        have hg_abs : ∀ s ∈ Icc 0 T, ∀ y,
            |α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2| ≤ α * M - M ^ 2 :=
          fun s _ y ↦ by
            rw [abs_of_nonneg (hq _ (ih.2 s y).1 (ih.2 s y).2).1]
            exact (hq _ (ih.2 s y).1 (ih.2 s y).2).2
        have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s)
            (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) x :=
          intervalIntegral.integral_nonneg ht.1 fun s _ ↦ mul_nonneg (Real.exp_pos _).le
            (sbmHeatSemigroup_nonneg (fun y ↦ (hq _ (ih.2 s y).1 (ih.2 s y).2).1) _ _)
        have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-α * (t - s))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        have hi_ub : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * sbmHeatSemigroup (t - s)
            (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) x ≤
            (α * M - M ^ 2) * ((1 - Real.exp (-α * t)) / α) := by
          refine (intervalIntegral.integral_mono_on ht.1
            ((intervalIntegrable_sbmHeatSemigroup hg_m hg_abs ht x).continuousOn_mul
              he_cont.continuousOn)
            ((he_cont.mul continuous_const).intervalIntegrable 0 t) fun s hs ↦
              mul_le_mul_of_nonneg_left (by
                have hP := sbmHeatSemigroup_mono (hg_m.comp (measurable_prodMk_left (x := s)))
                  ⟨α * M - M ^ 2, hg_abs s ⟨hs.1, hs.2.trans ht.2⟩⟩ measurable_const
                  ⟨|α * M - M ^ 2|, fun _ ↦ le_rfl⟩ (fun y ↦ (hq _ (ih.2 s y).1 (ih.2 s y).2).2)
                  (t - s) x
                rwa [sbmHeatSemigroup_const] at hP) (Real.exp_pos _).le).trans_eq ?_
          have h0 : (∫ s in (0 : ℝ)..t, ((fun s : ℝ ↦ Real.exp (-α * (t - s))) *
              (fun _ : ℝ ↦ α * M - M ^ 2)) s) =
              (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s))) * (α * M - M ^ 2) :=
            intervalIntegral.integral_mul_const _ _
          have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) =
              α⁻¹ * (1 - Real.exp (-α * t)) := by
            have hsc := congrArg (α⁻¹ * ·) (integral_exp_shifted α 0 t)
            rw [← intervalIntegral.integral_const_mul] at hsc; simp only [sub_zero] at hsc
            refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans hsc
            field_simp [hα.ne']
          rw [h0, h1]; ring
        have hP_phi_le : sbmHeatSemigroup t ϕ x ≤ M := by
          have h := sbmHeatSemigroup_mono hϕ_m ⟨M, hϕ_abs⟩ measurable_const
            ⟨M, fun _ ↦ by rw [abs_of_nonneg hM]⟩ hϕ_b t x
          rwa [sbmHeatSemigroup_const] at h
        have h_exp_le : Real.exp (-α * t) * M + (α * M - M ^ 2) * ((1 - Real.exp (-α * t)) / α) =
            M - M ^ 2 * ((1 - Real.exp (-α * t)) / α) := by field_simp [hα.ne']; ring
        have h1m : 0 ≤ 1 - Real.exp (-α * t) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
        refine ⟨add_nonneg (mul_nonneg (Real.exp_pos _).le (sbmHeatSemigroup_nonneg hϕ_nn t x))
          hnn_int, ?_⟩
        have hub := add_le_add
          (mul_le_mul_of_nonneg_left hP_phi_le (Real.exp_pos (-α * t)).le) hi_ub
        rw [h_exp_le] at hub
        exact hub.trans (sub_le_self M (mul_nonneg (sq_nonneg M) (div_nonneg h1m hα.le)))
      · simp only [ht, ↓reduceIte, mem_Icc]
        exact ⟨le_rfl, hM⟩
  refine ⟨hprop, fun n ↦ ?_⟩
  induction n with
  | zero => exact fun t x ↦ (hprop 1).2 t x |>.1
  | succ n ih =>
    intro t x
    change (if t ∈ Icc 0 T then logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ n) t x else 0) ≤
      if t ∈ Icc 0 T then logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ (n + 1)) t x else 0
    by_cases ht : t ∈ Icc 0 T
    · simp only [ht, ↓reduceIte, logLaplaceShiftedDuhamel_apply]
      have hint : ∀ k : ℕ, IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) *
          sbmHeatSemigroup (t - s)
            (fun y ↦ α * picardSeq T α ϕ k s y - picardSeq T α ϕ k s y ^ 2) x) volume 0 t :=
        fun k ↦ (intervalIntegrable_sbmHeatSemigroup
          (((hprop k).1.const_mul α).sub ((hprop k).1.pow_const 2))
          (fun s _ y ↦ by
            rw [abs_of_nonneg (hq _ ((hprop k).2 s y).1 ((hprop k).2 s y).2).1]
            exact (hq _ ((hprop k).2 s y).1 ((hprop k).2 s y).2).2)
          ht x).continuousOn_mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      refine add_le_add le_rfl (intervalIntegral.integral_mono_on ht.1 (hint n) (hint (n + 1))
        fun s _ ↦ mul_le_mul_of_nonneg_left (sbmHeatSemigroup_mono
          (f := fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2)
          (g := fun y ↦ α * picardSeq T α ϕ (n + 1) s y - picardSeq T α ϕ (n + 1) s y ^ 2)
          ((((hprop n).1.comp (measurable_prodMk_left (x := s))).const_mul α).sub
            (((hprop n).1.comp (measurable_prodMk_left (x := s))).pow_const 2))
          ⟨α * M - M ^ 2, fun y ↦ by
            rw [abs_of_nonneg (hq _ ((hprop n).2 s y).1 ((hprop n).2 s y).2).1]
            exact (hq _ ((hprop n).2 s y).1 ((hprop n).2 s y).2).2⟩
          ((((hprop (n + 1)).1.comp (measurable_prodMk_left (x := s))).const_mul α).sub
            (((hprop (n + 1)).1.comp (measurable_prodMk_left (x := s))).pow_const 2))
          ⟨α * M - M ^ 2, fun y ↦ by
            rw [abs_of_nonneg (hq _ ((hprop (n + 1)).2 s y).1 ((hprop (n + 1)).2 s y).2).1]
            exact (hq _ ((hprop (n + 1)).2 s y).1 ((hprop (n + 1)).2 s y).2).2⟩
          (fun y ↦ by
            have hdif : (α * picardSeq T α ϕ (n + 1) s y - picardSeq T α ϕ (n + 1) s y ^ 2) -
                (α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) =
                (α - (picardSeq T α ϕ n s y + picardSeq T α ϕ (n + 1) s y)) *
                  (picardSeq T α ϕ (n + 1) s y - picardSeq T α ϕ n s y) := by ring
            linarith [mul_nonneg (by linarith [((hprop n).2 s y).2, ((hprop (n + 1)).2 s y).2] :
              0 ≤ α - (picardSeq T α ϕ n s y + picardSeq T α ϕ (n + 1) s y))
              (sub_nonneg.mpr (ih s y))]) (t - s) x) (Real.exp_pos _).le)
    · simp only [ht, ↓reduceIte, le_rfl]

private lemma exists_slab_mildLogLaplaceSol_of_alpha {d : ℕ} {T α M : ℝ}
    (hT : 0 ≤ T) (hα : 0 < α) (h2M : 2 * M ≤ α)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M) :
    IsMildLogLaplaceSolOn T ϕ (fun t x ↦ ⨆ n : ℕ, picardSeq T α ϕ n t x) ∧
      ∀ t ∈ Icc 0 T, ∀ x, (⨆ n : ℕ, picardSeq T α ϕ n t x) ≤ M := by
  have hM : 0 ≤ M := (hϕ_nn 0).trans (hϕ_b 0)
  obtain ⟨hprop, hmono⟩ := picardSeq_prop hT hα h2M hϕ_m hϕ_nn hϕ_b
  set u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ⨆ n : ℕ, picardSeq T α ϕ n t x
  have hbd : ∀ t x, BddAbove (range fun n ↦ picardSeq T α ϕ n t x) := fun t x ↦
    ⟨M, by rintro _ ⟨n, rfl⟩; exact ((hprop n).2 t x).2⟩
  have htend : ∀ t x, Tendsto (fun n ↦ picardSeq T α ϕ n t x) atTop (𝓝 (u t x)) := fun t x ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ hmono n t x) (hbd t x)
  have hu_m : Measurable (Function.uncurry u) :=
    (stronglyMeasurable_of_tendsto atTop (fun n ↦ (hprop n).1.stronglyMeasurable)
      (tendsto_pi_nhds.mpr fun p ↦ htend p.1 p.2)).measurable
  have hu_mem : ∀ t x, 0 ≤ u t x ∧ u t x ≤ M := fun t x ↦
    ⟨le_ciSup_of_le (hbd t x) 0 le_rfl, ciSup_le fun n ↦ ((hprop n).2 t x).2⟩
  set B : ℝ := α * M - M ^ 2
  have hq : ∀ z : ℝ, 0 ≤ z → z ≤ M → 0 ≤ α * z - z ^ 2 ∧ α * z - z ^ 2 ≤ B := fun z hz0 hzM ↦
    ⟨by nlinarith, by
      have : B - (α * z - z ^ 2) = (α - (M + z)) * (M - z) := by ring
      linarith [mul_nonneg (by linarith : 0 ≤ α - (M + z)) (by linarith : 0 ≤ M - z)]⟩
  have hB : 0 ≤ B := (hq M hM le_rfl).1
  have hu_shift : ∀ t ∈ Icc 0 T, ∀ x, u t x = logLaplaceShiftedDuhamel α ϕ u t x := by
    intro t ht x
    have hinner : ∀ s ∈ Icc 0 t, Tendsto (fun n ↦ sbmHeatSemigroup (t - s)
        (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) x)
        atTop (𝓝 (sbmHeatSemigroup (t - s) (fun y ↦ α * u s y - u s y ^ 2) x)) := fun s _ ↦ by
      simp_rw [sbmHeatSemigroup_apply, TauCeti.heatCauchyPotential_def, smul_eq_mul]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ TauCeti.heatKernel 1 y * B)
        (fun n ↦ ?_) ((TauCeti.integrable_heatKernel one_pos).mul_const B)
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos y).le,
            abs_of_nonneg (hq _ ((hprop n).2 s _).1 ((hprop n).2 s _).2).1]
          exact mul_le_mul_of_nonneg_left (hq _ ((hprop n).2 s _).1 ((hprop n).2 s _).2).2
            (TauCeti.heatKernel_pos one_pos y).le)
        (ae_of_all _ fun y ↦ (((htend s _).const_mul α).sub ((htend s _).pow 2)).const_mul _)
      have hfn_m : Measurable (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) :=
        ((hprop n).1.comp (measurable_prodMk_left (x := s))).const_mul α |>.sub
          (((hprop n).1.comp (measurable_prodMk_left (x := s))).pow_const 2)
      by_cases hst : √((t - s) / 2) = 0
      · simpa [hst] using ((TauCeti.integrable_heatKernel
          (E := EuclideanSpace ℝ (Fin d)) one_pos).mul_const _).aestronglyMeasurable
      · have hmap : QuasiMeasurePreserving
            (fun y : EuclideanSpace ℝ (Fin d) ↦ x - √((t - s) / 2) • y) volume volume :=
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x).comp
            (Measure.quasiMeasurePreserving_smul volume hst)
        exact (((TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 0)
          1).continuous.aestronglyMeasurable).mul
          (hfn_m.aestronglyMeasurable.comp_quasiMeasurePreserving hmap))
    have houter : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * sbmHeatSemigroup
        (t - s) (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) x)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
          sbmHeatSemigroup (t - s) (fun y ↦ α * u s y - u s y ^ 2) x)) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
            (abs_sbmHeatSemigroup_le (fun y ↦ by
              rw [abs_of_nonneg (hq _ ((hprop n).2 s y).1 ((hprop n).2 s y).2).1]
              exact (hq _ ((hprop n).2 s y).1 ((hprop n).2 s y).2).2) (t - s) x)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hinner s ⟨hs.1.le, hs.2⟩).const_mul _)
      have hgn_m : Measurable (Function.uncurry fun s y ↦
          α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) :=
        ((hprop n).1.const_mul α).sub ((hprop n).1.pow_const 2)
      change AEStronglyMeasurable (fun s ↦ Real.exp (-α * (t - s)) *
        sbmHeatSemigroup (t - s) (fun y ↦ α * picardSeq T α ϕ n s y - picardSeq T α ϕ n s y ^ 2) x)
        (volume.restrict (Ioc 0 t))
      exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
        ((stronglyMeasurable_sbmHeatSemigroup_comp hgn_m
          ((measurable_const (a := t)).sub measurable_id)
          measurable_id (measurable_const (a := x))).aestronglyMeasurable)
    exact tendsto_nhds_unique ((htend t x).comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds.add houter).congr fun n ↦ by
        change logLaplaceShiftedDuhamel α ϕ (picardSeq T α ϕ n) t x = picardSeq T α ϕ (n + 1) t x
        simp [picardSeq, ht.1, ht.2])
  exact ⟨(isMildLogLaplaceSolOn_iff_shiftedDuhamel hα hT hϕ_m hϕ_nn hϕ_b).mpr
    ⟨hu_m, fun t _ x ↦ (hu_mem t x).1, ⟨M, fun t _ x ↦ (hu_mem t x).2⟩, hu_shift⟩,
    fun t _ x ↦ (hu_mem t x).2⟩

/-- Comparison principle for finite-horizon mild log-Laplace solutions. -/
theorem le_of_isMildLogLaplaceSolOn_le {d : ℕ} {T M : ℝ}
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin d) → ℝ} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 ≤ T) (hϕ₁_m : Measurable ϕ₁) (hϕ₁_nn : ∀ x, 0 ≤ ϕ₁ x) (hϕ₁_b : ∀ x, ϕ₁ x ≤ M)
    (hϕ₂_m : Measurable ϕ₂) (hϕ₂_nn : ∀ x, 0 ≤ ϕ₂ x) (hϕ₂_b : ∀ x, ϕ₂ x ≤ M)
    (hle : ∀ x, ϕ₁ x ≤ ϕ₂ x)
    (hu₁ : IsMildLogLaplaceSolOn T ϕ₁ u₁) (hu₂ : IsMildLogLaplaceSolOn T ϕ₂ u₂) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u₁ t x ≤ u₂ t x := by
  obtain ⟨K₂, hK₂⟩ := hu₂.2.2.1
  set K : ℝ := max M K₂
  set α : ℝ := max (2 * K) 1
  have hα : 0 < α := by positivity
  have h2M : 2 * M ≤ α := (mul_le_mul_of_nonneg_left (le_max_left M K₂) zero_le_two).trans
    (le_max_left _ _)
  have h2K : 2 * K ≤ α := le_max_left _ _
  have hu₂_sh := (isMildLogLaplaceSolOn_iff_shiftedDuhamel hα hT hϕ₂_m hϕ₂_nn hϕ₂_b).mp hu₂
  obtain ⟨hprop, _⟩ := picardSeq_prop (T := T) hT hα h2M hϕ₁_m hϕ₁_nn hϕ₁_b
  have hseq_le : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x, picardSeq T α ϕ₁ n t x ≤ u₂ t x := fun n ↦ by
    induction n with
    | zero => exact fun t ht x ↦ hu₂.2.1 t ht x
    | succ n ih =>
      intro t ht x
      change (if t ∈ Icc 0 T then logLaplaceShiftedDuhamel α ϕ₁ (picardSeq T α ϕ₁ n) t x else 0) ≤
        u₂ t x
      simp only [ht, ↓reduceIte]
      rw [hu₂_sh.2.2.2 t ht x, logLaplaceShiftedDuhamel_apply, logLaplaceShiftedDuhamel_apply]
      have hϕ₁_abs : ∀ y, |ϕ₁ y| ≤ max M 0 := fun y ↦
        (abs_of_nonneg (hϕ₁_nn y)).trans_le ((hϕ₁_b y).trans (le_max_left _ _))
      have hϕ₂_abs : ∀ y, |ϕ₂ y| ≤ max M 0 := fun y ↦
        (abs_of_nonneg (hϕ₂_nn y)).trans_le ((hϕ₂_b y).trans (le_max_left _ _))
      have hinit := mul_le_mul_of_nonneg_left (sbmHeatSemigroup_mono hϕ₁_m ⟨max M 0, hϕ₁_abs⟩
        hϕ₂_m ⟨max M 0, hϕ₂_abs⟩ hle t x) (Real.exp_pos (-α * t)).le
      have hquad : ∀ s ∈ Icc 0 T, ∀ y,
          α * picardSeq T α ϕ₁ n s y - picardSeq T α ϕ₁ n s y ^ 2 ≤ α * u₂ s y - u₂ s y ^ 2 :=
        fun s hs y ↦ by
          have : (α * u₂ s y - u₂ s y ^ 2) - (α * picardSeq T α ϕ₁ n s y -
              picardSeq T α ϕ₁ n s y ^ 2) =
              (α - (picardSeq T α ϕ₁ n s y + u₂ s y)) * (u₂ s y - picardSeq T α ϕ₁ n s y) := by
            ring
          have h1 : 0 ≤ α - (picardSeq T α ϕ₁ n s y + u₂ s y) := by
            linarith [((hprop n).2 s y).2, hK₂ s hs y, le_max_left M K₂, le_max_right M K₂]
          linarith [mul_nonneg h1 (sub_nonneg.mpr (ih s hs y))]
      have hb : ∀ (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ s ∈ Icc 0 T, ∀ y, 0 ≤ u s y) → (∀ s ∈ Icc 0 T, ∀ y, u s y ≤ K) →
          ∀ s ∈ Icc 0 T, ∀ y, |α * u s y - u s y ^ 2| ≤ α * K + K ^ 2 := fun u hnn hbu s hs y ↦ by
        have h1 : |u s y| ≤ K := (abs_of_nonneg (hnn s hs y)).trans_le (hbu s hs y)
        exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos hα]; gcongr)
          (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2))
      have he_cont : Continuous (fun s : ℝ ↦ Real.exp (-α * (t - s))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      have hi₁ := (intervalIntegrable_sbmHeatSemigroup (((hprop n).1.const_mul α).sub
        ((hprop n).1.pow_const 2)) (hb _ (fun s _ y ↦ ((hprop n).2 s y).1)
        (fun s _ y ↦ ((hprop n).2 s y).2.trans (le_max_left M K₂))) ht x).continuousOn_mul
        he_cont.continuousOn
      have hi₂ := (intervalIntegrable_sbmHeatSemigroup ((hu₂.1.const_mul α).sub
        (hu₂.1.pow_const 2)) (hb _ hu₂.2.1 (fun s hs y ↦ (hK₂ s hs y).trans (le_max_right M K₂)))
        ht x).continuousOn_mul he_cont.continuousOn
      refine add_le_add hinit (intervalIntegral.integral_mono_on ht.1 hi₁ hi₂ fun s hs ↦ ?_)
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact mul_le_mul_of_nonneg_left (sbmHeatSemigroup_mono
        (((hprop n).1.comp (measurable_prodMk_left (x := s))).const_mul α |>.sub
          (((hprop n).1.comp (measurable_prodMk_left (x := s))).pow_const 2))
        ⟨α * K + K ^ 2, hb _ (fun s _ y ↦ ((hprop n).2 s y).1)
          (fun s _ y ↦ ((hprop n).2 s y).2.trans (le_max_left M K₂)) s hsT⟩
        ((hu₂.1.comp (measurable_prodMk_left (x := s))).const_mul α |>.sub
          ((hu₂.1.comp (measurable_prodMk_left (x := s))).pow_const 2))
        ⟨α * K + K ^ 2, hb _ hu₂.2.1 (fun s hs y ↦ (hK₂ s hs y).trans (le_max_right M K₂)) s hsT⟩
        (hquad s hsT) (t - s) x) (Real.exp_pos _).le
  have hsol := (exists_slab_mildLogLaplaceSol_of_alpha hT hα h2M hϕ₁_m hϕ₁_nn hϕ₁_b).1
  intro t ht x
  rw [eq_of_isMildLogLaplaceSolOn hu₁ hsol t ht x]
  exact ciSup_le fun n ↦ hseq_le n t ht x

/-- Global existence of a mild log-Laplace solution on $[0, \infty) \times \mathbb{R}^d$ for any
bounded nonnegative measurable initial datum $\phi$, vanishing for $t < 0$. -/
theorem exists_mildLogLaplaceSol {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_ex : ∃ M, ∀ x, ϕ x ≤ M) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsMildLogLaplaceSol ϕ u ∧ ∀ t < 0, ∀ x, u t x = 0 := by
  obtain ⟨M, hϕ_b⟩ := hϕ_ex
  have hM : 0 ≤ M := (hϕ_nn 0).trans (hϕ_b 0)
  set α : ℝ := max (2 * M) 1
  let W : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun N t x ↦
    ⨆ n : ℕ, picardSeq (N : ℝ) α ϕ n t x
  have hW_sol : ∀ N : ℕ, IsMildLogLaplaceSolOn (N : ℝ) ϕ (W N) ∧
      ∀ t ∈ Icc 0 (N : ℝ), ∀ x, W N t x ≤ M := fun N ↦
    exists_slab_mildLogLaplaceSol_of_alpha (Nat.cast_nonneg N) (by positivity) (le_max_left _ _)
      hϕ_m hϕ_nn hϕ_b
  have hagree : ∀ (N₁ N₂ : ℕ), N₁ ≤ N₂ → ∀ t ∈ Icc 0 (N₁ : ℝ), ∀ x, W N₁ t x = W N₂ t x :=
    fun N₁ N₂ hN t ht x ↦ eq_of_isMildLogLaplaceSolOn (hW_sol N₁).1
      ⟨(hW_sol N₂).1.1,
        fun s hs y ↦ (hW_sol N₂).1.2.1 s ⟨hs.1, hs.2.trans (by exact_mod_cast hN)⟩ y,
        ⟨M, fun s hs y ↦ (hW_sol N₂).2 s ⟨hs.1, hs.2.trans (by exact_mod_cast hN)⟩ y⟩,
        fun s hs y ↦ (hW_sol N₂).1.2.2.2 s ⟨hs.1, hs.2.trans (by exact_mod_cast hN)⟩ y⟩ t ht x
  set u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ if 0 ≤ t then W ⌈t⌉₊ t x else 0
  have hm_N : ∀ N : ℕ, StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      if 0 ≤ p.1 then W N p.1 p.2 else 0) := fun N ↦ by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ if 0 ≤ p.1 then W N p.1 p.2 else 0) =
        (Ici 0 ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))).piecewise
          (Function.uncurry (W N)) (fun _ ↦ 0) := by
      ext ⟨t, x⟩; by_cases ht : 0 ≤ t <;> simp [Set.piecewise, ht]
    rw [heq]
    exact (hW_sol N).1.1.stronglyMeasurable.piecewise (measurableSet_Ici.prod MeasurableSet.univ)
      stronglyMeasurable_const
  have hu_m : Measurable (Function.uncurry u) :=
    (stronglyMeasurable_of_tendsto atTop hm_N (tendsto_pi_nhds.mpr fun p ↦
      tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈p.1⌉₊).mono fun N hN ↦ by
        change (if 0 ≤ p.1 then W ⌈p.1⌉₊ p.1 p.2 else 0) = _
        split_ifs with ht
        · exact hagree ⌈p.1⌉₊ N hN p.1 ⟨ht, Nat.le_ceil p.1⟩ p.2
        · rfl))).measurable
  refine ⟨u, ⟨hu_m, fun t ht x ↦ ?_, fun T _ ↦ ⟨M, fun t ht x ↦ ?_⟩, fun t ht x ↦ ?_⟩,
    fun t ht x ↦ by simp [u, not_le.mpr ht]⟩
  · simp only [u, ht, ↓reduceIte]; exact (hW_sol ⌈t⌉₊).1.2.1 t ⟨ht, Nat.le_ceil t⟩ x
  · simp only [u, ht.1, ↓reduceIte]; exact (hW_sol ⌈t⌉₊).2 t ⟨ht.1, Nat.le_ceil t⟩ x
  · set N : ℕ := ⌈t⌉₊
    have hmatch : ∀ s ∈ Icc 0 t, ∀ y, u s y = W N s y := fun s hs y ↦ by
      simp only [u, hs.1, ↓reduceIte]
      exact hagree ⌈s⌉₊ N (Nat.ceil_mono hs.2) s ⟨hs.1, Nat.le_ceil s⟩ y
    have hI_eq : ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x =
        ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ W N s y ^ 2) x :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; congr 1 with y; rw [hmatch s hs y]
    rw [hmatch t ⟨ht, le_rfl⟩ x, hI_eq]
    exact (hW_sol N).1.2.2.2 t ⟨ht, Nat.le_ceil t⟩ x

/-- **Global mild solution** of the critical binary-branching log-Laplace equation
$\partial_t u = \frac{1}{2}\Delta u - u^2$ with initial datum $\phi$, constructed as the
slab-glued monotone shifted-Duhamel limit when $\phi$ is Borel measurable, nonnegative, and
bounded above, and returning `0` otherwise. -/
def logLaplaceSol {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h : Measurable ϕ ∧ (∀ y, 0 ≤ ϕ y) ∧ ∃ M, ∀ y, ϕ y ≤ M then
    Classical.choose (exists_mildLogLaplaceSol h.1 h.2.1 h.2.2) t x
  else 0

/-- Definitional formula for `ProbabilityTheory.logLaplaceSol`. -/
lemma logLaplaceSol_def {d : ℕ} (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ t x = by
      classical
      exact if h : Measurable ϕ ∧ (∀ y, 0 ≤ ϕ y) ∧ ∃ M, ∀ y, ϕ y ≤ M then
        Classical.choose (exists_mildLogLaplaceSol h.1 h.2.1 h.2.2) t x
      else 0 := rfl

/-- Helper unfolding `logLaplaceSol` on admissible bounded nonnegative measurable initial data. -/
theorem logLaplaceSol_eq_choose {d : ℕ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : Measurable ϕ ∧ (∀ y, 0 ≤ ϕ y) ∧ ∃ M, ∀ y, ϕ y ≤ M) :
    logLaplaceSol ϕ = Classical.choose (exists_mildLogLaplaceSol h.1 h.2.1 h.2.2) := by
  funext t x
  rw [logLaplaceSol_def, dite_eq_left_of_eq_true (eq_true h)]

/-- `logLaplaceSol ϕ` is a global mild solution of the critical log-Laplace equation for any
bounded nonnegative measurable initial datum $\phi$. -/
theorem isMildLogLaplaceSol_logLaplaceSol {d : ℕ} {M : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M) :
    IsMildLogLaplaceSol ϕ (logLaplaceSol ϕ) := by
  have h : Measurable ϕ ∧ (∀ y, 0 ≤ ϕ y) ∧ ∃ M', ∀ y, ϕ y ≤ M' := ⟨hϕ_m, hϕ_nn, M, hϕ_b⟩
  rw [logLaplaceSol_eq_choose h]
  exact (Classical.choose_spec (exists_mildLogLaplaceSol h.1 h.2.1 h.2.2)).1

/-- Uniqueness of finite-horizon mild solutions: every `IsMildLogLaplaceSolOn T ϕ u` equals
`logLaplaceSol ϕ` on $[0, T]$. -/
theorem logLaplaceSol_unique_on {d : ℕ} {T M : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hu : IsMildLogLaplaceSolOn T ϕ u) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x : EuclideanSpace ℝ (Fin d)) :
    u t x = logLaplaceSol ϕ t x :=
  eq_of_isMildLogLaplaceSolOn hu ((isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b).on T) t ht x

/-- Uniqueness of global mild solutions: every `IsMildLogLaplaceSol ϕ u` equals `logLaplaceSol ϕ`
on $[0, \infty) \times \mathbb{R}^d$. -/
theorem logLaplaceSol_unique {d : ℕ} {M : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hu : IsMildLogLaplaceSol ϕ u) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    u t x = logLaplaceSol ϕ t x :=
  logLaplaceSol_unique_on (T := t) hϕ_m hϕ_nn hϕ_b (hu.on t) ⟨ht, le_rfl⟩ x

/-- Nonnegativity of `logLaplaceSol ϕ` for $t \ge 0$. -/
theorem logLaplaceSol_nonneg {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ logLaplaceSol ϕ t x :=
  (isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b).2.1 t ht x

/-- Mild integral equation satisfied by `logLaplaceSol ϕ` for all $t \ge 0$. -/
theorem logLaplaceSol_eq {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ t x +
      ∫ s in (0 : ℝ)..t, sbmHeatSemigroup (t - s) (fun y ↦ logLaplaceSol ϕ s y ^ 2) x =
        sbmHeatSemigroup t ϕ x :=
  (isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b).2.2.2 t ht x

/-- Initial condition at $t = 0$: `logLaplaceSol ϕ 0 x = ϕ x`. -/
theorem logLaplaceSol_zero {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ 0 x = ϕ x := by
  simpa using logLaplaceSol_eq hϕ_m hϕ_nn hϕ_b le_rfl x

/-- Global maximum bound `logLaplaceSol ϕ t x ≤ M` for $t \ge 0$. -/
theorem logLaplaceSol_le {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ t x ≤ M := by
  have hM : 0 ≤ M := (hϕ_nn 0).trans (hϕ_b 0)
  have h := exists_slab_mildLogLaplaceSol_of_alpha ht (α := max (2 * M) 1) (by positivity)
    (le_max_left _ _) hϕ_m hϕ_nn hϕ_b
  rw [← logLaplaceSol_unique_on hϕ_m hϕ_nn hϕ_b h.1 ⟨ht, le_rfl⟩ x]
  exact h.2 t ⟨ht, le_rfl⟩ x

/-- **Duhamel comparison principle** for `logLaplaceSol`: $\phi_1 \le \phi_2 \implies
u_{\phi_1} \le u_{\phi_2}$. -/
theorem logLaplaceSol_le_of_le {d : ℕ} {M : ℝ}
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ₁_m : Measurable ϕ₁) (hϕ₁_nn : ∀ x, 0 ≤ ϕ₁ x) (hϕ₂_m : Measurable ϕ₂)
    (hϕ₂_b : ∀ x, ϕ₂ x ≤ M) (hle : ∀ x, ϕ₁ x ≤ ϕ₂ x)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ₁ t x ≤ logLaplaceSol ϕ₂ t x := by
  have hϕ₁_b : ∀ y, ϕ₁ y ≤ M := fun y ↦ (hle y).trans (hϕ₂_b y)
  have hϕ₂_nn : ∀ y, 0 ≤ ϕ₂ y := fun y ↦ (hϕ₁_nn y).trans (hle y)
  by_cases ht : 0 ≤ t
  · exact le_of_isMildLogLaplaceSolOn_le ht hϕ₁_m hϕ₁_nn hϕ₁_b hϕ₂_m hϕ₂_nn hϕ₂_b hle
      ((isMildLogLaplaceSol_logLaplaceSol hϕ₁_m hϕ₁_nn hϕ₁_b).on t)
      ((isMildLogLaplaceSol_logLaplaceSol hϕ₂_m hϕ₂_nn hϕ₂_b).on t) t ⟨ht, le_rfl⟩ x
  · have h1 : Measurable ϕ₁ ∧ (∀ y, 0 ≤ ϕ₁ y) ∧ ∃ M', ∀ y, ϕ₁ y ≤ M' := ⟨hϕ₁_m, hϕ₁_nn, M, hϕ₁_b⟩
    have h2 : Measurable ϕ₂ ∧ (∀ y, 0 ≤ ϕ₂ y) ∧ ∃ M', ∀ y, ϕ₂ y ≤ M' := ⟨hϕ₂_m, hϕ₂_nn, M, hϕ₂_b⟩
    rw [logLaplaceSol_eq_choose h1, logLaplaceSol_eq_choose h2,
      (Classical.choose_spec (exists_mildLogLaplaceSol h1.1 h1.2.1 h1.2.2)).2 t
        (lt_of_not_ge ht) x,
      (Classical.choose_spec (exists_mildLogLaplaceSol h2.1 h2.2.1 h2.2.2)).2 t
        (lt_of_not_ge ht) x]

/-- **$L^\infty$ heat-semigroup stability bound** for `logLaplaceSol`:
$|u_{\phi_1}(t, x) - u_{\phi_2}(t, x)| \le e^{2 M t} P_t(|\phi_1 - \phi_2|)(x)$ for $t \ge 0$. -/
theorem abs_logLaplaceSol_sub_le_sbmHeatSemigroup {d : ℕ} {M : ℝ}
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ₁_m : Measurable ϕ₁) (hϕ₁_nn : ∀ x, 0 ≤ ϕ₁ x) (hϕ₁_b : ∀ x, ϕ₁ x ≤ M)
    (hϕ₂_m : Measurable ϕ₂) (hϕ₂_nn : ∀ x, 0 ≤ ϕ₂ x) (hϕ₂_b : ∀ x, ϕ₂ x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    |logLaplaceSol ϕ₁ t x - logLaplaceSol ϕ₂ t x| ≤
      Real.exp (2 * M * t) * sbmHeatSemigroup t (fun y ↦ |ϕ₁ y - ϕ₂ y|) x := by
  have hM : 0 ≤ M := (hϕ₁_nn 0).trans (hϕ₁_b 0)
  set u₁ := logLaplaceSol ϕ₁; set u₂ := logLaplaceSol ϕ₂
  have hu₁ := isMildLogLaplaceSol_logLaplaceSol hϕ₁_m hϕ₁_nn hϕ₁_b
  have hu₂ := isMildLogLaplaceSol_logLaplaceSol hϕ₂_m hϕ₂_nn hϕ₂_b
  set δ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ |u₁ s y - u₂ s y|
  have hδ_m : Measurable (Function.uncurry δ) := continuous_abs.measurable.comp (hu₁.1.sub hu₂.1)
  have hδ_b : ∀ s ∈ Icc 0 t, ∀ y, δ s y ≤ M := fun s hs y ↦
    abs_sub_le_of_nonneg_of_le (hu₁.2.1 s hs.1 y) (logLaplaceSol_le hϕ₁_m hϕ₁_nn hϕ₁_b hs.1 y)
      (hu₂.2.1 s hs.1 y) (logLaplaceSol_le hϕ₂_m hϕ₂_nn hϕ₂_b hs.1 y)
  have hδ_abs : ∀ s ∈ Icc 0 t, ∀ y, |δ s y| ≤ M := fun s hs y ↦ by
    rw [abs_of_nonneg (abs_nonneg _)]; exact hδ_b s hs y
  set P : ℝ := sbmHeatSemigroup t (fun y ↦ |ϕ₁ y - ϕ₂ y|) x
  set ψ : ℝ → ℝ := fun s ↦ sbmHeatSemigroup (t - s) (δ s) x
  have hP_nn : 0 ≤ P := sbmHeatSemigroup_nonneg (fun _ ↦ abs_nonneg _) t x
  have hϕ_abs_m : Measurable (fun y ↦ |ϕ₁ y - ϕ₂ y|) :=
    continuous_abs.measurable.comp (hϕ₁_m.sub hϕ₂_m)
  have hϕ_abs_b : ∀ y, |(|ϕ₁ y - ϕ₂ y|)| ≤ M := fun y ↦ by
    rw [abs_abs]; exact abs_sub_le_of_nonneg_of_le (hϕ₁_nn y) (hϕ₁_b y) (hϕ₂_nn y) (hϕ₂_b y)
  have hψ_ineq : ∀ s ∈ Icc 0 t, ψ s ≤ P + 2 * M * ∫ r in (0 : ℝ)..s, ψ r := fun s hs ↦ by
    have husq_m : ∀ (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable (Function.uncurry u) → Measurable (Function.uncurry fun r y ↦ u r y ^ 2) :=
      fun _ hm ↦ hm.pow_const 2
    have hpt : ∀ y, δ s y ≤ sbmHeatSemigroup s (fun z ↦ |ϕ₁ z - ϕ₂ z|) y +
        2 * M * ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (δ r) y := fun y ↦ by
      have husq_b1 : ∀ r ∈ Icc 0 s, ∀ z, |u₁ r z ^ 2| ≤ M ^ 2 := fun r hr z ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (hu₁.2.1 r hr.1 z)
          ).trans_le (logLaplaceSol_le hϕ₁_m hϕ₁_nn hϕ₁_b hr.1 z)) 2
      have husq_b2 : ∀ r ∈ Icc 0 s, ∀ z, |u₂ r z ^ 2| ≤ M ^ 2 := fun r hr z ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (hu₂.2.1 r hr.1 z)
          ).trans_le (logLaplaceSol_le hϕ₂_m hϕ₂_nn hϕ₂_b hr.1 z)) 2
      have hi1 := intervalIntegrable_sbmHeatSemigroup (T := s) (husq_m u₁ hu₁.1) husq_b1
        ⟨hs.1, le_rfl⟩ y
      have hi2 := intervalIntegrable_sbmHeatSemigroup (T := s) (husq_m u₂ hu₂.1) husq_b2
        ⟨hs.1, le_rfl⟩ y
      have hdiff : u₁ s y - u₂ s y = (sbmHeatSemigroup s ϕ₁ y - sbmHeatSemigroup s ϕ₂ y) -
          ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ u₁ r z ^ 2) y -
            sbmHeatSemigroup (s - r) (fun z ↦ u₂ r z ^ 2) y := by
        rw [intervalIntegral.integral_sub hi1 hi2]
        linarith [hu₁.2.2.2 s hs.1 y, hu₂.2.2.2 s hs.1 y]
      have h1 := abs_sbmHeatSemigroup_sub_le hϕ₁_m (fun z ↦ (abs_of_nonneg (hϕ₁_nn z)).trans_le
        (hϕ₁_b z)) hϕ₂_m (fun z ↦ (abs_of_nonneg (hϕ₂_nn z)).trans_le (hϕ₂_b z)) s y
      have h2 : |∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ u₁ r z ^ 2) y -
          sbmHeatSemigroup (s - r) (fun z ↦ u₂ r z ^ 2) y| ≤
          2 * M * ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (δ r) y := by
        rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (ae_of_all _ fun r hr ↦ ?_)
          ((intervalIntegrable_sbmHeatSemigroup hδ_m hδ_abs hs y).const_mul (2 * M))
        have hrs : r ∈ Icc 0 s := ⟨hr.1.le, hr.2⟩
        rw [Real.norm_eq_abs]
        refine (abs_sbmHeatSemigroup_sub_le (f := fun z ↦ u₁ r z ^ 2) (g := fun z ↦ u₂ r z ^ 2)
          ((husq_m u₁ hu₁.1).comp (measurable_prodMk_left (x := r)))
          (husq_b1 r hrs)
          ((husq_m u₂ hu₂.1).comp (measurable_prodMk_left (x := r))) (husq_b2 r hrs)
          (s - r) y).trans ?_
        rw [← sbmHeatSemigroup_smul (2 * M)]
        refine sbmHeatSemigroup_mono
          (f := fun z ↦ |u₁ r z ^ 2 - u₂ r z ^ 2|) (g := fun z ↦ 2 * M * δ r z)
          (continuous_abs.measurable.comp
            (((husq_m u₁ hu₁.1).comp (measurable_prodMk_left (x := r))).sub
              ((husq_m u₂ hu₂.1).comp (measurable_prodMk_left (x := r)))))
          ⟨2 * M ^ 2, fun z ↦ by
            rw [abs_abs]
            exact (abs_sub _ _).trans
              (add_le_add (husq_b1 r hrs z) (husq_b2 r hrs z)) |>.trans_eq (by ring)⟩
          ((hδ_m.comp (measurable_prodMk_left (x := r))).const_mul (2 * M))
          ⟨2 * M * M, fun z ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            gcongr
            exact hδ_abs r ⟨hr.1.le, hr.2.trans hs.2⟩ z⟩
          (fun z ↦ by
            rw [show u₁ r z ^ 2 - u₂ r z ^ 2 = (u₁ r z + u₂ r z) * (u₁ r z - u₂ r z) by ring,
              abs_mul, abs_of_nonneg (add_nonneg (hu₁.2.1 r hrs.1 z) (hu₂.2.1 r hrs.1 z))]
            exact mul_le_mul_of_nonneg_right
              (by linarith [logLaplaceSol_le hϕ₁_m hϕ₁_nn hϕ₁_b hrs.1 z,
                logLaplaceSol_le hϕ₂_m hϕ₂_nn hϕ₂_b hrs.1 z]) (abs_nonneg _)) (s - r) y
      have htri_pt : |u₁ s y - u₂ s y| ≤ |sbmHeatSemigroup s ϕ₁ y - sbmHeatSemigroup s ϕ₂ y| +
          |∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ u₁ r z ^ 2) y -
            sbmHeatSemigroup (s - r) (fun z ↦ u₂ r z ^ 2) y| := by
        rw [hdiff]; exact abs_sub _ _
      exact htri_pt.trans (add_le_add h1 h2)
    have hδs_m : Measurable (δ s) := hδ_m.comp (measurable_prodMk_left (x := s))
    have hPs_m : Measurable (sbmHeatSemigroup s (fun z ↦ |ϕ₁ z - ϕ₂ z|)) :=
      (stronglyMeasurable_sbmHeatSemigroup_comp (g := fun (_ : ℝ) z ↦ |ϕ₁ z - ϕ₂ z|)
        (σ := fun _ ↦ (0 : ℝ)) (hϕ_abs_m.comp measurable_snd) measurable_const
        (measurable_const (a := (0 : ℝ))) measurable_id).measurable
    have hIs_m : Measurable (fun y ↦ ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (δ r) y) :=
      (stronglyMeasurable_intervalIntegral_piecewise
        (h := fun a r y ↦ sbmHeatSemigroup (a - r) (δ r) y)
        (stronglyMeasurable_sbmHeatSemigroup_comp hδ_m
          (measurable_fst.fst.sub measurable_snd) measurable_snd
          measurable_fst.snd)).measurable.comp (measurable_prodMk_left (x := s))
    have hIs_b : ∀ y, |∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (δ r) y| ≤ s * M := fun y ↦ by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (C := M) (f := fun r ↦ sbmHeatSemigroup (s - r) (δ r) y)
        fun r hr ↦ by rw [uIoc_of_le hs.1] at hr
                      exact abs_sbmHeatSemigroup_le (hδ_abs r ⟨hr.1.le, hr.2.trans hs.2⟩) _ y
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1, mul_comm M s] at hn
    have hrhs_m : Measurable (fun y ↦ sbmHeatSemigroup s (fun z ↦ |ϕ₁ z - ϕ₂ z|) y +
        2 * M * ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (δ r) y) :=
      hPs_m.add (hIs_m.const_mul (2 * M))
    have hmono := sbmHeatSemigroup_mono hδs_m ⟨M, hδ_abs s hs⟩ hrhs_m
      ⟨M + 2 * M * (s * M), fun y ↦ by
        refine (abs_add_le _ _).trans (add_le_add
          (abs_sbmHeatSemigroup_le hϕ_abs_b s y) ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hIs_b y) (by positivity)⟩
      hpt (t - s) x
    rw [sbmHeatSemigroup_add_fun (f := sbmHeatSemigroup s (fun z ↦ |ϕ₁ z - ϕ₂ z|))
        (g := fun y ↦ 2 * M * ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (δ r) y)
        hPs_m ⟨M, abs_sbmHeatSemigroup_le hϕ_abs_b s⟩
        (hIs_m.const_mul (2 * M))
        ⟨2 * M * (s * M), fun y ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hIs_b y) (by positivity)⟩ (t - s) x,
      sbmHeatSemigroup_semigroup (sub_nonneg.mpr hs.2) hs.1 hϕ_abs_m ⟨M, hϕ_abs_b⟩ x,
      sub_add_cancel t s, sbmHeatSemigroup_smul (2 * M),
      sbmHeatSemigroup_integral_sbmHeatSemigroup hs.1 (sub_nonneg.mpr hs.2) hδ_m
        (fun r hr y ↦ hδ_abs r ⟨hr.1, hr.2.trans hs.2⟩ y) x] at hmono
    refine hmono.trans_eq ?_
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [ψ, show t - s + (s - r) = t - r from by ring]
  set lam : ℝ := 2 * M + 1
  have hres := exp_weighted_sup_le
    (φ := fun s (_ : PUnit.{1}) ↦ max (ψ s - P * Real.exp (2 * M * s)) 0)
    (M := M) (lam := lam) (c := 2 * M / lam) (A := 0) ht (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) (fun _ _ _ ↦ le_max_right _ _)
    (fun s hs _ ↦ max_le (by
      have h1 : ψ s ≤ M :=
        (le_abs_self (ψ s)).trans (abs_sbmHeatSemigroup_le (hδ_abs s hs) (t - s) x)
      linarith [mul_nonneg hP_nn (Real.exp_pos (2 * M * s)).le]) hM)
    fun D hD_nn hD_bd s hs _ ↦ by
      have hψ_meas : Measurable ψ :=
        (stronglyMeasurable_sbmHeatSemigroup_comp hδ_m (measurable_const.sub measurable_id)
          measurable_id (measurable_const (a := x))).measurable
      have hIψ : IntervalIntegrable ψ volume 0 s :=
        (intervalIntegrable_const (c := M)).mono_fun' hψ_meas.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ by
            rw [uIoc_of_le hs.1] at hr
            exact abs_sbmHeatSemigroup_le (hδ_abs r ⟨hr.1.le, hr.2.trans hs.2⟩) (t - r) x)
      have hIrhs : IntervalIntegrable (fun r ↦ P * Real.exp (2 * M * r) + D * Real.exp (lam * r))
          volume 0 s :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)))).intervalIntegrable 0 s
      have hle_int := intervalIntegral.integral_mono_on hs.1 hIψ hIrhs fun r hr ↦ by
        have h1 := hD_bd r ⟨hr.1, hr.2.trans hs.2⟩ PUnit.unit
        linarith [le_max_left (ψ r - P * Real.exp (2 * M * r)) 0]
      have hlin : ∫ r in (0 : ℝ)..s, (P * Real.exp (2 * M * r) + D * Real.exp (lam * r)) =
          (∫ r in (0 : ℝ)..s, P * Real.exp (2 * M * r)) +
            ∫ r in (0 : ℝ)..s, D * Real.exp (lam * r) :=
        intervalIntegral.integral_add
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 s)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 s)
      rw [hlin, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_exp_pos_mul lam s (by positivity)] at hle_int
      have hP_int : 2 * M * (P * ∫ r in (0 : ℝ)..s, Real.exp (2 * M * r)) =
          P * (Real.exp (2 * M * s) - 1) := by
        rcases hM.eq_or_lt with rfl | hM_pos
        · simp
        · rw [integral_exp_pos_mul (2 * M) s (by positivity)]; field_simp [hM_pos.ne']
      have hψ_ub : ψ s - P * Real.exp (2 * M * s) ≤ (2 * M / lam) * D * Real.exp (lam * s) := by
        have h1 := (hψ_ineq s hs).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left hle_int (show 0 ≤ 2 * M by positivity)) P)
        rw [mul_add, hP_int] at h1
        have hD_term : 2 * M * (D * ((Real.exp (lam * s) - 1) / lam)) ≤
            (2 * M / lam) * D * Real.exp (lam * s) := by
          have : 2 * M * (D * ((Real.exp (lam * s) - 1) / lam)) =
              (2 * M / lam) * D * Real.exp (lam * s) - (2 * M / lam) * D := by ring
          linarith [show (0 : ℝ) ≤ (2 * M / lam) * D by positivity]
        linarith
      have hc : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by rw [← Real.exp_add]; simp
      refine (mul_le_mul_of_nonneg_left (max_le hψ_ub (by positivity))
        (Real.exp_pos _).le).trans_eq ?_
      rw [show Real.exp (-lam * s) * ((2 * M / lam) * D * Real.exp (lam * s)) =
        (2 * M / lam) * D * (Real.exp (-lam * s) * Real.exp (lam * s)) by ring, hc, mul_one,
        zero_add]
  have h0 := hres t ⟨ht, le_rfl⟩ PUnit.unit; rw [zero_div] at h0
  have hψt : ψ t ≤ P * Real.exp (2 * M * t) := by
    linarith [nonpos_of_mul_nonpos_right h0 (Real.exp_pos _),
      le_max_left (ψ t - P * Real.exp (2 * M * t)) 0]
  simpa only [ψ, sub_self, sbmHeatSemigroup_zero, mul_comm P] using hψt

/-- Exact closed-form solution for spatially constant initial datum $\phi \equiv \theta \ge 0$:
$u_\theta(t, x) = \frac{\theta}{1 + \theta t}$. -/
theorem logLaplaceSol_const {d : ℕ} {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol (fun _ ↦ θ) t x = θ / (1 + θ * t) := by
  set w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s _ ↦ θ / (1 + θ * max s 0)
  have hw_m : Measurable (Function.uncurry w) :=
    (continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_fst.max continuous_const))) fun p ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      have : 0 ≤ θ * max p.1 0 := mul_nonneg hθ (le_max_right _ _)
      linarith).measurable
  have hw_sol : IsMildLogLaplaceSol (fun _ ↦ θ) w := by
    refine ⟨hw_m, fun s _ _ ↦ div_nonneg hθ (by
      have : 0 ≤ θ * max s 0 := mul_nonneg hθ (le_max_right _ _); linarith),
      fun T _ ↦ ⟨θ, fun s _ _ ↦ div_le_self hθ (by
        have : 0 ≤ θ * max s 0 := mul_nonneg hθ (le_max_right _ _); linarith)⟩,
      fun s hs x' ↦ ?_⟩
    have hs' : max s 0 = s := max_eq_left hs
    have hcongr : ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun y ↦ w r y ^ 2) x' =
        ∫ r in (0 : ℝ)..s, θ ^ 2 / (1 + θ * r) ^ 2 := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs] at hr
      simp only [w, max_eq_left hr.1, sbmHeatSemigroup_const, div_pow]
    have hd : ∀ r ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun τ ↦ -(θ / (1 + θ * τ))) (θ ^ 2 / (1 + θ * r) ^ 2) r := fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      have hpos : 1 + θ * r ≠ 0 := by nlinarith [hr.1]
      have h1 : HasDerivAt (fun τ ↦ (1 + θ * τ)⁻¹) (-(θ * 1) / (1 + θ * r) ^ 2) r :=
        ((hasDerivAt_id r).const_mul θ |>.const_add 1).inv hpos
      simpa [div_eq_mul_inv] using (h1.const_mul (-θ)).congr_deriv (by ring)
    have hc : ContinuousOn (fun r : ℝ ↦ θ ^ 2 / (1 + θ * r) ^ 2) (uIcc 0 s) := fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      exact continuousAt_const.div ((continuousAt_const.add
        (continuousAt_const.mul continuousAt_id)).pow 2) (pow_ne_zero 2 (by
          simp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hr.1])) |>.continuousWithinAt
    rw [sbmHeatSemigroup_const,
      show (∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun y ↦ w r y ^ 2) x') =
        ∫ r in (0 : ℝ)..s, θ ^ 2 / (1 + θ * r) ^ 2 from hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
    simp only [w, hs', mul_zero, add_zero, div_one]; ring
  rw [← logLaplaceSol_unique measurable_const (fun _ ↦ hθ) (fun _ ↦ le_rfl) hw_sol ht x]
  simp [w, max_eq_left ht]

/-- Pointwise domination $u_\phi(t, x) \le \frac{M}{1 + M t}$ for $0 \le \phi \le M$. -/
theorem logLaplaceSol_le_div {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ t x ≤ M / (1 + M * t) :=
  (logLaplaceSol_le_of_le hϕ_m hϕ_nn measurable_const (fun _ ↦ le_rfl) hϕ_b t x).trans_eq
    (logLaplaceSol_const ((hϕ_nn 0).trans (hϕ_b 0)) ht x)

/-- Universal extinction-rate bound $u_\phi(t, x) < 1 / t$ for all $t > 0$. -/
theorem logLaplaceSol_lt_inv {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ t x < 1 / t := by
  have hM : 0 ≤ M := (hϕ_nn 0).trans (hϕ_b 0)
  refine (logLaplaceSol_le_div hϕ_m hϕ_nn hϕ_b ht.le x).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) ht]
  linarith

end WellPosedness

end ProbabilityTheory
