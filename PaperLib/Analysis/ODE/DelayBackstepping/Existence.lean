module

public import PaperLib.Analysis.ODE.DelayBackstepping.Lyapunov
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Method-of-Steps Existence and Uniqueness for Filtered Predictor Delay ODEs

This module establishes global existence and uniqueness of continuous-history solutions to
$\vartheta'(t) = U(t - D)$,
$U'(t) = -c U(t) - c k \bigl(\vartheta(t) + \int_{t-D}^t U(\sigma)\,\mathrm{d}\sigma + g(t)\bigr)$
for arbitrary delays $D \ge 0$, gains $k \in \mathbb{R}$, filter cutoffs $c \in \mathbb{R}$,
continuous disturbances $g$ on $[0, \infty)$, and continuous histories $(\vartheta_0, U_0)$ on
$[-D, 0]$:

1. **Step-interval Duhamel solver and uniqueness on $[a, b]$**:
   `ODE.stepMatrixCLM` and `ODE.stepDuhamelSol` solve the forced integro-differential equation on
   $[a, b]$, while differentiating $t \mapsto \exp(-t A)(I(t), u(t))$ yields uniqueness.
2. **Global method of steps and unified well-posedness**:
   Recursive prefix construction on $[m D, (m + 1) D]$ glued via
   $\lfloor \max(0, t) / D \rfloor + 1$ yields global existence and uniqueness for $D > 0$,
   unifying with $D = 0$ (`ODE.existsUnique_filteredPredictorSol`) and an explicit $D = 1$
   exponentially decaying witness (`ODE.filteredPredictorSol_pos_delay_witness`).

## Main declarations

* Step solver & uniqueness: `ODE.stepMatrixCLM` (`_def`, `_apply`), `ODE.stepDuhamelSol` (`_def`,
  `_left`), `ODE.continuous_stepDuhamelSol`, `ODE.hasDerivAt_stepDuhamelSol`,
  `ODE.stepDuhamelSol_integral_eq`, `ODE.exists_stepDuhamelSol`,
  `ODE.step_linear_integral_ode_uniqueness`.
* Global existence & uniqueness: `ODE.eqOn_of_isFilteredPredictorSol`,
  `ODE.existsUnique_filteredPredictorSol_of_pos_delay`,
  `ODE.exists_filteredPredictorSol_of_pos_delay`,
  `ODE.existsUnique_filteredPredictorSol_of_pos_delay_initVal`,
  `ODE.existsUnique_filteredPredictorSol`, `ODE.filteredPredictorSol_pos_delay_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace ODE

section StepSolver

/-- Constant-coefficient $2 \times 2$ linear operator $(I, u) \mapsto (u, -c k I - c u)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def stepMatrixCLM (k c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-c * k) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional unfolding of `ODE.stepMatrixCLM`. -/
lemma stepMatrixCLM_def (k c : ℝ) :
    stepMatrixCLM k c =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-c * k) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-c) • ContinuousLinearMap.snd ℝ ℝ ℝ) := rfl

/-- Pointwise evaluation of `ODE.stepMatrixCLM`. -/
@[simp, grind =] lemma stepMatrixCLM_apply (k c I u : ℝ) :
    stepMatrixCLM k c (I, u) = (u, -c * k * I - c * u) := by
  ext <;> simp [stepMatrixCLM]; ring

/-- Clamped Duhamel integral formula solving
$u'(t) = -c u(t) - c k \int_a^t u(s)\,\mathrm{d}s + f(t)$ on $[a, b]$ with $u(a) = u_a$. -/
noncomputable def stepDuhamelSol (k c a b u_a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (NormedSpace.exp (t • stepMatrixCLM k c)
    (NormedSpace.exp ((-a) • stepMatrixCLM k c) (0, u_a) +
      ∫ s in a..t,
        NormedSpace.exp ((-s) • stepMatrixCLM k c) (0, f (max a (min b s))))).2

/-- Definitional unfolding of `ODE.stepDuhamelSol`. -/
lemma stepDuhamelSol_def (k c a b u_a : ℝ) (f : ℝ → ℝ) :
    stepDuhamelSol k c a b u_a f = fun t ↦
      (NormedSpace.exp (t • stepMatrixCLM k c)
        (NormedSpace.exp ((-a) • stepMatrixCLM k c) (0, u_a) +
          ∫ s in a..t,
            NormedSpace.exp ((-s) • stepMatrixCLM k c) (0, f (max a (min b s))))).2 := rfl

private lemma exp_smul_comp_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    NormedSpace.exp (t • A) (NormedSpace.exp ((-t) • A) v) = v := by
  have hadd : NormedSpace.exp (t • A + (-t) • A) =
      NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) :=
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      ((Commute.refl A).smul_left t |>.smul_right (-t))
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
  have h1 : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← hadd, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  exact congrArg (fun T : E →L[ℝ] E ↦ T v) h1

private lemma stepDuhamelVec_spec {k c a b u_a : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    let A := stepMatrixCLM k c
    let fc : ℝ → ℝ := fun s ↦ f (max a (min b s))
    let Y : ℝ → ℝ × ℝ := fun t ↦ NormedSpace.exp (t • A)
      (NormedSpace.exp ((-a) • A) (0, u_a) + ∫ s in a..t, NormedSpace.exp ((-s) • A) (0, fc s))
    Y a = (0, u_a) ∧ Continuous Y ∧ (∀ t : ℝ, HasDerivAt Y (A (Y t) + (0, fc t)) t) ∧
      (∀ t : ℝ, (Y t).1 = ∫ s in a..t, (Y s).2) := by
  intro A fc Y
  have hfc_cont : Continuous fc := hf.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  let G : ℝ → ℝ × ℝ := fun s ↦ NormedSpace.exp ((-s) • A) (0, fc s)
  have hG_cont : Continuous G :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).clm_apply
      (continuous_const.prodMk hfc_cont)
  have hYa : Y a = (0, u_a) := by
    dsimp only [Y]; rw [intervalIntegral.integral_same, add_zero, exp_smul_comp_neg]
  have hY_deriv : ∀ t : ℝ, HasDerivAt Y (A (Y t) + (0, fc t)) t := fun t ↦ by
    have hZ := (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable a t)
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_add
      (NormedSpace.exp ((-a) • A) (0, u_a))
    refine ((hasDerivAt_exp_smul_const A t).clm_apply hZ).congr_deriv ?_
    have hcomm := ((Commute.refl A).smul_right t).exp_right.eq.symm
    have h1 : (NormedSpace.exp (t • A) * A)
        (NormedSpace.exp ((-a) • A) (0, u_a) + ∫ s in a..t, G s) = A (Y t) :=
      congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦
        T (NormedSpace.exp ((-a) • A) (0, u_a) + ∫ s in a..t, G s)) hcomm
    rw [h1, exp_smul_comp_neg A t (0, fc t)]
  have hY_cont : Continuous Y := continuous_iff_continuousAt.mpr fun t ↦ (hY_deriv t).continuousAt
  have hY1_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ (Y τ).1) ((Y t).2) t := fun t ↦ by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hY_deriv t)).congr_deriv ?_
    have hA : A (Y t) = ((Y t).2, -c * k * (Y t).1 - c * (Y t).2) := by
      conv_lhs => rw [← Prod.mk.eta (p := Y t), stepMatrixCLM_apply]
    simp [hA]
  have hY1_eq : ∀ t : ℝ, (Y t).1 = ∫ s in a..t, (Y s).2 := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hY1_deriv s) ((continuous_snd.comp hY_cont).intervalIntegrable a t)
    have hYa1 : (Y a).1 = 0 := by rw [hYa]
    linarith
  exact ⟨hYa, hY_cont, hY_deriv, hY1_eq⟩

/-- Initial value `stepDuhamelSol k c a b u_a f a = u_a`. -/
theorem stepDuhamelSol_left (k c a b u_a : ℝ) (f : ℝ → ℝ) :
    stepDuhamelSol k c a b u_a f a = u_a := by
  rw [stepDuhamelSol, intervalIntegral.integral_same, add_zero, exp_smul_comp_neg]

/-- Global continuity of `ODE.stepDuhamelSol` when $a \le b$ and $f$ is continuous on $[a, b]$. -/
theorem continuous_stepDuhamelSol {k c a b u_a : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : Continuous (stepDuhamelSol k c a b u_a f) :=
  continuous_snd.comp (stepDuhamelVec_spec (k := k) (c := c) (u_a := u_a) hab hf).2.1

/-- Differential equation satisfied by `ODE.stepDuhamelSol` on $[a, b]$:
$u'(t) = -c u(t) - c k \int_a^t u(s)\,\mathrm{d}s + f(t)$ for all $t \in [a, b]$. -/
theorem hasDerivAt_stepDuhamelSol {k c a b u_a : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivAt (stepDuhamelSol k c a b u_a f)
      (-c * stepDuhamelSol k c a b u_a f t -
        c * k * (∫ s in a..t, stepDuhamelSol k c a b u_a f s) + f t) t := by
  obtain ⟨_, _, hY_deriv, hY1_eq⟩ := stepDuhamelVec_spec (k := k) (c := c) (u_a := u_a) hab hf
  let A := stepMatrixCLM k c
  let fc : ℝ → ℝ := fun s ↦ f (max a (min b s))
  let Y : ℝ → ℝ × ℝ := fun s ↦ NormedSpace.exp (s • A)
    (NormedSpace.exp ((-a) • A) (0, u_a) + ∫ r in a..s, NormedSpace.exp ((-r) • A) (0, fc r))
  refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hY_deriv t)).congr_deriv ?_
  have hA : A (Y t) = ((Y t).2, -c * k * (Y t).1 - c * (Y t).2) := by
    conv_lhs => rw [← Prod.mk.eta (p := Y t), stepMatrixCLM_apply]
  have hfc_t : fc t = f t := by dsimp only [fc]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hI : (Y t).1 = ∫ s in a..t, stepDuhamelSol k c a b u_a f s := hY1_eq t
  have hu : (Y t).2 = stepDuhamelSol k c a b u_a f t := rfl
  change (A (Y t) + (0, fc t)).2 = _
  rw [Prod.snd_add, hA, hfc_t, hI, hu]; ring

/-- Integrated Volterra identity satisfied by `ODE.stepDuhamelSol` on $[a, b]$. -/
theorem stepDuhamelSol_integral_eq {k c a b u_a : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    stepDuhamelSol k c a b u_a f t =
      u_a + ∫ s in a..t, (-c * stepDuhamelSol k c a b u_a f s -
        c * k * (∫ r in a..s, stepDuhamelSol k c a b u_a f r) + f s) := by
  let u := stepDuhamelSol k c a b u_a f
  have hu_cont : Continuous u := continuous_stepDuhamelSol hab hf
  have hint_cont : Continuous (fun s ↦ ∫ r in a..s, u r) :=
    intervalIntegral.continuous_primitive (fun s₁ s₂ ↦ hu_cont.intervalIntegrable s₁ s₂) a
  have hrhs_cont : ContinuousOn
      (fun s ↦ -c * u s - c * k * (∫ r in a..s, u r) + f s) (Icc a t) :=
    ((continuousOn_const.mul hu_cont.continuousOn).sub
      (continuousOn_const.mul hint_cont.continuousOn)).add (hf.mono (Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hu_cont.continuousOn
    (fun s hs ↦ hasDerivAt_stepDuhamelSol hab hf ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    (hrhs_cont.mono (uIcc_of_le ht.1 ▸ Subset.rfl)).intervalIntegrable
  have hua : u a = u_a := stepDuhamelSol_left k c a b u_a f
  linarith

/-- Existence of a continuous solution on $\mathbb{R}$ solving the step-interval
integro-differential equation on $[a, b]$ ($a \le b$). -/
theorem exists_stepDuhamelSol {k c a b u_a : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ u : ℝ → ℝ, u a = u_a ∧ Continuous u ∧
      (∀ t ∈ Icc a b, HasDerivAt u (-c * u t - c * k * (∫ s in a..t, u s) + f t) t) ∧
      (∀ t ∈ Icc a b, u t = u_a + ∫ s in a..t, (-c * u s - c * k * (∫ r in a..s, u r) + f s)) :=
  ⟨stepDuhamelSol k c a b u_a f, stepDuhamelSol_left k c a b u_a f,
    continuous_stepDuhamelSol hab hf, fun _ ht ↦ hasDerivAt_stepDuhamelSol hab hf ht,
    fun _ ht ↦ stepDuhamelSol_integral_eq hab hf ht⟩

/-- **Step-interval uniqueness** on $[a, b]$ ($a \le b$): any continuous pair $(I, u)$ on
$[a, b]$ with $I(a) = u(a) = 0$ solving $I'(t) = u(t)$ and $u'(t) = -c u(t) - c k I(t)$ on
$(a, b)$ vanishes identically on $[a, b]$. -/
theorem step_linear_integral_ode_uniqueness {k c a b : ℝ} {I u : ℝ → ℝ} (hab : a ≤ b)
    (hI_cont : ContinuousOn I (Icc a b)) (hu_cont : ContinuousOn u (Icc a b))
    (hIa : I a = 0) (hua : u a = 0) (hI_deriv : ∀ t ∈ Ioo a b, HasDerivAt I (u t) t)
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (-c * u t - c * k * I t) t) :
    ∀ t ∈ Icc a b, I t = 0 ∧ u t = 0 := by
  let A := stepMatrixCLM k c
  let Φ : ℝ → ℝ × ℝ := fun t ↦ NormedSpace.exp ((-t) • A) (I t, u t)
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg).continuousOn.clm_apply
      (hI_cont.prodMk hu_cont)
  have hΦ_deriv : ∀ t ∈ Ioo a b, HasDerivAt Φ 0 t := fun t ht ↦ by
    have hc : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A))
        (-(NormedSpace.exp ((-t) • A) * A)) t := by
      have h1 := hasDerivAt_exp_smul_const (-A) t
      simp only [smul_neg, ← neg_smul, mul_neg] at h1; exact h1
    have hv : HasDerivAt (fun τ ↦ (I τ, u τ)) (A (I t, u t)) t := by
      have hpair : (u t, -c * u t - c * k * I t) = A (I t, u t) := by
        dsimp only [A]; rw [stepMatrixCLM_apply]; ext <;> ring
      exact hpair ▸ (hI_deriv t ht).prodMk (hu_deriv t ht)
    refine (hc.clm_apply hv).congr_deriv ?_
    change -((NormedSpace.exp ((-t) • A) * A) (I t, u t)) +
      NormedSpace.exp ((-t) • A) (A (I t, u t)) = 0
    exact neg_add_cancel _
  have hΦa : Φ a = 0 := by simp only [Φ, hIa, hua, Prod.mk_zero_zero, map_zero]
  have hΦ_zero : ∀ t ∈ Icc a b, Φ t = 0 := by
    rcases hab.eq_or_lt with rfl | hab_lt
    · intro t ht; obtain rfl : t = a := le_antisymm ht.2 ht.1; exact hΦa
    · let m : ℝ := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
      have h_Ioo : EqOn Φ (fun _ ↦ Φ m) (Ioo a b) := fun _ hx ↦
        IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
          (fun _ hy ↦ (hΦ_deriv _ hy).differentiableAt.differentiableWithinAt)
          (fun _ hy ↦ (hΦ_deriv _ hy).deriv) hx hm
      have h_Icc : EqOn Φ (fun _ ↦ Φ m) (Icc a b) := h_Ioo.of_subset_closure hΦ_cont
        continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab_lt.ne).ge
      have hm0 : Φ m = 0 := (h_Icc ⟨le_rfl, hab⟩).symm.trans hΦa
      intro t ht; exact (h_Icc ht).trans hm0
  intro t ht
  have hpair : (I t, u t) = (0, 0) := by
    calc (I t, u t) = NormedSpace.exp (t • A) (Φ t) := (exp_smul_comp_neg A t (I t, u t)).symm
      _ = (0, 0) := by rw [hΦ_zero t ht, map_zero]; rfl
  exact Prod.ext_iff.mp hpair

end StepSolver

section GlobalExistence

private lemma integrable_Icc' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  (hf.mono (uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable

private lemma continuousOn_primitive_Icc' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun x ↦ ∫ σ in a..x, f σ) (Icc a b) := by
  have hp := intervalIntegral.continuousOn_primitive_interval
    (uIcc_of_le hab ▸ hf.integrableOn_Icc (μ := volume))
  rwa [uIcc_of_le hab] at hp

private lemma hasDerivWithinAt_integral_Icc' {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint := integrable_Icc' ht.1 (hg.mono (Icc_subset_Icc_right ht.2))
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

private lemma integral_add_adjacent_Icc' {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) :
    (∫ σ in a..b, f σ) + (∫ σ in b..c, f σ) = ∫ σ in a..c, f σ :=
  intervalIntegral.integral_add_adjacent_intervals
    (integrable_Icc' hab (hf.mono (Icc_subset_Icc_right hbc)))
    (integrable_Icc' hbc (hf.mono (Icc_subset_Icc_left hab)))

private lemma Icc_mem_nhdsWithin_Ici_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private lemma Icc_mem_nhdsWithin_Iic_gt {a b t : ℝ} (ha : a < t) : Icc a b ∈ 𝓝[Iic b] t :=
  mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, mem_Ioi.mpr ha, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩

private noncomputable def stepForcing (k c D ϑ0 : ℝ) (g U_prev : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  -c * k * (ϑ0 + (∫ σ in (-D)..(m * D), U_prev σ) + g t)

private noncomputable def stepPrefixSeq (k c D : ℝ) (g ϑ₀ U₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => U₀
  | m + 1 => fun t ↦ if t ≤ m * D then stepPrefixSeq k c D g ϑ₀ U₀ m t
      else stepDuhamelSol k c (m * D) ((m + 1) * D) (stepPrefixSeq k c D g ϑ₀ U₀ m (m * D))
        (stepForcing k c D (ϑ₀ 0) g (stepPrefixSeq k c D g ϑ₀ U₀ m) m) t

private lemma stepPrefixSeq_eq_of_le_mul {k c D : ℝ} (hD : 0 < D) (g ϑ₀ U₀ : ℝ → ℝ)
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ m * D) :
    stepPrefixSeq k c D g ϑ₀ U₀ n t = stepPrefixSeq k c D g ϑ₀ U₀ m t := by
  induction hmn with
  | refl => rfl
  | @step n h ih =>
    have htn : t ≤ n * D := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hD.le)
    simp only [stepPrefixSeq, htn, ↓reduceIte, ih]

private lemma stepPrefixSeq_succ_eq_stepDuhamel {k c D : ℝ} (g ϑ₀ U₀ : ℝ → ℝ) (m : ℕ)
    {t : ℝ} (ht : m * D ≤ t) :
    stepPrefixSeq k c D g ϑ₀ U₀ (m + 1) t =
      stepDuhamelSol k c (m * D) ((m + 1) * D) (stepPrefixSeq k c D g ϑ₀ U₀ m (m * D))
        (stepForcing k c D (ϑ₀ 0) g (stepPrefixSeq k c D g ϑ₀ U₀ m) m) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp only [stepPrefixSeq, le_refl, ↓reduceIte, stepDuhamelSol_left]
  · simp only [stepPrefixSeq, not_le.mpr hlt, ↓reduceIte]

private lemma continuousOn_stepPrefixSeq {k c D : ℝ} (hD : 0 < D) {g ϑ₀ U₀ : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) (m : ℕ) :
    ContinuousOn (stepPrefixSeq k c D g ϑ₀ U₀ m) (Icc (-D) (m * D)) := by
  induction m with
  | zero =>
    change ContinuousOn U₀ (Icc (-D) ((0 : ℕ) * D))
    simpa only [Nat.cast_zero, zero_mul] using hU₀
  | succ m ih =>
    let a : ℝ := m * D; let b : ℝ := (m + 1) * D
    have hab : a ≤ b := by dsimp only [a, b]; nlinarith
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have hf_cont : ContinuousOn
        (stepForcing k c D (ϑ₀ 0) g (stepPrefixSeq k c D g ϑ₀ U₀ m) m) (Icc a b) :=
      continuousOn_const.mul ((continuousOn_const.add continuousOn_const).add
        (hg.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0))))
    have h_left : ContinuousOn (stepPrefixSeq k c D g ϑ₀ U₀ (m + 1)) (Icc (-D) a) :=
      ih.congr fun t ht ↦ stepPrefixSeq_eq_of_le_mul hD g ϑ₀ U₀ (Nat.le_succ m) ht.2
    have h_right : ContinuousOn (stepPrefixSeq k c D g ϑ₀ U₀ (m + 1)) (Icc a b) :=
      (continuous_stepDuhamelSol hab hf_cont).continuousOn.congr
        fun t ht ↦ stepPrefixSeq_succ_eq_stepDuhamel g ϑ₀ U₀ m ht.1
    rw [show ((m + 1 : ℕ) : ℝ) * D = b by dsimp only [b]; push_cast; ring,
      ← Icc_union_Icc_eq_Icc (by linarith) hab]
    exact h_left.union_of_isClosed h_right isClosed_Icc isClosed_Icc

private noncomputable def gluedU (k c D : ℝ) (g ϑ₀ U₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  stepPrefixSeq k c D g ϑ₀ U₀ (Nat.floor (max 0 t / D) + 1) t

private noncomputable def gluedTheta (D : ℝ) (ϑ₀ U : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then ϑ₀ t else ϑ₀ 0 + ∫ σ in (-D)..(t - D), U σ

private lemma le_stepIdx_mul {D : ℝ} (hD : 0 < D) (t : ℝ) :
    t ≤ ((Nat.floor (max 0 t / D) + 1 : ℕ) : ℝ) * D := by
  push_cast
  rcases le_total t 0 with ht0 | ht0
  · rw [max_eq_left ht0, zero_div, Nat.floor_zero, Nat.cast_zero, zero_add, one_mul]; linarith
  · rw [max_eq_right ht0]; exact ((div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (t / D))).le

private lemma gluedU_eq_stepPrefixSeq {k c D : ℝ} (hD : 0 < D) (g ϑ₀ U₀ : ℝ → ℝ)
    (N : ℕ) {t : ℝ} (ht : t ≤ N * D) :
    gluedU k c D g ϑ₀ U₀ t = stepPrefixSeq k c D g ϑ₀ U₀ N t := by
  rcases le_total (Nat.floor (max 0 t / D) + 1) N with hKN | hNK
  · exact (stepPrefixSeq_eq_of_le_mul hD g ϑ₀ U₀ hKN (le_stepIdx_mul hD t)).symm
  · exact stepPrefixSeq_eq_of_le_mul hD g ϑ₀ U₀ hNK ht

private lemma continuousOn_gluedU {k c D : ℝ} (hD : 0 < D) {g ϑ₀ U₀ : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) :
    ContinuousOn (gluedU k c D g ϑ₀ U₀) (Ici (-D)) := by
  intro t ht
  let N : ℕ := Nat.floor (max 0 t / D) + 2
  have htN : t < N * D := by
    have h1 := le_stepIdx_mul hD t
    have h2 : ((Nat.floor (max 0 t / D) + 1 : ℕ) : ℝ) * D < (N : ℝ) * D := by
      dsimp only [N]; push_cast; nlinarith
    linarith
  have hcontN := continuousOn_stepPrefixSeq (k := k) (c := c) (ϑ₀ := ϑ₀) hD hg hU₀ N
  have hcongr : EqOn (gluedU k c D g ϑ₀ U₀) (stepPrefixSeq k c D g ϑ₀ U₀ N) (Icc (-D) (N * D)) :=
    fun _ hs ↦ gluedU_eq_stepPrefixSeq hD g ϑ₀ U₀ N hs.2
  exact ((hcontN t ⟨ht, htN.le⟩).congr hcongr (hcongr ⟨ht, htN.le⟩)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsWithin_Ici_lt htN)

private lemma gluedTheta_eqOn_Ici (D : ℝ) (ϑ₀ U : ℝ → ℝ) :
    EqOn (gluedTheta D ϑ₀ U) (fun s ↦ ϑ₀ 0 + ∫ σ in (-D)..(s - D), U σ) (Ici 0) :=
  fun _ hs ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hpos
    · simp only [gluedTheta, le_refl, ↓reduceIte, zero_sub, intervalIntegral.integral_same,
        add_zero]
    · simp only [gluedTheta, not_le.mpr hpos, ↓reduceIte]

private lemma continuousOn_gluedTheta {D : ℝ} (hD : 0 ≤ D) {ϑ₀ U : ℝ → ℝ}
    (hϑ₀ : ContinuousOn ϑ₀ (Icc (-D) 0)) (hU : ContinuousOn U (Ici (-D))) :
    ContinuousOn (gluedTheta D ϑ₀ U) (Ici (-D)) := by
  have h_left : ContinuousOn (gluedTheta D ϑ₀ U) (Icc (-D) 0) :=
    hϑ₀.congr fun _ ht ↦ by simp only [gluedTheta, ht.2, ↓reduceIte]
  have h_right : ContinuousOn (gluedTheta D ϑ₀ U) (Ici 0) := by
    refine ContinuousOn.congr (fun t ht ↦ ?_) (gluedTheta_eqOn_Ici D ϑ₀ U)
    have hprim := continuousOn_primitive_Icc' (by linarith [mem_Ici.mp ht] : -D ≤ t + 1)
      (hU.mono Icc_subset_Ici_self)
    have hmaps : MapsTo (fun s : ℝ ↦ s - D) (Icc 0 (t + 1)) (Icc (-D) (t + 1)) :=
      fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ((continuousOn_const.add (hprim.comp (continuous_id.sub continuous_const).continuousOn
      hmaps)) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_lt (by linarith))
  rw [← Icc_union_Ici_eq_Ici (neg_nonpos.mpr hD)]
  exact h_left.union_of_isClosed h_right isClosed_Icc isClosed_Ici

private lemma hasDerivWithinAt_gluedTheta {D : ℝ} (hD : 0 ≤ D) {ϑ₀ U : ℝ → ℝ}
    (hU : ContinuousOn U (Ici (-D))) {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (gluedTheta D ϑ₀ U) (U (t - D)) (Ici 0) t := by
  have hmaps : MapsTo (fun s : ℝ ↦ s - D) (Icc 0 (t + 1)) (Icc (-D) (t + 1)) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hQ : HasDerivWithinAt (fun s ↦ ϑ₀ 0 + ∫ σ in (-D)..(s - D), U σ)
      (U (t - D)) (Icc 0 (t + 1)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      ((hasDerivWithinAt_integral_Icc' (hU.mono Icc_subset_Ici_self)
        (hmaps ⟨ht, by linarith⟩)).comp t
        ((hasDerivWithinAt_id t (Icc 0 (t + 1))).sub_const D) hmaps).const_add (ϑ₀ 0)
  have h_eq := gluedTheta_eqOn_Ici D ϑ₀ U
  exact (hQ.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_lt (by linarith))).congr
    h_eq (h_eq ht)

private lemma hasDerivAt_step_gluedU {k c D : ℝ} (hD : 0 < D) {g ϑ₀ U₀ : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) (m : ℕ)
    {t : ℝ} (ht : t ∈ Icc (m * D) ((m + 1) * D)) :
    let U := gluedU k c D g ϑ₀ U₀
    let ϑ := gluedTheta D ϑ₀ U
    let v_m := stepDuhamelSol k c (m * D) ((m + 1) * D)
      (stepPrefixSeq k c D g ϑ₀ U₀ m (m * D))
      (stepForcing k c D (ϑ₀ 0) g (stepPrefixSeq k c D g ϑ₀ U₀ m) m)
    EqOn U v_m (Icc (m * D) ((m + 1) * D)) ∧
      HasDerivAt v_m (-c * U t - c * k * (ϑ t + (∫ σ in (t - D)..t, U σ) + g t)) t := by
  intro U ϑ v_m
  have hab : m * D ≤ (m + 1) * D := by nlinarith
  have hm0 : 0 ≤ (m : ℝ) * D := by positivity
  have hf_cont : ContinuousOn
      (stepForcing k c D (ϑ₀ 0) g (stepPrefixSeq k c D g ϑ₀ U₀ m) m)
      (Icc (m * D) ((m + 1) * D)) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_const).add
      (hg.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hm0))))
  have h_eq : EqOn U v_m (Icc (m * D) ((m + 1) * D)) := fun _ hs ↦ by
    dsimp only [U]
    rw [gluedU_eq_stepPrefixSeq hD g ϑ₀ U₀ (m + 1) (by push_cast; exact hs.2)]
    exact stepPrefixSeq_succ_eq_stepDuhamel g ϑ₀ U₀ m hs.1
  have hU_Icc : ContinuousOn U (Icc (-D) t) :=
    (continuousOn_gluedU hD hg hU₀).mono Icc_subset_Ici_self
  have hint_prefix : ∫ σ in (-D)..(m * D), U σ =
      ∫ σ in (-D)..(m * D), stepPrefixSeq k c D g ϑ₀ U₀ m σ := by
    refine intervalIntegral.integral_congr fun _ hσ ↦ ?_
    rw [uIcc_of_le (by linarith)] at hσ; exact gluedU_eq_stepPrefixSeq hD g ϑ₀ U₀ m hσ.2
  have hint_step : ∫ s in (m * D)..t, v_m s = ∫ s in (m * D)..t, U s := by
    refine intervalIntegral.integral_congr fun _ hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; exact (h_eq ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hd : HasDerivAt v_m (-c * v_m t - c * k * (∫ s in (m * D)..t, v_m s) +
      stepForcing k c D (ϑ₀ 0) g (stepPrefixSeq k c D g ϑ₀ U₀ m) m t) t :=
    hasDerivAt_stepDuhamelSol hab hf_cont ht
  refine ⟨h_eq, hd.congr_deriv ?_⟩
  have hpred : ϑ t + (∫ σ in (t - D)..t, U σ) =
      ϑ₀ 0 + (∫ σ in (-D)..(m * D), stepPrefixSeq k c D g ϑ₀ U₀ m σ) +
        (∫ s in (m * D)..t, U s) := by
    have ht0 : 0 ≤ t := hm0.trans ht.1
    dsimp only [ϑ]
    rw [gluedTheta_eqOn_Ici D ϑ₀ U ht0, add_assoc,
      integral_add_adjacent_Icc' (by linarith) (by linarith) hU_Icc,
      ← integral_add_adjacent_Icc' (by linarith) ht.1 hU_Icc, hint_prefix, add_assoc]
  rw [← h_eq ht, hint_step]; dsimp only [stepForcing]; rw [hpred]; ring

private lemma hasDerivWithinAt_gluedU {k c D : ℝ} (hD : 0 < D) {g ϑ₀ U₀ : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0))
    {t : ℝ} (ht : t ∈ Ici 0) :
    let U := gluedU k c D g ϑ₀ U₀
    let ϑ := gluedTheta D ϑ₀ U
    HasDerivWithinAt U
      (-c * U t - c * k * (ϑ t + (∫ σ in (t - D)..t, U σ) + g t)) (Ici 0) t := by
  intro U ϑ
  let rhs : ℝ → ℝ := fun s ↦ -c * U s - c * k * (ϑ s + (∫ σ in (s - D)..s, U σ) + g s)
  let m : ℕ := Nat.floor (t / D)
  have hm_le : (m : ℝ) * D ≤ t := (le_div_iff₀ hD).mp (Nat.floor_le (div_nonneg ht hD.le))
  have ht_lt : t < ((m : ℝ) + 1) * D := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one (t / D))
  have ht_Icc : t ∈ Icc ((m : ℝ) * D) (((m : ℝ) + 1) * D) := ⟨hm_le, ht_lt.le⟩
  obtain ⟨h_eq_m, hd_m⟩ := hasDerivAt_step_gluedU hD hg hU₀ m ht_Icc
  rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
  · rcases m with _ | n
    · have ht0 : t = 0 := by simpa using hm_eq.symm
      subst ht0
      exact (hd_m.hasDerivWithinAt.congr h_eq_m (h_eq_m ht_Icc)).mono_of_mem_nhdsWithin
        (by simpa using Icc_mem_nhdsWithin_Ici_lt hD)
    · have ht_eq : t = ((n : ℝ) + 1) * D := by rw [← hm_eq]; push_cast; ring
      have ht_prev : t ∈ Icc ((n : ℝ) * D) (((n : ℝ) + 1) * D) :=
        ⟨by rw [ht_eq]; nlinarith, ht_eq.le⟩
      obtain ⟨h_eq_prev, hd_prev⟩ := hasDerivAt_step_gluedU hD hg hU₀ n ht_prev
      have h_left : HasDerivWithinAt U (rhs t) (Iic t) t := by
        have h_eq_Iic : Icc ((n : ℝ) * D) (((n : ℝ) + 1) * D) = Icc ((n : ℝ) * D) t := by rw [ht_eq]
        exact (hd_prev.hasDerivWithinAt.congr h_eq_prev (h_eq_prev ht_prev)).mono_of_mem_nhdsWithin
          (h_eq_Iic ▸ Icc_mem_nhdsWithin_Iic_gt (by rw [ht_eq]; nlinarith))
      have h_right : HasDerivWithinAt U (rhs t) (Ici t) t := by
        have ht_eq' : ((n + 1 : ℕ) : ℝ) * D = t := by push_cast; exact ht_eq.symm
        have h_eq_Ici : Icc (((n + 1 : ℕ) : ℝ) * D) ((((n + 1 : ℕ) : ℝ) + 1) * D) =
            Icc t ((((n + 1 : ℕ) : ℝ) + 1) * D) := by rw [ht_eq']
        exact (hd_m.hasDerivWithinAt.congr h_eq_m (h_eq_m ht_Icc)).mono_of_mem_nhdsWithin
          (h_eq_Ici ▸ Icc_mem_nhdsWithin_Ici_lt (by rw [ht_eq]; push_cast; nlinarith))
      exact (hasDerivWithinAt_univ.mp
        (by rw [← Iic_union_Ici]; exact h_left.union h_right)).hasDerivWithinAt
  · exact (hd_m.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hm_lt ht_lt) fun _ hs ↦
        h_eq_m ⟨hs.1.le, hs.2.le⟩)).hasDerivWithinAt

/-- **Global uniqueness** for filtered predictor solutions for any delay $D \ge 0$. -/
theorem eqOn_of_isFilteredPredictorSol {D : ℝ} (hD : 0 ≤ D) (k c : ℝ) (g : ℝ → ℝ)
    {ϑ₁ U₁ ϑ₂ U₂ : ℝ → ℝ} (h1 : IsFilteredPredictorSol D k c g ϑ₁ U₁)
    (h2 : IsFilteredPredictorSol D k c g ϑ₂ U₂)
    (hϑ0 : ϑ₁ 0 = ϑ₂ 0) (hU0 : EqOn U₁ U₂ (Icc (-D) 0)) :
    EqOn ϑ₁ ϑ₂ (Ici 0) ∧ EqOn U₁ U₂ (Ici (-D)) := by
  let δU : ℝ → ℝ := fun t ↦ U₁ t - U₂ t
  have hδU_cont : ContinuousOn δU (Ici (-D)) := h1.continuousOn_U.sub h2.continuousOn_U
  have h_step_zero : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (∀ t ∈ Icc (-D) a, δU t = 0) →
      ∀ t ∈ Icc a b, δU t = 0 := by
    intro a b ha0 hab h_prev
    let I : ℝ → ℝ := fun t ↦ ∫ s in a..t, δU s
    have hsub_ab : Icc a b ⊆ Ici (-D) :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith))
    have hI_deriv : ∀ t ∈ Ioo a b, HasDerivAt I (δU t) t := fun t ht ↦
      (hasDerivWithinAt_integral_Icc' (hδU_cont.mono hsub_ab)
        ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hδU_deriv : ∀ t ∈ Ioo a b, HasDerivAt δU (-c * δU t - c * k * I t) t := fun t ht ↦ by
      have ht0 : 0 ≤ t := ha0.trans ht.1.le
      have hnhds : Ici 0 ∈ 𝓝 t := Ici_mem_nhds (ha0.trans_lt ht.1)
      have hpred1 : ϑ₁ t + ∫ σ in (t - D)..t, U₁ σ = ϑ₁ 0 + ∫ σ in (-D)..t, U₁ σ := by
        rw [h1.ϑ_eq_add_integral ht0, add_assoc, integral_add_adjacent_Icc' (by linarith)
          (by linarith) (h1.continuousOn_U.mono Icc_subset_Ici_self)]
      have hpred2 : ϑ₂ t + ∫ σ in (t - D)..t, U₂ σ = ϑ₂ 0 + ∫ σ in (-D)..t, U₂ σ := by
        rw [h2.ϑ_eq_add_integral ht0, add_assoc, integral_add_adjacent_Icc' (by linarith)
          (by linarith) (h2.continuousOn_U.mono Icc_subset_Ici_self)]
      have hint_sub : (∫ σ in (-D)..t, U₁ σ) - (∫ σ in (-D)..t, U₂ σ) =
          ∫ σ in (-D)..t, δU σ :=
        (intervalIntegral.integral_sub
          (integrable_Icc' (by linarith) (h1.continuousOn_U.mono Icc_subset_Ici_self))
          (integrable_Icc' (by linarith) (h2.continuousOn_U.mono Icc_subset_Ici_self))).symm
      have hint_split : (∫ σ in (-D)..a, δU σ) + I t = ∫ σ in (-D)..t, δU σ :=
        integral_add_adjacent_Icc' (by linarith) ht.1.le (hδU_cont.mono Icc_subset_Ici_self)
      have hint_prev : ∫ σ in (-D)..a, δU σ = 0 := by
        rw [← intervalIntegral.integral_zero (a := -D) (b := a)]
        refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
        rw [uIcc_of_le (by linarith)] at hσ; exact h_prev σ hσ
      refine ((h1.hasDerivWithinAt_U t ht0).hasDerivAt hnhds |>.sub
        ((h2.hasDerivWithinAt_U t ht0).hasDerivAt hnhds)).congr_deriv ?_
      have hdiff : (ϑ₁ t + (∫ σ in (t - D)..t, U₁ σ) + g t) -
          (ϑ₂ t + (∫ σ in (t - D)..t, U₂ σ) + g t) = I t := by
        rw [hpred1, hpred2, hϑ0]; linarith
      linear_combination -(c * k) * hdiff
    exact fun t ht ↦ (step_linear_integral_ode_uniqueness hab
      (continuousOn_primitive_Icc' hab (hδU_cont.mono hsub_ab)) (hδU_cont.mono hsub_ab)
      intervalIntegral.integral_same (h_prev a ⟨by linarith, le_rfl⟩)
      hI_deriv hδU_deriv t ht).2
  have hU_eq : EqOn U₁ U₂ (Ici (-D)) := by
    intro t ht; rw [← sub_eq_zero]; change δU t = 0
    rcases le_total t 0 with ht0 | ht0
    · exact sub_eq_zero.mpr (hU0 ⟨ht, ht0⟩)
    · rcases hD.eq_or_lt with rfl | hD_pos
      · exact h_step_zero 0 t le_rfl ht0
          (fun _ hs ↦ sub_eq_zero.mpr (hU0 ⟨by simpa using hs.1, hs.2⟩)) t ⟨ht0, le_rfl⟩
      · have hm_zero : ∀ m : ℕ, ∀ s ∈ Icc (-D) (m * D), δU s = 0 := by
          intro m; induction m with
          | zero => intro _ hs; simp only [Nat.cast_zero,
            zero_mul] at hs; exact sub_eq_zero.mpr (hU0 hs)
          | succ m ih =>
            intro s hs; rcases le_total s (m * D) with hsm | hms
            · exact ih s ⟨hs.1, hsm⟩
            · exact h_step_zero (m * D) ((m + 1) * D) (by positivity) (by nlinarith) ih s
                ⟨hms, by push_cast at hs; exact hs.2⟩
        let m : ℕ := Nat.floor (t / D) + 1
        have htm : t ≤ m * D := by
          dsimp only [m]; push_cast
          exact ((div_lt_iff₀ hD_pos).mp (Nat.lt_floor_add_one (t / D))).le
        exact hm_zero m t ⟨ht, htm⟩
  refine ⟨fun t ht ↦ ?_, hU_eq⟩
  rw [h1.ϑ_eq_add_integral ht, h2.ϑ_eq_add_integral ht, hϑ0]
  congr 1; refine intervalIntegral.integral_congr fun _ hσ ↦ ?_
  rw [uIcc_of_le (by linarith [mem_Ici.mp ht])] at hσ; exact hU_eq hσ.1

/-- **Global existence and uniqueness by the method of steps** for positive delay $D > 0$. -/
theorem existsUnique_filteredPredictorSol_of_pos_delay {D : ℝ} (hD : 0 < D) (k c : ℝ)
    {g ϑ₀ U₀ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hϑ₀ : ContinuousOn ϑ₀ (Icc (-D) 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) :
    ∃ ϑ U : ℝ → ℝ, EqOn ϑ ϑ₀ (Icc (-D) 0) ∧ EqOn U U₀ (Icc (-D) 0) ∧
      ContinuousOn ϑ (Ici (-D)) ∧ ContinuousOn U (Ici (-D)) ∧
      IsFilteredPredictorSol D k c g ϑ U ∧
      ∀ ϑ' U' : ℝ → ℝ, EqOn ϑ' ϑ₀ (Icc (-D) 0) → EqOn U' U₀ (Icc (-D) 0) →
        IsFilteredPredictorSol D k c g ϑ' U' → EqOn ϑ' ϑ (Ici (-D)) ∧ EqOn U' U (Ici (-D)) := by
  let U := gluedU k c D g ϑ₀ U₀
  let ϑ := gluedTheta D ϑ₀ U
  have hU_init : EqOn U U₀ (Icc (-D) 0) := fun _ ht ↦
    gluedU_eq_stepPrefixSeq hD g ϑ₀ U₀ 0 (by simpa using ht.2)
  have hϑ_init : EqOn ϑ ϑ₀ (Icc (-D) 0) := fun _ ht ↦ by
    simp only [ϑ, gluedTheta, ht.2, ↓reduceIte]
  have hU_cont : ContinuousOn U (Ici (-D)) := continuousOn_gluedU hD hg hU₀
  have hϑ_cont : ContinuousOn ϑ (Ici (-D)) := continuousOn_gluedTheta hD.le hϑ₀ hU_cont
  have hsol : IsFilteredPredictorSol D k c g ϑ U :=
    ⟨hϑ_cont.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hD.le)), hU_cont,
      fun _ ht ↦ hasDerivWithinAt_gluedTheta hD.le hU_cont ht,
      fun _ ht ↦ hasDerivWithinAt_gluedU hD hg hU₀ ht⟩
  refine ⟨ϑ, U, hϑ_init, hU_init, hϑ_cont, hU_cont, hsol, fun ϑ' U' hϑ' hU' hsol' ↦ ?_⟩
  have h0 : ϑ' 0 = ϑ 0 :=
    (hϑ' ⟨neg_nonpos.mpr hD.le, le_rfl⟩).trans (hϑ_init ⟨neg_nonpos.mpr hD.le, le_rfl⟩).symm
  obtain ⟨hϑ_Ici0, hU_Ici⟩ := eqOn_of_isFilteredPredictorSol hD.le k c g hsol' hsol h0
    fun _ ht ↦ (hU' ht).trans (hU_init ht).symm
  refine ⟨fun t ht ↦ ?_, hU_Ici⟩
  rcases le_total t 0 with ht0 | ht0
  · exact (hϑ' ⟨ht, ht0⟩).trans (hϑ_init ⟨ht, ht0⟩).symm
  · exact hϑ_Ici0 ht0

/-- **Global existence** of a continuous filtered predictor solution for positive delay $D > 0$. -/
theorem exists_filteredPredictorSol_of_pos_delay {D : ℝ} (hD : 0 < D) (k c : ℝ)
    {g ϑ₀ U₀ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hϑ₀ : ContinuousOn ϑ₀ (Icc (-D) 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) :
    ∃ ϑ U : ℝ → ℝ, EqOn ϑ ϑ₀ (Icc (-D) 0) ∧ EqOn U U₀ (Icc (-D) 0) ∧
      ContinuousOn ϑ (Ici (-D)) ∧ ContinuousOn U (Ici (-D)) ∧
      IsFilteredPredictorSol D k c g ϑ U := by
  obtain ⟨ϑ, U, h1, h2, h3, h4, h5, _⟩ :=
    existsUnique_filteredPredictorSol_of_pos_delay hD k c hg hϑ₀ hU₀
  exact ⟨ϑ, U, h1, h2, h3, h4, h5⟩

/-- **Global existence and uniqueness** for $D > 0$ specified by a scalar initial plant value
$\vartheta_0 \in \mathbb{R}$ and continuous initial actuator history $U_0$ on $[-D, 0]$. -/
theorem existsUnique_filteredPredictorSol_of_pos_delay_initVal {D : ℝ} (hD : 0 < D) (k c : ℝ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (ϑ₀ : ℝ)
    {U₀ : ℝ → ℝ} (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) :
    ∃ ϑ U : ℝ → ℝ, ϑ 0 = ϑ₀ ∧ EqOn U U₀ (Icc (-D) 0) ∧
      ContinuousOn ϑ (Ici 0) ∧ ContinuousOn U (Ici (-D)) ∧
      IsFilteredPredictorSol D k c g ϑ U ∧
      ∀ ϑ' U' : ℝ → ℝ, ϑ' 0 = ϑ₀ → EqOn U' U₀ (Icc (-D) 0) →
        IsFilteredPredictorSol D k c g ϑ' U' → EqOn ϑ' ϑ (Ici 0) ∧ EqOn U' U (Ici (-D)) := by
  obtain ⟨ϑ, U, hϑ_init, hU_init, _, hU_cont, hsol, _⟩ :=
    existsUnique_filteredPredictorSol_of_pos_delay hD k c hg (continuousOn_const (c := ϑ₀)) hU₀
  have hϑ0 : ϑ 0 = ϑ₀ := hϑ_init ⟨neg_nonpos.mpr hD.le, le_rfl⟩
  refine ⟨ϑ, U, hϑ0, hU_init, hsol.continuousOn_ϑ, hU_cont, hsol, fun ϑ' U' hϑ' hU' hsol' ↦ ?_⟩
  exact eqOn_of_isFilteredPredictorSol hD.le k c g hsol' hsol (hϑ'.trans hϑ0.symm)
    fun _ ht ↦ (hU' ht).trans (hU_init ht).symm

private lemma stepDuhamelSol_zero_congr {k c u₀ : ℝ} {f : ℝ → ℝ} {T₁ T₂ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ T₁) (ht2 : t ≤ T₂) :
    stepDuhamelSol k c 0 T₁ u₀ f t = stepDuhamelSol k c 0 T₂ u₀ f t := by
  simp only [stepDuhamelSol]; congr 3
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht0] at hs
  rw [min_eq_right (hs.2.trans ht1), max_eq_right hs.1,
    min_eq_right (hs.2.trans ht2), max_eq_right hs.1]

private lemma exists_filteredPredictorSol_zero_delay (k c : ℝ) {g ϑ₀ U₀ : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) :
    ∃ ϑ U : ℝ → ℝ, EqOn ϑ ϑ₀ (Icc (-0) 0) ∧ EqOn U U₀ (Icc (-0) 0) ∧
      ContinuousOn ϑ (Ici (-0)) ∧ ContinuousOn U (Ici (-0)) ∧
      IsFilteredPredictorSol 0 k c g ϑ U := by
  let f₀ : ℝ → ℝ := fun s ↦ -c * k * (ϑ₀ 0 + g s)
  let U : ℝ → ℝ := fun t ↦ stepDuhamelSol k c 0 (max 0 t + 1) (U₀ 0) f₀ t
  let ϑ : ℝ → ℝ := fun t ↦ ϑ₀ 0 + ∫ s in (0 : ℝ)..t, U s
  have hU_eq : ∀ T ≥ 0, EqOn U (stepDuhamelSol k c 0 (T + 1) (U₀ 0) f₀) (Icc 0 T) :=
    fun T _ t ht ↦ stepDuhamelSol_zero_congr ht.1 (by linarith [le_max_right 0 t])
      (by linarith [ht.2])
  have hf_cont : ∀ T ≥ 0, ContinuousOn f₀ (Icc 0 T) := fun T _ ↦
    continuousOn_const.mul (continuousOn_const.add (hg.mono Icc_subset_Ici_self))
  have hU_init : EqOn U U₀ (Icc (-0) 0) := fun t ht ↦ by
    obtain rfl : t = 0 := le_antisymm ht.2 (by simpa using ht.1); simp only [U, stepDuhamelSol_left]
  have hϑ_init : EqOn ϑ ϑ₀ (Icc (-0) 0) := fun t ht ↦ by
    obtain rfl : t = 0 := le_antisymm ht.2 (by simpa using ht.1)
    simp only [ϑ, intervalIntegral.integral_same, add_zero]
  have hU_cont : ContinuousOn U (Ici (-0)) := by
    rw [neg_zero]; intro t ht; have ht0 : 0 ≤ t := ht
    have hcont : ContinuousOn (stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀) (Icc 0 (t + 2)) :=
      (continuous_stepDuhamelSol (by linarith) (hf_cont (t + 2) (by linarith))).continuousOn
    have hcongr : EqOn U (stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀) (Icc 0 (t + 1)) := by
      simpa only [add_assoc, one_add_one_eq_two] using hU_eq (t + 1) (by linarith)
    exact (((hcont.mono (Icc_subset_Icc_right (by linarith))) t ⟨ht0, by linarith⟩).congr
      hcongr (hcongr ⟨ht0, by linarith⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_lt (by linarith))
  have hU_cont0 : ContinuousOn U (Ici 0) := by simpa only [neg_zero] using hU_cont
  have hϑ_cont : ContinuousOn ϑ (Ici (-0)) := by
    rw [neg_zero]; intro t ht
    have hp := continuousOn_primitive_Icc' (by linarith [mem_Ici.mp ht] : (0 : ℝ) ≤ t + 1)
      (hU_cont0.mono Icc_subset_Ici_self)
    exact (continuousOn_const.add hp t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_lt (by linarith))
  have hϑ_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt ϑ (U (t - 0)) (Ici 0) t := fun t ht ↦ by
    have hd := (hasDerivWithinAt_integral_Icc' (hU_cont0.mono Icc_subset_Ici_self)
      (⟨ht, by linarith⟩ : t ∈ Icc 0 (t + 1))).const_add (ϑ₀ 0)
    simpa only [sub_zero] using hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_lt (by linarith))
  have hU_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt U
      (-c * U t - c * k * (ϑ t + (∫ σ in (t - 0)..t, U σ) + g t)) (Ici 0) t := fun t ht ↦ by
    have ht0 : 0 ≤ t := ht
    have hcongr : EqOn U (stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀) (Icc 0 (t + 1)) := by
      simpa only [add_assoc, one_add_one_eq_two] using hU_eq (t + 1) (by linarith)
    have hd : HasDerivWithinAt (stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀)
        (-c * stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀ t -
          c * k * (∫ s in 0..t, stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀ s) + f₀ t)
        (Icc 0 (t + 2)) t :=
      (hasDerivAt_stepDuhamelSol (by linarith) (hf_cont (t + 2) (by linarith))
        ⟨ht0, by linarith⟩).hasDerivWithinAt
    refine (((hd.mono (Icc_subset_Icc_right (by linarith))).congr
      hcongr (hcongr ⟨ht0, by linarith⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsWithin_Ici_lt (by linarith))).congr_deriv ?_
    have hint : ∫ s in 0..t, stepDuhamelSol k c 0 (t + 2) (U₀ 0) f₀ s = ∫ s in 0..t, U s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht0] at hs; exact (hcongr ⟨hs.1, hs.2.trans (by linarith)⟩).symm
    rw [← hcongr ⟨ht0, by linarith⟩, hint]
    simp only [ϑ, f₀, sub_zero, intervalIntegral.integral_same, add_zero]; ring
  exact ⟨ϑ, U, hϑ_init, hU_init, hϑ_cont, hU_cont,
    ⟨by simpa only [neg_zero] using hϑ_cont, hU_cont, hϑ_deriv, hU_deriv⟩⟩

/-- **Unified global existence and uniqueness** for filtered predictor feedback ODEs for arbitrary
nonnegative delay $D \ge 0$ (covering both $D = 0$ and $D > 0$). -/
theorem existsUnique_filteredPredictorSol {D : ℝ} (hD : 0 ≤ D) (k c : ℝ)
    {g ϑ₀ U₀ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hϑ₀ : ContinuousOn ϑ₀ (Icc (-D) 0)) (hU₀ : ContinuousOn U₀ (Icc (-D) 0)) :
    ∃ ϑ U : ℝ → ℝ, EqOn ϑ ϑ₀ (Icc (-D) 0) ∧ EqOn U U₀ (Icc (-D) 0) ∧
      ContinuousOn ϑ (Ici (-D)) ∧ ContinuousOn U (Ici (-D)) ∧
      IsFilteredPredictorSol D k c g ϑ U ∧
      ∀ ϑ' U' : ℝ → ℝ, EqOn ϑ' ϑ₀ (Icc (-D) 0) → EqOn U' U₀ (Icc (-D) 0) →
        IsFilteredPredictorSol D k c g ϑ' U' → EqOn ϑ' ϑ (Ici (-D)) ∧ EqOn U' U (Ici (-D)) := by
  rcases hD.eq_or_lt with rfl | hD_pos
  · obtain ⟨ϑ, U, hϑ_init, hU_init, hϑ_cont, hU_cont, hsol⟩ :=
      exists_filteredPredictorSol_zero_delay k c hg
    refine ⟨ϑ, U, hϑ_init, hU_init, hϑ_cont, hU_cont, hsol, fun ϑ' U' hϑ' hU' hsol' ↦ ?_⟩
    have h0 : ϑ' 0 = ϑ 0 :=
      (hϑ' ⟨by norm_num, le_rfl⟩).trans (hϑ_init ⟨by norm_num, le_rfl⟩).symm
    obtain ⟨h1, h2⟩ := eqOn_of_isFilteredPredictorSol le_rfl k c g hsol' hsol h0
      fun _ ht ↦ (hU' ht).trans (hU_init ht).symm
    exact ⟨by simpa only [neg_zero] using h1, h2⟩
  · exact existsUnique_filteredPredictorSol_of_pos_delay hD_pos k c hg hϑ₀ hU₀

/-- **Positive-delay exponential decay witness** ($D = 1, k = 1, c = 8 > c_{\mathrm{crit}}(1, 1)$)
constructed from nonzero constant initial history $\vartheta_0 \equiv 1, U_0 \equiv 1$ on
$[-1, 0]$. -/
theorem filteredPredictorSol_pos_delay_witness :
    criticalPredictorCutoff 1 1 < 8 ∧
      ∃ ϑ U : ℝ → ℝ, EqOn ϑ (fun _ ↦ 1) (Icc (-1) 0) ∧ EqOn U (fun _ ↦ 1) (Icc (-1) 0) ∧
        ContinuousOn ϑ (Ici (-1)) ∧ ContinuousOn U (Ici (-1)) ∧
        IsFilteredPredictorSol 1 1 8 0 ϑ U ∧
        predictorStateNormSq 1 (ϑ 0) (fun x ↦ U (x - 1)) (U 0) = 3 ∧
        ∀ t ≥ 0,
          Real.sqrt (predictorStateNormSq 1 (ϑ t) (fun x ↦ U (t + x - 1)) (U t)) ≤
            Real.sqrt (predictorLyapunovUpper 1 1 / predictorLyapunovLower 1 1) *
              Real.exp (-(predictorDecayRate 1 1 8 / 2) * t) * Real.sqrt 3 := by
  have hcut : criticalPredictorCutoff 1 1 < 8 := by
    rw [criticalPredictorCutoff_eq zero_lt_one zero_le_one]
    have hexp : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    norm_num; linarith
  obtain ⟨ϑ, U, hϑ_init, hU_init, hϑ_cont, hU_cont, hsol, _⟩ :=
    existsUnique_filteredPredictorSol_of_pos_delay (D := 1) zero_lt_one 1 8 (g := 0)
      continuousOn_const (continuousOn_const (c := (1 : ℝ))) (continuousOn_const (c := (1 : ℝ)))
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have hS0 : predictorStateNormSq 1 (ϑ 0) (fun x ↦ U (x - 1)) (U 0) = 3 := by
    have hint : ∫ x in (0 : ℝ)..1, U (x - 1) ^ 2 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [hU_init ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    rw [predictorStateNormSq_def, hϑ_init h0_mem, hU_init h0_mem, hint,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  refine ⟨hcut, ϑ, U, hϑ_init, hU_init, hϑ_cont, hU_cont, hsol, hS0, fun t ht ↦ ?_⟩
  have hdec := predictorStateNorm_exp_decay_of_unperturbed hsol zero_le_one zero_lt_one hcut ht
  rwa [hS0] at hdec

end GlobalExistence

end ODE
