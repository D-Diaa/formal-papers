module

public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Indicator

/-!
# Green's Integral Operator and Whole-Line Mild Solutions on $C_b(\mathbb{R}, X)$

This module develops the mild variation-of-constants solution predicate on the Banach space
$C_b(\mathbb{R}, X)$ of bounded continuous functions, measurability and continuity infrastructure
for evolution-family mild solutions, the improper Green's integral operator associated to a uniform
exponential dichotomy on $\mathbb{R}$, and the forward implication (necessity) showing that a
uniform exponential dichotomy implies unique bounded continuous mild solvability for every forcing
$y \in C_b(\mathbb{R}, X)$.

## Main declarations

- `Dynamics.IsMildWholeLineSol`: predicate asserting that $x : \mathbb{R} \to_b X$ satisfies
  $x(t) = T(t, s) x(s) + \int_s^t T(t, r) y(r)\,\mathrm{d}r$ for all $s \le t$ in $\mathbb{R}$.
- `Dynamics.IsAdmissibleOnBCF`: admissibility predicate asserting that for every bounded continuous
  forcing function $y \in C_b(\mathbb{R}, X)$ there exists a unique $x \in C_b(\mathbb{R}, X)$
  satisfying `IsMildWholeLineSol T y x`.
- `Dynamics.greenOpFun`: Green's integral operator formula
  $t \mapsto \int_{-\infty}^t T(t, r) P(r) y(r)\,\mathrm{d}r
  - \int_t^{\infty} T_{\mathrm{back}}(t, r) y(r)\,\mathrm{d}r$.
- `Dynamics.integrableOn_Ioc_evol_apply`, `Dynamics.intervalIntegrable_evol_apply`,
  `Dynamics.continuous_of_isMildWholeLineSol`: integrability of $r \mapsto T(t, r) y(r)$ and
  continuity of any bounded-growth mild solution on $\mathbb{R}$.
- `Dynamics.HasUniformContMuDichotomyOn.isAdmissibleOnBCF`: a uniform exponential dichotomy on
  $\mathbb{R}$ implies admissibility on $C_b(\mathbb{R}, X)$.
- `Dynamics.greenSolFun`, `Dynamics.greenSolCLM`: the bounded linear Green solution operator on
  $C_b(\mathbb{R}, X)$ sending forcing $y$ to its unique mild solution.
- `Dynamics.tentScalar`, `Dynamics.tentForcingFun`, `Dynamics.tentForcingBCF`: continuous
  tent-supported forcing helpers for splitting stable and unstable subspaces.
- `Dynamics.isMildWholeLineSol_expContractionEvol_zero`,
  `Dynamics.not_isMildWholeLineSol_id_zero_const`,
  `Dynamics.isAdmissibleOnBCF_expContractionEvol`, `Dynamics.not_isAdmissibleOnBCF_id`,
  `Dynamics.exists_nontrivial_isAdmissibleOnBCF`,
  `Dynamics.exists_nontrivial_not_isAdmissibleOnBCF`: `[Nontrivial]` positive and negative witnesses
  for `IsMildWholeLineSol` and `IsAdmissibleOnBCF`.
-/

@[expose] public section

open BoundedContinuousFunction Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section Defs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Whole-line mild solution predicate for $x, y : \mathbb{R} \to_b X$: for all $s \le t$ in
$\mathbb{R}$, $x(t) = T(t, s) x(s) + \int_s^t T(t, r) y(r)\,\mathrm{d}r$. -/
def IsMildWholeLineSol (T : ℝ → ℝ → X →L[ℝ] X) (y x : ℝ →ᵇ X) : Prop :=
  ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, T t r (y r)

lemma isMildWholeLineSol_def (T : ℝ → ℝ → X →L[ℝ] X) (y x : ℝ →ᵇ X) :
    IsMildWholeLineSol T y x =
      (∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, T t r (y r)) := rfl

@[simp, grind =]
lemma isMildWholeLineSol_iff {T : ℝ → ℝ → X →L[ℝ] X} {y x : ℝ →ᵇ X} :
    IsMildWholeLineSol T y x ↔
      ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, T t r (y r) := Iff.rfl

/-- Admissibility on $C_b(\mathbb{R}, X)$: for every bounded continuous function
$y : \mathbb{R} \to_b X$, there exists a unique bounded continuous mild solution
$x : \mathbb{R} \to_b X$ satisfying `IsMildWholeLineSol T y x`. -/
def IsAdmissibleOnBCF (T : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X, IsMildWholeLineSol T y x

lemma isAdmissibleOnBCF_def (T : ℝ → ℝ → X →L[ℝ] X) :
    IsAdmissibleOnBCF T = ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X, IsMildWholeLineSol T y x := rfl

@[simp, grind =]
lemma isAdmissibleOnBCF_iff {T : ℝ → ℝ → X →L[ℝ] X} :
    IsAdmissibleOnBCF T ↔ ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X, IsMildWholeLineSol T y x := Iff.rfl

/-- Pointwise Green's integral operator associated to a projection family $P$:
$$(\mathcal{G} y)(t) = \int_{-\infty}^t T(t, r) P(r) y(r)\,\mathrm{d}r
  - \int_t^{\infty} T_{\mathrm{back}}(t, r) y(r)\,\mathrm{d}r.$$ -/
noncomputable def greenOpFun (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (y : ℝ →ᵇ X) (t : ℝ) : X :=
  (∫ r in Iic t, T t r (P r (y r))) - ∫ r in Ioi t, contEvolBack T P t r (y r)

lemma greenOpFun_def (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (y : ℝ →ᵇ X) (t : ℝ) :
    greenOpFun T P y t =
      (∫ r in Iic t, T t r (P r (y r))) - ∫ r in Ioi t, contEvolBack T P t r (y r) := rfl

@[simp, grind =]
lemma greenOpFun_apply (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (y : ℝ →ᵇ X) (t : ℝ) :
    greenOpFun T P y t =
      (∫ r in Iic t, T t r (P r (y r))) - ∫ r in Ioi t, contEvolBack T P t r (y r) := rfl

end Defs

/-! ### 1. Right-continuity measurability and mild-solution continuity -/

section MeasurabilityAndContinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma stronglyMeasurable_of_continuousWithinAt_Ici {f : ℝ → X}
    (hf : ∀ r : ℝ, ContinuousWithinAt f (Ici r) r) : StronglyMeasurable f := by
  let g : ℕ → ℝ → X := fun n r ↦ (fun m : ℤ ↦ f ((m : ℝ) / (2 : ℝ) ^ n)) ⌈(2 : ℝ) ^ n * r⌉
  have hg_meas : ∀ n, StronglyMeasurable (g n) := fun n ↦
    StronglyMeasurable.comp_measurable (f := fun m : ℤ ↦ f ((m : ℝ) / (2 : ℝ) ^ n))
      StronglyMeasurable.of_discrete (Int.measurable_ceil.comp (measurable_const.mul measurable_id))
  refine stronglyMeasurable_of_tendsto atTop hg_meas (tendsto_pi_nhds.mpr fun r ↦ ?_)
  let φ : ℕ → ℝ := fun n ↦ (⌈(2 : ℝ) ^ n * r⌉ : ℝ) / (2 : ℝ) ^ n
  have hφ_ge : ∀ n, r ≤ φ n := fun n ↦
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Int.le_ceil _)
  have hφ_le : ∀ n, φ n ≤ r + (1 / 2 : ℝ) ^ n := fun n ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc φ n ≤ ((2 : ℝ) ^ n * r + 1) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right (Int.ceil_lt_add_one ((2 : ℝ) ^ n * r)).le h2.le
      _ = r + (1 / 2 : ℝ) ^ n := by rw [add_div, mul_div_cancel_left₀ r h2.ne', one_div_pow]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact (hf r).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hpow) hφ_ge hφ_le, Eventually.of_forall hφ_ge⟩)

omit [NormedSpace ℝ X] in
private lemma continuousWithinAt_right_of_norm_sub_le {g : ℝ → X} {r₀ t C : ℝ}
    (hr₀ : r₀ < t) (hC : 0 ≤ C) {w : ℝ → X} (hw0 : w r₀ = 0)
    (hw_cont : ContinuousWithinAt w (Ici r₀) r₀)
    (hsub : ∀ r ∈ Ico r₀ t, ‖g r - g r₀‖ ≤ C * ‖w r‖) :
    ContinuousWithinAt g (Ici r₀) r₀ := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  have hw_ev : ∀ᶠ r in 𝓝[Ici r₀] r₀, ‖w r‖ < ε / (C + 1) :=
    (show Tendsto (fun r ↦ ‖w r‖) (𝓝[Ici r₀] r₀) (𝓝 0) by simpa [hw0] using hw_cont.tendsto.norm)
      |>.eventually (gt_mem_nhds (div_pos hε hC1))
  have hlt_ev : ∀ᶠ r in 𝓝[Ici r₀] r₀, r ∈ Ico r₀ t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr₀)] with r h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hw_ev.and hlt_ev)
  refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
  obtain ⟨hwnorm, hr_mem⟩ := hball ⟨hdist, hr⟩; rw [dist_eq_norm]
  calc ‖g r - g r₀‖ ≤ C * ‖w r‖ := hsub r hr_mem
    _ ≤ (C + 1) * ‖w r‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hwnorm hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

private lemma stronglyMeasurable_if_lt_of_evol_diff {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {y : ℝ → X} (hy : Continuous y)
    {g : ℝ → X} (t : ℝ) {C : ℝ → ℝ} (hC : ∀ r₀ < t, 0 ≤ C r₀)
    (hsub : ∀ r₀ < t, ∀ r ∈ Ico r₀ t, ‖g r - g r₀‖ ≤ C r₀ * ‖y r - T r r₀ (y r₀)‖) :
    StronglyMeasurable (fun r : ℝ ↦ if r < t then g r else 0) := by
  refine stronglyMeasurable_of_continuousWithinAt_Ici fun r₀ ↦ ?_
  by_cases hr₀ : r₀ < t
  · have hev : (fun r ↦ if r < t then g r else 0) =ᶠ[𝓝[Ici r₀] r₀] g := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr₀)] with r (hr : r < t); simp [hr]
    have hc := hT.continuousOn (mem_univ r₀) (y r₀); rw [univ_inter] at hc
    exact (continuousWithinAt_right_of_norm_sub_le hr₀ (hC r₀ hr₀)
      (by simp [hT.diag (mem_univ r₀)]) (hy.continuousWithinAt.sub (hc r₀ self_mem_Ici))
      (hsub r₀ hr₀)).congr_of_eventuallyEq hev (by simp [hr₀])
  · have hev : (fun r ↦ if r < t then g r else 0) =ᶠ[𝓝[Ici r₀] r₀] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ ≤ r)
      simp [not_lt.mpr ((not_lt.mp hr₀).trans hr)]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hr₀])

private lemma stronglyMeasurable_evol_apply_of_continuous {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    {y : ℝ → X} (hy : Continuous y) (t : ℝ) :
    StronglyMeasurable (fun r : ℝ ↦ if r < t then T t r (y r) else 0) := by
  refine stronglyMeasurable_if_lt_of_evol_diff hT hy t (C := fun r₀ ↦ K * Real.exp (a * (t - r₀)))
    (fun _ _ ↦ mul_nonneg hK (Real.exp_nonneg _)) fun r₀ _ r ⟨hrr₀, hrt⟩ ↦ ?_
  rw [show T t r (y r) - T t r₀ (y r₀) = T t r (y r - T r r₀ (y r₀)) by
    rw [map_sub, hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ r₀) hrr₀ hrt.le]]
  refine (ContinuousLinearMap.le_opNorm (T t r) _).trans
    (mul_le_mul_of_nonneg_right ((hbound t r hrt.le).trans ?_) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith) ha) hK

private lemma stronglyMeasurable_evol_proj_apply {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {P : ℝ → X →L[ℝ] X} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N) {y : ℝ → X} (hy : Continuous y)
    (t : ℝ) : StronglyMeasurable (fun r : ℝ ↦ if r < t then T t r (P r (y r)) else 0) := by
  rcases hdich with ⟨hν, -, hN, -, hcomm, -, hfwd, -⟩
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  refine stronglyMeasurable_if_lt_of_evol_diff hT hy t (C := fun _ ↦ N)
    (fun _ _ ↦ hN0) fun r₀ _ r ⟨hrr₀, hrt⟩ ↦ ?_
  have hid : T t r (P r (y r)) - T t r₀ (P r₀ (y r₀)) =
      ((T t r).comp (P r)) (y r - T r r₀ (y r₀)) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]; congr 1
    have hc := DFunLike.congr_fun (hcomm r (mem_univ r) r₀ (mem_univ r₀) hrr₀).symm (y r₀)
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [hc, hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ r₀) hrr₀ hrt.le]
  rw [hid]
  refine (ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) _).trans
    (mul_le_mul_of_nonneg_right ((hfwd t (mem_univ t) r (mem_univ r) hrt.le).trans ?_)
      (norm_nonneg _))
  rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul]
  exact mul_le_of_le_one_right hN0 (Real.exp_le_one_iff.mpr <|
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrt.le) (neg_nonpos.mpr hν.le))

private lemma stronglyMeasurable_contEvolBack_apply {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {P : ℝ → X →L[ℝ] X} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N) {y : ℝ → X} (hy : Continuous y)
    (t : ℝ) :
    StronglyMeasurable (fun r : ℝ ↦ if t ≤ r then contEvolBack T P t r (y r) else 0) := by
  rcases hdich with ⟨hν, -, hN, hidem, hcomm, hker, -, hbwd⟩
  refine stronglyMeasurable_of_continuousWithinAt_Ici fun r₀ ↦ ?_
  by_cases hr₀ : t ≤ r₀
  · have hev : (fun r ↦ if t ≤ r then contEvolBack T P t r (y r) else 0) =ᶠ[𝓝[Ici r₀] r₀]
        fun r ↦ contEvolBack T P t r (y r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ ≤ r); simp [hr₀.trans hr]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (by simp [hr₀])
    have hN0 : 0 ≤ N := zero_le_one.trans hN
    have hc_ev := hT.continuousOn (mem_univ r₀) (y r₀); rw [univ_inter] at hc_ev
    refine continuousWithinAt_right_of_norm_sub_le (lt_add_one r₀) hN0
      (w := fun r ↦ y r - T r r₀ (y r₀)) (by simp [hT.diag (mem_univ r₀)])
      (hy.continuousWithinAt.sub (hc_ev r₀ self_mem_Ici)) fun r ⟨hrr₀, _⟩ ↦ ?_
    have htr : t ≤ r := hr₀.trans hrr₀
    have hid : contEvolBack T P t r (y r) - contEvolBack T P t r₀ (y r₀) =
        ((contEvolBack T P t r).comp (ContinuousLinearMap.id ℝ X - P r))
          (y r - T r r₀ (y r₀)) := by
      rw [contEvolBack_comp_id_sub_proj, map_sub]; congr 1
      have hbc := DFunLike.congr_fun
        (contEvolBack_comp (hT.comp (mem_univ r) (mem_univ r₀) (mem_univ t) hr₀ hrr₀)
          (hidem r₀ (mem_univ r₀)) (hidem r (mem_univ r))
          (hker r₀ (mem_univ r₀) t (mem_univ t) hr₀)
          (hker r (mem_univ r) r₀ (mem_univ r₀) hrr₀)) (T r r₀ (y r₀))
      simp only [ContinuousLinearMap.comp_apply] at hbc; rw [← hbc]
      have hmem : (ContinuousLinearMap.id ℝ X - P r₀) (y r₀) ∈
          LinearMap.ker (P r₀ : X →ₗ[ℝ] X) := by
        rw [← contEvolBack_self (hT.diag (mem_univ r₀)) (hidem r₀ (mem_univ r₀))]
        exact contEvolBack_apply_mem_ker T P r₀ r₀ (y r₀)
      have h1 := contEvolBack_apply_evol_of_mem_ker (hidem r (mem_univ r))
        (hker r (mem_univ r) r₀ (mem_univ r₀) hrr₀) hmem
      have h2 : contEvolBack T P r₀ r (T r r₀ (P r₀ (y r₀))) = 0 := by
        have hc := DFunLike.congr_fun (hcomm r (mem_univ r) r₀ (mem_univ r₀) hrr₀) (y r₀)
        simp only [ContinuousLinearMap.comp_apply] at hc; rw [hc]
        exact DFunLike.congr_fun (contEvolBack_comp_proj (T := T) (P := P) (t := r₀) (s := r)) _
      have hsplit : T r r₀ (y r₀) =
          T r r₀ ((ContinuousLinearMap.id ℝ X - P r₀) (y r₀)) + T r r₀ (P r₀ (y r₀)) := by
        simp [sub_add_cancel]
      rw [hsplit, map_add, h1, h2, add_zero,
        ← contEvolBack_self (hT.diag (mem_univ r₀)) (hidem r₀ (mem_univ r₀))]
      have hcb_self := DFunLike.congr_fun
        (contEvolBack_comp (hT.comp (mem_univ r₀) (mem_univ r₀) (mem_univ t) hr₀ le_rfl)
          (hidem r₀ (mem_univ r₀)) (hidem r₀ (mem_univ r₀))
          (hker r₀ (mem_univ r₀) t (mem_univ t) hr₀)
          (hT.diag (mem_univ r₀) ▸ restrictsToKerEquiv_id (P r₀))) (y r₀)
      simpa only [ContinuousLinearMap.comp_apply] using hcb_self.symm
    rw [hid]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hbwd t (mem_univ t) r (mem_univ r) htr).trans ?_)
        (norm_nonneg _))
    rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul]
    exact mul_le_of_le_one_right hN0 (Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htr) (neg_nonpos.mpr hν.le))
  · have hev : (fun r ↦ if t ≤ r then contEvolBack T P t r (y r) else 0) =ᶠ[𝓝[Ici r₀] r₀]
        fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp hr₀))] with r (hr : r < t)
      simp [not_le.mpr hr]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hr₀])

/-- On any compact interval $[s, t]$, $r \mapsto T(t, r) y(r)$ is integrable on $(s, t]$ whenever
$T$ is a whole-line evolution family with an exponential growth bound and $y$ is continuous. -/
theorem integrableOn_Ioc_evol_apply {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    {y : ℝ → X} (hy : Continuous y) {s t : ℝ} (hst : s ≤ t) :
    IntegrableOn (fun r ↦ T t r (y r)) (Ioc s t) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn (s := Icc s t)
  have hC0 : 0 ≤ C := (norm_nonneg (y s)).trans (hC s ⟨le_rfl, hst⟩)
  have hmeas_trunc : AEStronglyMeasurable (fun r ↦ if r < t then T t r (y r) else 0)
      (volume.restrict (Ioc s t)) :=
    (stronglyMeasurable_evol_apply_of_continuous hT hK ha hbound hy t).aestronglyMeasurable
  have hae_eq : (fun r ↦ if r < t then T t r (y r) else 0) =ᵐ[volume.restrict (Ioc s t)]
      fun r ↦ T t r (y r) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with r hr_ne ⟨_, hrt⟩
    simp [lt_of_le_of_ne hrt hr_ne]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hmeas_trunc.congr hae_eq)
    (K * Real.exp (a * (t - s)) * C) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun r ⟨hsr, hrt⟩ ↦ ?_
  calc ‖T t r (y r)‖ ≤ ‖T t r‖ * ‖y r‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * Real.exp (a * (t - r))) * C :=
      mul_le_mul (hbound t r hrt) (hC r ⟨hsr.le, hrt⟩) (norm_nonneg _)
        (mul_nonneg hK (Real.exp_nonneg _))
    _ ≤ K * Real.exp (a * (t - s)) * C := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith) ha) hK) hC0

/-- On any interval $[s, t]$, $r \mapsto T(t, r) y(r)$ is interval-integrable whenever $T$ is a
whole-line evolution family with an exponential growth bound and $y$ is continuous. -/
theorem intervalIntegrable_evol_apply {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    {y : ℝ → X} (hy : Continuous y) {s t : ℝ} (hst : s ≤ t) :
    IntervalIntegrable (fun r ↦ T t r (y r)) volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (integrableOn_Ioc_evol_apply hT hK ha hbound hy hst)

/-- Every mild solution $x : \mathbb{R} \to X$ to the inhomogeneous equation
$x(t) = T(t, s) x(s) + \int_s^t T(t, r) y(r)\,\mathrm{d}r$ with continuous $y$ and exponential
growth bound on $T$ is continuous on $\mathbb{R}$. -/
theorem continuous_of_isMildWholeLineSol {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    {y : ℝ → X} (hy : Continuous y) {x : ℝ → X}
    (hx : ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, T t r (y r)) :
    Continuous x := by
  rw [continuous_iff_continuousAt]; intro t₀
  have hnhds : Icc (t₀ - 1 / 2) (t₀ + 1 / 2) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨Cy, hCy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.continuousOn
    (s := Icc (t₀ - 1) (t₀ + 1 / 2))
  have hCy0 : 0 ≤ Cy := (norm_nonneg (y (t₀ - 1))).trans (hCy (t₀ - 1) ⟨le_rfl, by linarith⟩)
  let M := K * Real.exp (a * 2) * Cy
  have hM0 : 0 ≤ M := by positivity
  let F : ℝ → ℝ → X := fun t r ↦ (Ioc (t₀ - 1) t).indicator (fun u ↦ T t u (y u)) r
  have heq_on : (fun t ↦ T t (t₀ - 1) (x (t₀ - 1)) +
      ∫ r in Ioc (t₀ - 1) (t₀ + 1 / 2), F t r) =ᶠ[𝓝 t₀] x := by
    filter_upwards [hnhds] with t ⟨_, ht_hi⟩
    have hst : t₀ - 1 ≤ t := by linarith
    rw [hx t (t₀ - 1) hst, intervalIntegral.integral_of_le hst]; congr 1
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext r; dsimp only [F]
    by_cases hr : r ∈ Ioc (t₀ - 1) t
    · rw [indicator_of_mem (Ioc_subset_Ioc_right ht_hi hr), indicator_of_mem hr]
    · by_cases hr' : r ∈ Ioc (t₀ - 1) (t₀ + 1 / 2)
      · rw [indicator_of_mem hr', indicator_of_notMem hr]
      · rw [indicator_of_notMem hr', indicator_of_notMem hr]
  refine ContinuousAt.congr (ContinuousAt.add ?_ ?_) heq_on
  · have hc := hT.continuousOn (mem_univ (t₀ - 1)) (x (t₀ - 1)); rw [univ_inter] at hc
    exact (hc t₀ (show t₀ - 1 ≤ t₀ by linarith)).continuousAt
      (Ici_mem_nhds (show t₀ - 1 < t₀ by linarith))
  · refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ ↦ M) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [hnhds] with t ⟨ht_lo, _⟩
      have hst : t₀ - 1 ≤ t := by linarith
      have hint := integrableOn_Ioc_evol_apply hT hK ha hbound hy hst
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint).aestronglyMeasurable.restrict
    · filter_upwards [hnhds] with t ⟨ht_lo, ht_hi⟩
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun r ⟨hsr, hrb⟩ ↦ ?_
      by_cases hrt : r ∈ Ioc (t₀ - 1) t
      · change ‖(Ioc (t₀ - 1) t).indicator (fun u ↦ T t u (y u)) r‖ ≤ M
        rw [indicator_of_mem hrt]
        have hle_exp : K * Real.exp (a * (t - r)) ≤ K * Real.exp (a * 2) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith [hrt.1]) ha) hK
        calc ‖T t r (y r)‖ ≤ ‖T t r‖ * ‖y r‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (a * (t - r))) * Cy :=
            mul_le_mul (hbound t r hrt.2) (hCy r ⟨hsr.le, hrb⟩) (norm_nonneg _)
              (mul_nonneg hK (Real.exp_nonneg _))
          _ ≤ M := mul_le_mul_of_nonneg_right hle_exp hCy0
      · change ‖(Ioc (t₀ - 1) t).indicator (fun u ↦ T t u (y u)) r‖ ≤ M
        rw [indicator_of_notMem hrt, norm_zero]; exact hM0
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t₀)] with r hr_ne ⟨hsr, _⟩
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have hev : (fun t ↦ T t r (y r)) =ᶠ[𝓝 t₀] fun t ↦ F t r := by
          filter_upwards [Ioi_mem_nhds hlt] with t (ht : r < t)
          have hmem : r ∈ Ioc (t₀ - 1) t := ⟨hsr, ht.le⟩
          exact (indicator_of_mem hmem (fun u ↦ T t u (y u))).symm
        have hc := hT.continuousOn (mem_univ r) (y r); rw [univ_inter] at hc
        exact ((hc t₀ hlt.le).continuousAt (Ici_mem_nhds hlt)).congr hev
      · have hev : (fun _ : ℝ ↦ (0 : X)) =ᶠ[𝓝 t₀] fun t ↦ F t r := by
          filter_upwards [Iio_mem_nhds hgt] with t (ht : t < r)
          have hnot : r ∉ Ioc (t₀ - 1) t := fun h ↦ not_le.mpr ht h.2
          exact (indicator_of_notMem hnot (fun u ↦ T t u (y u))).symm
        exact continuousAt_const.congr hev

end MeasurabilityAndContinuity

/-! ### 2. Uniform exponential dichotomy implies admissibility -/

section DichotomyImpliesAdmissibility

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma tendsto_neg_mul_sub_left_atBot {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    Tendsto (fun r : ℝ ↦ -ν * (t - r)) atBot atBot := by
  have hsub : Tendsto (fun r : ℝ ↦ t - r) atBot atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ t + (-r)) atBot atTop :=
      (tendsto_const_nhds (x := t)).add_atTop (tendsto_neg_atBot_atTop (G := ℝ))
    simpa only [sub_eq_add_neg] using h1
  exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν) hsub

private lemma tendsto_neg_mul_sub_right_atTop {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    Tendsto (fun r : ℝ ↦ -ν * (r - t)) atTop atBot :=
  Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν)
    (tendsto_atTop_add_const_right atTop (-t) tendsto_id)

private lemma integrableOn_Ioi_exp_decay {ν t : ℝ} (hν : 0 < ν) (C : ℝ) :
    IntegrableOn (fun r : ℝ ↦ C * Real.exp (-ν * (r - t))) (Ioi t) volume ∧
      ∫ r in Ioi t, C * Real.exp (-ν * (r - t)) = C / ν := by
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ -ν * (u - t)) (-ν) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x t)).const_mul (-ν)
  have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-ν * (r - t))) (Ioi t) volume :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ ↦ ((Real.hasDerivAt_exp _).comp x (hd_lin x) |>.neg.div_const ν).congr_deriv
        (by field_simp [hν.ne']))
      (fun _ _ ↦ (Real.exp_pos _).le)
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_mul_sub_right_atTop hν t)).neg.div_const ν)
  refine ⟨h1.const_mul C, ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦ -(C / ν) * Real.exp (-ν * (r - t))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_atBot.comp (tendsto_neg_mul_sub_right_atTop hν t)).const_mul
      (-(C / ν))
    simpa only [mul_zero, Function.comp_def] using h0
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun r ↦ -(C / ν) * Real.exp (-ν * (r - t)))
    (fun r _ ↦ ((Real.hasDerivAt_exp _).comp r (hd_lin r) |>.const_mul (-(C / ν))).congr_deriv
      (by field_simp [hν.ne']))
    (h1.const_mul C) hlim
  simpa only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] using hval

private lemma integrableOn_Iic_exp_decay {ν t : ℝ} (hν : 0 < ν) (C : ℝ) :
    IntegrableOn (fun r : ℝ ↦ C * Real.exp (-ν * (t - r))) (Iic t) volume ∧
      ∫ r in Iic t, C * Real.exp (-ν * (t - r)) = C / ν := by
  have hioi := integrableOn_Ioi_exp_decay hν (t := 0) C
  have hpre : (fun r : ℝ ↦ t - r) ⁻¹' Ioi 0 = Iio t := by ext r; simp
  have hmp := Measure.measurePreserving_sub_left volume t
  have hint_iio : IntegrableOn (fun r : ℝ ↦ C * Real.exp (-ν * (t - r))) (Iio t) volume := by
    have hm := (hmp.integrableOn_comp_preimage (Homeomorph.subLeft t).measurableEmbedding).mpr
      (by simpa only [sub_zero] using hioi.1)
    rwa [hpre] at hm
  refine ⟨hint_iio.congr_set_ae Iio_ae_eq_Iic.symm, ?_⟩
  rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← hpre]
  have heq_int := hmp.setIntegral_preimage_emb (Homeomorph.subLeft t).measurableEmbedding
    (fun u ↦ C * Real.exp (-ν * (u - 0))) (Ioi 0)
  simpa only [sub_zero] using heq_int.trans hioi.2

omit [CompleteSpace X] in
private lemma norm_evol_proj_apply_le {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν N : ℝ} (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N)
    (y : ℝ →ᵇ X) {t r : ℝ} (hrt : r ≤ t) :
    ‖T t r (P r (y r))‖ ≤ N * ‖y‖ * Real.exp (-ν * (t - r)) := by
  rcases hdich with ⟨-, -, hN, -, -, -, hfwd, -⟩
  have hf := hfwd t (mem_univ t) r (mem_univ r) hrt
  rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - r) (-ν)] at hf
  calc ‖T t r (P r (y r))‖ = ‖((T t r).comp (P r)) (y r)‖ := rfl
    _ ≤ ‖(T t r).comp (P r)‖ * ‖y r‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (N * Real.exp (-ν * (t - r))) * ‖y‖ :=
      mul_le_mul hf (y.norm_coe_le_norm r) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hN) (Real.exp_nonneg _))
    _ = N * ‖y‖ * Real.exp (-ν * (t - r)) := by ring

omit [CompleteSpace X] in
private lemma norm_contEvolBack_apply_le {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν N : ℝ} (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N)
    (y : ℝ →ᵇ X) {t r : ℝ} (htr : t ≤ r) :
    ‖contEvolBack T P t r (y r)‖ ≤ N * ‖y‖ * Real.exp (-ν * (r - t)) := by
  rcases hdich with ⟨-, -, hN, -, -, -, -, hbwd⟩
  have hb := hbwd t (mem_univ t) r (mem_univ r) htr
  rw [contEvolBack_comp_id_sub_proj, Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul,
    mul_comm (r - t) (-ν)] at hb
  calc ‖contEvolBack T P t r (y r)‖ ≤ ‖contEvolBack T P t r‖ * ‖y r‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (N * Real.exp (-ν * (r - t))) * ‖y‖ :=
      mul_le_mul hb (y.norm_coe_le_norm r) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hN) (Real.exp_nonneg _))
    _ = N * ‖y‖ * Real.exp (-ν * (r - t)) := by ring

omit [CompleteSpace X] in
private lemma integrableOn_green_stable {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {P : ℝ → X →L[ℝ] X} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N) (y : ℝ →ᵇ X) (t : ℝ) :
    IntegrableOn (fun r ↦ T t r (P r (y r))) (Iic t) volume := by
  have hmeas : AEStronglyMeasurable (fun r ↦ if r < t then T t r (P r (y r)) else 0)
      (volume.restrict (Iic t)) :=
    (stronglyMeasurable_evol_proj_apply hT hdich y.continuous t).aestronglyMeasurable
  have hae_eq : (fun r ↦ if r < t then T t r (P r (y r)) else 0) =ᵐ[volume.restrict (Iic t)]
      fun r ↦ T t r (P r (y r)) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iic]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with r hr_ne (hrt : r ≤ t)
    simp [lt_of_le_of_ne hrt hr_ne]
  refine (integrableOn_Iic_exp_decay hdich.1 (N * ‖y‖)).1.mono' (hmeas.congr hae_eq) ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  exact Eventually.of_forall fun r hrt ↦ norm_evol_proj_apply_le hdich y hrt

omit [CompleteSpace X] in
private lemma integrableOn_green_unstable {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {P : ℝ → X →L[ℝ] X} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N) (y : ℝ →ᵇ X) (t : ℝ) :
    IntegrableOn (fun r ↦ contEvolBack T P t r (y r)) (Ioi t) volume := by
  have hmeas : AEStronglyMeasurable (fun r ↦ if t ≤ r then contEvolBack T P t r (y r) else 0)
      (volume.restrict (Ioi t)) :=
    (stronglyMeasurable_contEvolBack_apply hT hdich y.continuous t).aestronglyMeasurable
  have hae_eq :
      (fun r ↦ if t ≤ r then contEvolBack T P t r (y r) else 0) =ᵐ[volume.restrict (Ioi t)]
        fun r ↦ contEvolBack T P t r (y r) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun r (htr : t < r) ↦ by simp [htr.le]
  refine (integrableOn_Ioi_exp_decay hdich.1 (N * ‖y‖)).1.mono' (hmeas.congr hae_eq) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun r (htr : t < r) ↦ norm_contEvolBack_apply_le hdich y htr.le

private lemma green_mild_solution {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    {P : ℝ → X →L[ℝ] X} {ν N : ℝ}
    (hdich : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N)
    (y : ℝ →ᵇ X) {t s : ℝ} (hst : s ≤ t) :
    greenOpFun T P y t = T t s (greenOpFun T P y s) + ∫ r in s..t, T t r (y r) := by
  rcases hdich with ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  have hd : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N :=
    ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  have hint_st_s := integrableOn_green_stable hT hd y s
  have hint_st_t := integrableOn_green_stable hT hd y t
  have hint_un_s := integrableOn_green_unstable hT hd y s
  have hT_st : T t s (∫ r in Iic s, T s r (P r (y r))) = ∫ r in Iic s, T t r (P r (y r)) := by
    rw [← ContinuousLinearMap.integral_comp_comm (T t s) hint_st_s]
    exact setIntegral_congr_fun measurableSet_Iic fun r hrs ↦
      hT.comp_apply (mem_univ t) (mem_univ s) (mem_univ r) hrs hst (P r (y r))
  have hsplit_st : ∫ r in Iic t, T t r (P r (y r)) =
      (∫ r in Iic s, T t r (P r (y r))) + ∫ r in Ioc s t, T t r (P r (y r)) := by
    have hi1 : IntegrableOn (fun r ↦ T t r (P r (y r))) (Iic s) volume :=
      hint_st_t.mono_set (Iic_subset_Iic.mpr hst)
    have hi2 : IntegrableOn (fun r ↦ T t r (P r (y r))) (Ioc s t) volume :=
      hint_st_t.mono_set Ioc_subset_Iic_self
    rw [← Iic_union_Ioc_eq_Iic hst,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hi1 hi2]
  have hsplit_un : ∫ r in Ioi s, contEvolBack T P s r (y r) =
      (∫ r in Ioc s t, contEvolBack T P s r (y r)) +
        ∫ r in Ioi t, contEvolBack T P s r (y r) := by
    have hi1 : IntegrableOn (fun r ↦ contEvolBack T P s r (y r)) (Ioc s t) volume :=
      hint_un_s.mono_set Ioc_subset_Ioi_self
    have hi2 : IntegrableOn (fun r ↦ contEvolBack T P s r (y r)) (Ioi t) volume :=
      hint_un_s.mono_set (Ioi_subset_Ioi hst)
    rw [← Ioc_union_Ioi_eq_Ioi hst,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
  have hT_un_tail : T t s (∫ r in Ioi t, contEvolBack T P s r (y r)) =
      ∫ r in Ioi t, contEvolBack T P t r (y r) := by
    rw [← ContinuousLinearMap.integral_comp_comm (T t s)
      (hint_un_s.mono_set (Ioi_subset_Ioi hst))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (htr : t < r) ↦ ?_
    have hcb := DFunLike.congr_fun
      (contEvolBack_comp (hT.comp (mem_univ r) (mem_univ t) (mem_univ s) hst htr.le)
        (hidem t (mem_univ t)) (hidem r (mem_univ r))
        (hker t (mem_univ t) s (mem_univ s) hst)
        (hker r (mem_univ r) t (mem_univ t) htr.le)) (y r)
    simp only [ContinuousLinearMap.comp_apply] at hcb
    rw [← hcb, apply_contEvolBack (hidem t (mem_univ t))
      (hker t (mem_univ t) s (mem_univ s) hst)]
    simp [proj_apply_contEvolBack]
  have hT_un_mid : T t s (∫ r in Ioc s t, contEvolBack T P s r (y r)) =
      ∫ r in Ioc s t, T t r ((ContinuousLinearMap.id ℝ X - P r) (y r)) := by
    rw [← ContinuousLinearMap.integral_comp_comm (T t s)
      (hint_un_s.mono_set Ioc_subset_Ioi_self)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r ⟨hsr, hrt⟩ ↦ ?_
    rw [← hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ s) hsr.le hrt,
      apply_contEvolBack (hidem r (mem_univ r)) (hker r (mem_univ r) s (mem_univ s) hsr.le)]
  have hsum_ioc : (∫ r in Ioc s t, T t r (P r (y r))) +
      (∫ r in Ioc s t, T t r ((ContinuousLinearMap.id ℝ X - P r) (y r))) =
      ∫ r in s..t, T t r (y r) := by
    have hi1 : IntegrableOn (fun r ↦ T t r (P r (y r))) (Ioc s t) volume :=
      hint_st_t.mono_set Ioc_subset_Iic_self
    have hi2 : IntegrableOn (fun r ↦ T t r ((ContinuousLinearMap.id ℝ X - P r) (y r)))
        (Ioc s t) volume := by
      have heq : (fun r ↦ T t r ((ContinuousLinearMap.id ℝ X - P r) (y r))) =
          fun r ↦ T t r (y r) - T t r (P r (y r)) := by ext r; simp
      rw [heq]; exact (integrableOn_Ioc_evol_apply hT hK ha hbound y.continuous hst).sub hi1
    rw [← integral_add hi1 hi2, intervalIntegral.integral_of_le hst]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [← map_add]; congr 1; simp [add_sub_cancel]
  simp only [greenOpFun_apply]
  rw [map_sub, hT_st, hsplit_un, map_add, hT_un_mid, hT_un_tail, hsplit_st, ← hsum_ioc]; abel

/-- If a whole-line evolution family $T$ with exponential growth bound admits a uniform exponential
dichotomy on $\mathbb{R}$, then $T$ is admissible on $C_b(\mathbb{R}, X)$. -/
theorem HasUniformContMuDichotomyOn.isAdmissibleOnBCF {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hdich : HasUniformContMuDichotomyOn univ T Real.exp) :
    IsAdmissibleOnBCF T := by
  rcases hdich with ⟨ν, N, P, hd_full⟩
  rcases hd_full with ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  have hd : HasContMuDichotomyOnWith univ T P Real.exp ν 0 N :=
    ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  intro y
  let x_fun : ℝ → X := greenOpFun T P y
  have hx_bound : ∀ t : ℝ, ‖x_fun t‖ ≤ 2 * N / ν * ‖y‖ := fun t ↦ by
    have hb1 : ‖∫ r in Iic t, T t r (P r (y r))‖ ≤ N * ‖y‖ / ν := by
      rw [← (integrableOn_Iic_exp_decay hν (N * ‖y‖)).2]
      refine norm_integral_le_of_norm_le (integrableOn_Iic_exp_decay hν (N * ‖y‖)).1 ?_
      rw [ae_restrict_iff' measurableSet_Iic]
      exact Eventually.of_forall fun r hrt ↦ norm_evol_proj_apply_le hd y hrt
    have hb2 : ‖∫ r in Ioi t, contEvolBack T P t r (y r)‖ ≤ N * ‖y‖ / ν := by
      rw [← (integrableOn_Ioi_exp_decay hν (N * ‖y‖)).2]
      refine norm_integral_le_of_norm_le (integrableOn_Ioi_exp_decay hν (N * ‖y‖)).1 ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun r (htr : t < r) ↦ norm_contEvolBack_apply_le hd y htr.le
    calc ‖x_fun t‖ ≤ ‖∫ r in Iic t, T t r (P r (y r))‖ +
          ‖∫ r in Ioi t, contEvolBack T P t r (y r)‖ := norm_sub_le _ _
      _ ≤ N * ‖y‖ / ν + N * ‖y‖ / ν := add_le_add hb1 hb2
      _ = 2 * N / ν * ‖y‖ := by ring
  have hx_mild : ∀ t s : ℝ, s ≤ t → x_fun t = T t s (x_fun s) + ∫ r in s..t, T t r (y r) :=
    fun t s hst ↦ green_mild_solution hT hK.le ha.le hbound hd y hst
  let x_bcf : ℝ →ᵇ X := mkOfBound
    ⟨x_fun, continuous_of_isMildWholeLineSol hT hK.le ha.le hbound y.continuous hx_mild⟩
    (2 * (2 * N / ν * ‖y‖)) (dist_le_two_norm' hx_bound)
  refine ⟨x_bcf, hx_mild, fun z hz ↦ ?_⟩
  ext t
  set w := z - x_bcf
  have hdiff_mild : ∀ u s : ℝ, s ≤ u → w u = T u s (w s) := fun u s hsu ↦ by
    simp only [w, FunLike.coe_sub, Pi.sub_apply, map_sub, hz u s hsu,
      show x_bcf u = T u s (x_bcf s) + ∫ r in s..u, T u r (y r) from hx_mild u s hsu]; abel
  have hPw_zero : P t (w t) = 0 := by
    have hle : ∀ s ≤ t, ‖P t (w t)‖ ≤ N * Real.exp (-ν * (t - s)) * ‖w‖ := fun s hst ↦ by
      have hid : P t (w t) = ((T t s).comp (P s)) (w s) := by
        rw [hdiff_mild t s hst]
        simpa only [ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (hcomm t (mem_univ t) s (mem_univ s) hst).symm (w s)
      rw [hid]
      have hf := hfwd t (mem_univ t) s (mem_univ s) hst
      rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s) (-ν)] at hf
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hf (w.norm_coe_le_norm s) (norm_nonneg _) (mul_nonneg hN0 (Real.exp_nonneg _))
    have hlim : Tendsto (fun s : ℝ ↦ N * Real.exp (-ν * (t - s)) * ‖w‖) atBot (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ N * Real.exp (-ν * (t - s)) * ‖w‖) atBot
          (𝓝 (N * 0 * ‖w‖)) :=
        ((Real.tendsto_exp_atBot.comp (tendsto_neg_mul_sub_left_atBot hν t)).const_mul N).mul_const
          ‖w‖
      simpa only [mul_zero, zero_mul] using h0
    exact norm_le_zero_iff.mp <|
      ge_of_tendsto hlim ((eventually_le_atBot t).mono fun s hs ↦ hle s hs)
  have hQw_zero : (ContinuousLinearMap.id ℝ X - P t) (w t) = 0 := by
    have hle : ∀ r ≥ t, ‖(ContinuousLinearMap.id ℝ X - P t) (w t)‖ ≤
        N * Real.exp (-ν * (r - t)) * ‖w‖ := fun r htr ↦ by
      have hid : (ContinuousLinearMap.id ℝ X - P t) (w t) =
          ((contEvolBack T P t r).comp (ContinuousLinearMap.id ℝ X - P r)) (w r) := by
        rw [contEvolBack_comp_id_sub_proj, hdiff_mild r t htr]
        have hsplit : T r t (w t) =
            T r t ((ContinuousLinearMap.id ℝ X - P t) (w t)) + T r t (P t (w t)) := by
          simp [sub_add_cancel]
        rw [hsplit, hPw_zero, map_zero, add_zero]
        have hmem : (ContinuousLinearMap.id ℝ X - P t) (w t) ∈
            LinearMap.ker (P t : X →ₗ[ℝ] X) := by
          rw [← contEvolBack_self (hT.diag (mem_univ t)) (hidem t (mem_univ t))]
          exact contEvolBack_apply_mem_ker T P t t (w t)
        exact (contEvolBack_apply_evol_of_mem_ker (hidem r (mem_univ r))
          (hker r (mem_univ r) t (mem_univ t) htr) hmem).symm
      rw [hid]
      have hb := hbwd t (mem_univ t) r (mem_univ r) htr
      rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (r - t) (-ν)] at hb
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hb (w.norm_coe_le_norm r) (norm_nonneg _) (mul_nonneg hN0 (Real.exp_nonneg _))
    have hlim : Tendsto (fun r : ℝ ↦ N * Real.exp (-ν * (r - t)) * ‖w‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ N * Real.exp (-ν * (r - t)) * ‖w‖) atTop
          (𝓝 (N * 0 * ‖w‖)) :=
        ((Real.tendsto_exp_atBot.comp (tendsto_neg_mul_sub_right_atTop hν t)).const_mul N).mul_const
          ‖w‖
      simpa only [mul_zero, zero_mul] using h0
    exact norm_le_zero_iff.mp <|
      ge_of_tendsto hlim ((eventually_ge_atTop t).mono fun r hr ↦ hle r hr)
  have hw_zero : w t = 0 := by
    have hsum : w t = P t (w t) + (ContinuousLinearMap.id ℝ X - P t) (w t) := by
      simp [add_sub_cancel]
    rw [hsum, hPw_zero, hQw_zero, add_zero]
  exact sub_eq_zero.mp hw_zero

end DichotomyImpliesAdmissibility

/-! ### 3. Bounded linear Green solution operator and cutoff infrastructure -/

section GreenSolOperator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The unique bounded continuous mild solution associated to a forcing function
$y \in C_b(\mathbb{R}, X)$ under admissibility `IsAdmissibleOnBCF T`. -/
noncomputable def greenSolFun {T : ℝ → ℝ → X →L[ℝ] X} (hadm : IsAdmissibleOnBCF T)
    (y : ℝ →ᵇ X) : ℝ →ᵇ X :=
  (isAdmissibleOnBCF_iff.mp hadm y).choose

omit [CompleteSpace X] in
lemma greenSolFun_def {T : ℝ → ℝ → X →L[ℝ] X} (hadm : IsAdmissibleOnBCF T) (y : ℝ →ᵇ X) :
    greenSolFun hadm y = (isAdmissibleOnBCF_iff.mp hadm y).choose := rfl

omit [CompleteSpace X] in
lemma greenSolFun_spec {T : ℝ → ℝ → X →L[ℝ] X} (hadm : IsAdmissibleOnBCF T)
    (y : ℝ →ᵇ X) {t s : ℝ} (hst : s ≤ t) :
    greenSolFun hadm y t = T t s (greenSolFun hadm y s) + ∫ r in s..t, T t r (y r) :=
  isMildWholeLineSol_iff.mp (isAdmissibleOnBCF_iff.mp hadm y).choose_spec.1 t s hst

omit [CompleteSpace X] in
lemma greenSolFun_unique {T : ℝ → ℝ → X →L[ℝ] X} (hadm : IsAdmissibleOnBCF T)
    {y x : ℝ →ᵇ X} (hx : ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, T t r (y r)) :
    x = greenSolFun hadm y :=
  (isAdmissibleOnBCF_iff.mp hadm y).choose_spec.2 x (isMildWholeLineSol_iff.mpr hx)

omit [CompleteSpace X] in
lemma homogeneous_mild_eq_zero {T : ℝ → ℝ → X →L[ℝ] X} (hadm : IsAdmissibleOnBCF T)
    {x : ℝ →ᵇ X} (hx : ∀ t s : ℝ, s ≤ t → x t = T t s (x s)) : x = 0 :=
  (greenSolFun_unique hadm fun t s hst ↦ by simp [hx t s hst]).trans
    (greenSolFun_unique hadm fun t s _ ↦ by simp : (0 : ℝ →ᵇ X) = greenSolFun hadm 0).symm

/-- The bounded linear Green solution operator
$\Gamma : C_b(\mathbb{R}, X) \to_L C_b(\mathbb{R}, X)$ sending a forcing $y$ to its unique
mild whole-line solution, bounded via the closed graph theorem. -/
noncomputable def greenSolCLM {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hadm : IsAdmissibleOnBCF T) : (ℝ →ᵇ X) →L[ℝ] (ℝ →ᵇ X) :=
  let L : (ℝ →ᵇ X) →ₗ[ℝ] (ℝ →ᵇ X) :=
    { toFun := greenSolFun hadm
      map_add' := fun y₁ y₂ ↦ (greenSolFun_unique hadm fun t s hst ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, map_add]
        rw [intervalIntegral.integral_add
          (intervalIntegrable_evol_apply hT hK ha hbound y₁.continuous hst)
          (intervalIntegrable_evol_apply hT hK ha hbound y₂.continuous hst),
          greenSolFun_spec hadm y₁ hst, greenSolFun_spec hadm y₂ hst]; abel).symm
      map_smul' := fun c y ↦ (greenSolFun_unique hadm fun t s hst ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply,
          intervalIntegral.integral_smul, greenSolFun_spec hadm y hst, smul_add]).symm }
  { toLinearMap := L
    cont := LinearMap.continuous_of_seq_closed_graph L fun u y x hu hx ↦ by
      refine greenSolFun_unique hadm fun t s hst ↦ ?_
      have hev_x : ∀ r, Tendsto (fun n ↦ greenSolFun hadm (u n) r) atTop (𝓝 (x r)) := fun r ↦
        ((evalCLM ℝ r).continuous.tendsto x).comp hx
      have hev_y : ∀ r, Tendsto (fun n ↦ u n r) atTop (𝓝 (y r)) := fun r ↦
        ((evalCLM ℝ r).continuous.tendsto y).comp hu
      have hlim_int : Tendsto (fun n ↦ ∫ r in s..t, T t r (u n r)) atTop
          (𝓝 (∫ r in s..t, T t r (y r))) := by
        simp_rw [intervalIntegral.integral_of_le hst]
        refine tendsto_integral_filter_of_norm_le_const
          (Eventually.of_forall fun n ↦
            (integrableOn_Ioc_evol_apply hT hK ha hbound (u n).continuous hst).aestronglyMeasurable)
          ⟨K * Real.exp (a * (t - s)) * (‖y‖ + 1), ?_⟩
          (Eventually.of_forall fun r ↦ ((T t r).continuous.tendsto (y r)).comp (hev_y r))
        filter_upwards [hu.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))] with n hn
        rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun r ⟨_, hrt⟩ ↦ ?_
        calc ‖T t r (u n r)‖ ≤ ‖T t r‖ * ‖u n r‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (a * (t - r))) * (‖y‖ + 1) :=
            mul_le_mul (hbound t r hrt) (((u n).norm_coe_le_norm r).trans hn.le)
              (norm_nonneg _) (mul_nonneg hK (Real.exp_nonneg _))
          _ ≤ K * Real.exp (a * (t - s)) * (‖y‖ + 1) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith) ha) hK)
            (by positivity)
      have hlim_rhs : Tendsto (fun n ↦ T t s (greenSolFun hadm (u n) s) +
          ∫ r in s..t, T t r (u n r)) atTop (𝓝 (T t s (x s) + ∫ r in s..t, T t r (y r))) :=
        (((T t s).continuous.tendsto (x s)).comp (hev_x s)).add hlim_int
      have heq_n : (fun n ↦ T t s (greenSolFun hadm (u n) s) + ∫ r in s..t, T t r (u n r)) =
          fun n ↦ greenSolFun hadm (u n) t := funext fun n ↦ (greenSolFun_spec hadm (u n) hst).symm
      rw [heq_n] at hlim_rhs; exact tendsto_nhds_unique (hev_x t) hlim_rhs }

lemma greenSolCLM_def {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hadm : IsAdmissibleOnBCF T) (y : ℝ →ᵇ X) :
    greenSolCLM hT hK ha hbound hadm y = greenSolFun hadm y := rfl

@[simp, grind =]
lemma greenSolCLM_apply {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hadm : IsAdmissibleOnBCF T) (y : ℝ →ᵇ X) :
    greenSolCLM hT hK ha hbound hadm y = greenSolFun hadm y := rfl

omit [CompleteSpace X] in
/-- Continuous unit-integral tent scalar supported on $[s, s + 1]$. -/
def tentScalar (s r : ℝ) : ℝ := max 0 (2 * (1 - |2 * (r - s) - 1|))

omit [CompleteSpace X] in
lemma tentScalar_nonneg (s r : ℝ) : 0 ≤ tentScalar s r := le_max_left _ _

omit [CompleteSpace X] in
lemma tentScalar_eq_zero_of_le {s r : ℝ} (hr : r ≤ s) : tentScalar s r = 0 := by
  unfold tentScalar; rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)

omit [CompleteSpace X] in
lemma tentScalar_eq_zero_of_ge {s r : ℝ} (hr : s + 1 ≤ r) : tentScalar s r = 0 := by
  unfold tentScalar; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)

omit [CompleteSpace X] in
lemma integral_tentScalar (s : ℝ) : ∫ r in s..(s + 1), tentScalar s r = 1 := by
  have hcont : Continuous (tentScalar s) := by unfold tentScalar; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable s (s + 1 / 2)) (hcont.intervalIntegrable (s + 1 / 2) (s + 1))]
  have hi1 : ∫ r in s..(s + 1 / 2), tentScalar s r = 1 / 2 := by
    have heq : EqOn (tentScalar s) (fun r ↦ 4 * (r - s)) (uIcc s (s + 1 / 2)) := by
      rw [uIcc_of_le (by linarith)]; rintro r ⟨hr₁, hr₂⟩
      unfold tentScalar; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ 2 * ((r - s) * (r - s))) (f' := fun r : ℝ ↦ 4 * (r - s))
      (fun r _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ x - s) (1 - 0) r :=
          (hasDerivAt_id r).sub (hasDerivAt_const r s)
        exact ((hd1.mul hd1).const_mul 2).congr_deriv (by ring))
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
    ring
  have hi2 : ∫ r in (s + 1 / 2)..(s + 1), tentScalar s r = 1 / 2 := by
    have heq : EqOn (tentScalar s) (fun r ↦ 4 * (s + 1 - r)) (uIcc (s + 1 / 2) (s + 1)) := by
      rw [uIcc_of_le (by linarith)]; rintro r ⟨hr₁, hr₂⟩
      unfold tentScalar; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ -2 * ((s + 1 - r) * (s + 1 - r))) (f' := fun r : ℝ ↦ 4 * (s + 1 - r))
      (fun r _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ s + 1 - x) (0 - 1) r :=
          (hasDerivAt_const r (s + 1)).sub (hasDerivAt_id r)
        exact ((hd1.mul hd1).const_mul (-2)).congr_deriv (by ring))
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]
    ring
  rw [hi1, hi2]; ring

omit [CompleteSpace X] in
/-- Pointwise tent-supported forcing $r \mapsto \mathbf{1}_{[s, \infty)}(r) \chi_s(r) T(r, s) v$
used to split $X$ into stable and unstable subspaces at time $s$. -/
noncomputable def tentForcingFun (T : ℝ → ℝ → X →L[ℝ] X) (s : ℝ) (v : X) (r : ℝ) : X :=
  (Ici s).indicator (fun u ↦ tentScalar s u • T u s v) r

omit [CompleteSpace X] in
lemma tentForcingFun_def (T : ℝ → ℝ → X →L[ℝ] X) (s : ℝ) (v : X) (r : ℝ) :
    tentForcingFun T s v r = (Ici s).indicator (fun u ↦ tentScalar s u • T u s v) r := rfl

omit [CompleteSpace X] in
@[simp, grind =]
lemma tentForcingFun_apply_of_mem {T : ℝ → ℝ → X →L[ℝ] X} {s : ℝ} {v : X} {r : ℝ}
    (hr : s ≤ r) : tentForcingFun T s v r = tentScalar s r • T r s v :=
  indicator_of_mem (hr : r ∈ Ici s) _

omit [CompleteSpace X] in
@[simp, grind =]
lemma tentForcingFun_apply_of_lt {T : ℝ → ℝ → X →L[ℝ] X} {s : ℝ} {v : X} {r : ℝ}
    (hr : r < s) : tentForcingFun T s v r = 0 :=
  indicator_of_notMem (not_le.mpr hr) _

omit [CompleteSpace X] in
lemma continuous_tentForcingFun {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) (s : ℝ) (v : X) : Continuous (tentForcingFun T s v) := by
  refine continuous_indicator (fun r hr ↦ ?_) ?_
  · rw [frontier_Ici, mem_singleton_iff] at hr
    rw [hr, tentScalar_eq_zero_of_le le_rfl, zero_smul]
  · rw [closure_Ici]
    have hc := hT.continuousOn (mem_univ s) v; rw [univ_inter] at hc
    exact (show Continuous (tentScalar s) by unfold tentScalar; fun_prop).continuousOn.smul hc

omit [CompleteSpace X] in
lemma norm_tentForcingFun_le {T : ℝ → ℝ → X →L[ℝ] X} {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s))) (s : ℝ) (v : X) (r : ℝ) :
    ‖tentForcingFun T s v r‖ ≤ 2 * K * Real.exp a * ‖v‖ := by
  rw [tentForcingFun_def]
  by_cases hsr : r ∈ Ici s
  · rw [indicator_of_mem hsr]
    by_cases hr1 : s + 1 ≤ r
    · rw [tentScalar_eq_zero_of_ge hr1, zero_smul, norm_zero]; positivity
    · push Not at hr1
      have h2 : tentScalar s r ≤ 2 :=
        max_le (by norm_num) (by linarith [abs_nonneg (2 * (r - s) - 1)])
      rw [norm_smul, Real.norm_of_nonneg (tentScalar_nonneg s r)]
      have h1 : K * Real.exp (a * (r - s)) ≤ K * Real.exp a :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (show r - s ≤ 1 by linarith) ha) hK
      calc tentScalar s r * ‖T r s v‖ ≤ 2 * (‖T r s‖ * ‖v‖) :=
            mul_le_mul h2 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (K * Real.exp a * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((hbound r s hsr).trans h1) (norm_nonneg v)) (by norm_num)
        _ = 2 * K * Real.exp a * ‖v‖ := by ring
  · rw [indicator_of_notMem hsr, norm_zero]; positivity

omit [CompleteSpace X] in
/-- Bounded continuous tent forcing $y_{s, v} \in C_b(\mathbb{R}, X)$. -/
noncomputable def tentForcingBCF {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s))) (s : ℝ) (v : X) :
    ℝ →ᵇ X :=
  mkOfBound ⟨tentForcingFun T s v, continuous_tentForcingFun hT s v⟩
    (2 * (2 * K * Real.exp a * ‖v‖)) (dist_le_two_norm' (norm_tentForcingFun_le hK ha hbound s v))

omit [CompleteSpace X] in
@[simp, grind =]
lemma tentForcingBCF_apply {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s))) (s : ℝ) (v : X) (r : ℝ) :
    tentForcingBCF hT hK ha hbound s v r = tentForcingFun T s v r := rfl

omit [CompleteSpace X] in
lemma norm_tentForcingBCF_le {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s))) (s : ℝ) (v : X) :
    ‖tentForcingBCF hT hK ha hbound s v‖ ≤ 2 * K * Real.exp a * ‖v‖ :=
  (norm_le (by positivity)).mpr (norm_tentForcingFun_le hK ha hbound s v)

end GreenSolOperator

/-! ### 4. Non-vacuity and separation witnesses -/

section NonVacuityWitnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive witness for `IsMildWholeLineSol`: the zero map is a mild whole-line solution for
`expContractionEvol` with zero forcing. -/
theorem isMildWholeLineSol_expContractionEvol_zero :
    IsMildWholeLineSol (expContractionEvol (X := X)) 0 0 := fun _ _ _ ↦ by
  simp

/-- Negative `[Nontrivial]` witness for `IsMildWholeLineSol`: for any nonzero constant forcing
`v : X`, the zero map fails to be a mild whole-line solution for the identity evolution family. -/
theorem not_isMildWholeLineSol_id_zero_const [CompleteSpace X] [Nontrivial X] :
    ∃ v : X, ¬ IsMildWholeLineSol (fun _ _ ↦ ContinuousLinearMap.id ℝ X) (const ℝ v) 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  refine ⟨v, fun h ↦ hv ?_⟩
  have h1 := h 1 0 zero_le_one
  simp only [FunLike.coe_zero, Pi.zero_apply, map_zero, zero_add, ContinuousLinearMap.id_apply,
    BoundedContinuousFunction.const_apply] at h1
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at h1
  exact h1.symm

/-- Positive witness: on any Banach space $X$, the exponential contraction evolution family
`expContractionEvol` ($T(t, s) = e^{-(t - s)} \mathrm{Id}$) is admissible on
$C_b(\mathbb{R}, X)$. -/
theorem isAdmissibleOnBCF_expContractionEvol [CompleteSpace X] :
    IsAdmissibleOnBCF (expContractionEvol (X := X)) := by
  refine HasUniformContMuDichotomyOn.isAdmissibleOnBCF
    isWholeLineEvolutionFamily_expContractionEvol zero_lt_one zero_lt_one (fun t s hst ↦ ?_)
    ⟨1, 1, fun _ ↦ ContinuousLinearMap.id ℝ X, hasContMuDichotomyOnWith_expContractionEvol⟩
  rw [one_mul, one_mul, expContractionEvol_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- Negative `[Nontrivial]` witness: on any nontrivial Banach space $X$, the identity evolution
family $T(t, s) = \mathrm{Id}$ is not admissible on $C_b(\mathbb{R}, X)$. -/
theorem not_isAdmissibleOnBCF_id [CompleteSpace X] [Nontrivial X] :
    ¬ IsAdmissibleOnBCF (fun _ _ ↦ ContinuousLinearMap.id ℝ X) := by
  intro hadm
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨x, hx, -⟩ := hadm (const ℝ v)
  have hiter : ∀ n : ℕ, x n = x 0 + (n : ℝ) • v := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep := hx ((k : ℝ) + 1) (k : ℝ) (by linarith)
      simp only [ContinuousLinearMap.id_apply, BoundedContinuousFunction.const_apply] at hstep
      have hint : ∫ _ in (k : ℝ)..((k : ℝ) + 1), v = v := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      rw [hint] at hstep
      push_cast; rw [hstep, ih, add_assoc, add_smul, one_smul]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖x‖ + ‖x 0‖) / ‖v‖)
  have hgt : ‖x‖ + ‖x 0‖ < (n : ℝ) * ‖v‖ := (div_lt_iff₀ hv_pos).mp hn
  have hle : (n : ℝ) * ‖v‖ ≤ ‖x‖ + ‖x 0‖ := by
    have heq : (n : ℝ) • v = x n - x 0 := eq_sub_of_add_eq' (hiter n).symm
    calc (n : ℝ) * ‖v‖ = ‖(n : ℝ) • v‖ := by rw [norm_smul, Real.norm_natCast]
      _ = ‖x n - x 0‖ := by rw [heq]
      _ ≤ ‖x n‖ + ‖x 0‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x 0‖ := add_le_add_left (x.norm_coe_le_norm n) _
  linarith

/-- Positive `[Nontrivial]` existential witness for `IsAdmissibleOnBCF` on $\mathbb{R}$. -/
theorem exists_nontrivial_isAdmissibleOnBCF :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (T : ℝ → ℝ → E →L[ℝ] E),
      IsWholeLineEvolutionFamily T ∧ IsAdmissibleOnBCF T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, expContractionEvol,
    isWholeLineEvolutionFamily_expContractionEvol, isAdmissibleOnBCF_expContractionEvol⟩

/-- Negative `[Nontrivial]` existential witness separating `IsAdmissibleOnBCF` from whole-line
evolution families with exponential growth bounds. -/
theorem exists_nontrivial_not_isAdmissibleOnBCF :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (T : ℝ → ℝ → E →L[ℝ] E),
      IsWholeLineEvolutionFamily T ∧
        (∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ 1 * Real.exp (1 * (t - s))) ∧
        ¬ IsAdmissibleOnBCF T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ,
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ continuousOn_const⟩,
    fun t s hst ↦ by
      rw [one_mul, one_mul]
      exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp (sub_nonneg.mpr hst)),
    not_isAdmissibleOnBCF_id⟩

end NonVacuityWitnesses

end Dynamics
