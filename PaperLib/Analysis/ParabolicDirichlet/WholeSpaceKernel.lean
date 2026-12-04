module

public import PaperLib.Analysis.ParabolicDirichlet.BackwardDuhamel
public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import PaperLib.Analysis.ParabolicDirichlet.LeviHolder
public import PaperLib.Analysis.ParabolicDirichlet.LeviSeed
public import PaperLib.Analysis.ParabolicDirichlet.LeviSemigroup
public import PaperLib.Analysis.ParabolicDirichlet.LeviVolterraSeries
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Whole-Space Penalized Drift-Diffusion Fundamental Solution

Construction of the whole-space fundamental solution `wholeSpacePenalizedKernel` for the backward
penalized drift-diffusion equation
`∂_t v + (1 / 2) Δ_x v + fderiv ℝ (v t) x (b t x) - V t x * v t x = 0`
via Levi's backward Volterra series (`leviResolvent`), together with its joint regularity,
classical `C^{1, 2}` backward PDE, nonnegativity, sub-Markov mass bound, potential antitonicity,
Chapman–Kolmogorov semigroup identity, terminal Dirac-delta limit, `(α, L)`-independent Gaussian
upper and short-time lower bounds at `V = 0`, and local-agreement terminal-difference vanishing.

## Main declarations

* `TauCeti.PDE.wholeSpacePenalizedKernel`, `TauCeti.PDE.wholeSpacePenalizedKernel_of_le`,
  `TauCeti.PDE.wholeSpacePenalizedKernel_of_lt`.
* `TauCeti.PDE.continuousOn_wholeSpacePenalizedKernel`,
  `TauCeti.PDE.measurable_wholeSpacePenalizedKernel`.
* `TauCeti.PDE.integrable_wholeSpacePenalizedKernel`,
  `TauCeti.PDE.exists_wholeSpacePenalizedKernel_zero_gaussian_bound`,
  `TauCeti.PDE.exists_wholeSpacePenalizedKernel_zero_short_time_lower`.
* `TauCeti.PDE.tendsto_integral_wholeSpacePenalizedKernel_mul`.
* `TauCeti.PDE.solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel`,
  `TauCeti.PDE.solvesBackwardDriftHeatAt_wholeSpacePenalizedKernel_of_pot_eq_zero`.
* `TauCeti.PDE.wholeSpacePenalizedKernel_nonneg`,
  `TauCeti.PDE.integral_wholeSpacePenalizedKernel_le_one`,
  `TauCeti.PDE.wholeSpacePenalizedKernel_anti_pot`,
  `TauCeti.PDE.wholeSpacePenalizedKernel_chapman_kolmogorov`.
* `TauCeti.PDE.tendstoUniformly_sub_wholeSpacePenalizedKernel_of_eqOn`.
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
  Module Real Set Topology
open scoped Convolution ContDiff ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Definition and Basic Unfolding of `wholeSpacePenalizedKernel` -/

/-- Whole-space backward fundamental solution for
`∂_t v + (1 / 2) Δ_x v + fderiv ℝ (v t) x (b t x) - V t x * v t x = 0`, constructed via Levi's
backward Volterra resolvent `leviResolvent`. -/
def wholeSpacePenalizedKernel {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  if t < u then
    TauCeti.heatKernel ((u - t) / 2) (y - x) +
      ∫ s in Ioo t u, ∫ z,
        TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y
  else 0

/-- Definitional unfolding of `wholeSpacePenalizedKernel`. -/
theorem wholeSpacePenalizedKernel_def {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    wholeSpacePenalizedKernel b V t x u y =
      if t < u then
        TauCeti.heatKernel ((u - t) / 2) (y - x) +
          ∫ s in Ioo t u, ∫ z,
            TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y
      else 0 :=
  rfl

/-- `wholeSpacePenalizedKernel` vanishes whenever `u ≤ t`. -/
@[simp]
theorem wholeSpacePenalizedKernel_of_le {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t u : ℝ} {x y : EuclideanSpace ℝ ι} (hut : u ≤ t) :
    wholeSpacePenalizedKernel b V t x u y = 0 := by
  simp [wholeSpacePenalizedKernel_def, not_lt.mpr hut]

/-- Unfolding of `wholeSpacePenalizedKernel` for `t < u`. -/
theorem wholeSpacePenalizedKernel_of_lt {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t u : ℝ} {x y : EuclideanSpace ℝ ι} (htu : t < u) :
    wholeSpacePenalizedKernel b V t x u y =
      TauCeti.heatKernel ((u - t) / 2) (y - x) +
        ∫ s in Ioo t u, ∫ z,
          TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b V s z u y := by
  simp [wholeSpacePenalizedKernel_def, htu]

/-- Representation of `wholeSpacePenalizedKernel` via `backwardDuhamel` for `t < u`. -/
theorem wholeSpacePenalizedKernel_eq_add_backwardDuhamel {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t u : ℝ} {x y : EuclideanSpace ℝ ι} (htu : t < u) :
    wholeSpacePenalizedKernel b V t x u y =
      TauCeti.heatKernel ((u - t) / 2) (y - x) +
        backwardDuhamel (fun s z ↦ leviResolvent b V s z u y) t x u := by
  rw [wholeSpacePenalizedKernel_of_lt htu, backwardDuhamel_of_lt htu]

/-! ### 2. Joint Continuity on `{t < u}` and Joint Borel Measurability -/

/-- Joint continuity of `wholeSpacePenalizedKernel b V` on `{q | q.1.1 < q.2.1}`. -/
theorem continuousOn_wholeSpacePenalizedKernel {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        wholeSpacePenalizedKernel b V q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} := by
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  let K_h : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ := fun t x s z ↦
    if t < s then TauCeti.heatKernel ((s - t) / 2) (z - x) else 0
  have hKh_cont : ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        K_h q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} :=
    continuousOn_backwardHeatHalf.congr fun q hq ↦ by
      have hlt : q.1.1 < q.2.1 := hq
      simp [K_h, hlt]
  have hduhamel_cont : ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        ∫ s in Ioo q.1.1 q.2.1, ∫ z,
          K_h q.1.1 q.1.2 s z * leviResolvent b V s z q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} := by
    refine continuousOn_volterraStep hKh_cont (continuousOn_leviResolvent hbV)
      (fun t x s z hst ↦ by simp [K_h, not_lt.mpr hst])
      (fun s z u y hus ↦ leviResolvent_of_le hus)
      (a := 1) (b_exp := 1 / 2) (C_K := 2 ^ (d / 2)) (C_G := 2 * C_Φ) (μ_K := 0) (μ_G := C_Φ + 1)
      zero_lt_one (by norm_num) (by positivity) (by positivity) le_rfl (by positivity)
      (fun t s hts x z ↦ ?_) (fun s u hsu z y ↦ ?_)
    · have hts_pos : 0 < s - t := sub_pos.mpr hts
      simp only [K_h, hts, ↓reduceIte, zero_mul, exp_zero, mul_one, sub_self, rpow_zero,
        abs_of_pos (TauCeti.heatKernel_pos (half_pos hts_pos) _)]
      exact heatKernel_half_le_mul hts_pos (z - x)
    · have hsu_pos : 0 < u - s := sub_pos.mpr hsu
      have h1 : 1 ≤ exp (u - s) * (u - s) ^ (-1 / 2 : ℝ) :=
        one_le_exp_mul_rpow_neg_half hsu_pos
      have hrp : (u - s) ^ (-1 / 2 : ℝ) + 1 ≤
          2 * exp (u - s) * (u - s) ^ (1 / 2 - 1 : ℝ) := by
        have he1 : 1 ≤ exp (u - s) := one_le_exp hsu_pos.le
        have hnn : 0 ≤ (u - s) ^ (-1 / 2 : ℝ) := by positivity
        rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
        nlinarith
      refine (hΦ_bd hsu z y).trans ?_
      have hK_nn : 0 ≤ TauCeti.heatKernel (u - s) (y - z) :=
        (TauCeti.heatKernel_pos hsu_pos _).le
      calc C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)) *
            TauCeti.heatKernel (u - s) (y - z)
          ≤ C_Φ * (2 * exp (u - s) * (u - s) ^ (1 / 2 - 1 : ℝ)) * exp (C_Φ * (u - s)) *
              TauCeti.heatKernel (u - s) (y - z) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrp hCΦ.le) (exp_pos _).le) hK_nn
        _ = 2 * C_Φ * exp ((C_Φ + 1) * (u - s)) * (u - s) ^ (1 / 2 - 1 : ℝ) *
              TauCeti.heatKernel (u - s) (y - z) := by
            have hexp_add : exp (u - s) * exp (C_Φ * (u - s)) = exp ((C_Φ + 1) * (u - s)) := by
              rw [← exp_add]
              congr 1
              ring
            linear_combination
              2 * C_Φ * (u - s) ^ (1 / 2 - 1 : ℝ) * TauCeti.heatKernel (u - s) (y - z) * hexp_add
  refine (continuousOn_backwardHeatHalf.add hduhamel_cont).congr fun q hq ↦ ?_
  have hlt : q.1.1 < q.2.1 := hq
  rw [wholeSpacePenalizedKernel_of_lt hlt]
  dsimp only [Pi.add_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [K_h]
  simp [hs.1]

/-- Joint Borel measurability of `wholeSpacePenalizedKernel b V`. -/
theorem measurable_wholeSpacePenalizedKernel {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    Measurable
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        wholeSpacePenalizedKernel b V q.1.1 q.1.2 q.2.1 q.2.2) :=
  measurable_of_continuousOn_open_of_eq_zero
    (isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))
    (continuousOn_wholeSpacePenalizedKernel hbV)
    fun _ hq ↦ wholeSpacePenalizedKernel_of_le (not_lt.mp hq)

/-! ### 3. Gaussian Upper Bounds, Spatial Integrability, and `V = 0` Short-Time Lower Bound -/

/-- Global Gaussian upper bound for `|wholeSpacePenalizedKernel b V t x u y|`. -/
theorem exists_abs_wholeSpacePenalizedKernel_le {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V) :
    ∃ C > 0, ∀ ⦃t u : ℝ⦄, t < u → ∀ x y,
      |wholeSpacePenalizedKernel b V t x u y| ≤
        C * exp (C * (u - t)) * TauCeti.heatKernel (u - t) (y - x) := by
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  set C : ℝ := 2 ^ (d / 2) * (1 + 2 * C_Φ) + C_Φ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t u htu x y ↦ ?_⟩
  have hτ_pos : 0 < u - t := sub_pos.mpr htu
  have hduh := (integrable_and_abs_duhamel_leviResolvent_le hbV hCΦ.le hCΦ.le hCΦ.le
    (fun s u' hsu z y' ↦ (hΦ_bd hsu z y').trans_eq (by ring)) htu x y).2.2
  rw [wholeSpacePenalizedKernel_of_lt htu]
  have hK0 : |TauCeti.heatKernel ((u - t) / 2) (y - x)| ≤
      2 ^ (d / 2) * TauCeti.heatKernel (u - t) (y - x) := by
    rw [abs_of_pos (TauCeti.heatKernel_pos (half_pos hτ_pos) _)]
    exact heatKernel_half_le_mul hτ_pos (y - x)
  have hsqrt_le : 2 * √(u - t) ≤ exp (u - t) := by
    have hsq : 2 * √(u - t) ≤ (u - t) + 1 := by
      nlinarith [sq_nonneg (√(u - t) - 1), sq_sqrt hτ_pos.le]
    exact hsq.trans (add_one_le_exp (u - t))
  have hlin_le : u - t ≤ exp (u - t) :=
    (by linarith : u - t ≤ (u - t) + 1).trans (add_one_le_exp (u - t))
  have hexp_prod : exp (u - t) * exp (C_Φ * (u - t)) ≤ exp (C * (u - t)) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hC_ge : 1 + C_Φ ≤ C := by
      have hpos_aux : 0 ≤ 2 ^ (d / 2) * (1 + 2 * C_Φ) := by positivity
      simp only [C]
      linarith
    nlinarith
  have hexp1 : 1 ≤ exp (C * (u - t)) := one_le_exp (by positivity)
  have hK_nn : 0 ≤ TauCeti.heatKernel (u - t) (y - x) := (TauCeti.heatKernel_pos hτ_pos _).le
  refine (abs_add_le _ _).trans ((add_le_add hK0 hduh).trans ?_)
  have hmid : 2 ^ (d / 2) + 2 ^ (d / 2) * (2 * C_Φ * √(u - t) + C_Φ * (u - t)) *
      exp (C_Φ * (u - t)) ≤ C * exp (C * (u - t)) := by
    have h2 : 2 * C_Φ * √(u - t) + C_Φ * (u - t) ≤ 2 * C_Φ * exp (u - t) := by nlinarith
    have h3 : (2 * C_Φ * √(u - t) + C_Φ * (u - t)) * exp (C_Φ * (u - t)) ≤
        2 * C_Φ * exp (C * (u - t)) := by
      calc (2 * C_Φ * √(u - t) + C_Φ * (u - t)) * exp (C_Φ * (u - t))
          ≤ (2 * C_Φ * exp (u - t)) * exp (C_Φ * (u - t)) :=
            mul_le_mul_of_nonneg_right h2 (exp_pos _).le
        _ = 2 * C_Φ * (exp (u - t) * exp (C_Φ * (u - t))) := by ring
        _ ≤ 2 * C_Φ * exp (C * (u - t)) :=
            mul_le_mul_of_nonneg_left hexp_prod (by positivity)
    have hd2_pos : 0 < (2 : ℝ) ^ (d / 2) := by positivity
    have hexpC_pos : 0 < exp (C * (u - t)) := exp_pos _
    have hC_def : 2 ^ (d / 2) * (1 + 2 * C_Φ) + C_Φ + 1 = C := rfl
    nlinarith [mul_le_mul_of_nonneg_left h3 hd2_pos.le,
      mul_le_mul_of_nonneg_left hexp1 hd2_pos.le]
  calc 2 ^ (d / 2) * TauCeti.heatKernel (u - t) (y - x) +
        2 ^ (d / 2) * (2 * C_Φ * √(u - t) + C_Φ * (u - t)) * exp (C_Φ * (u - t)) *
          TauCeti.heatKernel (u - t) (y - x)
      = (2 ^ (d / 2) + 2 ^ (d / 2) * (2 * C_Φ * √(u - t) + C_Φ * (u - t)) *
          exp (C_Φ * (u - t))) * TauCeti.heatKernel (u - t) (y - x) := by ring
    _ ≤ C * exp (C * (u - t)) * TauCeti.heatKernel (u - t) (y - x) :=
        mul_le_mul_of_nonneg_right hmid hK_nn

/-- Spatial integrability of `y ↦ wholeSpacePenalizedKernel b V t x u y` for `t < u`. -/
theorem integrable_wholeSpacePenalizedKernel {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ wholeSpacePenalizedKernel b V t x u y) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_wholeSpacePenalizedKernel_le hbV
  have hdom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
    (sub_pos.mpr htu)).comp_sub_right x).const_mul (C * exp (C * (u - t)))
  have hm : Measurable (fun y : EuclideanSpace ℝ ι ↦ wholeSpacePenalizedKernel b V t x u y) :=
    (measurable_wholeSpacePenalizedKernel hbV).comp
      ((measurable_const (a := (t, x))).prodMk (measurable_const.prodMk measurable_id))
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbd htu x y

/-- `(α, L)`-independent Gaussian upper bound at `V = 0`. -/
theorem exists_wholeSpacePenalizedKernel_zero_gaussian_bound
    (ι : Type*) [Fintype ι] [Nonempty ι] (M : ℝ) (hM : 0 ≤ M) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {α L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
        IsGlobalDriftPot α M L 0 b 0 →
        ∀ ⦃t u : ℝ⦄, t < u → ∀ x y,
          wholeSpacePenalizedKernel b 0 t x u y ≤
            C₀ * Real.exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x) := by
  obtain ⟨A, hA, hΦ_zero⟩ := exists_abs_leviResolvent_zero_le ι M hM
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hd_eq : d = (Fintype.card ι : ℝ) := by simp [d, finrank_euclideanSpace]
  have h2d_gt : 1 < (2 : ℝ) ^ (d / 2) := by
    rw [hd_eq]
    exact one_lt_rpow one_lt_two (half_pos hd_pos)
  set C₀ : ℝ := 2 ^ (d / 2) * (1 + A + π * A ^ 2) + 2 * π * A ^ 2 + 1
  have hC₀_aux : 0 ≤ 2 ^ (d / 2) * (A + π * A ^ 2) + 2 * π * A ^ 2 := by positivity
  refine ⟨C₀, by linarith, fun {α L b} hb0 t u htu x y ↦ ?_⟩
  have hτ_pos : 0 < u - t := sub_pos.mpr htu
  have hduh := (integrable_and_abs_duhamel_leviResolvent_le hb0 hA.le (by positivity)
    (by positivity) (hΦ_zero hb0.norm_drift_le) htu x y).2.2
  rw [wholeSpacePenalizedKernel_of_lt htu]
  have hK0 : TauCeti.heatKernel ((u - t) / 2) (y - x) ≤
      2 ^ (d / 2) * TauCeti.heatKernel (u - t) (y - x) :=
    heatKernel_half_le_mul hτ_pos (y - x)
  have hsqrt_le : 2 * √(u - t) ≤ exp (u - t) := by
    have hsq : 2 * √(u - t) ≤ (u - t) + 1 := by
      nlinarith [sq_nonneg (√(u - t) - 1), sq_sqrt hτ_pos.le]
    exact hsq.trans (add_one_le_exp (u - t))
  have hlin_le : u - t ≤ exp (u - t) :=
    (by linarith : u - t ≤ (u - t) + 1).trans (add_one_le_exp (u - t))
  have hexp_prod : exp (u - t) * exp (2 * π * A ^ 2 * (u - t)) ≤ exp (C₀ * (u - t)) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hC_ge : 1 + 2 * π * A ^ 2 ≤ C₀ := by
      have hC₀_aux2 : 0 ≤ 2 ^ (d / 2) * (1 + A + π * A ^ 2) := by positivity
      simp only [C₀]
      linarith
    nlinarith
  have hexp1 : 1 ≤ exp (C₀ * (u - t)) := one_le_exp (by positivity)
  have hK_nn : 0 ≤ TauCeti.heatKernel (u - t) (y - x) := (TauCeti.heatKernel_pos hτ_pos _).le
  have h2 : 2 * A * √(u - t) + π * A ^ 2 * (u - t) ≤ (A + π * A ^ 2) * exp (u - t) := by
    have h2a := mul_le_mul_of_nonneg_left hsqrt_le hA.le
    have h2b := mul_le_mul_of_nonneg_left hlin_le (by positivity : 0 ≤ π * A ^ 2)
    linarith
  have h3 : (2 * A * √(u - t) + π * A ^ 2 * (u - t)) * exp (2 * π * A ^ 2 * (u - t)) ≤
      (A + π * A ^ 2) * exp (C₀ * (u - t)) := by
    calc (2 * A * √(u - t) + π * A ^ 2 * (u - t)) * exp (2 * π * A ^ 2 * (u - t))
        ≤ ((A + π * A ^ 2) * exp (u - t)) * exp (2 * π * A ^ 2 * (u - t)) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = (A + π * A ^ 2) * (exp (u - t) * exp (2 * π * A ^ 2 * (u - t))) := by ring
      _ ≤ (A + π * A ^ 2) * exp (C₀ * (u - t)) :=
          mul_le_mul_of_nonneg_left hexp_prod (by positivity)
  have hd2_pos : 0 < (2 : ℝ) ^ (d / 2) := by positivity
  have hmid : 2 ^ (d / 2) +
      2 ^ (d / 2) * (2 * A * √(u - t) + π * A ^ 2 * (u - t)) * exp (2 * π * A ^ 2 * (u - t)) ≤
      C₀ * exp (C₀ * (u - t)) := by
    have htail_nn : 0 ≤ (2 * π * A ^ 2 + 1) * exp (C₀ * (u - t)) := by positivity
    have hm1 := mul_le_mul_of_nonneg_left h3 hd2_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hexp1 hd2_pos.le
    simp only [C₀]
    linarith
  refine (add_le_add hK0 ((le_abs_self _).trans hduh)).trans ?_
  calc 2 ^ (d / 2) * TauCeti.heatKernel (u - t) (y - x) +
        2 ^ (d / 2) * (2 * A * √(u - t) + π * A ^ 2 * (u - t)) *
          exp (2 * π * A ^ 2 * (u - t)) * TauCeti.heatKernel (u - t) (y - x)
      = (2 ^ (d / 2) +
          2 ^ (d / 2) * (2 * A * √(u - t) + π * A ^ 2 * (u - t)) *
            exp (2 * π * A ^ 2 * (u - t))) * TauCeti.heatKernel (u - t) (y - x) := by ring
    _ ≤ C₀ * exp (C₀ * (u - t)) * TauCeti.heatKernel (u - t) (y - x) :=
        mul_le_mul_of_nonneg_right hmid hK_nn

/-- `(α, L)`-independent short-time paraboloid lower bound at `V = 0`. -/
theorem exists_wholeSpacePenalizedKernel_zero_short_time_lower
    (ι : Type*) [Fintype ι] [Nonempty ι] (M : ℝ) (hM : 0 ≤ M) :
    ∃ τ₀ c₀ : ℝ, 0 < τ₀ ∧ 0 < c₀ ∧
      ∀ {α L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
        IsGlobalDriftPot α M L 0 b 0 →
        ∀ ⦃t u : ℝ⦄, t < u → u - t ≤ τ₀ → ∀ x y,
          ‖y - x‖ ≤ 2 * √(u - t) →
          c₀ * (u - t) ^ (-(Fintype.card ι : ℝ) / 2) ≤
            wholeSpacePenalizedKernel b 0 t x u y := by
  obtain ⟨A, hA, hΦ_zero⟩ := exists_abs_leviResolvent_zero_le ι M hM
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set d : ℝ := (Fintype.card ι : ℝ)
  have hfin_eq : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by
    simp [d, finrank_euclideanSpace]
  set R_A : ℝ := (2 * A + π * A ^ 2) * exp (2 * π * A ^ 2) + 1
  have hRA_pos : 0 < R_A := by positivity
  set τ₀ : ℝ := min 1 ((exp (-2) / (2 * R_A)) ^ 2)
  set c₀ : ℝ := (1 / 2 : ℝ) * (2 * π) ^ (-d / 2) * exp (-2)
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨τ₀, c₀, hτ₀_pos, hc₀_pos, fun {α L b} hb0 t u htu hle_τ₀ x y hxy ↦ ?_⟩
  set τ : ℝ := u - t
  have hτ_pos : 0 < τ := sub_pos.mpr htu
  have hτ_le1 : τ ≤ 1 := hle_τ₀.trans (min_le_left _ _)
  have hsqrt_τ : √τ ≤ exp (-2) / (2 * R_A) :=
    (sqrt_le_sqrt (hle_τ₀.trans (min_le_right _ _))).trans_eq (sqrt_sq (by positivity))
  have hlead_ge : 2 * c₀ * τ ^ (-d / 2) ≤ TauCeti.heatKernel (τ / 2) (y - x) := by
    rw [TauCeti.heatKernel_apply, hfin_eq,
      show 4 * π * (τ / 2) = (2 * π) * τ by ring,
      mul_rpow (by positivity) hτ_pos.le]
    have hnorm_sq : ‖y - x‖ ^ 2 ≤ 4 * τ := by
      have hsq := sq_le_sq' (by linarith [norm_nonneg (y - x), sqrt_nonneg τ]) hxy
      rwa [mul_pow, sq_sqrt hτ_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    have hexp_ge : exp (-2) ≤ exp (-‖y - x‖ ^ 2 / (4 * (τ / 2))) := by
      refine exp_le_exp.mpr ?_
      rw [show 4 * (τ / 2) = 2 * τ by ring, le_div_iff₀ (by positivity)]
      linarith
    calc 2 * c₀ * τ ^ (-d / 2)
        = (2 * π) ^ (-d / 2) * τ ^ (-d / 2) * exp (-2) := by
          simp only [c₀]
          ring
      _ ≤ (2 * π) ^ (-d / 2) * τ ^ (-d / 2) * exp (-‖y - x‖ ^ 2 / (4 * (τ / 2))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hduh := (integrable_and_abs_duhamel_leviResolvent_le hb0 hA.le (by positivity)
    (by positivity) (hΦ_zero hb0.norm_drift_le) htu x y).2.2
  have hpeak : TauCeti.heatKernel τ (y - x) ≤ (4 * π) ^ (-d / 2) * τ ^ (-d / 2) := by
    refine (TauCeti.heatKernel_le hτ_pos (y - x)).trans_eq ?_
    rw [hfin_eq, mul_rpow (by positivity) hτ_pos.le]
  have h2_mul_4 : (2 : ℝ) ^ (d / 2) * (4 * π) ^ (-d / 2) = (2 * π) ^ (-d / 2) := by
    have h2 : (2 : ℝ) ^ (d / 2) = (1 / 2 : ℝ) ^ (-d / 2) := by
      rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, show -(-d / 2) = d / 2 by ring]
    rw [h2, ← mul_rpow (by positivity) (by positivity), show (1 / 2 : ℝ) * (4 * π) = 2 * π by ring]
  have hτ_le_sqrt : τ ≤ √τ := by
    have h1 := mul_le_of_le_one_left (sqrt_nonneg τ) (sqrt_le_one.mpr hτ_le1)
    rwa [mul_self_sqrt hτ_pos.le] at h1
  set I_rem : ℝ := ∫ s in Ioo t u, ∫ z,
    TauCeti.heatKernel ((s - t) / 2) (z - x) * leviResolvent b 0 s z u y
  have hrem_le : |I_rem| ≤ c₀ * τ ^ (-d / 2) := by
    have hexp_le : exp (2 * π * A ^ 2 * τ) ≤ exp (2 * π * A ^ 2) :=
      exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hτ_le1)
    have hlin_sqrt : 2 * A * √τ + π * A ^ 2 * τ ≤ (2 * A + π * A ^ 2) * √τ := by
      have hπ_le : π * A ^ 2 * τ ≤ π * A ^ 2 * √τ :=
        mul_le_mul_of_nonneg_left hτ_le_sqrt (by positivity)
      linarith
    have hprod_RA : (2 * A * √τ + π * A ^ 2 * τ) * exp (2 * π * A ^ 2 * τ) ≤
        (1 / 2 : ℝ) * exp (-2) := by
      calc (2 * A * √τ + π * A ^ 2 * τ) * exp (2 * π * A ^ 2 * τ)
          ≤ ((2 * A + π * A ^ 2) * √τ) * exp (2 * π * A ^ 2) :=
            mul_le_mul hlin_sqrt hexp_le (exp_pos _).le (by positivity)
        _ ≤ R_A * √τ := by
            simp only [R_A]
            nlinarith [sqrt_nonneg τ]
        _ ≤ R_A * (exp (-2) / (2 * R_A)) := mul_le_mul_of_nonneg_left hsqrt_τ hRA_pos.le
        _ = (1 / 2 : ℝ) * exp (-2) := by field_simp [hRA_pos.ne']
    calc |I_rem|
        ≤ 2 ^ (d / 2) * ((2 * A * √τ + π * A ^ 2 * τ) * exp (2 * π * A ^ 2 * τ)) *
            TauCeti.heatKernel τ (y - x) := by
          rw [hfin_eq] at hduh
          exact hduh.trans_eq (by ring)
      _ ≤ 2 ^ (d / 2) * ((1 / 2 : ℝ) * exp (-2)) * ((4 * π) ^ (-d / 2) * τ ^ (-d / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_RA (by positivity)) hpeak
            (TauCeti.heatKernel_pos hτ_pos _).le (by positivity)
      _ = ((2 : ℝ) ^ (d / 2) * (4 * π) ^ (-d / 2)) * ((1 / 2 : ℝ) * exp (-2)) * τ ^ (-d / 2) := by
          ring
      _ = c₀ * τ ^ (-d / 2) := by
          rw [h2_mul_4]
          simp only [c₀]
          ring
  have _ := hd_pos
  rw [wholeSpacePenalizedKernel_of_lt htu]
  have hneg : -(c₀ * τ ^ (-d / 2)) ≤ I_rem := neg_le_of_abs_le hrem_le
  have hsum : c₀ * (u - t) ^ (-(Fintype.card ι : ℝ) / 2) =
      2 * c₀ * τ ^ (-d / 2) + -(c₀ * τ ^ (-d / 2)) := by
    simp only [τ, d]
    ring
  rw [hsum]
  exact add_le_add hlead_ge hneg

/-! ### 4. Terminal Approximate-Identity Limit -/

/-- Convergence to the terminal datum `φ x₀` as `(t, x) → (u⁻, x₀)` for bounded continuous `φ`. -/
theorem tendsto_integral_wholeSpacePenalizedKernel_mul {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    (u : ℝ) (x₀ : EuclideanSpace ℝ ι)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∃ C : ℝ, ∀ y, |φ y| ≤ C) :
    Tendsto
      (fun tx : ℝ × EuclideanSpace ℝ ι ↦ ∫ y, wholeSpacePenalizedKernel b V tx.1 tx.2 u y * φ y)
      (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₀))
      (𝓝 (φ x₀)) := by
  obtain ⟨C₀, hC₀⟩ := hφ_bd
  set M_φ : ℝ := max C₀ 0
  have hMφ_nn : 0 ≤ M_φ := le_max_right _ _
  have hφ_le : ∀ y, ‖φ y‖ ≤ M_φ := fun y ↦ by
    rw [Real.norm_eq_abs]
    exact (hC₀ y).trans (le_max_left _ _)
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hshift1 : Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ (u - tx.1) / 2)
      (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₀)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun tx : ℝ × EuclideanSpace ℝ ι ↦ (u - tx.1) / 2) :=
        (continuous_const.sub continuous_fst).div_const 2
      simpa using (hc.tendsto (u, x₀)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with tx (htx : tx.1 < u)
      exact half_pos (sub_pos.mpr htx)
  have hshift2 : Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ tx.2)
      (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₀)) (𝓝 x₀) :=
    (continuous_snd.tendsto (u, x₀)).mono_left nhdsWithin_le_nhds
  have hconv_lim : Tendsto
      (fun tx : ℝ × EuclideanSpace ℝ ι ↦ (TauCeti.heatKernel ((u - tx.1) / 2) ⋆ φ) tx.2)
      (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₀)) (𝓝 (φ x₀)) :=
    (TauCeti.tendsto_heatKernel_convolution hφ_cont.aestronglyMeasurable
      (ae_of_all _ hφ_le) hφ_cont.continuousAt).comp (hshift1.prodMk hshift2)
  let R_fn : ℝ → ℝ := fun τ ↦
    M_φ * (2 ^ (d / 2) * (2 * C_Φ * √τ + C_Φ * τ) * exp (C_Φ * τ))
  have hR_lim : Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦ R_fn (u - tx.1))
      (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₀)) (𝓝 0) := by
    have hcR : Continuous R_fn := by
      dsimp only [R_fn]
      fun_prop
    have h0 : R_fn (u - u) = 0 := by simp [R_fn]
    rw [← h0]
    exact ((hcR.comp (continuous_const.sub continuous_fst)).tendsto (u, x₀)).mono_left
      nhdsWithin_le_nhds
  have hrem_lim : Tendsto
      (fun tx : ℝ × EuclideanSpace ℝ ι ↦
        (∫ y, wholeSpacePenalizedKernel b V tx.1 tx.2 u y * φ y) -
          (TauCeti.heatKernel ((u - tx.1) / 2) ⋆ φ) tx.2)
      (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₀)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hR_lim
    filter_upwards [self_mem_nhdsWithin] with tx (htx : tx.1 < u)
    have hτ_pos : 0 < u - tx.1 := sub_pos.mpr htx
    have hp_int : Integrable (fun y ↦ wholeSpacePenalizedKernel b V tx.1 tx.2 u y * φ y) :=
      integrable_mul_of_continuous_of_abs_le
        (integrable_wholeSpacePenalizedKernel hbV htx tx.2) hφ_cont
        (fun y ↦ by simpa [Real.norm_eq_abs] using hφ_le y)
    have hK_int : Integrable (fun y ↦ TauCeti.heatKernel ((u - tx.1) / 2) (y - tx.2) * φ y) :=
      integrable_mul_of_continuous_of_abs_le
        ((TauCeti.integrable_heatKernel (half_pos hτ_pos)).comp_sub_right tx.2) hφ_cont
        (fun y ↦ by simpa [Real.norm_eq_abs] using hφ_le y)
    rw [heatKernel_convolution_eq_integral_sub, ← integral_sub hp_int hK_int]
    have hdom_y := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) hτ_pos).comp_sub_right
      tx.2).const_mul (R_fn (u - tx.1))
    refine (norm_integral_le_of_norm_le hdom_y (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · rw [← sub_mul, wholeSpacePenalizedKernel_of_lt htx, add_sub_cancel_left,
        Real.norm_eq_abs, abs_mul]
      have hduh := (integrable_and_abs_duhamel_leviResolvent_le hbV hCΦ.le hCΦ.le hCΦ.le
        (fun s u' hsu z y' ↦ (hΦ_bd hsu z y').trans_eq (by ring)) htx tx.2 y).2.2
      have hφ_abs : |φ y| ≤ M_φ := by simpa [Real.norm_eq_abs] using hφ_le y
      have hduh_nn : 0 ≤ 2 ^ (d / 2) *
          (2 * C_Φ * √(u - tx.1) + C_Φ * (u - tx.1)) * exp (C_Φ * (u - tx.1)) *
          TauCeti.heatKernel (u - tx.1) (y - tx.2) :=
        mul_nonneg (by positivity) (TauCeti.heatKernel_pos hτ_pos _).le
      refine (mul_le_mul hduh hφ_abs (abs_nonneg _) hduh_nn).trans_eq ?_
      simp only [R_fn]
      ring
    · rw [integral_const_mul, integral_sub_right_eq_self _ tx.2,
        TauCeti.integral_heatKernel hτ_pos, mul_one]
  have hsum := hconv_lim.add hrem_lim
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ add_sub_cancel _ _

/-! ### 5. Classical Penalized Backward PDE for `wholeSpacePenalizedKernel` -/

/-- Classical `C^{1, 2}` backward penalized drift-diffusion equation for
`wholeSpacePenalizedKernel b V` at `(t, x)` with `t < u`. -/
theorem solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    ∃ v_t : ℝ,
      HasDerivAt (fun s ↦ wholeSpacePenalizedKernel b V s x u y) v_t t ∧
      ContDiffAt ℝ 2 (fun z ↦ wholeSpacePenalizedKernel b V t z u y) x ∧
      v_t + (1 / 2 : ℝ) * Δ (fun z ↦ wholeSpacePenalizedKernel b V t z u y) x +
        fderiv ℝ (fun z ↦ wholeSpacePenalizedKernel b V t z u y) x (b t x) -
        V t x * wholeSpacePenalizedKernel b V t x u y = 0 := by
  let Ψ : ℝ → EuclideanSpace ℝ ι → ℝ := fun s z ↦ leviResolvent b V s z u y
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (measurable_leviResolvent hbV).comp (measurable_id.prodMk (measurable_const (a := (u, y))))
  have hΨ_cont_t : ContinuousAt (fun s ↦ Ψ s x) t := by
    have hopen : IsOpen
        {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
      isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have hca := (continuousOn_leviResolvent hbV).continuousAt
      (hopen.mem_nhds (x := ((t, x), (u, y))) htu)
    exact Filter.Tendsto.comp hca (show ContinuousAt (fun s : ℝ ↦ ((s, x), (u, y))) t from
      ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt)
  have ht₁u : (t + u) / 2 < u := by linarith
  have hΨ_near : ∃ (B : ℝ) (H : ℝ≥0), 0 ≤ B ∧
      (∀ s ∈ Icc (t - 1) ((t + u) / 2), ∀ z, |Ψ s z| ≤ B) ∧
      (∀ s ∈ Icc (t - 1) ((t + u) / 2), HolderWith H (1 / 2 : ℝ≥0) (Ψ s)) := by
    obtain ⟨B, H, hB, hbd, hhol⟩ :=
      exists_holderWith_leviResolvent_on_Icc hbV (t₀ := t - 1) ht₁u
    exact ⟨B, H, hB, fun s hs z ↦ hbd s hs z y, fun s hs ↦ hhol s hs y⟩
  obtain ⟨C_Φ, hCΦ, hΦ_bd⟩ := exists_abs_leviResolvent_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hm_K : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ TauCeti.heatKernel p.1 p.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  have hΨ_tail : ∀ ⦃δ : ℝ⦄, 0 < δ → ∃ C_δ ≥ 0, ∀ ⦃s : ℝ⦄, s ∈ Ioo ((t + u) / 2) u →
      ∀ ⦃σ : ℝ⦄, δ ≤ σ → ∀ w : EuclideanSpace ℝ ι,
        Integrable (fun z ↦ TauCeti.heatKernel σ (z - w) * |Ψ s z|) ∧
          (∫ z, TauCeti.heatKernel σ (z - w) * |Ψ s z|) ≤ C_δ * ((u - s) ^ (-1 / 2 : ℝ) + 1) := by
    intro δ hδ
    set C_δ : ℝ := C_Φ * exp (C_Φ * (u - t)) * (4 * π * δ) ^ (-d / 2)
    refine ⟨C_δ, by positivity, fun s hs σ hσ w ↦ ?_⟩
    have hσ_pos : 0 < σ := hδ.trans_le hσ
    have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
    have hus_le : u - s ≤ u - t := by linarith [hs.1]
    set c_s : ℝ := C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - t))
    have hz_dom := (integrable_heatKernel_mul_heatKernel hσ_pos hsu_pos w y).const_mul c_s
    have hpt : ∀ z, ‖TauCeti.heatKernel σ (z - w) * |Ψ s z|‖ ≤
        c_s * (TauCeti.heatKernel σ (z - w) * TauCeti.heatKernel (u - s) (y - z)) := by
      intro z
      rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos hσ_pos _).le (abs_nonneg _))]
      have hΦ_z : |Ψ s z| ≤ c_s * TauCeti.heatKernel (u - s) (y - z) :=
        (hΦ_bd hs.2 z y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hus_le hCΦ.le)) (by positivity))
          (TauCeti.heatKernel_pos hsu_pos _).le)
      refine (mul_le_mul_of_nonneg_left hΦ_z (TauCeti.heatKernel_pos hσ_pos _).le).trans_eq ?_
      ring
    have hm_z : Measurable (fun z : EuclideanSpace ℝ ι ↦
        TauCeti.heatKernel σ (z - w) * |Ψ s z|) :=
      (hm_K.comp (measurable_const.prodMk (measurable_id.sub measurable_const))).mul
        (continuous_abs.measurable.comp (hΨ_meas.comp (measurable_const.prodMk measurable_id)))
    refine ⟨hz_dom.mono' hm_z.aestronglyMeasurable (ae_of_all _ hpt), ?_⟩
    refine (integral_mono_ae (hz_dom.mono' hm_z.aestronglyMeasurable (ae_of_all _ hpt)) hz_dom
      (ae_of_all _ fun z ↦ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hpt z))).trans
      ?_
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hσ_pos hsu_pos w y]
    have hpeak : TauCeti.heatKernel (σ + (u - s)) (y - w) ≤ (4 * π * δ) ^ (-d / 2) :=
      (TauCeti.heatKernel_le (by positivity) _).trans
        (rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)))
    refine (mul_le_mul_of_nonneg_left hpeak (by positivity)).trans_eq ?_
    simp only [c_s, C_δ]
    ring
  obtain ⟨hcd_W, hd_W, hfderiv_W, hint_grad_W⟩ :=
    hasDerivAt_and_contDiffAt_backwardDuhamel htu x hΨ_meas hΨ_cont_t hΨ_near hΨ_tail
  obtain ⟨hcd_K, hd_K⟩ := hasDerivAt_and_contDiff_backwardHeatHalf htu x y
  have hp_eq_t : (fun z ↦ wholeSpacePenalizedKernel b V t z u y) =
      (fun z ↦ TauCeti.heatKernel ((u - t) / 2) (y - z)) +
        fun z ↦ backwardDuhamel Ψ t z u :=
    funext fun z ↦ wholeSpacePenalizedKernel_eq_add_backwardDuhamel htu
  have hcd_p : ContDiff ℝ 2 (fun z ↦ wholeSpacePenalizedKernel b V t z u y) := by
    rw [hp_eq_t]
    exact hcd_K.add hcd_W
  set v_t : ℝ := -(1 / 2 : ℝ) * Δ (fun z ↦ wholeSpacePenalizedKernel b V t z u y) x - Ψ t x
  have hd_p : HasDerivAt (fun s ↦ wholeSpacePenalizedKernel b V s x u y) v_t t := by
    have hlap_add : Δ (fun z ↦ wholeSpacePenalizedKernel b V t z u y) x =
        Δ (fun z ↦ TauCeti.heatKernel ((u - t) / 2) (y - z)) x +
          Δ (fun z ↦ backwardDuhamel Ψ t z u) x := by
      rw [hp_eq_t]
      exact hcd_K.contDiffAt.laplacian_add hcd_W.contDiffAt
    refine ((hd_K.add hd_W).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [v_t]
      rw [hlap_add]
      ring
    · filter_upwards [Iio_mem_nhds htu] with s hs
      dsimp only [Pi.add_apply]
      exact wholeSpacePenalizedKernel_eq_add_backwardDuhamel hs
  refine ⟨v_t, hd_p, hcd_p.contDiffAt, ?_⟩
  have hfderiv_p : fderiv ℝ (fun z ↦ wholeSpacePenalizedKernel b V t z u y) x (b t x) =
      fderiv ℝ (fun z ↦ TauCeti.heatKernel ((u - t) / 2) (y - z)) x (b t x) +
        ∫ s in Ioo t u,
          ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x (b t x) * Ψ s z := by
    rw [hp_eq_t, fderiv_add (hcd_K.differentiable (by norm_num) x)
      (hcd_W.differentiable (by norm_num) x), add_apply, hfderiv_W (b t x)]
  have hduh_int := integrable_and_abs_duhamel_leviResolvent_le hbV hCΦ.le hCΦ.le hCΦ.le
    (fun s u' hsu z y' ↦ (hΦ_bd hsu z y').trans_eq (by ring)) htu x y
  have hgrad_z_int : ∀ ⦃s : ℝ⦄, s ∈ Ioo t u →
      Integrable (fun z ↦
        fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x (b t x) * Ψ s z) := by
    intro s hs
    obtain ⟨A_v, _, hAv_bd⟩ := exists_abs_leviSeed_zero_le ι ‖b t x‖ (norm_nonneg _)
    have hts_pos : 0 < s - t := sub_pos.mpr hs.1
    have hsu_pos : 0 < u - s := sub_pos.mpr hs.2
    set c_z : ℝ := A_v * (s - t) ^ (-1 / 2 : ℝ) *
      (C_Φ * ((u - s) ^ (-1 / 2 : ℝ) + 1) * exp (C_Φ * (u - s)))
    have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y).const_mul c_z
    have hm_Kv : Measurable (fun z : EuclideanSpace ℝ ι ↦
        leviSeed (fun _ _ ↦ b t x) 0 t x s z * Ψ s z) :=
      ((measurable_leviSeed (b := fun _ _ ↦ b t x) (V := 0) continuous_const continuous_const).comp
        ((measurable_const (a := (t, x))).prodMk (measurable_const.prodMk measurable_id))).mul
        (hΨ_meas.comp (measurable_const.prodMk measurable_id))
    refine (hz_dom.mono' hm_Kv.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)).congr
      (ae_of_all _ fun z ↦ by
        dsimp only
        simp [leviSeed_of_lt hs.1])
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 := hAv_bd (fun _ _ ↦ le_rfl) hs.1 x z
    have hb2 := hΦ_bd hs.2 z y
    have hK1_nn : 0 ≤ A_v * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) :=
      mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
    refine (mul_le_mul hb1 hb2 (abs_nonneg _) hK1_nn).trans_eq ?_
    simp only [c_z]
    ring
  have hint_comb : (∫ s in Ioo t u,
        ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x (b t x) * Ψ s z) -
      V t x * (∫ s in Ioo t u, ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ s z) =
      ∫ s in Ioo t u, ∫ z, leviSeed b V t x s z * Ψ s z := by
    rw [← integral_const_mul, ← integral_sub (hint_grad_W (b t x))
      (hduh_int.2.1.const_mul (V t x))]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← integral_const_mul, ← integral_sub (hgrad_z_int hs) ((hduh_int.1 hs).const_mul (V t x))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [leviSeed_of_lt hs.1]
    ring
  simp only [v_t]
  rw [hfderiv_p, wholeSpacePenalizedKernel_of_lt htu]
  have hseed_top : fderiv ℝ (fun z ↦ TauCeti.heatKernel ((u - t) / 2) (y - z)) x (b t x) -
      V t x * TauCeti.heatKernel ((u - t) / 2) (y - x) = leviSeed b V t x u y :=
    (leviSeed_of_lt htu).symm
  have hres_eq := leviResolvent_eq_add_integral hbV htu x y
  dsimp only [Ψ] at hint_comb ⊢
  linarith

/-- When `V t x = 0` and `t < u`, `wholeSpacePenalizedKernel b V` satisfies
`SolvesBackwardDriftHeatAt b` at `(t, x)`. -/
theorem solvesBackwardDriftHeatAt_wholeSpacePenalizedKernel_of_pot_eq_zero {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι)
    (hV0 : V t x = 0) :
    SolvesBackwardDriftHeatAt b (fun s z ↦ wholeSpacePenalizedKernel b V s z u y) t x := by
  obtain ⟨v_t, hdt, hcd, hpde⟩ :=
    solvesPenalizedBackwardDriftHeatAt_wholeSpacePenalizedKernel hbV htu x y
  refine ⟨v_t, hdt, hcd, ?_⟩
  rw [hV0, zero_mul, sub_zero] at hpde
  exact hpde

/-! ### 6. Maximum-Principle Consequences: Nonnegativity, Mass Bound, Antitonicity, Semigroup -/

private theorem leviSemigroup_eq_integral_wholeSpacePenalizedKernel {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u M_φ : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ) (hφ_bd : ∀ y, |φ y| ≤ M_φ) :
    leviSemigroup b V u φ t x = ∫ y, wholeSpacePenalizedKernel b V t x u y * φ y := by
  obtain ⟨hK_int, hduh_int, heq⟩ :=
    leviSemigroup_eq_integral_add hbV htu x hφ_cont hφ_bd
  rw [heq, ← integral_add hK_int hduh_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [wholeSpacePenalizedKernel_of_lt htu]
  ring

private theorem continuousOn_and_bdd_leviSemigroup {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {u M_φ : ℝ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ_cont : Continuous φ) (hMφ_nn : 0 ≤ M_φ) (hφ_bd : ∀ y, |φ y| ≤ M_φ)
    (t₀ : ℝ) :
    ContinuousOn (Function.uncurry (leviSemigroup b V u φ)) (Icc t₀ u ×ˢ univ) ∧
      ∃ B_u ≥ 0, ∀ p ∈ Icc t₀ u ×ˢ (univ : Set (EuclideanSpace ℝ ι)),
        |leviSemigroup b V u φ p.1 p.2| ≤ B_u := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_abs_wholeSpacePenalizedKernel_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  set T_max : ℝ := max (u - t₀) 1
  set B_u : ℝ := max M_φ (M_φ * C * exp (C * T_max))
  have hBu_nn : 0 ≤ B_u := hMφ_nn.trans (le_max_left _ _)
  have hbd_all : ∀ p ∈ Icc t₀ u ×ˢ (univ : Set (EuclideanSpace ℝ ι)),
      |leviSemigroup b V u φ p.1 p.2| ≤ B_u := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    rcases lt_or_ge t u with htu | hut
    · rw [leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV htu x hφ_cont hφ_bd]
      have hτ_pos : 0 < u - t := sub_pos.mpr htu
      have hτ_le : u - t ≤ T_max := (sub_le_sub_left ht.1 u).trans (le_max_left _ _)
      have hdom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) hτ_pos).comp_sub_right
        x).const_mul (M_φ * C * exp (C * T_max))
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hdom (ae_of_all _ fun y ↦ ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hp_y := (hC_bd htu x y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_le hC_pos.le)) hC_pos.le)
          (TauCeti.heatKernel_pos hτ_pos _).le)
        have hp_nn : 0 ≤ C * exp (C * T_max) * TauCeti.heatKernel (u - t) (y - x) :=
          mul_nonneg (by positivity) (TauCeti.heatKernel_pos hτ_pos _).le
        refine (mul_le_mul hp_y (hφ_bd y) (abs_nonneg _) hp_nn).trans_eq ?_
        ring
      · rw [integral_const_mul, integral_sub_right_eq_self _ x,
          TauCeti.integral_heatKernel hτ_pos, mul_one]
        exact le_max_right _ _
    · rw [leviSemigroup_of_le hut]
      exact (hφ_bd x).trans (le_max_left _ _)
  refine ⟨?_, B_u, hBu_nn, hbd_all⟩
  rintro ⟨t₁, x₁⟩ ⟨ht₁, -⟩
  dsimp only at ht₁
  rcases ht₁.2.lt_or_eq with ht₁u | ht₁_eq
  · have hca : ContinuousAt (Function.uncurry (leviSemigroup b V u φ)) (t₁, x₁) := by
      set δ₀ : ℝ := (u - t₁) / 2
      have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr ht₁u)
      set T₁ : ℝ := u - (t₁ - 1)
      have hT₁ : 0 < T₁ := by
        simp only [T₁]
        linarith
      let U : Set (ℝ × EuclideanSpace ℝ ι) :=
        Ioo (t₁ - 1) ((t₁ + u) / 2) ×ˢ Metric.ball x₁ 1
      have hU_nhds : U ∈ 𝓝 (t₁, x₁) :=
        prod_mem_nhds
          (Ioo_mem_nhds (by linarith : t₁ - 1 < t₁) (by linarith : t₁ < (t₁ + u) / 2))
          (Metric.ball_mem_nhds x₁ zero_lt_one)
      set C_dom : ℝ := M_φ * C * exp (C * T₁) *
        (2 * T₁ / δ₀) ^ (d / 2) * exp (1 / (4 * δ₀))
      have hdom_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
          C_dom * TauCeti.heatKernel (2 * T₁) (y - x₁)) :=
        ((TauCeti.integrable_heatKernel (by positivity)).comp_sub_right x₁).const_mul C_dom
      have hca_int : ContinuousAt
          (fun p : ℝ × EuclideanSpace ℝ ι ↦ ∫ y, wholeSpacePenalizedKernel b V p.1 p.2 u y * φ y)
          (t₁, x₁) := by
        refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hdom_int ?_
        · filter_upwards [hU_nhds] with p _
          have hm_p : Measurable (fun y ↦ wholeSpacePenalizedKernel b V p.1 p.2 u y * φ y) :=
            ((measurable_wholeSpacePenalizedKernel hbV).comp
              ((measurable_const (a := p)).prodMk
                (measurable_const.prodMk measurable_id))).mul hφ_cont.measurable
          exact hm_p.aestronglyMeasurable
        · filter_upwards [hU_nhds] with p hp
          refine ae_of_all _ fun y ↦ ?_
          have hpu : p.1 < u := hp.1.2.trans (by linarith)
          have hτ_pos : 0 < u - p.1 := sub_pos.mpr hpu
          have hτ_ge : δ₀ ≤ u - p.1 := by
            simp only [δ₀]
            linarith [hp.1.2]
          have hτ_le : u - p.1 ≤ T₁ := by
            simp only [T₁]
            linarith [hp.1.1]
          have hK_dom := heatKernel_le_dom_of_mem_Icc_of_ball hδ₀ hτ_ge hτ_le (y := y) hp.2
          rw [Real.norm_eq_abs, abs_mul]
          have hK2_nn : 0 ≤ (2 * T₁ / δ₀) ^ (d / 2) * exp (1 / (4 * δ₀)) *
              TauCeti.heatKernel (2 * T₁) (y - x₁) :=
            mul_nonneg (by positivity) (TauCeti.heatKernel_pos (by positivity) _).le
          have hp_y := (hC_bd hpu p.2 y).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_le hC_pos.le)) hC_pos.le)
            hK_dom (TauCeti.heatKernel_pos hτ_pos _).le (by positivity))
          refine (mul_le_mul hp_y (hφ_bd y) (abs_nonneg _)
            (mul_nonneg (by positivity) hK2_nn)).trans_eq ?_
          simp only [C_dom]
          ring
        · refine ae_of_all _ fun y ↦ ?_
          have hopen : IsOpen
              {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
            isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
          have hca_p := (continuousOn_wholeSpacePenalizedKernel hbV).continuousAt
            (hopen.mem_nhds (x := ((t₁, x₁), (u, y))) ht₁u)
          exact (Filter.Tendsto.comp hca_p
            (show ContinuousAt (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) (t₁, x₁) from
              (continuous_id.prodMk continuous_const).continuousAt)).mul
            continuousAt_const
      refine hca_int.congr (Filter.eventually_of_mem
        (prod_mem_nhds (Iio_mem_nhds ht₁u) univ_mem) fun p hp ↦ ?_)
      exact (leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV hp.1 p.2 hφ_cont hφ_bd).symm
    exact hca.continuousWithinAt
  · rw [ht₁_eq]
    have hsub_u : Icc t₀ u ×ˢ (univ : Set (EuclideanSpace ℝ ι)) ⊆
        {tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u} ∪ {tx : ℝ × EuclideanSpace ℝ ι | tx.1 = u} := by
      rintro ⟨t, x⟩ ⟨ht, -⟩
      exact ht.2.lt_or_eq
    have hlt_lim : Tendsto (Function.uncurry (leviSemigroup b V u φ))
        (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u}] (u, x₁))
        (𝓝 (leviSemigroup b V u φ u x₁)) := by
      rw [leviSemigroup_of_le le_rfl]
      refine (tendsto_integral_wholeSpacePenalizedKernel_mul hbV u x₁ hφ_cont
        ⟨M_φ, hφ_bd⟩).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with tx (htx : tx.1 < u)
      exact (leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV htx tx.2 hφ_cont hφ_bd).symm
    have heq_lim : Tendsto (Function.uncurry (leviSemigroup b V u φ))
        (𝓝[{tx : ℝ × EuclideanSpace ℝ ι | tx.1 = u}] (u, x₁))
        (𝓝 (leviSemigroup b V u φ u x₁)) := by
      rw [leviSemigroup_of_le le_rfl]
      refine ((hφ_cont.comp continuous_snd).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with tx (htx : tx.1 = u)
      exact (leviSemigroup_of_le htx.symm.le).symm
    have hunion : ContinuousWithinAt (Function.uncurry (leviSemigroup b V u φ))
        ({tx : ℝ × EuclideanSpace ℝ ι | tx.1 < u} ∪
          {tx : ℝ × EuclideanSpace ℝ ι | tx.1 = u}) (u, x₁) := by
      rw [ContinuousWithinAt, nhdsWithin_union]
      exact Filter.tendsto_sup.mpr ⟨hlt_lim, heq_lim⟩
    exact hunion.mono hsub_u

/-- Shared time-reversal wrapper turning `leviSemigroup b V u φ` into a classical forward parabolic
solution on `[0, s₀ - t₀] × E` for any `t₀ < s₀ ≤ u`. -/
private theorem timeRev_leviSemigroup_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t₀ s₀ u M_φ : ℝ} (hs₀u : s₀ ≤ u)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hMφ_nn : 0 ≤ M_φ) (hφ_bd : ∀ y, |φ y| ≤ M_φ) :
    ContinuousOn (Function.uncurry fun τ z ↦ leviSemigroup b V u φ (s₀ - τ) z)
      (Icc 0 (s₀ - t₀) ×ˢ univ) ∧
    (∃ B_u ≥ 0, ∀ τ ∈ Icc 0 (s₀ - t₀), ∀ z, |leviSemigroup b V u φ (s₀ - τ) z| ≤ B_u) ∧
    (∀ ⦃τ : ℝ⦄, τ ∈ Ioo 0 (s₀ - t₀) → ∀ z : EuclideanSpace ℝ ι,
      ContDiffAt ℝ 2 (fun z' ↦ leviSemigroup b V u φ (s₀ - τ) z') z ∧
      DifferentiableAt ℝ (fun r ↦ leviSemigroup b V u φ (s₀ - r) z) τ ∧
      deriv (fun r ↦ leviSemigroup b V u φ (s₀ - r) z) τ -
        (∑ i, ∑ j, ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) i j *
            fderiv ℝ (fderiv ℝ (fun z' ↦ leviSemigroup b V u φ (s₀ - τ) z')) z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (fun z' ↦ leviSemigroup b V u φ (s₀ - τ) z') z (b (s₀ - τ) z) +
          (-V (s₀ - τ) z) * leviSemigroup b V u φ (s₀ - τ) z) = 0) := by
  obtain ⟨hcont_u, B_u, hBu_nn, hbd_u⟩ :=
    continuousOn_and_bdd_leviSemigroup hbV hφ_cont hMφ_nn hφ_bd t₀
  have hmem_sub : ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 (s₀ - t₀) → s₀ - τ ∈ Icc t₀ u := fun τ hτ ↦
    ⟨by linarith [hτ.2], by linarith [hτ.1, hs₀u]⟩
  refine ⟨hcont_u.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp ↦ ⟨hmem_sub hp.1, trivial⟩),
    ⟨B_u, hBu_nn, fun τ hτ z ↦ hbd_u (s₀ - τ, z) ⟨hmem_sub hτ, trivial⟩⟩,
    fun τ hτ z ↦ ?_⟩
  obtain ⟨w_t, hdw, hcdw, hpdew⟩ :=
    solvesPenalizedBackwardPDE_leviSemigroup (t := s₀ - τ) (u := u) hbV
      (by linarith [hτ.1, hs₀u]) z hφ_cont hMφ_nn hφ_bd
  have hd_rev : HasDerivAt (fun r ↦ leviSemigroup b V u φ (s₀ - r) z) (-w_t) τ :=
    (hdw.comp τ ((hasDerivAt_const τ s₀).sub (hasDerivAt_id τ))).congr_deriv (by ring)
  refine ⟨hcdw, hd_rev.differentiableAt, ?_⟩
  rw [hd_rev.deriv, ← half_laplacian_eq_sum_fderiv_fderiv (leviSemigroup b V u φ (s₀ - τ)) z]
  linarith [hpdew]

/-- Nonnegativity of `wholeSpacePenalizedKernel b V`. -/
theorem wholeSpacePenalizedKernel_nonneg {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    0 ≤ wholeSpacePenalizedKernel b V t x u y := by
  classical
  rcases le_or_gt u t with hut | htu
  · rw [wholeSpacePenalizedKernel_of_le hut]
  have hopen : IsOpen
      {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
    isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  have hcont_y : ContinuousAt (fun y' ↦ wholeSpacePenalizedKernel b V t x u y') y :=
    Filter.Tendsto.comp ((continuousOn_wholeSpacePenalizedKernel hbV).continuousAt
      (hopen.mem_nhds (x := ((t, x), (u, y))) htu))
      (show ContinuousAt (fun y' : EuclideanSpace ℝ ι ↦ ((t, x), (u, y'))) y from
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt)
  refine nonneg_of_integral_mul_tent_nonneg (integrable_wholeSpacePenalizedKernel hbV htu x)
    hcont_y fun φ hφ_cont hφ_01 ↦ ?_
  have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (hφ_01 z).1]
    exact (hφ_01 z).2
  obtain ⟨hv_cont, ⟨B_u, _, hbd_u⟩, hpde_v⟩ :=
    timeRev_leviSemigroup_props hbV (t₀ := t) le_rfl hφ_cont zero_le_one hφ_abs
  let v : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ z ↦ leviSemigroup b V u φ (u - τ) z
  have hbdd_0v : BddAbove (Function.uncurry ((0 : ℝ → EuclideanSpace ℝ ι → ℝ) - v) ''
      (Icc 0 (u - t) ×ˢ univ)) := by
    refine ⟨B_u, ?_⟩
    rintro _ ⟨⟨τ, z⟩, hp, rfl⟩
    have hb := (abs_le.mp (hbd_u τ hp.1 z)).1
    simp only [Function.uncurry_apply_pair, Pi.sub_apply, Pi.zero_apply, v]
    linarith
  have hle := le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))
    (b := fun τ z ↦ b (u - τ) z) (c := fun τ z ↦ -V (u - τ) z)
    (u := 0) (v := v) (T := u - t) (Lam := Fintype.card ι) (β := M) (γ := 0)
    (fun _ _ _ ξ ↦ half_one_toQuadraticForm_nonneg ξ)
    (fun _ _ z ↦ half_one_trace_le z)
    (fun τ _ z ↦ (hbV.norm_drift_le (u - τ) z).trans
      (by nlinarith [hbV.drift_bound_nonneg, norm_nonneg z]))
    (fun τ _ z ↦ neg_nonpos.mpr (hbV.pot_nonneg (u - τ) z))
    continuousOn_const hv_cont hbdd_0v
    (fun _ _ _ ↦ contDiffAt_const)
    (fun τ hτ z ↦ (hpde_v hτ z).1)
    (fun _ _ _ ↦ differentiableAt_const 0)
    (fun τ hτ z ↦ (hpde_v hτ z).2.1)
    (fun τ hτ z ↦ by
      change deriv _ τ - _ ≤ deriv (fun r ↦ leviSemigroup b V u φ (u - r) z) τ - _
      rw [(hpde_v hτ z).2.2]
      simp)
    (fun z ↦ by
      dsimp only [Pi.zero_apply, v]
      rw [sub_zero, leviSemigroup_of_le le_rfl]
      exact (hφ_01 z).1)
    ⟨(sub_pos.mpr htu).le, le_rfl⟩ x
  rw [← leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV htu x hφ_cont hφ_abs]
  simpa [v, sub_sub_cancel] using hle

/-- Sub-Markov mass bound `∫ y, wholeSpacePenalizedKernel b V t x u y ≤ 1` for `t < u`. -/
theorem integral_wholeSpacePenalizedKernel_le_one {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t u : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, wholeSpacePenalizedKernel b V t x u y ≤ 1 := by
  classical
  let φ₁ : EuclideanSpace ℝ ι → ℝ := fun _ ↦ 1
  have h1_abs : ∀ z : EuclideanSpace ℝ ι, |φ₁ z| ≤ 1 := fun _ ↦ by simp [φ₁]
  obtain ⟨hv_cont, ⟨B_u, _, hbd_u⟩, hpde_v⟩ :=
    timeRev_leviSemigroup_props (φ := φ₁) hbV (t₀ := t) le_rfl continuous_const zero_le_one h1_abs
  let v : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ z ↦ leviSemigroup b V u φ₁ (u - τ) z
  let one_fn : ℝ → EuclideanSpace ℝ ι → ℝ := fun _ _ ↦ 1
  have hbdd_v1 : BddAbove (Function.uncurry (v - one_fn) '' (Icc 0 (u - t) ×ˢ univ)) := by
    refine ⟨B_u, ?_⟩
    rintro _ ⟨⟨τ, z⟩, hp, rfl⟩
    have hb := (abs_le.mp (hbd_u τ hp.1 z)).2
    simp only [Function.uncurry_apply_pair, Pi.sub_apply, v, one_fn]
    linarith
  have hle := le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))
    (b := fun τ z ↦ b (u - τ) z) (c := fun τ z ↦ -V (u - τ) z)
    (u := v) (v := one_fn) (T := u - t) (Lam := Fintype.card ι) (β := M) (γ := 0)
    (fun _ _ _ ξ ↦ half_one_toQuadraticForm_nonneg ξ)
    (fun _ _ z ↦ half_one_trace_le z)
    (fun τ _ z ↦ (hbV.norm_drift_le (u - τ) z).trans
      (by nlinarith [hbV.drift_bound_nonneg, norm_nonneg z]))
    (fun τ _ z ↦ neg_nonpos.mpr (hbV.pot_nonneg (u - τ) z))
    hv_cont continuousOn_const hbdd_v1
    (fun τ hτ z ↦ (hpde_v hτ z).1)
    (fun _ _ _ ↦ contDiffAt_const)
    (fun τ hτ z ↦ (hpde_v hτ z).2.1)
    (fun _ _ _ ↦ differentiableAt_const 1)
    (fun τ hτ z ↦ by
      dsimp only [v, one_fn]
      rw [(hpde_v hτ z).2.2]
      simp only [deriv_const', one_div, Matrix.smul_apply, smul_eq_mul, fderiv_fun_const,
        fderiv_zero, Pi.zero_apply, zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
        mul_one, zero_add, sub_neg_eq_add]
      exact hbV.pot_nonneg (u - τ) z)
    (fun z ↦ by
      dsimp only [v, one_fn, φ₁]
      rw [sub_zero, leviSemigroup_of_le le_rfl])
    ⟨(sub_pos.mpr htu).le, le_rfl⟩ x
  have heq1 : v (u - t) x = ∫ y, wholeSpacePenalizedKernel b V t x u y := by
    dsimp only [v]
    rw [sub_sub_cancel,
      leviSemigroup_eq_integral_wholeSpacePenalizedKernel (φ := φ₁) hbV htu x
        continuous_const h1_abs]
    simp [φ₁]
  simpa [heq1, one_fn] using hle

/-- Antitonicity of `wholeSpacePenalizedKernel b V` with respect to the potential `V`. -/
theorem wholeSpacePenalizedKernel_anti_pot {ι : Type*} [Fintype ι]
    {α M L₁ K₁ L₂ K₂ : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V₁ V₂ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV₁ : IsGlobalDriftPot α M L₁ K₁ b V₁)
    (hbV₂ : IsGlobalDriftPot α M L₂ K₂ b V₂)
    (hV_le : ∀ t x, V₁ t x ≤ V₂ t x)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    wholeSpacePenalizedKernel b V₂ t x u y ≤ wholeSpacePenalizedKernel b V₁ t x u y := by
  classical
  rcases le_or_gt u t with hut | htu
  · simp [hut]
  rw [← sub_nonneg]
  have hopen : IsOpen
      {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
    isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  have hc1 : ContinuousAt (fun y' ↦ wholeSpacePenalizedKernel b V₁ t x u y') y :=
    Filter.Tendsto.comp ((continuousOn_wholeSpacePenalizedKernel hbV₁).continuousAt
      (hopen.mem_nhds (x := ((t, x), (u, y))) htu))
      (show ContinuousAt (fun y' : EuclideanSpace ℝ ι ↦ ((t, x), (u, y'))) y from
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt)
  have hc2 : ContinuousAt (fun y' ↦ wholeSpacePenalizedKernel b V₂ t x u y') y :=
    Filter.Tendsto.comp ((continuousOn_wholeSpacePenalizedKernel hbV₂).continuousAt
      (hopen.mem_nhds (x := ((t, x), (u, y))) htu))
      (show ContinuousAt (fun y' : EuclideanSpace ℝ ι ↦ ((t, x), (u, y'))) y from
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt)
  refine nonneg_of_integral_mul_tent_nonneg
    ((integrable_wholeSpacePenalizedKernel hbV₁ htu x).sub
      (integrable_wholeSpacePenalizedKernel hbV₂ htu x))
    (hc1.sub hc2) fun φ hφ_cont hφ_01 ↦ ?_
  have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (hφ_01 z).1]
    exact (hφ_01 z).2
  obtain ⟨hv₁_cont, ⟨B₁, _, hbd1⟩, hpde1⟩ :=
    timeRev_leviSemigroup_props hbV₁ (t₀ := t) le_rfl hφ_cont zero_le_one hφ_abs
  obtain ⟨hv₂_cont, ⟨B₂, _, hbd2⟩, hpde2⟩ :=
    timeRev_leviSemigroup_props hbV₂ (t₀ := t) le_rfl hφ_cont zero_le_one hφ_abs
  let v₁ : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ z ↦ leviSemigroup b V₁ u φ (u - τ) z
  let v₂ : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ z ↦ leviSemigroup b V₂ u φ (u - τ) z
  have hbdd_21 : BddAbove (Function.uncurry (v₂ - v₁) '' (Icc 0 (u - t) ×ˢ univ)) := by
    refine ⟨B₂ + B₁, ?_⟩
    rintro _ ⟨⟨τ, z⟩, hp, rfl⟩
    have hb2 := (abs_le.mp (hbd2 τ hp.1 z)).2
    have hb1 := (abs_le.mp (hbd1 τ hp.1 z)).1
    simp only [Function.uncurry_apply_pair, Pi.sub_apply, v₁, v₂]
    linarith
  have hle := le_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))
    (b := fun τ z ↦ b (u - τ) z) (c := fun τ z ↦ -V₁ (u - τ) z)
    (u := v₂) (v := v₁) (T := u - t) (Lam := Fintype.card ι) (β := M) (γ := 0)
    (fun _ _ _ ξ ↦ half_one_toQuadraticForm_nonneg ξ)
    (fun _ _ z ↦ half_one_trace_le z)
    (fun τ _ z ↦ (hbV₁.norm_drift_le (u - τ) z).trans
      (by nlinarith [hbV₁.drift_bound_nonneg, norm_nonneg z]))
    (fun τ _ z ↦ neg_nonpos.mpr (hbV₁.pot_nonneg (u - τ) z))
    hv₂_cont hv₁_cont hbdd_21
    (fun τ hτ z ↦ (hpde2 hτ z).1)
    (fun τ hτ z ↦ (hpde1 hτ z).1)
    (fun τ hτ z ↦ (hpde2 hτ z).2.1)
    (fun τ hτ z ↦ (hpde1 hτ z).2.1)
    (fun τ hτ z ↦ by
      have hlt_u : u - τ < u := by linarith [hτ.1]
      have hv₂_nn : 0 ≤ leviSemigroup b V₂ u φ (u - τ) z := by
        rw [leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV₂ hlt_u z hφ_cont hφ_abs]
        exact integral_nonneg fun y' ↦
          mul_nonneg (wholeSpacePenalizedKernel_nonneg hbV₂ (u - τ) z u y') (hφ_01 y').1
      have hprod_le : (V₁ (u - τ) z - V₂ (u - τ) z) * leviSemigroup b V₂ u φ (u - τ) z ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hV_le (u - τ) z)) hv₂_nn
      dsimp only [v₁, v₂]
      linarith [(hpde1 hτ z).2.2, (hpde2 hτ z).2.2])
    (fun z ↦ by
      dsimp only [v₁, v₂]
      rw [sub_zero, leviSemigroup_of_le le_rfl, leviSemigroup_of_le le_rfl])
    ⟨(sub_pos.mpr htu).le, le_rfl⟩ x
  have hi1 := integrable_mul_of_continuous_of_abs_le
    (integrable_wholeSpacePenalizedKernel hbV₁ htu x) hφ_cont hφ_abs
  have hi2 := integrable_mul_of_continuous_of_abs_le
    (integrable_wholeSpacePenalizedKernel hbV₂ htu x) hφ_cont hφ_abs
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub hi1 hi2,
    ← leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV₁ htu x hφ_cont hφ_abs,
    ← leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV₂ htu x hφ_cont hφ_abs]
  dsimp only [v₁, v₂] at hle
  rw [sub_sub_cancel] at hle
  linarith

/-- Chapman–Kolmogorov semigroup identity for `wholeSpacePenalizedKernel b V`. -/
theorem wholeSpacePenalizedKernel_chapman_kolmogorov {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV : IsGlobalDriftPot α M L K_V b V)
    {t s u : ℝ} (hts : t < s) (hsu : s < u)
    (x y : EuclideanSpace ℝ ι) :
    wholeSpacePenalizedKernel b V t x u y =
      ∫ z : EuclideanSpace ℝ ι,
        wholeSpacePenalizedKernel b V t x s z * wholeSpacePenalizedKernel b V s z u y := by
  classical
  have htu : t < u := hts.trans hsu
  obtain ⟨C, _, hC_bd⟩ := exists_abs_wholeSpacePenalizedKernel_le hbV
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  have hm_p := measurable_wholeSpacePenalizedKernel hbV
  have hopen : IsOpen
      {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
    isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  let g₂ : EuclideanSpace ℝ ι → ℝ := fun y' ↦
    ∫ z, wholeSpacePenalizedKernel b V t x s z * wholeSpacePenalizedKernel b V s z u y'
  have hts_pos : 0 < s - t := sub_pos.mpr hts
  have hsu_pos : 0 < u - s := sub_pos.mpr hsu
  have htu_pos : 0 < u - t := sub_pos.mpr htu
  set C_ts : ℝ := C * exp (C * (s - t))
  set C_su : ℝ := C * exp (C * (u - s))
  have hg₂_pair : ∀ y' : EuclideanSpace ℝ ι,
      Integrable (fun z ↦
        wholeSpacePenalizedKernel b V t x s z * wholeSpacePenalizedKernel b V s z u y') ∧
      |g₂ y'| ≤ (C_ts * C_su) * TauCeti.heatKernel (u - t) (y' - x) := by
    intro y'
    have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos hsu_pos x y').const_mul
      (C_ts * C_su)
    have hm_z : Measurable (fun z ↦
        wholeSpacePenalizedKernel b V t x s z * wholeSpacePenalizedKernel b V s z u y') :=
      (hm_p.comp ((measurable_const (a := (t, x))).prodMk
        (measurable_const.prodMk measurable_id))).mul
        (hm_p.comp ((measurable_const.prodMk measurable_id).prodMk
          (measurable_const (a := (u, y')))))
    have hpt : ∀ z, ‖wholeSpacePenalizedKernel b V t x s z *
        wholeSpacePenalizedKernel b V s z u y'‖ ≤
        (C_ts * C_su) *
          (TauCeti.heatKernel (s - t) (z - x) * TauCeti.heatKernel (u - s) (y' - z)) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hK1_nn : 0 ≤ C_ts * TauCeti.heatKernel (s - t) (z - x) :=
        mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
      refine (mul_le_mul (hC_bd hts x z) (hC_bd hsu z y') (abs_nonneg _) hK1_nn).trans_eq ?_
      ring
    refine ⟨hz_dom.mono' hm_z.aestronglyMeasurable (ae_of_all _ hpt), ?_⟩
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ hpt)).trans_eq ?_
    rw [integral_const_mul, integral_heatKernel_mul_heatKernel hts_pos hsu_pos x y',
      show (s - t) + (u - s) = u - t by ring]
  have hg₂_int : Integrable g₂ := by
    have hm_zy : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        wholeSpacePenalizedKernel b V t x s p.2 * wholeSpacePenalizedKernel b V s p.2 u p.1) :=
      (hm_p.comp ((measurable_const (a := (t, x))).prodMk
        (measurable_const.prodMk measurable_snd))).mul
        (hm_p.comp ((measurable_const.prodMk measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst)))
    have hsm_g₂ := hm_zy.stronglyMeasurable.integral_prod_right' (ν := volume)
    refine (((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) htu_pos).comp_sub_right
      x).const_mul (C_ts * C_su)).mono' hsm_g₂.aestronglyMeasurable (ae_of_all _ fun y' ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hg₂_pair y').2
  have hg₂_cont : ContinuousAt g₂ y := by
    set c_dom : ℝ := C_ts * C_su * 2 ^ (d / 2) * exp (1 / (4 * (u - s)))
    have hz_dom := (integrable_heatKernel_mul_heatKernel hts_pos
      (mul_pos zero_lt_two hsu_pos) x y).const_mul c_dom
    refine MeasureTheory.continuousAt_of_dominated ?_ ?_ hz_dom ?_
    · filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with y' _
      exact (hg₂_pair y').1.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with y' hy'
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hK_add : TauCeti.heatKernel (u - s) (y' - z) ≤
          2 ^ (d / 2) * exp (1 / (4 * (u - s))) * TauCeti.heatKernel (2 * (u - s)) (y - z) := by
        rw [show y' - z = (y - z) + (y' - y) by abel]
        have hadd := TauCeti.heatKernel_add_le hsu_pos (y - z) (y' - y)
        have hn1 : ‖y' - y‖ ≤ 1 := by
          rw [← dist_eq_norm]
          exact (Metric.mem_ball.mp hy').le
        have hsq1 : ‖y' - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y' - y)]
        exact hadd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (div_le_div_of_nonneg_right hsq1 (by positivity))) (by positivity))
          (TauCeti.heatKernel_pos (by positivity) _).le)
      have h2_le := (hC_bd hsu z y').trans (mul_le_mul_of_nonneg_left hK_add (by positivity))
      have hK1_nn : 0 ≤ C_ts * TauCeti.heatKernel (s - t) (z - x) :=
        mul_nonneg (by positivity) (TauCeti.heatKernel_pos hts_pos _).le
      refine (mul_le_mul (hC_bd hts x z) h2_le (abs_nonneg _) hK1_nn).trans_eq ?_
      simp only [c_dom]
      ring
    · refine ae_of_all _ fun z ↦ ?_
      have hca := (continuousOn_wholeSpacePenalizedKernel hbV).continuousAt
        (hopen.mem_nhds (x := ((s, z), (u, y))) hsu)
      exact continuousAt_const.mul (Filter.Tendsto.comp hca
        (show ContinuousAt (fun y' : EuclideanSpace ℝ ι ↦ ((s, z), (u, y'))) y from
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt))
  have hint_eq : ∀ φ : EuclideanSpace ℝ ι → ℝ, Continuous φ → (∀ y', 0 ≤ φ y' ∧ φ y' ≤ 1) →
      (∫ y', wholeSpacePenalizedKernel b V t x u y' * φ y') = ∫ y', g₂ y' * φ y' := by
    intro φ hφ_cont hφ_01
    have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z ↦ by
      rw [abs_of_nonneg (hφ_01 z).1]
      exact (hφ_01 z).2
    obtain ⟨hcont_u, B_u, hBu_nn, hbd_u⟩ :=
      continuousOn_and_bdd_leviSemigroup hbV hφ_cont zero_le_one hφ_abs t
    let ψ : EuclideanSpace ℝ ι → ℝ := leviSemigroup b V u φ s
    have hψ_cont : Continuous ψ :=
      hcont_u.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨hts.le, hsu.le⟩, trivial⟩
    have hψ_bd : ∀ z, |ψ z| ≤ B_u := fun z ↦ hbd_u (s, z) ⟨⟨hts.le, hsu.le⟩, trivial⟩
    obtain ⟨hw₁_cont, ⟨B₁, _, hbd1⟩, hpde_w1⟩ :=
      timeRev_leviSemigroup_props hbV (t₀ := t) (s₀ := s) hsu.le hφ_cont zero_le_one hφ_abs
    obtain ⟨hw₂_cont, ⟨B₂, _, hbd2⟩, hpde_w2⟩ :=
      timeRev_leviSemigroup_props hbV (t₀ := t) (s₀ := s) le_rfl hψ_cont hBu_nn hψ_bd
    let w₁ : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ z ↦ leviSemigroup b V u φ (s - τ) z
    let w₂ : ℝ → EuclideanSpace ℝ ι → ℝ := fun τ z ↦ leviSemigroup b V s ψ (s - τ) z
    have hbdd_12 : Bornology.IsBounded (Function.uncurry (w₁ - w₂) '' (Icc 0 (s - t) ×ˢ univ)) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨B₁ + B₂, ?_⟩
      rintro _ ⟨⟨τ, z⟩, hp, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply, Real.norm_eq_abs, w₁, w₂]
      exact (abs_sub _ _).trans (add_le_add (hbd1 τ hp.1 z) (hbd2 τ hp.1 z))
    have heq_on := eqOn_of_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_eq_of_eqOn_initial
      (a := fun _ _ ↦ (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))
      (b := fun τ z ↦ b (s - τ) z) (c := fun τ z ↦ -V (s - τ) z)
      (u := w₁) (v := w₂) (T := s - t) (Lam := Fintype.card ι) (β := M) (γ := 0)
      (fun _ _ _ ξ ↦ half_one_toQuadraticForm_nonneg ξ)
      (fun _ _ z ↦ half_one_trace_le z)
      (fun τ _ z ↦ (hbV.norm_drift_le (s - τ) z).trans
        (by nlinarith [hbV.drift_bound_nonneg, norm_nonneg z]))
      (fun τ _ z ↦ neg_nonpos.mpr (hbV.pot_nonneg (s - τ) z))
      hw₁_cont hw₂_cont hbdd_12
      (fun τ hτ z ↦ (hpde_w1 hτ z).1)
      (fun τ hτ z ↦ (hpde_w2 hτ z).1)
      (fun τ hτ z ↦ (hpde_w1 hτ z).2.1)
      (fun τ hτ z ↦ (hpde_w2 hτ z).2.1)
      (fun τ hτ z ↦ by
        dsimp only [w₁, w₂]
        rw [(hpde_w1 hτ z).2.2, (hpde_w2 hτ z).2.2])
      (fun z _ ↦ by
        dsimp only [w₁, w₂, ψ]
        rw [sub_zero, leviSemigroup_of_le le_rfl])
      (x := (s - t, x)) ⟨⟨hts_pos.le, le_rfl⟩, trivial⟩
    have hw_top : leviSemigroup b V u φ t x = leviSemigroup b V s ψ t x := by
      simpa [Function.uncurry_apply_pair, w₁, w₂, sub_sub_cancel] using heq_on
    rw [leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV htu x hφ_cont hφ_abs] at hw_top
    rw [leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV hts x hψ_cont hψ_bd] at hw_top
    have hψ_eq : ∀ z, ψ z = ∫ y', wholeSpacePenalizedKernel b V s z u y' * φ y' :=
      fun z ↦ leviSemigroup_eq_integral_wholeSpacePenalizedKernel hbV hsu z hφ_cont hφ_abs
    simp_rw [hψ_eq] at hw_top
    rw [hw_top]
    have hpull_z : (fun z ↦ wholeSpacePenalizedKernel b V t x s z *
          ∫ y', wholeSpacePenalizedKernel b V s z u y' * φ y') =
        fun z ↦ ∫ y', wholeSpacePenalizedKernel b V t x s z *
          (wholeSpacePenalizedKernel b V s z u y' * φ y') :=
      funext fun z ↦ (integral_const_mul _ _).symm
    rw [hpull_z, MeasureTheory.integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
      dsimp only [g₂]
      have hpull_y : (fun z ↦ wholeSpacePenalizedKernel b V t x s z *
            (wholeSpacePenalizedKernel b V s z u y' * φ y')) =
          fun z ↦ (wholeSpacePenalizedKernel b V t x s z *
            wholeSpacePenalizedKernel b V s z u y') * φ y' :=
        funext fun z ↦ by ring
      rw [hpull_y, integral_mul_const]
    · have hm_zy : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          wholeSpacePenalizedKernel b V t x s p.1 *
            (wholeSpacePenalizedKernel b V s p.1 u p.2 * φ p.2)) :=
        (hm_p.comp ((measurable_const (a := (t, x))).prodMk
          (measurable_const.prodMk measurable_fst))).mul
          ((hm_p.comp ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_const.prodMk measurable_snd))).mul
            (hφ_cont.measurable.comp measurable_snd))
      refine (integrable_prod_iff hm_zy.aestronglyMeasurable).mpr ⟨?_, ?_⟩
      · refine ae_of_all _ fun z ↦ ?_
        exact (integrable_mul_of_continuous_of_abs_le
          (integrable_wholeSpacePenalizedKernel hbV hsu z) hφ_cont hφ_abs).const_mul
          (wholeSpacePenalizedKernel b V t x s z)
      · refine ((integrable_wholeSpacePenalizedKernel hbV hts x).norm).mono'
          (hm_zy.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        dsimp only [Function.uncurry_apply_pair]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hp_s_int := integrable_wholeSpacePenalizedKernel hbV hsu z
        have hdom_y := hp_s_int.const_mul ‖wholeSpacePenalizedKernel b V t x s z‖
        refine (integral_mono_ae
          (((integrable_mul_of_continuous_of_abs_le hp_s_int hφ_cont hφ_abs).const_mul _).norm)
          hdom_y (ae_of_all _ fun y' ↦ ?_)).trans ?_
        · dsimp only
          rw [norm_mul, norm_mul,
            Real.norm_of_nonneg (wholeSpacePenalizedKernel_nonneg hbV s z u y'),
            Real.norm_of_nonneg (hφ_01 y').1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (wholeSpacePenalizedKernel_nonneg hbV s z u y') (hφ_01 y').2)
            (norm_nonneg _)
        · rw [integral_const_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (integral_wholeSpacePenalizedKernel_le_one hbV hsu z)
  have hg₁_int := integrable_wholeSpacePenalizedKernel hbV htu x
  have hg₁_cont : ContinuousAt (fun y' ↦ wholeSpacePenalizedKernel b V t x u y') y :=
    Filter.Tendsto.comp ((continuousOn_wholeSpacePenalizedKernel hbV).continuousAt
      (hopen.mem_nhds (x := ((t, x), (u, y))) htu))
      (show ContinuousAt (fun y' : EuclideanSpace ℝ ι ↦ ((t, x), (u, y'))) y from
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt)
  have hge1 : 0 ≤ wholeSpacePenalizedKernel b V t x u y - g₂ y := by
    refine nonneg_of_integral_mul_tent_nonneg (hg₁_int.sub hg₂_int) (hg₁_cont.sub hg₂_cont)
      fun φ hφ_cont hφ_01 ↦ ?_
    have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z ↦ (abs_of_nonneg (hφ_01 z).1).trans_le (hφ_01 z).2
    have hi1 := integrable_mul_of_continuous_of_abs_le hg₁_int hφ_cont hφ_abs
    have hi2 := integrable_mul_of_continuous_of_abs_le hg₂_int hφ_cont hφ_abs
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub hi1 hi2, hint_eq φ hφ_cont hφ_01, sub_self]
  have hge2 : 0 ≤ g₂ y - wholeSpacePenalizedKernel b V t x u y := by
    refine nonneg_of_integral_mul_tent_nonneg (hg₂_int.sub hg₁_int) (hg₂_cont.sub hg₁_cont)
      fun φ hφ_cont hφ_01 ↦ ?_
    have hφ_abs : ∀ z, |φ z| ≤ 1 := fun z ↦ (abs_of_nonneg (hφ_01 z).1).trans_le (hφ_01 z).2
    have hi1 := integrable_mul_of_continuous_of_abs_le hg₁_int hφ_cont hφ_abs
    have hi2 := integrable_mul_of_continuous_of_abs_le hg₂_int hφ_cont hφ_abs
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub hi2 hi1, hint_eq φ hφ_cont hφ_01, sub_self]
  dsimp only [g₂] at hge1 hge2
  linarith

/-! ### 7. Local-Agreement Terminal-Difference Vanishing -/

/-- Uniform spatial vanishing as `s → u⁻` of
`wholeSpacePenalizedKernel b₁ V₁ s · u y - wholeSpacePenalizedKernel b₂ V₂ s · u y`
when `(b₁, V₁)` and `(b₂, V₂)` agree on `Icc (u - δ) u ×ˢ ball y₀ r` and
`y ∈ ball y₀ (r / 2)`. -/
theorem tendstoUniformly_sub_wholeSpacePenalizedKernel_of_eqOn {ι : Type*} [Fintype ι]
    {α M L₁ K₁ L₂ K₂ : ℝ}
    {b₁ b₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V₁ V₂ : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hbV₁ : IsGlobalDriftPot α M L₁ K₁ b₁ V₁)
    (hbV₂ : IsGlobalDriftPot α M L₂ K₂ b₂ V₂)
    {u δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    {y₀ y : EuclideanSpace ℝ ι} (hy : y ∈ Metric.ball y₀ (r / 2))
    (heq : ∀ s ∈ Icc (u - δ) u, ∀ z ∈ Metric.ball y₀ r, b₁ s z = b₂ s z ∧ V₁ s z = V₂ s z) :
    TendstoUniformly
      (fun s z ↦
        wholeSpacePenalizedKernel b₁ V₁ s z u y - wholeSpacePenalizedKernel b₂ V₂ s z u y)
      0 (𝓝[<] u) := by
  obtain ⟨τ₁, hτ₁_pos, _, K_Φ, hKΦ_nn, hΦ_diff⟩ :=
    exists_abs_leviResolvent_sub_le_of_eqOn hbV₁ hbV₂ hδ hr hy heq
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_abs_leviResolvent_le hbV₁
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_abs_leviResolvent_le hbV₂
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  have hlim : Tendsto (fun s : ℝ ↦ K_Φ * (u - s)) (𝓝[<] u) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ K_Φ * (u - s)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have h0 : K_Φ * (u - u) = 0 := by ring
    rw [← h0]
    exact (hc.tendsto u).mono_left nhdsWithin_le_nhds
  have hIoo_mem : Ioo (u - τ₁) u ∈ 𝓝[<] u :=
    mem_nhdsWithin.mpr ⟨Ioi (u - τ₁), isOpen_Ioi, sub_lt_self u hτ₁_pos,
      fun _ hs ↦ ⟨hs.1, hs.2⟩⟩
  filter_upwards [hIoo_mem, hlim.eventually (gt_mem_nhds hε)] with s hs hK_lt z
  have hsu : s < u := hs.2
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs,
    wholeSpacePenalizedKernel_of_lt hsu, wholeSpacePenalizedKernel_of_lt hsu,
    add_sub_add_left_eq_sub]
  have hd1 := integrable_and_abs_duhamel_leviResolvent_le hbV₁ hC₁.le hC₁.le hC₁.le
    (fun r u' hru ξ y' ↦ (hbd1 hru ξ y').trans_eq (by ring)) hsu z y
  have hd2 := integrable_and_abs_duhamel_leviResolvent_le hbV₂ hC₂.le hC₂.le hC₂.le
    (fun r u' hru ξ y' ↦ (hbd2 hru ξ y').trans_eq (by ring)) hsu z y
  rw [← integral_sub hd1.2.1 hd2.2.1, ← Real.norm_eq_abs]
  have hdom_σ : IntegrableOn (fun _ : ℝ ↦ K_Φ) (Ioo s u) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := K_Φ)
  refine (norm_integral_le_of_norm_le hdom_σ ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    rw [← integral_sub (hd1.1 hσ) (hd2.1 hσ)]
    have hsσ_pos : 0 < (σ - s) / 2 := half_pos (sub_pos.mpr hσ.1)
    have hξ_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι)
      hsσ_pos).comp_sub_right z).mul_const K_Φ
    refine (norm_integral_le_of_norm_le hξ_dom (ae_of_all _ fun ξ ↦ ?_)).trans_eq ?_
    · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hsσ_pos _)]
      exact mul_le_mul_of_nonneg_left (hΦ_diff ⟨hs.1.trans hσ.1, hσ.2⟩ ξ)
        (TauCeti.heatKernel_pos hsσ_pos _).le
    · rw [integral_mul_const, integral_sub_right_eq_self _ z,
        TauCeti.integral_heatKernel hsσ_pos, one_mul]
  · simp only [MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le hsu.le,
      smul_eq_mul, mul_comm _ K_Φ]
    exact hK_lt

end TauCeti.PDE
