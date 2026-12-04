module

public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousTraj

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Uniqueness of Finite-Action Continuous Flows and Infinite-Action Non-Uniqueness

Uniqueness of finite-action minimizers via Hellinger $\varepsilon$-regularization and an explicit
connected-graph counterexample showing that infinite-action minimizers need not be unique:

1. **Hellinger $\varepsilon$-regularization uniqueness**:
   `Optimization.unique_isMinOn_multiCommodityNetworkAction` and
   `Optimization.unique_isMinOn_continuousNetworkAction`.
2. **Infinite-action non-uniqueness under Greenshields capacities**:
   `Optimization.exists_two_infiniteAction_minimizers_continuousFlows`.

## Main declarations

- `Optimization.unique_isMinOn_multiCommodityNetworkAction`,
  `Optimization.unique_isMinOn_continuousNetworkAction`.
- `Optimization.exists_two_infiniteAction_minimizers_continuousFlows`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval

namespace Optimization

/-! ### 1. Hellinger Regularization Uniqueness of Finite-Action Minimizers -/

section Uniqueness

private lemma lipschitzOnWith_sqrt_Ici {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith (Real.toNNReal (1 / (2 * ε))) Real.sqrt (Set.Ici (ε ^ 2)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hx_sq : ε ≤ √x := Real.le_sqrt_of_sq_le hx
  have hy_sq : ε ≤ √y := Real.le_sqrt_of_sq_le hy
  have hx_nn : 0 ≤ x := (sq_nonneg ε).trans hx
  have hy_nn : 0 ≤ y := (sq_nonneg ε).trans hy
  have hsum_pos : 0 < √x + √y := by linarith
  have hprod : |√x - √y| * (√x + √y) = |x - y| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul]
    congr 1
    have h1 : √x * √x = x := Real.mul_self_sqrt hx_nn
    have h2 : √y * √y = y := Real.mul_self_sqrt hy_nn
    linarith
  calc
    |√x - √y| = |x - y| / (√x + √y) := (eq_div_iff hsum_pos.ne').mpr hprod
    _ ≤ |x - y| / (2 * ε) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    _ = (1 / (2 * ε)) * |x - y| := by ring

private lemma absolutelyContinuousOnInterval_traj_coord {V E : Type*} [Fintype E]
    [DecidableEq V] (tail head : E → V) {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m) (v : V) :
    AbsolutelyContinuousOnInterval (fun t ↦ ρ t v) 0 1 := by
  have hint : IntervalIntegrable (fun s ↦ networkDivergence tail head (m s) v) volume 0 1 :=
    intervalIntegrable_networkDivergence tail head htraj.2.1 v
  have hac_int : AbsolutelyContinuousOnInterval
      (fun t ↦ ∫ s in (0 : ℝ)..t, networkDivergence tail head (m s) v) 0 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hac_const : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ρ₀ v) 0 1 :=
    (LipschitzWith.const (ρ₀ v) : LipschitzWith 0 (fun _ : ℝ ↦ ρ₀ v)).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  have hac_sum := hac_const.add hac_int
  refine hac_sum.congr ?_
  intro t ht
  exact (htraj.2.2.1 t (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht) v).symm

private lemma absolutelyContinuousOnInterval_hellinger {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) {ρ₀ ρ₁ : V → ℝ} {ρA ρB : ℝ → V → ℝ}
    {mA mB : ℝ → E → ℝ}
    (htrajA : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρA mA)
    (htrajB : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρB mB)
    (hρA_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 ≤ ρA t v)
    (hρB_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 ≤ ρB t v)
    {ε : ℝ} (hε : 0 < ε) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ ∑ v : V, √((ρA t v + ε) * (ρB t v + ε))) 0 1 := by
  classical
  have hac_term : ∀ v : V,
      AbsolutelyContinuousOnInterval (fun t ↦ √((ρA t v + ε) * (ρB t v + ε))) 0 1 := by
    intro v
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ε) 0 1 :=
      (LipschitzWith.const ε : LipschitzWith 0 (fun _ : ℝ ↦ ε)).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
    have huA := (absolutelyContinuousOnInterval_traj_coord tail head htrajA v).add hc
    have huB := (absolutelyContinuousOnInterval_traj_coord tail head htrajB v).add hc
    have hprod := huA.mul huB
    have hmaps : MapsTo (fun t ↦ (ρA t v + ε) * (ρB t v + ε)) [[(0 : ℝ), 1]] (Set.Ici (ε ^ 2)) := by
      intro t ht
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht
      rw [Set.mem_Ici, sq]
      exact mul_le_mul (by linarith [hρA_nn t ht_cc v]) (by linarith [hρB_nn t ht_cc v])
        hε.le (by linarith [hρA_nn t ht_cc v])
    exact (lipschitzOnWith_sqrt_Ici hε).comp_absolutelyContinuousOnInterval hmaps hprod
  suffices hfin : ∀ s : Finset V, AbsolutelyContinuousOnInterval
      (fun t ↦ ∑ v ∈ s, √((ρA t v + ε) * (ρB t v + ε))) 0 1 from hfin Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simpa using
      (LipschitzWith.const (0 : ℝ) : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ))).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
  | insert v s hv ih =>
    simp_rw [Finset.sum_insert hv]
    exact (hac_term v).add ih

private lemma hasDerivAt_hellinger {V : Type*} [Fintype V]
    {ρA ρB : ℝ → V → ℝ} {dA dB : V → ℝ} {t ε : ℝ}
    (hε : 0 < ε) (hA_nn : ∀ v, 0 ≤ ρA t v) (hB_nn : ∀ v, 0 ≤ ρB t v)
    (hderivA : ∀ v : V, HasDerivAt (fun s ↦ ρA s v) (dA v) t)
    (hderivB : ∀ v : V, HasDerivAt (fun s ↦ ρB s v) (dB v) t) :
    HasDerivAt (fun s ↦ ∑ v : V, √((ρA s v + ε) * (ρB s v + ε)))
      (∑ v : V, (dA v * (√((ρB t v + ε) / (ρA t v + ε)) / 2) +
        dB v * (√((ρA t v + ε) / (ρB t v + ε)) / 2))) t := by
  have hterm : ∀ v ∈ Finset.univ,
      HasDerivAt (fun s ↦ √((ρA s v + ε) * (ρB s v + ε)))
        (dA v * (√((ρB t v + ε) / (ρA t v + ε)) / 2) +
          dB v * (√((ρA t v + ε) / (ρB t v + ε)) / 2)) t := by
    intro v _
    have huA_pos : 0 < ρA t v + ε := by linarith [hA_nn v]
    have huB_pos : 0 < ρB t v + ε := by linarith [hB_nn v]
    have huA : HasDerivAt (fun s ↦ ρA s v + ε) (dA v) t := (hderivA v).add_const ε
    have huB : HasDerivAt (fun s ↦ ρB s v + ε) (dB v) t := (hderivB v).add_const ε
    have hprod := huA.mul huB
    have hsqrt := hprod.sqrt (mul_pos huA_pos huB_pos).ne'
    refine hsqrt.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [Real.sqrt_mul huA_pos.le, Real.sqrt_div huB_pos.le, Real.sqrt_div huA_pos.le]
    have hsA : √(ρA t v + ε) ≠ 0 := (Real.sqrt_pos.mpr huA_pos).ne'
    have hsB : √(ρB t v + ε) ≠ 0 := (Real.sqrt_pos.mpr huB_pos).ne'
    have hsqA : √(ρA t v + ε) ^ 2 = ρA t v + ε := Real.sq_sqrt huA_pos.le
    have hsqB : √(ρB t v + ε) ^ 2 = ρB t v + ε := Real.sq_sqrt huB_pos.le
    field_simp [hsA, hsB]
    rw [hsqA, hsqB]
    ring
  exact HasDerivAt.fun_sum hterm

private lemma abs_mul_sqrt_ratio_le {a₁ a₂ m₁ M ε : ℝ}
    (_ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₂M : a₂ ≤ M) (hε : 0 < ε)
    (hfin : ennKineticTerm a₁ m₁ < ⊤) :
    |m₁ * (√((a₂ + ε) / (a₁ + ε)) / 2)| ≤
      (1 / 2 : ℝ) * ((ennKineticTerm a₁ m₁).toReal + (max M 0 + max ε 1) / 2) := by
  by_cases hm₁ : m₁ = 0
  · simp only [hm₁, zero_mul, abs_zero, ennKineticTerm_zero_right, ENNReal.toReal_zero, zero_add]
    positivity
  · have ha₁_pos : 0 < a₁ := by
      by_contra hle
      rw [ennKineticTerm_top_of_nonpos (not_lt.mp hle) hm₁] at hfin
      exact lt_irrefl ⊤ hfin
    have hu₁_pos : 0 < a₁ + ε := by linarith
    have hu₂_pos : 0 < a₂ + ε := by linarith
    have hterm_eq : (ennKineticTerm a₁ m₁).toReal = m₁ ^ 2 / (2 * a₁) := by
      rw [ennKineticTerm_of_pos ha₁_pos, ENNReal.toReal_ofReal (by positivity)]
    rw [hterm_eq, Real.sqrt_div hu₂_pos.le]
    have hs₁_le : √a₁ ≤ √(a₁ + ε) := Real.sqrt_le_sqrt (by linarith)
    have hs₁_pos : 0 < √a₁ := Real.sqrt_pos.mpr ha₁_pos
    have hs₂_le : √(a₂ + ε) ≤ √(max M 0 + max ε 1) :=
      Real.sqrt_le_sqrt (by linarith [le_max_left M 0, le_max_left ε 1])
    have hx_le : |m₁| / √(a₁ + ε) ≤ |m₁| / √a₁ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hs₁_pos hs₁_le
    have hy_nn : 0 ≤ √(a₂ + ε) := Real.sqrt_nonneg _
    have hxy : (|m₁| / √(a₁ + ε)) * √(a₂ + ε) ≤ (|m₁| / √a₁) * √(max M 0 + max ε 1) :=
      mul_le_mul hx_le hs₂_le hy_nn (by positivity)
    have hamgm := two_mul_le_add_sq (|m₁| / √a₁) (√(max M 0 + max ε 1))
    have hsq1 : (|m₁| / √a₁) ^ 2 / 2 = m₁ ^ 2 / (2 * a₁) := by
      rw [div_pow, sq_abs, Real.sq_sqrt ha₁_pos.le]; ring
    have hsq2 : √(max M 0 + max ε 1) ^ 2 / 2 = (max M 0 + max ε 1) / 2 := by
      rw [Real.sq_sqrt (by linarith [le_max_right M 0, le_max_right ε 1])]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc
      |m₁| * (√(a₂ + ε) / √(a₁ + ε) / 2)
          = (1 / 2 : ℝ) * ((|m₁| / √(a₁ + ε)) * √(a₂ + ε)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((|m₁| / √a₁) * √(max M 0 + max ε 1)) :=
          mul_le_mul_of_nonneg_left hxy (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((|m₁| / √a₁) ^ 2 / 2 + √(max M 0 + max ε 1) ^ 2 / 2) := by linarith
      _ = (1 / 2 : ℝ) * (m₁ ^ 2 / (2 * a₁) + (max M 0 + max ε 1) / 2) := by rw [hsq1, hsq2]

private lemma tendsto_edge_hellinger_term {a₁ a₂ b₁ b₂ m₁ m₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hfin_a1 : ennKineticTerm a₁ m₁ < ⊤) (hfin_b1 : ennKineticTerm b₁ m₁ < ⊤)
    (hfin_a2 : ennKineticTerm a₂ m₂ < ⊤) (hfin_b2 : ennKineticTerm b₂ m₂ < ⊤)
    (hprop_a : m₁ * a₂ = m₂ * a₁) (hprop_b : m₁ * b₂ = m₂ * b₁) :
    Tendsto (fun n : ℕ ↦
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      m₁ * (√((b₂ + ε) / (b₁ + ε)) / 2 - √((a₂ + ε) / (a₁ + ε)) / 2) +
        m₂ * (√((b₁ + ε) / (b₂ + ε)) / 2 - √((a₁ + ε) / (a₂ + ε)) / 2))
      atTop (𝓝 0) := by
  have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hhalf : ∀ {x₁ x₂ y₁ y₂ w₁ w₂ : ℝ},
      0 ≤ x₁ → 0 ≤ x₂ → 0 ≤ y₁ → 0 ≤ y₂ →
      ennKineticTerm x₁ w₁ < ⊤ → ennKineticTerm y₁ w₁ < ⊤ →
      w₁ * x₂ = w₂ * x₁ → w₁ * y₂ = w₂ * y₁ →
      Tendsto (fun n : ℕ ↦
        let ε : ℝ := 1 / ((n : ℝ) + 1)
        w₁ * (√((y₂ + ε) / (y₁ + ε)) / 2 - √((x₂ + ε) / (x₁ + ε)) / 2))
        atTop (𝓝 0) := by
    intro x₁ x₂ y₁ y₂ w₁ w₂ hx₁ hx₂ hy₁ hy₂ hfx hfy hpx hpy
    by_cases hw₁ : w₁ = 0
    · simp [hw₁]
    · have hx₁_pos : 0 < x₁ := by
        by_contra hle
        rw [ennKineticTerm_top_of_nonpos (not_lt.mp hle) hw₁] at hfx
        exact lt_irrefl ⊤ hfx
      have hy₁_pos : 0 < y₁ := by
        by_contra hle
        rw [ennKineticTerm_top_of_nonpos (not_lt.mp hle) hw₁] at hfy
        exact lt_irrefl ⊤ hfy
      have hrat : x₂ / x₁ = y₂ / y₁ := by
        have h1 : x₂ / x₁ = w₂ / w₁ := (div_eq_div_iff hx₁_pos.ne' hw₁).mpr (by linarith)
        have h2 : y₂ / y₁ = w₂ / w₁ := (div_eq_div_iff hy₁_pos.ne' hw₁).mpr (by linarith)
        rw [h1, h2]
      have hlim_y : Tendsto (fun n : ℕ ↦
          √((y₂ + 1 / ((n : ℝ) + 1)) / (y₁ + 1 / ((n : ℝ) + 1))) / 2)
          atTop (𝓝 (√(y₂ / y₁) / 2)) := by
        refine (Real.continuous_sqrt.tendsto _ |>.comp ?_).div_const 2
        have hnum : Tendsto (fun n : ℕ ↦ y₂ + 1 / ((n : ℝ) + 1)) atTop (𝓝 y₂) := by
          simpa using tendsto_const_nhds.add hε_lim
        have hden : Tendsto (fun n : ℕ ↦ y₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 y₁) := by
          simpa using tendsto_const_nhds.add hε_lim
        exact hnum.div hden hy₁_pos.ne'
      have hlim_x : Tendsto (fun n : ℕ ↦
          √((x₂ + 1 / ((n : ℝ) + 1)) / (x₁ + 1 / ((n : ℝ) + 1))) / 2)
          atTop (𝓝 (√(x₂ / x₁) / 2)) := by
        refine (Real.continuous_sqrt.tendsto _ |>.comp ?_).div_const 2
        have hnum : Tendsto (fun n : ℕ ↦ x₂ + 1 / ((n : ℝ) + 1)) atTop (𝓝 x₂) := by
          simpa using tendsto_const_nhds.add hε_lim
        have hden : Tendsto (fun n : ℕ ↦ x₁ + 1 / ((n : ℝ) + 1)) atTop (𝓝 x₁) := by
          simpa using tendsto_const_nhds.add hε_lim
        exact hnum.div hden hx₁_pos.ne'
      have hdiff : Tendsto (fun n : ℕ ↦
          √((y₂ + 1 / ((n : ℝ) + 1)) / (y₁ + 1 / ((n : ℝ) + 1))) / 2 -
          √((x₂ + 1 / ((n : ℝ) + 1)) / (x₁ + 1 / ((n : ℝ) + 1))) / 2)
          atTop (𝓝 0) := by
        simpa [hrat] using hlim_y.sub hlim_x
      simpa using tendsto_const_nhds.mul hdiff
  have h1 := hhalf ha₁ ha₂ hb₁ hb₂ hfin_a1 hfin_b1 hprop_a hprop_b
  have h2 := hhalf ha₂ ha₁ hb₂ hb₁ hfin_a2 hfin_b2 hprop_a.symm hprop_b.symm
  simpa using h1.add h2

private lemma continuous_traj_unique_of_midpoint_eq {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (ρ₀ ρ₁ : V → ℝ) (hρ₀_nn : ∀ v, 0 ≤ ρ₀ v)
    (ρA ρB : ℝ → V → ℝ) (mA mB : ℝ → E → ℝ)
    (htrajA : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρA mA)
    (htrajB : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρB mB)
    (hρA_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 ≤ ρA t v)
    (hρB_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 ≤ ρB t v)
    (hfinA : continuousNetworkAction tail head ρA mA < ⊤)
    (hfinB : continuousNetworkAction tail head ρB mB < ⊤)
    (hmid : continuousNetworkAction tail head ((1 / 2 : ℝ) • ρA + (1 / 2 : ℝ) • ρB)
        ((1 / 2 : ℝ) • mA + (1 / 2 : ℝ) • mB) =
      (continuousNetworkAction tail head ρA mA +
        continuousNetworkAction tail head ρB mB) / 2) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρA t = ρB t) ∧
      mA =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let EA : ℝ → ℝ≥0∞ := fun t ↦ networkKineticEnergy tail head (ρA t) (mA t)
  let EB : ℝ → ℝ≥0∞ := fun t ↦ networkKineticEnergy tail head (ρB t) (mB t)
  let EM : ℝ → ℝ≥0∞ := fun t ↦
    networkKineticEnergy tail head
      (((1 / 2 : ℝ) • ρA + (1 / 2 : ℝ) • ρB) t)
      (((1 / 2 : ℝ) • mA + (1 / 2 : ℝ) • mB) t)
  have hEA_meas : AEMeasurable EA μ :=
    (lowerSemicontinuous_networkKineticEnergy tail head).measurable.comp_aemeasurable
      (htrajA.aestronglyMeasurable.prodMk htrajA.1).aemeasurable
  have hEB_meas : AEMeasurable EB μ :=
    (lowerSemicontinuous_networkKineticEnergy tail head).measurable.comp_aemeasurable
      (htrajB.aestronglyMeasurable.prodMk htrajB.1).aemeasurable
  have hEM_le : EM ≤ᵐ[μ] fun t ↦ (EA t + EB t) / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hconv := networkKineticEnergy_convex_comb_le tail head
      (hρA_nn t ht_cc) (hρB_nn t ht_cc)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (mA t) (mB t)
    have hhalf : ENNReal.ofReal (1 / 2) * EA t + ENNReal.ofReal (1 / 2) * EB t =
        (EA t + EB t) / 2 := by
      have h12 : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [← mul_add, mul_comm, h12, div_eq_mul_inv]
    exact hconv.trans_eq hhalf
  have hint_avg : (∫⁻ t, (EA t + EB t) / 2 ∂μ) =
      (continuousNetworkAction tail head ρA mA +
        continuousNetworkAction tail head ρB mB) / 2 := by
    have hrew : (fun t ↦ (EA t + EB t) / 2) =
        fun t ↦ EA t * (2 : ℝ≥0∞)⁻¹ + EB t * (2 : ℝ≥0∞)⁻¹ := by
      ext t; rw [ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv]
    rw [hrew, lintegral_add_left' (hEA_meas.mul_const _), lintegral_mul_const' _ _ (by simp),
      lintegral_mul_const' _ _ (by simp), ← add_mul, ← div_eq_mul_inv]
    rfl
  have hEM_eq : EM =ᵐ[μ] fun t ↦ (EA t + EB t) / 2 := by
    have havg_meas : AEMeasurable (fun t ↦ (EA t + EB t) / 2) μ := by
      have hrew : (fun t ↦ (EA t + EB t) / 2) =
          fun t ↦ EA t * (2 : ℝ≥0∞)⁻¹ + EB t * (2 : ℝ≥0∞)⁻¹ := by
        ext t; rw [ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv]
      exact hrew ▸ (hEA_meas.mul_const _).add (hEB_meas.mul_const _)
    refine ae_eq_of_ae_le_of_lintegral_le hEM_le ?_ havg_meas ?_
    · rw [← continuousNetworkAction_def]
      exact (hmid ▸ ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨hfinA, hfinB⟩).ne (by norm_num)).ne
    · rw [hint_avg]
      exact le_of_eq hmid.symm
  have hae_finA : ∀ᵐ t ∂μ, EA t < ⊤ := ae_lt_top' hEA_meas hfinA.ne
  have hae_finB : ∀ᵐ t ∂μ, EB t < ⊤ := ae_lt_top' hEB_meas hfinB.ne
  have hae_prop : ∀ᵐ t ∂μ, ∀ e : E,
      mA t e * ρB t (tail e) = mB t e * ρA t (tail e) ∧
      mA t e * ρB t (head e) = mB t e * ρA t (head e) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hEM_eq, hae_finA, hae_finB] with
      t ht ht_eq ht_fA ht_fB
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    exact (networkKineticEnergy_midpoint_eq_iff tail head
      (hρA_nn t ht_cc) (hρB_nn t ht_cc) ht_fA ht_fB).mp ht_eq
  let M : ℝ := ∑ v : V, max (ρ₀ v) 0
  have hρA_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, ρA t v ≤ M := fun t ht v ↦
    (Finset.single_le_sum (fun w _ ↦ hρA_nn t ht w) (Finset.mem_univ v)).trans
      ((htrajA.sum_eq ht).symm ▸ Finset.sum_le_sum fun w _ ↦ le_max_left _ _)
  have hρB_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, ρB t v ≤ M := fun t ht v ↦
    (Finset.single_le_sum (fun w _ ↦ hρB_nn t ht w) (Finset.mem_univ v)).trans
      ((htrajB.sum_eq ht).symm ▸ Finset.sum_le_sum fun w _ ↦ le_max_left _ _)
  have hρ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρA t = ρB t := by
    intro t ht
    let H : ℕ → ℝ → ℝ := fun n s ↦
      ∑ v : V, √((ρA s v + 1 / ((n : ℝ) + 1)) * (ρB s v + 1 / ((n : ℝ) + 1)))
    have hH_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval (H n) 0 1 := fun n ↦
      absolutelyContinuousOnInterval_hellinger tail head htrajA htrajB hρA_nn hρB_nn
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    have hH_sub : ∀ n : ℕ, ∫ s in (0 : ℝ)..t, deriv (H n) s = H n t - H n 0 := by
      intro n
      have hsub : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), 1]] :=
        Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht)
      exact ((hH_ac n).mono hsub).integral_deriv_eq_sub
    have hEA_toReal_int : Integrable (fun s ↦ (EA s).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top hEA_meas hfinA.ne
    have hEB_toReal_int : Integrable (fun s ↦ (EB s).toReal) μ :=
      integrable_toReal_of_lintegral_ne_top hEB_meas hfinB.ne
    let dom : ℝ → ℝ := fun s ↦
      2 * (Fintype.card E : ℝ) *
        ((EA s).toReal + (EB s).toReal + (max M 0 + 1))
    have hdom_int : Integrable dom (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      have hfull : Integrable dom μ :=
        ((hEA_toReal_int.add hEB_toReal_int).add (integrable_const (max M 0 + 1))).const_mul
          (2 * (Fintype.card E : ℝ))
      exact hfull.mono_measure (Measure.restrict_mono
        (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hderivA_ae : ∀ᵐ s ∂μ, ∀ v : V,
        HasDerivAt (fun r ↦ ρA r v) (networkDivergence tail head (mA s) v) s :=
      ae_all_iff.mpr htrajA.ae_hasDerivAt
    have hderivB_ae : ∀ᵐ s ∂μ, ∀ v : V,
        HasDerivAt (fun r ↦ ρB r v) (networkDivergence tail head (mB s) v) s :=
      ae_all_iff.mpr htrajB.ae_hasDerivAt
    have hgood_ae : ∀ᵐ s ∂μ,
        (∀ n : ℕ, ‖deriv (H n) s‖ ≤ dom s) ∧
        Tendsto (fun n : ℕ ↦ deriv (H n) s) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hderivA_ae, hderivB_ae,
        hae_finA, hae_finB, hae_prop] with s hs hdA hdB hfA hfB hprop
      have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have hderiv_eq : ∀ n : ℕ, deriv (H n) s =
          let ε : ℝ := 1 / ((n : ℝ) + 1)
          ∑ e : E,
            (mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2 -
              √((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2) +
             mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2 -
              √((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2)) := by
        intro n
        set ε : ℝ := 1 / ((n : ℝ) + 1)
        have hε_pos : 0 < ε := by positivity
        have hd := hasDerivAt_hellinger hε_pos (hρA_nn s hs_cc) (hρB_nn s hs_cc) hdA hdB
        rw [hd.deriv]
        let φA : V → ℝ := fun v ↦ √((ρB s v + ε) / (ρA s v + ε)) / 2
        let φB : V → ℝ := fun v ↦ √((ρA s v + ε) / (ρB s v + ε)) / 2
        have hsumA : (∑ v : V, networkDivergence tail head (mA s) v * φA v) =
            ∑ e : E, mA s e * (φA (head e) - φA (tail e)) := by
          simpa [dotProduct, networkGradient_apply] using
            dotProduct_networkDivergence tail head (mA s) φA
        have hsumB : (∑ v : V, networkDivergence tail head (mB s) v * φB v) =
            ∑ e : E, mB s e * (φB (head e) - φB (tail e)) := by
          simpa [dotProduct, networkGradient_apply] using
            dotProduct_networkDivergence tail head (mB s) φB
        rw [Finset.sum_add_distrib, hsumA, hsumB, ← Finset.sum_add_distrib]
      have hfA_edge : ∀ e : E,
          ennKineticTerm (ρA s (tail e)) (mA s e) < ⊤ ∧
          ennKineticTerm (ρA s (head e)) (mA s e) < ⊤ ∧
          (ennKineticTerm (ρA s (tail e)) (mA s e)).toReal ≤ (EA s).toReal ∧
          (ennKineticTerm (ρA s (head e)) (mA s e)).toReal ≤ (EA s).toReal := by
        intro e
        have hsum_e : ennKineticTerm (ρA s (tail e)) (mA s e) +
            ennKineticTerm (ρA s (head e)) (mA s e) ≤ EA s :=
          Finset.single_le_sum
            (f := fun e' ↦ ennKineticTerm (ρA s (tail e')) (mA s e') +
              ennKineticTerm (ρA s (head e')) (mA s e'))
            (fun _ _ ↦ bot_le) (Finset.mem_univ e)
        have h1 : ennKineticTerm (ρA s (tail e)) (mA s e) ≤ EA s :=
          le_self_add.trans hsum_e
        have h2 : ennKineticTerm (ρA s (head e)) (mA s e) ≤ EA s :=
          le_add_self.trans hsum_e
        exact ⟨lt_of_le_of_lt h1 hfA, lt_of_le_of_lt h2 hfA,
          ENNReal.toReal_mono hfA.ne h1, ENNReal.toReal_mono hfA.ne h2⟩
      have hfB_edge : ∀ e : E,
          ennKineticTerm (ρB s (tail e)) (mB s e) < ⊤ ∧
          ennKineticTerm (ρB s (head e)) (mB s e) < ⊤ ∧
          (ennKineticTerm (ρB s (tail e)) (mB s e)).toReal ≤ (EB s).toReal ∧
          (ennKineticTerm (ρB s (head e)) (mB s e)).toReal ≤ (EB s).toReal := by
        intro e
        have hsum_e : ennKineticTerm (ρB s (tail e)) (mB s e) +
            ennKineticTerm (ρB s (head e)) (mB s e) ≤ EB s :=
          Finset.single_le_sum
            (f := fun e' ↦ ennKineticTerm (ρB s (tail e')) (mB s e') +
              ennKineticTerm (ρB s (head e')) (mB s e'))
            (fun _ _ ↦ bot_le) (Finset.mem_univ e)
        have h1 : ennKineticTerm (ρB s (tail e)) (mB s e) ≤ EB s :=
          le_self_add.trans hsum_e
        have h2 : ennKineticTerm (ρB s (head e)) (mB s e) ≤ EB s :=
          le_add_self.trans hsum_e
        exact ⟨lt_of_le_of_lt h1 hfB, lt_of_le_of_lt h2 hfB,
          ENNReal.toReal_mono hfB.ne h1, ENNReal.toReal_mono hfB.ne h2⟩
      refine ⟨fun n ↦ ?_, ?_⟩
      · rw [hderiv_eq n, Real.norm_eq_abs]
        set ε : ℝ := 1 / ((n : ℝ) + 1)
        have hε_pos : 0 < ε := by positivity
        have hε_max : max ε 1 = 1 := max_eq_right (by rw [div_le_one (by positivity)]; linarith)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_bd : ∀ e : E,
            |mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2 -
              √((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2) +
             mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2 -
              √((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2)| ≤
            2 * ((EA s).toReal + (EB s).toReal + (max M 0 + 1)) := by
          intro e
          obtain ⟨hftA, hfhA, hrtA, hrhA⟩ := hfA_edge e
          obtain ⟨hftB, hfhB, hrtB, hrhB⟩ := hfB_edge e
          have b1 := abs_mul_sqrt_ratio_le (hρA_nn s hs_cc (head e)) (hρB_nn s hs_cc (head e))
            (hρB_le s hs_cc (head e)) hε_pos hfhA
          have b2 := abs_mul_sqrt_ratio_le (hρA_nn s hs_cc (tail e)) (hρB_nn s hs_cc (tail e))
            (hρB_le s hs_cc (tail e)) hε_pos hftA
          have b3 := abs_mul_sqrt_ratio_le (hρB_nn s hs_cc (head e)) (hρA_nn s hs_cc (head e))
            (hρA_le s hs_cc (head e)) hε_pos hfhB
          have b4 := abs_mul_sqrt_ratio_le (hρB_nn s hs_cc (tail e)) (hρA_nn s hs_cc (tail e))
            (hρA_le s hs_cc (tail e)) hε_pos hftB
          rw [hε_max] at b1 b2 b3 b4
          have hrew1 : mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2 -
              √((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2) =
              mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2) -
              mA s e * (√((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2) := by ring
          have hrew2 : mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2 -
              √((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2) =
              mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2) -
              mB s e * (√((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2) := by ring
          have htr := (abs_add_le
            (mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2) -
              mA s e * (√((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2))
            (mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2) -
              mB s e * (√((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2))).trans
            (add_le_add
              (abs_sub (mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2))
                (mA s e * (√((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2)))
              (abs_sub (mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2))
                (mB s e * (√((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2))))
          rw [← hrew1, ← hrew2] at htr
          have hEA_nn : 0 ≤ (EA s).toReal := ENNReal.toReal_nonneg
          have hEB_nn : 0 ≤ (EB s).toReal := ENNReal.toReal_nonneg
          have hM_nn' : 0 ≤ max M 0 + 1 := by positivity
          linarith
        refine (Finset.sum_le_sum fun e _ ↦ hterm_bd e).trans_eq ?_
        simp [dom]; ring
      · have hsum0 : Tendsto (fun n : ℕ ↦ ∑ e : E,
            (let ε : ℝ := 1 / ((n : ℝ) + 1)
             mA s e * (√((ρB s (head e) + ε) / (ρA s (head e) + ε)) / 2 -
               √((ρB s (tail e) + ε) / (ρA s (tail e) + ε)) / 2) +
             mB s e * (√((ρA s (head e) + ε) / (ρB s (head e) + ε)) / 2 -
               √((ρA s (tail e) + ε) / (ρB s (tail e) + ε)) / 2)))
            atTop (𝓝 (∑ _e : E, (0 : ℝ))) := by
          refine tendsto_finsetSum Finset.univ fun e _ ↦ ?_
          obtain ⟨hftA, hfhA, _, _⟩ := hfA_edge e
          obtain ⟨hftB, hfhB, _, _⟩ := hfB_edge e
          exact tendsto_edge_hellinger_term
            (hρA_nn s hs_cc (tail e)) (hρB_nn s hs_cc (tail e))
            (hρA_nn s hs_cc (head e)) (hρB_nn s hs_cc (head e))
            hftA hfhA hftB hfhB (hprop e).1 (hprop e).2
        rw [Finset.sum_const_zero] at hsum0
        exact hsum0.congr fun n ↦ (hderiv_eq n).symm
    have hgood_t := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
      hgood_ae
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, deriv (H n) s) atTop (𝓝 0) := by
      have hint_lim' : Tendsto (fun n : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) t, deriv (H n) s) atTop
          (𝓝 (∫ _s in Set.Ioc (0 : ℝ) t, (0 : ℝ))) :=
        tendsto_integral_of_dominated_convergence dom
          (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
            ((hH_ac n).mono (Set.uIcc_subset_uIcc_left
              (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))).intervalIntegrable_deriv
              |>.aestronglyMeasurable)
          hdom_int
          (fun n ↦ Filter.Eventually.mono hgood_t fun s hs ↦ hs.1 n)
          (Filter.Eventually.mono hgood_t fun s hs ↦ hs.2)
      simpa [intervalIntegral.integral_of_le ht.1] using hint_lim'
    have hH_t_lim : Tendsto (fun n : ℕ ↦ H n t) atTop (𝓝 (∑ v : V, √(ρA t v * ρB t v))) := by
      refine tendsto_finsetSum Finset.univ fun v _ ↦ Real.continuous_sqrt.tendsto _ |>.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ ρA t v + 1 / ((n : ℝ) + 1)) atTop (𝓝 (ρA t v + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ ρB t v + 1 / ((n : ℝ) + 1)) atTop (𝓝 (ρB t v + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1 h2
      exact h1.mul h2
    have hH_0_lim : Tendsto (fun n : ℕ ↦ H n 0) atTop (𝓝 (∑ v : V, ρ₀ v)) := by
      have h0_eq : (∑ v : V, ρ₀ v) = ∑ v : V, √(ρ₀ v * ρ₀ v) :=
        Finset.sum_congr rfl fun v _ ↦ (Real.sqrt_mul_self (hρ₀_nn v)).symm
      rw [h0_eq]
      refine tendsto_finsetSum Finset.univ fun v _ ↦ Real.continuous_sqrt.tendsto _ |>.comp ?_
      have h1 : Tendsto (fun n : ℕ ↦ ρA 0 v + 1 / ((n : ℝ) + 1)) atTop (𝓝 (ρ₀ v + 0)) := by
        rw [htrajA.at_zero]
        exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ ↦ ρB 0 v + 1 / ((n : ℝ) + 1)) atTop (𝓝 (ρ₀ v + 0)) := by
        rw [htrajB.at_zero]
        exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1 h2
      exact h1.mul h2
    have hsub_lim :
        Tendsto (fun n : ℕ ↦ H n t - H n 0) atTop
          (𝓝 ((∑ v : V, √(ρA t v * ρB t v)) - ∑ v : V, ρ₀ v)) :=
      hH_t_lim.sub hH_0_lim
    have hdiff_zero : (∑ v : V, √(ρA t v * ρB t v)) - ∑ v : V, ρ₀ v = 0 :=
      tendsto_nhds_unique (hsub_lim.congr fun n ↦ (hH_sub n).symm) hint_lim
    have hhell_eq : ∑ v : V, √(ρA t v * ρB t v) = ∑ v : V, ρ₀ v := sub_eq_zero.mp hdiff_zero
    have hsq_sum : ∑ v : V, (√(ρA t v) - √(ρB t v)) ^ 2 = 0 := by
      calc
        ∑ v : V, (√(ρA t v) - √(ρB t v)) ^ 2
            = ∑ v : V, (ρA t v + ρB t v - 2 * √(ρA t v * ρB t v)) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Real.sqrt_mul (hρA_nn t ht v), sub_sq,
                Real.sq_sqrt (hρA_nn t ht v), Real.sq_sqrt (hρB_nn t ht v)]
              ring
        _ = (∑ v : V, ρA t v) + (∑ v : V, ρB t v) - 2 * ∑ v : V, √(ρA t v * ρB t v) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 0 := by rw [htrajA.sum_eq ht, htrajB.sum_eq ht, hhell_eq]; ring
    have hsq_zero : ∀ v ∈ Finset.univ, (√(ρA t v) - √(ρB t v)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ sq_nonneg _).mp hsq_sum
    ext v
    have hsqrt_eq : √(ρA t v) = √(ρB t v) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hsq_zero v (Finset.mem_univ v)))
    calc
      ρA t v = √(ρA t v) ^ 2 := (Real.sq_sqrt (hρA_nn t ht v)).symm
      _ = √(ρB t v) ^ 2 := by rw [hsqrt_eq]
      _ = ρB t v := Real.sq_sqrt (hρB_nn t ht v)
  refine ⟨hρ_eq, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_finA, hae_finB, hae_prop] with
    t ht hfA hfB hprop
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hρt : ρA t = ρB t := hρ_eq t ht_cc
  ext e
  by_cases hzero : ρA t (tail e) = 0
  · have hmA0 : mA t e = 0 := by
      by_contra hne
      have hle : ennKineticTerm (ρA t (tail e)) (mA t e) ≤ EA t :=
        le_self_add.trans (Finset.single_le_sum
          (f := fun e' ↦ ennKineticTerm (ρA t (tail e')) (mA t e') +
            ennKineticTerm (ρA t (head e')) (mA t e'))
          (fun _ _ ↦ bot_le) (Finset.mem_univ e))
      rw [hzero, ennKineticTerm_top_of_nonpos le_rfl hne] at hle
      exact lt_irrefl ⊤ (lt_of_le_of_lt hle hfA)
    have hmB0 : mB t e = 0 := by
      by_contra hne
      have hle : ennKineticTerm (ρB t (tail e)) (mB t e) ≤ EB t :=
        le_self_add.trans (Finset.single_le_sum
          (f := fun e' ↦ ennKineticTerm (ρB t (tail e')) (mB t e') +
            ennKineticTerm (ρB t (head e')) (mB t e'))
          (fun _ _ ↦ bot_le) (Finset.mem_univ e))
      rw [← hρt, hzero, ennKineticTerm_top_of_nonpos le_rfl hne] at hle
      exact lt_irrefl ⊤ (lt_of_le_of_lt hle hfB)
    rw [hmA0, hmB0]
  · have hpe := (hprop e).1
    rw [← hρt] at hpe
    exact mul_right_cancel₀ hzero hpe

private lemma multiCommodity_component_action_lt_top {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) {c : C} (hw : 0 < w c)
    {ρ : C → ℝ → V → ℝ} {m : C → ℝ → E → ℝ}
    (hlt : multiCommodityNetworkAction tail head w ρ m < ⊤) :
    continuousNetworkAction tail head (ρ c) (m c) < ⊤ := by
  have hw_ne0 : ENNReal.ofReal (w c) ≠ 0 := (ENNReal.ofReal_pos.mpr hw).ne'
  have hle : ENNReal.ofReal (w c) * continuousNetworkAction tail head (ρ c) (m c) ≤
      multiCommodityNetworkAction tail head w ρ m := by
    rw [multiCommodityNetworkAction_def]
    exact Finset.single_le_sum
      (f := fun c' ↦ ENNReal.ofReal (w c') * continuousNetworkAction tail head (ρ c') (m c'))
      (fun _ _ ↦ bot_le) (Finset.mem_univ c)
  have hprod_lt : ENNReal.ofReal (w c) * continuousNetworkAction tail head (ρ c) (m c) < ⊤ :=
    lt_of_le_of_lt hle hlt
  by_contra htop
  rw [not_lt_top_iff.mp htop, ENNReal.mul_top hw_ne0] at hprod_lt
  exact lt_irrefl ⊤ hprod_lt

private lemma multiCommodity_component_midpoint_eq {C V E : Type*} [Fintype C] [Finite V]
    [Fintype E] [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (w : C → ℝ)
    (hw_pos : ∀ c : C, 0 < w c)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : C → V → ℝ)
    {ρA ρB : C → ℝ → V → ℝ} {mA mB : C → ℝ → E → ℝ}
    (hA_mem : (ρA, mA) ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁)
    (hB_mem : (ρB, mB) ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁)
    (hA_min : IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
      (AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁) (ρA, mA))
    (hB_min : IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
      (AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁) (ρB, mB))
    (hA_lt : multiCommodityNetworkAction tail head w ρA mA < ⊤) (c : C) :
    continuousNetworkAction tail head
        ((1 / 2 : ℝ) • ρA c + (1 / 2 : ℝ) • ρB c)
        ((1 / 2 : ℝ) • mA c + (1 / 2 : ℝ) • mB c) =
      (continuousNetworkAction tail head (ρA c) (mA c) +
        continuousNetworkAction tail head (ρB c) (mB c)) / 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hA_props := (mem_admissibleContinuousMultiFlows_iff tail head Q ρ₀ ρ₁ (ρA, mA)).mp hA_mem
  have hB_props := (mem_admissibleContinuousMultiFlows_iff tail head Q ρ₀ ρ₁ (ρB, mB)).mp hB_mem
  have hconv := convex_admissibleContinuousMultiFlows tail head Q hQ_conc ρ₀ ρ₁
  have hM_mem : ((1 / 2 : ℝ) • ρA + (1 / 2 : ℝ) • ρB,
      (1 / 2 : ℝ) • mA + (1 / 2 : ℝ) • mB) ∈
      AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁ :=
    hconv hA_mem hB_mem (by norm_num) (by norm_num) (by norm_num)
  have hAB_le : multiCommodityNetworkAction tail head w ρA mA ≤
      multiCommodityNetworkAction tail head w ρB mB := by
    exact hA_min (a := (ρB, mB)) hB_mem
  have hBA_le : multiCommodityNetworkAction tail head w ρB mB ≤
      multiCommodityNetworkAction tail head w ρA mA := by
    exact hB_min (a := (ρA, mA)) hA_mem
  have hAB_eq : multiCommodityNetworkAction tail head w ρA mA =
      multiCommodityNetworkAction tail head w ρB mB :=
    le_antisymm hAB_le hBA_le
  have hA_le_M : multiCommodityNetworkAction tail head w ρA mA ≤
      multiCommodityNetworkAction tail head w
        ((1 / 2 : ℝ) • ρA + (1 / 2 : ℝ) • ρB) ((1 / 2 : ℝ) • mA + (1 / 2 : ℝ) • mB) := by
    exact hA_min (a := ((1 / 2 : ℝ) • ρA + (1 / 2 : ℝ) • ρB,
      (1 / 2 : ℝ) • mA + (1 / 2 : ℝ) • mB)) hM_mem
  let lhsC : C → ℝ≥0∞ := fun c' ↦
    ENNReal.ofReal (w c') * continuousNetworkAction tail head
      ((1 / 2 : ℝ) • ρA c' + (1 / 2 : ℝ) • ρB c')
      ((1 / 2 : ℝ) • mA c' + (1 / 2 : ℝ) • mB c')
  let rhsC : C → ℝ≥0∞ := fun c' ↦
    ENNReal.ofReal (w c') * ((continuousNetworkAction tail head (ρA c') (mA c') +
      continuousNetworkAction tail head (ρB c') (mB c')) / 2)
  have h12 : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hle_C : ∀ c' : C, lhsC c' ≤ rhsC c' := fun c' ↦ by
    dsimp only [lhsC, rhsC]
    have hc := continuousNetworkAction_convex_comb_le tail head (ρA c') (ρB c') (mA c') (mB c')
      (hA_props.1 c').aestronglyMeasurable (hA_props.1 c').1
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦ hA_props.2.1 c' t (Ioc_subset_Icc_self ht)))
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦ hB_props.2.1 c' t (Ioc_subset_Icc_self ht)))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hhalf : ENNReal.ofReal (1 / 2) * continuousNetworkAction tail head (ρA c') (mA c') +
        ENNReal.ofReal (1 / 2) * continuousNetworkAction tail head (ρB c') (mB c') =
        (continuousNetworkAction tail head (ρA c') (mA c') +
          continuousNetworkAction tail head (ρB c') (mB c')) / 2 := by
      rw [← mul_add, mul_comm, h12, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hc.trans_eq hhalf) bot_le
  have hlhs_sum : (∑ c' : C, lhsC c') = multiCommodityNetworkAction tail head w
      ((1 / 2 : ℝ) • ρA + (1 / 2 : ℝ) • ρB) ((1 / 2 : ℝ) • mA + (1 / 2 : ℝ) • mB) := by
    dsimp only [lhsC]
    rw [multiCommodityNetworkAction_def]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    congr 1
  have hrhs_sum : (∑ c' : C, rhsC c') =
      (multiCommodityNetworkAction tail head w ρA mA +
        multiCommodityNetworkAction tail head w ρB mB) / 2 := by
    dsimp only [rhsC]
    rw [multiCommodityNetworkAction_def, multiCommodityNetworkAction_def,
      ← Finset.sum_add_distrib, ENNReal.sum_div]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [← mul_add, mul_div_assoc]
  have hge_sum : (∑ c' : C, rhsC c') ≤ ∑ c' : C, lhsC c' := by
    rw [hrhs_sum, ← hAB_eq, ENNReal.add_div, ENNReal.add_halves, hlhs_sum]
    exact hA_le_M
  have hsum_eq : (∑ c' : C, lhsC c') = ∑ c' : C, rhsC c' :=
    le_antisymm (Finset.sum_le_sum fun c' _ ↦ hle_C c') hge_sum
  have hrhs_ne : (∑ c' : C, rhsC c') ≠ ⊤ := by
    rw [hrhs_sum, ← hAB_eq, ENNReal.add_div, ENNReal.add_halves]
    exact hA_lt.ne
  have hw_ne0 : ENNReal.ofReal (w c) ≠ 0 := (ENNReal.ofReal_pos.mpr (hw_pos c)).ne'
  have hw_netop : ENNReal.ofReal (w c) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hc_eq : lhsC c = rhsC c := by
    have hdiff : (∑ c' ∈ Finset.univ.erase c, lhsC c') ≤
        ∑ c' ∈ Finset.univ.erase c, rhsC c' :=
      Finset.sum_le_sum fun c' _ ↦ hle_C c'
    have h1 := Finset.add_sum_erase Finset.univ lhsC (Finset.mem_univ c)
    have h2 := Finset.add_sum_erase Finset.univ rhsC (Finset.mem_univ c)
    have hne_er : (∑ c' ∈ Finset.univ.erase c, lhsC c') ≠ ⊤ :=
      (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.erase_subset c Finset.univ))
        (lt_top_iff_ne_top.mpr (hsum_eq ▸ hrhs_ne))).ne
    have hle_sum : rhsC c + ∑ c' ∈ Finset.univ.erase c, lhsC c' ≤
        lhsC c + ∑ c' ∈ Finset.univ.erase c, lhsC c' := by
      calc
        rhsC c + ∑ c' ∈ Finset.univ.erase c, lhsC c'
            ≤ rhsC c + ∑ c' ∈ Finset.univ.erase c, rhsC c' := add_le_add_right hdiff _
        _ = ∑ c' : C, rhsC c' := h2
        _ = ∑ c' : C, lhsC c' := hsum_eq.symm
        _ = lhsC c + ∑ c' ∈ Finset.univ.erase c, lhsC c' := h1.symm
    exact le_antisymm (hle_C c) ((ENNReal.add_le_add_iff_right hne_er).mp hle_sum)
  exact (ENNReal.mul_right_inj hw_ne0 hw_netop).mp hc_eq

/-- **Uniqueness of finite-action multi-commodity optimal dynamic flows.** When commodity weights
are strictly positive (`0 < w c`) and capacities `Q t e` are concave on `[0, ∞)`, any two
finite-action minimizers `(ρA, mA)` and `(ρB, mB)` of `Optimization.multiCommodityNetworkAction`
over `Optimization.AdmissibleContinuousMultiFlows` have identical vertex density trajectories on
`[0, 1]` and almost everywhere identical edge fluxes on `(0, 1]`. -/
theorem unique_isMinOn_multiCommodityNetworkAction {C V E : Type*} [Fintype C] [Finite V]
    [Fintype E] [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (w : C → ℝ)
    (hw_pos : ∀ c : C, 0 < w c)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : C → V → ℝ) (hρ₀_nn : ∀ c v, 0 ≤ ρ₀ c v)
    {ρA ρB : C → ℝ → V → ℝ} {mA mB : C → ℝ → E → ℝ}
    (hA_mem : (ρA, mA) ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁)
    (hB_mem : (ρB, mB) ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁)
    (hA_min : IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
      (AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁) (ρA, mA))
    (hB_min : IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
      (AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁) (ρB, mB))
    (hA_lt : multiCommodityNetworkAction tail head w ρA mA < ⊤) :
    (∀ c : C, ∀ t ∈ Set.Icc (0 : ℝ) 1, ρA c t = ρB c t) ∧
      (∀ c : C, mA c =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB c) := by
  have : Fintype V := Fintype.ofFinite V
  have hA_props := (mem_admissibleContinuousMultiFlows_iff tail head Q ρ₀ ρ₁ (ρA, mA)).mp hA_mem
  have hB_props := (mem_admissibleContinuousMultiFlows_iff tail head Q ρ₀ ρ₁ (ρB, mB)).mp hB_mem
  have hAB_le : multiCommodityNetworkAction tail head w ρA mA ≤
      multiCommodityNetworkAction tail head w ρB mB := by
    exact hA_min (a := (ρB, mB)) hB_mem
  have hBA_le : multiCommodityNetworkAction tail head w ρB mB ≤
      multiCommodityNetworkAction tail head w ρA mA := by
    exact hB_min (a := (ρA, mA)) hA_mem
  have hAB : multiCommodityNetworkAction tail head w ρA mA =
      multiCommodityNetworkAction tail head w ρB mB :=
    le_antisymm hAB_le hBA_le
  have hB_lt : multiCommodityNetworkAction tail head w ρB mB < ⊤ := hAB ▸ hA_lt
  have hcomm : ∀ c : C,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ρA c t = ρB c t) ∧
        mA c =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB c := fun c ↦
    continuous_traj_unique_of_midpoint_eq tail head (ρ₀ c) (ρ₁ c) (hρ₀_nn c)
      (ρA c) (ρB c) (mA c) (mB c) (hA_props.1 c) (hB_props.1 c)
      (hA_props.2.1 c) (hB_props.2.1 c)
      (multiCommodity_component_action_lt_top tail head w (hw_pos c) hA_lt)
      (multiCommodity_component_action_lt_top tail head w (hw_pos c) hB_lt)
      (multiCommodity_component_midpoint_eq tail head Q w hw_pos hQ_conc ρ₀ ρ₁
        hA_mem hB_mem hA_min hB_min hA_lt c)
  exact ⟨fun c ↦ (hcomm c).1, fun c ↦ (hcomm c).2⟩

/-- **Uniqueness of finite-action single-commodity optimal dynamic flows.** -/
theorem unique_isMinOn_continuousNetworkAction {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : V → ℝ) (hρ₀_nn : ∀ v, 0 ≤ ρ₀ v)
    {ρA ρB : ℝ → V → ℝ} {mA mB : ℝ → E → ℝ}
    (hA_mem : (ρA, mA) ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁)
    (hB_mem : (ρB, mB) ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁)
    (hA_min : IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
      (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) (ρA, mA))
    (hB_min : IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
      (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) (ρB, mB))
    (hA_lt : continuousNetworkAction tail head ρA mA < ⊤) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρA t = ρB t) ∧
      mA =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB := by
  have : Fintype V := Fintype.ofFinite V
  let w : PUnit.{1} → ℝ := fun _ ↦ 1
  have hA_multi : (fun _ : PUnit.{1} ↦ ρA, fun _ : PUnit.{1} ↦ mA) ∈
      AdmissibleContinuousMultiFlows tail head Q (fun _ ↦ ρ₀) (fun _ ↦ ρ₁) :=
    (mem_admissibleContinuousFlows_iff_multi tail head Q ρ₀ ρ₁ (ρA, mA)).mp hA_mem
  have hB_multi : (fun _ : PUnit.{1} ↦ ρB, fun _ : PUnit.{1} ↦ mB) ∈
      AdmissibleContinuousMultiFlows tail head Q (fun _ ↦ ρ₀) (fun _ ↦ ρ₁) :=
    (mem_admissibleContinuousFlows_iff_multi tail head Q ρ₀ ρ₁ (ρB, mB)).mp hB_mem
  have hminA_multi : IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
      (AdmissibleContinuousMultiFlows tail head Q (fun _ ↦ ρ₀) (fun _ ↦ ρ₁))
      (fun _ : PUnit.{1} ↦ ρA, fun _ : PUnit.{1} ↦ mA) := by
    rintro ⟨ρ', m'⟩ hmem'
    have hEq : (fun _ : PUnit.{1} ↦ ρ' PUnit.unit) = ρ' ∧
        (fun _ : PUnit.{1} ↦ m' PUnit.unit) = m' :=
      ⟨funext fun c ↦ by cases c; rfl, funext fun c ↦ by cases c; rfl⟩
    have hmem_single : (ρ' PUnit.unit, m' PUnit.unit) ∈
        AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ := by
      rw [mem_admissibleContinuousFlows_iff_multi]
      simpa only [hEq.1, hEq.2] using hmem'
    have hle : continuousNetworkAction tail head ρA mA ≤
        continuousNetworkAction tail head (ρ' PUnit.unit) (m' PUnit.unit) :=
      hA_min hmem_single
    rw [← multiCommodityNetworkAction_punit tail head ρA mA,
      ← multiCommodityNetworkAction_punit tail head (ρ' PUnit.unit) (m' PUnit.unit)] at hle
    have hle' : multiCommodityNetworkAction tail head w (fun _ ↦ ρA) (fun _ ↦ mA) ≤
        multiCommodityNetworkAction tail head w ρ' m' := by
      simpa only [w, hEq.1, hEq.2] using hle
    exact hle'
  have hminB_multi : IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
      (AdmissibleContinuousMultiFlows tail head Q (fun _ ↦ ρ₀) (fun _ ↦ ρ₁))
      (fun _ : PUnit.{1} ↦ ρB, fun _ : PUnit.{1} ↦ mB) := by
    rintro ⟨ρ', m'⟩ hmem'
    have hEq : (fun _ : PUnit.{1} ↦ ρ' PUnit.unit) = ρ' ∧
        (fun _ : PUnit.{1} ↦ m' PUnit.unit) = m' :=
      ⟨funext fun c ↦ by cases c; rfl, funext fun c ↦ by cases c; rfl⟩
    have hmem_single : (ρ' PUnit.unit, m' PUnit.unit) ∈
        AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ := by
      rw [mem_admissibleContinuousFlows_iff_multi]
      simpa only [hEq.1, hEq.2] using hmem'
    have hle : continuousNetworkAction tail head ρB mB ≤
        continuousNetworkAction tail head (ρ' PUnit.unit) (m' PUnit.unit) :=
      hB_min hmem_single
    rw [← multiCommodityNetworkAction_punit tail head ρB mB,
      ← multiCommodityNetworkAction_punit tail head (ρ' PUnit.unit) (m' PUnit.unit)] at hle
    have hle' : multiCommodityNetworkAction tail head w (fun _ ↦ ρB) (fun _ ↦ mB) ≤
        multiCommodityNetworkAction tail head w ρ' m' := by
      simpa only [w, hEq.1, hEq.2] using hle
    exact hle'
  have hlt_multi : multiCommodityNetworkAction tail head w
      (fun _ : PUnit.{1} ↦ ρA) (fun _ : PUnit.{1} ↦ mA) < ⊤ := by
    simpa [w, multiCommodityNetworkAction_punit] using hA_lt
  obtain ⟨h1, h2⟩ := unique_isMinOn_multiCommodityNetworkAction tail head Q w
    (fun _ ↦ zero_lt_one) hQ_conc (fun _ ↦ ρ₀) (fun _ ↦ ρ₁) (fun _ ↦ hρ₀_nn)
    hA_multi hB_multi hminA_multi hminB_multi hlt_multi
  exact ⟨h1 PUnit.unit, h2 PUnit.unit⟩

end Uniqueness

/-! ### 2. Infinite-Action Non-Uniqueness Under Greenshields Capacities -/

section InfiniteActionCounterexample

/-- **Non-uniqueness when all admissible flows have infinite kinetic action.** On the connected
4-vertex directed path graph `0 → 1 → 2 → 3` with Greenshields capacities `v₀ = ![4, 4, 4]`,
`rhoHat = ![1 / 2, 1, 1]`, and boundary densities `ρ₀ = ![1 / 2, 0, 1 / 2, 0]`,
`ρ₁ = ![0, 1 / 2, 1 / 4, 1 / 4]` in `networkSimplex (Fin 4)`, every admissible flow has action `⊤`,
and there exist two distinct global minimizers with distinct momentum fluxes. -/
theorem exists_two_infiniteAction_minimizers_continuousFlows :
    ∃ (tail head : Fin 3 → Fin 4) (v₀ rhoHat : Fin 3 → ℝ) (ρ₀ ρ₁ : Fin 4 → ℝ),
      (underlyingSimpleGraph tail head).Connected ∧
      (∀ e : Fin 3, 0 < v₀ e ∧ 0 < rhoHat e) ∧
      ρ₀ ∈ networkSimplex (Fin 4) ∧
      ρ₁ ∈ networkSimplex (Fin 4) ∧
      let Q : ℝ → Fin 3 → ℝ → ℝ := fun _ e r ↦ v₀ e * r * (1 - r / rhoHat e)
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Fin 3, ConcaveOn ℝ (Set.Ici 0) (Q t e)) ∧
      ∃ pA pB : (ℝ → Fin 4 → ℝ) × (ℝ → Fin 3 → ℝ),
        pA ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ ∧
        pB ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ ∧
        IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
          (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) pA ∧
        IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
          (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) pB ∧
        pA ≠ pB := by
  let tail : Fin 3 → Fin 4 := ![0, 1, 2]
  let head : Fin 3 → Fin 4 := ![1, 2, 3]
  let v₀ : Fin 3 → ℝ := ![4, 4, 4]
  let rhoHat : Fin 3 → ℝ := ![1 / 2, 1, 1]
  let ρ₀ : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]
  let ρ₁ : Fin 4 → ℝ := ![0, 1 / 2, 1 / 4, 1 / 4]
  let Q : ℝ → Fin 3 → ℝ → ℝ := fun _ e r ↦ v₀ e * r * (1 - r / rhoHat e)
  refine ⟨tail, head, v₀, rhoHat, ρ₀, ρ₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    have h01 : (underlyingSimpleGraph tail head).Adj 0 1 := ⟨by decide, 0, Or.inl ⟨rfl, rfl⟩⟩
    have h12 : (underlyingSimpleGraph tail head).Adj 1 2 := ⟨by decide, 1, Or.inl ⟨rfl, rfl⟩⟩
    have h23 : (underlyingSimpleGraph tail head).Adj 2 3 := ⟨by decide, 2, Or.inl ⟨rfl, rfl⟩⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · intro e; fin_cases e <;> norm_num [v₀, rhoHat]
  · refine ⟨fun v ↦ ?_, ?_⟩
    · fin_cases v <;> norm_num [ρ₀]
    · simp only [Fin.sum_univ_four]; norm_num [ρ₀]
  · refine ⟨fun v ↦ ?_, ?_⟩
    · fin_cases v <;> norm_num [ρ₁]
    · simp only [Fin.sum_univ_four]; norm_num [ρ₁]
  · intro t _ e
    have hc_nn : 0 ≤ v₀ e / rhoHat e := by fin_cases e <;> norm_num [v₀, rhoHat]
    have hquad : ConcaveOn ℝ (Set.Ici 0) (fun r : ℝ ↦ -(v₀ e / rhoHat e) * r ^ 2) := by
      simpa [smul_eq_mul, neg_mul] using (convexOn_pow 2).neg.smul hc_nn
    have hlin : ConcaveOn ℝ (Set.Ici 0) (fun r : ℝ ↦ v₀ e * r) :=
      (LinearMap.mul ℝ ℝ (v₀ e)).concaveOn (convex_Ici (0 : ℝ))
    have heq : Q t e = fun r : ℝ ↦ -(v₀ e / rhoHat e) * r ^ 2 + v₀ e * r := by
      ext r; dsimp [Q]; ring
    change ConcaveOn ℝ (Set.Ici 0) (Q t e)
    rw [heq]
    exact hquad.add hlin
  · let ρA : ℝ → Fin 4 → ℝ := fun t ↦ ![(1 - t) / 2, t / 2, 1 / 2 - t / 4, t / 4]
    let mA : ℝ → Fin 3 → ℝ := fun _ ↦ ![1 / 2, 0, 1 / 4]
    let ρB : ℝ → Fin 4 → ℝ := fun t ↦ ![(1 - t) / 2, t / 2, 1 / 2 - t ^ 2 / 4, t ^ 2 / 4]
    let mB : ℝ → Fin 3 → ℝ := fun t ↦ ![1 / 2, 0, t / 2]
    have hA_traj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρA mA := by
      refine IsContinuousNetworkTraj.of_continuousOn_hasDerivAt ?_ ?_ continuousOn_const
        fun v t _ ↦ ?_
      · ext v; fin_cases v <;> norm_num [ρA, ρ₀]
      · ext v; fin_cases v <;> norm_num [ρA, ρ₁]
      · fin_cases v
        · have hdiv : networkDivergence tail head (mA t) ⟨0, by decide⟩ = -(1 / 2 : ℝ) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mA]
          rw [hdiv]
          exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv
            (by ring)
        · have hdiv : networkDivergence tail head (mA t) ⟨1, by decide⟩ = (1 / 2 : ℝ) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mA]
          rw [hdiv]
          exact ((hasDerivAt_id t).div_const 2).congr_deriv (by ring)
        · have hdiv : networkDivergence tail head (mA t) ⟨2, by decide⟩ = -(1 / 4 : ℝ) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mA]
          rw [hdiv]
          exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub
            ((hasDerivAt_id t).div_const 4)).congr_deriv (by ring)
        · have hdiv : networkDivergence tail head (mA t) ⟨3, by decide⟩ = (1 / 4 : ℝ) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mA]
          rw [hdiv]
          exact ((hasDerivAt_id t).div_const 4).congr_deriv (by ring)
    have hB_traj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρB mB := by
      have hmB_cont : ContinuousOn mB (Set.Icc (0 : ℝ) 1) :=
        (continuous_pi fun e ↦ by
          fin_cases e
          · exact continuous_const
          · exact continuous_const
          · exact continuous_id.div_const 2).continuousOn
      refine IsContinuousNetworkTraj.of_continuousOn_hasDerivAt ?_ ?_ hmB_cont fun v t _ ↦ ?_
      · ext v; fin_cases v <;> norm_num [ρB, ρ₀]
      · ext v; fin_cases v <;> norm_num [ρB, ρ₁]
      · fin_cases v
        · have hdiv : networkDivergence tail head (mB t) ⟨0, by decide⟩ = -(1 / 2 : ℝ) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mB]
          rw [hdiv]
          exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv
            (by ring)
        · have hdiv : networkDivergence tail head (mB t) ⟨1, by decide⟩ = (1 / 2 : ℝ) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mB]
          rw [hdiv]
          exact ((hasDerivAt_id t).div_const 2).congr_deriv (by ring)
        · have hdiv : networkDivergence tail head (mB t) ⟨2, by decide⟩ = -(t / 2) := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mB]
          rw [hdiv]
          exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub
            ((hasDerivAt_pow 2 t).div_const 4)).congr_deriv (by ring)
        · have hdiv : networkDivergence tail head (mB t) ⟨3, by decide⟩ = t / 2 := by
            simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
            norm_num [tail, head, mB]
          rw [hdiv]
          exact ((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by ring)
    have hA_mem : (ρA, mA) ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ := by
      refine ⟨hA_traj, fun t ht v ↦ ?_, fun t ht e ↦ ?_, fun t ht e ↦ ?_⟩
      · fin_cases v <;> dsimp [ρA] <;> linarith [ht.1, ht.2]
      · fin_cases e <;> norm_num [mA]
      · fin_cases e
        · dsimp [Q, v₀, rhoHat, tail, head, ρA, mA]; ring_nf; norm_num
        · dsimp [Q, v₀, rhoHat, tail, head, ρA, mA]
          exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.1, ht.2]))
            (by linarith [ht.1, ht.2])
        · dsimp [Q, v₀, rhoHat, tail, head, ρA, mA]; ring_nf; norm_num
    have hB_mem : (ρB, mB) ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ := by
      refine ⟨hB_traj, fun t ht v ↦ ?_, fun t ht e ↦ ?_, fun t ht e ↦ ?_⟩
      · fin_cases v <;> dsimp [ρB]
        · linarith [ht.1, ht.2]
        · linarith [ht.1, ht.2]
        · nlinarith [ht.1, ht.2]
        · positivity
      · fin_cases e <;> dsimp [mB] <;> linarith [ht.1, ht.2]
      · fin_cases e
        · dsimp [Q, v₀, rhoHat, tail, head, ρB, mB]; ring_nf; norm_num
        · have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have hsq0 : 0 ≤ t ^ 2 := sq_nonneg t
          dsimp [Q, v₀, rhoHat, tail, head, ρB, mB]
          exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.1, ht.2, hsq0]))
            (by linarith [ht.1, ht.2, hsq])
        · dsimp [Q, v₀, rhoHat, tail, head, ρB, mB]
          have heq : 4 * ((1 / 2 - t ^ 2 / 4 + t ^ 2 / 4) / 2) *
              (1 - (1 / 2 - t ^ 2 / 4 + t ^ 2 / 4) / 2 / 1) = 3 / 4 := by ring
          rw [heq]
          linarith [ht.1, ht.2]
    have hall_top : ∀ p ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
        continuousNetworkAction tail head p.1 p.2 = ⊤ := by
      rintro ⟨ρ, m⟩ ⟨htraj, _hρ_nn, _hm_nn, hcap⟩
      have hm0_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, m t 0 ≤ 1 / 2 := by
        intro t ht
        have hc0 := hcap t ht 0
        have hq_le : Q t 0 ((ρ t (tail 0) + ρ t (head 0)) / 2) ≤ 1 / 2 := by
          dsimp [Q, v₀, rhoHat]
          nlinarith [sq_nonneg ((ρ t (tail 0) + ρ t (head 0)) / 2 - 1 / 4)]
        exact hc0.trans hq_le
      have hm0_only : IntervalIntegrable (fun s ↦ m s 0) volume 0 1 :=
        ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).integrable_comp
          htraj.2.1.1,
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).integrable_comp
          htraj.2.1.2⟩
      have hm0_int : IntervalIntegrable (fun s ↦ 1 / 2 - m s 0) volume 0 1 :=
        intervalIntegrable_const.sub hm0_only
      have hint0 : (∫ s in (0 : ℝ)..1, (1 / 2 - m s 0)) = 0 := by
        have h1 := htraj.2.2.1 1 (right_mem_Icc.mpr (zero_le_one' ℝ)) 0
        rw [htraj.2.2.2] at h1
        have hdiv : ∀ s, networkDivergence tail head (m s) 0 = -m s 0 := fun s ↦ by
          simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
          norm_num [tail, head]
        simp_rw [hdiv] at h1
        have hρ0_0 : ρ₀ 0 = 1 / 2 := rfl
        have hρ1_0 : ρ₁ 0 = 0 := rfl
        rw [hρ0_0, hρ1_0] at h1
        rw [intervalIntegral.integral_sub intervalIntegrable_const hm0_only,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          intervalIntegral.integral_neg] at *
        linarith
      have hm0_ae : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) 1), m s 0 = 1 / 2 := by
        have hzero_on :
            (∫ s in Set.Ioc (0 : ℝ) 1, (1 / 2 - m s 0)) = 0 := by
          simpa [intervalIntegral.integral_of_le (zero_le_one' ℝ)] using hint0
        have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun s ↦ 1 / 2 - m s 0 :=
          (ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun s hs ↦ sub_nonneg.mpr (hm0_le s (Ioc_subset_Icc_self hs)))
        have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp hm0_int)).mp
          hzero_on
        filter_upwards [hae] with s hs
        exact (sub_eq_zero.mp hs).symm
      have hρ0_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t 0 = (1 - t) / 2 := by
        intro t ht
        have h1 := htraj.2.2.1 t ht 0
        have hdiv : ∀ s, networkDivergence tail head (m s) 0 = -m s 0 := fun s ↦ by
          simp only [networkDivergence_apply, Finset.sum_filter, Fin.sum_univ_three]
          norm_num [tail, head]
        simp_rw [hdiv] at h1
        have hint_t : (∫ s in (0 : ℝ)..t, m s 0) = t / 2 := by
          rw [intervalIntegral.integral_of_le ht.1]
          have hcongr : (∫ s in Set.Ioc (0 : ℝ) t, m s 0) =
              ∫ _s in Set.Ioc (0 : ℝ) t, (1 / 2 : ℝ) :=
            setIntegral_congr_ae measurableSet_Ioc
              ((ae_restrict_iff' measurableSet_Ioc).mp
                (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) hm0_ae))
          rw [hcongr, ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const,
            smul_eq_mul, sub_zero]
          ring
        have hρ0_0 : ρ₀ 0 = 1 / 2 := rfl
        rw [hρ0_0, intervalIntegral.integral_neg, hint_t] at h1
        linarith
      let I : ℕ → Set ℝ := fun k ↦
        Set.Ioc (1 - (1 / 2 : ℝ) ^ (k + 1)) (1 - (1 / 2 : ℝ) ^ (k + 2))
      have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
      have hI_sub : ∀ k : ℕ, I k ⊆ Set.Ioc (0 : ℝ) 1 := by
        intro k t ⟨ht1, ht2⟩
        have hp1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hp2 : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
        exact ⟨by linarith, by linarith⟩
      have hI_disj_lt : ∀ {j k : ℕ}, j < k → Disjoint (I j) (I k) := by
        intro j k hlt
        rw [Set.disjoint_left]
        intro t ⟨_hj1, hj2⟩ ⟨hk1, _hk2⟩
        have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (j + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := by
        intro j k hjk
        rcases lt_trichotomy j k with hlt | rfl | hgt
        · exact hI_disj_lt hlt
        · exact absurd rfl hjk
        · exact (hI_disj_lt hgt).symm
      have hI_lower : ∀ k : ℕ, ENNReal.ofReal (1 / 8) ≤
          ∫⁻ t in I k, networkKineticEnergy tail head (ρ t) (m t) := by
        intro k
        have hae_k : ∀ᵐ t ∂volume.restrict (I k),
            ENNReal.ofReal ((1 / 4 : ℝ) * 2 ^ (k + 1)) ≤
              networkKineticEnergy tail head (ρ t) (m t) := by
          have hm0_k := ae_mono (Measure.restrict_mono (hI_sub k) le_rfl) hm0_ae
          filter_upwards [ae_restrict_mem (hI_meas k), hm0_k] with t ⟨ht1, ht2⟩ hmt
          have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hI_sub k ⟨ht1, ht2⟩)
          have h1t_pos : 0 < 1 - t := by
            have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
            linarith
          have hterm_le : ennKineticTerm (ρ t (tail 0)) (m t 0) ≤
              networkKineticEnergy tail head (ρ t) (m t) :=
            le_self_add.trans (Finset.single_le_sum
              (f := fun e' ↦ ennKineticTerm (ρ t (tail e')) (m t e') +
                ennKineticTerm (ρ t (head e')) (m t e'))
              (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin 3)))
          refine le_trans ?_ hterm_le
          have htail0 : ρ t (tail 0) = (1 - t) / 2 := hρ0_eq t ht_cc
          rw [htail0, hmt, ennKineticTerm_of_pos (by linarith)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1t_le : 1 - t ≤ (1 / 2 : ℝ) ^ (k + 1) := by linarith
          have hinv : (2 : ℝ) ^ (k + 1) ≤ (1 - t)⁻¹ := by
            rw [show (2 : ℝ) ^ (k + 1) = ((1 / 2 : ℝ) ^ (k + 1))⁻¹ by
              rw [← inv_pow]; norm_num]
            exact inv_anti₀ h1t_pos h1t_le
          calc
            (1 / 4 : ℝ) * 2 ^ (k + 1) ≤ (1 / 4 : ℝ) * (1 - t)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
            _ = (1 / 2 : ℝ) ^ 2 / (2 * ((1 - t) / 2)) := by ring
        have hvol_k : volume (I k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
          rw [Real.volume_Ioc]
          congr 1
          ring
        calc
          ENNReal.ofReal (1 / 8)
              = ENNReal.ofReal ((1 / 4 : ℝ) * 2 ^ (k + 1)) *
                  ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [pow_succ (1 / 2 : ℝ) (k + 1), ← mul_assoc, mul_assoc (1 / 4 : ℝ), ← mul_pow]
                norm_num
          _ = ENNReal.ofReal ((1 / 4 : ℝ) * 2 ^ (k + 1)) * volume (I k) := by rw [hvol_k]
          _ = ∫⁻ _t in I k, ENNReal.ofReal ((1 / 4 : ℝ) * 2 ^ (k + 1)) :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ t in I k, networkKineticEnergy tail head (ρ t) (m t) :=
              lintegral_mono_ae hae_k
      have hN_le : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 8) ≤
          continuousNetworkAction tail head ρ m := by
        intro N
        have hunion_sub : (⋃ k ∈ Finset.range N, I k) ⊆ Set.Ioc (0 : ℝ) 1 :=
          Set.iUnion₂_subset fun k _ ↦ hI_sub k
        calc
          (N : ℝ≥0∞) * ENNReal.ofReal (1 / 8)
              = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 8) := by simp
          _ ≤ ∑ k ∈ Finset.range N,
                ∫⁻ t in I k, networkKineticEnergy tail head (ρ t) (m t) :=
              Finset.sum_le_sum fun k _ ↦ hI_lower k
          _ = ∫⁻ t in ⋃ k ∈ Finset.range N, I k,
                networkKineticEnergy tail head (ρ t) (m t) :=
              (lintegral_biUnion_finset (s := Finset.range N)
                (hI_disj.set_pairwise _) (fun k _ ↦ hI_meas k)
                (fun t ↦ networkKineticEnergy tail head (ρ t) (m t))).symm
          _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                networkKineticEnergy tail head (ρ t) (m t) :=
              lintegral_mono_set hunion_sub
      have htend : Tendsto (fun N : ℕ ↦ (N : ℝ≥0∞) * ENNReal.ofReal (1 / 8)) atTop (𝓝 ⊤) := by
        simpa [ENNReal.top_mul] using
          ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top
            (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (1 / 8) ≠ ⊤))
      exact top_le_iff.mp (le_of_tendsto htend (Eventually.of_forall hN_le))
    have hminA : IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
        (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) (ρA, mA) := by
      intro q hq
      change continuousNetworkAction tail head ρA mA ≤ continuousNetworkAction tail head q.1 q.2
      rw [hall_top (ρA, mA) hA_mem, hall_top q hq]
    have hminB : IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
        (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) (ρB, mB) := by
      intro q hq
      change continuousNetworkAction tail head ρB mB ≤ continuousNetworkAction tail head q.1 q.2
      rw [hall_top (ρB, mB) hB_mem, hall_top q hq]
    have hne : ((ρA, mA) : (ℝ → Fin 4 → ℝ) × (ℝ → Fin 3 → ℝ)) ≠ (ρB, mB) := by
      intro heq
      have h02 := congrArg (fun p : (ℝ → Fin 4 → ℝ) × (ℝ → Fin 3 → ℝ) ↦ p.2 0 2) heq
      norm_num [mA, mB] at h02
    exact ⟨(ρA, mA), (ρB, mB), hA_mem, hB_mem, hminA, hminB, hne⟩

end InfiniteActionCounterexample

end Optimization
