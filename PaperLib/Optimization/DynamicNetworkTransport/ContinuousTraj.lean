module

public import PaperLib.Optimization.DynamicNetworkTransport.KineticAction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Network Kinetic Action and Continuity Trajectories

Continuous-time Benamou--Brenier network kinetic energy, integral continuity trajectories, and
convex capacity-constrained flow sets on finite directed graphs:

1. **Instantaneous kinetic energy and action**: `Optimization.networkKineticEnergy`,
   `Optimization.continuousNetworkAction`, `Optimization.multiCommodityNetworkAction`, joint
   convexity, midpoint proportionality characterization
   (`Optimization.networkKineticEnergy_midpoint_eq_iff`), and lower semicontinuity
   (`Optimization.lowerSemicontinuous_networkKineticEnergy`).
2. **Continuous-time continuity equation on graphs**: `Optimization.IsContinuousNetworkTraj`,
   endpoint and continuity properties, almost-everywhere differentiability
   (`Optimization.IsContinuousNetworkTraj.ae_hasDerivAt`), classical Fundamental Theorem of Calculus
   bridges (`Optimization.IsContinuousNetworkTraj.of_hasDerivAt`,
   `Optimization.IsContinuousNetworkTraj.of_continuousOn_hasDerivAt`), mass conservation
   (`Optimization.IsContinuousNetworkTraj.sum_eq`), and linearity closure.
3. **Admissible capacity-constrained continuous flows**:
   `Optimization.AdmissibleContinuousMultiFlows`, `Optimization.AdmissibleContinuousFlows`,
   single-commodity equivalence (`Optimization.mem_admissibleContinuousFlows_iff_multi`), and
   convexity under concave capacities.

## Main declarations

- `Optimization.networkKineticEnergy`, `Optimization.networkKineticEnergy_def`,
  `Optimization.networkKineticEnergy_zero_right`,
  `Optimization.networkKineticEnergy_convex_comb_le`,
  `Optimization.networkKineticEnergy_midpoint_eq_iff`,
  `Optimization.lowerSemicontinuous_networkKineticEnergy`.
- `Optimization.continuousNetworkAction`, `Optimization.continuousNetworkAction_def`,
  `Optimization.continuousNetworkAction_zero_right`,
  `Optimization.continuousNetworkAction_congr_ae`,
  `Optimization.continuousNetworkAction_convex_comb_le`.
- `Optimization.multiCommodityNetworkAction`, `Optimization.multiCommodityNetworkAction_def`,
  `Optimization.multiCommodityNetworkAction_zero_right`,
  `Optimization.multiCommodityNetworkAction_punit`,
  `Optimization.multiCommodityNetworkAction_congr_ae`,
  `Optimization.multiCommodityNetworkAction_convex_comb_le`.
- `Optimization.IsContinuousNetworkTraj`, `Optimization.isContinuousNetworkTraj_def`,
  `Optimization.isContinuousNetworkTraj_iff`, `Optimization.IsContinuousNetworkTraj.at_zero`,
  `Optimization.IsContinuousNetworkTraj.at_one`,
  `Optimization.intervalIntegrable_networkDivergence`,
  `Optimization.IsContinuousNetworkTraj.continuousOn`,
  `Optimization.IsContinuousNetworkTraj.aestronglyMeasurable`,
  `Optimization.IsContinuousNetworkTraj.ae_hasDerivAt`,
  `Optimization.IsContinuousNetworkTraj.of_hasDerivAt`,
  `Optimization.IsContinuousNetworkTraj.of_continuousOn_hasDerivAt`,
  `Optimization.IsContinuousNetworkTraj.sum_eq`,
  `Optimization.IsContinuousNetworkTraj.convex_comb`.
- `Optimization.AdmissibleContinuousMultiFlows`, `Optimization.AdmissibleContinuousFlows`,
  `Optimization.mem_admissibleContinuousFlows_iff_multi`,
  `Optimization.convex_admissibleContinuousMultiFlows`,
  `Optimization.convex_admissibleContinuousFlows`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval

namespace Optimization

/-! ### 1. Instantaneous Network Kinetic Energy and Action -/

section KineticEnergyAndAction

/-- Instantaneous network kinetic energy summing `ennKineticTerm` at both endpoints
`(tail e, head e)` of every directed edge `e : E`. -/
noncomputable def networkKineticEnergy {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : V → ℝ) (m : E → ℝ) : ℝ≥0∞ :=
  ∑ e : E, (ennKineticTerm (ρ (tail e)) (m e) + ennKineticTerm (ρ (head e)) (m e))

/-- Definitional unfolding of `Optimization.networkKineticEnergy`. -/
theorem networkKineticEnergy_def {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : V → ℝ) (m : E → ℝ) :
    networkKineticEnergy tail head ρ m =
      ∑ e : E, (ennKineticTerm (ρ (tail e)) (m e) + ennKineticTerm (ρ (head e)) (m e)) := rfl

/-- Evaluation of `Optimization.networkKineticEnergy` at zero momentum flux `m = 0`. -/
@[simp, grind =]
theorem networkKineticEnergy_zero_right {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : V → ℝ) :
    networkKineticEnergy tail head ρ 0 = 0 := by
  simp [networkKineticEnergy]

/-- Joint convexity of `Optimization.networkKineticEnergy` on `ℝ^V_{≥ 0} × ℝ^E`. -/
theorem networkKineticEnergy_convex_comb_le {V E : Type*} [Fintype E]
    (tail head : E → V) {ρ₁ ρ₂ : V → ℝ} (hρ₁ : ∀ v, 0 ≤ ρ₁ v) (hρ₂ : ∀ v, 0 ≤ ρ₂ v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m₁ m₂ : E → ℝ) :
    networkKineticEnergy tail head (a • ρ₁ + b • ρ₂) (a • m₁ + b • m₂) ≤
      ENNReal.ofReal a * networkKineticEnergy tail head ρ₁ m₁ +
        ENNReal.ofReal b * networkKineticEnergy tail head ρ₂ m₂ := by
  simp only [networkKineticEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have ht := ennKineticTerm_convex_comb_le (hρ₁ (tail e)) (hρ₂ (tail e)) ha hb hab (m₁ e) (m₂ e)
  have hh := ennKineticTerm_convex_comb_le (hρ₁ (head e)) (hρ₂ (head e)) ha hb hab (m₁ e) (m₂ e)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (add_le_add ht hh).trans_eq (by ring)

private lemma eq_of_le_of_sum_ge_ennreal' {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ≥0∞} (hle : ∀ x ∈ s, f x ≤ g x)
    (hge : ∑ x ∈ s, g x ≤ ∑ x ∈ s, f x) (htop : ∑ x ∈ s, f x ≠ ⊤)
    {x : ι} (hx : x ∈ s) : f x = g x := by
  classical
  refine le_antisymm (hle x hx) ?_
  have h1 : f x + ∑ y ∈ s.erase x, f y = ∑ y ∈ s, f y := Finset.add_sum_erase s f hx
  have h2 : g x + ∑ y ∈ s.erase x, g y = ∑ y ∈ s, g y := Finset.add_sum_erase s g hx
  have h3 : ∑ y ∈ s.erase x, f y ≤ ∑ y ∈ s.erase x, g y :=
    Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)
  have h4 : g x + ∑ y ∈ s.erase x, f y ≤ f x + ∑ y ∈ s.erase x, f y :=
    (add_le_add_right h3 (g x)).trans (h2 ▸ hge.trans_eq h1.symm)
  have hne : ∑ y ∈ s.erase x, f y ≠ ⊤ :=
    (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.erase_subset x s))
      (lt_top_iff_ne_top.mpr htop)).ne
  exact (ENNReal.add_le_add_iff_right hne).mp h4

private lemma eq_of_le_of_add_ge_ennreal {a₁ a₂ b₁ b₂ : ℝ≥0∞}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (hge : b₁ + b₂ ≤ a₁ + a₂) (htop : a₁ + a₂ ≠ ⊤) :
    a₁ = b₁ ∧ a₂ = b₂ := by
  have ha₁ : a₁ ≠ ⊤ := fun h ↦ htop (by simp [h])
  have ha₂ : a₂ ≠ ⊤ := fun h ↦ htop (by simp [h])
  exact ⟨le_antisymm h1
      ((ENNReal.add_le_add_iff_right ha₂).mp ((add_le_add_right h2 b₁).trans hge)),
    le_antisymm h2 ((ENNReal.add_le_add_iff_left ha₁).mp ((add_le_add_left h1 b₂).trans hge))⟩

private lemma half_eq_div_two_ennreal (a b : ℝ≥0∞) :
    ENNReal.ofReal (1 / 2) * a + ENNReal.ofReal (1 / 2) * b = (a + b) / 2 := by
  have hhalf : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [← mul_add, mul_comm, hhalf, div_eq_mul_inv]

/-- Midpoint equality characterization for `Optimization.networkKineticEnergy`: at finite-energy
configurations `(ρ₁, m₁)` and `(ρ₂, m₂)`, midpoint equality holds if and only if cross-product
proportionality `m₁ e * ρ₂ v = m₂ e * ρ₁ v` holds at both endpoints of every edge `e`. -/
theorem networkKineticEnergy_midpoint_eq_iff {V E : Type*} [Fintype E]
    (tail head : E → V) {ρ₁ ρ₂ : V → ℝ} (hρ₁ : ∀ v, 0 ≤ ρ₁ v) (hρ₂ : ∀ v, 0 ≤ ρ₂ v)
    {m₁ m₂ : E → ℝ} (hf₁ : networkKineticEnergy tail head ρ₁ m₁ < ⊤)
    (hf₂ : networkKineticEnergy tail head ρ₂ m₂ < ⊤) :
    networkKineticEnergy tail head ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂)
        ((1 / 2 : ℝ) • m₁ + (1 / 2 : ℝ) • m₂) =
      (networkKineticEnergy tail head ρ₁ m₁ + networkKineticEnergy tail head ρ₂ m₂) / 2 ↔
      ∀ e : E, m₁ e * ρ₂ (tail e) = m₂ e * ρ₁ (tail e) ∧
        m₁ e * ρ₂ (head e) = m₂ e * ρ₁ (head e) := by
  have hconv_end (v : V) (e : E) :
      ennKineticTerm ((ρ₁ v + ρ₂ v) / 2) ((m₁ e + m₂ e) / 2) ≤
        (ennKineticTerm (ρ₁ v) (m₁ e) + ennKineticTerm (ρ₂ v) (m₂ e)) / 2 := by
    have hcv := ennKineticTerm_convex_comb_le (hρ₁ v) (hρ₂ v)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (m₁ e) (m₂ e)
    simpa only [show (1 / 2 : ℝ) * ρ₁ v + (1 / 2 : ℝ) * ρ₂ v = (ρ₁ v + ρ₂ v) / 2 from by ring,
      show (1 / 2 : ℝ) * m₁ e + (1 / 2 : ℝ) * m₂ e = (m₁ e + m₂ e) / 2 from by ring,
      half_eq_div_two_ennreal] using hcv
  let lhs : E → ℝ≥0∞ := fun e ↦
    ennKineticTerm ((ρ₁ (tail e) + ρ₂ (tail e)) / 2) ((m₁ e + m₂ e) / 2) +
      ennKineticTerm ((ρ₁ (head e) + ρ₂ (head e)) / 2) ((m₁ e + m₂ e) / 2)
  let rhs : E → ℝ≥0∞ := fun e ↦
    (ennKineticTerm (ρ₁ (tail e)) (m₁ e) + ennKineticTerm (ρ₂ (tail e)) (m₂ e)) / 2 +
      (ennKineticTerm (ρ₁ (head e)) (m₁ e) + ennKineticTerm (ρ₂ (head e)) (m₂ e)) / 2
  have hle : ∀ e : E, lhs e ≤ rhs e := fun e ↦
    add_le_add (hconv_end (tail e) e) (hconv_end (head e) e)
  have hlhs_eq : networkKineticEnergy tail head ((1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂)
      ((1 / 2 : ℝ) • m₁ + (1 / 2 : ℝ) • m₂) = ∑ e : E, lhs e :=
    Finset.sum_congr rfl fun e _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lhs]; ring_nf
  have hrhs_eq : (networkKineticEnergy tail head ρ₁ m₁ + networkKineticEnergy tail head ρ₂ m₂) / 2 =
      ∑ e : E, rhs e := by
    simp only [networkKineticEnergy, rhs]
    rw [← Finset.sum_add_distrib, ENNReal.sum_div]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [← ENNReal.add_div]; congr 1; ring
  rw [hlhs_eq, hrhs_eq]
  have hrhs_ne : (∑ e : E, rhs e) ≠ ⊤ :=
    hrhs_eq ▸ (ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨hf₁, hf₂⟩).ne (by norm_num)).ne
  have hlhs_ne : (∑ e : E, lhs e) ≠ ⊤ :=
    (lt_of_le_of_lt (Finset.sum_le_sum fun e _ ↦ hle e) (lt_top_iff_ne_top.mpr hrhs_ne)).ne
  have hterm_fin : ∀ e : E,
      ennKineticTerm (ρ₁ (tail e)) (m₁ e) < ⊤ ∧ ennKineticTerm (ρ₂ (tail e)) (m₂ e) < ⊤ ∧
      ennKineticTerm (ρ₁ (head e)) (m₁ e) < ⊤ ∧
      ennKineticTerm (ρ₂ (head e)) (m₂ e) < ⊤ := fun e ↦ by
    have h1 := ENNReal.add_lt_top.mp
      (lt_of_le_of_lt (Finset.single_le_sum
        (f := fun e' ↦ ennKineticTerm (ρ₁ (tail e')) (m₁ e') +
          ennKineticTerm (ρ₁ (head e')) (m₁ e'))
        (fun _ _ ↦ bot_le) (Finset.mem_univ e)) hf₁)
    have h2 := ENNReal.add_lt_top.mp
      (lt_of_le_of_lt (Finset.single_le_sum
        (f := fun e' ↦ ennKineticTerm (ρ₂ (tail e')) (m₂ e') +
          ennKineticTerm (ρ₂ (head e')) (m₂ e'))
        (fun _ _ ↦ bot_le) (Finset.mem_univ e)) hf₂)
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  constructor
  · intro heq e
    have hpe := eq_of_le_of_sum_ge_ennreal' Finset.univ (fun e' _ ↦ hle e') heq.ge hlhs_ne
      (Finset.mem_univ e)
    have hlhs_e : lhs e ≠ ⊤ := hpe ▸ (lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ e))
      (lt_top_iff_ne_top.mpr hrhs_ne)).ne
    obtain ⟨ht_eq, hh_eq⟩ := eq_of_le_of_add_ge_ennreal
      (hconv_end (tail e) e) (hconv_end (head e) e) hpe.ge hlhs_e
    obtain ⟨f1t, f2t, f1h, f2h⟩ := hterm_fin e
    exact ⟨(ennKineticTerm_midpoint_eq_iff (hρ₁ (tail e)) (hρ₂ (tail e)) f1t f2t).mp ht_eq,
      (ennKineticTerm_midpoint_eq_iff (hρ₁ (head e)) (hρ₂ (head e)) f1h f2h).mp hh_eq⟩
  · intro hprop
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨f1t, f2t, f1h, f2h⟩ := hterm_fin e
    dsimp [lhs, rhs]
    rw [(ennKineticTerm_midpoint_eq_iff (hρ₁ (tail e)) (hρ₂ (tail e)) f1t f2t).mpr (hprop e).1,
      (ennKineticTerm_midpoint_eq_iff (hρ₁ (head e)) (hρ₂ (head e)) f1h f2h).mpr (hprop e).2]

/-- Lower semicontinuity of `Optimization.networkKineticEnergy` on `(V → ℝ) × (E → ℝ)`. -/
theorem lowerSemicontinuous_networkKineticEnergy {V E : Type*} [Fintype E]
    (tail head : E → V) :
    LowerSemicontinuous (fun p : (V → ℝ) × (E → ℝ) ↦
      networkKineticEnergy tail head p.1 p.2) := by
  refine lowerSemicontinuous_sum fun e _ ↦ LowerSemicontinuous.add ?_ ?_
  · have hc : Continuous (fun p : (V → ℝ) × (E → ℝ) ↦ (p.1 (tail e), p.2 e)) :=
      ((continuous_apply (tail e)).comp continuous_fst).prodMk
        ((continuous_apply e).comp continuous_snd)
    exact lowerSemicontinuous_ennKineticTerm.comp hc
  · have hc : Continuous (fun p : (V → ℝ) × (E → ℝ) ↦ (p.1 (head e), p.2 e)) :=
      ((continuous_apply (head e)).comp continuous_fst).prodMk
        ((continuous_apply e).comp continuous_snd)
    exact lowerSemicontinuous_ennKineticTerm.comp hc

private lemma aemeasurable_networkKineticEnergy {V E : Type*} [Finite V] [Fintype E]
    (tail head : E → V) {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ} {μ : Measure ℝ}
    (hρ : AEStronglyMeasurable ρ μ) (hm : AEStronglyMeasurable m μ) :
    AEMeasurable (fun t ↦ networkKineticEnergy tail head (ρ t) (m t)) μ := by
  have : Fintype V := Fintype.ofFinite V
  exact (lowerSemicontinuous_networkKineticEnergy tail head).measurable.comp_aemeasurable
    (hρ.prodMk hm).aemeasurable

/-- Continuous-time Benamou--Brenier kinetic action over `[0, 1]` on a finite directed graph. -/
noncomputable def continuousNetworkAction {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc (0 : ℝ) 1, networkKineticEnergy tail head (ρ t) (m t)

/-- Definitional unfolding of `Optimization.continuousNetworkAction`. -/
theorem continuousNetworkAction_def {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    continuousNetworkAction tail head ρ m =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, networkKineticEnergy tail head (ρ t) (m t) := rfl

/-- Evaluation of `Optimization.continuousNetworkAction` at zero momentum flux `m = 0`. -/
@[simp, grind =]
theorem continuousNetworkAction_zero_right {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : ℝ → V → ℝ) :
    continuousNetworkAction tail head ρ 0 = 0 := by
  simp [continuousNetworkAction]

/-- Almost-everywhere congruence of `Optimization.continuousNetworkAction` on `Set.Ioc 0 1`. -/
theorem continuousNetworkAction_congr_ae {V E : Type*} [Fintype E]
    (tail head : E → V) {ρ₁ ρ₂ : ℝ → V → ℝ} {m₁ m₂ : ℝ → E → ℝ}
    (hρ : ρ₁ =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] ρ₂)
    (hm : m₁ =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] m₂) :
    continuousNetworkAction tail head ρ₁ m₁ = continuousNetworkAction tail head ρ₂ m₂ := by
  refine lintegral_congr_ae ?_
  filter_upwards [hρ, hm] with t hρ_t hm_t
  rw [hρ_t, hm_t]

/-- Joint convexity of `Optimization.continuousNetworkAction` on nonnegative density
trajectories. -/
theorem continuousNetworkAction_convex_comb_le {V E : Type*} [Finite V] [Fintype E]
    (tail head : E → V) (ρ₁ ρ₂ : ℝ → V → ℝ) (m₁ m₂ : ℝ → E → ℝ)
    (hρ₁_meas : AEStronglyMeasurable ρ₁ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hm₁_meas : AEStronglyMeasurable m₁ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hρ₁ : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρ₁ t v)
    (hρ₂ : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρ₂ t v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    continuousNetworkAction tail head (a • ρ₁ + b • ρ₂) (a • m₁ + b • m₂) ≤
      ENNReal.ofReal a * continuousNetworkAction tail head ρ₁ m₁ +
        ENNReal.ofReal b * continuousNetworkAction tail head ρ₂ m₂ := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hf₁ : AEMeasurable (fun t ↦ ENNReal.ofReal a *
      networkKineticEnergy tail head (ρ₁ t) (m₁ t)) μ :=
    (aemeasurable_networkKineticEnergy tail head hρ₁_meas hm₁_meas).const_mul _
  calc
    continuousNetworkAction tail head (a • ρ₁ + b • ρ₂) (a • m₁ + b • m₂)
        ≤ ∫⁻ t, (ENNReal.ofReal a * networkKineticEnergy tail head (ρ₁ t) (m₁ t) +
            ENNReal.ofReal b * networkKineticEnergy tail head (ρ₂ t) (m₂ t)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hρ₁, hρ₂] with t h1 h2
          exact networkKineticEnergy_convex_comb_le tail head h1 h2 ha hb hab (m₁ t) (m₂ t)
    _ = ENNReal.ofReal a * continuousNetworkAction tail head ρ₁ m₁ +
          ENNReal.ofReal b * continuousNetworkAction tail head ρ₂ m₂ := by
        rw [lintegral_add_left' hf₁ _, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

/-- Weighted multi-commodity continuous-time kinetic action on a finite directed graph. -/
noncomputable def multiCommodityNetworkAction {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) : ℝ≥0∞ :=
  ∑ c : C, ENNReal.ofReal (w c) * continuousNetworkAction tail head (ρ c) (m c)

/-- Definitional unfolding of `Optimization.multiCommodityNetworkAction`. -/
theorem multiCommodityNetworkAction_def {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) (ρ : C → ℝ → V → ℝ) (m : C → ℝ → E → ℝ) :
    multiCommodityNetworkAction tail head w ρ m =
      ∑ c : C, ENNReal.ofReal (w c) * continuousNetworkAction tail head (ρ c) (m c) := rfl

/-- Evaluation of `Optimization.multiCommodityNetworkAction` at zero momentum flux `m = 0`. -/
@[simp, grind =]
theorem multiCommodityNetworkAction_zero_right {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) (ρ : C → ℝ → V → ℝ) :
    multiCommodityNetworkAction tail head w ρ 0 = 0 := by
  simp [multiCommodityNetworkAction]

/-- Specialization of `Optimization.multiCommodityNetworkAction` to a single `PUnit` commodity
with unit weight `1`. -/
theorem multiCommodityNetworkAction_punit {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    multiCommodityNetworkAction tail head (fun _ : PUnit ↦ (1 : ℝ)) (fun _ ↦ ρ) (fun _ ↦ m) =
      continuousNetworkAction tail head ρ m := by
  simp [multiCommodityNetworkAction]

/-- Almost-everywhere congruence of `Optimization.multiCommodityNetworkAction` on `Set.Ioc 0 1`. -/
theorem multiCommodityNetworkAction_congr_ae {C V E : Type*} [Fintype C] [Fintype E]
    (tail head : E → V) (w : C → ℝ) {ρ₁ ρ₂ : C → ℝ → V → ℝ} {m₁ m₂ : C → ℝ → E → ℝ}
    (hρ : ∀ c, ρ₁ c =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] ρ₂ c)
    (hm : ∀ c, m₁ c =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] m₂ c) :
    multiCommodityNetworkAction tail head w ρ₁ m₁ =
      multiCommodityNetworkAction tail head w ρ₂ m₂ :=
  Finset.sum_congr rfl fun c _ ↦ by rw [continuousNetworkAction_congr_ae tail head (hρ c) (hm c)]

/-- Joint convexity of `Optimization.multiCommodityNetworkAction`. -/
theorem multiCommodityNetworkAction_convex_comb_le {C V E : Type*} [Fintype C] [Finite V]
    [Fintype E] (tail head : E → V) (w : C → ℝ)
    (ρ₁ ρ₂ : C → ℝ → V → ℝ) (m₁ m₂ : C → ℝ → E → ℝ)
    (hρ₁_meas : ∀ c, AEStronglyMeasurable (ρ₁ c) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hm₁_meas : ∀ c, AEStronglyMeasurable (m₁ c) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hρ₁ : ∀ c, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρ₁ c t v)
    (hρ₂ : ∀ c, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρ₂ c t v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    multiCommodityNetworkAction tail head w (a • ρ₁ + b • ρ₂) (a • m₁ + b • m₂) ≤
      ENNReal.ofReal a * multiCommodityNetworkAction tail head w ρ₁ m₁ +
        ENNReal.ofReal b * multiCommodityNetworkAction tail head w ρ₂ m₂ := by
  simp only [multiCommodityNetworkAction, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hc := continuousNetworkAction_convex_comb_le tail head (ρ₁ c) (ρ₂ c) (m₁ c) (m₂ c)
    (hρ₁_meas c) (hm₁_meas c) (hρ₁ c) (hρ₂ c) ha hb hab
  exact (mul_le_mul_of_nonneg_left hc bot_le).trans_eq (by ring)

end KineticEnergyAndAction

/-! ### 2. Continuous-Time Continuity Equation on Graphs -/

section ContinuityEquation

/-- Integral continuity equation `ρ(t) = ρ₀ + ∫_0^t ∇·m(s) ds` on `[0, 1]` with terminal
condition `ρ(1) = ρ₁` on a finite directed graph. -/
def IsContinuousNetworkTraj {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (ρ₀ ρ₁ : V → ℝ) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  AEStronglyMeasurable m (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
    IntervalIntegrable m volume 0 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V,
      ρ t v = ρ₀ v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (m s) v) ∧
    ρ 1 = ρ₁

/-- Definitional unfolding of `Optimization.IsContinuousNetworkTraj`. -/
theorem isContinuousNetworkTraj_def {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (ρ₀ ρ₁ : V → ℝ) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m =
      (AEStronglyMeasurable m (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
        IntervalIntegrable m volume 0 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V,
          ρ t v = ρ₀ v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (m s) v) ∧
        ρ 1 = ρ₁) := rfl

/-- Characterization of `Optimization.IsContinuousNetworkTraj`. -/
@[simp, grind =]
theorem isContinuousNetworkTraj_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (ρ₀ ρ₁ : V → ℝ) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ↔
      AEStronglyMeasurable m (volume.restrict (Set.Ioc (0 : ℝ) 1)) ∧
        IntervalIntegrable m volume 0 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V,
          ρ t v = ρ₀ v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (m s) v) ∧
        ρ 1 = ρ₁ := Iff.rfl

/-- Initial-time identity `ρ 0 = ρ₀` for `Optimization.IsContinuousNetworkTraj`. -/
theorem IsContinuousNetworkTraj.at_zero {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m) : ρ 0 = ρ₀ := by
  ext v; simpa using htraj.2.2.1 0 (left_mem_Icc.mpr zero_le_one) v

/-- Terminal-time identity `ρ 1 = ρ₁` for `Optimization.IsContinuousNetworkTraj`. -/
theorem IsContinuousNetworkTraj.at_one {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m) : ρ 1 = ρ₁ :=
  htraj.2.2.2

private lemma intervalIntegrable_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Interval integrability of vertex-wise network divergence along an interval-integrable edge
flux trajectory. -/
theorem intervalIntegrable_networkDivergence {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) {m : ℝ → E → ℝ} {a b : ℝ} (hm : IntervalIntegrable m volume a b) (v : V) :
    IntervalIntegrable (fun s ↦ networkDivergence tail head (m s) v) volume a b := by
  simp only [networkDivergence_apply]
  have hcoord : ∀ e : E, IntervalIntegrable (fun s ↦ m s e) volume a b := fun e ↦
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp hm.1,
     (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp hm.2⟩
  refine IntervalIntegrable.sub ?_ ?_
  · exact intervalIntegrable_finset_sum_apply _ _ fun e _ ↦ hcoord e
  · exact intervalIntegrable_finset_sum_apply _ _ fun e _ ↦ hcoord e

/-- Continuity of each vertex density `t ↦ ρ t v` on `Set.Icc 0 1` along a continuous network
trajectory. -/
theorem IsContinuousNetworkTraj.continuousOn {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m) :
    ∀ v : V, ContinuousOn (fun t ↦ ρ t v) (Set.Icc (0 : ℝ) 1) := by
  intro v
  have hint : IntervalIntegrable (fun s ↦ networkDivergence tail head (m s) v) volume 0 1 :=
    intervalIntegrable_networkDivergence tail head htraj.2.1 v
  have hprim : ContinuousOn
      (fun t ↦ ρ₀ v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (m s) v)
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.add
      (Set.uIcc_of_le (zero_le_one' ℝ) ▸
        intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc)
  exact hprim.congr fun t ht ↦ htraj.2.2.1 t ht v

/-- Measurability of `ρ` on `Set.Ioc 0 1` along a continuous network trajectory when `V` is
finite. -/
theorem IsContinuousNetworkTraj.aestronglyMeasurable {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m) :
    AEStronglyMeasurable ρ (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have : Countable V := Finite.to_countable
  exact (aemeasurable_pi_iff.mpr fun v ↦
    ((htraj.continuousOn v).mono Ioc_subset_Icc_self).aemeasurable
      measurableSet_Ioc).aestronglyMeasurable

/-- Almost-everywhere differentiability `HasDerivAt (fun s ↦ ρ s v) ((∇·m(t))_v) t` on
`Set.Ioc 0 1` along a continuous network trajectory. -/
theorem IsContinuousNetworkTraj.ae_hasDerivAt {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m) :
    ∀ v : V, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      HasDerivAt (fun s ↦ ρ s v) (networkDivergence tail head (m t) v) t := by
  intro v
  have hint := intervalIntegrable_networkDivergence tail head htraj.2.1 v
  have hs_ae : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := Ioo_ae_eq_Ioc
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.restrict_congr_set hs_ae ▸ ae_restrict_mem measurableSet_Ioo
  have hae_ldt : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, networkDivergence tail head (m u) v)
        (networkDivergence tail head (m t) v) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht hmem
    exact ht (Set.uIcc_of_le (zero_le_one' ℝ) ▸ Ioc_subset_Icc_self hmem) 0
      (Set.uIcc_of_le (zero_le_one' ℝ) ▸ left_mem_Icc.mpr (zero_le_one' ℝ))
  filter_upwards [hae_Ioo, hae_ldt] with t ht_Ioo ht_int
  have hcongr : (fun s ↦ ρ s v) =ᶠ[𝓝 t]
      fun s ↦ ρ₀ v + ∫ u in (0 : ℝ)..s, networkDivergence tail head (m u) v :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_Ioo) fun s hs ↦
      htraj.2.2.1 s (Ioo_subset_Icc_self hs) v
  exact ((hasDerivAt_const t (ρ₀ v)).add ht_int |>.congr_of_eventuallyEq hcongr).congr_deriv
    (zero_add _)

/-- Bridge from classical everywhere-differentiable trajectories on `Set.Icc 0 1` to
`Optimization.IsContinuousNetworkTraj` via the Fundamental Theorem of Calculus. -/
theorem IsContinuousNetworkTraj.of_hasDerivAt {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (h0 : ρ 0 = ρ₀) (h1 : ρ 1 = ρ₁)
    (hderiv : ∀ v : V, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ρ s v) (networkDivergence tail head (m t) v) t)
    (hm_int : IntervalIntegrable m volume 0 1) :
    IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m := by
  refine ⟨Set.uIoc_of_le (zero_le_one' ℝ) ▸ hm_int.1.1, hm_int, fun t ht v ↦ ?_, h1⟩
  have hsub : [[(0 : ℝ), t]] ⊆ [[(0 : ℝ), 1]] :=
    Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv v s (Set.uIcc_of_le (zero_le_one' ℝ) ▸ (hsub hs)))
    ((intervalIntegrable_networkDivergence tail head hm_int v).mono_set hsub)
  rw [hftc, h0]; ring

/-- Bridge from `ContinuousOn` fluxes and classical `HasDerivAt` trajectories on `Set.Icc 0 1`
to `Optimization.IsContinuousNetworkTraj`. -/
theorem IsContinuousNetworkTraj.of_continuousOn_hasDerivAt {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (h0 : ρ 0 = ρ₀) (h1 : ρ 1 = ρ₁)
    (hm_cont : ContinuousOn m (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ v : V, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ρ s v) (networkDivergence tail head (m t) v) t) :
    IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m := by
  have : Fintype V := Fintype.ofFinite V
  exact IsContinuousNetworkTraj.of_hasDerivAt h0 h1 hderiv
    (hm_cont.intervalIntegrable_of_Icc (zero_le_one' ℝ))

/-- Global mass conservation along any continuous network trajectory:
`∑ v, ρ t v = ∑ v, ρ₀ v` for all `t ∈ Set.Icc 0 1`. -/
theorem IsContinuousNetworkTraj.sum_eq {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v : V, ρ t v = ∑ v : V, ρ₀ v := by
  have hdiv_int : ∀ v : V, IntervalIntegrable
      (fun s ↦ networkDivergence tail head (m s) v) volume 0 t :=
    fun v ↦ (intervalIntegrable_networkDivergence tail head htraj.2.1 v).mono_set
      (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))
  have hzero : ∀ s, ∑ v : V, networkDivergence tail head (m s) v = 0 :=
    fun s ↦ sum_networkDivergence_eq_zero tail head (m s)
  calc
    ∑ v : V, ρ t v = ∑ v : V, (ρ₀ v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (m s) v) :=
        Finset.sum_congr rfl fun v _ ↦ htraj.2.2.1 t ht v
    _ = (∑ v : V, ρ₀ v) + ∫ s in (0 : ℝ)..t, ∑ v : V, networkDivergence tail head (m s) v := by
        rw [Finset.sum_add_distrib, intervalIntegral.integral_finsetSum fun v _ ↦ hdiv_int v]
    _ = ∑ v : V, ρ₀ v := by simp_rw [hzero]; simp

/-- Linearity and convexity closure of `Optimization.IsContinuousNetworkTraj`. -/
theorem IsContinuousNetworkTraj.convex_comb {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀₁ ρ₀₂ ρ₁₁ ρ₁₂ : V → ℝ} {ρ₁ ρ₂ : ℝ → V → ℝ} {m₁ m₂ : ℝ → E → ℝ}
    (htraj₁ : IsContinuousNetworkTraj tail head ρ₀₁ ρ₁₁ ρ₁ m₁)
    (htraj₂ : IsContinuousNetworkTraj tail head ρ₀₂ ρ₁₂ ρ₂ m₂) (a b : ℝ) :
    IsContinuousNetworkTraj tail head (a • ρ₀₁ + b • ρ₀₂) (a • ρ₁₁ + b • ρ₁₂)
      (a • ρ₁ + b • ρ₂) (a • m₁ + b • m₂) := by
  refine ⟨(htraj₁.1.const_smul a).add (htraj₂.1.const_smul b),
    (htraj₁.2.1.smul a).add (htraj₂.2.1.smul b), fun t ht v ↦ ?_, ?_⟩
  · have hi₁ := (intervalIntegrable_networkDivergence tail head htraj₁.2.1 v).mono_set
      (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))
    have hi₂ := (intervalIntegrable_networkDivergence tail head htraj₂.2.1 v).mono_set
      (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))
    have hlin : (fun s ↦ networkDivergence tail head ((a • m₁ + b • m₂) s) v) =
        fun s ↦ a * networkDivergence tail head (m₁ s) v +
          b * networkDivergence tail head (m₂ s) v := by
      ext s; simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
    rw [hlin, intervalIntegral.integral_add (hi₁.const_mul a) (hi₂.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htraj₁.2.2.1 t ht v, htraj₂.2.2.1 t ht v]
    ring
  · ext v; simp [htraj₁.2.2.2, htraj₂.2.2.2]

end ContinuityEquation

/-! ### 3. Admissible Capacity-Constrained Continuous Flows -/

section AdmissibleFlows

/-- Admissible multi-commodity continuous-time dynamic flows on `(tail, head)` with time- and
midpoint-density-dependent edge capacities `Q t e r` and endpoint distributions `ρ₀, ρ₁`. -/
def AdmissibleContinuousMultiFlows {C V E : Type*} [Fintype C] [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (ρ₀ ρ₁ : C → V → ℝ) : Set ((C → ℝ → V → ℝ) × (C → ℝ → E → ℝ)) :=
  {p | (∀ c, IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (p.1 c) (p.2 c)) ∧
    (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ p.1 c t v) ∧
    (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ p.2 c t e) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      ∑ c : C, p.2 c t e ≤
        Q t e ((∑ c : C, p.1 c t (tail e) + ∑ c : C, p.1 c t (head e)) / 2))}

/-- Definitional unfolding of `Optimization.AdmissibleContinuousMultiFlows`. -/
theorem admissibleContinuousMultiFlows_def {C V E : Type*} [Fintype C] [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (ρ₀ ρ₁ : C → V → ℝ) :
    AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁ =
      {p | (∀ c, IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (p.1 c) (p.2 c)) ∧
        (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ p.1 c t v) ∧
        (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ p.2 c t e) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          ∑ c : C, p.2 c t e ≤
            Q t e ((∑ c : C, p.1 c t (tail e) + ∑ c : C, p.1 c t (head e)) / 2))} := rfl

/-- Membership characterization for `Optimization.AdmissibleContinuousMultiFlows`. -/
@[simp, grind =]
theorem mem_admissibleContinuousMultiFlows_iff {C V E : Type*} [Fintype C]
    [Fintype E] [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (ρ₀ ρ₁ : C → V → ℝ) (p : (C → ℝ → V → ℝ) × (C → ℝ → E → ℝ)) :
    p ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁ ↔
      (∀ c, IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (p.1 c) (p.2 c)) ∧
        (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ p.1 c t v) ∧
        (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ p.2 c t e) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          ∑ c : C, p.2 c t e ≤
            Q t e ((∑ c : C, p.1 c t (tail e) + ∑ c : C, p.1 c t (head e)) / 2)) :=
  Iff.rfl

/-- Single-commodity specialization of admissible continuous-time dynamic network flows. -/
def AdmissibleContinuousFlows {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (ρ₀ ρ₁ : V → ℝ) :
    Set ((ℝ → V → ℝ) × (ℝ → E → ℝ)) :=
  {p | IsContinuousNetworkTraj tail head ρ₀ ρ₁ p.1 p.2 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ p.1 t v) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ p.2 t e) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      p.2 t e ≤ Q t e ((p.1 t (tail e) + p.1 t (head e)) / 2))}

/-- Definitional unfolding of `Optimization.AdmissibleContinuousFlows`. -/
theorem admissibleContinuousFlows_def {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (ρ₀ ρ₁ : V → ℝ) :
    AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ =
      {p | IsContinuousNetworkTraj tail head ρ₀ ρ₁ p.1 p.2 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ p.1 t v) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ p.2 t e) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          p.2 t e ≤ Q t e ((p.1 t (tail e) + p.1 t (head e)) / 2))} := rfl

/-- Membership characterization for `Optimization.AdmissibleContinuousFlows`. -/
@[simp, grind =]
theorem mem_admissibleContinuousFlows_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (p : (ℝ → V → ℝ) × (ℝ → E → ℝ)) :
    p ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ ↔
      IsContinuousNetworkTraj tail head ρ₀ ρ₁ p.1 p.2 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ p.1 t v) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ p.2 t e) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
          p.2 t e ≤ Q t e ((p.1 t (tail e) + p.1 t (head e)) / 2)) :=
  Iff.rfl

/-- Exact equivalence between `Optimization.AdmissibleContinuousFlows` and the single-commodity
`PUnit` instance of `Optimization.AdmissibleContinuousMultiFlows`. -/
theorem mem_admissibleContinuousFlows_iff_multi {V E : Type*} [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (p : (ℝ → V → ℝ) × (ℝ → E → ℝ)) :
    p ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ ↔
      ((fun _ : PUnit ↦ p.1), (fun _ : PUnit ↦ p.2)) ∈
        AdmissibleContinuousMultiFlows tail head Q (fun _ : PUnit ↦ ρ₀) (fun _ : PUnit ↦ ρ₁) := by
  simp

/-- Convexity of `Optimization.AdmissibleContinuousMultiFlows` when `r ↦ Q t e r` is concave
on `[0, ∞)` for every `t ∈ Set.Icc 0 1` and `e : E`. -/
theorem convex_admissibleContinuousMultiFlows {C V E : Type*} [Fintype C] [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : C → V → ℝ) :
    Convex ℝ (AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁) := by
  rintro ⟨ρA, mA⟩ ⟨htrajA, hρA, hmA, hQA⟩ ⟨ρB, mB⟩ ⟨htrajB, hρB, hmB, hQB⟩ a b ha hb hab
  dsimp only at htrajA hρA hmA hQA htrajB hρB hmB hQB ⊢
  have hρ₀ : ∀ c, a • ρ₀ c + b • ρ₀ c = ρ₀ c := fun c ↦ by rw [← add_smul, hab, one_smul]
  have hρ₁ : ∀ c, a • ρ₁ c + b • ρ₁ c = ρ₁ c := fun c ↦ by rw [← add_smul, hab, one_smul]
  refine ⟨fun c ↦ ?_, fun c t ht v ↦ ?_, fun c t ht e ↦ ?_, fun t ht e ↦ ?_⟩
  · have hc := (htrajA c).convex_comb (htrajB c) a b
    rwa [hρ₀ c, hρ₁ c] at hc
  · exact add_nonneg (mul_nonneg ha (hρA c t ht v)) (mul_nonneg hb (hρB c t ht v))
  · exact add_nonneg (mul_nonneg ha (hmA c t ht e)) (mul_nonneg hb (hmB c t ht e))
  · let rA : ℝ := (∑ c : C, ρA c t (tail e) + ∑ c : C, ρA c t (head e)) / 2
    let rB : ℝ := (∑ c : C, ρB c t (tail e) + ∑ c : C, ρB c t (head e)) / 2
    have hrA_nn : rA ∈ Set.Ici (0 : ℝ) := div_nonneg (add_nonneg
      (Finset.sum_nonneg fun c _ ↦ hρA c t ht (tail e))
      (Finset.sum_nonneg fun c _ ↦ hρA c t ht (head e))) (by norm_num)
    have hrB_nn : rB ∈ Set.Ici (0 : ℝ) := div_nonneg (add_nonneg
      (Finset.sum_nonneg fun c _ ↦ hρB c t ht (tail e))
      (Finset.sum_nonneg fun c _ ↦ hρB c t ht (head e))) (by norm_num)
    have hr_comb : (∑ c : C, (a • ρA + b • ρB) c t (tail e) +
        ∑ c : C, (a • ρA + b • ρB) c t (head e)) / 2 = a • rA + b • rB := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, rA, rB]
      ring
    have hm_comb : ∑ c : C, (a • mA + b • mB) c t e =
        a * (∑ c : C, mA c t e) + b * (∑ c : C, mB c t e) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    change ∑ c : C, (a • mA + b • mB) c t e ≤
      Q t e ((∑ c : C, (a • ρA + b • ρB) c t (tail e) +
        ∑ c : C, (a • ρA + b • ρB) c t (head e)) / 2)
    rw [hr_comb, hm_comb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hQA t ht e) ha)
      (mul_le_mul_of_nonneg_left (hQB t ht e) hb)).trans
      ((hQ_conc t ht e).2 hrA_nn hrB_nn ha hb hab)

/-- Convexity of `Optimization.AdmissibleContinuousFlows` when `r ↦ Q t e r` is concave on
`[0, ∞)` for every `t ∈ Set.Icc 0 1` and `e : E`. -/
theorem convex_admissibleContinuousFlows {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : V → ℝ) :
    Convex ℝ (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) := by
  rintro ⟨ρA, mA⟩ hA ⟨ρB, mB⟩ hB a b ha hb hab
  rw [mem_admissibleContinuousFlows_iff_multi] at hA hB ⊢
  exact convex_admissibleContinuousMultiFlows tail head Q hQ_conc
    (fun _ : PUnit.{1} ↦ ρ₀) (fun _ : PUnit.{1} ↦ ρ₁) hA hB ha hb hab

end AdmissibleFlows

end Optimization
