module

public import PaperLib.Analysis.PDE.BlackScholesMild.Kernel
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Function.Floor

/-!
# Linear-Growth Banach Space, Mild Integral Operator, and Well-Posedness

Develops the weighted `L^∞` Banach space `LinearGrowthLInf T` on `(0, T) × (0, ∞)` with weight
`1 + S`, proves Carathéodory composition measurability, establishes well-definedness and
time-remaining iterated contraction bounds for the Black–Scholes mild integral operator, and
proves existence and pointwise uniqueness of the mild solution on `[0, T] × (0, ∞)`.

## Main definitions

* `PaperLib.BlackScholesMild.linearGrowthMeasure`, `PaperLib.BlackScholesMild.LinearGrowthLInf`,
  `PaperLib.BlackScholesMild.fromLinearGrowthLInf`, `PaperLib.BlackScholesMild.toLinearGrowthLInf`:
  weighted `L^∞` Banach space of linear-growth functions on `(0, T) × (0, ∞)`.
* `PaperLib.BlackScholesMild.blackScholesTerminalIntegral`,
  `PaperLib.BlackScholesMild.blackScholesSourceIntegral`,
  `PaperLib.BlackScholesMild.blackScholesMildRaw`, `PaperLib.BlackScholesMild.blackScholesMildOp`:
  terminal, nonlinear source, and mild integral operators.
* `PaperLib.BlackScholesMild.blackScholesMildFixedPoint`,
  `PaperLib.BlackScholesMild.blackScholesMildSolution`,
  `PaperLib.BlackScholesMild.IsBlackScholesMildSolution`:
  canonical mild solution and pointwise mild-solution predicate.

## Main results

* `memLp_top_div_one_add_of_linear_growth`, `ae_abs_fromLinearGrowthLInf_le_norm`,
  `norm_toLinearGrowthLInf_le`, `toLinearGrowthLInf_fromLinearGrowthLInf`,
  `fromLinearGrowthLInf_toLinearGrowthLInf_ae`:
  Banach space embedding and inverse identities.
* `aestronglyMeasurable_caratheodory`, `aestronglyMeasurable_comp_of_lip_on_linearGrowthDomain`:
  Carathéodory composition measurability.
* `memLp_blackScholesMildRaw`, `dist_iterate_blackScholesMildOp_le`,
  `contractingWith_iterate_blackScholesMildOp`, `lt_dist_iterate_of_ne_blackScholesMildOp`,
  `existsUnique_fixedPoint_blackScholesMildOp`:
  iterated contraction and Banach fixed-point theorem for the mild operator.
* `existsUnique_isBlackScholesMildSolution`,
  `existsUnique_isBlackScholesMildSolution_of_joint_lip`:
  existence and pointwise uniqueness of linear-growth mild solutions.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva,
  *Linear and Quasi-linear Equations of Parabolic Type*, AMS, 1968.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

public section

namespace PaperLib.BlackScholesMild

open MeasureTheory Real Set Filter
open scoped NNReal ENNReal Topology

/-! ### Section 1: Weighted `L^∞` Banach space -/

/-- Reference Lebesgue measure restricted to the parabolic domain `(0, T) × (0, ∞)`. -/
noncomputable def linearGrowthMeasure (T : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Set.Ioo 0 T ×ˢ Set.Ioi 0)

lemma linearGrowthMeasure_def :
    linearGrowthMeasure = fun T : ℝ ↦ volume.restrict (Set.Ioo 0 T ×ˢ Set.Ioi 0) := by rfl

@[simp, grind =] lemma linearGrowthMeasure_apply (T : ℝ) :
    linearGrowthMeasure T = volume.restrict (Set.Ioo 0 T ×ˢ Set.Ioi 0) := by rfl

lemma linearGrowthMeasure_eq_prod (T : ℝ) :
    linearGrowthMeasure T = (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.Ioi 0)) := by
  rw [linearGrowthMeasure_apply, Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]

lemma ae_mem_linearGrowthMeasure (T : ℝ) :
    ∀ᵐ p ∂linearGrowthMeasure T, p.1 ∈ Set.Ioo 0 T ∧ p.2 ∈ Set.Ioi 0 := by
  simpa only [linearGrowthMeasure_apply, Set.mem_prod] using
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)

lemma linearGrowthMeasure_restrict_Ioo_le {t T : ℝ} (ht : 0 ≤ t) :
    volume.restrict (Set.Ioo t T ×ˢ Set.Ioi 0) ≤ linearGrowthMeasure T := by
  rw [linearGrowthMeasure_apply]
  exact Measure.restrict_mono (Set.prod_mono_left (Set.Ioo_subset_Ioo_left ht)) le_rfl

/-- Weighted `L^∞` Banach space of functions `x(t, S)` with `(t, S) ↦ x(t, S) / (1 + S)` in
`L^∞((0, T) × (0, ∞))`. -/
abbrev LinearGrowthLInf (T : ℝ) : Type :=
  MeasureTheory.Lp ℝ ⊤ (linearGrowthMeasure T)

/-- Evaluates an element `w : LinearGrowthLInf T` back into the linear-growth space via
`(1 + S) * w(t, S)`. -/
noncomputable def fromLinearGrowthLInf (T : ℝ) (w : LinearGrowthLInf T) (t S : ℝ) : ℝ :=
  (1 + S) * (w : ℝ × ℝ → ℝ) (t, S)

lemma fromLinearGrowthLInf_def :
    fromLinearGrowthLInf = fun T (w : LinearGrowthLInf T) t S ↦ (1 + S) * (w : ℝ × ℝ → ℝ) (t, S) :=
  by rfl

@[simp, grind =] lemma fromLinearGrowthLInf_apply (T : ℝ) (w : LinearGrowthLInf T) (t S : ℝ) :
    fromLinearGrowthLInf T w t S = (1 + S) * (w : ℝ × ℝ → ℝ) (t, S) := by rfl

lemma stronglyMeasurable_fromLinearGrowthLInf (T : ℝ) (w : LinearGrowthLInf T) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T w p.1 p.2) := by
  simp_rw [fromLinearGrowthLInf_def]
  exact (measurable_const.add measurable_snd).stronglyMeasurable.mul (Lp.stronglyMeasurable w)

@[fun_prop] lemma aestronglyMeasurable_fromLinearGrowthLInf (T : ℝ) (w : LinearGrowthLInf T) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T w p.1 p.2)
      (linearGrowthMeasure T) :=
  (stronglyMeasurable_fromLinearGrowthLInf T w).aestronglyMeasurable

/-- Almost-everywhere weighted bound `|fromLinearGrowthLInf T w t S| ≤ ‖w‖ * (1 + S)` on
`(0, T) × (0, ∞)`. -/
lemma ae_abs_fromLinearGrowthLInf_le_norm (T : ℝ) (w : LinearGrowthLInf T) :
    ∀ᵐ p ∂linearGrowthMeasure T, |fromLinearGrowthLInf T w p.1 p.2| ≤ ‖w‖ * (1 + p.2) := by
  have h_ess : ∀ᵐ p ∂linearGrowthMeasure T,
      ‖(w : ℝ × ℝ → ℝ) p‖ₑ ≤ eLpNormEssSup (w : ℝ × ℝ → ℝ) (linearGrowthMeasure T) :=
    eNorm_ae_le_eLpNormEssSup _ _
  have h_norm : eLpNormEssSup (w : ℝ × ℝ → ℝ) (linearGrowthMeasure T) = ENNReal.ofReal ‖w‖ := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]
    exact (ENNReal.ofReal_toReal (by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]
      exact Lp.eLpNorm_ne_top w)).symm
  filter_upwards [ae_mem_linearGrowthMeasure T, h_ess] with p hp hp_ess
  rw [h_norm, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (norm_nonneg w)] at hp_ess
  have hS : 0 ≤ 1 + p.2 := by linarith [mem_Ioi.mp hp.2]
  rw [fromLinearGrowthLInf_apply, abs_mul, abs_of_nonneg hS]
  calc (1 + p.2) * |(w : ℝ × ℝ → ℝ) p| ≤ (1 + p.2) * ‖w‖ := mul_le_mul_of_nonneg_left hp_ess hS
    _ = ‖w‖ * (1 + p.2) := mul_comm _ _

/-- Almost-everywhere difference bound
`|fromLinearGrowthLInf T w₁ t S - fromLinearGrowthLInf T w₂ t S| ≤ dist w₁ w₂ * (1 + S)`. -/
lemma ae_abs_fromLinearGrowthLInf_sub_le_dist (T : ℝ) (w₁ w₂ : LinearGrowthLInf T) :
    ∀ᵐ p ∂linearGrowthMeasure T,
      |fromLinearGrowthLInf T w₁ p.1 p.2 - fromLinearGrowthLInf T w₂ p.1 p.2| ≤
        dist w₁ w₂ * (1 + p.2) := by
  have h_sub := Lp.coeFn_sub w₁ w₂
  filter_upwards [ae_abs_fromLinearGrowthLInf_le_norm T (w₁ - w₂), h_sub] with p hp h_sub_p
  rw [dist_eq_norm]
  calc |fromLinearGrowthLInf T w₁ p.1 p.2 - fromLinearGrowthLInf T w₂ p.1 p.2|
      = |(1 + p.2) * ((w₁ : ℝ × ℝ → ℝ) p - (w₂ : ℝ × ℝ → ℝ) p)| := by
        simp only [fromLinearGrowthLInf_apply]; ring_nf
    _ = |fromLinearGrowthLInf T (w₁ - w₂) p.1 p.2| := by
        simp only [fromLinearGrowthLInf_apply, Pi.sub_apply] at h_sub_p ⊢
        rw [h_sub_p]
    _ ≤ ‖w₁ - w₂‖ * (1 + p.2) := hp

/-- Embeds a measurable function with linear growth into `LinearGrowthLInf T`. -/
noncomputable def toLinearGrowthLInf (T : ℝ) (x : ℝ → ℝ → ℝ)
    (hx : MemLp (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T)) :
    LinearGrowthLInf T :=
  hx.toLp _

lemma toLinearGrowthLInf_def :
    toLinearGrowthLInf = fun T x hx ↦
      (hx : MemLp (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T)).toLp _ :=
  by rfl

private lemma ae_norm_div_one_add_le {T C : ℝ} {x : ℝ → ℝ → ℝ}
    (hx_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ C * (1 + p.2)) :
    ∀ᵐ p ∂linearGrowthMeasure T, ‖x p.1 p.2 / (1 + p.2)‖ ≤ max C 0 := by
  filter_upwards [ae_mem_linearGrowthMeasure T, hx_bound] with p hp h_bd
  have hS : 0 < 1 + p.2 := by linarith [mem_Ioi.mp hp.2]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  exact h_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hS.le)

/-- `MemLp` criterion in `L^∞((0, T) × (0, ∞))` from an a.e. linear-growth bound, without
requiring `IsFiniteMeasure`. -/
lemma memLp_top_div_one_add_of_linear_growth {T C : ℝ} {x : ℝ → ℝ → ℝ}
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T))
    (hx_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ C * (1 + p.2)) :
    MemLp (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T) := by
  have h_div_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2))
      (linearGrowthMeasure T) := by
    simp_rw [div_eq_mul_inv]
    exact hx_meas.mul ((measurable_const.add measurable_snd).inv.aestronglyMeasurable)
  rw [memLp_iff, eLpNorm_exponent_top h_div_meas]
  exact (eLpNormEssSup_le_of_ae_bound (ae_norm_div_one_add_le hx_bound)).trans_lt
    ENNReal.ofReal_lt_top

/-- `MemLp` criterion from a pointwise linear-growth bound on `(0, T) × (0, ∞)`. -/
lemma memLp_top_div_one_add_of_pointwise_linear_growth {T C : ℝ} {x : ℝ → ℝ → ℝ}
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T))
    (hx_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |x t S| ≤ C * (1 + S)) :
    MemLp (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T) :=
  memLp_top_div_one_add_of_linear_growth hx_meas
    ((ae_mem_linearGrowthMeasure T).mono fun p hp ↦ hx_bound p.1 hp.1 p.2 hp.2)

/-- Norm bound `‖toLinearGrowthLInf T x hx‖ ≤ max C 0` from an a.e. linear-growth bound. -/
lemma norm_toLinearGrowthLInf_le {T C : ℝ} {x : ℝ → ℝ → ℝ}
    (hx_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ C * (1 + p.2))
    (hx : MemLp (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T)) :
    ‖toLinearGrowthLInf T x hx‖ ≤ max C 0 := by
  rw [toLinearGrowthLInf_def, Lp.norm_toLp, eLpNorm_exponent_top hx.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (ae_norm_div_one_add_le hx_bound))).trans_eq
    (ENNReal.toReal_ofReal (le_max_right C 0))

lemma memLp_top_div_one_add_fromLinearGrowthLInf (T : ℝ) (w : LinearGrowthLInf T) :
    MemLp (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T w p.1 p.2 / (1 + p.2)) ⊤
      (linearGrowthMeasure T) :=
  memLp_top_div_one_add_of_linear_growth (aestronglyMeasurable_fromLinearGrowthLInf T w)
    (ae_abs_fromLinearGrowthLInf_le_norm T w)

@[simp] lemma toLinearGrowthLInf_fromLinearGrowthLInf (T : ℝ) (w : LinearGrowthLInf T)
    (hw : MemLp (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T w p.1 p.2 / (1 + p.2)) ⊤
      (linearGrowthMeasure T)) :
    toLinearGrowthLInf T (fromLinearGrowthLInf T w) hw = w := by
  rw [toLinearGrowthLInf_def]
  have hae : (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T w p.1 p.2 / (1 + p.2))
      =ᵐ[linearGrowthMeasure T] (w : ℝ × ℝ → ℝ) := by
    filter_upwards [ae_mem_linearGrowthMeasure T] with p hp
    have hS : 1 + p.2 ≠ 0 := by linarith [mem_Ioi.mp hp.2]
    rw [fromLinearGrowthLInf_apply, mul_div_cancel_left₀ _ hS]
  exact (MemLp.toLp_congr hw (Lp.memLp w) hae).trans (Lp.toLp_coeFn w (Lp.memLp w))

lemma fromLinearGrowthLInf_toLinearGrowthLInf_ae (T : ℝ) (x : ℝ → ℝ → ℝ)
    (hx : MemLp (fun p : ℝ × ℝ ↦ x p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T)) :
    ∀ᵐ p ∂linearGrowthMeasure T,
      fromLinearGrowthLInf T (toLinearGrowthLInf T x hx) p.1 p.2 = x p.1 p.2 := by
  filter_upwards [ae_mem_linearGrowthMeasure T, hx.coeFn_toLp] with p hp h_coe
  have hS : 1 + p.2 ≠ 0 := by linarith [mem_Ioi.mp hp.2]
  rw [fromLinearGrowthLInf_apply]
  change (1 + p.2) * (hx.toLp _ : ℝ × ℝ → ℝ) p = x p.1 p.2
  rw [h_coe, mul_div_cancel₀ _ hS]

private lemma dist_toLinearGrowthLInf_le {T D : ℝ} {x₁ x₂ : ℝ → ℝ → ℝ}
    (hx_diff : ∀ᵐ p ∂linearGrowthMeasure T, |x₁ p.1 p.2 - x₂ p.1 p.2| ≤ D * (1 + p.2))
    (hx₁ : MemLp (fun p : ℝ × ℝ ↦ x₁ p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T))
    (hx₂ : MemLp (fun p : ℝ × ℝ ↦ x₂ p.1 p.2 / (1 + p.2)) ⊤ (linearGrowthMeasure T)) :
    dist (toLinearGrowthLInf T x₁ hx₁) (toLinearGrowthLInf T x₂ hx₂) ≤ max D 0 := by
  rw [dist_eq_norm]
  simp_rw [toLinearGrowthLInf_def]
  rw [← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_exponent_top (hx₁.sub hx₂).aestronglyMeasurable]
  have h_ae : ∀ᵐ p ∂linearGrowthMeasure T,
      ‖((fun p : ℝ × ℝ ↦ x₁ p.1 p.2 / (1 + p.2)) -
        fun p : ℝ × ℝ ↦ x₂ p.1 p.2 / (1 + p.2)) p‖ ≤ max D 0 := by
    filter_upwards [ae_mem_linearGrowthMeasure T, hx_diff] with p hp h_bd
    have hS : 0 < 1 + p.2 := by linarith [mem_Ioi.mp hp.2]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [← sub_div, abs_div, abs_of_pos hS, div_le_iff₀ hS]
    exact h_bd.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) hS.le)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h_ae)).trans_eq (ENNReal.toReal_ofReal (le_max_right D 0))

/-! ### Section 2: Carathéodory composition measurability -/

/-- General Carathéodory measurability: if `a ↦ F a q` is a.e. strongly measurable for every
rational `q` and `y ↦ F a y` is a.e. continuous, then `a ↦ F a (x a)` is a.e. strongly
measurable whenever `x` is. -/
lemma aestronglyMeasurable_caratheodory {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → ℝ → ℝ) (x : α → ℝ)
    (hF_meas : ∀ q : ℚ, AEStronglyMeasurable (fun a ↦ F a (q : ℝ)) μ)
    (hF_cont : ∀ᵐ a ∂μ, Continuous (F a))
    (hx : AEStronglyMeasurable x μ) :
    AEStronglyMeasurable (fun a ↦ F a (x a)) μ := by
  set x₀ : α → ℝ := hx.mk x
  have hx₀_meas : Measurable x₀ := hx.stronglyMeasurable_mk.measurable
  have h_approx : ∀ n : ℕ, AEStronglyMeasurable
      (fun a ↦ F a ((⌊x₀ a * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1))) μ := by
    intro n
    set k : α → ℤ := fun a ↦ ⌊x₀ a * ((n : ℝ) + 1)⌋
    have hk_meas : Measurable k := Int.measurable_floor.comp (hx₀_meas.mul_const _)
    let q : ℤ → ℚ := fun m ↦ (m : ℚ) / ((n : ℚ) + 1)
    let g : ℤ → α → ℝ := fun m ↦ (hF_meas (q m)).mk _
    have hg_meas : ∀ m : ℤ, Measurable (g m) := fun m ↦
      (hF_meas (q m)).stronglyMeasurable_mk.measurable
    have h_ae_all : ∀ᵐ a ∂μ, ∀ m : ℤ, g m a = F a ((q m : ℚ) : ℝ) :=
      ae_all_iff.mpr fun m ↦ (hF_meas (q m)).ae_eq_mk.symm
    let G : α → ℝ := fun a ↦ g (k a) a
    have hG_meas : Measurable G := by
      intro s hs
      have h_pre : G ⁻¹' s = ⋃ m : ℤ, (k ⁻¹' {m}) ∩ (g m ⁻¹' s) := by
        ext a
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, G]
        exact ⟨fun h ↦ ⟨k a, rfl, h⟩, fun ⟨m, hm, ha⟩ ↦ hm ▸ ha⟩
      rw [h_pre]
      exact MeasurableSet.iUnion fun m ↦
        (hk_meas (measurableSet_singleton m)).inter (hg_meas m hs)
    refine ⟨G, hG_meas.stronglyMeasurable, ?_⟩
    filter_upwards [h_ae_all] with a ha
    have hq_cast : ((q (k a) : ℚ) : ℝ) = ((k a : ℝ) / ((n : ℝ) + 1)) := by simp [q]
    simpa only [hq_cast, G] using (ha (k a)).symm
  refine aestronglyMeasurable_of_tendsto_ae atTop h_approx ?_
  filter_upwards [hF_cont, hx.ae_eq_mk] with a ha_cont ha_eq
  have h_tend : Tendsto (fun n : ℕ ↦ (⌊x₀ a * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 (x₀ a)) := by
    have h_dist : ∀ n : ℕ,
        |(⌊x₀ a * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1) - x₀ a| ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (⌊x₀ a * ((n : ℝ) + 1)⌋ : ℝ) ≤ x₀ a * ((n : ℝ) + 1) := Int.floor_le _
      have h2 : x₀ a * ((n : ℝ) + 1) < (⌊x₀ a * ((n : ℝ) + 1)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [abs_sub_le_iff]
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hn]
        have h_eq : (1 / ((n : ℝ) + 1) + x₀ a) * ((n : ℝ) + 1) =
            1 + x₀ a * ((n : ℝ) + 1) := by
          field_simp [hn.ne']
        linarith
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; linarith
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h_dist ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have ha_lim : Tendsto (fun n : ℕ ↦ F a ((⌊x₀ a * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (F a (x₀ a))) :=
    (ha_cont.tendsto (x₀ a)).comp h_tend
  simpa only [ha_eq] using ha_lim

/-- Carathéodory composition measurability on `(0, T) × (0, ∞)` when `F(t, S, ·)` is Lipschitz
in its third argument. -/
lemma aestronglyMeasurable_comp_of_lip_on_linearGrowthDomain {T L : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 (x p.1 p.2)) (linearGrowthMeasure T) := by
  refine aestronglyMeasurable_caratheodory (fun p : ℝ × ℝ ↦ F p.1 p.2) (fun p ↦ x p.1 p.2)
    (fun q ↦ hF_meas (q : ℝ)) ?_ hx
  filter_upwards [ae_mem_linearGrowthMeasure T] with p hp
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
  have hpos : 0 < max L 0 + 1 := by positivity
  refine ⟨ε / (max L 0 + 1), div_pos hε hpos, fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq] at hy' ⊢
  have h_le : max L 0 * |y' - y| ≤ max L 0 * (ε / (max L 0 + 1)) :=
    mul_le_mul_of_nonneg_left hy'.le (le_max_right L 0)
  have h_lt : max L 0 * (ε / (max L 0 + 1)) < (max L 0 + 1) * (ε / (max L 0 + 1)) := by
    nlinarith [div_pos hε hpos]
  calc |F p.1 p.2 y' - F p.1 p.2 y| ≤ L * |y' - y| := hF_lip p.1 hp.1 p.2 hp.2 y' y
    _ ≤ max L 0 * |y' - y| := mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _)
    _ < (max L 0 + 1) * (ε / (max L 0 + 1)) := h_le.trans_lt h_lt
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-! ### Section 3: Pointwise mild integral operator and a priori bounds -/

/-- Terminal payoff integral `∫ z ∈ (0, ∞), bsKernel β σ (T - t) S z * g z`. -/
noncomputable def blackScholesTerminalIntegral (β σ T : ℝ) (g : ℝ → ℝ) (t S : ℝ) : ℝ :=
  ∫ z in Set.Ioi 0, bsKernel β σ (T - t) S z * g z

lemma blackScholesTerminalIntegral_def :
    blackScholesTerminalIntegral = fun β σ T g t S ↦
      ∫ z in Set.Ioi 0, bsKernel β σ (T - t) S z * g z := by rfl

@[simp, grind =] lemma blackScholesTerminalIntegral_apply (β σ T : ℝ) (g : ℝ → ℝ) (t S : ℝ) :
    blackScholesTerminalIntegral β σ T g t S =
      ∫ z in Set.Ioi 0, bsKernel β σ (T - t) S z * g z := by rfl

/-- Nonlinear source integral `∫ u ∈ (t, T), ∫ z ∈ (0, ∞), bsKernel β σ (u - t) S z *
F u z (x u z)`. -/
noncomputable def blackScholesSourceIntegral (β σ T : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (t S : ℝ) : ℝ :=
  ∫ u in Set.Ioo t T, ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z)

lemma blackScholesSourceIntegral_def :
    blackScholesSourceIntegral = fun β σ T F x t S ↦
      ∫ u in Set.Ioo t T, ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z) := by rfl

@[simp, grind =] lemma blackScholesSourceIntegral_apply (β σ T : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (t S : ℝ) :
    blackScholesSourceIntegral β σ T F x t S =
      ∫ u in Set.Ioo t T, ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z) := by rfl

/-- Pointwise Black–Scholes mild integral operator `terminalIntegral - sourceIntegral`. -/
noncomputable def blackScholesMildRaw (β σ T : ℝ) (g : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (t S : ℝ) : ℝ :=
  blackScholesTerminalIntegral β σ T g t S - blackScholesSourceIntegral β σ T F x t S

lemma blackScholesMildRaw_def :
    blackScholesMildRaw = fun β σ T g F x t S ↦
      blackScholesTerminalIntegral β σ T g t S - blackScholesSourceIntegral β σ T F x t S := by rfl

@[simp, grind =] lemma blackScholesMildRaw_apply (β σ T : ℝ) (g : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (x : ℝ → ℝ → ℝ) (t S : ℝ) :
    blackScholesMildRaw β σ T g F x t S =
      blackScholesTerminalIntegral β σ T g t S - blackScholesSourceIntegral β σ T F x t S := by rfl

/-- For `0 ≤ t`, vanishing of `bsKernel β σ (u - t) S z` on `u ≤ t` allows replacing the
outer integration interval `(t, T)` by `(0, T)`. -/
lemma blackScholesSourceIntegral_eq_Ioo_zero {β σ T : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (S : ℝ) :
    blackScholesSourceIntegral β σ T F x t S =
      ∫ u in Set.Ioo 0 T, ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z) := by
  rw [blackScholesSourceIntegral_apply, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  ext u
  by_cases hu : u ∈ Set.Ioo t T
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (Set.Ioo_subset_Ioo_left ht hu)]
  · rw [Set.indicator_of_notMem hu]
    by_cases hu0 : u ∈ Set.Ioo 0 T
    · rw [Set.indicator_of_mem hu0]
      have hut : u ≤ t := by
        by_contra hlt
        exact hu ⟨not_le.mp hlt, hu0.2⟩
      simp_rw [bsKernel_eq_zero_of_dt_nonpos (sub_nonpos.mpr hut), zero_mul, integral_zero]
    · rw [Set.indicator_of_notMem hu0]

/-- Functions agreeing `a.e.` with respect to `linearGrowthMeasure T` induce identical pointwise
values of `blackScholesSourceIntegral` for all `t ∈ [0, T)` and all `S ∈ ℝ`. -/
lemma blackScholesSourceIntegral_congr_ae {β σ T : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {x₁ x₂ : ℝ → ℝ → ℝ}
    (hx : (fun p : ℝ × ℝ ↦ x₁ p.1 p.2) =ᵐ[linearGrowthMeasure T] fun p ↦ x₂ p.1 p.2)
    {t : ℝ} (ht : 0 ≤ t) (S : ℝ) :
    blackScholesSourceIntegral β σ T F x₁ t S = blackScholesSourceIntegral β σ T F x₂ t S := by
  have hx_sub : (fun p : ℝ × ℝ ↦ x₁ p.1 p.2) =ᵐ[(volume.restrict (Set.Ioo t T)).prod
      (volume.restrict (Set.Ioi 0))] fun p ↦ x₂ p.1 p.2 := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact ae_mono (linearGrowthMeasure_restrict_Ioo_le ht) hx
  rw [blackScholesSourceIntegral_apply, blackScholesSourceIntegral_apply]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hx_sub] with u hu
  refine integral_congr_ae ?_
  filter_upwards [hu] with z hz
  rw [hz]

/-- Functions agreeing `a.e.` with respect to `linearGrowthMeasure T` induce identical pointwise
values of `blackScholesMildRaw` for all `t ≥ 0` and all `S ∈ ℝ`. -/
lemma blackScholesMildRaw_congr_ae {β σ T : ℝ} {g : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {x₁ x₂ : ℝ → ℝ → ℝ}
    (hx : (fun p : ℝ × ℝ ↦ x₁ p.1 p.2) =ᵐ[linearGrowthMeasure T] fun p ↦ x₂ p.1 p.2)
    {t : ℝ} (ht : 0 ≤ t) (S : ℝ) :
    blackScholesMildRaw β σ T g F x₁ t S = blackScholesMildRaw β σ T g F x₂ t S := by
  rw [blackScholesMildRaw_apply, blackScholesMildRaw_apply,
    blackScholesSourceIntegral_congr_ae hx ht S]

private lemma measurable_bsKernel_comp {α : Type*} [MeasurableSpace α]
    {fdt fS fz : α → ℝ} (hdt : Measurable fdt) (hS : Measurable fS) (hz : Measurable fz)
    (β σ : ℝ) :
    Measurable (fun a ↦ bsKernel β σ (fdt a) (fS a) (fz a)) :=
  measurable_bsKernel.comp (measurable_const.prodMk (measurable_const.prodMk
    (hdt.prodMk (hS.prodMk hz))))

lemma aestronglyMeasurable_blackScholesTerminalIntegral {β σ T : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ blackScholesTerminalIntegral β σ T g p.1 p.2)
      (linearGrowthMeasure T) := by
  set g₀ : ℝ → ℝ := hg_meas.mk g
  have h_eq : (fun p : ℝ × ℝ ↦ blackScholesTerminalIntegral β σ T g p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ z in Set.Ioi 0, bsKernel β σ (T - p.1) p.2 z * g₀ z := by
    ext p
    rw [blackScholesTerminalIntegral_apply]
    refine integral_congr_ae ?_
    filter_upwards [hg_meas.ae_eq_mk] with z hz
    rw [hz]
  rw [h_eq]
  have hm_ker : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ bsKernel β σ (T - q.1.1) q.1.2 q.2) :=
    measurable_bsKernel_comp (measurable_const.sub (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) measurable_snd β σ
  have hm_prod : StronglyMeasurable
      (fun q : (ℝ × ℝ) × ℝ ↦ bsKernel β σ (T - q.1.1) q.1.2 q.2 * g₀ q.2) :=
    hm_ker.stronglyMeasurable.mul (hg_meas.stronglyMeasurable_mk.comp_measurable measurable_snd)
  exact hm_prod.integral_prod_right'.aestronglyMeasurable

lemma aestronglyMeasurable_blackScholesSourceIntegral {β σ T L : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {x : ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ blackScholesSourceIntegral β σ T F x p.1 p.2)
      (linearGrowthMeasure T) := by
  have hh := aestronglyMeasurable_comp_of_lip_on_linearGrowthDomain hF_meas hF_lip hx_meas
  set h₀ : ℝ × ℝ → ℝ := hh.mk _
  have h_eq_prod : (fun p : ℝ × ℝ ↦ F p.1 p.2 (x p.1 p.2)) =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod
      (volume.restrict (Set.Ioi 0))] h₀ := by
    rw [← linearGrowthMeasure_eq_prod]; exact hh.ae_eq_mk
  have h_inner_sm : StronglyMeasurable
      (fun q : (ℝ × ℝ) × ℝ ↦ ∫ z in Set.Ioi 0,
        bsKernel β σ (q.2 - q.1.1) q.1.2 z * h₀ (q.2, z)) := by
    have hm_ker : Measurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦
        bsKernel β σ (r.1.2 - r.1.1.1) r.1.1.2 r.2) :=
      measurable_bsKernel_comp
        ((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
        (measurable_snd.comp (measurable_fst.comp measurable_fst)) measurable_snd β σ
    have hm_h : StronglyMeasurable (fun r : ((ℝ × ℝ) × ℝ) × ℝ ↦ h₀ (r.1.2, r.2)) :=
      hh.stronglyMeasurable_mk.comp_measurable
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hm_ker.stronglyMeasurable.mul hm_h).integral_prod_right'
  have h_outer_sm : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ ∫ u in Set.Ioo 0 T, ∫ z in Set.Ioi 0,
        bsKernel β σ (u - p.1) p.2 z * h₀ (u, z)) :=
    h_inner_sm.integral_prod_right'
  refine h_outer_sm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_mem_linearGrowthMeasure T] with p hp
  rw [blackScholesSourceIntegral_eq_Ioo_zero hp.1.1.le p.2]
  refine (integral_congr_ae ?_).symm
  filter_upwards [Measure.ae_ae_of_ae_prod h_eq_prod] with u hu
  refine integral_congr_ae ?_
  filter_upwards [hu] with z hz
  rw [hz]

lemma aestronglyMeasurable_blackScholesMildRaw {β σ T L : ℝ} {g : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ blackScholesMildRaw β σ T g F x p.1 p.2)
      (linearGrowthMeasure T) := by
  simp_rw [blackScholesMildRaw_def]
  exact (aestronglyMeasurable_blackScholesTerminalIntegral hg_meas).sub
    (aestronglyMeasurable_blackScholesSourceIntegral hF_meas hF_lip hx_meas)

private lemma abs_integral_Ioi_bsKernel_mul_le_of_ae {β σ dt T S C : ℝ}
    (hdt : 0 < dt) (hdtT : dt ≤ T) (hσ : σ ≠ 0) (hS : 0 < S) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hφ_bound : ∀ᵐ z ∂volume.restrict (Set.Ioi 0), |φ z| ≤ C * (1 + z)) :
    IntegrableOn (fun z ↦ bsKernel β σ dt S z * φ z) (Set.Ioi 0) ∧
      |∫ z in Set.Ioi 0, bsKernel β σ dt S z * φ z| ≤
        max C 0 * Real.exp (max β 0 * T) * (1 + S) := by
  have h_dom : ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
      ‖bsKernel β σ dt S z * φ z‖ ≤ max C 0 * (bsKernel β σ dt S z * (1 + z)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hφ_bound] with z hz hz_bd
    have hK := bsKernel_nonneg β σ dt S z
    have h1z : 0 ≤ 1 + z := by linarith [mem_Ioi.mp hz]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    calc bsKernel β σ dt S z * |φ z| ≤ bsKernel β σ dt S z * (C * (1 + z)) :=
          mul_le_mul_of_nonneg_left hz_bd hK
      _ ≤ bsKernel β σ dt S z * (max C 0 * (1 + z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left C 0) h1z) hK
      _ = max C 0 * (bsKernel β σ dt S z * (1 + z)) := by ring
  have hint : IntegrableOn (fun z ↦ bsKernel β σ dt S z * φ z) (Set.Ioi 0) :=
    ((integrableOn_Ioi_bsKernel_mul_one_add (β := β) hdt hσ hS).const_mul (max C 0)).mono'
      (((measurable_bsKernel_z β σ dt S).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self).mul hφ_meas) h_dom
  refine ⟨hint, ?_⟩
  have h_mono : ∫ z in Set.Ioi 0, ‖bsKernel β σ dt S z * φ z‖ ≤
      ∫ z in Set.Ioi 0, max C 0 * (bsKernel β σ dt S z * (1 + z)) :=
    integral_mono_ae hint.norm
      ((integrableOn_Ioi_bsKernel_mul_one_add (β := β) hdt hσ hS).const_mul (max C 0)) h_dom
  calc |∫ z in Set.Ioi 0, bsKernel β σ dt S z * φ z|
      ≤ ∫ z in Set.Ioi 0, ‖bsKernel β σ dt S z * φ z‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z ↦ bsKernel β σ dt S z * φ z)
    _ ≤ ∫ z in Set.Ioi 0, max C 0 * (bsKernel β σ dt S z * (1 + z)) := h_mono
    _ = max C 0 * ∫ z in Set.Ioi 0, bsKernel β σ dt S z * (1 + z) := integral_const_mul _ _
    _ ≤ max C 0 * (Real.exp (max β 0 * T) * (1 + S)) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_bsKernel_mul_one_add_le hdt hdtT hσ hS)
          (le_max_right C 0)
    _ = max C 0 * Real.exp (max β 0 * T) * (1 + S) := by ring

/-- Pointwise linear-growth bound on `blackScholesTerminalIntegral` on `[0, T) × (0, ∞)`. -/
lemma abs_blackScholesTerminalIntegral_le {β σ T Cg : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z))
    {t S : ℝ} (ht : t ∈ Set.Ico 0 T) (hS : S ∈ Set.Ioi 0) :
    |blackScholesTerminalIntegral β σ T g t S| ≤
      max Cg 0 * Real.exp (max β 0 * T) * (1 + S) := by
  rw [blackScholesTerminalIntegral_apply]
  have hdt : 0 < T - t := sub_pos.mpr ht.2
  have hdtT : T - t ≤ T := by linarith [ht.1]
  have hae : ∀ᵐ z ∂volume.restrict (Set.Ioi 0), |g z| ≤ Cg * (1 + z) :=
    (ae_restrict_mem measurableSet_Ioi).mono hg_bound
  exact (abs_integral_Ioi_bsKernel_mul_le_of_ae hdt hdtT hσ hS hg_meas hae).2

private lemma ae_F_slice_data {T CF L Cx : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T))
    (hx_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ Cx * (1 + p.2))
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ u ∂volume.restrict (Set.Ioo t T),
      u ∈ Set.Ioo t T ∧
      AEStronglyMeasurable (fun z ↦ F u z (x u z)) (volume.restrict (Set.Ioi 0)) ∧
      ∀ᵐ z ∂volume.restrict (Set.Ioi 0),
        |F u z (x u z)| ≤ (max CF 0 + max L 0 * max Cx 0) * (1 + z) := by
  have hh := aestronglyMeasurable_comp_of_lip_on_linearGrowthDomain hF_meas hF_lip hx_meas
  have hh_sub : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 (x p.1 p.2))
      ((volume.restrict (Set.Ioo t T)).prod (volume.restrict (Set.Ioi 0))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact hh.mono_measure (linearGrowthMeasure_restrict_Ioo_le ht)
  have hx_sub : ∀ᵐ p ∂(volume.restrict (Set.Ioo t T)).prod (volume.restrict (Set.Ioi 0)),
      |x p.1 p.2| ≤ Cx * (1 + p.2) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact ae_mono (linearGrowthMeasure_restrict_Ioo_le ht) hx_bound
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hh_sub.prodMk_left,
    Measure.ae_ae_of_ae_prod hx_sub] with u hu hu_meas hu_bd
  refine ⟨hu, hu_meas, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_bd] with z hz hz_bd
  have h1z : 0 ≤ 1 + z := by linarith [mem_Ioi.mp hz]
  have hu0 : u ∈ Set.Ioo 0 T := ⟨ht.trans_lt hu.1, hu.2⟩
  calc |F u z (x u z)| ≤ |F u z 0| + |F u z (x u z) - F u z 0| := by
        simpa [add_comm] using abs_add_le (F u z (x u z) - F u z 0) (F u z 0)
    _ ≤ CF * (1 + z) + L * |x u z - 0| := add_le_add (hF_bound u hu0 z hz)
        (hF_lip u hu0 z hz (x u z) 0)
    _ ≤ max CF 0 * (1 + z) + max L 0 * |x u z| := by
        rw [sub_zero]
        gcongr
        · exact le_max_left CF 0
        · exact le_max_left L 0
    _ ≤ max CF 0 * (1 + z) + max L 0 * (Cx * (1 + z)) := by
        gcongr
    _ ≤ max CF 0 * (1 + z) + max L 0 * (max Cx 0 * (1 + z)) := by
        gcongr
        exact le_max_left Cx 0
    _ = (max CF 0 + max L 0 * max Cx 0) * (1 + z) := by ring

/-- Pointwise bound on `blackScholesSourceIntegral` for `(t, S) ∈ [0, T) × (0, ∞)`. -/
lemma abs_blackScholesSourceIntegral_le {β σ T CF L Cx : ℝ} (hσ : σ ≠ 0)
    {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T))
    (hx_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ Cx * (1 + p.2))
    {t S : ℝ} (ht : t ∈ Set.Ico 0 T) (hS : S ∈ Set.Ioi 0) :
    |blackScholesSourceIntegral β σ T F x t S| ≤
      (max CF 0 + max L 0 * max Cx 0) * Real.exp (max β 0 * T) * (T - t) * (1 + S) := by
  rw [blackScholesSourceIntegral_apply]
  have h_ae : ∀ᵐ u ∂volume.restrict (Set.Ioo t T),
      ‖∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z)‖ ≤
        (max CF 0 + max L 0 * max Cx 0) * Real.exp (max β 0 * T) * (1 + S) := by
    filter_upwards [ae_F_slice_data hF_meas hF_bound hF_lip hx_meas hx_bound ht.1] with
      u ⟨hu, hu_meas, hu_bd⟩
    have hdt : 0 < u - t := sub_pos.mpr hu.1
    have hdtT : u - t ≤ T := by linarith [ht.1, hu.2]
    have hle := (abs_integral_Ioi_bsKernel_mul_le_of_ae (β := β) hdt hdtT hσ hS hu_meas hu_bd).2
    rwa [max_eq_left (by positivity), ← Real.norm_eq_abs] at hle
  have h_le := norm_setIntegral_le_of_norm_le_const_ae measure_Ioo_lt_top h_ae
  rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le ht.2.le] at h_le
  exact h_le.trans_eq (by ring)

/-- Pointwise linear-growth bound on `blackScholesMildRaw` for `(t, S) ∈ [0, T) × (0, ∞)`. -/
lemma abs_blackScholesMildRaw_le {β σ T Cg CF L Cx : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z))
    {F : ℝ → ℝ → ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T))
    (hx_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ Cx * (1 + p.2))
    {t S : ℝ} (ht : t ∈ Set.Ico 0 T) (hS : S ∈ Set.Ioi 0) :
    |blackScholesMildRaw β σ T g F x t S| ≤
      (max Cg 0 + (max CF 0 + max L 0 * max Cx 0) * T) * Real.exp (max β 0 * T) * (1 + S) := by
  have h1 := abs_blackScholesTerminalIntegral_le (β := β) hσ hg_meas hg_bound ht hS
  have h2 := abs_blackScholesSourceIntegral_le (β := β) hσ hF_meas hF_bound hF_lip hx_meas
    hx_bound ht hS
  have hT_le : T - t ≤ T := by linarith [ht.1]
  have h_pos : 0 ≤ (max CF 0 + max L 0 * max Cx 0) * Real.exp (max β 0 * T) := by positivity
  have h1S : 0 ≤ 1 + S := by linarith [mem_Ioi.mp hS]
  have h2' : |blackScholesSourceIntegral β σ T F x t S| ≤
      (max CF 0 + max L 0 * max Cx 0) * Real.exp (max β 0 * T) * T * (1 + S) :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le h_pos) h1S)
  rw [blackScholesMildRaw_apply]
  calc |blackScholesTerminalIntegral β σ T g t S - blackScholesSourceIntegral β σ T F x t S|
      ≤ |blackScholesTerminalIntegral β σ T g t S| +
          |blackScholesSourceIntegral β σ T F x t S| := abs_sub _ _
    _ ≤ max Cg 0 * Real.exp (max β 0 * T) * (1 + S) +
          (max CF 0 + max L 0 * max Cx 0) * Real.exp (max β 0 * T) * T * (1 + S) :=
        add_le_add h1 h2'
    _ = (max Cg 0 + (max CF 0 + max L 0 * max Cx 0) * T) * Real.exp (max β 0 * T) * (1 + S) := by
        ring

/-- Membership of `blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w)` in
`LinearGrowthLInf T`. -/
lemma memLp_blackScholesMildRaw {β σ T Cg CF L : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (w : LinearGrowthLInf T) :
    MemLp (fun p : ℝ × ℝ ↦
      blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w) p.1 p.2 / (1 + p.2))
      ⊤ (linearGrowthMeasure T) := by
  refine memLp_top_div_one_add_of_pointwise_linear_growth
    (aestronglyMeasurable_blackScholesMildRaw hg_meas hF_meas hF_lip
      (aestronglyMeasurable_fromLinearGrowthLInf T w))
    (fun t ht S hS ↦ abs_blackScholesMildRaw_le hσ hg_meas hg_bound hF_meas hF_bound hF_lip
      (aestronglyMeasurable_fromLinearGrowthLInf T w) (ae_abs_fromLinearGrowthLInf_le_norm T w)
      ⟨ht.1.le, ht.2⟩ hS)

private lemma integral_Ioo_sub_pow (k : ℕ) {t T : ℝ} (ht : t ≤ T) :
    ∫ u in Set.Ioo t T, (T - u) ^ k = (T - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht]
  let Φ : ℝ → ℝ := fun u ↦ -((T - u) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)
  have hderiv : ∀ u ∈ Set.uIcc t T, HasDerivAt Φ ((T - u) ^ k) u := by
    intro u _
    have hsub : HasDerivAt (fun s ↦ T - s) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub T
    have hpow := (hsub.pow (k + 1)).neg.div_const ((k + 1 : ℕ) : ℝ)
    refine hpow.congr_deriv ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Nat.add_sub_cancel]; field_simp [hk]
  have hint : IntervalIntegrable (fun u ↦ (T - u) ^ k) volume t T :=
    (Continuous.pow (continuous_const.sub continuous_id) k).intervalIntegrable t T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Φ, sub_self, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div, zero_sub, neg_div,
    neg_neg]

/-- One-step time-remaining estimate for `blackScholesMildRaw`: an `a.e.` bound with time factor
`(A * (T - u))^k / k!` improves pointwise on `[0, T) × (0, ∞)` to `(A * (T - t))^(k+1) / (k+1)!`. -/
lemma abs_blackScholesMildRaw_sub_le_of_ae_time_bound {β σ T CF L C₁ C₂ D : ℝ} (hσ : σ ≠ 0)
    (g : ℝ → ℝ) {F : ℝ → ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (hx₁_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x₁ p.1 p.2) (linearGrowthMeasure T))
    (hx₂_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x₂ p.1 p.2) (linearGrowthMeasure T))
    (hx₁_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x₁ p.1 p.2| ≤ C₁ * (1 + p.2))
    (hx₂_bound : ∀ᵐ p ∂linearGrowthMeasure T, |x₂ p.1 p.2| ≤ C₂ * (1 + p.2))
    (k : ℕ) (hD : 0 ≤ D)
    (hdiff : ∀ᵐ p ∂linearGrowthMeasure T,
      |x₁ p.1 p.2 - x₂ p.1 p.2| ≤
        ((max L 0 * Real.exp (max β 0 * T) * (T - p.1)) ^ k / (k.factorial : ℝ)) * D *
          (1 + p.2))
    {t S : ℝ} (ht : t ∈ Set.Ico 0 T) (hS : S ∈ Set.Ioi 0) :
    |blackScholesMildRaw β σ T g F x₁ t S - blackScholesMildRaw β σ T g F x₂ t S| ≤
      ((max L 0 * Real.exp (max β 0 * T) * (T - t)) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        D * (1 + S) := by
  set A : ℝ := max L 0 * Real.exp (max β 0 * T)
  have hA : 0 ≤ A := by positivity
  rw [blackScholesMildRaw_apply, blackScholesMildRaw_apply]
  have h_sub_eq : blackScholesTerminalIntegral β σ T g t S -
        blackScholesSourceIntegral β σ T F x₁ t S -
      (blackScholesTerminalIntegral β σ T g t S -
        blackScholesSourceIntegral β σ T F x₂ t S) =
      blackScholesSourceIntegral β σ T F x₂ t S -
        blackScholesSourceIntegral β σ T F x₁ t S := by ring
  rw [h_sub_eq, blackScholesSourceIntegral_apply, blackScholesSourceIntegral_apply]
  let φ₁ : ℝ → ℝ := fun u ↦ ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x₁ u z)
  let φ₂ : ℝ → ℝ := fun u ↦ ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x₂ u z)
  have hφ_int : ∀ {C : ℝ} {x : ℝ → ℝ → ℝ},
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ x p.1 p.2) (linearGrowthMeasure T) →
      (∀ᵐ p ∂linearGrowthMeasure T, |x p.1 p.2| ≤ C * (1 + p.2)) →
      IntegrableOn (fun u ↦ ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z))
        (Set.Ioo t T) := by
    intro C x hx_m hx_b
    have h_meas : AEStronglyMeasurable
        (fun u ↦ ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x u z))
        (volume.restrict (Set.Ioo t T)) := by
      have hh := aestronglyMeasurable_comp_of_lip_on_linearGrowthDomain hF_meas hF_lip hx_m
      have hh_sub : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 (x p.1 p.2))
          ((volume.restrict (Set.Ioo t T)).prod (volume.restrict (Set.Ioi 0))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
        exact hh.mono_measure (linearGrowthMeasure_restrict_Ioo_le ht.1)
      have h_ker : Measurable (fun p : ℝ × ℝ ↦ bsKernel β σ (p.1 - t) S p.2) :=
        measurable_bsKernel_comp (measurable_fst.sub measurable_const) measurable_const
          measurable_snd β σ
      exact (h_ker.aestronglyMeasurable.mul hh_sub).integral_prod_right'
    have h_const : IntegrableOn
        (fun _ ↦ (max CF 0 + max L 0 * max C 0) * Real.exp (max β 0 * T) * (1 + S))
        (Set.Ioo t T) :=
      integrableOn_const measure_Ioo_lt_top.ne
    refine h_const.mono' h_meas ?_
    filter_upwards [ae_F_slice_data hF_meas hF_bound hF_lip hx_m hx_b ht.1] with
      u ⟨hu, hu_meas, hu_bd⟩
    have hdt : 0 < u - t := sub_pos.mpr hu.1
    have hdtT : u - t ≤ T := by linarith [ht.1, hu.2]
    have hle := (abs_integral_Ioi_bsKernel_mul_le_of_ae (β := β) hdt hdtT hσ hS hu_meas hu_bd).2
    rwa [max_eq_left (by positivity), ← Real.norm_eq_abs] at hle
  have hφ₁_int := hφ_int hx₁_meas hx₁_bound
  have hφ₂_int := hφ_int hx₂_meas hx₂_bound
  rw [← integral_sub hφ₂_int hφ₁_int]
  have hdiff_sub : ∀ᵐ p ∂(volume.restrict (Set.Ioo t T)).prod (volume.restrict (Set.Ioi 0)),
      |x₁ p.1 p.2 - x₂ p.1 p.2| ≤
        ((A * (T - p.1)) ^ k / (k.factorial : ℝ)) * D * (1 + p.2) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact ae_mono (linearGrowthMeasure_restrict_Ioo_le ht.1) hdiff
  have h_pt : ∀ᵐ u ∂volume.restrict (Set.Ioo t T),
      ‖(∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x₂ u z)) -
        (∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x₁ u z))‖ ≤
        (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) * (T - u) ^ k := by
    filter_upwards [ae_F_slice_data hF_meas hF_bound hF_lip hx₁_meas hx₁_bound ht.1,
      ae_F_slice_data hF_meas hF_bound hF_lip hx₂_meas hx₂_bound ht.1,
      Measure.ae_ae_of_ae_prod hdiff_sub] with u ⟨hu, hu1_m, hu1_b⟩ ⟨_, hu2_m, hu2_b⟩ hu_diff
    have hdt : 0 < u - t := sub_pos.mpr hu.1
    have hdtT : u - t ≤ T := by linarith [ht.1, hu.2]
    have hi1 := (abs_integral_Ioi_bsKernel_mul_le_of_ae (β := β) hdt hdtT hσ hS hu1_m hu1_b).1
    have hi2 := (abs_integral_Ioi_bsKernel_mul_le_of_ae (β := β) hdt hdtT hσ hS hu2_m hu2_b).1
    rw [Real.norm_eq_abs, ← integral_sub hi2 hi1]
    have h_sub_fun : (fun z ↦ bsKernel β σ (u - t) S z * F u z (x₂ u z) -
        bsKernel β σ (u - t) S z * F u z (x₁ u z)) =
        fun z ↦ bsKernel β σ (u - t) S z * (F u z (x₂ u z) - F u z (x₁ u z)) := by
      ext z; ring
    have h_ker_int := (integrableOn_Ioi_bsKernel_mul_one_add (β := β) hdt hσ hS).const_mul
      (max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D)
    have h_int_mono : ∫ z in Set.Ioi 0,
          ‖bsKernel β σ (u - t) S z * (F u z (x₂ u z) - F u z (x₁ u z))‖ ≤
        ∫ z in Set.Ioi 0, max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D *
          (bsKernel β σ (u - t) S z * (1 + z)) := by
      refine integral_mono_ae ((hi2.sub hi1).norm.congr (ae_of_all _ fun z ↦ ?_)) h_ker_int ?_
      · simp only [Pi.sub_apply]; rw [← mul_sub]
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_diff] with z hz hz_diff
      have hK := bsKernel_nonneg β σ (u - t) S z
      have hu0 : u ∈ Set.Ioo 0 T := ⟨ht.1.trans_lt hu.1, hu.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK, abs_sub_comm]
      calc bsKernel β σ (u - t) S z * |F u z (x₁ u z) - F u z (x₂ u z)|
          ≤ bsKernel β σ (u - t) S z * (L * |x₁ u z - x₂ u z|) :=
            mul_le_mul_of_nonneg_left (hF_lip u hu0 z hz (x₁ u z) (x₂ u z)) hK
        _ ≤ bsKernel β σ (u - t) S z * (max L 0 * |x₁ u z - x₂ u z|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _)) hK
        _ ≤ bsKernel β σ (u - t) S z *
              (max L 0 * (((A * (T - u)) ^ k / (k.factorial : ℝ)) * D * (1 + z))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz_diff (le_max_right L 0)) hK
        _ = max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D *
              (bsKernel β σ (u - t) S z * (1 + z)) := by ring
    have h_pow_ker := integral_Ioi_bsKernel_mul_one_add_le (β := β) hdt hdtT hσ hS
    have h_coeff_nonneg : 0 ≤ max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D := by
      have hTu : 0 ≤ T - u := sub_nonneg.mpr hu.2.le
      positivity
    calc |∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * F u z (x₂ u z) -
            bsKernel β σ (u - t) S z * F u z (x₁ u z)|
        = |∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * (F u z (x₂ u z) - F u z (x₁ u z))| := by
          rw [h_sub_fun]
      _ ≤ ∫ z in Set.Ioi 0, ‖bsKernel β σ (u - t) S z * (F u z (x₂ u z) - F u z (x₁ u z))‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z ↦ bsKernel β σ (u - t) S z * (F u z (x₂ u z) - F u z (x₁ u z)))
      _ ≤ ∫ z in Set.Ioi 0, max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D *
            (bsKernel β σ (u - t) S z * (1 + z)) := h_int_mono
      _ = max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D *
            ∫ z in Set.Ioi 0, bsKernel β σ (u - t) S z * (1 + z) := integral_const_mul _ _
      _ ≤ max L 0 * ((A * (T - u)) ^ k / (k.factorial : ℝ)) * D *
            (Real.exp (max β 0 * T) * (1 + S)) :=
          mul_le_mul_of_nonneg_left h_pow_ker h_coeff_nonneg
      _ = (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) * (T - u) ^ k := by
          have hA_eq : max L 0 * Real.exp (max β 0 * T) = A := rfl
          rw [mul_pow]
          calc max L 0 * (A ^ k * (T - u) ^ k / (k.factorial : ℝ)) * D *
                (Real.exp (max β 0 * T) * (1 + S))
              = (max L 0 * Real.exp (max β 0 * T)) * (A ^ k / (k.factorial : ℝ)) * D *
                  (1 + S) * (T - u) ^ k := by ring
            _ = (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) * (T - u) ^ k := by
                rw [hA_eq, pow_succ]; ring
  have h_rhs_int : IntegrableOn
      (fun u ↦ (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) * (T - u) ^ k)
      (Set.Ioo t T) := by
    have hcont : Continuous (fun u : ℝ ↦ (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) *
        (T - u) ^ k) :=
      continuous_const.mul ((continuous_const.sub continuous_id).pow k)
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc |∫ u in Set.Ioo t T, (φ₂ u - φ₁ u)|
      ≤ ∫ u in Set.Ioo t T, ‖φ₂ u - φ₁ u‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun u ↦ φ₂ u - φ₁ u)
    _ ≤ ∫ u in Set.Ioo t T, (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) * (T - u) ^ k :=
        integral_mono_ae (hφ₂_int.sub hφ₁_int).norm h_rhs_int h_pt
    _ = (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) * ∫ u in Set.Ioo t T, (T - u) ^ k :=
        integral_const_mul _ _
    _ = (A ^ (k + 1) / (k.factorial : ℝ)) * D * (1 + S) *
          ((T - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        rw [integral_Ioo_sub_pow k ht.2.le]
    _ = ((max L 0 * Real.exp (max β 0 * T) * (T - t)) ^ (k + 1) /
          ((k + 1).factorial : ℝ)) * D * (1 + S) := by
        dsimp only [A]
        rw [mul_pow, mul_pow, Nat.factorial_succ, Nat.cast_mul]
        ring

/-! ### Section 4: Mild operator on `LinearGrowthLInf`, iterated contraction, and fixed point -/

/-- The Black–Scholes mild integral operator acting on the weighted Banach space
`LinearGrowthLInf T`. -/
noncomputable def blackScholesMildOp (β : ℝ) {σ T Cg CF L : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (w : LinearGrowthLInf T) : LinearGrowthLInf T :=
  toLinearGrowthLInf T (blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w))
    (memLp_blackScholesMildRaw hσ hg_meas hg_bound hF_meas hF_bound hF_lip w)

lemma blackScholesMildOp_def (β : ℝ) {σ T Cg CF L : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip = fun w ↦
      toLinearGrowthLInf T (blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w))
        (memLp_blackScholesMildRaw hσ hg_meas hg_bound hF_meas hF_bound hF_lip w) := by rfl

lemma blackScholesMildOp_apply (β : ℝ) {σ T Cg CF L : ℝ} (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (w : LinearGrowthLInf T) :
    blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip w =
      toLinearGrowthLInf T (blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w))
        (memLp_blackScholesMildRaw hσ hg_meas hg_bound hF_meas hF_bound hF_lip w) := by rfl

lemma fromLinearGrowthLInf_blackScholesMildOp_ae (β : ℝ) {σ T Cg CF L : ℝ} (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (w : LinearGrowthLInf T) :
    ∀ᵐ p ∂linearGrowthMeasure T,
      fromLinearGrowthLInf T
        (blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip w) p.1 p.2 =
      blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w) p.1 p.2 := by
  rw [blackScholesMildOp_apply]
  exact fromLinearGrowthLInf_toLinearGrowthLInf_ae T _ _

private lemma ae_abs_fromLinearGrowthLInf_iterate_sub_le (β : ℝ) {σ T Cg CF L : ℝ} (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (x y : LinearGrowthLInf T) :
    ∀ k : ℕ, ∀ᵐ p ∂linearGrowthMeasure T,
      |fromLinearGrowthLInf T
          ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] x) p.1 p.2 -
        fromLinearGrowthLInf T
          ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] y) p.1 p.2| ≤
        ((max L 0 * Real.exp (max β 0 * T) * (T - p.1)) ^ k / (k.factorial : ℝ)) *
          dist x y * (1 + p.2) := by
  let J := blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip
  intro k
  induction k with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul] using ae_abs_fromLinearGrowthLInf_sub_le_dist T x y
  | succ k ih =>
    have h_step := fun {t S : ℝ} (ht : t ∈ Set.Ico 0 T) (hS : S ∈ Set.Ioi 0) ↦
      abs_blackScholesMildRaw_sub_le_of_ae_time_bound hσ g hF_meas hF_bound hF_lip
        (aestronglyMeasurable_fromLinearGrowthLInf T (J^[k] x))
        (aestronglyMeasurable_fromLinearGrowthLInf T (J^[k] y))
        (ae_abs_fromLinearGrowthLInf_le_norm T (J^[k] x))
        (ae_abs_fromLinearGrowthLInf_le_norm T (J^[k] y)) k dist_nonneg ih ht hS
    filter_upwards [ae_mem_linearGrowthMeasure T,
      fromLinearGrowthLInf_blackScholesMildOp_ae β hσ hg_meas hg_bound hF_meas hF_bound hF_lip
        (J^[k] x),
      fromLinearGrowthLInf_blackScholesMildOp_ae β hσ hg_meas hg_bound hF_meas hF_bound hF_lip
        (J^[k] y)] with p hp h_x h_y
    simp only [Function.iterate_succ_apply']
    change |fromLinearGrowthLInf T (J (J^[k] x)) p.1 p.2 -
        fromLinearGrowthLInf T (J (J^[k] y)) p.1 p.2| ≤ _
    rw [h_x, h_y]
    exact h_step ⟨hp.1.1.le, hp.1.2⟩ hp.2

/-- Global weighted `L^∞` iterate bound:
`dist (J^[k] x) (J^[k] y) ≤ ((max L 0 * exp (max β 0 * T) * T)^k / k!) * dist x y`
for all `k : ℕ`. -/
lemma dist_iterate_blackScholesMildOp_le (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (k : ℕ) (x y : LinearGrowthLInf T) :
    dist ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] x)
        ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] y) ≤
      ((max L 0 * Real.exp (max β 0 * T) * T) ^ k / (k.factorial : ℝ)) * dist x y := by
  let J := blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip
  have hae : ∀ᵐ p ∂linearGrowthMeasure T,
      |fromLinearGrowthLInf T (J^[k] x) p.1 p.2 - fromLinearGrowthLInf T (J^[k] y) p.1 p.2| ≤
        ((max L 0 * Real.exp (max β 0 * T) * T) ^ k / (k.factorial : ℝ)) *
          dist x y * (1 + p.2) := by
    filter_upwards [ae_mem_linearGrowthMeasure T,
      ae_abs_fromLinearGrowthLInf_iterate_sub_le β hσ hg_meas hg_bound hF_meas hF_bound hF_lip
        x y k] with p hp h_it
    have h_mono : (max L 0 * Real.exp (max β 0 * T) * (T - p.1)) ^ k ≤
        (max L 0 * Real.exp (max β 0 * T) * T) ^ k := by
      refine pow_le_pow_left₀ (by have := hp.1.2; positivity) ?_ k
      exact mul_le_mul_of_nonneg_left (by linarith [hp.1.1]) (by positivity)
    have h1S : 0 ≤ 1 + p.2 := by linarith [mem_Ioi.mp hp.2]
    calc |fromLinearGrowthLInf T (J^[k] x) p.1 p.2 - fromLinearGrowthLInf T (J^[k] y) p.1 p.2|
        ≤ ((max L 0 * Real.exp (max β 0 * T) * (T - p.1)) ^ k / (k.factorial : ℝ)) *
            dist x y * (1 + p.2) := h_it
      _ ≤ ((max L 0 * Real.exp (max β 0 * T) * T) ^ k / (k.factorial : ℝ)) *
            dist x y * (1 + p.2) := by gcongr
  have h_dist := dist_toLinearGrowthLInf_le hae
    (memLp_top_div_one_add_fromLinearGrowthLInf T (J^[k] x))
    (memLp_top_div_one_add_fromLinearGrowthLInf T (J^[k] y))
  simp only [toLinearGrowthLInf_fromLinearGrowthLInf] at h_dist
  have h_nn : 0 ≤ ((max L 0 * Real.exp (max β 0 * T) * T) ^ k / (k.factorial : ℝ)) * dist x y := by
    have := hT.le; positivity
  rwa [max_eq_left h_nn] at h_dist

/-- Some iterate `J^[k]` with `k ≥ 1` of the Black–Scholes mild operator is a strict contraction
on `LinearGrowthLInf T`. -/
theorem contractingWith_iterate_blackScholesMildOp (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T)
    (hσ : σ ≠ 0) {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    ∃ k ≥ 1, ∃ θ : ℝ≥0, θ < 1 ∧
      ContractingWith θ
        ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k]) := by
  let c : ℝ := max L 0 * Real.exp (max β 0 * T) * T
  have h_tend := (Real.summable_pow_div_factorial c).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one)
  obtain ⟨k, hk_lt, hk_ge⟩ := (h_tend.and (eventually_ge_atTop 1)).exists
  have hc_nn : 0 ≤ c := by have := hT.le; positivity
  refine ⟨k, hk_ge, ⟨c ^ k / (k.factorial : ℝ), by positivity⟩, hk_lt, hk_lt,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  exact dist_iterate_blackScholesMildOp_le β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip k x y

/-- Strict non-equality contraction `dist (J^[k] x) (J^[k] y) < dist x y` for `x ≠ y`. -/
theorem lt_dist_iterate_of_ne_blackScholesMildOp (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T)
    (hσ : σ ≠ 0) {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    ∃ k ≥ 1, ∀ x y : LinearGrowthLInf T, x ≠ y →
      dist ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] x)
          ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] y) <
        dist x y := by
  obtain ⟨k, hk_ge, θ, hθ_lt, h_contract⟩ := contractingWith_iterate_blackScholesMildOp β hT hσ
    hg_meas hg_bound hF_meas hF_bound hF_lip
  refine ⟨k, hk_ge, fun x y hxy ↦ ?_⟩
  calc dist ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] x)
          ((blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip)^[k] y)
      ≤ (θ : ℝ) * dist x y := h_contract.dist_le_mul x y
    _ < 1 * dist x y := mul_lt_mul_of_pos_right hθ_lt (dist_pos.mpr hxy)
    _ = dist x y := one_mul _

/-- Existence and uniqueness of the fixed point of `blackScholesMildOp` in
`LinearGrowthLInf T`. -/
theorem existsUnique_fixedPoint_blackScholesMildOp (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T)
    (hσ : σ ≠ 0) {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    ∃! w : LinearGrowthLInf T,
      blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip w = w := by
  obtain ⟨k, _, θ, _, h_contract⟩ := contractingWith_iterate_blackScholesMildOp β hT hσ hg_meas
    hg_bound hF_meas hF_bound hF_lip
  exact ⟨h_contract.fixedPoint _, h_contract.isFixedPt_fixedPoint_iterate,
    fun w hw ↦ h_contract.fixedPoint_unique (Function.IsFixedPt.iterate hw k)⟩

/-- The unique fixed point of `blackScholesMildOp` in `LinearGrowthLInf T`. -/
noncomputable def blackScholesMildFixedPoint (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    LinearGrowthLInf T :=
  (existsUnique_fixedPoint_blackScholesMildOp β hT hσ hg_meas hg_bound hF_meas hF_bound
    hF_lip).choose

lemma blackScholesMildFixedPoint_spec (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip
        (blackScholesMildFixedPoint β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip) =
      blackScholesMildFixedPoint β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip :=
  (existsUnique_fixedPoint_blackScholesMildOp β hT hσ hg_meas hg_bound hF_meas hF_bound
    hF_lip).choose_spec.1

lemma blackScholesMildFixedPoint_eq (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    {w : LinearGrowthLInf T}
    (hw : blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip w = w) :
    w = blackScholesMildFixedPoint β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip :=
  (existsUnique_fixedPoint_blackScholesMildOp β hT hσ hg_meas hg_bound hF_meas hF_bound
    hF_lip).choose_spec.2 w hw

/-! ### Section 5: Canonical pointwise mild solution, well-posedness, and witness -/

/-- Canonical pointwise Black–Scholes mild solution on `[0, T] × (0, ∞)`, extending the
integral representative on `t < T` by `g S` at `t ≥ T`. -/
noncomputable def blackScholesMildSolution (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    (t S : ℝ) : ℝ :=
  if t < T then
    blackScholesMildRaw β σ T g F
      (fromLinearGrowthLInf T
        (blackScholesMildFixedPoint β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip))
      t S
  else g S

lemma blackScholesMildSolution_def (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    blackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip = fun t S ↦
      if t < T then
        blackScholesMildRaw β σ T g F
          (fromLinearGrowthLInf T
            (blackScholesMildFixedPoint β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip))
          t S
      else g S := by rfl

/-- Predicate asserting that `V : ℝ → ℝ → ℝ` is a measurable linear-growth pointwise mild
solution of the semilinear Black–Scholes problem on `[0, T] × (0, ∞)`. -/
def IsBlackScholesMildSolution (β σ T : ℝ) (g : ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ) : Prop :=
  AEStronglyMeasurable (fun p : ℝ × ℝ ↦ V p.1 p.2) (linearGrowthMeasure T) ∧
  (∃ C : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ S ∈ Set.Ioi 0, |V t S| ≤ C * (1 + S)) ∧
  (∀ t ∈ Set.Ico 0 T, ∀ S ∈ Set.Ioi 0, V t S = blackScholesMildRaw β σ T g F V t S) ∧
  (∀ S ∈ Set.Ioi 0, V T S = g S)

lemma isBlackScholesMildSolution_def :
    IsBlackScholesMildSolution = fun β σ T g F V ↦
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ V p.1 p.2) (linearGrowthMeasure T) ∧
      (∃ C : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ S ∈ Set.Ioi 0, |V t S| ≤ C * (1 + S)) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ S ∈ Set.Ioi 0, V t S = blackScholesMildRaw β σ T g F V t S) ∧
      (∀ S ∈ Set.Ioi 0, V T S = g S) := by rfl

@[grind =] lemma isBlackScholesMildSolution_iff (β σ T : ℝ) (g : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ) :
    IsBlackScholesMildSolution β σ T g F V ↔
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ V p.1 p.2) (linearGrowthMeasure T) ∧
      (∃ C : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ S ∈ Set.Ioi 0, |V t S| ≤ C * (1 + S)) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ S ∈ Set.Ioi 0, V t S = blackScholesMildRaw β σ T g F V t S) ∧
      (∀ S ∈ Set.Ioi 0, V T S = g S) := by rfl

/-- The canonical function `blackScholesMildSolution` satisfies `IsBlackScholesMildSolution`. -/
theorem isBlackScholesMildSolution_blackScholesMildSolution (β : ℝ) {σ T Cg CF L : ℝ}
    (hT : 0 < T) (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z)) {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    IsBlackScholesMildSolution β σ T g F
      (blackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip) := by
  let wStar := blackScholesMildFixedPoint β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip
  let uStar := fromLinearGrowthLInf T wStar
  let V := blackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip
  have h_fixed := blackScholesMildFixedPoint_spec β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip
  have h_ae_raw : (fun p : ℝ × ℝ ↦ uStar p.1 p.2) =ᵐ[linearGrowthMeasure T]
      fun p : ℝ × ℝ ↦ blackScholesMildRaw β σ T g F uStar p.1 p.2 := by
    have h1 := fromLinearGrowthLInf_blackScholesMildOp_ae β hσ hg_meas hg_bound hF_meas
      hF_bound hF_lip wStar
    change (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T
        (blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip wStar) p.1 p.2)
      =ᵐ[linearGrowthMeasure T] _ at h1
    dsimp only [wStar] at h1
    rw [h_fixed] at h1
    dsimp only [uStar, wStar]
    exact h1
  have h_ae_V : (fun p : ℝ × ℝ ↦ V p.1 p.2) =ᵐ[linearGrowthMeasure T]
      fun p : ℝ × ℝ ↦ blackScholesMildRaw β σ T g F uStar p.1 p.2 := by
    filter_upwards [ae_mem_linearGrowthMeasure T] with p hp
    dsimp only [V]
    simp only [blackScholesMildSolution, hp.1.2, ↓reduceIte]; rfl
  have h_u_V : (fun p : ℝ × ℝ ↦ uStar p.1 p.2) =ᵐ[linearGrowthMeasure T]
      fun p : ℝ × ℝ ↦ V p.1 p.2 :=
    h_ae_raw.trans h_ae_V.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (aestronglyMeasurable_blackScholesMildRaw hg_meas hF_meas hF_lip
      (aestronglyMeasurable_fromLinearGrowthLInf T wStar)).congr h_ae_V.symm
  · refine ⟨(max Cg 0 + (max CF 0 + max L 0 * max ‖wStar‖ 0) * T) * Real.exp (max β 0 * T),
      fun t ht S hS ↦ ?_⟩
    simp only [blackScholesMildSolution, ht.2, ↓reduceIte]
    exact abs_blackScholesMildRaw_le hσ hg_meas hg_bound hF_meas hF_bound hF_lip
      (aestronglyMeasurable_fromLinearGrowthLInf T wStar)
      (ae_abs_fromLinearGrowthLInf_le_norm T wStar) ht hS
  · intro t ht S hS
    simp only [blackScholesMildSolution, ht.2, ↓reduceIte]
    exact blackScholesMildRaw_congr_ae h_u_V ht.1 S
  · intro S _
    simp only [blackScholesMildSolution, lt_irrefl, ↓reduceIte]

/-- Pointwise uniqueness of linear-growth mild solutions on `[0, T] × (0, ∞)`. -/
theorem eq_of_isBlackScholesMildSolution {β σ T Cg CF L : ℝ} (hT : 0 < T) (hσ : σ ≠ 0)
    {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|)
    {V₁ V₂ : ℝ → ℝ → ℝ}
    (hV₁ : IsBlackScholesMildSolution β σ T g F V₁)
    (hV₂ : IsBlackScholesMildSolution β σ T g F V₂) :
    ∀ t ∈ Set.Icc 0 T, ∀ S ∈ Set.Ioi 0, V₁ t S = V₂ t S := by
  have to_fixed : ∀ {V : ℝ → ℝ → ℝ}, IsBlackScholesMildSolution β σ T g F V →
      ∃ w : LinearGrowthLInf T,
        (∀ᵐ p ∂linearGrowthMeasure T, fromLinearGrowthLInf T w p.1 p.2 = V p.1 p.2) ∧
        blackScholesMildOp β hσ hg_meas hg_bound hF_meas hF_bound hF_lip w = w := by
    intro V hV
    obtain ⟨hV_meas, ⟨C, hV_bd⟩, hV_eq, _⟩ := hV
    have hV_mem := memLp_top_div_one_add_of_pointwise_linear_growth hV_meas
      fun t ht S hS ↦ hV_bd t ⟨ht.1.le, ht.2⟩ S hS
    let w := toLinearGrowthLInf T V hV_mem
    have h_ae : (fun p : ℝ × ℝ ↦ fromLinearGrowthLInf T w p.1 p.2) =ᵐ[linearGrowthMeasure T]
        fun p ↦ V p.1 p.2 :=
      fromLinearGrowthLInf_toLinearGrowthLInf_ae T V hV_mem
    refine ⟨w, h_ae, ?_⟩
    rw [blackScholesMildOp_apply, toLinearGrowthLInf_def]
    refine MemLp.toLp_congr _ hV_mem ?_
    filter_upwards [ae_mem_linearGrowthMeasure T] with p hp
    have h_raw : blackScholesMildRaw β σ T g F (fromLinearGrowthLInf T w) p.1 p.2 =
        V p.1 p.2 := by
      rw [blackScholesMildRaw_congr_ae h_ae hp.1.1.le p.2]
      exact (hV_eq p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 hp.2).symm
    rw [h_raw]
  obtain ⟨w₁, h_ae₁, hw₁⟩ := to_fixed hV₁
  obtain ⟨w₂, h_ae₂, hw₂⟩ := to_fixed hV₂
  have hw_eq : w₁ = w₂ :=
    (blackScholesMildFixedPoint_eq β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip hw₁).trans
      (blackScholesMildFixedPoint_eq β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip hw₂).symm
  intro t ht S hS
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · exact (hV₁.2.2.2 S hS).trans (hV₂.2.2.2 S hS).symm
  · have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1, htT⟩
    rw [hV₁.2.2.1 t ht_Ico S hS, hV₂.2.2.1 t ht_Ico S hS,
      ← blackScholesMildRaw_congr_ae h_ae₁ ht.1 S, ← blackScholesMildRaw_congr_ae h_ae₂ ht.1 S,
      hw_eq]

/-- **Well-posedness of the Black–Scholes mild equation** under measurability, linear growth of
`g` and `F(·, ·, 0)`, and uniform Lipschitz continuity of `F` in its third argument. -/
theorem existsUnique_isBlackScholesMildSolution (β : ℝ) {σ T Cg CF L : ℝ} (hT : 0 < T)
    (hσ : σ ≠ 0) {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ CF * (1 + S))
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂, |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂|) :
    ∃ V : ℝ → ℝ → ℝ, IsBlackScholesMildSolution β σ T g F V ∧
      ∀ V' : ℝ → ℝ → ℝ, IsBlackScholesMildSolution β σ T g F V' →
        ∀ t ∈ Set.Icc 0 T, ∀ S ∈ Set.Ioi 0, V' t S = V t S :=
  ⟨blackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip,
    isBlackScholesMildSolution_blackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas hF_bound
      hF_lip,
    fun _ hV' ↦ eq_of_isBlackScholesMildSolution hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip hV'
      (isBlackScholesMildSolution_blackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas
        hF_bound hF_lip)⟩

/-- Specialization of mild well-posedness to jointly `(S, y)`-Lipschitz drivers with uniform
boundedness along `S = 1, y = 0`. -/
theorem existsUnique_isBlackScholesMildSolution_of_joint_lip (β : ℝ) {σ T Cg CF L : ℝ}
    (hT : 0 < T) (hσ : σ ≠ 0) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ Cg * (1 + z))
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y) (linearGrowthMeasure T))
    (hF_zero : ∀ t ∈ Set.Ioo 0 T, |F t 1 0| ≤ CF)
    (hF_lip : ∀ t ∈ Set.Ioo 0 T, ∀ S₁ ∈ Set.Ioi 0, ∀ S₂ ∈ Set.Ioi 0, ∀ y₁ y₂,
      |F t S₁ y₁ - F t S₂ y₂| ≤ L * (|S₁ - S₂| + |y₁ - y₂|)) :
    ∃ V : ℝ → ℝ → ℝ, IsBlackScholesMildSolution β σ T g F V ∧
      ∀ V' : ℝ → ℝ → ℝ, IsBlackScholesMildSolution β σ T g F V' →
        ∀ t ∈ Set.Icc 0 T, ∀ S ∈ Set.Ioi 0, V' t S = V t S := by
  have hF_bound : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0,
      |F t S 0| ≤ (max CF 0 + max L 0) * (1 + S) := by
    intro t ht S hS
    have hS1 : |S - 1| ≤ 1 + S := by
      have hS_pos : 0 < S := mem_Ioi.mp hS
      rw [abs_sub_le_iff]; constructor <;> linarith
    have h1S : 1 ≤ 1 + S := by linarith [mem_Ioi.mp hS]
    calc |F t S 0| ≤ |F t 1 0| + |F t S 0 - F t 1 0| := by
          simpa [add_comm] using abs_add_le (F t S 0 - F t 1 0) (F t 1 0)
      _ ≤ CF + L * (|S - 1| + |0 - 0|) :=
          add_le_add (hF_zero t ht) (hF_lip t ht S hS 1 one_pos 0 0)
      _ ≤ max CF 0 * (1 + S) + max L 0 * (1 + S) := by
          simp only [sub_self, abs_zero, add_zero]
          gcongr
          · exact (le_max_left CF 0).trans (le_mul_of_one_le_right (le_max_right CF 0) h1S)
          · exact le_max_left L 0
      _ = (max CF 0 + max L 0) * (1 + S) := by ring
  have hF_lip3 : ∀ t ∈ Set.Ioo 0 T, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂,
      |F t S y₁ - F t S y₂| ≤ L * |y₁ - y₂| := fun t ht S hS y₁ y₂ ↦ by
    simpa only [sub_self, abs_zero, zero_add] using hF_lip t ht S hS S hS y₁ y₂
  exact existsUnique_isBlackScholesMildSolution β hT hσ hg_meas hg_bound hF_meas hF_bound hF_lip3

/-- Non-vacuity witness: for `β = 0, σ = 1, T = 1, g(z) = 1, F(t, S, y) = y`, the explicit
function `V(t, S) = exp (-(1 - t))` is the unique mild solution on `[0, 1] × (0, ∞)`. -/
private theorem blackScholesMild_unit_witness :
    let g : ℝ → ℝ := fun _ ↦ 1
    let F : ℝ → ℝ → ℝ → ℝ := fun _ _ y ↦ y
    let V : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-(1 - t))
    IsBlackScholesMildSolution 0 1 1 g F V ∧
      ∀ V' : ℝ → ℝ → ℝ, IsBlackScholesMildSolution 0 1 1 g F V' →
        ∀ t ∈ Set.Icc 0 1, ∀ S ∈ Set.Ioi 0, V' t S = V t S := by
  intro g F V
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := aestronglyMeasurable_const
  have hg_bound : ∀ z ∈ Set.Ioi 0, |g z| ≤ 1 * (1 + z) := fun z hz ↦ by
    simp only [g, abs_one, one_mul]; linarith [mem_Ioi.mp hz]
  have hF_meas : ∀ y, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 p.2 y)
      (linearGrowthMeasure 1) := fun _ ↦ aestronglyMeasurable_const
  have hF_bound : ∀ t ∈ Set.Ioo 0 1, ∀ S ∈ Set.Ioi 0, |F t S 0| ≤ 0 * (1 + S) := fun _ _ _ _ ↦ by
    simp [F]
  have hF_lip : ∀ t ∈ Set.Ioo 0 1, ∀ S ∈ Set.Ioi 0, ∀ y₁ y₂,
      |F t S y₁ - F t S y₂| ≤ 1 * |y₁ - y₂| := fun _ _ _ _ _ _ ↦ by simp [F]
  have hV_sol : IsBlackScholesMildSolution 0 1 1 g F V := by
    refine ⟨?_, ⟨1, fun t ht S hS ↦ ?_⟩, fun t ht S hS ↦ ?_, fun S _ ↦ ?_⟩
    · exact (Real.continuous_exp.comp
        (continuous_const.sub continuous_fst).neg).aestronglyMeasurable
    · have hle : -(1 - t) ≤ 0 := by linarith [ht.2]
      have hexp : Real.exp (-(1 - t)) ≤ 1 := Real.exp_le_one_iff.mpr hle
      rw [abs_of_pos (Real.exp_pos _), one_mul]
      linarith [mem_Ioi.mp hS]
    · rw [blackScholesMildRaw_apply, blackScholesTerminalIntegral_apply,
        blackScholesSourceIntegral_apply]
      have h_term : ∫ z in Set.Ioi 0, bsKernel 0 1 (1 - t) S z * g z = 1 := by
        simpa only [g, mul_one] using
          integral_Ioi_bsKernel_eq_one (sub_pos.mpr ht.2) one_ne_zero hS
      have h_src_eq : ∫ u in Set.Ioo t 1, ∫ z in Set.Ioi 0,
            bsKernel 0 1 (u - t) S z * F u z (V u z) =
          ∫ u in Set.Ioo t 1, Real.exp (-(1 - u)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        simp only [F, V]
        rw [show (fun z ↦ bsKernel 0 1 (u - t) S z * Real.exp (-(1 - u))) =
            fun z ↦ Real.exp (-(1 - u)) * bsKernel 0 1 (u - t) S z from
          funext fun _ ↦ mul_comm _ _,
          integral_const_mul, integral_Ioi_bsKernel_eq_one (sub_pos.mpr hu.1) one_ne_zero hS,
          mul_one]
      have h_src_val : ∫ u in Set.Ioo t 1, Real.exp (-(1 - u)) = 1 - Real.exp (-(1 - t)) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.2.le]
        have hderiv : ∀ u ∈ Set.uIcc t 1,
            HasDerivAt (fun s ↦ Real.exp (-(1 - s))) (Real.exp (-(1 - u))) u := by
          intro u _
          have hlin : HasDerivAt (fun s ↦ -(1 - s)) 1 u :=
            (((hasDerivAt_id u).const_sub 1).neg).congr_deriv (by ring)
          simpa using hlin.exp
        have hint : IntervalIntegrable (fun u ↦ Real.exp (-(1 - u))) volume t 1 :=
          (Real.continuous_exp.comp
            (continuous_const.sub continuous_id).neg).intervalIntegrable t 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        simp
      rw [h_term, h_src_eq, h_src_val]
      simp only [V]; ring
    · simp [V, g]
  exact ⟨hV_sol, fun V' hV' ↦ eq_of_isBlackScholesMildSolution one_pos one_ne_zero hg_meas hg_bound
    hF_meas hF_bound hF_lip hV' hV_sol⟩

end PaperLib.BlackScholesMild
