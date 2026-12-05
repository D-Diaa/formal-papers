module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Density
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Morrey–Hölder Continuity, Weak-to-Uniform Compactness, Weak LSC, and Radon–Riesz on Intervals

One-dimensional Morrey–Hölder continuity (`1 ≤ p ≤ ∞`), Arzelà–Ascoli compactness of
`W^{1,p}(a, b) → C([a, b])` and `W^{2,p}(a, b) → C¹([a, b])` (`1 < p ≤ ∞`), Dunford–Pettis
weak-to-uniform/`L^q` convergence, weak sequential closedness of pointwise and obstacle constraints,
weak lower semicontinuity (component norms, continuous Nemytskii integral limit passage, and
non-autonomous weighted Dirichlet energies), Radon–Riesz in `H¹(a, b)` and `H²(a, b)`, failure of
compactness at `p = 1`, and active witnesses on `(0, 1)`.

## Main declarations

* `TauCeti.W1p.abs_intervalRepresentativeL_sub_le`,
  `TauCeti.W1p.holderWith_intervalRepresentativeL`,
  `TauCeti.W1p.lipschitzWith_intervalRepresentativeL_top`, `TauCeti.Wkp.norm_gradient_derivW1pL`,
  `TauCeti.Wkp.abs_derivIntervalRepresentativeL_sub_le`,
  `TauCeti.Wkp.holderWith_derivIntervalRepresentativeL`,
  `TauCeti.Wkp.lipschitzWith_derivIntervalRepresentativeL_top`: 1D Morrey–Hölder bounds.
* `TauCeti.W1p.isCompactOperator_intervalRepresentativeL`,
  `TauCeti.W1p.exists_subseq_tendsto_toWeakSpace_and_intervalRepresentativeL`,
  `TauCeti.Wkp.isCompactOperator_derivIntervalRepresentativeL`,
  `TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace_and_c1_interval`: embedding compactness.
* `TauCeti.W1p.isDunfordPettis_intervalRepresentativeL`,
  `TauCeti.W1p.tendsto_eLpNorm_value_sub_of_tendsto_toWeakSpace`,
  `TauCeti.Wkp.tendsto_c1_interval_of_tendsto_toWeakSpace`,
  `TauCeti.W1p.isWeakSeqClosed_intervalRepresentativeL_le_obstacle`,
  `TauCeti.Wkp.isWeakSeqClosed_derivIntervalRepresentativeL_le_obstacle`: Dunford–Pettis &
  weakly closed pointwise/obstacle constraints.
* `TauCeti.W1p.isWeakSeqLowerSemicontinuous_intervalIntegral_gradient_sq`,
  `TauCeti.W1p.tendsto_intervalIntegral_comp_intervalRepresentativeL`,
  `TauCeti.W1p.isWeakSeqLowerSemicontinuous_weightedDirichletEnergy`,
  `TauCeti.W1p.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_gradient`,
  `TauCeti.Wkp.tendsto_two_of_tendsto_toWeakSpace_of_tendsto_norm`: weak LSC & Radon–Riesz.
* `TauCeti.W1p.exists_bounded_seq_no_uniform_or_weak_subseq_one`,
  `TauCeti.W1p.not_isCompactOperator_intervalRepresentativeL_one`,
  `TauCeti.W1p.exists_oscillating_weak_tendsto_zero_not_strong_Ioo`,
  `TauCeti.W1p.exists_rpow_three_fourths_H1_not_W1top_Ioo`,
  `TauCeti.W1p.exists_value_ae_eq_ramp_H1_Ioo`, `TauCeti.Wkp.not_exists_two_ramp_H2_Ioo`:
  `p = 1` failure and active witnesses on `(0, 1)`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Private Helpers -/

private lemma tendsto_toWeakSpace_comp {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    {u : ℕ → E} {u₀ : E}
    (h : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (T (u n))) atTop (𝓝 (toWeakSpace ℝ F (T u₀))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h (f.comp T)

private lemma tendsto_toWeakSpace_lowerOrder {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} {v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ v₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ _ (Wkp.lowerOrder 1 (v n))) atTop
      (𝓝 (toWeakSpace ℝ _ (Wkp.lowerOrder 1 v₀))) := by
  have h := tendsto_toWeakSpace_comp
    (Wkp.lowerOrderL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := p) 1) hv
  rw [Wkp.lowerOrderL_apply] at h; exact h.congr fun _ ↦ by rw [Wkp.lowerOrderL_apply]

private lemma intervalRepresentativeL_apply_eq_of_ae {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hab : a < b) {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} {f : ℝ → ℝ} (hf : Continuous f)
    (hae : W1p.value u =ᵐ[volume.restrict (Ioo a b)] f) (t : Icc a b) :
    W1p.intervalRepresentativeL hab u t = f t.1 := by
  let w : C(Icc a b, ℝ) := ⟨fun x ↦ f x.1, hf.comp continuous_subtype_val⟩
  have heq : W1p.intervalRepresentativeL hab u = w :=
    (W1p.intervalRepresentativeL_eq_iff hab u w).mpr <| by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      simpa only [w, ContinuousMap.coe_mk,
        projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)] using hx
  exact congrArg (fun g : C(Icc a b, ℝ) ↦ g t) heq

/-! ### Section 1: One-Dimensional Morrey–Hölder Estimate on Bounded Intervals -/

section MorreyHolder

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma abs_intervalRepresentativeL_sub_le_of_le (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {x y : Icc a b} (hxy : x.1 ≤ y.1) :
    |W1p.intervalRepresentativeL hab u y - W1p.intervalRepresentativeL hab u x| ≤
      ‖W1p.gradient u‖ * |x.1 - y.1| ^ (1 - 1 / p.toReal) := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · obtain rfl : x = y := Subtype.ext heq
    simpa only [sub_self, abs_zero] using mul_nonneg (norm_nonneg _) (Real.rpow_nonneg le_rfl _)
  · have hsub : Ioo x.1 y.1 ⊆ Ioo a b := Ioo_subset_Ioo x.2.1 y.2.2
    have hfin : IsFiniteMeasure (volume.restrict (Ioo x.1 y.1)) :=
      Real.isFiniteMeasure_restrict_Ioo x.1 y.1
    have hmem : MemLp (W1p.gradient u : ℝ → ℝ) p (volume.restrict (Ioo x.1 y.1)) :=
      (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hvol : (volume.restrict (Ioo x.1 y.1) Set.univ ^ (1 - 1 / p.toReal)).toReal =
        |x.1 - y.1| ^ (1 - 1 / p.toReal) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    have hlp : (eLpNorm (W1p.gradient u : ℝ → ℝ) p (volume.restrict (Ioo x.1 y.1))).toReal ≤
        ‖W1p.gradient u‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
    calc |W1p.intervalRepresentativeL hab u y - W1p.intervalRepresentativeL hab u x|
        = ‖∫ s in Ioo x.1 y.1, W1p.gradient u s‖ := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
              W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u x y, Real.norm_eq_abs]
      _ ≤ ∫ s in Ioo x.1 y.1, ‖W1p.gradient u s‖ := norm_integral_le_integral_norm _
      _ ≤ (volume.restrict (Ioo x.1 y.1) Set.univ ^ (1 - 1 / p.toReal)).toReal *
            (eLpNorm (W1p.gradient u : ℝ → ℝ) p (volume.restrict (Ioo x.1 y.1))).toReal :=
            hmem.integral_norm_le_mul_eLpNorm Fact.out
      _ ≤ |x.1 - y.1| ^ (1 - 1 / p.toReal) * ‖W1p.gradient u‖ := by
            rw [hvol]; exact mul_le_mul_of_nonneg_left hlp (Real.rpow_nonneg (abs_nonneg _) _)
      _ = ‖W1p.gradient u‖ * |x.1 - y.1| ^ (1 - 1 / p.toReal) := mul_comm _ _

namespace TauCeti.W1p
/-- **First-order 1D Morrey–Hölder inequality (`1 ≤ p ≤ ∞`)**:
`|ũ(x) - ũ(y)| ≤ ‖u'‖_{L^p(a, b)} |x - y|^{1 - 1/p}` for all `x, y ∈ [a, b]`. -/
theorem abs_intervalRepresentativeL_sub_le (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (x y : Icc a b) :
    |W1p.intervalRepresentativeL hab u x - W1p.intervalRepresentativeL hab u y| ≤
      ‖W1p.gradient u‖ * |x.1 - y.1| ^ (1 - 1 / p.toReal) := by
  rcases le_total x.1 y.1 with hxy | hyx
  · rw [abs_sub_comm]; exact abs_intervalRepresentativeL_sub_le_of_le hab u hxy
  · rw [abs_sub_comm x.1 y.1]; exact abs_intervalRepresentativeL_sub_le_of_le hab u hyx

/-- **Hölder continuity of `W1p.intervalRepresentativeL hab u` (`1 ≤ p ≤ ∞`).** -/
theorem holderWith_intervalRepresentativeL (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    HolderWith ‖W1p.gradient u‖₊ (Real.toNNReal (1 - 1 / p.toReal))
      (W1p.intervalRepresentativeL hab u) := fun x y ↦ by
  have hr : 0 ≤ 1 - 1 / p.toReal := ENNReal.one_sub_one_div_toReal_nonneg Fact.out
  rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hr,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (W1p.abs_intervalRepresentativeL_sub_le hab u x y)

/-- **Lipschitz continuity of `W1p.intervalRepresentativeL hab u` at `p = ∞`.** -/
theorem lipschitzWith_intervalRepresentativeL_top (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤) :
    LipschitzWith ‖W1p.gradient u‖₊ (W1p.intervalRepresentativeL hab u) := by
  have h := W1p.holderWith_intervalRepresentativeL hab u
  have hexp : Real.toNNReal (1 - 1 / (⊤ : ℝ≥0∞).toReal) = 1 := by simp
  rw [hexp, holderWith_one] at h; exact h
end TauCeti.W1p

private lemma norm_apply_one_eq_opNorm (A : ℝ →L[ℝ] ℝ) : ‖A 1‖ = ‖A‖ :=
  le_antisymm (by simpa only [norm_one, mul_one] using A.le_opNorm (1 : ℝ))
    (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun v ↦ by
      have hv : A v = v • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A v (1 : ℝ)
      rw [hv, norm_smul, mul_comm])

namespace TauCeti.Wkp
/-- In 1D, `‖W1p.gradient (Wkp.derivW1pL a b p u)‖ = ‖Wkp.iteratedGradient 1 u‖`. -/
theorem norm_gradient_derivW1pL (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ‖W1p.gradient (Wkp.derivW1pL a b p u)‖ = ‖Wkp.iteratedGradient 1 u‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Wkp.gradient_derivW1pL_ae u] with x hx
  rw [hx, ← ofReal_norm, ← ofReal_norm, norm_apply_one_eq_opNorm]

/-- **Second-order 1D Morrey–Hölder inequality (`1 ≤ p ≤ ∞`)**. -/
theorem abs_derivIntervalRepresentativeL_sub_le (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (x y : Icc a b) :
    |Wkp.derivIntervalRepresentativeL hab u x - Wkp.derivIntervalRepresentativeL hab u y| ≤
      ‖Wkp.iteratedGradient 1 u‖ * |x.1 - y.1| ^ (1 - 1 / p.toReal) := by
  rw [Wkp.derivIntervalRepresentativeL_def, ← Wkp.norm_gradient_derivW1pL u]
  exact W1p.abs_intervalRepresentativeL_sub_le hab (Wkp.derivW1pL a b p u) x y

/-- **Hölder continuity of `Wkp.derivIntervalRepresentativeL hab u` (`1 ≤ p ≤ ∞`).** -/
theorem holderWith_derivIntervalRepresentativeL (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    HolderWith ‖Wkp.iteratedGradient 1 u‖₊ (Real.toNNReal (1 - 1 / p.toReal))
      (Wkp.derivIntervalRepresentativeL hab u) := by
  have hnn : ‖W1p.gradient (Wkp.derivW1pL a b p u)‖₊ = ‖Wkp.iteratedGradient 1 u‖₊ :=
    Subtype.ext (Wkp.norm_gradient_derivW1pL u)
  rw [Wkp.derivIntervalRepresentativeL_def, ← hnn]
  exact W1p.holderWith_intervalRepresentativeL hab (Wkp.derivW1pL a b p u)

/-- **Lipschitz continuity of `Wkp.derivIntervalRepresentativeL hab u` at `p = ∞`.** -/
theorem lipschitzWith_derivIntervalRepresentativeL_top (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ ⊤ 2) :
    LipschitzWith ‖Wkp.iteratedGradient 1 u‖₊ (Wkp.derivIntervalRepresentativeL hab u) := by
  have hnn : ‖W1p.gradient (Wkp.derivW1pL a b ⊤ u)‖₊ = ‖Wkp.iteratedGradient 1 u‖₊ :=
    Subtype.ext (Wkp.norm_gradient_derivW1pL u)
  rw [Wkp.derivIntervalRepresentativeL_def, ← hnn]
  exact W1p.lipschitzWith_intervalRepresentativeL_top hab (Wkp.derivW1pL a b ⊤ u)
end TauCeti.Wkp
end MorreyHolder

/-! ### Section 2: Compactness of Continuous-Representative Embeddings -/

section EmbeddingCompactness
variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma one_sub_one_div_toReal_pos (hp : 1 < p) : 0 < 1 - 1 / p.toReal := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · simp
  · have hp1 : (1 : ℝ) < p.toReal := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hp
    linarith [(div_lt_one (zero_lt_one.trans hp1)).mpr hp1]

namespace TauCeti.W1p
/-- **Compactness of `W1p.intervalRepresentativeL hab : W^{1,p}(a, b) →L[ℝ] C([a, b], ℝ)`**
for `a < b` and `1 < p ≤ ∞`. -/
theorem isCompactOperator_intervalRepresentativeL (hp : 1 < p) (hab : a < b) :
    IsCompactOperator (W1p.intervalRepresentativeL (p := p) hab) := by
  set R₀ := W1p.intervalRepresentativeL (p := p) hab
  set B : Set (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) := closedBall 0 1
  set α : ℝ := 1 - 1 / p.toReal; have hα : 0 < α := one_sub_one_div_toReal_pos hp
  refine (isCompactOperator_iff_image_closedBall_subset_compact R₀.toLinearMap zero_lt_one).mpr
    ⟨closure (Set.range fun u : B ↦ R₀ u.1), ?_,
      fun _ ⟨u, hu, hru⟩ ↦ hru ▸ subset_closure ⟨⟨u, hu⟩, rfl⟩⟩
  refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ fun x ↦
    ⟨closedBall (0 : ℝ) ‖R₀‖, isCompact_closedBall 0 ‖R₀‖, fun u ↦ by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖R₀‖ * ‖u.1‖ ≤ ‖R₀‖ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp u.2) (norm_nonneg _)
      exact ((R₀ u.1).norm_coe_le_norm x).trans ((R₀.le_opNorm u.1).trans h1)⟩
  have hmod : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne'] using (Real.continuous_rpow_const hα.le).tendsto 0
  refine Metric.equicontinuous_of_continuity_modulus (fun r : ℝ ↦ r ^ α) hmod _ fun x y u ↦ ?_
  have hu : ‖W1p.gradient u.1‖ ≤ 1 :=
    (W1p.norm_gradient_le u.1).trans (mem_closedBall_zero_iff.mp u.2)
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
  exact (W1p.abs_intervalRepresentativeL_sub_le hab u.1 x y).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg (abs_nonneg _) α))

/-- Every bounded set in `W^{1,p}(a, b)` (`1 < p ≤ ∞`) has compact image closure in `C([a, b])`. -/
theorem isCompact_closure_image_intervalRepresentativeL (hp : 1 < p) (hab : a < b)
    {s : Set (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)} (hs : IsBounded s) :
    IsCompact (closure (W1p.intervalRepresentativeL hab '' s)) := by
  obtain ⟨K, hK, hsub⟩ :=
    (W1p.isCompactOperator_intervalRepresentativeL hp hab).image_subset_compact_of_bounded hs
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)

/-- Every bounded sequence in `W^{1,p}(a, b)` (`1 < p ≤ ∞`) has a uniformly convergent subseq. -/
theorem exists_subseq_tendsto_intervalRepresentativeL (hp : 1 < p) (hab : a < b)
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hu : IsBounded (range u)) :
    ∃ (g : C(Icc a b, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ W1p.intervalRepresentativeL hab (u (φ k))) atTop (𝓝 g) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu
  exact (W1p.isCompactOperator_intervalRepresentativeL hp hab).exists_subseq_tendsto
    fun n ↦ hR (u n) (mem_range_self n)

/-- **Weak-and-uniform subsequence extraction in `W^{1,p}(a, b)` (`1 < p < ∞`).** -/
theorem exists_subseq_tendsto_toWeakSpace_and_intervalRepresentativeL (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hab : a < b) {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : IsBounded (range u)) :
    ∃ (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (u (φ k))) atTop (𝓝 (toWeakSpace ℝ _ u₀)) ∧
      Tendsto (fun k ↦ W1p.intervalRepresentativeL hab (u (φ k))) atTop
        (𝓝 (W1p.intervalRepresentativeL hab u₀)) := by
  obtain ⟨u₀, φ, hφ, hweak⟩ := W1p.exists_subseq_tendsto_toWeakSpace hp hp_top hu
  exact ⟨u₀, φ, hφ, hweak, ContinuousLinearMap.isDunfordPettis_def.mp
    (W1p.isCompactOperator_intervalRepresentativeL hp hab).isDunfordPettis hweak⟩
end TauCeti.W1p

namespace TauCeti.Wkp
/-- **Compactness of `Wkp.derivIntervalRepresentativeL hab : W^{2,p}(a, b) →L[ℝ] C([a, b], ℝ)`**
for `a < b` and `1 < p ≤ ∞`. -/
theorem isCompactOperator_derivIntervalRepresentativeL (hp : 1 < p) (hab : a < b) :
    IsCompactOperator (Wkp.derivIntervalRepresentativeL (p := p) hab) := by
  have hcomp : Wkp.derivIntervalRepresentativeL (p := p) hab =
      (W1p.intervalRepresentativeL hab).comp (Wkp.derivW1pL a b p) :=
    ContinuousLinearMap.ext fun u ↦ Wkp.derivIntervalRepresentativeL_def hab u
  rw [hcomp]
  exact (W1p.isCompactOperator_intervalRepresentativeL hp hab).comp_clm (Wkp.derivW1pL a b p)

/-- **Weak-and-`C¹` subsequence extraction in `W^{2,p}(a, b)` (`1 < p < ∞`).** -/
theorem exists_subseq_tendsto_toWeakSpace_and_c1_interval (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hab : a < b) {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hv : IsBounded (range v)) :
    ∃ (v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (v (φ k))) atTop (𝓝 (toWeakSpace ℝ _ v₀)) ∧
      Tendsto (fun k ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (v (φ k)))) atTop
        (𝓝 (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v₀))) ∧
      Tendsto (fun k ↦ Wkp.derivIntervalRepresentativeL hab (v (φ k))) atTop
        (𝓝 (Wkp.derivIntervalRepresentativeL hab v₀)) := by
  obtain ⟨v₀, φ, hφ, hweak⟩ := Wkp.exists_subseq_tendsto_toWeakSpace hp hp_top 2 hv
  exact ⟨v₀, φ, hφ, hweak,
    ContinuousLinearMap.isDunfordPettis_def.mp
      (W1p.isCompactOperator_intervalRepresentativeL hp hab).isDunfordPettis
      (tendsto_toWeakSpace_lowerOrder hweak),
    ContinuousLinearMap.isDunfordPettis_def.mp
      (Wkp.isCompactOperator_derivIntervalRepresentativeL hp hab).isDunfordPettis hweak⟩
end TauCeti.Wkp
end EmbeddingCompactness

/-! ### Section 3: Dunford–Pettis Weak-to-Uniform Convergence and Weakly Closed Constraints -/

section WeakToUniformAndConstraints
variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.W1p
/-- `W1p.intervalRepresentativeL hab` is Dunford–Pettis for `1 < p ≤ ∞`. -/
theorem isDunfordPettis_intervalRepresentativeL (hp : 1 < p) (hab : a < b) :
    (W1p.intervalRepresentativeL (p := p) hab).IsDunfordPettis :=
  (W1p.isCompactOperator_intervalRepresentativeL hp hab).isDunfordPettis

/-- **Weak-to-uniform convergence in `W^{1,p}(a, b)` (`1 < p ≤ ∞`).** -/
theorem tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace (hp : 1 < p) (hab : a < b)
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ W1p.intervalRepresentativeL hab (u n)) atTop
      (𝓝 (W1p.intervalRepresentativeL hab u₀)) :=
  ContinuousLinearMap.isDunfordPettis_def.mp
    (W1p.isDunfordPettis_intervalRepresentativeL hp hab) hu

/-- **Weak-to-`L^q` convergence across all `0 ≤ q ≤ ∞` (`1 < p ≤ ∞`).** -/
theorem tendsto_eLpNorm_value_sub_of_tendsto_toWeakSpace (hp : 1 < p) (hab : a < b)
    (q : ℝ≥0∞) {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ W1p.value (u n) t - W1p.value u₀ t) q
      (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  have hnorm0 := tendsto_iff_norm_sub_tendsto_zero.mp
    (W1p.tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace hp hab hu)
  set C : ℝ≥0∞ := (volume.restrict (Ioo a b) Set.univ) ^ q.toReal⁻¹
  have hC_top : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hrhs : Tendsto (fun n ↦ C * ENNReal.ofReal
      ‖W1p.intervalRepresentativeL hab (u n) - W1p.intervalRepresentativeL hab u₀‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0)
        (Or.inr hC_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ bot_le) fun n ↦
    eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (u n),
    W1p.value_ae_eq_intervalRepresentativeL hab u₀] with t htn ht0
  rw [htn, ht0]
  exact (W1p.intervalRepresentativeL hab (u n) -
    W1p.intervalRepresentativeL hab u₀).norm_coe_le_norm (projIcc a b hab.le t)

/-- **Weak-to-strong `L^p(a, b)` convergence (`1 < p ≤ ∞`).** -/
theorem tendsto_value_of_tendsto_toWeakSpace (hp : 1 < p) (hab : a < b)
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 (W1p.value u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have htoReal : Tendsto (fun n ↦ (eLpNorm (fun t ↦ W1p.value (u n) t - W1p.value u₀ t) p
      (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (W1p.tendsto_eLpNorm_value_sub_of_tendsto_toWeakSpace hp hab p hu)
  exact htoReal.congr fun n ↦ by
    rw [Lp.norm_def]; congr 1; exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm

/-- **Weak-to-`L²` interval-integral convergence (`1 < p ≤ ∞`, in particular `p = 2`).** -/
theorem tendsto_intervalIntegral_abs_value_sub_sq_of_tendsto_toWeakSpace (hp : 1 < p)
    (hab : a < b) {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ ∫ t in a..b, |W1p.value (u n) t - W1p.value u₀ t| ^ 2) atTop (𝓝 0) := by
  have hnorm0 : Tendsto (fun n ↦ (b - a) *
      ‖W1p.intervalRepresentativeL hab (u n) - W1p.intervalRepresentativeL hab u₀‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp
      (W1p.tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace hp hab hu)).pow 2).const_mul _
  refine squeeze_zero (fun _ ↦ intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
    (fun n ↦ ?_) hnorm0
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  set d := W1p.intervalRepresentativeL hab (u n) - W1p.intervalRepresentativeL hab u₀
  have hcongr : (fun t ↦ |W1p.value (u n) t - W1p.value u₀ t| ^ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ |d (projIcc a b hab.le t)| ^ 2 := by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (u n),
      W1p.value_ae_eq_intervalRepresentativeL hab u₀] with t htn ht0
    rw [htn, ht0, ContinuousMap.sub_apply]
  rw [MeasureTheory.integral_congr_ae hcongr]
  have hbound : ∫ t in Ioo a b, |d (projIcc a b hab.le t)| ^ 2 ≤ ∫ _t in Ioo a b, ‖d‖ ^ 2 :=
    setIntegral_mono_on
      ((((d.continuous.comp continuous_projIcc).abs).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun _ _ ↦ pow_le_pow_left₀ (abs_nonneg _) (d.norm_coe_le_norm _) 2
  simpa only [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hbound

/-- **Weak-to-pointwise evaluation in `W^{1,p}(a, b)` for all `1 ≤ p ≤ ∞`.** -/
theorem tendsto_intervalRepresentativeL_apply_of_tendsto_toWeakSpace (hab : a < b)
    (t₀ : Icc a b) {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ W1p.intervalRepresentativeL hab (u n) t₀) atTop
      (𝓝 (W1p.intervalRepresentativeL hab u₀ t₀)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
    ((ContinuousMap.evalCLM ℝ t₀).comp (W1p.intervalRepresentativeL hab))

/-- Pointwise closed constraints `{u | ũ(t₀) ∈ K}` are sequentially weakly closed (`1 ≤ p ≤ ∞`). -/
theorem isWeakSeqClosed_intervalRepresentativeL_eval_mem (hab : a < b) (t₀ : Icc a b)
    {K : Set ℝ} (hK : IsClosed K) : IsWeakSeqClosed
      {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p | W1p.intervalRepresentativeL hab u t₀ ∈ K} :=
  isWeakSeqClosed_iff.mpr fun _ _ hu hlim ↦ hK.mem_of_tendsto
    (W1p.tendsto_intervalRepresentativeL_apply_of_tendsto_toWeakSpace hab t₀ hlim)
    (Eventually.of_forall hu)

/-- Pointwise hyperplanes `{u | ũ(t₀) = c}` are sequentially weakly closed (`1 ≤ p ≤ ∞`). -/
theorem isWeakSeqClosed_intervalRepresentativeL_eval_eq (hab : a < b) (t₀ : Icc a b) (c : ℝ) :
    IsWeakSeqClosed {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      W1p.intervalRepresentativeL hab u t₀ = c} :=
  W1p.isWeakSeqClosed_intervalRepresentativeL_eval_mem hab t₀ isClosed_singleton

/-- Pointwise upper obstacles `{u | ũ(t₀) ≤ c}` are sequentially weakly closed (`1 ≤ p ≤ ∞`). -/
theorem isWeakSeqClosed_intervalRepresentativeL_eval_le (hab : a < b) (t₀ : Icc a b) (c : ℝ) :
    IsWeakSeqClosed {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      W1p.intervalRepresentativeL hab u t₀ ≤ c} :=
  W1p.isWeakSeqClosed_intervalRepresentativeL_eval_mem hab t₀ isClosed_Iic

/-- Pointwise lower obstacles `{u | c ≤ ũ(t₀)}` are sequentially weakly closed (`1 ≤ p ≤ ∞`). -/
theorem isWeakSeqClosed_intervalRepresentativeL_eval_ge (hab : a < b) (t₀ : Icc a b) (c : ℝ) :
    IsWeakSeqClosed {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      c ≤ W1p.intervalRepresentativeL hab u t₀} :=
  W1p.isWeakSeqClosed_intervalRepresentativeL_eval_mem hab t₀ isClosed_Ici

/-- Arbitrary upper obstacle sets `{u | ∀ t, ũ(t) ≤ ψ t}` are sequentially weakly closed. -/
theorem isWeakSeqClosed_intervalRepresentativeL_le_obstacle (hab : a < b) (ψ : Icc a b → ℝ) :
    IsWeakSeqClosed {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      ∀ t : Icc a b, W1p.intervalRepresentativeL hab u t ≤ ψ t} :=
  isWeakSeqClosed_iff.mpr fun _ _ hu hlim t ↦ isWeakSeqClosed_iff.mp
    (W1p.isWeakSeqClosed_intervalRepresentativeL_eval_le hab t (ψ t)) (fun n ↦ hu n t) hlim

/-- Arbitrary lower obstacle sets `{u | ∀ t, ψ t ≤ ũ(t)}` are sequentially weakly closed. -/
theorem isWeakSeqClosed_intervalRepresentativeL_ge_obstacle (hab : a < b) (ψ : Icc a b → ℝ) :
    IsWeakSeqClosed {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p |
      ∀ t : Icc a b, ψ t ≤ W1p.intervalRepresentativeL hab u t} :=
  isWeakSeqClosed_iff.mpr fun _ _ hu hlim t ↦ isWeakSeqClosed_iff.mp
    (W1p.isWeakSeqClosed_intervalRepresentativeL_eval_ge hab t (ψ t)) (fun n ↦ hu n t) hlim
end TauCeti.W1p

namespace TauCeti.Wkp
/-- `Wkp.derivIntervalRepresentativeL hab` is Dunford–Pettis for `1 < p ≤ ∞`. -/
theorem isDunfordPettis_derivIntervalRepresentativeL (hp : 1 < p) (hab : a < b) :
    (Wkp.derivIntervalRepresentativeL (p := p) hab).IsDunfordPettis :=
  (Wkp.isCompactOperator_derivIntervalRepresentativeL hp hab).isDunfordPettis

/-- **Weak-to-`C¹` uniform convergence in `W^{2,p}(a, b)` (`1 < p ≤ ∞`).** -/
theorem tendsto_c1_interval_of_tendsto_toWeakSpace (hp : 1 < p) (hab : a < b)
    {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} {v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ v₀))) :
    Tendsto (fun n ↦ W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 (v n))) atTop
        (𝓝 (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v₀))) ∧
      Tendsto (fun n ↦ Wkp.derivIntervalRepresentativeL hab (v n)) atTop
        (𝓝 (Wkp.derivIntervalRepresentativeL hab v₀)) :=
  ⟨W1p.tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace hp hab
      (tendsto_toWeakSpace_lowerOrder hv),
    ContinuousLinearMap.isDunfordPettis_def.mp
      (Wkp.isDunfordPettis_derivIntervalRepresentativeL hp hab) hv⟩

/-- **Weak-to-pointwise derivative evaluation in `W^{2,p}(a, b)` for all `1 ≤ p ≤ ∞`.** -/
theorem tendsto_derivIntervalRepresentativeL_apply_of_tendsto_toWeakSpace (hab : a < b)
    (t₀ : Icc a b) {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    {v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ v₀))) :
    Tendsto (fun n ↦ Wkp.derivIntervalRepresentativeL hab (v n) t₀) atTop
      (𝓝 (Wkp.derivIntervalRepresentativeL hab v₀ t₀)) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv
    ((ContinuousMap.evalCLM ℝ t₀).comp (Wkp.derivIntervalRepresentativeL hab))

/-- Pointwise closed derivative constraints `{v | ṽ'(t₀) ∈ K}` are sequentially weakly closed. -/
theorem isWeakSeqClosed_derivIntervalRepresentativeL_eval_mem (hab : a < b) (t₀ : Icc a b)
    {K : Set ℝ} (hK : IsClosed K) : IsWeakSeqClosed
      {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 | Wkp.derivIntervalRepresentativeL hab v t₀ ∈ K} :=
  isWeakSeqClosed_iff.mpr fun _ _ hv hlim ↦ hK.mem_of_tendsto
    (Wkp.tendsto_derivIntervalRepresentativeL_apply_of_tendsto_toWeakSpace hab t₀ hlim)
    (Eventually.of_forall hv)

/-- Pointwise derivative hyperplanes `{v | ṽ'(t₀) = c}` are sequentially weakly closed. -/
theorem isWeakSeqClosed_derivIntervalRepresentativeL_eval_eq (hab : a < b) (t₀ : Icc a b)
    (c : ℝ) : IsWeakSeqClosed {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 |
      Wkp.derivIntervalRepresentativeL hab v t₀ = c} :=
  Wkp.isWeakSeqClosed_derivIntervalRepresentativeL_eval_mem hab t₀ isClosed_singleton

/-- Pointwise derivative upper obstacles `{v | ṽ'(t₀) ≤ c}` are sequentially weakly closed. -/
theorem isWeakSeqClosed_derivIntervalRepresentativeL_eval_le (hab : a < b) (t₀ : Icc a b)
    (c : ℝ) : IsWeakSeqClosed {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 |
      Wkp.derivIntervalRepresentativeL hab v t₀ ≤ c} :=
  Wkp.isWeakSeqClosed_derivIntervalRepresentativeL_eval_mem hab t₀ isClosed_Iic

/-- Pointwise derivative lower obstacles `{v | c ≤ ṽ'(t₀)}` are sequentially weakly closed. -/
theorem isWeakSeqClosed_derivIntervalRepresentativeL_eval_ge (hab : a < b) (t₀ : Icc a b)
    (c : ℝ) : IsWeakSeqClosed {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 |
      c ≤ Wkp.derivIntervalRepresentativeL hab v t₀} :=
  Wkp.isWeakSeqClosed_derivIntervalRepresentativeL_eval_mem hab t₀ isClosed_Ici

/-- Arbitrary derivative upper obstacles `{v | ∀ t, ṽ'(t) ≤ ψ t}` are weakly seq closed. -/
theorem isWeakSeqClosed_derivIntervalRepresentativeL_le_obstacle (hab : a < b)
    (ψ : Icc a b → ℝ) : IsWeakSeqClosed {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 |
      ∀ t : Icc a b, Wkp.derivIntervalRepresentativeL hab v t ≤ ψ t} :=
  isWeakSeqClosed_iff.mpr fun _ _ hv hlim t ↦ isWeakSeqClosed_iff.mp
    (Wkp.isWeakSeqClosed_derivIntervalRepresentativeL_eval_le hab t (ψ t)) (fun n ↦ hv n t) hlim

/-- Arbitrary derivative lower obstacles `{v | ∀ t, ψ t ≤ ṽ'(t)}` are weakly seq closed. -/
theorem isWeakSeqClosed_derivIntervalRepresentativeL_ge_obstacle (hab : a < b)
    (ψ : Icc a b → ℝ) : IsWeakSeqClosed {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 |
      ∀ t : Icc a b, ψ t ≤ Wkp.derivIntervalRepresentativeL hab v t} :=
  isWeakSeqClosed_iff.mpr fun _ _ hv hlim t ↦ isWeakSeqClosed_iff.mp
    (Wkp.isWeakSeqClosed_derivIntervalRepresentativeL_eval_ge hab t (ψ t)) (fun n ↦ hv n t) hlim
end TauCeti.Wkp

end WeakToUniformAndConstraints

/-! ### Section 4: Weak Lower Semicontinuity, Non-Autonomous Energies, and Radon–Riesz -/

section WeakLSCAndRadonRiesz

private lemma isWeakSeqLowerSemicontinuous_comp_clm {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {φ : F → EReal}
    (hφ : IsWeakSeqLowerSemicontinuous φ) (T : E →L[ℝ] F) :
    IsWeakSeqLowerSemicontinuous (fun x ↦ φ (T x)) :=
  isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hlim ↦
    isWeakSeqLowerSemicontinuous_iff.mp hφ (tendsto_toWeakSpace_comp T hlim)

private lemma tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_hilbert {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u : ℕ → H} {u₀ : H}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)))
    (hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u₀‖)) : Tendsto u atTop (𝓝 u₀) := by
  have hinner : Tendsto (fun n ↦ ⟪u₀, u n⟫_ℝ) atTop (𝓝 ⟪u₀, u₀⟫_ℝ) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak (innerSL ℝ u₀)
  have hsq : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) := by
    have h0 := ((hnorm.pow 2).sub ((hinner.const_mul 2).trans
      (by rw [real_inner_self_eq_norm_sq]))).add (tendsto_const_nhds (x := ‖u₀‖ ^ 2))
    rw [show ‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2 = 0 by ring] at h0
    exact h0.congr fun n ↦ by rw [norm_sub_sq_real, real_inner_comm]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma tendsto_of_sq_add_sq {a b c : ℕ → ℝ} {a₀ b₀ c₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hc : ∀ n, 0 ≤ c n) (hc₀ : 0 ≤ c₀)
    (heq : ∀ n, a n ^ 2 = b n ^ 2 + c n ^ 2) (heq₀ : a₀ ^ 2 = b₀ ^ 2 + c₀ ^ 2) :
    Tendsto c atTop (𝓝 c₀) := by
  have hsq : Tendsto (fun n ↦ c n ^ 2) atTop (𝓝 (c₀ ^ 2)) := by
    have h := (ha.pow 2).sub (hb.pow 2)
    rw [show a₀ ^ 2 - b₀ ^ 2 = c₀ ^ 2 by linarith] at h
    exact h.congr fun n ↦ by linarith [heq n]
  simpa only [Function.comp_def, Real.sqrt_sq (hc _), Real.sqrt_sq hc₀] using
    (Real.continuous_sqrt.tendsto _).comp hsq

section W1pComponentNormLSC
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.W1p
/-- `u ↦ (‖W1p.value u‖ : EReal)` is sequentially weakly lower semicontinuous (`1 ≤ p ≤ ∞`). -/
theorem isWeakSeqLowerSemicontinuous_norm_value :
    IsWeakSeqLowerSemicontinuous (fun u : W1p mu Omega p ↦ (‖W1p.value u‖ : EReal)) := by
  simpa only [W1p.valueL_apply] using isWeakSeqLowerSemicontinuous_comp_clm
    isWeakSeqLowerSemicontinuous_norm (W1p.valueL (mu := mu) (Omega := Omega) (p := p))

/-- `u ↦ ((‖W1p.value u‖ ^ 2 : ℝ) : EReal)` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_norm_value_sq :
    IsWeakSeqLowerSemicontinuous (fun u : W1p mu Omega p ↦ ((‖W1p.value u‖ ^ 2 : ℝ) : EReal)) := by
  simpa only [W1p.valueL_apply, Real.rpow_two] using isWeakSeqLowerSemicontinuous_comp_clm
    (isWeakSeqLowerSemicontinuous_rpow_norm (p := 2) (by norm_num))
    (W1p.valueL (mu := mu) (Omega := Omega) (p := p))

/-- `u ↦ (‖W1p.gradient u‖ : EReal)` is sequentially weakly lower semicontinuous (`1 ≤ p ≤ ∞`). -/
theorem isWeakSeqLowerSemicontinuous_norm_gradient :
    IsWeakSeqLowerSemicontinuous (fun u : W1p mu Omega p ↦ (‖W1p.gradient u‖ : EReal)) := by
  simpa only [W1p.gradientL_apply] using isWeakSeqLowerSemicontinuous_comp_clm
    isWeakSeqLowerSemicontinuous_norm (W1p.gradientL (mu := mu) (Omega := Omega) (p := p))

/-- `u ↦ ((‖W1p.gradient u‖ ^ 2 : ℝ) : EReal)` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_norm_gradient_sq :
    IsWeakSeqLowerSemicontinuous
      (fun u : W1p mu Omega p ↦ ((‖W1p.gradient u‖ ^ 2 : ℝ) : EReal)) := by
  simpa only [W1p.gradientL_apply, Real.rpow_two] using isWeakSeqLowerSemicontinuous_comp_clm
    (isWeakSeqLowerSemicontinuous_rpow_norm (p := 2) (by norm_num))
    (W1p.gradientL (mu := mu) (Omega := Omega) (p := p))
end TauCeti.W1p
end W1pComponentNormLSC

section WkpComponentNormLSC
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TauCeti.Wkp
/-- `v ↦ (‖Wkp.iteratedGradient k v‖ : EReal)` is sequentially weakly lower semicontinuous. -/
theorem isWeakSeqLowerSemicontinuous_norm_iteratedGradient (k : ℕ) :
    IsWeakSeqLowerSemicontinuous
      (fun v : Wkp mu Omega p (k + 1) ↦ (‖Wkp.iteratedGradient k v‖ : EReal)) := by
  simpa only [Wkp.iteratedGradientL_apply k] using isWeakSeqLowerSemicontinuous_comp_clm
    isWeakSeqLowerSemicontinuous_norm (Wkp.iteratedGradientL (mu := mu) (Omega := Omega) (p := p) k)

/-- `v ↦ ((‖Wkp.iteratedGradient k v‖ ^ 2 : ℝ) : EReal)` is sequentially weakly LSC. -/
theorem isWeakSeqLowerSemicontinuous_norm_iteratedGradient_sq (k : ℕ) :
    IsWeakSeqLowerSemicontinuous
      (fun v : Wkp mu Omega p (k + 1) ↦ ((‖Wkp.iteratedGradient k v‖ ^ 2 : ℝ) : EReal)) := by
  simpa only [Wkp.iteratedGradientL_apply k, Real.rpow_two] using
    isWeakSeqLowerSemicontinuous_comp_clm
      (isWeakSeqLowerSemicontinuous_rpow_norm (p := 2) (by norm_num))
      (Wkp.iteratedGradientL (mu := mu) (Omega := Omega) (p := p) k)
end TauCeti.Wkp
end WkpComponentNormLSC

section IntervalDirichletLSC
variable {a b : ℝ}

namespace TauCeti.W1p
/-- The Dirichlet integral `u ↦ (∫ t in Ioo a b, W1p.gradient u t ^ 2 : EReal)` is weakly LSC. -/
theorem isWeakSeqLowerSemicontinuous_setIntegral_gradient_sq :
    IsWeakSeqLowerSemicontinuous (fun u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↦
      ((∫ t in Ioo a b, W1p.gradient u t ^ 2 : ℝ) : EReal)) := by
  have heq : (fun u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↦
      ((∫ t in Ioo a b, W1p.gradient u t ^ 2 : ℝ) : EReal)) =
      fun u ↦ ((‖W1p.gradient u‖ ^ 2 : ℝ) : EReal) :=
    funext fun u ↦ congrArg _ (by simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u)
  rw [heq]; exact W1p.isWeakSeqLowerSemicontinuous_norm_gradient_sq

/-- For `a ≤ b`, `u ↦ (∫ t in a..b, W1p.gradient u t ^ 2 : EReal)` is sequentially weakly LSC. -/
theorem isWeakSeqLowerSemicontinuous_intervalIntegral_gradient_sq (hab : a ≤ b) :
    IsWeakSeqLowerSemicontinuous (fun u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↦
      ((∫ t in a..b, W1p.gradient u t ^ 2 : ℝ) : EReal)) := by
  have heq : (fun u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↦
      ((∫ t in a..b, W1p.gradient u t ^ 2 : ℝ) : EReal)) =
      fun u ↦ ((∫ t in Ioo a b, W1p.gradient u t ^ 2 : ℝ) : EReal) :=
    funext fun u ↦ by rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  rw [heq]; exact W1p.isWeakSeqLowerSemicontinuous_setIntegral_gradient_sq
end TauCeti.W1p
end IntervalDirichletLSC

section NemytskiiAndWeightedDirichlet
variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma continuousOn_comp_intervalRepresentativeL (hab : a < b) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ContinuousOn (fun t ↦ f (t, W1p.intervalRepresentativeL hab v (projIcc a b hab.le t)))
      (Icc a b) :=
  hf.comp (continuousOn_id.prodMk
    ((W1p.intervalRepresentativeL hab v).continuous.comp continuous_projIcc).continuousOn)
    fun _ ht ↦ ⟨ht, mem_univ _⟩

namespace TauCeti.W1p
/-- **Uniform convergence of continuous Nemytskii compositions under weak `W^{1,p}` convergence.**
-/
theorem tendstoUniformlyOn_comp_intervalRepresentativeL (hp : 1 < p) (hab : a < b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ))
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    TendstoUniformlyOn
      (fun n t ↦ f (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t)))
      (fun t ↦ f (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)))
      atTop (Icc a b) := by
  set R : ℝ := ‖W1p.intervalRepresentativeL hab u₀‖ + 1
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
  have huc : UniformContinuousOn f K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  have hunif := W1p.tendsto_intervalRepresentativeL_of_tendsto_toWeakSpace hp hab hu
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hunif) (min δ 1) (lt_min hδ zero_lt_one)] with n hn t ht
  have hdu : dist (W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t))
      (W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)) < min δ 1 :=
    (ContinuousMap.dist_apply_le_dist _).trans_lt hn
  have h0 : |W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)| ≤
      ‖W1p.intervalRepresentativeL hab u₀‖ :=
    (W1p.intervalRepresentativeL hab u₀).norm_coe_le_norm _
  have hd : |W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t) -
      W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)| < 1 :=
    lt_of_lt_of_le (by simpa only [Real.dist_eq] using hdu) (min_le_right _ _)
  have hmem0 : (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)) ∈ K :=
    ⟨ht, abs_le.mp (by linarith)⟩
  have hmemn : (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t)) ∈ K :=
    ⟨ht, abs_le.mp (by
      linarith [abs_sub_abs_le_abs_sub
        (W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t))
        (W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t))])⟩
  refine hδf _ hmem0 _ hmemn ?_
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
  exact lt_of_lt_of_le hdu (min_le_left _ _)

/-- **Limit passage in continuous Nemytskii integrals (`1 < p ≤ ∞`).** -/
theorem tendsto_intervalIntegral_comp_intervalRepresentativeL (hp : 1 < p) (hab : a < b)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ))
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    Tendsto (fun n ↦ ∫ t in a..b,
        f (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t))) atTop
      (𝓝 (∫ t in a..b, f (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)))) := by
  have hunif := W1p.tendstoUniformlyOn_comp_intervalRepresentativeL hp hab hf hu
  rw [Metric.tendsto_nhds]; intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / (2 * (b - a))) (by positivity)]
    with n hn
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    ((continuousOn_comp_intervalRepresentativeL hab hf (u n)).intervalIntegrable_of_Icc hab.le)
    ((continuousOn_comp_intervalRepresentativeL hab hf u₀).intervalIntegrable_of_Icc hab.le)]
  have hle : ‖∫ t in a..b, (f (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t)) -
      f (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)))‖ ≤
      (ε / (2 * (b - a))) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht
      have hpt := hn t (Ioc_subset_Icc_self ht)
      rw [Real.dist_eq, abs_sub_comm] at hpt; exact hpt.le
  rw [Real.norm_eq_abs, abs_of_pos hba] at hle
  have hcalc : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
  linarith
end TauCeti.W1p

private lemma intervalIntegrable_mul_gradient_sq (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    IntervalIntegrable (fun t ↦ f t * W1p.gradient v t ^ 2) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  have hg_sq : Integrable (fun t ↦ W1p.gradient v t ^ 2) (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient v)).integrable_sq
  refine (hg_sq.const_mul C).mono'
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg_sq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using hC t (Ioo_subset_Icc_self ht)) (sq_nonneg _)

private lemma exists_tendsto_le_weightedDirichletEnergy (hab : a < b) {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a b ×ˢ univ))
    (hα_nonneg : ∀ t ∈ Icc a b, ∀ y : ℝ, 0 ≤ α (t, y))
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    ∃ (L : ℕ → ℝ) (B : ℝ),
      Tendsto L atTop (𝓝 (∫ t in a..b,
          α (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)) *
            W1p.gradient u₀ t ^ 2)) ∧
      (∀ n, L n ≤ ∫ t in a..b,
        α (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t)) *
          W1p.gradient (u n) t ^ 2) ∧
      (∀ᶠ n in atTop, ∫ t in a..b,
        α (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t)) *
          W1p.gradient (u n) t ^ 2 ≤ B) := by
  set w₀ := fun t ↦ α (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t))
  set w := fun n t ↦ α (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t))
  have hw₀_cont := continuousOn_comp_intervalRepresentativeL hab hα_cont u₀
  have hwn_cont (n : ℕ) := continuousOn_comp_intervalRepresentativeL hab hα_cont (u n)
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  have hg_int (n : ℕ) : IntervalIntegrable (fun t ↦ W1p.gradient (u n) t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    change Integrable (fun t ↦ W1p.gradient (u n) t ^ 2) (volume.restrict (Ioo a b))
    exact (Lp.memLp (W1p.gradient (u n))).integrable_sq
  have hgrad_sq_le (n : ℕ) : ∫ t in a..b, W1p.gradient (u n) t ^ 2 ≤ M₀ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      show ∫ t in Ioo a b, W1p.gradient (u n) t ^ 2 = ‖W1p.gradient (u n)‖ ^ 2 by
        simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
          W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u n)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((W1p.norm_gradient_le (u n)).trans (hM₀ (u n) (mem_range_self n))) 2
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw₀_cont
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ a (left_mem_Icc.mpr hab.le))
  have hw₀g₀ : MemLp (fun t ↦ w₀ t * W1p.gradient u₀ t) 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_le_mul (Lp.memLp (W1p.gradient u₀))
      (((hw₀_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        (Lp.aestronglyMeasurable _))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC₀ t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
  let ℓ : StrongDual ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
    (InnerProductSpace.toDual ℝ _ (hw₀g₀.toLp _)).comp W1p.gradientL
  have hℓ_eval (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
      ℓ v = ∫ t in a..b, w₀ t * W1p.gradient u₀ t * W1p.gradient v t := by
    rw [ContinuousLinearMap.comp_apply, W1p.gradientL_apply, InnerProductSpace.toDual_apply_apply,
      L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.integral_congr_ae <| by
      filter_upwards [hw₀g₀.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  have hℓ_u₀ : ℓ u₀ = ∫ t in a..b, w₀ t * W1p.gradient u₀ t ^ 2 := by
    rw [hℓ_eval u₀]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hw_unif := W1p.tendstoUniformlyOn_comp_intervalRepresentativeL (by norm_num) hab hα_cont hu
  have hdiff_cont (n : ℕ) : ContinuousOn (fun t ↦ |w n t - w₀ t|) (Icc a b) :=
    ((hwn_cont n).sub hw₀_cont).abs
  set δ : ℕ → ℝ := fun n ↦ ∫ t in a..b, |w n t - w₀ t| * W1p.gradient (u n) t ^ 2
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hη : 0 < ε / (M₀ ^ 2 + 1) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw_unif (ε / (M₀ ^ 2 + 1)) hη] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hab.le
      fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hstep : δ n ≤ (ε / (M₀ ^ 2 + 1)) * ∫ t in a..b, W1p.gradient (u n) t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_mul_gradient_sq hab (hdiff_cont n) (u n)) ((hg_int n).const_mul _)
        fun t ht ↦ ?_
      have hpt := hn t ht; rw [Real.dist_eq, abs_sub_comm] at hpt
      exact mul_le_mul_of_nonneg_right hpt.le (sq_nonneg _)
    have hlt : (ε / (M₀ ^ 2 + 1)) * M₀ ^ 2 < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < M₀ ^ 2 + 1)]; nlinarith
    exact (hstep.trans (mul_le_mul_of_nonneg_left (hgrad_sq_le n) hη.le)).trans_lt hlt
  refine ⟨fun n ↦ 2 * ℓ (u n) - ℓ u₀ - δ n, (C₀ + 1) * M₀ ^ 2, ?_, fun n ↦ ?_, ?_⟩
  · have hlim := (((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu ℓ).const_mul 2).sub
      (tendsto_const_nhds (x := ℓ u₀))).sub hδ_lim
    rw [hℓ_u₀] at hlim ⊢
    simpa only [show 2 * (∫ t in a..b, w₀ t * W1p.gradient u₀ t ^ 2) -
      (∫ t in a..b, w₀ t * W1p.gradient u₀ t ^ 2) - 0 =
      ∫ t in a..b, w₀ t * W1p.gradient u₀ t ^ 2 by ring] using hlim
  · have hcross : IntervalIntegrable (fun t ↦ w₀ t * W1p.gradient u₀ t * W1p.gradient (u n) t)
        volume a b := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (hw₀g₀.integrable_mul (Lp.memLp (W1p.gradient (u n))))
    have hfrozen : 2 * ℓ (u n) - ℓ u₀ ≤ ∫ t in a..b, w₀ t * W1p.gradient (u n) t ^ 2 := by
      rw [hℓ_eval (u n), hℓ_u₀, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hcross.const_mul 2)
          (intervalIntegrable_mul_gradient_sq hab hw₀_cont u₀)]
      exact intervalIntegral.integral_mono_on hab.le
        ((hcross.const_mul 2).sub (intervalIntegrable_mul_gradient_sq hab hw₀_cont u₀))
        (intervalIntegrable_mul_gradient_sq hab hw₀_cont (u n)) fun t ht ↦ by
          have hw₀_nn : 0 ≤ w₀ t := hα_nonneg t ht _
          nlinarith [mul_nonneg hw₀_nn (sq_nonneg (W1p.gradient (u n) t - W1p.gradient u₀ t))]
    have hpert : (∫ t in a..b, w₀ t * W1p.gradient (u n) t ^ 2) - δ n ≤
        ∫ t in a..b, w n t * W1p.gradient (u n) t ^ 2 := by
      dsimp only [δ]
      rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_gradient_sq hab hw₀_cont (u n))
        (intervalIntegrable_mul_gradient_sq hab (hdiff_cont n) (u n))]
      exact intervalIntegral.integral_mono_on hab.le
        ((intervalIntegrable_mul_gradient_sq hab hw₀_cont (u n)).sub
          (intervalIntegrable_mul_gradient_sq hab (hdiff_cont n) (u n)))
        (intervalIntegrable_mul_gradient_sq hab (hwn_cont n) (u n)) fun t _ ↦ by
          nlinarith [neg_abs_le (w n t - w₀ t), sq_nonneg (W1p.gradient (u n) t)]
    linarith
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hw_unif 1 zero_lt_one] with n hn
    have hle : ∫ t in a..b, w n t * W1p.gradient (u n) t ^ 2 ≤
        (C₀ + 1) * ∫ t in a..b, W1p.gradient (u n) t ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_mul_gradient_sq hab (hwn_cont n) (u n)) ((hg_int n).const_mul _)
        fun t ht ↦ ?_
      have h1 : w₀ t ≤ C₀ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC₀ t ht)
      have hpt := hn t ht; rw [Real.dist_eq, abs_sub_comm] at hpt
      exact mul_le_mul_of_nonneg_right (by linarith [(le_abs_self _).trans hpt.le]) (sq_nonneg _)
    exact hle.trans (mul_le_mul_of_nonneg_left (hgrad_sq_le n) (by linarith))

namespace TauCeti.W1p
/-- **Weak LSC of non-autonomous weighted Dirichlet energies in `H¹(a, b)` (`EReal` form).** -/
theorem isWeakSeqLowerSemicontinuous_weightedDirichletEnergy (hab : a < b) {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a b ×ˢ univ))
    (hα_nonneg : ∀ t ∈ Icc a b, ∀ y : ℝ, 0 ≤ α (t, y)) :
    IsWeakSeqLowerSemicontinuous (fun u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↦
      ((∫ t in a..b, α (t, W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) *
        W1p.gradient u t ^ 2 : ℝ) : EReal)) :=
  isWeakSeqLowerSemicontinuous_iff.mpr fun _ _ hu ↦ by
    obtain ⟨L, _, hL_lim, hL_le, _⟩ :=
      exists_tendsto_le_weightedDirichletEnergy hab hα_cont hα_nonneg hu
    exact ((continuous_coe_real_ereal.tendsto _).comp hL_lim).liminf_eq.symm.le.trans
      (liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (hL_le n)))

/-- **Weak LSC of non-autonomous weighted Dirichlet energies in `H¹(a, b)` (real `liminf`).** -/
theorem le_liminf_weightedDirichletEnergy_of_tendsto_toWeakSpace (hab : a < b) {α : ℝ × ℝ → ℝ}
    (hα_cont : ContinuousOn α (Icc a b ×ˢ univ))
    (hα_nonneg : ∀ t ∈ Icc a b, ∀ y : ℝ, 0 ≤ α (t, y))
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀))) :
    ∫ t in a..b, α (t, W1p.intervalRepresentativeL hab u₀ (projIcc a b hab.le t)) *
          W1p.gradient u₀ t ^ 2 ≤
      liminf (fun n ↦ ∫ t in a..b,
          α (t, W1p.intervalRepresentativeL hab (u n) (projIcc a b hab.le t)) *
            W1p.gradient (u n) t ^ 2) atTop := by
  obtain ⟨L, B, hL_lim, hL_le, hB⟩ :=
    exists_tendsto_le_weightedDirichletEnergy hab hα_cont hα_nonneg hu
  exact hL_lim.liminf_eq.symm.le.trans
    (liminf_le_liminf (Eventually.of_forall hL_le)
      hL_lim.isBoundedUnder_ge (IsCoboundedUnder.of_frequently_le (a := B) hB.frequently))
end TauCeti.W1p
end NemytskiiAndWeightedDirichlet

section RadonRiesz
variable {a b : ℝ}

namespace TauCeti.W1p
/-- **Radon–Riesz (Kadets–Klee) in `H¹(a, b)` from derivative-norm convergence.** -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_gradient (hab : a < b)
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hgrad : Tendsto (fun n ↦ ‖W1p.gradient (u n)‖) atTop (𝓝 ‖W1p.gradient u₀‖)) :
    Tendsto u atTop (𝓝 u₀) := by
  rw [W1p.tendsto_iff_value_gradient]
  refine ⟨W1p.tendsto_value_of_tendsto_toWeakSpace (by norm_num) hab hweak,
    tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_hilbert ?_ hgrad⟩
  simpa only [W1p.gradientL_apply] using tendsto_toWeakSpace_comp
    (W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2)) hweak

/-- **Radon–Riesz (Kadets–Klee) in `H¹(a, b)` from full `H¹`-norm convergence.** -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm (hab : a < b)
    {u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ u₀)))
    (hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u₀‖)) : Tendsto u atTop (𝓝 u₀) :=
  W1p.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_gradient hab hweak <|
    tendsto_of_sq_add_sq hnorm
      (W1p.tendsto_value_of_tendsto_toWeakSpace (by norm_num) hab hweak).norm
      (fun _ ↦ norm_nonneg _) (norm_nonneg _)
      (fun n ↦ W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u n))
      (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₀)
end TauCeti.W1p

private lemma tendsto_lowerOrder_one_of_tendsto_toWeakSpace (hab : a < b)
    {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} {v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ v₀))) :
    Tendsto (fun n ↦ Wkp.lowerOrder 1 (v n)) atTop (𝓝 (Wkp.lowerOrder 1 v₀)) := by
  rw [Wkp.tendsto_iff_lowerOrder_iteratedGradient 0]
  simp only [Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero]
  refine ⟨W1p.tendsto_value_of_tendsto_toWeakSpace (by norm_num) hab
      (tendsto_toWeakSpace_lowerOrder hweak), ?_⟩
  have h := W1p.tendsto_value_of_tendsto_toWeakSpace (by norm_num) hab
    (tendsto_toWeakSpace_comp (Wkp.derivW1pL a b 2) hweak)
  rw [Wkp.value_derivW1pL] at h; exact h.congr fun n ↦ Wkp.value_derivW1pL (v n)

namespace TauCeti.Wkp
/-- **Radon–Riesz (Kadets–Klee) in `H²(a, b)` from second-derivative norm convergence.** -/
theorem tendsto_two_of_tendsto_toWeakSpace_of_tendsto_norm_iteratedGradient (hab : a < b)
    {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} {v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ v₀)))
    (hhess : Tendsto (fun n ↦ ‖Wkp.iteratedGradient 1 (v n)‖) atTop
      (𝓝 ‖Wkp.iteratedGradient 1 v₀‖)) : Tendsto v atTop (𝓝 v₀) := by
  have hDgrad_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (W1p.gradient (Wkp.derivW1pL a b 2 (v n))))
      atTop (𝓝 (toWeakSpace ℝ _ (W1p.gradient (Wkp.derivW1pL a b 2 v₀)))) := by
    simpa only [W1p.gradientL_apply] using tendsto_toWeakSpace_comp
      (W1p.gradientL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2))
      (tendsto_toWeakSpace_comp (Wkp.derivW1pL a b 2) hweak)
  have hDgrad_norm : Tendsto (fun n ↦ ‖W1p.gradient (Wkp.derivW1pL a b 2 (v n))‖) atTop
      (𝓝 ‖W1p.gradient (Wkp.derivW1pL a b 2 v₀)‖) := by
    rw [Wkp.norm_gradient_derivW1pL v₀]
    exact hhess.congr fun n ↦ (Wkp.norm_gradient_derivW1pL (v n)).symm
  have hDgrad := tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_hilbert hDgrad_weak hDgrad_norm
  have hig : Tendsto (fun n ↦ Wkp.iteratedGradient 1 (v n)) atTop
      (𝓝 (Wkp.iteratedGradient 1 v₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hDgrad ⊢
    refine hDgrad.congr fun n ↦ ?_
    have h1 : W1p.gradient (Wkp.derivW1pL a b 2 (v n)) - W1p.gradient (Wkp.derivW1pL a b 2 v₀) =
        W1p.gradient (Wkp.derivW1pL a b 2 (v n - v₀)) := by rw [map_sub, W1p.gradient_sub]
    have h2 : Wkp.iteratedGradient 1 (v n) - Wkp.iteratedGradient 1 v₀ =
        Wkp.iteratedGradient 1 (v n - v₀) := by
      rw [← Wkp.iteratedGradientL_apply, ← Wkp.iteratedGradientL_apply,
        ← Wkp.iteratedGradientL_apply, map_sub]
    rw [h1, h2, Wkp.norm_gradient_derivW1pL]
  exact (Wkp.tendsto_iff_lowerOrder_iteratedGradient 1).mpr
    ⟨tendsto_lowerOrder_one_of_tendsto_toWeakSpace hab hweak, hig⟩

/-- **Radon–Riesz (Kadets–Klee) in `H²(a, b)` from full `H²`-norm convergence.** -/
theorem tendsto_two_of_tendsto_toWeakSpace_of_tendsto_norm (hab : a < b)
    {v : ℕ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} {v₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ _ (v n)) atTop (𝓝 (toWeakSpace ℝ _ v₀)))
    (hnorm : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 ‖v₀‖)) : Tendsto v atTop (𝓝 v₀) :=
  Wkp.tendsto_two_of_tendsto_toWeakSpace_of_tendsto_norm_iteratedGradient hab hweak <|
    tendsto_of_sq_add_sq hnorm (tendsto_lowerOrder_one_of_tendsto_toWeakSpace hab hweak).norm
      (fun _ ↦ norm_nonneg _) (norm_nonneg _)
      (fun n ↦ Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 (v n))
      (Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 v₀)
end TauCeti.Wkp
end RadonRiesz
end WeakLSCAndRadonRiesz

/-! ### Section 5: Failure of Compactness and Weak Sequential Compactness at `p = 1` -/

section EndpointP1Failure
variable {a b : ℝ}

private def p1Slope (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Set.indicator (Ioo ((a + b) / 2) ((a + b) / 2 + ((b - a) / 2) / ((n : ℝ) + 1)))
    (fun _ ↦ ((n : ℝ) + 1) / ((b - a) / 2)) t

private def p1Ramp (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ := ∫ τ in a..t, p1Slope a b n τ

private lemma integrable_p1Slope (n : ℕ) : Integrable (p1Slope a b n) volume :=
  (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioo

private lemma exists_w11_p1Ramp (hab : a < b) (n : ℕ) :
    ∃ u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab u t = p1Ramp a b n t.1) ∧
      ‖u‖ ≤ (b - a) + 1 := by
  set m : ℝ := (a + b) / 2; set h : ℝ := (b - a) / 2; have hh : 0 < h := by dsimp [h]; linarith
  set s : ℝ := ((n : ℝ) + 1) / h; have hs : 0 < s := by positivity
  set c : ℝ := m + h / ((n : ℝ) + 1)
  have hmc : m < c := by dsimp [c]; linarith [div_pos hh (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hcb : c ≤ b := by
    have hle : h / ((n : ℝ) + 1) ≤ h := div_le_self hh.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [c, m, h] at hle ⊢; linarith
  have ham : a < m := by dsimp [m]; linarith
  have hg_int : Integrable (p1Slope a b n) volume := integrable_p1Slope n
  have hr_cont : Continuous (p1Ramp a b n) :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) a
  have hslope_int : ∫ τ in Ioo a b, p1Slope a b n τ = 1 := by
    dsimp [p1Slope]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ham.le hcb),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hmc.le)]
    dsimp [c, s]; field_simp; ring
  let hr_mem : MemLp (p1Ramp a b n) 1 (volume.restrict (Ioo a b)) :=
    (hr_cont.continuousOn : ContinuousOn _ (Icc a b)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1
  let hg_mem : MemLp (p1Slope a b n) 1 (volume.restrict (Ioo a b)) :=
    memLp_one_iff_integrable.mpr hg_int.integrableOn
  have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hr_mem.toLp _)
      (fun x ↦ innerSL ℝ (hg_mem.toLp _ x)) := by
    refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
    have hv := (hasWeakLineDerivOn_intervalIntegral_left (a := a) (b := b)
      hg_int.integrableOn).smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae hr_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1 := W1p.mk (hr_mem.toLp _) (hg_mem.toLp _) hweak
  have huv : W1p.value u =ᵐ[volume.restrict (Ioo a b)] p1Ramp a b n := by
    rw [W1p.value_mk]; exact hr_mem.coeFn_toLp
  have hug : W1p.gradient u =ᵐ[volume.restrict (Ioo a b)] p1Slope a b n := by
    rw [W1p.gradient_mk]; exact hg_mem.coeFn_toLp
  have hfin : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hval_norm : ‖W1p.value u‖ ≤ b - a := by
    have hle := Lp.norm_le_of_ae_bound (f := W1p.value u) zero_le_one <| by
      filter_upwards [huv, ae_restrict_mem measurableSet_Ioo] with t ht htI
      have hnn : 0 ≤ p1Ramp a b n t := intervalIntegral.integral_nonneg htI.1.le fun _ _ ↦
        indicator_nonneg (fun _ _ ↦ hs.le) _
      have hle1 : p1Ramp a b n t ≤ 1 := by
        rw [p1Ramp, intervalIntegral.integral_of_le htI.1.le, integral_Ioc_eq_integral_Ioo,
          ← hslope_int]
        exact setIntegral_mono_set hg_int.integrableOn
          (Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ hs.le) _)
          (Ioo_subset_Ioo_right htI.2.le).eventuallySubset
      rw [ht, Real.norm_eq_abs, abs_of_nonneg hnn]; exact hle1
    simpa only [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
      Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
      ENNReal.toReal_one, inv_one, Real.rpow_one, mul_one] using hle
  have hgrad_norm : ‖W1p.gradient u‖ = 1 := by
    rw [L1.norm_eq_integral_norm]; simp only [Opens.coe_mk]
    have hgc : (fun t ↦ ‖W1p.gradient u t‖) =ᵐ[volume.restrict (Ioo a b)] p1Slope a b n := by
      filter_upwards [hug] with t ht
      rw [ht]; dsimp only [p1Slope]
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hs.le) _)]
    rw [MeasureTheory.integral_congr_ae hgc, hslope_int]
  exact ⟨u, fun t ↦ intervalRepresentativeL_apply_eq_of_ae hab hr_cont huv t,
    by linarith [W1p.norm_le_norm_value_add_norm_gradient u]⟩

private lemma not_exists_continuous_pointwise_limit_p1Ramp (hab : a < b) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (w : C(Icc a b, ℝ))
    (hpt : ∀ t : Icc a b, Tendsto (fun k ↦ p1Ramp a b (φ k) t.1) atTop (𝓝 (w t))) : False := by
  set m : ℝ := (a + b) / 2; set h : ℝ := (b - a) / 2; have hh : 0 < h := by dsimp [h]; linarith
  have ham : a < m := by dsimp [m]; linarith
  have hm : m ∈ Icc a b := ⟨ham.le, by dsimp [m]; linarith⟩
  have hwm : w ⟨m, hm⟩ = 0 := by
    have ht := hpt ⟨m, hm⟩
    have h0 : (fun k ↦ p1Ramp a b (φ k) m) = fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      dsimp only [p1Ramp, p1Slope]
      rw [intervalIntegral.integral_of_le ham.le, setIntegral_indicator measurableSet_Ioo]
      have hemp : Ioc a m ∩ Ioo m (m + h / ((φ k : ℝ) + 1)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ h1.2.not_gt h2.1
      rw [hemp, setIntegral_empty]
    rw [h0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
  have hwt_one : ∀ t : Icc a b, m < t.1 → w t = 1 := fun t ht ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt (h / (t.1 - m))
    refine tendsto_nhds_unique (hpt t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hfk : (K : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
    have hle : m + h / ((φ k : ℝ) + 1) ≤ t.1 := by
      have hgt : h / (t.1 - m) ≤ (φ k : ℝ) + 1 := by linarith
      rw [div_le_iff₀ (sub_pos.mpr ht)] at hgt
      have hdiv : h / ((φ k : ℝ) + 1) ≤ t.1 - m :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)).mpr (by linarith)
      linarith
    have hmc : m < m + h / ((φ k : ℝ) + 1) := by
      linarith [div_pos hh (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]
    have hsub : Ioo m (m + h / ((φ k : ℝ) + 1)) ⊆ Ioc a t.1 := fun _ hx ↦
      ⟨ham.trans hx.1, hx.2.le.trans hle⟩
    symm; dsimp only [p1Ramp, p1Slope]
    rw [intervalIntegral.integral_of_le t.2.1, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hmc.le)]
    field_simp; ring
  let seq : ℕ → Icc a b := fun j ↦ ⟨m + h / ((j : ℝ) + 1), by
    have hpos : 0 < h / ((j : ℝ) + 1) := by positivity
    have hle : h / ((j : ℝ) + 1) ≤ h := div_le_self hh.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact ⟨by dsimp [m]; linarith, by dsimp [m, h] at hle ⊢; linarith⟩⟩
  have hseq_lim : Tendsto seq atTop (𝓝 ⟨m, hm⟩) := by
    rw [tendsto_subtype_rng]
    have hdiv : Tendsto (fun j : ℕ ↦ h / ((j : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h
    simpa only [seq, add_zero] using hdiv.const_add m
  have hw_zero : Tendsto (fun j ↦ w (seq j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hwm] using (w.continuous.tendsto ⟨m, hm⟩).comp hseq_lim
  have hw_one : Tendsto (fun j ↦ w (seq j)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j ↦ (hwt_one (seq j) <| by
      have hpos : 0 < h / ((j : ℝ) + 1) := by positivity
      dsimp [seq]; linarith).symm
  exact one_ne_zero (tendsto_nhds_unique hw_one hw_zero)

namespace TauCeti.W1p
/-- **Failure of uniform and weak sequential compactness in `W^{1,1}(a, b)`.** -/
theorem exists_bounded_seq_no_uniform_or_weak_subseq_one (hab : a < b) :
    ∃ u : ℕ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
      IsBounded (range u) ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ w : C(Icc a b, ℝ),
        ¬ Tendsto (fun k ↦ W1p.intervalRepresentativeL hab (u (φ k))) atTop (𝓝 w)) ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 1,
        ¬ Tendsto (fun k ↦ toWeakSpace ℝ _ (u (φ k))) atTop (𝓝 (toWeakSpace ℝ _ u₀))) := by
  choose u hrep hnorm using fun n ↦ exists_w11_p1Ramp hab n
  refine ⟨u, isBounded_iff_forall_norm_le.mpr ⟨(b - a) + 1, by rintro _ ⟨n, rfl⟩; exact hnorm n⟩,
    fun φ hφ w hunif ↦ not_exists_continuous_pointwise_limit_p1Ramp hab hφ w fun t ↦ by
      simpa only [Function.comp_def, ContinuousMap.evalCLM_apply, hrep] using
        ((ContinuousMap.evalCLM ℝ t).continuous.tendsto w).comp hunif,
    fun φ hφ u₀ hweak ↦ not_exists_continuous_pointwise_limit_p1Ramp hab hφ
      (W1p.intervalRepresentativeL hab u₀) fun t ↦ by
        simpa only [hrep] using
          W1p.tendsto_intervalRepresentativeL_apply_of_tendsto_toWeakSpace hab t hweak⟩

/-- **Failure of compactness of `W1p.intervalRepresentativeL` at `p = 1`.** -/
theorem not_isCompactOperator_intervalRepresentativeL_one (hab : a < b) :
    ¬ IsCompactOperator (W1p.intervalRepresentativeL (p := 1) hab) := fun hcomp ↦ by
  obtain ⟨u, hbdd, hno_unif, -⟩ := W1p.exists_bounded_seq_no_uniform_or_weak_subseq_one hab
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨w, φ, hφ, hunif⟩ := hcomp.exists_subseq_tendsto fun n ↦ hR (u n) (mem_range_self n)
  exact hno_unif φ hφ w hunif
end TauCeti.W1p
end EndpointP1Failure

/-! ### Section 6: Active Oscillating, Sub-Lipschitz, and Piecewise-Linear Witnesses on `(0, 1)` -/

section ActiveWitnesses
private def oscSin (n : ℕ) (x : ℝ) : ℝ := ((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x)

private lemma abs_oscSin_le (n : ℕ) (x : ℝ) : |oscSin n x| ≤ ((n : ℝ) + 1)⁻¹ := by
  dsimp [oscSin]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma hasDerivAt_oscSin (n : ℕ) (x : ℝ) :
    HasDerivAt (oscSin n) (Real.cos (((n : ℝ) + 1) * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + 1) * t) ((n : ℝ) + 1) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hval : ((n : ℝ) + 1)⁻¹ * (Real.cos (((n : ℝ) + 1) * x) * ((n : ℝ) + 1)) =
      Real.cos (((n : ℝ) + 1) * x) := by field_simp
  exact ((((Real.hasDerivAt_sin _).comp x h1).const_mul ((n : ℝ) + 1)⁻¹).congr_deriv hval)

private lemma norm_lp2_Ioo01_le {f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    {h : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hae : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h)
    (hb : ∀ x, |h x| ≤ C) : ‖f‖ ≤ C := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  have hle := Lp.norm_le_of_ae_bound (f := f) hC <| by
    filter_upwards [hae] with x hx; rw [hx, Real.norm_eq_abs]; exact hb x
  simpa only [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, Real.one_rpow,
    one_mul] using hle

private lemma w1p_two_inner_eq_add_setIntegral {a b : ℝ}
    (v u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪v, u⟫_ℝ = (∫ x in Ioo a b, W1p.value v x * W1p.value u x) +
        ∫ x in Ioo a b, W1p.gradient v x * W1p.gradient u x := by
  have hv_int : Integrable (fun x ↦ W1p.value v x * W1p.value u x) (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.value v)).integrable_mul (Lp.memLp (W1p.value u))
  have hg_int : Integrable (fun x ↦ W1p.gradient v x * W1p.gradient u x)
      (volume.restrict (Ioo a b)) :=
    (Lp.memLp (W1p.gradient v)).integrable_mul (Lp.memLp (W1p.gradient u))
  change ⟪(v : Sobolev1JetLp volume ⟨Ioo a b, isOpen_Ioo⟩ 2),
      (u : Sobolev1JetLp volume ⟨Ioo a b, isOpen_Ioo⟩ 2)⟫_ℝ = _
  rw [L2.inner_def]; simp only [Opens.coe_mk]; rw [← integral_add hv_int hg_int]
  exact MeasureTheory.integral_congr_ae <| by
    filter_upwards [W1p.coe_ae_eq_toLp_value_gradient v,
      W1p.coe_ae_eq_toLp_value_gradient u] with x hxv hxu
    rw [hxv, hxu, WithLp.prod_inner_apply]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma integral_cos_sq_ge_quarter (n : ℕ) :
    (1 / 4 : ℝ) ≤ ∫ x in (0 : ℝ)..1, Real.cos (((n : ℝ) + 1) * x) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (2 * ((n : ℝ) + 1) * x) / (4 * ((n : ℝ) + 1))
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (((n : ℝ) + 1) * x) ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * ((n : ℝ) + 1) * t) (2 * ((n : ℝ) + 1)) x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 * ((n : ℝ) + 1))
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hcos : Real.cos (2 * ((n : ℝ) + 1) * x) = 2 * Real.cos (((n : ℝ) + 1) * x) ^ 2 - 1 := by
      simpa only [mul_assoc] using Real.cos_two_mul (((n : ℝ) + 1) * x)
    have hval : 1 / 2 + Real.cos (2 * ((n : ℝ) + 1) * x) * (2 * ((n : ℝ) + 1)) /
        (4 * ((n : ℝ) + 1)) = Real.cos (((n : ℝ) + 1) * x) ^ 2 := by rw [hcos]; field_simp; ring
    exact (((hasDerivAt_id x).div_const 2).add
      (((Real.hasDerivAt_sin _).comp x h2).div_const (4 * ((n : ℝ) + 1)))).congr_deriv hval
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
      0 1)]
  dsimp [F]; simp only [mul_zero, Real.sin_zero, zero_div, add_zero, mul_one]
  have hsin_ge : -(1 / 4 : ℝ) ≤ Real.sin (2 * ((n : ℝ) + 1)) / (4 * ((n : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((n : ℝ) + 1))]
    nlinarith [Real.neg_one_le_sin (2 * ((n : ℝ) + 1)), Nat.cast_nonneg (α := ℝ) n]
  linarith

private lemma tendsto_integral_deriv_mul_cos_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, deriv g x * Real.cos (((n : ℝ) + 1) * x))
      atTop (𝓝 0) := by
  have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hg1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hibp (n : ℕ) : ∫ x in (0 : ℝ)..1, deriv g x * Real.cos (((n : ℝ) + 1) * x) =
      (deriv g 1 * oscSin n 1 - deriv g 0 * oscSin n 0) -
        ∫ x in (0 : ℝ)..1, deriv (deriv g) x * oscSin n x := by
    linarith [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := deriv g) (v := oscSin n) (u' := deriv (deriv g))
      (v' := fun x ↦ Real.cos (((n : ℝ) + 1) * x)) (a := 0) (b := 1)
      (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hg1).1 x).hasDerivAt)
      (fun x _ ↦ hasDerivAt_oscSin n x)
      ((contDiff_infty_iff_deriv.mp hg1).2.continuous.intervalIntegrable 0 1)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp_rw [hibp]
  have hf_pt (x : ℝ) : Tendsto (fun n ↦ oscSin n x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_oscSin_le n x) hinv0
  have hbdry : Tendsto (fun n ↦ deriv g 1 * oscSin n 1 - deriv g 0 * oscSin n 0) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_self] using
      ((hf_pt 1).const_mul (deriv g 1)).sub ((hf_pt 0).const_mul (deriv g 0))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp hg1).2.continuous.continuousOn
  have hint0 : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, deriv (deriv g) x * oscSin n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using hinv0.const_mul C₂)
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := C₂ * ((n : ℝ) + 1)⁻¹) (f := fun x ↦ deriv (deriv g) x * oscSin n x) fun x hx ↦ by
          rw [uIoc_of_le zero_le_one] at hx; rw [norm_mul]
          exact mul_le_mul (hC₂ x (Ioc_subset_Icc_self hx))
            (by simpa only [Real.norm_eq_abs] using abs_oscSin_le n x) (norm_nonneg _)
            ((norm_nonneg _).trans (hC₂ x (Ioc_subset_Icc_self hx)))
  simpa only [sub_self] using hbdry.sub hint0

namespace TauCeti.W1p
/-- **Active oscillating weak-to-zero witness in `H¹(0, 1)`.** -/
theorem exists_oscillating_weak_tendsto_zero_not_strong_Ioo :
    ∃ u : ℕ → W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ n, W1p.value (u n) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ ((n : ℝ) + 1)⁻¹ * Real.sin (((n : ℝ) + 1) * x)) ∧
      (∀ n, ‖u n‖ ≤ Real.sqrt 2) ∧
      (∀ n, (1 / 2 : ℝ) ≤ ‖W1p.gradient (u n)‖) ∧
      Tendsto (fun n ↦ W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) (u n))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ 0)) ∧
      ¬ Tendsto (fun n ↦ ‖W1p.gradient (u n)‖) atTop (𝓝 0) ∧
      ¬ Tendsto u atTop (𝓝 0) := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hf_smooth (n : ℕ) : ContDiff ℝ 1 (oscSin n) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hex (n : ℕ) : ∃ u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] oscSin n ∧
      W1p.gradient u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ Real.cos (((n : ℝ) + 1) * x) := by
    obtain ⟨u, huv, hug⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
      isOpen_univ (hf_smooth n).contDiffOn isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
    exact ⟨u, huv, hug.mono fun x hx ↦ by
      rw [hx, gradient_eq_deriv', (hasDerivAt_oscSin n x).deriv]⟩
  choose u huv hug using hex
  have hval_le (n : ℕ) : ‖W1p.value (u n)‖ ≤ ((n : ℝ) + 1)⁻¹ :=
    norm_lp2_Ioo01_le (f := W1p.value (u n)) (by positivity) (huv n) (abs_oscSin_le n)
  have hgrad_le (n : ℕ) : ‖W1p.gradient (u n)‖ ≤ 1 :=
    norm_lp2_Ioo01_le (f := W1p.gradient (u n)) zero_le_one (hug n) fun x ↦ Real.abs_cos_le_one _
  have hnorm_le (n : ℕ) : ‖u n‖ ≤ Real.sqrt 2 := by
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsq : ‖u n‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, Real.sq_sqrt zero_le_two]
      nlinarith [hval_le n, hgrad_le n, norm_nonneg (W1p.value (u n)),
        norm_nonneg (W1p.gradient (u n))]
    nlinarith [norm_nonneg (u n), Real.sqrt_nonneg 2]
  have hgrad_ge (n : ℕ) : (1 / 2 : ℝ) ≤ ‖W1p.gradient (u n)‖ := by
    have hsq : (1 / 4 : ℝ) ≤ ‖W1p.gradient (u n)‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs]
      have hgc : (fun x ↦ W1p.gradient (u n) x ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ Real.cos (((n : ℝ) + 1) * x) ^ 2 := by filter_upwards [hug n] with x hx; rw [hx]
      rw [MeasureTheory.integral_congr_ae hgc, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h01.le]
      exact integral_cos_sq_ge_quarter n
    nlinarith [norm_nonneg (W1p.gradient (u n))]
  have hunif : Tendsto (fun n ↦ W1p.intervalRepresentativeL h01 (u n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_) hinv0
    rw [intervalRepresentativeL_apply_eq_of_ae h01 (hf_smooth n).continuous (huv n) t,
      Real.norm_eq_abs]
    exact abs_oscSin_le n t.1
  have hval0 : Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hval_le hinv0
  have hweak0 : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro ℓ; rw [map_zero]
    obtain ⟨v, rfl⟩ :=
      (InnerProductSpace.toDual ℝ (W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)).surjective ℓ
    rw [Metric.tendsto_nhds]; intro ε hε
    have hdense :=
      W1p.dense_contDiff_representatives_Ioo (a := (0 : ℝ)) (b := 1) (p := 2) (by norm_num)
    obtain ⟨w, ⟨g, hg_smooth, hwg⟩, hvw⟩ :=
      Metric.mem_closure_iff.mp (hdense v) (ε / (2 * Real.sqrt 2)) (by positivity)
    obtain ⟨w', hw'v, hw'g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) isOpen_univ
      (hg_smooth.of_le (by exact_mod_cast le_top)).contDiffOn isCompact_Icc Ioo_subset_Icc_self
      (subset_univ _)
    have hwg_grad : W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv g :=
      (W1p.ext_value (Lp.ext (hwg.trans hw'v.symm))) ▸
        hw'g.mono fun _ hx ↦ hx.trans gradient_eq_deriv'
    have hw_lim : Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, W1p.value w x * W1p.value (u n) x)
          atTop (𝓝 0) := by
        have hi := ((innerSL ℝ (W1p.value w)).continuous.tendsto 0).comp hval0
        rw [map_zero] at hi
        exact hi.congr fun n ↦ by
          simpa only [Function.comp_def, innerSL_apply_apply, Opens.coe_mk] using
            W1p.inner_value_eq_setIntegral w (u n)
      have h2 : Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, W1p.gradient w x * W1p.gradient (u n) x)
          atTop (𝓝 0) := (tendsto_integral_deriv_mul_cos_zero hg_smooth).congr fun n ↦ by
        rw [intervalIntegral.integral_of_le h01.le, integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.integral_congr_ae <| by
          filter_upwards [hwg_grad, hug n] with x hx1 hx2; rw [hx1, hx2]
      simpa only [w1p_two_inner_eq_add_setIntegral, add_zero] using h1.add h2
    filter_upwards [Metric.tendsto_nhds.mp hw_lim (ε / 2) (half_pos hε)] with n hn
    have hsplit : ⟪v, u n⟫_ℝ = ⟪v - w, u n⟫_ℝ + ⟪w, u n⟫_ℝ := by rw [inner_sub_left, sub_add_cancel]
    rw [Real.dist_eq, sub_zero, InnerProductSpace.toDual_apply_apply, hsplit]
    have hfirst : |⟪v - w, u n⟫_ℝ| < ε / 2 := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc |⟪v - w, u n⟫_ℝ| ≤ ‖v - w‖ * ‖u n‖ := abs_real_inner_le_norm (v - w) (u n)
        _ ≤ ‖v - w‖ * Real.sqrt 2 := mul_le_mul_of_nonneg_left (hnorm_le n) (norm_nonneg _)
        _ < (ε / (2 * Real.sqrt 2)) * Real.sqrt 2 :=
            mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using hvw)
              (Real.sqrt_pos.mpr zero_lt_two)
        _ = ε / 2 := by field_simp
    have hsec : |⟪w, u n⟫_ℝ| < ε / 2 := by simpa only [Real.dist_eq, sub_zero] using hn
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  have hnot_grad : ¬ Tendsto (fun n ↦ ‖W1p.gradient (u n)‖) atTop (𝓝 0) := fun h0 ↦ by
    have hle := ge_of_tendsto h0 (Eventually.of_forall hgrad_ge); norm_num at hle
  have hnot_strong : ¬ Tendsto u atTop (𝓝 0) := fun h0 ↦ hnot_grad <| by
    simpa only [Function.comp_def, ← W1p.gradientL_apply, map_zero, norm_zero] using
      (((W1p.gradientL (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
        (p := 2)).continuous.tendsto 0).comp h0).norm
  exact ⟨u, huv, hnorm_le, hgrad_ge, hunif, hval0, hweak0, hnot_grad, hnot_strong⟩

/-- **Sub-Lipschitz witness `x ↦ x ^ (3 / 4)` in `H¹(0, 1) \ W^{1,∞}(0, 1)`.** -/
theorem exists_rpow_three_fourths_H1_not_W1top_Ioo :
    ∃ u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      (∀ t : Icc (0 : ℝ) 1,
        W1p.intervalRepresentativeL (by norm_num : (0 : ℝ) < 1) u t = (t : ℝ) ^ (3 / 4 : ℝ)) ∧
      (¬ ∃ K : ℝ≥0, LipschitzWith K (fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ) ^ (3 / 4 : ℝ))) ∧
      (¬ ∃ v : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤,
        W1p.value v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ ↦ x ^ (3 / 4 : ℝ)) := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  let w : ℝ → ℝ := fun x ↦ x ^ (3 / 4 : ℝ)
  let w' : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ))
  have hw_cont : Continuous w := Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hw_memLp : MemLp w 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hw_cont.continuousOn : ContinuousOn w (Icc 0 1)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hw'_memLp : MemLp w' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmeas : AEStronglyMeasurable w' (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hsq_eq : (fun x ↦ ‖w' x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ (9 / 16 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [w']
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
        abs_of_pos (Real.rpow_pos_of_pos hx.1 _), mul_pow, ← Real.rpow_two (x ^ (-(1 / 4 : ℝ))),
        ← Real.rpow_mul hx.1.le]
      norm_num
    exact Integrable.congr (((intervalIntegrable_iff_integrableOn_Ioo_of_le h01.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul (9 / 16 : ℝ))
      hsq_eq.symm
  have hweakLine : HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ w w' 1 := by
    refine (hasWeakLineDerivOn_intervalIntegral_left (hw'_memLp.integrable one_le_two)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    dsimp [w', w]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))),
      Real.zero_rpow (by norm_num), sub_zero, show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num]
    field_simp
  have hweakF : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ w
      (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w' x)) := by
    refine hasWeakFDerivOn_iff.mpr fun v ↦ ?_
    have hv := hweakLine.smul_direction v; simp only [smul_eq_mul, mul_one] at hv
    exact hv.congr_ae_deriv (Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul])
  obtain ⟨u, huv, -⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hw_memLp
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).comp_memLp' hw'_memLp) hweakF
  have hnot_lip : ¬ ∃ K : ℝ≥0, LipschitzWith K (fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ) ^ (3 / 4 : ℝ)) := by
    rintro ⟨K, hK⟩
    set x : ℝ := (((K : ℝ) + 1) ^ 4)⁻¹; have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_le : x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [K.coe_nonneg]))
    have hdist := hK.dist_le_mul ⟨x, hx_pos.le, hx_le⟩ ⟨0, le_rfl, zero_le_one⟩
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.zero_rpow (by norm_num), sub_zero,
      sub_zero, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos hx_pos] at hdist
    have hx_quarter : x ^ (1 / 4 : ℝ) = ((K : ℝ) + 1)⁻¹ := by
      dsimp [x]; rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; norm_num
    have hmul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by rw [← Real.rpow_add hx_pos]; norm_num
    have hdist' : x ^ (3 / 4 : ℝ) ≤ (K : ℝ) * (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by rwa [hmul]
    have h1 : (1 : ℝ) ≤ (K : ℝ) * x ^ (1 / 4 : ℝ) := by
      nlinarith [hdist', Real.rpow_pos_of_pos hx_pos (3 / 4 : ℝ)]
    rw [hx_quarter] at h1
    have hlt : (K : ℝ) * ((K : ℝ) + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    linarith
  have hnot_top : ¬ ∃ v : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ⊤,
      W1p.value v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ ↦ x ^ (3 / 4 : ℝ) := by
    rintro ⟨v, hv⟩
    have hlip := W1p.lipschitzWith_intervalRepresentativeL_top h01 v
    rw [show (W1p.intervalRepresentativeL h01 v : Icc (0 : ℝ) 1 → ℝ) =
        fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ) ^ (3 / 4 : ℝ) from
      funext fun t ↦ intervalRepresentativeL_apply_eq_of_ae h01 hw_cont hv t] at hlip
    exact hnot_lip ⟨‖W1p.gradient v‖₊, hlip⟩
  exact ⟨u, fun t ↦ intervalRepresentativeL_apply_eq_of_ae h01 hw_cont huv t, hnot_lip, hnot_top⟩

/-- **Positive `H¹(0, 1)` witness:** `x ↦ max (1 / 2 - x) 0` belongs to `H¹(0, 1)`. -/
theorem exists_value_ae_eq_ramp_H1_Ioo :
    ∃ u : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ max (1 / 2 - x) 0 := by
  let g : ℝ → ℝ := fun x ↦ max (1 / 2 - x) 0
  have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    have h1 : |max (1 / 2 - x) 0 - max (1 / 2 - y) 0| ≤ |(1 / 2 - x) - (1 / 2 - y)| := by
      simpa using abs_max_sub_max_le_max (1 / 2 - x) (0 : ℝ) (1 / 2 - y) 0
    simpa only [g, Real.dist_eq, NNReal.coe_one, one_mul,
      show (1 / 2 - x) - (1 / 2 - y) = -(x - y) by ring, abs_neg] using h1
  have hderiv_ae : deriv g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ if x < 1 / 2 then (-1 : ℝ) else 0 := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (1 / 2 : ℝ))] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : g =ᶠ[𝓝 x] fun t ↦ 1 / 2 - t := by
        filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1 / 2); exact max_eq_left (by linarith)
      rw [hev.deriv_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      exact ((hasDerivAt_id x).const_sub (1 / 2 : ℝ)).deriv
    · have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 / 2 < t); exact max_eq_right (by linarith)
      rw [hev.deriv_eq, deriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_gt)]
  have hg'_memLp : MemLp (fun x : ℝ ↦ if x < 1 / 2 then (-1 : ℝ) else 0) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by split_ifs <;> norm_num)
  obtain ⟨u, huv, -⟩ :=
    hlip.lipschitzOnWith.absolutelyContinuousOnInterval.exists_w1p_value_gradient_ae_eq
      (hg'_memLp.ae_eq hderiv_ae.symm)
  exact ⟨u, huv⟩
end TauCeti.W1p

namespace TauCeti.Wkp
/-- **Negative `H²(0, 1)` witness:** `x ↦ max (1 / 2 - x) 0` does NOT belong to `H²(0, 1)`,
reduced directly to `Wkp.not_exists_two_ramp_Ioo`. -/
theorem not_exists_two_ramp_H2_Ioo :
    ¬ ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ max (1 / 2 - x) 0 := by
  rintro ⟨u, hu⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  obtain ⟨w, hw, -, -⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    ((Lp.memLp (Wkp.value 2 u)).mono_exponent one_le_two)
    ((Lp.memLp (W1p.gradient (Wkp.lowerOrder 1 u))).mono_exponent one_le_two)
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_memLp'
      (Lp.memLp (Wkp.iteratedGradient 1 u))).mono_exponent one_le_two)
    (by rw [← Wkp.value_lowerOrder_one u]; simpa using
      (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn (1 : ℝ))
    (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u)
  exact Wkp.not_exists_two_ramp_Ioo ⟨w, hw.trans hu⟩
end TauCeti.Wkp
end ActiveWitnesses

end
