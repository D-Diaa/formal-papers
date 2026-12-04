module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Lyapunov's Convexity Theorem and the Dvoretzky–Wald–Wolfowitz Simplex Partition

This module establishes Lindenstrauss's weak-$*$ extreme-point proof of Lyapunov's convexity and
compactness theorem for Bochner set integrals over atomless finite measures, together with the
bang-bang barycenter principle and the Dvoretzky–Wald–Wolfowitz measurable simplex partition
theorem, under standard Lean axioms.

## Main declarations

- `MeasureTheory.unitBoxWeakDual`, `MeasureTheory.mem_unitBoxWeakDual_iff`,
  `MeasureTheory.convex_unitBoxWeakDual`, `MeasureTheory.isClosed_unitBoxWeakDual`,
  `MeasureTheory.isCompact_unitBoxWeakDual`, `MeasureTheory.weightToWeakDual`,
  `MeasureTheory.weightToWeakDual_apply`, `MeasureTheory.weightToWeakDual_mem_unitBoxWeakDual`,
  `MeasureTheory.weightToWeakDual_indicatorConstLp_one`,
  `MeasureTheory.exists_density_of_mem_unitBoxWeakDual`, `MeasureTheory.measOfWeakDual`,
  `MeasureTheory.measOfWeakDual_apply`, `MeasureTheory.measOfWeakDual_le`,
  `MeasureTheory.measOfWeakDual_real_apply`, `MeasureTheory.integral_measOfWeakDual_eq`,
  `MeasureTheory.exists_mem_unitBoxWeakDual_of_le`: weak-$*$ unit order-box in $(L^1(\mu))^*$,
  Radon–Nikodym representation by $[0, 1]$-valued measurable densities, and the induced sub-measure
  correspondence.
- `MeasureTheory.IsAtomless.exists_measurable_partition_sum_setIntegral_eq`,
  `MeasureTheory.IsAtomless.exists_measurable_partition_sum_setIntegral_eq_finiteDimensional`:
  Dvoretzky–Wald–Wolfowitz measurable simplex partition theorem for finite families of integrable
  functions into $\mathbb{R}^\iota$ and arbitrary finite-dimensional real normed spaces.
- `MeasureTheory.IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc`,
  `MeasureTheory.IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc_finiteDimensional`:
  bang-bang barycenter realization of $\int_\Omega w(\omega)\,f(\omega)\,d\mu(\omega)$ as
  $\int_B f(\omega)\,d\mu(\omega)$ for $[0, 1]$-valued measurable weights.
- `MeasureTheory.IsAtomless.exists_measurableSet_subset_setIntegral_eq_smul`,
  `MeasureTheory.IsAtomless.convex_range_setIntegral`,
  `MeasureTheory.IsAtomless.isCompact_range_setIntegral` (together with their
  `*_finiteDimensional` counterparts on `NormedSpace ℝ F` `[FiniteDimensional ℝ F]`): Halmos's
  scaling lemma and Lyapunov's convexity and compactness theorems for the range of set integrals.
- `MeasureTheory.not_convex_range_setIntegral_dirac`,
  `MeasureTheory.range_setIntegral_Icc_real`: sharpness counterexample on a Dirac point mass and
  explicit non-degenerate range evaluation on $[0, 1]$.
-/

public section

open Set Filter Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Weak-$*$ Unit Box in $(L^1(\mu))^*$ and Radon–Nikodym Representation -/

section WeakDualUnitBox

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The weak-$*$ unit order-box in $(L^1(\mu))^*$, consisting of all weak-$*$ continuous linear
functionals `ℓ : WeakDual ℝ (Lp ℝ 1 μ)` satisfying `0 ≤ ℓ h ≤ ∫ ω, h ω ∂μ` whenever `0 ≤ᵐ[μ] h`.
-/
def unitBoxWeakDual (μ : Measure Ω) : Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
  {ℓ | (∀ h : Lp ℝ 1 μ, 0 ≤ᵐ[μ] h → 0 ≤ ℓ h) ∧
    ∀ h : Lp ℝ 1 μ, 0 ≤ᵐ[μ] h → ℓ h ≤ ∫ ω, h ω ∂μ}

/-- Membership characterization for `unitBoxWeakDual`. -/
@[simp, grind =]
theorem mem_unitBoxWeakDual_iff {μ : Measure Ω} {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} :
    ℓ ∈ unitBoxWeakDual μ ↔
      (∀ h : Lp ℝ 1 μ, 0 ≤ᵐ[μ] h → 0 ≤ ℓ h) ∧
        ∀ h : Lp ℝ 1 μ, 0 ≤ᵐ[μ] h → ℓ h ≤ ∫ ω, h ω ∂μ := by rfl

/-- The weak-$*$ unit order-box `unitBoxWeakDual μ` is convex in `WeakDual ℝ (Lp ℝ 1 μ)`. -/
theorem convex_unitBoxWeakDual (μ : Measure Ω) : Convex ℝ (unitBoxWeakDual μ) := by
  rintro ℓ₁ hℓ₁ ℓ₂ hℓ₂ a b ha hb hab
  refine ⟨fun h hh ↦ ?_, fun h hh ↦ ?_⟩
  · change 0 ≤ a * ℓ₁ h + b * ℓ₂ h
    exact add_nonneg (mul_nonneg ha (hℓ₁.1 h hh)) (mul_nonneg hb (hℓ₂.1 h hh))
  · change a * ℓ₁ h + b * ℓ₂ h ≤ ∫ ω, h ω ∂μ
    calc a * ℓ₁ h + b * ℓ₂ h
      _ ≤ a * ∫ ω, h ω ∂μ + b * ∫ ω, h ω ∂μ :=
        add_le_add (mul_le_mul_of_nonneg_left (hℓ₁.2 h hh) ha)
          (mul_le_mul_of_nonneg_left (hℓ₂.2 h hh) hb)
      _ = ∫ ω, h ω ∂μ := by rw [← add_mul, hab, one_mul]

/-- The weak-$*$ unit order-box `unitBoxWeakDual μ` is weak-$*$ closed in
`WeakDual ℝ (Lp ℝ 1 μ)`. -/
theorem isClosed_unitBoxWeakDual (μ : Measure Ω) : IsClosed (unitBoxWeakDual μ) := by
  have h_eq : unitBoxWeakDual μ =
      (⋂ (h : Lp ℝ 1 μ) (_ : 0 ≤ᵐ[μ] h), {ℓ : WeakDual ℝ (Lp ℝ 1 μ) | 0 ≤ ℓ h}) ∩
      (⋂ (h : Lp ℝ 1 μ) (_ : 0 ≤ᵐ[μ] h), {ℓ : WeakDual ℝ (Lp ℝ 1 μ) | ℓ h ≤ ∫ ω, h ω ∂μ}) := by
    ext ℓ; simp [unitBoxWeakDual]
  rw [h_eq]
  exact (isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (WeakDual.eval_continuous h)).inter
    (isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦
      isClosed_le (WeakDual.eval_continuous h) continuous_const)

/-- The weak-$*$ unit order-box `unitBoxWeakDual μ` is weak-$*$ compact in
`WeakDual ℝ (Lp ℝ 1 μ)` via the Banach--Alaoglu theorem. -/
theorem isCompact_unitBoxWeakDual (μ : Measure Ω) : IsCompact (unitBoxWeakDual μ) := by
  refine (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Lp ℝ 1 μ) 0 1).of_isClosed_subset
    (isClosed_unitBoxWeakDual μ) fun ℓ ⟨h_lo, h_hi⟩ ↦ ?_
  simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [one_mul, WeakDual.toStrongDual_apply, Real.norm_eq_abs, L1.norm_eq_integral_norm]
  let h_pos := Lp.posPart h
  let h_neg := Lp.posPart (-h)
  have h_pos_nn : 0 ≤ᵐ[μ] h_pos := by
    filter_upwards [Lp.coeFn_posPart h] with ω hω using hω.symm ▸ le_max_right _ _
  have h_neg_nn : 0 ≤ᵐ[μ] h_neg := by
    filter_upwards [Lp.coeFn_posPart (-h)] with ω hω using hω.symm ▸ le_max_right _ _
  have h_decomp : h = h_pos - h_neg := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub h_pos h_neg, Lp.coeFn_posPart h, Lp.coeFn_posPart (-h),
      Lp.coeFn_neg h] with ω hsub hp hn hneg
    simp only [Pi.sub_apply, Pi.neg_apply] at hsub hn hneg ⊢
    rw [hsub, hp, hn, hneg]
    rcases le_total 0 (h ω) with h0 | h0
    · simp [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  have h_abs_eq : (fun ω ↦ ‖h ω‖) =ᵐ[μ] fun ω ↦ h_pos ω + h_neg ω := by
    filter_upwards [Lp.coeFn_posPart h, Lp.coeFn_posPart (-h), Lp.coeFn_neg h] with ω hp hn hneg
    simp only [Real.norm_eq_abs, Pi.neg_apply] at hn hneg ⊢
    rw [hp, hn, hneg]
    rcases le_total 0 (h ω) with h0 | h0
    · simp [abs_of_nonneg h0, max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)]
    · simp [abs_of_nonpos h0, max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]
  have hℓ_sub : ℓ h = ℓ h_pos - ℓ h_neg := by conv_lhs => rw [h_decomp]; exact map_sub ℓ _ _
  have h_abs_le : |ℓ h| ≤ ℓ h_pos + ℓ h_neg := by
    rw [hℓ_sub, abs_le]; constructor <;> linarith [h_lo h_pos h_pos_nn, h_lo h_neg h_neg_nn]
  exact h_abs_le.trans <| (add_le_add (h_hi h_pos h_pos_nn) (h_hi h_neg h_neg_nn)).trans_eq <|
    (integral_add (L1.integrable_coeFn h_pos) (L1.integrable_coeFn h_neg)).symm.trans
      (integral_congr_ae h_abs_eq.symm)

private lemma integrable_weight_mul_lp {μ : Measure Ω} {w : Ω → ℝ} (hw : Measurable w)
    (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1) (h : Lp ℝ 1 μ) :
    Integrable (fun ω ↦ w ω * h ω) μ :=
  (L1.integrable_coeFn h).bdd_mul (c := 1) hw.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_mem ω).1]; exact (hw_mem ω).2

/-- The weak-$*$ continuous linear functional `h ↦ ∫ ω, w ω * h ω ∂μ` in
`WeakDual ℝ (Lp ℝ 1 μ)` induced by a measurable `[0, 1]`-valued weight `w : Ω → ℝ`. -/
noncomputable def weightToWeakDual (μ : Measure Ω) (w : Ω → ℝ) (hw : Measurable w)
    (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1) : WeakDual ℝ (Lp ℝ 1 μ) :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ ω, w ω * h ω ∂μ
      map_add' := fun h₁ h₂ ↦ by
        have h_ae : (fun ω ↦ w ω * (h₁ + h₂ : Lp ℝ 1 μ) ω) =ᵐ[μ]
            fun ω ↦ w ω * h₁ ω + w ω * h₂ ω := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with ω hω
          simp only [Pi.add_apply] at hω; rw [hω, mul_add]
        rw [integral_congr_ae h_ae, integral_add (integrable_weight_mul_lp hw hw_mem h₁)
          (integrable_weight_mul_lp hw hw_mem h₂)]
      map_smul' := fun c h ↦ by
        have h_ae : (fun ω ↦ w ω * (c • h : Lp ℝ 1 μ) ω) =ᵐ[μ] fun ω ↦ c * (w ω * h ω) := by
          filter_upwards [Lp.coeFn_smul c h] with ω hω
          simp only [Pi.smul_apply, smul_eq_mul] at hω; rw [hω, mul_left_comm]
        rw [integral_congr_ae h_ae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    1 fun h ↦ by
      rw [one_mul, Real.norm_eq_abs, L1.norm_eq_integral_norm]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae
        (integrable_weight_mul_lp hw hw_mem h).abs (L1.integrable_coeFn h).norm ?_)
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change |w ω * h ω| ≤ ‖h ω‖
      rw [abs_mul, abs_of_nonneg (hw_mem ω).1, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw_mem ω).2

/-- Pointwise evaluation formula for `weightToWeakDual`. -/
@[simp, grind =]
theorem weightToWeakDual_apply (μ : Measure Ω) (w : Ω → ℝ) (hw : Measurable w)
    (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1) (h : Lp ℝ 1 μ) :
    weightToWeakDual μ w hw hw_mem h = ∫ ω, w ω * h ω ∂μ := by
  rw [weightToWeakDual]; rfl

/-- Every measurable `[0, 1]`-valued weight induces an element of `unitBoxWeakDual μ`. -/
theorem weightToWeakDual_mem_unitBoxWeakDual (μ : Measure Ω) (w : Ω → ℝ)
    (hw : Measurable w) (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1) :
    weightToWeakDual μ w hw hw_mem ∈ unitBoxWeakDual μ :=
  ⟨fun _ hh ↦ integral_nonneg_of_ae (hh.mono fun ω hω ↦ mul_nonneg (hw_mem ω).1 hω),
   fun h hh ↦ integral_mono_ae (integrable_weight_mul_lp hw hw_mem h) (L1.integrable_coeFn h)
     (hh.mono fun ω hω ↦ mul_le_of_le_one_left hω (hw_mem ω).2)⟩

private lemma weightToWeakDual_toL1 {μ : Measure Ω} (w : Ω → ℝ) (hw : Measurable w)
    (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1) {g : Ω → ℝ} (hg : Integrable g μ) :
    weightToWeakDual μ w hw hw_mem (hg.toL1 g) = ∫ ω, w ω * g ω ∂μ := by
  rw [weightToWeakDual_apply]
  exact integral_congr_ae (hg.coeFn_toL1.mono fun ω hω ↦ congrArg (w ω * ·) hω)

/-- Evaluation of `weightToWeakDual μ w` on a measurable set indicator class equals the
set integral `∫ ω in s, w ω ∂μ`. -/
theorem weightToWeakDual_indicatorConstLp_one {μ : Measure Ω} [IsFiniteMeasure μ]
    (w : Ω → ℝ) (hw : Measurable w) (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1)
    {s : Set Ω} (hs : MeasurableSet s) :
    weightToWeakDual μ w hw hw_mem (indicatorConstLp 1 hs (measure_ne_top μ s) 1) =
      ∫ ω in s, w ω ∂μ := by
  rw [weightToWeakDual_apply, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs)
    (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with ω hω
  rw [hω]; by_cases hωs : ω ∈ s <;> simp [hωs]

private lemma indOne_nonneg (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    0 ≤ᵐ[μ] indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) := by
  filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs)
    (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with ω hω
  rw [hω]; by_cases hωs : ω ∈ s <;> simp [hωs]

private lemma indOne_biUnion_range {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Set Ω}
    (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Disjoint on f)) (N : ℕ) :
    indicatorConstLp 1 ((Finset.range N).measurableSet_biUnion fun i _ ↦ hf i)
      (measure_ne_top μ (⋃ i ∈ Finset.range N, f i)) (1 : ℝ) =
      ∑ i ∈ Finset.range N, indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) (1 : ℝ) := by
  induction N with
  | zero => simp [indicatorConstLp_empty]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Lp.ext_iff]
    have hS : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      (Finset.range N).measurableSet_biUnion fun i _ ↦ hf i
    have hS_succ : MeasurableSet (⋃ i ∈ Finset.range (N + 1), f i) :=
      (Finset.range (N + 1)).measurableSet_biUnion fun i _ ↦ hf i
    have hd : Disjoint (⋃ i ∈ Finset.range N, f i) (f N) :=
      disjoint_iUnion₂_left.mpr fun i hi ↦ hdisj (Finset.mem_range.mp hi).ne
    filter_upwards [
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hS_succ)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
      Lp.coeFn_add (indicatorConstLp 1 hS (measure_ne_top μ _) (1 : ℝ))
        (indicatorConstLp 1 (hf N) (measure_ne_top μ _) (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hS)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hf N)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with ω h1 hadd h2 h3
    simp only [Pi.add_apply] at hadd
    rw [h1, hadd, h2, h3, Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
      indicator_union_of_disjoint hd]

private lemma tendsto_indOne_iUnion {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Set Ω}
    (hf : ∀ i, MeasurableSet (f i)) :
    Tendsto (fun N ↦ indicatorConstLp 1
        ((Finset.range N).measurableSet_biUnion fun i _ ↦ hf i)
        (measure_ne_top μ (⋃ i ∈ Finset.range N, f i)) (1 : ℝ))
      atTop
      (𝓝 (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ (⋃ i, f i)) (1 : ℝ))) := by
  let E := ⋃ i, f i
  let S : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, f i
  have hS_meas : ∀ N, MeasurableSet (S N) :=
    fun N ↦ (Finset.range N).measurableSet_biUnion fun i _ ↦ hf i
  have hS_sub : ∀ N, S N ⊆ E := fun N ↦ iUnion₂_subset fun i _ ↦ subset_iUnion f i
  have hS_union : (⋃ N, S N) = E := by
    ext x; simp only [S, E, mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, i, _, hxi⟩ ↦ ⟨i, hxi⟩, fun ⟨i, hxi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hxi⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ N, ‖indicatorConstLp 1 (hS_meas N) (measure_ne_top μ (S N)) (1 : ℝ) -
      indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ E) (1 : ℝ)‖ =
      (μ E - μ (S N)).toReal := fun N ↦ by
    rw [L1.norm_eq_integral_norm]
    have h_ae : (fun ω ↦ ‖(indicatorConstLp 1 (hS_meas N) (measure_ne_top μ (S N)) (1 : ℝ) -
        indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ E) (1 : ℝ) :
        Lp ℝ 1 μ) ω‖) =ᵐ[μ] (E \ S N).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [
        Lp.coeFn_sub (indicatorConstLp 1 (hS_meas N) (measure_ne_top μ (S N)) (1 : ℝ))
          (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ E) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hS_meas N)
          (hμs := measure_ne_top μ (S N)) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := MeasurableSet.iUnion hf)
          (hμs := measure_ne_top μ E) (c := (1 : ℝ))] with ω hsub hSN hE
      simp only [Pi.sub_apply, Real.norm_eq_abs] at hsub ⊢
      rw [hsub, hSN, hE]
      change |(S N).indicator (fun _ ↦ (1 : ℝ)) ω - E.indicator (fun _ ↦ (1 : ℝ)) ω| =
        (E \ S N).indicator (fun _ ↦ (1 : ℝ)) ω
      by_cases hωS : ω ∈ S N
      · simp [hωS, hS_sub N hωS]
      · by_cases hωE : ω ∈ E <;> simp [hωS, hωE]
    rw [integral_congr_ae h_ae, integral_indicator ((MeasurableSet.iUnion hf).diff (hS_meas N)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      measure_sdiff (hS_sub N) (hS_meas N).nullMeasurableSet (measure_ne_top μ (S N))]
  simp_rw [hnorm]
  have htend_μ : Tendsto (fun N ↦ μ (S N)) atTop (𝓝 (μ E)) :=
    hS_union ▸ tendsto_measure_iUnion_atTop fun _ _ hmn ↦
      biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have htend_sub : Tendsto (fun N ↦ μ E - μ (S N)) atTop (𝓝 0) := by
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds htend_μ
      (Or.inl (measure_ne_top μ E))
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_sub

/-- Finite measure `s ↦ ENNReal.ofReal (ℓ [1_s])` induced by an element `ℓ ∈ unitBoxWeakDual μ`
for a finite measure `μ`. -/
noncomputable def measOfWeakDual (μ : Measure Ω) [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) : Measure Ω :=
  Measure.ofMeasurable
    (fun s hs ↦ ENNReal.ofReal (ℓ (indicatorConstLp 1 hs (measure_ne_top μ s) 1)))
    (by simp [indicatorConstLp_empty])
    (fun f hf hdisj ↦ by
      have htend_real : Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
            ℓ (indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) 1)) atTop
          (𝓝 (ℓ (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ _) 1))) := by
        rw [show (fun N ↦ ∑ i ∈ Finset.range N,
              ℓ (indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) 1)) =
            fun N ↦ (WeakDual.toStrongDual ℓ) (indicatorConstLp 1
              ((Finset.range N).measurableSet_biUnion fun i _ ↦ hf i)
              (measure_ne_top μ (⋃ i ∈ Finset.range N, f i)) 1) from funext fun N ↦ by
          rw [WeakDual.toStrongDual_apply, indOne_biUnion_range hf hdisj N, map_sum]]
        exact ((WeakDual.toStrongDual ℓ).continuous.tendsto _).comp (tendsto_indOne_iUnion hf)
      have htend_enn : Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
            ENNReal.ofReal (ℓ (indicatorConstLp 1 (hf i) (measure_ne_top μ (f i)) 1))) atTop
          (𝓝 (ENNReal.ofReal (ℓ (indicatorConstLp 1 (MeasurableSet.iUnion hf)
            (measure_ne_top μ _) 1)))) := by
        simp_rw [fun N ↦
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hℓ.1 _ (indOne_nonneg μ (hf i))).symm]
        exact (ENNReal.continuous_ofReal.tendsto _).comp htend_real
      rw [ENNReal.tsum_eq_iSup_nat]
      exact (tendsto_nhds_unique
        (tendsto_atTop_iSup fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
        htend_enn).symm)

/-- Value of `measOfWeakDual μ hℓ` on a measurable set `s`. -/
theorem measOfWeakDual_apply {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) {s : Set Ω} (hs : MeasurableSet s) :
    measOfWeakDual μ hℓ s = ENNReal.ofReal (ℓ (indicatorConstLp 1 hs (measure_ne_top μ s) 1)) :=
  Measure.ofMeasurable_apply s hs

/-- The induced measure `measOfWeakDual μ hℓ` is dominated by `μ`. -/
theorem measOfWeakDual_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) : measOfWeakDual μ hℓ ≤ μ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [measOfWeakDual_apply hℓ hs]
    exact (ENNReal.ofReal_le_ofReal (by
      simpa [Measure.real, integral_indicatorConstLp hs (measure_ne_top μ s) (1 : ℝ)] using
        hℓ.2 _ (indOne_nonneg μ hs))).trans_eq (ENNReal.ofReal_toReal (measure_ne_top μ s))

/-- Real-valued measure of a measurable set under `measOfWeakDual μ hℓ`. -/
theorem measOfWeakDual_real_apply {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) {s : Set Ω} (hs : MeasurableSet s) :
    (measOfWeakDual μ hℓ).real s = ℓ (indicatorConstLp 1 hs (measure_ne_top μ s) 1) := by
  rw [Measure.real, measOfWeakDual_apply hℓ hs, ENNReal.toReal_ofReal (hℓ.1 _ (indOne_nonneg μ hs))]

private lemma exists_weightDual_of_le {μ ρ : Measure Ω} [IsFiniteMeasure μ] (hρ : ρ ≤ μ) :
    ∃ (w : Ω → ℝ) (hw : Measurable w) (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1),
      (w =ᵐ[μ] fun ω ↦ (ρ.rnDeriv μ ω).toReal) ∧
      weightToWeakDual μ w hw hw_mem ∈ unitBoxWeakDual μ ∧
      ∀ {s : Set Ω} (hs : MeasurableSet s),
        weightToWeakDual μ w hw hw_mem (indicatorConstLp 1 hs (measure_ne_top μ s) 1) =
          ρ.real s := by
  have : IsFiniteMeasure ρ := ⟨(hρ univ).trans_lt (measure_lt_top μ univ)⟩
  let w : Ω → ℝ := fun ω ↦ min (ρ.rnDeriv μ ω).toReal 1
  have hw : Measurable w := (Measure.measurable_rnDeriv ρ μ).ennreal_toReal.min measurable_const
  have hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1 := fun _ ↦
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have hw_ae : w =ᵐ[μ] fun ω ↦ (ρ.rnDeriv μ ω).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hρ] with ω hω
    exact min_eq_left (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hω)
  refine ⟨w, hw, hw_mem, hw_ae, weightToWeakDual_mem_unitBoxWeakDual μ w hw hw_mem, fun {s} hs ↦ ?_⟩
  rw [weightToWeakDual_indicatorConstLp_one w hw hw_mem hs,
    setIntegral_congr_ae hs (hw_ae.mono fun _ hω _ ↦ hω),
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hρ) s]

private lemma exists_density_rnDeriv_of_mem_unitBoxWeakDual {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) :
    ∃ (w : Ω → ℝ) (hw : Measurable w) (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1),
      (w =ᵐ[μ] fun ω ↦ ((measOfWeakDual μ hℓ).rnDeriv μ ω).toReal) ∧
      ℓ = weightToWeakDual μ w hw hw_mem := by
  obtain ⟨w, hw, hw_mem, hw_ae, _, hwt_ind⟩ := exists_weightDual_of_le (measOfWeakDual_le hℓ)
  refine ⟨w, hw, hw_mem, hw_ae, (WeakDual.toStrongDual_inj _ _).mp ?_⟩
  ext h
  let φ₁ := WeakDual.toStrongDual ℓ
  let φ₂ := WeakDual.toStrongDual (weightToWeakDual μ w hw hw_mem)
  change φ₁ h = φ₂ h
  refine Lp.induction (p := 1) ENNReal.one_ne_top (motive := fun k ↦ φ₁ k = φ₂ k) ?_ ?_
    (isClosed_eq φ₁.continuous φ₂.continuous) h
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hc : indicatorConstLp 1 hs hμs.ne c =
        c • indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) := by
      rw [Lp.ext_iff]
      filter_upwards
        [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs) (hμs := hμs.ne) (c := c),
        Lp.coeFn_smul c (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs)
          (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with ω h1 hsm h2
      simp only [Pi.smul_apply, smul_eq_mul] at hsm
      rw [h1, hsm, h2]; by_cases hωs : ω ∈ s <;> simp [hωs]
    rw [hc, map_smul, map_smul]; congr 1
    rw [WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
      hwt_ind hs, measOfWeakDual_real_apply hℓ hs]
  · intro _ _ _ _ _ h1 h2; rw [map_add, map_add, h1, h2]

/-- Radon--Nikodym representation of `unitBoxWeakDual μ`: every `ℓ ∈ unitBoxWeakDual μ` over a
finite measure `μ` is realized by `weightToWeakDual μ w` for a measurable `[0, 1]`-valued
density `w`. -/
theorem exists_density_of_mem_unitBoxWeakDual {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) :
    ∃ (w : Ω → ℝ) (hw : Measurable w) (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1),
      ℓ = weightToWeakDual μ w hw hw_mem :=
  let ⟨w, hw, hw_mem, _, hℓ_eq⟩ := exists_density_rnDeriv_of_mem_unitBoxWeakDual hℓ
  ⟨w, hw, hw_mem, hℓ_eq⟩

/-- Integration against `measOfWeakDual μ hℓ` agrees with evaluation of `ℓ` on `L¹(μ)`. -/
theorem integral_measOfWeakDual_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℓ : WeakDual ℝ (Lp ℝ 1 μ)} (hℓ : ℓ ∈ unitBoxWeakDual μ) {g : Ω → ℝ}
    (hg : Integrable g μ) :
    ∫ ω, g ω ∂(measOfWeakDual μ hℓ) = ℓ (hg.toL1 g) := by
  let ν := measOfWeakDual μ hℓ
  have : IsFiniteMeasure ν :=
    ⟨(measOfWeakDual_le hℓ univ).trans_lt (measure_lt_top μ univ)⟩
  have hν_ac : ν ≪ μ := Measure.absolutelyContinuous_of_le (measOfWeakDual_le hℓ)
  obtain ⟨w, hw, hw_mem, hw_ae, hℓ_eq⟩ := exists_density_rnDeriv_of_mem_unitBoxWeakDual hℓ
  conv_rhs => rw [hℓ_eq, weightToWeakDual_apply]
  change ∫ ω, g ω ∂ν = ∫ ω, w ω * (hg.toL1 g) ω ∂μ
  conv_lhs => rw [(Measure.withDensity_rnDeriv_eq ν μ hν_ac).symm]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν μ)
    (Measure.rnDeriv_lt_top ν μ)]
  refine integral_congr_ae ?_
  filter_upwards [hw_ae, hg.coeFn_toL1] with ω hω hto
  rw [smul_eq_mul, ← hω, hto]

/-- Every nonnegative measure `ρ ≤ μ` arises as `measOfWeakDual μ hℓ` for some
`ℓ ∈ unitBoxWeakDual μ`. -/
theorem exists_mem_unitBoxWeakDual_of_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Measure Ω} (hρ : ρ ≤ μ) :
    ∃ (ℓ : WeakDual ℝ (Lp ℝ 1 μ)) (hℓ : ℓ ∈ unitBoxWeakDual μ), measOfWeakDual μ hℓ = ρ := by
  have : IsFiniteMeasure ρ := ⟨(hρ univ).trans_lt (measure_lt_top μ univ)⟩
  obtain ⟨w, hw, hw_mem, _, hℓ, hwt_ind⟩ := exists_weightDual_of_le hρ
  refine ⟨weightToWeakDual μ w hw hw_mem, hℓ, ?_⟩
  ext s hs
  rw [measOfWeakDual_apply hℓ hs, hwt_ind hs, ofReal_measureReal (measure_ne_top ρ s)]

end WeakDualUnitBox

/-! ### Dvoretzky–Wald–Wolfowitz Simplex Partition via Krein–Milman -/

section SimplexPartition

variable {Ω : Type*} [MeasurableSpace Ω]

private def simplexWeakDual (κ : Type*) [Fintype κ] (μ : Measure Ω) :
    Set (κ → WeakDual ℝ (Lp ℝ 1 μ)) :=
  {ℓ | (∀ (k : κ) (h : Lp ℝ 1 μ), 0 ≤ᵐ[μ] h → 0 ≤ ℓ k h) ∧
    ∀ h : Lp ℝ 1 μ, ∑ k, ℓ k h = ∫ ω, h ω ∂μ}

private lemma simplexWeakDual_subset_pi_unitBox {κ : Type*} [Fintype κ] (μ : Measure Ω) :
    simplexWeakDual κ μ ⊆ univ.pi (fun _ ↦ unitBoxWeakDual μ) := fun _ hℓ k _ ↦
  ⟨hℓ.1 k, fun h hh ↦ hℓ.2 h ▸ Finset.single_le_sum (fun j _ ↦ hℓ.1 j h hh) (Finset.mem_univ k)⟩

private lemma isClosed_simplexWeakDual (κ : Type*) [Fintype κ] (μ : Measure Ω) :
    IsClosed (simplexWeakDual κ μ) := by
  have h_eq : simplexWeakDual κ μ =
      (⋂ (k : κ) (h : Lp ℝ 1 μ) (_ : 0 ≤ᵐ[μ] h), {ℓ : κ → WeakDual ℝ (Lp ℝ 1 μ) | 0 ≤ ℓ k h}) ∩
      (⋂ h : Lp ℝ 1 μ, {ℓ : κ → WeakDual ℝ (Lp ℝ 1 μ) | ∑ k, ℓ k h = ∫ ω, h ω ∂μ}) := by
    ext ℓ; simp [simplexWeakDual]
  rw [h_eq]
  refine (isClosed_iInter fun k ↦ isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((WeakDual.eval_continuous h).comp (continuous_apply k))).inter
    (isClosed_iInter fun h ↦ ?_)
  have hcont : ∀ s : Finset κ,
      Continuous (fun ℓ : κ → WeakDual ℝ (Lp ℝ 1 μ) ↦ ∑ k ∈ s, ℓ k h) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((WeakDual.eval_continuous h).comp (continuous_apply a)).add ih
  exact isClosed_eq (hcont Finset.univ) continuous_const

private lemma isCompact_simplexWeakDual (κ : Type*) [Fintype κ] (μ : Measure Ω) :
    IsCompact (simplexWeakDual κ μ) :=
  (isCompact_univ_pi fun _ ↦ isCompact_unitBoxWeakDual μ).of_isClosed_subset
    (isClosed_simplexWeakDual κ μ) (simplexWeakDual_subset_pi_unitBox μ)

private noncomputable def evalIntegrablePi {μ : Measure Ω} {ι : Type*} [Fintype ι]
    {f : Ω → ι → ℝ} (hf : Integrable f μ) (ℓ : WeakDual ℝ (Lp ℝ 1 μ)) : ι → ℝ :=
  fun i ↦ ℓ ((hf.eval i).toL1 (fun ω ↦ f ω i))

private lemma continuous_evalIntegrablePi {μ : Measure Ω} {ι : Type*} [Fintype ι]
    {f : Ω → ι → ℝ} (hf : Integrable f μ) : Continuous (evalIntegrablePi hf) :=
  continuous_pi fun i ↦ WeakDual.eval_continuous ((hf.eval i).toL1 (fun ω ↦ f ω i))

private lemma evalIntegrablePi_weightToWeakDual {μ : Measure Ω} {ι : Type*} [Fintype ι]
    {f : Ω → ι → ℝ} (hf : Integrable f μ) (w : Ω → ℝ) (hw : Measurable w)
    (hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1) :
    evalIntegrablePi hf (weightToWeakDual μ w hw hw_mem) = ∫ ω, w ω • f ω ∂μ := by
  have hwf : Integrable (fun ω ↦ w ω • f ω) μ :=
    hf.bdd_smul 1 hw.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_mem ω).1]; exact (hw_mem ω).2)
  ext i
  rw [evalIntegrablePi, weightToWeakDual_toL1 w hw hw_mem (hf.eval i),
    eval_integral (fun j ↦ hwf.eval j) i]
  rfl

private lemma exists_bounded_perturbation_zero_integral {μ : Measure Ω} [IsFiniteMeasure μ]
    [IsAtomless μ] {ι : Type*} [Fintype ι] {g : Ω → ι → ℝ} (hg : Integrable g μ)
    {E : Set Ω} (hE : MeasurableSet E) (hE_pos : 0 < μ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : Ω → ℝ), Measurable δ ∧ (∀ ω, |δ ω| ≤ ε) ∧ (∀ ω ∉ E, δ ω = 0) ∧
      (∃ B, MeasurableSet B ∧ B ⊆ E ∧ ∫ ω in B, δ ω ∂μ ≠ 0) ∧
      ∫ ω, δ ω • g ω ∂μ = 0 := by
  classical
  let m := Fintype.card ι + 1
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hm_top : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  have hsum_t : ∑ _j : Fin m, (μ E / m) = μ E := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel hm_ne hm_top]
  obtain ⟨B, hB_meas, hB_disj, hB_union, hB_eq⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hE (measure_lt_top μ E)
      (Finset.univ_nonempty (α := Fin m)) hsum_t
  have hB_m : ∀ j, MeasurableSet (B j) := fun j ↦ hB_meas j (Finset.mem_univ j)
  have hB_sub : ∀ j, B j ⊆ E := fun j ↦
    (subset_biUnion_of_mem (Finset.mem_univ j)).trans_eq hB_union
  have hB_pos : ∀ j, 0 < μ.real (B j) := fun j ↦ by
    rw [Measure.real, hB_eq j (Finset.mem_univ j)]
    exact ENNReal.toReal_pos (ENNReal.div_pos hE_pos.ne' hm_top).ne'
      (ENNReal.div_ne_top (measure_ne_top μ E) hm_ne)
  let v : Fin m → ι → ℝ := fun j ↦ ∫ ω in B j, g ω ∂μ
  have hdep : ¬ LinearIndependent ℝ v := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hle
    exact Nat.not_succ_le_self (Fintype.card ι) hle
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c₀, hc₀_sum, j₀, hcj₀⟩ := hdep
  let M : ℝ := (∑ j, |c₀ j|) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  let c : Fin m → ℝ := fun j ↦ (ε / M) * c₀ j
  have hc_abs : ∀ j, |c j| ≤ ε := fun j ↦ by
    have hj_le : |c₀ j| ≤ M :=
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (c₀ k)) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right zero_le_one)
    calc |c j| = (ε / M) * |c₀ j| := by rw [abs_mul, abs_of_pos (div_pos hε hM_pos)]
      _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left hj_le (div_pos hε hM_pos).le
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  have hc_j₀ : c j₀ ≠ 0 := mul_ne_zero (div_pos hε hM_pos).ne' hcj₀
  have hc_sum : ∑ j, c j • v j = 0 := by
    rw [show (∑ j, c j • v j) = (ε / M) • ∑ j, c₀ j • v j from by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [c, mul_smul],
      hc₀_sum, smul_zero]
  let δ : Ω → ℝ := fun ω ↦ ∑ j, (B j).indicator (fun _ ↦ c j) ω
  have hδ_meas : Measurable δ := Finset.measurable_sum _ fun j _ ↦
    measurable_const.indicator (hB_m j)
  have hδ_on_B : ∀ j, ∀ ω ∈ B j, δ ω = c j := fun j ω hω ↦ by
    change (∑ k, (B k).indicator (fun _ ↦ c k) ω) = c j
    rw [Finset.sum_eq_single j]
    · exact indicator_of_mem hω _
    · intro k _ hkj
      exact indicator_of_notMem (Disjoint.notMem_of_mem_left
        (hB_disj (Finset.mem_univ j) (Finset.mem_univ k) hkj.symm) hω) _
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  have hδ_off_E : ∀ ω ∉ E, δ ω = 0 := fun ω hω ↦
    Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hωj ↦ hω (hB_sub j hωj)) _
  have hδ_abs : ∀ ω, |δ ω| ≤ ε := fun ω ↦ by
    by_cases hωE : ω ∈ E
    · rw [← hB_union, mem_iUnion₂] at hωE
      obtain ⟨j, _, hωj⟩ := hωE; rw [hδ_on_B j ω hωj]; exact hc_abs j
    · rw [hδ_off_E ω hωE, abs_zero]; exact hε.le
  refine ⟨δ, hδ_meas, hδ_abs, hδ_off_E, ⟨B j₀, hB_m j₀, hB_sub j₀, ?_⟩, ?_⟩
  · rw [setIntegral_congr_fun (hB_m j₀) (fun ω hω ↦ hδ_on_B j₀ ω hω), setIntegral_const,
      smul_eq_mul]
    exact mul_ne_zero (hB_pos j₀).ne' hc_j₀
  · have h_sum_fn : (fun ω ↦ δ ω • g ω) = fun ω ↦ ∑ j, (B j).indicator (c j • g) ω := by
      ext ω i; simp only [δ, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hωj : ω ∈ B j <;> simp [hωj]
    have hterm : ∀ j, (∫ ω, (B j).indicator (c j • g) ω ∂μ) = c j • v j := fun j ↦
      (integral_indicator (hB_m j)).trans (integral_smul (c j) g)
    rw [h_sum_fn, integral_finsetSum _ fun j _ ↦ (hg.smul (c j)).indicator (hB_m j)]
    simp_rw [hterm]
    exact hc_sum

private lemma ae_sum_densities_eq_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {κ : Type*} [Fintype κ] {w : κ → Ω → ℝ} (hw : ∀ k, Measurable (w k))
    (hw_mem : ∀ k ω, w k ω ∈ Icc (0 : ℝ) 1)
    (hsum : ∀ h : Lp ℝ 1 μ, ∑ k, weightToWeakDual μ (w k) (hw k) (hw_mem k) h = ∫ ω, h ω ∂μ) :
    ∀ᵐ ω ∂μ, ∑ k, w k ω = 1 := by
  have hw_int : ∀ k, Integrable (w k) μ := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hw k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_mem k ω).1]; exact (hw_mem k ω).2)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_finsetSum _ fun k _ ↦ hw_int k) (integrable_const (1 : ℝ)) fun s hs _ ↦ ?_
  have h_ind := hsum (indicatorConstLp 1 hs (measure_ne_top μ s) 1)
  have h_lhs : (∑ k, weightToWeakDual μ (w k) (hw k) (hw_mem k)
      (indicatorConstLp 1 hs (measure_ne_top μ s) 1)) = ∫ ω in s, ∑ k, w k ω ∂μ := by
    simp_rw [weightToWeakDual_indicatorConstLp_one _ (hw _) (hw_mem _) hs]
    exact (integral_finsetSum _ fun k _ ↦ (hw_int k).integrableOn).symm
  have h_rhs : (∫ ω, indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ) ω ∂μ) =
      ∫ _ in s, (1 : ℝ) ∂μ := by
    rw [integral_indicatorConstLp hs (measure_ne_top μ s) (1 : ℝ), setIntegral_const]
  exact h_lhs.symm.trans (h_ind.trans h_rhs)

private lemma ae_binary_of_no_overlap {μ : Measure Ω} {κ : Type*} [Fintype κ]
    {w : κ → Ω → ℝ} (hw_mem : ∀ k ω, w k ω ∈ Icc (0 : ℝ) 1)
    (hsum_ae : ∀ᵐ ω ∂μ, ∑ k, w k ω = 1)
    (hno_overlap : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ n : ℕ,
      μ {ω | 1 / ((n : ℝ) + 3) ≤ w k₁ ω ∧ 1 / ((n : ℝ) + 3) ≤ w k₂ ω} = 0) :
    ∀ k, ∀ᵐ ω ∂μ, w k ω = 0 ∨ w k ω = 1 := by
  classical
  intro k
  have hnull_pairs : ∀ᵐ ω ∂μ, ∀ j, j ≠ k → ∀ n : ℕ,
      ¬ (1 / ((n : ℝ) + 3) ≤ w k ω ∧ 1 / ((n : ℝ) + 3) ≤ w j ω) := by
    rw [ae_all_iff]; intro j
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hjk).elim
    · simp only [ne_eq, hjk, not_false_eq_true, forall_true_left, ae_all_iff]
      exact fun n ↦ measure_mono_null (fun _ hω ↦ by simpa using hω)
        (hno_overlap k j (Ne.symm hjk) n)
  filter_upwards [hsum_ae, hnull_pairs] with ω hsum hpair
  by_contra hnot; push Not at hnot
  have hwk_pos : 0 < w k ω := lt_of_le_of_ne (hw_mem k ω).1 hnot.1.symm
  have hwk_lt : w k ω < 1 := lt_of_le_of_ne (hw_mem k ω).2 hnot.2
  have hex_j : ∃ j, j ≠ k ∧ 0 < w j ω := by
    by_contra hall; push Not at hall
    have hsum_eq : ∑ j, w j ω = w k ω := Finset.sum_eq_single k
      (fun j _ hjk ↦ le_antisymm (hall j hjk) (hw_mem j ω).1)
      fun hk ↦ (hk (Finset.mem_univ k)).elim
    linarith
  obtain ⟨j, hjk, hwj_pos⟩ := hex_j
  let ε : ℝ := min (w k ω) (w j ω)
  have hε_pos : 0 < ε := lt_min hwk_pos hwj_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have h_inv_le : 1 / ((n : ℝ) + 3) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3), mul_comm]
    exact ((div_lt_iff₀ hε_pos).mp (hn.trans (by linarith))).le
  exact hpair j hjk n ⟨h_inv_le.trans (min_le_left _ _), h_inv_le.trans (min_le_right _ _)⟩

/-- **Dvoretzky–Wald–Wolfowitz measurable simplex partition theorem** (coordinate space form):
over an atomless finite measure space $(\Omega, \mu)$, for every finite family of $\mu$-integrable
functions $f_k : \Omega \to \mathbb{R}^\iota$ ($k \in \kappa$, $\kappa$ finite and nonempty, $\iota$
finite) and every measurable simplex weight $\beta : \Omega \to \kappa \to \mathbb{R}$ satisfying
$\beta_k(\omega) \ge 0$ and $\sum_{k \in \kappa} \beta_k(\omega) = 1$ for $\mu$-almost every
$\omega$, there exists a measurable pairwise disjoint partition $(B_k)_{k \in \kappa}$ of $\Omega$
such that $\sum_{k \in \kappa} \int_{B_k} f_k\,d\mu = \int_\Omega \sum_{k \in \kappa}
\beta_k(\omega)\,f_k(\omega)\,d\mu(\omega)$. -/
theorem IsAtomless.exists_measurable_partition_sum_setIntegral_eq {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]
    {f : κ → Ω → ι → ℝ} (hf : ∀ k, Integrable (f k) μ) {β : Ω → κ → ℝ}
    (hβ_meas : ∀ k, Measurable (fun ω ↦ β ω k)) (hβ_nonneg : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ β ω k)
    (hβ_sum : ∀ᵐ ω ∂μ, ∑ k, β ω k = 1) :
    ∃ B : κ → Set Ω, (∀ k, MeasurableSet (B k)) ∧ Pairwise (Disjoint on B) ∧
      (⋃ k, B k) = univ ∧
      ∑ k, ∫ ω in B k, f k ω ∂μ = ∫ ω, (∑ k, β ω k • f k ω) ∂μ := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let G : Set Ω := (⋂ k : κ, {ω | (0 : ℝ) ≤ β ω k}) ∩ {ω | ∑ k, β ω k = (1 : ℝ)}
  have hG_meas : MeasurableSet G :=
    (MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const (hβ_meas k)).inter
      (measurableSet_eq_fun (Finset.measurable_sum _ fun k _ ↦ hβ_meas k) measurable_const)
  have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G := by
    filter_upwards [hβ_nonneg, hβ_sum] with ω h1 h2 using ⟨mem_iInter.mpr h1, h2⟩
  let β' : κ → Ω → ℝ := fun k ω ↦ if ω ∈ G then β ω k else if k = k₀ then 1 else 0
  have hβ'_meas : ∀ k, Measurable (β' k) := fun k ↦
    Measurable.ite hG_meas (hβ_meas k) measurable_const
  have hβ'_ae : ∀ k, β' k =ᵐ[μ] fun ω ↦ β ω k := fun k ↦ by
    filter_upwards [hG_ae] with ω hω using ite_eq_left_iff.mpr fun h ↦ (h hω).elim
  have hβ'_sum_pt : ∀ ω, ∑ k, β' k ω = 1 := fun ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [β', hω, ↓reduceIte]; exact hω.2
    · simp [β', hω]
  have hβ'_mem : ∀ k ω, β' k ω ∈ Icc (0 : ℝ) 1 := fun k ω ↦ by
    by_cases hω : ω ∈ G
    · simp only [β', hω, ↓reduceIte]
      have hnn : ∀ j, 0 ≤ β ω j := mem_iInter.mp hω.1
      exact ⟨hnn k, hω.2 ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)⟩
    · simp only [β', hω, ↓reduceIte]; split_ifs <;> norm_num
  let y : ι → ℝ := ∫ ω, (∑ k, β ω k • f k ω) ∂μ
  let T : (κ → WeakDual ℝ (Lp ℝ 1 μ)) → ι → ℝ := fun ℓ ↦ ∑ k, evalIntegrablePi (hf k) (ℓ k)
  have hT_cont : Continuous T := by
    have : ∀ s : Finset κ, Continuous
        (fun ℓ : κ → WeakDual ℝ (Lp ℝ 1 μ) ↦ ∑ k ∈ s, evalIntegrablePi (hf k) (ℓ k)) := by
      intro s; induction s using Finset.induction with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_evalIntegrablePi (hf a)).comp (continuous_apply a)).add ih
    exact this Finset.univ
  let F : Set (κ → WeakDual ℝ (Lp ℝ 1 μ)) := simplexWeakDual κ μ ∩ {ℓ | T ℓ = y}
  have hF_comp : IsCompact F :=
    (isCompact_simplexWeakDual κ μ).inter_right (isClosed_eq hT_cont continuous_const)
  let ℓ_init : κ → WeakDual ℝ (Lp ℝ 1 μ) :=
    fun k ↦ weightToWeakDual μ (β' k) (hβ'_meas k) (hβ'_mem k)
  have hℓ_init_mem : ℓ_init ∈ F := by
    refine ⟨⟨fun k h hh ↦ (weightToWeakDual_mem_unitBoxWeakDual μ (β' k)
        (hβ'_meas k) (hβ'_mem k)).1 h hh, fun h ↦ ?_⟩, ?_⟩
    · simp only [ℓ_init, weightToWeakDual_apply]
      rw [← integral_finsetSum _ fun k _ ↦ integrable_weight_mul_lp (hβ'_meas k) (hβ'_mem k) h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp_rw [← Finset.sum_mul, hβ'_sum_pt ω, one_mul]
    · change ∑ k, evalIntegrablePi (hf k) (ℓ_init k) = y
      simp_rw [ℓ_init, evalIntegrablePi_weightToWeakDual]
      have hint' : ∀ k, Integrable (fun ω ↦ β' k ω • f k ω) μ := fun k ↦
        (hf k).bdd_smul 1 (hβ'_meas k).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hβ'_mem k ω).1]; exact (hβ'_mem k ω).2)
      rw [← integral_finsetSum _ fun k _ ↦ hint' k]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hβ'_ae] with ω hω
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hω k]
  obtain ⟨ℓ₀, hℓ₀_ext⟩ := hF_comp.extremePoints_nonempty ⟨ℓ_init, hℓ_init_mem⟩
  rw [mem_extremePoints_iff_left] at hℓ₀_ext
  rcases hℓ₀_ext with ⟨⟨hℓ₀_S, hℓ₀_T⟩, hℓ₀_extr⟩
  have hℓ₀_box : ∀ k, ℓ₀ k ∈ unitBoxWeakDual μ :=
    fun k ↦ simplexWeakDual_subset_pi_unitBox μ hℓ₀_S k (mem_univ k)
  choose w hw hw_mem hw_eq using fun k ↦ exists_density_of_mem_unitBoxWeakDual (hℓ₀_box k)
  have hsum_L1 : ∀ h : Lp ℝ 1 μ,
      ∑ k, weightToWeakDual μ (w k) (hw k) (hw_mem k) h = ∫ ω, h ω ∂μ := fun h ↦ by
    simpa only [← hw_eq] using hℓ₀_S.2 h
  have hw_sum_ae : ∀ᵐ ω ∂μ, ∑ k, w k ω = 1 := ae_sum_densities_eq_one hw hw_mem hsum_L1
  have hpair_le_sum : ∀ {j₁ j₂ : κ}, j₁ ≠ j₂ → ∀ ω, w j₁ ω + w j₂ ω ≤ ∑ k, w k ω := by
    intro j₁ j₂ hj ω; rw [← Finset.sum_pair (f := fun k ↦ w k ω) hj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (hw_mem k ω).1
  have hsplit_two : ∀ {j₁ j₂ : κ}, j₁ ≠ j₂ → ∀ g : κ → ℝ,
      ∑ k, g k = g j₁ + g j₂ + ∑ k ∈ (Finset.univ.erase j₁).erase j₂, g k := by
    intro j₁ j₂ hj g
    have hj₂ : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), ← Finset.add_sum_erase _ _ hj₂, add_assoc]
  have hno_overlap : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ n : ℕ,
      μ {ω | 1 / ((n : ℝ) + 3) ≤ w k₁ ω ∧ 1 / ((n : ℝ) + 3) ≤ w k₂ ω} = 0 := by
    intro k₁ k₂ hk12 n
    let ε : ℝ := 1 / ((n : ℝ) + 3)
    have hε : 0 < ε := by positivity
    let S₁ : Set Ω := {ω | ∑ k, w k ω = (1 : ℝ)}
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun k _ ↦ hw k) measurable_const
    let E₀ : Set Ω := {ω | ε ≤ w k₁ ω ∧ ε ≤ w k₂ ω}
    let E : Set Ω := E₀ ∩ S₁
    have hE_meas : MeasurableSet E :=
      ((measurableSet_le measurable_const (hw k₁)).inter
        (measurableSet_le measurable_const (hw k₂))).inter hS₁_meas
    by_contra hE₀_ne
    have hE_pos : 0 < μ E := pos_iff_ne_zero.mpr fun hE0 ↦ hE₀_ne <|
      measure_mono_null (fun ω hω ↦ (em (ω ∈ S₁)).elim (fun h1 ↦ Or.inl ⟨hω, h1⟩) Or.inr)
        (measure_union_null hE0 (mem_ae_iff.mp hw_sum_ae))
    obtain ⟨δ, hδ_meas, hδ_abs, hδ_off, ⟨B₀, hB₀_m, _, hB₀_int⟩, hδ_zero⟩ :=
      exists_bounded_perturbation_zero_integral ((hf k₁).sub (hf k₂)) hE_meas hE_pos hε
    have hw_ub : ∀ {j₁ j₂ : κ}, j₁ ≠ j₂ → ∀ {ω : Ω}, ω ∈ E → ε ≤ w j₂ ω → w j₁ ω + ε ≤ 1 := by
      intro j₁ j₂ hj ω hω hj₂; have hsum1 : ∑ k, w k ω = 1 := hω.2
      linarith [hpair_le_sum hj ω, hsum1]
    let w_step : ℝ → κ → Ω → ℝ := fun s k ω ↦
      if k = k₁ then w k ω + s * δ ω else if k = k₂ then w k ω - s * δ ω else w k ω
    have hw_step_meas : ∀ s k, Measurable (w_step s k) := fun s k ↦ by
      by_cases hk1 : k = k₁
      · have : w_step s k = fun ω ↦ w k ω + s * δ ω := funext fun ω ↦ by simp [w_step, hk1]
        exact this ▸ (hw k).add (measurable_const.mul hδ_meas)
      · by_cases hk2 : k = k₂
        · subst hk2
          have : w_step s k = fun ω ↦ w k ω - s * δ ω := funext fun ω ↦ by simp [w_step, hk1]
          exact this ▸ (hw k).sub (measurable_const.mul hδ_meas)
        · have : w_step s k = w k := funext fun ω ↦ by simp [w_step, hk1, hk2]
          exact this ▸ hw k
    have hw_step_mem : ∀ {s : ℝ}, |s| ≤ 1 → ∀ k ω, w_step s k ω ∈ Icc (0 : ℝ) 1 := by
      intro s hs k ω
      by_cases hωE : ω ∈ E
      · have hsδ : |s * δ ω| ≤ ε := by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hδ_abs ω)
        have h_b := abs_le.mp hsδ
        by_cases hk1 : k = k₁
        · subst hk1; simp only [w_step, ↓reduceIte, mem_Icc]
          exact ⟨by linarith [hωE.1.1, h_b.1], by linarith [hw_ub hk12 hωE hωE.1.2, h_b.2]⟩
        · by_cases hk2 : k = k₂
          · subst hk2; simp only [w_step, hk1, ↓reduceIte, mem_Icc]
            exact ⟨by linarith [hωE.1.2, h_b.2], by linarith [hw_ub hk12.symm hωE hωE.1.1, h_b.1]⟩
          · simpa [w_step, hk1, hk2] using hw_mem k ω
      · have hδ0 := hδ_off ω hωE
        by_cases hk1 : k = k₁
        · simpa [w_step, hk1, hδ0] using hw_mem k ω
        · by_cases hk2 : k = k₂ <;> simpa [w_step, hk1, hk2, hδ0] using hw_mem k ω
    have hw_step_F : ∀ {s : ℝ} (hs : |s| ≤ 1),
        (fun k ↦ weightToWeakDual μ (w_step s k) (hw_step_meas s k) (hw_step_mem hs k)) ∈ F := by
      intro s hs
      have hpt : ∀ ω, ∑ k, w_step s k ω = ∑ k, w k ω := fun ω ↦ by
        rw [hsplit_two hk12 (fun k ↦ w_step s k ω), hsplit_two hk12 (fun k ↦ w k ω)]
        have hrest : ∑ k ∈ (Finset.univ.erase k₁).erase k₂, w_step s k ω =
            ∑ k ∈ (Finset.univ.erase k₁).erase k₂, w k ω :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
            have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [w_step, hk1, hk2]
        simp only [w_step, ↓reduceIte, hk12.symm, hrest]; ring
      refine ⟨⟨fun k h hh ↦ (weightToWeakDual_mem_unitBoxWeakDual μ (w_step s k)
          (hw_step_meas s k) (hw_step_mem hs k)).1 h hh, fun h ↦ ?_⟩, ?_⟩
      · rw [← hsum_L1 h]; simp only [weightToWeakDual_apply]
        rw [← integral_finsetSum _ fun k _ ↦
            integrable_weight_mul_lp (hw_step_meas s k) (hw_step_mem hs k) h,
          ← integral_finsetSum _ fun k _ ↦ integrable_weight_mul_lp (hw k) (hw_mem k) h]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          simp_rw [← Finset.sum_mul, hpt ω])
      · have hℓ₀_Ty : T ℓ₀ = y := hℓ₀_T
        change ∑ k, evalIntegrablePi (hf k)
          (weightToWeakDual μ (w_step s k) (hw_step_meas s k) (hw_step_mem hs k)) = y
        rw [← hℓ₀_Ty]; simp only [T, hw_eq, evalIntegrablePi_weightToWeakDual]
        have hint_w' : ∀ k, Integrable (fun ω ↦ w_step s k ω • f k ω) μ := fun k ↦
          (hf k).bdd_smul 1 (hw_step_meas s k).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (hw_step_mem hs k ω).1]
              exact (hw_step_mem hs k ω).2)
        have hint_w : ∀ k, Integrable (fun ω ↦ w k ω • f k ω) μ := fun k ↦
          (hf k).bdd_smul 1 (hw k).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw_mem k ω).1]; exact (hw_mem k ω).2)
        rw [← integral_finsetSum _ fun k _ ↦ hint_w' k,
          ← integral_finsetSum _ fun k _ ↦ hint_w k]
        have hdiff_fn : (fun ω ↦ ∑ k, w_step s k ω • f k ω) =
            fun ω ↦ (∑ k, w k ω • f k ω) + s • (δ ω • (f k₁ - f k₂) ω) := by
          ext ω i
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [hsplit_two hk12 (fun k ↦ w_step s k ω * f k ω i),
            hsplit_two hk12 (fun k ↦ w k ω * f k ω i)]
          have hrest : ∑ k ∈ (Finset.univ.erase k₁).erase k₂, w_step s k ω * f k ω i =
              ∑ k ∈ (Finset.univ.erase k₁).erase k₂, w k ω * f k ω i :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
              have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [w_step, hk1, hk2]
          simp only [w_step, ↓reduceIte, hk12.symm, hrest]; ring
        have hint_δ : Integrable (fun ω ↦ δ ω • (f k₁ - f k₂) ω) μ :=
          ((hf k₁).sub (hf k₂)).bdd_smul ε hδ_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hδ_abs ω)
        have hint_sδ : Integrable (fun ω ↦ s • (δ ω • (f k₁ - f k₂) ω)) μ := hint_δ.smul s
        rw [hdiff_fn, integral_add (integrable_finsetSum _ fun k _ ↦ hint_w k) hint_sδ,
          integral_smul s (fun ω ↦ δ ω • (f k₁ - f k₂) ω), hδ_zero, smul_zero, add_zero]
    have hs1 : |(1 : ℝ)| ≤ 1 := by norm_num
    have hsn1 : |(-1 : ℝ)| ≤ 1 := by norm_num
    let ℓ_plus := fun k ↦ weightToWeakDual μ (w_step 1 k) (hw_step_meas 1 k) (hw_step_mem hs1 k)
    let ℓ_minus := fun k ↦
      weightToWeakDual μ (w_step (-1) k) (hw_step_meas (-1) k) (hw_step_mem hsn1 k)
    have hmid : midpoint ℝ ℓ_plus ℓ_minus = ℓ₀ := by
      funext k; apply DFunLike.ext; intro h
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      change (2 : ℝ)⁻¹ * (ℓ_plus k h + ℓ_minus k h) = ℓ₀ k h
      rw [hw_eq k]; simp only [ℓ_plus, ℓ_minus, weightToWeakDual_apply]
      rw [← integral_add (integrable_weight_mul_lp (hw_step_meas 1 k) (hw_step_mem hs1 k) h)
        (integrable_weight_mul_lp (hw_step_meas (-1) k) (hw_step_mem hsn1 k) h),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hk1 : k = k₁
      · subst hk1; simp only [w_step, ↓reduceIte]; ring
      · by_cases hk2 : k = k₂
        · subst hk2; simp only [w_step, hk1, ↓reduceIte]; ring
        · simp only [w_step, hk1, hk2, ↓reduceIte]; ring
    have heq_plus : ℓ_plus = ℓ₀ := hℓ₀_extr ℓ_plus (hw_step_F hs1) ℓ_minus (hw_step_F hsn1)
      (hmid ▸ midpoint_mem_openSegment _ _)
    have heval := congrArg (fun ℓ : κ → WeakDual ℝ (Lp ℝ 1 μ) ↦
      ℓ k₁ (indicatorConstLp 1 hB₀_m (measure_ne_top μ B₀) 1)) heq_plus
    simp only [ℓ_plus, hw_eq k₁,
      weightToWeakDual_indicatorConstLp_one _ (hw_step_meas 1 k₁) (hw_step_mem hs1 k₁) hB₀_m,
      weightToWeakDual_indicatorConstLp_one _ (hw k₁) (hw_mem k₁) hB₀_m] at heval
    have hint_wk1 : IntegrableOn (w k₁) B₀ μ :=
      ((integrable_const (1 : ℝ)).mono' (hw k₁).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw_mem k₁ ω).1]; exact (hw_mem k₁ ω).2)).integrableOn
    have hint_δB : IntegrableOn δ B₀ μ :=
      ((integrable_const ε).mono' hδ_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hδ_abs ω)).integrableOn
    have hplus_k1 : ∫ ω in B₀, w_step 1 k₁ ω ∂μ = (∫ ω in B₀, w k₁ ω ∂μ) + ∫ ω in B₀, δ ω ∂μ := by
      simp only [w_step, ↓reduceIte, one_mul]; exact integral_add hint_wk1 hint_δB
    exact hB₀_int (by linarith)
  have hw_bin : ∀ k, ∀ᵐ ω ∂μ, w k ω = 0 ∨ w k ω = 1 :=
    ae_binary_of_no_overlap hw_mem hw_sum_ae hno_overlap
  let D : Set Ω :=
    {ω | ∑ k, w k ω = (1 : ℝ)} ∩ ⋂ k : κ, ({ω | w k ω = (0 : ℝ)} ∪ {ω | w k ω = (1 : ℝ)})
  have hD_meas : MeasurableSet D :=
    (measurableSet_eq_fun (Finset.measurable_sum _ fun k _ ↦ hw k) measurable_const).inter
      (MeasurableSet.iInter fun k ↦
        (measurableSet_eq_fun (hw k) measurable_const).union
          (measurableSet_eq_fun (hw k) measurable_const))
  have hD_ae : ∀ᵐ ω ∂μ, ω ∈ D := by
    filter_upwards [hw_sum_ae, ae_all_iff.mpr hw_bin] with ω h1 h2 using ⟨h1, mem_iInter.mpr h2⟩
  let B : κ → Set Ω := fun k ↦ (D ∩ {ω | w k ω = (1 : ℝ)}) ∪ (if k = k₀ then Dᶜ else ∅)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    refine (hD_meas.inter (measurableSet_eq_fun (hw k) measurable_const)).union ?_
    by_cases hk : k = k₀
    · simpa [hk] using hD_meas.compl
    · simp [hk]
  have hB_disj : Pairwise (Disjoint on B) := by
    intro k₁ k₂ hk12; refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    rcases h1 with ⟨hωD, hw1⟩ | h1c
    · rcases h2 with ⟨_, hw2⟩ | h2c
      · have hsum1 : ∑ k, w k ω = 1 := hωD.1
        have h1val : w k₁ ω = 1 := hw1; have h2val : w k₂ ω = 1 := hw2
        linarith [hpair_le_sum hk12 ω]
      · by_cases hk2 : k₂ = k₀
        · simp only [hk2, ↓reduceIte, mem_compl_iff] at h2c; exact h2c hωD
        · simp [hk2] at h2c
    · by_cases hk1 : k₁ = k₀
      · simp only [hk1, ↓reduceIte, mem_compl_iff] at h1c
        rcases h2 with ⟨hωD, _⟩ | h2c
        · exact h1c hωD
        · simp [show k₂ ≠ k₀ from hk1 ▸ hk12.symm] at h2c
      · simp [hk1] at h1c
  have hB_union : (⋃ k, B k) = univ := by
    ext ω; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hωD : ω ∈ D
    · have hex1 : ∃ k, w k ω = 1 := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ k, w k ω = 0 := Finset.sum_eq_zero fun k _ ↦
          (mem_iInter.mp hωD.2 k).resolve_right (hall k)
        have hsum1 : ∑ k, w k ω = 1 := hωD.1; linarith
      obtain ⟨k, hwk⟩ := hex1; exact ⟨k, Or.inl ⟨hωD, hwk⟩⟩
    · exact ⟨k₀, Or.inr (by simp [hωD])⟩
  have hw_eq_ind : ∀ k, (fun ω ↦ w k ω • f k ω) =ᵐ[μ] (B k).indicator (f k) := fun k ↦ by
    filter_upwards [hD_ae] with ω hωD
    have hnotc : ω ∉ (if k = k₀ then Dᶜ else ∅) := by by_cases hk : k = k₀ <;> simp [hk, hωD]
    rcases mem_iInter.mp hωD.2 k with h0 | h1
    · have h0val : w k ω = 0 := h0
      have hnotB : ω ∉ B k := fun hB ↦ hB.elim (fun h ↦ by have : w k ω = 1 := h.2; linarith) hnotc
      simp [h0val, hnotB]
    · have h1val : w k ω = 1 := h1
      have hmemB : ω ∈ B k := Or.inl ⟨hωD, h1⟩
      simp [h1val, hmemB]
  refine ⟨B, hB_meas, hB_disj, hB_union, ?_⟩
  have hterm : ∀ k, ∫ ω in B k, f k ω ∂μ = evalIntegrablePi (hf k) (ℓ₀ k) := fun k ↦ by
    rw [hw_eq k, evalIntegrablePi_weightToWeakDual, ← integral_indicator (hB_meas k)]
    exact integral_congr_ae (hw_eq_ind k).symm
  simp_rw [hterm]; exact hℓ₀_T

/-- **Dvoretzky–Wald–Wolfowitz measurable simplex partition theorem** on a finite-dimensional real
normed space $F$. -/
theorem IsAtomless.exists_measurable_partition_sum_setIntegral_eq_finiteDimensional
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ] {κ F : Type*} [Fintype κ] [Nonempty κ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : κ → Ω → F} (hf : ∀ k, Integrable (f k) μ) {β : Ω → κ → ℝ}
    (hβ_meas : ∀ k, Measurable (fun ω ↦ β ω k)) (hβ_nonneg : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ β ω k)
    (hβ_sum : ∀ᵐ ω ∂μ, ∑ k, β ω k = 1) :
    ∃ B : κ → Set Ω, (∀ k, MeasurableSet (B k)) ∧ Pairwise (Disjoint on B) ∧
      (⋃ k, B k) = univ ∧
      ∑ k, ∫ ω in B k, f k ω ∂μ = ∫ ω, (∑ k, β ω k • f k ω) ∂μ := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  obtain ⟨B, hBm, hBd, hBu, hBeq⟩ := IsAtomless.exists_measurable_partition_sum_setIntegral_eq
    (f := fun k ω ↦ e (f k ω)) (fun k ↦ e.toContinuousLinearMap.integrable_comp (hf k))
    hβ_meas hβ_nonneg hβ_sum
  refine ⟨B, hBm, hBd, hBu, e.injective ?_⟩
  rw [map_sum]
  simp_rw [← e.integral_comp_comm]
  rw [hBeq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp [map_sum, map_smul])

end SimplexPartition

/-! ### Bang-Bang Barycenter Principle and Lyapunov's Convexity and Compactness Theorems -/

section BangBangAndLyapunov

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Bang-bang barycenter theorem** (coordinate space form): over an atomless finite measure space
$(\Omega, \mu)$, for every $\mu$-integrable $f : \Omega \to \mathbb{R}^\iota$ ($\iota$ finite) and
every measurable weight $w : \Omega \to \mathbb{R}$ satisfying $w(\omega) \in [0, 1]$ for
$\mu$-almost every $\omega$, there exists a measurable set $B \subseteq \Omega$ such that
$\int_B f\,d\mu = \int_\Omega w(\omega)\,f(\omega)\,d\mu(\omega)$. -/
theorem IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {ι : Type*} [Fintype ι] {f : Ω → ι → ℝ}
    (hf : Integrable f μ) {w : Ω → ℝ} (hw : Measurable w)
    (hw_mem : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = ∫ ω, w ω • f ω ∂μ := by
  let f_pair : Bool → Ω → ι → ℝ := fun b ↦ if b then f else 0
  let β : Ω → Bool → ℝ := fun ω b ↦ if b then w ω else 1 - w ω
  have hf_pair : ∀ b, Integrable (f_pair b) μ := fun b ↦ by
    cases b <;> simp [f_pair, hf, integrable_zero]
  have hβ_meas : ∀ b, Measurable (fun ω ↦ β ω b) := fun b ↦ by
    cases b
    · exact measurable_const.sub hw
    · exact hw
  have hβ_nn : ∀ᵐ ω ∂μ, ∀ b, 0 ≤ β ω b := by
    filter_upwards [hw_mem] with ω hω b
    cases b
    · exact sub_nonneg.mpr hω.2
    · exact hω.1
  have hβ_sum : ∀ᵐ ω ∂μ, ∑ b : Bool, β ω b = 1 :=
    Filter.Eventually.of_forall fun ω ↦ by simp [β]
  obtain ⟨B, hBm, _, _, hBeq⟩ := IsAtomless.exists_measurable_partition_sum_setIntegral_eq
    hf_pair hβ_meas hβ_nn hβ_sum
  refine ⟨B true, hBm true, ?_⟩
  simpa [f_pair, β] using hBeq

/-- **Bang-bang barycenter theorem** on a finite-dimensional real normed space $F$. -/
theorem IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc_finiteDimensional
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : Ω → F}
    (hf : Integrable f μ) {w : Ω → ℝ} (hw : Measurable w)
    (hw_mem : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = ∫ ω, w ω • f ω ∂μ := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  obtain ⟨B, hBm, hBeq⟩ := IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc
    (f := fun ω ↦ e (f ω)) (e.toContinuousLinearMap.integrable_comp hf) hw hw_mem
  refine ⟨B, hBm, e.injective ?_⟩
  rw [← e.integral_comp_comm, hBeq, ← e.integral_comp_comm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (map_smul e (w ω) (f ω)).symm)

/-- **Halmos's scaling lemma** (coordinate space form): over an atomless finite measure $\mu$, for
every $\mu$-integrable $f : \Omega \to \mathbb{R}^\iota$, every measurable $A \subseteq \Omega$,
and every $t \in [0, 1]$, there exists a measurable subset $B \subseteq A$ such that
$\int_B f\,d\mu = t \cdot \int_A f\,d\mu$. -/
theorem IsAtomless.exists_measurableSet_subset_setIntegral_eq_smul {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {ι : Type*} [Fintype ι] {f : Ω → ι → ℝ}
    (hf : Integrable f μ) {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ ∫ ω in B, f ω ∂μ = t • ∫ ω in A, f ω ∂μ := by
  have : IsAtomless (μ.restrict A) := IsAtomless.restrict hA
  obtain ⟨B₀, hB₀, hBeq⟩ := IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc
    (μ := μ.restrict A) hf.integrableOn (w := fun _ ↦ t) measurable_const
    (Filter.Eventually.of_forall fun _ ↦ ht)
  refine ⟨B₀ ∩ A, hB₀.inter hA, inter_subset_right, ?_⟩
  have hrestr : μ.restrict (B₀ ∩ A) = (μ.restrict A).restrict B₀ :=
    (Measure.restrict_restrict hB₀).symm
  change ∫ ω, f ω ∂(μ.restrict (B₀ ∩ A)) = t • ∫ ω in A, f ω ∂μ
  rw [hrestr, hBeq, integral_smul]

/-- **Halmos's scaling lemma** on a finite-dimensional real normed space $F$. -/
theorem IsAtomless.exists_measurableSet_subset_setIntegral_eq_smul_finiteDimensional
    {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : Ω → F}
    (hf : Integrable f μ) {A : Set Ω} (hA : MeasurableSet A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ ∫ ω in B, f ω ∂μ = t • ∫ ω in A, f ω ∂μ := by
  have : IsAtomless (μ.restrict A) := IsAtomless.restrict hA
  obtain ⟨B₀, hB₀, hBeq⟩ :=
    IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc_finiteDimensional
      (μ := μ.restrict A) hf.integrableOn (w := fun _ ↦ t) measurable_const
      (Filter.Eventually.of_forall fun _ ↦ ht)
  refine ⟨B₀ ∩ A, hB₀.inter hA, inter_subset_right, ?_⟩
  have hrestr : μ.restrict (B₀ ∩ A) = (μ.restrict A).restrict B₀ :=
    (Measure.restrict_restrict hB₀).symm
  change ∫ ω, f ω ∂(μ.restrict (B₀ ∩ A)) = t • ∫ ω in A, f ω ∂μ
  rw [hrestr, hBeq, integral_smul]

/-- **Lyapunov's convexity theorem** for Bochner set integrals in $\mathbb{R}^\iota$: over an
atomless finite measure $\mu$, the set $\{\int_B f\,d\mu \mid B \in \Sigma\}$ is convex. -/
theorem IsAtomless.convex_range_setIntegral {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    {ι : Type*} [Fintype ι] {f : Ω → ι → ℝ} (hf : Integrable f μ) :
    Convex ℝ {v : ι → ℝ | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} := by
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ a b ha hb hab
  let w : Ω → ℝ := fun ω ↦ a * B₁.indicator 1 ω + b * B₂.indicator 1 ω
  have hw : Measurable w :=
    (measurable_const.mul (measurable_const.indicator hB₁)).add
      (measurable_const.mul (measurable_const.indicator hB₂))
  have hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1 := fun ω ↦ by
    have h1 : B₁.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := by
      by_cases h : ω ∈ B₁ <;> simp [h]
    have h2 : B₂.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := by
      by_cases h : ω ∈ B₂ <;> simp [h]
    refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
    calc a * B₁.indicator 1 ω + b * B₂.indicator 1 ω
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1.2 ha)
          (mul_le_mul_of_nonneg_left h2.2 hb)
      _ = 1 := by linarith
  obtain ⟨B, hB, hBeq⟩ := IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc hf hw
    (Filter.Eventually.of_forall hw_mem)
  refine ⟨B, hB, hBeq.trans ?_⟩
  have h_fn : (fun ω ↦ w ω • f ω) =
      fun ω ↦ a • B₁.indicator f ω + b • B₂.indicator f ω := by
    ext ω i; simp only [w, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul]
    by_cases h1 : ω ∈ B₁ <;> by_cases h2 : ω ∈ B₂ <;> simp [h1, h2]
  have ha_int : Integrable (fun ω ↦ a • B₁.indicator f ω) μ := (hf.indicator hB₁).smul a
  have hb_int : Integrable (fun ω ↦ b • B₂.indicator f ω) μ := (hf.indicator hB₂).smul b
  rw [h_fn, integral_add ha_int hb_int, integral_smul, integral_smul,
    integral_indicator hB₁, integral_indicator hB₂]

/-- **Lyapunov's compactness theorem** for Bochner set integrals in $\mathbb{R}^\iota$: over an
atomless finite measure $\mu$, the set $\{\int_B f\,d\mu \mid B \in \Sigma\}$ is compact. -/
theorem IsAtomless.isCompact_range_setIntegral {μ : Measure Ω} [IsFiniteMeasure μ] [IsAtomless μ]
    {ι : Type*} [Fintype ι] {f : Ω → ι → ℝ} (hf : Integrable f μ) :
    IsCompact {v : ι → ℝ | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} := by
  have h_eq : {v : ι → ℝ | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} =
      evalIntegrablePi hf '' unitBoxWeakDual μ := by
    ext v; simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      let w : Ω → ℝ := B.indicator 1
      have hw : Measurable w := measurable_const.indicator hB
      have hw_mem : ∀ ω, w ω ∈ Icc (0 : ℝ) 1 := fun ω ↦ by
        by_cases hω : ω ∈ B <;> simp [w, hω]
      refine ⟨weightToWeakDual μ w hw hw_mem,
        weightToWeakDual_mem_unitBoxWeakDual μ w hw hw_mem, ?_⟩
      rw [evalIntegrablePi_weightToWeakDual, ← integral_indicator hB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B <;> simp [w, hω]
    · rintro ⟨ℓ, hℓ, rfl⟩
      obtain ⟨w, hw, hw_mem, rfl⟩ := exists_density_of_mem_unitBoxWeakDual hℓ
      rw [evalIntegrablePi_weightToWeakDual]
      exact IsAtomless.exists_measurableSet_integral_eq_of_mem_Icc hf hw
        (Filter.Eventually.of_forall hw_mem)
  rw [h_eq]
  exact (isCompact_unitBoxWeakDual μ).image (continuous_evalIntegrablePi hf)

/-- **Lyapunov's convexity theorem** on a finite-dimensional real normed space $F$. -/
theorem IsAtomless.convex_range_setIntegral_finiteDimensional {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : Ω → F} (hf : Integrable f μ) :
    Convex ℝ {v : F | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have h_eq : {v : F | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} =
      e.symm '' {u | ∃ B, MeasurableSet B ∧ ∫ ω in B, e (f ω) ∂μ = u} := by
    ext v; simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨e (∫ ω in B, f ω ∂μ), ⟨B, hB, e.integral_comp_comm f⟩, e.symm_apply_apply _⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨B, hB, by rw [e.integral_comp_comm, e.symm_apply_apply]⟩
  rw [h_eq]
  exact (IsAtomless.convex_range_setIntegral
    (e.toContinuousLinearMap.integrable_comp hf)).linear_image e.symm.toLinearEquiv.toLinearMap

/-- **Lyapunov's compactness theorem** on a finite-dimensional real normed space $F$. -/
theorem IsAtomless.isCompact_range_setIntegral_finiteDimensional {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : Ω → F} (hf : Integrable f μ) :
    IsCompact {v : F | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} := by
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have h_eq : {v : F | ∃ B, MeasurableSet B ∧ ∫ ω in B, f ω ∂μ = v} =
      e.symm '' {u | ∃ B, MeasurableSet B ∧ ∫ ω in B, e (f ω) ∂μ = u} := by
    ext v; simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨e (∫ ω in B, f ω ∂μ), ⟨B, hB, e.integral_comp_comm f⟩, e.symm_apply_apply _⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨B, hB, by rw [e.integral_comp_comm, e.symm_apply_apply]⟩
  rw [h_eq]
  exact (IsAtomless.isCompact_range_setIntegral
    (e.toContinuousLinearMap.integrable_comp hf)).image e.symm.continuous

end BangBangAndLyapunov

/-! ### Sharpness Counterexample and Concrete Range Check -/

/-- Sharpness witness on a Dirac point mass: on $\mu = \delta_0$, the set-integral range of the
constant integrand $1$ consists solely of $\{0, 1\}$ and is therefore not convex. -/
theorem not_convex_range_setIntegral_dirac :
    let μ : Measure ℝ := Measure.dirac 0
    let f : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    {v | ∃ B, MeasurableSet B ∧ ∫ x in B, f x ∂μ = v} = {0, fun _ ↦ 1} ∧
      ¬ Convex ℝ {v | ∃ B, MeasurableSet B ∧ ∫ x in B, f x ∂μ = v} := by
  let μ : Measure ℝ := Measure.dirac 0
  let f : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  have hrange : {v | ∃ B, MeasurableSet B ∧ ∫ x in B, f x ∂μ = v} = {0, fun _ ↦ 1} := by
    ext v; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨B, hB, rfl⟩
      by_cases h0 : (0 : ℝ) ∈ B
      · right; rw [setIntegral_const, Measure.real, Measure.dirac_apply' 0 hB]; simp [h0]
      · left; rw [setIntegral_const, Measure.real, Measure.dirac_apply' 0 hB]; simp [h0]
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, by simp⟩
      · refine ⟨univ, MeasurableSet.univ, ?_⟩
        rw [setIntegral_const, Measure.real, Measure.dirac_apply_of_mem (mem_univ 0)]; simp
  refine ⟨hrange, fun hconv ↦ ?_⟩
  rw [hrange] at hconv
  have hmid := hconv (mem_insert 0 _) (mem_insert_of_mem _ (mem_singleton _))
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [mem_insert_iff, mem_singleton_iff] at hmid
  rcases hmid with h0 | h1
  · have := congrFun h0 0; norm_num at this
  · have := congrFun h1 0; norm_num at this

/-- Non-degenerate positive range check: under Lebesgue measure restricted to $[0, 1]$, the set
integrals of the constant integrand $1 \in \mathbb{R}$ sweep out the full closed interval
$[0, 1]$, which is convex and compact. -/
theorem range_setIntegral_Icc_real :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ := fun _ ↦ 1
    {v : ℝ | ∃ B, MeasurableSet B ∧ ∫ x in B, f x ∂μ = v} = Icc 0 1 ∧
      Convex ℝ {v : ℝ | ∃ B, MeasurableSet B ∧ ∫ x in B, f x ∂μ = v} ∧
      IsCompact {v : ℝ | ∃ B, MeasurableSet B ∧ ∫ x in B, f x ∂μ = v} := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let f : ℝ → ℝ := fun _ ↦ 1
  have : IsAtomless μ := IsAtomless.restrict measurableSet_Icc
  have hμ_univ : μ univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
  refine ⟨?_, IsAtomless.convex_range_setIntegral_finiteDimensional (integrable_const (1 : ℝ)),
    IsAtomless.isCompact_range_setIntegral_finiteDimensional (integrable_const (1 : ℝ))⟩
  ext v; simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨B, _, rfl⟩
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one ?_⟩
    exact (measure_mono (subset_univ B)).trans_eq (hμ_univ.trans ENNReal.ofReal_one.symm)
  · rintro ⟨hv0, hv1⟩
    obtain ⟨B, hB, _, hBeq⟩ := IsAtomless.exists_subset_measure_eq (μ := μ) MeasurableSet.univ
      (t := ENNReal.ofReal v) (by rw [hμ_univ]; exact ENNReal.ofReal_le_one.mpr hv1)
    refine ⟨B, hB, ?_⟩
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hBeq, ENNReal.toReal_ofReal hv0]

end MeasureTheory
