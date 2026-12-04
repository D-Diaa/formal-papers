module

public import PaperLib.Analysis.HerzSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Herz Space Interpolation, Flett Continuous-Scale Equivalence, and Discrete Young Inequality

This module continues `PaperLib.Analysis.HerzSpace.Basic` with three main results:

1. **Hölder log-convexity interpolation** for homogeneous and inhomogeneous Herz quasi-seminorms
   and membership predicates across all $0 < p_0, p_1, q_0, q_1 \le \infty$ and
   $\theta \in [0, 1]$.
2. **Flett continuous-scale Herz quasi-seminorms** against the multiplicative Haar measure
   `dt / t` (`TauCeti.multHaar`), with two-sided equivalence to the dyadic Herz quasi-seminorms
   for all $0 < p, q \le \infty$ and $\alpha \in \mathbb{R}$, together with the boundary
   counterexample showing that replacing `Ioi (1 / 2)` by `Ioi 1` (while keeping `herzBall E 0`)
   breaks two-sided equivalence.
3. **Discrete geometric convolution boundedness** on $\ell^q(\mathbb{Z})$ for all
   $0 < a < 1$ and $0 < q \le \infty$, both in `ℝ≥0∞` (`eSeqLpNorm`) and in Mathlib's `lp` spaces.

## Main declarations

* `MeasureTheory.eHomHerzNorm_le_rpow_mul_rpow`,
  `MeasureTheory.eInhomHerzShellNorm_le_rpow_mul_rpow`,
  `MeasureTheory.eInhomHerzNorm_le_rpow_mul_rpow`, `MeasureTheory.MemHomHerz.interpolate`,
  `MeasureTheory.MemInhomHerz.interpolate`: Hölder log-convexity interpolation.
* `MeasureTheory.eHomHerzContNorm`, `MeasureTheory.eInhomHerzContNorm`,
  `MeasureTheory.exists_eHomHerzContNorm_equiv`, `MeasureTheory.exists_eInhomHerzContNorm_equiv`,
  `MeasureTheory.not_exists_eInhomHerzNorm_le_mul_Ioi_one`: Flett continuous-scale Herz
  quasi-seminorms, two-sided equivalence with dyadic Herz quasi-seminorms, and boundary
  sensitivity refutation.
* `MeasureTheory.eSeqLpNorm_geom_conv_le`, `MeasureTheory.exists_eSeqLpNorm_geom_conv_le`,
  `MeasureTheory.exists_memℓp_geom_conv_le`: discrete geometric convolution boundedness on
  $\ell^q(\mathbb{Z})$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Hölder Log-Convexity Interpolation -/

section Interpolation

private lemma eLpNorm_le_rpow_mul_rpow {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] {p p₀ p₁ : ℝ≥0∞} {θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (ν : Measure α) (f : α → ε) :
    eLpNorm f p ν ≤ eLpNorm f p₀ ν ^ (1 - θ) * eLpNorm f p₁ ν ^ θ := by
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · obtain rfl : p = p₀ := inv_inj.mp (by simpa using hp); simp
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · obtain rfl : p = p₁ := inv_inj.mp (by simpa using hp); simp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  by_cases! hf : ¬ AEStronglyMeasurable f ν
  · rw [eLpNorm_of_not_aestronglyMeasurable (p := p₀) hf,
      eLpNorm_of_not_aestronglyMeasurable (p := p₁) hf,
      ENNReal.top_rpow_of_pos h1θ, ENNReal.top_rpow_of_pos hθ0, ENNReal.top_mul_top]
    exact le_top
  let s₀ : ℝ≥0∞ := p₀ / ENNReal.ofReal (1 - θ)
  let s₁ : ℝ≥0∞ := p₁ / ENNReal.ofReal θ
  have hc₀_0 : ENNReal.ofReal (1 - θ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1θ).ne'
  have hc₁_0 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ0).ne'
  have htriple : ENNReal.HolderTriple s₀ s₁ p := ⟨by
    dsimp [s₀, s₁]
    rw [ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl hc₀_0),
      ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl hc₁_0),
      div_eq_mul_inv, div_eq_mul_inv, hp]⟩
  have hm₀ : AEStronglyMeasurable (fun x ↦ ‖f x‖ₑ ^ (1 - θ)) ν := by fun_prop
  have hm₁ : AEStronglyMeasurable (fun x ↦ ‖f x‖ₑ ^ θ) ν := by fun_prop
  have heq : ∀ᵐ x ∂ν, ‖f x‖ₑ = ‖(‖f x‖ₑ ^ (1 - θ)) * (‖f x‖ₑ ^ θ)‖ₑ :=
    .of_forall fun _ ↦ by simp [← ENNReal.rpow_add_of_nonneg _ _ h1θ.le hθ0.le]
  calc eLpNorm f p ν
    _ = eLpNorm (fun x ↦ (‖f x‖ₑ ^ (1 - θ)) * (‖f x‖ₑ ^ θ)) p ν :=
        eLpNorm_congr_eNorm_ae hf (hm₀.aemeasurable.mul hm₁.aemeasurable).aestronglyMeasurable heq
    _ ≤ eLpNorm (‖f ·‖ₑ ^ (1 - θ)) s₀ ν * eLpNorm (‖f ·‖ₑ ^ θ) s₁ ν :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal hm₀ hm₁
    _ = eLpNorm f p₀ ν ^ (1 - θ) * eLpNorm f p₁ ν ^ θ := by
        rw [eLpNorm_eNorm_rpow f hf h1θ, eLpNorm_eNorm_rpow f hf hθ0]
        dsimp [s₀, s₁]
        rw [ENNReal.div_mul_cancel hc₀_0 ENNReal.ofReal_ne_top,
          ENNReal.div_mul_cancel hc₁_0 ENNReal.ofReal_ne_top]

private lemma eFamLpNorm_holder_interp {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] {q q₀ q₁ : ℝ≥0∞} {θ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (u u₀ u₁ : ι → ℝ≥0∞) (hu : ∀ i, u i ≤ u₀ i ^ (1 - θ) * u₁ i ^ θ) :
    eFamLpNorm q u ≤ eFamLpNorm q₀ u₀ ^ (1 - θ) * eFamLpNorm q₁ u₁ ^ θ := by
  refine (eFamLpNorm_mono hu).trans ?_
  simp_rw [eFamLpNorm_eq_eLpNorm_count]
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · obtain rfl : q = q₀ := inv_inj.mp (by simpa using hq); simp
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · obtain rfl : q = q₁ := inv_inj.mp (by simpa using hq); simp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let s₀ : ℝ≥0∞ := q₀ / ENNReal.ofReal (1 - θ)
  let s₁ : ℝ≥0∞ := q₁ / ENNReal.ofReal θ
  have hc₀ : ENNReal.ofReal (1 - θ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1θ).ne'
  have hc₁ : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.mpr hθ0).ne'
  have htriple : ENNReal.HolderTriple s₀ s₁ q := ⟨by
    dsimp [s₀, s₁]
    rw [ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl hc₀),
      ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl hc₁),
      div_eq_mul_inv, div_eq_mul_inv, hq]⟩
  have hprod : eLpNorm (fun i ↦ u₀ i ^ (1 - θ) * u₁ i ^ θ) q Measure.count ≤
      eLpNorm (fun i ↦ u₀ i ^ (1 - θ)) s₀ Measure.count *
        eLpNorm (fun i ↦ u₁ i ^ θ) s₁ Measure.count :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (p := s₀) (q := s₁) (r := q)
      (f := fun i ↦ u₀ i ^ (1 - θ)) (g := fun i ↦ u₁ i ^ θ) .of_discrete .of_discrete
  refine hprod.trans_eq ?_
  rw [show (fun i ↦ u₀ i ^ (1 - θ)) = fun i ↦ ‖u₀ i‖ₑ ^ (1 - θ) by simp,
    show (fun i ↦ u₁ i ^ θ) = fun i ↦ ‖u₁ i‖ₑ ^ θ by simp,
    eLpNorm_eNorm_rpow u₀ .of_discrete h1θ, eLpNorm_eNorm_rpow u₁ .of_discrete hθ0]
  dsimp [s₀, s₁]
  rw [ENNReal.div_mul_cancel hc₀ ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel hc₁ ENNReal.ofReal_ne_top]

private lemma rpow_mul_rpow_add_le {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (a₀ a₁ b₀ b₁ : ℝ≥0∞) :
    a₀ ^ (1 - θ) * a₁ ^ θ + b₀ ^ (1 - θ) * b₁ ^ θ ≤ (a₀ + b₀) ^ (1 - θ) * (a₁ + b₁) ^ θ := by
  have heq (x y : ℝ≥0∞) : eFamLpNorm 1 (fun b : Bool ↦ cond b x y) = y + x := by
    rw [eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top]
    simp [tsum_fintype, add_comm]
  simpa only [heq] using eFamLpNorm_holder_interp (ι := Bool) (q := 1) zero_lt_one zero_lt_one hθ
    (by simp [← ENNReal.ofReal_add (sub_nonneg.mpr hθ.2) hθ.1])
    (fun b ↦ cond b (b₀ ^ (1 - θ) * b₁ ^ θ) (a₀ ^ (1 - θ) * a₁ ^ θ))
    (fun b ↦ cond b b₀ a₀) (fun b ↦ cond b b₁ a₁) (by rintro (_ | _) <;> simp)

private lemma weight_mul_eLpNorm_interp {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ContinuousENorm ε] {p p₀ p₁ : ℝ≥0∞} {a a₀ a₁ θ : ℝ} (s : ℝ)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (ha : a = (1 - θ) * a₀ + θ * a₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (ν : Measure α) (f : α → ε) :
    ENNReal.ofReal ((2 : ℝ) ^ (s * a)) * eLpNorm f p ν ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (s * a₀)) * eLpNorm f p₀ ν) ^ (1 - θ) *
        (ENNReal.ofReal ((2 : ℝ) ^ (s * a₁)) * eLpNorm f p₁ ν) ^ θ := by
  have hw : ENNReal.ofReal ((2 : ℝ) ^ (s * a)) =
      ENNReal.ofReal ((2 : ℝ) ^ (s * a₀)) ^ (1 - θ) *
        ENNReal.ofReal ((2 : ℝ) ^ (s * a₁)) ^ θ := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos (s * a₀)),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos (s * a₁)),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ha]
    congr 2; ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hθ.2),
    ENNReal.mul_rpow_of_nonneg _ _ hθ.1, mul_mul_mul_comm, ← hw]
  exact mul_le_mul_right (eLpNorm_le_rpow_mul_rpow hp₀ hp₁ hθ hp ν f) _

variable {E F G : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
  [TopologicalSpace F] [ContinuousENorm F] [NormedAddCommGroup G]

/-- **Hölder log-convexity interpolation for `eHomHerzNorm`**. -/
theorem eHomHerzNorm_le_rpow_mul_rpow {p p₀ p₁ q q₀ q₁ : ℝ≥0∞} {α α₀ α₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hα : α = (1 - θ) * α₀ + θ * α₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (μ : Measure E) (f : E → F) :
    eHomHerzNorm μ α p q f ≤
      eHomHerzNorm μ α₀ p₀ q₀ f ^ (1 - θ) * eHomHerzNorm μ α₁ p₁ q₁ f ^ θ := by
  simp_rw [eHomHerzNorm_eq_eFamLpNorm]
  exact eFamLpNorm_holder_interp hq₀ hq₁ hθ hq _ _ _ fun k ↦
    weight_mul_eLpNorm_interp (k : ℝ) hp₀ hp₁ hθ hα hp (μ.restrict (herzShell E k)) f

/-- **Hölder log-convexity interpolation for `eInhomHerzShellNorm`**. -/
theorem eInhomHerzShellNorm_le_rpow_mul_rpow {p p₀ p₁ q q₀ q₁ : ℝ≥0∞} {α α₀ α₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hα : α = (1 - θ) * α₀ + θ * α₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (μ : Measure E) (f : E → F) :
    eInhomHerzShellNorm μ α p q f ≤
      eInhomHerzShellNorm μ α₀ p₀ q₀ f ^ (1 - θ) * eInhomHerzShellNorm μ α₁ p₁ q₁ f ^ θ := by
  simp_rw [eInhomHerzShellNorm_eq_eFamLpNorm]
  exact eFamLpNorm_holder_interp hq₀ hq₁ hθ hq _ _ _ fun k ↦
    weight_mul_eLpNorm_interp (k : ℝ) hp₀ hp₁ hθ hα hp (μ.restrict (inhomHerzShell E k)) f

/-- **Hölder log-convexity interpolation for `eInhomHerzNorm`** (with sharp constant `1`). -/
theorem eInhomHerzNorm_le_rpow_mul_rpow {p p₀ p₁ q q₀ q₁ : ℝ≥0∞} {α α₀ α₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hα : α = (1 - θ) * α₀ + θ * α₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (μ : Measure E) (f : E → F) :
    eInhomHerzNorm μ α p q f ≤
      eInhomHerzNorm μ α₀ p₀ q₀ f ^ (1 - θ) * eInhomHerzNorm μ α₁ p₁ q₁ f ^ θ := by
  simp_rw [eInhomHerzNorm_eq_add_eFamLpNorm]
  exact (add_le_add (eLpNorm_le_rpow_mul_rpow hp₀ hp₁ hθ hp (μ.restrict (herzBall E 0)) f)
    (eFamLpNorm_holder_interp hq₀ hq₁ hθ hq _ _ _ fun k ↦
      weight_mul_eLpNorm_interp ((k + 1 : ℕ) : ℝ) hp₀ hp₁ hθ hα hp
        (μ.restrict (herzShell E ((k : ℤ) + 1))) f)).trans (rpow_mul_rpow_add_le hθ _ _ _ _)

/-- Closure of `MemHomHerz` under Hölder log-convexity interpolation. -/
theorem MemHomHerz.interpolate {p p₀ p₁ q q₀ q₁ : ℝ≥0∞} {α α₀ α₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hα : α = (1 - θ) * α₀ + θ * α₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {μ : Measure E} {f : E → G}
    (hf₀ : MemHomHerz μ α₀ p₀ q₀ f) (hf₁ : MemHomHerz μ α₁ p₁ q₁ f) :
    MemHomHerz μ α p q f :=
  ⟨hf₀.1, (eHomHerzNorm_le_rpow_mul_rpow hp₀ hp₁ hq₀ hq₁ hθ hα hp hq μ f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ.2) hf₀.2.ne)
      (ENNReal.rpow_lt_top_of_nonneg hθ.1 hf₁.2.ne))⟩

/-- Closure of `MemInhomHerz` under Hölder log-convexity interpolation. -/
theorem MemInhomHerz.interpolate {p p₀ p₁ q q₀ q₁ : ℝ≥0∞} {α α₀ α₁ θ : ℝ}
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hα : α = (1 - θ) * α₀ + θ * α₁)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {μ : Measure E} {f : E → G}
    (hf₀ : MemInhomHerz μ α₀ p₀ q₀ f) (hf₁ : MemInhomHerz μ α₁ p₁ q₁ f) :
    MemInhomHerz μ α p q f :=
  ⟨hf₀.1, (eInhomHerzNorm_le_rpow_mul_rpow hp₀ hp₁ hq₀ hq₁ hθ hα hp hq μ f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ.2) hf₀.2.ne)
      (ENNReal.rpow_lt_top_of_nonneg hθ.1 hf₁.2.ne))⟩

end Interpolation

/-! ### 2. Flett Continuous-Scale Quasi-Norm Equivalence -/

section FlettEquivalence

private lemma eLpNorm_restrict_union_le_const_mul {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε]
    {p : ℝ≥0∞} (hp : 0 < p) (μ : Measure α) (A B : Set α) (f : α → ε) :
    eLpNorm f p (μ.restrict (A ∪ B)) ≤
      ENNReal.LpAddConst p * (eLpNorm f p (μ.restrict A) + eLpNorm f p (μ.restrict B)) :=
  (eLpNorm_mono_measure f (Measure.restrict_union_le A B)).trans
    (eLpNorm_add_measure_le_mul hp (μ.restrict A) (μ.restrict B) f)

section FlettDefs

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  [TopologicalSpace F] [ENorm F]

/-- Flett's continuous-scale homogeneous Herz quasi-seminorm on `(0, ∞)` against `dt / t`
(`TauCeti.multHaar`), using `herzContShell E (2 * t)` and `eLpNormEssSup` at `q = ∞`. -/
@[expose]
noncomputable def eHomHerzContNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  if q = 0 then 0
  else if q = ∞ then
    eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
      eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) TauCeti.multHaar
  else
    (∫⁻ t, (ENNReal.ofReal (t ^ α) *
      eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
        (1 / q.toReal)

/-- Flett's continuous-scale inhomogeneous Herz quasi-seminorm: the `L^p` seminorm on
`herzBall E 0` plus the `dt / t`-integral over `Ioi (1 / 2 : ℝ)`. -/
@[expose]
noncomputable def eInhomHerzContNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) : ℝ≥0∞ :=
  eLpNorm f p (μ.restrict (herzBall E 0)) +
    if q = 0 then 0
    else if q = ∞ then
      eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
        eLpNorm f p (μ.restrict (herzContShell E (2 * t))))
          (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))
    else
      (∫⁻ t in Ioi (1 / 2 : ℝ), (ENNReal.ofReal (t ^ α) *
        eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
          (1 / q.toReal)

theorem eHomHerzContNorm_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eHomHerzContNorm μ α p q f =
      if q = 0 then 0
      else if q = ∞ then
        eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
          eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) TauCeti.multHaar
      else
        (∫⁻ t, (ENNReal.ofReal (t ^ α) *
          eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
            (1 / q.toReal) := rfl

theorem eInhomHerzContNorm_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eInhomHerzContNorm μ α p q f =
      eLpNorm f p (μ.restrict (herzBall E 0)) +
        if q = 0 then 0
        else if q = ∞ then
          eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
            eLpNorm f p (μ.restrict (herzContShell E (2 * t))))
              (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))
        else
          (∫⁻ t in Ioi (1 / 2 : ℝ), (ENNReal.ofReal (t ^ α) *
            eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
              (1 / q.toReal) := rfl

@[simp, grind =]
theorem eHomHerzContNorm_exponent_zero (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzContNorm μ α p 0 f = 0 := by simp [eHomHerzContNorm_def]

@[simp, grind =]
theorem eHomHerzContNorm_exponent_top (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzContNorm μ α p ∞ f =
      eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
        eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) TauCeti.multHaar := by
  simp [eHomHerzContNorm_def]

@[simp, grind =]
theorem eInhomHerzContNorm_exponent_zero (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzContNorm μ α p 0 f = eLpNorm f p (μ.restrict (herzBall E 0)) := by
  simp [eInhomHerzContNorm_def]

@[simp, grind =]
theorem eInhomHerzContNorm_exponent_top (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eInhomHerzContNorm μ α p ∞ f =
      eLpNorm f p (μ.restrict (herzBall E 0)) +
        eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
          eLpNorm f p (μ.restrict (herzContShell E (2 * t))))
            (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ))) := by
  simp [eInhomHerzContNorm_def]

end FlettDefs

section FlettShellHelpers

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma herzContShell_two_mul_subset {k : ℤ} {t : ℝ}
    (ht : t ∈ Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)) :
    herzContShell E (2 * t) ⊆ herzShell E k ∪ herzShell E (k + 1) := by
  intro x hx; rw [mem_herzContShell_iff] at hx
  have h1 : (2 : ℝ) ^ (k - 1) ≤ ‖x‖ := by linarith [ht.1, hx.1]
  have h2 : ‖x‖ < (2 : ℝ) ^ (k + 1) := by
    have : (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
    linarith [ht.2, hx.2]
  by_cases hmid : ‖x‖ < (2 : ℝ) ^ k
  · exact Or.inl (by simp [mem_herzShell_iff, dist_zero_right, h1, hmid])
  · exact Or.inr (by simp [mem_herzShell_iff, dist_zero_right, not_lt.mp hmid, h2])

private lemma herzShell_subset_union_mid (k : ℤ) :
    herzShell E k ⊆
      {x : E | (2 : ℝ) ^ (k - 1) ≤ ‖x‖ ∧ ‖x‖ < 3 * (2 : ℝ) ^ (k - 2)} ∪
        {x : E | 3 * (2 : ℝ) ^ (k - 2) ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ k} := by
  intro x hx; rw [mem_herzShell_iff, dist_zero_right] at hx
  by_cases hmid : ‖x‖ < 3 * (2 : ℝ) ^ (k - 2)
  · exact Or.inl ⟨hx.1, hmid⟩
  · exact Or.inr ⟨not_lt.mp hmid, hx.2⟩

private lemma half_left_subset_herzContShell {k : ℤ} {t : ℝ}
    (ht : t ∈ Ico (3 * (2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k - 1))) :
    {x : E | (2 : ℝ) ^ (k - 1) ≤ ‖x‖ ∧ ‖x‖ < 3 * (2 : ℝ) ^ (k - 2)} ⊆
      herzContShell E (2 * t) := by
  intro x ⟨hx1, hx2⟩; rw [mem_herzContShell_iff]
  have hpow : 2 * (3 * (2 : ℝ) ^ (k - 3)) = 3 * (2 : ℝ) ^ (k - 2) := by
    rw [show (k - 2 : ℤ) = (k - 3) + 1 by omega, zpow_add_one₀ two_ne_zero]; ring
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma half_right_subset_herzContShell {k : ℤ} {t : ℝ}
    (ht : t ∈ Ico ((2 : ℝ) ^ (k - 1)) (3 * (2 : ℝ) ^ (k - 2))) :
    {x : E | 3 * (2 : ℝ) ^ (k - 2) ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ k} ⊆
      herzContShell E (2 * t) := by
  intro x ⟨hx1, hx2⟩; rw [mem_herzContShell_iff]
  have hpow : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
    rw [mul_comm, ← zpow_add_one₀ two_ne_zero]; congr 1; omega
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

end FlettShellHelpers

private lemma iUnion_dyadic_Ico_eq_Ioi_zero :
    ⋃ k : ℤ, Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) = Ioi (0 : ℝ) := by
  ext t; simp only [mem_iUnion, mem_Ico, mem_Ioi]
  refine ⟨fun ⟨k, hk, _⟩ ↦ (zpow_pos two_pos (k - 1)).trans_le hk, fun ht ↦ ?_⟩
  have ht_mem : t ∈ ⋃ k : ℤ, herzShell ℝ k := by
    rw [iUnion_herzShell_eq_compl_zero]; exact ht.ne'
  rcases mem_iUnion.mp ht_mem with ⟨k, hk⟩
  rw [mem_herzShell_iff, dist_zero_right, Real.norm_of_nonneg ht.le] at hk; exact ⟨k, hk⟩

private lemma pairwiseDisjoint_dyadic_Ico :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)) := by
  intro j k hjk; simp only [Function.onFun, Set.disjoint_left, mem_Ico]
  intro t htj htk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · linarith [htj.2, htk.1, zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : j ≤ k - 1)]
  · linarith [htk.2, htj.1, zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : k ≤ j - 1)]

private lemma multHaar_dyadic_Ico (k : ℤ) :
    TauCeti.multHaar (Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)) = ENNReal.ofReal (Real.log 2) := by
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [mul_comm, ← zpow_add_one₀ two_ne_zero]; congr 1; omega
  rw [TauCeti.multHaar_Ico (zpow_pos two_pos _) (zpow_le_zpow_right₀ one_le_two (by omega)),
    hpow, Real.log_mul two_ne_zero (zpow_pos two_pos _).ne', add_sub_cancel_right]

private lemma multHaar_half_left_pos (k : ℤ) :
    ENNReal.ofReal (Real.log (4 / 3)) ≤
      TauCeti.multHaar (Ico (3 * (2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k - 1))) := by
  have hpos : 0 < 3 * (2 : ℝ) ^ (k - 3) := mul_pos three_pos (zpow_pos two_pos _)
  have hrel : (2 : ℝ) ^ (k - 1) = (4 / 3 : ℝ) * (3 * (2 : ℝ) ^ (k - 3)) := by
    rw [show (k - 1 : ℤ) = (k - 3) + 2 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
  rw [TauCeti.multHaar_Ico hpos (by linarith), hrel, Real.log_mul (by positivity) hpos.ne',
    add_sub_cancel_right]

private lemma multHaar_half_right_pos (k : ℤ) :
    ENNReal.ofReal (Real.log (4 / 3)) ≤
      TauCeti.multHaar (Ico ((2 : ℝ) ^ (k - 1)) (3 * (2 : ℝ) ^ (k - 2))) := by
  have hpos : 0 < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos _
  have hrel : 3 * (2 : ℝ) ^ (k - 2) = (3 / 2 : ℝ) * (2 : ℝ) ^ (k - 1) := by
    rw [show (k - 1 : ℤ) = (k - 2) + 1 by omega, zpow_add_one₀ two_ne_zero]; ring
  rw [TauCeti.multHaar_Ico hpos (by linarith), hrel, Real.log_mul (by positivity) hpos.ne',
    add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) (by norm_num))

private lemma rpow_bound_on_Ico {α c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {k : ℤ} {t : ℝ}
    (ht1 : c₁ * (2 : ℝ) ^ k ≤ t) (ht2 : t ≤ c₂ * (2 : ℝ) ^ k) :
    min (c₁ ^ α) (c₂ ^ α) * (2 : ℝ) ^ ((k : ℝ) * α) ≤ t ^ α ∧
      t ^ α ≤ max (c₁ ^ α) (c₂ ^ α) * (2 : ℝ) ^ ((k : ℝ) * α) := by
  have h2k : 0 < (2 : ℝ) ^ k := zpow_pos two_pos k
  have ht0 : 0 < t := (mul_pos hc₁ h2k).trans_le ht1
  have hc₂ : 0 < c₂ := pos_of_mul_pos_left (ht0.trans_le ht2) h2k.le
  have hk_eq : ((2 : ℝ) ^ k) ^ α = (2 : ℝ) ^ ((k : ℝ) * α) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le]
  rcases le_or_gt 0 α with hα | hα
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      ((hk_eq ▸ (Real.mul_rpow hc₁.le h2k.le).symm) ▸ Real.rpow_le_rpow (by positivity) ht1 hα),
      (Real.rpow_le_rpow ht0.le ht2 hα).trans ((Real.mul_rpow hc₂.le h2k.le).trans_le
        (hk_eq ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      ((hk_eq ▸ (Real.mul_rpow hc₂.le h2k.le).symm) ▸ Real.rpow_le_rpow_of_nonpos ht0 ht2 hα.le),
      (Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ h2k) ht1 hα.le).trans
        ((Real.mul_rpow hc₁.le h2k.le).trans_le
          (hk_eq ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩

section FlettHomEquivalence

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace.PseudoMetrizableSpace F]

/-- **Flett continuous-scale equivalence (homogeneous)**: for all `0 < p, q ≤ ∞` and `α : ℝ`,
there exist positive constants `c₁, c₂ : ℝ≥0` (depending only on `α, p, q`) such that
`eHomHerzContNorm μ α p q f ≤ c₁ * eHomHerzNorm μ α p q f` and
`eHomHerzNorm μ α p q f ≤ c₂ * eHomHerzContNorm μ α p q f`. -/
theorem exists_eHomHerzContNorm_equiv (α : ℝ) {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (μ : Measure E) (f : E → F),
      eHomHerzContNorm μ α p q f ≤ c₁ * eHomHerzNorm μ α p q f ∧
        eHomHerzNorm μ α p q f ≤ c₂ * eHomHerzContNorm μ α p q f := by
  have hq0 : q ≠ 0 := hq.ne'
  set Mα : ℝ := max ((2⁻¹ : ℝ) ^ α) ((1 : ℝ) ^ α)
  set mα : ℝ := min ((3 / 8 : ℝ) ^ α) ((3 / 4 : ℝ) ^ α)
  have hMα_pos : 0 < Mα := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) α)
  have hmα_pos : 0 < mα := lt_min (Real.rpow_pos_of_pos (by positivity) α)
    (Real.rpow_pos_of_pos (by positivity) α)
  have hCp_lt := ENNReal.LpAddConst_lt_top p
  have hCq_lt := ENNReal.LpAddConst_lt_top q
  set Cp : ℝ≥0 := (ENNReal.LpAddConst p).toNNReal
  set Cq : ℝ≥0 := (ENNReal.LpAddConst q).toNNReal
  have hCp_pos : 0 < Cp := ENNReal.toNNReal_pos (ENNReal.LpAddConst_ne_zero p) hCp_lt.ne
  have hCq_pos : 0 < Cq := ENNReal.toNNReal_pos (ENNReal.LpAddConst_ne_zero q) hCq_lt.ne
  have hCp_coe : (Cp : ℝ≥0∞) = ENNReal.LpAddConst p := ENNReal.coe_toNNReal hCp_lt.ne
  have hCq_coe : (Cq : ℝ≥0∞) = ENNReal.LpAddConst q := ENNReal.coe_toNNReal hCq_lt.ne
  let L₁ : ℝ≥0 := ((Real.log 2) ^ q.toReal⁻¹).toNNReal
  have hL₁_pos : 0 < L₁ := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  let c₁ : ℝ≥0 := L₁ * Mα.toNNReal * Cp * Cq * (1 + ((2 : ℝ) ^ (-α)).toNNReal)
  have hc₁_pos : 0 < c₁ := by
    have : 0 < Mα.toNNReal := Real.toNNReal_pos.mpr hMα_pos
    have : 0 < (1 : ℝ≥0) + ((2 : ℝ) ^ (-α)).toNNReal := add_pos_of_pos_of_nonneg zero_lt_one zero_le
    positivity
  let L₂ : ℝ≥0 := ((Real.log (4 / 3))⁻¹ ^ q.toReal⁻¹).toNNReal
  have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hL₂_pos : 0 < L₂ := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hlog43) _)
  let c₂ : ℝ≥0 := 2 * Cq * Cp * mα⁻¹.toNNReal * L₂
  have hc₂_pos : 0 < c₂ := by
    have : 0 < mα⁻¹.toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hmα_pos); positivity
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun μ f ↦ ⟨?_, ?_⟩⟩
  · let u : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (herzShell E k))
    let w : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal Mα * (Cp : ℝ≥0∞) *
      (u k + ENNReal.ofReal ((2 : ℝ) ^ (-α)) * u (k + 1))
    have hdom_k (k : ℤ) (t : ℝ) (ht : t ∈ Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)) :
        ENNReal.ofReal (t ^ α) * eLpNorm f p (μ.restrict (herzContShell E (2 * t))) ≤ w k := by
      have ht1 : (2⁻¹ : ℝ) * (2 : ℝ) ^ k ≤ t := by
        have : (2 : ℝ) ^ (k - 1) = (2⁻¹ : ℝ) * (2 : ℝ) ^ k := by
          rw [zpow_sub₀ two_ne_zero, zpow_one, div_eq_inv_mul]
        linarith [ht.1]
      have htb := (rpow_bound_on_Ico (α := α) (c₁ := 2⁻¹) (c₂ := 1) (by positivity) ht1
        (by linarith [ht.2])).2
      have hsh : eLpNorm f p (μ.restrict (herzContShell E (2 * t))) ≤
          (Cp : ℝ≥0∞) * (eLpNorm f p (μ.restrict (herzShell E k)) +
            eLpNorm f p (μ.restrict (herzShell E (k + 1)))) := by
        rw [hCp_coe]
        exact (eLpNorm_mono_measure f
          (Measure.restrict_mono (herzContShell_two_mul_subset ht) le_rfl)).trans
            (eLpNorm_restrict_union_le_const_mul hp μ _ _ f)
      have hu_k1 : ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E (k + 1))) =
            ENNReal.ofReal ((2 : ℝ) ^ (-α)) * u (k + 1) := by
        dsimp only [u]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add two_pos]; congr 3; push_cast; ring
      exact (mul_le_mul (ENNReal.ofReal_le_ofReal htb) hsh zero_le zero_le).trans_eq <| by
        rw [ENNReal.ofReal_mul hMα_pos.le]; dsimp only [w, u]; rw [← hu_k1]; ring
    have hw_norm : eFamLpNorm q w ≤ ENNReal.ofReal Mα * (Cp : ℝ≥0∞) * (Cq : ℝ≥0∞) *
        (1 + ENNReal.ofReal ((2 : ℝ) ^ (-α))) * eHomHerzNorm μ α p q f := by
      have hw1 : eFamLpNorm q (fun k : ℤ ↦ u k + ENNReal.ofReal ((2 : ℝ) ^ (-α)) * u (k + 1)) ≤
          (Cq : ℝ≥0∞) * (1 + ENNReal.ofReal ((2 : ℝ) ^ (-α))) * eFamLpNorm q u := by
        calc _ ≤ ENNReal.LpAddConst q * (eFamLpNorm q u +
              eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α)) * u (k + 1))) :=
              eFamLpNorm_add_le' q _ _
          _ = (Cq : ℝ≥0∞) * (eFamLpNorm q u + ENNReal.ofReal ((2 : ℝ) ^ (-α)) *
                eFamLpNorm q (u ∘ Equiv.addRight (1 : ℤ))) := by
              rw [hCq_coe, eFamLpNorm_const_mul, ite_eq_right hq0]; rfl
          _ = _ := by rw [eFamLpNorm_comp_equiv]; ring
      dsimp only [w]; rw [eFamLpNorm_const_mul, ite_eq_right hq0, eHomHerzNorm_eq_eFamLpNorm]
      exact (mul_le_mul_right hw1 _).trans_eq (by ring)
    rcases eq_or_ne q ∞ with rfl | hq_top
    · simp only [eHomHerzContNorm_exponent_top]
      have hae : ∀ᵐ t ∂TauCeti.multHaar,
          ENNReal.ofReal (t ^ α) * eLpNorm f p (μ.restrict (herzContShell E (2 * t))) ≤
            ⨆ k : ℤ, w k := by
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        have ht_mem : t ∈ ⋃ k : ℤ, Ico ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k) := by
          rw [iUnion_dyadic_Ico_eq_Ioi_zero]; exact ht
        rcases mem_iUnion.mp ht_mem with ⟨k, htk⟩
        exact (hdom_k k t htk).trans (le_iSup w k)
      refine (eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ ht ↦ by simpa using ht)).trans
        ((show ⨆ k, w k = eFamLpNorm ∞ w by simp).trans_le (hw_norm.trans ?_))
      have hL1 : (L₁ : ℝ≥0∞) = 1 := by simp [L₁]
      have hM : ENNReal.ofReal Mα = (Mα.toNNReal : ℝ≥0∞) := rfl
      have h2a : ENNReal.ofReal ((2 : ℝ) ^ (-α)) = (((2 : ℝ) ^ (-α)).toNNReal : ℝ≥0∞) := rfl
      push_cast [c₁]; rw [hL1, hM, h2a, one_mul]
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      simp only [eHomHerzContNorm_def, hq0, hq_top, ↓reduceIte]
      have hInt : ∫⁻ t, (ENNReal.ofReal (t ^ α) *
          eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar ≤
            ENNReal.ofReal (Real.log 2) * ∑' k : ℤ, w k ^ q.toReal := by
        have hpos_ae : TauCeti.multHaar.restrict (Ioi (0 : ℝ)) = TauCeti.multHaar :=
          Measure.restrict_eq_self_of_ae_mem TauCeti.ae_pos_multHaar
        rw [← hpos_ae, ← iUnion_dyadic_Ico_eq_Ioi_zero,
          lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_dyadic_Ico,
          ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun k ↦ (setLIntegral_mono_ae' measurableSet_Ico
          (.of_forall fun t ht ↦ ENNReal.rpow_le_rpow (hdom_k k t ht) hqr.le)).trans_eq ?_
        rw [setLIntegral_const, multHaar_dyadic_Ico, mul_comm]
      refine ((ENNReal.rpow_le_rpow hInt (by positivity)).trans_eq ?_).trans
        ((mul_le_mul_right hw_norm (L₁ : ℝ≥0∞)).trans ?_)
      · rw [eFamLpNorm_eq_tsum hq0 hq_top, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.ofReal_rpow_of_pos (Real.log_pos one_lt_two)]; rfl
      · have hM : ENNReal.ofReal Mα = (Mα.toNNReal : ℝ≥0∞) := rfl
        have h2a : ENNReal.ofReal ((2 : ℝ) ^ (-α)) = (((2 : ℝ) ^ (-α)).toNNReal : ℝ≥0∞) := rfl
        push_cast [c₁]; rw [hM, h2a]; exact le_of_eq (by ring)
  · let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ α) *
      eLpNorm f p (μ.restrict (herzContShell E (2 * t)))
    let S₁ : ℤ → Set E := fun k ↦ {x : E | (2 : ℝ) ^ (k - 1) ≤ ‖x‖ ∧ ‖x‖ < 3 * (2 : ℝ) ^ (k - 2)}
    let S₂ : ℤ → Set E := fun k ↦ {x : E | 3 * (2 : ℝ) ^ (k - 2) ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ k}
    let u₁ : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (mα * (2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (S₁ k))
    let u₂ : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (mα * (2 : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f p (μ.restrict (S₂ k))
    let I₁ : ℤ → Set ℝ := fun k ↦ Ico (3 * (2 : ℝ) ^ (k - 3)) ((2 : ℝ) ^ (k - 1))
    let I₂ : ℤ → Set ℝ := fun k ↦ Ico ((2 : ℝ) ^ (k - 1)) (3 * (2 : ℝ) ^ (k - 2))
    have hI₁_sub (m : ℤ) : I₁ m ⊆ Ico ((2 : ℝ) ^ ((m - 1) - 1)) ((2 : ℝ) ^ (m - 1)) := by
      intro t ht; simp only [I₁, mem_Ico] at ht ⊢
      have hle : (2 : ℝ) ^ ((m - 1) - 1) ≤ 3 * (2 : ℝ) ^ (m - 3) := by
        rw [show (m - 1 - 1 : ℤ) = (m - 3) + 1 by omega, zpow_add_one₀ two_ne_zero]
        linarith [zpow_pos (a := (2 : ℝ)) two_pos (m - 3)]
      exact ⟨hle.trans ht.1, ht.2⟩
    have hI₂_sub (m : ℤ) : I₂ m ⊆ Ico ((2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m) := by
      intro t ht; simp only [I₂, mem_Ico] at ht ⊢
      have hle : 3 * (2 : ℝ) ^ (m - 2) ≤ (2 : ℝ) ^ m := by
        have hpow : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
          rw [show m = (m - 2) + 2 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
        linarith [zpow_pos (a := (2 : ℝ)) two_pos (m - 2)]
      exact ⟨ht.1, ht.2.trans_le hle⟩
    have hI₁_disj : Pairwise (Function.onFun Disjoint I₁) := fun j k hjk ↦
      (pairwiseDisjoint_dyadic_Ico (show j - 1 ≠ k - 1 by omega)).mono (hI₁_sub j) (hI₁_sub k)
    have hI₂_disj : Pairwise (Function.onFun Disjoint I₂) := fun j k hjk ↦
      (pairwiseDisjoint_dyadic_Ico hjk).mono (hI₂_sub j) (hI₂_sub k)
    have hdom₁ (k : ℤ) (t : ℝ) (ht : t ∈ I₁ k) : u₁ k ≤ g t := by
      have ht1 : (3 / 8 : ℝ) * (2 : ℝ) ^ k ≤ t := by
        have hpow : (2 : ℝ) ^ k = 8 * (2 : ℝ) ^ (k - 3) := by
          rw [show k = (k - 3) + 3 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
        linarith [ht.1]
      have ht2 : t ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ k := by
        have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          rw [mul_comm, ← zpow_add_one₀ two_ne_zero]; congr 1; omega
        linarith [ht.2, zpow_pos (a := (2 : ℝ)) two_pos (k - 1)]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal
        (rpow_bound_on_Ico (c₁ := 3 / 8) (c₂ := 3 / 4) (by positivity) ht1 ht2).1)
        (eLpNorm_mono_measure f (Measure.restrict_mono (half_left_subset_herzContShell ht) le_rfl))
        zero_le zero_le
    have hdom₂ (k : ℤ) (t : ℝ) (ht : t ∈ I₂ k) : u₂ k ≤ g t := by
      have ht1 : (3 / 8 : ℝ) * (2 : ℝ) ^ k ≤ t := by
        have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          rw [mul_comm, ← zpow_add_one₀ two_ne_zero]; congr 1; omega
        linarith [ht.1, zpow_pos (a := (2 : ℝ)) two_pos (k - 1)]
      have ht2 : t ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ k := by
        have hpow : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
          rw [show k = (k - 2) + 2 by omega, zpow_add₀ two_ne_zero]; norm_num; ring
        linarith [ht.2]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal
        (rpow_bound_on_Ico (c₁ := 3 / 8) (c₂ := 3 / 4) (by positivity) ht1 ht2).1)
        (eLpNorm_mono_measure f (Measure.restrict_mono (half_right_subset_herzContShell ht) le_rfl))
        zero_le zero_le
    have hpiece (J : ℤ → Set ℝ) (v : ℤ → ℝ≥0∞)
        (hJ_meas : ∀ k, MeasurableSet (J k)) (hJ_disj : Pairwise (Function.onFun Disjoint J))
        (hJ_mass : ∀ k, ENNReal.ofReal (Real.log (4 / 3)) ≤ TauCeti.multHaar (J k))
        (hdom : ∀ k t, t ∈ J k → v k ≤ g t) :
        eFamLpNorm q v ≤ (L₂ : ℝ≥0∞) * eHomHerzContNorm μ α p q f := by
      rcases eq_or_ne q ∞ with rfl | hq_top
      · simp only [eFamLpNorm_exponent_top, eHomHerzContNorm_exponent_top]
        rw [show (L₂ : ℝ≥0∞) = 1 by simp [L₂], one_mul]
        refine iSup_le fun k ↦ ?_
        by_contra! hlt
        have hnull := ae_iff.mp (ae_lt_of_essSup_lt hlt)
        have hzero : TauCeti.multHaar (J k) = 0 := by
          refine measure_mono_null (fun t ht ↦ ?_) hnull
          simp only [eNorm_eq_self, not_lt, Set.mem_ofPred_eq]
          exact hdom k t ht
        exact (ENNReal.ofReal_pos.mpr hlog43).ne' (le_antisymm ((hJ_mass k).trans hzero.le) zero_le)
      · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        simp only [eFamLpNorm_eq_tsum hq0 hq_top, eHomHerzContNorm_def, hq0, hq_top, ↓reduceIte]
        have htsum : ENNReal.ofReal (Real.log (4 / 3)) * ∑' k : ℤ, v k ^ q.toReal ≤
            ∫⁻ t, g t ^ q.toReal ∂TauCeti.multHaar := by
          rw [← ENNReal.tsum_mul_left]
          calc ∑' k : ℤ, ENNReal.ofReal (Real.log (4 / 3)) * v k ^ q.toReal
            _ ≤ ∑' k : ℤ, ∫⁻ _ in J k, v k ^ q.toReal ∂TauCeti.multHaar :=
                tsum_le_tsum fun k ↦ by
                  rw [setLIntegral_const, mul_comm]; exact mul_le_mul_right (hJ_mass k) _
            _ ≤ ∑' k : ℤ, ∫⁻ t in J k, g t ^ q.toReal ∂TauCeti.multHaar :=
                tsum_le_tsum fun k ↦ setLIntegral_mono_ae' (hJ_meas k)
                  (.of_forall fun t ht ↦ ENNReal.rpow_le_rpow (hdom k t ht) hqr.le)
            _ = ∫⁻ t in ⋃ k, J k, g t ^ q.toReal ∂TauCeti.multHaar :=
                (lintegral_iUnion hJ_meas hJ_disj _).symm
            _ ≤ ∫⁻ t, g t ^ q.toReal ∂TauCeti.multHaar := setLIntegral_le_lintegral _ _
        have hc0 : ENNReal.ofReal (Real.log (4 / 3)) ≠ 0 := (ENNReal.ofReal_pos.mpr hlog43).ne'
        have htsum' : ∑' k : ℤ, v k ^ q.toReal ≤
            ENNReal.ofReal (Real.log (4 / 3))⁻¹ * ∫⁻ t, g t ^ q.toReal ∂TauCeti.multHaar := by
          rw [ENNReal.ofReal_inv_of_pos hlog43]
          calc ∑' k : ℤ, v k ^ q.toReal
            _ = (ENNReal.ofReal (Real.log (4 / 3)))⁻¹ *
                  (ENNReal.ofReal (Real.log (4 / 3)) * ∑' k : ℤ, v k ^ q.toReal) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
            _ ≤ _ := mul_le_mul_right htsum _
        refine (ENNReal.rpow_le_rpow htsum' (by positivity)).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hlog43)]; rfl
    have hu1_le := hpiece I₁ u₁ (fun _ ↦ measurableSet_Ico) hI₁_disj multHaar_half_left_pos hdom₁
    have hu2_le := hpiece I₂ u₂ (fun _ ↦ measurableSet_Ico) hI₂_disj multHaar_half_right_pos hdom₂
    have hshell_le (k : ℤ) :
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k)) ≤
          ENNReal.ofReal mα⁻¹ * (Cp : ℝ≥0∞) * (u₁ k + u₂ k) := by
      have hsh : eLpNorm f p (μ.restrict (herzShell E k)) ≤
          (Cp : ℝ≥0∞) * (eLpNorm f p (μ.restrict (S₁ k)) + eLpNorm f p (μ.restrict (S₂ k))) := by
        rw [hCp_coe]
        exact (eLpNorm_mono_measure f (Measure.restrict_mono (herzShell_subset_union_mid k) le_rfl))
          |>.trans (eLpNorm_restrict_union_le_const_mul hp μ _ _ f)
      have hm_inv : ENNReal.ofReal mα⁻¹ * ENNReal.ofReal mα = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hmα_pos.le), inv_mul_cancel₀ hmα_pos.ne',
          ENNReal.ofReal_one]
      calc ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E k))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
              ((Cp : ℝ≥0∞) * (eLpNorm f p (μ.restrict (S₁ k)) +
                eLpNorm f p (μ.restrict (S₂ k)))) := mul_le_mul_right hsh _
        _ = (ENNReal.ofReal mα⁻¹ * ENNReal.ofReal mα) *
              (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
                ((Cp : ℝ≥0∞) * (eLpNorm f p (μ.restrict (S₁ k)) +
                  eLpNorm f p (μ.restrict (S₂ k))))) := by rw [hm_inv, one_mul]
        _ = ENNReal.ofReal mα⁻¹ * (Cp : ℝ≥0∞) * (u₁ k + u₂ k) := by
            dsimp only [u₁, u₂]; rw [ENNReal.ofReal_mul hmα_pos.le]; ring
    rw [eHomHerzNorm_eq_eFamLpNorm]
    calc eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E k)))
      _ ≤ eFamLpNorm q (fun k : ℤ ↦ ENNReal.ofReal mα⁻¹ * (Cp : ℝ≥0∞) * (u₁ k + u₂ k)) :=
          eFamLpNorm_mono hshell_le
      _ ≤ ENNReal.ofReal mα⁻¹ * (Cp : ℝ≥0∞) *
            ((Cq : ℝ≥0∞) * (eFamLpNorm q u₁ + eFamLpNorm q u₂)) := by
          rw [eFamLpNorm_const_mul, ite_eq_right hq0, hCq_coe]
          exact mul_le_mul_right (eFamLpNorm_add_le' q u₁ u₂) _
      _ ≤ ENNReal.ofReal mα⁻¹ * (Cp : ℝ≥0∞) *
            ((Cq : ℝ≥0∞) * (2 * ((L₂ : ℝ≥0∞) * eHomHerzContNorm μ α p q f))) := by
          rw [two_mul]; gcongr
      _ = (c₂ : ℝ≥0∞) * eHomHerzContNorm μ α p q f := by
          have hm : ENNReal.ofReal mα⁻¹ = (mα⁻¹.toNNReal : ℝ≥0∞) := rfl
          push_cast [c₂]; rw [hm]; ring

end FlettHomEquivalence

section FlettInhomEquivalence

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [TopologicalSpace F] [ContinuousENorm F] [TopologicalSpace.PseudoMetrizableSpace F]

/-- **Flett continuous-scale equivalence (inhomogeneous)**: for all `0 < p, q ≤ ∞` and `α : ℝ`,
there exist positive constants `c₁, c₂ : ℝ≥0` (depending only on `α, p, q`) such that
`eInhomHerzContNorm μ α p q f ≤ c₁ * eInhomHerzNorm μ α p q f` and
`eInhomHerzNorm μ α p q f ≤ c₂ * eInhomHerzContNorm μ α p q f`. -/
theorem exists_eInhomHerzContNorm_equiv (α : ℝ) {p q : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (μ : Measure E) (f : E → F),
      eInhomHerzContNorm μ α p q f ≤ c₁ * eInhomHerzNorm μ α p q f ∧
        eInhomHerzNorm μ α p q f ≤ c₂ * eInhomHerzContNorm μ α p q f := by
  obtain ⟨d₁, d₂, hd₁_pos, hd₂_pos, hd_equiv⟩ := exists_eHomHerzContNorm_equiv (E := E) (F := F)
    α hp hq
  have hCq_lt := ENNReal.LpAddConst_lt_top q
  set Cq : ℝ≥0 := (ENNReal.LpAddConst q).toNNReal
  have hCq_pos : 0 < Cq := ENNReal.toNNReal_pos (ENNReal.LpAddConst_ne_zero q) hCq_lt.ne
  have hCq_coe : (Cq : ℝ≥0∞) = ENNReal.LpAddConst q := ENNReal.coe_toNNReal hCq_lt.ne
  let c₁ : ℝ≥0 := 1 + d₁ * Cq
  let c₂ : ℝ≥0 := 1 + d₂
  refine ⟨c₁, c₂, by positivity, by positivity, fun μ f ↦ ⟨?_, ?_⟩⟩
  · let Ω : Set E := (herzBall E (-1))ᶜ
    have hsub_t {t : ℝ} (ht : 1 / 2 < t) : herzContShell E (2 * t) ⊆ Ω := by
      intro x hx; rw [mem_herzContShell_iff] at hx
      simp only [Ω, mem_compl_iff, mem_herzBall_iff, dist_zero_right, not_lt]
      have h2m1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2m1]; linarith [hx.1]
    have htail_le_hom : (if q = 0 then 0 else if q = ∞ then
        eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
          eLpNorm f p (μ.restrict (herzContShell E (2 * t))))
            (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))
      else (∫⁻ t in Ioi (1 / 2 : ℝ), (ENNReal.ofReal (t ^ α) *
          eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
            (1 / q.toReal)) ≤ eHomHerzContNorm (μ.restrict Ω) α p q f := by
      have hq0 : q ≠ 0 := hq.ne'
      rcases eq_or_ne q ∞ with rfl | hq_top
      · simp only [eHomHerzContNorm_exponent_top, ENNReal.top_ne_zero, ↓reduceIte]
        have hae : ∀ᵐ t ∂TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)),
            ENNReal.ofReal (t ^ α) * eLpNorm f p (μ.restrict (herzContShell E (2 * t))) ≤
              eLpNormEssSup (fun s : ℝ ↦ ENNReal.ofReal (s ^ α) *
                eLpNorm f p ((μ.restrict Ω).restrict (herzContShell E (2 * s))))
                  TauCeti.multHaar := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae (eNorm_ae_le_eLpNormEssSup (fun s : ℝ ↦ ENNReal.ofReal (s ^ α) *
              eLpNorm f p ((μ.restrict Ω).restrict (herzContShell E (2 * s)))) TauCeti.multHaar)]
            with t ht hle
          rw [Measure.restrict_restrict (measurableSet_herzContShell _),
            inter_eq_self_of_subset_left (hsub_t ht)] at hle
          simpa using hle
        exact eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ ht ↦ by simpa using ht)
      · simp only [eHomHerzContNorm_def, hq0, hq_top, ↓reduceIte]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc ∫⁻ t in Ioi (1 / 2 : ℝ), _ ∂TauCeti.multHaar
          _ = ∫⁻ t in Ioi (1 / 2 : ℝ), (ENNReal.ofReal (t ^ α) *
                eLpNorm f p ((μ.restrict Ω).restrict (herzContShell E (2 * t)))) ^ q.toReal
                  ∂TauCeti.multHaar :=
              setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
                rw [Measure.restrict_restrict (measurableSet_herzContShell _),
                  inter_eq_self_of_subset_left (hsub_t ht)]
          _ ≤ ∫⁻ t, _ ∂TauCeti.multHaar := setLIntegral_le_lintegral _ _
    have hhom_Ω_le : eHomHerzNorm (μ.restrict Ω) α p q f ≤
        (Cq : ℝ≥0∞) * eInhomHerzNorm μ α p q f := by
      rw [eHomHerzNorm_eq_eFamLpNorm, hCq_coe]
      refine (eFamLpNorm_support_subset_le Nat.cast_injective
        (v := fun m : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * α)) *
          eLpNorm f p (μ.restrict (inhomHerzShell E m)))
        (fun k hk ↦ ?_) (fun m ↦ ?_)).trans (eInhomHerzShellNorm_le_mul_eInhomHerzNorm μ α p q f)
      · have hk0 : k < 0 := by
          by_contra hge; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hge)
          exact hk ⟨m, rfl⟩
        have hdisj : herzShell E k ∩ Ω = ∅ := by
          rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_compl_right_iff_subset]
          exact (herzShell_subset_herzBall k).trans (herzBall_mono (by omega))
        rw [Measure.restrict_restrict (measurableSet_herzShell k), hdisj, Measure.restrict_empty,
          eLpNorm_measure_zero, mul_zero]
      · cases m with
        | zero =>
          simp only [Int.cast_zero, Nat.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one,
            one_mul, inhomHerzShell_zero]
          exact eLpNorm_mono_measure f ((Measure.restrict_mono subset_rfl
            Measure.restrict_le_self).trans (Measure.restrict_mono (herzShell_subset_herzBall 0)
              le_rfl))
        | succ n =>
          simp only [inhomHerzShell_succ]; push_cast
          exact mul_le_mul_right (eLpNorm_mono_measure f
            (Measure.restrict_mono subset_rfl Measure.restrict_le_self)) _
    rw [eInhomHerzContNorm_def]
    calc eLpNorm f p (μ.restrict (herzBall E 0)) + _
      _ ≤ eInhomHerzNorm μ α p q f +
            (d₁ : ℝ≥0∞) * ((Cq : ℝ≥0∞) * eInhomHerzNorm μ α p q f) :=
          add_le_add (by rw [eInhomHerzNorm_eq_add_eFamLpNorm]; exact le_self_add)
            (htail_le_hom.trans ((hd_equiv (μ.restrict Ω) f).1.trans
              (mul_le_mul_right hhom_Ω_le _)))
      _ = (c₁ : ℝ≥0∞) * eInhomHerzNorm μ α p q f := by push_cast [c₁]; ring
  · let Ω' : Set E := (herzBall E 0)ᶜ
    have hdisj_t {t : ℝ} (ht : t ≤ 1 / 2) : herzContShell E (2 * t) ∩ Ω' = ∅ := by
      rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_compl_right_iff_subset]
      intro x hx; rw [mem_herzContShell_iff] at hx
      rw [mem_herzBall_iff, dist_zero_right, zpow_zero]; linarith [hx.2]
    have hhom_cont_le : eHomHerzContNorm (μ.restrict Ω') α p q f ≤
        if q = 0 then 0 else if q = ∞ then
          eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
            eLpNorm f p (μ.restrict (herzContShell E (2 * t))))
              (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))
        else (∫⁻ t in Ioi (1 / 2 : ℝ), (ENNReal.ofReal (t ^ α) *
            eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
              (1 / q.toReal) := by
      have hq0 : q ≠ 0 := hq.ne'
      let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ α) *
        eLpNorm f p (μ.restrict (herzContShell E (2 * t)))
      let g' : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ α) *
        eLpNorm f p ((μ.restrict Ω').restrict (herzContShell E (2 * t)))
      have hg'_zero {t : ℝ} (ht : ¬ 1 / 2 < t) : g' t = 0 := by
        dsimp only [g']
        rw [Measure.restrict_restrict (measurableSet_herzContShell _), hdisj_t (not_lt.mp ht),
          Measure.restrict_empty, eLpNorm_measure_zero, mul_zero]
      have hg'_le (t : ℝ) : g' t ≤ g t :=
        mul_le_mul_right (eLpNorm_mono_measure f
          (Measure.restrict_mono subset_rfl Measure.restrict_le_self)) _
      rcases eq_or_ne q ∞ with rfl | hq_top
      · simp only [eHomHerzContNorm_exponent_top, ENNReal.top_ne_zero, ↓reduceIte]
        set M := eLpNormEssSup g (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))
        have hae_gt : ∀ᵐ t ∂TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)), g t ≤ M :=
          (eNorm_ae_le_eLpNormEssSup g (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))).mono
            fun _ ht ↦ by simpa only [eNorm_eq_self] using ht
        rw [ae_restrict_iff' measurableSet_Ioi] at hae_gt
        refine eLpNormEssSup_le_of_ae_eNorm_bound (hae_gt.mono fun t ht ↦ ?_)
        simp only [eNorm_eq_self]
        by_cases hgt : 1 / 2 < t
        · exact (hg'_le t).trans (ht hgt)
        · exact (hg'_zero hgt).le.trans zero_le
      · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        simp only [eHomHerzContNorm_def, hq0, hq_top, ↓reduceIte]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have hind (t : ℝ) :
            g' t ^ q.toReal ≤ (Ioi (1 / 2 : ℝ)).indicator (fun s ↦ g s ^ q.toReal) t := by
          by_cases ht : 1 / 2 < t
          · rw [Set.indicator_of_mem ht]; exact ENNReal.rpow_le_rpow (hg'_le t) hqr.le
          · rw [hg'_zero ht, ENNReal.zero_rpow_of_pos hqr]; exact zero_le
        exact (lintegral_mono hind).trans_eq (lintegral_indicator measurableSet_Ioi _)
    have htail_le_hom_Ω' : (eFamLpNorm q fun k : ℕ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + 1)))) ≤
            eHomHerzNorm (μ.restrict Ω') α p q f := by
      rw [eHomHerzNorm_eq_eFamLpNorm]
      have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) :=
        fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)
      refine (eFamLpNorm_mono fun k ↦ ?_).trans (eFamLpNorm_comp_injective_le hinj q _)
      simp only [Function.comp_def]; push_cast
      have hsub : herzShell E ((k : ℤ) + 1) ⊆ Ω' := by
        change herzShell E ((k : ℤ) + 1) ⊆ (herzBall E 0)ᶜ
        rw [← iUnion_herzShell_succ_eq_compl_herzBall_zero]
        exact subset_iUnion (fun m : ℕ ↦ herzShell E ((m : ℤ) + 1)) k
      rw [Measure.restrict_restrict (measurableSet_herzShell _), inter_eq_self_of_subset_left hsub]
    rw [eInhomHerzNorm_eq_add_eFamLpNorm, eInhomHerzContNorm_def]
    set X := eLpNorm f p (μ.restrict (herzBall E 0))
    set T := if q = 0 then 0 else if q = ∞ then
      eLpNormEssSup (fun t : ℝ ↦ ENNReal.ofReal (t ^ α) *
        eLpNorm f p (μ.restrict (herzContShell E (2 * t))))
          (TauCeti.multHaar.restrict (Ioi (1 / 2 : ℝ)))
    else (∫⁻ t in Ioi (1 / 2 : ℝ), (ENNReal.ofReal (t ^ α) *
        eLpNorm f p (μ.restrict (herzContShell E (2 * t)))) ^ q.toReal ∂TauCeti.multHaar) ^
          (1 / q.toReal)
    calc X + _ ≤ X + (d₂ : ℝ≥0∞) * T :=
          add_le_add le_rfl (htail_le_hom_Ω'.trans
            ((hd_equiv (μ.restrict Ω') f).2.trans (mul_le_mul_right hhom_cont_le _)))
      _ ≤ (1 + (d₂ : ℝ≥0∞)) * (X + T) := by
          rw [add_mul, one_mul, mul_add]
          exact add_le_add le_self_add le_add_self
      _ = (c₂ : ℝ≥0∞) * (X + T) := by push_cast [c₂]; rfl

end FlettInhomEquivalence

/-- Counterexample to using `Ioi (1 : ℝ)` as the lower integration limit for the continuous-scale
inhomogeneous Herz norm: on `(ℝ, volume)` at `α = 0, p = q = 1`, no constant `c` bounds
`eInhomHerzNorm volume 0 1 1 f` by `eLpNorm f 1 (volume.restrict (herzBall ℝ 0)) +
∫⁻ t in Ioi 1, eLpNorm f 1 (volume.restrict (herzContShell ℝ (2 * t))) ∂TauCeti.multHaar`. -/
theorem not_exists_eInhomHerzNorm_le_mul_Ioi_one :
    ¬ ∃ c : ℝ≥0, ∀ f : ℝ → ℝ,
      eInhomHerzNorm volume 0 1 1 f ≤ c * (eLpNorm f 1 (volume.restrict (herzBall ℝ 0)) +
        ∫⁻ t in Ioi (1 : ℝ),
          eLpNorm f 1 (volume.restrict (herzContShell ℝ (2 * t))) ∂TauCeti.multHaar) := by
  rintro ⟨c, hc⟩
  let δ : ℝ := min (1 / 4) (1 / ((c : ℝ) + 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le_inv : δ ≤ 1 / ((c : ℝ) + 2) := min_le_right _ _
  let s : Set ℝ := Ico 1 (1 + δ)
  let f : ℝ → ℝ := s.indicator fun _ ↦ 1
  have hs_meas : MeasurableSet s := measurableSet_Ico
  have hs_vol : volume s = ENNReal.ofReal δ := by simp [s, Real.volume_Ico]
  have hs_ne : volume.restrict s ≠ 0 := by
    intro h0
    have : volume s = 0 := by simpa using congrArg (fun m : Measure ℝ ↦ m univ) h0
    exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' (hs_vol ▸ this)
  have hf_B0 : eLpNorm f 1 (volume.restrict (herzBall ℝ 0)) = 0 := by
    have hdisj : s ∩ herzBall ℝ 0 = ∅ := by
      ext x; simp only [s, mem_inter_iff, mem_Ico, mem_herzBall_iff, dist_zero_right, zpow_zero,
        Real.norm_eq_abs, mem_empty_iff_false, iff_false, not_and]
      intro hx hlt; linarith [(abs_lt.mp hlt).2, hx.1]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs_meas.nullMeasurableSet,
      Measure.restrict_restrict hs_meas, hdisj, Measure.restrict_empty, eLpNorm_measure_zero]
  have hf_R1 : ENNReal.ofReal δ ≤ eInhomHerzNorm volume 0 1 1 f := by
    have hsub : s ⊆ herzShell ℝ 1 := by
      intro x hx; simp only [s, mem_Ico] at hx
      rw [mem_herzShell_iff, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      exact ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
    calc ENNReal.ofReal δ = volume s := hs_vol.symm
      _ = eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) 1 ((volume.restrict (herzShell ℝ 1)).restrict s) := by
          rw [Measure.restrict_restrict hs_meas, inter_eq_self_of_subset_left hsub,
            eLpNorm_const (1 : ℝ) one_ne_zero hs_ne, eNorm_one, one_mul,
            ENNReal.toReal_one, one_div_one, ENNReal.rpow_one, Measure.restrict_apply_univ]
      _ = eLpNorm f 1 (volume.restrict (herzShell ℝ ((0 : ℤ) + 1))) := by
          simpa [f] using (eLpNorm_indicator_eq_eLpNorm_restrict (f := fun _ : ℝ ↦ (1 : ℝ))
            (p := 1) (μ := volume.restrict (herzShell ℝ 1)) hs_meas.nullMeasurableSet).symm
      _ ≤ eInhomHerzNorm volume 0 1 1 f := by
          rw [eInhomHerzNorm_eq_add_eFamLpNorm]
          refine (?_ : _ ≤ eFamLpNorm 1 _).trans le_add_self
          simpa using le_eFamLpNorm zero_lt_one (fun k : ℕ ↦
            ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (0 : ℝ))) *
              eLpNorm f 1 (volume.restrict (herzShell ℝ ((k : ℤ) + 1)))) 0
  have hint_le : ∫⁻ t in Ioi (1 : ℝ),
      eLpNorm f 1 (volume.restrict (herzContShell ℝ (2 * t))) ∂TauCeti.multHaar ≤
        ENNReal.ofReal (δ ^ 2) := by
    have hvanish {t : ℝ} (htd : 1 + δ ≤ t) :
        eLpNorm f 1 (volume.restrict (herzContShell ℝ (2 * t))) = 0 := by
      have hdisj : s ∩ herzContShell ℝ (2 * t) = ∅ := by
        ext x; simp only [s, mem_inter_iff, mem_Ico, mem_herzContShell_iff, Real.norm_eq_abs,
          mem_empty_iff_false, iff_false, not_and]
        intro hx hct1 _
        rw [abs_of_nonneg (by linarith [hx.1])] at hct1
        linarith [hx.2, hct1]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hs_meas.nullMeasurableSet,
        Measure.restrict_restrict hs_meas, hdisj, Measure.restrict_empty, eLpNorm_measure_zero]
    have hbound {t : ℝ} : eLpNorm f 1 (volume.restrict (herzContShell ℝ (2 * t))) ≤
        ENNReal.ofReal δ := by
      calc eLpNorm f 1 (volume.restrict (herzContShell ℝ (2 * t)))
        _ ≤ eLpNorm f 1 volume := eLpNorm_mono_measure f Measure.restrict_le_self
        _ = ENNReal.ofReal δ := by
            rw [eLpNorm_indicator_eq_eLpNorm_restrict hs_meas.nullMeasurableSet,
              eLpNorm_const (1 : ℝ) one_ne_zero hs_ne, eNorm_one, one_mul,
              ENNReal.toReal_one, one_div_one, ENNReal.rpow_one, Measure.restrict_apply_univ,
              hs_vol]
    have hsplit : Ioi (1 : ℝ) ⊆ Ico 1 (1 + δ) ∪ Ici (1 + δ) := by
      intro t ht; simp only [mem_Ioi, mem_union, mem_Ico, mem_Ici] at ht ⊢
      exact (lt_or_ge t (1 + δ)).imp_left (⟨ht.le, ·⟩)
    calc ∫⁻ t in Ioi (1 : ℝ), _ ∂TauCeti.multHaar
      _ ≤ ∫⁻ t in Ico 1 (1 + δ) ∪ Ici (1 + δ), _ ∂TauCeti.multHaar :=
          lintegral_mono_set hsplit
      _ ≤ (∫⁻ t in Ico 1 (1 + δ), _ ∂TauCeti.multHaar) +
            ∫⁻ t in Ici (1 + δ), _ ∂TauCeti.multHaar := lintegral_union_le _ _ _
      _ ≤ (∫⁻ _ in Ico 1 (1 + δ), ENNReal.ofReal δ ∂TauCeti.multHaar) + 0 := by
          refine add_le_add (setLIntegral_mono_ae' measurableSet_Ico
            (.of_forall fun _ _ ↦ hbound)) ?_
          refine le_of_eq ((setLIntegral_congr_fun measurableSet_Ici fun t ht ↦
            hvanish (mem_Ici.mp ht)).trans lintegral_zero)
      _ = ENNReal.ofReal δ * ENNReal.ofReal (Real.log (1 + δ)) := by
          rw [add_zero, setLIntegral_const,
            TauCeti.multHaar_Ico zero_lt_one (by linarith), Real.log_one, sub_zero]
      _ ≤ ENNReal.ofReal (δ ^ 2) := by
          rw [← ENNReal.ofReal_mul hδ_pos.le, sq]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hδ_pos.le)
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)]
  have hmain : ENNReal.ofReal δ ≤ ENNReal.ofReal ((c : ℝ) * δ ^ 2) := by
    calc ENNReal.ofReal δ ≤ eInhomHerzNorm volume 0 1 1 f := hf_R1
      _ ≤ (c : ℝ≥0∞) * (0 + ENNReal.ofReal (δ ^ 2)) := by
          refine (hc f).trans ?_; rw [hf_B0]; gcongr
      _ = ENNReal.ofReal ((c : ℝ) * δ ^ 2) := by
          rw [zero_add, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
  have hreal : δ ≤ (c : ℝ) * δ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain
  have h1 : 1 ≤ (c : ℝ) * δ := by nlinarith
  have h2 : (c : ℝ) * δ < 1 := by
    have hpos_den : 0 < (c : ℝ) + 2 := by positivity
    calc (c : ℝ) * δ ≤ (c : ℝ) * (1 / ((c : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hδ_le_inv (NNReal.coe_nonneg c)
      _ < ((c : ℝ) + 2) * (1 / ((c : ℝ) + 2)) := by gcongr; linarith
      _ = 1 := mul_one_div_cancel hpos_den.ne'
  linarith

end FlettEquivalence

/-! ### 3. Discrete Geometric Convolution on $\ell^q(\mathbb{Z})$ (`lem:herz-discrete-young`) -/

section DiscreteYoung

private lemma tsum_int_geom_natAbs_le {r : ℝ≥0∞} :
    (∑' n : ℤ, r ^ n.natAbs) ≤ 2 * (1 - r)⁻¹ := by
  have h1 : (∑' m : ℕ, r ^ (m : ℤ).natAbs) = (1 - r)⁻¹ := by
    simp_rw [Int.natAbs_natCast, ENNReal.tsum_geometric]
  have h2 : (∑' m : ℕ, r ^ (-(m + 1 : ℤ)).natAbs) ≤ (1 - r)⁻¹ := by
    have heq : (fun m : ℕ ↦ r ^ (-(m + 1 : ℤ)).natAbs) = fun m : ℕ ↦ r ^ (m + 1) := by
      ext m; congr 1
    rw [heq, ← ENNReal.tsum_geometric]
    exact tsum_comp_le_tsum_of_injective Nat.succ_injective (fun m : ℕ ↦ r ^ m)
  have hsplit : (∑' n : ℤ, r ^ n.natAbs) =
      (∑' m : ℕ, r ^ (m : ℤ).natAbs) + ∑' m : ℕ, r ^ (-(m + 1 : ℤ)).natAbs :=
    tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ r ^ n.natAbs) CompleteLattice.summable
      CompleteLattice.summable
  rw [hsplit, two_mul, h1]; exact add_le_add le_rfl h2

/-- Explicit discrete geometric convolution bound on `ℤ → ℝ≥0∞`:
for `0 < a` and `1 ≤ q ≤ ∞`, the convolution operator with kernel `a ^ |j - k|` has
`eSeqLpNorm q` norm at most `2 * (1 - ENNReal.ofReal a)⁻¹` (finite whenever `a < 1`). -/
theorem eSeqLpNorm_geom_conv_le {a : ℝ} (ha0 : 0 < a)
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (ε : ℤ → ℝ≥0∞) :
    eSeqLpNorm q (fun k : ℤ ↦ ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) ≤
      (2 * (1 - ENNReal.ofReal a)⁻¹) * eSeqLpNorm q ε := by
  set r : ℝ≥0∞ := ENNReal.ofReal a
  set A : ℝ≥0∞ := 2 * (1 - r)⁻¹
  let K : ℤ → ℤ → ℝ≥0∞ := fun k j ↦ r ^ (j - k).natAbs
  have hK_eq (k j : ℤ) : ENNReal.ofReal (a ^ (j - k).natAbs) = K k j :=
    ENNReal.ofReal_pow ha0.le _
  simp_rw [hK_eq, eSeqLpNorm_eq_eLpNorm_count, ← lintegral_count (f := fun j ↦ K _ j * ε j)]
  have hrow : ∀ᵐ k ∂(Measure.count : Measure ℤ), ∫⁻ j, K k j ∂Measure.count ≤ A :=
    .of_forall fun k ↦ by
      rw [lintegral_count]
      simpa [K] using (Equiv.subRight k).tsum_eq (fun n : ℤ ↦ r ^ n.natAbs) ▸
        tsum_int_geom_natAbs_le (r := r)
  have hcol : ∀ᵐ j ∂(Measure.count : Measure ℤ), ∫⁻ k, K k j ∂Measure.count ≤ A :=
    .of_forall fun j ↦ by
      rw [lintegral_count]
      simpa [K] using (Equiv.subLeft j).tsum_eq (fun n : ℤ ↦ r ^ n.natAbs) ▸
        tsum_int_geom_natAbs_le (r := r)
  have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := Measure.count)
    (k := K) (g := ε) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    hq1 hrow hcol
  have hconst : A ^ (1 - q.toReal⁻¹) * A ^ q.toReal⁻¹ = A := by
    have h0 : 0 ≤ 1 - q.toReal⁻¹ := by
      rcases eq_or_ne q ∞ with rfl | hq_top
      · simp
      · have h1 : 1 ≤ q.toReal := by
          simpa using ENNReal.toReal_mono hq_top hq1
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
    rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel, ENNReal.rpow_one]
  exact hschur.trans_eq (by rw [hconst])

/-- Existential discrete geometric convolution inequality on `ℤ → ℝ≥0∞` for all `0 < a < 1` and
`0 < q ≤ ∞`. -/
theorem exists_eSeqLpNorm_geom_conv_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ ε : ℤ → ℝ≥0∞,
      eSeqLpNorm q (fun k : ℤ ↦ ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) ≤
        c * eSeqLpNorm q ε := by
  rcases le_or_gt 1 q with hq1 | hq1
  · set r : ℝ≥0∞ := ENNReal.ofReal a
    have hr_lt : r < 1 := ENNReal.ofReal_lt_one.mpr ha1
    set A : ℝ≥0∞ := 2 * (1 - r)⁻¹
    have hsub_pos : 0 < 1 - r := tsub_pos_iff_lt.mpr hr_lt
    have hsub_ne_top : 1 - r ≠ ∞ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
    have hA_lt : A < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.inv_lt_top.mpr hsub_pos)
    have hA_pos : 0 < A := ENNReal.mul_pos two_ne_zero (ENNReal.inv_ne_zero.mpr hsub_ne_top)
    refine ⟨A.toNNReal, ENNReal.toNNReal_pos hA_pos.ne' hA_lt.ne, fun ε ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hA_lt.ne]
    exact eSeqLpNorm_geom_conv_le ha0 hq1 ε
  · have hq0 : q ≠ 0 := hq.ne'
    have hq_top : q ≠ ∞ := (hq1.trans ENNReal.one_lt_top).ne
    have hs : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hs1 : q.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hq_top ENNReal.one_ne_top).mpr hq1
    set rs : ℝ≥0∞ := ENNReal.ofReal (a ^ q.toReal)
    have hrs_lt : rs < 1 := ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one ha0.le ha1 hs)
    set As : ℝ≥0∞ := 2 * (1 - rs)⁻¹
    have hsub_ne_top : 1 - rs ≠ ∞ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
    have hAs_lt : As < ∞ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hrs_lt))
    have hAs_pos : 0 < As := ENNReal.mul_pos two_ne_zero (ENNReal.inv_ne_zero.mpr hsub_ne_top)
    set C : ℝ≥0∞ := As ^ (1 / q.toReal)
    have hC_lt : C < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hAs_lt.ne
    have hC_pos : 0 < C := ENNReal.rpow_pos hAs_pos hAs_lt.ne
    refine ⟨C.toNNReal, ENNReal.toNNReal_pos hC_pos.ne' hC_lt.ne, fun ε ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hC_lt.ne, eSeqLpNorm_eq_tsum hq0 hq_top,
      eSeqLpNorm_eq_tsum hq0 hq_top]
    have htsum : ∑' k : ℤ,
        (∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) ^ q.toReal ≤
          As * ∑' j : ℤ, ε j ^ q.toReal := by
      calc ∑' k : ℤ, (∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) ^ q.toReal
        _ ≤ ∑' k : ℤ, ∑' j : ℤ,
              (ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) ^ q.toReal :=
            tsum_le_tsum fun k ↦ by
              have hle := ENNReal.Lq_le_Lp_tsum
                (fun j : ℤ ↦ ENNReal.ofReal (a ^ (j - k).natAbs) * ε j) hs hs1.le
              have hrpow := ENNReal.rpow_le_rpow hle hs.le
              simpa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne'] using hrpow
        _ = ∑' j : ℤ, (∑' k : ℤ, rs ^ (j - k).natAbs) * ε j ^ q.toReal := by
            rw [tsum_comm]
            refine tsum_congr fun j ↦ ?_
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun k ↦ ?_
            congr 1
            rw [ENNReal.ofReal_rpow_of_pos (pow_pos ha0 _), ← Real.rpow_natCast,
              ← Real.rpow_mul ha0.le, mul_comm _ q.toReal, Real.rpow_mul ha0.le,
              Real.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
        _ ≤ ∑' j : ℤ, As * ε j ^ q.toReal :=
            tsum_le_tsum fun j ↦ mul_le_mul_left
              ((Equiv.subLeft j).tsum_eq (fun n : ℤ ↦ rs ^ n.natAbs) ▸
                tsum_int_geom_natAbs_le (r := rs)) _
        _ = As * ∑' j : ℤ, ε j ^ q.toReal := ENNReal.tsum_mul_left
    exact (ENNReal.rpow_le_rpow htsum (by positivity)).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ (by positivity))

/-- Real-valued discrete geometric convolution corollary: for `0 < a < 1`, `0 < q ≤ ∞`, and every
nonnegative sequence `ε : ℤ → ℝ` in `ℓ^q(ℤ)`, each convolution series
`∑' j : ℤ, a ^ (j - k).natAbs * ε j` is summable and the resulting sequence `δ` belongs to
`ℓ^q(ℤ)` with `‖⟨δ, _⟩‖ ≤ c * ‖⟨ε, _⟩‖`. -/
theorem exists_memℓp_geom_conv_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (ε : ℤ → ℝ), (∀ j, 0 ≤ ε j) → ∀ (hε : Memℓp ε q),
      (∀ k : ℤ, Summable (fun j : ℤ ↦ a ^ (j - k).natAbs * ε j)) ∧
      ∃ hδ : Memℓp (fun k : ℤ ↦ ∑' j : ℤ, a ^ (j - k).natAbs * ε j) q,
        ‖(⟨fun k : ℤ ↦ ∑' j : ℤ, a ^ (j - k).natAbs * ε j, hδ⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ ≤
          c * ‖(⟨ε, hε⟩ : lp (fun _ : ℤ ↦ ℝ) q)‖ := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_eSeqLpNorm_geom_conv_le ha0 ha1 hq
  refine ⟨c, hc_pos, fun ε hε_nn hε ↦ ?_⟩
  have hq0 : q ≠ 0 := hq.ne'
  let εe : ℤ → ℝ≥0∞ := fun j ↦ ‖ε j‖ₑ
  have hεe_eq (j : ℤ) : εe j = ENNReal.ofReal (ε j) := by
    simp [εe, Real.eNorm_eq_ofReal (hε_nn j)]
  have hε_lt : eSeqLpNorm q εe < ∞ := by
    rw [eSeqLpNorm_eq_eLpNorm_count]
    have h1 := (memℓp_iff_eLpNorm_count_lt_top hq0).mp hε
    rwa [← eLpNorm_eNorm (hf := .of_discrete)] at h1
  let δe : ℤ → ℝ≥0∞ := fun k ↦ ∑' j : ℤ, ENNReal.ofReal (a ^ (j - k).natAbs) * εe j
  have hδe_le : eSeqLpNorm q δe ≤ c * eSeqLpNorm q εe := hc_bound εe
  have hδe_lt : eSeqLpNorm q δe < ∞ :=
    hδe_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hε_lt)
  have hδk_lt (k : ℤ) : δe k < ∞ := by
    refine (?_ : δe k ≤ eSeqLpNorm q δe).trans_lt hδe_lt
    rw [eSeqLpNorm_eq_eLpNorm_count]; simpa using eNorm_le_eLpNorm_count δe k hq0
  have hsum (k : ℤ) : Summable (fun j : ℤ ↦ a ^ (j - k).natAbs * ε j) := by
    have hterm (j : ℤ) : ENNReal.ofReal (a ^ (j - k).natAbs) * εe j =
        (((a ^ (j - k).natAbs * ε j).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [hεe_eq, ← ENNReal.ofReal_mul (pow_nonneg ha0.le _), ENNReal.ofReal]
    have hnn : Summable (fun j : ℤ ↦ (a ^ (j - k).natAbs * ε j).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [δe, hterm] using (hδk_lt k).ne)
    exact (NNReal.summable_coe.mpr hnn).congr fun j ↦
      Real.coe_toNNReal _ (mul_nonneg (pow_nonneg ha0.le _) (hε_nn j))
  let δ : ℤ → ℝ := fun k ↦ ∑' j : ℤ, a ^ (j - k).natAbs * ε j
  have hδ_nn (k : ℤ) : 0 ≤ δ k := tsum_nonneg fun j ↦ mul_nonneg (pow_nonneg ha0.le _) (hε_nn j)
  have hδ_enorm (k : ℤ) : ‖δ k‖ₑ = δe k := by
    rw [Real.eNorm_eq_ofReal (hδ_nn k),
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (pow_nonneg ha0.le _) (hε_nn j)) (hsum k)]
    simp_rw [δe, hεe_eq, ENNReal.ofReal_mul (pow_nonneg ha0.le _)]
  have hδ_mem : Memℓp δ q := by
    rw [memℓp_iff_eLpNorm_count_lt_top hq0, ← eLpNorm_eNorm (hf := .of_discrete)]
    simpa only [hδ_enorm, ← eSeqLpNorm_eq_eLpNorm_count] using hδe_lt
  refine ⟨hsum, hδ_mem, ?_⟩
  let xε : lp (fun _ : ℤ ↦ ℝ) q := ⟨ε, hε⟩
  let xδ : lp (fun _ : ℤ ↦ ℝ) q := ⟨δ, hδ_mem⟩
  have hnorm_eq (y : lp (fun _ : ℤ ↦ ℝ) q) :
      ENNReal.ofReal ‖y‖ = eSeqLpNorm q (fun k ↦ ‖(y : ℤ → ℝ) k‖ₑ) := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [eSeqLpNorm_exponent_top, lp.norm_eq_ciSup]
      have hfin : (⨆ k : ℤ, ‖(y : ℤ → ℝ) k‖ₑ) ≠ ∞ := by
        rw [← eLpNorm_count_top]
        exact ((memℓp_iff_eLpNorm_count_lt_top ENNReal.top_ne_zero).mp y.prop).ne
      refine le_antisymm ?_ (iSup_le fun k ↦ ?_)
      · rw [ENNReal.ofReal_le_iff_le_toReal hfin]
        exact ciSup_le fun k ↦ by
          rw [← toReal_eNorm]
          exact ENNReal.toReal_mono hfin (le_iSup (fun j ↦ ‖(y : ℤ → ℝ) j‖ₑ) k)
      · rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_ciSup y.prop.bddAbove k)
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      rw [eSeqLpNorm_eq_tsum hq0 hq_top, lp.norm_eq_tsum_rpow hqr,
        ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (y.prop.summable hqr)]
      simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hqr.le]
  have hnorm_nn (y : lp (fun _ : ℤ ↦ ℝ) q) : 0 ≤ ‖y‖ := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [lp.norm_eq_ciSup]; exact le_ciSup_of_le y.prop.bddAbove 0 (norm_nonneg _)
    · rw [lp.norm_eq_tsum_rpow (ENNReal.toReal_pos hq0 hq_top)]
      exact Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
  have henn : ENNReal.ofReal ‖xδ‖ ≤ ENNReal.ofReal ((c : ℝ) * ‖xε‖) := by
    rw [hnorm_eq xδ, ENNReal.ofReal_mul (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal,
      hnorm_eq xε]
    simpa only [xδ, xε, hδ_enorm] using hδe_le
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg c) (hnorm_nn xε))).mp henn

end DiscreteYoung

end MeasureTheory
