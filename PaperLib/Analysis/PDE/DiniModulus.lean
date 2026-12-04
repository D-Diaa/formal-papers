module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dini Moduli of Continuity, Shored-Up Families, and Summable Affine Hyperplane Regularity

This module develops moduli of continuity on positive intervals, the Dini integrability condition
$\int_0^\tau \omega(t)/t\,dt < \infty$, the Andrade–Pellegrino–Pimentel–Teixeira theory of
non-collapsing modulus sets, shored-up modulus sequences, and slow-decay $c_0$ divisors on $\ell^1$,
and Caffarelli's summable-rate affine hyperplane approximation theorem yielding $C^1$ regularity
with an explicit quantitative gradient modulus of continuity.

## Main declarations

* `EllipticRegularity.IsModulusOfContinuityOn`, `EllipticRegularity.IsModulusOfContinuity`:
  positive, monotone moduli of continuity tending to $0$ at $0^+$, with scaling, sum, and
  composition closure APIs.
* `EllipticRegularity.SatisfiesDiniCondition`: Dini integrability of $t \mapsto \omega(t)/t$ on
  $(0, \tau]$.
* `EllipticRegularity.IsNonCollapsingModulusSet`, `EllipticRegularity.IsShoredUpModulusSeq`,
  `EllipticRegularity.isShoredUpModulusSeq_iff_ciInf_pos`: non-collapsing families and shored-up
  sequences of moduli of continuity.
* `EllipticRegularity.summable_geom_of_integrableOn_Ioc`,
  `EllipticRegularity.summable_geom_of_satisfiesDiniCondition`,
  `EllipticRegularity.IsModulusOfContinuityOn.summable_geom_of_satisfiesDiniCondition`:
  geometric-scale summability $\sum_k \omega(\vartheta^{k+1}) < \infty$ from Dini integrability.
* `EllipticRegularity.exists_c0_div_summable_norm_bounds`: existence of a positive null sequence
  $(c_j) \in c_0$ with $(a_j / c_j) \in \ell^1$, $\max_j |c_j| = 1 / \varepsilon$, and two-sided
  $\ell^1$-norm bounds.
* `EllipticRegularity.isNonCollapsingModulusSet_of_isShoredUpModulusSeq`: every shored-up sequence
  of moduli on a downward-closed positive set generates a non-collapsing modulus set.
* `EllipticRegularity.caffarelliGradModulus`,
  `EllipticRegularity.hasGradientAt_of_summable_affine_approx`,
  `EllipticRegularity.contDiffOn_one_and_gradient_modulus_of_summable_affine_approx`,
  `EllipticRegularity.contDiffOn_one_and_gradient_modulus_of_summable_affine_approx_euclidean`:
  Caffarelli's summable-rate affine hyperplane approximation theorem for $C^1$ regularity.
* `EllipticRegularity.holderModulus`, `EllipticRegularity.posDiniWitness`,
  `EllipticRegularity.negDiniWitness`,
  `EllipticRegularity.satisfiesDiniCondition_posDiniWitness`,
  `EllipticRegularity.not_satisfiesDiniCondition_negDiniWitness`: positive Hölder and sharp
  negative logarithmic Dini witnesses.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient InnerProductSpace Real

namespace EllipticRegularity

/-! ### 1. Moduli of Continuity, Dini Condition, and Non-Collapsing Families -/

/-- A function `ω : ℝ → ℝ` is a **modulus of continuity on `I`** if it is strictly positive on `I`,
monotone nondecreasing on `I`, and converges to `0` as `t → 0⁺`. -/
def IsModulusOfContinuityOn (I : Set ℝ) (ω : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, 0 < ω t) ∧ MonotoneOn ω I ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)

/-- Definitional expansion of `IsModulusOfContinuityOn`. -/
theorem isModulusOfContinuityOn_def (I : Set ℝ) (ω : ℝ → ℝ) :
    IsModulusOfContinuityOn I ω =
      ((∀ t ∈ I, 0 < ω t) ∧ MonotoneOn ω I ∧ Tendsto ω (𝓝[>] 0) (𝓝 0)) := by
  rw [IsModulusOfContinuityOn]

@[grind =]
theorem isModulusOfContinuityOn_iff {I : Set ℝ} {ω : ℝ → ℝ} :
    IsModulusOfContinuityOn I ω ↔
      (∀ t ∈ I, 0 < ω t) ∧ MonotoneOn ω I ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) := by
  rw [IsModulusOfContinuityOn]

/-- Strict positivity of a modulus of continuity on its domain `I`. -/
theorem IsModulusOfContinuityOn.pos {I : Set ℝ} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn I ω) {t : ℝ} (ht : t ∈ I) : 0 < ω t := hω.1 t ht

/-- Nonnegativity of a modulus of continuity on its domain `I`. -/
theorem IsModulusOfContinuityOn.nonneg {I : Set ℝ} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn I ω) {t : ℝ} (ht : t ∈ I) : 0 ≤ ω t := (hω.pos ht).le

/-- Monotonicity of a modulus of continuity on its domain `I`. -/
theorem IsModulusOfContinuityOn.monotoneOn {I : Set ℝ} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn I ω) : MonotoneOn ω I := hω.2.1

/-- Right-hand vanishing at `0` of a modulus of continuity on `I`. -/
theorem IsModulusOfContinuityOn.tendsto_nhdsGT_zero {I : Set ℝ} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn I ω) : Tendsto ω (𝓝[>] 0) (𝓝 0) := hω.2.2

/-- Restricting the domain preserves `IsModulusOfContinuityOn`. -/
theorem IsModulusOfContinuityOn.mono {I J : Set ℝ} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn I ω) (hJI : J ⊆ I) : IsModulusOfContinuityOn J ω :=
  ⟨fun t ht ↦ hω.1 t (hJI ht), hω.monotoneOn.mono hJI, hω.tendsto_nhdsGT_zero⟩

/-- A function `ω : ℝ → ℝ` is a **modulus of continuity** on `[0, ∞)` if `ω 0 = 0` and `ω` is a
modulus of continuity on `(0, ∞)`. -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  ω 0 = 0 ∧ IsModulusOfContinuityOn (Set.Ioi 0) ω

/-- Definitional expansion of `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω = (ω 0 = 0 ∧ IsModulusOfContinuityOn (Set.Ioi 0) ω) := by
  rw [IsModulusOfContinuity]

@[grind =]
theorem isModulusOfContinuity_iff {ω : ℝ → ℝ} :
    IsModulusOfContinuity ω ↔ ω 0 = 0 ∧ IsModulusOfContinuityOn (Set.Ioi 0) ω := by
  rw [IsModulusOfContinuity]

/-- A modulus of continuity vanishes at `0`. -/
theorem IsModulusOfContinuity.apply_zero {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) : ω 0 = 0 :=
  hω.1

/-- Underlying `IsModulusOfContinuityOn (Set.Ioi 0)` property of a modulus of continuity. -/
theorem IsModulusOfContinuity.isModulusOfContinuityOn {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) : IsModulusOfContinuityOn (Set.Ioi 0) ω := hω.2

/-- Strict positivity of a modulus of continuity for `t > 0`. -/
theorem IsModulusOfContinuity.pos {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) {t : ℝ}
    (ht : 0 < t) : 0 < ω t := hω.2.pos ht

/-- Nonnegativity of a modulus of continuity on `[0, ∞)`. -/
theorem IsModulusOfContinuity.nonneg {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ ω t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [hω.apply_zero]
  · exact (hω.pos hpos).le

/-- Every modulus of continuity is monotone nondecreasing on `[0, ∞)`. -/
theorem IsModulusOfContinuity.monotoneOn_Ici {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    MonotoneOn ω (Set.Ici 0) := fun x hx y hy hxy ↦ by
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
  · rw [hω.apply_zero]; exact hω.nonneg hy
  · exact hω.2.monotoneOn hx_pos (hx_pos.trans_le hxy) hxy

/-- Right-continuity at `0` on `[0, ∞)` of a modulus of continuity. -/
theorem IsModulusOfContinuity.continuousWithinAt_zero {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) : ContinuousWithinAt ω (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, hω.apply_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (hω.2.tendsto_nhdsGT_zero (Metric.ball_mem_nhds 0 hε))
  refine ⟨δ, hδ0, fun x hx hdist ↦ ?_⟩
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
  · simpa [hω.apply_zero] using hε
  · exact Metric.mem_ball.mp (hδ ⟨Metric.mem_ball.mpr hdist, hx_pos⟩)

/-- Positive outer scalar multiplication preserves `IsModulusOfContinuityOn`. -/
theorem IsModulusOfContinuityOn.const_mul {I : Set ℝ} {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn I ω) {c : ℝ} (hc : 0 < c) :
    IsModulusOfContinuityOn I (fun t ↦ c * ω t) :=
  ⟨fun _ ht ↦ mul_pos hc (hω.pos ht),
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hω.monotoneOn hx hy hxy) hc.le,
    by simpa only [mul_zero] using hω.tendsto_nhdsGT_zero.const_mul c⟩

/-- Positive outer scalar multiplication preserves `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.const_mul {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) {c : ℝ}
    (hc : 0 < c) : IsModulusOfContinuity (fun t ↦ c * ω t) :=
  ⟨by simp [hω.apply_zero], hω.2.const_mul hc⟩

/-- Positive inner argument scaling preserves `IsModulusOfContinuityOn (Set.Ioi 0)`. -/
theorem IsModulusOfContinuityOn.comp_const_mul {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn (Set.Ioi 0) ω) {a : ℝ} (ha : 0 < a) :
    IsModulusOfContinuityOn (Set.Ioi 0) (fun t ↦ ω (a * t)) := by
  refine ⟨fun _ ht ↦ hω.pos (mul_pos ha ht),
    fun _ hx _ hy hxy ↦ hω.monotoneOn (mul_pos ha hx) (mul_pos ha hy)
      (mul_le_mul_of_nonneg_left hxy ha.le), ?_⟩
  have hc : ContinuousAt (fun t : ℝ ↦ a * t) 0 :=
    (continuousAt_const (x := (0 : ℝ)) (y := a)).mul continuousAt_id
  refine hω.tendsto_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [mul_zero] using hc.continuousWithinAt.tendsto) ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha ht

/-- Positive inner argument scaling preserves `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.comp_const_mul {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) {a : ℝ}
    (ha : 0 < a) : IsModulusOfContinuity (fun t ↦ ω (a * t)) :=
  ⟨by simp [hω.apply_zero], hω.2.comp_const_mul ha⟩

/-- Simultaneous positive outer and inner scaling `t ↦ c * ω (a * t)` preserves
`IsModulusOfContinuityOn (Set.Ioi 0)`. -/
theorem IsModulusOfContinuityOn.rescale {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn (Set.Ioi 0) ω) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IsModulusOfContinuityOn (Set.Ioi 0) (fun t ↦ c * ω (a * t)) :=
  (hω.comp_const_mul ha).const_mul hc

/-- Simultaneous positive outer and inner scaling `t ↦ c * ω (a * t)` preserves
`IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.rescale {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) {c a : ℝ}
    (hc : 0 < c) (ha : 0 < a) : IsModulusOfContinuity (fun t ↦ c * ω (a * t)) :=
  (hω.comp_const_mul ha).const_mul hc

/-- Pointwise addition preserves `IsModulusOfContinuityOn`. -/
theorem IsModulusOfContinuityOn.add {I : Set ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsModulusOfContinuityOn I ω₁) (hω₂ : IsModulusOfContinuityOn I ω₂) :
    IsModulusOfContinuityOn I (fun t ↦ ω₁ t + ω₂ t) :=
  ⟨fun _ ht ↦ add_pos (hω₁.pos ht) (hω₂.pos ht), hω₁.monotoneOn.add hω₂.monotoneOn,
    by simpa only [add_zero] using hω₁.tendsto_nhdsGT_zero.add hω₂.tendsto_nhdsGT_zero⟩

/-- Pointwise addition preserves `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.add {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsModulusOfContinuity ω₁) (hω₂ : IsModulusOfContinuity ω₂) :
    IsModulusOfContinuity (fun t ↦ ω₁ t + ω₂ t) :=
  ⟨by simp [hω₁.apply_zero, hω₂.apply_zero], hω₁.2.add hω₂.2⟩

/-- Composition of a modulus of continuity on `(0, ∞)` with a modulus of continuity on `I`
(where `I ∈ 𝓝[>] 0`) yields a modulus of continuity on `I`. -/
theorem IsModulusOfContinuityOn.comp {I : Set ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsModulusOfContinuityOn (Set.Ioi 0) ω₁) (hω₂ : IsModulusOfContinuityOn I ω₂)
    (hI : I ∈ 𝓝[>] (0 : ℝ)) : IsModulusOfContinuityOn I (ω₁ ∘ ω₂) :=
  ⟨fun _ ht ↦ hω₁.pos (hω₂.pos ht),
    fun _ hx _ hy hxy ↦ hω₁.monotoneOn (hω₂.pos hx) (hω₂.pos hy) (hω₂.monotoneOn hx hy hxy),
    hω₁.tendsto_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hω₂.tendsto_nhdsGT_zero (Filter.eventually_of_mem hI fun _ ht ↦ hω₂.pos ht))⟩

/-- Composition preserves `IsModulusOfContinuityOn (Set.Ioi 0)`. -/
theorem IsModulusOfContinuityOn.comp_Ioi {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsModulusOfContinuityOn (Set.Ioi 0) ω₁)
    (hω₂ : IsModulusOfContinuityOn (Set.Ioi 0) ω₂) :
    IsModulusOfContinuityOn (Set.Ioi 0) (ω₁ ∘ ω₂) :=
  hω₁.comp hω₂ self_mem_nhdsWithin

/-- Composition preserves `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.comp {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : IsModulusOfContinuity ω₁) (hω₂ : IsModulusOfContinuity ω₂) :
    IsModulusOfContinuity (ω₁ ∘ ω₂) :=
  ⟨by simp [Function.comp_apply, hω₂.apply_zero, hω₁.apply_zero], hω₁.2.comp_Ioi hω₂.2⟩

/-- A function `ω : ℝ → ℝ` **satisfies the Dini condition** if `t ↦ ω t / t` is Lebesgue
integrable on `(0, τ]` for some `τ > 0`. -/
def SatisfiesDiniCondition (ω : ℝ → ℝ) : Prop :=
  ∃ τ > 0, MeasureTheory.IntegrableOn (fun t ↦ ω t / t) (Set.Ioc 0 τ) MeasureTheory.volume

/-- Definitional expansion of `SatisfiesDiniCondition`. -/
theorem satisfiesDiniCondition_def (ω : ℝ → ℝ) :
    SatisfiesDiniCondition ω =
      (∃ τ > 0,
        MeasureTheory.IntegrableOn (fun t ↦ ω t / t) (Set.Ioc 0 τ) MeasureTheory.volume) := by
  rw [SatisfiesDiniCondition]

@[grind =]
theorem satisfiesDiniCondition_iff {ω : ℝ → ℝ} :
    SatisfiesDiniCondition ω ↔
      ∃ τ > 0,
        MeasureTheory.IntegrableOn (fun t ↦ ω t / t) (Set.Ioc 0 τ) MeasureTheory.volume := by
  rw [SatisfiesDiniCondition]

/-- Scalar multiplication preserves `SatisfiesDiniCondition`. -/
theorem SatisfiesDiniCondition.const_mul {ω : ℝ → ℝ} (hω : SatisfiesDiniCondition ω) (c : ℝ) :
    SatisfiesDiniCondition (fun t ↦ c * ω t) := by
  obtain ⟨τ, hτ, hint⟩ := hω
  exact ⟨τ, hτ, IntegrableOn.congr_fun (hint.const_mul c)
    (fun t _ ↦ (mul_div_assoc c (ω t) t).symm) measurableSet_Ioc⟩

/-- Pointwise addition preserves `SatisfiesDiniCondition`. -/
theorem SatisfiesDiniCondition.add {ω₁ ω₂ : ℝ → ℝ}
    (hω₁ : SatisfiesDiniCondition ω₁) (hω₂ : SatisfiesDiniCondition ω₂) :
    SatisfiesDiniCondition (fun t ↦ ω₁ t + ω₂ t) := by
  obtain ⟨τ₁, hτ₁, hint₁⟩ := hω₁
  obtain ⟨τ₂, hτ₂, hint₂⟩ := hω₂
  have h₁ := hint₁.mono_set (Set.Ioc_subset_Ioc_right (min_le_left τ₁ τ₂))
  have h₂ := hint₂.mono_set (Set.Ioc_subset_Ioc_right (min_le_right τ₁ τ₂))
  exact ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, IntegrableOn.congr_fun (h₁.add h₂)
    (fun t _ ↦ (add_div (ω₁ t) (ω₂ t) t).symm) measurableSet_Ioc⟩

/-- Positive inner argument scaling preserves `SatisfiesDiniCondition`. -/
theorem SatisfiesDiniCondition.comp_const_mul {ω : ℝ → ℝ} (hω : SatisfiesDiniCondition ω)
    {a : ℝ} (ha : 0 < a) : SatisfiesDiniCondition (fun t ↦ ω (a * t)) := by
  obtain ⟨τ, hτ, hint⟩ := hω
  have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mpr hint).comp_mul_left (c := a)
  rw [zero_div, intervalIntegrable_iff_integrableOn_Ioc_of_le (div_pos hτ ha).le] at hi
  exact ⟨τ / a, div_pos hτ ha, IntegrableOn.congr_fun (hi.const_mul a)
    (fun t ht ↦ by field_simp [ha.ne', ht.1.ne']) measurableSet_Ioc⟩

/-- Comparison principle for `SatisfiesDiniCondition` among nonnegative monotone functions on
`(0, τ₀]`. -/
theorem SatisfiesDiniCondition.of_monotoneOn_le {ω₁ ω₂ : ℝ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hmono₁ : MonotoneOn ω₁ (Set.Ioc 0 τ₀))
    (hle : ∀ t ∈ Set.Ioc 0 τ₀, 0 ≤ ω₁ t ∧ ω₁ t ≤ ω₂ t)
    (hω₂ : SatisfiesDiniCondition ω₂) : SatisfiesDiniCondition ω₁ := by
  obtain ⟨τ₂, hτ₂, hint₂⟩ := hω₂
  set τ := min τ₀ τ₂
  have hτ : 0 < τ := lt_min hτ₀ hτ₂
  have hsub₀ : Set.Ioc 0 τ ⊆ Set.Ioc 0 τ₀ := Set.Ioc_subset_Ioc_right (min_le_left τ₀ τ₂)
  have hsub₂ : Set.Ioc 0 τ ⊆ Set.Ioc 0 τ₂ := Set.Ioc_subset_Ioc_right (min_le_right τ₀ τ₂)
  have hτ_mem : τ ∈ Set.Ioc 0 τ₀ := hsub₀ ⟨hτ, le_rfl⟩
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ τ then ω₁ t else ω₁ τ
  have hg_mono : Monotone g := fun x y hxy ↦ by
    dsimp only [g]
    by_cases hx0 : x ≤ 0
    · rw [ite_eq_left hx0]
      by_cases hy0 : y ≤ 0
      · rw [ite_eq_left hy0]
      · rw [ite_eq_right hy0]
        by_cases hyτ : y ≤ τ
        · rw [ite_eq_left hyτ]; exact (hle y (hsub₀ ⟨lt_of_not_ge hy0, hyτ⟩)).1
        · rw [ite_eq_right hyτ]; exact (hle τ hτ_mem).1
    · have hy0 : ¬ y ≤ 0 := not_le_of_gt ((lt_of_not_ge hx0).trans_le hxy)
      rw [ite_eq_right hx0, ite_eq_right hy0]
      by_cases hyτ : y ≤ τ
      · have hxτ : x ≤ τ := hxy.trans hyτ
        rw [ite_eq_left hxτ, ite_eq_left hyτ]
        exact hmono₁ (hsub₀ ⟨lt_of_not_ge hx0, hxτ⟩) (hsub₀ ⟨lt_of_not_ge hy0, hyτ⟩) hxy
      · rw [ite_eq_right hyτ]
        by_cases hxτ : x ≤ τ
        · rw [ite_eq_left hxτ]; exact hmono₁ (hsub₀ ⟨lt_of_not_ge hx0, hxτ⟩) hτ_mem hxτ
        · rw [ite_eq_right hxτ]
  have hmeas₁ : AEStronglyMeasurable (fun t ↦ ω₁ t / t) (volume.restrict (Set.Ioc 0 τ)) := by
    refine (hg_mono.measurable.mul measurable_id.inv).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change g t * t⁻¹ = ω₁ t / t
    dsimp only [g]
    rw [ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2, div_eq_mul_inv]
  refine ⟨τ, hτ, Integrable.mono' (hint₂.mono_set hsub₂) hmeas₁ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨h0, h12⟩ := hle t (hsub₀ ht)
  rw [Real.norm_of_nonneg (div_nonneg h0 ht.1.le)]
  exact div_le_div_of_nonneg_right h12 ht.1.le

/-- A set `Γ` of functions is a **non-collapsing modulus set** on `I` if every `f ∈ Γ` is a modulus
of continuity on `I` and for any sequences `f_j ∈ Γ` and `a_j ∈ I`, `f_j(a_j) → 0` implies
`a_j → 0`. -/
def IsNonCollapsingModulusSet (I : Set ℝ) (Γ : Set (ℝ → ℝ)) : Prop :=
  (∀ f ∈ Γ, IsModulusOfContinuityOn I f) ∧
    ∀ (f : ℕ → ℝ → ℝ) (a : ℕ → ℝ),
      (∀ j, f j ∈ Γ) → (∀ j, a j ∈ I) →
      Tendsto (fun j ↦ f j (a j)) Filter.atTop (𝓝 0) → Tendsto a Filter.atTop (𝓝 0)

/-- Definitional expansion of `IsNonCollapsingModulusSet`. -/
theorem isNonCollapsingModulusSet_def (I : Set ℝ) (Γ : Set (ℝ → ℝ)) :
    IsNonCollapsingModulusSet I Γ =
      ((∀ f ∈ Γ, IsModulusOfContinuityOn I f) ∧
        ∀ (f : ℕ → ℝ → ℝ) (a : ℕ → ℝ),
          (∀ j, f j ∈ Γ) → (∀ j, a j ∈ I) →
          Tendsto (fun j ↦ f j (a j)) Filter.atTop (𝓝 0) → Tendsto a Filter.atTop (𝓝 0)) := by
  rw [IsNonCollapsingModulusSet]

@[grind =]
theorem isNonCollapsingModulusSet_iff {I : Set ℝ} {Γ : Set (ℝ → ℝ)} :
    IsNonCollapsingModulusSet I Γ ↔
      (∀ f ∈ Γ, IsModulusOfContinuityOn I f) ∧
        ∀ (f : ℕ → ℝ → ℝ) (a : ℕ → ℝ),
          (∀ j, f j ∈ Γ) → (∀ j, a j ∈ I) →
          Tendsto (fun j ↦ f j (a j)) Filter.atTop (𝓝 0) → Tendsto a Filter.atTop (𝓝 0) := by
  rw [IsNonCollapsingModulusSet]

/-- Subset monotonicity of `IsNonCollapsingModulusSet`. -/
theorem IsNonCollapsingModulusSet.mono {I : Set ℝ} {Γ₁ Γ₂ : Set (ℝ → ℝ)}
    (hΓ₂ : IsNonCollapsingModulusSet I Γ₂) (hsub : Γ₁ ⊆ Γ₂) :
    IsNonCollapsingModulusSet I Γ₁ :=
  ⟨fun f hf ↦ hΓ₂.1 f (hsub hf), fun f a hf ha hlim ↦ hΓ₂.2 f a (fun j ↦ hsub (hf j)) ha hlim⟩

/-- A sequence `γ : ℕ → ℝ → ℝ` is a **shored-up modulus sequence** on `I` if each `γ_j` is a
modulus of continuity on `I` and there exists a sequence `a_j ∈ I` of positive numbers tending to
`0` along which `γ_j(a_j)` is uniformly bounded below by some `δ > 0`. -/
def IsShoredUpModulusSeq (I : Set ℝ) (γ : ℕ → ℝ → ℝ) : Prop :=
  (∀ j, IsModulusOfContinuityOn I (γ j)) ∧
    ∃ a : ℕ → ℝ, (∀ j, a j ∈ I ∧ 0 < a j) ∧ Tendsto a Filter.atTop (𝓝 0) ∧
      ∃ δ > 0, ∀ j, δ ≤ γ j (a j)

/-- Definitional expansion of `IsShoredUpModulusSeq`. -/
theorem isShoredUpModulusSeq_def (I : Set ℝ) (γ : ℕ → ℝ → ℝ) :
    IsShoredUpModulusSeq I γ =
      ((∀ j, IsModulusOfContinuityOn I (γ j)) ∧
        ∃ a : ℕ → ℝ, (∀ j, a j ∈ I ∧ 0 < a j) ∧ Tendsto a Filter.atTop (𝓝 0) ∧
          ∃ δ > 0, ∀ j, δ ≤ γ j (a j)) := by
  rw [IsShoredUpModulusSeq]

@[grind =]
theorem isShoredUpModulusSeq_iff {I : Set ℝ} {γ : ℕ → ℝ → ℝ} :
    IsShoredUpModulusSeq I γ ↔
      (∀ j, IsModulusOfContinuityOn I (γ j)) ∧
        ∃ a : ℕ → ℝ, (∀ j, a j ∈ I ∧ 0 < a j) ∧ Tendsto a Filter.atTop (𝓝 0) ∧
          ∃ δ > 0, ∀ j, δ ≤ γ j (a j) := by
  rw [IsShoredUpModulusSeq]

/-- Equivalence of `IsShoredUpModulusSeq` with strict positivity of the infimum
`0 < ⨅ j, γ j (a j)` (well-posed since `0 ≤ γ j (a j)` ensures `BddBelow`). -/
theorem isShoredUpModulusSeq_iff_ciInf_pos {I : Set ℝ} {γ : ℕ → ℝ → ℝ} :
    IsShoredUpModulusSeq I γ ↔
      (∀ j, IsModulusOfContinuityOn I (γ j)) ∧
        ∃ a : ℕ → ℝ, (∀ j, a j ∈ I ∧ 0 < a j) ∧ Tendsto a Filter.atTop (𝓝 0) ∧
          0 < ⨅ j, γ j (a j) :=
  ⟨fun ⟨hmod, a, ha, ha0, _, hδ_pos, hδ⟩ ↦ ⟨hmod, a, ha, ha0, lt_of_lt_of_le hδ_pos (le_ciInf hδ)⟩,
    fun ⟨hmod, a, ha, ha0, hinf⟩ ↦
      have hbdd : BddBelow (Set.range fun j ↦ γ j (a j)) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact (hmod j).nonneg (ha j).1⟩
      ⟨hmod, a, ha, ha0, ⨅ j, γ j (a j), hinf, fun j ↦ ciInf_le hbdd j⟩⟩

/-! ### 2. Dini Geometric Summability, Slow-Decay `c₀` Divisors, and Shored-Up Families -/

private lemma summable_add_left {f : ℕ → ℝ} (hf : Summable f) (k : ℕ) :
    Summable (fun j : ℕ ↦ f (k + j)) :=
  ((summable_nat_add_iff k).mpr hf).congr fun j ↦ by rw [Nat.add_comm]

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun n : ℕ ↦ ∑' m, f (m + n)) Filter.atTop (𝓝 0) := by
  have hpart : Tendsto (fun n : ℕ ↦ (∑' j, f j) - ∑ j ∈ Finset.range n, f j)
      Filter.atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j, f j)).sub hf.hasSum.tendsto_sum_nat
  exact hpart.congr fun n ↦ by linarith [hf.sum_add_tsum_nat_add n]

private lemma tendsto_tsum_add_nat_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun k : ℕ ↦ ∑' j, f (k + j)) Filter.atTop (𝓝 0) :=
  (tendsto_tsum_nat_add_zero hf).congr fun _ ↦ tsum_congr fun j ↦ by rw [Nat.add_comm]

/-- If `ω` is nonnegative and monotone nondecreasing on `(0, τ₀]` and `t ↦ ω t / t` is Lebesgue
integrable on `(0, τ]` for some `τ ∈ (0, τ₀]`, then `k ↦ ω (ϑ ^ (k + 1))` is summable for every
`ϑ ∈ (0, 1)`. -/
theorem summable_geom_of_integrableOn_Ioc {ω : ℝ → ℝ} {τ₀ : ℝ}
    (hmono : MonotoneOn ω (Set.Ioc 0 τ₀)) (hnonneg : ∀ t ∈ Set.Ioc 0 τ₀, 0 ≤ ω t)
    (hint : ∃ τ ∈ Set.Ioc 0 τ₀,
      MeasureTheory.IntegrableOn (fun t ↦ ω t / t) (Set.Ioc 0 τ) MeasureTheory.volume)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ω (ϑ ^ (k + 1))) := by
  obtain ⟨τ, ⟨hτ_pos, hτ_le⟩, hτ_int⟩ := hint
  obtain ⟨hϑ0, hϑ1⟩ := hϑ
  have hpow0 : Tendsto (fun k : ℕ ↦ ϑ ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0.le hϑ1
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hpow0).2 τ hτ_pos)
  have hϑk₀_le : ϑ ^ k₀ ≤ τ := (hk₀ k₀ le_rfl).le
  set s : ℕ → Set ℝ := fun k ↦ Set.Ioc (ϑ ^ (k₀ + k + 1)) (ϑ ^ (k₀ + k))
  have hs_sub : ∀ k, s k ⊆ Set.Ioc 0 τ := fun k _ ht ↦
    ⟨lt_of_lt_of_le (pow_pos hϑ0 _) ht.1.le,
      ht.2.trans ((pow_le_pow_of_le_one hϑ0.le hϑ1.le (Nat.le_add_right k₀ k)).trans hϑk₀_le)⟩
  have hs_disj : ∀ n : ℕ, Set.PairwiseDisjoint (↑(Finset.range n)) s := by
    intro n i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro t ⟨hti, htj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact lt_irrefl _ (hti.1.trans_le (htj.2.trans
        (pow_le_pow_of_le_one hϑ0.le hϑ1.le (by omega))))
    · exact lt_irrefl _ (htj.1.trans_le (hti.2.trans
        (pow_le_pow_of_le_one hϑ0.le hϑ1.le (by omega))))
  have hpt_mem : ∀ k : ℕ, ϑ ^ (k₀ + k + 1) ∈ Set.Ioc 0 τ₀ := fun k ↦
    ⟨pow_pos hϑ0 _,
      ((pow_le_pow_of_le_one hϑ0.le hϑ1.le (by omega : k₀ ≤ k₀ + k + 1)).trans hϑk₀_le).trans hτ_le⟩
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ ω (ϑ ^ (k₀ + k + 1)) := fun k ↦ hnonneg _ (hpt_mem k)
  have hstep : ∀ k : ℕ, (1 - ϑ) * ω (ϑ ^ (k₀ + k + 1)) ≤ ∫ t in s k, ω t / t := fun k ↦ by
    have hle_end : ϑ ^ (k₀ + k + 1) ≤ ϑ ^ (k₀ + k) :=
      pow_le_pow_of_le_one hϑ0.le hϑ1.le (Nat.le_succ _)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ω (ϑ ^ (k₀ + k + 1)) / ϑ ^ (k₀ + k)) (s k) volume :=
      integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono_int :
        (∫ t in s k, ω (ϑ ^ (k₀ + k + 1)) / ϑ ^ (k₀ + k)) ≤ ∫ t in s k, ω t / t := by
      refine setIntegral_mono_ae_restrict hconst_int (hτ_int.mono_set (hs_sub k)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_mem₀ : t ∈ Set.Ioc 0 τ₀ := ⟨(hs_sub k ht).1, (hs_sub k ht).2.trans hτ_le⟩
      rw [div_le_div_iff₀ (pow_pos hϑ0 _) ht_mem₀.1]
      exact (mul_le_mul_of_nonneg_left ht.2 (hterm_nonneg k)).trans
        (mul_le_mul_of_nonneg_right (hmono (hpt_mem k) ht_mem₀ ht.1.le) (pow_pos hϑ0 _).le)
    have hconst_eval :
        (∫ _ in s k, ω (ϑ ^ (k₀ + k + 1)) / ϑ ^ (k₀ + k)) = (1 - ϑ) * ω (ϑ ^ (k₀ + k + 1)) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle_end), smul_eq_mul, pow_succ]
      have hne : ϑ ^ (k₀ + k) ≠ 0 := (pow_pos hϑ0 _).ne'
      field_simp [hne]
    linarith
  have hsum_tail : Summable (fun k : ℕ ↦ ω (ϑ ^ (k + k₀ + 1))) := by
    have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ1
    refine summable_of_sum_range_le (fun k ↦ by simpa [Nat.add_comm k k₀] using hterm_nonneg k)
      (c := (∫ t in Set.Ioc 0 τ, ω t / t) / (1 - ϑ)) fun n ↦ ?_
    rw [le_div_iff₀ h1ϑ, mul_comm, Finset.mul_sum]
    have hsum_le : (∑ k ∈ Finset.range n, (1 - ϑ) * ω (ϑ ^ (k + k₀ + 1))) ≤
        ∑ k ∈ Finset.range n, ∫ t in s k, ω t / t :=
      Finset.sum_le_sum fun k _ ↦ by simpa only [Nat.add_comm k k₀] using hstep k
    have hbiUnion : (∑ k ∈ Finset.range n, ∫ t in s k, ω t / t) =
        ∫ t in ⋃ k ∈ Finset.range n, s k, ω t / t :=
      (integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ioc)
        (hs_disj n) (fun k _ ↦ hτ_int.mono_set (hs_sub k))).symm
    have hmono_set :
        (∫ t in ⋃ k ∈ Finset.range n, s k, ω t / t) ≤ ∫ t in Set.Ioc 0 τ, ω t / t := by
      refine setIntegral_mono_set hτ_int ?_
        (Eventually.of_forall (Set.iUnion₂_subset fun k _ ↦ hs_sub k))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (hnonneg t ⟨ht.1, ht.2.trans hτ_le⟩) ht.1.le
    linarith
  exact (summable_nat_add_iff k₀).mp (by simpa only [Nat.add_assoc] using hsum_tail)

/-- Local Dini geometric summability: if `ω` is nonnegative and monotone on `(0, τ₀]` (`τ₀ > 0`)
and satisfies `SatisfiesDiniCondition ω`, then `k ↦ ω (ϑ ^ (k + 1))` is summable for every
`ϑ ∈ (0, 1)`. -/
theorem summable_geom_of_satisfiesDiniCondition {ω : ℝ → ℝ} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hmono : MonotoneOn ω (Set.Ioc 0 τ₀)) (hnonneg : ∀ t ∈ Set.Ioc 0 τ₀, 0 ≤ ω t)
    (hdini : SatisfiesDiniCondition ω) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ω (ϑ ^ (k + 1))) := by
  obtain ⟨τ₁, hτ₁, hint₁⟩ := hdini
  exact summable_geom_of_integrableOn_Ioc hmono hnonneg ⟨min τ₀ τ₁,
    ⟨lt_min hτ₀ hτ₁, min_le_left τ₀ τ₁⟩,
    hint₁.mono_set (Set.Ioc_subset_Ioc_right (min_le_right τ₀ τ₁))⟩ hϑ

/-- If `ω` is a modulus of continuity on `(0, ∞)` satisfying `SatisfiesDiniCondition ω`, then
`k ↦ ω (ϑ ^ (k + 1))` is summable for every `ϑ ∈ (0, 1)`. -/
theorem IsModulusOfContinuityOn.summable_geom_of_satisfiesDiniCondition {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn (Set.Ioi 0) ω) (hdini : SatisfiesDiniCondition ω)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ω (ϑ ^ (k + 1))) :=
  EllipticRegularity.summable_geom_of_satisfiesDiniCondition zero_lt_one
    (hω.monotoneOn.mono Set.Ioc_subset_Ioi_self) (fun t ht ↦ (hω.1 t ht.1).le) hdini hϑ

/-- Unshifted geometric-scale summability `∑_k ω (ϑ ^ k) < ∞` for a Dini modulus of continuity on
`(0, ∞)`. -/
theorem IsModulusOfContinuityOn.summable_pow_of_satisfiesDiniCondition {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuityOn (Set.Ioi 0) ω) (hdini : SatisfiesDiniCondition ω)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ω (ϑ ^ k)) :=
  (summable_nat_add_iff 1).mp (hω.summable_geom_of_satisfiesDiniCondition hdini hϑ)

/-- Geometric-scale summability `∑_k ω (ϑ ^ (k + 1)) < ∞` for `IsModulusOfContinuity ω` under
`SatisfiesDiniCondition ω`. -/
theorem IsModulusOfContinuity.summable_geom_of_satisfiesDiniCondition {ω : ℝ → ℝ}
    (hω : IsModulusOfContinuity ω) (hdini : SatisfiesDiniCondition ω)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ ω (ϑ ^ (k + 1))) :=
  hω.2.summable_geom_of_satisfiesDiniCondition hdini hϑ

private lemma sum_range_ite_le (f : ℕ → ℝ) (B : ℕ) :
    ∀ J : ℕ, (∑ j ∈ Finset.range J, if B ≤ j then f j else 0) =
      ∑ m ∈ Finset.range (J - B), f (m + B)
  | 0 => by simp
  | J + 1 => by
    rw [Finset.sum_range_succ, sum_range_ite_le f B J]
    by_cases hBJ : B ≤ J
    · rw [ite_eq_left hBJ, Nat.succ_sub hBJ, Finset.sum_range_succ, Nat.sub_add_cancel hBJ]
    · rw [ite_eq_right hBJ, Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]
      simp

private lemma sum_range_half_pow_add_two :
    ∀ J : ℕ, (∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 - (1 / 2 : ℝ) ^ (J + 1)
  | 0 => by simp
  | J + 1 => by rw [Finset.sum_range_succ, sum_range_half_pow_add_two J]; ring

/-- Slow-decay `c₀` divisor lemma (`\ell^1 / c_0` factorization with two-sided norm control):
for every `ε > 0`, `δ > 0`, and summable sequence `a : ℕ → ℝ`, there exists a strictly positive
sequence `c : ℕ → ℝ` tending to `0` at infinity such that `j ↦ a j / c j` is summable,
`max_j |c j| = |c 0| = 1 / ε`, and
`ε * (1 - δ / 2) * ∑' j, |a j| ≤ ∑' j, |a j / c j| ≤ ε * (1 + δ) * ∑' j, |a j|`. -/
theorem exists_c0_div_summable_norm_bounds {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {a : ℕ → ℝ} (ha : Summable a) :
    ∃ c : ℕ → ℝ,
      (∀ j, 0 < c j) ∧
      Tendsto c Filter.atTop (𝓝 0) ∧
      Summable (fun j ↦ a j / c j) ∧
      ((∀ j, |c j| ≤ 1 / ε) ∧ c 0 = 1 / ε) ∧
      ε * (1 - δ / 2) * (∑' j, |a j|) ≤ ∑' j, |a j / c j| ∧
      ∑' j, |a j / c j| ≤ ε * (1 + δ) * (∑' j, |a j|) := by
  have ha_abs : Summable (fun j ↦ |a j|) := ha.abs
  set S : ℝ := ∑' j, |a j|
  rcases (tsum_nonneg fun j ↦ abs_nonneg (a j) : 0 ≤ S).eq_or_lt with hS0 | hS_pos
  · have ha_zero : ∀ j, a j = 0 := fun j ↦ abs_eq_zero.mp
      (le_antisymm (hS0 ▸ ha_abs.le_tsum j fun k _ ↦ abs_nonneg (a k)) (abs_nonneg _))
    refine ⟨fun j ↦ 1 / (ε * ((j : ℝ) + 1)), fun j ↦ by positivity, ?_, ?_, ⟨?_, by simp⟩,
      by simp [S, ha_zero], by simp [S, ha_zero]⟩
    · have hlin : Tendsto (fun j : ℕ ↦ ε * ((j : ℝ) + 1)) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hε
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlin
    · simp only [ha_zero, zero_div]; exact summable_zero
    · intro j
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le hε (by nlinarith)
  · have htail_tendsto := tendsto_tsum_nat_add_zero ha_abs
    have hM_exists : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
        (∑' m, |a (m + n)|) ≤ δ * S * (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((tendsto_order.mp htail_tendsto).2 (δ * S * (1 / 2 : ℝ) ^ (k + 2)) (by positivity))
      exact ⟨M, fun n hn ↦ (hM n hn).le⟩
    choose M hM using hM_exists
    let N : ℕ → ℕ := Nat.rec 0 fun k prev ↦ max (prev + 1) (M k)
    have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
    have hN_id : ∀ k, k ≤ N k := hN_strict.id_le
    have hN_tail : ∀ k, (∑' m, |a (m + N (k + 1))|) ≤ δ * S * (1 / 2 : ℝ) ^ (k + 2) :=
      fun k ↦ hM k (N (k + 1)) (le_max_right _ _)
    let cnt : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range j, if N (k + 1) ≤ j then (1 : ℝ) else 0
    let w : ℕ → ℝ := fun j ↦ ε * (1 + cnt j)
    let c : ℕ → ℝ := fun j ↦ 1 / w j
    have hw_ge : ∀ j, ε ≤ w j := fun j ↦ by
      have h0 : 0 ≤ cnt j := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      nlinarith
    have hc_pos : ∀ j, 0 < c j := fun j ↦ one_div_pos.mpr (hε.trans_le (hw_ge j))
    have hw_tendsto : Tendsto w Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨K, hK⟩ := exists_nat_gt (B / ε)
      refine Filter.eventually_atTop.mpr ⟨N K, fun j hj ↦ ?_⟩
      have hK_le : (K : ℝ) ≤ cnt j := by
        calc (K : ℝ)
          _ = ∑ k ∈ Finset.range K, if N (k + 1) ≤ j then (1 : ℝ) else 0 := by
              trans (∑ _k ∈ Finset.range K, (1 : ℝ))
              · simp
              · exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left
                  ((hN_strict.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hj)).symm
          _ ≤ cnt j := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono ((hN_id K).trans hj)) fun _ _ _ ↦ by split_ifs <;> norm_num
      have hB_lt : B < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      have hε_cnt : ε * (K : ℝ) ≤ w j := by dsimp only [w]; nlinarith
      linarith
    have h_eq : ∀ j, |a j / c j| = |a j| * w j := fun j ↦ by
      rw [abs_div, abs_of_pos (hc_pos j)]; dsimp only [c]; rw [one_div, div_inv_eq_mul]
    have hpart_bound : ∀ J : ℕ, (∑ j ∈ Finset.range J, |a j / c j|) ≤ ε * (1 + δ) * S := fun J ↦ by
      simp_rw [h_eq]
      have hexpand : ∀ j ∈ Finset.range J, |a j| * w j = ε * |a j| +
          ε * ∑ k ∈ Finset.range J, if N (k + 1) ≤ j then |a j| else 0 := fun j hj ↦ by
        have hcnt_ext : cnt j = ∑ k ∈ Finset.range J, if N (k + 1) ≤ j then (1 : ℝ) else 0 :=
          Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hj).le) fun k _ hk_not ↦
            ite_eq_right (not_le_of_gt (lt_of_lt_of_le
              (Nat.lt_succ_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hk_not)))
              (hN_id (k + 1))))
        have hsum_mul : (∑ k ∈ Finset.range J, if N (k + 1) ≤ j then (1 : ℝ) else 0) * |a j| =
            ∑ k ∈ Finset.range J, if N (k + 1) ≤ j then |a j| else 0 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        dsimp only [w]
        rw [hcnt_ext]
        calc |a j| * (ε * (1 + ∑ k ∈ Finset.range J, if N (k + 1) ≤ j then 1 else 0))
          _ = ε * |a j| +
                ε * ((∑ k ∈ Finset.range J, if N (k + 1) ≤ j then (1 : ℝ) else 0) * |a j|) := by
              ring
          _ = ε * |a j| + ε * ∑ k ∈ Finset.range J, if N (k + 1) ≤ j then |a j| else 0 := by
              rw [hsum_mul]
      rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_comm]
      have hfirst : ∑ j ∈ Finset.range J, |a j| ≤ S :=
        ha_abs.sum_le_tsum (Finset.range J) fun j _ ↦ abs_nonneg (a j)
      have hsecond :
          (∑ x ∈ Finset.range J, ∑ y ∈ Finset.range J, if N (x + 1) ≤ y then |a y| else 0) ≤
            δ * S * (1 / 2 : ℝ) := by
        calc (∑ k ∈ Finset.range J, ∑ j ∈ Finset.range J, if N (k + 1) ≤ j then |a j| else 0)
          _ = ∑ k ∈ Finset.range J, ∑ m ∈ Finset.range (J - N (k + 1)), |a (m + N (k + 1))| :=
              Finset.sum_congr rfl fun k _ ↦ sum_range_ite_le (fun j ↦ |a j|) (N (k + 1)) J
          _ ≤ ∑ k ∈ Finset.range J, (∑' m, |a (m + N (k + 1))|) := Finset.sum_le_sum fun k _ ↦
              ((summable_nat_add_iff (N (k + 1))).mpr ha_abs).sum_le_tsum _ fun _ _ ↦ abs_nonneg _
          _ ≤ ∑ k ∈ Finset.range J, δ * S * (1 / 2 : ℝ) ^ (k + 2) :=
              Finset.sum_le_sum fun k _ ↦ hN_tail k
          _ = δ * S * (1 / 2 - (1 / 2 : ℝ) ^ (J + 1)) := by
              rw [← Finset.mul_sum, sum_range_half_pow_add_two]
          _ ≤ δ * S * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hfirst hε.le, mul_le_mul_of_nonneg_left hsecond hε.le,
        (by positivity : 0 ≤ ε * δ * S)]
    have hsum_abs : Summable (fun j ↦ |a j / c j|) :=
      summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hpart_bound
    refine ⟨c, hc_pos, ?_, Summable.of_norm hsum_abs, ⟨?_, by simp [c, w, cnt]⟩, ?_,
      hsum_abs.tsum_le_of_sum_range_le hpart_bound⟩
    · simpa only [c, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hw_tendsto
    · intro j; rw [abs_of_pos (hc_pos j)]; exact one_div_le_one_div_of_le hε (hw_ge j)
    · have hpoint : ∀ j, ε * |a j| ≤ |a j / c j| := fun j ↦ by
        rw [h_eq j, mul_comm]; exact mul_le_mul_of_nonneg_left (hw_ge j) (abs_nonneg _)
      have htsum_ge : ε * S ≤ ∑' j, |a j / c j| :=
        tsum_mul_left (a := ε) (f := fun j ↦ |a j|) ▸
          (ha_abs.mul_left ε).tsum_le_tsum hpoint hsum_abs
      linarith [(by positivity : 0 ≤ ε * (δ / 2) * S)]

/-- Every shored-up sequence of moduli of continuity on a set `I` closed downward among positive
reals (`x ∈ I`, `0 < y ≤ x ⟹ y ∈ I`) generates a non-collapsing modulus set `Set.range γ`. -/
theorem isNonCollapsingModulusSet_of_isShoredUpModulusSeq {I : Set ℝ} {γ : ℕ → ℝ → ℝ}
    (hI : ∀ x ∈ I, ∀ y > 0, y ≤ x → y ∈ I) (hγ : IsShoredUpModulusSeq I γ) :
    IsNonCollapsingModulusSet I (Set.range γ) := by
  obtain ⟨hmod, a, ha, ha0, δ, hδ_pos, hδ⟩ := hγ
  have hI_pos : ∀ x ∈ I, 0 < x := fun x hx ↦ by
    by_contra hx_nonpos
    push Not at hx_nonpos
    have hle_a : ∀ j, (γ 0) x ≤ (γ 0) (a j) :=
      fun j ↦ (hmod 0).monotoneOn hx (ha j).1 (hx_nonpos.trans (ha j).2.le)
    have hlim0 : Tendsto (fun j ↦ (γ 0) (a j)) Filter.atTop (𝓝 0) :=
      (hmod 0).tendsto_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ha0 (Eventually.of_forall fun j ↦ (ha j).2))
    exact not_lt_of_ge (ge_of_tendsto' hlim0 hle_a) ((hmod 0).pos hx)
  refine ⟨by rintro _ ⟨j, rfl⟩; exact hmod j, fun f b hf hb hfb ↦ ?_⟩
  choose idx hidx using hf
  have hb_pos : ∀ n, 0 < b n := fun n ↦ hI_pos (b n) (hb n)
  rw [tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans (hb_pos n), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ha0).2 ε hε)
  set r : ℝ := min (b 0) (ε / 2)
  have hr_mem : r ∈ I := hI (b 0) (hb 0) r (lt_min (hb_pos 0) (half_pos hε)) (min_le_left _ _)
  have hr_lt_ε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hne : (Finset.range (K + 1)).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)
  set η : ℝ := (Finset.range (K + 1)).inf' hne fun m ↦ γ m r
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun m _ ↦ (hmod m).pos hr_mem
  filter_upwards [(tendsto_order.mp hfb).2 (min δ η) (lt_min hδ_pos hη_pos)] with n hn_lt
  rw [← hidx n] at hn_lt
  by_contra hbn_ge
  push Not at hbn_ge
  by_cases hidx_ge : K ≤ idx n
  · exact not_lt_of_ge ((hδ (idx n)).trans ((hmod (idx n)).monotoneOn (ha (idx n)).1 (hb n)
      ((hK (idx n) hidx_ge).trans_le hbn_ge).le)) (hn_lt.trans_le (min_le_left _ _))
  · have hη_le : η ≤ γ (idx n) r := Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    exact not_lt_of_ge (hη_le.trans ((hmod (idx n)).monotoneOn hr_mem (hb n)
      (hr_lt_ε.trans_le hbn_ge).le)) (hn_lt.trans_le (min_le_right _ _))

/-- On `(0, ∞)`, every shored-up sequence of moduli of continuity generates a non-collapsing
modulus set. -/
theorem IsShoredUpModulusSeq.isNonCollapsingModulusSet_Ioi {γ : ℕ → ℝ → ℝ}
    (hγ : IsShoredUpModulusSeq (Set.Ioi 0) γ) :
    IsNonCollapsingModulusSet (Set.Ioi 0) (Set.range γ) :=
  isNonCollapsingModulusSet_of_isShoredUpModulusSeq (fun _ _ _ hy _ ↦ hy) hγ

/-- On `(0, T]`, every shored-up sequence of moduli of continuity generates a non-collapsing
modulus set. -/
theorem IsShoredUpModulusSeq.isNonCollapsingModulusSet_Ioc {T : ℝ} {γ : ℕ → ℝ → ℝ}
    (hγ : IsShoredUpModulusSeq (Set.Ioc 0 T) γ) :
    IsNonCollapsingModulusSet (Set.Ioc 0 T) (Set.range γ) :=
  isNonCollapsingModulusSet_of_isShoredUpModulusSeq
    (fun _ hx _ hy hyx ↦ ⟨hy, hyx.trans hx.2⟩) hγ

/-! ### 3. Caffarelli's Summable-Rate Affine Hyperplane Approximation Theorem -/

/-- Explicit gradient modulus of continuity depending solely on `(r, μ, R, M)` in Caffarelli's
summable-rate affine hyperplane approximation theorem. -/
def caffarelliGradModulus (r : ℝ) (μ : ℕ → ℝ) (R M t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let m := sInf {m : ℕ | R / 8 * r ^ m ≤ t}
    (if m = 0 then 2 * M + 18 * M * ∑' j : ℕ, μ j
      else 18 * M * ∑' j : ℕ, μ (m - 1 + j)) + min t 1

/-- Definitional expansion of `caffarelliGradModulus`. -/
theorem caffarelliGradModulus_def (r : ℝ) (μ : ℕ → ℝ) (R M t : ℝ) :
    caffarelliGradModulus r μ R M t =
      if t ≤ 0 then 0
      else
        let m := sInf {m : ℕ | R / 8 * r ^ m ≤ t}
        (if m = 0 then 2 * M + 18 * M * ∑' j : ℕ, μ j
          else 18 * M * ∑' j : ℕ, μ (m - 1 + j)) + min t 1 := by
  rw [caffarelliGradModulus]

@[simp]
theorem caffarelliGradModulus_zero (r : ℝ) (μ : ℕ → ℝ) (R M : ℝ) :
    caffarelliGradModulus r μ R M 0 = 0 := by simp [caffarelliGradModulus_def]

/-- `caffarelliGradModulus` vanishes on `(-∞, 0]`. -/
theorem caffarelliGradModulus_of_nonpos (r : ℝ) (μ : ℕ → ℝ) (R M : ℝ) {t : ℝ} (ht : t ≤ 0) :
    caffarelliGradModulus r μ R M t = 0 := by simp [caffarelliGradModulus_def, ht]

private def caffarelliTailStep (μ : ℕ → ℝ) (M : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 2 * M + 18 * M * ∑' j : ℕ, μ j else 18 * M * ∑' j : ℕ, μ (m - 1 + j)

private lemma caffarelliTailStep_nonneg {μ : ℕ → ℝ} {M : ℝ}
    (hμ_nonneg : ∀ k, 0 ≤ μ k) (hM : 0 ≤ M) (m : ℕ) : 0 ≤ caffarelliTailStep μ M m := by
  dsimp only [caffarelliTailStep]
  split_ifs
  · have hts : 0 ≤ ∑' j : ℕ, μ j := tsum_nonneg hμ_nonneg; positivity
  · have hts : 0 ≤ ∑' j : ℕ, μ (m - 1 + j) := tsum_nonneg fun j ↦ hμ_nonneg (m - 1 + j); positivity

private lemma antitone_caffarelliTailStep {μ : ℕ → ℝ} {M : ℝ}
    (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ) (hM : 0 ≤ M) :
    Antitone (caffarelliTailStep μ M) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero => simp only [caffarelliTailStep, ite_true, Nat.reduceEqDiff, ite_false, Nat.sub_self,
      Nat.zero_add]; linarith
  | succ k =>
    simp only [caffarelliTailStep, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hsplit : (∑' j : ℕ, μ (k + j)) = μ k + ∑' j : ℕ, μ (k + 1 + j) := by
      rw [(summable_add_left hμ_sum k).tsum_eq_zero_add, Nat.add_zero]
      exact congrArg (μ k + ·) (tsum_congr fun j ↦ by ring_nf)
    have hμk : 0 ≤ μ k := hμ_nonneg k
    nlinarith

private lemma nonempty_scale_set {r R t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 < t) :
    {m : ℕ | R / 8 * r ^ m ≤ t}.Nonempty := by
  have hlim : Tendsto (fun m : ℕ ↦ R / 8 * r ^ m) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (R / 8)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 t ht)
  exact ⟨m, (hm m le_rfl).le⟩

/-- `caffarelliGradModulus r μ R M` is a genuine modulus of continuity whenever `0 < r < 1`,
`μ ≥ 0` is summable, `0 < R`, and `0 ≤ M`. -/
theorem isModulusOfContinuity_caffarelliGradModulus {r R M : ℝ} {μ : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    (hR : 0 < R) (hM : 0 ≤ M) :
    IsModulusOfContinuity (caffarelliGradModulus r μ R M) := by
  have heq_pos : ∀ {t : ℝ}, 0 < t → caffarelliGradModulus r μ R M t =
      caffarelliTailStep μ M (sInf {m : ℕ | R / 8 * r ^ m ≤ t}) + min t 1 := fun ht ↦ by
    rw [caffarelliGradModulus_def, ite_eq_right (not_le_of_gt ht), caffarelliTailStep]
  have hant : Antitone (caffarelliTailStep μ M) :=
    antitone_caffarelliTailStep hμ_nonneg hμ_sum hM
  refine ⟨caffarelliGradModulus_zero r μ R M, fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_, ?_⟩
  · rw [heq_pos ht]
    exact add_pos_of_nonneg_of_pos (caffarelliTailStep_nonneg hμ_nonneg hM _)
      (lt_min ht zero_lt_one)
  · rw [heq_pos ht₁, heq_pos ht₂]
    exact add_le_add (hant (csInf_le_csInf (OrderBot.bddBelow _)
      (nonempty_scale_set hr0 hr1 ht₁) fun _ hm ↦ hm.trans ht₁₂)) (min_le_min_right 1 ht₁₂)
  · rw [tendsto_order]
    refine ⟨fun c hc ↦ ?_, fun ε hε ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [heq_pos ht]
      exact hc.trans (add_pos_of_nonneg_of_pos (caffarelliTailStep_nonneg hμ_nonneg hM _)
        (lt_min ht zero_lt_one))
    · have h18 : Tendsto (fun k : ℕ ↦ 18 * M * ∑' j : ℕ, μ (k + j)) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_tsum_add_nat_zero hμ_sum).const_mul (18 * M)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h18).2 (ε / 2) (half_pos hε))
      have hδ : 0 < min (R / 8 * r ^ K) (ε / 2) :=
        lt_min (mul_pos (by positivity) (pow_pos hr0 K)) (half_pos hε)
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      rw [heq_pos ht.1]
      have hm_mem : sInf {m : ℕ | R / 8 * r ^ m ≤ t} ∈ {m : ℕ | R / 8 * r ^ m ≤ t} :=
        Nat.sInf_mem (nonempty_scale_set hr0 hr1 ht.1)
      have hm_gt : K + 1 ≤ sInf {m : ℕ | R / 8 * r ^ m ≤ t} := by
        by_contra hlt; push Not at hlt
        have hpow_le : R / 8 * r ^ K ≤ R / 8 * r ^ sInf {m : ℕ | R / 8 * r ^ m ≤ t} :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_of_lt_succ hlt))
            (by positivity)
        exact not_lt_of_ge (hpow_le.trans hm_mem) (ht.2.trans_le (min_le_left _ _))
      have hstep_lt : caffarelliTailStep μ M (sInf {m : ℕ | R / 8 * r ^ m ≤ t}) < ε / 2 := by
        refine (hant hm_gt).trans_lt ?_
        simpa only [caffarelliTailStep, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using
          hK K le_rfl
      have hmin_lt : min t 1 < ε / 2 :=
        (min_le_left t 1).trans_lt (ht.2.trans_le (min_le_right _ _))
      linarith

private lemma telescoping_tendsto_and_tail_norm
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {B : ℕ → E} {μ : ℕ → ℝ} {M : ℝ} (hμ_sum : Summable μ) (hB0 : ‖B 0‖ ≤ M)
    (hB_diff : ∀ k, ‖B (k + 1) - B k‖ ≤ M * μ k) :
    ∃ B_lim : E, Tendsto B Filter.atTop (𝓝 B_lim) ∧
      ‖B_lim‖ ≤ M * (1 + ∑' j, μ j) ∧
      ∀ k : ℕ, ‖B_lim - B k‖ ≤ M * ∑' j : ℕ, μ (k + j) := by
  have hB_inc_sum : Summable (fun j : ℕ ↦ B (j + 1) - B j) :=
    Summable.of_norm_bounded (hμ_sum.mul_left M) hB_diff
  set B_lim : E := B 0 + ∑' j : ℕ, (B (j + 1) - B j)
  have hB_tele : ∀ k : ℕ, B 0 + (∑ j ∈ Finset.range k, (B (j + 1) - B j)) = B k := fun k ↦ by
    rw [Finset.sum_range_sub, add_sub_cancel]
  have hB_tail : ∀ k : ℕ, ‖B_lim - B k‖ ≤ M * ∑' j : ℕ, μ (k + j) := fun k ↦ by
    have hsplit := hB_inc_sum.sum_add_tsum_nat_add k
    have hdiff_eq : B_lim - B k = ∑' j : ℕ, (B (j + k + 1) - B (j + k)) := by
      rw [← hB_tele k]; dsimp only [B_lim]; rw [← hsplit, add_sub_add_left_eq_sub,
        add_sub_cancel_left]
    have hμ_shift : Summable (fun j : ℕ ↦ M * μ (j + k)) :=
      ((summable_nat_add_iff k).mpr hμ_sum).mul_left M
    have hnorm_shift : Summable (fun j : ℕ ↦ ‖B (j + k + 1) - B (j + k)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hB_diff (j + k)) hμ_shift
    rw [hdiff_eq]
    calc ‖∑' j : ℕ, (B (j + k + 1) - B (j + k))‖
      _ ≤ ∑' j : ℕ, ‖B (j + k + 1) - B (j + k)‖ := norm_tsum_le_tsum_norm hnorm_shift
      _ ≤ ∑' j : ℕ, M * μ (j + k) := hnorm_shift.tsum_le_tsum (fun j ↦ hB_diff (j + k)) hμ_shift
      _ = M * ∑' j : ℕ, μ (k + j) := by
          rw [tsum_mul_left]; exact congrArg (M * ·) (tsum_congr fun j ↦ by rw [Nat.add_comm])
  have hB_lim_norm : ‖B_lim‖ ≤ M * (1 + ∑' j, μ j) := by
    have h0 := hB_tail 0
    simp only [Nat.zero_add] at h0
    calc ‖B_lim‖ = ‖B 0 + (B_lim - B 0)‖ := by abel_nf
      _ ≤ ‖B 0‖ + ‖B_lim - B 0‖ := norm_add_le _ _
      _ ≤ M + M * ∑' j, μ j := add_le_add hB0 h0
      _ = M * (1 + ∑' j, μ j) := by ring
  exact ⟨B_lim, (hB_inc_sum.hasSum.tendsto_sum_nat.const_add (B 0)).congr hB_tele,
    hB_lim_norm, hB_tail⟩

/-- Pointwise summable-rate affine approximation lemma on a real Hilbert space: if `u` admits
geometric-scale affine approximations `x ↦ A k + ⟪B k, x - z⟫_ℝ` on `B(z, R / 4 * r ^ k)` with
summable slope increments `‖B (k + 1) - B k‖ ≤ M * μ k`, then `A k → u z`, `B k → ∇ u z`,
`HasGradientAt u (∇ u z) z`, `‖∇ u z‖ ≤ M * (1 + ∑' j, μ j)`, and `u` satisfies the quantitative
first-order Taylor bound on every ball `B(z, R / 4 * r ^ k)`. -/
theorem hasGradientAt_of_summable_affine_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : E → ℝ} {z : E} {r R M : ℝ} {μ : ℕ → ℝ} {A : ℕ → ℝ} {B : ℕ → E}
    (hr0 : 0 < r) (hr1 : r < 1) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    (hR : 0 < R) (hM : 0 ≤ M) (hB0 : ‖B 0‖ ≤ M)
    (hB_diff : ∀ k, ‖B (k + 1) - B k‖ ≤ M * μ k)
    (happrox : ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
      |u x - (A k + ⟪B k, x - z⟫_ℝ)| ≤ M * μ k * (R / 4 * r ^ k)) :
    Tendsto A Filter.atTop (𝓝 (u z)) ∧
    Tendsto B Filter.atTop (𝓝 (∇ u z)) ∧
    HasGradientAt u (∇ u z) z ∧
    ‖∇ u z‖ ≤ M * (1 + ∑' j, μ j) ∧
    ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
      |u x - u z - ⟪∇ u z, x - z⟫_ℝ| ≤ M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k) := by
  obtain ⟨B_lim, hB_tendsto, hB_lim_norm, hB_tail⟩ :=
    telescoping_tendsto_and_tail_norm hμ_sum hB0 hB_diff
  have hA_err : ∀ k : ℕ, |u z - A k| ≤ M * μ k * (R / 4 * r ^ k) := fun k ↦ by
    simpa using happrox k z (Metric.mem_ball_self (mul_pos (by positivity) (pow_pos hr0 k)))
  have hA_tendsto : Tendsto A Filter.atTop (𝓝 (u z)) := by
    have hrhs0 : Tendsto (fun k : ℕ ↦ M * μ k * (R / 4 * r ^ k)) Filter.atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ M * μ k) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using hμ_sum.tendsto_atTop_zero.const_mul M
      have h2 : Tendsto (fun k : ℕ ↦ R / 4 * r ^ k) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (R / 4)
      simpa only [mul_zero] using h1.mul h2
    rw [Metric.tendsto_atTop] at hrhs0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hrhs0 ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlt := hK k hk
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by have := hμ_nonneg k; positivity)] at hlt
    exact (hA_err k).trans_lt hlt
  have htaylor : ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
      |u x - u z - ⟪B_lim, x - z⟫_ℝ| ≤ M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k) := by
    intro k x hx
    have hx_norm : ‖x - z‖ ≤ R / 4 * r ^ k := dist_eq_norm x z ▸ (Metric.mem_ball.mp hx).le
    have hid : u x - u z - ⟪B_lim, x - z⟫_ℝ =
        (u x - (A k + ⟪B k, x - z⟫_ℝ)) - (u z - A k) - ⟪B_lim - B k, x - z⟫_ℝ := by
      rw [inner_sub_left]; ring
    rw [hid]
    have hcs : |⟪B_lim - B k, x - z⟫_ℝ| ≤ (M * ∑' j, μ (k + j)) * (R / 4 * r ^ k) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB_tail k) hx_norm (norm_nonneg _)
        (mul_nonneg hM (tsum_nonneg fun j ↦ hμ_nonneg (k + j))))
    linarith [abs_sub ((u x - (A k + ⟪B k, x - z⟫_ℝ)) - (u z - A k)) ⟪B_lim - B k, x - z⟫_ℝ,
      abs_sub (u x - (A k + ⟪B k, x - z⟫_ℝ)) (u z - A k), happrox k x hx, hA_err k]
  have hgrad : HasGradientAt u B_lim z := by
    rw [hasGradientAt_iff_tendsto, Metric.tendsto_nhds]
    have hT0 : Tendsto (fun k : ℕ ↦ M / r * (2 * μ k + ∑' j, μ (k + j))) Filter.atTop (𝓝 0) := by
      have hsum2 : Tendsto (fun k : ℕ ↦ 2 * μ k + ∑' j, μ (k + j)) Filter.atTop (𝓝 0) := by
        simpa using (hμ_sum.tendsto_atTop_zero.const_mul 2).add (tendsto_tsum_add_nat_zero hμ_sum)
      simpa only [mul_zero] using hsum2.const_mul (M / r)
    intro ε hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hT0).2 ε hε)
    have hradK : 0 < R / 4 * r ^ K := mul_pos (by positivity) (pow_pos hr0 K)
    filter_upwards [Metric.ball_mem_nhds z hradK] with x hx
    rw [Real.dist_0_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (abs_nonneg _))]
    by_cases hxz : x = z
    · simp [hxz, hε]
    · have hne_set : {m : ℕ | R / 4 * r ^ (K + m) ≤ ‖x - z‖}.Nonempty := by
        have hp : Tendsto (fun m : ℕ ↦ R / 4 * r ^ K * r ^ m) Filter.atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (R / 4 * r ^ K)
        have hlim : Tendsto (fun m : ℕ ↦ R / 4 * r ^ (K + m)) Filter.atTop (𝓝 0) :=
          hp.congr fun m ↦ by rw [pow_add, mul_assoc]
        obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
          ((tendsto_order.mp hlim).2 _ (norm_sub_pos_iff.mpr hxz))
        exact ⟨m, (hm m le_rfl).le⟩
      set m₀ := sInf {m : ℕ | R / 4 * r ^ (K + m) ≤ ‖x - z‖}
      have hm₀_mem : R / 4 * r ^ (K + m₀) ≤ ‖x - z‖ := Nat.sInf_mem hne_set
      have hm₀_ne : m₀ ≠ 0 := fun hm0 ↦ not_lt_of_ge (by simpa [hm0] using hm₀_mem)
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hx)
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
      set k := K + m'
      have hx_ball_k : x ∈ Metric.ball z (R / 4 * r ^ k) := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_not_ge (notMem_of_lt_csInf' (by omega : m' < m₀))
      have hrad_k1 : 0 < R / 4 * r ^ (k + 1) := mul_pos (by positivity) (pow_pos hr0 (k + 1))
      have hinv_le : ‖x - z‖⁻¹ ≤ (R / 4 * r ^ (k + 1))⁻¹ :=
        inv_anti₀ hrad_k1 (by simpa only [k, hm', Nat.add_assoc] using hm₀_mem)
      calc ‖x - z‖⁻¹ * |u x - u z - ⟪B_lim, x - z⟫_ℝ|
        _ ≤ (R / 4 * r ^ (k + 1))⁻¹ * (M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k)) :=
            mul_le_mul hinv_le (htaylor k x hx_ball_k) (abs_nonneg _) (inv_nonneg.mpr hrad_k1.le)
        _ = M / r * (2 * μ k + ∑' j, μ (k + j)) := by
            rw [pow_succ]; have hrk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
            field_simp [hR.ne', hr0.ne', hrk]
        _ < ε := hK k (Nat.le_add_right K m')
  rw [hgrad.gradient]
  exact ⟨hA_tendsto, hB_tendsto, hgrad, hB_lim_norm, htaylor⟩

private lemma norm_gradient_sub_le_of_taylor_scale
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : E → ℝ} {x y : E} {s E_err : ℝ} (hs : 0 < s) (hE : 0 ≤ E_err) (hxy : ‖x - y‖ < s)
    (hx_tay : ∀ w ∈ Metric.ball x (2 * s), |u w - u x - ⟪∇ u x, w - x⟫_ℝ| ≤ E_err)
    (hy_tay : ∀ w ∈ Metric.ball y (2 * s), |u w - u y - ⟪∇ u y, w - y⟫_ℝ| ≤ E_err) :
    ‖∇ u x - ∇ u y‖ ≤ 3 * E_err / s := by
  set v : E := ∇ u x - ∇ u y
  by_cases hv : v = 0
  · rw [hv, norm_zero]; positivity
  · set e : E := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    set w : E := x + s • e
    have hwx : w - x = s • e := add_sub_cancel_left x (s • e)
    have hwx_norm : ‖w - x‖ = s := by
      rw [hwx, norm_smul, Real.norm_of_nonneg hs.le, he_norm, mul_one]
    have hw_in_x : w ∈ Metric.ball x (2 * s) := by
      rw [Metric.mem_ball, dist_eq_norm, hwx_norm]; linarith
    have hw_in_y : w ∈ Metric.ball y (2 * s) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsplit : w - y = (w - x) + (x - y) := by abel
      linarith [hsplit ▸ norm_add_le (w - x) (x - y), hwx_norm]
    have hx_in_y : x ∈ Metric.ball y (2 * s) := by rw [Metric.mem_ball, dist_eq_norm]; linarith
    have hid : ⟪v, w - x⟫_ℝ = (u w - u y - ⟪∇ u y, w - y⟫_ℝ) -
        (u w - u x - ⟪∇ u x, w - x⟫_ℝ) - (u x - u y - ⟪∇ u y, x - y⟫_ℝ) := by
      have hwxy : (w - y) - (x - y) = w - x := by abel
      have hin : ⟪∇ u y, w - y⟫_ℝ - ⟪∇ u y, x - y⟫_ℝ = ⟪∇ u y, w - x⟫_ℝ := by
        rw [← inner_sub_right, hwxy]
      dsimp only [v]; rw [inner_sub_left]; linarith
    have hinner_eq : ⟪v, w - x⟫_ℝ = s * ‖v‖ := by
      rw [hwx, inner_smul_right]; dsimp only [e]; rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv_pos.ne']
    have habs_le : |⟪v, w - x⟫_ℝ| ≤ 3 * E_err := by
      rw [hid]
      linarith [hy_tay w hw_in_y, hx_tay w hw_in_x, hy_tay x hx_in_y,
        abs_sub ((u w - u y - ⟪∇ u y, w - y⟫_ℝ) - (u w - u x - ⟪∇ u x, w - x⟫_ℝ))
          (u x - u y - ⟪∇ u y, x - y⟫_ℝ),
        abs_sub (u w - u y - ⟪∇ u y, w - y⟫_ℝ) (u w - u x - ⟪∇ u x, w - x⟫_ℝ)]
    rw [le_div_iff₀ hs, mul_comm]
    exact (abs_of_nonneg (by positivity : 0 ≤ s * ‖v‖)).symm.trans_le (hinner_eq ▸ habs_le)

/-- Caffarelli's summable-rate affine hyperplane approximation theorem on a real Hilbert space:
if at every point `z ∈ B(x₀, 3/4 * R)` the function `u` admits geometric-scale affine
approximations `x ↦ A k + ⟪B k, x - z⟫_ℝ` on `B(z, R / 4 * r ^ k)` with `‖B 0‖ ≤ M` and summable
slope increments `‖B (k + 1) - B k‖ ≤ M * μ k`, then:
1. at every `z ∈ B(x₀, 3/4 * R)`, `HasGradientAt u (∇ u z) z`, every witnessing slope sequence
   `B` converges to `∇ u z`, and `u` satisfies the quantitative Taylor bound on
   `B(z, R / 4 * r ^ k)`;
2. `u` is `C¹` on `B(x₀, 3/4 * R)` (`ContDiffOn ℝ 1 u (Metric.ball x₀ (3 / 4 * R))`);
3. `caffarelliGradModulus r μ R M` is a genuine modulus of continuity depending only on
   `(r, μ, R, M)` that bounds `‖∇ u x - ∇ u y‖` for all `x, y ∈ B(x₀, R / 2)`. -/
theorem contDiffOn_one_and_gradient_modulus_of_summable_affine_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : E → ℝ} {x₀ : E} {r R M : ℝ} {μ : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    (hR : 0 < R) (hM : 0 ≤ M)
    (happrox : ∀ z ∈ Metric.ball x₀ (3 / 4 * R), ∃ (A : ℕ → ℝ) (B : ℕ → E),
      ‖B 0‖ ≤ M ∧ (∀ k, ‖B (k + 1) - B k‖ ≤ M * μ k) ∧
      ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
        |u x - (A k + ⟪B k, x - z⟫_ℝ)| ≤ M * μ k * (R / 4 * r ^ k)) :
    (∀ z ∈ Metric.ball x₀ (3 / 4 * R),
      HasGradientAt u (∇ u z) z ∧
      (∀ (A : ℕ → ℝ) (B : ℕ → E),
        ‖B 0‖ ≤ M → (∀ k, ‖B (k + 1) - B k‖ ≤ M * μ k) →
        (∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
          |u x - (A k + ⟪B k, x - z⟫_ℝ)| ≤ M * μ k * (R / 4 * r ^ k)) →
        Tendsto B Filter.atTop (𝓝 (∇ u z))) ∧
      ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
        |u x - u z - ⟪∇ u z, x - z⟫_ℝ| ≤ M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k)) ∧
    ContDiffOn ℝ 1 u (Metric.ball x₀ (3 / 4 * R)) ∧
    IsModulusOfContinuity (caffarelliGradModulus r μ R M) ∧
    ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
      ‖∇ u x - ∇ u y‖ ≤ caffarelliGradModulus r μ R M ‖x - y‖ := by
  have hpt : ∀ z ∈ Metric.ball x₀ (3 / 4 * R),
      HasGradientAt u (∇ u z) z ∧ ‖∇ u z‖ ≤ M * (1 + ∑' j, μ j) ∧
      ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
        |u x - u z - ⟪∇ u z, x - z⟫_ℝ| ≤ M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k) := by
    intro z hz
    obtain ⟨A, B, hB0, hB_diff, hab⟩ := happrox z hz
    obtain ⟨_, _, hgrad, hnorm, htay⟩ :=
      hasGradientAt_of_summable_affine_approx hr0 hr1 hμ_nonneg hμ_sum hR hM hB0 hB_diff hab
    exact ⟨hgrad, hnorm, htay⟩
  have hgrad_mod_34 : ∀ x ∈ Metric.ball x₀ (3 / 4 * R), ∀ y ∈ Metric.ball x₀ (3 / 4 * R),
      ‖∇ u x - ∇ u y‖ ≤ caffarelliGradModulus r μ R M ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy0 : x = y
    · simp [hxy0]
    · set t := ‖x - y‖
      have ht_pos : 0 < t := norm_sub_pos_iff.mpr hxy0
      rw [caffarelliGradModulus_def, ite_eq_right (not_le_of_gt ht_pos)]
      set m := sInf {m : ℕ | R / 8 * r ^ m ≤ t}
      dsimp only
      have hmin_pos : 0 ≤ min t 1 := le_min ht_pos.le zero_le_one
      by_cases hm0 : m = 0
      · rw [ite_eq_left hm0]
        have hts0 : 0 ≤ ∑' j : ℕ, μ j := tsum_nonneg hμ_nonneg
        have htri : ‖∇ u x - ∇ u y‖ ≤ 2 * M + 2 * M * ∑' j, μ j := by
          linarith [norm_sub_le (∇ u x) (∇ u y), (hpt x hx).2.1, (hpt y hy).2.1]
        nlinarith
      · rw [ite_eq_right hm0]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hk_sub : m - 1 = k := by omega
        rw [hk_sub]
        have ht_lt : ‖x - y‖ < R / 8 * r ^ k :=
          lt_of_not_ge (notMem_of_lt_csInf' (by omega : k < m))
        set s := R / 8 * r ^ k
        have hs_pos : 0 < s := mul_pos (by positivity) (pow_pos hr0 k)
        have h2s : 2 * s = R / 4 * r ^ k := by dsimp only [s]; ring
        have hT_nonneg : 0 ≤ M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k) := by
          have hts : 0 ≤ ∑' j, μ (k + j) := tsum_nonneg fun j ↦ hμ_nonneg (k + j)
          have hμk : 0 ≤ μ k := hμ_nonneg k; positivity
        have hx_tay : ∀ w ∈ Metric.ball x (2 * s), |u w - u x - ⟪∇ u x, w - x⟫_ℝ| ≤
            M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k) := by rw [h2s]; exact (hpt x hx).2.2 k
        have hy_tay : ∀ w ∈ Metric.ball y (2 * s), |u w - u y - ⟪∇ u y, w - y⟫_ℝ| ≤
            M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k) := by rw [h2s]; exact (hpt y hy).2.2 k
        have hscale := norm_gradient_sub_le_of_taylor_scale hs_pos hT_nonneg ht_lt hx_tay hy_tay
        have hratio : 3 * (M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k)) / s =
            6 * M * (2 * μ k + ∑' j, μ (k + j)) := by
          dsimp only [s]; have hrk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
          field_simp [hR.ne', hrk]; ring
        rw [hratio] at hscale
        have hμk_le_tail : μ k ≤ ∑' j : ℕ, μ (k + j) := by
          simpa only [Nat.add_zero] using
            (summable_add_left hμ_sum k).le_tsum 0 fun j _ ↦ hμ_nonneg (k + j)
        nlinarith
  have hmod := isModulusOfContinuity_caffarelliGradModulus hr0 hr1 hμ_nonneg hμ_sum hR hM
  have hcont_grad : ContinuousOn (∇ u) (Metric.ball x₀ (3 / 4 * R)) := fun x hx ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
      ((tendsto_order.mp hmod.2.tendsto_nhdsGT_zero).2 ε hε)
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    by_cases hxy : y = x
    · simp [hxy, hε]
    · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hxy)
      have hmem : ‖x - y‖ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hpos, norm_sub_rev, ← dist_eq_norm]
            exact hdist, hpos⟩
      rw [dist_comm, dist_eq_norm]
      exact (hgrad_mod_34 x hx y hy).trans_lt (hδ hmem)
  have hcontDiff : ContDiffOn ℝ 1 u (Metric.ball x₀ (3 / 4 * R)) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun z hz ↦ (hpt z hz).1.differentiableAt.differentiableWithinAt,
      fun hω ↦ by simp at hω, ?_⟩
    rw [contDiffOn_zero, ← toDual_comp_gradient]
    exact (toDual ℝ E).continuous.comp_continuousOn hcont_grad
  have hsub : Metric.ball x₀ (R / 2) ⊆ Metric.ball x₀ (3 / 4 * R) :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨fun z hz ↦ ⟨(hpt z hz).1, fun A B hB0 hB_diff hab ↦
    (hasGradientAt_of_summable_affine_approx hr0 hr1 hμ_nonneg hμ_sum hR hM hB0 hB_diff hab).2.1,
    (hpt z hz).2.2⟩, hcontDiff, hmod, fun x hx y hy ↦ hgrad_mod_34 x (hsub hx) y (hsub hy)⟩

/-- Concrete specialization of `contDiffOn_one_and_gradient_modulus_of_summable_affine_approx` to
`EuclideanSpace ℝ (Fin N)`. -/
theorem contDiffOn_one_and_gradient_modulus_of_summable_affine_approx_euclidean
    {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r R M : ℝ} {μ : ℕ → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hμ_nonneg : ∀ k, 0 ≤ μ k) (hμ_sum : Summable μ)
    (hR : 0 < R) (hM : 0 ≤ M)
    (happrox : ∀ z ∈ Metric.ball x₀ (3 / 4 * R),
      ∃ (A : ℕ → ℝ) (B : ℕ → EuclideanSpace ℝ (Fin N)),
        ‖B 0‖ ≤ M ∧ (∀ k, ‖B (k + 1) - B k‖ ≤ M * μ k) ∧
        ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
          |u x - (A k + ⟪B k, x - z⟫_ℝ)| ≤ M * μ k * (R / 4 * r ^ k)) :
    (∀ z ∈ Metric.ball x₀ (3 / 4 * R),
      HasGradientAt u (∇ u z) z ∧
      (∀ (A : ℕ → ℝ) (B : ℕ → EuclideanSpace ℝ (Fin N)),
        ‖B 0‖ ≤ M → (∀ k, ‖B (k + 1) - B k‖ ≤ M * μ k) →
        (∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
          |u x - (A k + ⟪B k, x - z⟫_ℝ)| ≤ M * μ k * (R / 4 * r ^ k)) →
        Tendsto B Filter.atTop (𝓝 (∇ u z))) ∧
      ∀ k : ℕ, ∀ x ∈ Metric.ball z (R / 4 * r ^ k),
        |u x - u z - ⟪∇ u z, x - z⟫_ℝ| ≤ M * (2 * μ k + ∑' j, μ (k + j)) * (R / 4 * r ^ k)) ∧
    ContDiffOn ℝ 1 u (Metric.ball x₀ (3 / 4 * R)) ∧
    IsModulusOfContinuity (caffarelliGradModulus r μ R M) ∧
    ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
      ‖∇ u x - ∇ u y‖ ≤ caffarelliGradModulus r μ R M ‖x - y‖ :=
  contDiffOn_one_and_gradient_modulus_of_summable_affine_approx
    hr0 hr1 hμ_nonneg hμ_sum hR hM happrox

/-! ### 4. Positive Hölder and Sharp Negative Logarithmic Dini Witnesses -/

/-- Hölder modulus of continuity `t ↦ t ^ α` on `(0, ∞)` extended by `0` on `(-∞, 0]`. -/
def holderModulus (α t : ℝ) : ℝ := if 0 < t then t ^ α else 0

/-- Definitional expansion of `holderModulus`. -/
theorem holderModulus_def (α t : ℝ) :
    holderModulus α t = if 0 < t then t ^ α else 0 := by rw [holderModulus]

@[simp]
theorem holderModulus_zero (α : ℝ) : holderModulus α 0 = 0 := by simp [holderModulus_def]

/-- For every `α > 0`, `holderModulus α` is a modulus of continuity. -/
theorem isModulusOfContinuity_holderModulus {α : ℝ} (hα : 0 < α) :
    IsModulusOfContinuity (holderModulus α) := by
  refine ⟨holderModulus_zero α, fun t ht ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · rw [holderModulus_def, ite_eq_left (mem_Ioi.mp ht)]; exact Real.rpow_pos_of_pos ht α
  · rw [holderModulus_def, holderModulus_def, ite_eq_left (mem_Ioi.mp hx),
      ite_eq_left (mem_Ioi.mp hy)]
    exact Real.rpow_le_rpow hx.le hxy hα.le
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    have hlim : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hα.ne'] using hcont.continuousWithinAt.tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [holderModulus_def, ite_eq_left (mem_Ioi.mp ht)]

/-- For every `α > 0`, `holderModulus α` satisfies the Dini integrability condition. -/
theorem satisfiesDiniCondition_holderModulus {α : ℝ} (hα : 0 < α) :
    SatisfiesDiniCondition (holderModulus α) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
  rw [holderModulus_def, ite_eq_left ht.1, div_eq_mul_inv, ← Real.rpow_neg_one,
    ← Real.rpow_add ht.1, sub_eq_add_neg]

/-- Canonical positive Dini witness `t ↦ if 0 < t then t ^ (1 / 2 : ℝ) else 0`. -/
def posDiniWitness (t : ℝ) : ℝ := if 0 < t then t ^ (1 / 2 : ℝ) else 0

/-- Definitional expansion of `posDiniWitness`. -/
theorem posDiniWitness_def (t : ℝ) :
    posDiniWitness t = if 0 < t then t ^ (1 / 2 : ℝ) else 0 := by rw [posDiniWitness]

@[simp]
theorem posDiniWitness_zero : posDiniWitness 0 = 0 := by simp [posDiniWitness_def]

/-- `posDiniWitness` is a modulus of continuity. -/
theorem isModulusOfContinuity_posDiniWitness : IsModulusOfContinuity posDiniWitness := by
  have heq : posDiniWitness = holderModulus (1 / 2 : ℝ) := by
    ext t; rw [posDiniWitness_def, holderModulus_def]
  exact heq ▸ isModulusOfContinuity_holderModulus (by positivity)

/-- `posDiniWitness` satisfies the Dini integrability condition. -/
theorem satisfiesDiniCondition_posDiniWitness : SatisfiesDiniCondition posDiniWitness := by
  have heq : posDiniWitness = holderModulus (1 / 2 : ℝ) := by
    ext t; rw [posDiniWitness_def, holderModulus_def]
  exact heq ▸ satisfiesDiniCondition_holderModulus (by positivity)

/-- Canonical sharp negative Dini witness: the logarithmic modulus
`t ↦ (-log t)⁻¹` on `(0, 1/2]`, clamped to `(log 2)⁻¹` on `(1/2, ∞)` and `0` on `(-∞, 0]`. -/
def negDiniWitness (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 / 2 then (-Real.log t)⁻¹ else (Real.log 2)⁻¹

/-- Definitional expansion of `negDiniWitness`. -/
theorem negDiniWitness_def (t : ℝ) :
    negDiniWitness t =
      if t ≤ 0 then 0 else if t ≤ 1 / 2 then (-Real.log t)⁻¹ else (Real.log 2)⁻¹ := by
  rw [negDiniWitness]

@[simp]
theorem negDiniWitness_zero : negDiniWitness 0 = 0 := by simp [negDiniWitness_def]

/-- `negDiniWitness` is a genuine modulus of continuity on `[0, ∞)`. -/
theorem isModulusOfContinuity_negDiniWitness : IsModulusOfContinuity negDiniWitness := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_half : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  refine ⟨negDiniWitness_zero, fun t ht ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
  · rw [negDiniWitness_def, ite_eq_right (not_le_of_gt ht)]
    split_ifs with ht_half
    · exact inv_pos.mpr (neg_pos.mpr (Real.log_neg ht (ht_half.trans_lt (by norm_num))))
    · exact inv_pos.mpr hlog2_pos
  · rw [negDiniWitness_def, negDiniWitness_def, ite_eq_right (not_le_of_gt hx),
      ite_eq_right (not_le_of_gt hy)]
    by_cases hy_half : y ≤ 1 / 2
    · rw [ite_eq_left (hxy.trans hy_half), ite_eq_left hy_half]
      exact inv_anti₀ (neg_pos.mpr (Real.log_neg hy (hy_half.trans_lt (by norm_num))))
        (neg_le_neg (Real.log_le_log hx hxy))
    · rw [ite_eq_right hy_half]
      split_ifs with hx_half
      · have hle_log : Real.log x ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hx hx_half
        exact inv_anti₀ hlog2_pos (by linarith [hlog_half])
      · exact le_rfl
  · have hlim : Tendsto (fun t : ℝ ↦ (-Real.log t)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [negDiniWitness_def, ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2.le]

/-- `negDiniWitness` does **not** satisfy the Dini integrability condition, witnessed by dyadic
comparison on `(2^{-(k+1)}, 2^{-k}]` with the divergent harmonic series `∑ (k + 1)⁻¹`. -/
theorem not_satisfiesDiniCondition_negDiniWitness : ¬ SatisfiesDiniCondition negDiniWitness := by
  intro hdini
  have hsum := isModulusOfContinuity_negDiniWitness.summable_geom_of_satisfiesDiniCondition
    hdini (ϑ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have heval : ∀ k : ℕ,
      negDiniWitness ((1 / 2 : ℝ) ^ (k + 1)) = (Real.log 2)⁻¹ * ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hpos : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hle_half : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (Nat.succ_pos k)
    rw [negDiniWitness_def, ite_eq_right (not_le_of_gt hpos), ite_eq_left hle_half,
      Real.log_pow, one_div (2 : ℝ), Real.log_inv]
    push_cast
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hlog2, hk1]
  simp_rw [heval] at hsum
  have hharm_shift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
    (hsum.mul_left (Real.log 2)).congr fun k ↦ by
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'; field_simp [hlog2]
  have hharm : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hharm_shift)
  exact Real.not_summable_natCast_inv hharm

/-- Intended-domain non-vacuity benchmark on `EuclideanSpace ℝ (Fin N)` (`1 ≤ N`): the strictly
convex quadratic `u x = (1 / 2) * ‖x‖ ^ 2` satisfies all hypotheses of
`contDiffOn_one_and_gradient_modulus_of_summable_affine_approx_euclidean` on `B(0, 3 / 4)` with
geometric rate `μ k = (1 / 2) ^ k`, yielding `∇ u z = z` and a strictly positive gradient
increment bounded by `caffarelliGradModulus`. -/
theorem quadratic_summable_affine_approx_euclidean {N : ℕ} (hN : 1 ≤ N) :
    ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4 * 1)) ∧
    (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4 * 1),
      ∇ (fun x : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) z = z) ∧
    ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
      0 < ‖∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x -
          ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) 0‖ ∧
      ‖∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x -
          ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) 0‖ ≤
        caffarelliGradModulus (1 / 2) (fun k ↦ (1 / 2 : ℝ) ^ k) 1 1 ‖x - 0‖ := by
  set z₀ : EuclideanSpace ℝ (Fin N) := 0
  let u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let μ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hjet : ∀ z ∈ Metric.ball z₀ (3 / 4 * 1),
      ‖z‖ ≤ 1 ∧ (∀ k, ‖z - z‖ ≤ 1 * μ k) ∧
      ∀ k : ℕ, ∀ x ∈ Metric.ball z (1 / 4 * (1 / 2 : ℝ) ^ k),
        |u x - ((1 / 2 : ℝ) * ‖z‖ ^ 2 + ⟪z, x - z⟫_ℝ)| ≤
          1 * μ k * (1 / 4 * (1 / 2 : ℝ) ^ k) := by
    intro z hz
    refine ⟨?_, fun k ↦ by
      simp only [sub_self, norm_zero, one_mul]; exact pow_nonneg (by norm_num) k, fun k x hx ↦ ?_⟩
    · have hz_lt : ‖z‖ < 3 / 4 * 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hz; exact hz
      linarith
    · have hx_le : ‖x - z‖ ≤ 1 / 4 * (1 / 2 : ℝ) ^ k :=
        dist_eq_norm x z ▸ (Metric.mem_ball.mp hx).le
      have hsq := norm_add_sq_real z (x - z)
      rw [add_sub_cancel] at hsq
      have hpol : u x - ((1 / 2 : ℝ) * ‖z‖ ^ 2 + ⟪z, x - z⟫_ℝ) = (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by
        dsimp only [u]; linarith
      rw [hpol, abs_of_nonneg (by positivity)]; dsimp only [μ]
      have h1 : ‖x - z‖ * ‖x - z‖ ≤ (1 / 4 * (1 / 2 : ℝ) ^ k) * (1 / 4 * (1 / 2 : ℝ) ^ k) :=
        mul_self_le_mul_self (norm_nonneg _) hx_le
      have h2 : (1 / 2 : ℝ) * ((1 / 4 * (1 / 2 : ℝ) ^ k) * (1 / 4 * (1 / 2 : ℝ) ^ k)) ≤
          1 * (1 / 2 : ℝ) ^ k * (1 / 4 * (1 / 2 : ℝ) ^ k) := by
        have hp : 0 ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by positivity
        linarith
      linarith [sq (‖x - z‖)]
  have hμ_sum : Summable μ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨hpt, hcd, _, hmod_bd⟩ :=
    contDiffOn_one_and_gradient_modulus_of_summable_affine_approx_euclidean
      (u := u) (x₀ := z₀) (r := 1 / 2) (R := 1) (M := 1) (μ := μ)
      (by norm_num) (by norm_num) (fun k ↦ pow_nonneg (by norm_num) k) hμ_sum
      zero_lt_one zero_le_one
      (fun z hz ↦ ⟨fun _ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2, fun _ ↦ z,
        (hjet z hz).1, (hjet z hz).2.1, (hjet z hz).2.2⟩)
  have hgrad_id : ∀ z ∈ Metric.ball z₀ (3 / 4 * 1), ∇ u z = z :=
    fun z hz ↦ tendsto_nhds_unique
      ((hpt z hz).2.1 (fun _ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (fun _ ↦ z)
        (hjet z hz).1 (hjet z hz).2.1 (hjet z hz).2.2)
      (tendsto_const_nhds (x := z))
  have hN0 : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  set x₁ : EuclideanSpace ℝ (Fin N) := (1 / 4 : ℝ) • EuclideanSpace.single ⟨0, hN0⟩ (1 : ℝ)
  have hx₁_norm : ‖x₁‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one]
  have hx₁_ball : x₁ ∈ Metric.ball z₀ (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hx₁_ball34 : x₁ ∈ Metric.ball z₀ (3 / 4 * 1) := by
    rw [Metric.mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have h0_ball : z₀ ∈ Metric.ball z₀ (1 / 2) := Metric.mem_ball_self (by norm_num)
  have h0_ball34 : z₀ ∈ Metric.ball z₀ (3 / 4 * 1) := Metric.mem_ball_self (by norm_num)
  refine ⟨hcd, hgrad_id, x₁, hx₁_ball, ?_, hmod_bd x₁ hx₁_ball z₀ h0_ball⟩
  change 0 < ‖∇ u x₁ - ∇ u z₀‖
  rw [hgrad_id x₁ hx₁_ball34, hgrad_id z₀ h0_ball34, sub_zero, hx₁_norm]
  norm_num

end EllipticRegularity
