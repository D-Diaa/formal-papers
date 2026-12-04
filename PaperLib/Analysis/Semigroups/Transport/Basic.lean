module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Basic

import PaperLib.Analysis.Semigroups.Constructions
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Truncated Transport Semigroups and Subinterval Operators on $L^2$

Operator calculus on canonical real interval $L^2$ spaces (`IntervalL2`, `UnitIntervalL2`):
bounded measurable multiplication operators (`mulBoundedL2`), indicator projections
(`subintervalProj`), subinterval restriction and zero-extension partial isometries
(`subintervalRestrict`, `subintervalExtend`), the truncated left- and right-translation contraction
$C_0$-semigroups (`leftTranslationSemigroup`, `rightTranslationSemigroup`) linked by reflection
(`unitIntervalReflect`), their exact adjoint/composition/shifted-norm/nilpotency laws, the weighted
integrated Gramian Tonelli identity, and the constant-`1` witness at $t = 1/2$.

## Main declarations

* `IntervalL2`, `UnitIntervalL2`, `mulBoundedL2`, `subintervalProj`,
  `subintervalRestrict`, `subintervalExtend`, `unitIntervalReflect`
* `leftTranslationSemigroup`, `rightTranslationSemigroup`,
  `adjoint_leftTranslation`, `adjoint_rightTranslation`,
  `leftTranslation_comp_rightTranslation`, `rightTranslation_comp_leftTranslation`
* `norm_subintervalRestrict_leftTranslation`, `norm_subintervalRestrict_leftTranslation_le`,
  `norm_subintervalRestrict_rightTranslation`
* `integral_mul_norm_rightTranslation_sq`, `integral_norm_rightTranslation_sq`
* `unitIntervalConstOne`, `norm_sq_leftTranslation_rightTranslation_half_constOne`,
  `leftTranslation_rightTranslation_half_constOne_ne_zero`

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, `doi:10.1007/b97696`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* G. Lumer and R. S. Phillips, "Dissipative operators in a Banach space",
  *Pacific J. Math.* 11(2) (1961), 679–698, `doi:10.2140/pjm.1961.11.679`.
-/

public section

noncomputable section

open MeasureTheory Filter TauCeti.Semigroups
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.Semigroups

/-! ### 0. Canonical interval $L^2$ carriers -/

/-- Real Hilbert space `L²(a, b)` modeled on `Lp ℝ 2 (volume.restrict (Set.Ioc a b))`. -/
abbrev IntervalL2 (a b : ℝ) := Lp ℝ 2 (volume.restrict (Set.Ioc a b))

/-- Real Hilbert space `L²(0, 1)` modeled on `IntervalL2 0 1`. -/
abbrev UnitIntervalL2 := IntervalL2 0 1

private def mkLpLinearMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (F : Lp ℝ 2 μ → β → ℝ) (hmem : ∀ x, MemLp (F x) 2 ν)
    (hadd : ∀ x y, F (x + y) =ᵐ[ν] fun b ↦ F x b + F y b)
    (hsmul : ∀ (r : ℝ) x, F (r • x) =ᵐ[ν] fun b ↦ r * F x b) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun x := (hmem x).toLp (F x)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmem (x + y)),
      Lp.coeFn_add ((hmem x).toLp (F x)) ((hmem y).toLp (F y)),
      MemLp.coeFn_toLp (hmem x), MemLp.coeFn_toLp (hmem y), hadd x y] with b h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2; rw [h1, h2, h3, h4, h5]
  map_smul' r x := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmem (r • x)), Lp.coeFn_smul r ((hmem x).toLp (F x)),
      MemLp.coeFn_toLp (hmem x), hsmul r x] with b h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢; rw [h1, h2, h3, h4]

private lemma setIntegral_const_Ioc {a b c : ℝ} (hab : a ≤ b) :
    ∫ _ in Set.Ioc a b, c = (b - a) * c := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

/-! ### 1. Bounded measurable multiplication operators on $L^2(\mu)$ -/

section MulBounded

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma memLp_mul_of_ae_bound {m : α → ℝ} (hm : AEStronglyMeasurable m μ)
    {C : ℝ} (hb : ∀ᵐ θ ∂μ, |m θ| ≤ C) (x : Lp ℝ 2 μ) : MemLp (fun θ ↦ m θ * x θ) 2 μ := by
  refine ((Lp.memLp x).norm.const_mul C).mono' (hm.mul (Lp.aestronglyMeasurable x)) ?_
  filter_upwards [hb] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hθ (abs_nonneg _)

/-- Bounded multiplication operator on `Lp ℝ 2 μ` acting a.e. by `θ ↦ m θ * x θ`. -/
def mulBoundedL2 (m : α → ℝ) (hm : AEStronglyMeasurable m μ) {C : ℝ}
    (hb : ∀ᵐ θ ∂μ, |m θ| ≤ C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    (mkLpLinearMap (fun x θ ↦ m θ * x θ) (memLp_mul_of_ae_bound hm hb)
      (fun x y ↦ by
        filter_upwards [Lp.coeFn_add x y] with θ h; simp only [Pi.add_apply] at h; rw [h, mul_add])
      (fun r x ↦ by
        filter_upwards [Lp.coeFn_smul r x] with θ h
        simp only [Pi.smul_apply, smul_eq_mul] at h; rw [h]; ring))
    C
    (fun x ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (c := C) ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_ae_bound hm hb x), hb] with θ hθ hbd
      change ‖((memLp_mul_of_ae_bound hm hb x).toLp (fun θ ↦ m θ * x θ) : α → ℝ) θ‖ ≤ C * ‖x θ‖
      rw [hθ, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _))

section SingleMul

variable (m : α → ℝ) (hm : AEStronglyMeasurable m μ) {C : ℝ} (hb : ∀ᵐ θ ∂μ, |m θ| ≤ C)

/-- Pointwise a.e. action of `mulBoundedL2`. -/
theorem coeFn_mulBoundedL2 (x : Lp ℝ 2 μ) :
    (mulBoundedL2 m hm hb x : α → ℝ) =ᵐ[μ] fun θ ↦ m θ * x θ := by
  rw [mulBoundedL2]; exact MemLp.coeFn_toLp (memLp_mul_of_ae_bound hm hb x)

/-- Operator norm bound `‖mulBoundedL2 m hm hb‖ ≤ C` for `0 ≤ C`. -/
theorem norm_mulBoundedL2_le (hC : 0 ≤ C) : ‖mulBoundedL2 m hm hb‖ ≤ C := by
  rw [mulBoundedL2]; exact LinearMap.mkContinuous_norm_le _ hC _

/-- Inner product pairing with `mulBoundedL2` on the left. -/
theorem inner_mulBoundedL2_left (x y : Lp ℝ 2 μ) :
    ⟪mulBoundedL2 m hm hb x, y⟫ = ∫ θ, m θ * x θ * y θ ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedL2 m hm hb x] with θ hθ
  rw [hθ, RCLike.inner_apply, conj_trivial]; ring

/-- Quadratic form of `mulBoundedL2`: `⟪M_m x, x⟫ = ∫ m(θ) x(θ)² dμ`. -/
theorem inner_mulBoundedL2_self (x : Lp ℝ 2 μ) :
    ⟪mulBoundedL2 m hm hb x, x⟫ = ∫ θ, m θ * (x θ) ^ 2 ∂μ := by
  rw [inner_mulBoundedL2_left]; exact integral_congr_ae (.of_forall fun θ ↦ by ring)

/-- Every real bounded multiplication operator on `Lp ℝ 2 μ` is self-adjoint. -/
@[simp]
theorem mulBoundedL2_selfAdjoint :
    ContinuousLinearMap.adjoint (mulBoundedL2 m hm hb) = mulBoundedL2 m hm hb := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
  rw [inner_mulBoundedL2_left, real_inner_comm, inner_mulBoundedL2_left]
  exact integral_congr_ae (.of_forall fun θ ↦ by ring)

end SingleMul

section PairMul

variable {m₁ m₂ : α → ℝ} (hm₁ : AEStronglyMeasurable m₁ μ) (hm₂ : AEStronglyMeasurable m₂ μ)
  {C₁ C₂ : ℝ} (hb₁ : ∀ᵐ θ ∂μ, |m₁ θ| ≤ C₁) (hb₂ : ∀ᵐ θ ∂μ, |m₂ θ| ≤ C₂)

/-- Composition of two bounded multiplication operators is multiplication by the product. -/
theorem mulBoundedL2_comp :
    (mulBoundedL2 m₁ hm₁ hb₁).comp (mulBoundedL2 m₂ hm₂ hb₂) =
      mulBoundedL2 (C := C₁ * C₂) (fun θ ↦ m₁ θ * m₂ θ) (hm₁.mul hm₂) (by
        filter_upwards [hb₁, hb₂] with θ h₁ h₂
        rw [abs_mul]; exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)) := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_mulBoundedL2 m₁ hm₁ hb₁ (mulBoundedL2 m₂ hm₂ hb₂ x),
    coeFn_mulBoundedL2 m₂ hm₂ hb₂ x,
    coeFn_mulBoundedL2 (C := C₁ * C₂) (fun θ ↦ m₁ θ * m₂ θ) (hm₁.mul hm₂) _ x] with θ h₁ h₂ h₁₂
  simp only [ContinuousLinearMap.comp_apply] at h₁ ⊢; rw [h₁, h₂, h₁₂]; ring

/-- Almost everywhere equal bounded multipliers define the same operator on `Lp ℝ 2 μ`. -/
theorem mulBoundedL2_congr_ae (heq : m₁ =ᵐ[μ] m₂) :
    mulBoundedL2 m₁ hm₁ hb₁ = mulBoundedL2 m₂ hm₂ hb₂ := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_mulBoundedL2 m₁ hm₁ hb₁ x,
    coeFn_mulBoundedL2 m₂ hm₂ hb₂ x, heq] with θ h₁ h₂ h; rw [h₁, h₂, h]

/-- Monotonicity of the quadratic form of `mulBoundedL2`: `m₁ ≤ m₂` a.e. implies
`⟪M_{m₁} x, x⟫ ≤ ⟪M_{m₂} x, x⟫`. -/
theorem mulBoundedL2_mono (hle : m₁ ≤ᵐ[μ] m₂) (x : Lp ℝ 2 μ) :
    ⟪mulBoundedL2 m₁ hm₁ hb₁ x, x⟫ ≤ ⟪mulBoundedL2 m₂ hm₂ hb₂ x, x⟫ := by
  have hint : ∀ (m : α → ℝ) (hm : AEStronglyMeasurable m μ) (C : ℝ) (hb : ∀ᵐ θ ∂μ, |m θ| ≤ C),
      Integrable (fun θ ↦ m θ * (x θ) ^ 2) μ := fun m hm _ hb ↦
    (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 m hm hb x) x).congr (by
      filter_upwards [coeFn_mulBoundedL2 m hm hb x] with θ hθ
      rw [hθ, RCLike.inner_apply, conj_trivial]; ring)
  rw [inner_mulBoundedL2_self, inner_mulBoundedL2_self]
  refine integral_mono_ae (hint m₁ hm₁ C₁ hb₁) (hint m₂ hm₂ C₂ hb₂) ?_
  filter_upwards [hle] with θ hθ; exact mul_le_mul_of_nonneg_right hθ (sq_nonneg _)

end PairMul

/-- Indicator orthogonal projection on `Lp ℝ 2 μ` for a measurable set `s`. -/
def subintervalProj (s : Set α) (hs : MeasurableSet s) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  mulBoundedL2 (C := 1) (s.indicator (fun _ ↦ (1 : ℝ))) (aestronglyMeasurable_const.indicator hs)
    (.of_forall fun θ ↦ by by_cases hθ : θ ∈ s <;> simp [hθ])

theorem subintervalProj_def (s : Set α) (hs : MeasurableSet s) :
    subintervalProj (μ := μ) s hs =
      mulBoundedL2 (C := 1) (s.indicator (fun _ ↦ (1 : ℝ)))
        (aestronglyMeasurable_const.indicator hs)
        (.of_forall fun θ ↦ by by_cases hθ : θ ∈ s <;> simp [hθ]) := by rw [subintervalProj]

/-- Pointwise a.e. action of `subintervalProj`: multiplication by `1_s` equals `s.indicator x`. -/
theorem coeFn_subintervalProj (s : Set α) (hs : MeasurableSet s) (x : Lp ℝ 2 μ) :
    (subintervalProj s hs x : α → ℝ) =ᵐ[μ] s.indicator x := by
  rw [subintervalProj_def]
  filter_upwards [coeFn_mulBoundedL2 _ _ _ x] with θ hθ
  rw [hθ]; by_cases hθs : θ ∈ s <;> simp [hθs]

theorem norm_subintervalProj_le (s : Set α) (hs : MeasurableSet s) :
    ‖subintervalProj (μ := μ) s hs‖ ≤ 1 := by
  rw [subintervalProj_def]; exact norm_mulBoundedL2_le _ _ _ zero_le_one

@[simp]
theorem subintervalProj_selfAdjoint (s : Set α) (hs : MeasurableSet s) :
    ContinuousLinearMap.adjoint (subintervalProj (μ := μ) s hs) = subintervalProj s hs := by
  rw [subintervalProj_def]; exact mulBoundedL2_selfAdjoint _ _ _

/-- Composition of two indicator projections is the projection onto the intersection. -/
theorem subintervalProj_comp {s₁ s₂ : Set α} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    (subintervalProj (μ := μ) s₁ hs₁).comp (subintervalProj s₂ hs₂) =
      subintervalProj (s₁ ∩ s₂) (hs₁.inter hs₂) := by
  rw [subintervalProj_def, subintervalProj_def, subintervalProj_def, mulBoundedL2_comp]
  refine mulBoundedL2_congr_ae _ _ _ _ (.of_forall fun θ ↦ ?_)
  by_cases h₁ : θ ∈ s₁ <;> by_cases h₂ : θ ∈ s₂ <;> simp [h₁, h₂]

@[simp]
theorem subintervalProj_comp_self (s : Set α) (hs : MeasurableSet s) :
    (subintervalProj (μ := μ) s hs).comp (subintervalProj s hs) = subintervalProj s hs := by
  rw [subintervalProj_comp]; simp only [Set.inter_self]

@[simp]
theorem subintervalProj_empty : subintervalProj (μ := μ) ∅ MeasurableSet.empty = 0 := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_subintervalProj ∅ MeasurableSet.empty x,
    Lp.coeFn_zero ℝ 2 μ] with θ h₁ h₂
  simp only [zero_apply]; rw [h₁, h₂, Set.indicator_empty, Pi.zero_apply]

@[simp]
theorem subintervalProj_univ :
    subintervalProj (μ := μ) Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_subintervalProj Set.univ MeasurableSet.univ x] with θ hθ; simp [hθ]

/-- Quadratic form of `subintervalProj s hs`: `⟪P_s x, x⟫ = ∫_s x(θ)² dμ`. -/
theorem inner_subintervalProj_self (s : Set α) (hs : MeasurableSet s) (x : Lp ℝ 2 μ) :
    ⟪subintervalProj s hs x, x⟫ = ∫ θ in s, (x θ) ^ 2 ∂μ := by
  rw [subintervalProj_def, inner_mulBoundedL2_self, ← integral_indicator hs]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_); by_cases hθ : θ ∈ s <;> simp [hθ]

/-- Squared norm of `subintervalProj s hs x`: `‖P_s x‖² = ∫_s x(θ)² dμ`. -/
theorem norm_subintervalProj_sq (s : Set α) (hs : MeasurableSet s) (x : Lp ℝ 2 μ) :
    ‖subintervalProj s hs x‖ ^ 2 = ∫ θ in s, (x θ) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
    subintervalProj_selfAdjoint, ← ContinuousLinearMap.comp_apply, subintervalProj_comp_self,
    inner_subintervalProj_self]

end MulBounded

/-! ### 2. Subinterval restriction and zero-extension partial isometries -/

section SubintervalOps

private lemma restrict_Ioc_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    (volume.restrict (Set.Ioc c d) : Measure ℝ) ≤ volume.restrict (Set.Ioc a b) :=
  Measure.restrict_mono (Set.Ioc_subset_Ioc hac hdb) le_rfl

private lemma restrict_Ioc_inter {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    (volume.restrict (Set.Ioc a b)).restrict (Set.Ioc c d) = volume.restrict (Set.Ioc c d) := by
  rw [Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc hac hdb)]

private lemma indicator_ae_eq_of_ae_restrict {a b c d : ℝ} {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioc c d)] g) :
    (Set.Ioc c d).indicator f =ᵐ[volume.restrict (Set.Ioc a b)] (Set.Ioc c d).indicator g := by
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp h)] with θ hθ
  by_cases hm : θ ∈ Set.Ioc c d <;> simp [hm, hθ]

section SingleSubinterval

variable {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
include hac hdb

private lemma memLp_subintervalRestrict (x : IntervalL2 a b) :
    MemLp (x : ℝ → ℝ) 2 (volume.restrict (Set.Ioc c d)) :=
  (Lp.memLp x).mono_measure (restrict_Ioc_le hac hdb)

/-- Restriction of an element of `IntervalL2 a b` to `(c, d]` for `a ≤ c` and `d ≤ b`. -/
def subintervalRestrict : IntervalL2 a b →L[ℝ] IntervalL2 c d :=
  LinearMap.mkContinuous
    (mkLpLinearMap (fun x : IntervalL2 a b ↦ (x : ℝ → ℝ)) (memLp_subintervalRestrict hac hdb)
      (fun x y ↦ ae_mono (restrict_Ioc_le hac hdb) (Lp.coeFn_add x y))
      (fun r x ↦ ae_mono (restrict_Ioc_le hac hdb) (Lp.coeFn_smul r x)))
    1
    (fun x ↦ by
      rw [one_mul]; change ‖(memLp_subintervalRestrict hac hdb x).toLp (x : ℝ → ℝ)‖ ≤ ‖x‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
        (eLpNorm_mono_measure _ (restrict_Ioc_le hac hdb)))

/-- Pointwise a.e. equality for `subintervalRestrict`. -/
theorem coeFn_subintervalRestrict (x : IntervalL2 a b) :
    (subintervalRestrict hac hdb x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc c d)] x := by
  rw [subintervalRestrict]; exact MemLp.coeFn_toLp (memLp_subintervalRestrict hac hdb x)

/-- Operator norm bound `‖subintervalRestrict hac hdb‖ ≤ 1`. -/
theorem norm_subintervalRestrict_le : ‖subintervalRestrict hac hdb‖ ≤ 1 := by
  rw [subintervalRestrict]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Squared norm formula for `subintervalRestrict`: `‖R x‖² = ∫_{Ioc c d} x(θ)²`. -/
theorem norm_subintervalRestrict_sq (x : IntervalL2 a b) :
    ‖subintervalRestrict hac hdb x‖ ^ 2 = ∫ θ in Set.Ioc c d, (x θ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_subintervalRestrict hac hdb x] with θ hθ
  rw [hθ, RCLike.inner_apply, conj_trivial, sq]

private lemma eLpNorm_indicator_Ioc_eq (y : ℝ → ℝ) :
    eLpNorm ((Set.Ioc c d).indicator y) 2 (volume.restrict (Set.Ioc a b)) =
      eLpNorm y 2 (volume.restrict (Set.Ioc c d)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet,
    restrict_Ioc_inter hac hdb]

private lemma memLp_subintervalExtend (y : IntervalL2 c d) :
    MemLp ((Set.Ioc c d).indicator (y : ℝ → ℝ)) 2 (volume.restrict (Set.Ioc a b)) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet, restrict_Ioc_inter hac hdb]
  exact Lp.memLp y

/-- Zero-extension linear isometry `IntervalL2 c d →ₗᵢ[ℝ] IntervalL2 a b` for `a ≤ c`, `d ≤ b`. -/
def subintervalExtend : IntervalL2 c d →ₗᵢ[ℝ] IntervalL2 a b where
  toLinearMap :=
    mkLpLinearMap (fun y : IntervalL2 c d ↦ (Set.Ioc c d).indicator (y : ℝ → ℝ))
      (memLp_subintervalExtend hac hdb)
      (fun y₁ y₂ ↦ by
        filter_upwards [indicator_ae_eq_of_ae_restrict (Lp.coeFn_add y₁ y₂)] with θ h
        rw [h]; by_cases hm : θ ∈ Set.Ioc c d <;> simp [hm])
      (fun r y ↦ by
        filter_upwards [indicator_ae_eq_of_ae_restrict (Lp.coeFn_smul r y)] with θ h
        rw [h]; by_cases hm : θ ∈ Set.Ioc c d <;> simp [hm])
  norm_map' y := by
    change ‖(memLp_subintervalExtend hac hdb y).toLp ((Set.Ioc c d).indicator (y : ℝ → ℝ))‖ = ‖y‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_Ioc_eq hac hdb]

/-- Pointwise a.e. equality for `subintervalExtend`. -/
theorem coeFn_subintervalExtend (y : IntervalL2 c d) :
    (subintervalExtend hac hdb y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)]
      (Set.Ioc c d).indicator (y : ℝ → ℝ) := by
  rw [subintervalExtend]; exact MemLp.coeFn_toLp (memLp_subintervalExtend hac hdb y)

/-- The Hilbert-space adjoint of `subintervalRestrict` is `subintervalExtend`. -/
@[simp]
theorem adjoint_subintervalRestrict :
    ContinuousLinearMap.adjoint (subintervalRestrict hac hdb) =
      (subintervalExtend hac hdb).toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro y x
  rw [L2.inner_def, L2.inner_def]; simp only [LinearIsometry.coe_toContinuousLinearMap]
  trans ∫ θ in Set.Ioc a b,
      (Set.Ioc c d).indicator (fun θ ↦ ⟪y θ, subintervalRestrict hac hdb x θ⟫) θ
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_subintervalExtend hac hdb y,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp
        (coeFn_subintervalRestrict hac hdb x))] with θ h1 h2
    rw [h1]; by_cases hm : θ ∈ Set.Ioc c d <;> simp [hm, h2]
  · rw [integral_indicator measurableSet_Ioc, restrict_Ioc_inter hac hdb]

/-- The Hilbert-space adjoint of `subintervalExtend` is `subintervalRestrict`. -/
@[simp]
theorem adjoint_subintervalExtend :
    ContinuousLinearMap.adjoint (subintervalExtend hac hdb).toContinuousLinearMap =
      subintervalRestrict hac hdb := by
  rw [← adjoint_subintervalRestrict hac hdb, ContinuousLinearMap.adjoint_adjoint]

/-- Restricting after zero-extension recovers the identity on `IntervalL2 c d`. -/
@[simp]
theorem subintervalRestrict_comp_extend :
    (subintervalRestrict hac hdb).comp (subintervalExtend hac hdb).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (IntervalL2 c d) := by
  apply ContinuousLinearMap.ext; intro y; apply Lp.ext
  filter_upwards [coeFn_subintervalRestrict hac hdb (subintervalExtend hac hdb y),
    ae_mono (restrict_Ioc_le hac hdb) (coeFn_subintervalExtend hac hdb y),
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2 hmem
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.id_apply] at h1 ⊢
  rw [h1, h2, Set.indicator_of_mem hmem]

/-- Zero-extending after restriction equals the indicator projection onto `(c, d]`. -/
theorem subintervalExtend_comp_restrict :
    (subintervalExtend hac hdb).toContinuousLinearMap.comp (subintervalRestrict hac hdb) =
      subintervalProj (Set.Ioc c d) measurableSet_Ioc := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_subintervalExtend hac hdb (subintervalRestrict hac hdb x),
    indicator_ae_eq_of_ae_restrict (coeFn_subintervalRestrict hac hdb x),
    coeFn_subintervalProj (Set.Ioc c d) measurableSet_Ioc x] with θ h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 ⊢
  rw [h1, h2, h3]

end SingleSubinterval

/-- Composition of nested subinterval restrictions equals the direct restriction. -/
theorem subintervalRestrict_comp {a b c₁ d₁ c₂ d₂ : ℝ}
    (hac₁ : a ≤ c₁) (hd₁b : d₁ ≤ b) (hc : c₁ ≤ c₂) (hd : d₂ ≤ d₁) :
    (subintervalRestrict hc hd).comp (subintervalRestrict hac₁ hd₁b) =
      subintervalRestrict (hac₁.trans hc) (hd.trans hd₁b) := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_subintervalRestrict hc hd (subintervalRestrict hac₁ hd₁b x),
    ae_mono (restrict_Ioc_le hc hd) (coeFn_subintervalRestrict hac₁ hd₁b x),
    coeFn_subintervalRestrict (hac₁.trans hc) (hd.trans hd₁b) x] with θ h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢; rw [h1, h2, h3]

/-- Monotonicity of subinterval restriction norms under interval inclusion. -/
theorem norm_subintervalRestrict_mono {a b c₁ d₁ c₂ d₂ : ℝ}
    (hac₁ : a ≤ c₁) (hd₁b : d₁ ≤ b) (hc : c₁ ≤ c₂) (hd : d₂ ≤ d₁) (x : IntervalL2 a b) :
    ‖subintervalRestrict (hac₁.trans hc) (hd.trans hd₁b) x‖ ≤
      ‖subintervalRestrict hac₁ hd₁b x‖ := by
  rw [← subintervalRestrict_comp hac₁ hd₁b hc hd, ContinuousLinearMap.comp_apply]
  exact ((subintervalRestrict hc hd).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_subintervalRestrict_le hc hd))

end SubintervalOps

/-! ### 3. Truncated left- and right-translation contraction $C_0$-semigroups -/

section TranslationSemigroups

private lemma measurePreserving_add_right_Ioc (u v t : ℝ) :
    MeasurePreserving (fun θ : ℝ ↦ θ + t)
      (volume.restrict (Set.Ioc u v)) (volume.restrict (Set.Ioc (u + t) (v + t))) := by
  have hpre : (fun θ : ℝ ↦ θ + t) ⁻¹' Set.Ioc (u + t) (v + t) = Set.Ioc u v := by ext θ; simp
  rw [← hpre]; exact (measurePreserving_add_right volume t).restrict_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding (Set.Ioc (u + t) (v + t))

private lemma measurePreserving_sub_right_Ioc (u v t : ℝ) :
    MeasurePreserving (fun θ : ℝ ↦ θ - t)
      (volume.restrict (Set.Ioc u v)) (volume.restrict (Set.Ioc (u - t) (v - t))) := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right_Ioc u v (-t)

private lemma measurePreserving_one_sub_Ioc :
    MeasurePreserving (fun θ : ℝ ↦ 1 - θ)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hpre : (fun θ : ℝ ↦ 1 - θ) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ico 0 1 := by
    ext θ; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hres := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding (Set.Ioc (0 : ℝ) 1)
  rwa [hpre, Measure.restrict_congr_set Ico_ae_eq_Ioc] at hres

private def reflectMap : UnitIntervalL2 →ₗ[ℝ] UnitIntervalL2 :=
  mkLpLinearMap (fun x θ ↦ x (1 - θ))
    (fun x ↦ (Lp.memLp x).comp_measurePreserving measurePreserving_one_sub_Ioc)
    (fun x y ↦ measurePreserving_one_sub_Ioc.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add x y))
    (fun r x ↦ measurePreserving_one_sub_Ioc.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul r x))

private lemma reflectMap_involutive (x : UnitIntervalL2) : reflectMap (reflectMap x) = x := by
  have hcoe (y : UnitIntervalL2) : (reflectMap y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ y (1 - θ) :=
    MemLp.coeFn_toLp ((Lp.memLp y).comp_measurePreserving measurePreserving_one_sub_Ioc)
  apply Lp.ext
  filter_upwards [hcoe (reflectMap x),
    measurePreserving_one_sub_Ioc.quasiMeasurePreserving.ae_eq_comp (hcoe x)] with θ h1 h2
  simp only [Function.comp_apply] at h2; rw [h1, h2, sub_sub_cancel]

/-- Involutive isometric reflection `(unitIntervalReflect x) θ = x (1 - θ)` on `UnitIntervalL2`. -/
def unitIntervalReflect : UnitIntervalL2 ≃ₗᵢ[ℝ] UnitIntervalL2 where
  toLinearMap := reflectMap
  invFun := reflectMap
  left_inv := reflectMap_involutive
  right_inv := reflectMap_involutive
  norm_map' x := by
    change ‖((Lp.memLp x).comp_measurePreserving measurePreserving_one_sub_Ioc).toLp _‖ = ‖x‖
    rw [Lp.norm_toLp, Lp.norm_def]
    change (eLpNorm (x ∘ fun θ ↦ 1 - θ) 2 _).toReal = _
    rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable x) measurePreserving_one_sub_Ioc]

theorem coeFn_unitIntervalReflect (x : UnitIntervalL2) :
    (unitIntervalReflect x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] fun θ ↦ x (1 - θ) := by
  rw [unitIntervalReflect]
  exact MemLp.coeFn_toLp ((Lp.memLp x).comp_measurePreserving measurePreserving_one_sub_Ioc)

@[simp]
theorem unitIntervalReflect_symm : unitIntervalReflect.symm = unitIntervalReflect := by
  ext x; rw [unitIntervalReflect]; rfl

private def leftShiftRaw (t : ℝ≥0) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  if (t : ℝ) ≤ θ then f (θ - t) else 0

private lemma Ioc_zero_max_eq (t : ℝ≥0) :
    Set.Ioc (0 : ℝ) (max 0 (1 - (t : ℝ))) = Set.Ioc 0 (1 - (t : ℝ)) := by
  rcases le_total (0 : ℝ) (1 - t) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Set.Ioc_eq_empty (not_lt.mpr le_rfl), Set.Ioc_eq_empty (not_lt.mpr h)]

private lemma Ioc_min_one_eq (t : ℝ≥0) : Set.Ioc (min (t : ℝ) 1) 1 = Set.Ioc (t : ℝ) 1 := by
  rcases le_total (t : ℝ) 1 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Set.Ioc_eq_empty (not_lt.mpr le_rfl), Set.Ioc_eq_empty (not_lt.mpr h)]

private lemma restrict_Ioc_max_le (t : ℝ≥0) :
    (volume.restrict (Set.Ioc (0 : ℝ) (max 0 (1 - (t : ℝ)))) : Measure ℝ) ≤
      volume.restrict (Set.Ioc 0 1) :=
  restrict_Ioc_le le_rfl (max_le zero_le_one (sub_le_self 1 t.coe_nonneg))

private lemma measurePreserving_leftShift (t : ℝ≥0) :
    MeasurePreserving (fun θ : ℝ ↦ θ - (t : ℝ))
      (volume.restrict (Set.Ioc (t : ℝ) 1))
      (volume.restrict (Set.Ioc 0 (max 0 (1 - (t : ℝ))))) := by
  simpa only [sub_self, ← Ioc_zero_max_eq] using measurePreserving_sub_right_Ioc (t : ℝ) 1 (t : ℝ)

private lemma measurePreserving_rightShift (t : ℝ≥0) :
    MeasurePreserving (fun θ : ℝ ↦ θ + (t : ℝ))
      (volume.restrict (Set.Ioc 0 (1 - (t : ℝ)))) (volume.restrict (Set.Ioc (t : ℝ) 1)) := by
  simpa only [zero_add, sub_add_cancel] using
    measurePreserving_add_right_Ioc 0 (1 - (t : ℝ)) (t : ℝ)

private lemma ae_ite_le_eq_indicator_Ioc (t : ℝ≥0) (f : ℝ → ℝ) :
    (fun θ ↦ if (t : ℝ) ≤ θ then f θ else 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      (Set.Ioc (t : ℝ) 1).indicator f := by
  have hne : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), θ ≠ (t : ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (t : ℝ)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with θ hθ hneθ
  rcases lt_or_gt_of_ne hneθ with hlt | hgt
  · have hnot : ¬ (t : ℝ) ≤ θ := not_le.mpr hlt
    have hnotIoc : θ ∉ Set.Ioc (t : ℝ) 1 := fun h ↦ hnot h.1.le
    simp [hnot, Set.indicator_of_notMem hnotIoc]
  · have hm : θ ∈ Set.Ioc (t : ℝ) 1 := ⟨hgt, hθ.2⟩
    simp [hgt.le, Set.indicator_of_mem hm]

private lemma ae_ite_add_le_one_eq_indicator_Ioc (t : ℝ≥0) (f : ℝ → ℝ) :
    (fun θ ↦ if θ + (t : ℝ) ≤ 1 then f θ else 0) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      (Set.Ioc 0 (1 - (t : ℝ))).indicator f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hmem
  by_cases h : θ + (t : ℝ) ≤ 1
  · have hm : θ ∈ Set.Ioc (0 : ℝ) (1 - (t : ℝ)) := ⟨hmem.1, by linarith⟩
    simp [h, Set.indicator_of_mem hm]
  · have hm : θ ∉ Set.Ioc (0 : ℝ) (1 - (t : ℝ)) := fun h' ↦ h (by linarith [h'.2])
    simp [h, Set.indicator_of_notMem hm]

private lemma memLp_leftShiftRaw (t : ℝ≥0) (x : UnitIntervalL2) :
    MemLp (leftShiftRaw t x) 2 (volume.restrict (Set.Ioc 0 1)) := by
  refine MemLp.ae_eq (ae_ite_le_eq_indicator_Ioc t (fun θ ↦ x (θ - t))).symm ?_
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    restrict_Ioc_inter t.coe_nonneg le_rfl]
  exact ((Lp.memLp x).mono_measure (restrict_Ioc_max_le t)).comp_measurePreserving
    (measurePreserving_leftShift t)

private lemma eLpNorm_leftShiftRaw (t : ℝ≥0) (x : UnitIntervalL2) :
    eLpNorm (leftShiftRaw t x) 2 (volume.restrict (Set.Ioc 0 1)) =
      eLpNorm x 2 (volume.restrict (Set.Ioc 0 (max 0 (1 - (t : ℝ))))) := by
  change eLpNorm (fun θ ↦ if (t : ℝ) ≤ θ then x (θ - t) else 0) 2 _ = _
  rw [eLpNorm_congr_ae (ae_ite_le_eq_indicator_Ioc t (fun θ ↦ x (θ - t))),
    eLpNorm_indicator_Ioc_eq t.coe_nonneg le_rfl]
  change eLpNorm (x ∘ fun θ ↦ θ - (t : ℝ)) 2 _ = _
  exact eLpNorm_comp_measurePreserving
    ((Lp.aestronglyMeasurable x).mono_measure (restrict_Ioc_max_le t))
    (measurePreserving_leftShift t)

private lemma leftShiftRaw_congr_ae (t : ℝ≥0) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioc 0 1)] g) :
    leftShiftRaw t f =ᵐ[volume.restrict (Set.Ioc 0 1)] leftShiftRaw t g :=
  (ae_ite_le_eq_indicator_Ioc t (fun θ ↦ f (θ - t))).trans
    ((indicator_ae_eq_of_ae_restrict
      ((measurePreserving_leftShift t).quasiMeasurePreserving.ae_eq_comp
        (ae_mono (restrict_Ioc_max_le t) h))).trans
      (ae_ite_le_eq_indicator_Ioc t (fun θ ↦ g (θ - t))).symm)

private def leftShiftOp (t : ℝ≥0) : UnitIntervalL2 →L[ℝ] UnitIntervalL2 :=
  LinearMap.mkContinuous
    (mkLpLinearMap (fun x ↦ leftShiftRaw t x) (memLp_leftShiftRaw t)
      (fun x y ↦ by
        filter_upwards [leftShiftRaw_congr_ae t (Lp.coeFn_add x y)] with θ h
        rw [h]; simp only [leftShiftRaw]; split_ifs <;> simp)
      (fun r x ↦ by
        filter_upwards [leftShiftRaw_congr_ae t (Lp.coeFn_smul r x)] with θ h
        rw [h]; simp only [leftShiftRaw]; split_ifs <;> simp))
    1
    (fun x ↦ by
      rw [one_mul]; change ‖(memLp_leftShiftRaw t x).toLp (leftShiftRaw t x)‖ ≤ ‖x‖
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_leftShiftRaw]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
        (eLpNorm_mono_measure _ (restrict_Ioc_max_le t)))

private lemma coeFn_leftShiftOp (t : ℝ≥0) (x : UnitIntervalL2) :
    (leftShiftOp t x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] leftShiftRaw t x :=
  MemLp.coeFn_toLp (memLp_leftShiftRaw t x)

private lemma leftShiftOp_zero : leftShiftOp 0 = ContinuousLinearMap.id ℝ UnitIntervalL2 := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_leftShiftOp 0 x, ae_restrict_mem measurableSet_Ioc] with θ hθ hmem
  simp [hθ, leftShiftRaw, hmem.1.le]

private lemma leftShiftOp_add (s t : ℝ≥0) :
    leftShiftOp (s + t) = (leftShiftOp s).comp (leftShiftOp t) := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_leftShiftOp (s + t) x, coeFn_leftShiftOp s (leftShiftOp t x),
    leftShiftRaw_congr_ae s (coeFn_leftShiftOp t x)] with θ h1 h2 h3
  simp only [ContinuousLinearMap.comp_apply] at h2 ⊢; rw [h1, h2, h3]
  by_cases hs : (s : ℝ) ≤ θ
  · by_cases ht : (t : ℝ) ≤ θ - s
    · simp [leftShiftRaw, hs, ht, show (s : ℝ) + t ≤ θ by linarith, sub_sub]
    · simp [leftShiftRaw, hs, ht, show ¬ (s : ℝ) + t ≤ θ by linarith]
  · simp [leftShiftRaw, hs, show ¬ (s : ℝ) + t ≤ θ by linarith [t.coe_nonneg]]

private lemma dense_compactSupport_continuous :
    Dense {x : UnitIntervalL2 |
      ∃ g : ℝ → ℝ, HasCompactSupport g ∧ Continuous g ∧
        (x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] g} := by
  rw [Metric.dense_iff]; intro x ε hε
  let f : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (x : ℝ → ℝ)
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr (Lp.memLp x)
  obtain ⟨g, hgsupp, hgeLp, hgcont, hgmem⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (ε := ENNReal.ofReal (ε / 2)) ENNReal.coe_ne_top
    (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
  have hgmem_res : MemLp g 2 (volume.restrict (Set.Ioc 0 1)) :=
    hgmem.mono_measure Measure.restrict_le_self
  refine ⟨hgmem_res.toLp g, ?_, ⟨g, hgsupp, hgcont, MemLp.coeFn_toLp hgmem_res⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, Lp.norm_def]
  have hsub : ((x - hgmem_res.toLp g : UnitIntervalL2) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc 0 1)] f - g := by
    filter_upwards [Lp.coeFn_sub x (hgmem_res.toLp g), MemLp.coeFn_toLp hgmem_res,
      ae_restrict_mem measurableSet_Ioc] with θ h1 h2 hmem
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]; simp [f, Set.indicator_of_mem hmem]
  rw [eLpNorm_congr_ae hsub]
  have hle : (eLpNorm (f - g) 2 (volume.restrict (Set.Ioc 0 1))).toReal ≤ ε / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hgeLp)).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  linarith

private lemma leftShiftOp_continuousAt_zero_of_compactSupport {x : UnitIntervalL2}
    {g : ℝ → ℝ} (hgsupp : HasCompactSupport g) (hgcont : Continuous g)
    (hxg : (x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] g) :
    ContinuousAt (fun t : ℝ≥0 ↦ leftShiftOp t x) 0 := by
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨M, hM⟩ := hgsupp.exists_bound_of_continuous hgcont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
    (hgsupp.uniformContinuous_of_continuous hgcont) (ε / 2) (by linarith)
  set δ₂ : ℝ := ε ^ 2 / (4 * (M ^ 2 + 1))
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (by positivity), fun t ht ↦ ?_⟩
  rw [leftShiftOp_zero, ContinuousLinearMap.id_apply, dist_eq_norm]
  have ht_lt : (t : ℝ) < min δ₁ δ₂ := by
    simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht
  have hsq : ‖leftShiftOp t x - x‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun θ ↦ ⟪(leftShiftOp t x - x) θ, (leftShiftOp t x - x) θ⟫) =ᵐ[
        volume.restrict (Set.Ioc (0 : ℝ) 1)] fun θ ↦ (leftShiftRaw t g θ - g θ) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (leftShiftOp t x) x, coeFn_leftShiftOp t x,
        leftShiftRaw_congr_ae t hxg, hxg] with θ hsub hL hLg hg
      simp only [RCLike.inner_apply, conj_trivial]; rw [hsub, Pi.sub_apply, hL, hLg, hg, sq]
    have hconst : IntegrableOn (fun _ : ℝ ↦ (ε / 2) ^ 2) (Set.Ioc 0 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hind : IntegrableOn
        ((Set.Ioc (0 : ℝ) (min (t : ℝ) 1)).indicator (fun _ ↦ M ^ 2)) (Set.Ioc 0 1) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
    rw [integral_congr_ae hae]
    calc ∫ θ in Set.Ioc (0 : ℝ) 1, (leftShiftRaw t g θ - g θ) ^ 2
        ≤ ∫ θ in Set.Ioc (0 : ℝ) 1,
            ((Set.Ioc (0 : ℝ) (min (t : ℝ) 1)).indicator (fun _ ↦ M ^ 2) θ + (ε / 2) ^ 2) := by
          refine setIntegral_mono_on
            ((L2.integrable_inner (𝕜 := ℝ) (leftShiftOp t x - x) (leftShiftOp t x - x)).congr hae)
            (hind.add hconst) measurableSet_Ioc fun θ hθ ↦ ?_
          simp only [leftShiftRaw]; split_ifs with hle
          · have hdist : dist (θ - (t : ℝ)) θ < δ₁ := by
              simpa [Real.dist_eq, abs_of_nonneg t.coe_nonneg] using
                ht_lt.trans_le (min_le_left _ _)
            have hsq' : (g (θ - t) - g θ) ^ 2 ≤ (ε / 2) ^ 2 :=
              sq_abs (g (θ - t) - g θ) ▸ pow_le_pow_left₀ (abs_nonneg _) (hδ₁ hdist).le 2
            linarith [Set.indicator_nonneg (s := Set.Ioc (0 : ℝ) (min (t : ℝ) 1))
              (fun _ _ ↦ sq_nonneg M) θ]
          · have hmem : θ ∈ Set.Ioc (0 : ℝ) (min (t : ℝ) 1) :=
              ⟨hθ.1, le_min (not_le.mp hle).le hθ.2⟩
            have hsq' : (g θ) ^ 2 ≤ M ^ 2 :=
              sq_abs (g θ) ▸ pow_le_pow_left₀ (abs_nonneg _)
                (by simpa [Real.norm_eq_abs] using hM θ) 2
            simp only [zero_sub, neg_sq, Set.indicator_of_mem hmem]; linarith [sq_nonneg (ε / 2)]
      _ = min (t : ℝ) 1 * M ^ 2 + (ε / 2) ^ 2 := by
          rw [integral_add hind hconst, integral_indicator measurableSet_Ioc,
            restrict_Ioc_inter le_rfl (min_le_right _ _),
            setIntegral_const_Ioc (le_min t.coe_nonneg zero_le_one),
            setIntegral_const_Ioc zero_le_one]; ring
      _ < ε ^ 2 := by
          have h1 := min_le_left (t : ℝ) 1
          have h2 : (t : ℝ) * (M ^ 2 + 1) < δ₂ * (M ^ 2 + 1) :=
            mul_lt_mul_of_pos_right (ht_lt.trans_le (min_le_right _ _)) (by positivity)
          have heq : δ₂ * (M ^ 2 + 1) + (ε / 2) ^ 2 = ε ^ 2 / 2 := by
            dsimp only [δ₂]; field_simp [show (M ^ 2 + 1 : ℝ) ≠ 0 by positivity]; ring
          nlinarith [t.coe_nonneg, sq_nonneg M, sq_pos_of_pos hε]
  nlinarith [norm_nonneg (leftShiftOp t x - x)]

/-- Truncated left-translation (inflow) contraction $C_0$-semigroup on `UnitIntervalL2`. -/
def leftTranslationSemigroup : ContractionSemigroup UnitIntervalL2 where
  toFun := leftShiftOp
  map_zero' := leftShiftOp_zero
  map_add' := leftShiftOp_add
  continuousAt_zero' := continuousAt_zero_of_dense leftShiftOp_zero
    ⟨1, zero_lt_one, 1, fun _ _ ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
    dense_compactSupport_continuous
    (fun _ ⟨_, hgsupp, hgcont, hxg⟩ ↦
      leftShiftOp_continuousAt_zero_of_compactSupport hgsupp hgcont hxg)
  contracting _ := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise a.e. action of `leftTranslationSemigroup`. -/
theorem coeFn_leftTranslation (t : ℝ≥0) (x : UnitIntervalL2) :
    (leftTranslationSemigroup t x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ if (t : ℝ) ≤ θ then x (θ - t) else 0 := by
  rw [leftTranslationSemigroup]; exact coeFn_leftShiftOp t x

/-- Contraction bound for `leftTranslationSemigroup`. -/
theorem norm_leftTranslation_le (t : ℝ≥0) (x : UnitIntervalL2) :
    ‖leftTranslationSemigroup t x‖ ≤ ‖x‖ :=
  ((leftTranslationSemigroup t).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (leftTranslationSemigroup.contracting t))

/-- Exact squared norm formula: `‖T(t) x‖² = ∫_{Ioc 0 (max 0 (1 - t))} x(θ)²`. -/
theorem norm_leftTranslation_sq (t : ℝ≥0) (x : UnitIntervalL2) :
    ‖leftTranslationSemigroup t x‖ ^ 2 =
      ∫ θ in Set.Ioc (0 : ℝ) (max 0 (1 - (t : ℝ))), (x θ) ^ 2 := by
  have h1 : ‖leftTranslationSemigroup t x‖ =
      ‖subintervalRestrict le_rfl (max_le zero_le_one (sub_le_self 1 t.coe_nonneg)) x‖ := by
    rw [leftTranslationSemigroup, Lp.norm_def]; change (eLpNorm (leftShiftOp t x) 2 _).toReal = _
    rw [eLpNorm_congr_ae (coeFn_leftShiftOp t x), eLpNorm_leftShiftRaw,
      Lp.norm_def, eLpNorm_congr_ae (coeFn_subintervalRestrict le_rfl _ x)]
  rw [h1, norm_subintervalRestrict_sq]

/-- Nilpotency of `leftTranslationSemigroup`: `T(t) = 0` for all `t ≥ 1`. -/
theorem leftTranslationSemigroup_eq_zero_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    leftTranslationSemigroup t = 0 := by
  apply ContinuousLinearMap.ext; intro x
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  rw [norm_leftTranslation_sq, max_eq_left (by have : (1 : ℝ) ≤ t := ht; linarith),
    Set.Ioc_self, setIntegral_empty]

/-- Truncated right-translation (outflow) contraction $C_0$-semigroup on `UnitIntervalL2`,
defined as isometric reflection conjugation of `leftTranslationSemigroup` along `θ ↦ 1 - θ`. -/
def rightTranslationSemigroup : ContractionSemigroup UnitIntervalL2 :=
  leftTranslationSemigroup.similarIsometry unitIntervalReflect

/-- Pointwise a.e. action of `rightTranslationSemigroup`. -/
theorem coeFn_rightTranslation (t : ℝ≥0) (x : UnitIntervalL2) :
    (rightTranslationSemigroup t x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun θ ↦ if θ + (t : ℝ) ≤ 1 then x (θ + t) else 0 := by
  have happ : rightTranslationSemigroup t x =
      unitIntervalReflect (leftTranslationSemigroup t (unitIntervalReflect x)) := by
    rw [rightTranslationSemigroup, ContractionSemigroup.similarIsometry_apply_apply,
      unitIntervalReflect_symm]
  rw [happ]
  have hL : (leftTranslationSemigroup t (unitIntervalReflect x) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc 0 1)] fun u ↦ if (t : ℝ) ≤ u then x (1 - (u - t)) else 0 :=
    (coeFn_leftTranslation t (unitIntervalReflect x)).trans
      (leftShiftRaw_congr_ae t (coeFn_unitIntervalReflect x))
  filter_upwards [coeFn_unitIntervalReflect (leftTranslationSemigroup t (unitIntervalReflect x)),
    measurePreserving_one_sub_Ioc.quasiMeasurePreserving.ae_eq_comp hL] with θ h1 h2
  simp only [Function.comp_apply] at h2; rw [h1, h2]
  split_ifs <;> first | exact congrArg (x : ℝ → ℝ) (by ring) | linarith

/-- Contraction bound for `rightTranslationSemigroup`. -/
theorem norm_rightTranslation_le (t : ℝ≥0) (x : UnitIntervalL2) :
    ‖rightTranslationSemigroup t x‖ ≤ ‖x‖ :=
  ((rightTranslationSemigroup t).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (rightTranslationSemigroup.contracting t))

/-! ### 4. Exact adjoint, composition, and shifted-subinterval norm identities -/

/-- `rightTranslationSemigroup t` is the Hilbert-space adjoint of `leftTranslationSemigroup t`. -/
@[simp]
theorem adjoint_leftTranslation (t : ℝ≥0) :
    ContinuousLinearMap.adjoint (leftTranslationSemigroup t) = rightTranslationSemigroup t := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro y x
  rw [real_inner_comm (leftTranslationSemigroup t x) y, L2.inner_def, L2.inner_def]
  have hL : ∫ θ in Set.Ioc (0 : ℝ) 1, ⟪leftTranslationSemigroup t x θ, y θ⟫ =
      ∫ θ in Set.Ioc (t : ℝ) 1, x (θ - t) * y θ := by
    rw [← restrict_Ioc_inter t.coe_nonneg le_rfl]
    conv_rhs => rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [(coeFn_leftTranslation t x).trans
      (ae_ite_le_eq_indicator_Ioc t (fun θ ↦ x (θ - t)))] with θ hθ
    rw [hθ, RCLike.inner_apply, conj_trivial]
    by_cases hm : θ ∈ Set.Ioc (t : ℝ) 1 <;> simp [hm, mul_comm]
  have hR : ∫ u in Set.Ioc (0 : ℝ) 1, ⟪rightTranslationSemigroup t y u, x u⟫ =
      ∫ u in Set.Ioc (0 : ℝ) (1 - (t : ℝ)), x u * y (u + t) := by
    rw [← restrict_Ioc_inter le_rfl (sub_le_self 1 t.coe_nonneg)]
    conv_rhs => rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [(coeFn_rightTranslation t y).trans
      (ae_ite_add_le_one_eq_indicator_Ioc t (fun u ↦ y (u + t)))] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial]
    by_cases hm : u ∈ Set.Ioc (0 : ℝ) (1 - (t : ℝ)) <;> simp [hm]
  rw [hL, hR]
  simpa [add_sub_cancel_right] using
    (measurePreserving_rightShift t).integral_comp
      (MeasurableEquiv.addRight (t : ℝ)).measurableEmbedding (fun θ ↦ x (θ - t) * y θ)

/-- `leftTranslationSemigroup t` is the Hilbert-space adjoint of `rightTranslationSemigroup t`. -/
@[simp]
theorem adjoint_rightTranslation (t : ℝ≥0) :
    ContinuousLinearMap.adjoint (rightTranslationSemigroup t) = leftTranslationSemigroup t := by
  rw [← adjoint_leftTranslation t, ContinuousLinearMap.adjoint_adjoint]

/-- Exact composition identity: `T(t) ∘ T*(t) = subintervalProj (Set.Ioc (min t 1) 1)`. -/
theorem leftTranslation_comp_rightTranslation (t : ℝ≥0) :
    (leftTranslationSemigroup t).comp (rightTranslationSemigroup t) =
      subintervalProj (Set.Ioc (min (t : ℝ) 1) 1) measurableSet_Ioc := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  filter_upwards [coeFn_leftTranslation t (rightTranslationSemigroup t x),
    leftShiftRaw_congr_ae t (coeFn_rightTranslation t x),
    coeFn_subintervalProj (Set.Ioc (min (t : ℝ) 1) 1) measurableSet_Ioc x,
    ae_ite_le_eq_indicator_Ioc t (x : ℝ → ℝ), ae_restrict_mem measurableSet_Ioc]
    with θ h1 h2 h3 h4 hmem
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢; dsimp only [leftShiftRaw] at h2
  rw [h1, h2, h3, Ioc_min_one_eq t, ← h4]
  by_cases h : (t : ℝ) ≤ θ <;> simp [h, hmem.2]

/-- Pointwise a.e. action of `T(t) (T*(t) x)`: `θ ↦ if t ≤ θ then x θ else 0`. -/
theorem coeFn_leftTranslation_rightTranslation (t : ℝ≥0) (x : UnitIntervalL2) :
    (leftTranslationSemigroup t (rightTranslationSemigroup t x) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc 0 1)] fun θ ↦ if (t : ℝ) ≤ θ then x θ else 0 := by
  rw [← ContinuousLinearMap.comp_apply, leftTranslation_comp_rightTranslation]
  filter_upwards [coeFn_subintervalProj (Set.Ioc (min (t : ℝ) 1) 1) measurableSet_Ioc x,
    ae_ite_le_eq_indicator_Ioc t (x : ℝ → ℝ)] with θ h1 h2
  rw [h1, Ioc_min_one_eq t, ← h2]

/-- Exact squared norm formula: `‖T*(t) x‖² = ∫_{Ioc (min t 1) 1} x(θ)²`. -/
theorem norm_rightTranslation_sq (t : ℝ≥0) (x : UnitIntervalL2) :
    ‖rightTranslationSemigroup t x‖ ^ 2 = ∫ θ in Set.Ioc (min (t : ℝ) 1) 1, (x θ) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_rightTranslation, ← ContinuousLinearMap.comp_apply,
    leftTranslation_comp_rightTranslation, inner_subintervalProj_self,
    restrict_Ioc_inter (le_min t.coe_nonneg zero_le_one) le_rfl]

/-- Nilpotency of `rightTranslationSemigroup`: `T*(t) = 0` for all `t ≥ 1`. -/
theorem rightTranslationSemigroup_eq_zero_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) :
    rightTranslationSemigroup t = 0 := by
  apply ContinuousLinearMap.ext; intro x
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  rw [norm_rightTranslation_sq, min_eq_right (show (1 : ℝ) ≤ t from ht),
    Set.Ioc_self, setIntegral_empty]

/-- Exact composition identity: `T*(t) ∘ T(t) = subintervalProj (Set.Ioc 0 (max 0 (1 - t)))`. -/
theorem rightTranslation_comp_leftTranslation (t : ℝ≥0) :
    (rightTranslationSemigroup t).comp (leftTranslationSemigroup t) =
      subintervalProj (Set.Ioc 0 (max 0 (1 - (t : ℝ)))) measurableSet_Ioc := by
  apply ContinuousLinearMap.ext; intro x; apply Lp.ext
  have hcomp : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      θ ∈ Set.Ioc (0 : ℝ) (1 - (t : ℝ)) → leftTranslationSemigroup t x (θ + t) =
        if (t : ℝ) ≤ θ + t then x (θ + t - t) else 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp
      ((measurePreserving_rightShift t).quasiMeasurePreserving.ae_eq_comp
        (ae_mono (restrict_Ioc_le t.coe_nonneg le_rfl) (coeFn_leftTranslation t x))))
  filter_upwards [coeFn_rightTranslation t (leftTranslationSemigroup t x), hcomp,
    coeFn_subintervalProj (Set.Ioc 0 (max 0 (1 - (t : ℝ)))) measurableSet_Ioc x,
    ae_ite_add_le_one_eq_indicator_Ioc t (x : ℝ → ℝ), ae_restrict_mem measurableSet_Ioc]
    with θ h1 h2 h3 h4 hmem
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢; rw [h1, h3, Ioc_zero_max_eq, ← h4]
  split_ifs with h
  · rw [h2 ⟨hmem.1, by linarith⟩]; simp [show (t : ℝ) ≤ θ + t by linarith [hmem.1]]
  · rfl

/-- Shifted-subinterval norm identity for `leftTranslationSemigroup` when `t ≤ c` and `d ≤ 1`. -/
theorem norm_subintervalRestrict_leftTranslation {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ c) (x : UnitIntervalL2) :
    ‖subintervalRestrict hc hd (leftTranslationSemigroup t x)‖ =
      ‖subintervalRestrict (sub_nonneg.mpr ht) ((sub_le_self d t.coe_nonneg).trans hd) x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_subintervalRestrict_sq, norm_subintervalRestrict_sq]
  trans ∫ θ in Set.Ioc c d, (x (θ - t)) ^ 2
  · refine integral_congr_ae ?_
    filter_upwards [ae_mono (restrict_Ioc_le hc hd) (coeFn_leftTranslation t x),
      ae_restrict_mem measurableSet_Ioc] with θ hθ hmem; simp [hθ, ht.trans hmem.1.le]
  · exact (measurePreserving_sub_right_Ioc c d (t : ℝ)).integral_comp
      (MeasurableEquiv.subRight (t : ℝ)).measurableEmbedding (fun u ↦ (x u) ^ 2)

/-- Monotonicity corollary: `‖R_{c,d}(T(t) x)‖ ≤ ‖R_{c - t, d} x‖` when `t ≤ c` and `d ≤ 1`. -/
theorem norm_subintervalRestrict_leftTranslation_le {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ c) (x : UnitIntervalL2) :
    ‖subintervalRestrict hc hd (leftTranslationSemigroup t x)‖ ≤
      ‖subintervalRestrict (sub_nonneg.mpr ht) hd x‖ := by
  rw [norm_subintervalRestrict_leftTranslation hc hd ht x]
  exact norm_subintervalRestrict_mono (sub_nonneg.mpr ht) hd le_rfl (sub_le_self d t.coe_nonneg) x

/-- Shifted-subinterval norm identity for `rightTranslationSemigroup` when `t ≤ 1 - d`. -/
theorem norm_subintervalRestrict_rightTranslation {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 - d) (x : UnitIntervalL2) :
    ‖subintervalRestrict hc hd (rightTranslationSemigroup t x)‖ =
      ‖subintervalRestrict (add_nonneg hc t.coe_nonneg) (le_sub_iff_add_le'.mp ht) x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_subintervalRestrict_sq, norm_subintervalRestrict_sq]
  trans ∫ θ in Set.Ioc c d, (x (θ + t)) ^ 2
  · refine integral_congr_ae ?_
    filter_upwards [ae_mono (restrict_Ioc_le hc hd) (coeFn_rightTranslation t x),
      ae_restrict_mem measurableSet_Ioc] with θ hθ hmem
    simp [hθ, show θ + (t : ℝ) ≤ 1 by linarith [hmem.2]]
  · exact (measurePreserving_add_right_Ioc c d (t : ℝ)).integral_comp
      (MeasurableEquiv.addRight (t : ℝ)).measurableEmbedding (fun u ↦ (x u) ^ 2)

/-! ### 5. Weighted integrated Gramian Tonelli identity -/

/-- Weighted integrated Gramian Tonelli identity for `rightTranslationSemigroup`: for `0 ≤ t`,
`w` interval-integrable on `[0, t]`, and `x : UnitIntervalL2`,
`∫ s in 0..t, w s * ‖T*(s) x‖² = ∫ θ in Ioc 0 1, (∫ s in 0..min t θ, w s) * x(θ)²`. -/
theorem integral_mul_norm_rightTranslation_sq {t : ℝ} (ht : 0 ≤ t) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 t) (x : UnitIntervalL2) :
    ∫ s in (0 : ℝ)..t, w s * ‖rightTranslationSemigroup (Real.toNNReal s) x‖ ^ 2 =
      ∫ θ in Set.Ioc (0 : ℝ) 1, (∫ s in (0 : ℝ)..min t θ, w s) * (x θ) ^ 2 := by
  let μs : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let μθ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let F : ℝ → ℝ → ℝ := fun s θ ↦ A.indicator (fun p : ℝ × ℝ ↦ w p.1 * (x p.2) ^ 2) (s, θ)
  have hx_int : Integrable (fun θ ↦ (x θ) ^ 2) μθ :=
    (L2.integrable_inner (𝕜 := ℝ) x x).congr (.of_forall fun _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, sq])
  have hswap := integral_integral_swap (f := F)
    ((hw.1.mul_prod hx_int).indicator (measurableSet_le measurable_fst measurable_snd))
  have hLHS : ∫ s in (0 : ℝ)..t, w s * ‖rightTranslationSemigroup (Real.toNNReal s) x‖ ^ 2 =
      ∫ s, (∫ θ, F s θ ∂μθ) ∂μs := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [norm_rightTranslation_sq, Ioc_min_one_eq s.toNNReal, Real.coe_toNNReal s hs.1.le,
      ← integral_const_mul, ← restrict_Ioc_inter hs.1.le le_rfl,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_ite_le_eq_indicator_Ioc s.toNNReal (fun θ ↦ w s * (x θ) ^ 2)] with θ hθ
    rw [Real.coe_toNNReal s hs.1.le] at hθ; rw [← hθ]; rfl
  have hRHS : ∫ θ, (∫ s, F s θ ∂μs) ∂μθ =
      ∫ θ in Set.Ioc (0 : ℝ) 1, (∫ s in (0 : ℝ)..min t θ, w s) * (x θ) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    rw [intervalIntegral.integral_of_le (le_min ht hθ.1.le), ← integral_mul_const,
      ← restrict_Ioc_inter le_rfl (min_le_left t θ)]
    conv_rhs => rw [← integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    by_cases hle : s ≤ θ
    · have hm : s ∈ Set.Ioc (0 : ℝ) (min t θ) := ⟨hs.1, le_min hs.2 hle⟩
      simp [F, A, hle, Set.indicator_of_mem hm]
    · simp [F, A, hle]
  exact hLHS.trans (hswap.trans hRHS)

/-- Unweighted integrated Gramian Tonelli identity:
`∫ s in 0..t, ‖T*(s) x‖² = ∫ θ in Ioc 0 1, min t θ * x(θ)²`. -/
theorem integral_norm_rightTranslation_sq {t : ℝ} (ht : 0 ≤ t) (x : UnitIntervalL2) :
    ∫ s in (0 : ℝ)..t, ‖rightTranslationSemigroup (Real.toNNReal s) x‖ ^ 2 =
      ∫ θ in Set.Ioc (0 : ℝ) 1, min t θ * (x θ) ^ 2 := by
  simpa only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using
    integral_mul_norm_rightTranslation_sq ht (w := fun _ ↦ (1 : ℝ)) intervalIntegrable_const x

/-! ### 6. Nontrivial constant-`1` witness -/

/-- The constant-`1` element of `UnitIntervalL2`. -/
def unitIntervalConstOne : UnitIntervalL2 := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Pointwise a.e. equality for `unitIntervalConstOne`. -/
theorem coeFn_unitIntervalConstOne :
    (unitIntervalConstOne : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 1)] fun _ ↦ 1 := by
  rw [unitIntervalConstOne]; exact MemLp.coeFn_toLp (memLp_const (1 : ℝ))

/-- `unitIntervalConstOne` has unit norm in `UnitIntervalL2`. -/
@[simp]
theorem norm_unitIntervalConstOne : ‖unitIntervalConstOne‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  trans ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ)
  · refine integral_congr_ae ?_; filter_upwards [coeFn_unitIntervalConstOne] with θ hθ; simp [hθ]
  · rw [setIntegral_const_Ioc zero_le_one]; norm_num

/-- Nontrivial squared-norm witness at `t = 1 / 2`: `‖T(1/2) (T*(1/2) 1)‖² = 1 / 2`. -/
theorem norm_sq_leftTranslation_rightTranslation_half_constOne :
    ‖leftTranslationSemigroup (1 / 2)
      (rightTranslationSemigroup (1 / 2) unitIntervalConstOne)‖ ^ 2 = 1 / 2 := by
  rw [← ContinuousLinearMap.comp_apply, leftTranslation_comp_rightTranslation,
    norm_subintervalProj_sq, show min ((1 / 2 : ℝ≥0) : ℝ) 1 = 1 / 2 by norm_num,
    restrict_Ioc_inter (by norm_num) le_rfl]
  trans ∫ _ in Set.Ioc (1 / 2 : ℝ) 1, (1 : ℝ)
  · refine integral_congr_ae ?_
    filter_upwards [ae_mono (restrict_Ioc_le (by norm_num) le_rfl) coeFn_unitIntervalConstOne]
      with θ hθ; simp [hθ]
  · rw [setIntegral_const_Ioc (by norm_num)]; norm_num

/-- Non-vanishing witness: `T(1/2) (T*(1/2) 1) ≠ 0` in `UnitIntervalL2`. -/
theorem leftTranslation_rightTranslation_half_constOne_ne_zero :
    leftTranslationSemigroup (1 / 2)
      (rightTranslationSemigroup (1 / 2) unitIntervalConstOne) ≠ 0 := by
  intro h; have hsq := norm_sq_leftTranslation_rightTranslation_half_constOne
  rw [h, norm_zero, zero_pow two_ne_zero] at hsq; norm_num at hsq

end TranslationSemigroups

end PaperLib.Semigroups

end
