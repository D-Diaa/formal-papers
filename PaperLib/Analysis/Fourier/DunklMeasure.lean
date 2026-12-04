/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Finite Root Systems, Deformed Dunkl Measures, and Radial Polar Scaling

Finite Euclidean root systems, reflection groups, invariant multiplicity functions, and the
`(k, a)`-deformed Dunkl measure `dμ_{k,a}(x) = ‖x‖^{a - 2} ∏_{α ∈ R} |⟪α, x⟫|^{k(α)} dx` on a
finite-dimensional real inner product space `E` (matching the radial polar Jacobian
`r^{2⟨k⟩ + d + a - 3} dr` of Ben Saïd–Kobayashi–Ørsted and Johansen).

## Main declarations

* `MeasureTheory.RootSystem`: a finite root system `R : Finset E` in a real inner product
  space `E`, closed under negation and hyperplane reflections `(ℝ ∙ α)ᗮ.reflection`, not
  containing `0`.
* `MeasureTheory.RootSystem.rootReflection`,
  `MeasureTheory.RootSystem.reflectionGroup`,
  `MeasureTheory.RootSystem.IsReflectionInvariant`,
  `MeasureTheory.RootSystem.IsMultiplicity`,
  `MeasureTheory.RootSystem.multiplicityIndex`: root reflections, reflection-group
  invariance, nonnegative reflection-invariant multiplicity functions, and
  `⟨k⟩ = (∑_{α ∈ R} k α) / 2`.
* `MeasureTheory.dunklRootWeight`, `MeasureTheory.dunklDeformedDensity`,
  `MeasureTheory.dunklMeasure`, `MeasureTheory.dunklHomogeneousDim`,
  `MeasureTheory.dunklAngularMass`: the reflection-invariant Dunkl root weight `v_k`,
  `(k, a)`-deformed density `‖x‖^{a - 2} v_k(x)`, deformed Dunkl measure `μ_{k,a}`, homogeneous
  dimension `2⟨k⟩ + dim_ℝ E + a - 2`, and unit-sphere angular mass `∫_{S(0,1)} v_k(u) dσ(u)`.
* `MeasureTheory.dunklMeasure_map_reflection`, `MeasureTheory.dunklMeasure_rootHyperplaneUnion`,
  `MeasureTheory.dunklMeasure_restrict_compl_rootHyperplaneUnion`: orthogonal reflection invariance
  of `μ_{k,a}` and full measure of the regular Weyl chamber complement.
* `MeasureTheory.lintegral_dunklMeasure_polar`, `MeasureTheory.dunklAngularMass_pos`,
  `MeasureTheory.dunklAngularMass_lt_top`, `MeasureTheory.dunklMeasure_closedBall`,
  `MeasureTheory.dunklMeasure_ball`, `MeasureTheory.isLocallyFiniteMeasure_dunklMeasure`,
  `MeasureTheory.sigmaFinite_dunklMeasure`, `MeasureTheory.dunklMeasure_ball_eq_top_of_nonpos`:
  polar disintegration on `[Nontrivial E]`, strict positivity and finiteness of the angular mass,
  exact ball volume `(ω_k / d_{k,a}) r^{d_{k,a}}` when `0 < d_{k,a}`, local finiteness /
  `σ`-finiteness, and singular blow-up `μ_{k,a}(ball 0 r) = ⊤` when `d_{k,a} ≤ 0`.
* `MeasureTheory.dunklMeasure_norm_rpow_neg_ge`,
  `MeasureTheory.weakLevelBound_norm_rpow_neg_dunklMeasure`,
  `MeasureTheory.weakLevelBound_norm_rpow_neg_eq_top_of_ne`: exact level-set measure and critical
  weak-type bound for `ξ ↦ ‖ξ‖^{-γ}`, paired with sharpness divergence whenever `θ ≠ γ / d_{k,a}`.
* `MeasureTheory.RootSystem.rankOne`, `MeasureTheory.dunklAngularMass_rankOne`,
  `MeasureTheory.dunklMeasure_ball_rankOne`,
  `MeasureTheory.integral_exp_neg_norm_rpow_dunklMeasure`: concrete nonempty rank-one root system
  `{±e₀}` on `EuclideanSpace ℝ (Fin 1)` and exact radial Gamma evaluation of
  `∫ exp(-b ‖x‖^a) dμ_{k,a}(x)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Finite Euclidean Root Systems and Invariant Multiplicity Functions -/

/-- A finite Euclidean root system in a real inner product space `E`: a finite subset
`R : Finset E` not containing `0`, closed under negation and under orthogonal reflection
`(ℝ ∙ α)ᗮ.reflection` across the hyperplane orthogonal to each root `α ∈ R`. The empty root
system `∅` is included and corresponds to the purely radial (`k ≡ 0`) case. -/
structure RootSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The finite set of roots in `E`. -/
  roots : Finset E
  /-- Zero is never a root. -/
  zero_notMem : (0 : E) ∉ roots
  /-- Closure under negation: `-α ∈ R` whenever `α ∈ R`. -/
  neg_mem : ∀ ⦃α : E⦄, α ∈ roots → -α ∈ roots
  /-- Closure under root reflections: `(ℝ ∙ α)ᗮ.reflection β ∈ R` for all `α, β ∈ R`. -/
  reflection_mem : ∀ ⦃α : E⦄, α ∈ roots → ∀ ⦃β : E⦄, β ∈ roots →
    (Submodule.span ℝ {α})ᗮ.reflection β ∈ roots

namespace RootSystem

section GeneralInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extensionality for `RootSystem`: two root systems with the same `roots` finset are
equal. -/
@[ext]
theorem ext {R₁ R₂ : RootSystem E} (h : R₁.roots = R₂.roots) : R₁ = R₂ := by
  cases R₁; cases R₂; cases h; rfl

/-- Every root in `R.roots` is nonzero. -/
theorem ne_zero_of_mem (R : RootSystem E) {α : E} (hα : α ∈ R.roots) : α ≠ 0 :=
  fun h ↦ R.zero_notMem (h ▸ hα)

/-- Every root in `R.roots` has strictly positive norm. -/
theorem norm_pos_of_mem (R : RootSystem E) {α : E} (hα : α ∈ R.roots) : 0 < ‖α‖ :=
  norm_pos_iff.mpr (R.ne_zero_of_mem hα)

variable (E) in
/-- The empty root system `∅` on `E` (recovering classical radial / Euclidean analysis). -/
def empty : RootSystem E where
  roots := ∅
  zero_notMem := Finset.notMem_empty 0
  neg_mem := fun _ h ↦ absurd h (Finset.notMem_empty _)
  reflection_mem := fun _ h _ _ ↦ absurd h (Finset.notMem_empty _)

variable (E) in
@[simp, grind =]
theorem empty_roots : (empty E).roots = ∅ := rfl

/-- Orthogonal reflection `r_α : E ≃ₗᵢ[ℝ] E` across `(ℝ ∙ α)ᗮ`. -/
def rootReflection (α : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {α})ᗮ.reflection

/-- Definitional unfolding of `rootReflection`. -/
theorem rootReflection_def (α : E) :
    rootReflection α = (Submodule.span ℝ {α})ᗮ.reflection := rfl

/-- Explicit inner-product formula `r_α(x) = x - (2 * (⟪α, x⟫ / ‖α‖ ^ 2)) • α`. -/
theorem rootReflection_apply (α x : E) :
    rootReflection α x = x - (2 * (⟪α, x⟫ / ‖α‖ ^ 2)) • α :=
  TauCeti.reflection_orthogonal_singleton_apply_div_norm_sq α x

/-- Root reflection is an involution: `r_α (r_α x) = x`. -/
@[simp, grind =]
theorem rootReflection_involutive (α x : E) :
    rootReflection α (rootReflection α x) = x :=
  Submodule.reflection_reflection _ x

/-- Root reflection sends `α` to `-α`. -/
@[simp, grind =]
theorem rootReflection_self (α : E) :
    rootReflection α α = -α :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg α

/-- Root reflection across `-α` coincides with root reflection across `α`. -/
@[simp, grind =]
theorem rootReflection_neg (α : E) :
    rootReflection (-α) = rootReflection α := by
  ext x
  have hscalar : 2 * (-⟪α, x⟫ / ‖α‖ ^ 2) = -(2 * (⟪α, x⟫ / ‖α‖ ^ 2)) := by ring
  simp [rootReflection_apply, hscalar, neg_smul, sub_eq_add_neg]

/-- Root reflection acts as a bijection on `R.roots` for every `α ∈ R.roots`. -/
theorem mem_roots_rootReflection_iff (R : RootSystem E) {α : E} (hα : α ∈ R.roots) (β : E) :
    rootReflection α β ∈ R.roots ↔ β ∈ R.roots :=
  ⟨fun h ↦ by simpa [rootReflection_def] using R.reflection_mem hα h, fun h ↦ R.reflection_mem hα h⟩

/-- The reflection subgroup (Weyl / Coxeter group) `W(R) ≤ (E ≃ₗᵢ[ℝ] E)` generated by the root
reflections `{r_α | α ∈ R.roots}`. -/
def reflectionGroup (R : RootSystem E) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
  Subgroup.closure (rootReflection '' (R.roots : Set E))

/-- Definitional unfolding of `reflectionGroup`. -/
theorem reflectionGroup_def (R : RootSystem E) :
    R.reflectionGroup = Subgroup.closure (rootReflection '' (R.roots : Set E)) := rfl

/-- Every root reflection `r_α` (`α ∈ R.roots`) belongs to `R.reflectionGroup`. -/
theorem rootReflection_mem_reflectionGroup (R : RootSystem E) {α : E} (hα : α ∈ R.roots) :
    rootReflection α ∈ R.reflectionGroup :=
  Subgroup.subset_closure ⟨α, hα, rfl⟩

/-- Every element `w ∈ R.reflectionGroup` preserves `R.roots`. -/
theorem reflectionGroup_mem_roots (R : RootSystem E) {w : E ≃ₗᵢ[ℝ] E}
    (hw : w ∈ R.reflectionGroup) :
    ∀ ⦃β : E⦄, β ∈ R.roots → w β ∈ R.roots := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, hα, rfl⟩
    exact fun _ hβ ↦ R.reflection_mem hα hβ
  | one => exact fun _ hβ ↦ hβ
  | mul g₁ g₂ _ _ ih₁ ih₂ => exact fun _ hβ ↦ ih₁ (ih₂ hβ)
  | inv g _ ih =>
    intro β hβ
    have hmaps : Set.MapsTo g (R.roots : Set E) (R.roots : Set E) := fun _ hx ↦ ih hx
    have hsurj : Set.SurjOn g (R.roots : Set E) (R.roots : Set E) :=
      Finset.surjOn_of_injOn_of_card_le g hmaps g.injective.injOn le_rfl
    obtain ⟨γ, hγ, hγeq⟩ := hsurj hβ
    change g.symm β ∈ R.roots
    rw [← hγeq, g.symm_apply_apply]
    exact hγ

/-- Membership in `R.roots` is invariant under every `w ∈ R.reflectionGroup`. -/
@[simp]
theorem mem_roots_apply_iff_of_mem_reflectionGroup (R : RootSystem E) {w : E ≃ₗᵢ[ℝ] E}
    (hw : w ∈ R.reflectionGroup) (β : E) : w β ∈ R.roots ↔ β ∈ R.roots :=
  ⟨fun h ↦ by simpa using R.reflectionGroup_mem_roots (inv_mem hw) h,
   fun h ↦ R.reflectionGroup_mem_roots hw h⟩

/-- A function `k : E → ℝ` is `R`-reflection-invariant on `R.roots` if `k (r_α β) = k β` for all
`α, β ∈ R.roots`. -/
def IsReflectionInvariant (R : RootSystem E) (k : E → ℝ) : Prop :=
  ∀ ⦃α : E⦄, α ∈ R.roots → ∀ ⦃β : E⦄, β ∈ R.roots → k (rootReflection α β) = k β

/-- Definitional unfolding of `IsReflectionInvariant`. -/
theorem isReflectionInvariant_def (R : RootSystem E) (k : E → ℝ) :
    R.IsReflectionInvariant k ↔
      ∀ ⦃α : E⦄, α ∈ R.roots → ∀ ⦃β : E⦄, β ∈ R.roots → k (rootReflection α β) = k β :=
  Iff.rfl

/-- An `R`-reflection-invariant function on `R.roots` is invariant under the full reflection group
`R.reflectionGroup`. -/
theorem IsReflectionInvariant.apply_of_mem_reflectionGroup {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    ∀ ⦃β : E⦄, β ∈ R.roots → k (w β) = k β := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, hα, rfl⟩
    exact fun β hβ ↦ hk hα hβ
  | one => exact fun _ _ ↦ rfl
  | mul g₁ g₂ _ hg₂ ih₁ ih₂ =>
    intro β hβ
    change k (g₁ (g₂ β)) = k β
    rw [ih₁ (R.reflectionGroup_mem_roots hg₂ hβ), ih₂ hβ]
  | inv g hg ih =>
    intro β hβ
    have h1 := ih (R.reflectionGroup_mem_roots (inv_mem hg) hβ)
    change k (g (g.symm β)) = k (g.symm β) at h1
    simpa using h1.symm

/-- Reflection invariance implies negation invariance `k (-α) = k α` on `R.roots`. -/
theorem IsReflectionInvariant.neg_eq {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) {α : E} (hα : α ∈ R.roots) :
    k (-α) = k α := by
  simpa [rootReflection_self] using hk hα hα

/-- A Dunkl multiplicity function on `R`: nonnegative on `R.roots` and `R`-reflection-invariant. -/
structure IsMultiplicity (R : RootSystem E) (k : E → ℝ) : Prop where
  /-- Nonnegativity `0 ≤ k α` on `R.roots`. -/
  nonneg : ∀ ⦃α : E⦄, α ∈ R.roots → 0 ≤ k α
  /-- Invariance `k (r_α β) = k β` for all `α, β ∈ R.roots`. -/
  reflectionInvariant : R.IsReflectionInvariant k

/-- The zero function `0` is a valid Dunkl multiplicity function on any root system `R`. -/
theorem isMultiplicity_zero (R : RootSystem E) : R.IsMultiplicity 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl⟩

/-- Any nonnegative constant `fun _ ↦ c` (`0 ≤ c`) is a Dunkl multiplicity function on `R`. -/
theorem isMultiplicity_const (R : RootSystem E) {c : ℝ} (hc : 0 ≤ c) :
    R.IsMultiplicity (fun _ ↦ c) :=
  ⟨fun _ _ ↦ hc, fun _ _ _ _ ↦ rfl⟩

/-- The Dunkl multiplicity index `⟨k⟩ = (∑_{α ∈ R.roots} k α) / 2` (equal to the sum over a
positive subsystem `R_+` since `R` is closed under negation with `k (-α) = k α`). -/
def multiplicityIndex (R : RootSystem E) (k : E → ℝ) : ℝ :=
  (∑ α ∈ R.roots, k α) / 2

/-- Definitional unfolding of `multiplicityIndex`. -/
theorem multiplicityIndex_def (R : RootSystem E) (k : E → ℝ) :
    R.multiplicityIndex k = (∑ α ∈ R.roots, k α) / 2 := rfl

@[simp, grind =]
theorem multiplicityIndex_zero (R : RootSystem E) :
    R.multiplicityIndex 0 = 0 := by
  simp [multiplicityIndex_def]

@[simp, grind =]
theorem multiplicityIndex_empty (k : E → ℝ) :
    (empty E).multiplicityIndex k = 0 := by
  simp [multiplicityIndex_def]

/-- `2 * ⟨k⟩ = ∑_{α ∈ R.roots} k α`. -/
theorem two_mul_multiplicityIndex (R : RootSystem E) (k : E → ℝ) :
    2 * R.multiplicityIndex k = ∑ α ∈ R.roots, k α := by
  rw [multiplicityIndex_def]; ring

/-- Nonnegativity of `⟨k⟩` for a nonnegative multiplicity function `k`. -/
theorem multiplicityIndex_nonneg {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k) :
    0 ≤ R.multiplicityIndex k :=
  div_nonneg (Finset.sum_nonneg fun _ hα ↦ hk.nonneg hα) zero_le_two

end GeneralInner

/-! ### Rank-One Concrete Root System `{±e₀}` -/

section RankOne

/-- The standard unit basis vector `e₀` of `EuclideanSpace ℝ (Fin 1)`. -/
def rankOneUnit : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

@[simp]
theorem norm_rankOneUnit : ‖rankOneUnit‖ = 1 := by
  simp [rankOneUnit]

theorem rankOneUnit_ne_zero : rankOneUnit ≠ 0 := by
  intro h
  have hn : ‖rankOneUnit‖ = ‖(0 : EuclideanSpace ℝ (Fin 1))‖ := congrArg (‖·‖) h
  rw [norm_rankOneUnit, norm_zero] at hn
  exact one_ne_zero hn

theorem rootReflection_rankOneUnit (x : EuclideanSpace ℝ (Fin 1)) :
    rootReflection rankOneUnit x = -x := by
  ext i
  fin_cases i
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (rootReflection_apply rankOneUnit x)
  rw [norm_rankOneUnit, one_pow, div_one] at h
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
  have hinner : ⟪rankOneUnit, x⟫ = x 0 := by
    simp [rankOneUnit, EuclideanSpace.inner_single_left]
  have h0 : rankOneUnit 0 = 1 := by
    simp [rankOneUnit, EuclideanSpace.single]
  rw [hinner, h0] at h
  change (rootReflection rankOneUnit x) 0 = -(x 0)
  linarith

/-- The concrete rank-one root system `R₁ = {e₀, -e₀}` on `EuclideanSpace ℝ (Fin 1)`. -/
def rankOne : RootSystem (EuclideanSpace ℝ (Fin 1)) where
  roots := {rankOneUnit, -rankOneUnit}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨rankOneUnit_ne_zero.symm, fun h ↦ rankOneUnit_ne_zero (neg_eq_zero.mp h.symm)⟩
  neg_mem := by
    intro α hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    rcases hα with rfl | rfl <;> simp
  reflection_mem := by
    intro α hα β hβ
    change rootReflection α β ∈ ({rankOneUnit, -rankOneUnit} : Finset _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα hβ ⊢
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
      simp [rootReflection_neg, rootReflection_rankOneUnit]

@[simp]
theorem card_rankOne_roots : rankOne.roots.card = 2 := by
  change ({rankOneUnit, -rankOneUnit} : Finset (EuclideanSpace ℝ (Fin 1))).card = 2
  refine Finset.card_pair ?_
  intro h
  have h1 : rankOneUnit 0 = (-rankOneUnit) 0 := congrArg (· 0) h
  have h0 : rankOneUnit 0 = 1 := by
    simp [rankOneUnit, EuclideanSpace.single]
  change rankOneUnit 0 = -rankOneUnit 0 at h1
  linarith

@[simp]
theorem multiplicityIndex_rankOne_const (κ : ℝ) :
    rankOne.multiplicityIndex (fun _ ↦ κ) = κ := by
  rw [multiplicityIndex_def, Finset.sum_const, card_rankOne_roots, nsmul_eq_mul]
  ring

end RankOne

end RootSystem

/-! ### 2. Dunkl Root Weight, `(k, a)`-Deformed Measure, and Weyl Invariance -/

section DunklWeightDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Dunkl root weight `v_k(x) = ∏_{α ∈ R.roots} |⟪α, x⟫| ^ (k α)`. Passing from a positive
subsystem `R_+` (with exponent `2 k_+(α)`) to `R = R_+ ⊔ (-R_+)` halves the per-root exponent to
`k(α)`, matching `⟨k⟩ = (∑_{α ∈ R} k α) / 2` and `v_k(r • x) = r ^ (2 ⟨k⟩) v_k(x)` for `0 < r`. -/
def dunklRootWeight (R : RootSystem E) (k : E → ℝ) (x : E) : ℝ :=
  ∏ α ∈ R.roots, |⟪α, x⟫| ^ (k α)

/-- Definitional unfolding of `dunklRootWeight`. -/
theorem dunklRootWeight_def (R : RootSystem E) (k : E → ℝ) (x : E) :
    dunklRootWeight R k x = ∏ α ∈ R.roots, |⟪α, x⟫| ^ (k α) := rfl

@[simp, grind =]
theorem dunklRootWeight_empty (k : E → ℝ) (x : E) :
    dunklRootWeight (RootSystem.empty E) k x = 1 := by
  simp [dunklRootWeight_def]

@[simp, grind =]
theorem dunklRootWeight_zero_multiplicity (R : RootSystem E) (x : E) :
    dunklRootWeight R 0 x = 1 := by
  simp [dunklRootWeight_def]

/-- Nonnegativity of `dunklRootWeight R k x` for all `x : E`. -/
theorem dunklRootWeight_nonneg (R : RootSystem E) (k : E → ℝ) (x : E) :
    0 ≤ dunklRootWeight R k x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Evenness `v_k(-x) = v_k(x)` of `dunklRootWeight`. -/
@[simp, grind =]
theorem dunklRootWeight_neg (R : RootSystem E) (k : E → ℝ) (x : E) :
    dunklRootWeight R k (-x) = dunklRootWeight R k x := by
  simp [dunklRootWeight_def, inner_neg_right]

/-- Positive homogeneity `v_k(r • x) = r ^ (2 ⟨k⟩) * v_k(x)` for `0 < r`. -/
theorem dunklRootWeight_smul_of_pos (R : RootSystem E) (k : E → ℝ) {r : ℝ} (hr : 0 < r)
    (x : E) :
    dunklRootWeight R k (r • x) = r ^ (2 * R.multiplicityIndex k) * dunklRootWeight R k x := by
  rw [dunklRootWeight_def, dunklRootWeight_def, R.two_mul_multiplicityIndex k,
    Real.rpow_sum_of_pos hr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [inner_smul_right, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]

/-- Strict positivity of `v_k(x)` off the root hyperplanes `⋃_{α ∈ R} {x | ⟪α, x⟫ = 0}`. -/
theorem dunklRootWeight_pos_of_forall_inner_ne_zero (R : RootSystem E) (k : E → ℝ) {x : E}
    (hx : ∀ α ∈ R.roots, ⟪α, x⟫ ≠ 0) : 0 < dunklRootWeight R k x :=
  Finset.prod_pos fun α hα ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hx α hα)) _

/-- Invariance of `dunklRootWeight R k` under every element `w ∈ R.reflectionGroup` when `k` is
`R`-reflection-invariant. -/
theorem dunklRootWeight_apply_of_mem_reflectionGroup {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) (x : E) :
    dunklRootWeight R k (w x) = dunklRootWeight R k x := by
  rw [dunklRootWeight_def, dunklRootWeight_def]
  have hbij : Finset.map w.toEquiv.toEmbedding R.roots = R.roots := by
    ext β
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨by rintro ⟨γ, hγ, rfl⟩; exact R.reflectionGroup_mem_roots hw hγ, fun hβ ↦
      ⟨w.symm β, R.reflectionGroup_mem_roots (inv_mem hw) hβ, w.apply_symm_apply β⟩⟩
  conv_lhs => rw [← hbij, Finset.prod_map]
  refine Finset.prod_congr rfl fun α hα ↦ ?_
  change |⟪w α, w x⟫| ^ k (w α) = |⟪α, x⟫| ^ k α
  rw [w.inner_map_map, hk.apply_of_mem_reflectionGroup hw hα]

/-- Invariance of `dunklRootWeight R k` under every root reflection `r_α` (`α ∈ R.roots`). -/
theorem dunklRootWeight_reflection {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) {α : E} (hα : α ∈ R.roots) (x : E) :
    dunklRootWeight R k (RootSystem.rootReflection α x) = dunklRootWeight R k x :=
  dunklRootWeight_apply_of_mem_reflectionGroup hk (R.rootReflection_mem_reflectionGroup hα) x

/-- Continuity of `dunklRootWeight R k` when `0 ≤ k α` on `R.roots`. -/
theorem continuous_dunklRootWeight {R : RootSystem E} {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) : Continuous (dunklRootWeight R k) := by
  have hprod : ∀ s : Finset E, (∀ α ∈ s, 0 ≤ k α) →
      Continuous (fun x : E ↦ ∏ α ∈ s, |⟪α, x⟫| ^ (k α)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _
      simpa using continuous_const
    | cons a s has ih =>
      intro hs
      simp_rw [Finset.prod_cons]
      have ha : Continuous (fun x : E ↦ |⟪a, x⟫| ^ (k a)) :=
        ((continuous_const.inner continuous_id).abs).rpow_const fun _ ↦
          Or.inr (hs a (Finset.mem_cons_self a s))
      exact ha.mul (ih fun β hβ ↦ hs β (Finset.mem_cons_of_mem hβ))
  exact hprod R.roots hk

/-- The `(k, a)`-deformed Dunkl weight density `v_{k,a}(x) = ‖x‖ ^ (a - 2) * v_k(x)` on `E`
(Ben Saïd–Kobayashi–Ørsted convention, with radial polar Jacobian `r^{2⟨k⟩ + d + a - 3}`). -/
def dunklDeformedDensity (R : RootSystem E) (k : E → ℝ) (a : ℝ) (x : E) : ℝ :=
  ‖x‖ ^ (a - 2) * dunklRootWeight R k x

/-- Definitional unfolding of `dunklDeformedDensity`. -/
theorem dunklDeformedDensity_def (R : RootSystem E) (k : E → ℝ) (a : ℝ) (x : E) :
    dunklDeformedDensity R k a x = ‖x‖ ^ (a - 2) * dunklRootWeight R k x := rfl

/-- Nonnegativity of `dunklDeformedDensity R k a x`. -/
theorem dunklDeformedDensity_nonneg (R : RootSystem E) (k : E → ℝ) (a : ℝ) (x : E) :
    0 ≤ dunklDeformedDensity R k a x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (dunklRootWeight_nonneg R k x)

/-- At `a = 2` and `k = 0`, `dunklDeformedDensity R 0 2 x = 1` everywhere (including `x = 0`). -/
@[simp, grind =]
theorem dunklDeformedDensity_zero_two (R : RootSystem E) (x : E) :
    dunklDeformedDensity R 0 2 x = 1 := by
  simp [dunklDeformedDensity_def]

/-- Invariance of `dunklDeformedDensity R k a` under `w ∈ R.reflectionGroup`. -/
theorem dunklDeformedDensity_apply_of_mem_reflectionGroup {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) (a : ℝ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup)
    (x : E) : dunklDeformedDensity R k a (w x) = dunklDeformedDensity R k a x := by
  rw [dunklDeformedDensity_def, dunklDeformedDensity_def, w.norm_map,
    dunklRootWeight_apply_of_mem_reflectionGroup hk hw x]

/-- Positive homogeneity `v_{k,a}(r • x) = r ^ (2 ⟨k⟩ + a - 2) * v_{k,a}(x)` for `0 < r`. -/
theorem dunklDeformedDensity_smul_of_pos (R : RootSystem E) (k : E → ℝ) (a : ℝ) {r : ℝ}
    (hr : 0 < r) (x : E) :
    dunklDeformedDensity R k a (r • x) =
      r ^ (2 * R.multiplicityIndex k + a - 2) * dunklDeformedDensity R k a x := by
  rw [dunklDeformedDensity_def, dunklDeformedDensity_def, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg x), dunklRootWeight_smul_of_pos R k hr x,
    show 2 * R.multiplicityIndex k + a - 2 = (a - 2) + 2 * R.multiplicityIndex k by ring,
    Real.rpow_add hr]
  ring

/-- The union of all root hyperplanes `H_R = ⋃_{α ∈ R.roots} {x : E | ⟪α, x⟫ = 0}`. -/
def rootHyperplaneUnion (R : RootSystem E) : Set E :=
  ⋃ α ∈ R.roots, {x : E | ⟪α, x⟫ = 0}

/-- Definitional unfolding of `rootHyperplaneUnion`. -/
theorem rootHyperplaneUnion_def (R : RootSystem E) :
    rootHyperplaneUnion R = ⋃ α ∈ R.roots, {x : E | ⟪α, x⟫ = 0} := rfl

@[simp]
theorem mem_rootHyperplaneUnion_iff (R : RootSystem E) (x : E) :
    x ∈ rootHyperplaneUnion R ↔ ∃ α ∈ R.roots, ⟪α, x⟫ = 0 := by
  simp [rootHyperplaneUnion_def]

@[simp, grind =]
theorem rootHyperplaneUnion_empty :
    rootHyperplaneUnion (RootSystem.empty E) = ∅ := by
  simp [rootHyperplaneUnion_def]

/-- `rootHyperplaneUnion R` is a closed set in `E`. -/
theorem isClosed_rootHyperplaneUnion (R : RootSystem E) :
    IsClosed (rootHyperplaneUnion R) := by
  rw [rootHyperplaneUnion_def]
  exact R.roots.finite_toSet.isClosed_biUnion fun α _ ↦
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- The `(k, a)`-homogeneous dimension `d_{k,a} = 2 ⟨k⟩ + dim_ℝ E + a - 2`. -/
def dunklHomogeneousDim (R : RootSystem E) (k : E → ℝ) (a : ℝ) : ℝ :=
  2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) + a - 2

/-- Definitional unfolding of `dunklHomogeneousDim`. -/
theorem dunklHomogeneousDim_def (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    dunklHomogeneousDim R k a =
      2 * R.multiplicityIndex k + (Module.finrank ℝ E : ℝ) + a - 2 := rfl

@[simp, grind =]
theorem dunklHomogeneousDim_zero_two (R : RootSystem E) :
    dunklHomogeneousDim R 0 2 = (Module.finrank ℝ E : ℝ) := by
  simp [dunklHomogeneousDim_def]

end DunklWeightDefs

section DunklMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `dunklRootWeight R k`. -/
theorem measurable_dunklRootWeight (R : RootSystem E) (k : E → ℝ) :
    Measurable (dunklRootWeight R k) := by
  rw [show dunklRootWeight R k = fun x ↦ ∏ α ∈ R.roots, |⟪α, x⟫| ^ (k α) from rfl]
  exact Finset.measurable_prod R.roots fun α _ ↦
    (((continuous_const.inner continuous_id).abs).measurable).pow_const (k α)

/-- Measurability of `dunklDeformedDensity R k a`. -/
theorem measurable_dunklDeformedDensity (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    Measurable (dunklDeformedDensity R k a) :=
  (continuous_norm.measurable.pow_const (a - 2)).mul (measurable_dunklRootWeight R k)

variable [FiniteDimensional ℝ E]

/-- The `(k, a)`-deformed Dunkl measure `dμ_{k,a}(x) = ‖x‖^{a - 2} v_k(x) dx` with respect to
canonical Euclidean `volume` on a finite-dimensional real inner product space `E`. -/
def dunklMeasure (R : RootSystem E) (k : E → ℝ) (a : ℝ) : Measure E :=
  volume.withDensity fun x ↦ ENNReal.ofReal (dunklDeformedDensity R k a x)

/-- Definitional unfolding of `dunklMeasure`. -/
theorem dunklMeasure_def (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    dunklMeasure R k a =
      volume.withDensity fun x ↦ ENNReal.ofReal (dunklDeformedDensity R k a x) := rfl

/-- At `a = 2` and `k = 0`, `dunklMeasure R 0 2` reduces to canonical Lebesgue `volume` on `E`. -/
@[simp, grind =]
theorem dunklMeasure_zero_two (R : RootSystem E) :
    dunklMeasure R 0 2 = (volume : Measure E) := by
  simp [dunklMeasure_def]

/-- Lower Lebesgue integral against `dunklMeasure R k a`. -/
theorem lintegral_dunklMeasure (R : RootSystem E) (k : E → ℝ) (a : ℝ) {f : E → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(dunklMeasure R k a) =
      ∫⁻ x, ENNReal.ofReal (dunklDeformedDensity R k a x) * f x :=
  lintegral_withDensity_eq_lintegral_mul _ (measurable_dunklDeformedDensity R k a).ennreal_ofReal hf

/-- Bochner integral against `dunklMeasure R k a`. -/
theorem integral_dunklMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : RootSystem E) (k : E → ℝ) (a : ℝ) (f : E → F) :
    ∫ x, f x ∂(dunklMeasure R k a) = ∫ x, dunklDeformedDensity R k a x • f x := by
  rw [dunklMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_dunklDeformedDensity R k a).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (dunklDeformedDensity_nonneg R k a x)]

/-- Absolute continuity `dunklMeasure R k a ≪ volume`. -/
theorem dunklMeasure_absolutelyContinuous_volume (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    dunklMeasure R k a ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Reflection-group invariance of `dunklMeasure R k a`: pushing forward along any `w ∈ W(R)`
leaves `dunklMeasure R k a` unchanged. -/
theorem dunklMeasure_map_of_mem_reflectionGroup {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) (a : ℝ) {w : E ≃ₗᵢ[ℝ] E} (hw : w ∈ R.reflectionGroup) :
    (dunklMeasure R k a).map w = dunklMeasure R k a := by
  rw [dunklMeasure_def, ← LinearIsometryEquiv.coe_toMeasurableEquiv w,
    MeasurableEquiv.map_withDensity, LinearIsometryEquiv.coe_toMeasurableEquiv,
    w.measurePreserving.map_eq]
  congr 1
  funext y
  change ENNReal.ofReal (dunklDeformedDensity R k a (w⁻¹ y)) =
    ENNReal.ofReal (dunklDeformedDensity R k a y)
  rw [dunklDeformedDensity_apply_of_mem_reflectionGroup hk a (inv_mem hw) y]

/-- Root-reflection invariance of `dunklMeasure R k a` for every `α ∈ R.roots`. -/
theorem dunklMeasure_map_reflection {R : RootSystem E} {k : E → ℝ}
    (hk : R.IsReflectionInvariant k) (a : ℝ) {α : E} (hα : α ∈ R.roots) :
    (dunklMeasure R k a).map (RootSystem.rootReflection α) = dunklMeasure R k a :=
  dunklMeasure_map_of_mem_reflectionGroup hk a (R.rootReflection_mem_reflectionGroup hα)

/-- The union of all root hyperplanes `H_R` has Euclidean Lebesgue `volume` zero. -/
theorem volume_rootHyperplaneUnion (R : RootSystem E) :
    (volume : Measure E) (rootHyperplaneUnion R) = 0 := by
  rw [rootHyperplaneUnion_def]
  refine (measure_biUnion_null_iff R.roots.countable_toSet).mpr fun α hα ↦ ?_
  let K : Submodule ℝ E := (Submodule.span ℝ {α})ᗮ
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : α ∈ K := htop ▸ Submodule.mem_top
    have h0 : ⟪α, α⟫ = 0 := hmem α (Submodule.mem_span_singleton_self α)
    exact R.ne_zero_of_mem hα (inner_self_eq_zero.mp h0)
  have hset : {x : E | ⟪α, x⟫ = 0} = (K : Set E) := by
    ext x
    rw [mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      real_inner_comm]
  rw [hset]
  exact Measure.addHaar_submodule volume K hK_ne

/-- The union of all root hyperplanes `H_R` has `dunklMeasure R k a` measure zero. -/
@[simp]
theorem dunklMeasure_rootHyperplaneUnion (R : RootSystem E) (k : E → ℝ) (a : ℝ) :
    dunklMeasure R k a (rootHyperplaneUnion R) = 0 :=
  dunklMeasure_absolutelyContinuous_volume R k a (volume_rootHyperplaneUnion R)

/-- Restricting `dunklMeasure R k a` to the regular Weyl chamber complement `(H_R)ᶜ` leaves
`dunklMeasure R k a` unchanged. -/
theorem dunklMeasure_restrict_compl_rootHyperplaneUnion (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) :
    (dunklMeasure R k a).restrict (rootHyperplaneUnion R)ᶜ = dunklMeasure R k a := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  convert dunklMeasure_rootHyperplaneUnion R k a using 2
  ext x
  simp

/-! ### 3. Angular Mass, Polar Disintegration, and Ball Volumes -/

/-- The unit-sphere Dunkl angular mass
`ω_k = ∫⁻ u : sphere 0 1, ofReal (v_k u) ∂volume.toSphere`. -/
def dunklAngularMass (R : RootSystem E) (k : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ u : sphere (0 : E) 1,
    ENNReal.ofReal (dunklRootWeight R k u) ∂(volume : Measure E).toSphere

/-- Definitional unfolding of `dunklAngularMass`. -/
theorem dunklAngularMass_def (R : RootSystem E) (k : E → ℝ) :
    dunklAngularMass R k =
      ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal (dunklRootWeight R k u) ∂(volume : Measure E).toSphere := rfl

@[simp]
theorem dunklAngularMass_zero_multiplicity (R : RootSystem E) :
    dunklAngularMass R 0 = (volume : Measure E).toSphere Set.univ := by
  simp [dunklAngularMass_def]

@[simp]
theorem dunklAngularMass_empty (k : E → ℝ) :
    dunklAngularMass (RootSystem.empty E) k = (volume : Measure E).toSphere Set.univ := by
  simp [dunklAngularMass_def]

/-- **Polar disintegration of the `(k, a)`-deformed Dunkl measure** on a nontrivial
finite-dimensional real inner product space `E`:
`∫⁻ x, f x ∂μ_{k,a} = ∫⁻ u ∈ S(0,1), v_k(u) * (∫⁻ r in (0, ∞), r^{d_{k,a} - 1} f(r • u)) dσ(u)`. -/
theorem lintegral_dunklMeasure_polar [Nontrivial E] (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(dunklMeasure R k a) =
      ∫⁻ u : sphere (0 : E) 1,
        ENNReal.ofReal (dunklRootWeight R k u) *
          (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * f (r • (u : E)))
        ∂(volume : Measure E).toSphere := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hm_prod : Measurable fun x : E ↦
      ENNReal.ofReal (dunklDeformedDensity R k a x) * f x :=
    (measurable_dunklDeformedDensity R k a).ennreal_ofReal.mul hf
  rw [lintegral_dunklMeasure R k a hf,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E)) hm_prod]
  refine lintegral_congr fun u ↦ ?_
  have hu_norm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hinner : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        (ENNReal.ofReal (dunklDeformedDensity R k a (r • (u : E))) * f (r • (u : E))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (dunklRootWeight R k u) *
          (ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * f (r • (u : E))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hv_u : dunklDeformedDensity R k a (u : E) = dunklRootWeight R k u := by
      rw [dunklDeformedDensity_def, hu_norm, Real.one_rpow, one_mul]
    rw [dunklDeformedDensity_smul_of_pos R k a hr0 (u : E), hv_u]
    have hpow : r ^ (Module.finrank ℝ E - 1) * r ^ (2 * R.multiplicityIndex k + a - 2) =
        r ^ (dunklHomogeneousDim R k a - 1) := by
      rw [← Real.rpow_natCast r (Module.finrank ℝ E - 1), ← Real.rpow_add hr0]
      congr 1
      rw [Nat.cast_sub hd, dunklHomogeneousDim_def]
      ring
    rw [← mul_assoc (ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1))),
      ← ENNReal.ofReal_mul (pow_nonneg hr0.le _),
      show r ^ (Module.finrank ℝ E - 1) *
          (r ^ (2 * R.multiplicityIndex k + a - 2) * dunklRootWeight R k u) =
        dunklRootWeight R k u * r ^ (dunklHomogeneousDim R k a - 1) by
        rw [← hpow]; ring,
      ENNReal.ofReal_mul (dunklRootWeight_nonneg R k u), mul_assoc]
  rw [hinner]
  have hm_ray : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * f (r • (u : E)) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul (hf.comp (measurable_id.smul_const (u : E)))
  exact lintegral_const_mul _ hm_ray

/-- Radial lower Lebesgue integral against `dunklMeasure R k a`:
`∫⁻ x, g ‖x‖ ∂μ_{k,a} = ω_k * ∫⁻ r in (0, ∞), r^{d_{k,a} - 1} g r`. -/
theorem lintegral_dunklMeasure_radial [Nontrivial E] (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g ‖x‖ ∂(dunklMeasure R k a) =
      dunklAngularMass R k *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * g r := by
  change ∫⁻ x, (g ∘ norm) x ∂(dunklMeasure R k a) = _
  rw [lintegral_dunklMeasure_polar R k a (hg.comp continuous_norm.measurable)]
  have hcongr : ∀ u : sphere (0 : E) 1,
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * (g ∘ norm) (r • (u : E))) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * g r := by
    intro u
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [Function.comp_apply]
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (mem_Ioi.mp hr).le]
  simp_rw [hcongr]
  have hm_v : Measurable fun u : sphere (0 : E) 1 ↦ ENNReal.ofReal (dunklRootWeight R k u) :=
    ((measurable_dunklRootWeight R k).comp continuous_subtype_val.measurable).ennreal_ofReal
  rw [lintegral_mul_const _ hm_v, dunklAngularMass_def]

/-- Strict positivity `0 < dunklAngularMass R k` on any nontrivial space `E`
(unconditional on `k`). -/
theorem dunklAngularMass_pos [Nontrivial E] (R : RootSystem E) (k : E → ℝ) :
    0 < dunklAngularMass R k := by
  by_contra hle
  have hzero : dunklAngularMass R k = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hmeas_v : Measurable fun u : sphere (0 : E) 1 ↦
      ENNReal.ofReal (dunklRootWeight R k u) :=
    ((measurable_dunklRootWeight R k).comp continuous_subtype_val.measurable).ennreal_ofReal
  have hae_zero : (fun u : sphere (0 : E) 1 ↦ ENNReal.ofReal (dunklRootWeight R k u)) =ᵐ[
      (volume : Measure E).toSphere] 0 :=
    (lintegral_eq_zero_iff hmeas_v).mp hzero
  have hvol_compl : (volume : Measure E) (ball (0 : E) 1 \ rootHyperplaneUnion R) = 0 := by
    have hm_set : MeasurableSet (ball (0 : E) 1 \ rootHyperplaneUnion R) :=
      measurableSet_ball.diff (isClosed_rootHyperplaneUnion R).measurableSet
    rw [← lintegral_indicator_one hm_set,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E))
        (measurable_one.indicator hm_set)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_zero] with u hu
    have hv0 : dunklRootWeight R k (u : E) ≤ 0 := ENNReal.ofReal_eq_zero.mp hu
    have hu_in_H : (u : E) ∈ rootHyperplaneUnion R := by
      by_contra hnot
      rw [mem_rootHyperplaneUnion_iff] at hnot
      push Not at hnot
      exact (dunklRootWeight_pos_of_forall_inner_ne_zero R k hnot).not_ge hv0
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun r ↦ ?_)
    have hru_in_H : r • (u : E) ∈ rootHyperplaneUnion R := by
      obtain ⟨α, hα, hα0⟩ := (mem_rootHyperplaneUnion_iff R u).mp hu_in_H
      exact (mem_rootHyperplaneUnion_iff R _).mpr ⟨α, hα, by rw [inner_smul_right, hα0, mul_zero]⟩
    have hnot_mem : r • (u : E) ∉ ball (0 : E) 1 \ rootHyperplaneUnion R := fun h ↦ h.2 hru_in_H
    simp [indicator_of_notMem hnot_mem]
  rw [measure_sdiff_null (volume_rootHyperplaneUnion R)] at hvol_compl
  exact (Metric.measure_ball_pos (volume : Measure E) (0 : E) zero_lt_one).ne' hvol_compl

/-- Finiteness `dunklAngularMass R k < ⊤` whenever `0 ≤ k α` on `R.roots`. -/
theorem dunklAngularMass_lt_top (R : RootSystem E) {k : E → ℝ} (hk : ∀ α ∈ R.roots, 0 ≤ k α) :
    dunklAngularMass R k < ⊤ := by
  have hcont : Continuous fun u : sphere (0 : E) 1 ↦ dunklRootWeight R k (u : E) :=
    (continuous_dunklRootWeight hk).comp continuous_subtype_val
  obtain ⟨M, hM⟩ := (isCompact_univ (X := sphere (0 : E) 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hle : dunklAngularMass R k ≤
      ENNReal.ofReal M * (volume : Measure E).toSphere Set.univ := by
    rw [dunklAngularMass_def, ← lintegral_const (ENNReal.ofReal M)]
    refine lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (by simpa using hM u (Set.mem_univ u))
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

theorem dunklAngularMass_ne_top (R : RootSystem E) {k : E → ℝ} (hk : ∀ α ∈ R.roots, 0 ≤ k α) :
    dunklAngularMass R k ≠ ⊤ :=
  (dunklAngularMass_lt_top R hk).ne

private lemma lintegral_Ioo_rpow_of_pos {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∫⁻ s in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (d - 1)) = ENNReal.ofReal (r ^ d / d) := by
  have hd' : -1 < d - 1 := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hd').1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ Real.rpow_nonneg hs.1.le _),
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl hd')]
  simp [Real.zero_rpow hd.ne']

/-- Exact `dunklMeasure R k a` volume of `Metric.ball 0 r` (`0 < r`) when `0 < d_{k,a}`. -/
theorem dunklMeasure_ball [Nontrivial E] (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hd : 0 < dunklHomogeneousDim R k a) {r : ℝ} (hr : 0 < r) :
    dunklMeasure R k a (Metric.ball 0 r) =
      dunklAngularMass R k * ENNReal.ofReal (r ^ dunklHomogeneousDim R k a /
        dunklHomogeneousDim R k a) := by
  let g : ℝ → ℝ≥0∞ := (Set.Iio r).indicator 1
  have hg_eq : ∀ x : E, (Metric.ball (0 : E) r).indicator (1 : E → ℝ≥0∞) x = g ‖x‖ := fun x ↦ by
    by_cases hx : ‖x‖ < r <;> simp [g, hx]
  rw [← lintegral_indicator_one measurableSet_ball]
  simp_rw [hg_eq]
  rw [lintegral_dunklMeasure_radial R k a (measurable_one.indicator measurableSet_Iio)]
  congr 1
  have hset : ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (dunklHomogeneousDim R k a - 1)) * g s =
      ∫⁻ s in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (dunklHomogeneousDim R k a - 1)) := by
    have hprod : ∀ s : ℝ, ENNReal.ofReal (s ^ (dunklHomogeneousDim R k a - 1)) * g s =
        (Set.Iio r).indicator (fun t ↦ ENNReal.ofReal (t ^ (dunklHomogeneousDim R k a - 1))) s := by
      intro s; by_cases hsr : s < r <;> simp [g, hsr]
    simp_rw [hprod]
    rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
  rw [hset, lintegral_Ioo_rpow_of_pos hd hr]

/-- Exact `dunklMeasure R k a` volume of `Metric.closedBall 0 r` (`0 ≤ r`) when `0 < d_{k,a}`. -/
theorem dunklMeasure_closedBall [Nontrivial E] (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hd : 0 < dunklHomogeneousDim R k a) {r : ℝ} (hr : 0 ≤ r) :
    dunklMeasure R k a (Metric.closedBall 0 r) =
      dunklAngularMass R k * ENNReal.ofReal (r ^ dunklHomogeneousDim R k a /
        dunklHomogeneousDim R k a) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [Metric.closedBall_zero,
      dunklMeasure_absolutelyContinuous_volume R k a (measure_singleton (0 : E)),
      Real.zero_rpow hd.ne', zero_div, ENNReal.ofReal_zero, mul_zero]
  · rw [← Metric.ball_union_sphere,
      measure_union Metric.sphere_disjoint_ball.symm Metric.isClosed_sphere.measurableSet,
      dunklMeasure_absolutelyContinuous_volume R k a (Measure.addHaar_sphere volume 0 r),
      add_zero, dunklMeasure_ball R k a hd hr_pos]

/-- `dunklMeasure R k a` is locally finite whenever `0 ≤ k α` on `R.roots` and `0 < d_{k,a}`
(or unconditionally when `Subsingleton E`). -/
theorem isLocallyFiniteMeasure_dunklMeasure (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a : ℝ} (hd : 0 < dunklHomogeneousDim R k a) :
    IsLocallyFiniteMeasure (dunklMeasure R k a) := by
  by_cases hE : Nontrivial E
  · refine ⟨fun x ↦ ⟨Metric.ball 0 (‖x‖ + 1), ?_, ?_⟩⟩
    · exact Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith [norm_nonneg x])
    · rw [dunklMeasure_ball R k a hd (by positivity)]
      exact ENNReal.mul_lt_top (dunklAngularMass_lt_top R hk) ENNReal.ofReal_lt_top
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨fun x ↦ ⟨Set.univ, Filter.univ_mem, ?_⟩⟩
    rw [dunklMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hconst : (fun y : E ↦ ENNReal.ofReal (dunklDeformedDensity R k a y)) =
        fun _ : E ↦ ENNReal.ofReal (dunklDeformedDensity R k a 0) :=
      funext fun y ↦ by rw [Subsingleton.elim y 0]
    rw [hconst, lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top volume Set.univ)

/-- `dunklMeasure R k a` is `σ`-finite whenever `0 ≤ k α` on `R.roots` and `0 < d_{k,a}`. -/
theorem sigmaFinite_dunklMeasure (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a : ℝ} (hd : 0 < dunklHomogeneousDim R k a) :
    SigmaFinite (dunklMeasure R k a) := by
  have := isLocallyFiniteMeasure_dunklMeasure R hk hd
  infer_instance

/-- **Sharpness at `d_{k,a} ≤ 0`**: on any nontrivial space `E`, if `dunklHomogeneousDim R k a ≤ 0`,
then every open ball `Metric.ball 0 r` (`0 < r`) has infinite `dunklMeasure R k a` mass. -/
theorem dunklMeasure_ball_eq_top_of_nonpos [Nontrivial E] (R : RootSystem E) (k : E → ℝ)
    (a : ℝ) (hd : dunklHomogeneousDim R k a ≤ 0) {r : ℝ} (hr : 0 < r) :
    dunklMeasure R k a (Metric.ball 0 r) = ⊤ := by
  let g : ℝ → ℝ≥0∞ := (Set.Iio r).indicator 1
  have hg_eq : ∀ x : E, (Metric.ball (0 : E) r).indicator (1 : E → ℝ≥0∞) x = g ‖x‖ := fun x ↦ by
    by_cases hx : ‖x‖ < r <;> simp [g, hx]
  rw [← lintegral_indicator_one measurableSet_ball]
  simp_rw [hg_eq]
  rw [lintegral_dunklMeasure_radial R k a (measurable_one.indicator measurableSet_Iio)]
  have hrad_top : ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (dunklHomogeneousDim R k a - 1)) * g s = ⊤ := by
    have hprod : ∀ s : ℝ, ENNReal.ofReal (s ^ (dunklHomogeneousDim R k a - 1)) * g s =
        (Set.Iio r).indicator (fun t ↦ ENNReal.ofReal (t ^ (dunklHomogeneousDim R k a - 1))) s := by
      intro s; by_cases hsr : s < r <;> simp [g, hsr]
    simp_rw [hprod]
    rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]
    by_contra hne_top
    have hint : IntegrableOn (fun s : ℝ ↦ s ^ (dunklHomogeneousDim R k a - 1)) (Set.Ioo 0 r) := by
      refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have heq : ∫⁻ s in Set.Ioo (0 : ℝ) r,
          ENNReal.ofReal ‖s ^ (dunklHomogeneousDim R k a - 1)‖ =
          ∫⁻ s in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (dunklHomogeneousDim R k a - 1)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      rw [heq]
      exact lt_top_iff_ne_top.mpr hne_top
    have hd_gt : -1 < dunklHomogeneousDim R k a - 1 :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hint
    linarith
  rw [hrad_top]
  exact ENNReal.mul_top (dunklAngularMass_pos R k).ne'

/-! ### 4. Critical Weak-Type Scaling of Homogeneous Radial Symbols -/

/-- Exact `dunklMeasure R k a` mass of the superlevel set `{ξ ≠ 0 | s ≤ ‖ξ‖ ^ (-γ)}` (`0 < γ`,
`0 < s`, `0 < d_{k,a}`): equals `(ω_k / d_{k,a}) s ^ (-d_{k,a} / γ)`. -/
theorem dunklMeasure_norm_rpow_neg_ge [Nontrivial E] (R : RootSystem E) (k : E → ℝ) (a : ℝ)
    (hd : 0 < dunklHomogeneousDim R k a) {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)} =
      dunklAngularMass R k * ENNReal.ofReal
        (s ^ (-dunklHomogeneousDim R k a / γ) / dunklHomogeneousDim R k a) := by
  have hset : {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)} =
      Metric.closedBall (0 : E) (s ^ (-1 / γ)) \ {0} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff, mem_singleton_iff]
    refine ⟨fun ⟨hξ, hle⟩ ↦ ?_, fun ⟨hle, hξ⟩ ↦ ⟨hξ, ?_⟩⟩
    · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [Real.rpow_neg hξ0.le, le_inv_comm₀ hs (Real.rpow_pos_of_pos hξ0 γ)] at hle
      refine ⟨?_, hξ⟩
      calc ‖ξ‖ = (‖ξ‖ ^ γ) ^ (1 / γ) := by
            rw [← Real.rpow_mul hξ0.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
        _ ≤ (s⁻¹) ^ (1 / γ) := Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = s ^ (-1 / γ) := by
            rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_div]
    · have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [Real.rpow_neg hξ0.le, le_inv_comm₀ hs (Real.rpow_pos_of_pos hξ0 γ)]
      calc ‖ξ‖ ^ γ ≤ (s ^ (-1 / γ)) ^ γ := Real.rpow_le_rpow hξ0.le hle hγ.le
        _ = s⁻¹ := by
            rw [← Real.rpow_mul hs.le, show (-1 / γ) * γ = -1 by field_simp [hγ.ne'],
              Real.rpow_neg_one]
  rw [hset, measure_sdiff_null (dunklMeasure_absolutelyContinuous_volume R k a
    (measure_singleton (0 : E))), dunklMeasure_closedBall R k a hd (by positivity)]
  congr 2
  rw [← Real.rpow_mul hs.le, show (-1 / γ) * dunklHomogeneousDim R k a =
    -dunklHomogeneousDim R k a / γ by ring]

/-- **Exact critical Lorentz / weak-type level-set evaluation** for `ξ ↦ ‖ξ‖ ^ (-γ)` at
`θ = γ / d_{k,a}`: the supremum over `0 < s` is finite and equals
`(ω_k / d_{k,a}) ^ (γ / d_{k,a})`. -/
theorem weakLevelBound_norm_rpow_neg_dunklMeasure [Nontrivial E] (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a : ℝ} (hd : 0 < dunklHomogeneousDim R k a)
    {γ : ℝ} (hγ : 0 < γ) :
    (⨆ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal s *
        (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)}) ^
          (γ / dunklHomogeneousDim R k a)) =
      (dunklAngularMass R k / ENNReal.ofReal (dunklHomogeneousDim R k a)) ^
        (γ / dunklHomogeneousDim R k a) ∧
    (dunklAngularMass R k / ENNReal.ofReal (dunklHomogeneousDim R k a)) ^
      (γ / dunklHomogeneousDim R k a) < ⊤ := by
  set d := dunklHomogeneousDim R k a
  set θ := γ / d
  have hθ : 0 < θ := div_pos hγ hd
  have hconst_lt : (dunklAngularMass R k / ENNReal.ofReal d) ^ θ < ⊤ := by
    refine ENNReal.rpow_lt_top_of_nonneg hθ.le ?_
    exact (ENNReal.div_lt_top (dunklAngularMass_ne_top R hk)
      (ENNReal.ofReal_pos.mpr hd).ne').ne
  refine ⟨?_, hconst_lt⟩
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal s *
        (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)}) ^ θ =
      (dunklAngularMass R k / ENNReal.ofReal d) ^ θ := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    rw [dunklMeasure_norm_rpow_neg_ge R k a hd hγ hs0,
      ENNReal.ofReal_div_of_pos hd,
      show dunklAngularMass R k * (ENNReal.ofReal (s ^ (-d / γ)) / ENNReal.ofReal d) =
        (dunklAngularMass R k / ENNReal.ofReal d) * ENNReal.ofReal (s ^ (-d / γ)) by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm],
      ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _),
      ← Real.rpow_mul hs0.le,
      show (-d / γ) * θ = -1 by dsimp [θ]; field_simp [hγ.ne', hd.ne'],
      Real.rpow_neg_one, mul_left_comm, ← ENNReal.ofReal_mul hs0.le,
      mul_inv_cancel₀ hs0.ne', ENNReal.ofReal_one, mul_one]
  refine le_antisymm (iSup₂_le fun s hs ↦ (hpt s hs).le) ?_
  calc (dunklAngularMass R k / ENNReal.ofReal d) ^ θ
      = ENNReal.ofReal 1 *
          (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ (1 : ℝ) ≤ ‖ξ‖ ^ (-γ)}) ^ θ :=
        (hpt 1 zero_lt_one).symm
    _ ≤ ⨆ s ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal s *
            (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)}) ^ θ :=
        le_iSup₂ (f := fun s (_ : s ∈ Set.Ioi (0 : ℝ)) ↦ ENNReal.ofReal s *
          (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)}) ^ θ) 1 zero_lt_one

/-- **Sharpness of the critical weak-type exponent**: for any `0 < θ` with `θ ≠ γ / d_{k,a}`,
the weak-type supremum `⨆ s > 0, s * μ_{k,a} {ξ ≠ 0 | s ≤ ‖ξ‖ ^ (-γ)} ^ θ` equals `⊤`. -/
theorem weakLevelBound_norm_rpow_neg_eq_top_of_ne [Nontrivial E] (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a : ℝ} (hd : 0 < dunklHomogeneousDim R k a)
    {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (hne : θ ≠ γ / dunklHomogeneousDim R k a) :
    (⨆ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal s *
        (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)}) ^ θ) = ⊤ := by
  set d := dunklHomogeneousDim R k a
  set C := (dunklAngularMass R k / ENNReal.ofReal d) ^ θ
  have hC_pos : 0 < C := ENNReal.rpow_pos
    (ENNReal.div_pos (dunklAngularMass_pos R k).ne' ENNReal.ofReal_ne_top)
    ((ENNReal.div_lt_top (dunklAngularMass_ne_top R hk)
      (ENNReal.ofReal_pos.mpr hd).ne').ne)
  have hC_ne_top : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hθ.le
    ((ENNReal.div_lt_top (dunklAngularMass_ne_top R hk)
      (ENNReal.ofReal_pos.mpr hd).ne').ne)).ne
  set β := 1 - θ * d / γ
  have hβ : β ≠ 0 := by
    intro h0
    apply hne
    have h1 : θ * d / γ = 1 := by dsimp [β] at h0; linarith
    have h2 : θ * d = γ := by simpa [one_mul] using (div_eq_iff hγ.ne').mp h1
    exact eq_div_of_mul_eq hd.ne' h2
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      C * ENNReal.ofReal (s ^ β) ≤
        ⨆ t ∈ Set.Ioi (0 : ℝ),
          ENNReal.ofReal t *
            (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ t ≤ ‖ξ‖ ^ (-γ)}) ^ θ := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have heq : ENNReal.ofReal s *
        (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ s ≤ ‖ξ‖ ^ (-γ)}) ^ θ =
        C * ENNReal.ofReal (s ^ β) := by
      rw [dunklMeasure_norm_rpow_neg_ge R k a hd hγ hs0,
        ENNReal.ofReal_div_of_pos hd,
        show dunklAngularMass R k * (ENNReal.ofReal (s ^ (-d / γ)) / ENNReal.ofReal d) =
          (dunklAngularMass R k / ENNReal.ofReal d) * ENNReal.ofReal (s ^ (-d / γ)) by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc, mul_left_comm],
        ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hs0 _),
        ← Real.rpow_mul hs0.le, mul_left_comm, ← ENNReal.ofReal_mul hs0.le]
      congr 2
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs0]
      congr 1; dsimp [β]; ring
    rw [← heq]
    exact le_iSup₂ (f := fun t (_ : t ∈ Set.Ioi (0 : ℝ)) ↦ ENNReal.ofReal t *
      (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ t ≤ ‖ξ‖ ^ (-γ)}) ^ θ) s hs
  by_contra hne_top
  set S := ⨆ t ∈ Set.Ioi (0 : ℝ),
    ENNReal.ofReal t * (dunklMeasure R k a {ξ : E | ξ ≠ 0 ∧ t ≤ ‖ξ‖ ^ (-γ)}) ^ θ
  have hC_real : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_ne_top
  let K : ℝ := S.toReal / C.toReal + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let s : ℝ := K ^ (1 / β)
  have hs : 0 < s := Real.rpow_pos_of_pos hK _
  have hsβ : s ^ β = K := by
    dsimp [s]; rw [← Real.rpow_mul hK.le, one_div_mul_cancel hβ, Real.rpow_one]
  have hle : C * ENNReal.ofReal K ≤ S := by
    rw [← hsβ]
    exact hpt s hs
  have hle_real : C.toReal * K ≤ S.toReal := by
    have := ENNReal.toReal_mono hne_top hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at this
  have hlt : S.toReal < C.toReal * K := by
    dsimp [K]
    rw [mul_add, mul_div_cancel₀ _ hC_real.ne', mul_one]
    linarith
  exact hlt.not_ge hle_real

/-! ### 5. Rank-One Witness Evaluation and Radial Deformed Gaussian Integral -/

/-- Exact angular mass `ω_k = 2` for the rank-one root system `RootSystem.rankOne` with
constant multiplicity `fun _ ↦ κ`. -/
theorem dunklAngularMass_rankOne (κ : ℝ) :
    dunklAngularMass RootSystem.rankOne (fun _ ↦ κ) = 2 := by
  have hv_one : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      dunklRootWeight RootSystem.rankOne (fun _ ↦ κ) u = 1 := by
    intro u
    have hu : ‖(u : EuclideanSpace ℝ (Fin 1))‖ = 1 := norm_eq_of_mem_sphere u
    have hsq : ((u : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := by
      have hn : ‖(u : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by rw [hu, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Real.norm_eq_abs, sq_abs] at hn
    have hu0 : |(u : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    rw [dunklRootWeight_def]
    refine Finset.prod_eq_one fun α hα ↦ ?_
    change α ∈ ({RootSystem.rankOneUnit, -RootSystem.rankOneUnit} : Finset _) at hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    have hinner_abs : |⟪α, (u : EuclideanSpace ℝ (Fin 1))⟫| = 1 := by
      rcases hα with rfl | rfl
      · simpa [RootSystem.rankOneUnit, EuclideanSpace.inner_single_left] using hu0
      · simpa [RootSystem.rankOneUnit, inner_neg_left,
          EuclideanSpace.inner_single_left] using hu0
    rw [hinner_abs, Real.one_rpow]
  rw [dunklAngularMass_def]
  simp_rw [hv_one, ENNReal.ofReal_one]
  rw [lintegral_one, Measure.toSphere_apply_univ,
    finrank_euclideanSpace_fin, Nat.cast_one, one_mul,
    InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) 0 1]
  norm_num

/-- Exact ball volume on `EuclideanSpace ℝ (Fin 1)` for `RootSystem.rankOne` and `fun _ ↦ κ`
when `0 < 2 * κ + a - 1` and `0 < r`. -/
theorem dunklMeasure_ball_rankOne {κ a r : ℝ} (hd : 0 < 2 * κ + a - 1) (hr : 0 < r) :
    dunklMeasure RootSystem.rankOne (fun _ ↦ κ) a (Metric.ball 0 r) =
      ENNReal.ofReal (2 * r ^ (2 * κ + a - 1) / (2 * κ + a - 1)) := by
  have hdim : dunklHomogeneousDim RootSystem.rankOne (fun _ ↦ κ) a = 2 * κ + a - 1 := by
    rw [dunklHomogeneousDim_def, RootSystem.multiplicityIndex_rankOne_const,
      finrank_euclideanSpace_fin, Nat.cast_one]
    ring
  rw [dunklMeasure_ball RootSystem.rankOne (fun _ ↦ κ) a (hdim ▸ hd) hr,
    dunklAngularMass_rankOne, hdim, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two, mul_div_assoc]

/-- Integrability of the radial deformed Gaussian `x ↦ exp (-b * ‖x‖ ^ a)` with respect to
`dunklMeasure R k a` when `0 ≤ k` on `R.roots`, `0 < a`, `0 < d_{k,a}`, and `0 < b`. -/
theorem integrable_exp_neg_norm_rpow_dunklMeasure [Nontrivial E] (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a b : ℝ} (ha : 0 < a) (hd : 0 < dunklHomogeneousDim R k a)
    (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ a)) (dunklMeasure R k a) := by
  have hmeas : Measurable fun x : E ↦ Real.exp (-b * ‖x‖ ^ a) :=
    Real.measurable_exp.comp ((continuous_norm.measurable.pow_const a).const_mul (-b))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (-b * r ^ a))
  have hg_meas : Measurable g :=
    (Real.measurable_exp.comp ((measurable_id.pow_const a).const_mul (-b))).ennreal_ofReal
  have hcongr : (fun x : E ↦ ENNReal.ofReal ‖Real.exp (-b * ‖x‖ ^ a)‖) = fun x : E ↦ g ‖x‖ :=
    funext fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hcongr, lintegral_dunklMeasure_radial R k a hg_meas]
  refine ENNReal.mul_lt_top (dunklAngularMass_lt_top R hk) ?_
  have hprod : ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * g r =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1) * Real.exp (-b * r ^ a)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      (ENNReal.ofReal_mul (Real.rpow_nonneg (mem_Ioi.mp hr).le _)).symm
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) ha hb)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

/-- **Radial deformed Gaussian–Gamma integral** against `dunklMeasure R k a`:
`∫ x, exp (-b * ‖x‖ ^ a) ∂μ_{k,a} = (ω_k.toReal / a) * b ^ (-d_{k,a} / a) * Γ(d_{k,a} / a)`. -/
theorem integral_exp_neg_norm_rpow_dunklMeasure [Nontrivial E] (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.roots, 0 ≤ k α) {a b : ℝ} (ha : 0 < a) (hd : 0 < dunklHomogeneousDim R k a)
    (hb : 0 < b) :
    ∫ x : E, Real.exp (-b * ‖x‖ ^ a) ∂(dunklMeasure R k a) =
      (dunklAngularMass R k).toReal / a * b ^ (-dunklHomogeneousDim R k a / a) *
        Real.Gamma (dunklHomogeneousDim R k a / a) := by
  have hint := integrable_exp_neg_norm_rpow_dunklMeasure R hk ha hd hb
  have hnn : 0 ≤ᵐ[dunklMeasure R k a] fun x : E ↦ Real.exp (-b * ‖x‖ ^ a) :=
    ae_of_all _ fun _ ↦ (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.1]
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (-b * r ^ a))
  have hg_meas : Measurable g :=
    (Real.measurable_exp.comp ((measurable_id.pow_const a).const_mul (-b))).ennreal_ofReal
  have hr : ∫⁻ x : E, ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ a)) ∂(dunklMeasure R k a) =
      dunklAngularMass R k * ENNReal.ofReal (b ^ (-dunklHomogeneousDim R k a / a) * (1 / a) *
        Real.Gamma (dunklHomogeneousDim R k a / a)) := by
    change ∫⁻ x : E, g ‖x‖ ∂(dunklMeasure R k a) = _
    rw [lintegral_dunklMeasure_radial R k a hg_meas]
    congr 1
    have h1 : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1)) * g r =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (dunklHomogeneousDim R k a - 1) * Real.exp (-b * r ^ a)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
        (ENNReal.ofReal_mul (Real.rpow_nonneg (mem_Ioi.mp hr).le _)).symm
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) ha hb)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _) (Real.exp_pos _).le),
      integral_rpow_mul_exp_neg_mul_rpow ha (by linarith) hb]
    ring_nf
  rw [hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
    have := Real.Gamma_pos_of_pos (div_pos hd ha)
    positivity)]
  ring

end DunklMeasure

end MeasureTheory
