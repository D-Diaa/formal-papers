module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Reflection Root Systems, Weyl Groups, and Dunkl Measures

Euclidean root-system, finite reflection (Weyl) group, multiplicity function, Dunkl weight,
regular locus, and Dunkl measure infrastructure over real inner product spaces.

## Main declarations

* Hyperplane reflections: `PaperLib.Dunkl.reflection`, `PaperLib.Dunkl.reflection_def`,
  `PaperLib.Dunkl.reflection_apply`, `PaperLib.Dunkl.reflection_zero`,
  `PaperLib.Dunkl.reflection_zero_apply`, `PaperLib.Dunkl.reflection_self`,
  `PaperLib.Dunkl.reflection_symm`, `PaperLib.Dunkl.reflection_inv`,
  `PaperLib.Dunkl.reflection_reflection`, `PaperLib.Dunkl.reflection_involutive`,
  `PaperLib.Dunkl.reflection_inner`, `PaperLib.Dunkl.inner_reflection_right`,
  `PaperLib.Dunkl.inner_reflection_left`, `PaperLib.Dunkl.reflection_neg`,
  `PaperLib.Dunkl.reflection_smul`, `PaperLib.Dunkl.reflection_norm_sq_two`,
  `PaperLib.Dunkl.norm_sub_reflection`, `PaperLib.Dunkl.norm_sub_reflection_of_norm_sq_two`,
  `PaperLib.Dunkl.reflection_conj`, `PaperLib.Dunkl.reflection_eq_self_of_inner_eq_zero`,
  `PaperLib.Dunkl.reflection_eq_self_iff`.
* Root systems, Weyl groups, and multiplicities: `PaperLib.Dunkl.RootSystem`,
  `PaperLib.Dunkl.RootSystem.ne_zero`, `PaperLib.Dunkl.RootSystem.neg_mem_roots`,
  `PaperLib.Dunkl.RootSystem.neg_mem_roots_iff`, `PaperLib.Dunkl.RootSystem.IsNormalized`,
  `PaperLib.Dunkl.RootSystem.isNormalized_def`, `PaperLib.Dunkl.RootSystem.isNormalized_iff`,
  `PaperLib.Dunkl.RootSystem.posRoots`, `PaperLib.Dunkl.RootSystem.posRoots_def`,
  `PaperLib.Dunkl.RootSystem.mem_posRoots`, `PaperLib.Dunkl.RootSystem.posRoots_subset`,
  `PaperLib.Dunkl.RootSystem.disjoint_posRoots_neg`, `PaperLib.Dunkl.RootSystem.posRoots_union_neg`,
  `PaperLib.Dunkl.RootSystem.disjoint_posRoots_map_neg`,
  `PaperLib.Dunkl.RootSystem.posRoots_disjUnion_neg`,
  `PaperLib.Dunkl.RootSystem.card_roots_eq_two_mul_card_posRoots`,
  `PaperLib.Dunkl.RootSystem.weylGroup`, `PaperLib.Dunkl.RootSystem.weylGroup_def`,
  `PaperLib.Dunkl.RootSystem.reflection_mem_weylGroup`,
  `PaperLib.Dunkl.RootSystem.weylGroup_mem_roots`,
  `PaperLib.Dunkl.RootSystem.weylGroup_eq_self_of_mem_orthogonal`,
  `PaperLib.Dunkl.RootSystem.weylGroupPermHom`,
  `PaperLib.Dunkl.RootSystem.weylGroupPermHom_injective`,
  `PaperLib.Dunkl.RootSystem.instFiniteWeylGroup`, `PaperLib.Dunkl.RootSystem.IsMultiplicity`,
  `PaperLib.Dunkl.RootSystem.isMultiplicity_def`,
  `PaperLib.Dunkl.RootSystem.isMultiplicity_iff_reflection`,
  `PaperLib.Dunkl.RootSystem.dunklGamma`, `PaperLib.Dunkl.RootSystem.dunklGamma_def`,
  `PaperLib.Dunkl.RootSystem.dunklGamma_zero`, `PaperLib.Dunkl.RootSystem.dunklGamma_nonneg`,
  `PaperLib.Dunkl.RootSystem.dunklGamma_const`.
* Dunkl weights, regular locus, and Dunkl measures: `PaperLib.Dunkl.dunklWeight`,
  `PaperLib.Dunkl.dunklWeight_def`, `PaperLib.Dunkl.dunklWeight_nonneg`,
  `PaperLib.Dunkl.dunklWeight_zero_param`, `PaperLib.Dunkl.dunklWeight_neg`,
  `PaperLib.Dunkl.dunklWeight_sq_eq_prod_roots`, `PaperLib.Dunkl.continuous_dunklWeight`,
  `PaperLib.Dunkl.measurable_dunklWeight`, `PaperLib.Dunkl.dunklWeight_smul_of_ne_zero`,
  `PaperLib.Dunkl.dunklWeight_smul`, `PaperLib.Dunkl.dunklWeight_weylGroup`,
  `PaperLib.Dunkl.dunklWeight_pos_of_mem_regularSet`, `PaperLib.Dunkl.regularSet`,
  `PaperLib.Dunkl.regularSet_def`, `PaperLib.Dunkl.mem_regularSet_iff`,
  `PaperLib.Dunkl.mem_regularSet_iff_roots`, `PaperLib.Dunkl.isOpen_regularSet`,
  `PaperLib.Dunkl.regularSet_weylGroup_invariant`,
  `PaperLib.Dunkl.measure_compl_regularSet_eq_zero`,
  `PaperLib.Dunkl.volume_compl_regularSet_eq_zero`, `PaperLib.Dunkl.dunklMeasure`,
  `PaperLib.Dunkl.dunklMeasure_def`, `PaperLib.Dunkl.dunklMeasure_apply`,
  `PaperLib.Dunkl.dunklMeasure_apply'`, `PaperLib.Dunkl.dunklMeasure_zero_param`,
  `PaperLib.Dunkl.isLocallyFiniteMeasure_dunklMeasure`,
  `PaperLib.Dunkl.sigmaFinite_dunklMeasure`, `PaperLib.Dunkl.dunklMeasure_ae_iff`,
  `PaperLib.Dunkl.ae_dunklMeasure_iff`, `PaperLib.Dunkl.dunklMeasure_ball_pos`,
  `PaperLib.Dunkl.dunklMeasure_ball_lt_top`,
  `PaperLib.Dunkl.measurePreserving_linearIsometryEquiv`,
  `PaperLib.Dunkl.dunklMeasure_map_weylGroup`, `PaperLib.Dunkl.dunklMeasure_smul_set`,
  `PaperLib.Dunkl.dunklMeasure_ball_scaling`.
* Concrete non-degenerate instances and witnesses: `PaperLib.Dunkl.RootSystem.empty`,
  `PaperLib.Dunkl.RootSystem.isNormalized_empty`, `PaperLib.Dunkl.RootSystem.posRoots_empty`,
  `PaperLib.Dunkl.RootSystem.weylGroup_empty`, `PaperLib.Dunkl.RootSystem.isMultiplicity_empty`,
  `PaperLib.Dunkl.RootSystem.dunklWeight_empty`, `PaperLib.Dunkl.RootSystem.dunklMeasure_empty`,
  `PaperLib.Dunkl.RootSystem.typeA1`, `PaperLib.Dunkl.RootSystem.typeA1_roots`,
  `PaperLib.Dunkl.RootSystem.typeA1_isNormalized`, `PaperLib.Dunkl.RootSystem.typeA1_posRoots`,
  `PaperLib.Dunkl.RootSystem.typeA1_isMultiplicity_const`,
  `PaperLib.Dunkl.RootSystem.typeA1_dunklWeight_const`, `PaperLib.Dunkl.RootSystem.typeA2`,
  `PaperLib.Dunkl.RootSystem.typeA2_roots`, `PaperLib.Dunkl.RootSystem.typeA2_isNormalized`,
  `PaperLib.Dunkl.RootSystem.typeA2_posRoots`, `PaperLib.Dunkl.RootSystem.typeA2_card_posRoots`,
  `PaperLib.Dunkl.RootSystem.typeA2_card_roots`,
  `PaperLib.Dunkl.RootSystem.typeA2_isMultiplicity_const`,
  `PaperLib.Dunkl.RootSystem.typeA2_weylGroup_nonabelian`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.Dunkl

/-! ### Section 1: Hyperplane reflections in real inner product spaces -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Hyperplane reflection across `(ℝ ∙ α)ᗮ`. When `α = 0`, this is the identity on `E`. -/
@[expose] def reflection (α : E) : E ≃ₗᵢ[ℝ] E :=
  Submodule.reflection (ℝ ∙ α)ᗮ

/-- Definitional unfolding of `PaperLib.Dunkl.reflection`. -/
theorem reflection_def (α : E) : reflection α = Submodule.reflection (ℝ ∙ α)ᗮ := by rfl

/-- Explicit hyperplane reflection formula `reflection α x = x - (2 * ⟪x, α⟫_ℝ / ‖α‖ ^ 2) • α`. -/
theorem reflection_apply (α x : E) :
    reflection α x = x - (2 * ⟪x, α⟫_ℝ / ‖α‖ ^ 2) • α := by
  rw [reflection_def, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    real_inner_comm α x, neg_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat,
    mul_div_assoc']
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Reflecting across `0` is the identity linear isometry equivalence. -/
@[simp, grind =] theorem reflection_zero :
    reflection (0 : E) = LinearIsometryEquiv.refl ℝ E := by
  ext x; simp [reflection_apply]

/-- Pointwise evaluation of `PaperLib.Dunkl.reflection 0`. -/
theorem reflection_zero_apply (x : E) : reflection (0 : E) x = x := by simp

/-- Reflecting `α` across itself yields `-α`. -/
@[simp, grind =] theorem reflection_self (α : E) : reflection α α = -α :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg α

/-- Every hyperplane reflection is its own inverse equivalence. -/
@[simp, grind =] theorem reflection_symm (α : E) : (reflection α).symm = reflection α := by rfl

/-- Every hyperplane reflection is its own group inverse. -/
@[simp] theorem reflection_inv (α : E) : (reflection α)⁻¹ = reflection α := by rfl

/-- Applying `reflection α` twice yields the identity. -/
@[simp, grind =] theorem reflection_reflection (α x : E) :
    reflection α (reflection α x) = x :=
  Submodule.reflection_reflection (ℝ ∙ α)ᗮ x

/-- `reflection α` is an involution on `E`. -/
theorem reflection_involutive (α : E) : Function.Involutive (reflection α) :=
  reflection_reflection α

/-- `reflection α` preserves the real inner product. -/
theorem reflection_inner (α x y : E) :
    ⟪reflection α x, reflection α y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (reflection α).inner_map_map x y

/-- Inner product with `α` on the left is negated by `reflection α`. -/
@[simp, grind =] theorem inner_reflection_right (α x : E) :
    ⟪α, reflection α x⟫_ℝ = -⟪α, x⟫_ℝ := by
  calc
    ⟪α, reflection α x⟫_ℝ = ⟪reflection α α, reflection α (reflection α x)⟫_ℝ :=
      (reflection_inner α α (reflection α x)).symm
    _ = ⟪-α, x⟫_ℝ := by rw [reflection_self, reflection_reflection]
    _ = -⟪α, x⟫_ℝ := inner_neg_left α x

/-- Inner product with `α` on the right is negated by `reflection α`. -/
@[simp, grind =] theorem inner_reflection_left (α x : E) :
    ⟪reflection α x, α⟫_ℝ = -⟪x, α⟫_ℝ := by
  rw [real_inner_comm, inner_reflection_right, real_inner_comm]

/-- Reflecting across `-α` coincides with reflecting across `α`. -/
@[simp, grind =] theorem reflection_neg (α : E) : reflection (-α) = reflection α := by
  ext x
  simp only [reflection_apply, inner_neg_right, norm_neg, mul_neg, neg_div, neg_smul, smul_neg,
    neg_neg]

/-- Rescaling a vector by a nonzero scalar does not change its hyperplane reflection. -/
theorem reflection_smul {c : ℝ} (hc : c ≠ 0) (α : E) : reflection (c • α) = reflection α := by
  ext x
  rw [reflection_apply, reflection_apply, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, smul_smul]
  congr 2; field_simp [hc]

/-- Normalized reflection formula when `‖α‖ ^ 2 = 2`. -/
theorem reflection_norm_sq_two {α : E} (hα : ‖α‖ ^ 2 = 2) (x : E) :
    reflection α x = x - ⟪x, α⟫_ℝ • α := by
  rw [reflection_apply, hα, mul_div_cancel_left₀ _ (by norm_num)]

/-- Distance between `x` and `reflection α x` in terms of `|⟪x, α⟫_ℝ|` and `‖α‖`. -/
theorem norm_sub_reflection (α x : E) :
    ‖x - reflection α x‖ = 2 * |⟪x, α⟫_ℝ| / ‖α‖ := by
  rw [reflection_apply, sub_sub_cancel, norm_smul, Real.norm_eq_abs]
  by_cases hα : ‖α‖ = 0
  · simp [hα]
  · rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg ‖α‖), sq,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hα]

/-- Normalized reflection displacement norm when `‖α‖ ^ 2 = 2`. -/
theorem norm_sub_reflection_of_norm_sq_two {α : E} (hα : ‖α‖ ^ 2 = 2) (x : E) :
    ‖x - reflection α x‖ = Real.sqrt 2 * |⟪x, α⟫_ℝ| := by
  have hnorm : ‖α‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg α), hα]
  rw [norm_sub_reflection, hnorm]
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [hs]
  rw [Real.sq_sqrt zero_le_two, mul_comm]

/-- Linear isometry equivalences conjugate hyperplane reflections to hyperplane reflections. -/
theorem reflection_conj (g : E ≃ₗᵢ[ℝ] E) (α x : E) :
    reflection (g α) (g x) = g (reflection α x) := by
  rw [reflection_apply, reflection_apply, g.inner_map_map, g.norm_map, map_sub, map_smul]

/-- Vectors orthogonal to `α` are fixed by `reflection α`. -/
theorem reflection_eq_self_of_inner_eq_zero {α x : E} (hx : ⟪α, x⟫_ℝ = 0) :
    reflection α x = x := by
  have h0 : ⟪x, α⟫_ℝ = 0 := by rw [real_inner_comm, hx]
  rw [reflection_apply, h0, mul_zero, zero_div, zero_smul, sub_zero]

/-- A vector `x` is fixed by `reflection α` iff `⟪α, x⟫_ℝ = 0`. -/
theorem reflection_eq_self_iff (α x : E) : reflection α x = x ↔ ⟪α, x⟫_ℝ = 0 := by
  refine ⟨fun hx ↦ ?_, reflection_eq_self_of_inner_eq_zero⟩
  have hneg := congr_arg (fun y ↦ ⟪α, y⟫_ℝ) hx
  rw [inner_reflection_right] at hneg
  linarith

end Reflection

/-! ### Section 2: Finite root systems, positive roots, Weyl groups, and multiplicities -/

/-- A finite reflection root system in a real inner product space `E`, equipped with a regular
vector `regVec` separating the roots into positive and negative halves. -/
@[ext]
structure RootSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The finite set of roots in `E`. -/
  roots : Finset E
  /-- Zero is not a root. -/
  zero_not_mem : (0 : E) ∉ roots
  /-- The only scalar multiples of a root in `roots` are `±1` times itself. -/
  collinear_mem : ∀ α ∈ roots, ∀ c : ℝ, c • α ∈ roots → c = 1 ∨ c = -1
  /-- `roots` is closed under hyperplane reflections across its elements. -/
  reflection_mem : ∀ α ∈ roots, ∀ β ∈ roots, reflection α β ∈ roots
  /-- A regular vector not orthogonal to any root. -/
  regVec : E
  /-- Every root has nonzero inner product with `regVec`. -/
  regVec_inner_ne_zero : ∀ α ∈ roots, ⟪α, regVec⟫_ℝ ≠ 0

namespace RootSystem

section RootSystemAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : RootSystem E)

/-- Every root in `R.roots` is nonzero. -/
theorem ne_zero {α : E} (hα : α ∈ R.roots) : α ≠ 0 := by
  rintro rfl; exact R.zero_not_mem hα

/-- If `α ∈ R.roots`, then `-α ∈ R.roots`. -/
theorem neg_mem_roots {α : E} (hα : α ∈ R.roots) : -α ∈ R.roots := by
  simpa only [reflection_self] using R.reflection_mem α hα α hα

/-- Membership in `R.roots` is invariant under negation. -/
@[simp, grind =] theorem neg_mem_roots_iff (α : E) : -α ∈ R.roots ↔ α ∈ R.roots :=
  ⟨fun h ↦ by simpa only [neg_neg] using R.neg_mem_roots h, R.neg_mem_roots⟩

/-- A root system is normalized if every root satisfies `‖α‖ ^ 2 = 2`. -/
@[expose] def IsNormalized : Prop := ∀ α ∈ R.roots, ‖α‖ ^ 2 = 2

/-- Definitional unfolding of `RootSystem.IsNormalized`. -/
theorem isNormalized_def : R.IsNormalized ↔ ∀ α ∈ R.roots, ‖α‖ ^ 2 = 2 := by rfl

/-- Characterization of normalized root systems. -/
@[grind =] theorem isNormalized_iff : R.IsNormalized ↔ ∀ α ∈ R.roots, ‖α‖ ^ 2 = 2 := by rfl

/-- In a normalized root system, every root has squared norm `2`. -/
theorem IsNormalized.norm_sq_eq_two {R : RootSystem E} (hR : R.IsNormalized) {α : E}
    (hα : α ∈ R.roots) : ‖α‖ ^ 2 = 2 := hR α hα

/-- Reflection across a root of a normalized root system simplifies to `x - ⟪x, α⟫_ℝ • α`. -/
theorem IsNormalized.reflection_apply {R : RootSystem E} (hR : R.IsNormalized) {α : E}
    (hα : α ∈ R.roots) (x : E) : reflection α x = x - ⟪x, α⟫_ℝ • α :=
  PaperLib.Dunkl.reflection_norm_sq_two (hR α hα) x

/-- Displacement norm of a reflection across a root of a normalized root system. -/
theorem IsNormalized.norm_sub_reflection {R : RootSystem E} (hR : R.IsNormalized) {α : E}
    (hα : α ∈ R.roots) (x : E) : ‖x - reflection α x‖ = Real.sqrt 2 * |⟪x, α⟫_ℝ| :=
  norm_sub_reflection_of_norm_sq_two (hR α hα) x

/-- The positive roots selected by `R.regVec`: `{α ∈ R.roots | 0 < ⟪α, R.regVec⟫_ℝ}`. -/
@[expose] def posRoots : Finset E := R.roots.filter fun α ↦ 0 < ⟪α, R.regVec⟫_ℝ

/-- Definitional unfolding of `RootSystem.posRoots`. -/
theorem posRoots_def : R.posRoots = R.roots.filter fun α ↦ 0 < ⟪α, R.regVec⟫_ℝ := by rfl

/-- Membership characterization for `R.posRoots`. -/
@[simp, grind =] theorem mem_posRoots {α : E} :
    α ∈ R.posRoots ↔ α ∈ R.roots ∧ 0 < ⟪α, R.regVec⟫_ℝ :=
  Finset.mem_filter

/-- Every positive root belongs to `R.roots`. -/
theorem posRoots_subset : R.posRoots ⊆ R.roots := Finset.filter_subset _ _

/-- Membership in `R.roots` from membership in `R.posRoots`. -/
theorem mem_roots_of_mem_posRoots {α : E} (hα : α ∈ R.posRoots) : α ∈ R.roots :=
  R.posRoots_subset hα

/-- If `α` is a positive root, `-α` is not a positive root. -/
theorem neg_not_mem_posRoots {α : E} (hα : α ∈ R.posRoots) : -α ∉ R.posRoots := by
  simp only [mem_posRoots, inner_neg_left, not_and, not_lt] at hα ⊢
  intro _; linarith [hα.2]

/-- Every root is either positive or the negation of a positive root. -/
theorem mem_roots_iff_mem_posRoots_or_neg {α : E} :
    α ∈ R.roots ↔ α ∈ R.posRoots ∨ -α ∈ R.posRoots := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h.elim R.mem_roots_of_mem_posRoots fun hn ↦ ?_⟩
  · rcases lt_or_gt_of_ne (R.regVec_inner_ne_zero α hα) with hlt | hgt
    · exact Or.inr ((mem_posRoots R).mpr ⟨R.neg_mem_roots hα, by rw [inner_neg_left]; linarith⟩)
    · exact Or.inl ((mem_posRoots R).mpr ⟨hα, hgt⟩)
  · simpa only [neg_neg] using R.neg_mem_roots (R.mem_roots_of_mem_posRoots hn)

/-- The positive roots and their negations are disjoint (using `Finset.image`). -/
theorem disjoint_posRoots_neg [DecidableEq E] :
    Disjoint R.posRoots (R.posRoots.image (-·)) := by
  rw [Finset.disjoint_left]
  intro α hα hneg
  rcases Finset.mem_image.mp hneg with ⟨β, hβ, rfl⟩
  exact R.neg_not_mem_posRoots hβ hα

/-- The root system `R.roots` is the union of `R.posRoots` and `R.posRoots.image (-·)`. -/
theorem posRoots_union_neg [DecidableEq E] :
    R.posRoots ∪ R.posRoots.image (-·) = R.roots := by
  ext α
  rw [Finset.mem_union, Finset.mem_image, R.mem_roots_iff_mem_posRoots_or_neg]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨β, hβ, rfl⟩; simpa only [neg_neg] using hβ
  · intro h; exact ⟨-α, h, neg_neg α⟩

/-- `R.posRoots` is disjoint from its image under negation `(Equiv.neg E).toEmbedding`. -/
theorem disjoint_posRoots_map_neg :
    Disjoint R.posRoots (R.posRoots.map (Equiv.neg E).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro α hα hneg
  rcases Finset.mem_map.mp hneg with ⟨β, hβ, hEq⟩
  change -β = α at hEq; subst hEq
  exact R.neg_not_mem_posRoots hβ hα

/-- `R.roots` is the disjoint union of `R.posRoots` and its negation image. -/
theorem posRoots_disjUnion_neg :
    R.posRoots.disjUnion (R.posRoots.map (Equiv.neg E).toEmbedding)
      R.disjoint_posRoots_map_neg = R.roots := by
  ext α
  rw [Finset.mem_disjUnion, Finset.mem_map, R.mem_roots_iff_mem_posRoots_or_neg]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨β, hβ, hEq⟩; change -β = α at hEq; subst hEq; simpa only [neg_neg] using hβ
  · intro h; exact ⟨-α, h, neg_neg α⟩

/-- Total number of roots equals twice the number of positive roots. -/
theorem card_roots_eq_two_mul_card_posRoots : R.roots.card = 2 * R.posRoots.card := by
  rw [← R.posRoots_disjUnion_neg, Finset.card_disjUnion, Finset.card_map, two_mul]

/-- The Weyl (finite reflection) group of `R`, generated by hyperplane reflections across roots. -/
@[expose] def weylGroup : Subgroup (E ≃ₗᵢ[ℝ] E) :=
  Subgroup.closure (Set.range fun α : R.roots ↦ reflection α.1)

/-- Definitional unfolding of `RootSystem.weylGroup`. -/
theorem weylGroup_def :
    R.weylGroup = Subgroup.closure (Set.range fun α : R.roots ↦ reflection α.1) := by rfl

/-- Every root reflection belongs to the Weyl group `R.weylGroup`. -/
theorem reflection_mem_weylGroup {α : E} (hα : α ∈ R.roots) : reflection α ∈ R.weylGroup :=
  Subgroup.subset_closure ⟨⟨α, hα⟩, rfl⟩

private lemma weylGroup_inv_and_ortho_invariant {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) :
    (∀ β ∈ R.roots, g β ∈ R.roots) ∧ (∀ β ∈ R.roots, g.symm β ∈ R.roots) ∧
      (∀ u ∈ (Submodule.span ℝ (R.roots : Set E))ᗮ, g u = u) := by
  rw [weylGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨α, hα⟩, rfl⟩
    refine ⟨fun β hβ ↦ R.reflection_mem α hα β hβ,
      fun β hβ ↦ R.reflection_mem α hα β hβ, fun u hu ↦ ?_⟩
    exact reflection_eq_self_of_inner_eq_zero
      (Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hα) hu)
  | one => exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    refine ⟨fun β hβ ↦ ih₁.1 _ (ih₂.1 β hβ), fun β hβ ↦ ih₂.2.1 _ (ih₁.2.1 β hβ),
      fun u hu ↦ ?_⟩
    change g₁ (g₂ u) = u
    rw [ih₂.2.2 u hu, ih₁.2.2 u hu]
  | inv g _ ih =>
    refine ⟨ih.2.1, ih.1, fun u hu ↦ ?_⟩
    change g.symm u = u
    conv_lhs => rw [← ih.2.2 u hu]
    exact g.symm_apply_apply u

/-- Every Weyl group element preserves `R.roots`. -/
theorem weylGroup_mem_roots {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) {β : E}
    (hβ : β ∈ R.roots) : g β ∈ R.roots :=
  (R.weylGroup_inv_and_ortho_invariant hg).1 β hβ

/-- Membership in `R.roots` is invariant under the Weyl group. -/
@[simp, grind =] theorem weylGroup_mem_roots_iff {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup)
    (β : E) : g β ∈ R.roots ↔ β ∈ R.roots := by
  refine ⟨fun h ↦ ?_, R.weylGroup_mem_roots hg⟩
  have h' : g.symm (g β) ∈ R.roots := R.weylGroup_mem_roots (inv_mem hg) h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h'

/-- Every Weyl group element fixes `(Submodule.span ℝ (R.roots : Set E))ᗮ` pointwise. -/
theorem weylGroup_eq_self_of_mem_orthogonal {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) {u : E}
    (hu : u ∈ (Submodule.span ℝ (R.roots : Set E))ᗮ) : g u = u :=
  (R.weylGroup_inv_and_ortho_invariant hg).2.2 u hu

/-- The permutation representation of `R.weylGroup` on `R.roots`. -/
@[expose] def weylGroupPermHom : R.weylGroup →* Equiv.Perm R.roots where
  toFun g :=
    { toFun := fun β ↦ ⟨g.1 β.1, R.weylGroup_mem_roots g.2 β.2⟩
      invFun := fun β ↦ ⟨g.1.symm β.1, R.weylGroup_mem_roots (inv_mem g.2) β.2⟩
      left_inv := fun β ↦ Subtype.ext (g.1.left_inv β.1)
      right_inv := fun β ↦ Subtype.ext (g.1.right_inv β.1) }
  map_one' := by ext ⟨β, _⟩; rfl
  map_mul' g₁ g₂ := by ext ⟨β, _⟩; rfl

/-- Definitional unfolding of `RootSystem.weylGroupPermHom`. -/
theorem weylGroupPermHom_def :
    R.weylGroupPermHom =
      { toFun := fun g ↦
          { toFun := fun β ↦ ⟨g.1 β.1, R.weylGroup_mem_roots g.2 β.2⟩
            invFun := fun β ↦ ⟨g.1.symm β.1, R.weylGroup_mem_roots (inv_mem g.2) β.2⟩
            left_inv := fun β ↦ Subtype.ext (g.1.left_inv β.1)
            right_inv := fun β ↦ Subtype.ext (g.1.right_inv β.1) }
        map_one' := by ext ⟨β, _⟩; rfl
        map_mul' := fun g₁ g₂ ↦ by ext ⟨β, _⟩; rfl } := by rfl

/-- Evaluation of the Weyl group permutation representation on a root subtype. -/
@[simp, grind =] theorem weylGroupPermHom_apply (g : R.weylGroup) (β : R.roots) :
    (R.weylGroupPermHom g β).1 = g.1 β.1 := by rfl

/-- The permutation representation `R.weylGroupPermHom` on `R.roots` is injective. -/
theorem weylGroupPermHom_injective : Function.Injective R.weylGroupPermHom := by
  rw [injective_iff_map_eq_one]
  intro g hg
  ext x
  let S : Submodule ℝ E := Submodule.span ℝ (R.roots : Set E)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ R.roots.finite_toSet
  have hS : ∀ s ∈ S, g.1 s = s := fun s hs ↦ by
    induction hs using Submodule.span_induction with
    | mem α hα => exact congr_arg Subtype.val (Equiv.Perm.ext_iff.mp hg ⟨α, hα⟩)
    | zero => exact map_zero g.1
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
    | smul c _ _ ih => rw [map_smul, ih]
  obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) x
  rw [map_add, hS s hs, R.weylGroup_eq_self_of_mem_orthogonal g.2 hu]
  rfl

/-- Every root system has a finite Weyl group. -/
instance instFiniteWeylGroup : Finite R.weylGroup :=
  Finite.of_injective _ R.weylGroupPermHom_injective

/-- A function `k : E → ℝ` is a nonnegative Weyl-invariant multiplicity function for `R` if
`0 ≤ k α` on `R.roots` and `k (g α) = k α` for all `g ∈ R.weylGroup` and `α ∈ R.roots`. -/
@[expose] def IsMultiplicity (k : E → ℝ) : Prop :=
  (∀ α ∈ R.roots, 0 ≤ k α) ∧ (∀ g ∈ R.weylGroup, ∀ α ∈ R.roots, k (g α) = k α)

/-- Definitional unfolding of `RootSystem.IsMultiplicity`. -/
theorem isMultiplicity_def (k : E → ℝ) :
    R.IsMultiplicity k ↔
      (∀ α ∈ R.roots, 0 ≤ k α) ∧ (∀ g ∈ R.weylGroup, ∀ α ∈ R.roots, k (g α) = k α) := by rfl

/-- Weyl invariance of a multiplicity function equals invariance under root reflections. -/
theorem isMultiplicity_iff_reflection (k : E → ℝ) :
    R.IsMultiplicity k ↔
      (∀ α ∈ R.roots, 0 ≤ k α) ∧ (∀ α ∈ R.roots, ∀ β ∈ R.roots, k (reflection α β) = k β) := by
  refine ⟨fun ⟨h0, hW⟩ ↦ ⟨h0, fun α hα β hβ ↦ hW _ (R.reflection_mem_weylGroup hα) β hβ⟩,
    fun ⟨h0, hrefl⟩ ↦ ⟨h0, fun g hg ↦ ?_⟩⟩
  rw [weylGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with ⟨⟨α, hα⟩, rfl⟩; exact hrefl α hα
  | one => intro α _; rfl
  | mul g₁ g₂ _ hg₂ ih₁ ih₂ =>
    intro α hα
    change k (g₁ (g₂ α)) = k α
    rw [ih₁ _ (R.weylGroup_mem_roots hg₂ hα), ih₂ α hα]
  | inv g hg ih =>
    intro α hα
    have hstep := ih (g.symm α) (R.weylGroup_mem_roots (inv_mem hg) hα)
    rw [g.apply_symm_apply] at hstep
    exact hstep.symm

/-- Nonnegativity of a multiplicity function on `R.roots`. -/
theorem IsMultiplicity.nonneg {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {α : E} (hα : α ∈ R.roots) : 0 ≤ k α := hk.1 α hα

/-- Nonnegativity of a multiplicity function on `R.posRoots`. -/
theorem IsMultiplicity.nonneg_posRoots {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {α : E} (hα : α ∈ R.posRoots) : 0 ≤ k α := hk.1 α (R.mem_roots_of_mem_posRoots hα)

/-- Weyl-group invariance of a multiplicity function on `R.roots`. -/
theorem IsMultiplicity.map_weylGroup {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) {α : E} (hα : α ∈ R.roots) : k (g α) = k α :=
  hk.2 g hg α hα

/-- Every multiplicity function is even on `R.roots`: `k (-α) = k α`. -/
theorem IsMultiplicity.map_neg {R : RootSystem E} {k : E → ℝ} (hk : R.IsMultiplicity k)
    {α : E} (hα : α ∈ R.roots) : k (-α) = k α := by
  simpa only [reflection_self] using hk.map_weylGroup (R.reflection_mem_weylGroup hα) hα

/-- Any nonnegative constant function is a multiplicity function. -/
theorem IsMultiplicity.const {R : RootSystem E} {c : ℝ} (hc : 0 ≤ c) :
    R.IsMultiplicity (fun _ ↦ c) :=
  ⟨fun _ _ ↦ hc, fun _ _ _ _ ↦ rfl⟩

/-- The zero multiplicity function satisfies `R.IsMultiplicity 0`. -/
theorem IsMultiplicity.zero (R : RootSystem E) : R.IsMultiplicity 0 := IsMultiplicity.const le_rfl

/-- The Dunkl index `γ = ∑ α ∈ R.posRoots, k α`. -/
@[expose] def dunklGamma (k : E → ℝ) : ℝ := ∑ α ∈ R.posRoots, k α

/-- Definitional unfolding of `RootSystem.dunklGamma`. -/
theorem dunklGamma_def (k : E → ℝ) : R.dunklGamma k = ∑ α ∈ R.posRoots, k α := by rfl

/-- The Dunkl index of the zero multiplicity is `0`. -/
@[simp, grind =] theorem dunklGamma_zero : R.dunklGamma 0 = 0 := by simp [dunklGamma_def]

/-- The Dunkl index is nonnegative when `k` is nonnegative on positive roots. -/
theorem dunklGamma_nonneg {k : E → ℝ} (hk : ∀ α ∈ R.posRoots, 0 ≤ k α) :
    0 ≤ R.dunklGamma k :=
  Finset.sum_nonneg hk

/-- The Dunkl index of a constant multiplicity `c` equals `R.posRoots.card * c`. -/
theorem dunklGamma_const (c : ℝ) : R.dunklGamma (fun _ ↦ c) = (R.posRoots.card : ℝ) * c := by
  simp [dunklGamma_def, nsmul_eq_mul]

end RootSystemAPI

end RootSystem

/-! ### Section 3: Dunkl weight, regular locus, and Dunkl measure -/

section WeightAndRegularSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Dunkl weight function `w_k(x) = ∏ α ∈ R.posRoots, |⟪α, x⟫_ℝ| ^ (2 * k α)`. -/
@[expose] def dunklWeight (R : RootSystem E) (k : E → ℝ) (x : E) : ℝ :=
  ∏ α ∈ R.posRoots, |⟪α, x⟫_ℝ| ^ (2 * k α)

/-- Definitional unfolding of `PaperLib.Dunkl.dunklWeight`. -/
theorem dunklWeight_def (R : RootSystem E) (k : E → ℝ) (x : E) :
    dunklWeight R k x = ∏ α ∈ R.posRoots, |⟪α, x⟫_ℝ| ^ (2 * k α) := by rfl

/-- The Dunkl weight is everywhere nonnegative. -/
theorem dunklWeight_nonneg (R : RootSystem E) (k : E → ℝ) (x : E) :
    0 ≤ dunklWeight R k x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- At zero multiplicity `k = 0`, the Dunkl weight is identically `1`. -/
@[simp, grind =] theorem dunklWeight_zero_param (R : RootSystem E) (x : E) :
    dunklWeight R 0 x = 1 := by
  simp [dunklWeight_def]

/-- The Dunkl weight is an even function of `x`. -/
@[simp, grind =] theorem dunklWeight_neg (R : RootSystem E) (k : E → ℝ) (x : E) :
    dunklWeight R k (-x) = dunklWeight R k x := by
  simp only [dunklWeight_def, inner_neg_right, abs_neg]

/-- When `k` is even on `R.roots`, `dunklWeight R k x ^ 2` equals the product over `R.roots`. -/
theorem dunklWeight_sq_eq_prod_roots (R : RootSystem E) {k : E → ℝ}
    (hk_neg : ∀ α ∈ R.roots, k (-α) = k α) (x : E) :
    dunklWeight R k x ^ 2 = ∏ α ∈ R.roots, |⟪α, x⟫_ℝ| ^ (2 * k α) := by
  rw [← R.posRoots_disjUnion_neg, Finset.prod_disjUnion, Finset.prod_map, sq, dunklWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun α hα ↦ ?_
  have hneg : k (-α) = k α := hk_neg α (R.mem_roots_of_mem_posRoots hα)
  change |⟪α, x⟫_ℝ| ^ (2 * k α) = |⟪-α, x⟫_ℝ| ^ (2 * k (-α))
  rw [inner_neg_left, abs_neg, hneg]

/-- Continuity of `dunklWeight R k` whenever `0 ≤ k α` on `R.posRoots`. -/
theorem continuous_dunklWeight (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.posRoots, 0 ≤ k α) : Continuous (dunklWeight R k) := by
  unfold dunklWeight
  refine continuous_finsetProd _ fun α hα ↦ ?_
  have hcont : Continuous (fun x : E ↦ |⟪α, x⟫_ℝ|) :=
    continuous_abs.comp (continuous_const.inner continuous_id)
  exact hcont.rpow_const fun _ ↦ Or.inr (by linarith [hk α hα])

/-- Positive homogeneity of `dunklWeight R k` for nonzero scalars `c ≠ 0`. -/
theorem dunklWeight_smul_of_ne_zero (R : RootSystem E) (k : E → ℝ) {c : ℝ} (hc : c ≠ 0)
    (x : E) :
    dunklWeight R k (c • x) = |c| ^ (2 * R.dunklGamma k) * dunklWeight R k x := by
  simp only [dunklWeight_def, real_inner_smul_right, abs_mul]
  have hprod :
      (∏ α ∈ R.posRoots, (|c| * |⟪α, x⟫_ℝ|) ^ (2 * k α)) =
        ∏ α ∈ R.posRoots, |c| ^ (2 * k α) * |⟪α, x⟫_ℝ| ^ (2 * k α) :=
    Finset.prod_congr rfl fun α _ ↦ Real.mul_rpow (abs_nonneg c) (abs_nonneg _)
  rw [hprod, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (abs_pos.mpr hc),
    ← Finset.mul_sum, RootSystem.dunklGamma_def]

/-- Positive homogeneity of `dunklWeight R k` of degree `2 * R.dunklGamma k` for all `c : ℝ`
when `0 ≤ k α` on `R.posRoots`. -/
theorem dunklWeight_smul (R : RootSystem E) {k : E → ℝ} (hk : ∀ α ∈ R.posRoots, 0 ≤ k α)
    (c : ℝ) (x : E) :
    dunklWeight R k (c • x) = |c| ^ (2 * R.dunklGamma k) * dunklWeight R k x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [dunklWeight_def, zero_smul, inner_zero_right, abs_zero]
    have hsum :
        (∏ α ∈ R.posRoots, (0 : ℝ) ^ (2 * k α)) = (0 : ℝ) ^ (∑ α ∈ R.posRoots, 2 * k α) :=
      (Real.rpow_sum_of_nonneg le_rfl fun α hα ↦ mul_nonneg zero_le_two (hk α hα)).symm
    rw [hsum, ← Finset.mul_sum, ← RootSystem.dunklGamma_def]
    by_cases hg : R.dunklGamma k = 0
    · have hsum0 : ∑ α ∈ R.posRoots, k α = 0 := by rw [← RootSystem.dunklGamma_def]; exact hg
      have hk0 : ∀ α ∈ R.posRoots, k α = 0 := fun α hα ↦ by
        have hle := Finset.single_le_sum hk hα
        linarith [hk α hα, hsum0, hle]
      have hprod1 : (∏ α ∈ R.posRoots, |⟪α, x⟫_ℝ| ^ (2 * k α)) = 1 :=
        Finset.prod_eq_one fun α hα ↦ by simp [hk0 α hα]
      simp [hg, hprod1]
    · simp [Real.zero_rpow (mul_ne_zero two_ne_zero hg)]
  · exact dunklWeight_smul_of_ne_zero R k hc x

/-- Weyl-group invariance of the Dunkl weight for any multiplicity function `k`. -/
theorem dunklWeight_weylGroup (R : RootSystem E) {k : E → ℝ} (hk : R.IsMultiplicity k)
    {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) (x : E) :
    dunklWeight R k (g x) = dunklWeight R k x := by
  have hsq : dunklWeight R k (g x) ^ 2 = dunklWeight R k x ^ 2 := by
    rw [dunklWeight_sq_eq_prod_roots R (fun α hα ↦ hk.map_neg hα),
      dunklWeight_sq_eq_prod_roots R (fun α hα ↦ hk.map_neg hα)]
    refine Finset.prod_bij (fun α _ ↦ g.symm α)
      (fun α hα ↦ R.weylGroup_mem_roots (inv_mem hg) hα)
      (fun _ _ _ _ h ↦ g.symm.injective h)
      (fun β hβ ↦ ⟨g β, R.weylGroup_mem_roots hg hβ, g.symm_apply_apply β⟩)
      (fun α hα ↦ ?_)
    have hinner : ⟪α, g x⟫_ℝ = ⟪g.symm α, x⟫_ℝ := by
      calc ⟪α, g x⟫_ℝ = ⟪g (g.symm α), g x⟫_ℝ := by rw [g.apply_symm_apply]
        _ = ⟪g.symm α, x⟫_ℝ := g.inner_map_map _ _
    have hk_eq : k (g.symm α) = k α := hk.map_weylGroup (inv_mem hg) hα
    rw [hinner, hk_eq]
  exact (sq_eq_sq₀ (dunklWeight_nonneg R k (g x)) (dunklWeight_nonneg R k x)).mp hsq

/-- The regular locus of `R`: points not lying on any root hyperplane `⟪α, ·⟫_ℝ = 0`. -/
@[expose] def regularSet (R : RootSystem E) : Set E :=
  {x | ∀ α ∈ R.posRoots, ⟪α, x⟫_ℝ ≠ 0}

/-- Definitional unfolding of `PaperLib.Dunkl.regularSet`. -/
theorem regularSet_def (R : RootSystem E) :
    regularSet R = {x | ∀ α ∈ R.posRoots, ⟪α, x⟫_ℝ ≠ 0} := by rfl

/-- Membership characterization for `PaperLib.Dunkl.regularSet`. -/
@[grind =] theorem mem_regularSet_iff (R : RootSystem E) (x : E) :
    x ∈ regularSet R ↔ ∀ α ∈ R.posRoots, ⟪α, x⟫_ℝ ≠ 0 := by rfl

/-- Membership in `PaperLib.Dunkl.regularSet` expressed over all roots `R.roots`. -/
theorem mem_regularSet_iff_roots (R : RootSystem E) (x : E) :
    x ∈ regularSet R ↔ ∀ α ∈ R.roots, ⟪α, x⟫_ℝ ≠ 0 := by
  refine ⟨fun hx α hα ↦ ?_, fun hx α hα ↦ hx α (R.mem_roots_of_mem_posRoots hα)⟩
  rcases R.mem_roots_iff_mem_posRoots_or_neg.mp hα with hp | hn
  · exact hx α hp
  · have h := hx (-α) hn; rwa [inner_neg_left, neg_ne_zero] at h

/-- The regular vector `R.regVec` belongs to `regularSet R`. -/
theorem regVec_mem_regularSet (R : RootSystem E) : R.regVec ∈ regularSet R :=
  (mem_regularSet_iff_roots R R.regVec).mpr R.regVec_inner_ne_zero

/-- The regular locus `regularSet R` is always nonempty. -/
theorem regularSet_nonempty (R : RootSystem E) : (regularSet R).Nonempty :=
  ⟨R.regVec, regVec_mem_regularSet R⟩

/-- On the regular locus `regularSet R`, the Dunkl weight is strictly positive. -/
theorem dunklWeight_pos_of_mem_regularSet (R : RootSystem E) (k : E → ℝ) {x : E}
    (hx : x ∈ regularSet R) : 0 < dunklWeight R k x :=
  Finset.prod_pos fun α hα ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hx α hα)) _

/-- The regular locus `regularSet R` is an open subset of `E`. -/
theorem isOpen_regularSet (R : RootSystem E) : IsOpen (regularSet R) := by
  have heq : regularSet R = ⋂ α ∈ R.posRoots, {x : E | ⟪α, x⟫_ℝ ≠ 0} := by
    ext x; simp [mem_regularSet_iff]
  rw [heq]
  refine R.posRoots.finite_toSet.isOpen_biInter fun α _ ↦ ?_
  exact isOpen_compl_singleton.preimage (continuous_const.inner continuous_id)

/-- Membership in `regularSet R` is invariant under the Weyl group. -/
theorem mem_regularSet_weylGroup_iff (R : RootSystem E) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ R.weylGroup) (x : E) : g x ∈ regularSet R ↔ x ∈ regularSet R := by
  simp only [mem_regularSet_iff_roots]
  refine ⟨fun hx β hβ ↦ ?_, fun hx α hα ↦ ?_⟩
  · have h := hx (g β) (R.weylGroup_mem_roots hg hβ); rwa [g.inner_map_map] at h
  · have h := hx (g.symm α) (R.weylGroup_mem_roots (inv_mem hg) hα)
    rwa [← g.inner_map_map, g.apply_symm_apply] at h

/-- Preimage invariance of `regularSet R` under any element of `R.weylGroup`. -/
theorem regularSet_weylGroup_invariant (R : RootSystem E) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ R.weylGroup) : g ⁻¹' regularSet R = regularSet R := by
  ext x; exact mem_regularSet_weylGroup_iff R hg x

/-- Image invariance of `regularSet R` under any element of `R.weylGroup`. -/
theorem image_regularSet_weylGroup (R : RootSystem E) {g : E ≃ₗᵢ[ℝ] E}
    (hg : g ∈ R.weylGroup) : g '' regularSet R = regularSet R := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨g.symm y, (mem_regularSet_weylGroup_iff R (inv_mem hg) y).mpr hy,
    g.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (mem_regularSet_weylGroup_iff R hg x).mpr hx

end WeightAndRegularSet

section MeasureSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The Dunkl measure `μ_k` associated with `R`, multiplicity `k`, and reference `μ`. -/
@[expose] def dunklMeasure (R : RootSystem E) (k : E → ℝ) (μ : Measure E) : Measure E :=
  μ.withDensity fun x ↦ ENNReal.ofReal (dunklWeight R k x)

/-- Definitional unfolding of `PaperLib.Dunkl.dunklMeasure`. -/
theorem dunklMeasure_def (R : RootSystem E) (k : E → ℝ) (μ : Measure E) :
    dunklMeasure R k μ = μ.withDensity fun x ↦ ENNReal.ofReal (dunklWeight R k x) := by rfl

/-- Evaluation of `dunklMeasure R k μ` on a measurable set `s`. -/
theorem dunklMeasure_apply (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    {s : Set E} (hs : MeasurableSet s) :
    dunklMeasure R k μ s = ∫⁻ x in s, ENNReal.ofReal (dunklWeight R k x) ∂μ :=
  withDensity_apply _ hs

/-- Evaluation of `dunklMeasure R k μ` on any set `s` when `μ` is `SFinite`. -/
theorem dunklMeasure_apply' (R : RootSystem E) (k : E → ℝ) (μ : Measure E) [SFinite μ]
    (s : Set E) :
    dunklMeasure R k μ s = ∫⁻ x in s, ENNReal.ofReal (dunklWeight R k x) ∂μ :=
  withDensity_apply' _ s

/-- At zero multiplicity `k = 0`, the Dunkl measure coincides with `μ`. -/
@[simp, grind =] theorem dunklMeasure_zero_param (R : RootSystem E) (μ : Measure E) :
    dunklMeasure R 0 μ = μ := by
  simp [dunklMeasure_def]

/-- `dunklMeasure R k μ` is σ-finite whenever `μ` is σ-finite. -/
instance instSigmaFiniteDunklMeasure (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [SigmaFinite μ] : SigmaFinite (dunklMeasure R k μ) :=
  SigmaFinite.withDensity_ofReal _

/-- `dunklMeasure R k μ` is σ-finite whenever `μ` is σ-finite. -/
theorem sigmaFinite_dunklMeasure (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [SigmaFinite μ] : SigmaFinite (dunklMeasure R k μ) := inferInstance

/-- `dunklMeasure R k μ` is always absolutely continuous with respect to `μ`. -/
theorem dunklMeasure_absolutelyContinuous (R : RootSystem E) (k : E → ℝ) (μ : Measure E) :
    dunklMeasure R k μ ≪ μ :=
  withDensity_absolutelyContinuous _ _

section BorelSection

variable [BorelSpace E]

/-- Measurability of the Dunkl weight function `dunklWeight R k`. -/
theorem measurable_dunklWeight (R : RootSystem E) (k : E → ℝ) :
    Measurable (dunklWeight R k) := by
  unfold dunklWeight
  refine Finset.measurable_prod _ fun α _ ↦ ?_
  have hcont : Continuous (fun x : E ↦ |⟪α, x⟫_ℝ|) :=
    continuous_abs.comp (continuous_const.inner continuous_id)
  exact hcont.measurable.pow_const _

/-- Measurability of the regular locus `regularSet R`. -/
theorem measurableSet_regularSet (R : RootSystem E) : MeasurableSet (regularSet R) :=
  (isOpen_regularSet R).measurableSet

/-- Local finiteness of `dunklMeasure R k μ` when `μ` is locally finite and `0 ≤ k α` on
`R.posRoots`. -/
theorem isLocallyFiniteMeasure_dunklMeasure (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.posRoots, 0 ≤ k α) (μ : Measure E) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (dunklMeasure R k μ) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_dunklWeight R hk)

section HaarSection

variable [FiniteDimensional ℝ E]

/-- The complement of `regularSet R` has measure zero under any additive Haar measure `μ`. -/
theorem measure_compl_regularSet_eq_zero (R : RootSystem E) (μ : Measure E)
    [μ.IsAddHaarMeasure] : μ (regularSet R)ᶜ = 0 := by
  have heq : (regularSet R)ᶜ = ⋃ α ∈ R.posRoots, ((ℝ ∙ α)ᗮ : Set E) := by
    ext x
    simp only [mem_compl_iff, mem_regularSet_iff, not_forall, not_not, mem_iUnion,
      SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, exists_prop]
    simp_rw [real_inner_comm x _]
  rw [heq]
  refine (measure_biUnion_null_iff R.posRoots.countable_toSet).mpr fun α hα ↦ ?_
  refine Measure.addHaar_submodule μ (ℝ ∙ α)ᗮ ?_
  intro htop
  have hα0 : α ≠ 0 := R.ne_zero (R.mem_roots_of_mem_posRoots hα)
  have hmem : α ∈ (ℝ ∙ α)ᗮ := htop ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hmem
  exact hα0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hmem))

/-- The complement of `regularSet R` has Lebesgue volume zero. -/
theorem volume_compl_regularSet_eq_zero (R : RootSystem E) :
    (volume : Measure E) (regularSet R)ᶜ = 0 :=
  measure_compl_regularSet_eq_zero R volume

/-- Almost every point with respect to an additive Haar measure `μ` lies in `regularSet R`. -/
theorem regularSet_ae_mem (R : RootSystem E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ∈ regularSet R :=
  ae_iff.mpr (measure_compl_regularSet_eq_zero R μ)

/-- Any additive Haar `μ` is absolutely continuous with respect to `dunklMeasure R k μ`. -/
theorem absolutelyContinuous_dunklMeasure (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] : μ ≪ dunklMeasure R k μ := by
  refine withDensity_absolutelyContinuous'
    ((measurable_dunklWeight R k).ennreal_ofReal.aemeasurable) ?_
  filter_upwards [regularSet_ae_mem R μ] with x hx
  exact (ENNReal.ofReal_pos.mpr (dunklWeight_pos_of_mem_regularSet R k hx)).ne'

/-- Almost-everywhere equality with respect to `dunklMeasure R k μ` coincides with `μ`-a.e.
equality for any additive Haar measure `μ`. -/
theorem dunklMeasure_ae_iff {β : Type*} (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] {p q : E → β} :
    (p =ᵐ[dunklMeasure R k μ] q) ↔ (p =ᵐ[μ] q) := by
  refine withDensity_ae_eq (measurable_dunklWeight R k).ennreal_ofReal.aemeasurable ?_
  filter_upwards [regularSet_ae_mem R μ] with x hx
  exact (ENNReal.ofReal_pos.mpr (dunklWeight_pos_of_mem_regularSet R k hx)).ne'

/-- Almost-everywhere properties with respect to `dunklMeasure R k μ` coincide with `μ`-a.e.
properties for any additive Haar measure `μ`. -/
theorem ae_dunklMeasure_iff (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] {p : E → Prop} :
    (∀ᵐ x ∂dunklMeasure R k μ, p x) ↔ (∀ᵐ x ∂μ, p x) := by
  rw [dunklMeasure_def, ae_withDensity_iff (measurable_dunklWeight R k).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ by filter_upwards [h] with x hx _ using hx⟩
  filter_upwards [h, regularSet_ae_mem R μ] with x hx hxreg
  exact hx (ENNReal.ofReal_pos.mpr (dunklWeight_pos_of_mem_regularSet R k hxreg)).ne'

/-- Any nonempty open ball has strictly positive Dunkl measure. -/
theorem dunklMeasure_ball_pos (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : 0 < r) :
    0 < dunklMeasure R k μ (Metric.ball x r) := by
  have hμ : 0 < μ (Metric.ball x r) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
  exact pos_iff_ne_zero.mpr fun hzero ↦
    hμ.ne' (absolutelyContinuous_dunklMeasure R k μ hzero)

/-- Every metric ball has finite Dunkl measure when `0 ≤ k α` on `R.posRoots`. -/
theorem dunklMeasure_ball_lt_top (R : RootSystem E) {k : E → ℝ}
    (hk : ∀ α ∈ R.posRoots, 0 ≤ k α) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) (r : ℝ) :
    dunklMeasure R k μ (Metric.ball x r) < ∞ := by
  have hloc : IsLocallyFiniteMeasure (dunklMeasure R k μ) :=
    isLocallyFiniteMeasure_dunklMeasure R hk μ
  exact measure_ball_lt_top

/-- Every linear isometry equivalence on a finite-dimensional real inner product space preserves
any additive Haar measure `μ`. -/
theorem measurePreserving_linearIsometryEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (g : E ≃ₗᵢ[ℝ] E) : MeasurePreserving g μ μ := by
  refine ⟨g.continuous.measurable, ?_⟩
  have hdet : LinearMap.det (g : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
  have hmap : Measure.map g μ =
      ENNReal.ofReal |(LinearMap.det (g : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  have hball : Measure.map g μ (Metric.ball (0 : E) 1) = μ (Metric.ball (0 : E) 1) := by
    rw [Measure.map_apply g.continuous.measurable measurableSet_ball]
    congr 1; ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, g.norm_map]
  have hpos : μ (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hfin : μ (Metric.ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [hmap, smul_apply, smul_eq_mul] at hball
  have hc : ENNReal.ofReal |(LinearMap.det (g : E →ₗ[ℝ] E))⁻¹| = 1 :=
    (ENNReal.mul_left_inj hpos hfin).mp (hball.trans (one_mul _).symm)
  rw [hmap, hc, one_smul]

/-- Every element of `R.weylGroup` preserves `dunklMeasure R k μ` when `R.IsMultiplicity k`. -/
theorem dunklMeasure_map_weylGroup (R : RootSystem E) {k : E → ℝ} (hk : R.IsMultiplicity k)
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E ≃ₗᵢ[ℝ] E} (hg : g ∈ R.weylGroup) :
    Measure.map g (dunklMeasure R k μ) = dunklMeasure R k μ := by
  ext s hs
  rw [Measure.map_apply g.continuous.measurable hs,
    dunklMeasure_apply R k μ (hs.preimage g.continuous.measurable),
    dunklMeasure_apply R k μ hs]
  have hmp : MeasurePreserving g μ μ := measurePreserving_linearIsometryEquiv μ g
  calc
    ∫⁻ x in g ⁻¹' s, ENNReal.ofReal (dunklWeight R k x) ∂μ
        = ∫⁻ x in g ⁻¹' s, ENNReal.ofReal (dunklWeight R k (g x)) ∂μ := by
          refine setLIntegral_congr_fun (hs.preimage g.continuous.measurable) fun x _ ↦ ?_
          rw [dunklWeight_weylGroup R hk hg x]
    _ = ∫⁻ y in s, ENNReal.ofReal (dunklWeight R k y) ∂μ :=
          hmp.setLIntegral_comp_preimage_emb g.toMeasurableEquiv.measurableEmbedding
            (fun y ↦ ENNReal.ofReal (dunklWeight R k y)) s

/-- Scaling behavior of `dunklMeasure R k μ` on arbitrary sets under nonzero dilations `c ≠ 0`. -/
theorem dunklMeasure_smul_set (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) (s : Set E) :
    dunklMeasure R k μ (c • s) =
      ENNReal.ofReal (|c| ^ ((Module.finrank ℝ E : ℝ) + 2 * R.dunklGamma k)) *
        dunklMeasure R k μ s := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 c hc)).toMeasurableEquiv
  have he_coe : (e : E → E) = fun x ↦ c • x := rfl
  have hmap : Measure.map e μ = ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • μ := by
    simpa only [he_coe] using Measure.map_addHaar_smul μ hc
  have hlhs :
      ∫⁻ y in c • s, ENNReal.ofReal (dunklWeight R k y) ∂Measure.map e μ =
        ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| * dunklMeasure R k μ (c • s) := by
    rw [hmap, Measure.restrict_smul, lintegral_smul_measure, dunklMeasure_apply']
    rfl
  have hrhs :
      ∫⁻ y in c • s, ENNReal.ofReal (dunklWeight R k y) ∂Measure.map e μ =
        ENNReal.ofReal (|c| ^ (2 * R.dunklGamma k)) * dunklMeasure R k μ s := by
    rw [e.measurableEmbedding.restrict_map, e.measurableEmbedding.lintegral_map]
    have hpre : e ⁻¹' (c • s) = s := by
      rw [he_coe, ← Set.image_smul]
      exact Set.preimage_image_eq s (smul_right_injective E hc)
    rw [hpre, dunklMeasure_apply']
    have hfun :
        (fun x ↦ ENNReal.ofReal (dunklWeight R k (e x))) =
          fun x ↦ ENNReal.ofReal (|c| ^ (2 * R.dunklGamma k)) *
            ENNReal.ofReal (dunklWeight R k x) := by
      ext x
      rw [he_coe, dunklWeight_smul_of_ne_zero R k hc x,
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg c) _)]
    rw [hfun]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have heq := hlhs.symm.trans hrhs
  have hpos : 0 < |c ^ Module.finrank ℝ E| := abs_pos.mpr (pow_ne_zero _ hc)
  have hmul := congr_arg (fun t ↦ ENNReal.ofReal |c ^ Module.finrank ℝ E| * t) heq
  rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, abs_inv, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_pow,
    ← Real.rpow_natCast |c|, ← Real.rpow_add (abs_pos.mpr hc)] at hmul
  exact hmul

/-- Homogeneous scaling of Dunkl-measure balls centered at `0` for any `0 < l` and `r : ℝ`. -/
theorem dunklMeasure_ball_scaling (R : RootSystem E) (k : E → ℝ) (μ : Measure E)
    [μ.IsAddHaarMeasure] {l : ℝ} (hl : 0 < l) (r : ℝ) :
    dunklMeasure R k μ (Metric.ball (0 : E) (l * r)) =
      ENNReal.ofReal (l ^ ((Module.finrank ℝ E : ℝ) + 2 * R.dunklGamma k)) *
        dunklMeasure R k μ (Metric.ball (0 : E) r) := by
  have hball : Metric.ball (0 : E) (l * r) = l • Metric.ball (0 : E) r := by
    rw [_root_.smul_ball hl.ne' (0 : E) r, smul_zero, Real.norm_of_nonneg hl.le]
  rw [hball, dunklMeasure_smul_set R k μ hl.ne', abs_of_pos hl]

end HaarSection

end BorelSection

end MeasureSection

/-! ### Section 4: Concrete non-degenerate root systems and witnesses -/

namespace RootSystem

/-- The empty root system on any real inner product space `E`. -/
@[expose] def empty (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    RootSystem E where
  roots := ∅
  zero_not_mem := Finset.notMem_empty 0
  collinear_mem _ h := absurd h (Finset.notMem_empty _)
  reflection_mem _ h := absurd h (Finset.notMem_empty _)
  regVec := 0
  regVec_inner_ne_zero _ h := absurd h (Finset.notMem_empty _)

/-- The empty root system is normalized. -/
theorem isNormalized_empty (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (empty E).IsNormalized :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- The empty root system has no positive roots. -/
@[simp, grind =] theorem posRoots_empty (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : (empty E).posRoots = ∅ := by
  ext x; simp [posRoots_def, empty]

/-- The Weyl group of the empty root system is trivial. -/
@[simp, grind =] theorem weylGroup_empty (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : (empty E).weylGroup = ⊥ := by
  rw [weylGroup_def, Subgroup.closure_eq_bot_iff]
  rintro g ⟨⟨α, hα⟩, _⟩; exact absurd hα (Finset.notMem_empty _)

/-- Any function `k` is a multiplicity function on the empty root system. -/
theorem isMultiplicity_empty (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : E → ℝ) : (empty E).IsMultiplicity k :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- The Dunkl weight of the empty root system is identically `1`. -/
@[simp, grind =] theorem dunklWeight_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (k : E → ℝ) (x : E) : dunklWeight (empty E) k x = 1 := by
  simp [dunklWeight_def]

/-- The Dunkl measure of the empty root system equals the reference measure `μ`. -/
@[simp, grind =] theorem dunklMeasure_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (k : E → ℝ) (μ : Measure E) :
    dunklMeasure (empty E) k μ = μ := by
  simp [dunklMeasure_def]

section ConcreteEuclidean

private lemma norm_sq_two_zero_not_mem {E : Type*} [NormedAddCommGroup E]
    {S : Finset E} (hS : ∀ α ∈ S, ‖α‖ ^ 2 = 2) : (0 : E) ∉ S := by
  intro h0; have h := hS 0 h0; norm_num at h

private lemma norm_sq_two_collinear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Finset E} (hS : ∀ α ∈ S, ‖α‖ ^ 2 = 2) :
    ∀ α ∈ S, ∀ c : ℝ, c • α ∈ S → c = 1 ∨ c = -1 := by
  intro α hα c hc
  have h1 := hS α hα; have h2 := hS (c • α) hc
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h1] at h2
  exact sq_eq_one_iff.mp (by linarith)

/-- Normalized rank-1 root system of type `A₁` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`),
with roots `{√2 • e₀, -(√2 • e₀)}`. -/
def typeA1 (n : ℕ) [NeZero n] : RootSystem (EuclideanSpace ℝ (Fin n)) :=
  let α₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (Real.sqrt 2)
  have hα₀ : ‖α₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]; simp [α₀]
  have hnorm : ∀ α ∈ ({α₀, -α₀} : Finset (EuclideanSpace ℝ (Fin n))), ‖α‖ ^ 2 = 2 := by
    intro α hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · exact hα₀
    · simpa only [norm_neg] using hα₀
  { roots := {α₀, -α₀}
    zero_not_mem := norm_sq_two_zero_not_mem hnorm
    collinear_mem := norm_sq_two_collinear hnorm
    reflection_mem := by
      intro α hα β hβ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα hβ ⊢
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
      · simp
      · rw [map_neg, reflection_self, neg_neg]; exact Or.inl rfl
      · rw [reflection_neg, reflection_self]; exact Or.inr rfl
      · rw [reflection_neg, map_neg, reflection_self, neg_neg]; exact Or.inl rfl
    regVec := EuclideanSpace.single 0 1
    regVec_inner_ne_zero := by
      intro α hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl
      · rw [EuclideanSpace.inner_single_left]; simp
      · rw [inner_neg_left, EuclideanSpace.inner_single_left]; simp }

/-- Roots of `RootSystem.typeA1 n`. -/
theorem typeA1_roots (n : ℕ) [NeZero n] :
    (typeA1 n).roots =
      {EuclideanSpace.single (0 : Fin n) (Real.sqrt 2),
        -EuclideanSpace.single (0 : Fin n) (Real.sqrt 2)} := by rfl

/-- `RootSystem.typeA1 n` is a normalized root system. -/
theorem typeA1_isNormalized (n : ℕ) [NeZero n] : (typeA1 n).IsNormalized := by
  intro α hα; rw [typeA1_roots] at hα
  have h0 : ‖EuclideanSpace.single (0 : Fin n) (Real.sqrt 2)‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl
  · exact h0
  · simpa only [norm_neg] using h0

/-- Positive roots of `RootSystem.typeA1 n` consist of the single root `√2 • e₀`. -/
@[simp, grind =] theorem typeA1_posRoots (n : ℕ) [NeZero n] :
    (typeA1 n).posRoots = {EuclideanSpace.single (0 : Fin n) (Real.sqrt 2)} := by
  ext α
  rw [mem_posRoots, typeA1_roots]
  change (α ∈ ({EuclideanSpace.single 0 (Real.sqrt 2),
      -EuclideanSpace.single 0 (Real.sqrt 2)} : Finset (EuclideanSpace ℝ (Fin n))) ∧
    0 < ⟪α, EuclideanSpace.single (0 : Fin n) 1⟫_ℝ) ↔
    α ∈ ({EuclideanSpace.single (0 : Fin n) (Real.sqrt 2)} : Finset _)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hpos⟩
    · rfl
    · exfalso
      rw [inner_neg_left, EuclideanSpace.inner_single_left] at hpos
      simp at hpos
      linarith [Real.sqrt_nonneg 2]
  · rintro rfl; exact ⟨Or.inl rfl, by rw [EuclideanSpace.inner_single_left]; simp⟩

/-- Any nonnegative constant `c` gives a multiplicity function on `RootSystem.typeA1 n`. -/
theorem typeA1_isMultiplicity_const (n : ℕ) [NeZero n] {c : ℝ} (hc : 0 ≤ c) :
    (typeA1 n).IsMultiplicity (fun _ ↦ c) := IsMultiplicity.const hc

/-- Explicit formula for the Dunkl weight of `typeA1 n` with constant multiplicity `c`. -/
theorem typeA1_dunklWeight_const (n : ℕ) [NeZero n] (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dunklWeight (typeA1 n) (fun _ ↦ c) x = (Real.sqrt 2 * |x 0|) ^ (2 * c) := by
  rw [dunklWeight_def, typeA1_posRoots, Finset.prod_singleton, EuclideanSpace.inner_single_left,
    conj_trivial, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]

private lemma a2_inner_eq (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma a2_norm_sq_diff (i j : Fin 3) (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp [hij, hij.symm]; norm_num

private lemma a2_reflection_mem_pos {α β : EuclideanSpace ℝ (Fin 3)}
    (hα : α = EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 ∨
      α = EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1 ∨
      α = EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1)
    (hβ : β = EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1 ∨
      β = EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1 ∨
      β = EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1) :
    reflection α β ∈
      ({EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1,
        EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1,
        EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1,
        -(EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1),
        -(EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1),
        -(EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1)} :
        Finset (EuclideanSpace ℝ (Fin 3))) := by
  have h1 := a2_norm_sq_diff 0 1 (by decide)
  have h2 := a2_norm_sq_diff 1 2 (by decide)
  have h3 := a2_norm_sq_diff 0 2 (by decide)
  have hstep : ∀ γ, ‖γ‖ ^ 2 = 2 → reflection γ β = β - ⟪β, γ⟫_ℝ • γ :=
    fun γ hγ ↦ reflection_norm_sq_two hγ β
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl (reflection_self _))))
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [hstep _ h1, a2_inner_eq]; ext i; fin_cases i <;> simp
  · refine Or.inr (Or.inl ?_)
    rw [hstep _ h1, a2_inner_eq]; ext i; fin_cases i <;> simp
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [hstep _ h2, a2_inner_eq]; ext i; fin_cases i <;> simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (reflection_self _)))))
  · refine Or.inl ?_
    rw [hstep _ h2, a2_inner_eq]; ext i; fin_cases i <;> simp
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [hstep _ h3, a2_inner_eq]; ext i; fin_cases i <;> simp
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    rw [hstep _ h3, a2_inner_eq]; ext i; fin_cases i <;> simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (reflection_self _)))))

/-- Normalized root system of type `A₂` in `EuclideanSpace ℝ (Fin 3)`, with roots
`{±(e₀ - e₁), ±(e₁ - e₂), ±(e₀ - e₂)}`. -/
def typeA2 : RootSystem (EuclideanSpace ℝ (Fin 3)) :=
  let α₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  let α₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1
  let α₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := {α₁, α₂, α₃, -α₁, -α₂, -α₃}
  have h1 : ‖α₁‖ ^ 2 = 2 := a2_norm_sq_diff 0 1 (by decide)
  have h2 : ‖α₂‖ ^ 2 = 2 := a2_norm_sq_diff 1 2 (by decide)
  have h3 : ‖α₃‖ ^ 2 = 2 := a2_norm_sq_diff 0 2 (by decide)
  have hnorm : ∀ α ∈ S, ‖α‖ ^ 2 = 2 := by
    intro α hα; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · simpa only [norm_neg] using h1
    · simpa only [norm_neg] using h2
    · simpa only [norm_neg] using h3
  { roots := S
    zero_not_mem := norm_sq_two_zero_not_mem hnorm
    collinear_mem := norm_sq_two_collinear hnorm
    reflection_mem := by
      intro α hα β hβ
      have hsplit : ∀ γ ∈ S, (γ = α₁ ∨ γ = α₂ ∨ γ = α₃) ∨
          (-γ = α₁ ∨ -γ = α₂ ∨ -γ = α₃) := by
        intro γ hγ; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hγ
        rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inl (neg_neg _))
        · exact Or.inr (Or.inr (Or.inl (neg_neg _)))
        · exact Or.inr (Or.inr (Or.inr (neg_neg _)))
      have hneg_S : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hsplit α hα with hαp | hαn <;> rcases hsplit β hβ with hβp | hβn
      · exact a2_reflection_mem_pos hαp hβp
      · rw [← neg_neg β, map_neg]; exact hneg_S _ (a2_reflection_mem_pos hαp hβn)
      · rw [← neg_neg α, reflection_neg]; exact a2_reflection_mem_pos hαn hβp
      · rw [← neg_neg α, reflection_neg, ← neg_neg β, map_neg]
        exact hneg_S _ (a2_reflection_mem_pos hαn hβn)
    regVec := EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1
    regVec_inner_ne_zero := by
      intro α hα
      have hval : ∀ v : EuclideanSpace ℝ (Fin 3),
          ⟪v, EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1⟫_ℝ = 2 * v 0 + v 1 := by
        intro v; rw [a2_inner_eq]; simp; ring
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
      rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [hval]; simp [α₁, α₂, α₃])
      all_goals norm_num }

/-- Roots of `RootSystem.typeA2`. -/
theorem typeA2_roots :
    typeA2.roots =
      {EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1,
       EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1,
       EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1,
       -(EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1),
       -(EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1),
       -(EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1)} := by rfl

/-- `RootSystem.typeA2` is a normalized root system. -/
theorem typeA2_isNormalized : typeA2.IsNormalized := by
  intro α hα; rw [typeA2_roots] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a2_norm_sq_diff 0 1 (by decide)
  · exact a2_norm_sq_diff 1 2 (by decide)
  · exact a2_norm_sq_diff 0 2 (by decide)
  · simpa only [norm_neg] using a2_norm_sq_diff 0 1 (by decide)
  · simpa only [norm_neg] using a2_norm_sq_diff 1 2 (by decide)
  · simpa only [norm_neg] using a2_norm_sq_diff 0 2 (by decide)

/-- Positive roots of `RootSystem.typeA2` are `{e₀ - e₁, e₁ - e₂, e₀ - e₂}`. -/
theorem typeA2_posRoots :
    typeA2.posRoots =
      {EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1,
       EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1,
       EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1} := by
  ext α
  rw [mem_posRoots, typeA2_roots]
  change (α ∈ ({EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1,
      EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1,
      EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1,
      -(EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1),
      -(EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1),
      -(EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1)} :
      Finset (EuclideanSpace ℝ (Fin 3))) ∧
    0 < ⟪α, EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1⟫_ℝ) ↔
    α ∈ ({EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1,
      EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1,
      EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1} : Finset _)
  have hval : ∀ v : EuclideanSpace ℝ (Fin 3),
      ⟪v, EuclideanSpace.single 0 2 + EuclideanSpace.single 1 1⟫_ℝ = 2 * v 0 + v 1 := by
    intro v; rw [a2_inner_eq]; simp; ring
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hα, hpos⟩
    rw [hval] at hpos
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exfalso; simp at hpos
    · exfalso; simp at hpos; linarith
    · exfalso; simp at hpos; linarith
  · intro hα
    refine ⟨?_, ?_⟩
    · rcases hα with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hval]; rcases hα with rfl | rfl | rfl <;> simp

/-- `RootSystem.typeA2` has `3` positive roots. -/
theorem typeA2_card_posRoots : typeA2.posRoots.card = 3 := by
  rw [typeA2_posRoots]
  have h12 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 1 1) ≠
      EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1 := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0; simp at this
  have h13 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - EuclideanSpace.single 1 1) ≠
      EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1 := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 1; simp at this
  have h23 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) - EuclideanSpace.single 2 1) ≠
      EuclideanSpace.single 0 1 - EuclideanSpace.single 2 1 := fun h ↦ by
    have := congr_fun (congr_arg WithLp.ofLp h) 0; simp at this
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

/-- `RootSystem.typeA2` has `6` roots in total. -/
theorem typeA2_card_roots : typeA2.roots.card = 6 := by
  rw [card_roots_eq_two_mul_card_posRoots, typeA2_card_posRoots]

/-- Any nonnegative constant `c` gives a multiplicity function on `RootSystem.typeA2`. -/
theorem typeA2_isMultiplicity_const {c : ℝ} (hc : 0 ≤ c) :
    typeA2.IsMultiplicity (fun _ ↦ c) := IsMultiplicity.const hc

/-- The Weyl group of `RootSystem.typeA2` is non-abelian (isomorphic to `S₃`). -/
theorem typeA2_weylGroup_nonabelian :
    ∃ g₁ ∈ typeA2.weylGroup, ∃ g₂ ∈ typeA2.weylGroup, g₁ * g₂ ≠ g₂ * g₁ := by
  let α₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  let α₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 - EuclideanSpace.single 2 1
  have hα₁ : α₁ ∈ typeA2.roots := by rw [typeA2_roots]; exact Finset.mem_insert_self _ _
  have hα₂ : α₂ ∈ typeA2.roots := by
    rw [typeA2_roots]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨reflection α₁, typeA2.reflection_mem_weylGroup hα₁,
    reflection α₂, typeA2.reflection_mem_weylGroup hα₂, fun h ↦ ?_⟩
  have heval := congr_arg (fun g : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) ↦
    (g α₁) 0) h
  change (reflection α₁ (reflection α₂ α₁)) 0 = (reflection α₂ (reflection α₁ α₁)) 0 at heval
  have hn1 : ‖α₁‖ ^ 2 = 2 := a2_norm_sq_diff 0 1 (by decide)
  have hn2 : ‖α₂‖ ^ 2 = 2 := a2_norm_sq_diff 1 2 (by decide)
  rw [reflection_norm_sq_two hn2, a2_inner_eq, reflection_self,
    reflection_norm_sq_two hn1, a2_inner_eq, reflection_norm_sq_two hn2, a2_inner_eq] at heval
  simp [α₁, α₂] at heval

end ConcreteEuclidean

end RootSystem

end PaperLib.Dunkl

end
