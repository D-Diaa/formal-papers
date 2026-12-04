module

public import PaperLib.Optimization.Convex.Biconvex.Problems
public import PaperLib.Optimization.Conic.VolumeCharacteristic

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cone-Biconvex Functions and Generalized Inequality Biconvex Programs

This module extends real-valued biconvex programming to generalized inequality constraints modeled
by proper convex cones (`ProperCone ℝ (G i)`) over product spaces `E × F`:

1. **Cone ordering, interior ray dominance, and concrete cone units**: monotonicity of
   `ProperCone.ConeLe` under addition and nonnegative scaling, the interior ray dominance theorem
   `PaperLib.ProperCone.exists_pos_coneLe_smul_of_mem_interior` (any element `z` is dominated by
   `s • e` for some `s > 0` whenever `e ∈ interior (K : Set G)`), and concrete interior units in
   the nonnegative real ray `ProperCone.positive ℝ ℝ`, the second-order cone
   `ProperCone.secondOrderCone`, and the positive semidefinite cone `ProperCone.psdCone`.
2. **Cone-convex and cone-biconvex functions**: `PaperLib.Optimization.ConeConvexOn`,
   `PaperLib.Optimization.ConeBiconvexOn`, biaffine inheritance
   `PaperLib.Optimization.BiaffineOn.coneBiconvexOn`, sublevel convexity/biconvexity
   (`sublevel_nonpos`, `isBiconvexOn_sublevel_nonpos`), and coordinatewise characterization over
   `ProperCone.nonnegOrthant`.
3. **Conic biconvex optimization programs and relaxations**:
   `PaperLib.Optimization.ConicBiconvexProgram`, feasibility, slices, partial optimality, embeddings
   and reductions to scalar `PaperLib.Optimization.BiconvexProgram`
   (`PaperLib.Optimization.BiconvexProgram.toConicBiconvexProgram`,
   `PaperLib.Optimization.ConicBiconvexProgram.toEqualityBiconvexProgram`,
   `PaperLib.Optimization.ConicBiconvexProgram.toScalarBiconvexProgram`,
   `PaperLib.Optimization.ConicBiconvexProgram.toOrthantBiconvexProgram`), conic biconvexity
   (`PaperLib.Optimization.ConicBiconvexProgram.IsConicBiconvex`, with transparent compat alias
   `PaperLib.Optimization.ConicBiconvexProgram.IsBiconvex`), biconvexity of feasible sets and
   slices (`IsConicBiconvex.isBiconvexOn_feasibleSet`, `IsConicBiconvex.convexOn_obj_sliceLeft`,
   `IsConicBiconvex.convexOn_obj_sliceRight`), conic slack relaxations (`IsRelaxFeasible`,
   `IsPenaltyPartiallyOptimal`), universal feasibility under interior cone units
   (`exists_isRelaxFeasible_of_mem_interior`), and zero-slack exactness.
4. **Concrete SOC/PSD existence and boundary-ray sharpness**: existential feasibility and
   relaxation theorems for concrete SOC and PSD biconvex programs
   (`PaperLib.Optimization.exists_soc_conicBiconvex_feasible_and_relax`,
   `PaperLib.Optimization.exists_psd_conicBiconvex_feasible_and_relax`) together with
   `PaperLib.Optimization.boundaryRayConicProgram_sharpness`, showing that the interior condition
   `e ∈ interior K` cannot be weakened to nonzero cone membership.

## Main declarations

- `PaperLib.ProperCone.coneLe_add_le_add`, `PaperLib.ProperCone.coneLe_smul_of_nonneg`,
  `PaperLib.ProperCone.exists_pos_coneLe_smul_of_mem_interior`,
  `PaperLib.ProperCone.exists_nonneg_coneLe_smul_of_mem_interior`,
  `PaperLib.ProperCone.coneLe_positive_iff`, `PaperLib.ProperCone.one_mem_interior_positive`,
  `PaperLib.ProperCone.one_zero_mem_interior_secondOrderCone`,
  `PaperLib.Matrix.SymmFrobenius.one_mem_interior_psdCone`.
- `PaperLib.Optimization.ConeConvexOn`, `PaperLib.Optimization.ConeConvexOn.sublevel_nonpos`,
  `PaperLib.Optimization.ConeBiconvexOn`, `PaperLib.Optimization.BiaffineOn.coneBiconvexOn`,
  `PaperLib.Optimization.ConeBiconvexOn.isBiconvexOn_sublevel_nonpos`,
  `PaperLib.Optimization.coneConvexOn_positive_iff`,
  `PaperLib.Optimization.coneBiconvexOn_positive_iff`,
  `PaperLib.Optimization.coneBiconvexOn_nonnegOrthant_iff`.
- `PaperLib.Optimization.ConicBiconvexProgram`,
  `PaperLib.Optimization.BiconvexProgram.toConicBiconvexProgram`,
  `PaperLib.Optimization.ConicBiconvexProgram.IsConicBiconvex`,
  `PaperLib.Optimization.ConicBiconvexProgram.IsBiconvex` (transparent compat alias),
  `PaperLib.Optimization.ConicBiconvexProgram.toEqualityBiconvexProgram`,
  `PaperLib.Optimization.ConicBiconvexProgram.toScalarBiconvexProgram`,
  `PaperLib.Optimization.ConicBiconvexProgram.toOrthantBiconvexProgram`,
  `PaperLib.Optimization.ConicBiconvexProgram.IsFeasible`,
  `PaperLib.Optimization.ConicBiconvexProgram.IsPartiallyOptimal`,
  `PaperLib.Optimization.ConicBiconvexProgram.IsRelaxFeasible`,
  `PaperLib.Optimization.ConicBiconvexProgram.penaltyObjective`,
  `PaperLib.Optimization.ConicBiconvexProgram.IsPenaltyPartiallyOptimal`.
- `PaperLib.Optimization.ConicBiconvexProgram.IsConicBiconvex.isBiconvexOn_feasibleSet`,
  `PaperLib.Optimization.ConicBiconvexProgram.isConicBiconvex_iff_toEqualityBiconvexProgram`,
  `PaperLib.Optimization.ConicBiconvexProgram.isConicBiconvex_iff_toScalarBiconvexProgram`,
  `PaperLib.Optimization.ConicBiconvexProgram.isConicBiconvex_iff_toOrthantBiconvexProgram`,
  `PaperLib.Optimization.BiconvexProgram.toConicBiconvexProgram_isConicBiconvex_iff`,
  `PaperLib.Optimization.ConicBiconvexProgram.exists_isRelaxFeasible_of_mem_interior`,
  `PaperLib.Optimization.ConicBiconvexProgram.isFeasible_of_isRelaxFeasible_slack_zero`,
  `ConicBiconvexProgram.isPartiallyOptimal_of_isPenaltyPartiallyOptimal_slack_zero`.
- `PaperLib.Optimization.exists_soc_conicBiconvex_feasible_and_relax`,
  `PaperLib.Optimization.exists_psd_conicBiconvex_feasible_and_relax`,
  `PaperLib.Optimization.boundaryRayConicProgram`,
  `PaperLib.Optimization.boundaryRayConicProgram_sharpness`.

## References

- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  doi:10.1017/cbo9780511804441.
- J. Gorski, F. Pfeuffer, and K. Klamroth, *Biconvex sets and optimization with biconvex
  functions: a survey and extensions*, Mathematical Methods of Operations Research (2007),
  doi:10.1007/s00186-007-0161-1.
-/

public section

open _root_.Set
open scoped Topology BigOperators

namespace PaperLib

/-! ### 1. Cone ordering arithmetic, interior ray dominance, and concrete cone units -/

namespace ProperCone

section Arithmetic
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [Module ℝ G]

/-- Cone order is compatible with addition. -/
theorem coneLe_add_le_add {K : _root_.ProperCone ℝ G} {x₁ y₁ x₂ y₂ : G}
    (h₁ : PaperLib.ProperCone.ConeLe K x₁ y₁) (h₂ : PaperLib.ProperCone.ConeLe K x₂ y₂) :
    PaperLib.ProperCone.ConeLe K (x₁ + x₂) (y₁ + y₂) := by
  rw [PaperLib.ProperCone.coneLe_iff] at h₁ h₂ ⊢
  rw [show (y₁ + y₂) - (x₁ + x₂) = (y₁ - x₁) + (y₂ - x₂) by abel]
  exact K.add_mem h₁ h₂

/-- Cone order is preserved by nonnegative scalar multiplication. -/
theorem coneLe_smul_of_nonneg {K : _root_.ProperCone ℝ G} {a : ℝ} (ha : 0 ≤ a) {x y : G}
    (h : PaperLib.ProperCone.ConeLe K x y) :
    PaperLib.ProperCone.ConeLe K (a • x) (a • y) := by
  rw [PaperLib.ProperCone.coneLe_iff] at h ⊢
  rw [← smul_sub]
  exact K.smul_mem h ha

end Arithmetic

section InteriorRay
variable {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]

/-- *Interior ray dominance*: if `e ∈ interior (K : Set G)`, then every vector `z : G` satisfies
`z ⪯_K s • e` for some strictly positive scalar `s > 0`. -/
theorem exists_pos_coneLe_smul_of_mem_interior {K : _root_.ProperCone ℝ G} {e : G}
    (he : e ∈ interior (K : _root_.Set G)) (z : G) :
    ∃ s : ℝ, 0 < s ∧ PaperLib.ProperCone.ConeLe K z (s • e) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  let s : ℝ := ‖z‖ / r + 1
  have hs_pos : 0 < s := by positivity
  refine ⟨s, hs_pos, ?_⟩
  rw [PaperLib.ProperCone.coneLe_iff]
  have hnorm : ‖(e - s⁻¹ • z) - e‖ < r := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    have hs_gt : ‖z‖ / r < s := lt_add_one (‖z‖ / r)
    have hmul : ‖z‖ < s * r := (div_lt_iff₀ hr_pos).mp hs_gt
    rw [inv_mul_lt_iff₀ hs_pos]
    exact hmul
  have hmem : e - s⁻¹ • z ∈ K := hr_sub (mem_ball_iff_norm.mpr hnorm)
  have hsmul : s • (e - s⁻¹ • z) ∈ K := K.smul_mem hmem hs_pos.le
  rwa [smul_sub, smul_inv_smul₀ hs_pos.ne'] at hsmul

/-- Every `z : G` satisfies `z ⪯_K s • e` for some nonnegative `s ≥ 0` when `e ∈ interior K`. -/
theorem exists_nonneg_coneLe_smul_of_mem_interior {K : _root_.ProperCone ℝ G} {e : G}
    (he : e ∈ interior (K : _root_.Set G)) (z : G) :
    ∃ s : ℝ, 0 ≤ s ∧ PaperLib.ProperCone.ConeLe K z (s • e) :=
  let ⟨s, hs, hle⟩ := exists_pos_coneLe_smul_of_mem_interior he z
  ⟨s, hs.le, hle⟩

end InteriorRay

section ConcreteUnits

/-- The cone order of `ProperCone.positive ℝ ℝ` coincides with standard real inequality `≤`. -/
theorem coneLe_positive_iff {x y : ℝ} :
    PaperLib.ProperCone.ConeLe (_root_.ProperCone.positive ℝ ℝ) x y ↔ x ≤ y := by
  rw [PaperLib.ProperCone.coneLe_iff, _root_.ProperCone.mem_positive, sub_nonneg]

/-- `1` belongs to the interior of `ProperCone.positive ℝ ℝ`. -/
theorem one_mem_interior_positive :
    (1 : ℝ) ∈ interior (_root_.ProperCone.positive ℝ ℝ : _root_.Set ℝ) := by
  rw [_root_.ProperCone.coe_positive, interior_Ici]
  exact _root_.Set.mem_Ioi.mpr one_pos

/-- `(1, 0)` belongs to the interior of the second-order cone `ProperCone.secondOrderCone E`. -/
theorem one_zero_mem_interior_secondOrderCone (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    (WithLp.toLp 2 ((1 : ℝ), (0 : E)) : WithLp 2 (ℝ × E)) ∈
      interior (_root_.ProperCone.secondOrderCone E : _root_.Set (WithLp 2 (ℝ × E))) := by
  rw [_root_.ProperCone.mem_interior_secondOrderCone_iff]
  simp

end ConcreteUnits

end ProperCone

namespace Matrix.SymmFrobenius

/-- The identity matrix belongs to the interior of `ProperCone.psdCone n` for any `[Fintype n]`
and `[DecidableEq n]`. -/
theorem one_mem_interior_psdCone (n : Type*) [Fintype n] [DecidableEq n] :
    _root_.Matrix.SymmFrobenius.ofIsSymm (1 : _root_.Matrix n n ℝ) _root_.Matrix.isSymm_one ∈
      interior (_root_.ProperCone.psdCone n : _root_.Set (_root_.Matrix.SymmFrobenius n)) := by
  rw [_root_.ProperCone.mem_interior_psdCone_iff, _root_.Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  exact _root_.Matrix.PosDef.one

end Matrix.SymmFrobenius

/-! ### 2. Cone-convex and cone-biconvex functions -/

namespace Optimization

section ConeFunctions
variable {E F G : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [AddCommGroup G] [TopologicalSpace G] [Module ℝ G]

/-- A map `f : E → G` is *cone-convex* with respect to `K : ProperCone ℝ G` on `S : Set E` if `S`
is convex and `f (a • x + b • y) ⪯_K a • f x + b • f y` for all `x, y ∈ S` and convex weights
`a, b ≥ 0`, `a + b = 1`. -/
@[expose] def ConeConvexOn (K : _root_.ProperCone ℝ G) (S : _root_.Set E) (f : E → G) : Prop :=
  Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    PaperLib.ProperCone.ConeLe K (f (a • x + b • y)) (a • f x + b • f y)

lemma coneConvexOn_def (K : _root_.ProperCone ℝ G) (S : _root_.Set E) (f : E → G) :
    ConeConvexOn K S f = (Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 →
        PaperLib.ProperCone.ConeLe K (f (a • x + b • y)) (a • f x + b • f y)) := rfl

@[grind =] lemma coneConvexOn_iff {K : _root_.ProperCone ℝ G} {S : _root_.Set E} {f : E → G} :
    ConeConvexOn K S f ↔ Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 →
        PaperLib.ProperCone.ConeLe K (f (a • x + b • y)) (a • f x + b • f y) := .rfl

/-- Extracts convexity of `S` from `ConeConvexOn K S f`. -/
theorem ConeConvexOn.convex {K : _root_.ProperCone ℝ G} {S : _root_.Set E} {f : E → G}
    (hf : ConeConvexOn K S f) : Convex ℝ S := hf.1

/-- Every affine map on a convex set `S` is `K`-convex on `S` for any proper cone `K`. -/
theorem AffineOn.coneConvexOn {K : _root_.ProperCone ℝ G} {S : _root_.Set E} {f : E → G}
    (hf : AffineOn f S) : ConeConvexOn K S f :=
  ⟨hf.convex, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [hf.map_combo hx hy ha hb hab]; exact PaperLib.ProperCone.coneLe_refl K _⟩

/-- The `0`-sublevel set `{x ∈ S | K.ConeLe (f x) 0}` of a `K`-convex function is convex. -/
theorem ConeConvexOn.sublevel_nonpos {K : _root_.ProperCone ℝ G} {S : _root_.Set E} {f : E → G}
    (hf : ConeConvexOn K S f) :
    Convex ℝ {x ∈ S | PaperLib.ProperCone.ConeLe K (f x) 0} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, ?_⟩
  have hle := hf.2 hx.1 hy.1 ha hb hab
  have hcomb : PaperLib.ProperCone.ConeLe K (a • f x + b • f y) 0 := by
    simpa only [smul_zero, add_zero] using PaperLib.ProperCone.coneLe_add_le_add
      (PaperLib.ProperCone.coneLe_smul_of_nonneg ha hx.2)
      (PaperLib.ProperCone.coneLe_smul_of_nonneg hb hy.2)
  exact PaperLib.ProperCone.coneLe_trans hle hcomb

/-- A map `f : E × F → G` is *cone-biconvex* with respect to `K` on `(X, Y)` if `X` and `Y` are
convex and both coordinate slice families are `K`-convex on `X` and `Y`. -/
@[expose] def ConeBiconvexOn (K : _root_.ProperCone ℝ G) (f : E × F → G)
    (X : _root_.Set E) (Y : _root_.Set F) : Prop :=
  Convex ℝ X ∧ Convex ℝ Y ∧
    (∀ y ∈ Y, ConeConvexOn K X fun x ↦ f (x, y)) ∧
    (∀ x ∈ X, ConeConvexOn K Y fun y ↦ f (x, y))

lemma coneBiconvexOn_def (K : _root_.ProperCone ℝ G) (f : E × F → G)
    (X : _root_.Set E) (Y : _root_.Set F) :
    ConeBiconvexOn K f X Y = (Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, ConeConvexOn K X fun x ↦ f (x, y)) ∧
      (∀ x ∈ X, ConeConvexOn K Y fun y ↦ f (x, y))) := rfl

@[grind =] lemma coneBiconvexOn_iff {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} :
    ConeBiconvexOn K f X Y ↔ Convex ℝ X ∧ Convex ℝ Y ∧
      (∀ y ∈ Y, ConeConvexOn K X fun x ↦ f (x, y)) ∧
      (∀ x ∈ X, ConeConvexOn K Y fun y ↦ f (x, y)) := .rfl

/-- Extracts convexity of `X` from `ConeBiconvexOn K f X Y`. -/
theorem ConeBiconvexOn.convex_left {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} (hf : ConeBiconvexOn K f X Y) : Convex ℝ X := hf.1

/-- Extracts convexity of `Y` from `ConeBiconvexOn K f X Y`. -/
theorem ConeBiconvexOn.convex_right {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} (hf : ConeBiconvexOn K f X Y) : Convex ℝ Y := hf.2.1

/-- Extracts left-slice `K`-convexity from `ConeBiconvexOn K f X Y`. -/
theorem ConeBiconvexOn.coneConvexOn_left {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} (hf : ConeBiconvexOn K f X Y) {y : F} (hy : y ∈ Y) :
    ConeConvexOn K X fun x ↦ f (x, y) := hf.2.2.1 y hy

/-- Extracts right-slice `K`-convexity from `ConeBiconvexOn K f X Y`. -/
theorem ConeBiconvexOn.coneConvexOn_right {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} (hf : ConeBiconvexOn K f X Y) {x : E} (hx : x ∈ X) :
    ConeConvexOn K Y fun y ↦ f (x, y) := hf.2.2.2 x hx

/-- Every biaffine map on `(X, Y)` is `K`-biconvex on `(X, Y)` for any proper cone `K`. -/
theorem BiaffineOn.coneBiconvexOn {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} (hf : BiaffineOn f X Y) : ConeBiconvexOn K f X Y :=
  ⟨hf.convex_left, hf.convex_right, fun _ hy ↦ AffineOn.coneConvexOn (hf.affineOn_left hy),
    fun _ hx ↦ AffineOn.coneConvexOn (hf.affineOn_right hx)⟩

/-- The `0`-sublevel set `{p ∈ X ×ˢ Y | K.ConeLe (f p) 0}` of a `K`-biconvex map is biconvex on
`(X, Y)`. -/
theorem ConeBiconvexOn.isBiconvexOn_sublevel_nonpos {K : _root_.ProperCone ℝ G} {f : E × F → G}
    {X : _root_.Set E} {Y : _root_.Set F} (hf : ConeBiconvexOn K f X Y) :
    Set.IsBiconvexOn {p ∈ X ×ˢ Y | PaperLib.ProperCone.ConeLe K (f p) 0} X Y := by
  refine ⟨fun _ hp ↦ hp.1, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hsub : Set.biconvexSliceLeft {p ∈ X ×ˢ Y | PaperLib.ProperCone.ConeLe K (f p) 0} X y =
        {x ∈ X | PaperLib.ProperCone.ConeLe K (f (x, y)) 0} := by
      ext x; simp [PaperLib.Set.mem_biconvexSliceLeft_iff, hy]
    rw [hsub]
    exact (hf.coneConvexOn_left hy).sublevel_nonpos
  · have hsub : Set.biconvexSliceRight {p ∈ X ×ˢ Y | PaperLib.ProperCone.ConeLe K (f p) 0} Y x =
        {y ∈ Y | PaperLib.ProperCone.ConeLe K (f (x, y)) 0} := by
      ext y; simp [PaperLib.Set.mem_biconvexSliceRight_iff, hx]
    rw [hsub]
    exact (hf.coneConvexOn_right hx).sublevel_nonpos

end ConeFunctions

section OrthantAndRealCone
variable {E F : Type*} [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]

/-- `ConeConvexOn` over `ProperCone.positive ℝ ℝ` coincides with standard real `ConvexOn`. -/
theorem coneConvexOn_positive_iff {S : _root_.Set E} {f : E → ℝ} :
    ConeConvexOn (_root_.ProperCone.positive ℝ ℝ) S f ↔ ConvexOn ℝ S f := by
  simp [coneConvexOn_iff, ConvexOn, smul_eq_mul]

/-- `ConeBiconvexOn` over `ProperCone.positive ℝ ℝ` coincides with real `BiconvexOn`. -/
theorem coneBiconvexOn_positive_iff {f : E × F → ℝ} {X : _root_.Set E} {Y : _root_.Set F} :
    ConeBiconvexOn (_root_.ProperCone.positive ℝ ℝ) f X Y ↔ BiconvexOn f X Y := by
  simp [coneBiconvexOn_iff, biconvexOn_iff, coneConvexOn_positive_iff]

/-- On a nonempty coordinate index type `n`, `ConeConvexOn` with respect to
`ProperCone.nonnegOrthant n` holds if and only if each coordinate function is convex on `S`. -/
theorem coneConvexOn_nonnegOrthant_iff {n : Type*} [Nonempty n] {S : _root_.Set E}
    {f : E → EuclideanSpace ℝ n} :
    ConeConvexOn (_root_.ProperCone.nonnegOrthant n) S f ↔
      ∀ i : n, ConvexOn ℝ S fun x ↦ (f x).ofLp i := by
  simp only [coneConvexOn_iff, PaperLib.ProperCone.coneLe_nonnegOrthant_iff, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ConvexOn]
  refine ⟨fun ⟨hS, hle⟩ i ↦ ⟨hS, fun x hx y hy a b ha hb hab ↦ hle hx hy ha hb hab i⟩,
    fun h ↦ ⟨(h (Classical.arbitrary n)).1, fun _ hx _ hy _ _ ha hb hab i ↦
      (h i).2 hx hy ha hb hab⟩⟩

/-- On a nonempty coordinate index type `n`, `ConeBiconvexOn` with respect to
`ProperCone.nonnegOrthant n` holds if and only if each coordinate function is biconvex on
`(X, Y)`. -/
theorem coneBiconvexOn_nonnegOrthant_iff {n : Type*} [Nonempty n] {f : E × F → EuclideanSpace ℝ n}
    {X : _root_.Set E} {Y : _root_.Set F} :
    ConeBiconvexOn (_root_.ProperCone.nonnegOrthant n) f X Y ↔
      ∀ i : n, BiconvexOn (fun p ↦ (f p).ofLp i) X Y := by
  constructor
  · intro hf i
    exact ⟨hf.convex_left, hf.convex_right,
      fun y hy ↦ (coneConvexOn_nonnegOrthant_iff.mp (hf.coneConvexOn_left hy)) i,
      fun x hx ↦ (coneConvexOn_nonnegOrthant_iff.mp (hf.coneConvexOn_right hx)) i⟩
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact ⟨(h i₀).convex_left, (h i₀).convex_right,
      fun y hy ↦ coneConvexOn_nonnegOrthant_iff.mpr fun i ↦ (h i).convexOn_left hy,
      fun x hx ↦ coneConvexOn_nonnegOrthant_iff.mpr fun i ↦ (h i).convexOn_right hx⟩

end OrthantAndRealCone

/-! ### 3. Conic biconvex optimization programs and relaxations -/

/-- A generalized-inequality biconvex optimization program over `E × F`, minimizing `obj`
subject to `p.1 ∈ domainX`, `p.2 ∈ domainY`, cone inequalities `ineqCon i p ⪯_{cone i} 0`, and
real equality constraints `eqCon j p = 0`. -/
@[ext]
structure ConicBiconvexProgram (E F ιIneq ιEq : Type*) (G : ιIneq → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)] where
  /-- Constraint set for the first variable block. -/
  domainX : _root_.Set E
  /-- Constraint set for the second variable block. -/
  domainY : _root_.Set F
  /-- Objective function to be minimized. -/
  obj : E × F → ℝ
  /-- Proper cones governing each generalized inequality constraint. -/
  cone : ∀ i, _root_.ProperCone ℝ (G i)
  /-- Generalized inequality constraint maps (`ineqCon i p ⪯_{cone i} 0`). -/
  ineqCon : ∀ i, E × F → G i
  /-- Real-valued equality constraint functions (`eqCon j p = 0`). -/
  eqCon : ιEq → E × F → ℝ

namespace BiconvexProgram

/-- Embeds a scalar-inequality `BiconvexProgram` into `ConicBiconvexProgram` using
`ProperCone.positive ℝ ℝ` for each inequality constraint. -/
@[expose] def toConicBiconvexProgram {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) :
    ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ) where
  domainX := P.domainX
  domainY := P.domainY
  obj := P.obj
  cone _ := _root_.ProperCone.positive ℝ ℝ
  ineqCon := P.ineqCon
  eqCon := P.eqCon

@[simp] lemma toConicBiconvexProgram_domainX {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) : P.toConicBiconvexProgram.domainX = P.domainX := rfl

@[simp] lemma toConicBiconvexProgram_domainY {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) : P.toConicBiconvexProgram.domainY = P.domainY := rfl

@[simp] lemma toConicBiconvexProgram_obj {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) : P.toConicBiconvexProgram.obj = P.obj := rfl

@[simp] lemma toConicBiconvexProgram_cone {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) (i : ιIneq) :
    P.toConicBiconvexProgram.cone i = _root_.ProperCone.positive ℝ ℝ := rfl

@[simp] lemma toConicBiconvexProgram_ineqCon {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) (i : ιIneq) :
    P.toConicBiconvexProgram.ineqCon i = P.ineqCon i := rfl

@[simp] lemma toConicBiconvexProgram_eqCon {E F ιIneq ιEq : Type*}
    (P : BiconvexProgram E F ιIneq ιEq) (j : ιEq) :
    P.toConicBiconvexProgram.eqCon j = P.eqCon j := rfl

end BiconvexProgram

namespace ConicBiconvexProgram

section Basic
variable {E F ιIneq ιEq : Type*} {G : ιIneq → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]

/-- Feasibility predicate for `ConicBiconvexProgram`: `p ∈ domainX ×ˢ domainY`,
`(P.cone i).ConeLe (P.ineqCon i p) 0`, and `P.eqCon j p = 0`. -/
@[expose] def IsFeasible (P : ConicBiconvexProgram E F ιIneq ιEq G) (p : E × F) : Prop :=
  p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧
    (∀ i, PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) 0) ∧ (∀ j, P.eqCon j p = 0)

lemma isFeasible_def (P : ConicBiconvexProgram E F ιIneq ιEq G) (p : E × F) :
    P.IsFeasible p = (p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧
      (∀ i, PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) 0) ∧
      (∀ j, P.eqCon j p = 0)) := rfl

@[grind =] lemma isFeasible_iff (P : ConicBiconvexProgram E F ιIneq ιEq G) (p : E × F) :
    P.IsFeasible p ↔ p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧
      (∀ i, PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) 0) ∧
      (∀ j, P.eqCon j p = 0) := .rfl

/-- Extracts `domainX` membership from conic feasibility. -/
theorem IsFeasible.mem_domainX {P : ConicBiconvexProgram E F ιIneq ιEq G} {p : E × F}
    (hp : P.IsFeasible p) : p.1 ∈ P.domainX := hp.1

/-- Extracts `domainY` membership from conic feasibility. -/
theorem IsFeasible.mem_domainY {P : ConicBiconvexProgram E F ιIneq ιEq G} {p : E × F}
    (hp : P.IsFeasible p) : p.2 ∈ P.domainY := hp.2.1

/-- The feasible set `{p | P.IsFeasible p}` of a `ConicBiconvexProgram`. -/
@[expose] def feasibleSet (P : ConicBiconvexProgram E F ιIneq ιEq G) : _root_.Set (E × F) :=
  {p | P.IsFeasible p}

lemma feasibleSet_def (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.feasibleSet = {p | P.IsFeasible p} := rfl

@[simp, grind =] lemma mem_feasibleSet_iff (P : ConicBiconvexProgram E F ιIneq ιEq G)
    {p : E × F} : p ∈ P.feasibleSet ↔ P.IsFeasible p := .rfl

/-- Left feasible slice `{x ∈ domainX | (x, y) ∈ feasibleSet}` at fixed `y`. -/
@[expose] def feasibleSliceLeft (P : ConicBiconvexProgram E F ιIneq ιEq G) (y : F) :
    _root_.Set E :=
  PaperLib.Set.biconvexSliceLeft P.feasibleSet P.domainX y

lemma feasibleSliceLeft_def (P : ConicBiconvexProgram E F ιIneq ιEq G) (y : F) :
    P.feasibleSliceLeft y = PaperLib.Set.biconvexSliceLeft P.feasibleSet P.domainX y := rfl

@[simp, grind =] lemma mem_feasibleSliceLeft_iff (P : ConicBiconvexProgram E F ιIneq ιEq G)
    {y : F} {x : E} : x ∈ P.feasibleSliceLeft y ↔ P.IsFeasible (x, y) := by
  simp only [feasibleSliceLeft_def, PaperLib.Set.mem_biconvexSliceLeft_iff, mem_feasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Right feasible slice `{y ∈ domainY | (x, y) ∈ feasibleSet}` at fixed `x`. -/
@[expose] def feasibleSliceRight (P : ConicBiconvexProgram E F ιIneq ιEq G) (x : E) :
    _root_.Set F :=
  PaperLib.Set.biconvexSliceRight P.feasibleSet P.domainY x

lemma feasibleSliceRight_def (P : ConicBiconvexProgram E F ιIneq ιEq G) (x : E) :
    P.feasibleSliceRight x = PaperLib.Set.biconvexSliceRight P.feasibleSet P.domainY x := rfl

@[simp, grind =] lemma mem_feasibleSliceRight_iff (P : ConicBiconvexProgram E F ιIneq ιEq G)
    {x : E} {y : F} : y ∈ P.feasibleSliceRight x ↔ P.IsFeasible (x, y) := by
  simp only [feasibleSliceRight_def, PaperLib.Set.mem_biconvexSliceRight_iff, mem_feasibleSet_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Partial optimality for a `ConicBiconvexProgram`. -/
@[expose] def IsPartiallyOptimal (P : ConicBiconvexProgram E F ιIneq ιEq G) (p : E × F) : Prop :=
  P.IsFeasible p ∧
    IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
    IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2

lemma isPartiallyOptimal_def (P : ConicBiconvexProgram E F ιIneq ιEq G) (p : E × F) :
    P.IsPartiallyOptimal p = (P.IsFeasible p ∧
      IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
      IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2) := rfl

@[grind =] lemma isPartiallyOptimal_iff (P : ConicBiconvexProgram E F ιIneq ιEq G)
    (p : E × F) :
    P.IsPartiallyOptimal p ↔ P.IsFeasible p ∧
      IsMinOn (fun x ↦ P.obj (x, p.2)) (P.feasibleSliceLeft p.2) p.1 ∧
      IsMinOn (fun y ↦ P.obj (p.1, y)) (P.feasibleSliceRight p.1) p.2 := .rfl

end Basic

section Biconvexity
variable {E F ιIneq ιEq : Type*} {G : ιIneq → Type*}
  [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
  [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]

/-- Validity predicate for a `ConicBiconvexProgram`: `domainX` and `domainY` are convex, `obj` is
biconvex, each `ineqCon i` is `(P.cone i)`-biconvex, and each `eqCon j` is biaffine.

Named `IsConicBiconvex` (paralleling `EpiBiconvexProgram.IsEpiBiconvex`) to distinguish generalized
proper-cone biconvexity from the scalar-inequality predicate `BiconvexProgram.IsBiconvex` in
`PaperLib.Optimization.Convex.Biconvex.Problems`; see
`isConicBiconvex_iff_toEqualityBiconvexProgram`, `isConicBiconvex_iff_toScalarBiconvexProgram`,
`isConicBiconvex_iff_toOrthantBiconvexProgram`, and
`BiconvexProgram.toConicBiconvexProgram_isConicBiconvex_iff`. -/
@[expose] def IsConicBiconvex (P : ConicBiconvexProgram E F ιIneq ιEq G) : Prop :=
  Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
    BiconvexOn P.obj P.domainX P.domainY ∧
    (∀ i, ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY) ∧
    (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY)

lemma isConicBiconvex_def (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.IsConicBiconvex = (Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      BiconvexOn P.obj P.domainX P.domainY ∧
      (∀ i, ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY)) := rfl

@[grind =] lemma isConicBiconvex_iff (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.IsConicBiconvex ↔ Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      BiconvexOn P.obj P.domainX P.domainY ∧
      (∀ i, ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY) := .rfl

/-- Extracts convexity of `domainX` from `ConicBiconvexProgram.IsConicBiconvex`. -/
theorem IsConicBiconvex.convex_domainX {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) : Convex ℝ P.domainX := hP.1

/-- Extracts convexity of `domainY` from `ConicBiconvexProgram.IsConicBiconvex`. -/
theorem IsConicBiconvex.convex_domainY {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) : Convex ℝ P.domainY := hP.2.1

/-- Extracts biconvexity of `obj` from `ConicBiconvexProgram.IsConicBiconvex`. -/
theorem IsConicBiconvex.biconvexOn_obj {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) : BiconvexOn P.obj P.domainX P.domainY := hP.2.2.1

/-- Extracts `(P.cone i)`-biconvexity of `ineqCon i` from
`ConicBiconvexProgram.IsConicBiconvex`. -/
theorem IsConicBiconvex.coneBiconvexOn_ineqCon {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) (i : ιIneq) :
    ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY := hP.2.2.2.1 i

/-- Extracts biaffinity of `eqCon j` from `ConicBiconvexProgram.IsConicBiconvex`. -/
theorem IsConicBiconvex.biaffineOn_eqCon {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) (j : ιEq) :
    BiaffineOn (P.eqCon j) P.domainX P.domainY := hP.2.2.2.2 j

/-- The feasible set of a conic-biconvex `ConicBiconvexProgram` is biconvex on
`(P.domainX, P.domainY)`. -/
theorem IsConicBiconvex.isBiconvexOn_feasibleSet {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) : Set.IsBiconvexOn P.feasibleSet P.domainX P.domainY := by
  let B : ιIneq ⊕ (ιEq ⊕ ιEq) → _root_.Set (E × F) := Sum.elim
    (fun i ↦
      {p ∈ P.domainX ×ˢ P.domainY | PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) 0})
    (Sum.elim
      (fun j ↦ {p ∈ P.domainX ×ˢ P.domainY | P.eqCon j p ≤ 0})
      (fun j ↦ {p ∈ P.domainX ×ˢ P.domainY | (-P.eqCon j) p ≤ 0}))
  have hB : ∀ k, Set.IsBiconvexOn (B k) P.domainX P.domainY := by
    rintro (i | j | j)
    · exact (hP.coneBiconvexOn_ineqCon i).isBiconvexOn_sublevel_nonpos
    · exact (hP.biaffineOn_eqCon j).biconvexOn.isBiconvexOn_sublevel 0
    · exact (hP.biaffineOn_eqCon j).biconcaveOn.neg.isBiconvexOn_sublevel 0
  have heq : P.feasibleSet = (P.domainX ×ˢ P.domainY) ∩ ⋂ k, B k := by
    ext p
    simp only [mem_feasibleSet_iff, isFeasible_iff, _root_.Set.mem_inter_iff,
      _root_.Set.mem_prod, _root_.Set.mem_iInter, Sum.forall, B]
    constructor
    · rintro ⟨hx, hy, hineq, heq'⟩
      refine ⟨⟨hx, hy⟩, fun i ↦ ⟨⟨hx, hy⟩, hineq i⟩, fun j ↦ ⟨⟨hx, hy⟩, (heq' j).le⟩,
        fun j ↦ ⟨⟨hx, hy⟩, ?_⟩⟩
      simp [heq' j]
    · rintro ⟨⟨hx, hy⟩, hineq, hle, hge⟩
      refine ⟨hx, hy, fun i ↦ (hineq i).2, fun j ↦ le_antisymm (hle j).2 ?_⟩
      have hneg : -P.eqCon j p ≤ 0 := (hge j).2
      linarith
  rw [heq]
  exact Set.isBiconvexOn_prod_inter_iInter hP.convex_domainX hP.convex_domainY hB

/-- Every left feasible slice `P.feasibleSliceLeft y` of a conic-biconvex `ConicBiconvexProgram`
is convex. -/
theorem IsConicBiconvex.convex_feasibleSliceLeft {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) (y : F) : Convex ℝ (P.feasibleSliceLeft y) := by
  by_cases hy : y ∈ P.domainY
  · exact hP.isBiconvexOn_feasibleSet.convex_biconvexSliceLeft hy
  · have hemp : P.feasibleSliceLeft y = ∅ := by
      ext x
      simp only [mem_feasibleSliceLeft_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hy h.mem_domainY
    rw [hemp]; exact convex_empty

/-- Every right feasible slice `P.feasibleSliceRight x` of a conic-biconvex `ConicBiconvexProgram`
is convex. -/
theorem IsConicBiconvex.convex_feasibleSliceRight {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) (x : E) : Convex ℝ (P.feasibleSliceRight x) := by
  by_cases hx : x ∈ P.domainX
  · exact hP.isBiconvexOn_feasibleSet.convex_biconvexSliceRight hx
  · have hemp : P.feasibleSliceRight x = ∅ := by
      ext y
      simp only [mem_feasibleSliceRight_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.mem_domainX
    rw [hemp]; exact convex_empty

/-- For fixed `y`, `u ↦ P.obj (u, y)` is convex on `P.feasibleSliceLeft y`. -/
theorem IsConicBiconvex.convexOn_obj_sliceLeft {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) (y : F) :
    ConvexOn ℝ (P.feasibleSliceLeft y) (fun u ↦ P.obj (u, y)) := by
  by_cases hy : y ∈ P.domainY
  · have hsub : P.feasibleSliceLeft y ⊆ P.domainX := fun x hx ↦
      (mem_feasibleSliceLeft_iff P).mp hx |>.mem_domainX
    exact (hP.biconvexOn_obj.convexOn_left hy).subset hsub (hP.convex_feasibleSliceLeft y)
  · have hemp : P.feasibleSliceLeft y = ∅ := by
      ext x
      simp only [mem_feasibleSliceLeft_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hy h.mem_domainY
    rw [hemp]; exact ⟨convex_empty, fun _ hx ↦ hx.elim⟩

/-- For fixed `x`, `v ↦ P.obj (x, v)` is convex on `P.feasibleSliceRight x`. -/
theorem IsConicBiconvex.convexOn_obj_sliceRight {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsConicBiconvex) (x : E) :
    ConvexOn ℝ (P.feasibleSliceRight x) (fun v ↦ P.obj (x, v)) := by
  by_cases hx : x ∈ P.domainX
  · have hsub : P.feasibleSliceRight x ⊆ P.domainY := fun y hy ↦
      (mem_feasibleSliceRight_iff P).mp hy |>.mem_domainY
    exact (hP.biconvexOn_obj.convexOn_right hx).subset hsub (hP.convex_feasibleSliceRight x)
  · have hemp : P.feasibleSliceRight x = ∅ := by
      ext y
      simp only [mem_feasibleSliceRight_iff, _root_.Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx h.mem_domainX
    rw [hemp]; exact ⟨convex_empty, fun _ hy ↦ hy.elim⟩

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `ConicBiconvexProgram.IsConicBiconvex`. -/
abbrev IsBiconvex (P : ConicBiconvexProgram E F ιIneq ιEq G) : Prop :=
  P.IsConicBiconvex

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
lemma isBiconvex_def (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.IsBiconvex = (Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      BiconvexOn P.obj P.domainX P.domainY ∧
      (∀ i, ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY)) := rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
lemma isBiconvex_iff (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.IsBiconvex ↔ Convex ℝ P.domainX ∧ Convex ℝ P.domainY ∧
      BiconvexOn P.obj P.domainX P.domainY ∧
      (∀ i, ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY) ∧
      (∀ j, BiaffineOn (P.eqCon j) P.domainX P.domainY) := .rfl

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Extracts convexity of `domainX` from `ConicBiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.convex_domainX {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) : Convex ℝ P.domainX :=
  IsConicBiconvex.convex_domainX hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Extracts convexity of `domainY` from `ConicBiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.convex_domainY {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) : Convex ℝ P.domainY :=
  IsConicBiconvex.convex_domainY hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Extracts biconvexity of `obj` from `ConicBiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.biconvexOn_obj {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) : BiconvexOn P.obj P.domainX P.domainY :=
  IsConicBiconvex.biconvexOn_obj hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Extracts `(P.cone i)`-biconvexity of `ineqCon i` from `ConicBiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.coneBiconvexOn_ineqCon {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) (i : ιIneq) :
    ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY :=
  IsConicBiconvex.coneBiconvexOn_ineqCon hP i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Extracts biaffinity of `eqCon j` from `ConicBiconvexProgram.IsBiconvex`. -/
theorem IsBiconvex.biaffineOn_eqCon {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) (j : ιEq) : BiaffineOn (P.eqCon j) P.domainX P.domainY :=
  IsConicBiconvex.biaffineOn_eqCon hP j

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The feasible set of a biconvex `ConicBiconvexProgram` is biconvex on
`(P.domainX, P.domainY)`. -/
theorem IsBiconvex.isBiconvexOn_feasibleSet {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) : Set.IsBiconvexOn P.feasibleSet P.domainX P.domainY :=
  IsConicBiconvex.isBiconvexOn_feasibleSet hP

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Every left feasible slice `P.feasibleSliceLeft y` of a biconvex `ConicBiconvexProgram` is
convex. -/
theorem IsBiconvex.convex_feasibleSliceLeft {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) (y : F) : Convex ℝ (P.feasibleSliceLeft y) :=
  IsConicBiconvex.convex_feasibleSliceLeft hP y

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Every right feasible slice `P.feasibleSliceRight x` of a biconvex `ConicBiconvexProgram` is
convex. -/
theorem IsBiconvex.convex_feasibleSliceRight {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) (x : E) : Convex ℝ (P.feasibleSliceRight x) :=
  IsConicBiconvex.convex_feasibleSliceRight hP x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- For fixed `y`, `u ↦ P.obj (u, y)` is convex on `P.feasibleSliceLeft y`. -/
theorem IsBiconvex.convexOn_obj_sliceLeft {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) (y : F) : ConvexOn ℝ (P.feasibleSliceLeft y) (fun u ↦ P.obj (u, y)) :=
  IsConicBiconvex.convexOn_obj_sliceLeft hP y

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- For fixed `x`, `v ↦ P.obj (x, v)` is convex on `P.feasibleSliceRight x`. -/
theorem IsBiconvex.convexOn_obj_sliceRight {P : ConicBiconvexProgram E F ιIneq ιEq G}
    (hP : P.IsBiconvex) (x : E) : ConvexOn ℝ (P.feasibleSliceRight x) (fun v ↦ P.obj (x, v)) :=
  IsConicBiconvex.convexOn_obj_sliceRight hP x

end Biconvexity

section Relaxation
variable {E F ιIneq ιEq : Type*} {G : ιIneq → Type*}
  [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]

/-- Feasibility predicate for the conic slack relaxation along cone units `e i : G i`:
`p ∈ domainX ×ˢ domainY`, `0 ≤ s i`, `ineqCon i p ⪯_{cone i} s i • e i`, and
`eqCon j p = t j`. -/
@[expose] def IsRelaxFeasible (P : ConicBiconvexProgram E F ιIneq ιEq G) (e : ∀ i, G i)
    (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) : Prop :=
  p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ (∀ i, 0 ≤ s i) ∧
    (∀ i, PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) (s i • e i)) ∧
    (∀ j, P.eqCon j p = t j)

lemma isRelaxFeasible_def (P : ConicBiconvexProgram E F ιIneq ιEq G) (e : ∀ i, G i)
    (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.IsRelaxFeasible e p s t = (p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) (s i • e i)) ∧
      (∀ j, P.eqCon j p = t j)) := rfl

@[grind =] lemma isRelaxFeasible_iff (P : ConicBiconvexProgram E F ιIneq ιEq G)
    (e : ∀ i, G i) (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.IsRelaxFeasible e p s t ↔ p.1 ∈ P.domainX ∧ p.2 ∈ P.domainY ∧ (∀ i, 0 ≤ s i) ∧
      (∀ i, PaperLib.ProperCone.ConeLe (P.cone i) (P.ineqCon i p) (s i • e i)) ∧
      (∀ j, P.eqCon j p = t j) := .rfl

/-- Penalty objective `P.obj p + ν * slackPenalty s t` for the conic penalty relaxation. -/
@[expose] def penaltyObjective [Fintype ιIneq] [Fintype ιEq]
    (P : ConicBiconvexProgram E F ιIneq ιEq G)
    (ν : ℝ) (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) : ℝ :=
  P.obj p + ν * slackPenalty s t

lemma penaltyObjective_def [Fintype ιIneq] [Fintype ιEq]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) (ν : ℝ) (p : E × F) (s : ιIneq → ℝ)
    (t : ιEq → ℝ) :
    P.penaltyObjective ν p s t = P.obj p + ν * slackPenalty s t := rfl

/-- Partial optimality for the conic penalty relaxation with joint slack updates. -/
@[expose] def IsPenaltyPartiallyOptimal [Fintype ιIneq] [Fintype ιEq]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) (e : ∀ i, G i) (ν : ℝ) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) : Prop :=
  P.IsRelaxFeasible e p s t ∧
    (∀ x s' t', P.IsRelaxFeasible e (x, p.2) s' t' →
      P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (x, p.2) s' t') ∧
    (∀ y s' t', P.IsRelaxFeasible e (p.1, y) s' t' →
      P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (p.1, y) s' t')

lemma isPenaltyPartiallyOptimal_def [Fintype ιIneq] [Fintype ιEq]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) (e : ∀ i, G i) (ν : ℝ) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.IsPenaltyPartiallyOptimal e ν p s t = (P.IsRelaxFeasible e p s t ∧
      (∀ x s' t', P.IsRelaxFeasible e (x, p.2) s' t' →
        P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (x, p.2) s' t') ∧
      (∀ y s' t', P.IsRelaxFeasible e (p.1, y) s' t' →
        P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (p.1, y) s' t')) := rfl

@[grind =] lemma isPenaltyPartiallyOptimal_iff [Fintype ιIneq] [Fintype ιEq]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) (e : ∀ i, G i) (ν : ℝ) (p : E × F)
    (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.IsPenaltyPartiallyOptimal e ν p s t ↔ P.IsRelaxFeasible e p s t ∧
      (∀ x s' t', P.IsRelaxFeasible e (x, p.2) s' t' →
        P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (x, p.2) s' t') ∧
      (∀ y s' t', P.IsRelaxFeasible e (p.1, y) s' t' →
        P.penaltyObjective ν p s t ≤ P.penaltyObjective ν (p.1, y) s' t') := .rfl

/-- Any conic relax-feasible tuple `(p, s, t)` with zero total slack penalty satisfies
`s = 0`, `t = 0`, and `P.IsFeasible p`. -/
theorem isFeasible_of_isRelaxFeasible_slack_zero [Fintype ιIneq] [Fintype ιEq]
    {P : ConicBiconvexProgram E F ιIneq ιEq G} {e : ∀ i, G i} {p : E × F}
    {s : ιIneq → ℝ} {t : ιEq → ℝ}
    (hfeas : P.IsRelaxFeasible e p s t) (hzero : slackPenalty s t = 0) :
    s = 0 ∧ t = 0 ∧ P.IsFeasible p := by
  have hs_nn : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ ↦ hfeas.2.2.1 i
  have ht_nn : 0 ≤ ∑ j, |t j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (t j)
  rw [slackPenalty_def] at hzero
  have hs_sum : ∑ i, s i = 0 := by linarith
  have ht_sum : ∑ j, |t j| = 0 := by linarith
  have hs0 : s = 0 := funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hfeas.2.2.1 k).mp hs_sum i (Finset.mem_univ i)
  have ht0 : t = 0 := funext fun j ↦
    abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (t k)).mp ht_sum j
      (Finset.mem_univ j))
  refine ⟨hs0, ht0, hfeas.1, hfeas.2.1, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [hs0] using hfeas.2.2.2.1 i
  · simpa [ht0] using hfeas.2.2.2.2 j

/-- Any partially optimal point `(p, s, t)` for the conic penalty relaxation with zero slack
`slackPenalty s t = 0` is partially optimal for the original conic program `P`. -/
theorem isPartiallyOptimal_of_isPenaltyPartiallyOptimal_slack_zero [Fintype ιIneq] [Fintype ιEq]
    {P : ConicBiconvexProgram E F ιIneq ιEq G} {e : ∀ i, G i} {ν : ℝ} {p : E × F}
    {s : ιIneq → ℝ} {t : ιEq → ℝ}
    (hopt : P.IsPenaltyPartiallyOptimal e ν p s t) (hzero : slackPenalty s t = 0) :
    P.IsPartiallyOptimal p := by
  have hfeas : P.IsFeasible p := (P.isFeasible_of_isRelaxFeasible_slack_zero hopt.1 hzero).2.2
  refine ⟨hfeas, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hx_feas := (mem_feasibleSliceLeft_iff P).mp hx
    have hle := hopt.2.1 x 0 0
      ⟨hx_feas.1, hx_feas.2.1, fun _ ↦ le_rfl,
        fun i ↦ by simpa only [Pi.zero_apply, zero_smul] using hx_feas.2.2.1 i,
        hx_feas.2.2.2⟩
    simpa [penaltyObjective_def, hzero] using hle
  · have hy_feas := (mem_feasibleSliceRight_iff P).mp hy
    have hle := hopt.2.2 y 0 0
      ⟨hy_feas.1, hy_feas.2.1, fun _ ↦ le_rfl,
        fun i ↦ by simpa only [Pi.zero_apply, zero_smul] using hy_feas.2.2.1 i,
        hy_feas.2.2.2⟩
    simpa [penaltyObjective_def, hzero] using hle

end Relaxation

section InteriorFeasibility
variable {E F ιIneq ιEq : Type*} {G : ιIneq → Type*}
  [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

/-- Whenever `P.domainX` and `P.domainY` are nonempty and every relaxation unit `e i` lies in
`interior (P.cone i : Set (G i))`, the conic slack relaxation of `P` is always feasible. -/
theorem exists_isRelaxFeasible_of_mem_interior (P : ConicBiconvexProgram E F ιIneq ιEq G)
    (e : ∀ i, G i) (hX : P.domainX.Nonempty) (hY : P.domainY.Nonempty)
    (he : ∀ i, e i ∈ interior (P.cone i : _root_.Set (G i))) :
    ∃ p s t, P.IsRelaxFeasible e p s t := by
  classical
  rcases hX with ⟨x₀, hx₀⟩
  rcases hY with ⟨y₀, hy₀⟩
  choose s hs_nn hs_le using fun i ↦
    PaperLib.ProperCone.exists_nonneg_coneLe_smul_of_mem_interior (he i) (P.ineqCon i (x₀, y₀))
  exact ⟨(x₀, y₀), s, fun j ↦ P.eqCon j (x₀, y₀), hx₀, hy₀, hs_nn, hs_le, fun _ ↦ rfl⟩

end InteriorFeasibility

end ConicBiconvexProgram

section ScalarConicBridge
variable {E F ιIneq ιEq : Type*}

/-- Forgets the conic inequality constraints of a `ConicBiconvexProgram`, yielding the underlying
equality-constrained scalar `BiconvexProgram` on `(domainX, domainY, obj, eqCon)`. -/
@[expose] def ConicBiconvexProgram.toEqualityBiconvexProgram {G : ιIneq → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    BiconvexProgram E F Empty ιEq where
  domainX := P.domainX
  domainY := P.domainY
  obj := P.obj
  ineqCon := Empty.elim
  eqCon := P.eqCon

@[simp] lemma ConicBiconvexProgram.toEqualityBiconvexProgram_domainX {G : ιIneq → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.toEqualityBiconvexProgram.domainX = P.domainX := rfl

@[simp] lemma ConicBiconvexProgram.toEqualityBiconvexProgram_domainY {G : ιIneq → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.toEqualityBiconvexProgram.domainY = P.domainY := rfl

@[simp] lemma ConicBiconvexProgram.toEqualityBiconvexProgram_obj {G : ιIneq → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.toEqualityBiconvexProgram.obj = P.obj := rfl

@[simp] lemma ConicBiconvexProgram.toEqualityBiconvexProgram_eqCon {G : ιIneq → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) (j : ιEq) :
    P.toEqualityBiconvexProgram.eqCon j = P.eqCon j := rfl

/-- Exact decomposition of `ConicBiconvexProgram.IsConicBiconvex` via the canonical scalar
predicate `BiconvexProgram.IsBiconvex`: a conic program is conic-biconvex if and only if its
underlying equality-constrained scalar program satisfies `BiconvexProgram.IsBiconvex` and every
generalized inequality constraint `P.ineqCon i` is `(P.cone i)`-biconvex. -/
theorem ConicBiconvexProgram.isConicBiconvex_iff_toEqualityBiconvexProgram {G : ιIneq → Type*}
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq G) :
    P.IsConicBiconvex ↔
      P.toEqualityBiconvexProgram.IsBiconvex ∧
        ∀ i, ConeBiconvexOn (P.cone i) (P.ineqCon i) P.domainX P.domainY := by
  simp only [ConicBiconvexProgram.isConicBiconvex_iff, BiconvexProgram.isBiconvex_iff,
    ConicBiconvexProgram.toEqualityBiconvexProgram_domainX,
    ConicBiconvexProgram.toEqualityBiconvexProgram_domainY,
    ConicBiconvexProgram.toEqualityBiconvexProgram_obj,
    ConicBiconvexProgram.toEqualityBiconvexProgram_eqCon,
    IsEmpty.forall_iff, true_and]
  tauto

/-- Every conic-biconvex program has a biconvex underlying equality-constrained scalar program. -/
theorem ConicBiconvexProgram.IsConicBiconvex.toEqualityBiconvexProgram_isBiconvex
    {G : ιIneq → Type*}
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, Module ℝ (G i)]
    {P : ConicBiconvexProgram E F ιIneq ιEq G} (hP : P.IsConicBiconvex) :
    P.toEqualityBiconvexProgram.IsBiconvex :=
  (P.isConicBiconvex_iff_toEqualityBiconvexProgram.mp hP).1

/-- Views a real-valued `ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)` as a scalar
`BiconvexProgram E F ιIneq ιEq` by forgetting the cone family. -/
@[expose] def ConicBiconvexProgram.toScalarBiconvexProgram
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)) :
    BiconvexProgram E F ιIneq ιEq where
  domainX := P.domainX
  domainY := P.domainY
  obj := P.obj
  ineqCon := P.ineqCon
  eqCon := P.eqCon

@[simp] lemma ConicBiconvexProgram.toScalarBiconvexProgram_domainX
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)) :
    P.toScalarBiconvexProgram.domainX = P.domainX := rfl

@[simp] lemma ConicBiconvexProgram.toScalarBiconvexProgram_domainY
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)) :
    P.toScalarBiconvexProgram.domainY = P.domainY := rfl

@[simp] lemma ConicBiconvexProgram.toScalarBiconvexProgram_obj
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)) :
    P.toScalarBiconvexProgram.obj = P.obj := rfl

@[simp] lemma ConicBiconvexProgram.toScalarBiconvexProgram_ineqCon
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)) (i : ιIneq) :
    P.toScalarBiconvexProgram.ineqCon i = P.ineqCon i := rfl

@[simp] lemma ConicBiconvexProgram.toScalarBiconvexProgram_eqCon
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ)) (j : ιEq) :
    P.toScalarBiconvexProgram.eqCon j = P.eqCon j := rfl

/-- Round-trip identity `P.toConicBiconvexProgram.toScalarBiconvexProgram = P`. -/
@[simp] theorem BiconvexProgram.toConicBiconvexProgram_toScalarBiconvexProgram
    (P : BiconvexProgram E F ιIneq ιEq) :
    P.toConicBiconvexProgram.toScalarBiconvexProgram = P := rfl

/-- Round-trip identity `P.toScalarBiconvexProgram.toConicBiconvexProgram = P` when every cone
is `ProperCone.positive ℝ ℝ`. -/
theorem ConicBiconvexProgram.toScalarBiconvexProgram_toConicBiconvexProgram
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ))
    (hcone : ∀ i, P.cone i = _root_.ProperCone.positive ℝ ℝ) :
    P.toScalarBiconvexProgram.toConicBiconvexProgram = P := by
  ext <;> simp [hcone]

/-- When every cone of a real-valued `ConicBiconvexProgram` is `ProperCone.positive ℝ ℝ`,
conic feasibility coincides with scalar feasibility of `P.toScalarBiconvexProgram`. -/
theorem ConicBiconvexProgram.isFeasible_iff_toScalarBiconvexProgram
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ))
    (hcone : ∀ i, P.cone i = _root_.ProperCone.positive ℝ ℝ) (p : E × F) :
    P.IsFeasible p ↔ P.toScalarBiconvexProgram.IsFeasible p := by
  simp [ConicBiconvexProgram.isFeasible_iff, BiconvexProgram.isFeasible_iff, hcone]

/-- When every cone of a real-valued `ConicBiconvexProgram` is `ProperCone.positive ℝ ℝ`,
`ConicBiconvexProgram.IsConicBiconvex` is equivalent to `BiconvexProgram.IsBiconvex` on
`P.toScalarBiconvexProgram`. -/
theorem ConicBiconvexProgram.isConicBiconvex_iff_toScalarBiconvexProgram
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun _ ↦ ℝ))
    (hcone : ∀ i, P.cone i = _root_.ProperCone.positive ℝ ℝ) :
    P.IsConicBiconvex ↔ P.toScalarBiconvexProgram.IsBiconvex := by
  simp only [ConicBiconvexProgram.isConicBiconvex_iff, BiconvexProgram.isBiconvex_iff,
    ConicBiconvexProgram.toScalarBiconvexProgram_domainX,
    ConicBiconvexProgram.toScalarBiconvexProgram_domainY,
    ConicBiconvexProgram.toScalarBiconvexProgram_obj,
    ConicBiconvexProgram.toScalarBiconvexProgram_ineqCon,
    ConicBiconvexProgram.toScalarBiconvexProgram_eqCon,
    hcone, coneBiconvexOn_positive_iff]

/-- Flattens an orthant-valued `ConicBiconvexProgram` (with `G i = EuclideanSpace ℝ (n i)`) into
a scalar `BiconvexProgram` indexed by the dependent sum `Σ i, n i`. -/
@[expose] def ConicBiconvexProgram.toOrthantBiconvexProgram {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i))) :
    BiconvexProgram E F (Σ i, n i) ιEq where
  domainX := P.domainX
  domainY := P.domainY
  obj := P.obj
  ineqCon k p := (P.ineqCon k.1 p).ofLp k.2
  eqCon := P.eqCon

@[simp] lemma ConicBiconvexProgram.toOrthantBiconvexProgram_domainX {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i))) :
    P.toOrthantBiconvexProgram.domainX = P.domainX := rfl

@[simp] lemma ConicBiconvexProgram.toOrthantBiconvexProgram_domainY {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i))) :
    P.toOrthantBiconvexProgram.domainY = P.domainY := rfl

@[simp] lemma ConicBiconvexProgram.toOrthantBiconvexProgram_obj {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i))) :
    P.toOrthantBiconvexProgram.obj = P.obj := rfl

@[simp] lemma ConicBiconvexProgram.toOrthantBiconvexProgram_ineqCon {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i))) (k : Σ i, n i) :
    P.toOrthantBiconvexProgram.ineqCon k = fun p ↦ (P.ineqCon k.1 p).ofLp k.2 := rfl

@[simp] lemma ConicBiconvexProgram.toOrthantBiconvexProgram_eqCon {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i))) (j : ιEq) :
    P.toOrthantBiconvexProgram.eqCon j = P.eqCon j := rfl

/-- Over nonnegative orthant cones `ProperCone.nonnegOrthant (n i)`, conic feasibility coincides
with scalar feasibility of the coordinatewise flattened program `P.toOrthantBiconvexProgram`. -/
theorem ConicBiconvexProgram.isFeasible_iff_toOrthantBiconvexProgram {n : ιIneq → Type*}
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i)))
    (hcone : ∀ i, P.cone i = _root_.ProperCone.nonnegOrthant (n i)) (p : E × F) :
    P.IsFeasible p ↔ P.toOrthantBiconvexProgram.IsFeasible p := by
  simp [ConicBiconvexProgram.isFeasible_iff, BiconvexProgram.isFeasible_iff, hcone, Sigma.forall]

/-- Over nonnegative orthant cones `ProperCone.nonnegOrthant (n i)` on nonempty coordinate types,
`ConicBiconvexProgram.IsConicBiconvex` coincides with `BiconvexProgram.IsBiconvex` on the
coordinatewise flattened program `P.toOrthantBiconvexProgram`. -/
theorem ConicBiconvexProgram.isConicBiconvex_iff_toOrthantBiconvexProgram {n : ιIneq → Type*}
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F] [∀ i, Nonempty (n i)]
    (P : ConicBiconvexProgram E F ιIneq ιEq (fun i ↦ EuclideanSpace ℝ (n i)))
    (hcone : ∀ i, P.cone i = _root_.ProperCone.nonnegOrthant (n i)) :
    P.IsConicBiconvex ↔ P.toOrthantBiconvexProgram.IsBiconvex := by
  simp only [ConicBiconvexProgram.isConicBiconvex_iff, BiconvexProgram.isBiconvex_iff,
    ConicBiconvexProgram.toOrthantBiconvexProgram_domainX,
    ConicBiconvexProgram.toOrthantBiconvexProgram_domainY,
    ConicBiconvexProgram.toOrthantBiconvexProgram_obj,
    ConicBiconvexProgram.toOrthantBiconvexProgram_ineqCon,
    ConicBiconvexProgram.toOrthantBiconvexProgram_eqCon,
    hcone, coneBiconvexOn_nonnegOrthant_iff, Sigma.forall]

/-- Coercion to `ConicBiconvexProgram` preserves feasibility. -/
theorem BiconvexProgram.toConicBiconvexProgram_isFeasible_iff (P : BiconvexProgram E F ιIneq ιEq)
    (p : E × F) : P.toConicBiconvexProgram.IsFeasible p ↔ P.IsFeasible p := by
  simp [ConicBiconvexProgram.isFeasible_iff, BiconvexProgram.isFeasible_iff]

/-- Coercion to `ConicBiconvexProgram` preserves partial optimality. -/
theorem BiconvexProgram.toConicBiconvexProgram_isPartiallyOptimal_iff
    (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) :
    P.toConicBiconvexProgram.IsPartiallyOptimal p ↔ P.IsPartiallyOptimal p := by
  simp [ConicBiconvexProgram.isPartiallyOptimal_iff, BiconvexProgram.isPartiallyOptimal_iff,
    ConicBiconvexProgram.feasibleSliceLeft_def, BiconvexProgram.feasibleSliceLeft_def,
    ConicBiconvexProgram.feasibleSliceRight_def, BiconvexProgram.feasibleSliceRight_def,
    ConicBiconvexProgram.feasibleSet_def, BiconvexProgram.feasibleSet_def,
    BiconvexProgram.toConicBiconvexProgram_isFeasible_iff]

/-- Coercion to `ConicBiconvexProgram` preserves validity of biconvexity, identifying
`BiconvexProgram.IsBiconvex` with `ConicBiconvexProgram.IsConicBiconvex` over
`ProperCone.positive ℝ ℝ`. -/
theorem BiconvexProgram.toConicBiconvexProgram_isConicBiconvex_iff
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    (P : BiconvexProgram E F ιIneq ιEq) :
    P.toConicBiconvexProgram.IsConicBiconvex ↔ P.IsBiconvex := by
  simp [ConicBiconvexProgram.isConicBiconvex_iff, BiconvexProgram.isBiconvex_iff,
    coneBiconvexOn_positive_iff]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Coercion to `ConicBiconvexProgram` preserves validity of biconvexity. -/
theorem BiconvexProgram.toConicBiconvexProgram_isBiconvex_iff
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    (P : BiconvexProgram E F ιIneq ιEq) :
    P.toConicBiconvexProgram.IsBiconvex ↔ P.IsBiconvex :=
  P.toConicBiconvexProgram_isConicBiconvex_iff

/-- At unit `e ≡ 1`, conic relax-feasibility agrees with scalar
`BiconvexProgram.IsRelaxFeasible`. -/
theorem BiconvexProgram.toConicBiconvexProgram_isRelaxFeasible_iff
    (P : BiconvexProgram E F ιIneq ιEq) (p : E × F) (s : ιIneq → ℝ) (t : ιEq → ℝ) :
    P.toConicBiconvexProgram.IsRelaxFeasible (fun _ ↦ (1 : ℝ)) p s t ↔
      P.IsRelaxFeasible p s t := by
  simp [ConicBiconvexProgram.isRelaxFeasible_iff, BiconvexProgram.isRelaxFeasible_iff, smul_eq_mul]

end ScalarConicBridge

/-! ### 4. Concrete SOC/PSD existence and boundary-ray sharpness -/

section ConcreteExamples

private noncomputable def socBiconvexWitness :
    ConicBiconvexProgram ℝ ℝ (Fin 1) Empty (fun _ ↦ WithLp 2 (ℝ × ℝ)) where
  domainX := _root_.Set.univ
  domainY := _root_.Set.univ
  obj p := (p.1 - p.2) ^ 2
  cone _ := _root_.ProperCone.secondOrderCone ℝ
  ineqCon _ p := WithLp.toLp 2 (-1, p.1 * p.2)
  eqCon := isEmptyElim

private lemma socBiconvexWitness_isBiconvex : socBiconvexWitness.IsConicBiconvex := by
  refine ⟨convex_univ, convex_univ, ?_, fun _ ↦ ?_, isEmptyElim⟩
  · have hsub : BiaffineOn (fun p : ℝ × ℝ ↦ p.1 - p.2) _root_.Set.univ _root_.Set.univ := by
      refine ⟨convex_univ, convex_univ, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
      · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul]
        calc (a * u + b * v) - y = (a * u + b * v) - (a + b) * y := by rw [hab, one_mul]
          _ = a * (u - y) + b * (v - y) := by ring
      · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
        simp only [smul_eq_mul]
        calc x - (a * u + b * v) = (a + b) * x - (a * u + b * v) := by rw [hab, one_mul]
          _ = a * (x - u) + b * (x - v) := by ring
    exact PaperLib.ConvexOn.comp_biaffineOn (h := fun x : ℝ ↦ x ^ 2)
      (Even.convexOn_pow (by decide : Even 2))
      (Z := _root_.Set.univ) hsub (fun _ _ ↦ _root_.Set.mem_univ _)
  · refine BiaffineOn.coneBiconvexOn ⟨convex_univ, convex_univ, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
    · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
      dsimp only [socBiconvexWitness]
      rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      congr 1
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination hab
      · ring
    · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
      dsimp only [socBiconvexWitness]
      rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
      congr 1
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linear_combination hab
      · ring

private lemma socBiconvexWitness_feasible_and_relax :
    socBiconvexWitness.IsFeasible (1, 1) ∧
      (∃ p s t, socBiconvexWitness.IsRelaxFeasible
        (fun _ ↦ WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) p s t) := by
  refine ⟨⟨_root_.Set.mem_univ _, _root_.Set.mem_univ _, fun i ↦ ?_, isEmptyElim⟩, ?_⟩
  · dsimp only [socBiconvexWitness]
    rw [PaperLib.ProperCone.coneLe_secondOrderCone_iff]
    simp
  · exact socBiconvexWitness.exists_isRelaxFeasible_of_mem_interior
      (fun _ ↦ WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
      ⟨0, _root_.Set.mem_univ _⟩ ⟨0, _root_.Set.mem_univ _⟩
      fun _ ↦ PaperLib.ProperCone.one_zero_mem_interior_secondOrderCone ℝ

/-- There exists a conic-biconvex second-order cone program over `ℝ × ℝ` that is feasible at
`(1, 1)` and whose conic slack relaxation at `(1, 0) ∈ interior (secondOrderCone ℝ)` is
feasible. -/
theorem exists_soc_conicBiconvex_feasible_and_relax :
    ∃ P : ConicBiconvexProgram ℝ ℝ (Fin 1) Empty (fun _ ↦ WithLp 2 (ℝ × ℝ)),
      P.IsConicBiconvex ∧ P.IsFeasible (1, 1) ∧
        (∀ i, P.cone i = _root_.ProperCone.secondOrderCone ℝ) ∧
        ∃ p s t, P.IsRelaxFeasible (fun _ ↦ WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) p s t :=
  ⟨socBiconvexWitness, socBiconvexWitness_isBiconvex,
    socBiconvexWitness_feasible_and_relax.1, fun _ ↦ rfl,
    socBiconvexWitness_feasible_and_relax.2⟩

private noncomputable def psdBiconvexWitness :
    ConicBiconvexProgram ℝ ℝ (Fin 1) Empty (fun _ ↦ _root_.Matrix.SymmFrobenius (Fin 2)) where
  domainX := _root_.Set.univ
  domainY := _root_.Set.univ
  obj p := (p.1 - p.2) ^ 2
  cone _ := _root_.ProperCone.psdCone (Fin 2)
  ineqCon _ p := (p.1 * p.2 - 1) • _root_.Matrix.SymmFrobenius.ofIsSymm 1 _root_.Matrix.isSymm_one
  eqCon := isEmptyElim

private lemma psdBiconvexWitness_isBiconvex : psdBiconvexWitness.IsConicBiconvex := by
  refine ⟨convex_univ, convex_univ, socBiconvexWitness_isBiconvex.biconvexOn_obj,
    fun _ ↦ ?_, isEmptyElim⟩
  refine BiaffineOn.coneBiconvexOn ⟨convex_univ, convex_univ, fun y _ ↦ ?_, fun x _ ↦ ?_⟩
  · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    dsimp only [psdBiconvexWitness]
    simp only [smul_smul, ← add_smul, smul_eq_mul]
    congr 1
    linear_combination hab
  · refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    dsimp only [psdBiconvexWitness]
    simp only [smul_smul, ← add_smul, smul_eq_mul]
    congr 1
    linear_combination hab

private lemma psdBiconvexWitness_feasible_and_relax :
    psdBiconvexWitness.IsFeasible (1, 1) ∧
      (∃ p s t, psdBiconvexWitness.IsRelaxFeasible
        (fun _ ↦ _root_.Matrix.SymmFrobenius.ofIsSymm 1 _root_.Matrix.isSymm_one) p s t) := by
  refine ⟨⟨_root_.Set.mem_univ _, _root_.Set.mem_univ _, fun i ↦ ?_, isEmptyElim⟩, ?_⟩
  · dsimp only [psdBiconvexWitness]
    rw [PaperLib.ProperCone.coneLe_psdCone_iff]
    simp [_root_.Matrix.PosSemidef.zero]
  · exact psdBiconvexWitness.exists_isRelaxFeasible_of_mem_interior
      (fun _ ↦ _root_.Matrix.SymmFrobenius.ofIsSymm 1 _root_.Matrix.isSymm_one)
      ⟨0, _root_.Set.mem_univ _⟩ ⟨0, _root_.Set.mem_univ _⟩
      fun _ ↦ PaperLib.Matrix.SymmFrobenius.one_mem_interior_psdCone (Fin 2)

/-- There exists a conic-biconvex positive semidefinite cone program over `ℝ × ℝ` that is feasible
at `(1, 1)` and whose conic slack relaxation at `I_2 ∈ interior (psdCone (Fin 2))` is
feasible. -/
theorem exists_psd_conicBiconvex_feasible_and_relax :
    ∃ P : ConicBiconvexProgram ℝ ℝ (Fin 1) Empty (fun _ ↦ _root_.Matrix.SymmFrobenius (Fin 2)),
      P.IsConicBiconvex ∧ P.IsFeasible (1, 1) ∧
        (∀ i, P.cone i = _root_.ProperCone.psdCone (Fin 2)) ∧
        ∃ p s t, P.IsRelaxFeasible
          (fun _ ↦ _root_.Matrix.SymmFrobenius.ofIsSymm 1 _root_.Matrix.isSymm_one) p s t :=
  ⟨psdBiconvexWitness, psdBiconvexWitness_isBiconvex,
    psdBiconvexWitness_feasible_and_relax.1, fun _ ↦ rfl,
    psdBiconvexWitness_feasible_and_relax.2⟩

/-- Boundary-ray sharpness counterexample: on `ℝ × ℝ` with constant `nonnegOrthant (Fin 2)`
constraint `(0, 1) ⪯ 0`, the relaxation along boundary ray `e = (1, 0) ∈ nonnegOrthant (Fin 2)`
(`e ≠ 0`, `e ∉ interior`) is universally infeasible. -/
@[expose] def boundaryRayConicProgram :
    ConicBiconvexProgram ℝ ℝ (Fin 1) Empty (fun _ ↦ EuclideanSpace ℝ (Fin 2)) where
  domainX := _root_.Set.univ
  domainY := _root_.Set.univ
  obj p := p.1 ^ 2 + p.2 ^ 2
  cone _ := _root_.ProperCone.nonnegOrthant (Fin 2)
  ineqCon _ _ := WithLp.toLp 2 ![0, 1]
  eqCon := isEmptyElim

/-- Sharpness of `interior` in `exists_isRelaxFeasible_of_mem_interior`: choosing the nonzero
boundary element `(1, 0) ∈ nonnegOrthant (Fin 2) \ interior (nonnegOrthant (Fin 2))` leaves
the conic slack relaxation infeasible for `boundaryRayConicProgram`. -/
theorem boundaryRayConicProgram_sharpness :
    boundaryRayConicProgram.IsConicBiconvex ∧
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        _root_.ProperCone.nonnegOrthant (Fin 2) ∧
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        interior (_root_.ProperCone.nonnegOrthant (Fin 2) :
          _root_.Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ∃ p s t, boundaryRayConicProgram.IsRelaxFeasible
        (fun _ ↦ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) p s t := by
  refine ⟨⟨convex_univ, convex_univ, ?_, fun _ ↦ ?_, isEmptyElim⟩, ?_, ?_, ?_, ?_⟩
  · have h1 : BiconvexOn (fun p : ℝ × ℝ ↦ p.1 ^ 2) _root_.Set.univ _root_.Set.univ := by
      refine ⟨convex_univ, convex_univ, fun _ _ ↦ Even.convexOn_pow (by decide : Even 2),
        fun x _ ↦ convexOn_const (x ^ 2) convex_univ⟩
    have h2 : BiconvexOn (fun p : ℝ × ℝ ↦ p.2 ^ 2) _root_.Set.univ _root_.Set.univ := by
      refine ⟨convex_univ, convex_univ, fun y _ ↦ convexOn_const (y ^ 2) convex_univ,
        fun _ _ ↦ Even.convexOn_pow (by decide : Even 2)⟩
    exact h1.add h2
  · exact BiaffineOn.coneBiconvexOn ⟨convex_univ, convex_univ,
      fun _ _ ↦ ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
        dsimp only [boundaryRayConicProgram]
        rw [← add_smul, hab, one_smul]⟩,
      fun _ _ ↦ ⟨convex_univ, fun _ _ _ _ a b _ _ hab ↦ by
        dsimp only [boundaryRayConicProgram]
        rw [← add_smul, hab, one_smul]⟩⟩
  · intro i
    fin_cases i <;> simp
  · intro he0
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) he0
    norm_num at h0
  · rw [_root_.ProperCone.mem_interior_nonnegOrthant_iff]
    intro hpos
    have h1 := hpos 1
    norm_num at h1
  · rintro ⟨p, s, t, -, -, -, hcone, -⟩
    have hle := (PaperLib.ProperCone.coneLe_nonnegOrthant_iff.mp (hcone 0)) 1
    simp [boundaryRayConicProgram] at hle
    linarith

end ConcreteExamples

end Optimization

end PaperLib
