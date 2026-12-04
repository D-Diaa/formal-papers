module

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import PaperLib.RepresentationTheory.ClassicalGroups.SU11.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Complex.Basic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Circumcenter
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Euclidean.Angle.Oriented.Basic
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Complex Möbius Transformations, Cross-Ratios, Blaschke Automorphisms, and Schwarz–Pick Geometry

Unified bridge between projective Möbius geometry `PGL(2, ℂ)` on `OnePoint ℂ` (via
`PaperLib.OnePoint.pgl2C_isMultiplyPretransitive_three`), Euclidean concyclicity and Ptolemaic
quadrilaterals, unit-disc Blaschke automorphisms, finite Blaschke products
(`Complex.blaschkeProduct`), Schwarz–Pick geometry, and the Cayley equivalence
`PaperLib.Matrix.SU11 ≃* SL(2, ℝ)` on `ℍ` compatible with Mathlib's `dist : ℍ → ℍ → ℝ` and its
coordinate `Real.arcosh` formula, under standard Lean axioms.

## Main definitions

- `PaperLib.OnePoint.complexCrossRatio`: complex cross-ratio on `OnePoint ℂ`.
- `PaperLib.OnePoint.extendedRealLine`, `PaperLib.OnePoint.IsGeneralizedCircle`: the extended real
  line `ℝ ∪ {∞}` and generalized circles (circlines) on `OnePoint ℂ`.
- `PaperLib.Complex.rotBlaschkeAut`: rotated Blaschke automorphisms of `Complex.UnitDisc`.
- `PaperLib.Matrix.SU11.equivSL2R`, `PaperLib.Matrix.SU11.toUnitDiscAut`: Cayley isomorphism
  `PaperLib.Matrix.SU11 ≃* SL(2, ℝ)` and action homomorphism
  `PaperLib.Matrix.SU11 →* TauCeti.unitDiscAut`.
- `PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv`, `PaperLib.UpperHalfPlane.pseudoHyperbolicDist`,
  `PaperLib.UpperHalfPlane.halfHyperbolicDist`: Cayley equivalence `Complex.UnitDisc ≃ ℍ` and
  upper-half-plane pseudo-hyperbolic and half-hyperbolic distances.

## Main results

- `PaperLib.OnePoint.existsUnique_pgl2C_smul_triple`: sharp 3-transitivity of `PGL(2, ℂ)`.
- `PaperLib.OnePoint.crossRatio_mobiusInvariant_real_iff_concyclic`,
  `PaperLib.OnePoint.IsGeneralizedCircle.pgl2C_image`: Möbius invariance, concyclicity criterion,
  and generalized circle preservation.
- `PaperLib.Complex.ptolemy_complex_eq_iff_crossRatio`,
  `PaperLib.Complex.complexCrossRatio_real_iff_exists_ptolemy_eq`: complex Ptolemy theorems.
- `PaperLib.Complex.blaschkeFactor_unitDisc_automorphism`,
  `PaperLib.Complex.schwarzPick_inequality_of_holomorphic_selfMap`,
  `PaperLib.Complex.schwarzPick_rigidity_exists_rotBlaschkeAut`,
  `PaperLib.Complex.blaschkeProduct_mapsTo_disc_and_circle_schwarzPick`: Blaschke automorphisms,
  finite Blaschke products, and Schwarz–Pick inequality and rigidity.
- `PaperLib.UpperHalfPlane.cayley_su11_equivariant`,
  `PaperLib.UpperHalfPlane.dist_eq_two_mul_cayley_hyperbolicDist`,
  `PaperLib.Complex.arcosh_uhp_eq_two_mul_cayley`: Cayley equivariance and exact factor-2
  calibration between `ℍ` and `𝔻`.

## References

- Alan F. Beardon, *The Geometry of Discrete Groups*, GTM 91, Springer, 1983.
- John B. Garnett, *Bounded Analytic Functions*, Springer, 2007.
- John B. Conway, *Functions of One Complex Variable I*, Springer, 1978.
- Walter Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
-/

open scoped UpperHalfPlane MatrixGroups Matrix Real EuclideanGeometry ComplexConjugate

/-! ### Section 1: Projective Möbius Transformations, Cross-Ratio, and Generalized Circles -/

namespace PaperLib.OnePoint

public section

/-- Exact 3-transitivity of `PGL(2, ℂ)` acting on `OnePoint ℂ`. -/
theorem pgl2C_isMultiplyPretransitive_three :
    MulAction.IsMultiplyPretransitive PGL(2, ℂ) (OnePoint ℂ) 3 :=
  OnePoint.instIsMultiplyPretransitivePGL

/-- Sharp 3-transitivity of `PGL(2, ℂ)` on `OnePoint ℂ` between arbitrary distinct triples. -/
theorem existsUnique_pgl2C_smul_triple {a₁ a₂ a₃ b₁ b₂ b₃ : OnePoint ℂ}
    (ha₁₂ : a₁ ≠ a₂) (ha₁₃ : a₁ ≠ a₃) (ha₂₃ : a₂ ≠ a₃)
    (hb₁₂ : b₁ ≠ b₂) (hb₁₃ : b₁ ≠ b₃) (hb₂₃ : b₂ ≠ b₃) :
    ∃! g : PGL(2, ℂ), g • a₁ = b₁ ∧ g • a₂ = b₂ ∧ g • a₃ = b₃ := by
  obtain ⟨g₁, ⟨h10, h11, h1i⟩, _⟩ :=
    OnePoint.existsUnique_pgl_smul_zero_one_infty_eq ha₁₂ ha₁₃ ha₂₃
  obtain ⟨g₂, ⟨h20, h21, h2i⟩, hg₂_uniq⟩ :=
    OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hb₁₂ hb₁₃ hb₂₃
  refine ⟨g₂ * g₁⁻¹, ⟨by rw [mul_smul, ← h10, inv_smul_smul, h20],
    by rw [mul_smul, ← h11, inv_smul_smul, h21],
    by rw [mul_smul, ← h1i, inv_smul_smul, h2i]⟩, fun h ⟨hh₁, hh₂, hh₃⟩ ↦ ?_⟩
  have hhg₁ : h * g₁ = g₂ := hg₂_uniq (h * g₁) ⟨by rw [mul_smul, h10, hh₁],
    by rw [mul_smul, h11, hh₂], by rw [mul_smul, h1i, hh₃]⟩
  calc h = h * g₁ * g₁⁻¹ := by simp
    _ = g₂ * g₁⁻¹ := by rw [hhg₁]

/-- Canonical complex cross-ratio on `OnePoint ℂ`, normalized so that for four distinct finite
points `z₁, z₂, z₃, z₄ : ℂ`,
`complexCrossRatio z₁ z₂ z₃ z₄ = ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))`. -/
noncomputable def complexCrossRatio (z₁ z₂ z₃ z₄ : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.crossRatio z₃ z₂ z₄ z₁

/-- Definitional equation for `complexCrossRatio`. -/
theorem complexCrossRatio_def (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    complexCrossRatio z₁ z₂ z₃ z₄ = OnePoint.crossRatio z₃ z₂ z₄ z₁ := by rfl

/-- Normalization of `complexCrossRatio` at `(z, 1, 0, ∞)`. -/
@[simp] theorem complexCrossRatio_zero_one_infty (z : OnePoint ℂ) :
    complexCrossRatio z ((1 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) OnePoint.infty = z := by
  rw [complexCrossRatio_def, OnePoint.crossRatio_zero_one_infty]

/-- Full `PGL(2, ℂ)`-invariance of `complexCrossRatio` on `OnePoint ℂ`. -/
@[simp] theorem complexCrossRatio_smul (g : PGL(2, ℂ)) (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    complexCrossRatio (g • z₁) (g • z₂) (g • z₃) (g • z₄) = complexCrossRatio z₁ z₂ z₃ z₄ := by
  rw [complexCrossRatio_def, complexCrossRatio_def, OnePoint.crossRatio_smul]

/-- Coordinate formula for `complexCrossRatio` on four finite complex points. -/
theorem complexCrossRatio_coe {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    complexCrossRatio (z₁ : OnePoint ℂ) (z₂ : OnePoint ℂ) (z₃ : OnePoint ℂ) (z₄ : OnePoint ℂ) =
      ((((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) : ℂ) : OnePoint ℂ) := by
  rw [complexCrossRatio_def, OnePoint.crossRatio_coe h₂₃.symm h₃₄ h₂₄ h₁₄]

/-- Orbit classification: two 4-point embeddings into `OnePoint ℂ` lie in the same `PGL(2, ℂ)`-orbit
if and only if they have the same `complexCrossRatio`. -/
theorem complexCrossRatio_eq_iff_exists_pgl2C (x y : Fin 4 ↪ OnePoint ℂ) :
    complexCrossRatio (x 0) (x 1) (x 2) (x 3) = complexCrossRatio (y 0) (y 1) (y 2) (y 3) ↔
      ∃ g : PGL(2, ℂ), g • x = y := by
  let σ : Fin 4 ≃ Fin 4 :=
    { toFun := ![2, 1, 3, 0], invFun := ![3, 1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hiff := OnePoint.crossRatio_eq_crossRatio_iff (σ.toEmbedding.trans x) (σ.toEmbedding.trans y)
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hiff
  change OnePoint.crossRatio (x 2) (x 1) (x 3) (x 0) =
      OnePoint.crossRatio (y 2) (y 1) (y 3) (y 0) ↔ ∃ g : PGL(2, ℂ), g • x = y
  rw [show OnePoint.crossRatio (x 2) (x 1) (x 3) (x 0) =
        OnePoint.crossRatio (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) from rfl,
      show OnePoint.crossRatio (y 2) (y 1) (y 3) (y 0) =
        OnePoint.crossRatio (y (σ 0)) (y (σ 1)) (y (σ 2)) (y (σ 3)) from rfl, hiff]
  exact ⟨by rintro ⟨g, hg⟩; refine ⟨g, ?_⟩; ext i
            have hgi : g • x (σ (σ.symm i)) = y (σ (σ.symm i)) :=
              congrFun (congrArg DFunLike.coe hg) (σ.symm i)
            rwa [σ.apply_symm_apply] at hgi,
         by rintro ⟨g, rfl⟩; exact ⟨g, by ext i; rfl⟩⟩

/-- Klein four-group `V₄` symmetry of `complexCrossRatio` on four distinct complex points. -/
theorem complexCrossRatio_v4_invariance {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₁₄ : z₁ ≠ z₄)
    (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    complexCrossRatio (z₂ : OnePoint ℂ) z₁ z₄ z₃ = complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄ ∧
    complexCrossRatio (z₃ : OnePoint ℂ) z₄ z₁ z₂ = complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄ ∧
    complexCrossRatio (z₄ : OnePoint ℂ) z₃ z₂ z₁ =
      complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄ := by
  rw [complexCrossRatio_coe h₁₄ h₂₃ h₂₄ h₃₄, complexCrossRatio_coe h₂₃ h₁₄ h₁₃ h₃₄.symm,
    complexCrossRatio_coe h₂₃.symm h₁₄.symm h₂₄.symm h₁₂,
    complexCrossRatio_coe h₁₄.symm h₂₃.symm h₁₃.symm h₁₂.symm]
  have h14 := sub_ne_zero.mpr h₁₄; have h23 := sub_ne_zero.mpr h₂₃
  have h32 := sub_ne_zero.mpr h₂₃.symm; have h41 := sub_ne_zero.mpr h₁₄.symm
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> field_simp <;> ring

/-- Anharmonic `S₃` six-value laws for `complexCrossRatio` under all six permutations of
`(z₂, z₃, z₄)`. -/
theorem complexCrossRatio_anharmonic_six_values {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₁₄ : z₁ ≠ z₄)
    (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    let lam : ℂ := ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))
    complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄ = (lam : OnePoint ℂ) ∧
    complexCrossRatio (z₁ : OnePoint ℂ) z₃ z₂ z₄ = ((1 - lam : ℂ) : OnePoint ℂ) ∧
    complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₄ z₃ = ((lam⁻¹ : ℂ) : OnePoint ℂ) ∧
    complexCrossRatio (z₁ : OnePoint ℂ) z₃ z₄ z₂ = (((1 - lam)⁻¹ : ℂ) : OnePoint ℂ) ∧
    complexCrossRatio (z₁ : OnePoint ℂ) z₄ z₂ z₃ = (((lam - 1) / lam : ℂ) : OnePoint ℂ) ∧
    complexCrossRatio (z₁ : OnePoint ℂ) z₄ z₃ z₂ = ((lam / (lam - 1) : ℂ) : OnePoint ℂ) := by
  intro lam
  have h12 := sub_ne_zero.mpr h₁₂; have h13 := sub_ne_zero.mpr h₁₃; have h14 := sub_ne_zero.mpr h₁₄
  have h23 := sub_ne_zero.mpr h₂₃; have h24 := sub_ne_zero.mpr h₂₄; have h34 := sub_ne_zero.mpr h₃₄
  have h32 := sub_ne_zero.mpr h₂₃.symm; have h42 := sub_ne_zero.mpr h₂₄.symm
  have h43 := sub_ne_zero.mpr h₃₄.symm
  have hlam_sub : lam - 1 = ((z₁ - z₂) * (z₃ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) := by
    dsimp [lam]; field_simp; ring
  have hone_sub : 1 - lam = ((z₁ - z₂) * (z₃ - z₄)) / ((z₁ - z₄) * (z₃ - z₂)) := by
    dsimp [lam]; field_simp; ring
  refine ⟨complexCrossRatio_coe h₁₄ h₂₃ h₂₄ h₃₄, ?_, ?_, ?_, ?_, ?_⟩
  · rw [complexCrossRatio_coe h₁₄ h₂₃.symm h₃₄ h₂₄, hone_sub]
  · rw [complexCrossRatio_coe h₁₃ h₂₄ h₂₃ h₃₄.symm]; congr 1; dsimp [lam]; field_simp
  · rw [complexCrossRatio_coe h₁₂ h₃₄ h₂₃.symm h₂₄.symm, hone_sub]; congr 1; field_simp
  · rw [complexCrossRatio_coe h₁₃ h₂₄.symm h₃₄.symm h₂₃, hlam_sub]
    congr 1; dsimp [lam]; field_simp; ring
  · rw [complexCrossRatio_coe h₁₂ h₃₄.symm h₂₄.symm h₂₃.symm, hlam_sub]
    congr 1; dsimp [lam]; field_simp; ring

/-- The extended real line `ℝ ∪ {∞}` inside `OnePoint ℂ`. -/
def extendedRealLine : Set (OnePoint ℂ) :=
  Set.range (fun x : ℝ ↦ ((x : ℂ) : OnePoint ℂ)) ∪ {OnePoint.infty}

/-- Definitional equation for `extendedRealLine`. -/
theorem extendedRealLine_def :
    extendedRealLine = Set.range (fun x : ℝ ↦ ((x : ℂ) : OnePoint ℂ)) ∪ {OnePoint.infty} := by rfl

/-- Infinity belongs to `extendedRealLine`. -/
@[simp] theorem mem_extendedRealLine_infty : OnePoint.infty ∈ extendedRealLine := Or.inr rfl

/-- A finite complex number lies in `extendedRealLine` iff its imaginary part is `0`. -/
@[simp] theorem mem_extendedRealLine_coe (z : ℂ) :
    (z : OnePoint ℂ) ∈ extendedRealLine ↔ z.im = 0 := by
  rw [extendedRealLine_def]
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false,
    OnePoint.coe_eq_coe]
  exact ⟨by rintro ⟨x, rfl⟩; simp, fun hz ↦ ⟨z.re, Complex.ext rfl (by simp [hz])⟩⟩

/-- A generalized circle (circline) on `OnePoint ℂ` is either a Euclidean circle of positive radius
in `ℂ` or a Euclidean real line in `ℂ` adjoined with `∞`. -/
def IsGeneralizedCircle (C : Set (OnePoint ℂ)) : Prop :=
  (∃ (c : ℂ) (r : ℝ), 0 < r ∧ C = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r) ∨
  (∃ a b : ℂ, a ≠ b ∧
    C = ((↑) : ℂ → OnePoint ℂ) '' (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) ∪ {OnePoint.infty})

/-- Definitional equation for `IsGeneralizedCircle`. -/
theorem isGeneralizedCircle_def (C : Set (OnePoint ℂ)) :
    IsGeneralizedCircle C =
      ((∃ (c : ℂ) (r : ℝ), 0 < r ∧ C = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r) ∨
      (∃ a b : ℂ, a ≠ b ∧
        C = ((↑) : ℂ → OnePoint ℂ) '' (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) ∪
          {OnePoint.infty})) := by rfl

/-- Characterization of `IsGeneralizedCircle`. -/
theorem isGeneralizedCircle_iff {C : Set (OnePoint ℂ)} :
    IsGeneralizedCircle C ↔
      (∃ (c : ℂ) (r : ℝ), 0 < r ∧ C = ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r) ∨
      (∃ a b : ℂ, a ≠ b ∧
        C = ((↑) : ℂ → OnePoint ℂ) '' (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) ∪
          {OnePoint.infty}) := by rfl

private lemma coplanar_complex (s : Set ℂ) : Coplanar ℝ s :=
  coplanar_iff_finrank_le_two.mpr
    ((Submodule.finrank_le (vectorSpan ℝ s)).trans (le_of_eq Complex.finrank_real_complex))

private lemma mem_affineSpan_pair_complex {a b z : ℂ} :
    z ∈ affineSpan ℝ ({a, b} : Set ℂ) ↔ ∃ t : ℝ, z = (1 - t : ℝ) • a + t • b := by
  refine ⟨fun hz ↦ ?_, by rintro ⟨t, rfl⟩; simpa [AffineMap.lineMap_apply_module] using
    AffineMap.lineMap_mem_affineSpan_pair t a b⟩
  have hsub : affineSpan ℝ ({a, b} : Set ℂ) ≤
      AffineSubspace.mk' a (Submodule.span ℝ ({b - a} : Set ℂ)) := by
    rw [affineSpan_le]; intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    rcases hx with rfl | rfl <;> [simp; exact Submodule.subset_span rfl]
  have hmem := hsub hz
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem; rw [Complex.real_smul] at ht
  exact ⟨t, by rw [Complex.real_smul, Complex.real_smul]; push_cast; linear_combination -ht⟩

private lemma two_zsmul_coe_arg_eq_zero_iff {w : ℂ} (hw : w ≠ 0) :
    (2 : ℤ) • (Complex.arg w : Real.Angle) = 0 ↔ w.im = 0 := by
  rw [show (2 : ℤ) • (Complex.arg w : Real.Angle) = (2 : ℕ) • (Complex.arg w : Real.Angle) by rfl,
    Real.Angle.two_nsmul_eq_zero_iff, ← Real.Angle.sin_eq_zero_iff, Real.Angle.sin_coe,
    Complex.sin_arg, div_eq_zero_iff]; simp [hw]

private lemma div_sub_im_eq_zero_of_collinear {a b c : ℂ} (hab : a ≠ b)
    (hcol : Collinear ℝ ({a, b, c} : Set ℂ)) : ((b - c) / (b - a)).im = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol; obtain ⟨p₀, v, h⟩ := hcol
  obtain ⟨ra, hra⟩ := h a (by simp); obtain ⟨rb, hrb⟩ := h b (by simp)
  obtain ⟨rc, hrc⟩ := h c (by simp); simp only [vadd_eq_add, Complex.real_smul] at hra hrb hrc
  have hv : v ≠ 0 := fun hv0 ↦ hab (by rw [hra, hrb, hv0]; simp)
  have hrbac : ((rb : ℂ) - ra) ≠ 0 := by
    exact_mod_cast (fun h0 : rb - ra = 0 ↦ hab (by rw [hra, hrb, sub_eq_zero.mp h0]))
  rw [show (b - c) / (b - a) = (((rb - rc) / (rb - ra) : ℝ) : ℂ) by
    rw [show b - c = ((rb : ℂ) - rc) * v by rw [hrb, hrc]; ring,
      show b - a = ((rb : ℂ) - ra) * v by rw [hrb, hra]; ring]
    push_cast; field_simp [hv, hrbac], Complex.ofReal_im]

private lemma collinear_param_ratio {a b c d : ℂ} (hab : a ≠ b)
    (had : a ≠ d) (hbc : b ≠ c) (hcol : Collinear ℝ ({a, b, c, d} : Set ℂ)) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, r₁ - r₄ ≠ 0 ∧ r₂ - r₃ ≠ 0 ∧
      ((a - c) * (b - d)) / ((a - d) * (b - c)) =
        ((((r₁ - r₃) * (r₂ - r₄)) / ((r₁ - r₄) * (r₂ - r₃)) : ℝ) : ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol; obtain ⟨p₀, v, h⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := h a (by simp); obtain ⟨r₂, hr₂⟩ := h b (by simp)
  obtain ⟨r₃, hr₃⟩ := h c (by simp); obtain ⟨r₄, hr₄⟩ := h d (by simp)
  simp only [vadd_eq_add, Complex.real_smul] at hr₁ hr₂ hr₃ hr₄
  have hv : v ≠ 0 := fun hv0 ↦ hab (by rw [hr₁, hr₂, hv0]; simp)
  have h14 : r₁ - r₄ ≠ 0 := fun h0 ↦ had (by rw [hr₁, hr₄, sub_eq_zero.mp h0])
  have h23 : r₂ - r₃ ≠ 0 := fun h0 ↦ hbc (by rw [hr₂, hr₃, sub_eq_zero.mp h0])
  refine ⟨r₁, r₂, r₃, r₄, h14, h23, ?_⟩
  rw [show a - c = ((r₁ : ℂ) - r₃) * v by rw [hr₁, hr₃]; ring,
    show b - d = ((r₂ : ℂ) - r₄) * v by rw [hr₂, hr₄]; ring,
    show a - d = ((r₁ : ℂ) - r₄) * v by rw [hr₁, hr₄]; ring,
    show b - c = ((r₂ : ℂ) - r₃) * v by rw [hr₂, hr₃]; ring]
  push_cast; field_simp [hv, Complex.ofReal_ne_zero.mpr h14, Complex.ofReal_ne_zero.mpr h23]

private lemma crossRatio_im_eq_zero_of_collinear {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃)
    (hcol : Collinear ℝ ({z₁, z₂, z₃, z₄} : Set ℂ)) :
    (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 := by
  obtain ⟨r₁, r₂, r₃, r₄, _, _, hrat⟩ := collinear_param_ratio h₁₂ h₁₄ h₂₃ hcol
  rw [hrat, Complex.ofReal_im]

/-- Reality of the coordinate cross-ratio of four distinct complex points is equivalent to
concyclicity or collinearity. -/
theorem crossRatio_im_eq_zero_iff_concyclic_or_collinear {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) :
    (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 ↔
      EuclideanGeometry.Concyclic ({z₁, z₂, z₃, z₄} : Set ℂ) ∨
        Collinear ℝ ({z₁, z₂, z₃, z₄} : Set ℂ) := by
  let _ : Module.Oriented ℝ ℂ (Fin 2) := ⟨Complex.orientation⟩
  have _ : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  have ho_iff : (2 : ℤ) • ∡ z₃ z₁ z₄ = (2 : ℤ) • ∡ z₃ z₂ z₄ ↔
      (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 := by
    have h31 := sub_ne_zero.mpr h₁₃.symm; have h41 := sub_ne_zero.mpr h₁₄.symm
    have h32 := sub_ne_zero.mpr h₂₃.symm; have h42 := sub_ne_zero.mpr h₂₄.symm
    have hdiff : ∡ z₃ z₂ z₄ - ∡ z₃ z₁ z₄ =
        (Complex.arg (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))) : Real.Angle) := by
      change Complex.orientation.oangle (z₃ - z₂) (z₄ - z₂) -
        Complex.orientation.oangle (z₃ - z₁) (z₄ - z₁) = _
      rw [Complex.oangle_eq_arg_div, Complex.oangle_eq_arg_div,
        ← Complex.arg_div_coe_angle (div_ne_zero h42 h32) (div_ne_zero h41 h31),
        show ((z₄ - z₂) / (z₃ - z₂)) / ((z₄ - z₁) / (z₃ - z₁)) =
          ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) by field_simp; ring]
    have hlam0 : ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁₃) (sub_ne_zero.mpr h₂₄))
        (mul_ne_zero (sub_ne_zero.mpr h₁₄) (sub_ne_zero.mpr h₂₃))
    rw [← sub_eq_zero, ← smul_sub,
      show (2 : ℤ) • (∡ z₃ z₁ z₄ - ∡ z₃ z₂ z₄) = -((2 : ℤ) • (∡ z₃ z₂ z₄ - ∡ z₃ z₁ z₄)) by
        rw [← smul_neg, neg_sub], neg_eq_zero, hdiff, two_zsmul_coe_arg_eq_zero_iff hlam0]
  have hset : ({z₃, z₁, z₂, z₄} : Set ℂ) = {z₁, z₂, z₃, z₄} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨fun him ↦ ?_, ?_⟩
  · have hcc := EuclideanGeometry.concyclic_or_collinear_of_two_zsmul_oangle_eq (ho_iff.mpr him)
    rwa [hset] at hcc
  · rintro (hconc | hcol)
    · have hcosph : EuclideanGeometry.Cospherical ({z₃, z₁, z₂, z₄} : Set ℂ) := by
        rw [hset]; exact hconc.Cospherical
      exact ho_iff.mp (hcosph.two_zsmul_oangle_eq h₁₃ h₁₄ h₂₃ h₂₄)
    · by_cases h₃₄ : z₃ = z₄
      · rw [h₃₄, div_self (mul_ne_zero (sub_ne_zero.mpr h₁₄) (sub_ne_zero.mpr h₂₄)),
          Complex.one_im]
      · exact crossRatio_im_eq_zero_of_collinear h₁₂ h₁₄ h₂₃ hcol

/-- Fundamental Möbius-invariance and concyclicity theorem: `complexCrossRatio` is invariant under
all `g : PGL(2, ℂ)`, and for four distinct finite complex points it lies in `ℝ ∪ {∞}` if and only
if the four points are concyclic or collinear. -/
theorem crossRatio_mobiusInvariant_real_iff_concyclic {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₁₄ : z₁ ≠ z₄)
    (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    (∀ g : PGL(2, ℂ),
      complexCrossRatio (g • (z₁ : OnePoint ℂ)) (g • (z₂ : OnePoint ℂ))
        (g • (z₃ : OnePoint ℂ)) (g • (z₄ : OnePoint ℂ)) =
        complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄) ∧
    (complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄ ∈ extendedRealLine ↔
      EuclideanGeometry.Concyclic ({z₁, z₂, z₃, z₄} : Set ℂ) ∨
        Collinear ℝ ({z₁, z₂, z₃, z₄} : Set ℂ)) := by
  refine ⟨fun g ↦ complexCrossRatio_smul g _ _ _ _, ?_⟩
  rw [complexCrossRatio_coe h₁₄ h₂₃ h₂₄ h₃₄, mem_extendedRealLine_coe]
  exact crossRatio_im_eq_zero_iff_concyclic_or_collinear h₁₂ h₁₃ h₁₄ h₂₃ h₂₄

private lemma range_onePoint_map_ofReal :
    Set.range (OnePoint.map (algebraMap ℝ ℂ)) = extendedRealLine := by
  ext p; rw [extendedRealLine_def]
  cases p with
  | infty => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨OnePoint.infty, rfl⟩⟩
  | coe z =>
    simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false]
    exact ⟨by rintro ⟨q, hq⟩; cases q with
              | infty => exact absurd hq (OnePoint.infty_ne_coe z)
              | coe x => exact ⟨x, hq⟩,
           by rintro ⟨x, hx⟩; exact ⟨(x : OnePoint ℝ), hx⟩⟩

private lemma pgl2R_image_extendedRealLine (r : PGL(2, ℝ)) :
    (fun p : OnePoint ℂ ↦ Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) r • p) ''
        extendedRealLine = extendedRealLine := by
  induction r using Matrix.ProjGenLinGroup.induction_on with
  | mk A =>
    rw [← range_onePoint_map_ofReal]; ext p
    simp only [Set.mem_image, Set.mem_range, Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul]
    exact ⟨by rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨A • q, by rw [OnePoint.map_smul]⟩,
           by rintro ⟨q, rfl⟩; exact ⟨_, ⟨A⁻¹ • q, rfl⟩, by rw [← OnePoint.map_smul,
             smul_inv_smul]⟩⟩

private lemma crossRatio_mem_extendedRealLine_iff {q₁ q₂ q₃ : OnePoint ℂ}
    (hq₁ : q₁ ∈ extendedRealLine) (hq₂ : q₂ ∈ extendedRealLine) (hq₃ : q₃ ∈ extendedRealLine)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) (w : OnePoint ℂ) :
    OnePoint.crossRatio q₁ q₂ q₃ w ∈ extendedRealLine ↔ w ∈ extendedRealLine := by
  rw [← range_onePoint_map_ofReal] at hq₁ hq₂ hq₃
  obtain ⟨r₁, rfl⟩ := hq₁; obtain ⟨r₂, rfl⟩ := hq₂; obtain ⟨r₃, rfl⟩ := hq₃
  obtain ⟨k, hk1, hk2, hk3⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty
    (fun h ↦ h12 (congrArg _ h)) (fun h ↦ h13 (congrArg _ h)) (fun h ↦ h23 (congrArg _ h))
  let kc : PGL(2, ℂ) := Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) k
  have hmap : ∀ r : OnePoint ℝ,
      kc • OnePoint.map (algebraMap ℝ ℂ) r = OnePoint.map (algebraMap ℝ ℂ) (k • r) := by
    induction k using Matrix.ProjGenLinGroup.induction_on with
    | mk A =>
      intro r
      rw [show kc = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) A)
        from Matrix.ProjGenLinGroup.map_mk _ A, OnePoint.pglMk_smul, OnePoint.pglMk_smul,
        ← OnePoint.map_smul]
  rw [OnePoint.crossRatio_eq_smul w (by rw [hmap, hk1]; rfl) (by rw [hmap, hk2]; rfl)
    (by rw [hmap, hk3]; rfl)]
  exact ⟨fun hkw ↦ by
      have hmem : (Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) k⁻¹) • (kc • w) ∈
          extendedRealLine := by rw [← pgl2R_image_extendedRealLine k⁻¹]; exact ⟨kc • w, hkw, rfl⟩
      simpa [kc, ← mul_smul] using hmem,
    fun hw ↦ by rw [← pgl2R_image_extendedRealLine k]; exact ⟨w, hw, rfl⟩⟩

private lemma mem_line_iff_crossRatio {a b : ℂ} (hab : a ≠ b) (p : OnePoint ℂ) :
    p ∈ ((↑) : ℂ → OnePoint ℂ) '' (affineSpan ℝ ({a, b} : Set ℂ) : Set ℂ) ∪ {OnePoint.infty} ↔
      OnePoint.crossRatio (a : OnePoint ℂ) b OnePoint.infty p ∈ extendedRealLine := by
  cases p with
  | infty => simp [OnePoint.crossRatio_fourth_eq_third]
  | coe z =>
    rw [OnePoint.crossRatio_coe_coe_infty_coe hab z, mem_extendedRealLine_coe]
    simp only [Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      Set.mem_singleton_iff, OnePoint.coe_ne_infty, or_false, SetLike.mem_coe,
      mem_affineSpan_pair_complex]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    exact ⟨by rintro ⟨t, rfl⟩; rw [Complex.real_smul, Complex.real_smul,
        show ((((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) - a) / (b - a) = (t : ℂ) by
          push_cast; field_simp [hba]; ring, Complex.ofReal_im],
      fun him ↦ ⟨((z - a) / (b - a)).re, by
        have hr : ((((z - a) / (b - a)).re : ℝ) : ℂ) = (z - a) / (b - a) :=
          Complex.ext rfl (by simp [him])
        rw [Complex.real_smul, Complex.real_smul]; push_cast; rw [hr]; field_simp [hba]; ring⟩⟩

private lemma not_collinear_of_mem_sphere {a b c O : ℂ} {r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ Metric.sphere O r) (hb : b ∈ Metric.sphere O r) (hc : c ∈ Metric.sphere O r) :
    ¬ Collinear ℝ ({a, b, c} : Set ℂ) := by
  intro hcol; rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol; obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv a (by simp); obtain ⟨r₂, hr₂⟩ := hv b (by simp)
  obtain ⟨r₃, hr₃⟩ := hv c (by simp)
  simp only [vadd_eq_add, Complex.real_smul] at hr₁ hr₂ hr₃
  have hv0 : v ≠ 0 := fun h ↦ hab (by rw [hr₁, hr₂, h]; simp)
  have h12 : r₁ ≠ r₂ := fun h ↦ hab (by rw [hr₁, hr₂, h])
  have h13 : r₁ ≠ r₃ := fun h ↦ hac (by rw [hr₁, hr₃, h])
  have h23 : r₂ ≠ r₃ := fun h ↦ hbc (by rw [hr₂, hr₃, h])
  let u : ℂ := p₀ - O
  have hsq : ∀ (z : ℂ) (t : ℝ), z ∈ Metric.sphere O r → z = (t : ℂ) * v + p₀ →
      Complex.normSq u + 2 * t * (u.re * v.re + u.im * v.im) + t ^ 2 * Complex.normSq v =
        r ^ 2 := fun z t hz hzt ↦ by
    have hns : Complex.normSq (z - O) = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, Metric.mem_sphere.mp hz]
    rw [show z - O = u + (t : ℂ) * v by dsimp [u]; linear_combination hzt] at hns
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hns ⊢; linarith
  have he1 := hsq a r₁ ha hr₁; have he2 := hsq b r₂ hb hr₂; have he3 := hsq c r₃ hc hr₃
  have hnv : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv0
  have hlin12 := mul_left_cancel₀ (sub_ne_zero.mpr h12)
    (by linear_combination he1 - he2 : (r₁ - r₂) * (2 * (u.re * v.re + u.im * v.im) +
      (r₁ + r₂) * Complex.normSq v) = (r₁ - r₂) * 0)
  have hlin13 := mul_left_cancel₀ (sub_ne_zero.mpr h13)
    (by linear_combination he1 - he3 : (r₁ - r₃) * (2 * (u.re * v.re + u.im * v.im) +
      (r₁ + r₃) * Complex.normSq v) = (r₁ - r₃) * 0)
  exact h23 (mul_right_cancel₀ hnv.ne' (by linarith))

private lemma mem_sphere_iff_crossRatio {a b c O : ℂ} {r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ Metric.sphere O r) (hb : b ∈ Metric.sphere O r) (hc : c ∈ Metric.sphere O r)
    (p : OnePoint ℂ) :
    p ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere O r ↔
      OnePoint.crossRatio (a : OnePoint ℂ) b c p ∈ extendedRealLine := by
  have hncol := not_collinear_of_mem_sphere hab hac hbc ha hb hc
  let T : Affine.Triangle ℝ ℂ := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hncol⟩
  have htop : affineSpan ℝ (Set.range T.points) = ⊤ :=
    T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Complex.finrank_real_complex])
  have hO : O = T.circumcenter := T.eq_circumcenter_of_dist_eq (r := r) (by rw [htop]; trivial)
    fun i ↦ by fin_cases i <;> [exact Metric.mem_sphere.mp ha; exact Metric.mem_sphere.mp hb;
      exact Metric.mem_sphere.mp hc]
  cases p with
  | infty =>
    rw [OnePoint.crossRatio_coe_coe_coe_infty hab hac hbc, mem_extendedRealLine_coe]
    simp only [Set.mem_image, OnePoint.coe_ne_infty, and_false, exists_false, false_iff]
    intro him; apply hncol; rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨b, b - a, fun x hx ↦ ?_⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | hxc
    · exact ⟨-1, by simp [vadd_eq_add]⟩
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · rw [hxc]; refine ⟨-((b - c) / (b - a)).re, ?_⟩
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hre : ((((b - c) / (b - a)).re : ℝ) : ℂ) = (b - c) / (b - a) := Complex.ext rfl him.symm
      rw [vadd_eq_add, Complex.real_smul]; push_cast; rw [hre]; field_simp [hba]; ring
  | coe z =>
    simp only [Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right]
    by_cases hza : z = a
    · subst hza; exact iff_of_true ha (by
        rw [OnePoint.crossRatio_fourth_eq_first (mt OnePoint.coe_eq_coe.mp hab)
          (mt OnePoint.coe_eq_coe.mp hac) (mt OnePoint.coe_eq_coe.mp hbc)]; simp)
    · by_cases hzb : z = b
      · subst hzb; exact iff_of_true hb (by
          rw [OnePoint.crossRatio_fourth_eq_second (mt OnePoint.coe_eq_coe.mp hab)
            (mt OnePoint.coe_eq_coe.mp hac) (mt OnePoint.coe_eq_coe.mp hbc)]; simp)
      · by_cases hzc : z = c
        · subst hzc; exact iff_of_true hc (by rw [OnePoint.crossRatio_fourth_eq_third]; simp)
        · rw [show OnePoint.crossRatio (a : OnePoint ℂ) b c z =
                complexCrossRatio (z : OnePoint ℂ) b a c from rfl,
            complexCrossRatio_coe hzc hab.symm hbc hac, mem_extendedRealLine_coe,
            crossRatio_im_eq_zero_iff_concyclic_or_collinear hzb hza hzc hab.symm hbc]
          have hset : ({z, b, a, c} : Set ℂ) = {a, b, c, z} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hset]
          refine ⟨fun hz ↦ Or.inl ⟨⟨O, r, fun x hx ↦ ?_⟩, coplanar_complex _⟩, ?_⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl | rfl <;>
              exact Metric.mem_sphere.mp (by assumption)
          · rintro (hconc | hcol)
            · obtain ⟨center, radius, hdist⟩ := hconc.Cospherical
              have hc_eq : center = O := hO ▸ T.eq_circumcenter_of_dist_eq (r := radius)
                (by rw [htop]; trivial) fun i ↦ by fin_cases i <;> exact hdist _ (by simp [T])
              have hr_eq : radius = r := by rw [← hdist a (by simp), hc_eq, Metric.mem_sphere.mp ha]
              rw [Metric.mem_sphere, ← hc_eq, ← hr_eq]; exact hdist z (by simp)
            · exact absurd (hcol.subset (by intro x hx; simp at hx ⊢; tauto)) hncol

/-- A subset of `OnePoint ℂ` is a generalized circle iff it is a `PGL(2, ℂ)`-image of `ℝ ∪ {∞}`. -/
theorem isGeneralizedCircle_iff_exists_pgl2C_image_extendedRealLine (C : Set (OnePoint ℂ)) :
    IsGeneralizedCircle C ↔
      ∃ g : PGL(2, ℂ), C = (fun p ↦ g • p) '' extendedRealLine := by
  have hcoe : ∀ {p : OnePoint ℂ}, p ≠ OnePoint.infty → ∃ z : ℂ, p = (z : OnePoint ℂ) :=
    fun {p} hp ↦ by cases p with | infty => exact absurd rfl hp | coe z => exact ⟨z, rfl⟩
  have hcr_img : ∀ (g : PGL(2, ℂ)) (p₁ p₂ p₃ : OnePoint ℂ),
      g • ((0 : ℂ) : OnePoint ℂ) = p₁ → g • ((1 : ℂ) : OnePoint ℂ) = p₂ →
      g • (OnePoint.infty : OnePoint ℂ) = p₃ → ∀ p : OnePoint ℂ,
        p ∈ (fun q ↦ g • q) '' extendedRealLine ↔
          OnePoint.crossRatio p₁ p₂ p₃ p ∈ extendedRealLine := fun g p₁ p₂ p₃ h0 h1 hi p ↦ by
    rw [show OnePoint.crossRatio p₁ p₂ p₃ p = g⁻¹ • p by
      rw [← h0, ← h1, ← hi,
        ← OnePoint.crossRatio_smul g⁻¹]; simp [OnePoint.crossRatio_zero_one_infty]]
    exact ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq, fun hgp ↦ ⟨_, hgp, smul_inv_smul g p⟩⟩
  constructor
  · rintro (⟨c, r, hr, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · let a : ℂ := c + (r : ℂ); let b : ℂ := c - (r : ℂ); let d : ℂ := c + (r : ℂ) * Complex.I
      have hab : a ≠ b := fun h ↦ Complex.ofReal_ne_zero.mpr hr.ne'
        (by dsimp [a, b] at h; linear_combination h / 2)
      have had : a ≠ d := fun h ↦ by have := congrArg Complex.im h; simp [a, d, hr.ne'] at this
      have hbd : b ≠ d := fun h ↦ by have := congrArg Complex.im h; simp [b, d, hr.ne'] at this
      obtain ⟨g, ⟨hg0, hg1, hgi⟩, _⟩ := OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
        (mt OnePoint.coe_eq_coe.mp hab) (mt OnePoint.coe_eq_coe.mp had)
        (mt OnePoint.coe_eq_coe.mp hbd)
      exact ⟨g, Set.ext fun p ↦ (mem_sphere_iff_crossRatio hab had hbd (by simp [a, abs_of_pos hr])
        (by simp [b, abs_of_pos hr]) (by simp [d, abs_of_pos hr]) p).trans
        (hcr_img g _ _ _ hg0 hg1 hgi p).symm⟩
    · obtain ⟨g, ⟨hg0, hg1, hgi⟩, _⟩ := OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
        (mt OnePoint.coe_eq_coe.mp hab) (OnePoint.coe_ne_infty a) (OnePoint.coe_ne_infty b)
      exact ⟨g, Set.ext fun p ↦ (mem_line_iff_crossRatio hab p).trans
        (hcr_img g _ _ _ hg0 hg1 hgi p).symm⟩
  · rintro ⟨g, rfl⟩
    have hinj : Function.Injective (fun p : OnePoint ℂ ↦ g • p) := MulAction.injective g
    by_cases hinf : OnePoint.infty ∈ (fun p ↦ g • p) '' extendedRealLine
    · obtain ⟨q₃, hq₃, hgq₃⟩ := hinf
      have h01 : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by simp
      have hex2 : ∃ q₁ q₂ : OnePoint ℂ, q₁ ∈ extendedRealLine ∧ q₂ ∈ extendedRealLine ∧
          q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
        by_cases h0 : ((0 : ℂ) : OnePoint ℂ) = q₃
        · exact ⟨((1 : ℂ) : OnePoint ℂ), OnePoint.infty, by simp, by simp, OnePoint.coe_ne_infty _,
            h0 ▸ h01.symm, h0 ▸ (OnePoint.coe_ne_infty _).symm⟩
        · by_cases h1 : ((1 : ℂ) : OnePoint ℂ) = q₃
          · exact ⟨((0 : ℂ) : OnePoint ℂ), OnePoint.infty, by simp, by simp,
              OnePoint.coe_ne_infty _, h0, h1 ▸ (OnePoint.coe_ne_infty _).symm⟩
          · exact ⟨((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), by simp, by simp, h01, h0, h1⟩
      obtain ⟨q₁, q₂, hq₁, hq₂, hq12, hq13, hq23⟩ := hex2
      obtain ⟨a, ha⟩ := hcoe fun h ↦ hq13 (hinj (h.trans hgq₃.symm))
      obtain ⟨b, hb⟩ := hcoe fun h ↦ hq23 (hinj (h.trans hgq₃.symm))
      have hab : a ≠ b := fun h ↦ hq12 (hinj (by rw [ha, hb, h]))
      refine Or.inr ⟨a, b, hab, Set.ext fun p ↦ Iff.trans ?_ (mem_line_iff_crossRatio hab p).symm⟩
      rw [show OnePoint.crossRatio (a : OnePoint ℂ) b OnePoint.infty p =
            OnePoint.crossRatio q₁ q₂ q₃ (g⁻¹ • p) by
          rw [← ha, ← hb, ← hgq₃, ← OnePoint.crossRatio_smul g⁻¹]; simp,
        crossRatio_mem_extendedRealLine_iff hq₁ hq₂ hq₃ hq12 hq13 hq23]
      exact ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq, fun hgp ↦ ⟨_, hgp, smul_inv_smul g p⟩⟩
    · obtain ⟨a, ha⟩ := hcoe (p := g • ((0 : ℂ) : OnePoint ℂ))
        fun h ↦ hinf ⟨((0 : ℂ) : OnePoint ℂ), by simp, h⟩
      obtain ⟨b, hb⟩ := hcoe (p := g • ((1 : ℂ) : OnePoint ℂ))
        fun h ↦ hinf ⟨((1 : ℂ) : OnePoint ℂ), by simp, h⟩
      obtain ⟨c, hc⟩ := hcoe (p := g • (OnePoint.infty : OnePoint ℂ))
        fun h ↦ hinf ⟨OnePoint.infty, mem_extendedRealLine_infty, h⟩
      have hab : a ≠ b := fun h ↦ by
        have h01 : ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
          hinj (by dsimp; rw [ha, hb, h])
        simp at h01
      have hac : a ≠ c := fun h ↦ OnePoint.coe_ne_infty (0 : ℂ) (hinj (by dsimp; rw [ha, hc, h]))
      have hbc : b ≠ c := fun h ↦ OnePoint.coe_ne_infty (1 : ℂ) (hinj (by dsimp; rw [hb, hc, h]))
      have hncol : ¬ Collinear ℝ ({a, b, c} : Set ℂ) := fun hcol ↦
        hinf ((hcr_img g _ _ _ ha hb hc OnePoint.infty).mpr (by
          rw [OnePoint.crossRatio_coe_coe_coe_infty hab hac hbc, mem_extendedRealLine_coe]
          exact div_sub_im_eq_zero_of_collinear hab hcol))
      let T : Affine.Triangle ℝ ℂ := ⟨![a, b, c], affineIndependent_iff_not_collinear_set.mpr hncol⟩
      have haT : a ∈ Metric.sphere T.circumcenter T.circumradius :=
        Metric.mem_sphere.mpr (T.dist_circumcenter_eq_circumradius 0)
      have hbT : b ∈ Metric.sphere T.circumcenter T.circumradius :=
        Metric.mem_sphere.mpr (T.dist_circumcenter_eq_circumradius 1)
      have hcT : c ∈ Metric.sphere T.circumcenter T.circumradius :=
        Metric.mem_sphere.mpr (T.dist_circumcenter_eq_circumradius 2)
      have hrpos : 0 < T.circumradius := by
        by_contra hle
        have hr0 : T.circumradius = 0 :=
          le_antisymm (not_lt.mp hle) (by rw [← Metric.mem_sphere.mp haT]; exact dist_nonneg)
        rw [Metric.mem_sphere, hr0, dist_eq_zero] at haT hbT; exact hab (haT.trans hbT.symm)
      exact Or.inl ⟨T.circumcenter, T.circumradius, hrpos, Set.ext fun p ↦
        (hcr_img g _ _ _ ha hb hc p).trans
          (mem_sphere_iff_crossRatio hab hac hbc haT hbT hcT p).symm⟩

/-- Preservation of generalized circles under projective Möbius transformations `PGL(2, ℂ)`. -/
theorem IsGeneralizedCircle.pgl2C_image {C : Set (OnePoint ℂ)} (hC : IsGeneralizedCircle C)
    (g : PGL(2, ℂ)) : IsGeneralizedCircle ((fun p ↦ g • p) '' C) := by
  rw [isGeneralizedCircle_iff_exists_pgl2C_image_extendedRealLine] at hC ⊢
  obtain ⟨h, rfl⟩ := hC; exact ⟨g * h, by ext p; simp [mul_smul]⟩

end

end PaperLib.OnePoint

/-! ### Section 2: Complex Ptolemy Theorems -/

namespace PaperLib.Complex

public section

/-- Universal complex Ptolemy inequality for any four points in `ℂ`. -/
theorem ptolemy_complex_ineq (z₁ z₂ z₃ z₄ : ℂ) :
    dist z₁ z₃ * dist z₂ z₄ ≤ dist z₁ z₂ * dist z₃ z₄ + dist z₁ z₄ * dist z₂ z₃ := by
  simp only [dist_eq_norm, ← norm_mul]
  rw [show (z₁ - z₃) * (z₂ - z₄) = (z₁ - z₂) * (z₃ - z₄) + (z₁ - z₄) * (z₂ - z₃) by ring]
  exact norm_add_le _ _

private lemma norm_add_one_eq_norm_add_one_iff (w : ℂ) :
    ‖w + 1‖ = ‖w‖ + 1 ↔ w.im = 0 ∧ 0 ≤ w.re := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq, add_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    add_zero, one_pow, mul_one]
  refine ⟨fun h ↦ ?_, fun ⟨him, hre0⟩ ↦ ?_⟩
  · have hre : w.re = ‖w‖ := by linarith
    have him2 : w.im ^ 2 = 0 := by
      have hsq : w.re ^ 2 = ‖w‖ ^ 2 := by rw [hre]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq; nlinarith
    exact ⟨sq_eq_zero_iff.mp him2, hre ▸ norm_nonneg w⟩
  · have hnorm : ‖w‖ = w.re := (sq_eq_sq₀ (norm_nonneg w) hre0).mp (by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring)
    rw [hnorm]; ring

/-- Exact equivalence between complex Ptolemaic equality and the cross-ratio being real and
strictly greater than `1`. -/
theorem ptolemy_complex_eq_iff_crossRatio {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃) (h₃₄ : z₃ ≠ z₄) :
    dist z₁ z₂ * dist z₃ z₄ + dist z₁ z₄ * dist z₂ z₃ = dist z₁ z₃ * dist z₂ z₄ ↔
      (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 ∧
        1 < (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).re := by
  let lam : ℂ := ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))
  have h12 := sub_ne_zero.mpr h₁₂; have h14 := sub_ne_zero.mpr h₁₄
  have h23 := sub_ne_zero.mpr h₂₃; have h34 := sub_ne_zero.mpr h₃₄
  have hDne : ‖(z₁ - z₄) * (z₂ - z₃)‖ ≠ 0 := norm_ne_zero_iff.mpr (mul_ne_zero h14 h23)
  have hlam_sub : lam - 1 = ((z₁ - z₂) * (z₃ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) := by
    dsimp [lam]; field_simp; ring
  have hlam_ne1 : lam ≠ 1 := fun h ↦ div_ne_zero (mul_ne_zero h12 h34) (mul_ne_zero h14 h23)
    (by rw [← hlam_sub, sub_eq_zero.mpr h])
  have hpt : dist z₁ z₂ * dist z₃ z₄ + dist z₁ z₄ * dist z₂ z₃ = dist z₁ z₃ * dist z₂ z₄ ↔
      ‖(lam - 1) + 1‖ = ‖lam - 1‖ + 1 := by
    simp only [dist_eq_norm, ← norm_mul, sub_add_cancel]
    rw [show ‖lam‖ =
      ‖(z₁ - z₃) * (z₂ - z₄)‖ / ‖(z₁ - z₄) * (z₂ - z₃)‖ by dsimp [lam]; rw [norm_div],
      show ‖lam - 1‖ = ‖(z₁ - z₂) * (z₃ - z₄)‖ / ‖(z₁ - z₄) * (z₂ - z₃)‖ by
        rw [hlam_sub, norm_div], eq_comm]
    exact ⟨fun h ↦ by field_simp [hDne]; linarith, fun h ↦ by
      have h' := congrArg (· * ‖(z₁ - z₄) * (z₂ - z₃)‖) h; field_simp [hDne] at h'; linarith⟩
  rw [hpt, norm_add_one_eq_norm_add_one_iff]
  simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.sub_re, Complex.one_re, sub_nonneg]
  exact ⟨fun ⟨him, hle⟩ ↦ ⟨him, lt_of_le_of_ne hle fun hre1 ↦
    hlam_ne1 (Complex.ext hre1.symm him)⟩, fun ⟨him, hlt⟩ ↦ ⟨him, hlt.le⟩⟩

/-- Four distinct complex numbers have real cross-ratio iff one of the three cyclic pairings
satisfies Ptolemaic equality. -/
theorem complexCrossRatio_real_iff_exists_ptolemy_eq {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₁₄ : z₁ ≠ z₄)
    (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    PaperLib.OnePoint.complexCrossRatio (z₁ : OnePoint ℂ) z₂ z₃ z₄ ∈
        PaperLib.OnePoint.extendedRealLine ↔
      dist z₁ z₂ * dist z₃ z₄ + dist z₁ z₄ * dist z₂ z₃ = dist z₁ z₃ * dist z₂ z₄ ∨
      dist z₁ z₂ * dist z₄ z₃ + dist z₁ z₃ * dist z₂ z₄ = dist z₁ z₄ * dist z₂ z₃ ∨
      dist z₁ z₃ * dist z₂ z₄ + dist z₁ z₄ * dist z₃ z₂ = dist z₁ z₂ * dist z₃ z₄ := by
  let lam : ℂ := ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))
  rw [PaperLib.OnePoint.complexCrossRatio_coe h₁₄ h₂₃ h₂₄ h₃₄,
    PaperLib.OnePoint.mem_extendedRealLine_coe,
    ptolemy_complex_eq_iff_crossRatio h₁₂ h₁₄ h₂₃ h₃₄,
    ptolemy_complex_eq_iff_crossRatio h₁₂ h₁₃ h₂₄ h₃₄.symm,
    ptolemy_complex_eq_iff_crossRatio h₁₃ h₁₄ h₂₃.symm h₂₄]
  have h12 := sub_ne_zero.mpr h₁₂; have h13 := sub_ne_zero.mpr h₁₃; have h14 := sub_ne_zero.mpr h₁₄
  have h23 := sub_ne_zero.mpr h₂₃; have h24 := sub_ne_zero.mpr h₂₄; have h34 := sub_ne_zero.mpr h₃₄
  have hlam0 : lam ≠ 0 := div_ne_zero (mul_ne_zero h13 h24) (mul_ne_zero h14 h23)
  have hlam1 : lam ≠ 1 := fun h ↦ div_ne_zero (mul_ne_zero h12 h34) (mul_ne_zero h14 h23) (by
    rw [← show lam - 1 = ((z₁ - z₂) * (z₃ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) by
      dsimp [lam]; field_simp; ring, sub_eq_zero.mpr h])
  rw [show ((z₁ - z₄) * (z₂ - z₃)) / ((z₁ - z₃) * (z₂ - z₄)) = lam⁻¹ by dsimp [lam]; field_simp,
    show ((z₁ - z₂) * (z₃ - z₄)) / ((z₁ - z₄) * (z₃ - z₂)) = 1 - lam by
      dsimp [lam]; field_simp; ring]
  change lam.im = 0 ↔
    (lam.im = 0 ∧ 1 < lam.re) ∨ (lam⁻¹.im = 0 ∧ 1 < lam⁻¹.re) ∨
      ((1 - lam).im = 0 ∧ 1 < (1 - lam).re)
  refine ⟨fun him ↦ ?_, ?_⟩
  · have hre0 : lam.re ≠ 0 := fun h ↦ hlam0 (Complex.ext h him)
    have hre1 : lam.re ≠ 1 := fun h ↦ hlam1 (Complex.ext h him)
    rcases lt_trichotomy 1 lam.re with hgt | heq | hlt
    · exact Or.inl ⟨him, hgt⟩
    · exact absurd heq.symm hre1
    · rcases lt_trichotomy 0 lam.re with hpos | hzero | hneg
      · refine Or.inr (Or.inl ⟨by rw [Complex.inv_im, him]; simp, ?_⟩)
        rw [Complex.inv_re, Complex.normSq_apply, him,
          show lam.re / (lam.re * lam.re + 0 * 0) = lam.re⁻¹ by field_simp [hpos.ne']; ring]
        exact (one_lt_inv₀ hpos).mpr hlt
      · exact absurd hzero.symm hre0
      · exact Or.inr (Or.inr ⟨by simp [him], by rw [Complex.sub_re, Complex.one_re]; linarith⟩)
  · rintro (⟨him, _⟩ | ⟨hinv_im, _⟩ | ⟨hsub_im, _⟩)
    · exact him
    · rw [Complex.inv_im, neg_div, neg_eq_zero, div_eq_zero_iff] at hinv_im
      exact hinv_im.resolve_right (mt Complex.normSq_eq_zero.mp hlam0)
    · simpa using hsub_im

/-! ### Section 3: Unit-Disc Blaschke Automorphisms, Schwarz–Pick, and Finite Blaschke Products -/

/-- A rotated Blaschke automorphism `z ↦ e^{iθ} (z - a) / (1 - conj a * z)` of `𝔻`. -/
noncomputable def rotBlaschkeAut (θ : ℝ) (a : Complex.UnitDisc) :
    Complex.UnitDisc ≃ Complex.UnitDisc :=
  TauCeti.unitDiscStandardAutomorphismEquiv (Circle.exp θ) a

/-- Definitional equation for `rotBlaschkeAut`. -/
theorem rotBlaschkeAut_def (θ : ℝ) (a : Complex.UnitDisc) :
    rotBlaschkeAut θ a = TauCeti.unitDiscStandardAutomorphismEquiv (Circle.exp θ) a := by rfl

/-- Explicit complex formula for `rotBlaschkeAut`. -/
@[simp] theorem coe_rotBlaschkeAut_apply (θ : ℝ) (a z : Complex.UnitDisc) :
    (rotBlaschkeAut θ a z : ℂ) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (((z : ℂ) - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * (z : ℂ))) := by
  rw [rotBlaschkeAut_def, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Circle.coe_exp]

/-- Every rotated Blaschke factor belongs to `TauCeti.unitDiscAut`. -/
theorem rotBlaschkeAut_mem_unitDiscAut (θ : ℝ) (a : Complex.UnitDisc) :
    rotBlaschkeAut θ a ∈ TauCeti.unitDiscAut := by
  rw [rotBlaschkeAut_def]
  exact TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut (Circle.exp θ) a

/-- Classification of `TauCeti.unitDiscAut` as rotated Blaschke factors `rotBlaschkeAut θ a`. -/
theorem mem_unitDiscAut_iff_exists_rotBlaschkeAut {e : Equiv.Perm Complex.UnitDisc} :
    e ∈ TauCeti.unitDiscAut ↔ ∃ (θ : ℝ) (a : Complex.UnitDisc), e = rotBlaschkeAut θ a := by
  rw [TauCeti.mem_unitDiscAut_iff]
  exact ⟨by rintro ⟨u, a, rfl⟩; obtain ⟨θ, rfl⟩ := Circle.exp_surjective u; exact ⟨θ, a, rfl⟩,
    by rintro ⟨θ, a, rfl⟩; exact ⟨Circle.exp θ, a, rfl⟩⟩

/-- Schwarz–Pick derivative equality `(1 - ‖z‖ ^ 2) * ‖f' z‖ = 1 - ‖f z‖ ^ 2` for rotated
Blaschke factors on the open unit disc. -/
theorem schwarzPick_deriv_eq_rotBlaschke (θ : ℝ) (a z : Complex.UnitDisc) :
    let f : ℂ → ℂ := fun w ↦
      Complex.exp ((θ : ℂ) * Complex.I) * ((w - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * w))
    (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f (z : ℂ)‖ = 1 - ‖f (z : ℂ)‖ ^ 2 := by
  intro f; have hden := TauCeti.one_sub_conj_mul_ne_zero_unitDisc z a
  have hderiv := (TauCeti.hasDerivAt_unitDiscMoebiusFormula (a : ℂ) (z : ℂ) hden).const_mul
    (Complex.exp ((θ : ℂ) * Complex.I))
  rw [hderiv.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_pow,
    TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one (a.norm_lt_one.le),
    show ‖f (z : ℂ)‖ = ‖(z : ℂ) - (a : ℂ)‖ / ‖1 - starRingEnd ℂ (a : ℂ) * (z : ℂ)‖ by
      dsimp [f]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div], div_pow]
  have hid := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (z : ℂ) (a : ℂ)
  field_simp [norm_ne_zero_iff.mpr hden]; linarith

/-- Main Blaschke unit-disc automorphism theorem: `f(z) = e^{iθ} (z - a) / (1 - conj a * z)` is a
biholomorphic automorphism of `Complex.UnitDisc`, preserves the Poincaré pseudo-hyperbolic and
hyperbolic metrics, and satisfies Schwarz–Pick derivative equality. -/
theorem blaschkeFactor_unitDisc_automorphism (θ : ℝ) (a : Complex.UnitDisc) :
    let f : ℂ → ℂ := fun z ↦
      Complex.exp ((θ : ℂ) * Complex.I) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))
    rotBlaschkeAut θ a ∈ TauCeti.unitDiscAut ∧
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    Set.BijOn f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
    (∀ z w : Complex.UnitDisc,
      TauCeti.pseudoHyperbolicExpr (f z) (f w) = TauCeti.pseudoHyperbolicExpr (z : ℂ) (w : ℂ)) ∧
    (∀ z w : Complex.UnitDisc,
      TauCeti.hyperbolicDist (f z) (f w) = TauCeti.hyperbolicDist (z : ℂ) (w : ℂ)) ∧
    (∀ z : Complex.UnitDisc,
      (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f (z : ℂ)‖ = 1 - ‖f (z : ℂ)‖ ^ 2) := by
  intro f
  have hf_eq : ∀ z : Complex.UnitDisc, f (z : ℂ) = (rotBlaschkeAut θ a z : ℂ) :=
    fun z ↦ (coe_rotBlaschkeAut_apply θ a z).symm
  refine ⟨rotBlaschkeAut_mem_unitDiscAut θ a,
    by simpa [f, Circle.coe_exp] using
      TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula (Circle.exp θ) a,
    ⟨fun z hz ↦ by
      let zd := Complex.UnitDisc.mk z (by simpa [Metric.mem_ball] using hz)
      have hz_lt := (rotBlaschkeAut θ a zd).norm_lt_one
      change ‖(rotBlaschkeAut θ a zd : ℂ)‖ < 1 at hz_lt
      rw [← hf_eq zd, show (zd : ℂ) = z from rfl] at hz_lt
      simpa [Metric.mem_ball] using hz_lt,
     fun z₁ hz₁ z₂ hz₂ hfeq ↦ by
      let d₁ := Complex.UnitDisc.mk z₁ (by simpa [Metric.mem_ball] using hz₁)
      let d₂ := Complex.UnitDisc.mk z₂ (by simpa [Metric.mem_ball] using hz₂)
      have hcoe : (rotBlaschkeAut θ a d₁ : ℂ) = (rotBlaschkeAut θ a d₂ : ℂ) := by
        rw [← hf_eq d₁, ← hf_eq d₂]; exact hfeq
      exact congrArg Complex.UnitDisc.coe ((rotBlaschkeAut θ a).injective
        (Complex.UnitDisc.coe_inj.mp hcoe)),
     fun w hw ↦ by
      let wd := Complex.UnitDisc.mk w (by simpa [Metric.mem_ball] using hw)
      let zd := (rotBlaschkeAut θ a).symm wd
      exact ⟨(zd : ℂ), by simpa [Metric.mem_ball] using zd.norm_lt_one,
        by rw [hf_eq zd]; simp [zd, wd]⟩⟩,
    fun z w ↦ by rw [hf_eq z, hf_eq w, rotBlaschkeAut_def]
                 exact TauCeti.pseudoHyperbolicExpr_unitDiscStandardAutomorphismEquiv _ a z w,
    fun z w ↦ by rw [hf_eq z, hf_eq w, rotBlaschkeAut_def]
                 exact TauCeti.hyperbolicDist_unitDiscStandardAutomorphismEquiv _ a z w,
    schwarzPick_deriv_eq_rotBlaschke θ a⟩

/-- General Schwarz–Pick inequality for arbitrary holomorphic self-maps of the open unit disc. -/
theorem schwarzPick_inequality_of_holomorphic_selfMap {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    (∀ z w : Complex.UnitDisc,
      TauCeti.pseudoHyperbolicExpr (f z) (f w) ≤ TauCeti.pseudoHyperbolicExpr (z : ℂ) (w : ℂ)) ∧
    (∀ z w : Complex.UnitDisc,
      TauCeti.hyperbolicDist (f z) (f w) ≤ TauCeti.hyperbolicDist (z : ℂ) (w : ℂ)) ∧
    (∀ z : Complex.UnitDisc,
      (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv f (z : ℂ)‖ ≤ 1 - ‖f (z : ℂ)‖ ^ 2) := by
  refine ⟨TauCeti.pseudoHyperbolicExpr_map_le_unitDisc hf hmaps,
    TauCeti.hyperbolicDist_map_le_unitDisc hf hmaps, fun z ↦ ?_⟩
  have hle := TauCeti.norm_deriv_div_one_sub_norm_sq_le_unitDisc hf hmaps z
  have hz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one z.norm_lt_one
  have hfz_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (show ‖f (z : ℂ)‖ < 1 by
    simpa [Metric.mem_ball] using hmaps (by simpa [Metric.mem_ball] using z.norm_lt_one))
  rw [div_le_div_iff₀ hfz_pos hz_pos, one_mul] at hle; linarith

/-- Schwarz–Pick rigidity: equality in pseudo-hyperbolic distance at two distinct points forces a
holomorphic disc self-map to be a rotated Blaschke automorphism. -/
theorem schwarzPick_rigidity_exists_rotBlaschkeAut {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {z w : Complex.UnitDisc} (hne : z ≠ w)
    (heq : TauCeti.pseudoHyperbolicExpr (f z) (f w) =
      TauCeti.pseudoHyperbolicExpr (z : ℂ) (w : ℂ)) :
    ∃ (θ : ℝ) (a : Complex.UnitDisc),
      ∀ ξ : Complex.UnitDisc, f (ξ : ℂ) = (rotBlaschkeAut θ a ξ : ℂ) := by
  open TauCeti in
  obtain ⟨u, a, hua⟩ :=
    exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_pseudoHyperbolicExpr_map_eq
      hf hmaps (by simpa [Metric.mem_ball] using z.norm_lt_one)
      (by simpa [Metric.mem_ball] using w.norm_lt_one)
      (fun h ↦ hne (Complex.UnitDisc.coe_inj.mp h)) heq
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u; exact ⟨θ, a, hua⟩

/-- A single-zero canonical `Complex.blaschkeProduct` coincides on `Complex.UnitDisc` with
`rotBlaschkeAut`. -/
theorem blaschkeProduct_singleton_eq_rotBlaschkeAut (θ : ℝ) (a z : Complex.UnitDisc) :
    Complex.blaschkeProduct (Circle.exp θ) {(a : ℂ)} (z : ℂ) = (rotBlaschkeAut θ a z : ℂ) := by
  rw [rotBlaschkeAut_def, Complex.coe_unitDiscStandardAutomorphismEquiv_eq_blaschkeProduct]

/-- Canonical finite Blaschke products `Complex.blaschkeProduct u A` with unit-disc zeros are
holomorphic on `𝔻`, preserve `∂𝔻 → ∂𝔻`, map `𝔻 → 𝔻` whenever `A ≠ 0`, and satisfy Schwarz–Pick
contraction on `𝔻`. -/
theorem blaschkeProduct_mapsTo_disc_and_circle_schwarzPick (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    DifferentiableOn ℂ (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1) ∧
    Set.MapsTo (Complex.blaschkeProduct u A) (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) ∧
    (A ≠ 0 →
      Set.MapsTo (Complex.blaschkeProduct u A) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z w : Complex.UnitDisc,
        TauCeti.pseudoHyperbolicExpr (Complex.blaschkeProduct u A z)
            (Complex.blaschkeProduct u A w) ≤
          TauCeti.pseudoHyperbolicExpr (z : ℂ) (w : ℂ)) ∧
      (∀ z : Complex.UnitDisc,
        (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv (Complex.blaschkeProduct u A) (z : ℂ)‖ ≤
          1 - ‖Complex.blaschkeProduct u A (z : ℂ)‖ ^ 2)) := by
  have hdiff := Complex.differentiableOn_blaschkeProduct_ball u hA
  refine ⟨hdiff, Complex.mapsTo_blaschkeProduct_sphere u hA, fun hne ↦ ?_⟩
  have hmaps := Complex.mapsTo_blaschkeProduct_ball u hA hne
  have hsp := schwarzPick_inequality_of_holomorphic_selfMap hdiff hmaps
  exact ⟨hmaps, hsp.1, hsp.2.2⟩

end

end PaperLib.Complex

/-! ### Section 4: Cayley Equivalence `SU(1, 1) ≅ SL(2, ℝ)` and Upper-Half-Plane Geometry -/

namespace PaperLib.Matrix.SU11

public section

private noncomputable def toSL2R (g : SU11) : SL(2, ℝ) :=
  ⟨!![(alpha g).re + (beta g).re, (alpha g).im - (beta g).im;
      -((alpha g).im + (beta g).im), (alpha g).re - (beta g).re], by
    have hns := normSq_alpha_sub_normSq_beta g
    simp only [Complex.normSq_apply] at hns
    rw [Matrix.det_fin_two]; simp; linarith⟩

/-- Explicit multiplicative group isomorphism `PaperLib.Matrix.SU11 ≃* SL(2, ℝ)` via Cayley
conjugation. -/
noncomputable def equivSL2R : SU11 ≃* SL(2, ℝ) where
  toFun := toSL2R
  invFun M :=
    let α : ℂ := ⟨(M 0 0 + M 1 1) / 2, (M 0 1 - M 1 0) / 2⟩
    let β : ℂ := ⟨(M 0 0 - M 1 1) / 2, -(M 0 1 + M 1 0) / 2⟩
    mk α β (by
      have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
        Matrix.det_fin_two (M : Matrix _ _ ℝ) ▸ M.prop
      simp only [Complex.normSq_apply, α, β]; linarith)
  left_inv g := by
    apply SU11.ext
    · rw [alpha_mk]; apply Complex.ext <;> simp [toSL2R]; ring
    · rw [beta_mk]; apply Complex.ext <;> simp [toSL2R]; ring
  right_inv M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toSL2R, alpha_mk, beta_mk] <;> ring
  map_mul' g h := by
    ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [toSL2R, alpha_mul, beta_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Entry `(0, 0)` of `PaperLib.Matrix.SU11.equivSL2R g`. -/
@[simp] theorem equivSL2R_apply_zero_zero (g : SU11) :
    (equivSL2R g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (alpha g).re + (beta g).re := by rfl

/-- Entry `(0, 1)` of `PaperLib.Matrix.SU11.equivSL2R g`. -/
@[simp] theorem equivSL2R_apply_zero_one (g : SU11) :
    (equivSL2R g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (alpha g).im - (beta g).im := by rfl

/-- Entry `(1, 0)` of `PaperLib.Matrix.SU11.equivSL2R g`. -/
@[simp] theorem equivSL2R_apply_one_zero (g : SU11) :
    (equivSL2R g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -((alpha g).im + (beta g).im) := by rfl

/-- Entry `(1, 1)` of `PaperLib.Matrix.SU11.equivSL2R g`. -/
@[simp] theorem equivSL2R_apply_one_one (g : SU11) :
    (equivSL2R g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (alpha g).re - (beta g).re := by rfl

/-- Coordinate `alpha` of `PaperLib.Matrix.SU11.equivSL2R.symm M`. -/
@[simp] theorem alpha_equivSL2R_symm (M : SL(2, ℝ)) :
    alpha (equivSL2R.symm M) = ⟨(M 0 0 + M 1 1) / 2, (M 0 1 - M 1 0) / 2⟩ :=
  alpha_mk _ _ _

/-- Coordinate `beta` of `PaperLib.Matrix.SU11.equivSL2R.symm M`. -/
@[simp] theorem beta_equivSL2R_symm (M : SL(2, ℝ)) :
    beta (equivSL2R.symm M) = ⟨(M 0 0 - M 1 1) / 2, -(M 0 1 + M 1 0) / 2⟩ :=
  beta_mk _ _ _

private noncomputable def circlePhase (g : SU11) : Circle :=
  ⟨alpha g / starRingEnd ℂ (alpha g), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (alpha_ne_zero g))])⟩

private noncomputable def discCenter (g : SU11) : Complex.UnitDisc :=
  Complex.UnitDisc.mk (-(beta g) / alpha g) (by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr (alpha_ne_zero g))]
    exact norm_beta_lt_norm_alpha g)

private lemma moebius_eq_standard (g : SU11) (w : Complex.UnitDisc) :
    (TauCeti.unitDiscStandardAutomorphismEquiv (circlePhase g) (discCenter g) w : ℂ) =
      moebius g (w : ℂ) := by
  have hg0 := alpha_ne_zero g
  have hden := denom_ne_zero g (by simpa [Metric.mem_ball] using w.norm_lt_one)
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, moebius_def]
  simp only [circlePhase, discCenter, Complex.UnitDisc.coe_mk, map_div₀, map_neg,
    Complex.star_def] at hden ⊢
  field_simp [hg0, (map_ne_zero _).mpr hg0, hden]; ring

/-- The canonical group homomorphism `PaperLib.Matrix.SU11 →* TauCeti.unitDiscAut` realizing
`SU(1, 1)` as fractional-linear biholomorphic automorphisms of `Complex.UnitDisc`, matching
`PaperLib.Matrix.SU11.moebius`. -/
noncomputable def toUnitDiscAut : SU11 →* TauCeti.unitDiscAut where
  toFun g := ⟨TauCeti.unitDiscStandardAutomorphismEquiv (circlePhase g) (discCenter g),
    TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut _ _⟩
  map_one' := Subtype.ext <| Equiv.ext fun z ↦ Complex.UnitDisc.coe_inj.mp (by
    change (TauCeti.unitDiscStandardAutomorphismEquiv _ _ z : ℂ) = (z : ℂ)
    rw [moebius_eq_standard, moebius_one])
  map_mul' g h := Subtype.ext <| Equiv.ext fun z ↦ Complex.UnitDisc.coe_inj.mp (by
    change (TauCeti.unitDiscStandardAutomorphismEquiv _ _ z : ℂ) =
      (TauCeti.unitDiscStandardAutomorphismEquiv _ _
        (TauCeti.unitDiscStandardAutomorphismEquiv _ _ z) : ℂ)
    rw [moebius_eq_standard (g * h) z, moebius_eq_standard g _, moebius_eq_standard h z,
      moebius_mul g h (by simpa [Metric.mem_ball] using z.norm_lt_one)])

/-- Explicit fractional-linear formula for `PaperLib.Matrix.SU11.toUnitDiscAut`, agreeing with
`PaperLib.Matrix.SU11.moebius`. -/
@[simp] theorem coe_toUnitDiscAut_apply (g : SU11) (w : Complex.UnitDisc) :
    ((toUnitDiscAut g : Equiv.Perm Complex.UnitDisc) w : ℂ) = moebius g (w : ℂ) :=
  moebius_eq_standard g w

/-- Surjectivity of `PaperLib.Matrix.SU11.toUnitDiscAut : PaperLib.Matrix.SU11 →*
TauCeti.unitDiscAut`. -/
theorem toUnitDiscAut_surjective : Function.Surjective toUnitDiscAut := by
  intro ⟨e, he⟩
  obtain ⟨θ, a, rfl⟩ := PaperLib.Complex.mem_unitDiscAut_iff_exists_rotBlaschkeAut.mp he
  have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one a.norm_lt_one
  let s : ℝ := Real.sqrt (1 - ‖(a : ℂ)‖ ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let ζ : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hζ_sq : ζ / starRingEnd ℂ ζ = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hc : starRingEnd ℂ ζ = Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ]; rw [← Complex.exp_conj]; simp [map_mul, map_div₀, map_ofNat]
    rw [hc, ← Complex.exp_sub]; congr 1; push_cast; ring
  let α : ℂ := ζ / (s : ℂ); let β : ℂ := -(ζ * (a : ℂ)) / (s : ℂ)
  have hns : Complex.normSq α - Complex.normSq β = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      show ‖α‖ ^ 2 = 1 / s ^ 2 by simp [α, hζ_norm, abs_of_pos hs_pos],
      show ‖β‖ ^ 2 = ‖(a : ℂ)‖ ^ 2 / s ^ 2 by simp [β, hζ_norm, abs_of_pos hs_pos, div_pow],
      ← sub_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
  refine ⟨mk α β hns, Subtype.ext (Equiv.ext fun z ↦ Complex.UnitDisc.coe_inj.mp ?_)⟩
  rw [coe_toUnitDiscAut_apply, moebius_def, alpha_mk, beta_mk,
    PaperLib.Complex.coe_rotBlaschkeAut_apply]
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hζne : ζ ≠ 0 := Complex.exp_ne_zero _
  rw [← hζ_sq]; dsimp [α, β]
  simp only [map_div₀, map_neg, map_mul, Complex.conj_ofReal]
  field_simp [hsne, hζne, (map_ne_zero _).mpr hζne,
    TauCeti.one_sub_conj_mul_ne_zero_unitDisc z a]; ring

end

end PaperLib.Matrix.SU11

namespace PaperLib.UpperHalfPlane

public section

/-- The Cayley equivalence `Complex.UnitDisc ≃ ℍ`, `w ↦ i (1 + w) / (1 - w)` with inverse
`z ↦ (z - i) / (z + i)`, bridging `TauCeti.Analysis.Complex.UpperHalfPlane.Cayley`. -/
noncomputable def cayleyUnitDiscEquiv : Complex.UnitDisc ≃ ℍ where
  toFun w := UpperHalfPlane.mk (Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)))
    (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
      (by simpa [Metric.mem_ball] using w.norm_lt_one))
  invFun z := Complex.UnitDisc.mk (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) (by
    simpa [Metric.mem_ball] using TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo z.im_pos)
  left_inv w := Complex.UnitDisc.coe_inj.mp (by
    simp only [Complex.UnitDisc.coe_mk]
    have h1w : (1 : ℂ) - (w : ℂ) ≠ 0 := fun h ↦ by
      have := w.norm_lt_one; rw [(sub_eq_zero.mp h).symm, norm_one] at this; exact lt_irrefl _ this
    have hden := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt
      (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
        (by simpa [Metric.mem_ball] using w.norm_lt_one)))
    field_simp [h1w, hden]; ring)
  right_inv z := UpperHalfPlane.coe_inj.mp (TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le))

/-- Formula for `PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv`. -/
@[simp] theorem coe_cayleyUnitDiscEquiv_apply (w : Complex.UnitDisc) :
    (cayleyUnitDiscEquiv w : ℂ) = Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ)) := by rfl

/-- Formula for `PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv.symm`. -/
@[simp] theorem coe_cayleyUnitDiscEquiv_symm_apply (z : ℍ) :
    (cayleyUnitDiscEquiv.symm z : ℂ) = ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) := by rfl

private lemma cayley_su11_algebra (a₁ a₂ b₁ b₂ : ℝ) (w : ℂ) (h1w : 1 - w ≠ 0)
    (hden1 : ((b₁ : ℂ) - b₂ * Complex.I) * w + ((a₁ : ℂ) - a₂ * Complex.I) ≠ 0)
    (hden2 : 1 - (((a₁ : ℂ) + a₂ * Complex.I) * w + ((b₁ : ℂ) + b₂ * Complex.I)) /
        (((b₁ : ℂ) - b₂ * Complex.I) * w + ((a₁ : ℂ) - a₂ * Complex.I)) ≠ 0)
    (hden3 : ((-(a₂ + b₂) : ℝ) : ℂ) * (Complex.I * (1 + w) / (1 - w)) +
        ((a₁ - b₁ : ℝ) : ℂ) ≠ 0) :
    Complex.I * (1 + (((a₁ : ℂ) + a₂ * Complex.I) * w + ((b₁ : ℂ) + b₂ * Complex.I)) /
          (((b₁ : ℂ) - b₂ * Complex.I) * w + ((a₁ : ℂ) - a₂ * Complex.I))) /
        (1 - (((a₁ : ℂ) + a₂ * Complex.I) * w + ((b₁ : ℂ) + b₂ * Complex.I)) /
          (((b₁ : ℂ) - b₂ * Complex.I) * w + ((a₁ : ℂ) - a₂ * Complex.I))) =
      (((a₁ + b₁ : ℝ) : ℂ) * (Complex.I * (1 + w) / (1 - w)) + ((a₂ - b₂ : ℝ) : ℂ)) /
        (((-(a₂ + b₂) : ℝ) : ℂ) * (Complex.I * (1 + w) / (1 - w)) + ((a₁ - b₁ : ℝ) : ℂ)) := by
  set N : ℂ := ((a₁ : ℂ) + a₂ * Complex.I) * w + ((b₁ : ℂ) + b₂ * Complex.I)
  set D : ℂ := ((b₁ : ℂ) - b₂ * Complex.I) * w + ((a₁ : ℂ) - a₂ * Complex.I)
  have hDN : D - N ≠ 0 := fun h ↦ hden2 (by
    rw [sub_eq_zero, eq_div_iff hden1, one_mul]; exact sub_eq_zero.mp h)
  have hL : Complex.I * (1 + N / D) / (1 - N / D) = Complex.I * (D + N) / (D - N) := by
    rw [one_add_div hden1, one_sub_div hden1]; field_simp [hden1, hDN]
  set p : ℂ := ((a₁ + b₁ : ℝ) : ℂ); set q : ℂ := ((a₂ - b₂ : ℝ) : ℂ)
  set r : ℂ := ((-(a₂ + b₂) : ℝ) : ℂ); set s : ℂ := ((a₁ - b₁ : ℝ) : ℂ)
  have hRden : r * (Complex.I * (1 + w)) + s * (1 - w) ≠ 0 := fun h ↦ hden3 (by
    have := congrArg (· / (1 - w)) h
    rwa [add_div, mul_div_assoc, mul_div_cancel_right₀ _ h1w, zero_div] at this)
  have hR : (p * (Complex.I * (1 + w) / (1 - w)) + q) /
      (r * (Complex.I * (1 + w) / (1 - w)) + s) =
      (p * (Complex.I * (1 + w)) + q * (1 - w)) / (r * (Complex.I * (1 + w)) + s * (1 - w)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_add' _ _ _ h1w, div_add' _ _ _ h1w]
    field_simp [h1w, hRden]
  rw [hL, hR, div_eq_div_iff hDN hRden]; dsimp only [N, D, p, q, r, s]; push_cast; ring_nf
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [Complex.I_sq, hI3]; ring

/-- Cayley equivariance: `PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv` intertwines the
`PaperLib.Matrix.SU11` action on `Complex.UnitDisc` with the `SL(2, ℝ)` Möbius action on `ℍ` via
`PaperLib.Matrix.SU11.equivSL2R`. -/
theorem cayley_su11_equivariant (g : PaperLib.Matrix.SU11) (w : Complex.UnitDisc) :
    cayleyUnitDiscEquiv
        ((PaperLib.Matrix.SU11.toUnitDiscAut g : Equiv.Perm Complex.UnitDisc) w) =
      PaperLib.Matrix.SU11.equivSL2R g • cayleyUnitDiscEquiv w := by
  apply UpperHalfPlane.coe_inj.mp
  rw [coe_cayleyUnitDiscEquiv_apply, PaperLib.Matrix.SU11.coe_toUnitDiscAut_apply,
    PaperLib.Matrix.SU11.moebius_def, UpperHalfPlane.coe_specialLinearGroup_apply,
    coe_cayleyUnitDiscEquiv_apply]
  have h1w : (1 : ℂ) - (w : ℂ) ≠ 0 := fun h ↦ by
    have := w.norm_lt_one; rw [(sub_eq_zero.mp h).symm, norm_one] at this; exact lt_irrefl _ this
  have hden1 : starRingEnd ℂ (PaperLib.Matrix.SU11.beta g) * (w : ℂ) +
      starRingEnd ℂ (PaperLib.Matrix.SU11.alpha g) ≠ 0 := by
    simpa [Complex.star_def] using
      PaperLib.Matrix.SU11.denom_ne_zero g (by simpa [Metric.mem_ball] using w.norm_lt_one)
  have hden2 : 1 - (PaperLib.Matrix.SU11.alpha g * (w : ℂ) + PaperLib.Matrix.SU11.beta g) /
      (starRingEnd ℂ (PaperLib.Matrix.SU11.beta g) * (w : ℂ) +
        starRingEnd ℂ (PaperLib.Matrix.SU11.alpha g)) ≠ 0 := fun h ↦ by
    have hnorm :=
      ((PaperLib.Matrix.SU11.toUnitDiscAut g : Equiv.Perm Complex.UnitDisc) w).norm_lt_one
    rw [PaperLib.Matrix.SU11.coe_toUnitDiscAut_apply, PaperLib.Matrix.SU11.moebius_def,
      Complex.star_def, (sub_eq_zero.mp h).symm, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hden3 : (((-((PaperLib.Matrix.SU11.alpha g).im + (PaperLib.Matrix.SU11.beta g).im) : ℝ) :
      ℂ) * (Complex.I * (1 + (w : ℂ)) / (1 - (w : ℂ))) +
      (((PaperLib.Matrix.SU11.alpha g).re - (PaperLib.Matrix.SU11.beta g).re : ℝ) : ℂ)) ≠ 0 := by
    simpa [UpperHalfPlane.denom, PaperLib.Matrix.SU11.equivSL2R_apply_one_zero,
      PaperLib.Matrix.SU11.equivSL2R_apply_one_one] using
      UpperHalfPlane.denom_ne_zero (PaperLib.Matrix.SU11.equivSL2R g : GL (Fin 2) ℝ)
        (cayleyUnitDiscEquiv w)
  simp only [Algebra.algebraMap_self, RingHom.id_apply,
    PaperLib.Matrix.SU11.equivSL2R_apply_zero_zero, PaperLib.Matrix.SU11.equivSL2R_apply_zero_one,
    PaperLib.Matrix.SU11.equivSL2R_apply_one_zero, PaperLib.Matrix.SU11.equivSL2R_apply_one_one,
    Complex.star_def]
  generalize ha₁ : (PaperLib.Matrix.SU11.alpha g).re = a₁
  generalize ha₂ : (PaperLib.Matrix.SU11.alpha g).im = a₂
  generalize hb₁ : (PaperLib.Matrix.SU11.beta g).re = b₁
  generalize hb₂ : (PaperLib.Matrix.SU11.beta g).im = b₂
  have hα : PaperLib.Matrix.SU11.alpha g = (a₁ : ℂ) + a₂ * Complex.I := by
    rw [← ha₁, ← ha₂]; exact (Complex.re_add_im _).symm
  have hβ : PaperLib.Matrix.SU11.beta g = (b₁ : ℂ) + b₂ * Complex.I := by
    rw [← hb₁, ← hb₂]; exact (Complex.re_add_im _).symm
  have hαc : starRingEnd ℂ (PaperLib.Matrix.SU11.alpha g) = (a₁ : ℂ) - a₂ * Complex.I :=
    Complex.ext (by simp [ha₁]) (by simp [ha₂])
  have hβc : starRingEnd ℂ (PaperLib.Matrix.SU11.beta g) = (b₁ : ℂ) - b₂ * Complex.I :=
    Complex.ext (by simp [hb₁]) (by simp [hb₂])
  rw [ha₁, ha₂, hb₁, hb₂] at hden3; rw [hαc, hβc] at hden1 hden2 ⊢; rw [hα, hβ] at hden2 ⊢
  exact cayley_su11_algebra a₁ a₂ b₁ b₂ (w : ℂ) h1w hden1 hden2 hden3

/-- The pseudo-hyperbolic distance on `ℍ`: `ρ_ℍ(z, w) = ‖z - w‖ / ‖z - conj w‖`. -/
noncomputable def pseudoHyperbolicDist (z w : ℍ) : ℝ :=
  ‖(z : ℂ) - (w : ℂ)‖ / ‖(z : ℂ) - starRingEnd ℂ (w : ℂ)‖

/-- Definitional equation for `PaperLib.UpperHalfPlane.pseudoHyperbolicDist`. -/
theorem pseudoHyperbolicDist_def (z w : ℍ) :
    pseudoHyperbolicDist z w = ‖(z : ℂ) - (w : ℂ)‖ / ‖(z : ℂ) - starRingEnd ℂ (w : ℂ)‖ := by rfl

/-- Bridge to Mathlib's `dist : ℍ → ℍ → ℝ`: `Real.tanh (dist z w / 2) = pseudoHyperbolicDist z w`.
-/
theorem tanh_half_dist_eq_pseudoHyperbolicDist (z w : ℍ) :
    Real.tanh (dist z w / 2) = pseudoHyperbolicDist z w := by
  rw [UpperHalfPlane.tanh_half_dist, pseudoHyperbolicDist_def, dist_eq_norm, dist_eq_norm]

/-- Half of the Poincaré hyperbolic distance on `ℍ`, equal to
`Real.artanh (pseudoHyperbolicDist z w)`. -/
noncomputable def halfHyperbolicDist (z w : ℍ) : ℝ :=
  Real.artanh (pseudoHyperbolicDist z w)

/-- Definitional equation for `PaperLib.UpperHalfPlane.halfHyperbolicDist`. -/
theorem halfHyperbolicDist_def (z w : ℍ) :
    halfHyperbolicDist z w = Real.artanh (pseudoHyperbolicDist z w) := by rfl

/-- Exact factor-of-2 relation between `halfHyperbolicDist` and Mathlib's `dist : ℍ → ℍ → ℝ`. -/
theorem two_mul_halfHyperbolicDist_eq_dist (z w : ℍ) :
    2 * halfHyperbolicDist z w = dist z w := by
  rw [halfHyperbolicDist_def, ← tanh_half_dist_eq_pseudoHyperbolicDist, Real.artanh_tanh]; ring

/-- The Cayley transform preserves the pseudo-hyperbolic distance between `ℍ` and `𝔻`. -/
theorem pseudoHyperbolicDist_eq_cayley (z w : ℍ) :
    pseudoHyperbolicDist z w =
      TauCeti.pseudoHyperbolicExpr
        (cayleyUnitDiscEquiv.symm z : ℂ) (cayleyUnitDiscEquiv.symm w : ℂ) := by
  rw [pseudoHyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    coe_cayleyUnitDiscEquiv_symm_apply, coe_cayleyUnitDiscEquiv_symm_apply]
  have hzI := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hwI := TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le
  have hwc_eq : starRingEnd ℂ (w : ℂ) - Complex.I = starRingEnd ℂ ((w : ℂ) + Complex.I) := by
    simp [sub_eq_add_neg]
  have hwcI : starRingEnd ℂ (w : ℂ) - Complex.I ≠ 0 := hwc_eq ▸ (map_ne_zero _).mpr hwI
  have hden : 1 - starRingEnd ℂ (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) *
      (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) = -2 * Complex.I *
        ((z : ℂ) - starRingEnd ℂ (w : ℂ)) /
        (((z : ℂ) + Complex.I) * (starRingEnd ℂ (w : ℂ) - Complex.I)) := by
    rw [map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add,
      show starRingEnd ℂ (w : ℂ) + -Complex.I = starRingEnd ℂ (w : ℂ) - Complex.I from rfl]
    field_simp [hzI, hwcI]; ring
  rw [TauCeti.sub_I_div_add_I_sub_sub_I_div_add_I hzI hwI, hden, norm_div, norm_div, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hwc_eq, Complex.norm_conj, norm_neg,
    Complex.norm_I]
  have hzwc : ‖(z : ℂ) - starRingEnd ℂ (w : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, UpperHalfPlane.coe_im] at him
    linarith [z.im_pos, w.im_pos]
  field_simp [norm_ne_zero_iff.mpr hzI, norm_ne_zero_iff.mpr hwI, hzwc]

/-- Exact Cayley isometry between Mathlib's `dist : ℍ → ℍ → ℝ` (curvature `-1`) and twice
`TauCeti.hyperbolicDist` on `𝔻` (`artanh ρ`). -/
theorem dist_eq_two_mul_cayley_hyperbolicDist (z w : ℍ) :
    dist z w = 2 * TauCeti.hyperbolicDist
      (cayleyUnitDiscEquiv.symm z : ℂ) (cayleyUnitDiscEquiv.symm w : ℂ) := by
  rw [← two_mul_halfHyperbolicDist_eq_dist, halfHyperbolicDist_def, pseudoHyperbolicDist_eq_cayley,
    TauCeti.hyperbolicDist_def]

/-- `SL(2, ℝ)`-invariance of the upper-half-plane pseudo-hyperbolic distance. -/
theorem pseudoHyperbolicDist_sl2R_smul (M : SL(2, ℝ)) (z w : ℍ) :
    pseudoHyperbolicDist (M • z) (M • w) = pseudoHyperbolicDist z w := by
  let g := PaperLib.Matrix.SU11.equivSL2R.symm M
  have hact : ∀ p : ℍ, cayleyUnitDiscEquiv.symm (M • p) =
      (PaperLib.Matrix.SU11.toUnitDiscAut g : Equiv.Perm Complex.UnitDisc)
        (cayleyUnitDiscEquiv.symm p) :=
    fun p ↦ cayleyUnitDiscEquiv.injective (by
      rw [cayleyUnitDiscEquiv.apply_symm_apply, cayley_su11_equivariant,
        PaperLib.Matrix.SU11.equivSL2R.apply_symm_apply, cayleyUnitDiscEquiv.apply_symm_apply])
  rw [pseudoHyperbolicDist_eq_cayley, pseudoHyperbolicDist_eq_cayley, hact z, hact w]
  obtain ⟨θ, a, ha⟩ :=
    PaperLib.Complex.mem_unitDiscAut_iff_exists_rotBlaschkeAut.mp
      (PaperLib.Matrix.SU11.toUnitDiscAut g).2
  rw [ha, PaperLib.Complex.rotBlaschkeAut_def]
  exact TauCeti.pseudoHyperbolicExpr_unitDiscStandardAutomorphismEquiv (Circle.exp θ) a _ _

/-- `SL(2, ℝ)`-invariance of Mathlib's upper-half-plane hyperbolic distance `dist : ℍ → ℍ → ℝ`. -/
theorem dist_sl2R_smul (M : SL(2, ℝ)) (z w : ℍ) :
    dist (M • z) (M • w) = dist z w :=
  dist_smul M z w

end

end PaperLib.UpperHalfPlane

/-! ### Section 5: Coordinate Hyperbolic Distance Formula and Non-Degenerate Witnesses -/

namespace PaperLib.Complex

public section

/-- Coordinate `arcosh` formula for the curvature `-1` upper-half-plane hyperbolic distance
calibrated against twice `TauCeti.hyperbolicDist` under
`PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv`. -/
theorem arcosh_uhp_eq_two_mul_cayley (z w : ℍ) :
    Real.arcosh (1 + ‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (2 * z.im * w.im)) = 2 * TauCeti.hyperbolicDist
      (PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv.symm z : ℂ)
      (PaperLib.UpperHalfPlane.cayleyUnitDiscEquiv.symm w : ℂ) := by
  rw [← Complex.dist_eq, ← UpperHalfPlane.cosh_dist, Real.arcosh_cosh dist_nonneg]
  exact PaperLib.UpperHalfPlane.dist_eq_two_mul_cayley_hyperbolicDist z w

/-- Witness 1: `(1, -1, i, -i)` on the unit circle is concyclic, non-collinear, has real harmonic
cross-ratio `-1`, and satisfies Ptolemaic equality on `(1, i, -1, -i)`. -/
private theorem witness_unitCircle_harmonic_concyclic :
    PaperLib.OnePoint.complexCrossRatio ((1 : ℂ) : OnePoint ℂ) ((-1 : ℂ) : OnePoint ℂ)
        (Complex.I : OnePoint ℂ) ((-Complex.I : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) ∧
    EuclideanGeometry.Concyclic ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ) ∧
    ¬ Collinear ℝ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ) ∧
    dist (1 : ℂ) Complex.I * dist (-1 : ℂ) (-Complex.I) +
        dist (1 : ℂ) (-Complex.I) * dist Complex.I (-1 : ℂ) =
      dist (1 : ℂ) (-1 : ℂ) * dist Complex.I (-Complex.I) := by
  have h1I : (1 : ℂ) ≠ Complex.I := by intro h; simpa using congrArg Complex.re h
  have h1mI : (1 : ℂ) ≠ -Complex.I := by intro h; simpa using congrArg Complex.re h
  have hm1I : (-1 : ℂ) ≠ Complex.I := by intro h; simpa using congrArg Complex.re h
  have hm1mI : (-1 : ℂ) ≠ -Complex.I := by intro h; simpa using congrArg Complex.re h
  have hImI : (Complex.I : ℂ) ≠ -Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this; norm_num at this
  refine ⟨by rw [PaperLib.OnePoint.complexCrossRatio_coe h1mI hm1I hm1mI hImI]; congr 1
             field_simp [sub_ne_zero.mpr h1mI, sub_ne_zero.mpr hm1I]; ring_nf; simp [Complex.I_sq],
    ⟨⟨0, 1, fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp⟩,
      coplanar_iff_finrank_le_two.mpr
        ((Submodule.finrank_le _).trans (le_of_eq Complex.finrank_real_complex))⟩,
    fun hcol ↦ by
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol; obtain ⟨p₀, v, hv⟩ := hcol
      obtain ⟨r₁, hr₁⟩ := hv 1 (by simp); obtain ⟨r₂, hr₂⟩ := hv (-1) (by simp)
      obtain ⟨r₃, hr₃⟩ := hv Complex.I (by simp)
      simp only [vadd_eq_add, Complex.real_smul] at hr₁ hr₂ hr₃
      have hv_re : (r₁ - r₂) * v.re = 2 := by
        have h1 := congrArg Complex.re hr₁; have h2 := congrArg Complex.re hr₂
        simp at h1 h2; linarith
      have hv_im : (r₁ - r₂) * v.im = 0 := by
        have h1 := congrArg Complex.im hr₁; have h2 := congrArg Complex.im hr₂
        simp at h1 h2; linarith
      have hr12 : r₁ - r₂ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hv_re; norm_num at hv_re
      have hvim0 : v.im = 0 := (mul_eq_zero.mp hv_im).resolve_left hr12
      have h1 := congrArg Complex.im hr₁; have h3 := congrArg Complex.im hr₃
      simp [hvim0] at h1 h3; linarith,
    by rw [ptolemy_complex_eq_iff_crossRatio h1I h1mI hm1I.symm hm1mI,
        show ((1 - (-1 : ℂ)) * (Complex.I - -Complex.I)) /
            ((1 - -Complex.I) * (Complex.I - (-1 : ℂ))) = (2 : ℂ) by
          field_simp [sub_ne_zero.mpr h1mI,
            sub_ne_zero.mpr hm1I.symm]; ring_nf; simp [Complex.I_sq]]; norm_num⟩

/-- Witness 2: `(0, 1, i, 2 + i)` has non-real cross-ratio `2/5 - (1/5) i` and is neither
concyclic nor collinear. -/
private theorem witness_nonConcyclic_nonReal_crossRatio :
    PaperLib.OnePoint.complexCrossRatio ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
        (Complex.I : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) =
        (((2 / 5 : ℂ) - (1 / 5 : ℂ) * Complex.I : ℂ) : OnePoint ℂ) ∧
    PaperLib.OnePoint.complexCrossRatio ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
        (Complex.I : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) ∉
        PaperLib.OnePoint.extendedRealLine ∧
    ¬ (EuclideanGeometry.Concyclic ({(0 : ℂ), 1, Complex.I, 2 + Complex.I} : Set ℂ) ∨
        Collinear ℝ ({(0 : ℂ), 1, Complex.I, 2 + Complex.I} : Set ℂ)) := by
  have h01 : (0 : ℂ) ≠ 1 := by norm_num
  have h0I : (0 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
  have h02 : (0 : ℂ) ≠ 2 + Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have h1I : (1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have h12 : (1 : ℂ) ≠ 2 + Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have hI2 : (Complex.I : ℂ) ≠ 2 + Complex.I := fun h ↦ by simpa using congrArg Complex.re h
  have hcr : PaperLib.OnePoint.complexCrossRatio ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
      (Complex.I : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) =
      (((2 / 5 : ℂ) - (1 / 5 : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
    rw [PaperLib.OnePoint.complexCrossRatio_coe h02 h1I h12 hI2]; congr 1
    field_simp [sub_ne_zero.mpr h02, sub_ne_zero.mpr h1I]; ring_nf; simp [Complex.I_sq]; ring
  have hnot : PaperLib.OnePoint.complexCrossRatio ((0 : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
      (Complex.I : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) ∉
      PaperLib.OnePoint.extendedRealLine := by
    rw [hcr, PaperLib.OnePoint.mem_extendedRealLine_coe]; norm_num
  exact ⟨hcr, hnot, by
    rw [← (PaperLib.OnePoint.crossRatio_mobiusInvariant_real_iff_concyclic
      h01 h0I h02 h1I h12 hI2).2]
    exact hnot⟩

/-- Witness 3: Blaschke factor at `a = 1/2` preserving pseudo-hyperbolic distance `1/2` and
realizing Schwarz–Pick derivative equality `3/4` at `0`. -/
private theorem witness_blaschkeFactor_half :
    let a : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num)
    let f : ℂ → ℂ := Complex.blaschkeFactor (1 / 2 : ℂ)
    rotBlaschkeAut 0 a ∈ TauCeti.unitDiscAut ∧
    rotBlaschkeAut 0 a a = 0 ∧
    TauCeti.pseudoHyperbolicExpr (rotBlaschkeAut 0 a 0 : ℂ) (rotBlaschkeAut 0 a a : ℂ) = 1 / 2 ∧
    (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv f 0‖ = 3 / 4 ∧
    1 - ‖f 0‖ ^ 2 = 3 / 4 := by
  intro a f; have hmain := blaschkeFactor_unitDisc_automorphism 0 a
  have hf_eq : f = fun z ↦ Complex.exp (((0 : ℝ) : ℂ) * Complex.I) *
      ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) := by
    ext z; simp [f, a, Complex.blaschkeFactor_def]
  refine ⟨hmain.1, by rw [rotBlaschkeAut_def, TauCeti.unitDiscStandardAutomorphismEquiv_self],
    by rw [coe_rotBlaschkeAut_apply, coe_rotBlaschkeAut_apply]; simp [a],
    by have hd := hmain.2.2.2.2.2 0; rw [← hf_eq] at hd
       simp only [Complex.UnitDisc.coe_zero] at hd; rw [hd]; simp [f, Complex.blaschkeFactor_def]
       norm_num,
    by simp [f, Complex.blaschkeFactor_def]; norm_num⟩

/-- Witness 4: hyperbolic boost in `PaperLib.Matrix.SU11` corresponding to
`diag(2, 1/2) ∈ SL(2, ℝ)`, dilating `i ↦ 4i` and preserving both upper-half-plane pseudo-hyperbolic
and hyperbolic distance. -/
private theorem witness_su11_sl2R_boost :
    let M : SL(2, ℝ) := ⟨!![2, 0; 0, (1 / 2 : ℝ)], by norm_num [Matrix.det_fin_two]⟩
    let g : PaperLib.Matrix.SU11 := PaperLib.Matrix.SU11.equivSL2R.symm M
    let z₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
    PaperLib.Matrix.SU11.alpha g = (5 / 4 : ℂ) ∧ PaperLib.Matrix.SU11.beta g = (3 / 4 : ℂ) ∧
    ((M • UpperHalfPlane.I : ℍ) : ℂ) = 4 * Complex.I ∧
    PaperLib.UpperHalfPlane.pseudoHyperbolicDist (M • UpperHalfPlane.I) (M • z₂) =
      PaperLib.UpperHalfPlane.pseudoHyperbolicDist UpperHalfPlane.I z₂ ∧
    dist (M • UpperHalfPlane.I) (M • z₂) = dist UpperHalfPlane.I z₂ := by
  intro M g z₂
  refine ⟨by rw [show g = PaperLib.Matrix.SU11.equivSL2R.symm M from rfl,
               PaperLib.Matrix.SU11.alpha_equivSL2R_symm]
             exact Complex.ext (by simp [M]; norm_num) (by simp [M]),
    by rw [show g = PaperLib.Matrix.SU11.equivSL2R.symm M from rfl,
         PaperLib.Matrix.SU11.beta_equivSL2R_symm]
       exact Complex.ext (by simp [M]; norm_num) (by simp [M]),
    by rw [UpperHalfPlane.coe_specialLinearGroup_apply]
       simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I]
       push_cast; ring,
    PaperLib.UpperHalfPlane.pseudoHyperbolicDist_sl2R_smul M _ _,
    PaperLib.UpperHalfPlane.dist_sl2R_smul M _ _⟩

end

end PaperLib.Complex
