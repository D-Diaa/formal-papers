module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SectorMode
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polyhedral Tangent Cones, Vertex-Edge Exponents, and Slab Steklov Pseudodifferential Shift

This module synthesizes the geometric and spectral ingredients governing Steklov elliptic
regularity on `d`-dimensional polyhedra:

1. **Active polyhedral tangent cones, dihedral angles, vertex exponents, and slab symbols**:
   `TauCeti.activeFacetSet`, `TauCeti.polyhedralTangentCone`, `TauCeti.dihedralOpeningAngle`,
   `TauCeti.vertexCharExpPos`, `TauCeti.vertexCharExpNeg`, `TauCeti.slabSteklovSymbol`, and
   `TauCeti.evenSlabProfile`.
2. **Polyhedral interior, frontier, local conical exactness, and convex dihedral angle bounds**:
   strict Slater characterizations of `interior P`, `closure (interior P) = P`, and `frontier P`;
   closed convex polyhedral cone structure and exact `Metric.ball 0 δ` tangent-cone localization;
   and strict convexity bounds `0 < dihedralOpeningAngle n₁ n₂ < π` (`1 < π / ω`).
3. **Conical vertex quadratic, dihedral frequency scaling, slab DtN symbol, and `H²` shift**:
   exact Vieta/quadratic root laws and radial `H²` Hessian threshold `μ > d (4 - d) / 4` (`0 ≤ μ`);
   tangential frequency rescaling `|ξ| ^ (2 - 2 * β)` on scale-invariant cones in `ℝ × ℝ`;
   harmonic slab Steklov eigenmodes with uniform `1 / (e * h)` remainder to `|ξ|`; and the convex
   polyhedral `H²` exponent criterion in dimensions `d ∈ {2, 3}`.

## Main declarations

- `TauCeti.activeFacetSet`, `TauCeti.polyhedralTangentCone`, `TauCeti.dihedralOpeningAngle`,
  `TauCeti.vertexCharExpPos`, `TauCeti.vertexCharExpNeg`, `TauCeti.slabSteklovSymbol`,
  `TauCeti.evenSlabProfile`
- `TauCeti.interior_polyhedron_eq_of_slater`, `TauCeti.closure_interior_polyhedron_eq_of_slater`,
  `TauCeti.frontier_interior_polyhedron_eq_of_slater`,
  `TauCeti.frontier_polyhedron_eq_activeFacetSet_nonempty`
- `TauCeti.isConvexPolyhedron_polyhedralTangentCone`, `TauCeti.isClosed_polyhedralTangentCone`,
  `TauCeti.convex_polyhedralTangentCone`, `TauCeti.smul_mem_polyhedralTangentCone`,
  `TauCeti.mem_polyhedralTangentCone_of_add_mem`,
  `TauCeti.exists_ball_polyhedralTangentCone_iff`,
  `TauCeti.exists_ball_polyhedralTangentCone_and_interior_iff`
- `TauCeti.dihedralOpeningAngle_pos`, `TauCeti.dihedralOpeningAngle_lt_pi`,
  `TauCeti.one_lt_pi_div_dihedralOpeningAngle`
- `TauCeti.vertexCharExpPos_mul_add`, `TauCeti.vertexCharExpNeg_mul_add`,
  `TauCeti.vertexCharExpPos_add_vertexCharExpNeg`, `TauCeti.vertexCharExpPos_zero`,
  `TauCeti.vertexCharExpPos_sub_one`, `TauCeti.strictMonoOn_vertexCharExpPos`,
  `TauCeti.integrableOn_radialHessianDensity_iff`, `TauCeti.vertexCharExpPos_gt_h2_threshold_iff`,
  `TauCeti.one_le_vertexCharExpPos_three_of_two_le`
- `TauCeti.integral_cone_helmholtz_tangential_scaling`
- `TauCeti.contDiff_evenSlabProfile`, `TauCeti.laplacian_evenSlabProfile_eq_zero`,
  `TauCeti.deriv_evenSlabProfile_top`, `TauCeti.neg_deriv_evenSlabProfile_bot`,
  `TauCeti.slabSteklovSymbol_eq_abs_mul_tanh`, `TauCeti.slabSteklovSymbol_nonneg`,
  `TauCeti.slabSteklovSymbol_le_abs`, `TauCeti.abs_sub_slabSteklovSymbol_eq`,
  `TauCeti.abs_sub_slabSteklovSymbol_le`, `TauCeti.one_add_slabSteklovSymbol_bounds`
- `TauCeti.polyhedral_h2_exponent_criterion_iff`,
  `TauCeti.convex_polyhedral_h2_exponent_criterion_three`,
  `TauCeti.polyhedral_h2_integrability_criterion_iff`,
  `TauCeti.convex_polyhedral_h2_integrability_three`
- `TauCeti.unitSquarePolyhedron_slater_and_cones`,
  `TauCeti.dihedralOpeningAngle_orthogonal_unit`, `TauCeti.reentrant_and_small_link_fail_h2`
-/

public section

open Filter Set MeasureTheory Real
open scoped Topology InnerProductSpace Pointwise

namespace TauCeti

/-! ### Polyhedral tangent cones, dihedral angles, vertex exponents, and slab symbols -/

section PolyhedralShiftDefs

/-- Active facet index set `{i : Fin n | g i x = 0}` of a finite continuous-affine presentation
`g : Fin n → (V →ᴬ[ℝ] ℝ)` at `x : V`. -/
noncomputable def activeFacetSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ g i x = 0

/-- Definitional formula for `activeFacetSet`. -/
theorem activeFacetSet_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) :
    activeFacetSet g x = @Finset.filter (Fin n) (fun i ↦ g i x = 0)
      (Classical.decPred _) Finset.univ := by
  classical rfl

/-- Membership characterization of `activeFacetSet`. -/
@[simp, grind =]
theorem mem_activeFacetSet_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x : V} {i : Fin n} :
    i ∈ activeFacetSet g x ↔ g i x = 0 := by
  classical simp [activeFacetSet]

/-- Active polyhedral tangent cone `{v : V | ∀ i ∈ activeFacetSet g x, (g i).contLinear v ≤ 0}`
cut out by the continuous linear parts of the active affine functionals at `x`. -/
def polyhedralTangentCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) : Set V :=
  {v : V | ∀ i ∈ activeFacetSet g x, (g i).contLinear v ≤ 0}

/-- Definitional formula for `polyhedralTangentCone`. -/
theorem polyhedralTangentCone_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) :
    polyhedralTangentCone g x = {v : V | ∀ i ∈ activeFacetSet g x, (g i).contLinear v ≤ 0} := by
  rfl

/-- Membership characterization of `polyhedralTangentCone`. -/
@[simp, grind =]
theorem mem_polyhedralTangentCone_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x v : V} :
    v ∈ polyhedralTangentCone g x ↔ ∀ i ∈ activeFacetSet g x, (g i).contLinear v ≤ 0 := by
  rfl

/-- The origin always belongs to `polyhedralTangentCone g x`. -/
theorem zero_mem_polyhedralTangentCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) :
    (0 : V) ∈ polyhedralTangentCone g x := fun _ _ ↦ by simp

/-- Interior dihedral opening angle `π - Real.arccos ⟪n₁, n₂⟫_ℝ` between two outward unit normal
vectors `n₁, n₂` in a real inner product space `E`. -/
noncomputable def dihedralOpeningAngle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n₁ n₂ : E) : ℝ :=
  Real.pi - Real.arccos ⟪n₁, n₂⟫_ℝ

/-- Pointwise evaluation of `dihedralOpeningAngle`. -/
@[simp, grind =]
theorem dihedralOpeningAngle_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n₁ n₂ : E) : dihedralOpeningAngle n₁ n₂ = Real.pi - Real.arccos ⟪n₁, n₂⟫_ℝ := by rfl

/-- Symmetry of `dihedralOpeningAngle` in its two normal arguments. -/
theorem dihedralOpeningAngle_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n₁ n₂ : E) : dihedralOpeningAngle n₁ n₂ = dihedralOpeningAngle n₂ n₁ := by
  rw [dihedralOpeningAngle_apply, dihedralOpeningAngle_apply, real_inner_comm]

/-- Positive conical vertex characteristic exponent
`λ₊(μ, d) = -(d - 2) / 2 + √(((d - 2) / 2) ^ 2 + μ)` solving `λ (λ + d - 2) = μ`. -/
noncomputable def vertexCharExpPos (μ : ℝ) (d : ℕ) : ℝ :=
  -((d : ℝ) - 2) / 2 + √((((d : ℝ) - 2) / 2) ^ 2 + μ)

/-- Pointwise evaluation of `vertexCharExpPos`. -/
@[simp, grind =]
theorem vertexCharExpPos_apply (μ : ℝ) (d : ℕ) :
    vertexCharExpPos μ d = -((d : ℝ) - 2) / 2 + √((((d : ℝ) - 2) / 2) ^ 2 + μ) := by rfl

/-- Negative conical vertex characteristic exponent
`λ₋(μ, d) = -(d - 2) / 2 - √(((d - 2) / 2) ^ 2 + μ)` solving `λ (λ + d - 2) = μ`. -/
noncomputable def vertexCharExpNeg (μ : ℝ) (d : ℕ) : ℝ :=
  -((d : ℝ) - 2) / 2 - √((((d : ℝ) - 2) / 2) ^ 2 + μ)

/-- Pointwise evaluation of `vertexCharExpNeg`. -/
@[simp, grind =]
theorem vertexCharExpNeg_apply (μ : ℝ) (d : ℕ) :
    vertexCharExpNeg μ d = -((d : ℝ) - 2) / 2 - √((((d : ℝ) - 2) / 2) ^ 2 + μ) := by rfl

/-- Even slab Steklov Dirichlet-to-Neumann symbol `σ_slab(ξ, h) = ξ * Real.tanh (ξ * h)`. -/
noncomputable def slabSteklovSymbol (ξ h : ℝ) : ℝ :=
  ξ * Real.tanh (ξ * h)

/-- Pointwise evaluation of `slabSteklovSymbol`. -/
@[simp, grind =]
theorem slabSteklovSymbol_apply (ξ h : ℝ) : slabSteklovSymbol ξ h = ξ * Real.tanh (ξ * h) := by rfl

/-- At zero tangential frequency, `slabSteklovSymbol 0 h = 0`. -/
theorem slabSteklovSymbol_zero_left (h : ℝ) : slabSteklovSymbol 0 h = 0 := by
  simp [slabSteklovSymbol_apply]

/-- Evenness of `slabSteklovSymbol` in its frequency argument `ξ`. -/
theorem slabSteklovSymbol_neg_left (ξ h : ℝ) :
    slabSteklovSymbol (-ξ) h = slabSteklovSymbol ξ h := by
  simp [slabSteklovSymbol_apply, Real.tanh_neg]

/-- Even harmonic slab Steklov profile
`E_{ξ, h}(x, y) = Real.cos (ξ * x) * (Real.cosh (ξ * y) / Real.cosh (ξ * h))` on `ℝ × ℝ`. -/
noncomputable def evenSlabProfile (ξ h : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos (ξ * p.1) * (Real.cosh (ξ * p.2) / Real.cosh (ξ * h))

/-- Definitional formula for `evenSlabProfile` as a function on `ℝ × ℝ`. -/
theorem evenSlabProfile_def (ξ h : ℝ) :
    evenSlabProfile ξ h =
      fun p : ℝ × ℝ ↦ Real.cos (ξ * p.1) * (Real.cosh (ξ * p.2) / Real.cosh (ξ * h)) := by rfl

/-- Pointwise evaluation of `evenSlabProfile`. -/
@[simp, grind =]
theorem evenSlabProfile_apply (ξ h : ℝ) (p : ℝ × ℝ) :
    evenSlabProfile ξ h p = Real.cos (ξ * p.1) * (Real.cosh (ξ * p.2) / Real.cosh (ξ * h)) := by
  rfl

/-- Top-boundary trace `evenSlabProfile ξ h (x, h) = Real.cos (ξ * x)`. -/
theorem evenSlabProfile_top (ξ h x : ℝ) :
    evenSlabProfile ξ h (x, h) = Real.cos (ξ * x) := by
  rw [evenSlabProfile_apply, div_self (Real.cosh_pos _).ne', mul_one]

/-- Bottom-boundary trace `evenSlabProfile ξ h (x, -h) = Real.cos (ξ * x)`. -/
theorem evenSlabProfile_bot (ξ h x : ℝ) :
    evenSlabProfile ξ h (x, -h) = Real.cos (ξ * x) := by
  rw [evenSlabProfile_apply, mul_neg, Real.cosh_neg, div_self (Real.cosh_pos _).ne', mul_one]

end PolyhedralShiftDefs

/-! ### Polyhedral interior, frontier, local conical exactness, and dihedral bounds -/

section PolyhedralTangentCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

private lemma affine_add_eq (f : V →ᴬ[ℝ] ℝ) (x v : V) :
    f (x + v) = f x + f.contLinear v := by
  have h := f.map_vadd x v
  simpa [vadd_eq_add, add_comm] using h

/-- **Strict Slater interior formula**: if there exists `x₀ : V` with `g i x₀ < 0` for all `i`,
then the topological interior of `{x : V | ∀ i, g i x ≤ 0}` is `{x : V | ∀ i, g i x < 0}`. -/
theorem interior_polyhedron_eq_of_slater (g : Fin n → (V →ᴬ[ℝ] ℝ))
    (hslater : ∃ x₀ : V, ∀ i, g i x₀ < 0) :
    interior {x : V | ∀ i, g i x ≤ 0} = {x : V | ∀ i, g i x < 0} := by
  obtain ⟨x₀, hx₀⟩ := hslater
  let U : Set V := {x : V | ∀ i, g i x < 0}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin n, {x : V | g i x < 0} := by ext x; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (g i).continuous continuous_const
  have hU_sub : U ⊆ {x : V | ∀ i, g i x ≤ 0} := fun _ hx i ↦ (hx i).le
  apply Subset.antisymm
  · intro x hx i
    have hx_le : g i x ≤ 0 := interior_subset hx i
    refine lt_of_le_of_ne hx_le fun hgi_zero ↦ ?_
    have hL_ne : (g i).contLinear ≠ 0 := by
      intro hL0
      have hdiff := (g i).contLinear_apply_vsub x₀ x
      rw [hL0, zero_apply, vsub_eq_sub, hgi_zero, sub_zero] at hdiff
      exact (hx₀ i).ne hdiff.symm
    have hex_pos : ∃ v : V, 0 < (g i).contLinear v := by
      have hne : ∃ v : V, (g i).contLinear v ≠ 0 := by
        by_contra! h0; exact hL_ne (ContinuousLinearMap.ext h0)
      obtain ⟨v, hv⟩ := hne
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact ⟨-v, by rw [map_neg, neg_pos]; exact hlt⟩
      · exact ⟨v, hgt⟩
    obtain ⟨v, hv_pos⟩ := hex_pos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    let t : ℝ := ε / (2 * (‖v‖ + 1))
    have ht_pos : 0 < t := div_pos hε (by positivity)
    have htv_norm : ‖t • v‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hle : t * ‖v‖ < t * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht_pos
      have heq : t * (‖v‖ + 1) = ε / 2 := by dsimp [t]; field_simp
      linarith
    have hmem_P : x + t • v ∈ {y : V | ∀ j, g j y ≤ 0} :=
      hball (by simpa [dist_eq_norm] using htv_norm)
    have hpos : 0 < g i (x + t • v) := by
      rw [affine_add_eq, hgi_zero, zero_add, map_smul, smul_eq_mul]
      exact mul_pos ht_pos hv_pos
    exact (not_le_of_gt hpos) (hmem_P i)
  · exact interior_maximal hU_sub hU_open

/-- **Closure of the interior under Slater's condition**: if `∃ x₀, ∀ i, g i x₀ < 0`, then
`closure (interior {x | ∀ i, g i x ≤ 0}) = {x | ∀ i, g i x ≤ 0}`. -/
theorem closure_interior_polyhedron_eq_of_slater (g : Fin n → (V →ᴬ[ℝ] ℝ))
    (hslater : ∃ x₀ : V, ∀ i, g i x₀ < 0) :
    closure (interior {x : V | ∀ i, g i x ≤ 0}) = {x : V | ∀ i, g i x ≤ 0} := by
  let P : Set V := {x : V | ∀ i, g i x ≤ 0}
  have hP_closed : IsClosed P := (isConvexPolyhedron_setOf_forall g).isClosed
  apply Subset.antisymm (closure_minimal interior_subset hP_closed)
  rw [interior_polyhedron_eq_of_slater g hslater]
  obtain ⟨x₀, hx₀⟩ := hslater
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x₀ - x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : V := (1 - t) • x + t • x₀
  refine ⟨y, fun i ↦ ?_, ?_⟩
  · have hline : y = AffineMap.lineMap x x₀ t := by
      simp [y, AffineMap.lineMap_apply_module, sub_smul, add_comm]
    rw [hline, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
      smul_eq_mul, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht_lt_one.le) (hx i),
      mul_neg_of_pos_of_neg ht_pos (hx₀ i)]
  · have hyx : y - x = t • (x₀ - x) := by dsimp [y]; module
    rw [dist_comm, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hle : t ≤ ε / (2 * (‖x₀ - x‖ + 1)) := min_le_right _ _
    have hlt1 : t * ‖x₀ - x‖ < t * (‖x₀ - x‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) ht_pos
    have hle2 : t * (‖x₀ - x‖ + 1) ≤ (ε / (2 * (‖x₀ - x‖ + 1))) * (‖x₀ - x‖ + 1) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have heq : (ε / (2 * (‖x₀ - x‖ + 1))) * (‖x₀ - x‖ + 1) = ε / 2 := by field_simp
    linarith

/-- Under Slater's condition, `frontier (interior P) = frontier P`. -/
theorem frontier_interior_polyhedron_eq_of_slater (g : Fin n → (V →ᴬ[ℝ] ℝ))
    (hslater : ∃ x₀ : V, ∀ i, g i x₀ < 0) :
    frontier (interior {x : V | ∀ i, g i x ≤ 0}) = frontier {x : V | ∀ i, g i x ≤ 0} := by
  let P : Set V := {x : V | ∀ i, g i x ≤ 0}
  rw [frontier, frontier, closure_interior_polyhedron_eq_of_slater g hslater, interior_interior,
    (isConvexPolyhedron_setOf_forall g).isClosed.closure_eq]

/-- **Active-facet characterization of the polyhedral frontier**: under Slater's condition,
`frontier {x | ∀ i, g i x ≤ 0} = {x | (∀ i, g i x ≤ 0) ∧ (activeFacetSet g x).Nonempty}`. -/
theorem frontier_polyhedron_eq_activeFacetSet_nonempty (g : Fin n → (V →ᴬ[ℝ] ℝ))
    (hslater : ∃ x₀ : V, ∀ i, g i x₀ < 0) :
    frontier {x : V | ∀ i, g i x ≤ 0} =
      {x : V | (∀ i, g i x ≤ 0) ∧ (activeFacetSet g x).Nonempty} := by
  rw [frontier, (isConvexPolyhedron_setOf_forall g).isClosed.closure_eq,
    interior_polyhedron_eq_of_slater g hslater]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, not_forall, not_lt, Finset.Nonempty,
    mem_activeFacetSet_iff]
  exact ⟨fun ⟨hx, i, h0⟩ ↦ ⟨hx, i, le_antisymm (hx i) h0⟩,
    fun ⟨hx, i, hi⟩ ↦ ⟨hx, i, hi.ge⟩⟩

/-- Every active polyhedral tangent cone is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedralTangentCone (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) :
    IsConvexPolyhedron (polyhedralTangentCone g x) := by
  classical
  let ℓ : {i : Fin n // i ∈ activeFacetSet g x} → (V →ᴬ[ℝ] ℝ) :=
    fun i ↦ (g i.1).contLinear.toContinuousAffineMap
  have heq : polyhedralTangentCone g x = {v : V | ∀ i, ℓ i v ≤ 0} := by
    ext v; simp [polyhedralTangentCone_def, ℓ]
  rw [heq]
  exact isConvexPolyhedron_setOf_forall ℓ

/-- Every active polyhedral tangent cone is closed in `V`. -/
theorem isClosed_polyhedralTangentCone (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) :
    IsClosed (polyhedralTangentCone g x) :=
  (isConvexPolyhedron_polyhedralTangentCone g x).isClosed

/-- Every active polyhedral tangent cone is convex over `ℝ`. -/
theorem convex_polyhedralTangentCone (g : Fin n → (V →ᴬ[ℝ] ℝ)) (x : V) :
    Convex ℝ (polyhedralTangentCone g x) :=
  (isConvexPolyhedron_polyhedralTangentCone g x).convex

/-- Nonnegative scalar cone invariance of `polyhedralTangentCone g x`. -/
theorem smul_mem_polyhedralTangentCone {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x v : V} {c : ℝ}
    (hc : 0 ≤ c) (hv : v ∈ polyhedralTangentCone g x) :
    c • v ∈ polyhedralTangentCone g x := fun i hi ↦ by
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hv i hi)

/-- Global conical inclusion `P - x ⊆ polyhedralTangentCone g x`: whenever `x + v ∈ P`,
`v ∈ polyhedralTangentCone g x`. -/
theorem mem_polyhedralTangentCone_of_add_mem {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x v : V}
    (hxv : x + v ∈ {y : V | ∀ i, g i y ≤ 0}) :
    v ∈ polyhedralTangentCone g x := fun i hi ↦ by
  have h := hxv i
  rwa [affine_add_eq, mem_activeFacetSet_iff.1 hi, zero_add] at h

private lemma exists_ball_inactive_strict {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x : V}
    (hx : ∀ i, g i x ≤ 0) :
    ∃ δ > 0, ∀ v ∈ Metric.ball (0 : V) δ, ∀ i, i ∉ activeFacetSet g x → g i (x + v) < 0 := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun i ↦ g i x < 0
  have hJ_iff (i : Fin n) : i ∈ J ↔ i ∉ activeFacetSet g x := by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, mem_activeFacetSet_iff]
    exact ⟨fun hlt h0 ↦ hlt.ne h0, fun hne ↦ lt_of_le_of_ne (hx i) hne⟩
  rcases J.eq_empty_or_nonempty with hJ_emp | hJ_ne
  · refine ⟨1, zero_lt_one, fun _ _ i hi ↦ ?_⟩
    have hmem : i ∈ J := (hJ_iff i).2 hi
    simp [hJ_emp] at hmem
  · let η : ℝ := J.inf' hJ_ne fun i ↦ -g i x
    let M : ℝ := 1 + J.sup' hJ_ne fun i ↦ ‖(g i).contLinear‖
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hlt : g i x < 0 := (Finset.mem_filter.1 hi).2
      linarith
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ J.sup' hJ_ne fun i ↦ ‖(g i).contLinear‖ :=
        (norm_nonneg ((g hJ_ne.choose).contLinear)).trans
          (Finset.le_sup' (fun i ↦ ‖(g i).contLinear‖) hJ_ne.choose_spec)
      dsimp [M]; linarith
    refine ⟨η / M, div_pos hη_pos hM_pos, fun v hv i hi ↦ ?_⟩
    have hiJ : i ∈ J := (hJ_iff i).2 hi
    have hgi_le : g i x ≤ -η := by
      have hle := Finset.inf'_le (fun j ↦ -g j x) hiJ
      dsimp [η] at hle ⊢; linarith
    have hnorm_v : ‖v‖ < η / M := by simpa [dist_eq_norm] using hv
    have hL_le : ‖(g i).contLinear‖ < M := by
      have hle := Finset.le_sup' (fun j ↦ ‖(g j).contLinear‖) hiJ
      dsimp [M]; linarith
    have hLv : (g i).contLinear v < η := by
      calc
        (g i).contLinear v ≤ ‖(g i).contLinear v‖ := le_abs_self _
        _ ≤ ‖(g i).contLinear‖ * ‖v‖ := (g i).contLinear.le_opNorm v
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hL_le.le (norm_nonneg v)
        _ < M * (η / M) := mul_lt_mul_of_pos_left hnorm_v hM_pos
        _ = η := mul_div_cancel₀ η hM_pos.ne'
    rw [affine_add_eq]
    linarith

/-- **Local ball exactness of the active polyhedral tangent cone**: for every `x` in
`P = {y | ∀ i, g i y ≤ 0}`, there exists `δ > 0` such that on `Metric.ball 0 δ`,
`x + v ∈ P ↔ v ∈ polyhedralTangentCone g x`. -/
theorem exists_ball_polyhedralTangentCone_iff {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x : V}
    (hx : x ∈ {y : V | ∀ i, g i y ≤ 0}) :
    ∃ δ > 0, ∀ v ∈ Metric.ball (0 : V) δ,
      (x + v ∈ {y : V | ∀ i, g i y ≤ 0} ↔ v ∈ polyhedralTangentCone g x) := by
  obtain ⟨δ, hδ, hinact⟩ := exists_ball_inactive_strict hx
  refine ⟨δ, hδ, fun v hv ↦ ⟨mem_polyhedralTangentCone_of_add_mem, fun hvK i ↦ ?_⟩⟩
  by_cases hi : i ∈ activeFacetSet g x
  · rw [affine_add_eq, mem_activeFacetSet_iff.1 hi, zero_add]
    exact hvK i hi
  · exact (hinact v hv i hi).le

/-- **Simultaneous local tangent-cone and interior exactness under Slater's condition**: for
`x ∈ P` and a strict Slater point, there exists `δ > 0` such that for all `v ∈ Metric.ball 0 δ`,
both `x + v ∈ P ↔ v ∈ polyhedralTangentCone g x` and
`x + v ∈ interior P ↔ ∀ i ∈ activeFacetSet g x, (g i).contLinear v < 0`. -/
theorem exists_ball_polyhedralTangentCone_and_interior_iff {g : Fin n → (V →ᴬ[ℝ] ℝ)} {x : V}
    (hslater : ∃ x₀ : V, ∀ i, g i x₀ < 0) (hx : x ∈ {y : V | ∀ i, g i y ≤ 0}) :
    ∃ δ > 0, ∀ v ∈ Metric.ball (0 : V) δ,
      (x + v ∈ {y : V | ∀ i, g i y ≤ 0} ↔ v ∈ polyhedralTangentCone g x) ∧
      (x + v ∈ interior {y : V | ∀ i, g i y ≤ 0} ↔
        ∀ i ∈ activeFacetSet g x, (g i).contLinear v < 0) := by
  obtain ⟨δ, hδ, hinact⟩ := exists_ball_inactive_strict hx
  refine ⟨δ, hδ, fun v hv ↦ ⟨⟨mem_polyhedralTangentCone_of_add_mem, fun hvK i ↦ ?_⟩, ?_⟩⟩
  · by_cases hi : i ∈ activeFacetSet g x
    · rw [affine_add_eq, mem_activeFacetSet_iff.1 hi, zero_add]; exact hvK i hi
    · exact (hinact v hv i hi).le
  · rw [interior_polyhedron_eq_of_slater g hslater]
    refine ⟨fun hxv i hi ↦ ?_, fun hact i ↦ ?_⟩
    · have h := hxv i
      rwa [affine_add_eq, mem_activeFacetSet_iff.1 hi, zero_add] at h
    · by_cases hi : i ∈ activeFacetSet g x
      · rw [affine_add_eq, mem_activeFacetSet_iff.1 hi, zero_add]; exact hact i hi
      · exact hinact v hv i hi

/-- Strict positivity `0 < dihedralOpeningAngle n₁ n₂` whenever `|⟪n₁, n₂⟫_ℝ| < 1`. -/
theorem dihedralOpeningAngle_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n₁ n₂ : E} (hinner : |⟪n₁, n₂⟫_ℝ| < 1) :
    0 < dihedralOpeningAngle n₁ n₂ := by
  rw [dihedralOpeningAngle_apply, sub_pos, Real.arccos_lt_pi]
  exact (abs_lt.1 hinner).1

/-- Strict convexity bound `dihedralOpeningAngle n₁ n₂ < π` whenever `|⟪n₁, n₂⟫_ℝ| < 1`. -/
theorem dihedralOpeningAngle_lt_pi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n₁ n₂ : E} (hinner : |⟪n₁, n₂⟫_ℝ| < 1) :
    dihedralOpeningAngle n₁ n₂ < Real.pi := by
  rw [dihedralOpeningAngle_apply, sub_lt_self_iff, Real.arccos_pos]
  exact (abs_lt.1 hinner).2

/-- Convex dihedral corner Neumann exponent bound `1 < π / dihedralOpeningAngle n₁ n₂` whenever
`|⟪n₁, n₂⟫_ℝ| < 1`. -/
theorem one_lt_pi_div_dihedralOpeningAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n₁ n₂ : E} (hinner : |⟪n₁, n₂⟫_ℝ| < 1) :
    1 < Real.pi / dihedralOpeningAngle n₁ n₂ :=
  (one_lt_div (dihedralOpeningAngle_pos hinner)).2 (dihedralOpeningAngle_lt_pi hinner)

end PolyhedralTangentCone

/-! ### Conical vertex quadratic, dihedral scaling, slab DtN symbol, and polyhedral H² shift -/

section PolyhedralH2Shift

/-- Exact characteristic quadratic equation `λ₊(μ, d) * (λ₊(μ, d) + d - 2) = μ` for `0 ≤ μ`. -/
theorem vertexCharExpPos_mul_add {μ : ℝ} {d : ℕ} (hμ : 0 ≤ μ) :
    vertexCharExpPos μ d * (vertexCharExpPos μ d + (d : ℝ) - 2) = μ := by
  have hdisc : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ := add_nonneg (sq_nonneg _) hμ
  rw [vertexCharExpPos_apply]
  have hsq : √((((d : ℝ) - 2) / 2) ^ 2 + μ) ^ 2 = (((d : ℝ) - 2) / 2) ^ 2 + μ :=
    Real.sq_sqrt hdisc
  nlinarith [hsq]

/-- Exact characteristic quadratic equation `λ₋(μ, d) * (λ₋(μ, d) + d - 2) = μ` for `0 ≤ μ`. -/
theorem vertexCharExpNeg_mul_add {μ : ℝ} {d : ℕ} (hμ : 0 ≤ μ) :
    vertexCharExpNeg μ d * (vertexCharExpNeg μ d + (d : ℝ) - 2) = μ := by
  have hdisc : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ := add_nonneg (sq_nonneg _) hμ
  rw [vertexCharExpNeg_apply]
  have hsq : √((((d : ℝ) - 2) / 2) ^ 2 + μ) ^ 2 = (((d : ℝ) - 2) / 2) ^ 2 + μ :=
    Real.sq_sqrt hdisc
  nlinarith [hsq]

/-- Vieta root-sum symmetry `λ₊(μ, d) + λ₋(μ, d) = -(d - 2)`. -/
theorem vertexCharExpPos_add_vertexCharExpNeg (μ : ℝ) (d : ℕ) :
    vertexCharExpPos μ d + vertexCharExpNeg μ d = -((d : ℝ) - 2) := by
  rw [vertexCharExpPos_apply, vertexCharExpNeg_apply]; ring

/-- Constant-mode evaluation `λ₊(0, d) = 0` for spatial dimension `2 ≤ d`. -/
theorem vertexCharExpPos_zero {d : ℕ} (hd : 2 ≤ d) : vertexCharExpPos 0 d = 0 := by
  have hd_nn : 0 ≤ ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.2 hd
    linarith
  rw [vertexCharExpPos_apply, add_zero, Real.sqrt_sq hd_nn]; ring

/-- Linear-mode evaluation `λ₊(d - 1, d) = 1` for every `d : ℕ`. -/
theorem vertexCharExpPos_sub_one (d : ℕ) :
    vertexCharExpPos ((d : ℝ) - 1) d = 1 := by
  have hd_pos : 0 ≤ (d : ℝ) / 2 := by positivity
  have hid : (((d : ℝ) - 2) / 2) ^ 2 + ((d : ℝ) - 1) = ((d : ℝ) / 2) ^ 2 := by ring
  rw [vertexCharExpPos_apply, hid, Real.sqrt_sq hd_pos]; ring

/-- Strict monotonicity of `μ ↦ vertexCharExpPos μ d` on `[0, ∞)`. -/
theorem strictMonoOn_vertexCharExpPos (d : ℕ) :
    StrictMonoOn (fun μ : ℝ ↦ vertexCharExpPos μ d) (Ici 0) := by
  intro μ₁ hμ₁ μ₂ _ hlt
  dsimp only
  rw [vertexCharExpPos_apply, vertexCharExpPos_apply]
  have hd1 : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ₁ := add_nonneg (sq_nonneg _) hμ₁
  exact add_lt_add_right (Real.sqrt_lt_sqrt hd1 (add_lt_add_right hlt _)) _

/-- **Radial `H²` Hessian density integrability criterion**: for `R > 0`,
`r ↦ r ^ (2 * (vertexCharExpPos μ d - 2) + d - 1)` is integrable on `(0, R)` if and only if
`(4 - d) / 2 < vertexCharExpPos μ d`. -/
theorem integrableOn_radialHessianDensity_iff {μ R : ℝ} {d : ℕ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ ↦ r ^ (2 * (vertexCharExpPos μ d - 2) + (d : ℝ) - 1))
        (Ioo 0 R) volume ↔
      (4 - (d : ℝ)) / 2 < vertexCharExpPos μ d := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

/-- **Spherical link eigenvalue form of the vertex `H²` threshold**: for `0 ≤ μ` and every
dimension `d : ℕ`, `(4 - d) / 2 < vertexCharExpPos μ d` holds iff `d * (4 - d) / 4 < μ`. -/
theorem vertexCharExpPos_gt_h2_threshold_iff {μ : ℝ} {d : ℕ} (hμ : 0 ≤ μ) :
    (4 - (d : ℝ)) / 2 < vertexCharExpPos μ d ↔ (d : ℝ) * (4 - (d : ℝ)) / 4 < μ := by
  have hdisc : 0 ≤ (((d : ℝ) - 2) / 2) ^ 2 + μ := add_nonneg (sq_nonneg _) hμ
  rw [vertexCharExpPos_apply]
  have h1 : (4 - (d : ℝ)) / 2 < -((d : ℝ) - 2) / 2 + √((((d : ℝ) - 2) / 2) ^ 2 + μ) ↔
      1 < √((((d : ℝ) - 2) / 2) ^ 2 + μ) := by
    constructor <;> intro h <;> linarith
  rw [h1]
  have h2 : 1 < √((((d : ℝ) - 2) / 2) ^ 2 + μ) ↔ 1 < (((d : ℝ) - 2) / 2) ^ 2 + μ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq := pow_lt_pow_left₀ h zero_le_one two_ne_zero
      rwa [one_pow, Real.sq_sqrt hdisc] at hsq
    · simpa using Real.sqrt_lt_sqrt zero_le_one h
  rw [h2]
  constructor <;> intro h <;> nlinarith

/-- In dimension `d = 3`, the critical spherical Neumann eigenvalue threshold `d (4 - d) / 4`
equals `3 / 4`. -/
theorem three_d_h2_threshold_eq_three_quarters :
    ((3 : ℕ) : ℝ) * (4 - ((3 : ℕ) : ℝ)) / 4 = 3 / 4 := by norm_num

/-- In three dimensions (`d = 3`), every link eigenvalue `μ ≥ 2` satisfies
`1 ≤ vertexCharExpPos μ 3`. -/
theorem one_le_vertexCharExpPos_three_of_two_le {μ : ℝ} (hμ : 2 ≤ μ) :
    1 ≤ vertexCharExpPos μ 3 := by
  have h2 : vertexCharExpPos 2 3 = 1 := by
    simpa only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using vertexCharExpPos_sub_one 3
  rcases eq_or_lt_of_le hμ with rfl | hlt
  · exact h2.ge
  · have hmono : vertexCharExpPos 2 3 < vertexCharExpPos μ 3 :=
      strictMonoOn_vertexCharExpPos 3 (by norm_num : (2 : ℝ) ∈ Ici 0)
        (show μ ∈ Ici 0 by change 0 ≤ μ; linarith) hlt
    linarith

/-- In three dimensions (`d = 3`), every link eigenvalue `μ ≥ 2` strictly exceeds the `H²`
exponent threshold `1 / 2`. -/
theorem half_lt_vertexCharExpPos_three_of_two_le {μ : ℝ} (hμ : 2 ≤ μ) :
    (4 - ((3 : ℕ) : ℝ)) / 2 < vertexCharExpPos μ 3 := by
  have h1 := one_le_vertexCharExpPos_three_of_two_le hμ
  norm_num at *; linarith

private lemma second_partial_x_scale (W : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    let w : ℝ × ℝ → ℝ := fun z ↦ W (c * z.1, c * z.2)
    deriv (fun x ↦ deriv (fun x' ↦ w (x', p.2)) x) p.1 =
      c ^ 2 * deriv (fun X ↦ deriv (fun X' ↦ W (X', c * p.2)) X) (c * p.1) := by
  intro w
  let G : ℝ → ℝ := fun X ↦ W (X, c * p.2)
  have h1 : ∀ x : ℝ, deriv (fun x' ↦ w (x', p.2)) x = c * deriv G (c * x) := fun x ↦ by
    simpa [w, G] using deriv_comp_mul_left c G x
  simp_rw [h1]
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]; ring

private lemma second_partial_y_scale (W : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    let w : ℝ × ℝ → ℝ := fun z ↦ W (c * z.1, c * z.2)
    deriv (fun y ↦ deriv (fun y' ↦ w (p.1, y')) y) p.2 =
      c ^ 2 * deriv (fun Y ↦ deriv (fun Y' ↦ W (c * p.1, Y')) Y) (c * p.2) := by
  intro w
  let G : ℝ → ℝ := fun Y ↦ W (c * p.1, Y)
  have h1 : ∀ y : ℝ, deriv (fun y' ↦ w (p.1, y')) y = c * deriv G (c * y) := fun y ↦ by
    simpa [w, G] using deriv_comp_mul_left c G y
  simp_rw [h1]
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]; ring

/-- **Dihedral edge tangential frequency scaling**: for any positively scale-invariant subset
`S ⊆ ℝ × ℝ`, weight `β : ℝ`, nonzero frequency `ξ ≠ 0`, and profile `W : ℝ × ℝ → ℝ`, setting
`w(x, y) = W (|ξ| * x, |ξ| * y)` rescales the weighted modified Helmholtz energy on `S` by
`|ξ| ^ (2 - 2 * β)`. -/
theorem integral_cone_helmholtz_tangential_scaling {S : Set (ℝ × ℝ)}
    (hS : ∀ c > (0 : ℝ), ∀ p : ℝ × ℝ, (c * p.1, c * p.2) ∈ S ↔ p ∈ S)
    (β : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (W : ℝ × ℝ → ℝ) :
    let w : ℝ × ℝ → ℝ := fun p ↦ W (|ξ| * p.1, |ξ| * p.2)
    (∫ p in S, √(p.1 ^ 2 + p.2 ^ 2) ^ (2 * β) *
        (((deriv (fun x ↦ deriv (fun x' ↦ w (x', p.2)) x) p.1 +
            deriv (fun y ↦ deriv (fun y' ↦ w (p.1, y')) y) p.2) -
            ξ ^ 2 * w p) ^ 2 + ξ ^ 4 * w p ^ 2)) =
      |ξ| ^ (2 - 2 * β) *
        ∫ q in S, √(q.1 ^ 2 + q.2 ^ 2) ^ (2 * β) *
          (((deriv (fun X ↦ deriv (fun X' ↦ W (X', q.2)) X) q.1 +
              deriv (fun Y ↦ deriv (fun Y' ↦ W (q.1, Y')) Y) q.2) - W q) ^ 2 + W q ^ 2) := by
  intro w
  let c : ℝ := |ξ|
  have hc : 0 < c := abs_pos.2 hξ
  let G : ℝ × ℝ → ℝ := fun q ↦ √(q.1 ^ 2 + q.2 ^ 2) ^ (2 * β) *
    (((deriv (fun X ↦ deriv (fun X' ↦ W (X', q.2)) X) q.1 +
        deriv (fun Y ↦ deriv (fun Y' ↦ W (q.1, Y')) Y) q.2) - W q) ^ 2 + W q ^ 2)
  have hpoint (p : ℝ × ℝ) :
      √(p.1 ^ 2 + p.2 ^ 2) ^ (2 * β) *
        (((deriv (fun x ↦ deriv (fun x' ↦ w (x', p.2)) x) p.1 +
            deriv (fun y ↦ deriv (fun y' ↦ w (p.1, y')) y) p.2) -
            ξ ^ 2 * w p) ^ 2 + ξ ^ 4 * w p ^ 2) =
      c ^ (4 - 2 * β) * G (c • p) := by
    have hrad : √((c * p.1) ^ 2 + (c * p.2) ^ 2) = c * √(p.1 ^ 2 + p.2 ^ 2) := by
      rw [show (c * p.1) ^ 2 + (c * p.2) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have hrpow : √(p.1 ^ 2 + p.2 ^ 2) ^ (2 * β) =
        c ^ (-2 * β) * √((c * p.1) ^ 2 + (c * p.2) ^ 2) ^ (2 * β) := by
      rw [hrad, Real.mul_rpow hc.le (Real.sqrt_nonneg _), ← mul_assoc, ← Real.rpow_add hc,
        show -2 * β + 2 * β = 0 by ring, Real.rpow_zero, one_mul]
    have hc2 : c ^ 2 = ξ ^ 2 := sq_abs ξ
    have hc4 : c ^ 4 = ξ ^ 4 := by
      calc c ^ 4 = (c ^ 2) ^ 2 := by ring
        _ = (ξ ^ 2) ^ 2 := by rw [hc2]
        _ = ξ ^ 4 := by ring
    have hdx := second_partial_x_scale W c p
    have hdy := second_partial_y_scale W c p
    have hcp : c • p = (c * p.1, c * p.2) := rfl
    rw [hcp]
    dsimp only [G, w]
    change √(p.1 ^ 2 + p.2 ^ 2) ^ (2 * β) * _ =
      c ^ (4 - 2 * β) * (√((c * p.1) ^ 2 + (c * p.2) ^ 2) ^ (2 * β) * _)
    rw [hdx, hdy, hrpow, ← hc2, ← hc4]
    have hexp : c ^ (4 - 2 * β) = c ^ (-2 * β) * c ^ 4 := by
      rw [show (4 - 2 * β : ℝ) = -2 * β + (4 : ℕ) by push_cast; ring,
        Real.rpow_add hc, Real.rpow_natCast]
    rw [hexp]
    ring
  have hsmul_S : c • S = S := by
    ext q
    rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    exact hS c⁻¹ (inv_pos.2 hc) q
  have hcov := Measure.setIntegral_comp_smul_of_pos (volume : Measure (ℝ × ℝ)) G S hc
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hsmul_S, hfin, smul_eq_mul] at hcov
  simp_rw [hpoint, integral_const_mul, hcov, ← mul_assoc]
  congr 1
  rw [show (2 - 2 * β : ℝ) = (4 - 2 * β) + -(2 : ℝ) by ring, Real.rpow_add hc,
    Real.rpow_neg hc.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

open scoped ContDiff in
/-- Smoothness `ContDiff ℝ ∞ (evenSlabProfile ξ h)` on `ℝ × ℝ`. -/
theorem contDiff_evenSlabProfile (ξ h : ℝ) : ContDiff ℝ ∞ (evenSlabProfile ξ h) := by
  rw [evenSlabProfile_def]
  have hc : Real.cosh (ξ * h) ≠ 0 := (Real.cosh_pos _).ne'
  fun_prop (disch := exact hc)

private lemma second_deriv_cos_mul (ξ x : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ Real.cos (ξ * s)) t) x = -ξ ^ 2 * Real.cos (ξ * x) := by
  have hd1 : ∀ t : ℝ, deriv (fun s ↦ Real.cos (ξ * s)) t = -ξ * Real.sin (ξ * t) := fun t ↦ by
    rw [deriv_comp_mul_left, Real.deriv_cos, smul_eq_mul]; ring
  simp_rw [hd1]
  rw [deriv_const_mul_field, deriv_comp_mul_left, Real.deriv_sin, smul_eq_mul]; ring

private lemma second_deriv_cosh_mul (ξ y : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ Real.cosh (ξ * s)) t) y = ξ ^ 2 * Real.cosh (ξ * y) := by
  have hd1 : ∀ t : ℝ, deriv (fun s ↦ Real.cosh (ξ * s)) t = ξ * Real.sinh (ξ * t) := fun t ↦ by
    rw [deriv_comp_mul_left, Real.deriv_cosh, smul_eq_mul]
  simp_rw [hd1]
  rw [deriv_const_mul_field, deriv_comp_mul_left, Real.deriv_sinh, smul_eq_mul]; ring

/-- **Exact harmonicity of `evenSlabProfile ξ h` on `ℝ × ℝ`**:
`∂_x² E_{ξ, h}(p) + ∂_y² E_{ξ, h}(p) = 0` for every `p : ℝ × ℝ`. -/
theorem laplacian_evenSlabProfile_eq_zero (ξ h : ℝ) (p : ℝ × ℝ) :
    deriv (fun x ↦ deriv (fun x' ↦ evenSlabProfile ξ h (x', p.2)) x) p.1 +
      deriv (fun y ↦ deriv (fun y' ↦ evenSlabProfile ξ h (p.1, y')) y) p.2 = 0 := by
  let A : ℝ := Real.cosh (ξ * p.2) / Real.cosh (ξ * h)
  let B : ℝ := Real.cos (ξ * p.1) / Real.cosh (ξ * h)
  have hx1 : ∀ x : ℝ, deriv (fun x' ↦ evenSlabProfile ξ h (x', p.2)) x =
      A * deriv (fun x' ↦ Real.cos (ξ * x')) x := fun x ↦ by
    have heq : (fun x' : ℝ ↦ evenSlabProfile ξ h (x', p.2)) = fun x' ↦ A * Real.cos (ξ * x') := by
      ext x'; simp [evenSlabProfile_apply, A, mul_comm]
    rw [heq, deriv_const_mul_field]
  have hy1 : ∀ y : ℝ, deriv (fun y' ↦ evenSlabProfile ξ h (p.1, y')) y =
      B * deriv (fun y' ↦ Real.cosh (ξ * y')) y := fun y ↦ by
    have heq : (fun y' : ℝ ↦ evenSlabProfile ξ h (p.1, y')) = fun y' ↦ B * Real.cosh (ξ * y') := by
      ext y'; rw [evenSlabProfile_apply]; dsimp only [B]; ring
    rw [heq, deriv_const_mul_field]
  simp_rw [hx1, hy1, deriv_const_mul_field, second_deriv_cos_mul, second_deriv_cosh_mul]
  dsimp only [A, B]; ring

/-- **Top-boundary Steklov relation (`y = h`)**:
`∂_y E_{ξ, h}(x, h) = slabSteklovSymbol ξ h * E_{ξ, h}(x, h)`. -/
theorem deriv_evenSlabProfile_top (ξ h x : ℝ) :
    deriv (fun y ↦ evenSlabProfile ξ h (x, y)) h =
      slabSteklovSymbol ξ h * evenSlabProfile ξ h (x, h) := by
  simp_rw [evenSlabProfile_apply]
  rw [deriv_const_mul_field, deriv_div_const, deriv_comp_mul_left, Real.deriv_cosh, smul_eq_mul,
    slabSteklovSymbol_apply, Real.tanh_eq_sinh_div_cosh, div_self (Real.cosh_pos _).ne', mul_one]
  ring

/-- **Bottom-boundary Steklov relation (`y = -h`, outward normal `-∂_y`)**:
`-∂_y E_{ξ, h}(x, -h) = slabSteklovSymbol ξ h * E_{ξ, h}(x, -h)`. -/
theorem neg_deriv_evenSlabProfile_bot (ξ h x : ℝ) :
    -deriv (fun y ↦ evenSlabProfile ξ h (x, y)) (-h) =
      slabSteklovSymbol ξ h * evenSlabProfile ξ h (x, -h) := by
  simp_rw [evenSlabProfile_apply]
  rw [deriv_const_mul_field, deriv_div_const, deriv_comp_mul_left, Real.deriv_cosh, smul_eq_mul,
    mul_neg, Real.sinh_neg, Real.cosh_neg, div_self (Real.cosh_pos _).ne', mul_one,
    slabSteklovSymbol_apply, Real.tanh_eq_sinh_div_cosh]
  ring

/-- Even frequency identity `slabSteklovSymbol ξ h = |ξ| * Real.tanh (|ξ| * h)`. -/
theorem slabSteklovSymbol_eq_abs_mul_tanh (ξ h : ℝ) :
    slabSteklovSymbol ξ h = |ξ| * Real.tanh (|ξ| * h) := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ, slabSteklovSymbol_apply]
  · rw [abs_of_neg hξ, neg_mul, neg_mul, Real.tanh_neg, slabSteklovSymbol_apply]; ring

private lemma tanh_eq_exp_two_mul_sub_one_div (x : ℝ) :
    Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, show 2 * x = x + x by ring, Real.exp_add, Real.exp_neg]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  field_simp [hexp.ne']

/-- Exact exponential remainder formula
`|ξ| - slabSteklovSymbol ξ h = 2 * |ξ| / (Real.exp (2 * |ξ| * h) + 1)`. -/
theorem abs_sub_slabSteklovSymbol_eq (ξ h : ℝ) :
    |ξ| - slabSteklovSymbol ξ h = 2 * |ξ| / (Real.exp (2 * |ξ| * h) + 1) := by
  rw [slabSteklovSymbol_eq_abs_mul_tanh, tanh_eq_exp_two_mul_sub_one_div (|ξ| * h),
    show 2 * (|ξ| * h) = 2 * |ξ| * h by ring]
  have hpos : (0 : ℝ) < Real.exp (2 * |ξ| * h) + 1 := by positivity
  field_simp [hpos.ne']
  ring

/-- Nonnegativity `0 ≤ slabSteklovSymbol ξ h` for slab half-thickness `0 ≤ h`. -/
theorem slabSteklovSymbol_nonneg {ξ h : ℝ} (hh : 0 ≤ h) : 0 ≤ slabSteklovSymbol ξ h := by
  rw [slabSteklovSymbol_eq_abs_mul_tanh, tanh_eq_exp_two_mul_sub_one_div]
  have hnum : 0 ≤ Real.exp (2 * (|ξ| * h)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  exact mul_nonneg (abs_nonneg ξ) (div_nonneg hnum (by positivity))

/-- Upper bound `slabSteklovSymbol ξ h ≤ |ξ|` for all `ξ, h : ℝ`. -/
theorem slabSteklovSymbol_le_abs (ξ h : ℝ) : slabSteklovSymbol ξ h ≤ |ξ| := by
  have hrem := abs_sub_slabSteklovSymbol_eq ξ h
  have hnn : 0 ≤ 2 * |ξ| / (Real.exp (2 * |ξ| * h) + 1) := by positivity
  linarith

/-- **Uniform exponential DtN symbol error bound**: for `h > 0` and all `ξ : ℝ`,
`|ξ| - slabSteklovSymbol ξ h ≤ 1 / (Real.exp 1 * h)`. -/
theorem abs_sub_slabSteklovSymbol_le {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    |ξ| - slabSteklovSymbol ξ h ≤ 1 / (Real.exp 1 * h) := by
  rw [abs_sub_slabSteklovSymbol_eq]
  let t : ℝ := 2 * |ξ| * h
  have ht_nn : 0 ≤ t := by positivity
  have hexp_bound : Real.exp 1 * t ≤ Real.exp t := by
    have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    calc
      Real.exp 1 * t ≤ Real.exp 1 * Real.exp (t - 1) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      _ = Real.exp t := by rw [← Real.exp_add]; ring_nf
  have hdenom_pos : 0 < Real.exp t + 1 := by positivity
  have heh_pos : 0 < Real.exp 1 * h := by positivity
  rw [div_le_div_iff₀ hdenom_pos heh_pos]
  calc
    2 * |ξ| * (Real.exp 1 * h) = Real.exp 1 * t := by dsimp [t]; ring
    _ ≤ Real.exp t := hexp_bound
    _ ≤ 1 * (Real.exp t + 1) := by linarith

/-- **Two-sided first-order elliptic equivalence for the slab Steklov symbol**: for `h > 0`,
`(Real.exp 1 * h / (1 + Real.exp 1 * h)) * (1 + |ξ|) ≤ 1 + slabSteklovSymbol ξ h ≤ 1 + |ξ|`. -/
theorem one_add_slabSteklovSymbol_bounds {h : ℝ} (hh : 0 < h) (ξ : ℝ) :
    (Real.exp 1 * h / (1 + Real.exp 1 * h)) * (1 + |ξ|) ≤ 1 + slabSteklovSymbol ξ h ∧
      1 + slabSteklovSymbol ξ h ≤ 1 + |ξ| := by
  refine ⟨?_, by linarith [slabSteklovSymbol_le_abs ξ h]⟩
  have herr := abs_sub_slabSteklovSymbol_le hh ξ
  have hσ_nn : 0 ≤ slabSteklovSymbol ξ h := slabSteklovSymbol_nonneg hh.le
  have heh_pos : 0 < Real.exp 1 * h := by positivity
  have h1eh_pos : 0 < 1 + Real.exp 1 * h := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h1eh_pos]
  have hmul_err : (|ξ| - slabSteklovSymbol ξ h) * (Real.exp 1 * h) ≤ 1 :=
    (le_div_iff₀ heh_pos).1 herr
  nlinarith

/-- **Convex polyhedral full `H²` exponent criterion**: for edge opening angles `θ : J → ℝ` in
`(0, 2π)` and nonnegative vertex link eigenvalues `μ : L → ℝ` in dimension `d : ℕ`, the edge corner
exponents satisfy `1 ≤ π / θ j` and the vertex radial Hessian densities satisfy
`(4 - d) / 2 < vertexCharExpPos (μ ℓ) d` if and only if `θ j ≤ π` for all `j` and
`d * (4 - d) / 4 < μ ℓ` for all `ℓ`. -/
theorem polyhedral_h2_exponent_criterion_iff {J L : Type*} (d : ℕ) {θ : J → ℝ} {μ : L → ℝ}
    (hθ : ∀ j, θ j ∈ Ioo 0 (2 * Real.pi)) (hμ : ∀ ℓ, 0 ≤ μ ℓ) :
    ((∀ j, 1 ≤ Real.pi / θ j) ∧ ∀ ℓ, (4 - (d : ℝ)) / 2 < vertexCharExpPos (μ ℓ) d) ↔
      (∀ j, θ j ≤ Real.pi) ∧ ∀ ℓ, (d : ℝ) * (4 - (d : ℝ)) / 4 < μ ℓ := by
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun ℓ ↦ ?_)
  · exact one_le_div (hθ j).1
  · exact vertexCharExpPos_gt_h2_threshold_iff (hμ ℓ)

/-- **Automatic `H²` regularity for 3D convex polyhedral edges and vertices**: in `d = 3`, for
dihedral edges with `|⟪n₁ j, n₂ j⟫_ℝ| < 1` and convex vertex links with `μ ℓ ≥ 2`,
both `dihedralOpeningAngle (n₁ j) (n₂ j) < π` (`1 < π / ω j`) and `1 / 2 < vertexCharExpPos (μ ℓ) 3`
(`3 / 4 < μ ℓ`) hold unconditionally. -/
theorem convex_polyhedral_h2_exponent_criterion_three {E J L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n₁ n₂ : J → E} {μ : L → ℝ}
    (hinner : ∀ j, |⟪n₁ j, n₂ j⟫_ℝ| < 1) (hμ : ∀ ℓ, 2 ≤ μ ℓ) :
    (∀ j, 1 < Real.pi / dihedralOpeningAngle (n₁ j) (n₂ j)) ∧
      (∀ ℓ, (4 - ((3 : ℕ) : ℝ)) / 2 < vertexCharExpPos (μ ℓ) 3) :=
  ⟨fun j ↦ one_lt_pi_div_dihedralOpeningAngle (hinner j),
   fun ℓ ↦ half_lt_vertexCharExpPos_three_of_two_le (hμ ℓ)⟩

/-- **Convex polyhedral full `H²` Hessian integrability criterion**: for `R > 0`, spatial dimension
`d : ℕ`, edge opening angles `ω : J → ℝ` in `(0, 2π)`, and nonnegative vertex spherical link
eigenvalues `μ : L → ℝ`, every principal edge mode `cornerNeumannMode 1 (ω j)` has integrable
squared Frobenius Hessian on `planarTruncatedSector (ω j) R` and every vertex radial Hessian
density `r ↦ r ^ (2 * (vertexCharExpPos (μ ℓ) d - 2) + d - 1)` is integrable on `(0, R)` if and
only if `ω j ≤ π` for all `j` and `d * (4 - d) / 4 < μ ℓ` for all `ℓ`. -/
theorem polyhedral_h2_integrability_criterion_iff {J L : Type*} {R : ℝ} (hR : 0 < R) (d : ℕ)
    {ω : J → ℝ} {μ : L → ℝ} (hω : ∀ j, ω j ∈ Ioo 0 (2 * Real.pi)) (hμ : ∀ ℓ, 0 ≤ μ ℓ) :
    ((∀ j, IntegrableOn (planarHessianFrobSq (cornerNeumannMode 1 (ω j)))
        (planarTruncatedSector (ω j) R) volume) ∧
      ∀ ℓ, IntegrableOn (fun r : ℝ ↦ r ^ (2 * (vertexCharExpPos (μ ℓ) d - 2) + (d : ℝ) - 1))
        (Ioo 0 R) volume) ↔
      (∀ j, ω j ≤ Real.pi) ∧ ∀ ℓ, (d : ℝ) * (4 - (d : ℝ)) / 4 < μ ℓ := by
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun ℓ ↦ ?_)
  · exact integrableOn_planarHessianFrobSq_cornerNeumannMode_one_iff (hω j) hR
  · exact (integrableOn_radialHessianDensity_iff hR).trans
      (vertexCharExpPos_gt_h2_threshold_iff (hμ ℓ))

/-- **Automatic `H²` Hessian integrability for 3D convex polyhedral edges and vertices**: for
`R > 0`, dihedral normal pairs with `|⟪n₁ j, n₂ j⟫_ℝ| < 1`, and 3D convex vertex link eigenvalues
`μ ℓ ≥ 2`, both the edge mode squared Frobenius Hessians on
`planarTruncatedSector (dihedralOpeningAngle (n₁ j) (n₂ j)) R` and the 3D vertex radial Hessian
densities on `(0, R)` are Lebesgue integrable. -/
theorem convex_polyhedral_h2_integrability_three {E J L : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 < R)
    {n₁ n₂ : J → E} {μ : L → ℝ}
    (hinner : ∀ j, |⟪n₁ j, n₂ j⟫_ℝ| < 1) (hμ : ∀ ℓ, 2 ≤ μ ℓ) :
    (∀ j, IntegrableOn
        (planarHessianFrobSq (cornerNeumannMode 1 (dihedralOpeningAngle (n₁ j) (n₂ j))))
        (planarTruncatedSector (dihedralOpeningAngle (n₁ j) (n₂ j)) R) volume) ∧
      ∀ ℓ, IntegrableOn (fun r : ℝ ↦ r ^ (2 * (vertexCharExpPos (μ ℓ) 3 - 2) + (3 : ℝ) - 1))
        (Ioo 0 R) volume := by
  have hω : ∀ j, dihedralOpeningAngle (n₁ j) (n₂ j) ∈ Ioo 0 (2 * Real.pi) := fun j ↦
    ⟨dihedralOpeningAngle_pos (hinner j),
     (dihedralOpeningAngle_lt_pi (hinner j)).trans (by linarith [Real.pi_pos])⟩
  have hμ0 : ∀ ℓ, 0 ≤ μ ℓ := fun ℓ ↦ by linarith [hμ ℓ]
  exact (polyhedral_h2_integrability_criterion_iff hR 3 hω hμ0).2
    ⟨fun j ↦ (dihedralOpeningAngle_lt_pi (hinner j)).le,
     fun ℓ ↦ by have hℓ := hμ ℓ; norm_num; linarith⟩

end PolyhedralH2Shift

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def unitSquareFunctional (i : Fin 4) :
    EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
  match i with
  | ⟨0, _⟩ => -(EuclideanSpace.proj (0 : Fin 2)).toContinuousAffineMap
  | ⟨1, _⟩ => -(EuclideanSpace.proj (1 : Fin 2)).toContinuousAffineMap
  | ⟨2, _⟩ => (EuclideanSpace.proj (0 : Fin 2)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) 1
  | ⟨3, _⟩ => (EuclideanSpace.proj (1 : Fin 2)).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) 1

/-- Positive `[Nontrivial]` polyhedral witness on `EuclideanSpace ℝ (Fin 2)`: the unit square
`[0, 1]²` cut out by `unitSquareFunctional` admits the strict Slater center `(1 / 2, 1 / 2)` and
has `2` active facets at the origin `(0, 0)` (corner cone) and `0` active facets at `(1 / 2, 1 / 2)`
(whole-plane tangent cone). -/
theorem unitSquarePolyhedron_slater_and_cones :
    ∃ (g : Fin 4 → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)) (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsConvexPolyhedron {x | ∀ i, g i x ≤ 0} ∧
      (∀ i, g i x₀ < 0) ∧
      (activeFacetSet g (0 : EuclideanSpace ℝ (Fin 2))).card = 2 ∧
      activeFacetSet g x₀ = ∅ ∧
      polyhedralTangentCone g x₀ = univ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)
  have hx₀ : ∀ i : Fin 4, unitSquareFunctional i x₀ < 0 := fun i ↦ by
    fin_cases i <;> simp [unitSquareFunctional, x₀] <;> norm_num
  refine ⟨unitSquareFunctional, x₀, isConvexPolyhedron_setOf_forall unitSquareFunctional, hx₀,
    ?_, ?_, ?_⟩
  · have hact0 : activeFacetSet unitSquareFunctional (0 : EuclideanSpace ℝ (Fin 2)) = {0, 1} := by
      ext i
      rw [mem_activeFacetSet_iff]
      fin_cases i <;> simp [unitSquareFunctional]
    rw [hact0]; decide
  · ext i
    simp only [mem_activeFacetSet_iff, Finset.notMem_empty, iff_false]
    exact (hx₀ i).ne
  · ext v
    simp only [mem_polyhedralTangentCone_iff, mem_univ, iff_true]
    intro i hi
    exact absurd (mem_activeFacetSet_iff.1 hi) (hx₀ i).ne

/-- Concrete `[Nontrivial]` dihedral witness on `EuclideanSpace ℝ (Fin 2)`: orthogonal unit
normals `EuclideanSpace.single 0 1` and `EuclideanSpace.single 1 1` have opening angle `π / 2` and
corner exponent `2 > 1`. -/
theorem dihedralOpeningAngle_orthogonal_unit :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ dihedralOpeningAngle e₁ e₂ = Real.pi / 2 ∧
      Real.pi / dihedralOpeningAngle e₁ e₂ = 2 := by
  intro e₁ e₂
  have hn1 : ‖e₁‖ = 1 := by simp [e₁]
  have hn2 : ‖e₂‖ = 1 := by simp [e₂]
  have hinner : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_right]; simp [e₁]
  have hdih : dihedralOpeningAngle e₁ e₂ = Real.pi / 2 := by
    rw [dihedralOpeningAngle_apply, hinner, Real.arccos_zero]; ring
  refine ⟨hn1, hn2, hdih, ?_⟩
  rw [hdih]
  have hpi := Real.pi_ne_zero
  field_simp [hpi]

/-- Negative / non-tautology witness: a re-entrant dihedral angle `ω = 3 * π / 2 ∈ (0, 2π)` and a
small spherical link eigenvalue `μ = 1 / 2 > 0` in `d = 3` both violate the `H²` regularity
criterion (`¬ (1 ≤ π / ω)` and `¬ ((4 - 3) / 2 < vertexCharExpPos (1 / 2) 3)`). -/
theorem reentrant_and_small_link_fail_h2 :
    (3 * Real.pi / 2 ∈ Ioo 0 (2 * Real.pi)) ∧
      ¬ (1 ≤ Real.pi / (3 * Real.pi / 2)) ∧
      ¬ ((4 - ((3 : ℕ) : ℝ)) / 2 < vertexCharExpPos (1 / 2) 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨⟨by positivity, by linarith⟩, ?_, ?_⟩
  · rw [one_le_div (by positivity)]; linarith
  · rw [vertexCharExpPos_gt_h2_threshold_iff (by norm_num)]
    norm_num

end Witnesses

end TauCeti
