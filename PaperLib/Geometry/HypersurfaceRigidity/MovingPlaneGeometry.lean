module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Pointwise

/-!
# Moving-Plane Geometry, Touching Balls, and Coordinate Central Inversion

Reusable Layer 3 geometric infrastructure (`namespace HypersurfaceRigidity`) for Alexandrov's
method of moving planes in real inner product spaces and finite-dimensional Euclidean spaces:
affine moving hyperplanes and caps, linear and affine orthogonal reflections, initial and critical
moving-plane parameters with exact ball evaluations, interior and boundary critical tangency
predicates, uniform interior/exterior touching balls (ball satisfaction, radius monotonicity, and
unit-cube corner failure), setwise oscillation, the divergence-form Euclidean graph mean curvature
operator, and composition of coordinate hyperplane reflections as central point inversion with
iterated approximate central symmetry.

## Main declarations

* `HypersurfaceRigidity.movingHyperplane`, `HypersurfaceRigidity.movingCap`,
  `HypersurfaceRigidity.reflectHyperplane`, `HypersurfaceRigidity.reflectLinear`,
  `HypersurfaceRigidity.reflectHyperplaneIsometryEquiv`: affine hyperplanes, moving caps, and
  orthogonal reflections bundled as isometric equivalences.
* `HypersurfaceRigidity.initialTangentParam`, `HypersurfaceRigidity.admissibleMovingParams`,
  `HypersurfaceRigidity.criticalMovingParam`, `HypersurfaceRigidity.initialTangentParam_ball`,
  `HypersurfaceRigidity.reflectHyperplane_movingCap_ball_subset_iff`,
  `HypersurfaceRigidity.admissibleMovingParams_ball`,
  `HypersurfaceRigidity.criticalMovingParam_ball`,
  `HypersurfaceRigidity.IsInteriorCriticalTangency`,
  `HypersurfaceRigidity.IsBoundaryCriticalTangency`: critical moving-plane parameters, exact ball
  evaluations, and interior/boundary critical tangency predicates.
* `HypersurfaceRigidity.HasTouchingBallCondition`,
  `HypersurfaceRigidity.hasTouchingBallCondition_ball`,
  `HypersurfaceRigidity.hasTouchingBallCondition_mono`, `HypersurfaceRigidity.openUnitCube`,
  `HypersurfaceRigidity.not_hasTouchingBallCondition_unitCube`: uniform interior/exterior
  touching-ball condition, ball satisfaction, monotonicity, and polyhedral corner failure.
* `HypersurfaceRigidity.oscillationOn`, `HypersurfaceRigidity.graphMeanCurvatureOp`,
  `HypersurfaceRigidity.graphMeanCurvatureOp_const`,
  `HypersurfaceRigidity.graphMeanCurvatureOp_affine`,
  `HypersurfaceRigidity.graphMeanCurvatureOp_lowerHemisphere`: setwise oscillation and the
  divergence-form Euclidean graph mean curvature operator.
* `HypersurfaceRigidity.coordCenter`, `HypersurfaceRigidity.mem_iInter_coordHyperplanes_iff`,
  `HypersurfaceRigidity.coordReflectionComp`,
  `HypersurfaceRigidity.coordReflectionComp_eq_pointReflection`,
  `HypersurfaceRigidity.approximate_central_symmetry_of_coord_reflections`,
  `HypersurfaceRigidity.approximate_central_symmetry_unitSphere`: coordinate hyperplane centers,
  central point inversion from coordinate reflections, and iterated approximate central symmetry.
-/

@[expose] public section

namespace HypersurfaceRigidity

open scoped Pointwise Topology

/-! ### 1. Hyperplanes, caps, and orthogonal reflections -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane `{x | ⟪x, ω⟫ = l}` orthogonal to `ω` at signed height `l`. -/
def movingHyperplane (ω : E) (l : ℝ) : Set E := {x : E | inner ℝ x ω = l}

theorem movingHyperplane_def (ω : E) (l : ℝ) :
    movingHyperplane ω l = {x : E | inner ℝ x ω = l} := rfl

@[simp, grind =] theorem mem_movingHyperplane_iff {ω : E} {l : ℝ} {x : E} :
    x ∈ movingHyperplane ω l ↔ inner ℝ x ω = l := Iff.rfl

/-- Every affine hyperplane `movingHyperplane ω l` is closed in `E`. -/
theorem isClosed_movingHyperplane (ω : E) (l : ℝ) : IsClosed (movingHyperplane ω l) :=
  isClosed_eq (continuous_id.inner continuous_const) continuous_const

/-- The moving cap `{x ∈ Ω | l < ⟪x, ω⟫}` cut off from `Ω` by the hyperplane at height `l`. -/
def movingCap (Ω : Set E) (ω : E) (l : ℝ) : Set E := {x ∈ Ω | l < inner ℝ x ω}

theorem movingCap_def (Ω : Set E) (ω : E) (l : ℝ) :
    movingCap Ω ω l = {x ∈ Ω | l < inner ℝ x ω} := rfl

@[simp, grind =] theorem mem_movingCap_iff {Ω : Set E} {ω : E} {l : ℝ} {x : E} :
    x ∈ movingCap Ω ω l ↔ x ∈ Ω ∧ l < inner ℝ x ω := Iff.rfl

/-- Every moving cap `movingCap Ω ω l` is a subset of `Ω`. -/
theorem movingCap_subset (Ω : Set E) (ω : E) (l : ℝ) : movingCap Ω ω l ⊆ Ω := fun _ hx ↦ hx.1

/-- The moving cap cut off from an open set `Ω` is open. -/
theorem isOpen_movingCap {Ω : Set E} (hΩ : IsOpen Ω) (ω : E) (l : ℝ) :
    IsOpen (movingCap Ω ω l) :=
  hΩ.inter (show IsOpen {x : E | l < inner ℝ x ω} from
    isOpen_lt continuous_const (continuous_id.inner continuous_const))

/-- For a bounded set `Ω`, all sufficiently large hyperplane heights yield an empty cap. -/
theorem movingCap_eq_empty_of_bounded {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (ω : E) :
    ∃ L : ℝ, ∀ l, L ≤ l → movingCap Ω ω l = ∅ := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  refine ⟨R * ‖ω‖, fun l hl ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx.1
  have hle := (real_inner_le_norm x ω).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg ω))
  linarith [hx.2]

/-- Orthogonal reflection across the affine hyperplane `{x | ⟪x, ω⟫ = l}` (for unit `ω`). -/
def reflectHyperplane (ω : E) (l : ℝ) (x : E) : E := x + (2 * (l - inner ℝ x ω)) • ω

theorem reflectHyperplane_def (ω : E) (l : ℝ) (x : E) :
    reflectHyperplane ω l x = x + (2 * (l - inner ℝ x ω)) • ω := rfl

/-- Linear orthogonal reflection across the orthogonal complement of a unit vector `ω`, governing
the transformation of displacement and normal vectors under `reflectHyperplane`. -/
def reflectLinear (ω : E) (v : E) : E := v - (2 * inner ℝ v ω) • ω

theorem reflectLinear_def (ω : E) (v : E) :
    reflectLinear ω v = v - (2 * inner ℝ v ω) • ω := rfl

@[simp, grind =] theorem reflectLinear_zero (ω : E) : reflectLinear ω 0 = 0 := by
  simp [reflectLinear]

/-- Linearity of `reflectLinear ω` with respect to addition. -/
theorem reflectLinear_add (ω : E) (u v : E) :
    reflectLinear ω (u + v) = reflectLinear ω u + reflectLinear ω v := by
  simp only [reflectLinear, inner_add_left]; module

/-- Linearity of `reflectLinear ω` with respect to subtraction. -/
theorem reflectLinear_sub (ω : E) (u v : E) :
    reflectLinear ω (u - v) = reflectLinear ω u - reflectLinear ω v := by
  simp only [reflectLinear, inner_sub_left]; module

/-- Linearity of `reflectLinear ω` with respect to real scalar multiplication. -/
theorem reflectLinear_smul (ω : E) (c : ℝ) (v : E) :
    reflectLinear ω (c • v) = c • reflectLinear ω v := by
  simp only [reflectLinear, real_inner_smul_left, smul_sub, smul_smul]; ring_nf

/-- Differences of affine hyperplane reflections evolve by the linear reflection `reflectLinear`. -/
theorem reflectHyperplane_sub_eq_reflectLinear (ω : E) (l : ℝ) (x y : E) :
    reflectHyperplane ω l x - reflectHyperplane ω l y = reflectLinear ω (x - y) := by
  simp only [reflectHyperplane, reflectLinear, inner_sub_left]; module

@[simp] theorem inner_reflectLinear {ω : E} (hω : ‖ω‖ = 1) (v : E) :
    inner ℝ (reflectLinear ω v) ω = -inner ℝ v ω := by
  have hω2 : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  simp only [reflectLinear, inner_sub_left, real_inner_smul_left, hω2]; ring

@[simp] theorem reflectLinear_reflectLinear {ω : E} (hω : ‖ω‖ = 1) (v : E) :
    reflectLinear ω (reflectLinear ω v) = v := by
  rw [reflectLinear_def, inner_reflectLinear hω, reflectLinear_def]; module

/-- For a unit vector `ω`, `reflectLinear ω` is an involution on `E`. -/
theorem reflectLinear_involutive {ω : E} (hω : ‖ω‖ = 1) :
    Function.Involutive (reflectLinear ω) := reflectLinear_reflectLinear hω

@[simp] theorem norm_reflectLinear {ω : E} (hω : ‖ω‖ = 1) (v : E) : ‖reflectLinear ω v‖ = ‖v‖ := by
  have hsq : ‖reflectLinear ω v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [reflectLinear_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one,
      sq_abs, real_inner_smul_right]; ring
  nlinarith [norm_nonneg (reflectLinear ω v), norm_nonneg v]

/-- For a unit vector `ω`, `reflectLinear ω` is an isometry of `E`. -/
theorem isometry_reflectLinear {ω : E} (hω : ‖ω‖ = 1) : Isometry (reflectLinear ω) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← reflectLinear_sub, norm_reflectLinear hω]

@[simp] theorem inner_reflectHyperplane {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) (x : E) :
    inner ℝ (reflectHyperplane ω l x) ω = 2 * l - inner ℝ x ω := by
  have hω2 : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
  simp only [reflectHyperplane, inner_add_left, real_inner_smul_left, hω2]; ring

@[simp] theorem reflectHyperplane_reflectHyperplane {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) (x : E) :
    reflectHyperplane ω l (reflectHyperplane ω l x) = x := by
  rw [reflectHyperplane_def, inner_reflectHyperplane hω, reflectHyperplane_def]; module

/-- For a unit vector `ω`, `reflectHyperplane ω l` is an involution on `E`. -/
theorem reflectHyperplane_involutive {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) :
    Function.Involutive (reflectHyperplane ω l) := reflectHyperplane_reflectHyperplane hω l

@[simp] theorem reflectHyperplane_eq_self_iff {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) (x : E) :
    reflectHyperplane ω l x = x ↔ x ∈ movingHyperplane ω l := by
  have hωne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω
  rw [reflectHyperplane_def, add_eq_left, smul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h ↦ by rw [mem_movingHyperplane_iff]; linarith) (absurd · hωne),
    fun hx ↦ Or.inl (by rw [mem_movingHyperplane_iff] at hx; linarith)⟩

/-- For a unit vector `ω`, `reflectHyperplane ω l` is an isometry of `E`. -/
theorem isometry_reflectHyperplane {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) :
    Isometry (reflectHyperplane ω l) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear hω]

/-- Orthogonal reflection across `movingHyperplane ω l` bundled as an isometric equivalence. -/
def reflectHyperplaneIsometryEquiv (ω : E) (hω : ‖ω‖ = 1) (l : ℝ) : E ≃ᵢ E where
  toEquiv := { toFun := reflectHyperplane ω l, invFun := reflectHyperplane ω l,
               left_inv := reflectHyperplane_involutive hω l,
               right_inv := reflectHyperplane_involutive hω l }
  isometry_toFun := isometry_reflectHyperplane hω l

@[simp, grind =] theorem reflectHyperplaneIsometryEquiv_apply {ω : E} (hω : ‖ω‖ = 1) (l : ℝ)
    (x : E) : reflectHyperplaneIsometryEquiv ω hω l x = reflectHyperplane ω l x := rfl

@[simp, grind =] theorem reflectHyperplaneIsometryEquiv_symm_apply {ω : E} (hω : ‖ω‖ = 1) (l : ℝ)
    (x : E) : (reflectHyperplaneIsometryEquiv ω hω l).symm x = reflectHyperplane ω l x := rfl

/-- Reflecting `movingCap Ω ω l` across `movingHyperplane ω l` maps every cap point strictly into
the half-space `{y | ⟪y, ω⟫ < l}`. -/
theorem reflectHyperplane_maps_movingCap_to_lt {ω : E} (hω : ‖ω‖ = 1) {Ω : Set E} {l : ℝ}
    {y : E} (hy : y ∈ reflectHyperplane ω l '' movingCap Ω ω l) :
    inner ℝ y ω < l := by
  rcases hy with ⟨x, hx, rfl⟩; rw [inner_reflectHyperplane hω]; linarith [hx.2]

/-- Orthogonal reflection across `movingHyperplane ω l` maps open sets to open sets. -/
theorem isOpen_reflectHyperplane_image {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) {U : Set E}
    (hU : IsOpen U) : IsOpen (reflectHyperplane ω l '' U) :=
  (reflectHyperplaneIsometryEquiv ω hω l).toHomeomorph.isOpenMap U hU

end Reflection

/-! ### 2. Critical moving-plane position and tangency configurations -/

section CriticalPosition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The initial tangent hyperplane parameter `λ₀ = sup_{x ∈ Ω} ⟪x, ω⟫` in direction `ω`. -/
noncomputable def initialTangentParam (Ω : Set E) (ω : E) : ℝ :=
  sSup ((fun x ↦ inner ℝ x ω) '' Ω)

theorem initialTangentParam_def (Ω : Set E) (ω : E) :
    initialTangentParam Ω ω = sSup ((fun x ↦ inner ℝ x ω) '' Ω) := rfl

private theorem bddAbove_inner_image_of_isBounded {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (ω : E) : BddAbove ((fun x ↦ inner ℝ x ω) '' Ω) := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : E)
  refine ⟨R * ‖ω‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact (real_inner_le_norm x ω).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg ω))

/-- Every point of a bounded set `Ω` has signed height at most `initialTangentParam Ω ω`. -/
theorem inner_le_initialTangentParam {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (ω : E)
    {x : E} (hx : x ∈ Ω) : inner ℝ x ω ≤ initialTangentParam Ω ω :=
  le_csSup (bddAbove_inner_image_of_isBounded hΩ ω) ⟨x, hx, rfl⟩

/-- At or above `initialTangentParam Ω ω`, the moving cap of a bounded set `Ω` is empty. -/
theorem movingCap_eq_empty_of_ge_initialTangentParam {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    (ω : E) {l : ℝ} (hl : initialTangentParam Ω ω ≤ l) : movingCap Ω ω l = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    not_lt_of_ge ((inner_le_initialTangentParam hΩ ω hx.1).trans hl) hx.2

/-- For a bounded nonempty open set `Ω` in a proper inner product space and any nonzero direction
`ω`, the initial tangent hyperplane `movingHyperplane ω (initialTangentParam Ω ω)` meets the
frontier of `Ω`. -/
theorem exists_mem_frontier_movingHyperplane_initialTangentParam [ProperSpace E]
    {Ω : Set E} (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) (hΩo : IsOpen Ω)
    {ω : E} (hω : ω ≠ 0) :
    ∃ p, p ∈ frontier Ω ∧ p ∈ movingHyperplane ω (initialTangentParam Ω ω) := by
  have hcont : ContinuousOn (fun x : E ↦ inner ℝ x ω) (closure Ω) :=
    (continuous_id.inner continuous_const).continuousOn
  obtain ⟨p, hpcl, hpmax⟩ :=
    hΩb.isCompact_closure.exists_isMaxOn (hΩne.mono subset_closure) hcont
  have hge : initialTangentParam Ω ω ≤ inner ℝ p ω :=
    csSup_le (hΩne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hpmax (subset_closure hx))
  have hle : inner ℝ p ω ≤ initialTangentParam Ω ω := by
    have hcl : IsClosed {x : E | inner ℝ x ω ≤ initialTangentParam Ω ω} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact closure_minimal (fun x hx ↦ inner_le_initialTangentParam hΩb ω hx) hcl hpcl
  refine ⟨p, ⟨hpcl, fun hpint ↦ ?_⟩, le_antisymm hle hge⟩
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hΩo p (hΩo.interior_eq ▸ hpint)
  have hωpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  set t : ℝ := ε / (2 * ‖ω‖)
  have hmem : p + t • ω ∈ Ω := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hεpos (by positivity)),
      show t * ‖ω‖ = ε / 2 by dsimp [t]; field_simp [hωpos.ne']]
    linarith
  have hle' := inner_le_initialTangentParam hΩb ω hmem
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle'
  have htpos : 0 < t := div_pos hεpos (by positivity)
  have hstrict : 0 < t * ‖ω‖ ^ 2 := mul_pos htpos (sq_pos_of_pos hωpos)
  linarith

/-- The set of parameters `l` such that every moving cap at height `μ ∈ (l, λ₀)` reflects into
`Ω`. -/
def admissibleMovingParams (Ω : Set E) (ω : E) : Set ℝ :=
  {l : ℝ | ∀ μ, l < μ → μ < initialTangentParam Ω ω →
    reflectHyperplane ω μ '' movingCap Ω ω μ ⊆ Ω}

theorem admissibleMovingParams_def (Ω : Set E) (ω : E) :
    admissibleMovingParams Ω ω =
      {l : ℝ | ∀ μ, l < μ → μ < initialTangentParam Ω ω →
        reflectHyperplane ω μ '' movingCap Ω ω μ ⊆ Ω} := rfl

@[simp, grind =] theorem mem_admissibleMovingParams_iff {Ω : Set E} {ω : E} {l : ℝ} :
    l ∈ admissibleMovingParams Ω ω ↔
      ∀ μ, l < μ → μ < initialTangentParam Ω ω →
        reflectHyperplane ω μ '' movingCap Ω ω μ ⊆ Ω := Iff.rfl

/-- The critical moving-plane parameter `λ_* = inf (admissibleMovingParams Ω ω)`. -/
noncomputable def criticalMovingParam (Ω : Set E) (ω : E) : ℝ :=
  sInf (admissibleMovingParams Ω ω)

theorem criticalMovingParam_def (Ω : Set E) (ω : E) :
    criticalMovingParam Ω ω = sInf (admissibleMovingParams Ω ω) := rfl

/-- Exact initial tangent parameter of an open ball `Metric.ball c r` in unit direction `ω`. -/
theorem initialTangentParam_ball (c : E) {r : ℝ} (hr : 0 < r) {ω : E} (hω : ‖ω‖ = 1) :
    initialTangentParam (Metric.ball c r) ω = inner ℝ c ω + r := by
  have hba := bddAbove_inner_image_of_isBounded (Metric.isBounded_ball (x := c) (r := r)) ω
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨c, Metric.mem_ball_self hr⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hdiff : inner ℝ x ω - inner ℝ c ω ≤ ‖x - c‖ := by
      simpa [inner_sub_left, hω] using real_inner_le_norm (x - c) ω
    have hdist : ‖x - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    linarith
  · refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    set t : ℝ := (max 0 (a - inner ℝ c ω) + r) / 2 with ht_def
    have h0 : 0 ≤ max 0 (a - inner ℝ c ω) := le_max_left _ _
    have hmax : max 0 (a - inner ℝ c ω) < r := max_lt hr (by linarith)
    have h1 : a - inner ℝ c ω ≤ max 0 (a - inner ℝ c ω) := le_max_right _ _
    have hx : c + t • ω ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), hω, mul_one]; linarith
    have hval : inner ℝ (c + t • ω) ω = inner ℝ c ω + t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω, one_pow, mul_one]
    have hle : inner ℝ (c + t • ω) ω ≤ initialTangentParam (Metric.ball c r) ω :=
      le_csSup hba ⟨c + t • ω, hx, rfl⟩
    linarith

private theorem norm_reflectHyperplane_sub_sq {ω : E} (hω : ‖ω‖ = 1) (l : ℝ) (x c : E) :
    ‖reflectHyperplane ω l x - c‖ ^ 2 =
      ‖x - c‖ ^ 2 + 4 * (l - inner ℝ x ω) * (l - inner ℝ c ω) := by
  have heq : reflectHyperplane ω l x - c = (x - c) + (2 * (l - inner ℝ x ω)) • ω := by
    rw [reflectHyperplane_def, add_sub_right_comm]
  rw [heq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs,
    real_inner_smul_right, inner_sub_left]; ring

/-- A moving cap of `Metric.ball c r` at height `l` reflects into `Metric.ball c r` if and only
if `⟪c, ω⟫ ≤ l`. -/
theorem reflectHyperplane_movingCap_ball_subset_iff (c : E) {r l : ℝ} (hr : 0 < r)
    {ω : E} (hω : ‖ω‖ = 1) :
    reflectHyperplane ω l '' movingCap (Metric.ball c r) ω l ⊆ Metric.ball c r ↔
      inner ℝ c ω ≤ l := by
  constructor
  · intro hsub
    by_contra hlt; push Not at hlt
    set t : ℝ := max (r / 2) (r - (inner ℝ c ω - l))
    have htpos : 0 < t := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
    have htr : t < r := max_lt (half_lt_self hr) (by linarith)
    set x : E := c + t • ω
    have hx_ball : x ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, show x - c = t • ω by dsimp [x]; abel, norm_smul,
        Real.norm_eq_abs, abs_of_pos htpos, hω, mul_one]; exact htr
    have hx_inner : inner ℝ x ω = inner ℝ c ω + t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω, one_pow, mul_one]
    have hnorm_lt : ‖reflectHyperplane ω l x - c‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsub ⟨x, ⟨hx_ball, by linarith⟩, rfl⟩
    have hvec : reflectHyperplane ω l x - c = (-(2 * (inner ℝ c ω - l) + t)) • ω := by
      rw [reflectHyperplane_def, hx_inner]; dsimp [x]; module
    have hnorm_eq : ‖reflectHyperplane ω l x - c‖ = 2 * (inner ℝ c ω - l) + t := by
      rw [hvec, norm_smul, Real.norm_eq_abs, hω, mul_one, abs_neg, abs_of_pos (by linarith)]
    linarith [le_max_right (r / 2) (r - (inner ℝ c ω - l))]
  · rintro hcl _ ⟨x, ⟨hxball, hxl⟩, rfl⟩
    have hdist : ‖x - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
    have hsq := norm_reflectHyperplane_sub_sq hω l x c
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (x - c), norm_nonneg (reflectHyperplane ω l x - c)]

/-- The admissible moving parameters for `Metric.ball c r` in unit direction `ω` are precisely
`Set.Ici (inner ℝ c ω)`. -/
theorem admissibleMovingParams_ball (c : E) {r : ℝ} (hr : 0 < r) {ω : E} (hω : ‖ω‖ = 1) :
    admissibleMovingParams (Metric.ball c r) ω = Set.Ici (inner ℝ c ω) := by
  ext l
  rw [mem_admissibleMovingParams_iff, Set.mem_Ici, initialTangentParam_ball c hr hω]
  refine ⟨fun hadm ↦ by
    by_contra hlt; push Not at hlt
    set μ : ℝ := (l + inner ℝ c ω) / 2 with hμ_def
    have hle := (reflectHyperplane_movingCap_ball_subset_iff c hr hω).mp
      (hadm μ (by linarith) (by linarith))
    linarith,
    fun hcl μ hlμ _ ↦ (reflectHyperplane_movingCap_ball_subset_iff c hr hω).mpr (by linarith)⟩

/-- Exact critical moving-plane parameter of an open ball `Metric.ball c r` in unit direction `ω`:
`criticalMovingParam (Metric.ball c r) ω = inner ℝ c ω`. -/
theorem criticalMovingParam_ball (c : E) {r : ℝ} (hr : 0 < r) {ω : E} (hω : ‖ω‖ = 1) :
    criticalMovingParam (Metric.ball c r) ω = inner ℝ c ω := by
  rw [criticalMovingParam_def, admissibleMovingParams_ball c hr hω, csInf_Ici]

/-- Interior critical tangency in Alexandrov's method of moving planes: the reflected cap touches
`frontier Ω` at a point `p ∈ frontier Ω \ movingHyperplane ω l` strictly off the hyperplane. -/
def IsInteriorCriticalTangency (Ω : Set E) (ω : E) (l : ℝ) (p : E) : Prop :=
  p ∈ frontier Ω \ movingHyperplane ω l ∧ p ∈ frontier (reflectHyperplane ω l '' movingCap Ω ω l)

@[simp, grind =] theorem isInteriorCriticalTangency_iff {Ω : Set E} {ω : E} {l : ℝ} {p : E} :
    IsInteriorCriticalTangency Ω ω l p ↔
      p ∈ frontier Ω \ movingHyperplane ω l ∧
        p ∈ frontier (reflectHyperplane ω l '' movingCap Ω ω l) := Iff.rfl

/-- Boundary critical tangency in Alexandrov's method of moving planes: `frontier Ω` is orthogonal
to `movingHyperplane ω l` at `q ∈ frontier Ω ∩ movingHyperplane ω l`, expressed via a normal field
`ν` as `⟪ν q, ω⟫ = 0`. -/
def IsBoundaryCriticalTangency (Ω : Set E) (ω : E) (l : ℝ) (ν : E → E) (q : E) : Prop :=
  q ∈ frontier Ω ∩ movingHyperplane ω l ∧ inner ℝ (ν q) ω = 0

@[simp, grind =] theorem isBoundaryCriticalTangency_iff {Ω : Set E} {ω : E} {l : ℝ} {ν : E → E}
    {q : E} :
    IsBoundaryCriticalTangency Ω ω l ν q ↔
      q ∈ frontier Ω ∩ movingHyperplane ω l ∧ inner ℝ (ν q) ω = 0 := Iff.rfl

/-- Positive witness for `IsInteriorCriticalTangency` at the antipodal pole of the unit ball in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isInteriorCriticalTangency_unitBall (n : ℕ) :
    IsInteriorCriticalTangency (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace.single 0 1) 0 (-EuclideanSpace.single 0 1) := by
  set ω : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hω : ‖ω‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0
  have hfront : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =
      Metric.sphere 0 1 := frontier_ball 0 one_ne_zero
  refine ⟨⟨hfront ▸ by simp [hω], by
    rw [mem_movingHyperplane_iff, inner_neg_left, real_inner_self_eq_norm_sq, hω]; norm_num⟩,
    Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun hpint ↦ ?_⟩
  · set t : ℝ := max (1 / 2) (1 - ε / 2)
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have htlt : t < 1 := max_lt (by norm_num) (by linarith)
    have hxt : t • ω ∈ movingCap (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ω 0 :=
      ⟨by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
            hω, mul_one]; exact htlt,
       by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hω, one_pow, mul_one]; exact htpos⟩
    refine ⟨reflectHyperplane ω 0 (t • ω), ⟨t • ω, hxt, rfl⟩, ?_⟩
    have hsub : -ω - reflectHyperplane ω 0 (t • ω) = (-(1 - t)) • ω := by
      rw [reflectHyperplane_def, real_inner_smul_left, real_inner_self_eq_norm_sq, hω, one_pow,
        mul_one]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hω, mul_one, abs_neg,
      abs_of_pos (by linarith)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
  · have hsub := (reflectHyperplane_movingCap_ball_subset_iff
      (0 : EuclideanSpace ℝ (Fin (n + 1))) (l := 0) one_pos hω).mpr (by simp)
    have hlt : ‖-ω‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hsub (interior_subset hpint)
    rw [norm_neg, hω] at hlt; exact lt_irrefl 1 hlt

/-- Negative witness for `IsInteriorCriticalTangency`: the origin does not lie on the frontier of
the unit ball. -/
theorem not_isInteriorCriticalTangency_zero_unitBall (n : ℕ) :
    ¬ IsInteriorCriticalTangency (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace.single 0 1) 0 0 := fun h ↦ by
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.sphere 0 1 :=
    (frontier_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) one_ne_zero) ▸ h.1.1
  simp at h0

/-- Positive witness for `IsBoundaryCriticalTangency` on the equatorial circle/sphere of the unit
ball in `EuclideanSpace ℝ (Fin (n + 2))`. -/
theorem isBoundaryCriticalTangency_unitBall (n : ℕ) :
    IsBoundaryCriticalTangency (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace.single 0 1) 0 id (EuclideanSpace.single 1 1) := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 2))
  have hinner : inner ℝ (EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)) = 0 := horth.2 (by simp)
  exact ⟨⟨by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin (n + 2))) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]
    exact horth.1 1, hinner⟩, hinner⟩

/-- Negative witness for `IsBoundaryCriticalTangency`: the origin does not lie on the frontier of
the unit ball. -/
theorem not_isBoundaryCriticalTangency_zero_unitBall (n : ℕ) :
    ¬ IsBoundaryCriticalTangency (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace.single 0 1) 0 id 0 := fun h ↦ by
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.sphere 0 1 :=
    (frontier_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) one_ne_zero) ▸ h.1.1
  simp at h0

end CriticalPosition

/-! ### 3. Uniform interior and exterior touching-ball condition -/

section TouchingBallMetric

variable {E : Type*} [MetricSpace E]

/-- A set `Ω` satisfies the uniform touching-ball condition of radius `ρ > 0` if every boundary
point `x ∈ frontier Ω` lies on the boundary of both an interior open ball of radius `ρ` contained
in `Ω` and an exterior open ball of radius `ρ` disjoint from `Ω`. -/
def HasTouchingBallCondition (Ω : Set E) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ x ∈ frontier Ω,
    (∃ c_in, Metric.ball c_in ρ ⊆ Ω ∧ x ∈ Metric.sphere c_in ρ) ∧
    (∃ c_out, Disjoint (Metric.ball c_out ρ) Ω ∧ x ∈ Metric.sphere c_out ρ)

theorem hasTouchingBallCondition_iff {Ω : Set E} {ρ : ℝ} :
    HasTouchingBallCondition Ω ρ ↔
      0 < ρ ∧ ∀ x ∈ frontier Ω,
        (∃ c_in, Metric.ball c_in ρ ⊆ Ω ∧ x ∈ Metric.sphere c_in ρ) ∧
        (∃ c_out, Disjoint (Metric.ball c_out ρ) Ω ∧ x ∈ Metric.sphere c_out ρ) := Iff.rfl

/-- Any touching-ball radius `ρ` satisfying `HasTouchingBallCondition Ω ρ` is strictly positive. -/
theorem HasTouchingBallCondition.pos {Ω : Set E} {ρ : ℝ} (h : HasTouchingBallCondition Ω ρ) :
    0 < ρ := h.1

/-- Negative witness: no set satisfies the touching-ball condition for non-positive radius `ρ`. -/
theorem not_hasTouchingBallCondition_of_nonpos (Ω : Set E) {ρ : ℝ} (hρ : ρ ≤ 0) :
    ¬ HasTouchingBallCondition Ω ρ := fun h ↦ not_lt_of_ge hρ h.1

end TouchingBallMetric

section TouchingBallNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_inner_touching_ball_of_le {c x : E} {ρ' ρ : ℝ}
    (hρ' : 0 < ρ') (hρ'ρ : ρ' ≤ ρ) (hx : x ∈ Metric.sphere c ρ) :
    ∃ c', Metric.ball c' ρ' ⊆ Metric.ball c ρ ∧ x ∈ Metric.sphere c' ρ' := by
  have hρ : 0 < ρ := lt_of_lt_of_le hρ' hρ'ρ
  have hdist : ‖x - c‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  set c' : E := x + (ρ' / ρ) • (c - x)
  refine ⟨c', fun y hy ↦ ?_, ?_⟩
  · have hc'c : dist c' c = ρ - ρ' := by
      rw [dist_eq_norm, show c' - c = (1 - ρ' / ρ) • (x - c) by dsimp [c']; module, norm_smul,
        Real.norm_eq_abs, hdist, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hρ).mpr hρ'ρ))]
      field_simp [hρ.ne']
    rw [Metric.mem_ball]; linarith [dist_triangle y c' c, Metric.mem_ball.mp hy]
  · rw [Metric.mem_sphere, dist_eq_norm, show x - c' = (ρ' / ρ) • (x - c) by dsimp [c']; module,
      norm_smul, Real.norm_eq_abs, hdist, abs_of_pos (div_pos hρ' hρ)]
    field_simp [hρ.ne']

/-- The touching-ball condition is monotone in the radius: if it holds for `ρ`, then it holds for
every positive `ρ' ≤ ρ`. -/
theorem hasTouchingBallCondition_mono {Ω : Set E} {ρ ρ' : ℝ}
    (h : HasTouchingBallCondition Ω ρ) (hρ' : 0 < ρ') (hρ'ρ : ρ' ≤ ρ) :
    HasTouchingBallCondition Ω ρ' := by
  refine ⟨hρ', fun x hx ↦ ?_⟩
  obtain ⟨⟨c_in, hsub_in, hsp_in⟩, ⟨c_out, hdisj_out, hsp_out⟩⟩ := h.2 x hx
  obtain ⟨c_in', hball_in', hsp_in'⟩ := exists_inner_touching_ball_of_le hρ' hρ'ρ hsp_in
  obtain ⟨c_out', hball_out', hsp_out'⟩ := exists_inner_touching_ball_of_le hρ' hρ'ρ hsp_out
  exact ⟨⟨c_in', hball_in'.trans hsub_in, hsp_in'⟩,
    ⟨c_out', hdisj_out.mono_left hball_out', hsp_out'⟩⟩

/-- Any open ball `Metric.ball c r` satisfies the touching-ball condition of every radius
`0 < ρ ≤ r`. -/
theorem hasTouchingBallCondition_ball (c : E) {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    HasTouchingBallCondition (Metric.ball c r) ρ := by
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  refine ⟨hρ, fun x hx ↦ ?_⟩
  rw [frontier_ball c hr.ne'] at hx
  refine ⟨exists_inner_touching_ball_of_le hρ hρr hx, ?_⟩
  have hdist : ‖x - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  set c_out : E := x + (ρ / r) • (x - c)
  refine ⟨c_out, Set.disjoint_left.mpr fun y hy_out hy_in ↦ ?_, ?_⟩
  · have hcc : dist c c_out = r + ρ := by
      rw [dist_comm, dist_eq_norm, show c_out - c = (1 + ρ / r) • (x - c) by dsimp [c_out]; module,
        norm_smul, Real.norm_eq_abs, hdist, abs_of_pos (by positivity)]
      field_simp [hr.ne']
    have h1 : dist c y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy_in
    linarith [dist_triangle c y c_out, Metric.mem_ball.mp hy_out]
  · rw [Metric.mem_sphere, dist_eq_norm,
      show x - c_out = (-(ρ / r)) • (x - c) by dsimp [c_out]; module, norm_smul, Real.norm_eq_abs,
      hdist, abs_neg, abs_of_pos (div_pos hρ hr)]
    field_simp [hr.ne']

end TouchingBallNormed

section TouchingBallEuclidean

/-- The open unit cube `(0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 < x i ∧ x i < 1}

theorem openUnitCube_def (d : ℕ) :
    openUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i ∧ x i < 1} := rfl

@[simp, grind =] theorem mem_openUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openUnitCube d ↔ ∀ i, 0 < x i ∧ x i < 1 := Iff.rfl

/-- Negative geometric witness: for `n ≥ 1`, the open unit cube in `ℝ^{n+1}` fails the
touching-ball condition for every radius `ρ` due to its corner at the origin. -/
theorem not_hasTouchingBallCondition_unitCube (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    ¬ HasTouchingBallCondition (openUnitCube (n + 1)) ρ := by
  intro h
  have hρ : 0 < ρ := h.1
  have h0_front : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ frontier (openUnitCube (n + 1)) := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, fun h0int ↦ by
      have h0lt := (interior_subset h0int 0).1; simp at h0lt⟩
    have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set δ : ℝ := min (1 / 2) (ε / (2 * ((n + 1 : ℕ) : ℝ)))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    set y : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ δ)
    refine ⟨y, fun _ ↦ ⟨hδpos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, ?_⟩
    have hsq : ‖y‖ ^ 2 = ((n + 1 : ℕ) : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [y]
    have hbound : ((n + 1 : ℕ) : ℝ) * δ ≤ ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (ε / (2 * ((n + 1 : ℕ) : ℝ))))
        hn1pos.le
      have h2 : ((n + 1 : ℕ) : ℝ) * (ε / (2 * ((n + 1 : ℕ) : ℝ))) = ε / 2 := by
        field_simp [hn1pos.ne']
      linarith
    have h1le : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hsq1 : ((n + 1 : ℕ) : ℝ) * δ ^ 2 ≤ (((n + 1 : ℕ) : ℝ) * δ) ^ 2 := by
      nlinarith [sq_nonneg δ]
    have hsq2 : (((n + 1 : ℕ) : ℝ) * δ) ^ 2 ≤ (ε / 2) ^ 2 := by
      nlinarith [mul_nonneg hn1pos.le hδpos.le]
    rw [dist_zero_left]; nlinarith [norm_nonneg y]
  obtain ⟨⟨c, hsub, hsp⟩, _⟩ := h.2 0 h0_front
  have hc_norm : ‖c‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_left] using hsp
  have hc_cube : c ∈ openUnitCube (n + 1) := hsub (Metric.mem_ball_self hρ)
  have hcoord : ∀ i : Fin (n + 1), ρ ≤ c i := fun i ↦ by
    by_contra hlt; push Not at hlt
    set y : EuclideanSpace ℝ (Fin (n + 1)) := c - c i • EuclideanSpace.single i 1
    have hy_ball : y ∈ Metric.ball c ρ := by
      have he1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 i
      rw [Metric.mem_ball, dist_eq_norm, show y - c = -(c i • EuclideanSpace.single i 1) by
        dsimp [y]; abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hc_cube i).1,
        he1, mul_one]; exact hlt
    linarith [(hsub hy_ball i).1, show y i = 0 by simp [y]]
  have hsum_ge : ((n + 1 : ℕ) : ℝ) * ρ ^ 2 ≤ ∑ i : Fin (n + 1), (c i) ^ 2 := by
    calc ((n + 1 : ℕ) : ℝ) * ρ ^ 2 = ∑ _i : Fin (n + 1), ρ ^ 2 := by simp
      _ ≤ ∑ i : Fin (n + 1), (c i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by nlinarith [hcoord i]
  have hsum_eq : ∑ i : Fin (n + 1), (c i) ^ 2 = ρ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hc_norm]
  have hn2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  nlinarith [sq_pos_of_pos hρ]

end TouchingBallEuclidean

/-! ### 4. Oscillation and the Euclidean graph mean curvature operator -/

section OscillationAndGraphMC

/-- The oscillation `sup_{x ∈ S} H(x) - inf_{x ∈ S} H(x)` of a real-valued function `H` on `S`. -/
noncomputable def oscillationOn {α : Type*} (H : α → ℝ) (S : Set α) : ℝ :=
  sSup (H '' S) - sInf (H '' S)

theorem oscillationOn_def {α : Type*} (H : α → ℝ) (S : Set α) :
    oscillationOn H S = sSup (H '' S) - sInf (H '' S) := rfl

/-- On a nonempty set `S` where `H` is bounded above and below, `oscillationOn H S ≥ 0`. -/
theorem oscillationOn_nonneg {α : Type*} {H : α → ℝ} {S : Set α}
    (hS : S.Nonempty) (hba : BddAbove (H '' S)) (hbb : BddBelow (H '' S)) :
    0 ≤ oscillationOn H S :=
  let ⟨x₀, hx₀⟩ := hS
  sub_nonneg.mpr ((csInf_le hbb ⟨x₀, hx₀, rfl⟩).trans (le_csSup hba ⟨x₀, hx₀, rfl⟩))

/-- On a nonempty set `S` where `H` is bounded above and below, `oscillationOn H S = 0` iff `H` is
constant on `S`. -/
theorem oscillationOn_eq_zero_iff {α : Type*} {H : α → ℝ} {S : Set α}
    (hS : S.Nonempty) (hba : BddAbove (H '' S)) (hbb : BddBelow (H '' S)) :
    oscillationOn H S = 0 ↔ ∃ c : ℝ, ∀ x ∈ S, H x = c := by
  refine ⟨fun h0 ↦ ⟨sSup (H '' S), fun x hx ↦ le_antisymm (le_csSup hba ⟨x, hx, rfl⟩) ?_⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [sub_eq_zero.mp h0]; exact csInf_le hbb ⟨x, hx, rfl⟩
  have himg : H '' S = {c} := Set.ext fun y ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hc x hx,
    fun hy ↦ let ⟨x₀, hx₀⟩ := hS; ⟨x₀, hx₀, (hc x₀ hx₀).trans hy.symm⟩⟩
  rw [oscillationOn_def, himg, csSup_singleton, csInf_singleton, sub_self]

/-- A constant function has zero oscillation on any nonempty set `S`. -/
theorem oscillationOn_const {α : Type*} (c : ℝ) {S : Set α} (hS : S.Nonempty) :
    oscillationOn (fun _ ↦ c) S = 0 :=
  (oscillationOn_eq_zero_iff hS ⟨c, by rintro _ ⟨_, _, rfl⟩; rfl⟩
    ⟨c, by rintro _ ⟨_, _, rfl⟩; rfl⟩).mpr ⟨c, fun _ _ ↦ rfl⟩

/-- Pairwise differences of a bounded function `H` on `S` are bounded by `oscillationOn H S`. -/
theorem abs_sub_le_oscillationOn {α : Type*} {H : α → ℝ} {S : Set α}
    (hba : BddAbove (H '' S)) (hbb : BddBelow (H '' S)) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    |H x - H y| ≤ oscillationOn H S := by
  rw [oscillationOn_def, abs_sub_le_iff]
  exact ⟨sub_le_sub (le_csSup hba ⟨x, hx, rfl⟩) (csInf_le hbb ⟨y, hy, rfl⟩),
    sub_le_sub (le_csSup hba ⟨y, hy, rfl⟩) (csInf_le hbb ⟨x, hx, rfl⟩)⟩

/-- Negating a function leaves `oscillationOn` unchanged. -/
theorem oscillationOn_neg {α : Type*} (H : α → ℝ) (S : Set α) :
    oscillationOn (fun x ↦ -H x) S = oscillationOn H S := by
  have himg : (fun x ↦ -H x) '' S = -(H '' S) := by ext y; simp [Set.mem_neg, neg_eq_iff_eq_neg]
  rw [oscillationOn_def, himg, Real.sSup_neg, Real.sInf_neg, oscillationOn_def]; ring

/-- Scaling homogeneity of oscillation: `osc(c · H, S) = |c| · osc(H, S)` for any `c : ℝ`. -/
theorem oscillationOn_const_mul {α : Type*} (c : ℝ) (H : α → ℝ) (S : Set α) :
    oscillationOn (fun x ↦ c * H x) S = |c| * oscillationOn H S := by
  have hnonneg : ∀ a : ℝ, 0 ≤ a → oscillationOn (fun x ↦ a * H x) S = a * oscillationOn H S := by
    intro a ha
    have himg : (fun x ↦ a * H x) '' S = a • (H '' S) := by ext y; simp [Set.mem_smul_set]
    rw [oscillationOn_def, himg, Real.sSup_smul_of_nonneg ha (H '' S),
      Real.sInf_smul_of_nonneg ha (H '' S), oscillationOn_def, smul_eq_mul, smul_eq_mul, mul_sub]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact hnonneg c hc
  · rw [show (fun x ↦ c * H x) = fun x ↦ -((-c) * H x) by ext x; ring, oscillationOn_neg,
      hnonneg (-c) (neg_nonneg.mpr hc), abs_of_nonpos hc]

/-- The divergence-form Euclidean graph mean curvature operator
`ℒ(u)(x) = div (∇u / √(1 + |∇u|²))(x)`, equal to `n H` for a graph over `ℝⁿ` of normalized mean
curvature `H` (unnormalized scalar mean curvature `n H`). -/
noncomputable def graphMeanCurvatureOp {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ (Real.sqrt (1 + ‖gradient u y‖ ^ 2))⁻¹ • gradient u y) x
    (EuclideanSpace.single i 1) i

theorem graphMeanCurvatureOp_def {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphMeanCurvatureOp u x = ∑ i : Fin n,
      fderiv ℝ (fun y ↦ (Real.sqrt (1 + ‖gradient u y‖ ^ 2))⁻¹ • gradient u y) x
        (EuclideanSpace.single i 1) i := rfl

/-- Constant functions have zero graph mean curvature. -/
theorem graphMeanCurvatureOp_const {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    graphMeanCurvatureOp (fun _ ↦ c) x = 0 := by
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 := by ext y; simp
  simp [graphMeanCurvatureOp_def, hgrad]

/-- Affine functions (hyperplanes) have zero graph mean curvature. -/
theorem graphMeanCurvatureOp_affine {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    graphMeanCurvatureOp (fun y ↦ inner ℝ a y + c) x = 0 := by
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin n), gradient (fun z ↦ inner ℝ a z + c) y = a := fun y ↦
    by simpa using ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a).hasFDerivAt.add_const
      c (x := y)).hasGradientAt.gradient
  simp [graphMeanCurvatureOp_def, hgrad]

private theorem hasGradientAt_lowerHemisphere {n : ℕ} {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < r) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -Real.sqrt (r ^ 2 - ‖z‖ ^ 2))
      ((Real.sqrt (r ^ 2 - ‖y‖ ^ 2))⁻¹ • y) y := by
  have hspos : 0 < r ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hsqrtpos : 0 < Real.sqrt (r ^ 2 - ‖y‖ ^ 2) := Real.sqrt_pos.mpr hspos
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y) y := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℝ z z) _ y :=
      (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℝ z z) = fun z ↦ ‖z‖ ^ 2 from
      funext real_inner_self_eq_norm_sq] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      id_eq, smul_eq_mul, real_inner_comm y v]; ring
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ r ^ 2 - ‖z‖ ^ 2)
      (-((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y)) y :=
    ((hasFDerivAt_const (r ^ 2) y).sub hnorm_sq).congr_fderiv (by simp)
  have hneg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -Real.sqrt (r ^ 2 - ‖z‖ ^ 2))
      (-((1 / (2 * Real.sqrt (r ^ 2 - ‖y‖ ^ 2))) •
        (-((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y)))) y :=
    ((Real.hasDerivAt_sqrt hspos.ne').comp_hasFDerivAt y hsub).neg
  rw [hasGradientAt_iff_hasFDerivAt]; refine hneg.congr_fderiv ?_; ext v
  simp only [neg_apply, smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_eq_mul]; field_simp [hsqrtpos.ne']

/-- Exact evaluation of `graphMeanCurvatureOp` on the lower hemisphere of radius `r > 0`:
for every `x` with `‖x‖ < r`, `ℒ(-√(r² - |y|²))(x) = n / r`, matching `ℒ(u) = n H` with
normalized sphere mean curvature `H = 1 / r`. -/
theorem graphMeanCurvatureOp_lowerHemisphere {n : ℕ} {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < r) :
    graphMeanCurvatureOp (fun y ↦ -Real.sqrt (r ^ 2 - ‖y‖ ^ 2)) x = (n : ℝ) / r := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -Real.sqrt (r ^ 2 - ‖y‖ ^ 2)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (Real.sqrt (1 + ‖gradient u y‖ ^ 2))⁻¹ • gradient u y
  have heq_ball : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, F y = r⁻¹ • y := fun y hy ↦ by
    have hy' : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hspos : 0 < r ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    have hsqrtpos : 0 < Real.sqrt (r ^ 2 - ‖y‖ ^ 2) := Real.sqrt_pos.mpr hspos
    have hgy : gradient u y = (Real.sqrt (r ^ 2 - ‖y‖ ^ 2))⁻¹ • y :=
      (hasGradientAt_lowerHemisphere hr hy').gradient
    have hgnorm : 1 + ‖gradient u y‖ ^ 2 = r ^ 2 / (r ^ 2 - ‖y‖ ^ 2) := by
      rw [hgy, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrtpos), mul_pow, inv_pow,
        Real.sq_sqrt hspos.le]; field_simp [hspos.ne']; ring
    have hdenom : Real.sqrt (1 + ‖gradient u y‖ ^ 2) = r / Real.sqrt (r ^ 2 - ‖y‖ ^ 2) := by
      rw [hgnorm, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
    dsimp [F]; rw [hdenom, hgy, smul_smul, inv_div]; congr 1; field_simp [hr.ne', hsqrtpos.ne']
  have hev : F =ᶠ[𝓝 x] fun y ↦ r⁻¹ • y := Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)) heq_ball
  have hfderiv : fderiv ℝ F x = r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hev.fderiv_eq]; exact ((hasFDerivAt_id x).const_smul r⁻¹).fderiv
  rw [graphMeanCurvatureOp_def]
  change ∑ i : Fin n, fderiv ℝ F x (EuclideanSpace.single i 1) i = (n : ℝ) / r
  rw [hfderiv]; simp [div_eq_mul_inv]

end OscillationAndGraphMC

/-! ### 5. Coordinate reflections, approximate center, and central inversion -/

section CoordinateReflections

/-- The coordinate center `𝒪 = (l 0, ..., l (d - 1))` obtained by intersecting the `d` coordinate
hyperplanes `movingHyperplane (EuclideanSpace.single i 1) (l i)`. -/
def coordCenter {d : ℕ} (l : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 l

theorem coordCenter_def {d : ℕ} (l : Fin d → ℝ) : coordCenter l = WithLp.toLp 2 l := rfl

@[simp, grind =] theorem coordCenter_apply {d : ℕ} (l : Fin d → ℝ) (i : Fin d) :
    coordCenter l i = l i := rfl

/-- The intersection of the `d` coordinate hyperplanes `{x | x_i = l_i}` is the singleton
`{coordCenter l}`. -/
theorem mem_iInter_coordHyperplanes_iff {d : ℕ} (l : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ ⋂ i : Fin d, movingHyperplane (EuclideanSpace.single i 1) (l i) ↔
      x = coordCenter l := by
  simp only [Set.mem_iInter, mem_movingHyperplane_iff, EuclideanSpace.inner_single_right, one_mul,
    RCLike.conj_to_real]
  exact ⟨fun h ↦ by ext i; exact h i, by rintro rfl i; rfl⟩

/-- Composition of the `d` coordinate hyperplane reflections across
`movingHyperplane (EuclideanSpace.single i 1) (l i)`. -/
noncomputable def coordReflectionComp {d : ℕ} (l : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  (List.finRange d).foldr
    (fun i acc x ↦ reflectHyperplane (EuclideanSpace.single i 1) (l i) (acc x)) id

theorem coordReflectionComp_def {d : ℕ} (l : Fin d → ℝ) :
    coordReflectionComp l =
      (List.finRange d).foldr
        (fun i acc x ↦ reflectHyperplane (EuclideanSpace.single i 1) (l i) (acc x)) id := rfl

private theorem reflectHyperplane_single_apply {d : ℕ} (i j : Fin d) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reflectHyperplane (EuclideanSpace.single i 1) a x j =
      if j = i then 2 * a - x i else x j := by
  rw [reflectHyperplane_def, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  by_cases hji : j = i
  · subst hji; simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]; ring
  · simp [EuclideanSpace.single, hji]

private theorem foldr_reflectHyperplane_apply {d : ℕ} (l : Fin d → ℝ) :
    ∀ (L : List (Fin d)), L.Nodup →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin d),
        (L.foldr (fun i acc y ↦ reflectHyperplane (EuclideanSpace.single i 1) (l i) (acc y))
          id x) j = if j ∈ L then 2 * l j - x j else x j
  | [], _, _, _ => by simp
  | i :: L', hnd, x, j => by
    rw [List.nodup_cons] at hnd
    have hih := foldr_reflectHyperplane_apply l L' hnd.2 x
    simp only [List.foldr_cons, reflectHyperplane_single_apply, List.mem_cons]
    by_cases hji : j = i
    · subst hji; simp [hih j, hnd.1]
    · simp [hji, hih j]

/-- Composing the `d` coordinate reflections produces the central inversion `x ↦ 2 𝒪 - x` about
`coordCenter l`. -/
theorem coordReflectionComp_eq_pointReflection {d : ℕ} (l : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordReflectionComp l x = (2 : ℝ) • coordCenter l - x := by
  ext j
  rw [coordReflectionComp_def,
    foldr_reflectHyperplane_apply l (List.finRange d) (List.nodup_finRange d) x j]
  simp [List.mem_finRange]

@[simp, grind =] theorem coordReflectionComp_coordReflectionComp {d : ℕ} (l : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordReflectionComp l (coordReflectionComp l x) = x := by
  rw [coordReflectionComp_eq_pointReflection, coordReflectionComp_eq_pointReflection]; abel

/-- `coordReflectionComp l` is an involution on `EuclideanSpace ℝ (Fin d)`. -/
theorem coordReflectionComp_involutive {d : ℕ} (l : Fin d → ℝ) :
    Function.Involutive (coordReflectionComp l) := coordReflectionComp_coordReflectionComp l

/-- `coordReflectionComp l` is an isometry of `EuclideanSpace ℝ (Fin d)`. -/
theorem isometry_coordReflectionComp {d : ℕ} (l : Fin d → ℝ) :
    Isometry (coordReflectionComp l) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [coordReflectionComp_eq_pointReflection, coordReflectionComp_eq_pointReflection,
      dist_eq_norm, dist_eq_norm,
      show (2 : ℝ) • coordCenter l - x - ((2 : ℝ) • coordCenter l - y) = -(x - y) by abel,
      norm_neg]

@[simp] theorem coordReflectionComp_eq_self_iff {d : ℕ} (l : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : coordReflectionComp l x = x ↔ x = coordCenter l := by
  rw [coordReflectionComp_eq_pointReflection]
  refine ⟨fun h ↦ ?_, by rintro rfl; module⟩
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
  simp only [PiLp.sub_apply, PiLp.smul_apply, coordCenter_apply, smul_eq_mul] at hi
  change x.ofLp i = l i; linarith

/-- The distance between `coordReflectionComp l x` and `x` equals `2 * dist x (coordCenter l)`. -/
theorem dist_coordReflectionComp_self {d : ℕ} (l : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dist (coordReflectionComp l x) x = 2 * dist x (coordCenter l) := by
  rw [coordReflectionComp_eq_pointReflection, dist_eq_norm, dist_eq_norm,
    show (2 : ℝ) • coordCenter l - x - x = (-2 : ℝ) • (x - coordCenter l) by module,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]

private theorem reflectLinear_single_apply {d : ℕ} (i j : Fin d)
    (v : EuclideanSpace ℝ (Fin d)) :
    reflectLinear (EuclideanSpace.single i 1) v j = if j = i then -v i else v j := by
  rw [reflectLinear_def, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  by_cases hji : j = i
  · subst hji; simp only [PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]; ring
  · simp [EuclideanSpace.single, hji]

private theorem foldr_reflectLinear_apply {d : ℕ} :
    ∀ (L : List (Fin d)), L.Nodup → ∀ (v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (L.foldr (fun i acc w ↦ reflectLinear (EuclideanSpace.single i 1) (acc w)) id v) j =
        if j ∈ L then -v j else v j
  | [], _, _, _ => by simp
  | i :: L', hnd, v, j => by
    rw [List.nodup_cons] at hnd
    have hih := foldr_reflectLinear_apply L' hnd.2 v
    simp only [List.foldr_cons, reflectLinear_single_apply, List.mem_cons]
    by_cases hji : j = i
    · subst hji; simp [hih j, hnd.1]
    · simp [hji, hih j]

private theorem foldr_approx_symmetry {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (l : Fin d → ℝ) (ε : ℝ)
    (hdir : ∀ i : Fin d, ∀ x ∈ S, ∃ y ∈ S,
      dist (reflectHyperplane (EuclideanSpace.single i 1) (l i) x) y +
        dist (reflectLinear (EuclideanSpace.single i 1) (ν x)) (ν y) ≤ ε) :
    ∀ (L : List (Fin d)), ∀ p ∈ S, ∃ q ∈ S,
      dist (L.foldr (fun i acc x ↦ reflectHyperplane (EuclideanSpace.single i 1) (l i) (acc x))
          id p) q +
        dist (L.foldr (fun i acc v ↦ reflectLinear (EuclideanSpace.single i 1) (acc v))
          id (ν p)) (ν q) ≤ (L.length : ℝ) * ε
  | [], p, hp => ⟨p, hp, by simp⟩
  | i :: L', p, hp => by
    obtain ⟨q', hq'S, hq'⟩ := foldr_approx_symmetry S ν l ε hdir L' p hp
    obtain ⟨q, hqS, hq⟩ := hdir i q' hq'S
    have he1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 i
    let p' := L'.foldr (fun k acc x ↦ reflectHyperplane (EuclideanSpace.single k 1) (l k) (acc x))
      id p
    let v' := L'.foldr (fun k acc w ↦ reflectLinear (EuclideanSpace.single k 1) (acc w)) id (ν p)
    have htri1 := dist_triangle (reflectHyperplane (EuclideanSpace.single i 1) (l i) p')
      (reflectHyperplane (EuclideanSpace.single i 1) (l i) q') q
    have htri2 := dist_triangle (reflectLinear (EuclideanSpace.single i 1) v')
      (reflectLinear (EuclideanSpace.single i 1) (ν q')) (ν q)
    rw [(isometry_reflectHyperplane he1 (l i)).dist_eq p' q'] at htri1
    rw [(isometry_reflectLinear he1).dist_eq v' (ν q')] at htri2
    refine ⟨q, hqS, ?_⟩
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith

/-- Iterating directional approximate reflection symmetry across all `d` coordinate directions
yields quantitative approximate central symmetry about `coordCenter l` with factor `d`: for every
`p ∈ S`, there exists `q ∈ S` such that `dist (coordReflectionComp l p) q + dist (ν q) (-ν p) ≤
d * ε`. -/
theorem approximate_central_symmetry_of_coord_reflections {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (l : Fin d → ℝ) (ε : ℝ)
    (hdir : ∀ i : Fin d, ∀ x ∈ S, ∃ y ∈ S,
      dist (reflectHyperplane (EuclideanSpace.single i 1) (l i) x) y +
        dist (reflectLinear (EuclideanSpace.single i 1) (ν x)) (ν y) ≤ ε)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) :
    ∃ q ∈ S, dist (coordReflectionComp l p) q + dist (ν q) (-ν p) ≤ (d : ℝ) * ε := by
  obtain ⟨q, hqS, hq⟩ := foldr_approx_symmetry S ν l ε hdir (List.finRange d) p hp
  have hneg : (List.finRange d).foldr
      (fun i acc w ↦ reflectLinear (EuclideanSpace.single i 1) (acc w)) id (ν p) = -ν p := by
    ext j; rw [foldr_reflectLinear_apply (List.finRange d) (List.nodup_finRange d) (ν p) j]
    simp [List.mem_finRange]
  rw [← coordReflectionComp_def, hneg, List.length_finRange, dist_comm (-ν p) (ν q)] at hq
  exact ⟨q, hqS, hq⟩

/-- Positive witness for `approximate_central_symmetry_of_coord_reflections`: the unit sphere in
`ℝ^{n+1}` with outward unit normal `ν = id` and `l = 0` satisfies exact coordinate reflection
symmetry (`ε = 0`). -/
theorem approximate_central_symmetry_unitSphere (n : ℕ)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ Metric.sphere 0 1) :
    ∃ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      dist (coordReflectionComp (fun _ ↦ 0) p) q + dist q (-p) ≤ 0 := by
  have hdir : ∀ i : Fin (n + 1), ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∃ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        dist (reflectHyperplane (EuclideanSpace.single i 1) 0 x) y +
          dist (reflectLinear (EuclideanSpace.single i 1) x) y ≤ 0 := fun i x hx ↦ by
    have he1 : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 i
    have hrefl_eq : reflectHyperplane (EuclideanSpace.single i 1) 0 x =
        reflectLinear (EuclideanSpace.single i 1) x := by
      rw [reflectHyperplane_def, reflectLinear_def]; module
    refine ⟨reflectLinear (EuclideanSpace.single i 1) x, ?_, by simp [hrefl_eq]⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_reflectLinear he1]
    simpa [Metric.mem_sphere, dist_zero_right] using hx
  simpa using approximate_central_symmetry_of_coord_reflections
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) id (fun _ ↦ 0) 0 hdir hp

end CoordinateReflections

end HypersurfaceRigidity
