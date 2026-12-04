module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Surface Panels and Discrete Boundary Force Quadrature

Orthonormal 2D boundary frames, discrete surface panels, closed-polygon panelizations, and
discrete boundary force, drag, and lift quadrature on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Quadrature.unitTangent2D`, `Quadrature.unitTangent2D_def`, `Quadrature.unitTangent2D_zero`,
  `Quadrature.unitTangent2D_one`, `Quadrature.norm_unitTangent2D`.
- `Quadrature.leftUnitNormal2D`, `Quadrature.leftUnitNormal2D_def`,
  `Quadrature.leftUnitNormal2D_zero`, `Quadrature.leftUnitNormal2D_one`,
  `Quadrature.norm_leftUnitNormal2D`, `Quadrature.inner_unitTangent2D_leftUnitNormal2D`.
- `Quadrature.rightUnitNormal2D`, `Quadrature.rightUnitNormal2D_def`,
  `Quadrature.rightUnitNormal2D_zero`, `Quadrature.rightUnitNormal2D_one`,
  `Quadrature.norm_rightUnitNormal2D`, `Quadrature.inner_unitTangent2D_rightUnitNormal2D`.
- `Quadrature.SurfacePanel`, `Quadrature.segmentPanel`, `Quadrature.segmentPanel_ds`,
  `Quadrature.segmentPanel_midpoint`, `Quadrature.segmentPanel_ds_smul_normal`,
  `Quadrature.cyclicNext`, `Quadrature.cyclicNext_def`, `Quadrature.closedPolygonPanels`,
  `Quadrature.closedPolygonPanels_def`, `Quadrature.closedPolygonPanels_apply`.
- `Quadrature.boundaryForce`, `Quadrature.boundaryForce_def`, `Quadrature.boundaryDrag`,
  `Quadrature.boundaryDrag_def`, `Quadrature.boundaryLift`, `Quadrature.boundaryLift_def`.
- `Quadrature.boundaryForce_uniform_pressure_eq_zero`,
  `Quadrature.boundaryLift_symm_paired_eq_zero`,
  `Quadrature.boundaryLift_pos_of_lower_over_upper_pressure`,
  `Quadrature.exists_surfacePanel_contour_witness`.
-/

public section

noncomputable section

namespace Quadrature

/-! ### 1. Planar Orthonormal Surface Frames -/

private lemma norm_fin2_sq_add_sq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma finset_sum_fin2_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    (∑ k ∈ s, f k) c = ∑ k ∈ s, f k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Planar unit tangent vector `!₂[Real.cos θ, Real.sin θ]` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitTangent2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `Quadrature.unitTangent2D`. -/
theorem unitTangent2D_def (θ : ℝ) : unitTangent2D θ = !₂[Real.cos θ, Real.sin θ] := by rfl

/-- First coordinate of `Quadrature.unitTangent2D θ`. -/
@[simp] theorem unitTangent2D_zero (θ : ℝ) : unitTangent2D θ 0 = Real.cos θ := by rfl

/-- Second coordinate of `Quadrature.unitTangent2D θ`. -/
@[simp] theorem unitTangent2D_one (θ : ℝ) : unitTangent2D θ 1 = Real.sin θ := by rfl

/-- Unit Euclidean norm of `Quadrature.unitTangent2D θ`. -/
@[simp] theorem norm_unitTangent2D (θ : ℝ) : ‖unitTangent2D θ‖ = 1 := by
  rw [unitTangent2D_def, norm_fin2_sq_add_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Planar left-hand unit normal vector `!₂[-Real.sin θ, Real.cos θ]` in
`EuclideanSpace ℝ (Fin 2)`. -/
def leftUnitNormal2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `Quadrature.leftUnitNormal2D`. -/
theorem leftUnitNormal2D_def (θ : ℝ) : leftUnitNormal2D θ = !₂[-Real.sin θ, Real.cos θ] := by rfl

/-- First coordinate of `Quadrature.leftUnitNormal2D θ`. -/
@[simp] theorem leftUnitNormal2D_zero (θ : ℝ) : leftUnitNormal2D θ 0 = -Real.sin θ := by rfl

/-- Second coordinate of `Quadrature.leftUnitNormal2D θ`. -/
@[simp] theorem leftUnitNormal2D_one (θ : ℝ) : leftUnitNormal2D θ 1 = Real.cos θ := by rfl

/-- Unit Euclidean norm of `Quadrature.leftUnitNormal2D θ`. -/
@[simp] theorem norm_leftUnitNormal2D (θ : ℝ) : ‖leftUnitNormal2D θ‖ = 1 := by
  rw [leftUnitNormal2D_def, norm_fin2_sq_add_sq]
  have h : (-Real.sin θ) ^ 2 + Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h, Real.sqrt_one]

/-- Orthogonality of `Quadrature.unitTangent2D θ` and `Quadrature.leftUnitNormal2D θ`. -/
@[simp] theorem inner_unitTangent2D_leftUnitNormal2D (θ : ℝ) :
    inner ℝ (unitTangent2D θ) (leftUnitNormal2D θ) = 0 := by
  rw [inner_fin2_eq, unitTangent2D_zero, unitTangent2D_one,
    leftUnitNormal2D_zero, leftUnitNormal2D_one]
  ring

/-- Planar right-hand unit normal vector `!₂[Real.sin θ, -Real.cos θ]` in
`EuclideanSpace ℝ (Fin 2)`. -/
def rightUnitNormal2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.sin θ, -Real.cos θ]

/-- Definitional unfolding of `Quadrature.rightUnitNormal2D`. -/
theorem rightUnitNormal2D_def (θ : ℝ) : rightUnitNormal2D θ = !₂[Real.sin θ, -Real.cos θ] := by rfl

/-- First coordinate of `Quadrature.rightUnitNormal2D θ`. -/
@[simp] theorem rightUnitNormal2D_zero (θ : ℝ) : rightUnitNormal2D θ 0 = Real.sin θ := by rfl

/-- Second coordinate of `Quadrature.rightUnitNormal2D θ`. -/
@[simp] theorem rightUnitNormal2D_one (θ : ℝ) : rightUnitNormal2D θ 1 = -Real.cos θ := by rfl

/-- Unit Euclidean norm of `Quadrature.rightUnitNormal2D θ`. -/
@[simp] theorem norm_rightUnitNormal2D (θ : ℝ) : ‖rightUnitNormal2D θ‖ = 1 := by
  rw [rightUnitNormal2D_def, norm_fin2_sq_add_sq]
  have h : Real.sin θ ^ 2 + (-Real.cos θ) ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h, Real.sqrt_one]

/-- Orthogonality of `Quadrature.unitTangent2D θ` and `Quadrature.rightUnitNormal2D θ`. -/
@[simp] theorem inner_unitTangent2D_rightUnitNormal2D (θ : ℝ) :
    inner ℝ (unitTangent2D θ) (rightUnitNormal2D θ) = 0 := by
  rw [inner_fin2_eq, unitTangent2D_zero, unitTangent2D_one,
    rightUnitNormal2D_zero, rightUnitNormal2D_one]
  ring

/-! ### 2. Discrete Surface Panels and Closed Polygonal Contours -/

/-- Discrete planar boundary surface panel in `EuclideanSpace ℝ (Fin 2)`, equipped with
collocation `midpoint`, unit `normal`, unit `tangent`, nonnegative arc-length weight `ds`,
and frame orthonormality invariants. -/
@[ext]
structure SurfacePanel where
  /-- Panel collocation midpoint in `ℝ²`. -/
  midpoint : EuclideanSpace ℝ (Fin 2)
  /-- Unit normal vector at the panel midpoint. -/
  normal : EuclideanSpace ℝ (Fin 2)
  /-- Unit tangent vector at the panel midpoint. -/
  tangent : EuclideanSpace ℝ (Fin 2)
  /-- Panel arc-length quadrature weight. -/
  ds : ℝ
  /-- Nonnegativity of the panel arc-length weight. -/
  ds_nonneg : 0 ≤ ds
  /-- Unit-norm invariant of the panel normal vector. -/
  norm_normal : ‖normal‖ = 1
  /-- Unit-norm invariant of the panel tangent vector. -/
  norm_tangent : ‖tangent‖ = 1
  /-- Orthogonality of the panel normal and tangent vectors. -/
  ortho : inner ℝ normal tangent = 0

private lemma norm_quarter_turn_sub (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) :
    ‖(!₂[p₁ 1 - p₀ 1, p₀ 0 - p₁ 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖p₁ - p₀‖ := by
  rw [norm_fin2_sq_add_sq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  congr 1; ring

/-- Discrete `Quadrature.SurfacePanel` induced by a non-degenerate oriented line segment from
`p₀` to `p₁` (`p₀ ≠ p₁`). -/
def segmentPanel (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (hne : p₀ ≠ p₁) : SurfacePanel where
  midpoint := ((2 : ℝ)⁻¹) • (p₀ + p₁)
  normal := ‖p₁ - p₀‖⁻¹ • !₂[p₁ 1 - p₀ 1, p₀ 0 - p₁ 0]
  tangent := ‖p₁ - p₀‖⁻¹ • (p₁ - p₀)
  ds := ‖p₁ - p₀‖
  ds_nonneg := norm_nonneg (p₁ - p₀)
  norm_normal := by
    have hpos : 0 < ‖p₁ - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_quarter_turn_sub,
      inv_mul_cancel₀ hpos.ne']
  norm_tangent := by
    have hpos : 0 < ‖p₁ - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  ortho := by
    rw [real_inner_smul_left, inner_smul_right, inner_fin2_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    ring

/-- Arc-length weight of `Quadrature.segmentPanel p₀ p₁ hne`. -/
@[simp] theorem segmentPanel_ds (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (hne : p₀ ≠ p₁) :
    (segmentPanel p₀ p₁ hne).ds = ‖p₁ - p₀‖ := by rfl

/-- Collocation midpoint of `Quadrature.segmentPanel p₀ p₁ hne`. -/
@[simp] theorem segmentPanel_midpoint (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (hne : p₀ ≠ p₁) :
    (segmentPanel p₀ p₁ hne).midpoint = ((2 : ℝ)⁻¹) • (p₀ + p₁) := by rfl

/-- Length-weighted outward normal vector `ds • normal` of
`Quadrature.segmentPanel p₀ p₁ hne`. -/
theorem segmentPanel_ds_smul_normal (p₀ p₁ : EuclideanSpace ℝ (Fin 2)) (hne : p₀ ≠ p₁) :
    (segmentPanel p₀ p₁ hne).ds • (segmentPanel p₀ p₁ hne).normal =
      !₂[p₁ 1 - p₀ 1, p₀ 0 - p₁ 0] := by
  have hne_norm : ‖p₁ - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  change ‖p₁ - p₀‖ • (‖p₁ - p₀‖⁻¹ • !₂[p₁ 1 - p₀ 1, p₀ 0 - p₁ 0]) = _
  rw [smul_smul, mul_inv_cancel₀ hne_norm, one_smul]

/-- Cyclic successor index `k + 1` on `Fin (N + 1)`. -/
def cyclicNext (N : ℕ) (k : Fin (N + 1)) : Fin (N + 1) := k + 1

/-- Definitional unfolding of `Quadrature.cyclicNext`. -/
theorem cyclicNext_def (N : ℕ) (k : Fin (N + 1)) : cyclicNext N k = k + 1 := by rfl

/-- Closed polygonal panel discretization induced by `N + 1` vertices `pts` with non-zero
cyclic edges `pts k ≠ pts (cyclicNext N k)`. -/
def closedPolygonPanels {N : ℕ} (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin (N + 1), pts k ≠ pts (cyclicNext N k)) :
    Fin (N + 1) → SurfacePanel :=
  fun k ↦ segmentPanel (pts k) (pts (cyclicNext N k)) (hne k)

/-- Definitional unfolding of `Quadrature.closedPolygonPanels`. -/
theorem closedPolygonPanels_def {N : ℕ} (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin (N + 1), pts k ≠ pts (cyclicNext N k)) :
    closedPolygonPanels pts hne =
      fun k ↦ segmentPanel (pts k) (pts (cyclicNext N k)) (hne k) := by rfl

/-- Panel evaluation formula for `Quadrature.closedPolygonPanels`. -/
@[simp] theorem closedPolygonPanels_apply {N : ℕ}
    (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin (N + 1), pts k ≠ pts (cyclicNext N k)) (k : Fin (N + 1)) :
    closedPolygonPanels pts hne k =
      segmentPanel (pts k) (pts (cyclicNext N k)) (hne k) := by rfl

/-! ### 3. Discrete Boundary Force Quadrature and Conservation Laws -/

/-- Discrete boundary force quadrature over `N` surface panels with collocated pressure
samples `pField` and wall-shear stress samples `tauWField`. -/
def boundaryForce {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k : Fin N,
    (panels k).ds • (-(pField k) • (panels k).normal + tauWField k • (panels k).tangent)

/-- Definitional unfolding of `Quadrature.boundaryForce`. -/
theorem boundaryForce_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    boundaryForce panels pField tauWField =
      ∑ k : Fin N,
        (panels k).ds •
          (-(pField k) • (panels k).normal + tauWField k • (panels k).tangent) := by rfl

/-- Discrete boundary drag (`0`-coordinate of `Quadrature.boundaryForce`). -/
def boundaryDrag {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : ℝ :=
  boundaryForce panels pField tauWField 0

/-- Definitional unfolding of `Quadrature.boundaryDrag`. -/
theorem boundaryDrag_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    boundaryDrag panels pField tauWField = boundaryForce panels pField tauWField 0 := by rfl

/-- Discrete boundary lift (`1`-coordinate of `Quadrature.boundaryForce`). -/
def boundaryLift {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) : ℝ :=
  boundaryForce panels pField tauWField 1

/-- Definitional unfolding of `Quadrature.boundaryLift`. -/
theorem boundaryLift_def {N : ℕ} (panels : Fin N → SurfacePanel)
    (pField tauWField : Fin N → ℝ) :
    boundaryLift panels pField tauWField = boundaryForce panels pField tauWField 1 := by rfl

private lemma sum_cyclic_sub_eq_zero {N : ℕ} {E : Type*} [AddCommGroup E]
    (f : Fin (N + 1) → E) :
    ∑ k : Fin (N + 1), (f (cyclicNext N k) - f k) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin (N + 1), f (cyclicNext N k) = ∑ k : Fin (N + 1), f k :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin (N + 1)))
      (fun k ↦ f (cyclicNext N k)) f (fun _ ↦ rfl)
  rw [hshift, sub_self]

/-- Hydrostatic zero-net-force conservation law: on any closed polygon `pts` with non-zero
edges, a uniform pressure `p₀` and zero wall-shear stress produce zero net boundary force,
drag, and lift. -/
theorem boundaryForce_uniform_pressure_eq_zero {N : ℕ}
    (pts : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hne : ∀ k : Fin (N + 1), pts k ≠ pts (cyclicNext N k)) (p₀ : ℝ) :
    boundaryForce (closedPolygonPanels pts hne) (fun _ ↦ p₀) (fun _ ↦ 0) = 0 ∧
      boundaryDrag (closedPolygonPanels pts hne) (fun _ ↦ p₀) (fun _ ↦ 0) = 0 ∧
      boundaryLift (closedPolygonPanels pts hne) (fun _ ↦ p₀) (fun _ ↦ 0) = 0 := by
  have hforce :
      boundaryForce (closedPolygonPanels pts hne) (fun _ ↦ p₀) (fun _ ↦ 0) = 0 := by
    rw [boundaryForce_def]
    let g : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[pts x 1, -pts x 0]
    have hterm :
        ∀ k : Fin (N + 1),
          (closedPolygonPanels pts hne k).ds •
              (-p₀ • (closedPolygonPanels pts hne k).normal +
                (0 : ℝ) • (closedPolygonPanels pts hne k).tangent) =
            (-p₀) • (g (cyclicNext N k) - g k) := by
      intro k
      rw [zero_smul, add_zero, smul_smul, mul_comm, ← smul_smul,
        closedPolygonPanels_apply, segmentPanel_ds_smul_normal]
      congr 1
      ext c
      fin_cases c <;> simp [g, sub_eq_add_neg, add_comm]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.smul_sum, sum_cyclic_sub_eq_zero g,
      smul_zero]
  refine ⟨hforce, ?_, ?_⟩
  · rw [boundaryDrag_def, hforce, PiLp.zero_apply]
  · rw [boundaryLift_def, hforce, PiLp.zero_apply]

/-- Zero-lift symmetry law for paired upper/lower surface panels: when `2 * M` panels
(`Fin (M + M)`) pair upper panels `Fin.castAdd M i` with lower panels `Fin.natAdd M i` having
equal arc lengths `ds`, opposite vertical normal components `normal 1`, opposite vertical
tangent components `tangent 1`, and matching pressure and shear samples, the total boundary
lift vanishes identically. -/
theorem boundaryLift_symm_paired_eq_zero {M : ℕ} (panels : Fin (M + M) → SurfacePanel)
    (pField tauWField : Fin (M + M) → ℝ)
    (hds : ∀ i : Fin M, (panels (Fin.natAdd M i)).ds = (panels (Fin.castAdd M i)).ds)
    (hnorm : ∀ i : Fin M,
      (panels (Fin.natAdd M i)).normal 1 = -(panels (Fin.castAdd M i)).normal 1)
    (htang : ∀ i : Fin M,
      (panels (Fin.natAdd M i)).tangent 1 = -(panels (Fin.castAdd M i)).tangent 1)
    (hp : ∀ i : Fin M, pField (Fin.natAdd M i) = pField (Fin.castAdd M i))
    (htau : ∀ i : Fin M, tauWField (Fin.natAdd M i) = tauWField (Fin.castAdd M i)) :
    boundaryLift panels pField tauWField = 0 := by
  rw [boundaryLift_def, boundaryForce_def, finset_sum_fin2_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  rw [Fin.sum_univ_add]
  have hlow :
      (∑ i : Fin M,
          (panels (Fin.natAdd M i)).ds *
            (-pField (Fin.natAdd M i) * (panels (Fin.natAdd M i)).normal 1 +
              tauWField (Fin.natAdd M i) * (panels (Fin.natAdd M i)).tangent 1)) =
        -(∑ i : Fin M,
            (panels (Fin.castAdd M i)).ds *
              (-pField (Fin.castAdd M i) * (panels (Fin.castAdd M i)).normal 1 +
                tauWField (Fin.castAdd M i) * (panels (Fin.castAdd M i)).tangent 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hds i, hnorm i, htang i, hp i, htau i]
    ring
  rw [hlow, add_neg_cancel]

/-- Positive-lift theorem for opposing horizontal upper and lower panels coupled to spatial
pressure and shear fields `p, τw : EuclideanSpace ℝ (Fin 2) → ℝ`: if `uPanel` has outward
normal `(0, 1)` and tangent `(1, 0)`, `lPanel` has outward normal `(0, -1)` and tangent
`(1, 0)`, both panels share arc length `ds > 0`, and lower-surface pressure exceeds
upper-surface pressure (`p uPanel.midpoint < p lPanel.midpoint`), then the two-panel
boundary lift is strictly positive. -/
theorem boundaryLift_pos_of_lower_over_upper_pressure
    (p τw : EuclideanSpace ℝ (Fin 2) → ℝ) (uPanel lPanel : SurfacePanel) (ds : ℝ)
    (hds_pos : 0 < ds) (hu_ds : uPanel.ds = ds) (hl_ds : lPanel.ds = ds)
    (hu_norm : uPanel.normal = !₂[0, 1]) (hu_tang : uPanel.tangent = !₂[1, 0])
    (hl_norm : lPanel.normal = !₂[0, -1]) (hl_tang : lPanel.tangent = !₂[1, 0])
    (hp : p uPanel.midpoint < p lPanel.midpoint) :
    0 < boundaryLift ![uPanel, lPanel]
      (fun k ↦ p (![uPanel, lPanel] k).midpoint)
      (fun k ↦ τw (![uPanel, lPanel] k).midpoint) := by
  rw [boundaryLift_def, boundaryForce_def, finset_sum_fin2_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, hu_ds, hl_ds, hu_norm, hu_tang, hl_norm, hl_tang]
  have hid :
      ds * (-p uPanel.midpoint * 1 + τw uPanel.midpoint * 0) +
          ds * (-p lPanel.midpoint * -1 + τw lPanel.midpoint * 0) =
        ds * (p lPanel.midpoint - p uPanel.midpoint) := by
    ring
  rw [hid]
  exact mul_pos hds_pos (sub_pos.mpr hp)

/-- Unconditional non-degenerate witness exhibiting both (i) a non-degenerate triangle contour
in `ℝ²` with nonzero edges and nonzero signed area (`1 ≠ 0`) satisfying hydrostatic force
cancellation for all uniform pressures `p₀`, and (ii) a non-degenerate opposing upper/lower
airfoil panel pair coupled to a spatial pressure-shear field with strictly positive lift. -/
theorem exists_surfacePanel_contour_witness :
    (∃ (pts : Fin 3 → EuclideanSpace ℝ (Fin 2))
        (hne : ∀ k : Fin 3, pts k ≠ pts (cyclicNext 2 k)),
      (pts 1 0 - pts 0 0) * (pts 2 1 - pts 0 1) -
          (pts 1 1 - pts 0 1) * (pts 2 0 - pts 0 0) ≠ 0 ∧
        ∀ p₀ : ℝ,
          boundaryForce (closedPolygonPanels pts hne) (fun _ ↦ p₀) (fun _ ↦ 0) = 0) ∧
    (∃ (uPanel lPanel : SurfacePanel) (p τw : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < uPanel.ds ∧ 0 < lPanel.ds ∧ uPanel.midpoint ≠ lPanel.midpoint ∧
        0 < boundaryLift ![uPanel, lPanel]
          (fun k ↦ p (![uPanel, lPanel] k).midpoint)
          (fun k ↦ τw (![uPanel, lPanel] k).midpoint)) := by
  refine ⟨?_, ?_⟩
  · let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]
    have hne : ∀ k : Fin 3, pts k ≠ pts (cyclicNext 2 k) := by
      intro k hk
      fin_cases k <;>
        [have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk;
         have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hk;
         have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hk] <;>
        norm_num [pts, cyclicNext] at h0
    refine ⟨pts, hne, ?_, fun p₀ ↦ (boundaryForce_uniform_pressure_eq_zero pts hne p₀).1⟩
    norm_num [pts]
  · let uPanel : SurfacePanel :=
      { midpoint := !₂[1 / 2, 1], normal := !₂[0, 1], tangent := !₂[1, 0], ds := 1
        ds_nonneg := by norm_num
        norm_normal := by rw [norm_fin2_sq_add_sq]; norm_num
        norm_tangent := by rw [norm_fin2_sq_add_sq]; norm_num
        ortho := by rw [inner_fin2_eq]; norm_num }
    let lPanel : SurfacePanel :=
      { midpoint := !₂[1 / 2, 0], normal := !₂[0, -1], tangent := !₂[1, 0], ds := 1
        ds_nonneg := by norm_num
        norm_normal := by rw [norm_fin2_sq_add_sq]; norm_num
        norm_tangent := by rw [norm_fin2_sq_add_sq]; norm_num
        ortho := by rw [inner_fin2_eq]; norm_num }
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 - x 1
    let τw : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 10
    have hmid_ne : uPanel.midpoint ≠ lPanel.midpoint := by
      intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      norm_num [uPanel, lPanel] at h1
    have hp : p uPanel.midpoint < p lPanel.midpoint := by norm_num [p, uPanel, lPanel]
    exact ⟨uPanel, lPanel, p, τw, by norm_num [uPanel], by norm_num [lPanel], hmid_ne,
      boundaryLift_pos_of_lower_over_upper_pressure p τw uPanel lPanel 1
        (by norm_num) rfl rfl rfl rfl rfl rfl hp⟩

end Quadrature
