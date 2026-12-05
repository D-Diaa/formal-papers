module

public import PaperLib.Geometry.HypersurfaceRigidity.EuclideanDomains
public import PaperLib.Geometry.HypersurfaceRigidity.SpaceFormHypersurface

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Geodesic Balls, Boundary Spheres, Area, Touching Balls, and Principal Curvatures in Space Forms

Verification (under standard Lean axioms) of geodesic balls in all three simply connected model
space forms
`SpaceForm k n` (`ℝⁿ`, `ℍⁿ`, `𝕊ⁿ₊`) for `2 ≤ n`:
* frontier identification `frontier (spaceFormBall c r) = spaceFormSphere c r`;
* positive finite `(n - 1)`-dimensional Riemannian hypersurface area
  `0 < spaceFormHypersurfaceArea k n (frontier (spaceFormBall c r))` and
  `spaceFormHypersurfaceAreaENNReal k n (frontier (spaceFormBall c r)) < ⊤`;
* coupled `C²` principal-curvature package `HasSpaceFormPrincipalCurvatures` with constant positive
  principal curvatures `r⁻¹` (in `ℝⁿ`), `cosh r / sinh r` (in `ℍⁿ`), and `cos r / sin r` (in
  `𝕊ⁿ_+`);
* uniform compact geodesic touching-ball condition `HasSpaceFormTouchingBallCondition` (for
  `0 < ρ ≤ r` in `ℝⁿ` and `ℍⁿ`, and for `0 < ρ ≤ r` with `r + 2 * ρ < π / 2` in `𝕊ⁿ_+`).

## Main declarations

* `HypersurfaceRigidity.frontier_spaceFormBall_euclidean`,
  `HypersurfaceRigidity.spaceFormHypersurfaceAreaENNReal_euclidean_sphere_lt_top`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea_euclidean_sphere_pos`,
  `HypersurfaceRigidity.hasSpaceFormPrincipalCurvatures_euclidean_ball`:
  Euclidean geodesic ball frontier, area, and principal curvatures `r⁻¹`.
* `HypersurfaceRigidity.frontier_spaceFormBall_hyperbolic_origin`,
  `HypersurfaceRigidity.spaceFormHypersurfaceAreaENNReal_hyperbolic_sphere_lt_top`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea_hyperbolic_sphere_pos`,
  `HypersurfaceRigidity.hasSpaceFormPrincipalCurvatures_hyperbolic_ball`,
  `HypersurfaceRigidity.hasSpaceFormTouchingBallCondition_hyperbolic_ball`:
  hyperbolic geodesic ball frontier, area, principal curvatures `coth r`, and touching balls.
* `HypersurfaceRigidity.frontier_spaceFormBall_openHemisphere_northPole`,
  `HypersurfaceRigidity.spaceFormHypersurfaceAreaENNReal_openHemisphere_sphere_lt_top`,
  `HypersurfaceRigidity.spaceFormHypersurfaceArea_openHemisphere_sphere_pos`,
  `HypersurfaceRigidity.hasSpaceFormPrincipalCurvatures_openHemisphere_ball`,
  `HypersurfaceRigidity.hasSpaceFormTouchingBallCondition_openHemisphere_ball`:
  open-hemisphere geodesic ball frontier, area, principal curvatures `cot r`, and touching balls.
-/

@[expose] public section

namespace HypersurfaceRigidity

open MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Shared Euclidean Sphere Measure and Orthogonal Tangential Frames in `Euc[n]` (`2 ≤ n`) -/

private lemma measure_sphere_euc_pos_and_lt_top {n : ℕ} (hn : 1 ≤ n) (c : Euc[n]) {r : ℝ}
    (hr : 0 < r) :
    0 < (μHE[n - 1] (Metric.sphere c r)).toReal ∧ μHE[n - 1] (Metric.sphere c r) < ⊤ := by
  let eqv : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let e : Euc[(n - 1) + 1] ≃ᵢ Euc[n] :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv).toIsometryEquiv
  have himg : e '' Metric.sphere (e.symm c) r = Metric.sphere c r := by
    rw [e.image_sphere, e.apply_symm_apply]
  have hmeas : μHE[n - 1] (Metric.sphere c r) =
      μHE[n - 1] (frontier (Metric.ball (e.symm c) r)) := by
    rw [← himg, e.isometry.euclideanHausdorffMeasure_image, frontier_ball (e.symm c) hr.ne']
  rw [hmeas]
  exact ⟨euclideanPerimeter_ball_pos (n - 1) (e.symm c) hr,
    (measure_frontier_ball_ne_top (n - 1) (e.symm c) hr).lt_top⟩

private lemma isPreconnected_sphere_euc {n : ℕ} (hn : 2 ≤ n) (c : Euc[n]) (r : ℝ) :
    IsPreconnected (Metric.sphere c r) := by
  have hrank : 1 < Module.rank ℝ Euc[n] := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  exact isPreconnected_sphere hrank c r

private noncomputable def orthFrameEuc {n : ℕ} (hn : 2 ≤ n) {u : Euc[n]} (hu : u ≠ 0) :
    OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ u)ᗮ :=
  have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at hadd
    omega
  (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hdim)

private lemma orthFrameEuc_inner {n : ℕ} (hn : 2 ≤ n) {u : Euc[n]} (hu : u ≠ 0)
    (i j : Fin (n - 1)) :
    inner ℝ (orthFrameEuc hn hu i : Euc[n]) (orthFrameEuc hn hu j : Euc[n]) =
      if i = j then 1 else 0 := by
  rw [← Submodule.coe_inner]
  by_cases hij : i = j
  · subst hij
    simp [(orthFrameEuc hn hu).orthonormal.1 i]
  · simp [hij, (orthFrameEuc hn hu).orthonormal.2 hij]

private def spatialLift {n : ℕ} (w : Euc[n]) : Euc[n + 1] :=
  WithLp.toLp 2 (Fin.cases (0 : ℝ) fun i : Fin n ↦ w i)

@[simp] private lemma spatialLift_zero {n : ℕ} (w : Euc[n]) : spatialLift w 0 = 0 := rfl

@[simp] private lemma spatialLift_succ {n : ℕ} (w : Euc[n]) (i : Fin n) :
    spatialLift w i.succ = w i := rfl

private lemma inner_spatialLift {n : ℕ} (w₁ w₂ : Euc[n]) :
    inner ℝ (spatialLift w₁) (spatialLift w₂) = inner ℝ w₁ w₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]; simp

private lemma minkowskiInner_spatialLift {n : ℕ} (w₁ w₂ : Euc[n]) :
    minkowskiInner (spatialLift w₁) (spatialLift w₂) = inner ℝ w₁ w₂ := by
  rw [minkowskiInner_def, PiLp.inner_apply]; simp [mul_comm]

private lemma const_mem_orderedTupleSet (m : ℕ) (a : ℝ) :
    WithLp.toLp 2 (fun _ : Fin m ↦ a) ∈ orderedTupleSet m :=
  mem_orderedTupleSet_iff.mpr fun _ _ _ ↦ le_rfl

private lemma contDiff_proj_euc {d : ℕ} (i : Fin d) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : Euc[d] ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-! ### 2. Euclidean Geodesic Balls (`SpaceForm .euclidean n`) -/

/-- In Euclidean space `ℝⁿ`, the frontier of `spaceFormBall c r` (`r > 0`) equals
`spaceFormSphere c r`. -/
theorem frontier_spaceFormBall_euclidean {n : ℕ} (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    frontier (spaceFormBall (k := .euclidean) c r) = spaceFormSphere (k := .euclidean) c r :=
  frontier_ball c hr.ne'

/-- Every Euclidean geodesic sphere of positive radius (`1 ≤ n`) has finite `(n - 1)`-area. -/
theorem spaceFormHypersurfaceAreaENNReal_euclidean_sphere_lt_top {n : ℕ} (hn : 1 ≤ n)
    (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    spaceFormHypersurfaceAreaENNReal .euclidean n
      (spaceFormSphere (k := .euclidean) c r) < ⊤ :=
  (measure_sphere_euc_pos_and_lt_top hn c hr).2

/-- Every Euclidean geodesic sphere of positive radius (`1 ≤ n`) has strictly positive
`(n - 1)`-area. -/
theorem spaceFormHypersurfaceArea_euclidean_sphere_pos {n : ℕ} (hn : 1 ≤ n)
    (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    0 < spaceFormHypersurfaceArea .euclidean n (spaceFormSphere (k := .euclidean) c r) :=
  (measure_sphere_euc_pos_and_lt_top hn c hr).1

private lemma euclidean_ball_principal_curvatures_aux {n : ℕ} (hn : 2 ≤ n)
    (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    IsOpen (Metric.ball c r) ∧ (Metric.ball c r).Nonempty ∧
      Bornology.IsBounded (Metric.ball c r) ∧ IsCompact (closure (Metric.ball c r)) ∧
      IsPreconnected (Metric.ball c r) ∧ IsPreconnected (frontier (Metric.ball c r)) ∧
      μHE[n - 1] (frontier (Metric.ball c r)) < ⊤ ∧
      ContinuousOn (fun _ : Euc[n] ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ r⁻¹)
        (frontier (Metric.ball c r)) ∧
      ∀ p ∈ frontier (Metric.ball c r),
        (WithLp.toLp 2 fun _ : Fin (n - 1) ↦ r⁻¹) ∈ orderedTupleSet (n - 1) ∧
        True ∧ ‖r⁻¹ • (p - c)‖ = 1 ∧
        ∃ (U : Set Euc[n]) (φ : Euc[n] → ℝ) (N_ext : Euc[n] → Euc[n]),
          IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 1 N_ext U ∧
          (∀ q : Euc[n], q ∈ U →
            (q ∈ Metric.ball c r ↔ φ q < 0) ∧
            (q ∈ frontier (Metric.ball c r) ↔ φ q = 0)) ∧
          gradient φ p ≠ 0 ∧
          r⁻¹ • (p - c) = ‖gradient φ p‖⁻¹ • gradient φ p ∧
          (∀ q ∈ frontier (Metric.ball c r), q ∈ U → N_ext q = r⁻¹ • (q - c)) ∧
          ∃ e : Fin (n - 1) → Euc[n],
            (∀ i, True ∧ inner ℝ (r⁻¹ • (p - c)) (e i) = 0) ∧
            (∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) ∧
            ∀ i, fderiv ℝ N_ext p (e i) = r⁻¹ • e i := by
  have hfr : frontier (Metric.ball c r) = Metric.sphere c r := frontier_ball c hr.ne'
  refine ⟨Metric.isOpen_ball, ⟨c, Metric.mem_ball_self hr⟩, Metric.isBounded_ball,
    by rw [closure_ball c hr.ne']; exact isCompact_closedBall c r,
    (convex_ball c r).isPreconnected, hfr ▸ isPreconnected_sphere_euc hn c r,
    hfr ▸ (measure_sphere_euc_pos_and_lt_top (by omega) c hr).2,
    continuousOn_const, fun p hp ↦ ?_⟩
  have hnorm : ‖p - c‖ = r := by rwa [hfr, mem_sphere_iff_norm] at hp
  let u : Euc[n] := r⁻¹ • (p - c)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hnorm, inv_mul_cancel₀ hr.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  refine ⟨const_mem_orderedTupleSet (n - 1) r⁻¹, trivial, hu_norm,
    Set.univ, fun y ↦ ‖y - c‖ ^ 2 - r ^ 2, fun y ↦ r⁻¹ • (y - c), isOpen_univ, mem_univ _,
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn,
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contDiffOn,
    fun q _ ↦ ⟨?_, ?_⟩, ?_, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · rw [mem_ball, dist_eq_norm, sub_lt_zero]
    exact ⟨fun _ ↦ by nlinarith [norm_nonneg (q - c)], fun _ ↦ by nlinarith [norm_nonneg (q - c)]⟩
  · rw [hfr, mem_sphere_iff_norm, sub_eq_zero]
    exact ⟨fun hq ↦ by rw [hq], fun _ ↦ by nlinarith [norm_nonneg (q - c)]⟩
  · rw [(hasGradientAt_norm_sub_sq_sub c r p).gradient]
    intro h0; linarith [show ‖p - c‖ = 0 by simp [(smul_eq_zero.mp h0).resolve_left two_ne_zero]]
  · rw [(hasGradientAt_norm_sub_sq_sub c r p).gradient, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hnorm, smul_smul]
    congr 1; field_simp [hr.ne']
  · let b := orthFrameEuc hn hu_ne
    have hfd : HasFDerivAt (fun y : Euc[n] ↦ r⁻¹ • (y - c))
        (r⁻¹ • ContinuousLinearMap.id ℝ Euc[n]) p :=
      ((hasFDerivAt_id p).sub_const c).const_smul r⁻¹
    refine ⟨fun i ↦ (b i : Euc[n]),
      fun i ↦ ⟨trivial, (b i).2 u (Submodule.mem_span_singleton_self u)⟩,
      orthFrameEuc_inner hn hu_ne, fun i ↦ ?_⟩
    rw [hfd.fderiv]; rfl

/-- For `2 ≤ n` and `r > 0`, every Euclidean geodesic ball `Metric.ball c r` satisfies
`HasSpaceFormPrincipalCurvatures` with outward unit normal `spaceFormSphereOutwardNormal` and
constant positive principal curvatures `r⁻¹`. -/
theorem hasSpaceFormPrincipalCurvatures_euclidean_ball {n : ℕ} (hn : 2 ≤ n)
    (c : Euc[n]) {r : ℝ} (hr : 0 < r) :
    HasSpaceFormPrincipalCurvatures .euclidean n
      (spaceFormBall (k := .euclidean) c r)
      (spaceFormSphereOutwardNormal .euclidean n c r)
      (fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ r⁻¹) :=
  euclidean_ball_principal_curvatures_aux hn c hr

/-! ### 3. Hyperbolic Geodesic Balls (`SpaceForm .hyperbolic n`) -/

private noncomputable instance instT2SpaceHyperbolicSpace (n : ℕ) : T2Space (HyperbolicSpace n) :=
  inferInstanceAs (T2Space {x : Euc[n + 1] // 0 < x 0 ∧ minkowskiInner x x = -1})

private def hypSpatialProj {n : ℕ} (p : HyperbolicSpace n) : Euc[n] :=
  WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)

@[simp] private lemma hypSpatialProj_apply {n : ℕ} (p : HyperbolicSpace n) (i : Fin n) :
    hypSpatialProj p i = p.1 i.succ := rfl

private lemma hypSpatialProj_norm_sq {n : ℕ} (p : HyperbolicSpace n) :
    (p.1 0) ^ 2 = 1 + ‖hypSpatialProj p‖ ^ 2 := by
  have h := p.2.2; rw [minkowskiInner_def] at h
  have hn : ‖hypSpatialProj p‖ ^ 2 = ∑ i : Fin n, p.1 i.succ * p.1 i.succ := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hypSpatialProj_apply, Real.norm_eq_abs, sq_abs, sq]
  linarith

private noncomputable def hypSpatialHomeomorph (n : ℕ) : HyperbolicSpace n ≃ₜ Euc[n] where
  toFun := hypSpatialProj
  invFun y := ⟨WithLp.toLp 2 (Fin.cases (Real.sqrt (1 + ‖y‖ ^ 2)) (fun i : Fin n ↦ y i)), by
    have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hsum : ∑ i : Fin n, y i * y i = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    refine ⟨by simpa using Real.sqrt_pos.mpr hpos, ?_⟩
    rw [minkowskiInner_def]
    change -(Real.sqrt (1 + ‖y‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) + ∑ i : Fin n, y i * y i = -1
    rw [hsum, ← sq, Real.sq_sqrt hpos.le]; ring⟩
  left_inv p := by
    have hp := hypSpatialProj_norm_sq p
    apply Subtype.ext; ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
    change Real.sqrt (1 + ‖hypSpatialProj p‖ ^ 2) = p.1 0
    rw [← hp, Real.sqrt_sq p.2.1.le]
  right_inv y := by ext i; rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.comp continuous_subtype_val)
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    Fin.cases (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) j)).subtype_mk _

@[simp] private lemma hypSpatialHomeomorph_apply {n : ℕ} (p : HyperbolicSpace n) :
    hypSpatialHomeomorph n p = hypSpatialProj p := rfl

private lemma hypOrigin_dist_eq_arcosh {n : ℕ} (p : HyperbolicSpace n) :
    hypDist p (hypOrigin n) = Real.arcosh (p.1 0) := by
  rw [hypDist_def, coe_hypOrigin, minkowskiInner_def]; simp [Fin.succ_ne_zero]

private lemma hypDist_lt_iff_cosh {n : ℕ} {p : HyperbolicSpace n} {r : ℝ} (hr : 0 < r) :
    hypDist p (hypOrigin n) < r ↔ p.1 0 < Real.cosh r := by
  rw [hypOrigin_dist_eq_arcosh]
  conv_lhs => rw [← Real.arcosh_cosh hr.le]
  exact Real.arcosh_lt_arcosh p.2.1 (Real.cosh_pos r)

private lemma hypDist_eq_iff_cosh {n : ℕ} {p : HyperbolicSpace n} {r : ℝ} (hr : 0 ≤ r) :
    hypDist p (hypOrigin n) = r ↔ p.1 0 = Real.cosh r := by
  have hp1 : 1 ≤ p.1 0 := by nlinarith [hypSpatialProj_norm_sq p, p.2.1]
  rw [hypOrigin_dist_eq_arcosh]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.arcosh_cosh hr]⟩
  have hc := congrArg Real.cosh h; rwa [Real.cosh_arcosh hp1] at hc

private lemma image_hypSpatialHomeomorph_ball {n : ℕ} {r : ℝ} (hr : 0 < r) :
    hypSpatialHomeomorph n '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) < r} =
      Metric.ball (0 : Euc[n]) (Real.sinh r) := by
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hcosh_sq : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred, hypDist_lt_iff_cosh hr] at hp
    rw [mem_ball_zero_iff, hypSpatialHomeomorph_apply]
    nlinarith [hypSpatialProj_norm_sq p, p.2.1, Real.cosh_pos r, norm_nonneg (hypSpatialProj p),
      hsinh]
  · intro hy; rw [mem_ball_zero_iff] at hy
    refine ⟨(hypSpatialHomeomorph n).symm y, ?_, (hypSpatialHomeomorph n).apply_symm_apply y⟩
    rw [mem_ofPred, hypDist_lt_iff_cosh hr]
    have h0 := hypSpatialProj_norm_sq ((hypSpatialHomeomorph n).symm y)
    have hsymm : hypSpatialProj ((hypSpatialHomeomorph n).symm y) = y :=
      (hypSpatialHomeomorph n).apply_symm_apply y
    rw [hsymm] at h0
    nlinarith [((hypSpatialHomeomorph n).symm y).2.1, Real.cosh_pos r, norm_nonneg y, hsinh]

private lemma image_hypSpatialHomeomorph_sphere {n : ℕ} {r : ℝ} (hr : 0 < r) :
    hypSpatialHomeomorph n '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} =
      Metric.sphere (0 : Euc[n]) (Real.sinh r) := by
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hcosh_sq : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq r]
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred, hypDist_eq_iff_cosh hr.le] at hp
    rw [mem_sphere_zero_iff_norm, hypSpatialHomeomorph_apply]
    have h0 := hypSpatialProj_norm_sq p
    rw [hp] at h0
    have hsq : ‖hypSpatialProj p‖ ^ 2 = Real.sinh r ^ 2 := by linarith
    nlinarith [norm_nonneg (hypSpatialProj p), hsinh]
  · intro hy; rw [mem_sphere_zero_iff_norm] at hy
    refine ⟨(hypSpatialHomeomorph n).symm y, ?_, (hypSpatialHomeomorph n).apply_symm_apply y⟩
    rw [mem_ofPred, hypDist_eq_iff_cosh hr.le]
    have h0 := hypSpatialProj_norm_sq ((hypSpatialHomeomorph n).symm y)
    have hsymm : hypSpatialProj ((hypSpatialHomeomorph n).symm y) = y :=
      (hypSpatialHomeomorph n).apply_symm_apply y
    rw [hsymm, hy] at h0
    nlinarith [((hypSpatialHomeomorph n).symm y).2.1, Real.cosh_pos r]

private lemma frontier_hypBall_aux {n : ℕ} {r : ℝ} (hr : 0 < r) :
    frontier {p : HyperbolicSpace n | hypDist p (hypOrigin n) < r} =
      {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} := by
  have hsinh : (Real.sinh r : ℝ) ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  apply (hypSpatialHomeomorph n).injective.image_injective
  rw [Homeomorph.image_frontier (hypSpatialHomeomorph n),
    image_hypSpatialHomeomorph_ball hr, frontier_ball 0 hsinh,
    image_hypSpatialHomeomorph_sphere hr]

/-- In hyperbolic space `ℍⁿ`, the frontier of `spaceFormBall (hypOrigin n) r` (`r > 0`) equals
`spaceFormSphere (hypOrigin n) r`. -/
theorem frontier_spaceFormBall_hyperbolic_origin {n : ℕ} {r : ℝ} (hr : 0 < r) :
    frontier (spaceFormBall (k := .hyperbolic) (hypOrigin n) r) =
      spaceFormSphere (k := .hyperbolic) (hypOrigin n) r :=
  frontier_hypBall_aux hr

private lemma image_poincareBallMap_sphere_hypOrigin {n : ℕ} {r : ℝ} (hr : 0 < r) :
    poincareBallMap '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} =
      Metric.sphere (0 : Euc[n]) (Real.sinh r / (1 + Real.cosh r)) := by
  have hc_pos : 0 < 1 + Real.cosh r := by linarith [Real.cosh_pos r]
  have hcomp : poincareBallMap '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} =
      (fun y : Euc[n] ↦ (1 + Real.cosh r)⁻¹ • y) ''
        (hypSpatialHomeomorph n '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r}) := by
    ext z; simp only [mem_image, mem_ofPred, exists_exists_and_eq_and]
    refine ⟨fun ⟨p, hp, hpz⟩ ↦ ⟨p, hp, ?_⟩, fun ⟨p, hp, hpz⟩ ↦ ⟨p, hp, ?_⟩⟩ <;>
      { have hp0 := (hypDist_eq_iff_cosh hr.le).mp hp
        rw [← hpz]; ext i
        simp [poincareBallMap_apply, hp0, div_eq_inv_mul] }
  rw [hcomp, image_hypSpatialHomeomorph_sphere hr]
  ext z; simp only [mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hy, inv_mul_eq_div]
  · intro hz
    refine ⟨(1 + Real.cosh r) • z, ?_, by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]⟩
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hz, mul_div_cancel₀ _ hc_pos.ne']

private lemma spaceFormHypersurfaceAreaENNReal_hyperbolic_sphere_eq {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∫⁻ y in (poincareBallMap '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r}),
        ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1]) =
      ENNReal.ofReal ((1 + Real.cosh r) ^ (n - 1)) *
        μHE[n - 1] (Metric.sphere (0 : Euc[n]) (Real.sinh r / (1 + Real.cosh r))) := by
  set R_P : ℝ := Real.sinh r / (1 + Real.cosh r)
  have hc_pos : 0 < 1 + Real.cosh r := by linarith [Real.cosh_pos r]
  have h1m : 1 - R_P ^ 2 = 2 / (1 + Real.cosh r) := by
    dsimp [R_P]; field_simp [hc_pos.ne']; linarith [Real.cosh_sq_sub_sinh_sq r]
  rw [image_poincareBallMap_sphere_hypOrigin hr]
  have hcongr : ∫⁻ y in Metric.sphere (0 : Euc[n]) R_P,
      ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1] =
      ∫⁻ _y in Metric.sphere (0 : Euc[n]) R_P,
        ENNReal.ofReal ((1 + Real.cosh r) ^ (n - 1)) ∂μHE[n - 1] := by
    refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    rw [mem_sphere_zero_iff_norm.mp hy, h1m,
      show 2 / (2 / (1 + Real.cosh r)) = 1 + Real.cosh r by field_simp [hc_pos.ne']]
  rw [hcongr, setLIntegral_const]

/-- Every hyperbolic geodesic sphere `spaceFormSphere (hypOrigin n) r` (`1 ≤ n`, `r > 0`) has
finite `(n - 1)`-dimensional Riemannian hypersurface area. -/
theorem spaceFormHypersurfaceAreaENNReal_hyperbolic_sphere_lt_top {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    spaceFormHypersurfaceAreaENNReal .hyperbolic n
      (spaceFormSphere (k := .hyperbolic) (hypOrigin n) r) < ⊤ := by
  have hR_pos : 0 < Real.sinh r / (1 + Real.cosh r) :=
    div_pos (Real.sinh_pos_iff.mpr hr) (by linarith [Real.cosh_pos r])
  change (∫⁻ y in (poincareBallMap '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r}),
    ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1]) < ⊤
  rw [spaceFormHypersurfaceAreaENNReal_hyperbolic_sphere_eq hr]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_sphere_euc_pos_and_lt_top hn 0 hR_pos).2

/-- Every hyperbolic geodesic sphere `spaceFormSphere (hypOrigin n) r` (`1 ≤ n`, `r > 0`) has
strictly positive `(n - 1)`-dimensional Riemannian hypersurface area. -/
theorem spaceFormHypersurfaceArea_hyperbolic_sphere_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    0 < spaceFormHypersurfaceArea .hyperbolic n
      (spaceFormSphere (k := .hyperbolic) (hypOrigin n) r) := by
  have hc_pos : 0 < (1 + Real.cosh r) ^ (n - 1) := pow_pos (by linarith [Real.cosh_pos r]) _
  have hR_pos : 0 < Real.sinh r / (1 + Real.cosh r) :=
    div_pos (Real.sinh_pos_iff.mpr hr) (by linarith [Real.cosh_pos r])
  change 0 < (∫⁻ y in (poincareBallMap '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r}),
    ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1]).toReal
  rw [spaceFormHypersurfaceAreaENNReal_hyperbolic_sphere_eq hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc_pos.le]
  exact mul_pos hc_pos (measure_sphere_euc_pos_and_lt_top hn 0 hR_pos).1

private lemma hyperbolic_ball_principal_curvatures_aux {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    let Ω : Set (HyperbolicSpace n) := {p | hypDist p (hypOrigin n) < r}
    let N : HyperbolicSpace n → Euc[n + 1] :=
      fun p ↦ (Real.sinh r)⁻¹ • (Real.cosh r • p.1 - (hypOrigin n).1)
    let κ : HyperbolicSpace n → Euc[n - 1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cosh r / Real.sinh r
    IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsCompact (closure Ω) ∧
      IsPreconnected Ω ∧ IsPreconnected (frontier Ω) ∧
      (∫⁻ y in (poincareBallMap '' frontier Ω),
        ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1]) < ⊤ ∧
      ContinuousOn κ (frontier Ω) ∧
      ∀ p ∈ frontier Ω,
        κ p ∈ orderedTupleSet (n - 1) ∧
        minkowskiInner p.1 (N p) = 0 ∧
        Real.sqrt (minkowskiInner (N p) (N p)) = 1 ∧
        ∃ (U : Set Euc[n + 1]) (φ : Euc[n + 1] → ℝ) (N_ext : Euc[n + 1] → Euc[n + 1]),
          IsOpen U ∧ p.1 ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 1 N_ext U ∧
          (∀ q : HyperbolicSpace n, q.1 ∈ U →
            (q ∈ Ω ↔ φ q.1 < 0) ∧ (q ∈ frontier Ω ↔ φ q.1 = 0)) ∧
          (minkowskiGrad φ p.1 + minkowskiInner p.1 (minkowskiGrad φ p.1) • p.1) ≠ 0 ∧
          N p = (Real.sqrt (minkowskiInner
              (minkowskiGrad φ p.1 + minkowskiInner p.1 (minkowskiGrad φ p.1) • p.1)
              (minkowskiGrad φ p.1 + minkowskiInner p.1 (minkowskiGrad φ p.1) • p.1)))⁻¹ •
            (minkowskiGrad φ p.1 + minkowskiInner p.1 (minkowskiGrad φ p.1) • p.1) ∧
          (∀ q ∈ frontier Ω, q.1 ∈ U → N_ext q.1 = N q) ∧
          ∃ e : Fin (n - 1) → Euc[n + 1],
            (∀ i, minkowskiInner p.1 (e i) = 0 ∧ minkowskiInner (N p) (e i) = 0) ∧
            (∀ i j, minkowskiInner (e i) (e j) = if i = j then 1 else 0) ∧
            ∀ i, (fderiv ℝ N_ext p.1 (e i) +
              minkowskiInner p.1 (fderiv ℝ N_ext p.1 (e i)) • p.1) = κ p i • e i := by
  intro Ω N κ
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hfr : frontier Ω = {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} :=
    frontier_hypBall_aux hr
  have hΩ_pre : Ω = hypSpatialHomeomorph n ⁻¹' Metric.ball (0 : Euc[n]) (Real.sinh r) := by
    rw [← image_hypSpatialHomeomorph_ball hr, (hypSpatialHomeomorph n).injective.preimage_image]
  have hcb_compact : IsCompact {p : HyperbolicSpace n | hypDist p (hypOrigin n) ≤ r} :=
    isCompact_spaceFormClosedBall_hyperbolic (hypOrigin n) r
  have hcl_compact : IsCompact (closure Ω) :=
    hcb_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ (hp : hypDist _ (hypOrigin n) < r) ↦ le_of_lt hp)
        hcb_compact.isClosed)
  have hΩ_bdd : Bornology.IsBounded Ω := by
    let S : Set {x : Euc[n + 1] // 0 < x 0 ∧ minkowskiInner x x = -1} := Ω
    have hclS : IsCompact (closure S) := hcl_compact
    exact hclS.isBounded.subset subset_closure
  have hΩ_conn : IsPreconnected Ω := by
    have himg := (convex_ball (0 : Euc[n]) (Real.sinh r)).isPreconnected.image _
      (hypSpatialHomeomorph n).symm.continuous.continuousOn
    rw [← image_hypSpatialHomeomorph_ball hr] at himg
    have heq : (hypSpatialHomeomorph n).symm '' (hypSpatialHomeomorph n '' Ω) = Ω := by
      ext q
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hq⟩ ↦ hq ▸ (hypSpatialHomeomorph n).symm_apply_apply a ▸ ha,
        fun hq ↦ ⟨_, ⟨q, hq, rfl⟩, (hypSpatialHomeomorph n).symm_apply_apply q⟩⟩
    exact heq ▸ himg
  have hfr_conn : IsPreconnected (frontier Ω) := by
    rw [hfr]
    have himg := (isPreconnected_sphere_euc hn (0 : Euc[n]) (Real.sinh r)).image _
      (hypSpatialHomeomorph n).symm.continuous.continuousOn
    rw [← image_hypSpatialHomeomorph_sphere hr] at himg
    have heq : (hypSpatialHomeomorph n).symm ''
        (hypSpatialHomeomorph n '' {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r}) =
        {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} := by
      ext q
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hq⟩ ↦ hq ▸ (hypSpatialHomeomorph n).symm_apply_apply a ▸ ha,
        fun hq ↦ ⟨_, ⟨q, hq, rfl⟩, (hypSpatialHomeomorph n).symm_apply_apply q⟩⟩
    exact heq ▸ himg
  have harea : (∫⁻ y in (poincareBallMap '' frontier Ω),
      ENNReal.ofReal ((2 / (1 - ‖y‖ ^ 2)) ^ (n - 1)) ∂μHE[n - 1]) < ⊤ := by
    rw [hfr]
    exact spaceFormHypersurfaceAreaENNReal_hyperbolic_sphere_lt_top (by omega) hr
  refine ⟨hΩ_pre ▸ Metric.isOpen_ball.preimage (hypSpatialHomeomorph n).continuous,
    ⟨hypOrigin n, by change hypDist (hypOrigin n) (hypOrigin n) < r; rwa [hypDist_self]⟩,
    hΩ_bdd, hcl_compact, hΩ_conn, hfr_conn, harea, continuousOn_const, fun p hp ↦ ?_⟩
  have hp_sph : hypDist p (hypOrigin n) = r := by rw [hfr] at hp; exact hp
  have hp0 : p.1 0 = Real.cosh r := (hypDist_eq_iff_cosh hr.le).mp hp_sph
  set y : Euc[n] := hypSpatialProj p
  have hy_norm : ‖y‖ = Real.sinh r := by
    have hmem : hypSpatialHomeomorph n p ∈ Metric.sphere (0 : Euc[n]) (Real.sinh r) :=
      image_hypSpatialHomeomorph_sphere hr ▸ ⟨p, hp_sph, rfl⟩
    exact mem_sphere_zero_iff_norm.mp hmem
  have hy_ne : y ≠ 0 := fun h ↦ hsinh.ne' (by simpa [h] using hy_norm.symm)
  let φ : Euc[n + 1] → ℝ := fun x ↦ x 0 - Real.cosh r
  let N_ext : Euc[n + 1] → Euc[n + 1] :=
    fun x ↦ (Real.sinh r)⁻¹ • (Real.cosh r • x - (hypOrigin n).1)
  have hgradφ : gradient φ p.1 = (hypOrigin n).1 := by
    have hfd : HasFDerivAt φ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) p.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.sub_const (Real.cosh r)
    have hdual : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) =
        InnerProductSpace.toDual ℝ Euc[n + 1] (hypOrigin n).1 := by
      ext v; simp [coe_hypOrigin, PiLp.inner_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hfd)).gradient
  have hmgrad : minkowskiGrad φ p.1 = -(hypOrigin n).1 := by
    ext i; rw [minkowskiGrad_def, hgradφ]; refine Fin.cases ?_ (fun _ ↦ ?_) i <;>
      simp [coe_hypOrigin, Fin.succ_ne_zero]
  have hsgrad : minkowskiGrad φ p.1 + minkowskiInner p.1 (minkowskiGrad φ p.1) • p.1 =
      Real.cosh r • p.1 - (hypOrigin n).1 := by
    rw [hmgrad, minkowskiInner_def, coe_hypOrigin]; simp [Fin.succ_ne_zero, hp0]; abel
  have hM_diff : minkowskiInner (Real.cosh r • p.1 - (hypOrigin n).1)
      (Real.cosh r • p.1 - (hypOrigin n).1) = Real.sinh r ^ 2 := by
    have hp_o : minkowskiInner p.1 (hypOrigin n).1 = -Real.cosh r := by
      rw [minkowskiInner_def, coe_hypOrigin]; simp [Fin.succ_ne_zero, hp0]
    rw [minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
      minkowskiInner_smul_right, minkowskiInner_comm (hypOrigin n).1 p.1,
      p.2.2, (hypOrigin n).2.2, hp_o]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have hsnorm : Real.sqrt (minkowskiInner (Real.cosh r • p.1 - (hypOrigin n).1)
      (Real.cosh r • p.1 - (hypOrigin n).1)) = Real.sinh r := by
    rw [hM_diff, Real.sqrt_sq hsinh.le]
  have htanN : minkowskiInner p.1 (N p) = 0 :=
    isSpaceFormTangent_spaceFormSphereOutwardNormal (k := .hyperbolic) hp_sph
  have hnormN : Real.sqrt (minkowskiInner (N p) (N p)) = 1 :=
    spaceFormTangentNorm_spaceFormSphereOutwardNormal (k := .hyperbolic) hr hp_sph
  refine ⟨const_mem_orderedTupleSet (n - 1) (Real.cosh r / Real.sinh r), htanN, hnormN,
    Set.univ, φ, N_ext, isOpen_univ, mem_univ _,
    ((contDiff_proj_euc 0 (k := 2)).sub contDiff_const).contDiffOn,
    (((contDiff_id.const_smul (Real.cosh r)).sub contDiff_const).const_smul
      (Real.sinh r)⁻¹).contDiffOn,
    fun q _ ↦ ⟨?_, ?_⟩, ?_, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · change hypDist q (hypOrigin n) < r ↔ q.1 0 - Real.cosh r < 0
    rw [hypDist_lt_iff_cosh hr, sub_lt_zero]
  · rw [hfr, mem_ofPred, hypDist_eq_iff_cosh hr.le, sub_eq_zero]
  · rw [hsgrad]; intro h0
    have hM0 : minkowskiInner (Real.cosh r • p.1 - (hypOrigin n).1)
        (Real.cosh r • p.1 - (hypOrigin n).1) = 0 := by rw [h0, minkowskiInner_zero_left]
    linarith [hM_diff, sq_pos_of_pos hsinh]
  · rw [hsgrad, hsnorm]
  · let b := orthFrameEuc hn hy_ne
    have hfd : HasFDerivAt N_ext
        ((Real.sinh r)⁻¹ • Real.cosh r • ContinuousLinearMap.id ℝ Euc[n + 1]) p.1 :=
      (((hasFDerivAt_id p.1).const_smul (Real.cosh r)).sub_const
        (hypOrigin n).1).const_smul (Real.sinh r)⁻¹
    have hp_orth : ∀ w : Euc[n], inner ℝ y w = 0 → minkowskiInner p.1 (spatialLift w) = 0 :=
      fun w hw ↦ by
        rw [minkowskiInner_def, spatialLift_zero]
        rw [PiLp.inner_apply] at hw
        simp only [RCLike.inner_apply, conj_trivial] at hw
        have hsum : ∑ k : Fin n, p.1 k.succ * (spatialLift w) k.succ = ∑ k : Fin n, w k * y k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [spatialLift_succ, hypSpatialProj_apply, mul_comm]
        linarith [hsum, hw]
    refine ⟨fun i ↦ spatialLift (b i : Euc[n]), fun i ↦ ⟨?_, ?_⟩, fun i j ↦ ?_, fun i ↦ ?_⟩
    · exact hp_orth _ ((b i).2 y (Submodule.mem_span_singleton_self y))
    · have ho_orth : minkowskiInner (hypOrigin n).1 (spatialLift (b i : Euc[n])) = 0 := by
        rw [minkowskiInner_def, coe_hypOrigin]; simp [Fin.succ_ne_zero]
      dsimp only [N]
      rw [minkowskiInner_smul_left, minkowskiInner_sub_left, minkowskiInner_smul_left,
        hp_orth _ ((b i).2 y (Submodule.mem_span_singleton_self y)), ho_orth]; ring
    · rw [minkowskiInner_spatialLift]; exact orthFrameEuc_inner hn hy_ne i j
    · rw [hfd.fderiv]
      change (Real.sinh r)⁻¹ • Real.cosh r • spatialLift (b i : Euc[n]) +
        minkowskiInner p.1
          ((Real.sinh r)⁻¹ • Real.cosh r • spatialLift (b i : Euc[n])) • p.1 =
          (Real.cosh r / Real.sinh r) • spatialLift (b i : Euc[n])
      rw [minkowskiInner_smul_right, minkowskiInner_smul_right,
        hp_orth _ ((b i).2 y (Submodule.mem_span_singleton_self y)),
        mul_zero, mul_zero, zero_smul, add_zero, smul_smul, inv_mul_eq_div]

/-- For `2 ≤ n` and `r > 0`, the hyperbolic geodesic ball `spaceFormBall (hypOrigin n) r` satisfies
`HasSpaceFormPrincipalCurvatures` with outward unit normal `spaceFormSphereOutwardNormal` and
constant positive principal curvatures `Real.cosh r / Real.sinh r` (`> 1`). -/
theorem hasSpaceFormPrincipalCurvatures_hyperbolic_ball {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : 0 < r) :
    HasSpaceFormPrincipalCurvatures .hyperbolic n
      (spaceFormBall (k := .hyperbolic) (hypOrigin n) r)
      (spaceFormSphereOutwardNormal .hyperbolic n (hypOrigin n) r)
      (fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cosh r / Real.sinh r) :=
  hyperbolic_ball_principal_curvatures_aux hn hr

private noncomputable def hypRadialPoint {n : ℕ} (t : ℝ) (u : Euc[n]) (hu : ‖u‖ = 1) :
    HyperbolicSpace n :=
  ⟨WithLp.toLp 2 (Fin.cases (Real.cosh t) (fun i : Fin n ↦ Real.sinh t * u i)), by
    have hsum : ∑ i : Fin n, (Real.sinh t * u i) * (Real.sinh t * u i) = Real.sinh t ^ 2 := by
      have hu2 : ∑ i : Fin n, u i * u i = 1 := by
        have h := congrArg (· ^ 2) hu; rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq] using h
      calc ∑ i : Fin n, (Real.sinh t * u i) * (Real.sinh t * u i)
          = Real.sinh t ^ 2 * ∑ i : Fin n, u i * u i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = Real.sinh t ^ 2 := by rw [hu2, mul_one]
    refine ⟨Real.cosh_pos t, ?_⟩
    rw [minkowskiInner_def]; simp only [Fin.cases_zero, Fin.cases_succ]
    linarith [Real.cosh_sq_sub_sinh_sq t]⟩

private lemma hyperbolic_ball_touching_aux {n : ℕ} {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    let Ω : Set (HyperbolicSpace n) := {p | hypDist p (hypOrigin n) < r}
    0 < ρ ∧ ∀ p ∈ frontier Ω,
      (∃ c_in : HyperbolicSpace n,
        IsCompact {q : HyperbolicSpace n | hypDist q c_in ≤ ρ} ∧
        {q : HyperbolicSpace n | hypDist q c_in < ρ} ⊆ Ω ∧ hypDist p c_in = ρ) ∧
      (∃ c_out : HyperbolicSpace n,
        IsCompact {q : HyperbolicSpace n | hypDist q c_out ≤ ρ} ∧
        Disjoint {q : HyperbolicSpace n | hypDist q c_out < ρ} Ω ∧ hypDist p c_out = ρ) := by
  intro Ω
  have hr : 0 < r := lt_of_lt_of_le hρ hρr
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  rw [show frontier Ω = {p : HyperbolicSpace n | hypDist p (hypOrigin n) = r} from
    frontier_hypBall_aux hr]
  refine ⟨hρ, fun p hp ↦ ?_⟩
  have hp0 : p.1 0 = Real.cosh r := (hypDist_eq_iff_cosh hr.le).mp hp
  set y : Euc[n] := hypSpatialProj p
  have hy_norm : ‖y‖ = Real.sinh r := by
    have hmem : hypSpatialHomeomorph n p ∈ Metric.sphere (0 : Euc[n]) (Real.sinh r) :=
      image_hypSpatialHomeomorph_sphere hr ▸ ⟨p, hp, rfl⟩
    exact mem_sphere_zero_iff_norm.mp hmem
  set u : Euc[n] := (Real.sinh r)⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinh.le), hy_norm,
      inv_mul_cancel₀ hsinh.ne']
  have hdist_radial : ∀ t : ℝ, hypDist p (hypRadialPoint t u hu) = |r - t| := fun t ↦ by
    have hpu : ∑ i : Fin n, p.1 i.succ * u i = Real.sinh r := by
      have hyu : ∑ i : Fin n, y i * y i = Real.sinh r ^ 2 := by
        have h := congrArg (· ^ 2) hy_norm; rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq] using h
      calc ∑ i : Fin n, p.1 i.succ * u i
          = (Real.sinh r)⁻¹ * ∑ i : Fin n, y i * y i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hui : u i = (Real.sinh r)⁻¹ * y i := rfl
            have hyi : p.1 i.succ = y i := rfl
            rw [hui, hyi]; ring
        _ = Real.sinh r := by rw [hyu]; field_simp [hsinh.ne']
    have hM : -minkowskiInner p.1 (hypRadialPoint t u hu).1 = Real.cosh (r - t) := by
      rw [minkowskiInner_def, hp0]
      simp only [hypRadialPoint, Fin.cases_zero, Fin.cases_succ]
      have hsum : ∑ i : Fin n, p.1 i.succ * (Real.sinh t * u i) =
          Real.sinh t * ∑ i : Fin n, p.1 i.succ * u i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hpu, Real.cosh_sub]; ring
    rw [hypDist_def, hM, ← Real.cosh_abs (r - t), Real.arcosh_cosh (abs_nonneg _)]
  have horig_radial : ∀ t : ℝ, 0 ≤ t → hypDist (hypRadialPoint t u hu) (hypOrigin n) = t :=
    fun t ht ↦ by rw [hypOrigin_dist_eq_arcosh]; exact Real.arcosh_cosh ht
  refine ⟨⟨hypRadialPoint (r - ρ) u hu, isCompact_spaceFormClosedBall_hyperbolic _ ρ,
    fun q hq ↦ ?_, ?_⟩,
    ⟨hypRadialPoint (r + ρ) u hu, isCompact_spaceFormClosedBall_hyperbolic _ ρ,
    Set.disjoint_left.mpr fun q hq1 hq2 ↦ ?_, ?_⟩⟩
  · change hypDist q (hypOrigin n) < r
    have hq' : hypDist q (hypRadialPoint (r - ρ) u hu) < ρ := hq
    linarith [hypDist_triangle q (hypRadialPoint (r - ρ) u hu) (hypOrigin n),
      horig_radial (r - ρ) (by linarith)]
  · rw [hdist_radial, sub_sub_cancel, abs_of_pos hρ]
  · have hq1' : hypDist (hypRadialPoint (r + ρ) u hu) q < ρ := hypDist_comm _ _ ▸ hq1
    have hq2' : hypDist q (hypOrigin n) < r := hq2
    linarith [hypDist_triangle (hypRadialPoint (r + ρ) u hu) q (hypOrigin n),
      horig_radial (r + ρ) (by linarith)]
  · rw [hdist_radial, show r - (r + ρ) = -ρ by ring, abs_neg, abs_of_pos hρ]

/-- Every hyperbolic geodesic ball `spaceFormBall (hypOrigin n) r` (`r > 0`) satisfies
`HasSpaceFormTouchingBallCondition` for every radius `0 < ρ ≤ r`. -/
theorem hasSpaceFormTouchingBallCondition_hyperbolic_ball {n : ℕ} {r ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    HasSpaceFormTouchingBallCondition .hyperbolic n
      (spaceFormBall (k := .hyperbolic) (hypOrigin n) r) ρ :=
  hyperbolic_ball_touching_aux hρ hρr

/-! ### 4. Open-Hemisphere Geodesic Balls (`SpaceForm .openHemisphere n`) -/

private noncomputable instance instT2SpaceOpenHemisphere (n : ℕ) : T2Space (OpenHemisphere n) :=
  inferInstanceAs (T2Space {x : Euc[n + 1] // ‖x‖ = 1 ∧ 0 < x 0})

private def hemiSpatialProj {n : ℕ} (p : OpenHemisphere n) : Euc[n] :=
  WithLp.toLp 2 (fun i : Fin n ↦ p.1 i.succ)

@[simp] private lemma hemiSpatialProj_apply {n : ℕ} (p : OpenHemisphere n) (i : Fin n) :
    hemiSpatialProj p i = p.1 i.succ := rfl

private lemma hemiSpatialProj_norm_sq {n : ℕ} (p : OpenHemisphere n) :
    (p.1 0) ^ 2 + ‖hemiSpatialProj p‖ ^ 2 = 1 := by
  have h := congrArg (· ^ 2) p.2.1
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h
  have hsum : ∑ i : Fin n, ‖p.1 i.succ‖ ^ 2 = ‖hemiSpatialProj p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [Real.norm_eq_abs, sq_abs, hsum] at h; linarith

private noncomputable def hemiToUnitBall {n : ℕ} (p : OpenHemisphere n) :
    Metric.ball (0 : Euc[n]) 1 :=
  ⟨hemiSpatialProj p, mem_ball_zero_iff.mpr <| by
    nlinarith [hemiSpatialProj_norm_sq p, sq_pos_of_pos p.2.2, norm_nonneg (hemiSpatialProj p)]⟩

private noncomputable def hemiOfUnitBallVec {n : ℕ} (y : Euc[n]) : Euc[n + 1] :=
  WithLp.toLp 2 (Fin.cases (Real.sqrt (1 - ‖y‖ ^ 2)) (fun i : Fin n ↦ y i))

private lemma hemiOfUnitBall_mem {n : ℕ} (y : Metric.ball (0 : Euc[n]) 1) :
    ‖hemiOfUnitBallVec y.1‖ = 1 ∧ 0 < hemiOfUnitBallVec y.1 0 := by
  have hy : ‖y.1‖ < 1 := mem_ball_zero_iff.mp y.2
  have hpos : 0 < 1 - ‖y.1‖ ^ 2 := by nlinarith [norm_nonneg y.1]
  have hsq : ‖hemiOfUnitBallVec y.1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    have hsum : ∑ i : Fin n, ‖y.1 i‖ ^ 2 = ‖y.1‖ ^ 2 := (EuclideanSpace.norm_sq_eq y.1).symm
    simp only [hemiOfUnitBallVec, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt hpos.le, show ∑ i : Fin n, y.1 i ^ 2 = ‖y.1‖ ^ 2 by
      simpa [Real.norm_eq_abs, sq_abs] using hsum]
    ring
  have hv_nn : 0 ≤ ‖hemiOfUnitBallVec y.1‖ := norm_nonneg _
  exact ⟨(sq_eq_one_iff.mp hsq).resolve_right (by linarith), Real.sqrt_pos.mpr hpos⟩

private noncomputable def hemiOfUnitBall {n : ℕ} (y : Metric.ball (0 : Euc[n]) 1) :
    OpenHemisphere n :=
  ⟨hemiOfUnitBallVec y.1, hemiOfUnitBall_mem y⟩

private lemma continuous_hemiToUnitBall (n : ℕ) : Continuous (hemiToUnitBall (n := n)) := by
  have hf : Continuous (hemiSpatialProj (n := n)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.comp
        (continuous_subtype_val : Continuous (Subtype.val : OpenHemisphere n → Euc[n + 1])))
  exact hf.subtype_mk _

private lemma continuous_hemiOfUnitBall (n : ℕ) : Continuous (hemiOfUnitBall (n := n)) := by
  have hv : Continuous (hemiOfUnitBallVec (n := n)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Fin.cases (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
        (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) j)
  exact (hv.comp continuous_subtype_val).subtype_mk _

private noncomputable def hemiSpatialHomeomorph (n : ℕ) :
    OpenHemisphere n ≃ₜ Metric.ball (0 : Euc[n]) 1 where
  toFun := hemiToUnitBall
  invFun := hemiOfUnitBall
  left_inv p := by
    have hp : (p.1 0) ^ 2 = 1 - ‖hemiSpatialProj p‖ ^ 2 := by
      linarith [hemiSpatialProj_norm_sq p]
    apply Subtype.ext; ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
    change Real.sqrt (1 - ‖hemiSpatialProj p‖ ^ 2) = p.1 0
    rw [← hp, Real.sqrt_sq p.2.2.le]
  right_inv y := by apply Subtype.ext; ext i; rfl
  continuous_toFun := continuous_hemiToUnitBall n
  continuous_invFun := continuous_hemiOfUnitBall n

@[simp] private lemma coe_hemiSpatialHomeomorph {n : ℕ} (p : OpenHemisphere n) :
    (hemiSpatialHomeomorph n p).1 = hemiSpatialProj p := rfl

private lemma hemiNorthPole_dist_eq_arccos {n : ℕ} (p : OpenHemisphere n) :
    hemisphereDist p (hemisphereNorthPole n) = Real.arccos (p.1 0) := by
  have heq : inner ℝ p.1 (hemisphereNorthPole n).1 = p.1 0 := by
    rw [PiLp.inner_apply]; simp
  rw [hemisphereDist_def, heq]

private lemma hemiDist_lt_iff_cos {n : ℕ} {p : OpenHemisphere n} {r : ℝ}
    (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    hemisphereDist p (hemisphereNorthPole n) < r ↔ Real.cos r < p.1 0 := by
  have hp_le : p.1 0 ≤ 1 := by nlinarith [hemiSpatialProj_norm_sq p, p.2.2]
  rw [hemiNorthPole_dist_eq_arccos]
  conv_lhs => rw [← Real.arccos_cos hr0.le (by linarith [Real.pi_pos])]
  exact Real.strictAntiOn_arccos.lt_iff_gt ⟨by linarith [p.2.2], hp_le⟩ (Real.cos_mem_Icc r)

private lemma hemiDist_eq_iff_cos {n : ℕ} {p : OpenHemisphere n} {r : ℝ}
    (hr0 : 0 ≤ r) (hrπ : r < Real.pi / 2) :
    hemisphereDist p (hemisphereNorthPole n) = r ↔ p.1 0 = Real.cos r := by
  have hp_le : p.1 0 ≤ 1 := by nlinarith [hemiSpatialProj_norm_sq p, p.2.2]
  rw [hemiNorthPole_dist_eq_arccos]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.arccos_cos hr0 (by linarith [Real.pi_pos])]⟩
  have hc := congrArg Real.cos h
  rwa [Real.cos_arccos (by linarith [p.2.2]) hp_le] at hc

private lemma image_hemiSpatialHomeomorph_ball {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrπ : r < Real.pi / 2) :
    hemiSpatialHomeomorph n ''
        {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) < r} =
      (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
        Metric.ball (0 : Euc[n]) (Real.sin r) := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrπ⟩
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred, hemiDist_lt_iff_cos hr0 hrπ] at hp
    rw [mem_preimage, mem_ball_zero_iff, coe_hemiSpatialHomeomorph]
    nlinarith [hemiSpatialProj_norm_sq p, Real.cos_sq_add_sin_sq r, p.2.2, hcos, hsin,
      norm_nonneg (hemiSpatialProj p)]
  · intro hy; rw [mem_preimage, mem_ball_zero_iff] at hy
    refine ⟨(hemiSpatialHomeomorph n).symm y, ?_, (hemiSpatialHomeomorph n).apply_symm_apply y⟩
    rw [mem_ofPred, hemiDist_lt_iff_cos hr0 hrπ]
    have h0 := hemiSpatialProj_norm_sq ((hemiSpatialHomeomorph n).symm y)
    have hsymm : hemiSpatialProj ((hemiSpatialHomeomorph n).symm y) = y.1 :=
      congrArg Subtype.val ((hemiSpatialHomeomorph n).apply_symm_apply y)
    rw [hsymm] at h0
    nlinarith [Real.cos_sq_add_sin_sq r, ((hemiSpatialHomeomorph n).symm y).2.2, hcos, hsin,
      norm_nonneg y.1]

private lemma image_hemiSpatialHomeomorph_sphere {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrπ : r < Real.pi / 2) :
    hemiSpatialHomeomorph n ''
        {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r} =
      (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
        Metric.sphere (0 : Euc[n]) (Real.sin r) := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrπ⟩
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred, hemiDist_eq_iff_cos hr0.le hrπ] at hp
    rw [mem_preimage, mem_sphere_zero_iff_norm, coe_hemiSpatialHomeomorph]
    have h0 := hemiSpatialProj_norm_sq p
    rw [hp] at h0
    have hsq : ‖hemiSpatialProj p‖ ^ 2 = Real.sin r ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq r]
    nlinarith [norm_nonneg (hemiSpatialProj p), hsin]
  · intro hy; rw [mem_preimage, mem_sphere_zero_iff_norm] at hy
    refine ⟨(hemiSpatialHomeomorph n).symm y, ?_, (hemiSpatialHomeomorph n).apply_symm_apply y⟩
    rw [mem_ofPred, hemiDist_eq_iff_cos hr0.le hrπ]
    have h0 := hemiSpatialProj_norm_sq ((hemiSpatialHomeomorph n).symm y)
    have hsymm : hemiSpatialProj ((hemiSpatialHomeomorph n).symm y) = y.1 :=
      congrArg Subtype.val ((hemiSpatialHomeomorph n).apply_symm_apply y)
    rw [hsymm, hy] at h0
    nlinarith [Real.cos_sq_add_sin_sq r, ((hemiSpatialHomeomorph n).symm y).2.2, hcos]

private lemma frontier_preimage_ball_in_unitBall {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    frontier ((Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹' Metric.ball 0 s) =
      (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹' Metric.sphere 0 s := by
  let U : Set Euc[n] := Metric.ball 0 1
  have hsub : Metric.closedBall (0 : Euc[n]) s ⊆ U := Metric.closedBall_subset_ball hs1
  have himg_ball : (Subtype.val : U → Euc[n]) '' ((Subtype.val : U → Euc[n]) ⁻¹' Metric.ball 0 s) =
      Metric.ball 0 s := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_self_of_subset_left (Metric.ball_subset_closedBall.trans hsub)]
  have hcl : closure ((Subtype.val : U → Euc[n]) ⁻¹' Metric.ball 0 s) =
      (Subtype.val : U → Euc[n]) ⁻¹' Metric.closedBall 0 s := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, himg_ball,
      closure_ball 0 hs0.ne']
  have hint : interior ((Subtype.val : U → Euc[n]) ⁻¹' Metric.ball 0 s) =
      (Subtype.val : U → Euc[n]) ⁻¹' Metric.ball 0 s :=
    (Metric.isOpen_ball.preimage continuous_subtype_val).interior_eq
  rw [frontier, hcl, hint, ← preimage_sdiff, closedBall_sdiff_ball]

private lemma frontier_hemiBall_aux {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    frontier {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) < r} =
      {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r} := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hsin1 : Real.sin r < 1 := by
    have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrπ⟩
    nlinarith [Real.cos_sq_add_sin_sq r, sq_pos_of_pos hcos]
  apply (hemiSpatialHomeomorph n).injective.image_injective
  rw [Homeomorph.image_frontier (hemiSpatialHomeomorph n),
    image_hemiSpatialHomeomorph_ball hr0 hrπ, frontier_preimage_ball_in_unitBall hsin hsin1,
    image_hemiSpatialHomeomorph_sphere hr0 hrπ]

/-- In the open hemisphere `𝕊ⁿ_+`, for `0 < r < π / 2`, the frontier of
`spaceFormBall (hemisphereNorthPole n) r` equals `spaceFormSphere (hemisphereNorthPole n) r`. -/
theorem frontier_spaceFormBall_openHemisphere_northPole {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrπ : r < Real.pi / 2) :
    frontier (spaceFormBall (k := .openHemisphere) (hemisphereNorthPole n) r) =
      spaceFormSphere (k := .openHemisphere) (hemisphereNorthPole n) r :=
  frontier_hemiBall_aux hr0 hrπ

private lemma image_val_sphere_hemiNorthPole {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrπ : r < Real.pi / 2) :
    (Subtype.val : OpenHemisphere n → Euc[n + 1]) ''
        {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r} =
      (fun y : Euc[n] ↦ (WithLp.toLp 2 (Fin.cases (Real.cos r) fun i ↦ y i) : Euc[n + 1])) ''
        Metric.sphere (0 : Euc[n]) (Real.sin r) := by
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrπ⟩
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩
    have hp0 := (hemiDist_eq_iff_cos hr0.le hrπ).mp hp
    have hmem : hemiSpatialHomeomorph n p ∈
        (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
          Metric.sphere (0 : Euc[n]) (Real.sin r) :=
      image_hemiSpatialHomeomorph_sphere hr0 hrπ ▸ ⟨p, hp, rfl⟩
    have hy : ‖hemiSpatialProj p‖ = Real.sin r := mem_sphere_zero_iff_norm.mp hmem
    refine ⟨hemiSpatialProj p, mem_sphere_zero_iff_norm.mpr hy, ?_⟩
    ext j; exact Fin.cases hp0.symm (fun _ ↦ rfl) j
  · rintro ⟨y, hy, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    let v : Euc[n + 1] := WithLp.toLp 2 (Fin.cases (Real.cos r) fun i ↦ y i)
    have hnorm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        have hsum : ∑ i : Fin n, ‖y i‖ ^ 2 = ‖y‖ ^ 2 := (EuclideanSpace.norm_sq_eq y).symm
        simp only [v, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
        rw [show (∑ i : Fin n, y i ^ 2) = ‖y‖ ^ 2 by simpa [Real.norm_eq_abs, sq_abs] using hsum,
          hy]
        exact Real.cos_sq_add_sin_sq r
      have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
    let p : OpenHemisphere n := ⟨v, hnorm, hcos⟩
    exact ⟨p, (hemiDist_eq_iff_cos hr0.le hrπ).mpr rfl, rfl⟩

private lemma isometry_latitudeSlice {n : ℕ} (c : ℝ) :
    Isometry (fun y : Euc[n] ↦ (WithLp.toLp 2 (Fin.cases c fun i ↦ y i) : Euc[n + 1])) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]; simp

private lemma spaceFormHypersurfaceAreaENNReal_openHemisphere_sphere_eq {n : ℕ} {r : ℝ}
    (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) ''
        {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r}) =
      μHE[n - 1] (Metric.sphere (0 : Euc[n]) (Real.sin r)) := by
  rw [image_val_sphere_hemiNorthPole hr0 hrπ,
    (isometry_latitudeSlice (Real.cos r)).euclideanHausdorffMeasure_image]

/-- Every open-hemisphere geodesic sphere `spaceFormSphere (hemisphereNorthPole n) r` (`1 ≤ n`,
`0 < r < π / 2`) has finite `(n - 1)`-dimensional Riemannian hypersurface area. -/
theorem spaceFormHypersurfaceAreaENNReal_openHemisphere_sphere_lt_top {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    spaceFormHypersurfaceAreaENNReal .openHemisphere n
      (spaceFormSphere (k := .openHemisphere) (hemisphereNorthPole n) r) < ⊤ := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  change μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) ''
    {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r}) < ⊤
  rw [spaceFormHypersurfaceAreaENNReal_openHemisphere_sphere_eq hr0 hrπ]
  exact (measure_sphere_euc_pos_and_lt_top hn 0 hsin).2

/-- Every open-hemisphere geodesic sphere `spaceFormSphere (hemisphereNorthPole n) r` (`1 ≤ n`,
`0 < r < π / 2`) has strictly positive `(n - 1)`-dimensional Riemannian hypersurface area. -/
theorem spaceFormHypersurfaceArea_openHemisphere_sphere_pos {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    0 < spaceFormHypersurfaceArea .openHemisphere n
      (spaceFormSphere (k := .openHemisphere) (hemisphereNorthPole n) r) := by
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  change 0 < (μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) ''
    {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r})).toReal
  rw [spaceFormHypersurfaceAreaENNReal_openHemisphere_sphere_eq hr0 hrπ]
  exact (measure_sphere_euc_pos_and_lt_top hn 0 hsin).1

private lemma openHemisphere_ball_principal_curvatures_aux {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    let Ω : Set (OpenHemisphere n) := {p | hemisphereDist p (hemisphereNorthPole n) < r}
    let N : OpenHemisphere n → Euc[n + 1] :=
      fun p ↦ (Real.sin r)⁻¹ • (Real.cos r • p.1 - (hemisphereNorthPole n).1)
    let κ : OpenHemisphere n → Euc[n - 1] :=
      fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cos r / Real.sin r
    IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsCompact (closure Ω) ∧
      IsPreconnected Ω ∧ IsPreconnected (frontier Ω) ∧
      μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) '' frontier Ω) < ⊤ ∧
      ContinuousOn κ (frontier Ω) ∧
      ∀ p ∈ frontier Ω,
        κ p ∈ orderedTupleSet (n - 1) ∧
        inner ℝ p.1 (N p) = 0 ∧
        ‖N p‖ = 1 ∧
        ∃ (U : Set Euc[n + 1]) (φ : Euc[n + 1] → ℝ) (N_ext : Euc[n + 1] → Euc[n + 1]),
          IsOpen U ∧ p.1 ∈ U ∧ ContDiffOn ℝ 2 φ U ∧ ContDiffOn ℝ 1 N_ext U ∧
          (∀ q : OpenHemisphere n, q.1 ∈ U →
            (q ∈ Ω ↔ φ q.1 < 0) ∧ (q ∈ frontier Ω ↔ φ q.1 = 0)) ∧
          (gradient φ p.1 - inner ℝ p.1 (gradient φ p.1) • p.1) ≠ 0 ∧
          N p = ‖gradient φ p.1 - inner ℝ p.1 (gradient φ p.1) • p.1‖⁻¹ •
            (gradient φ p.1 - inner ℝ p.1 (gradient φ p.1) • p.1) ∧
          (∀ q ∈ frontier Ω, q.1 ∈ U → N_ext q.1 = N q) ∧
          ∃ e : Fin (n - 1) → Euc[n + 1],
            (∀ i, inner ℝ p.1 (e i) = 0 ∧ inner ℝ (N p) (e i) = 0) ∧
            (∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) ∧
            ∀ i, (fderiv ℝ N_ext p.1 (e i) -
              inner ℝ p.1 (fderiv ℝ N_ext p.1 (e i)) • p.1) = κ p i • e i := by
  intro Ω N κ
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrπ⟩
  have hsin1 : Real.sin r < 1 := by nlinarith [Real.cos_sq_add_sin_sq r, sq_pos_of_pos hcos]
  have hfr : frontier Ω = {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r} :=
    frontier_hemiBall_aux hr0 hrπ
  have hΩ_pre : Ω = hemiSpatialHomeomorph n ⁻¹'
      ((Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
        Metric.ball (0 : Euc[n]) (Real.sin r)) := by
    rw [← image_hemiSpatialHomeomorph_ball hr0 hrπ,
      (hemiSpatialHomeomorph n).injective.preimage_image]
  have hcb_compact : IsCompact {p : OpenHemisphere n |
      hemisphereDist p (hemisphereNorthPole n) ≤ r} :=
    isCompact_spaceFormClosedBall_openHemisphere (by rw [hemisphereDist_self, zero_add]; exact hrπ)
  have hcl_compact : IsCompact (closure Ω) :=
    hcb_compact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ (hp : hemisphereDist _ (hemisphereNorthPole n) < r) ↦ le_of_lt hp)
        hcb_compact.isClosed)
  have hΩ_bdd : Bornology.IsBounded Ω := by
    let S : Set {x : Euc[n + 1] // ‖x‖ = 1 ∧ 0 < x 0} := Ω
    have hclS : IsCompact (closure S) := hcl_compact
    exact hclS.isBounded.subset subset_closure
  have hΩ_conn : IsPreconnected Ω := by
    have hpre_sub : IsPreconnected
        ((Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
          Metric.ball (0 : Euc[n]) (Real.sin r)) := by
      let f : Metric.ball (0 : Euc[n]) (Real.sin r) → Metric.ball (0 : Euc[n]) 1 :=
        fun z ↦ ⟨z.1, Metric.ball_subset_ball hsin1.le z.2⟩
      have hf : Continuous f := continuous_subtype_val.subtype_mk _
      have hrng : Set.range f =
          (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
            Metric.ball (0 : Euc[n]) (Real.sin r) := by
        ext z; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩⟩
      have : PreconnectedSpace (Metric.ball (0 : Euc[n]) (Real.sin r)) :=
        Subtype.preconnectedSpace (convex_ball (0 : Euc[n]) (Real.sin r)).isPreconnected
      exact hrng ▸ isPreconnected_range hf
    have himg := hpre_sub.image _ (hemiSpatialHomeomorph n).symm.continuous.continuousOn
    rw [← image_hemiSpatialHomeomorph_ball hr0 hrπ] at himg
    have heq : (hemiSpatialHomeomorph n).symm '' (hemiSpatialHomeomorph n '' Ω) = Ω := by
      ext q; simp
    exact heq ▸ himg
  have hfr_conn : IsPreconnected (frontier Ω) := by
    rw [hfr]
    have hpre_sph : IsPreconnected
        ((Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
          Metric.sphere (0 : Euc[n]) (Real.sin r)) := by
      let f : Metric.sphere (0 : Euc[n]) (Real.sin r) → Metric.ball (0 : Euc[n]) 1 :=
        fun z ↦ ⟨z.1, Metric.closedBall_subset_ball hsin1 (Metric.sphere_subset_closedBall z.2)⟩
      have hf : Continuous f := continuous_subtype_val.subtype_mk _
      have hrng : Set.range f =
          (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
            Metric.sphere (0 : Euc[n]) (Real.sin r) := by
        ext z; exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hz ↦ ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩⟩
      have : PreconnectedSpace (Metric.sphere (0 : Euc[n]) (Real.sin r)) :=
        Subtype.preconnectedSpace (isPreconnected_sphere_euc hn (0 : Euc[n]) (Real.sin r))
      exact hrng ▸ isPreconnected_range hf
    have himg := hpre_sph.image _ (hemiSpatialHomeomorph n).symm.continuous.continuousOn
    rw [← image_hemiSpatialHomeomorph_sphere hr0 hrπ] at himg
    have heq : (hemiSpatialHomeomorph n).symm ''
        (hemiSpatialHomeomorph n ''
          {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r}) =
        {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r} := by
      ext q; simp
    exact heq ▸ himg
  have harea : μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) '' frontier Ω) < ⊤ := by
    have h1 : μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) '' frontier Ω) =
        μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) ''
          {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r}) :=
      congrArg (fun S : Set (OpenHemisphere n) ↦
        μHE[n - 1] ((Subtype.val : OpenHemisphere n → Euc[n + 1]) '' S)) hfr
    exact h1.trans_lt ((spaceFormHypersurfaceAreaENNReal_openHemisphere_sphere_eq hr0 hrπ).trans_lt
      (measure_sphere_euc_pos_and_lt_top (by omega) 0 hsin).2)
  refine ⟨hΩ_pre ▸ (Metric.isOpen_ball.preimage continuous_subtype_val).preimage
      (hemiSpatialHomeomorph n).continuous,
    ⟨hemisphereNorthPole n, by
      change hemisphereDist (hemisphereNorthPole n) (hemisphereNorthPole n) < r
      rwa [hemisphereDist_self]⟩,
    hΩ_bdd, hcl_compact, hΩ_conn, hfr_conn, harea, continuousOn_const, fun p hp ↦ ?_⟩
  have hp_sph : hemisphereDist p (hemisphereNorthPole n) = r := by rw [hfr] at hp; exact hp
  have hp0 : p.1 0 = Real.cos r := (hemiDist_eq_iff_cos hr0.le hrπ).mp hp_sph
  set y : Euc[n] := hemiSpatialProj p
  have hy_norm : ‖y‖ = Real.sin r := by
    have hmem : hemiSpatialHomeomorph n p ∈
        (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
          Metric.sphere (0 : Euc[n]) (Real.sin r) :=
      image_hemiSpatialHomeomorph_sphere hr0 hrπ ▸ ⟨p, hp_sph, rfl⟩
    exact mem_sphere_zero_iff_norm.mp hmem
  have hy_ne : y ≠ 0 := fun h ↦ hsin.ne' (by simpa [h] using hy_norm.symm)
  let φ : Euc[n + 1] → ℝ := fun x ↦ Real.cos r - x 0
  let N_ext : Euc[n + 1] → Euc[n + 1] :=
    fun x ↦ (Real.sin r)⁻¹ • (Real.cos r • x - (hemisphereNorthPole n).1)
  have hgradφ : gradient φ p.1 = -(hemisphereNorthPole n).1 := by
    have hfd : HasFDerivAt φ (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) p.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.const_sub (Real.cos r)
    have hdual : -EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)) =
        InnerProductSpace.toDual ℝ Euc[n + 1] (-(hemisphereNorthPole n).1) := by
      ext v; simp [PiLp.inner_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hfd)).gradient
  have hsgrad : gradient φ p.1 - inner ℝ p.1 (gradient φ p.1) • p.1 =
      Real.cos r • p.1 - (hemisphereNorthPole n).1 := by
    rw [hgradφ, inner_neg_right, show inner ℝ p.1 (hemisphereNorthPole n).1 = Real.cos r by
      rw [PiLp.inner_apply]; simp [hp0]]
    ext j; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsnorm : ‖Real.cos r • p.1 - (hemisphereNorthPole n).1‖ = Real.sin r := by
    have hsq : ‖Real.cos r • p.1 - (hemisphereNorthPole n).1‖ ^ 2 = Real.sin r ^ 2 := by
      have hp_o : inner ℝ p.1 (hemisphereNorthPole n).1 = Real.cos r := by
        rw [PiLp.inner_apply]; simp [hp0]
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hcos.le, mul_pow, p.2.1,
        (hemisphereNorthPole n).2.1, real_inner_smul_left, hp_o]
      linarith [Real.cos_sq_add_sin_sq r]
    nlinarith [norm_nonneg (Real.cos r • p.1 - (hemisphereNorthPole n).1), hsin]
  have htanN : inner ℝ p.1 (N p) = 0 :=
    isSpaceFormTangent_spaceFormSphereOutwardNormal (k := .openHemisphere) hp_sph
  have hnormN : ‖N p‖ = 1 :=
    spaceFormTangentNorm_spaceFormSphereOutwardNormal (k := .openHemisphere) hr0 hp_sph
  refine ⟨const_mem_orderedTupleSet (n - 1) (Real.cos r / Real.sin r), htanN, hnormN,
    Set.univ, φ, N_ext, isOpen_univ, mem_univ _,
    (contDiff_const.sub (contDiff_proj_euc 0 (k := 2))).contDiffOn,
    (((contDiff_id.const_smul (Real.cos r)).sub contDiff_const).const_smul
      (Real.sin r)⁻¹).contDiffOn,
    fun q _ ↦ ⟨?_, ?_⟩, ?_, ?_, fun _ _ _ ↦ rfl, ?_⟩
  · change hemisphereDist q (hemisphereNorthPole n) < r ↔ Real.cos r - q.1 0 < 0
    rw [hemiDist_lt_iff_cos hr0 hrπ, sub_lt_zero]
  · rw [hfr, mem_ofPred, hemiDist_eq_iff_cos hr0.le hrπ, sub_eq_zero, eq_comm]
  · rw [hsgrad]; intro h0; rw [h0, norm_zero] at hsnorm; linarith
  · rw [hsgrad, hsnorm]
  · let b := orthFrameEuc hn hy_ne
    have hfd : HasFDerivAt N_ext
        ((Real.sin r)⁻¹ • Real.cos r • ContinuousLinearMap.id ℝ Euc[n + 1]) p.1 :=
      (((hasFDerivAt_id p.1).const_smul (Real.cos r)).sub_const
        (hemisphereNorthPole n).1).const_smul (Real.sin r)⁻¹
    have hp_orth : ∀ w : Euc[n], inner ℝ y w = 0 → inner ℝ p.1 (spatialLift w) = 0 :=
      fun w hw ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_succ]
        rw [PiLp.inner_apply] at hw
        simp only [spatialLift_zero, spatialLift_succ, RCLike.inner_apply, conj_trivial,
          zero_mul, zero_add] at hw ⊢
        exact hw
    refine ⟨fun i ↦ spatialLift (b i : Euc[n]), fun i ↦ ⟨?_, ?_⟩, fun i j ↦ ?_, fun i ↦ ?_⟩
    · exact hp_orth _ ((b i).2 y (Submodule.mem_span_singleton_self y))
    · have ho_orth : inner ℝ (hemisphereNorthPole n).1 (spatialLift (b i : Euc[n])) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_succ]; simp
      dsimp only [N]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        hp_orth _ ((b i).2 y (Submodule.mem_span_singleton_self y)), ho_orth]; ring
    · rw [inner_spatialLift]; exact orthFrameEuc_inner hn hy_ne i j
    · rw [hfd.fderiv]
      change (Real.sin r)⁻¹ • Real.cos r • spatialLift (b i : Euc[n]) -
        inner ℝ p.1 ((Real.sin r)⁻¹ • Real.cos r • spatialLift (b i : Euc[n])) • p.1 =
          (Real.cos r / Real.sin r) • spatialLift (b i : Euc[n])
      rw [real_inner_smul_right, real_inner_smul_right,
        hp_orth _ ((b i).2 y (Submodule.mem_span_singleton_self y)),
        mul_zero, mul_zero, zero_smul, sub_zero, smul_smul, inv_mul_eq_div]

/-- For `2 ≤ n` and `0 < r < π / 2`, the open-hemisphere geodesic ball
`spaceFormBall (hemisphereNorthPole n) r` satisfies `HasSpaceFormPrincipalCurvatures` with outward
unit normal `spaceFormSphereOutwardNormal` and constant positive principal curvatures
`Real.cos r / Real.sin r` (`> 0`). -/
theorem hasSpaceFormPrincipalCurvatures_openHemisphere_ball {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    HasSpaceFormPrincipalCurvatures .openHemisphere n
      (spaceFormBall (k := .openHemisphere) (hemisphereNorthPole n) r)
      (spaceFormSphereOutwardNormal .openHemisphere n (hemisphereNorthPole n) r)
      (fun _ ↦ WithLp.toLp 2 fun _ : Fin (n - 1) ↦ Real.cos r / Real.sin r) :=
  openHemisphere_ball_principal_curvatures_aux hn hr0 hrπ

private noncomputable def hemiRadialPoint {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htπ : t < Real.pi / 2)
    (u : Euc[n]) (hu : ‖u‖ = 1) : OpenHemisphere n :=
  let v : Euc[n + 1] := WithLp.toLp 2 (Fin.cases (Real.cos t) (fun i : Fin n ↦ Real.sin t * u i))
  ⟨v, by
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩
    have hsq : ‖v‖ ^ 2 = 1 := by
      have hu2 : ∑ i : Fin n, u i ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu; rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [v, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs,
        mul_pow, ← Finset.mul_sum, hu2, mul_one]
      exact Real.cos_sq_add_sin_sq t
    have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
    exact ⟨(sq_eq_one_iff.mp hsq).resolve_right (by linarith), hcos⟩⟩

private lemma openHemisphere_ball_touching_aux {n : ℕ} {r ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrπ : r + 2 * ρ < Real.pi / 2) :
    let Ω : Set (OpenHemisphere n) := {p | hemisphereDist p (hemisphereNorthPole n) < r}
    0 < ρ ∧ ∀ p ∈ frontier Ω,
      (∃ c_in : OpenHemisphere n,
        IsCompact {q : OpenHemisphere n | hemisphereDist q c_in ≤ ρ} ∧
        {q : OpenHemisphere n | hemisphereDist q c_in < ρ} ⊆ Ω ∧ hemisphereDist p c_in = ρ) ∧
      (∃ c_out : OpenHemisphere n,
        IsCompact {q : OpenHemisphere n | hemisphereDist q c_out ≤ ρ} ∧
        Disjoint {q : OpenHemisphere n | hemisphereDist q c_out < ρ} Ω ∧
        hemisphereDist p c_out = ρ) := by
  intro Ω
  have hr0 : 0 < r := lt_of_lt_of_le hρ hρr
  have hr_lt : r < Real.pi / 2 := by linarith
  have hsin : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  rw [show frontier Ω = {p : OpenHemisphere n | hemisphereDist p (hemisphereNorthPole n) = r} from
    frontier_hemiBall_aux hr0 hr_lt]
  refine ⟨hρ, fun p hp ↦ ?_⟩
  have hp0 : p.1 0 = Real.cos r := (hemiDist_eq_iff_cos hr0.le hr_lt).mp hp
  set y : Euc[n] := hemiSpatialProj p
  have hy_norm : ‖y‖ = Real.sin r := by
    have hmem : hemiSpatialHomeomorph n p ∈
        (Subtype.val : Metric.ball (0 : Euc[n]) 1 → Euc[n]) ⁻¹'
          Metric.sphere (0 : Euc[n]) (Real.sin r) :=
      image_hemiSpatialHomeomorph_sphere hr0 hr_lt ▸ ⟨p, hp, rfl⟩
    exact mem_sphere_zero_iff_norm.mp hmem
  set u : Euc[n] := (Real.sin r)⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), hy_norm,
      inv_mul_cancel₀ hsin.ne']
  have hdist_radial : ∀ (t : ℝ) (ht0 : 0 ≤ t) (htπ : t < Real.pi / 2),
      hemisphereDist p (hemiRadialPoint ht0 htπ u hu) = |r - t| := fun t ht0 htπ ↦ by
    have hpu : ∑ i : Fin n, u i * p.1 i.succ = Real.sin r := by
      have hyu : ∑ i : Fin n, y i * y i = Real.sin r ^ 2 := by
        have h := congrArg (· ^ 2) hy_norm; rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq] using h
      calc ∑ i : Fin n, u i * p.1 i.succ
          = (Real.sin r)⁻¹ * ∑ i : Fin n, y i * y i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hui : u i = (Real.sin r)⁻¹ * y i := rfl
            have hyi : p.1 i.succ = y i := rfl
            rw [hui, hyi]; ring
        _ = Real.sin r := by rw [hyu]; field_simp [hsin.ne']
    have hI : inner ℝ p.1 (hemiRadialPoint ht0 htπ u hu).1 = Real.cos (r - t) := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ, hp0]
      simp only [hemiRadialPoint, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial]
      have hsum : ∑ i : Fin n, (Real.sin t * u i) * p.1 i.succ =
          Real.sin t * ∑ i : Fin n, u i * p.1 i.succ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hpu, Real.cos_sub]; ring
    have habs_pi : |r - t| ≤ Real.pi := by
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    rw [hemisphereDist_def, hI, ← Real.cos_abs (r - t), Real.arccos_cos (abs_nonneg _) habs_pi]
  have horig_radial : ∀ (t : ℝ) (ht0 : 0 ≤ t) (htπ : t < Real.pi / 2),
      hemisphereDist (hemiRadialPoint ht0 htπ u hu) (hemisphereNorthPole n) = t :=
    fun t ht0 htπ ↦ by
      rw [hemiNorthPole_dist_eq_arccos]
      exact Real.arccos_cos ht0 (by linarith [Real.pi_pos])
  let c_in := hemiRadialPoint (by linarith : 0 ≤ r - ρ) (by linarith : r - ρ < Real.pi / 2) u hu
  let c_out := hemiRadialPoint (by linarith : 0 ≤ r + ρ) (by linarith : r + ρ < Real.pi / 2) u hu
  refine ⟨⟨c_in, isCompact_spaceFormClosedBall_openHemisphere (by
      rw [horig_radial (r - ρ)]; linarith), fun q hq ↦ ?_, ?_⟩,
    ⟨c_out, isCompact_spaceFormClosedBall_openHemisphere (by
      rw [horig_radial (r + ρ)]; linarith), Set.disjoint_left.mpr fun q hq1 hq2 ↦ ?_, ?_⟩⟩
  · change hemisphereDist q (hemisphereNorthPole n) < r
    have hq' : hemisphereDist q c_in < ρ := hq
    linarith [hemisphereDist_triangle q c_in (hemisphereNorthPole n),
      horig_radial (r - ρ) (by linarith) (by linarith)]
  · rw [hdist_radial (r - ρ), sub_sub_cancel, abs_of_pos hρ]
  · have hq1' : hemisphereDist c_out q < ρ := hemisphereDist_comm _ _ ▸ hq1
    have hq2' : hemisphereDist q (hemisphereNorthPole n) < r := hq2
    linarith [hemisphereDist_triangle c_out q (hemisphereNorthPole n),
      horig_radial (r + ρ) (by linarith) (by linarith)]
  · rw [hdist_radial (r + ρ), show r - (r + ρ) = -ρ by ring, abs_neg, abs_of_pos hρ]

/-- Every open-hemisphere geodesic ball `spaceFormBall (hemisphereNorthPole n) r` (`0 < r < π / 2`)
satisfies `HasSpaceFormTouchingBallCondition` for every radius `0 < ρ ≤ r` with
`r + 2 * ρ < π / 2`. -/
theorem hasSpaceFormTouchingBallCondition_openHemisphere_ball {n : ℕ} {r ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrπ : r + 2 * ρ < Real.pi / 2) :
    HasSpaceFormTouchingBallCondition .openHemisphere n
      (spaceFormBall (k := .openHemisphere) (hemisphereNorthPole n) r) ρ :=
  openHemisphere_ball_touching_aux hρ hρr hrπ

end HypersurfaceRigidity
