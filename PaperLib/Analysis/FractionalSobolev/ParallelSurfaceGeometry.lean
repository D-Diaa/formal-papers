module

public import PaperLib.Analysis.FractionalSobolev.HyperplaneAntisymmetric
public import PaperLib.Analysis.PDE.SerrinSoap.BoundaryCollar
public import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneDefect
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity

/-!
# Geometric Preliminaries for Fractional Parallel-Surface Stability

This module provides the purely geometric tools for quantitative moving planes on parallel domains
`Ω = G + B_R(0)`:

1. **Householder coordinate rotation** (`PaperLib.FractionalSobolev.orthoToFirstCoord`): maps any
   unit vector `e ∈ ℝⁿ` to `e₀ = EuclideanSpace.single 0 1`, intertwining `reflectPlane e lam` with
   `hyperplaneReflect lam`.
2. **`C¹` outward normal and exterior-ball rigidity**
   (`PaperLib.FractionalSobolev.c1_hasOutwardUnitNormalAt`,
   `PaperLib.FractionalSobolev.ext_ball_normal_eq_neg_inward_c1`): constructs inward/outward rays
   and boundary tangent curves from `HasCkHolderBoundary 1 0 r₀ M G`, and shows an exterior tangent
   ball to `G` at `q ∈ ∂G` determines the unique outward normal `-ν_in`.
3. **Purely geometric critical touching point**
   (`PaperLib.FractionalSobolev.interior_closure_eq_of_hasOutwardUnitNormal`,
   `PaperLib.FractionalSobolev.exists_critical_touching_point_geom`): for any bounded `C²` domain
   `Ω` with uniform interior ball radius `r_in`, shows `reflectPlane e (critLevel Ω e)` maps the
   critical cap into `Ω` and locates a critical touching point `p ∈ ∂Ω` (either internal boundary
   tangency or orthogonal-normal tangency) using only the `C²` exterior quadratic trap.

## References

* G. Ciraolo, S. Dipierro, G. Poggesi, L. Pollastro, and E. Valdinoci, *Symmetry and quantitative
  stability for the parallel surface fractional torsion problem*, Trans. Amer. Math. Soc. **376**
  (2023), no. 5, 3515–3540. DOI: `10.1090/tran/8837`.
* J. Serrin, *A symmetry problem in potential theory*, Arch. Ration. Mech. Anal. **43** (1971),
  304–318. DOI: `10.1007/BF00250468`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE Topology
open scoped NNReal ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.FractionalSobolev

/-! ### Section 1: Householder Orthogonal Rotation to the First Coordinate -/

/-- Inner product with `EuclideanSpace.single 0 1` extracts the 0-th coordinate. -/
private lemma inner_single_zero {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, EuclideanSpace.single (0 : Fin n) (1 : ℝ)⟫ = x 0 := by
  simp [EuclideanSpace.inner_single_right]

/-- Householder orthogonal reflection (or identity when `e = e₀`) mapping a unit vector `e ∈ ℝⁿ`
to the first standard basis vector `e₀ = EuclideanSpace.single 0 1`. -/
def orthoToFirstCoord {n : ℕ} [NeZero n] {e : EuclideanSpace ℝ (Fin n)} (_he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  by_cases h : e = e₀
  · exact LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))
  · let u : EuclideanSpace ℝ (Fin n) := e - e₀
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr h
    have hu_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
    let Qfun : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ x - (2 * ⟪x, u⟫ / ‖u‖ ^ 2) • u
    have hadd : ∀ x y, Qfun (x + y) = Qfun x + Qfun y := fun x y ↦ by
      dsimp only [Qfun]
      rw [inner_add_left, mul_add, add_div, add_smul]
      abel
    have hsmul : ∀ (c : ℝ) x, Qfun (c • x) = c • Qfun x := fun c x ↦ by
      dsimp only [Qfun]
      rw [real_inner_smul_left]
      conv_rhs => rw [smul_sub, smul_smul]
      congr 2
      ring
    have hinv : ∀ x, Qfun (Qfun x) = x := fun x ↦ by
      dsimp only [Qfun]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (⟪x, u⟫ - 2 * ⟪x, u⟫ / ‖u‖ ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ 2 =
          -(2 * ⟪x, u⟫ / ‖u‖ ^ 2) := by
        field_simp [hu_sq]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖Qfun x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖Qfun x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp only [Qfun]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
          mul_pow, sq_abs]
        field_simp [hu_sq]; ring
      nlinarith [norm_nonneg (Qfun x), norm_nonneg x]
    exact
      { toFun := Qfun
        invFun := Qfun
        map_add' := hadd
        map_smul' := hsmul
        left_inv := hinv
        right_inv := hinv
        norm_map' := hnorm }

/-- `orthoToFirstCoord he` maps `e` to `EuclideanSpace.single 0 1`. -/
theorem orthoToFirstCoord_apply_self {n : ℕ} [NeZero n] {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) :
    orthoToFirstCoord he e = EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
  dsimp only [orthoToFirstCoord]
  split_ifs with h
  · simpa [e₀] using h
  · change e - (2 * ⟪e, e - e₀⟫ / ‖e - e₀‖ ^ 2) • (e - e₀) = e₀
    have hu_sq : ‖e - e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    have hnum : 2 * ⟪e, e - e₀⟫ = ‖e - e₀‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he, norm_sub_sq_real, he, he₀_norm]
      ring
    rw [hnum, div_self hu_sq, one_smul, sub_sub_cancel]

/-- The 0-th coordinate of `orthoToFirstCoord he x` equals `⟪x, e⟫`. -/
theorem orthoToFirstCoord_apply_zero {n : ℕ} [NeZero n] {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (orthoToFirstCoord he x) 0 = ⟪x, e⟫ := by
  rw [← inner_single_zero, ← orthoToFirstCoord_apply_self he, LinearIsometryEquiv.inner_map_map]

/-- `orthoToFirstCoord he` intertwines `reflectPlane e lam` with `hyperplaneReflect lam`. -/
theorem orthoToFirstCoord_reflectPlane {n : ℕ} [NeZero n] {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthoToFirstCoord he (reflectPlane e lam x) =
      hyperplaneReflect lam (orthoToFirstCoord he x) := by
  rw [reflectPlane_apply, map_add, map_smul, orthoToFirstCoord_apply_self he,
    ← orthoToFirstCoord_apply_zero he x]
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hyperplaneReflect_apply]
  have hs : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i = if i = 0 then 1 else 0 := by
    simp [EuclideanSpace.single]
  rw [hs]
  split_ifs with h
  · subst h; ring
  · ring

/-- Inverse intertwining: `(orthoToFirstCoord he).symm (hyperplaneReflect lam y)` equals
`reflectPlane e lam ((orthoToFirstCoord he).symm y)`. -/
theorem orthoToFirstCoord_symm_hyperplaneReflect {n : ℕ} [NeZero n] {e : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (orthoToFirstCoord he).symm (hyperplaneReflect lam y) =
      reflectPlane e lam ((orthoToFirstCoord he).symm y) := by
  apply (orthoToFirstCoord he).injective
  rw [LinearIsometryEquiv.apply_symm_apply, orthoToFirstCoord_reflectPlane,
    LinearIsometryEquiv.apply_symm_apply]

/-! ### Section 2: `C¹` Domain Outward Normals and Exterior-Ball Uniqueness -/

private def vertCLM' {d : ℕ} (hd : 0 < d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private lemma vertCLM'_apply {d : ℕ} (hd : 0 < d) (y : EuclideanSpace ℝ (Fin d)) :
    vertCLM' hd y = verticalCoord y := by
  rw [verticalCoord_apply_of_pos hd]; rfl

private def tangCLM' (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  LinearMap.mkContinuous
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by ext i; simp }
    1
    (fun x ↦ by rw [one_mul]; exact norm_tangentialCoord_le x)

private lemma tangCLM'_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    tangCLM' d y = tangentialCoord y := rfl

/-- Every boundary point `z ∈ frontier G` of a `C¹` domain (`HasCkHolderBoundary 1 0 r₀ M G`)
admits a unit inward vector `ν_in` such that `HasOutwardUnitNormalAt G (-ν_in) z`. -/
theorem c1_hasOutwardUnitNormalAt {d : ℕ} {r₀ M : ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : HasCkHolderBoundary 1 0 r₀ M G)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ frontier G) :
    ∃ ν_in : EuclideanSpace ℝ (Fin d), ‖ν_in‖ = 1 ∧ HasOutwardUnitNormalAt G (-ν_in) z := by
  rcases hasCkHolderBoundary_iff.mp hG with ⟨hd_pos, _, _, _, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, h0, hcd, hbd, -, hmatch⟩ := hcharts z hz
  have hprof_diff : Differentiable ℝ C.profile := hcd.differentiable one_ne_zero
  have hprof_lip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
    have hd1 : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
      rw [← norm_iteratedFDeriv_one]; exact hbd 1 le_rfl y'
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hprof_diff x)
        (fun x _ ↦ hd1 x) (mem_univ b) (mem_univ a)
  let Φ_loc : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ vertCLM' hd_pos y - C.profile (tangCLM' d y)
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    vertCLM' hd_pos - (fderiv ℝ C.profile 0).comp (tangCLM' d)
  have hΦ_fd0 : HasFDerivAt Φ_loc L₀ 0 := by
    have h1 := (vertCLM' hd_pos).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin d)))
    have h2 : HasFDerivAt (fun y ↦ C.profile (tangCLM' d y))
        ((fderiv ℝ C.profile 0).comp (tangCLM' d)) 0 := by
      have ht0 : tangCLM' d 0 = 0 := map_zero _
      have h2a := (ht0.symm ▸ (hprof_diff 0).hasFDerivAt).comp (0 : EuclideanSpace ℝ (Fin d))
        ((tangCLM' d).hasFDerivAt (x := 0))
      simpa only [ht0, Function.comp_def] using h2a
    exact h1.sub h2
  let e_last : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have he_last_norm : ‖e_last‖ = 1 := by
    have hsq : ‖e_last‖ ^ 2 = 1 := by
      dsimp only [e_last]
      rw [norm_sq_euclideanSplitJoin hd_pos, norm_zero, zero_pow two_ne_zero, zero_add, one_pow]
    nlinarith [norm_nonneg e_last]
  have hL₀_elast : L₀ e_last = 1 := by
    dsimp only [L₀, e_last]
    rw [sub_apply, ContinuousLinearMap.comp_apply,
      vertCLM'_apply hd_pos, verticalCoord_euclideanSplitJoin hd_pos,
      tangCLM'_apply, tangentialCoord_euclideanSplitJoin, map_zero, sub_zero]
  let w₀ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm L₀
  have hw₀_toDual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w₀ = L₀ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply L₀
  set s₀ : ℝ := ‖w₀‖
  have hs₀_pos : 0 < s₀ := by
    have hs₀_eq : s₀ = ‖L₀‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map L₀
    rw [hs₀_eq]
    have h1 := L₀.le_opNorm e_last
    rw [hL₀_elast, Real.norm_eq_abs, abs_one, he_last_norm, mul_one] at h1
    linarith
  let ν_in : EuclideanSpace ℝ (Fin d) := C.rotation.symm (s₀⁻¹ • w₀)
  have hν_unit : ‖ν_in‖ = 1 := by
    dsimp only [ν_in]
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs₀_pos), inv_mul_cancel₀ hs₀_pos.ne']
  have hw₀_eq : w₀ = s₀ • C.rotation ν_in := by
    dsimp only [ν_in]
    rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs₀_pos.ne', one_smul]
  have hmem_G_ball : ∀ x ∈ ball z r₀, x ∈ G ↔ 0 < Φ_loc (C.toCoord x) := fun x hx ↦ by
    have hxb : x ∈ ball C.center r₀ := by rwa [hcent]
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb
    have hm : C.toCoord x ∈ C.toCoord '' G ∩ boundaryCylinder d r₀ M ↔
        C.toCoord x ∈ {v | v ∈ boundaryCylinder d r₀ M ∧
          C.profile (tangentialCoord v) < verticalCoord v} := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
    rw [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at hm
    dsimp only [Φ_loc]
    rw [vertCLM'_apply hd_pos, tangCLM'_apply, sub_pos]
    exact ⟨fun hxG ↦ (hm.mp ⟨hxG, hcyl⟩).2, fun hpos ↦ (hm.mpr ⟨hcyl, hpos⟩).1⟩
  have hmem_cl_ball : ∀ x ∈ ball z r₀, x ∈ closure G → 0 ≤ Φ_loc (C.toCoord x) := fun x hx hcl ↦ by
    by_contra hlt
    push Not at hlt
    have htoCoord : (C.toCoord : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun w ↦ C.rotation (w - C.center) := funext C.toCoord_apply
    have hΦ_cont : Continuous (fun w ↦ Φ_loc (C.toCoord w)) := by
      simp only [htoCoord]
      exact ((vertCLM' hd_pos).continuous.sub
        (hprof_diff.continuous.comp (tangCLM' d).continuous)).comp
        (C.rotation.continuous.comp (continuous_id.sub continuous_const))
    have hopen_neg : IsOpen (ball z r₀ ∩ {w | Φ_loc (C.toCoord w) < 0}) :=
      isOpen_ball.inter (isOpen_lt hΦ_cont continuous_const)
    obtain ⟨w, ⟨hwb, hw_neg⟩, hwG⟩ := mem_closure_iff.mp hcl _ hopen_neg ⟨hx, hlt⟩
    change Φ_loc (C.toCoord w) < 0 at hw_neg
    linarith [(hmem_G_ball w hwb).mp hwG]
  have hΦ0 : Φ_loc 0 = 0 := by
    dsimp only [Φ_loc]
    rw [map_zero, map_zero, h0, sub_zero]
  have hL₀_ν : L₀ (C.rotation ν_in) = s₀ := by
    have h1 : L₀ (C.rotation ν_in) = ⟪w₀, C.rotation ν_in⟫ := by
      rw [← hw₀_toDual, InnerProductSpace.toDual_apply_apply]
    rw [h1, hw₀_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      LinearIsometryEquiv.norm_map, hν_unit, one_pow, mul_one]
  have hray_deriv : HasDerivAt (fun r : ℝ ↦ Φ_loc (r • C.rotation ν_in)) s₀ 0 := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r • C.rotation ν_in) (C.rotation ν_in) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (C.rotation ν_in)
    have h0' : (0 : ℝ) • C.rotation ν_in = 0 := zero_smul ℝ _
    have hcomp : HasDerivAt (Φ_loc ∘ fun r : ℝ ↦ r • C.rotation ν_in) s₀ 0 :=
      ((h0'.symm ▸ hΦ_fd0).comp_hasDerivAt (0 : ℝ) hd1).congr_deriv hL₀_ν
    exact hcomp
  have hray_in : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo 0 ε, z + r • ν_in ∈ G := by
    have hev := hray_deriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hs₀_pos)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨min δ r₀, lt_min hδ hr₀, fun r hr ↦ ?_⟩
    have hball : z + r • ν_in ∈ ball z r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le,
        hν_unit, mul_one]
      exact lt_of_lt_of_le hr.2 (min_le_right _ _)
    rw [hmem_G_ball _ hball]
    have hto : C.toCoord (z + r • ν_in) = r • C.rotation ν_in := by
      rw [BoundaryGraphChart.toCoord_apply, hcent, add_sub_cancel_left, map_smul]
    rw [hto]
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 (min_le_left _ _)
    have hpos := hδ_prop hdist hr.1
    simp only [smul_eq_mul, zero_add, zero_smul, hΦ0, sub_zero] at hpos
    exact pos_of_mul_pos_right hpos (inv_pos.mpr hr.1).le
  have hray_out : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo 0 ε, z + r • (-ν_in) ∉ closure G := by
    have hneg_deriv : HasDerivAt (fun r : ℝ ↦ Φ_loc ((-r) • C.rotation ν_in)) (-s₀) 0 := by
      have hd0 : HasDerivAt (fun r : ℝ ↦ Φ_loc (r • C.rotation ν_in)) s₀ (-0) := by
        simpa using hray_deriv
      simpa [Function.comp_def] using hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hev := hneg_deriv.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds (neg_lt_zero.mpr hs₀_pos))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    refine ⟨min δ r₀, lt_min hδ hr₀, fun r hr hcl ↦ ?_⟩
    have hball : z + r • (-ν_in) ∈ ball z r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
        Real.norm_of_nonneg hr.1.le, hν_unit, mul_one]
      exact lt_of_lt_of_le hr.2 (min_le_right _ _)
    have hnn := hmem_cl_ball _ hball hcl
    have hto : C.toCoord (z + r • (-ν_in)) = (-r) • C.rotation ν_in := by
      rw [BoundaryGraphChart.toCoord_apply, hcent, add_sub_cancel_left, smul_neg,
        map_neg, map_smul, neg_smul]
    rw [hto] at hnn
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 (min_le_left _ _)
    have hlt := hδ_prop hdist hr.1
    simp only [smul_eq_mul, zero_add, neg_zero, zero_smul, hΦ0, sub_zero] at hlt
    have hneg : Φ_loc ((-r) • C.rotation ν_in) < 0 :=
      neg_of_mul_neg_right hlt (inv_pos.mpr hr.1).le
    linarith
  refine ⟨ν_in, hν_unit, ?_⟩
  rw [hasOutwardUnitNormalAt_iff, neg_neg]
  refine ⟨hasInwardUnitNormalAt_iff.mpr ⟨hz, hν_unit, hray_in, fun τ hτ ↦ ?_⟩, hray_out⟩
  let τ_rot : EuclideanSpace ℝ (Fin d) := C.rotation τ
  have hL₀_τ : L₀ τ_rot = 0 := by
    have h1 : L₀ τ_rot = ⟪w₀, τ_rot⟫ := by
      rw [← hw₀_toDual, InnerProductSpace.toDual_apply_apply]
    rw [h1, hw₀_eq, real_inner_smul_left, LinearIsometryEquiv.inner_map_map, real_inner_comm,
      hτ, mul_zero]
  have hvert_eq : verticalCoord τ_rot = fderiv ℝ C.profile 0 (tangCLM' d τ_rot) := by
    rw [← vertCLM'_apply hd_pos]
    exact sub_eq_zero.mp hL₀_τ
  let τ' : EuclideanSpace ℝ (Fin (d - 1)) := tangCLM' d τ_rot
  let splitCLM : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ @euclideanSplitJoin d p.1 p.2
        map_add' := fun p q ↦ by
          ext i; simp only [PiLp.add_apply, euclideanSplitJoin_apply]; split_ifs <;> rfl
        map_smul' := fun c p ↦ by
          ext i; simp only [PiLp.smul_apply, euclideanSplitJoin_apply, RingHom.id_apply]
          split_ifs <;> rfl }
      2
      (fun p ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq := norm_sq_euclideanSplitJoin hd_pos p.1 p.2
        have hp1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg p.1) (norm_fst_le p) 2
        have hp2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg p.2)
            (by simpa only [Real.norm_eq_abs] using norm_snd_le p) 2
        have hle4 : ‖@euclideanSplitJoin d p.1 p.2‖ ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg ‖p‖]
        exact (abs_le_of_sq_le_sq' hle4 (by positivity)).2)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ z + C.rotation.symm (splitCLM (t • τ', C.profile (t • τ')))
  have hγ0 : γ 0 = z := by
    dsimp only [γ, splitCLM]
    simp only [zero_smul, h0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit0 : @euclideanSplitJoin d 0 0 = 0 := by ext i; simp [euclideanSplitJoin_apply]
    rw [hsplit0, map_zero, add_zero]
  have hγd : HasDerivAt γ τ 0 := by
    have hd_fst : HasDerivAt (fun t : ℝ ↦ t • τ') τ' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ'
    have h0_τ : (0 : ℝ) • τ' = 0 := zero_smul ℝ τ'
    have hprof0 : HasFDerivAt C.profile (fderiv ℝ C.profile 0) ((0 : ℝ) • τ') :=
      h0_τ.symm ▸ (hprof_diff 0).hasFDerivAt
    have hd_snd : HasDerivAt (fun t : ℝ ↦ C.profile (t • τ')) (fderiv ℝ C.profile 0 τ') 0 :=
      hprof0.comp_hasDerivAt (0 : ℝ) hd_fst
    have hd_prod : HasDerivAt (fun t : ℝ ↦ (t • τ', C.profile (t • τ')))
        (τ', fderiv ℝ C.profile 0 τ') 0 := hd_fst.prodMk hd_snd
    have hd_sp := splitCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_prod
    have hd_rot := (C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hd_sp).const_add z
    refine hd_rot.congr_deriv ?_
    have hjoin : @euclideanSplitJoin d τ' (fderiv ℝ C.profile 0 τ') = τ_rot := by
      dsimp only [τ']
      rw [← hvert_eq, tangCLM'_apply]
      exact euclideanSplitJoin_tangentialCoord_verticalCoord τ_rot
    change C.rotation.symm (splitCLM (τ', fderiv ℝ C.profile 0 τ')) = τ
    dsimp only [splitCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hjoin]
    exact C.rotation.symm_apply_apply τ
  refine ⟨γ, hγ0, hγd, ?_⟩
  have hcont_t : Continuous (fun t : ℝ ↦ ‖t • τ'‖) := (continuous_id.smul continuous_const).norm
  filter_upwards [hcont_t.tendsto' 0 0 (by simp) (Iio_mem_nhds hr₀)] with t ht
  have hfr_pt := C.graphPoint_mem_frontier hd_pos hr₀ hM.le h0 hprof_lip hmatch ht
  simpa only [γ, BoundaryGraphChart.fromCoord_apply, hcent, splitCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using hfr_pt

/-- If `G` admits an outward unit normal `-ν_in` at `q ∈ frontier G` and an exterior ball
`ball p R` is disjoint from `G` with `p - q = R • ν_p` (`‖ν_p‖ = 1`), then `ν_p = -ν_in`. -/
theorem ext_ball_normal_eq_neg_inward_c1 {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {q p ν_in ν_p : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (hν_in_u : ‖ν_in‖ = 1) (hν_p_u : ‖ν_p‖ = 1)
    (hout_G : HasOutwardUnitNormalAt G (-ν_in) q)
    (hdisj : Disjoint (ball p R) G) (hp_vec : p - q = R • ν_p) :
    ν_p = -ν_in := by
  have hdisj_cl : Disjoint (ball p R) (closure G) := by
    refine Set.disjoint_left.mpr fun w hwb hwcl ↦ ?_
    rw [mem_ball, dist_eq_norm] at hwb
    obtain ⟨g, hgG, hgd⟩ := Metric.mem_closure_iff.mp hwcl ((R - ‖w - p‖) / 2)
      (by linarith only [hwb])
    rw [dist_eq_norm] at hgd
    have hgp : g ∈ ball p R := by
      rw [mem_ball, dist_eq_norm]
      have htri := norm_sub_le (w - p) (w - g)
      have hd : g - p = (w - p) - (w - g) := by abel
      rw [← hd] at htri
      linarith only [htri, hgd, hwb]
    exact Set.disjoint_left.mp hdisj hgp hgG
  obtain ⟨hin_G, _, _, _⟩ := hasOutwardUnitNormalAt_iff.mp hout_G
  rw [neg_neg] at hin_G
  obtain ⟨_, _, ⟨ε, hε, hray_in⟩, htan_G⟩ := hasInwardUnitNormalAt_iff.mp hin_G
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν_in⟫ = 0 → ⟪τ, ν_p⟫ = 0 := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγev⟩ := htan_G τ hτ
    have hhd : HasDerivAt (fun t : ℝ ↦ ‖γ t - p‖ ^ 2) (2 * ⟪q - p, τ⟫) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ γ t - p) τ 0 := hγd.sub_const p
      simpa [real_inner_self_eq_norm_sq, hγ0, real_inner_comm τ (q - p), two_mul] using
        h1.inner ℝ h1
    have hqp_norm : ‖q - p‖ = R := by
      rw [norm_sub_rev, hp_vec, norm_smul, Real.norm_of_nonneg hR.le, hν_p_u, mul_one]
    have hloc : IsLocalMin (fun t : ℝ ↦ ‖γ t - p‖ ^ 2) 0 := by
      rw [IsLocalMin]
      filter_upwards [hγev] with t ht
      have hnot : γ t ∉ ball p R := Set.disjoint_right.mp hdisj_cl (frontier_subset_closure ht)
      rw [mem_ball, dist_eq_norm, not_lt] at hnot
      rw [hγ0, hqp_norm]
      exact pow_le_pow_left₀ hR.le hnot 2
    have hz0 : 2 * ⟪q - p, τ⟫ = 0 := hloc.hasDerivAt_eq_zero hhd
    have hqp_eq : q - p = -(R • ν_p) := by rw [← neg_sub, hp_vec]
    rw [hqp_eq, inner_neg_left, real_inner_smul_left, real_inner_comm] at hz0
    exact (mul_eq_zero.mp (by linarith only [hz0] : R * ⟪τ, ν_p⟫ = 0)).resolve_left hR.ne'
  let w_orth : EuclideanSpace ℝ (Fin d) := ν_p - ⟪ν_p, ν_in⟫ • ν_in
  have hw_in : ⟪w_orth, ν_in⟫ = 0 := by
    dsimp only [w_orth]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_in_u, one_pow,
      mul_one, sub_self]
  have hw_sq : ‖w_orth‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w_orth]
    rw [inner_sub_right, horth w_orth hw_in, real_inner_smul_right, hw_in, mul_zero, sub_zero]
  have hcol : ν_p = ⟪ν_p, ν_in⟫ • ν_in :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq))
  have habs1 : |⟪ν_p, ν_in⟫| = 1 := by
    have hn : ‖ν_p‖ = |⟪ν_p, ν_in⟫| := by
      conv_lhs => rw [hcol]
      rw [norm_smul, Real.norm_eq_abs, hν_in_u, mul_one]
    linarith
  rcases eq_or_eq_neg_of_abs_eq habs1 with hpos | hneg
  · exfalso
    rw [hpos, one_smul] at hcol
    set r : ℝ := min (ε / 2) (R / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hR)
    have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hr_lt_R : r < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
    have hmem_G : q + r • ν_in ∈ G := hray_in r ⟨hr_pos, hr_lt_ε⟩
    have hmem_ball : q + r • ν_in ∈ ball p R := by
      rw [mem_ball, dist_eq_norm]
      have hd : q + r • ν_in - p = (r - R) • ν_in := by
        have h1 : q + r • ν_in - p = -(p - q) + r • ν_in := by abel
        rw [h1, hp_vec, hcol, sub_smul]; abel
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr_lt_R), hν_in_u, mul_one]
      linarith
    exact Set.disjoint_left.mp hdisj hmem_ball hmem_G
  · rw [hneg, neg_one_smul] at hcol
    exact hcol

/-! ### Section 3: Purely Geometric Critical Touching Point -/

/-- For an open set `Ω` admitting an outward unit normal at every frontier point,
`interior (closure Ω) = Ω`. -/
theorem interior_closure_eq_of_hasOutwardUnitNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z) :
    interior (closure Ω) = Ω := by
  refine subset_antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hΩ_open)
  by_contra hxΩ
  have hx_fr : x ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]
    exact ⟨interior_subset hx, hxΩ⟩
  obtain ⟨hin, ε, hε, hray_out⟩ := hasOutwardUnitNormalAt_iff.mp (hν x hx_fr)
  have hν_u : ‖ν x‖ = 1 := by
    have := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at this
  obtain ⟨δ, hδ, hball_cl⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set r : ℝ := min (ε / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hmem : x + r • ν x ∈ ball x δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le,
      hν_u, mul_one]
    exact hr_lt_δ
  exact hray_out r ⟨hr_pos, hr_lt_ε⟩ (interior_subset (hball_cl hmem))

/-- **Purely geometric critical touching point**: for a bounded `C²` domain `Ω` with uniform
interior ball radius `r_in`, the critical cap `cap Ω e (critLevel Ω e)` reflects strictly into `Ω`,
and there exists a critical touching point `p ∈ frontier Ω` with interior tangent ball
`ball c₀ r_in ⊆ Ω` satisfying either internal boundary tangency or orthogonal-normal tangency. -/
theorem exists_critical_touching_point_geom {d : ℕ} [NeZero d]
    {r₀ M_bdry : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_c2 : HasCkHolderBoundary 2 0 r₀ M_bdry Ω)
    {r_in : ℝ} (hr_in : 0 < r_in)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z)
    (hballs : ∀ z ∈ frontier Ω, ball (z - r_in • ν z) r_in ⊆ Ω)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    let lam : ℝ := critLevel Ω e
    (∀ x ∈ cap Ω e lam, reflectPlane e lam x ∈ Ω) ∧
    ∃ p ∈ frontier Ω, ∃ c₀ ∈ Ω,
      ball c₀ r_in ⊆ Ω ∧
      p - c₀ = r_in • ν p ∧
      ⟪c₀, e⟫ ≤ lam ∧
      ((⟪p, e⟫ < lam ∧ reflectPlane e lam p ∈ frontier Ω ∧
          ν (reflectPlane e lam p) = ν p - (2 * ⟪ν p, e⟫) • e) ∨
        (⟪p, e⟫ = lam ∧ ⟪c₀, e⟫ = lam ∧ ⟪ν p, e⟫ = 0)) := by
  intro lam
  have hΩ_open : IsOpen Ω := hΩ_c2.isOpen
  obtain ⟨_, _, _, _, hr₀, hM, _, _⟩ := hasCkHolderBoundary_iff.mp hΩ_c2
  obtain ⟨_, hquad⟩ := ckHolderBoundary_quadratic_trap_and_balls hΩ_c2
  obtain ⟨hcover, hdir⟩ :=
    exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hr_in hν hballs
  obtain ⟨_, ha_r_le, _, hfold_Ioo, hfold_cl_cap⟩ := hdir he
  have hcont_refl : Continuous (reflectPlane e lam) :=
    (reflectPlaneAffineEquiv he lam).continuous.congr (reflectPlaneAffineEquiv_apply he lam)
  have hfold_lam : ∀ x ∈ cap Ω e lam, reflectPlane e lam x ∈ Ω := fun x hx ↦ by
    have hopen_img : IsOpen (reflectPlane e lam '' cap Ω e lam) := by
      have heq : reflectPlane e lam '' cap Ω e lam = reflectPlane e lam ⁻¹' cap Ω e lam := by
        ext y; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ (reflectPlane_involutive_unit he lam a).symm ▸ ha,
          fun hy ↦ ⟨reflectPlane e lam y, hy, reflectPlane_involutive_unit he lam y⟩⟩
      rw [heq]
      exact (isOpen_cap_of_isOpen hΩ_open e lam).preimage hcont_refl
    have hsub_cl : reflectPlane e lam '' cap Ω e lam ⊆ closure Ω := by
      rintro _ ⟨a, ha, rfl⟩; exact hfold_cl_cap a ha
    have hmem_int : reflectPlane e lam x ∈ interior (closure Ω) :=
      interior_maximal hsub_cl hopen_img ⟨x, hx, rfl⟩
    rwa [interior_closure_eq_of_hasOutwardUnitNormal hΩ_open hν] at hmem_int
  refine ⟨hfold_lam, ?_⟩
  obtain ⟨_, hub⟩ := critLevel_bddAbove hΩ_open hΩ_ne hΩ_bdd he
  let S_crit : Set ℝ := {m : ℝ | infInner Ω e ≤ m ∧
    ∀ μ ∈ Ioo (infInner Ω e) m, ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω}
  have hScrit_bdd : BddAbove S_crit := ⟨-infInner Ω (-e), hub⟩
  have hfail : ∀ k : ℕ, ∃ μ ∈ Ioo lam (lam + 1 / ((k : ℝ) + 1)),
      ∃ x ∈ Ω, ∃ c ∈ Ω, x ∈ ball c r_in ∧ ball c r_in ⊆ Ω ∧
        ⟪x, e⟫ < μ ∧ ⟪c, e⟫ < μ ∧ reflectPlane e μ x ∉ Ω := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnot_mem : lam + 1 / ((k : ℝ) + 1) ∉ S_crit := fun hmem ↦ by
      have hle := le_csSup hScrit_bdd hmem
      change lam + 1 / ((k : ℝ) + 1) ≤ lam at hle
      linarith only [hle, hk_pos]
    have ha_le_k : infInner Ω e ≤ lam + 1 / ((k : ℝ) + 1) := by
      linarith only [ha_r_le, hr_in, hk_pos]
    have hnot_all : ¬ ∀ μ ∈ Ioo (infInner Ω e) (lam + 1 / ((k : ℝ) + 1)),
        ∀ x ∈ cap Ω e μ, reflectPlane e μ x ∈ Ω := fun hall ↦ hnot_mem ⟨ha_le_k, hall⟩
    push Not at hnot_all
    obtain ⟨μ, hμ_in, x, hx_cap, hrefl_not⟩ := hnot_all
    have hlam_lt_μ : lam < μ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hrefl_not (hfold_lam x hx_cap)
      · exact hrefl_not (hfold_Ioo μ ⟨hμ_in.1, hlt⟩ x hx_cap)
    obtain ⟨hxΩ, hx_lt⟩ := mem_cap_iff.mp hx_cap
    obtain ⟨c, hcΩ, hxc, hc_sub⟩ := hcover x hxΩ
    have hc_lt : ⟪c, e⟫ < μ := by
      have hnot_ball : reflectPlane e μ x ∉ ball c r_in := fun hb ↦ hrefl_not (hc_sub hb)
      rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
      have hsq_ge : r_in ^ 2 ≤ ‖reflectPlane e μ x - c‖ ^ 2 :=
        pow_le_pow_left₀ hr_in.le hnot_ball 2
      rw [norm_reflectPlane_sub_sq he] at hsq_ge
      rw [mem_ball, dist_eq_norm] at hxc
      have hsq_lt : ‖x - c‖ ^ 2 < r_in ^ 2 := pow_lt_pow_left₀ hxc (norm_nonneg _) two_ne_zero
      have hprod_pos : 0 < 4 * (μ - ⟪x, e⟫) * (μ - ⟪c, e⟫) := by linarith only [hsq_ge, hsq_lt]
      have h1 : 0 < 4 * (μ - ⟪x, e⟫) := by linarith only [hx_lt]
      have h2 : 0 < μ - ⟪c, e⟫ := pos_of_mul_pos_right hprod_pos h1.le
      linarith only [h2]
    exact ⟨μ, ⟨hlam_lt_μ, hμ_in.2⟩, x, hxΩ, c, hcΩ, hxc, hc_sub, hx_lt, hc_lt, hrefl_not⟩
  choose μseq hμseq xseq hxseq cseq hcseq hxcseq hcsub hxlt hclt hreflnot using hfail
  have hμ_tend : Tendsto μseq atTop (𝓝 lam) := by
    have hhi : Tendsto (fun k : ℕ ↦ lam + 1 / ((k : ℝ) + 1)) atTop (𝓝 lam) := by
      simpa using (tendsto_const_nhds (x := lam)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun k ↦ (hμseq k).1.le) (fun k ↦ (hμseq k).2.le)
  have hprod_cpt : IsCompact (closure Ω ×ˢ closure Ω) :=
    hΩ_bdd.isCompact_closure.prod hΩ_bdd.isCompact_closure
  obtain ⟨⟨p, c₀⟩, ⟨hp_cl, _⟩, φ, hφ_mono, hφ_tend⟩ :=
    hprod_cpt.tendsto_subseq (x := fun k ↦ (xseq k, cseq k))
      fun k ↦ ⟨subset_closure (hxseq k), subset_closure (hcseq k)⟩
  have hx_tend : Tendsto (fun k ↦ xseq (φ k)) atTop (𝓝 p) :=
    (continuous_fst.tendsto (p, c₀)).comp hφ_tend
  have hc_tend : Tendsto (fun k ↦ cseq (φ k)) atTop (𝓝 c₀) :=
    (continuous_snd.tendsto (p, c₀)).comp hφ_tend
  have hμ_sub : Tendsto (fun k ↦ μseq (φ k)) atTop (𝓝 lam) :=
    hμ_tend.comp hφ_mono.tendsto_atTop
  have hpc₀_le : ‖p - c₀‖ ≤ r_in := by
    refine le_of_tendsto ((hx_tend.sub hc_tend).norm) (Eventually.of_forall fun k ↦ ?_)
    have h := hxcseq (φ k)
    rw [mem_ball, dist_eq_norm] at h
    exact h.le
  have hc₀_ball : ball c₀ r_in ⊆ Ω := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    obtain ⟨k, hk⟩ := ((tendsto_const_nhds.sub hc_tend).norm.eventually (Iio_mem_nhds hy)).exists
    exact hcsub (φ k) (by rwa [mem_ball, dist_eq_norm])
  have hc₀_Ω : c₀ ∈ Ω := hc₀_ball (mem_ball_self hr_in)
  have hp_le_lam : ⟪p, e⟫ ≤ lam := by
    have hsub : 0 ≤ lam - ⟪p, e⟫ :=
      ge_of_tendsto (hμ_sub.sub (hx_tend.inner tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hxlt (φ k)).le)
    linarith only [hsub]
  have hc₀_le_lam : ⟪c₀, e⟫ ≤ lam := by
    have hsub : 0 ≤ lam - ⟪c₀, e⟫ :=
      ge_of_tendsto (hμ_sub.sub (hc_tend.inner tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ sub_nonneg.mpr (hclt (φ k)).le)
    linarith only [hsub]
  have hrefl_p_not : reflectPlane e lam p ∉ Ω := by
    have hrt : Tendsto (fun k ↦ reflectPlane e (μseq (φ k)) (xseq (φ k))) atTop
        (𝓝 (reflectPlane e lam p)) := by
      simp_rw [reflectPlane_apply]
      exact hx_tend.add
        ((tendsto_const_nhds.mul
          (hμ_sub.sub (hx_tend.inner tendsto_const_nhds))).smul tendsto_const_nhds)
    exact hΩ_open.isClosed_compl.mem_of_tendsto hrt (Eventually.of_forall fun k ↦ hreflnot (φ k))
  have hp_not_Ω : p ∉ Ω := fun hpΩ ↦ by
    rcases eq_or_lt_of_le hp_le_lam with hp_eq | hp_lt
    · have hrefl_self : reflectPlane e lam p = p := by
        rw [reflectPlane_apply, hp_eq, sub_self, mul_zero, zero_smul, add_zero]
      exact hrefl_p_not (by rwa [hrefl_self])
    · exact hrefl_p_not (hfold_lam p (mem_cap_iff.mpr ⟨hpΩ, hp_lt⟩))
  have hp_fr : p ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]; exact ⟨hp_cl, hp_not_Ω⟩
  have hpc₀_eq : ‖p - c₀‖ = r_in := by
    refine le_antisymm hpc₀_le ?_
    by_contra hlt
    push Not at hlt
    exact hp_not_Ω (hc₀_ball (by rwa [mem_ball, dist_eq_norm]))
  have hp_vec : p - c₀ = r_in • ν p :=
    inner_orth_of_ball_subset_of_hasOutwardNormal hr_in hc₀_ball hpc₀_eq (hν p hp_fr)
  have hνp_u : ‖ν p‖ = 1 := by
    have hn := (hasInwardUnitNormalAt_iff.mp (hasOutwardUnitNormalAt_iff.mp (hν p hp_fr)).1).2.1
    rwa [norm_neg] at hn
  refine ⟨p, hp_fr, c₀, hc₀_Ω, hc₀_ball, hp_vec, hc₀_le_lam, ?_⟩
  rcases eq_or_lt_of_le hp_le_lam with hp_eq | hp_lt
  · right
    have hνe_nn : 0 ≤ ⟪ν p, e⟫ := by
      have hdiff : ⟪p, e⟫ - ⟪c₀, e⟫ = r_in * ⟪ν p, e⟫ := by
        rw [← inner_sub_left, hp_vec, real_inner_smul_left]
      exact nonneg_of_mul_nonneg_right (by linarith only [hdiff, hp_eq, hc₀_le_lam]) hr_in
    have hνe_zero : ⟪ν p, e⟫ = 0 := by
      rcases eq_or_lt_of_le hνe_nn with h0 | hpos
      · exact h0.symm
      · exfalso
        obtain ⟨ν_in, _, _, huniq, _, _, htrap_out, _⟩ := hquad p hp_fr
        have hνp_eq : ν p = -ν_in := huniq (ν p) (hν p hp_fr)
        set s_max : ℝ := r_in * ⟪ν p, e⟫
        have hs_max_pos : 0 < s_max := mul_pos hr_in hpos
        set t : ℝ := min (s_max / 2) (min (r₀ / 2) (⟪ν p, e⟫ / (2 * (M_bdry + 1))))
        have ht_pos : 0 < t := lt_min (half_pos hs_max_pos)
          (lt_min (half_pos hr₀) (div_pos hpos (by positivity)))
        have ht_smax : t < s_max := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs_max_pos)
        have ht_r₀ : t < r₀ :=
          lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₀)
        have ht_quad : t ≤ ⟪ν p, e⟫ / (2 * (M_bdry + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hz_ball : p - t • e ∈ ball c₀ r_in := by
          rw [mem_ball, dist_eq_norm]
          have hd : (p - t • e) - c₀ = r_in • ν p - t • e := by
            have h1 : (p - t • e) - c₀ = (p - c₀) - t • e := by abel
            rw [h1, hp_vec]
          have hsq : ‖(p - t • e) - c₀‖ ^ 2 < r_in ^ 2 := by
            rw [hd, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr_in.le, hνp_u, mul_one,
              real_inner_smul_left, real_inner_smul_right, norm_smul,
              Real.norm_of_nonneg ht_pos.le, he, mul_one]
            have h1 : 0 < t * (2 * s_max - t) :=
              mul_pos ht_pos (by linarith only [ht_smax, hs_max_pos])
            dsimp only [s_max] at h1
            linarith only [h1]
          nlinarith only [hsq, norm_nonneg ((p - t • e) - c₀), hr_in]
        have hz_cap : p - t • e ∈ cap Ω e lam := by
          refine mem_cap_iff.mpr ⟨hc₀_ball hz_ball, ?_⟩
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one, hp_eq]
          linarith only [ht_pos]
        have hmem_Ω : p + t • e ∈ Ω := by
          have hr_eq : reflectPlane e lam (p - t • e) = p + t • e := by
            rw [reflectPlane_apply, inner_sub_left, real_inner_smul_left,
              real_inner_self_eq_norm_sq, he, one_pow, mul_one, hp_eq]
            have hc : 2 * (lam - (lam - t)) = 2 * t := by ring
            rw [hc, two_mul, add_smul]; abel
          exact hr_eq ▸ hfold_lam (p - t • e) hz_cap
        have hball_p : p + t • e ∈ ball p r₀ := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le, he, mul_one]
          exact ht_r₀
        have hout_ineq : ⟪(p + t • e) - p, ν_in⟫ < -(M_bdry * ‖(p + t • e) - p‖ ^ 2) := by
          rw [add_sub_cancel_left, real_inner_smul_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le, he, mul_one]
          have hν_in_eq : ν_in = -ν p := by rw [hνp_eq, neg_neg]
          rw [hν_in_eq, inner_neg_right, real_inner_comm]
          have hMt : M_bdry * t < ⟪ν p, e⟫ := by
            have h1 : (M_bdry + 1) * t ≤ ⟪ν p, e⟫ / 2 := by
              have h2 := mul_le_mul_of_nonneg_left ht_quad (by positivity : 0 ≤ 2 * (M_bdry + 1))
              rw [mul_div_cancel₀ _ (by positivity)] at h2
              linarith
            nlinarith [ht_pos, hpos]
          nlinarith [ht_pos]
        exact htrap_out (p + t • e) hball_p hout_ineq (subset_closure hmem_Ω)
    have hc₀_eq : ⟪c₀, e⟫ = lam := by
      have hdiff : ⟪p, e⟫ - ⟪c₀, e⟫ = r_in * ⟪ν p, e⟫ := by
        rw [← inner_sub_left, hp_vec, real_inner_smul_left]
      rw [hνe_zero, mul_zero] at hdiff
      linarith only [hdiff, hp_eq]
    exact ⟨hp_eq, hc₀_eq, hνe_zero⟩
  · left
    set r_s : ℝ := min (r_in / 2) ((lam - ⟪p, e⟫) / 3)
    have hr_s : 0 < r_s := lt_min (half_pos hr_in) (by linarith only [hp_lt])
    have hr_s_le1 : r_s ≤ r_in / 2 := min_le_left _ _
    have hr_s_le2 : r_s ≤ (lam - ⟪p, e⟫) / 3 := min_le_right _ _
    let c_s : EuclideanSpace ℝ (Fin d) := p - r_s • ν p
    have hcs_sub : ball c_s r_s ⊆ cap Ω e lam := fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have hz_c₀ : z ∈ ball c₀ r_in := by
        rw [mem_ball, dist_eq_norm]
        have hd : z - c₀ = (z - c_s) + (r_in - r_s) • ν p := by
          dsimp only [c_s]
          have h1 : z - c₀ = (z - (p - r_s • ν p)) + ((p - c₀) - r_s • ν p) := by abel
          rw [h1, hp_vec, sub_smul]
        have htri := norm_add_le (z - c_s) ((r_in - r_s) • ν p)
        rw [← hd, norm_smul, Real.norm_of_nonneg (by linarith only [hr_s_le1, hr_in]),
          hνp_u, mul_one] at htri
        linarith only [htri, hz]
      have hz_lt : ⟪z, e⟫ < lam := by
        have hd : z - p = (z - c_s) - r_s • ν p := by dsimp only [c_s]; abel
        have hcs : ⟪z - p, e⟫ ≤ ‖z - p‖ := by
          have h1 := real_inner_le_norm (z - p) e; rwa [he, mul_one] at h1
        have htri := norm_sub_le (z - c_s) (r_s • ν p)
        rw [← hd, norm_smul, Real.norm_of_nonneg hr_s.le, hνp_u, mul_one] at htri
        rw [inner_sub_left] at hcs
        linarith only [hcs, htri, hz, hr_s_le2, hp_lt]
      exact mem_cap_iff.mpr ⟨hc₀_ball hz_c₀, hz_lt⟩
    have hp_cl_cap : p ∈ closure (cap Ω e lam) := by
      refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
      set t_ε : ℝ := min (r_s / 2) (ε / 2)
      have ht_ε_pos : 0 < t_ε := lt_min (half_pos hr_s) (half_pos hε)
      have ht_le1 : t_ε ≤ r_s / 2 := min_le_left _ _
      have ht_le2 : t_ε ≤ ε / 2 := min_le_right _ _
      have hmem_cs : p - t_ε • ν p ∈ ball c_s r_s := by
        rw [mem_ball, dist_eq_norm]
        have hd : (p - t_ε • ν p) - c_s = (r_s - t_ε) • ν p := by
          dsimp only [c_s]; rw [sub_smul]; abel
        rw [hd, norm_smul, Real.norm_of_nonneg (by linarith only [ht_le1, hr_s]), hνp_u, mul_one]
        linarith only [ht_ε_pos]
      refine ⟨p - t_ε • ν p, hcs_sub hmem_cs, ?_⟩
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht_ε_pos.le, hνp_u, mul_one]
      linarith only [ht_le2, hε]
    have hp'_cl : reflectPlane e lam p ∈ closure Ω :=
      (closure_minimal (fun x hx ↦ hfold_cl_cap x hx)
        (isClosed_closure.preimage hcont_refl)) hp_cl_cap
    have hp'_fr : reflectPlane e lam p ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]; exact ⟨hp'_cl, hrefl_p_not⟩
    have hrefl_dist : ∀ a b : EuclideanSpace ℝ (Fin d),
        ‖reflectPlane e lam a - reflectPlane e lam b‖ = ‖a - b‖ := fun a b ↦ by
      rw [← reflectPlaneAffineEquiv_apply he lam a, ← reflectPlaneAffineEquiv_apply he lam b,
        ← dist_eq_norm, (reflectPlaneAffineEquiv he lam).dist_map, dist_eq_norm]
    have hball_refl : ball (reflectPlane e lam c_s) r_s ⊆ Ω := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      let z : EuclideanSpace ℝ (Fin d) := reflectPlane e lam y
      have hzy : reflectPlane e lam z = y := reflectPlane_involutive_unit he lam y
      have hz_cs : z ∈ ball c_s r_s := by
        rw [mem_ball, dist_eq_norm]
        have h1 := hrefl_dist z c_s; rw [hzy] at h1; rwa [← h1]
      exact hzy ▸ hfold_lam z (hcs_sub hz_cs)
    have hp'_norm : ‖reflectPlane e lam p - reflectPlane e lam c_s‖ = r_s := by
      rw [hrefl_dist]
      have hd : p - c_s = r_s • ν p := by dsimp only [c_s]; abel
      rw [hd, norm_smul, Real.norm_of_nonneg hr_s.le, hνp_u, mul_one]
    have hp'_vec := inner_orth_of_ball_subset_of_hasOutwardNormal hr_s hball_refl hp'_norm
      (hν (reflectPlane e lam p) hp'_fr)
    have hp'_calc : reflectPlane e lam p - reflectPlane e lam c_s =
        r_s • (ν p - (2 * ⟪ν p, e⟫) • e) := by
      dsimp only [c_s]
      rw [reflectPlane_apply, reflectPlane_apply, inner_sub_left, real_inner_smul_left,
        smul_sub, smul_smul]
      have hc : 2 * (lam - ⟪p, e⟫) - 2 * (lam - (⟪p, e⟫ - r_s * ⟪ν p, e⟫)) =
          -(r_s * (2 * ⟪ν p, e⟫)) := by ring
      have h1 : (p + (2 * (lam - ⟪p, e⟫)) • e) -
          ((p - r_s • ν p) + (2 * (lam - (⟪p, e⟫ - r_s * ⟪ν p, e⟫))) • e) =
          r_s • ν p + (2 * (lam - ⟪p, e⟫) - 2 * (lam - (⟪p, e⟫ - r_s * ⟪ν p, e⟫))) • e := by
        rw [sub_smul]; abel
      rw [h1, hc, neg_smul, ← sub_eq_add_neg]
    rw [hp'_calc] at hp'_vec
    exact ⟨hp_lt, hp'_fr, (smul_right_inj hr_s.ne').mp hp'_vec.symm⟩

end PaperLib.FractionalSobolev

end
